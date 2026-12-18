import Reference.Confluence

namespace Core

inductive Arithmetic : Raw → Nat → Prop where
  | zero : Arithmetic .zero 0
  | one : Arithmetic .one 1
  | sum {a b m n} : Arithmetic a m → Arithmetic b n → Arithmetic (.sum a b) (m + n)
  | product {a b m n} : Arithmetic a m → Arithmetic b n → Arithmetic (.product a b) (m * n)
  | meet {a b m n} : Arithmetic a m → Arithmetic b n → Arithmetic (.meet a b) (m * n)

private theorem named_one {a n} (h : Arithmetic a n) (p : a.isNames = true) : n = 1 := by
  induction h with
  | product _ _ l r =>
      simp only [Raw.isNames, Bool.and_eq_true] at p
      simp [l p.1, r p.2]
  | _ => first | rfl | cases p

theorem Arithmetic.step {a b n} (h : Arithmetic a n) (step : Red a b) : Arithmetic b n := by
  induction step generalizing n <;> cases h
  all_goals try solve
    | assumption
    | constructor <;> solve | assumption | apply_assumption <;> assumption
  all_goals repeat first
    | cases ‹Arithmetic (.opened _ _) _›
    | cases ‹Arithmetic (.closed _ _) _›
    | cases ‹Arithmetic .zero _›
    | cases ‹Arithmetic .one _›
    | cases ‹Arithmetic (.sum _ _) _›
    | cases ‹Arithmetic (.product _ _) _›
  case meetProductLeft =>
    rename_i guard _ right _ _ left other
    obtain rfl := named_one right guard
    simpa using Arithmetic.product (Arithmetic.meet left right) (Arithmetic.meet other right)
  case meetProductRight =>
    rename_i guard _ left _ _ right other
    obtain rfl := named_one left guard
    simpa using Arithmetic.product (Arithmetic.meet left right) (Arithmetic.meet left other)
  case meetOneLeft =>
    rename_i guard _ right
    rw [named_one right guard]
    exact .one
  case meetOneRight =>
    rename_i guard _ left
    rw [named_one left guard]
    exact .one
  case meetSumLeft | productSumLeft =>
    rename_i _ shared _ _ left right
    first
      | simpa [Nat.add_mul] using Arithmetic.sum (.meet left shared) (.meet right shared)
      | simpa [Nat.add_mul] using Arithmetic.sum (.product left shared) (.product right shared)
  case meetSumRight | productSumRight =>
    rename_i _ shared _ _ left right
    first
      | simpa [Nat.mul_add] using Arithmetic.sum (.meet shared left) (.meet shared right)
      | simpa [Nat.mul_add] using Arithmetic.sum (.product shared left) (.product shared right)
  all_goals
    simp
    solve_by_elim [Arithmetic.sum, Arithmetic.product, Arithmetic.meet,
      Arithmetic.one, Arithmetic.zero]

inductive Ones : Raw → Nat → Prop where
  | one : Ones .one 1
  | sum {a b m n} : Ones a m → Ones b n → Ones (.sum a b) (m + n)

private def tally : Nat → Raw
  | 0 => .one
  | n + 1 => .sum .one (tally n)

private theorem append_tally (m n : Nat) :
    Rearranges (.sum (tally m) (tally n)) (tally (m + n + 1)) := by
  induction m with
  | zero => simp [tally]
            exact .refl _
  | succ m ih =>
      rw [Nat.succ_add]
      exact .trans (.symm (.sumAssoc _ _ _)) (.sum (.refl _) ih)

private theorem Ones.tally {a n} (h : Ones a n) :
    ∃ k, n = k + 1 ∧ Rearranges a (Core.tally k) := by
  induction h with
  | one => exact ⟨0, rfl, .refl _⟩
  | sum _ _ hl hr =>
      obtain ⟨m, rfl, hm⟩ := hl
      obtain ⟨n, rfl, hn⟩ := hr
      exact ⟨m + n + 1, by omega, .trans (.sum hm hn) (append_tally m n)⟩

private def Numeric (a : Raw) (n : Nat) := (a = .zero ∧ n = 0) ∨ Ones a n

private theorem sum_numeric {a b m n} (ha : Numeric a m) (hb : Numeric b n) :
    ∃ c, Reds (.sum a b) c ∧ Numeric c (m + n) := by
  rcases ha with ⟨rfl, rfl⟩ | l
  · exact ⟨_, .single .sumZeroLeft, Nat.zero_add _ ▸ hb⟩
  rcases hb with ⟨rfl, rfl⟩ | r
  · exact ⟨_, .single .sumZeroRight, .inr l⟩
  exact ⟨_, .refl _, .inr (.sum l r)⟩

private theorem multiply_ones (op : Raw → Raw → Raw)
    (unit : Red (op .one .one) .one)
    (left : ∀ a b c, Red (op (.sum a b) c) (.sum (op a c) (op b c)))
    (right : ∀ a b c, Red (op a (.sum b c)) (.sum (op a b) (op a c)))
    {a b m n} (ha : Ones a m) (hb : Ones b n) : ∃ c, Reds (op a b) c ∧ Ones c (m * n) := by
  induction ha with
  | one =>
      induction hb with
      | one => exact ⟨_, .single unit, .one⟩
      | sum _ _ hl hr =>
          obtain ⟨l, sl, nl⟩ := hl
          obtain ⟨r, sr, nr⟩ := hr
          exact ⟨_, .step (right _ _ _) (Reds.sum sl sr), Nat.mul_add .. ▸ Ones.sum nl nr⟩
  | sum _ _ hl hr =>
      obtain ⟨l, sl, nl⟩ := hl
      obtain ⟨r, sr, nr⟩ := hr
      exact ⟨_, .step (left _ _ _) (Reds.sum sl sr), Nat.add_mul .. ▸ Ones.sum nl nr⟩

private theorem multiply_numeric (op : Raw → Raw → Raw)
    (zl : ∀ a, Red (op .zero a) .zero) (zr : ∀ a, Red (op a .zero) .zero)
    (unit : Red (op .one .one) .one)
    (left : ∀ a b c, Red (op (.sum a b) c) (.sum (op a c) (op b c)))
    (right : ∀ a b c, Red (op a (.sum b c)) (.sum (op a b) (op a c)))
    {a b m n} (ha : Numeric a m) (hb : Numeric b n) :
    ∃ c, Reds (op a b) c ∧ Numeric c (m * n) := by
  rcases ha with ⟨rfl, rfl⟩ | l
  · exact ⟨_, .single (zl _), .inl ⟨rfl, Nat.zero_mul _⟩⟩
  rcases hb with ⟨rfl, rfl⟩ | r
  · exact ⟨_, .single (zr _), .inl ⟨rfl, Nat.mul_zero _⟩⟩
  obtain ⟨c, s, h⟩ := multiply_ones op unit left right l r
  exact ⟨c, s, .inr h⟩

private theorem Arithmetic.normalizes {a n} (h : Arithmetic a n) :
    ∃ b, Reds a b ∧ Numeric b n := by
  induction h with
  | zero => exact ⟨_, .refl _, .inl ⟨rfl, rfl⟩⟩
  | one => exact ⟨_, .refl _, .inr .one⟩
  | sum _ _ hl hr | product _ _ hl hr | meet _ _ hl hr =>
      obtain ⟨a, sa, na⟩ := hl
      obtain ⟨b, sb, nb⟩ := hr
      first
        | obtain ⟨c, s, h⟩ := sum_numeric na nb
          exact ⟨c, (Reds.sum sa sb).trans s, h⟩
        | obtain ⟨c, s, h⟩ := multiply_numeric Raw.product (fun _ ↦ .productZeroLeft)
            (fun _ ↦ .productZeroRight) .productOneLeft (fun _ _ _ ↦ .productSumLeft)
            (fun _ _ _ ↦ .productSumRight) na nb
          exact ⟨c, (Reds.product sa sb).trans s, h⟩
        | obtain ⟨c, s, h⟩ := multiply_numeric Raw.meet (fun _ ↦ .meetZeroLeft)
            (fun _ ↦ .meetZeroRight) (.meetOneLeft rfl) (fun _ _ _ ↦ .meetSumLeft)
            (fun _ _ _ ↦ .meetSumRight) na nb
          exact ⟨c, (Reds.meet sa sb).trans s, h⟩

private theorem Arithmetic.steps {a b n} (h : Arithmetic a n) (s : Reds a b) : Arithmetic b n := by
  induction s with
  | refl => exact h
  | step r _ ih => exact ih (h.step r)

theorem arithmetic_confluence {t a b n} (h : Arithmetic t n) (l : Reds t a) (r : Reds t b) :
    ∃ c d, Reds a c ∧ Reds b d ∧ Rearranges c d := by
  obtain ⟨c, sc, hc⟩ := (h.steps l).normalizes
  obtain ⟨d, sd, hd⟩ := (h.steps r).normalizes
  refine ⟨c, d, sc, sd, ?_⟩
  rcases hc with ⟨rfl, rfl⟩ | hc <;> rcases hd with ⟨rfl, h⟩ | hd
  · exact .refl _
  · obtain ⟨_, h, _⟩ := hd.tally
    omega
  · obtain ⟨_, e, _⟩ := hc.tally
    omega
  · obtain ⟨m, hm, l⟩ := hc.tally
    obtain ⟨n, hn, r⟩ := hd.tally
    obtain rfl : m = n := by omega
    exact .trans l (.symm r)

private inductive MatchingPath (label : String) (f a : Raw) : Raw → Prop where
  | waiting {g b} : Reds f g → Reds a b → MatchingPath label f a (Raw.carried label g b)
  | exchanged {g b} : Reds f g → Reds a b →
      MatchingPath label f a (.meet (.closed label b) (.opened label g))
  | contracted {t} : Reds (f.subst 0 (Raw.held label a)) t → MatchingPath label f a t

private theorem MatchingPath.advance {label f a t u} (path : MatchingPath label f a t)
    (step : Red t u) : MatchingPath label f a u := by
  cases path with
  | contracted h => exact .contracted (h.trans (.single step))
  | waiting hf ha =>
      unfold Raw.carried at step
      cases step with
      | close =>
          exact .contracted (hf.substitute
            (ha.substitute (Reds.map (Raw.closed label) Red.inClosed ha) 0) 0)
      | miss h => exact False.elim (h rfl)
      | inMeetLeft h =>
          cases h with
          | inOpened h => exact .waiting (hf.trans (.single h)) ha
      | inMeetRight h =>
          cases h with
          | inClosed h => exact .waiting hf (ha.trans (.single h))

  | exchanged hf ha =>
      cases step with
      | closeExchanged =>
          exact .contracted (hf.substitute
            (ha.substitute (Reds.map (Raw.closed label) Red.inClosed ha) 0) 0)
      | missExchanged h => exact False.elim (h rfl)
      | inMeetLeft h =>
          cases h with
          | inClosed h => exact .exchanged hf (ha.trans (.single h))
      | inMeetRight h =>
          cases h with
          | inOpened h => exact .exchanged (hf.trans (.single h)) ha

private theorem MatchingPath.project {label f a t} (path : MatchingPath label f a t) :
    ∃ u, Reds t u ∧ Reds (f.subst 0 (Raw.held label a)) u := by
  cases path with
  | contracted h => exact ⟨_, .refl _, h⟩
  | waiting hf ha =>
      exact ⟨_, carried_reds _ _ _, hf.substitute
        (ha.substitute (Reds.map (Raw.closed label) Red.inClosed ha) 0) 0⟩

  | exchanged hf ha =>
      exact ⟨_, .single .closeExchanged, hf.substitute
        (ha.substitute (Reds.map (Raw.closed label) Red.inClosed ha) 0) 0⟩

def ConfluentFrom (t : Raw) : Prop :=
  ∀ {a b}, Reds t a → Reds t b → ∃ c d, Reds a c ∧ Reds b d ∧ Rearranges c d

private theorem MatchingPath.confluent {label f a t} (start : MatchingPath label f a t)
    (result : ConfluentFrom (f.subst 0 (Raw.held label a))) :
    ConfluentFrom t := by
  have follow {t u} (steps : Reds t u) (p : MatchingPath label f a t) :
      MatchingPath label f a u := by
    induction steps with
    | refl => exact p
    | step h _ ih => exact ih (p.advance h)
  intro l r left right
  obtain ⟨_, sl, hl⟩ := (follow left start).project
  obtain ⟨_, sr, hr⟩ := (follow right start).project
  obtain ⟨_, _, cl, cr, e⟩ := result hl hr
  exact ⟨_, _, sl.trans cl, sr.trans cr, e⟩

theorem matching_confluence {label f a}
    (result : ConfluentFrom (f.subst 0 (Raw.held label a))) :
    ConfluentFrom (Raw.carried label f a) :=
  (MatchingPath.waiting (.refl _) (.refl _)).confluent result

theorem exchanged_matching_confluence {label f a}
    (result : ConfluentFrom (f.subst 0 (Raw.held label a))) :
    ConfluentFrom (.meet (.closed label a) (.opened label f)) :=
  (MatchingPath.exchanged (.refl _) (.refl _)).confluent result

theorem arithmetic_matching_confluence {label f a n}
    (h : Arithmetic (f.subst 0 (Raw.held label a)) n) : ConfluentFrom (Raw.carried label f a) :=
  matching_confluence (fun l r ↦ arithmetic_confluence h l r)

end Core
