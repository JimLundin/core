import Reference.Distribution

namespace Core

inductive Matches : Raw → Raw → Prop where
  | name (n : Nat) : Matches (.name n) (.name n)
  | zero : Matches .zero .zero
  | one : Matches .one .one
  | opened (l : String) {f g} : Matches f g → Matches (.opened l f) (.opened l g)
  | closed (l : String) {a b} : Matches a b → Matches (.closed l a) (.closed l b)
  | sum {a b c d} : Matches a b → Matches c d → Matches (.sum a c) (.sum b d)
  | product {a b c d} : Matches a b → Matches c d → Matches (.product a c) (.product b d)
  | meet {a b c d} : Matches a b → Matches c d → Matches (.meet a c) (.meet b d)
  | close (l : String) {f g a b} : Matches f g → Matches a b →
      Matches (.meet (.opened l f) (.closed l a)) (g.subst 0 (Raw.held l b))
  | exchanged (l : String) {f g a b} : Matches f g → Matches a b →
      Matches (.meet (.closed l a) (.opened l f)) (g.subst 0 (Raw.held l b))

theorem Matches.refl (t : Raw) : Matches t t := by
  induction t <;> constructor <;> assumption

theorem Matches.lift {a b} (h : Matches a b) (j : Nat) : Matches (a.lift j) (b.lift j) := by
  induction h generalizing j with
  | name n => exact .refl _
  | close l _ _ hf ha | exchanged l _ _ hf ha =>
      simp only [Raw.lift, Raw.held, lift_subst_hi _ 0 j _ (Nat.zero_le _)]
      first | exact .close l (hf _) (ha _) | exact .exchanged l (hf _) (ha _)
  | _ => constructor <;> apply_assumption

theorem Matches.substitute {a b} (h : Matches a b) {u v} (value : Matches u v) (j : Nat) :
    Matches (a.subst j u) (b.subst j v) := by
  induction h generalizing j u v with
  | name n =>
      simp only [Raw.subst]
      split <;> first | exact value | exact .refl _
  | opened l _ ih => exact .opened l (ih (value.lift 0) _)
  | closed l _ ih => exact .closed l (ih (value.lift 0) _)
  | close l _ _ hf ha | exchanged l _ _ hf ha =>
      simp only [Raw.subst, Raw.held, subst_subst _ 0 j _ _ (Nat.zero_le _)]
      first
        | exact .close l (hf (value.lift 0) _) (ha (value.lift 0) _)
        | exact .exchanged l (hf (value.lift 0) _) (ha (value.lift 0) _)
  | _ => constructor <;> apply_assumption <;> assumption

theorem Matches.result {f g a b} (hf : Matches f g) (ha : Matches a b) (l : String) :
    Matches (f.subst 0 (Raw.held l a)) (g.subst 0 (Raw.held l b)) :=
  hf.substitute (ha.substitute (.closed l ha) 0) 0

def Raw.develop : Raw → Raw
  | .meet (.opened l f) (.closed k a) =>
      if l = k then f.develop.subst 0 (Raw.held l a.develop)
      else .meet (.opened l f.develop) (.closed k a.develop)
  | .meet (.closed k a) (.opened l f) =>
      if l = k then f.develop.subst 0 (Raw.held l a.develop)
      else .meet (.closed k a.develop) (.opened l f.develop)
  | .meet a b => .meet a.develop b.develop
  | .product a b => .product a.develop b.develop
  | .sum a b => .sum a.develop b.develop
  | .closed l a => .closed l a.develop
  | .opened l a => .opened l a.develop
  | .name n => .name n
  | .zero => .zero
  | .one => .one

private theorem develop_meet {a b c d} (ha : Matches a b) (hc : Matches c d)
    (ab : Matches b a.develop) (cd : Matches d c.develop) :
    Matches (.meet b d) (Raw.meet a c).develop := by
  cases a <;> cases c <;> try exact .meet ab cd
  all_goals
    cases ha
    cases hc
    cases ab
    cases cd
    simp only [Raw.develop]
    split
    · subst_vars
      first | apply Matches.close | apply Matches.exchanged
      all_goals assumption
    · exact .meet (by constructor; assumption) (by constructor; assumption)

theorem Matches.develop {a b} (h : Matches a b) : Matches b a.develop := by
  induction h with
  | meet ha hc ab cd => exact develop_meet ha hc ab cd
  | close l _ _ hf ha | exchanged l _ _ hf ha =>
      simpa only [Raw.develop, ite_true] using hf.result ha l
  | _ => constructor <;> assumption

inductive Steps (r : Raw → Raw → Prop) : Raw → Raw → Prop where
  | refl (t) : Steps r t t
  | step {a b c} : r a b → Steps r b c → Steps r a c

theorem Steps.single {r a b} (h : r a b) : Steps r a b := .step h (.refl _)

theorem Steps.trans {r a b c} (ab : Steps r a b) (bc : Steps r b c) : Steps r a c := by
  induction ab with
  | refl => exact bc
  | step h _ ih => exact .step h (ih bc)

theorem Steps.map {r s a b} (f : Raw → Raw) (hf : ∀ {x y}, r x y → s (f x) (f y))
    (h : Steps r a b) : Steps s (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (hf h) ih

theorem Steps.bind {r s a b} (h : Steps r a b) (f : ∀ {x y}, r x y → Steps s x y) :
    Steps s a b := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact (f h).trans ih

theorem Contracts.matches {a b} (h : Contracts a b) : Matches a b := by
  induction h with
  | close => exact .close _ (.refl _) (.refl _)
  | closeExchanged => exact .exchanged _ (.refl _) (.refl _)
  | _ => constructor <;> first | assumption | exact .refl _

theorem Matches.steps {a b} (h : Matches a b) : Steps Contracts a b := by
  induction h with
  | opened l _ ih => exact ih.map (Raw.opened l) Contracts.inOpened
  | closed l _ ih => exact ih.map (Raw.closed l) Contracts.inClosed
  | sum _ _ hl hr =>
      exact (hl.map (Raw.sum · _) Contracts.inSumLeft).trans
        (hr.map (Raw.sum _) Contracts.inSumRight)
  | product _ _ hl hr =>
      exact (hl.map (Raw.product · _) Contracts.inProductLeft).trans
        (hr.map (Raw.product _) Contracts.inProductRight)
  | meet _ _ hl hr =>
      exact (hl.map (Raw.meet · _) Contracts.inMeetLeft).trans
        (hr.map (Raw.meet _) Contracts.inMeetRight)
  | @close l f g a b _ _ hf ha =>
      have left := hf.map (fun t ↦ Raw.meet (.opened l t) (.closed l a))
        (fun h ↦ Contracts.inMeetLeft (.inOpened h))
      have right := ha.map (fun t ↦ Raw.meet (.opened l g) (.closed l t))
        (fun h ↦ Contracts.inMeetRight (.inClosed h))
      exact (left.trans right).trans (.single .close)
  | @exchanged l f g a b _ _ hf ha =>
      have right := hf.map (fun t ↦ Raw.meet (.closed l a) (.opened l t))
        (fun h ↦ Contracts.inMeetRight (.inOpened h))
      have left := ha.map (fun t ↦ Raw.meet (.closed l t) (.opened l g))
        (fun h ↦ Contracts.inMeetLeft (.inClosed h))
      exact (right.trans left).trans (.single .closeExchanged)
  | _ => exact .refl _

private theorem Matches.strip {a b c} (ab : Matches a b) (ac : Steps Matches a c) :
    ∃ d, Steps Matches b d ∧ Matches c d := by
  induction ac generalizing b with
  | refl => exact ⟨_, .refl _, ab⟩
  | step h _ ih =>
      obtain ⟨d, sl, sr⟩ := ih h.develop
      exact ⟨d, .step ab.develop sl, sr⟩

theorem matching_paths_confluent {t a b} (l : Steps Contracts t a) (r : Steps Contracts t b) :
    ∃ c, Steps Contracts a c ∧ Steps Contracts b c := by
  have join {x y z} (xy : Steps Matches x y) (xz : Steps Matches x z) :
      ∃ c, Steps Matches y c ∧ Steps Matches z c := by
    induction xy generalizing z with
    | refl => exact ⟨_, xz, .refl _⟩
    | step h _ ih =>
        obtain ⟨d, sl, sr⟩ := h.strip xz
        obtain ⟨c, hl, hr⟩ := ih sl
        exact ⟨c, hl, .step sr hr⟩
  obtain ⟨c, hl, hr⟩ :=
    join (l.bind (fun h ↦ .single h.matches)) (r.bind (fun h ↦ .single h.matches))
  exact ⟨c, hl.bind Matches.steps, hr.bind Matches.steps⟩

end Core
