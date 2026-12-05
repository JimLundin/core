import Reference.Rules
import Reference.Confluence

namespace Core

def Raw.Closed (s : Raw) : Prop :=
  (∀ c, s.lift c = s) ∧ (∀ j x, s.subst j x = s)

theorem fill_lift (n : Int) (i : Nat) (t : Raw) :
    ∀ c, (t.lift c).fill i (.lit n) = (t.fill i (.lit n)).lift c := by
  induction t with
  | input a j => intro c; simp only [Raw.lift, Raw.fill]; split <;> rfl
  | fn b ih => intro c; simp [Raw.lift, Raw.fill, ih]
  | fnPair b ih => intro c; simp [Raw.lift, Raw.fill, ih]
  | block f g ihf ihg => intro c; simp [Raw.lift, Raw.fill, ihf, ihg]
  | app f v ihf ihv => intro c; simp [Raw.lift, Raw.fill, ihf, ihv]
  | pair u v ihu ihv => intro c; simp [Raw.lift, Raw.fill, ihu, ihv]
  | define v b ihv ihb => intro c; simp [Raw.lift, Raw.fill, ihv, ihb]
  | orElse a b iha ihb => intro c; simp [Raw.lift, Raw.fill, iha, ihb]
  | name m => intro c; by_cases h : m < c <;> simp [Raw.lift, Raw.fill, h]
  | _ => intro c; rfl

theorem fill_subst (n : Int) (i : Nat) (t : Raw) :
    ∀ j u, (t.subst j u).fill i (.lit n) = (t.fill i (.lit n)).subst j (u.fill i (.lit n)) := by
  induction t with
  | input a k => intro j u; simp only [Raw.subst, Raw.fill]; split <;> rfl
  | fn b ih => intro j u; simp [Raw.subst, Raw.fill, ih, fill_lift]
  | fnPair b ih => intro j u; simp [Raw.subst, Raw.fill, ih, fill_lift]
  | block f g ihf ihg => intro j u; simp [Raw.subst, Raw.fill, ihf, ihg]
  | app f v ihf ihv => intro j u; simp [Raw.subst, Raw.fill, ihf, ihv]
  | pair p q ihp ihq => intro j u; simp [Raw.subst, Raw.fill, ihp, ihq]
  | define v b ihv ihb => intro j u; simp [Raw.subst, Raw.fill, ihv, ihb, fill_lift]
  | orElse a b iha ihb => intro j u; simp [Raw.subst, Raw.fill, iha, ihb]
  | name m =>
      intro j u
      by_cases h1 : m = j <;> by_cases h2 : m > j <;> simp [Raw.subst, Raw.fill, h1, h2]
  | _ => intro j u; rfl

theorem isValue_fill (n : Int) (i : Nat) (t : Raw) : (t.fill i (.lit n)).isValue = t.isValue := by
  induction t with
  | input a j => simp only [Raw.fill]; split <;> rfl
  | app f v _ ihv =>
      cases f <;> simp_all [Raw.fill, Raw.isValue]
      split <;> rfl
  | pair u v ihu ihv => simp [Raw.fill, Raw.isValue, ihu, ihv]
  | define v b ihv ihb => simp [Raw.fill, Raw.isValue, ihv, ihb]
  | _ => rfl

theorem waits_fill (n : Int) (i : Nat) (t : Raw) : (t.fill i (.lit n)).waits = t.waits := by
  induction t with
  | input a j => simp only [Raw.fill]; split <;> rfl
  | app f v _ ihv =>
      cases f <;> simp_all [Raw.fill, Raw.waits]
      split <;> rfl
  | pair u v ihu ihv => simp [Raw.fill, Raw.waits, ihu, ihv]
  | _ => rfl

theorem top_fill (n : Int) (i : Nat) (t : Raw) : (t.fill i (.lit n)).top = t.top := by
  induction t with
  | input a j => simp only [Raw.fill]; split <;> rfl
  | app f v ihf ihv => simp [Raw.fill, Raw.top, ihf, ihv]
  | pair u v ihu ihv => simp [Raw.fill, Raw.top, ihu, ihv]
  | _ => rfl

theorem hd_fill (n : Int) (i : Nat) (t : Raw) : (t.fill i (.lit n)).hd = t.hd := by
  cases t
  case input a j => simp only [Raw.fill]; split <;> rfl
  all_goals rfl

theorem const_fill {r : Raw} (h : r.isConst = true) (i : Nat) (s : Raw) : r.fill i s = r := by
  induction r <;> simp_all [Raw.isConst, Raw.fill]

theorem val_fill (n : Int) (i : Nat) (t : Raw) :
    (t.fill i (.lit n)).val = t.val ∨ (t.val = .input ∧ (t.fill i (.lit n)).val = .int n) := by
  cases t
  case input a j => simp only [Raw.fill]; split <;> simp [Raw.val]
  all_goals exact .inl rfl

theorem eval_fill {o : Op} {a a' b b' : Val} {m : Int} {r : Raw}
    (ha : a' = a ∨ (a = .input ∧ a' = .int m)) (hb : b' = b ∨ (b = .input ∧ b' = .int m))
    (h : o.eval (.two a b) = some r) : o.eval (.two a' b') = some r := by
  rcases ha with rfl | ⟨rfl, rfl⟩ <;> rcases hb with rfl | ⟨rfl, rfl⟩
  · exact h
  · cases a' <;> cases o <;> simp_all [Op.eval, Val.intLike, Op.onInts, Op.ints]
  · cases b' <;> cases o <;> simp_all [Op.eval, Val.intLike, Op.onInts, Op.ints]
  · cases o <;> simp_all [Op.eval, Val.intLike, Op.onInts, Op.ints]

theorem eval_view_fill (n : Int) (i : Nat) (v : Raw) {o : Op} {r : Raw}
    (h : o.eval v.view = some r) : o.eval (v.fill i (.lit n)).view = some r := by
  cases v
  case pair u w =>
    simp only [Raw.fill, Raw.view] at h ⊢
    exact eval_fill (val_fill n i u) (val_fill n i w) h
  case input a j => simp only [Raw.fill]; split <;> simp_all [Raw.view, Raw.val, Op.eval]
  all_goals exact h

theorem apply_fill (n : Int) (i : Nat) (f v r : Raw) (h : Raw.apply f v = some r) :
    Raw.apply (f.fill i (.lit n)) (v.fill i (.lit n)) = some (r.fill i (.lit n)) := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 => simp [Raw.apply, Raw.fill, fill_subst]
  case h_2 => simp [Raw.apply, Raw.fill, fill_subst, fill_lift]
  case h_5 =>
    obtain ⟨hw, he⟩ := op_result h
    simp [Raw.apply, Raw.fill, waits_fill, hw, eval_view_fill n i _ he,
      const_fill (eval_const he)]
  case h_7 => simp only [Raw.fill]; split <;> rfl
  case h_14 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) hw
      (hd_fill n i f) (top_fill n i v)
  all_goals simp [Raw.apply, Raw.fill]

theorem par_fill (n : Int) (i : Nat) {t t' : Raw} (h : Par t t') :
    Par (t.fill i (.lit n)) (t'.fill i (.lit n)) := by
  induction h with
  | fn _ ih => exact .fn ih
  | fnPair _ ih => exact .fnPair ih
  | block _ _ ihf ihg => exact .block ihf ihg
  | pair _ _ ihu ihv => exact .pair ihu ihv
  | app _ _ ihf ihv => exact .app ihf ihv
  | define _ _ ihv ihb => exact .define ihv ihb
  | orElse _ _ iha ihb => exact .orElse iha ihb
  | apply hf hv _ _ ha ihf ihv =>
      exact .apply (by rw [isValue_fill]; exact hf) (by rw [isValue_fill]; exact hv) ihf ihv
        (apply_fill n i _ _ _ ha)
  | failFn => exact .failFn
  | failArg => exact .failArg
  | failLeft => exact .failLeft
  | failRight => exact .failRight
  | otherwise _ ih => exact .otherwise ih
  | settled ha _ ih => exact .settled (by rw [isValue_fill]; exact ha) ih
  | unfold hv _ _ ihv ihb =>
      rw [fill_subst]
      exact .unfold (by rw [isValue_fill]; exact hv) ihv ihb
  | _ => exact par_refl _

theorem red_fill (n : Int) (i : Nat) {t t' : Raw} (h : Red t t') :
    Reds (t.fill i (.lit n)) (t'.fill i (.lit n)) :=
  par_reds (par_fill n i (red_par h))

theorem reds_fill (n : Int) (i : Nat) {t t' : Raw} (h : Reds t t') :
    Reds (t.fill i (.lit n)) (t'.fill i (.lit n)) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact (red_fill n i r).trans ih

theorem run_reds (n : Nat) : ∀ t, Reds t (t.run n) := by
  induction n with
  | zero => intro t; exact .refl _
  | succ n ih =>
      intro t
      simp only [Raw.run]
      cases hs : t.step with
      | none => exact .refl _
      | some t' => exact .step (step_sound t t' hs) (ih t')

theorem staging (t : Raw) (v : Int) (n m k : Nat) :
    ∃ c, Reds (((t.run n).supply (.lit v)).run m) c ∧ Reds ((t.supply (.lit v)).run k) c := by
  have h1 : Reds (t.supply (.lit v)) (((t.run n).supply (.lit v)).run m) :=
    (reds_fill v 0 (run_reds n t)).trans (run_reds m _)
  exact confluence h1 (run_reds k _)

def Raw.Normal (t : Raw) : Prop := ∀ t', Red t t' → False

theorem reds_normal {a b : Raw} (h : Reds a b) (ha : a.Normal) : b = a := by
  cases h with
  | refl => rfl
  | step r _ => exact absurd r (ha _)

theorem staging_normal (t : Raw) (v : Int) (n m k : Nat)
    (h1 : (((t.run n).supply (.lit v)).run m).Normal) (h2 : ((t.supply (.lit v)).run k).Normal) :
    ((t.run n).supply (.lit v)).run m = (t.supply (.lit v)).run k := by
  obtain ⟨c, hc1, hc2⟩ := staging t v n m k
  rw [← reds_normal hc1 h1, ← reds_normal hc2 h2]

def Raw.isData : Raw → Bool
  | .lit _ => true
  | .str _ => true
  | .unit => true
  | .pair u v => u.isData && v.isData
  | .app .first v => v.isData
  | .app .second v => v.isData
  | _ => false

theorem data_normal (t : Raw) (h : t.isData = true) : t.Normal := by
  induction t with
  | pair u v ihu ihv =>
      intro t' r
      simp only [Raw.isData, Bool.and_eq_true] at h
      cases r with
      | failLeft => simp [Raw.isData] at h
      | failRight => simp [Raw.isData] at h
      | inPairLeft r => exact ihu h.1 _ r
      | inPairRight r => exact ihv h.2 _ r
  | app f v ihf ihv =>
      intro t' r
      cases f <;> simp [Raw.isData] at h
      all_goals cases r with
        | apply _ _ ha => simp [Raw.apply] at ha
        | failArg => simp [Raw.isData] at h
        | inAppFn r => cases r
        | inAppArg r => exact ihv h _ r
  | _ => intro t' r; first | cases r; done | simp [Raw.isData] at h

theorem staging_data (t : Raw) (v : Int) (n m k : Nat)
    (h1 : (((t.run n).supply (.lit v)).run m).isData = true)
    (h2 : ((t.supply (.lit v)).run k).isData = true) :
    ((t.run n).supply (.lit v)).run m = (t.supply (.lit v)).run k :=
  staging_normal t v n m k (data_normal _ h1) (data_normal _ h2)

end Core
