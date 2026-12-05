import Reference.Reduce
import Reference.Subst

namespace Core

theorem isValue_lift (t : Raw) : ∀ c, (t.lift c).isValue = t.isValue := by
  induction t with
  | app f v ihf ihv => intro c; cases f <;> simp only [Raw.lift] <;> (try split) <;> simp_all [Raw.isValue]
  | pair u v ihu ihv => intro c; simp_all [Raw.lift, Raw.isValue]
  | define v b ihv ihb => intro c; simp_all [Raw.lift, Raw.isValue]
  | name n => intro c; simp only [Raw.lift]; split <;> rfl
  | _ => intro c; simp_all [Raw.lift, Raw.isValue]

theorem waits_lift (t : Raw) : ∀ c, (t.lift c).waits = t.waits := by
  induction t with
  | app f v ihf ihv => intro c; cases f <;> simp only [Raw.lift] <;> (try split) <;> simp_all [Raw.waits]
  | pair u v ihu ihv => intro c; simp_all [Raw.lift, Raw.waits]
  | name n => intro c; simp only [Raw.lift]; split <;> rfl
  | _ => intro c; simp_all [Raw.lift, Raw.waits]

theorem isValue_subst (t : Raw) : ∀ j s, t.isValue = true → s.isValue = true →
    (t.subst j s).isValue = true := by
  induction t with
  | app f v ihf ihv =>
      intro j s ht hs; cases f <;> simp_all [Raw.subst, Raw.isValue]
  | pair u v ihu ihv => intro j s ht hs; simp_all [Raw.subst, Raw.isValue]
  | define v b ihv ihb =>
      intro j s ht hs
      simp only [Raw.subst, Raw.isValue, Bool.and_eq_true] at ht ⊢
      exact ⟨ihv _ _ ht.1 (by rw [isValue_lift]; exact hs), ihb _ _ ht.2 (by rw [isValue_lift]; exact hs)⟩
  | name n => intro j s ht hs; simp only [Raw.subst]; repeat' split
              all_goals first | exact hs | rfl
  | _ => intro j s ht hs; simp_all [Raw.subst, Raw.isValue]

theorem waits_subst (t : Raw) : ∀ j s, t.isValue = true → t.waits = false →
    (t.subst j s).waits = false := by
  induction t with
  | app f v ihf ihv => intro j s hv ht; cases f <;> simp_all [Raw.subst, Raw.waits, Raw.isValue]
  | pair u v ihu ihv => intro j s hv ht; simp_all [Raw.subst, Raw.waits, Raw.isValue]
  | name n => intro j s hv ht; simp [Raw.waits] at ht
  | _ => intro j s hv ht; simp_all [Raw.subst, Raw.waits]

def Raw.top : Raw → Raw
  | .pair u v => .pair u.top v.top
  | .app f v => .app f.top v.top
  | .fn _ => .fn .unit
  | .fnPair _ => .fnPair .unit
  | .block _ _ => .block .unit .unit
  | .define _ _ => .define .unit .unit
  | .orElse _ _ => .orElse .unit .unit
  | .name _ => .name 0
  | .lit _ => .lit 0
  | .input _ _ => .lit 0
  | t => t

def Raw.hd : Raw → Raw
  | .pair _ _ => .pair .unit .unit
  | .app _ _ => .app .unit .unit
  | .fn _ => .fn .unit
  | .fnPair _ => .fnPair .unit
  | .block _ _ => .block .unit .unit
  | .define _ _ => .define .unit .unit
  | .orElse _ _ => .orElse .unit .unit
  | .name _ => .name 0
  | .lit _ => .lit 0
  | .input _ _ => .lit 0
  | t => t

theorem top_eq_lit {t : Raw} (h : t.top = .lit 0) :
    (∃ n, t = .lit n) ∨ ∃ a i, t = .input a i := by
  cases t <;> simp [Raw.top] at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

theorem top_eq_str {t : Raw} {s : String} (h : t.top = .str s) : t = .str s := by
  cases t <;> simp_all [Raw.top]

theorem top_eq_unit {t : Raw} (h : t.top = .unit) : t = .unit := by
  cases t <;> simp_all [Raw.top]

theorem top_eq_first {t : Raw} (h : t.top = .first) : t = .first := by
  cases t <;> simp_all [Raw.top]

theorem top_eq_second {t : Raw} (h : t.top = .second) : t = .second := by
  cases t <;> simp_all [Raw.top]

theorem top_eq_pair {t u w : Raw} (h : t.top = .pair u w) :
    ∃ u' w', t = .pair u' w' ∧ u'.top = u ∧ w'.top = w := by
  cases t <;> simp [Raw.top] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem top_eq_app {t u w : Raw} (h : t.top = .app u w) :
    ∃ u' w', t = .app u' w' ∧ u'.top = u ∧ w'.top = w := by
  cases t <;> simp [Raw.top] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem waits_top (t : Raw) : t.top.waits = t.waits := by
  induction t with
  | app f v ihf ihv => cases f <;> simp_all [Raw.top, Raw.waits]
  | pair u v ihu ihv => simp_all [Raw.top, Raw.waits]
  | _ => simp [Raw.top, Raw.waits]

theorem apply_catch {f v f' v' : Raw}
    (h1 : ∀ b, f = .fn b → False) (h2 : f = .first → False) (h3 : f = .second → False)
    (h4 : ∀ n, f = .name n → False) (h5 : ∀ a b, f = .define a b → False)
    (h6 : ∀ b u w, f = .fnPair b → v = .pair u w → False)
    (h7 : ∀ g a u, f = .block g a → v = .app .first u → False)
    (h8 : ∀ a g u, f = .block a g → v = .app .second u → False)
    (h9 : ∀ o, f = .op o → False)
    (h10 : ∀ n : Int, f = .int → v = .lit n → False)
    (h11 : ∀ i, f = .int → v = .input .int i → False)
    (h12 : ∀ s, f = .text → v = .str s → False)
    (h13 : f = .unitMap → v = .unit → False)
    (hw : v.waits = false) (hf : f'.hd = f.hd) (hv : v'.top = v.top) :
    Raw.apply f' v' = some .fail := by
  have hw' : v'.waits = false := by rw [← waits_top, hv, waits_top, hw]
  unfold Raw.apply
  split
  case h_14 => simp [hw']
  all_goals exfalso
  all_goals (try simp only [Raw.top] at hv)
  all_goals (cases f <;> simp [Raw.hd] at hf)
  case h_1.fn => exact h1 _ rfl
  case h_2.fnPair =>
    obtain ⟨u, w, rfl, -, -⟩ := top_eq_pair hv.symm
    exact h6 _ _ _ rfl rfl
  case h_3.block =>
    obtain ⟨g, u, rfl, hg, -⟩ := top_eq_app hv.symm
    cases top_eq_first hg
    exact h7 _ _ _ rfl rfl
  case h_4.block =>
    obtain ⟨g, u, rfl, hg, -⟩ := top_eq_app hv.symm
    cases top_eq_second hg
    exact h8 _ _ _ rfl rfl
  case h_5.op => subst hf; exact h9 _ rfl
  case h_6.int | h_7.int =>
    rcases top_eq_lit hv.symm with ⟨n, rfl⟩ | ⟨a, i, rfl⟩
    · exact h10 _ rfl rfl
    · cases a; exact h11 i rfl rfl
  case h_8.text => cases top_eq_str hv.symm; exact h12 _ rfl rfl
  case h_9.unitMap => cases top_eq_unit hv.symm; exact h13 rfl rfl
  case h_10.first => exact h2 rfl
  case h_11.second => exact h3 rfl
  case h_12.name => exact h4 _ rfl
  case h_13.define => exact h5 _ _ rfl

def Raw.isConst : Raw → Bool
  | .lit _ => true
  | .str _ => true
  | .fail => true
  | .pair u v => u.isConst && v.isConst
  | _ => false

theorem ints_const (o : Op) (a b : Int) : (o.ints a b).isConst = true := by
  cases o <;> simp only [Op.ints] <;> (try split) <;> rfl

theorem texts_const (o : Op) (a b : String) : (o.texts a b).isConst = true := by
  cases o <;> simp only [Op.texts] <;> (try split) <;> rfl

theorem text_const (o : Op) (s : String) : (o.text s).isConst = true := by
  cases o <;> simp only [Op.text] <;> (try split) <;> rfl

theorem eval_const {o : Op} {w : View} {r : Raw} (h : o.eval w = some r) : r.isConst = true := by
  unfold Op.eval at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals first | rfl | exact ints_const _ _ _ | exact texts_const _ _ _ | exact text_const _ _

theorem const_lift {r : Raw} (h : r.isConst = true) (c : Nat) : r.lift c = r := by
  induction r <;> simp_all [Raw.isConst, Raw.lift]

theorem const_subst {r : Raw} (h : r.isConst = true) (j : Nat) (s : Raw) : r.subst j s = r := by
  induction r <;> simp_all [Raw.isConst, Raw.subst]

theorem val_lift (t : Raw) (c : Nat) : (t.lift c).val = t.val := by
  cases t
  case name n => simp only [Raw.lift]; split <;> rfl
  all_goals rfl

theorem view_lift (t : Raw) (c : Nat) : (t.lift c).view = t.view := by
  cases t
  case name n => simp only [Raw.lift]; split <;> rfl
  case pair u w => simp [Raw.lift, Raw.view, val_lift]
  all_goals rfl

theorem val_subst (t : Raw) (j : Nat) (s : Raw) (h : t.waits = false) :
    (t.subst j s).val = t.val := by
  cases t
  case name n => simp [Raw.waits] at h
  all_goals rfl

theorem view_subst (t : Raw) (j : Nat) (s : Raw) (h : t.waits = false) :
    (t.subst j s).view = t.view := by
  cases t
  case name n => simp [Raw.waits] at h
  case pair u w =>
    simp only [Raw.waits, Bool.or_eq_false_iff] at h
    simp [Raw.subst, Raw.view, val_subst _ _ _ h.1, val_subst _ _ _ h.2]
  all_goals rfl

theorem hd_lift (t : Raw) (c : Nat) : (t.lift c).hd = t.hd := by
  cases t
  case name n => simp only [Raw.lift]; split <;> rfl
  all_goals rfl

theorem top_lift (t : Raw) : ∀ c, (t.lift c).top = t.top := by
  induction t with
  | name n => intro c; simp only [Raw.lift]; split <;> rfl
  | pair u v ihu ihv => intro c; simp [Raw.lift, Raw.top, ihu, ihv]
  | app f v ihf ihv => intro c; simp [Raw.lift, Raw.top, ihf, ihv]
  | _ => intro c; rfl

theorem hd_subst (t : Raw) (j : Nat) (s : Raw) (h : ∀ n, t = .name n → False) :
    (t.subst j s).hd = t.hd := by
  cases t <;> first | exact absurd rfl (h _) | rfl

theorem top_subst (t : Raw) : ∀ j s, t.isValue = true → t.waits = false →
    (t.subst j s).top = t.top := by
  induction t with
  | name n => intro j s hv hw; simp [Raw.waits] at hw
  | pair u v ihu ihv =>
      intro j s hv hw
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      simp [Raw.subst, Raw.top, ihu j s hv.1 hw.1, ihv j s hv.2 hw.2]
  | app f v ihf ihv =>
      intro j s hv hw
      cases f <;> simp_all [Raw.subst, Raw.top, Raw.isValue, Raw.waits]
  | _ => intro j s hv hw; rfl

theorem catch_result {v r : Raw}
    (h : (if v.waits = true then none else some Raw.fail) = some r) :
    r = .fail ∧ v.waits = false := by
  cases hw : v.waits <;> simp_all

theorem op_result {v r : Raw} {o : Op}
    (h : (if v.waits = true then none else o.eval v.view) = some r) :
    v.waits = false ∧ o.eval v.view = some r := by
  cases hw : v.waits <;> simp_all

theorem apply_lift (f v r : Raw) (c : Nat) (h : Raw.apply f v = some r) :
    Raw.apply (f.lift c) (v.lift c) = some (r.lift c) := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 => simp [Raw.apply, Raw.lift, lift_subst_hi _ 0 c _ (Nat.zero_le _)]
  case h_2 =>
    simp [Raw.apply, Raw.lift, lift_subst_hi _ 0 c _ (Nat.zero_le _),
      lift_subst_hi _ 0 (c + 1) _ (Nat.zero_le _), lift_lift _ 0 c (Nat.zero_le _)]
  case h_5 =>
    obtain ⟨hw, he⟩ := op_result h
    simp [Raw.apply, Raw.lift, waits_lift, view_lift, hw, he, const_lift (eval_const he)]
  case h_14 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) hw
      (hd_lift _ _) (top_lift _ _)
  all_goals simp [Raw.apply, Raw.lift]

theorem apply_subst (f v r : Raw) (j : Nat) (s : Raw) (hv : v.isValue = true)
    (h : Raw.apply f v = some r) :
    Raw.apply (f.subst j s) (v.subst j s) = some (r.subst j s) := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 => simp [Raw.apply, Raw.subst, subst_subst _ 0 j _ _ (Nat.zero_le _)]
  case h_2 =>
    simp [Raw.apply, Raw.subst, subst_subst _ 0 j _ _ (Nat.zero_le _),
      subst_subst _ 0 (j + 1) _ _ (Nat.zero_le _), lift_subst_lo _ 0 j _ (Nat.zero_le _)]
  case h_5 =>
    obtain ⟨hw, he⟩ := op_result h
    simp [Raw.apply, Raw.subst, waits_subst _ _ _ hv hw, view_subst _ _ _ hw, he,
      const_subst (eval_const he)]
  case h_14 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) hw
      (hd_subst _ _ _ (by assumption)) (top_subst _ _ _ hv hw)
  all_goals simp [Raw.apply, Raw.subst]

inductive Par : Raw → Raw → Prop where
  | name (n : Nat) : Par (.name n) (.name n)
  | noArms : Par .noArms .noArms
  | unit : Par .unit .unit
  | first : Par .first .first
  | second : Par .second .second
  | fail : Par .fail .fail
  | lit (n : Int) : Par (.lit n) (.lit n)
  | str (s : String) : Par (.str s) (.str s)
  | int : Par .int .int
  | text : Par .text .text
  | unitMap : Par .unitMap .unitMap
  | op (o : Op) : Par (.op o) (.op o)
  | input (a : Atom) (i : Nat) : Par (.input a i) (.input a i)
  | fn {b b' : Raw} : Par b b' → Par (.fn b) (.fn b')
  | fnPair {b b' : Raw} : Par b b' → Par (.fnPair b) (.fnPair b')
  | block {f f' g g' : Raw} : Par f f' → Par g g' → Par (.block f g) (.block f' g')
  | pair {u u' v v' : Raw} : Par u u' → Par v v' → Par (.pair u v) (.pair u' v')
  | app {f f' v v' : Raw} : Par f f' → Par v v' → Par (.app f v) (.app f' v')
  | define {v v' b b' : Raw} : Par v v' → Par b b' → Par (.define v b) (.define v' b')
  | orElse {a a' b b' : Raw} : Par a a' → Par b b' → Par (.orElse a b) (.orElse a' b')
  | apply {f f' v v' r : Raw} : f.isValue = true → v.isValue = true → Par f f' → Par v v' →
      Raw.apply f' v' = some r → Par (.app f v) r
  | failFn {v : Raw} : Par (.app .fail v) .fail
  | failArg {f : Raw} : Par (.app f .fail) .fail
  | failLeft {v : Raw} : Par (.pair .fail v) .fail
  | failRight {u : Raw} : Par (.pair u .fail) .fail
  | otherwise {b b' : Raw} : Par b b' → Par (.orElse .fail b) b'
  | settled {a a' b : Raw} : a.isValue = true → Par a a' → Par (.orElse a b) a'
  | unfold {v v' b b' : Raw} : v.isValue = true → Par v v' → Par b b' →
      Par (.define v b) (b'.subst 0 (.define v' v'))

theorem par_refl (t : Raw) : Par t t := by
  induction t with
  | name n => exact .name n
  | fn b ih => exact .fn ih
  | fnPair b ih => exact .fnPair ih
  | block f g ihf ihg => exact .block ihf ihg
  | noArms => exact .noArms
  | app f v ihf ihv => exact .app ihf ihv
  | pair u v ihu ihv => exact .pair ihu ihv
  | unit => exact .unit
  | first => exact .first
  | second => exact .second
  | define v b ihv ihb => exact .define ihv ihb
  | fail => exact .fail
  | orElse a b iha ihb => exact .orElse iha ihb
  | lit n => exact .lit n
  | str s => exact .str s
  | int => exact .int
  | text => exact .text
  | unitMap => exact .unitMap
  | op o => exact .op o
  | input a i => exact .input a i

theorem par_fail {t : Raw} (h : Par .fail t) : t = .fail := by cases h; rfl

theorem par_first {t : Raw} (h : Par .first t) : t = .first := by cases h; rfl

theorem par_second {t : Raw} (h : Par .second t) : t = .second := by cases h; rfl

theorem isValue_app {f v : Raw} (h : (Raw.app f v).isValue = true) :
    (f = .first ∨ f = .second) ∧ v.isValue = true := by
  cases f <;> simp_all [Raw.isValue]

theorem fail_not_value : Raw.isValue .fail = false := rfl

theorem par_value {t t' : Raw} (h : Par t t') : t.isValue = true → t'.isValue = true := by
  induction h with
  | apply _ _ hf _ ha =>
      intro hv
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | app hf _ _ ihv =>
      intro hv
      obtain ⟨hfs, hvv⟩ := isValue_app hv
      rcases hfs with rfl | rfl
      · cases par_first hf; simp [Raw.isValue, ihv hvv]
      · cases par_second hf; simp [Raw.isValue, ihv hvv]
  | pair _ _ ihu ihv =>
      intro hv; simp only [Raw.isValue, Bool.and_eq_true] at hv ⊢; exact ⟨ihu hv.1, ihv hv.2⟩
  | define _ _ ihv ihb =>
      intro hv; simp only [Raw.isValue, Bool.and_eq_true] at hv ⊢; exact ⟨ihv hv.1, ihb hv.2⟩
  | unfold _ _ _ ihv ihb =>
      intro hv
      simp only [Raw.isValue, Bool.and_eq_true] at hv
      apply isValue_subst _ _ _ (ihb hv.2)
      simp [Raw.isValue, ihv hv.1]
  | failFn => intro hv; simp [Raw.isValue] at hv
  | failArg => intro hv; have := (isValue_app hv).2; simp [Raw.isValue] at this
  | failLeft => intro hv; simp [Raw.isValue] at hv
  | failRight => intro hv; simp [Raw.isValue] at hv
  | otherwise => intro hv; simp [Raw.isValue] at hv
  | settled => intro hv; simp [Raw.isValue] at hv
  | orElse => intro hv; simp [Raw.isValue] at hv
  | _ => intro hv; simp_all [Raw.isValue]

theorem par_lift {t t' : Raw} (h : Par t t') : ∀ c, Par (t.lift c) (t'.lift c) := by
  induction h with
  | name n => intro c; simp only [Raw.lift]; split <;> exact .name _
  | fn _ ih => intro c; exact .fn (ih _)
  | fnPair _ ih => intro c; exact .fnPair (ih _)
  | block _ _ ihf ihg => intro c; exact .block (ihf _) (ihg _)
  | pair _ _ ihu ihv => intro c; exact .pair (ihu _) (ihv _)
  | app _ _ ihf ihv => intro c; exact .app (ihf _) (ihv _)
  | define _ _ ihv ihb => intro c; exact .define (ihv _) (ihb _)
  | orElse _ _ iha ihb => intro c; exact .orElse (iha _) (ihb _)
  | apply hf hv _ _ ha ihf ihv =>
      intro c
      exact .apply (by rw [isValue_lift]; exact hf) (by rw [isValue_lift]; exact hv)
        (ihf c) (ihv c) (apply_lift _ _ _ c ha)
  | failFn => intro c; exact .failFn
  | failArg => intro c; exact .failArg
  | failLeft => intro c; exact .failLeft
  | failRight => intro c; exact .failRight
  | otherwise _ ih => intro c; exact .otherwise (ih c)
  | settled ha _ ih => intro c; exact .settled (by rw [isValue_lift]; exact ha) (ih c)
  | unfold hv _ _ ihv ihb =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .unfold (by rw [isValue_lift]; exact hv) (ihv _) (ihb _)
  | _ => intro c; exact par_refl _

theorem par_subst {t t' : Raw} (h : Par t t') : ∀ j s s', s.isValue = true → Par s s' →
    Par (t.subst j s) (t'.subst j s') := by
  induction h with
  | name n =>
      intro j s s' hs hp
      simp only [Raw.subst]
      split
      · exact hp
      · split <;> exact .name _
  | fn _ ih =>
      intro j s s' hs hp
      exact .fn (ih _ _ _ (by rw [isValue_lift]; exact hs) (par_lift hp 0))
  | fnPair _ ih =>
      intro j s s' hs hp
      exact .fnPair (ih _ _ _ (by rw [isValue_lift, isValue_lift]; exact hs)
        (par_lift (par_lift hp 0) 0))
  | block _ _ ihf ihg => intro j s s' hs hp; exact .block (ihf j s s' hs hp) (ihg j s s' hs hp)
  | pair _ _ ihu ihv => intro j s s' hs hp; exact .pair (ihu j s s' hs hp) (ihv j s s' hs hp)
  | app _ _ ihf ihv => intro j s s' hs hp; exact .app (ihf j s s' hs hp) (ihv j s s' hs hp)
  | define _ _ ihv ihb =>
      intro j s s' hs hp
      have hs0 : (s.lift 0).isValue = true := by rw [isValue_lift]; exact hs
      exact .define (ihv _ _ _ hs0 (par_lift hp 0)) (ihb _ _ _ hs0 (par_lift hp 0))
  | orElse _ _ iha ihb => intro j s s' hs hp; exact .orElse (iha j s s' hs hp) (ihb j s s' hs hp)
  | apply hf hv pf pv ha ihf ihv =>
      intro j s s' hs hp
      exact .apply (isValue_subst _ _ _ hf hs) (isValue_subst _ _ _ hv hs)
        (ihf j s s' hs hp) (ihv j s s' hs hp)
        (apply_subst _ _ _ j s' (par_value pv hv) ha)
  | failFn => intro j s s' hs hp; exact .failFn
  | failArg => intro j s s' hs hp; exact .failArg
  | failLeft => intro j s s' hs hp; exact .failLeft
  | failRight => intro j s s' hs hp; exact .failRight
  | otherwise _ ih => intro j s s' hs hp; exact .otherwise (ih j s s' hs hp)
  | settled ha _ ih =>
      intro j s s' hs hp; exact .settled (isValue_subst _ _ _ ha hs) (ih j s s' hs hp)
  | unfold hv _ _ ihv ihb =>
      intro j s s' hs hp
      have hs0 : (s.lift 0).isValue = true := by rw [isValue_lift]; exact hs
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .unfold (isValue_subst _ _ _ hv hs0) (ihv _ _ _ hs0 (par_lift hp 0))
        (ihb _ _ _ hs0 (par_lift hp 0))
  | _ => intro j s s' hs hp; exact par_refl _

theorem par_hd {f f' : Raw} (h : Par f f') (hv : f.isValue = true)
    (hd : ∀ a b, f = .define a b → False) : f'.hd = f.hd := by
  cases h with
  | apply _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | unfold => exact absurd rfl (hd _ _)
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => first | rfl | simp [Raw.isValue] at hv

theorem par_top {v v' : Raw} (h : Par v v') : v.isValue = true → v.waits = false →
    v'.top = v.top := by
  induction h with
  | apply _ _ hf _ ha =>
      intro hv _
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | app hf _ _ ihv =>
      intro hv hw
      obtain ⟨hfs, hvv⟩ := isValue_app hv
      rcases hfs with rfl | rfl
      · cases par_first hf; simp_all [Raw.top, Raw.waits]
      · cases par_second hf; simp_all [Raw.top, Raw.waits]
  | pair _ _ ihu ihv =>
      intro hv hw
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      simp [Raw.top, ihu hv.1 hw.1, ihv hv.2 hw.2]
  | unfold => intro _ hw; simp [Raw.waits] at hw
  | failArg => intro hv; have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => intro hv _; first | rfl | simp [Raw.isValue] at hv

theorem par_val {t t' : Raw} (h : Par t t') (hv : t.isValue = true) (hw : t.waits = false) :
    t'.val = t.val := by
  cases h with
  | apply _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | unfold => simp [Raw.waits] at hw
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => first | rfl | simp [Raw.isValue] at hv

theorem par_view {t t' : Raw} (h : Par t t') (hv : t.isValue = true) (hw : t.waits = false) :
    t'.view = t.view := by
  cases h with
  | pair pu pw =>
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      simp [Raw.view, par_val pu hv.1 hw.1, par_val pw hv.2 hw.2]
  | apply _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | unfold => simp [Raw.waits] at hw
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => first | rfl | simp [Raw.isValue] at hv

theorem par_apply {f v f' v' r : Raw} (hf : f.isValue = true) (hv : v.isValue = true)
    (pf : Par f f') (pv : Par v v') (h : Raw.apply f v = some r) :
    ∃ r', Raw.apply f' v' = some r' ∧ Par r r' := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 =>
    cases pf with
    | fn pb => exact ⟨_, rfl, par_subst pb 0 _ _ hv pv⟩
  case h_2 u w =>
    simp only [Raw.isValue, Bool.and_eq_true] at hv
    cases pf with
    | fnPair pb =>
      cases pv with
      | pair pu pw =>
        exact ⟨_, rfl, par_subst (par_subst pb 0 _ _ (by rw [isValue_lift]; exact hv.2)
          (par_lift pw 0)) 0 _ _ hv.1 pu⟩
      | failLeft => simp [Raw.isValue] at hv
      | failRight => simp [Raw.isValue] at hv
  case h_3 =>
    cases pf with
    | block pf pg =>
      cases pv with
      | app p1 pu => cases par_first p1; exact ⟨_, rfl, .app pf pu⟩
      | apply _ _ p1 _ ha => cases par_first p1; simp [Raw.apply] at ha
      | failArg => simp [Raw.isValue] at hv
  case h_4 =>
    cases pf with
    | block pf pg =>
      cases pv with
      | app p1 pu => cases par_second p1; exact ⟨_, rfl, .app pg pu⟩
      | apply _ _ p1 _ ha => cases par_second p1; simp [Raw.apply] at ha
      | failArg => simp [Raw.isValue] at hv
  case h_14 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    refine ⟨_, apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) hw
      (par_hd pf hf (by assumption)) (par_top pv hv hw), .fail⟩
  case h_5 =>
    obtain ⟨hw, he⟩ := op_result h
    cases pf
    have hw' : v'.waits = false := by rw [← waits_top, par_top pv hv hw, waits_top, hw]
    exact ⟨_, by simp [Raw.apply, hw', par_view pv hv hw, he], par_refl _⟩
  case h_6 | h_7 | h_8 | h_9 => cases pf; cases pv; exact ⟨_, rfl, par_refl _⟩

def Raw.dev : Raw → Raw
  | .fn b => .fn b.dev
  | .fnPair b => .fnPair b.dev
  | .block f g => .block f.dev g.dev
  | .pair u v => if u = .fail ∨ v = .fail then .fail else .pair u.dev v.dev
  | .app f v =>
      if f = .fail ∨ v = .fail then .fail
      else if f.isValue && v.isValue then (Raw.apply f.dev v.dev).getD (.app f.dev v.dev)
      else .app f.dev v.dev
  | .define v b => if v.isValue then b.dev.subst 0 (.define v.dev v.dev) else .define v.dev b.dev
  | .orElse a b => if a = .fail then b.dev else if a.isValue then a.dev else .orElse a.dev b.dev
  | t => t

theorem value_ne_fail {t : Raw} (h : t.isValue = true) : t ≠ .fail := by
  rintro rfl; simp [Raw.isValue] at h

theorem par_dev {t t' : Raw} (h : Par t t') : Par t' t.dev := by
  induction h with
  | fn _ ih => exact .fn ih
  | fnPair _ ih => exact .fnPair ih
  | block _ _ ihf ihg => exact .block ihf ihg
  | @pair u u' v v' pu pv ihu ihv =>
      simp only [Raw.dev]
      split
      · rename_i hc
        rcases hc with rfl | rfl
        · cases par_fail pu; exact .failLeft
        · cases par_fail pv; exact .failRight
      · exact .pair ihu ihv
  | @app f f' v v' pf pv ihf ihv =>
      simp only [Raw.dev]
      split
      · rename_i hc
        rcases hc with rfl | rfl
        · cases par_fail pf; exact .failFn
        · cases par_fail pv; exact .failArg
      · split
        · rename_i hfv
          simp only [Bool.and_eq_true] at hfv
          cases ha : Raw.apply f.dev v.dev with
          | some r => exact .apply (par_value pf hfv.1) (par_value pv hfv.2) ihf ihv ha
          | none => exact .app ihf ihv
        · exact .app ihf ihv
  | @define v v' b b' pv pb ihv ihb =>
      simp only [Raw.dev]
      split
      · rename_i hv; exact .unfold (par_value pv hv) ihv ihb
      · exact .define ihv ihb
  | @orElse a a' b b' pa pb iha ihb =>
      simp only [Raw.dev]
      split
      · rename_i hc; subst hc; cases par_fail pa; exact .otherwise ihb
      · split
        · rename_i hv; exact .settled (par_value pa hv) iha
        · exact .orElse iha ihb
  | @apply f f' v v' r hf hv pf pv ha ihf ihv =>
      obtain ⟨r', ha', pr⟩ := par_apply (par_value pf hf) (par_value pv hv) ihf ihv ha
      simp [Raw.dev, value_ne_fail hf, value_ne_fail hv, hf, hv, ha', pr]
  | failFn => simp [Raw.dev]; exact .fail
  | failArg => simp [Raw.dev]; exact .fail
  | failLeft => simp [Raw.dev]; exact .fail
  | failRight => simp [Raw.dev]; exact .fail
  | otherwise _ ih => simpa [Raw.dev] using ih
  | settled ha _ ih => simpa [Raw.dev, value_ne_fail ha, ha] using ih
  | @unfold v v' b b' hv pv pb ihv ihb =>
      simp only [Raw.dev, hv, ite_true]
      exact par_subst ihb 0 _ _ (by simp [Raw.isValue, par_value pv hv]) (.define ihv ihv)
  | _ => simp only [Raw.dev]; exact par_refl _

inductive Reds : Raw → Raw → Prop where
  | refl (t : Raw) : Reds t t
  | step {t u w : Raw} : Red t u → Reds u w → Reds t w

theorem Reds.trans {a b c : Raw} (h1 : Reds a b) (h2 : Reds b c) : Reds a c := by
  induction h1 with
  | refl => exact h2
  | step r _ ih => exact .step r (ih h2)

theorem Reds.single {a b : Raw} (h : Red a b) : Reds a b := .step h (.refl _)

theorem Reds.map (C : Raw → Raw) (hC : ∀ {a b}, Red a b → Red (C a) (C b)) {a b : Raw}
    (h : Reds a b) : Reds (C a) (C b) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (hC r) ih

theorem par_reds {t t' : Raw} (h : Par t t') : Reds t t' := by
  induction h with
  | fn _ ih => exact Reds.map Raw.fn Red.inFn ih
  | fnPair _ ih => exact Reds.map Raw.fnPair Red.inFnPair ih
  | block _ _ ihf ihg =>
      exact (Reds.map (Raw.block · _) Red.inBlockLeft ihf).trans
        (Reds.map (Raw.block _) Red.inBlockRight ihg)
  | pair _ _ ihu ihv =>
      exact (Reds.map (Raw.pair · _) Red.inPairLeft ihu).trans
        (Reds.map (Raw.pair _) Red.inPairRight ihv)
  | app _ _ ihf ihv =>
      exact (Reds.map (Raw.app · _) Red.inAppFn ihf).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)
  | define _ _ ihv ihb =>
      exact (Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)
  | orElse _ _ iha ihb =>
      exact (Reds.map (Raw.orElse · _) Red.inOrElseLeft iha).trans
        (Reds.map (Raw.orElse _) Red.inOrElseRight ihb)
  | apply hf hv pf pv ha ihf ihv =>
      exact ((Reds.map (Raw.app · _) Red.inAppFn ihf).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)).trans
        (.single (.apply (par_value pf hf) (par_value pv hv) ha))
  | failFn => exact .single .failFn
  | failArg => exact .single .failArg
  | failLeft => exact .single .failLeft
  | failRight => exact .single .failRight
  | otherwise _ ih => exact .step .otherwise ih
  | settled ha _ ih => exact .step (.settled ha) ih
  | unfold hv pv _ ihv ihb =>
      exact ((Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)).trans
        (.single (.unfold (par_value pv hv)))
  | _ => exact .refl _

theorem red_par {t t' : Raw} (h : Red t t') : Par t t' := by
  induction h with
  | apply hf hv ha => exact .apply hf hv (par_refl _) (par_refl _) ha
  | failFn => exact .failFn
  | failArg => exact .failArg
  | failLeft => exact .failLeft
  | failRight => exact .failRight
  | otherwise => exact .otherwise (par_refl _)
  | settled ha => exact .settled ha (par_refl _)
  | unfold hv => exact .unfold hv (par_refl _) (par_refl _)
  | inFn _ ih => exact .fn ih
  | inFnPair _ ih => exact .fnPair ih
  | inBlockLeft _ ih => exact .block ih (par_refl _)
  | inBlockRight _ ih => exact .block (par_refl _) ih
  | inPairLeft _ ih => exact .pair ih (par_refl _)
  | inPairRight _ ih => exact .pair (par_refl _) ih
  | inOrElseLeft _ ih => exact .orElse ih (par_refl _)
  | inOrElseRight _ ih => exact .orElse (par_refl _) ih
  | inAppFn _ ih => exact .app ih (par_refl _)
  | inAppArg _ ih => exact .app (par_refl _) ih
  | inDefineValue _ ih => exact .define ih (par_refl _)
  | inDefineBody _ ih => exact .define (par_refl _) ih

theorem strip {t a b : Raw} (ha : Par t a) (hb : Reds t b) : ∃ c, Reds a c ∧ Par b c := by
  induction hb generalizing a with
  | refl => exact ⟨a, .refl _, ha⟩
  | @step t t1 b r _ ih =>
      obtain ⟨c, h1, h2⟩ := ih (par_dev (red_par r))
      exact ⟨c, (par_reds (par_dev ha)).trans h1, h2⟩

theorem confluence {t a b : Raw} (ha : Reds t a) (hb : Reds t b) :
    ∃ c, Reds a c ∧ Reds b c := by
  induction ha generalizing b with
  | refl => exact ⟨b, hb, .refl _⟩
  | @step t t1 a r _ ih =>
      obtain ⟨d, h1, h2⟩ := strip (red_par r) hb
      obtain ⟨c, h3, h4⟩ := ih h1
      exact ⟨c, h3, (par_reds h2).trans h4⟩

end Core
