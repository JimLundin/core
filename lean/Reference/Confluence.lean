import Reference.Reduce
import Reference.Subst

namespace Core

theorem isValue_lift (t : Raw) : ∀ c, (t.lift c).isValue = t.isValue := by
  induction t with
  | app f v ihf ihv =>
    intro c
    cases f <;> simp only [Raw.lift] <;> (try split) <;> simp_all [Raw.isValue]
  | pair u v ihu ihv => intro c; simp_all [Raw.lift, Raw.isValue]
  | define v b ihv ihb => intro c; simp_all [Raw.lift, Raw.isValue]
  | name n => intro c; simp only [Raw.lift]; split <;> rfl
  | _ => intro c; simp_all [Raw.lift, Raw.isValue]

theorem waits_lift (t : Raw) : ∀ c, (t.lift c).waits = t.waits := by
  induction t with
  | app f v ihf ihv =>
    intro c
    cases f <;> simp only [Raw.lift] <;> (try split) <;> simp_all [Raw.waits]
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
      exact ⟨ihv _ _ ht.1 (by rw [isValue_lift]; exact hs),
        ihb _ _ ht.2 (by rw [isValue_lift]; exact hs)⟩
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
  | .name _ => .name 0
  | .lit _ => .lit 0
  | t => t

def Raw.hd : Raw → Raw
  | .pair _ _ => .pair .unit .unit
  | .app _ _ => .app .unit .unit
  | .fn _ => .fn .unit
  | .fnPair _ => .fnPair .unit
  | .block _ _ => .block .unit .unit
  | .define _ _ => .define .unit .unit
  | .name _ => .name 0
  | .lit _ => .lit 0
  | t => t

theorem top_eq_lit {t : Raw} (h : t.top = .lit 0) : ∃ n, t = .lit n := by
  cases t <;> simp [Raw.top] at h
  exact ⟨_, rfl⟩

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
    (h13 : f = .unitMap → v = .unit → False)
    (hw : v.waits = false) (hf : f'.hd = f.hd) (hv : v'.top = v.top) :
    Raw.apply f' v' = some .fail := by
  have hw' : v'.waits = false := by rw [← waits_top, hv, waits_top, hw]
  unfold Raw.apply
  split
  case h_12 => simp [hw']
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
  case h_6.int => obtain ⟨n, rfl⟩ := top_eq_lit hv.symm; exact h10 _ rfl rfl
  case h_7.unitMap => cases top_eq_unit hv.symm; exact h13 rfl rfl
  case h_8.first => exact h2 rfl
  case h_9.second => exact h3 rfl
  case h_10.name => exact h4 _ rfl
  case h_11.define => exact h5 _ _ rfl

def Raw.isCase : Raw → Bool
  | .first => true
  | .second => true
  | _ => false

def Raw.isConst : Raw → Bool
  | .lit _ => true
  | .fail => true
  | .pair u v => u.isConst && v.isConst
  | .app f v => f.isCase && v.isConst
  | _ => false

theorem ints_const (o : Op) (a b : Int) : (o.ints a b).isConst = true := by
  cases o <;> simp only [Op.ints, Op.sorted] <;> (try split) <;> rfl

theorem eval_const (o : Op) (v : Raw) : (o.eval v).isConst = true := by
  unfold Op.eval
  repeat' split
  all_goals first | rfl | exact ints_const _ _ _

theorem const_lift {r : Raw} (h : r.isConst = true) (c : Nat) : r.lift c = r := by
  induction r <;> simp_all [Raw.isConst, Raw.lift]
  case app f _ _ _ => cases f <;> simp_all [Raw.isCase, Raw.lift]

theorem const_subst {r : Raw} (h : r.isConst = true) (j : Nat) (s : Raw) : r.subst j s = r := by
  induction r <;> simp_all [Raw.isConst, Raw.subst]
  case app f _ _ _ => cases f <;> simp_all [Raw.isCase, Raw.subst]

theorem num_lift (t : Raw) (c : Nat) : (t.lift c).num = t.num := by
  cases t
  case name n => simp only [Raw.lift]; split <;> rfl
  all_goals rfl

theorem eval_lift (o : Op) (t : Raw) (c : Nat) : o.eval (t.lift c) = o.eval t := by
  cases t
  case name n => simp only [Raw.lift]; split <;> rfl
  case pair u w => simp [Raw.lift, Op.eval, num_lift]
  all_goals rfl

theorem num_subst (t : Raw) (j : Nat) (s : Raw) (h : t.waits = false) :
    (t.subst j s).num = t.num := by
  cases t
  case name n => simp [Raw.waits] at h
  all_goals rfl

theorem eval_subst (o : Op) (t : Raw) (j : Nat) (s : Raw) (h : t.waits = false) :
    o.eval (t.subst j s) = o.eval t := by
  cases t
  case name n => simp [Raw.waits] at h
  case pair u w =>
    simp only [Raw.waits, Bool.or_eq_false_iff] at h
    simp [Raw.subst, Op.eval, num_subst _ _ _ h.1, num_subst _ _ _ h.2]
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
    (h : (if v.waits = true then none else some (o.eval v)) = some r) :
    v.waits = false ∧ o.eval v = r := by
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
    obtain ⟨hw, rfl⟩ := op_result h
    simp [Raw.apply, Raw.lift, waits_lift, eval_lift, hw, const_lift (eval_const _ _)]
  case h_12 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) hw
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
    obtain ⟨hw, rfl⟩ := op_result h
    simp [Raw.apply, Raw.subst, waits_subst _ _ _ hv hw, eval_subst _ _ _ _ hw,
      const_subst (eval_const _ _)]
  case h_12 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) hw
      (hd_subst _ _ _ (by assumption)) (top_subst _ _ _ hv hw)
  all_goals simp [Raw.apply, Raw.subst]

def Context.Within (context wider : Context) : Prop :=
  ∀ n check, check ∈ context.getD n [] → check ∈ wider.getD n []

def Context.Lifted (c : Nat) (context lifted : Context) : Prop :=
  ∀ n check, check ∈ context.getD n [] → check ∈ lifted.getD (if n < c then n else n + 1) []

def Context.Substituted (j : Nat) (s : Raw) (context substituted : Context) : Prop :=
  ∀ n check, check ∈ context.getD n [] →
    if n = j then s.hasPassed substituted check = true
    else check ∈ substituted.getD (if n > j then n - 1 else n) []

theorem Context.Within.refl (context : Context) : Context.Within context context :=
  fun _ _ h ↦ h

theorem Context.Within.cons {context wider : Context} {known more : List Raw}
    (h : Context.Within context wider) (hk : ∀ check ∈ known, check ∈ more) :
    Context.Within (known :: context) (more :: wider) := by
  intro n check hc
  cases n with
  | zero => exact hk check hc
  | succ n => exact h n check hc

theorem Context.Within.under {context wider : Context} (h : Context.Within context wider)
    (known : List Raw) : Context.Within (known :: context) (known :: wider) :=
  h.cons fun _ hc ↦ hc

theorem Context.Lifted.zero (context : Context) (known : List Raw) :
    Context.Lifted 0 context (known :: context) :=
  fun _ _ h ↦ h

theorem Context.Lifted.under {c : Nat} {context lifted : Context}
    (h : Context.Lifted c context lifted) (known : List Raw) :
    Context.Lifted (c + 1) (known :: context) (known :: lifted) := by
  intro n check hc
  cases n with
  | zero => exact hc
  | succ n =>
      have hn := h n check hc
      by_cases hlt : n < c
      · simpa [hlt] using hn
      · simpa [hlt] using hn

theorem isCheck_of_hasPassed {context : Context} {v check : Raw}
    (h : v.hasPassed context check = true) : check.isCheck = true := by
  cases v <;> cases check <;> simp_all [Raw.hasPassed, Raw.isCheck]

theorem isCheck_of_passes {context : Context} {v check : Raw}
    (h : v.passes context check = true) : check.isCheck = true := by
  unfold Raw.passes at h
  split at h
  · exact h
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · exact isCheck_of_hasPassed h

theorem lift_of_isCheck {check : Raw} (h : check.isCheck = true) (c : Nat) :
    check.lift c = check := by
  cases check <;> simp_all [Raw.isCheck, Raw.lift]

theorem subst_of_isCheck {check : Raw} (h : check.isCheck = true) (j : Nat) (s : Raw) :
    check.subst j s = check := by
  cases check <;> simp_all [Raw.isCheck, Raw.subst]

theorem not_fn_of_isCheck {check : Raw} (h : check.isCheck = true) (b : Raw) :
    check ≠ .fn b := by
  rintro rfl
  simp [Raw.isCheck] at h

theorem hasPassed_within {context wider : Context} {v check : Raw}
    (hw : Context.Within context wider) (h : v.hasPassed context check = true) :
    v.hasPassed wider check = true := by
  cases v
  case name n =>
    simp only [Raw.hasPassed, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, hw n check h.2⟩
  all_goals cases check <;> simp_all [Raw.hasPassed]

theorem hasPassed_lift {c : Nat} {context lifted : Context} {v check : Raw}
    (hl : Context.Lifted c context lifted) (h : v.hasPassed context check = true) :
    (v.lift c).hasPassed lifted check = true := by
  cases v
  case name n =>
    simp only [Raw.hasPassed, Bool.and_eq_true, decide_eq_true_eq] at h
    have hn := hl n check h.2
    simp only [Raw.lift]
    split <;> simp_all [Raw.hasPassed]
  all_goals cases check <;> simp_all [Raw.hasPassed, Raw.lift]

theorem hasPassed_subst {j : Nat} {s : Raw} {context substituted : Context} {v check : Raw}
    (hs : Context.Substituted j s context substituted) (h : v.hasPassed context check = true) :
    (v.subst j s).hasPassed substituted check = true := by
  cases v
  case name n =>
    simp only [Raw.hasPassed, Bool.and_eq_true, decide_eq_true_eq] at h
    have hn := hs n check h.2
    simp only [Raw.subst]
    split
    · simpa [*] using hn
    · split <;> simp_all [Raw.hasPassed]
  all_goals cases check <;> simp_all [Raw.hasPassed, Raw.subst]

theorem Context.Substituted.zero {context : Context} {known : List Raw} {s : Raw}
    (h : ∀ check ∈ known, s.hasPassed context check = true) :
    Context.Substituted 0 s (known :: context) context := by
  intro n check hc
  cases n with
  | zero => exact h check hc
  | succ n => exact hc

theorem Context.Substituted.under {j : Nat} {s : Raw} {context substituted : Context}
    (h : Context.Substituted j s context substituted) (known : List Raw) :
    Context.Substituted (j + 1) (s.lift 0) (known :: context) (known :: substituted) := by
  intro n check hc
  cases n with
  | zero => exact hc
  | succ n =>
      have hn := h n check hc
      by_cases hj : n = j
      · simp only [hj, ite_true] at hn ⊢
        exact hasPassed_lift (Context.Lifted.zero substituted known) hn
      · by_cases hgt : n > j
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simpa [hj, hgt] using hn
        · simpa [hj, hgt] using hn

theorem passes_of_hasPassed {context : Context} {v check : Raw}
    (h : v.hasPassed context check = true) : v.passes context check = true := by
  cases v <;> first | exact h | (cases check <;> simp [Raw.hasPassed] at h)

theorem hasPassed_of_passes {context : Context} {v check : Raw} (hv : v.isValue = true)
    (h : v.passes context check = true) : v.hasPassed context check = true := by
  cases v
  case fail => simp [Raw.isValue] at hv
  case app f u =>
    simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hc, rfl⟩ := h
    cases f <;> simp [Raw.isCheck] at hc <;> simp [Raw.isValue] at hv
  all_goals exact h

theorem passes_within {context wider : Context} {v check : Raw}
    (hw : Context.Within context wider) (h : v.passes context check = true) :
    v.passes wider check = true := by
  cases v
  case fail => exact h
  case app f u => exact h
  all_goals exact passes_of_hasPassed (hasPassed_within hw h)

theorem passes_lift {c : Nat} {context lifted : Context} {v check : Raw}
    (hl : Context.Lifted c context lifted) (h : v.passes context check = true) :
    (v.lift c).passes lifted check = true := by
  cases v
  case fail => exact h
  case app f u =>
    simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hc, rfl⟩ := h
    simp [Raw.lift, Raw.passes, lift_of_isCheck hc, hc]
  all_goals exact passes_of_hasPassed (hasPassed_lift hl h)

theorem passes_subst {j : Nat} {s : Raw} {context substituted : Context} {v check : Raw}
    (hs : Context.Substituted j s context substituted) (h : v.passes context check = true) :
    (v.subst j s).passes substituted check = true := by
  cases v
  case fail => exact h
  case app f u =>
    simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hc, rfl⟩ := h
    simp [Raw.subst, Raw.passes, subst_of_isCheck hc, hc]
  all_goals exact passes_of_hasPassed (hasPassed_subst hs h)

theorem mem_checksPassed {context : Context} {v check : Raw}
    (h : v.passes context check = true) : check ∈ v.checksPassed context := by
  have hc := isCheck_of_passes h
  cases check <;> simp [Raw.isCheck] at hc <;> simp [Raw.checksPassed, h]

theorem apply_of_hasPassed {context : Context} {v check r : Raw}
    (h : v.hasPassed context check = true) (ha : Raw.apply check v = some r) : r = v := by
  cases v <;> cases check <;> simp_all [Raw.hasPassed, Raw.isCheck, Raw.apply, Raw.waits]

inductive Par : Context → Raw → Raw → Prop where
  | name {context : Context} (n : Nat) : Par context (.name n) (.name n)
  | noArms {context : Context} : Par context .noArms .noArms
  | unit {context : Context} : Par context .unit .unit
  | first {context : Context} : Par context .first .first
  | second {context : Context} : Par context .second .second
  | fail {context : Context} : Par context .fail .fail
  | lit {context : Context} (n : Int) : Par context (.lit n) (.lit n)
  | int {context : Context} : Par context .int .int
  | unitMap {context : Context} : Par context .unitMap .unitMap
  | op {context : Context} (o : Op) : Par context (.op o) (.op o)
  | fn {context : Context} {b b' : Raw} : Par ([] :: context) b b' →
      Par context (.fn b) (.fn b')
  | fnPair {context : Context} {b b' : Raw} : Par ([] :: [] :: context) b b' →
      Par context (.fnPair b) (.fnPair b')
  | block {context : Context} {f f' g g' : Raw} : Par context f f' → Par context g g' →
      Par context (.block f g) (.block f' g')
  | pair {context : Context} {u u' v v' : Raw} : Par context u u' → Par context v v' →
      Par context (.pair u v) (.pair u' v')
  | app {context : Context} {f f' v v' : Raw} : (∀ b, f ≠ .fn b) → Par context f f' →
      Par context v v' → Par context (.app f v) (.app f' v')
  | applied {context : Context} {known : List Raw} {b b' v v' : Raw} :
      (∀ check ∈ known, v.passes context check = true) → Par (known :: context) b b' →
      Par context v v' → Par context (.app (.fn b) v) (.app (.fn b') v')
  | define {context : Context} {v v' b b' : Raw} : Par ([] :: context) v v' →
      Par ([] :: context) b b' → Par context (.define v b) (.define v' b')
  | apply {context : Context} {f f' v v' r : Raw} : (∀ b, f ≠ .fn b) → f.isValue = true →
      v.isValue = true → Par context f f' → Par context v v' → Raw.apply f' v' = some r →
      Par context (.app f v) r
  | substitute {context : Context} {known : List Raw} {b b' v v' : Raw} : v.isValue = true →
      (∀ check ∈ known, v.passes context check = true) → Par (known :: context) b b' →
      Par context v v' → Par context (.app (.fn b) v) (b'.subst 0 v')
  | known {context : Context} {check v v' : Raw} : v.hasPassed context check = true →
      Par context v v' → Par context (.app check v) v'
  | failFn {context : Context} {v : Raw} : Par context (.app .fail v) .fail
  | failArg {context : Context} {f : Raw} : Par context (.app f .fail) .fail
  | failLeft {context : Context} {v : Raw} : Par context (.pair .fail v) .fail
  | failRight {context : Context} {u : Raw} : Par context (.pair u .fail) .fail
  | unfold {context : Context} {v v' b b' : Raw} : v.isValue = true →
      Par ([] :: context) v v' → Par ([] :: context) b b' →
      Par context (.define v b) (b'.subst 0 (.define v' v'))

theorem par_app {context : Context} {f f' v v' : Raw} (pf : Par context f f')
    (pv : Par context v v') : Par context (.app f v) (.app f' v') := by
  by_cases hn : ∀ b, f ≠ .fn b
  · exact .app hn pf pv
  · obtain ⟨b, rfl⟩ : ∃ b, f = .fn b := by
      simpa using hn
    cases pf with
    | fn pb => exact .applied (known := []) (by simp) pb pv

theorem par_app_apply {context : Context} {f f' v v' r : Raw} (hf : f.isValue = true)
    (hv : v.isValue = true) (pf : Par context f f') (pv : Par context v v')
    (ha : Raw.apply f' v' = some r) : Par context (.app f v) r := by
  by_cases hn : ∀ b, f ≠ .fn b
  · exact .apply hn hf hv pf pv ha
  · obtain ⟨b, rfl⟩ : ∃ b, f = .fn b := by
      simpa using hn
    cases pf with
    | fn pb =>
        simp only [Raw.apply, Option.some.injEq] at ha
        subst ha
        exact .substitute (known := []) hv (by simp) pb pv

theorem par_refl (t : Raw) : ∀ context : Context, Par context t t := by
  induction t with
  | name n => intro context; exact .name n
  | fn b ih => intro context; exact .fn (ih _)
  | fnPair b ih => intro context; exact .fnPair (ih _)
  | block f g ihf ihg => intro context; exact .block (ihf _) (ihg _)
  | noArms => intro context; exact .noArms
  | app f v ihf ihv => intro context; exact par_app (ihf _) (ihv _)
  | pair u v ihu ihv => intro context; exact .pair (ihu _) (ihv _)
  | unit => intro context; exact .unit
  | first => intro context; exact .first
  | second => intro context; exact .second
  | define v b ihv ihb => intro context; exact .define (ihv _) (ihb _)
  | fail => intro context; exact .fail
  | lit n => intro context; exact .lit n
  | int => intro context; exact .int
  | unitMap => intro context; exact .unitMap
  | op o => intro context; exact .op o

theorem par_fail {context : Context} {t : Raw} (h : Par context .fail t) : t = .fail := by
  cases h; rfl

theorem par_first {context : Context} {t : Raw} (h : Par context .first t) : t = .first := by
  cases h; rfl

theorem par_second {context : Context} {t : Raw} (h : Par context .second t) :
    t = .second := by
  cases h; rfl

theorem par_isCheck {context : Context} {check t : Raw} (hc : check.isCheck = true)
    (h : Par context check t) : t = check := by
  cases h <;> first | rfl | simp [Raw.isCheck] at hc

theorem par_hasPassed {context other : Context} {v v' check : Raw}
    (hk : v.hasPassed context check = true) (h : Par other v v') : v' = v := by
  cases h <;> first | rfl | (cases check <;> simp [Raw.hasPassed] at hk)

theorem isValue_app {f v : Raw} (h : (Raw.app f v).isValue = true) :
    (f = .first ∨ f = .second) ∧ v.isValue = true := by
  cases f <;> simp_all [Raw.isValue]

theorem fail_not_value : Raw.isValue .fail = false := rfl

theorem par_value {context : Context} {t t' : Raw} (h : Par context t t') :
    t.isValue = true → t'.isValue = true := by
  induction h with
  | apply _ _ _ hf _ ha =>
      intro hv
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | app _ hf _ _ ihv =>
      intro hv
      obtain ⟨hfs, hvv⟩ := isValue_app hv
      rcases hfs with rfl | rfl
      · cases par_first hf; simp [Raw.isValue, ihv hvv]
      · cases par_second hf; simp [Raw.isValue, ihv hvv]
  | applied => intro hv; simp [Raw.isValue] at hv
  | substitute => intro hv; simp [Raw.isValue] at hv
  | known hk =>
      intro hv
      have hc := isCheck_of_hasPassed hk
      rcases (isValue_app hv).1 with rfl | rfl <;> simp [Raw.isCheck] at hc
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
  | _ => intro hv; simp_all [Raw.isValue]

theorem passes_of_apply {context : Context} {check v r : Raw} (hc : check.isCheck = true)
    (h : Raw.apply check v = some r) : r.passes context check = true := by
  cases check <;> simp only [Raw.isCheck, reduceCtorEq] at hc
  all_goals
    cases v <;> simp only [Raw.apply, Option.some.injEq, Option.ite_none_left_eq_some] at h
  all_goals first
    | (subst h; rfl)
    | (obtain ⟨-, rfl⟩ := h; rfl)

theorem passes_par {context : Context} {v v' check : Raw} (h : Par context v v')
    (hp : v.passes context check = true) : v'.passes context check = true := by
  cases h with
  | app _ pf pv =>
      simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at hp ⊢
      obtain ⟨hc, rfl⟩ := hp
      exact ⟨hc, par_isCheck hc pf⟩
  | applied =>
      simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hc, rfl⟩ := hp
      simp [Raw.isCheck] at hc
  | substitute =>
      simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hc, rfl⟩ := hp
      simp [Raw.isCheck] at hc
  | apply _ _ _ pf pv ha =>
      simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hc, rfl⟩ := hp
      cases par_isCheck hc pf
      exact passes_of_apply hc ha
  | known hk pv =>
      simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hc, rfl⟩ := hp
      cases par_hasPassed hk pv
      exact passes_of_hasPassed hk
  | failFn =>
      simp only [Raw.passes, Bool.and_eq_true, beq_iff_eq] at hp
      exact hp.1
  | failArg => exact isCheck_of_passes hp
  | _ => first | exact hp | simp [Raw.passes, Raw.hasPassed] at hp

theorem par_within {context : Context} {t t' : Raw} (h : Par context t t') :
    ∀ wider : Context, Context.Within context wider → Par wider t t' := by
  induction h with
  | fn _ ih => intro wider hw; exact .fn (ih _ (hw.under _))
  | fnPair _ ih => intro wider hw; exact .fnPair (ih _ ((hw.under _).under _))
  | block _ _ ihf ihg => intro wider hw; exact .block (ihf _ hw) (ihg _ hw)
  | pair _ _ ihu ihv => intro wider hw; exact .pair (ihu _ hw) (ihv _ hw)
  | app hn _ _ ihf ihv => intro wider hw; exact .app hn (ihf _ hw) (ihv _ hw)
  | applied hp _ _ ihb ihv =>
      intro wider hw
      exact .applied (fun check hc ↦ passes_within hw (hp check hc)) (ihb _ (hw.under _))
        (ihv _ hw)
  | define _ _ ihv ihb =>
      intro wider hw
      exact .define (ihv _ (hw.under _)) (ihb _ (hw.under _))
  | apply hn hf hv _ _ ha ihf ihv =>
      intro wider hw
      exact .apply hn hf hv (ihf _ hw) (ihv _ hw) ha
  | substitute hv hp _ _ ihb ihv =>
      intro wider hw
      exact .substitute hv (fun check hc ↦ passes_within hw (hp check hc)) (ihb _ (hw.under _))
        (ihv _ hw)
  | known hk _ ih => intro wider hw; exact .known (hasPassed_within hw hk) (ih _ hw)
  | failFn => intro wider hw; exact .failFn
  | failArg => intro wider hw; exact .failArg
  | failLeft => intro wider hw; exact .failLeft
  | failRight => intro wider hw; exact .failRight
  | unfold hv _ _ ihv ihb =>
      intro wider hw
      exact .unfold hv (ihv _ (hw.under _)) (ihb _ (hw.under _))
  | _ => intro wider hw; exact par_refl _ _

theorem par_lift {context : Context} {t t' : Raw} (h : Par context t t') :
    ∀ (c : Nat) (lifted : Context), Context.Lifted c context lifted →
      Par lifted (t.lift c) (t'.lift c) := by
  induction h with
  | name n => intro c lifted hl; simp only [Raw.lift]; split <;> exact .name _
  | fn _ ih => intro c lifted hl; exact .fn (ih _ _ (hl.under _))
  | fnPair _ ih => intro c lifted hl; exact .fnPair (ih _ _ ((hl.under _).under _))
  | block _ _ ihf ihg => intro c lifted hl; exact .block (ihf _ _ hl) (ihg _ _ hl)
  | pair _ _ ihu ihv => intro c lifted hl; exact .pair (ihu _ _ hl) (ihv _ _ hl)
  | app _ _ _ ihf ihv => intro c lifted hl; exact par_app (ihf _ _ hl) (ihv _ _ hl)
  | applied hp _ _ ihb ihv =>
      intro c lifted hl
      exact .applied (fun check hc ↦ passes_lift hl (hp check hc)) (ihb _ _ (hl.under _))
        (ihv _ _ hl)
  | define _ _ ihv ihb =>
      intro c lifted hl
      exact .define (ihv _ _ (hl.under _)) (ihb _ _ (hl.under _))
  | apply _ hf hv _ _ ha ihf ihv =>
      intro c lifted hl
      exact par_app_apply (by rw [isValue_lift]; exact hf) (by rw [isValue_lift]; exact hv)
        (ihf _ _ hl) (ihv _ _ hl) (apply_lift _ _ _ c ha)
  | substitute hv hp _ _ ihb ihv =>
      intro c lifted hl
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .substitute (by rw [isValue_lift]; exact hv)
        (fun check hc ↦ passes_lift hl (hp check hc)) (ihb _ _ (hl.under _)) (ihv _ _ hl)
  | known hk _ ih =>
      intro c lifted hl
      simp only [Raw.lift, lift_of_isCheck (isCheck_of_hasPassed hk)]
      exact .known (hasPassed_lift hl hk) (ih _ _ hl)
  | failFn => intro c lifted hl; exact .failFn
  | failArg => intro c lifted hl; exact .failArg
  | failLeft => intro c lifted hl; exact .failLeft
  | failRight => intro c lifted hl; exact .failRight
  | unfold hv _ _ ihv ihb =>
      intro c lifted hl
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .unfold (by rw [isValue_lift]; exact hv) (ihv _ _ (hl.under _))
        (ihb _ _ (hl.under _))
  | _ => intro c lifted hl; exact par_refl _ _

theorem par_subst {context : Context} {t t' : Raw} (h : Par context t t') :
    ∀ (j : Nat) (s s' : Raw) (substituted : Context),
      Context.Substituted j s context substituted → s.isValue = true →
      Par substituted s s' → Par substituted (t.subst j s) (t'.subst j s') := by
  induction h with
  | name n =>
      intro j s s' substituted hc hs hp
      simp only [Raw.subst]
      split
      · exact hp
      · split <;> exact .name _
  | fn _ ih =>
      intro j s s' substituted hc hs hp
      exact .fn (ih _ _ _ _ (hc.under _) (by rw [isValue_lift]; exact hs)
        (par_lift hp 0 _ (Context.Lifted.zero _ _)))
  | fnPair _ ih =>
      intro j s s' substituted hc hs hp
      exact .fnPair (ih _ _ _ _ ((hc.under _).under _)
        (by rw [isValue_lift, isValue_lift]; exact hs)
        (par_lift (par_lift hp 0 _ (Context.Lifted.zero _ _)) 0 _ (Context.Lifted.zero _ _)))
  | block _ _ ihf ihg =>
      intro j s s' substituted hc hs hp
      exact .block (ihf j s s' _ hc hs hp) (ihg j s s' _ hc hs hp)
  | pair _ _ ihu ihv =>
      intro j s s' substituted hc hs hp
      exact .pair (ihu j s s' _ hc hs hp) (ihv j s s' _ hc hs hp)
  | app _ _ _ ihf ihv =>
      intro j s s' substituted hc hs hp
      exact par_app (ihf j s s' _ hc hs hp) (ihv j s s' _ hc hs hp)
  | applied hpass _ _ ihb ihv =>
      intro j s s' substituted hc hs hp
      exact .applied (fun check hm ↦ passes_subst hc (hpass check hm))
        (ihb _ _ _ _ (hc.under _) (by rw [isValue_lift]; exact hs)
          (par_lift hp 0 _ (Context.Lifted.zero _ _)))
        (ihv j s s' _ hc hs hp)
  | define _ _ ihv ihb =>
      intro j s s' substituted hc hs hp
      have hs0 : (s.lift 0).isValue = true := by rw [isValue_lift]; exact hs
      have hp0 := par_lift hp 0 _ (Context.Lifted.zero substituted [])
      exact .define (ihv _ _ _ _ (hc.under _) hs0 hp0) (ihb _ _ _ _ (hc.under _) hs0 hp0)
  | apply _ hf hv pf pv ha ihf ihv =>
      intro j s s' substituted hc hs hp
      exact par_app_apply (isValue_subst _ _ _ hf hs) (isValue_subst _ _ _ hv hs)
        (ihf j s s' _ hc hs hp) (ihv j s s' _ hc hs hp)
        (apply_subst _ _ _ j s' (par_value pv hv) ha)
  | substitute hv hpass _ _ ihb ihv =>
      intro j s s' substituted hc hs hp
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .substitute (isValue_subst _ _ _ hv hs)
        (fun check hm ↦ passes_subst hc (hpass check hm))
        (ihb _ _ _ _ (hc.under _) (by rw [isValue_lift]; exact hs)
          (par_lift hp 0 _ (Context.Lifted.zero _ _)))
        (ihv j s s' _ hc hs hp)
  | known hk _ ih =>
      intro j s s' substituted hc hs hp
      simp only [Raw.subst, subst_of_isCheck (isCheck_of_hasPassed hk)]
      exact .known (hasPassed_subst hc hk) (ih j s s' _ hc hs hp)
  | failFn => intro j s s' substituted hc hs hp; exact .failFn
  | failArg => intro j s s' substituted hc hs hp; exact .failArg
  | failLeft => intro j s s' substituted hc hs hp; exact .failLeft
  | failRight => intro j s s' substituted hc hs hp; exact .failRight
  | unfold hv _ _ ihv ihb =>
      intro j s s' substituted hc hs hp
      have hs0 : (s.lift 0).isValue = true := by rw [isValue_lift]; exact hs
      have hp0 := par_lift hp 0 _ (Context.Lifted.zero substituted [])
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .unfold (isValue_subst _ _ _ hv hs0) (ihv _ _ _ _ (hc.under _) hs0 hp0)
        (ihb _ _ _ _ (hc.under _) hs0 hp0)
  | _ => intro j s s' substituted hc hs hp; exact par_refl _ _

theorem par_hd {context : Context} {f f' : Raw} (h : Par context f f')
    (hv : f.isValue = true) (hd : ∀ a b, f = .define a b → False) : f'.hd = f.hd := by
  cases h with
  | apply _ _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | unfold => exact absurd rfl (hd _ _)
  | known hk =>
      have hc := isCheck_of_hasPassed hk
      rcases (isValue_app hv).1 with rfl | rfl <;> simp [Raw.isCheck] at hc
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => first | rfl | simp [Raw.isValue] at hv

theorem par_top {context : Context} {v v' : Raw} (h : Par context v v') :
    v.isValue = true → v.waits = false → v'.top = v.top := by
  induction h with
  | apply _ _ _ hf _ ha =>
      intro hv _
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | app _ hf _ _ ihv =>
      intro hv hw
      obtain ⟨hfs, hvv⟩ := isValue_app hv
      rcases hfs with rfl | rfl
      · cases par_first hf; simp_all [Raw.top, Raw.waits]
      · cases par_second hf; simp_all [Raw.top, Raw.waits]
  | known hk =>
      intro hv _
      have hc := isCheck_of_hasPassed hk
      rcases (isValue_app hv).1 with rfl | rfl <;> simp [Raw.isCheck] at hc
  | pair _ _ ihu ihv =>
      intro hv hw
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      simp [Raw.top, ihu hv.1 hw.1, ihv hv.2 hw.2]
  | unfold => intro _ hw; simp [Raw.waits] at hw
  | failArg => intro hv; have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => intro hv _; first | rfl | simp [Raw.isValue] at hv

theorem par_num {context : Context} {t t' : Raw} (h : Par context t t')
    (hv : t.isValue = true) (hw : t.waits = false) : t'.num = t.num := by
  cases h with
  | apply _ _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | known hk =>
      have hc := isCheck_of_hasPassed hk
      rcases (isValue_app hv).1 with rfl | rfl <;> simp [Raw.isCheck] at hc
  | substitute => simp [Raw.isValue] at hv
  | unfold => simp [Raw.waits] at hw
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => rfl

theorem par_eval (o : Op) {context : Context} {t t' : Raw} (h : Par context t t')
    (hv : t.isValue = true) (hw : t.waits = false) : o.eval t' = o.eval t := by
  cases h with
  | pair pu pw =>
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      simp [Op.eval, par_num pu hv.1 hw.1, par_num pw hv.2 hw.2]
  | apply _ _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | known hk =>
      have hc := isCheck_of_hasPassed hk
      rcases (isValue_app hv).1 with rfl | rfl <;> simp [Raw.isCheck] at hc
  | unfold => simp [Raw.waits] at hw
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => first | rfl | simp [Raw.isValue] at hv

theorem par_apply {context : Context} {f v f' v' r : Raw} (hf : f.isValue = true)
    (hv : v.isValue = true) (pf : Par context f f') (pv : Par context v v')
    (h : Raw.apply f v = some r) : ∃ r', Raw.apply f' v' = some r' ∧ Par context r r' := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 =>
    cases pf with
    | fn pb => exact ⟨_, rfl, par_subst pb 0 _ _ _ (Context.Substituted.zero (by simp)) hv pv⟩
  case h_2 u w =>
    simp only [Raw.isValue, Bool.and_eq_true] at hv
    cases pf with
    | fnPair pb =>
      cases pv with
      | pair pu pw =>
        exact ⟨_, rfl, par_subst (par_subst pb 0 _ _ _ (Context.Substituted.zero (by simp))
          (by rw [isValue_lift]; exact hv.2) (par_lift pw 0 _ (Context.Lifted.zero _ _))) 0 _ _ _
          (Context.Substituted.zero (by simp)) hv.1 pu⟩
      | failLeft => simp [Raw.isValue] at hv
      | failRight => simp [Raw.isValue] at hv
  case h_3 =>
    cases pf with
    | block pf pg =>
      cases pv with
      | app _ p1 pu => cases par_first p1; exact ⟨_, rfl, par_app pf pu⟩
      | apply _ _ _ p1 _ ha => cases par_first p1; simp [Raw.apply] at ha
      | known hk => simpa [Raw.isCheck] using isCheck_of_hasPassed hk
      | failArg => simp [Raw.isValue] at hv
  case h_4 =>
    cases pf with
    | block pf pg =>
      cases pv with
      | app _ p1 pu => cases par_second p1; exact ⟨_, rfl, par_app pg pu⟩
      | apply _ _ _ p1 _ ha => cases par_second p1; simp [Raw.apply] at ha
      | known hk => simpa [Raw.isCheck] using isCheck_of_hasPassed hk
      | failArg => simp [Raw.isValue] at hv
  case h_12 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    refine ⟨_, apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) hw
      (par_hd pf hf (by assumption)) (par_top pv hv hw), .fail⟩
  case h_5 =>
    obtain ⟨hw, rfl⟩ := op_result h
    cases pf
    have hw' : v'.waits = false := by rw [← waits_top, par_top pv hv hw, waits_top, hw]
    exact ⟨_, by simp [Raw.apply, hw', par_eval _ pv hv hw], par_refl _ _⟩
  case h_6 | h_7 => cases pf; cases pv; exact ⟨_, rfl, par_refl _ _⟩

def Raw.dev (context : Context) : Raw → Raw
  | .fn b => .fn (b.dev ([] :: context))
  | .fnPair b => .fnPair (b.dev ([] :: [] :: context))
  | .block f g => .block (f.dev context) (g.dev context)
  | .pair u v => if u = .fail ∨ v = .fail then .fail else .pair (u.dev context) (v.dev context)
  | .app (.fn b) v =>
      if v = .fail then .fail
      else if v.isValue then
        (b.dev (v.checksPassed context :: context)).subst 0 (v.dev context)
      else .app (.fn (b.dev (v.checksPassed context :: context))) (v.dev context)
  | .app f v =>
      if f = .fail ∨ v = .fail then .fail
      else if v.hasPassed context f then v.dev context
      else if f.isValue && v.isValue then
        (Raw.apply (f.dev context) (v.dev context)).getD (.app (f.dev context) (v.dev context))
      else .app (f.dev context) (v.dev context)
  | .define v b =>
      if v.isValue then
        (b.dev ([] :: context)).subst 0 (.define (v.dev ([] :: context)) (v.dev ([] :: context)))
      else .define (v.dev ([] :: context)) (b.dev ([] :: context))
  | t => t

theorem dev_app {f : Raw} (hn : ∀ b, f ≠ .fn b) (context : Context) (v : Raw) :
    (Raw.app f v).dev context =
      if f = .fail ∨ v = .fail then .fail
      else if v.hasPassed context f then v.dev context
      else if f.isValue && v.isValue then
        (Raw.apply (f.dev context) (v.dev context)).getD (.app (f.dev context) (v.dev context))
      else .app (f.dev context) (v.dev context) := by
  cases f <;> first | exact absurd rfl (hn _) | simp only [Raw.dev]

theorem dev_of_hasPassed {context wider : Context} {v check : Raw}
    (h : v.hasPassed context check = true) : v.dev wider = v := by
  cases v <;> cases check <;> simp_all [Raw.hasPassed, Raw.dev]

theorem value_ne_fail {t : Raw} (h : t.isValue = true) : t ≠ .fail := by
  rintro rfl; simp [Raw.isValue] at h

theorem par_dev {context : Context} {t t' : Raw} (h : Par context t t') :
    ∀ wider : Context, Context.Within context wider → Par wider t' (t.dev wider) := by
  induction h with
  | fn _ ih => intro wider hw; exact .fn (ih _ (hw.under _))
  | fnPair _ ih => intro wider hw; exact .fnPair (ih _ ((hw.under _).under _))
  | block _ _ ihf ihg => intro wider hw; exact .block (ihf _ hw) (ihg _ hw)
  | @pair _ u u' v v' pu pv ihu ihv =>
      intro wider hw
      simp only [Raw.dev]
      split
      · rename_i hc
        rcases hc with rfl | rfl
        · cases par_fail pu; exact .failLeft
        · cases par_fail pv; exact .failRight
      · exact .pair (ihu _ hw) (ihv _ hw)
  | @app _ f f' v v' hn pf pv ihf ihv =>
      intro wider hw
      rw [dev_app hn]
      split
      · rename_i hc
        rcases hc with rfl | rfl
        · cases par_fail pf; exact .failFn
        · cases par_fail pv; exact .failArg
      · split
        · rename_i hk
          cases par_isCheck (isCheck_of_hasPassed hk) pf
          cases par_hasPassed hk pv
          exact .known hk (ihv _ hw)
        · split
          · rename_i hfv
            simp only [Bool.and_eq_true] at hfv
            cases ha : Raw.apply (f.dev wider) (v.dev wider) with
            | some r =>
                exact par_app_apply (par_value pf hfv.1) (par_value pv hfv.2) (ihf _ hw)
                  (ihv _ hw) ha
            | none => exact par_app (ihf _ hw) (ihv _ hw)
          · exact par_app (ihf _ hw) (ihv _ hw)
  | @applied context known b b' v v' hp pb pv ihb ihv =>
      intro wider hw
      have hw' : Context.Within (known :: context) (v.checksPassed wider :: wider) :=
        hw.cons fun check hc ↦ mem_checksPassed (passes_within hw (hp check hc))
      have hp' : ∀ check ∈ v.checksPassed wider, v'.passes wider check = true :=
        fun check hc ↦ passes_par (par_within pv _ hw) (passes_of_mem_checksPassed hc)
      simp only [Raw.dev]
      split
      · rename_i hc
        subst hc
        cases par_fail pv
        exact .failArg
      · split
        · rename_i hv
          exact .substitute (par_value pv hv) hp' (ihb _ hw') (ihv _ hw)
        · exact .applied hp' (ihb _ hw') (ihv _ hw)
  | @define _ v v' b b' pv pb ihv ihb =>
      intro wider hw
      simp only [Raw.dev]
      split
      · rename_i hv; exact .unfold (par_value pv hv) (ihv _ (hw.under _)) (ihb _ (hw.under _))
      · exact .define (ihv _ (hw.under _)) (ihb _ (hw.under _))
  | @apply _ f f' v v' r hn hf hv pf pv ha ihf ihv =>
      intro wider hw
      obtain ⟨r', ha', pr⟩ :=
        par_apply (par_value pf hf) (par_value pv hv) (ihf _ hw) (ihv _ hw) ha
      rw [dev_app hn]
      by_cases hk : v.hasPassed wider f = true
      · cases par_isCheck (isCheck_of_hasPassed hk) pf
        cases par_hasPassed hk pv
        cases apply_of_hasPassed hk ha
        simpa [value_ne_fail hf, value_ne_fail hv, hk] using ihv _ hw
      · simp [value_ne_fail hf, value_ne_fail hv, hf, hv, hk, ha', pr]
  | @substitute context known b b' v v' hv hp pb pv ihb ihv =>
      intro wider hw
      have hw' : Context.Within (known :: context) (v.checksPassed wider :: wider) :=
        hw.cons fun check hc ↦ mem_checksPassed (passes_within hw (hp check hc))
      have hp' : ∀ check ∈ v.checksPassed wider, v'.hasPassed wider check = true :=
        fun check hc ↦ hasPassed_of_passes (par_value pv hv)
          (passes_par (par_within pv _ hw) (passes_of_mem_checksPassed hc))
      simp only [Raw.dev, value_ne_fail hv, hv, ite_false, ite_true]
      exact par_subst (ihb _ hw') 0 _ _ _ (Context.Substituted.zero hp') (par_value pv hv)
        (ihv _ hw)
  | @known _ check v v' hk pv ihv =>
      intro wider hw
      have hc := isCheck_of_hasPassed hk
      have hk' := hasPassed_within hw hk
      rw [dev_app (not_fn_of_isCheck hc)]
      have hf : ¬(check = .fail ∨ v = .fail) := by
        rintro (rfl | rfl) <;> simp [Raw.isCheck, Raw.hasPassed] at hc hk
      cases par_hasPassed hk pv
      simp only [hf, hk', ite_false, ite_true, dev_of_hasPassed hk]
      exact par_refl _ _
  | failFn => intro wider hw; simp [Raw.dev]; exact .fail
  | @failArg _ f =>
      intro wider hw
      cases f <;> simp [Raw.dev] <;> exact .fail
  | failLeft => intro wider hw; simp [Raw.dev]; exact .fail
  | failRight => intro wider hw; simp [Raw.dev]; exact .fail
  | @unfold _ v v' b b' hv pv pb ihv ihb =>
      intro wider hw
      simp only [Raw.dev, hv, ite_true]
      exact par_subst (ihb _ (hw.under _)) 0 _ _ _ (Context.Substituted.zero (by simp))
        (by simp [Raw.isValue, par_value pv hv])
        (.define (ihv _ (hw.under _)) (ihv _ (hw.under _)))
  | _ => intro wider hw; simp only [Raw.dev]; exact par_refl _ _

inductive Reds : Context → Raw → Raw → Prop where
  | refl {context : Context} (t : Raw) : Reds context t t
  | step {context : Context} {t u w : Raw} : Red context t u → Reds context u w →
      Reds context t w

theorem Reds.trans {context : Context} {a b c : Raw} (h1 : Reds context a b)
    (h2 : Reds context b c) : Reds context a c := by
  induction h1 with
  | refl => exact h2
  | step r _ ih => exact .step r (ih h2)

theorem Reds.single {context : Context} {a b : Raw} (h : Red context a b) : Reds context a b :=
  .step h (.refl _)

theorem Reds.map {inner outer : Context} (C : Raw → Raw)
    (hC : ∀ {a b}, Red inner a b → Red outer (C a) (C b)) {a b : Raw} (h : Reds inner a b) :
    Reds outer (C a) (C b) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (hC r) ih

theorem par_reds {context : Context} {t t' : Raw} (h : Par context t t') :
    Reds context t t' := by
  induction h with
  | fn _ ih => exact Reds.map Raw.fn Red.inFn ih
  | fnPair _ ih => exact Reds.map Raw.fnPair Red.inFnPair ih
  | block _ _ ihf ihg =>
      exact (Reds.map (Raw.block · _) Red.inBlockLeft ihf).trans
        (Reds.map (Raw.block _) Red.inBlockRight ihg)
  | pair _ _ ihu ihv =>
      exact (Reds.map (Raw.pair · _) Red.inPairLeft ihu).trans
        (Reds.map (Raw.pair _) Red.inPairRight ihv)
  | app _ _ _ ihf ihv =>
      exact (Reds.map (Raw.app · _) Red.inAppFn ihf).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)
  | applied hp _ _ ihb ihv =>
      exact (Reds.map (fun body ↦ .app (.fn body) _) (Red.inApplied hp) ihb).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)
  | define _ _ ihv ihb =>
      exact (Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)
  | apply _ hf hv pf pv ha ihf ihv =>
      exact ((Reds.map (Raw.app · _) Red.inAppFn ihf).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)).trans
        (.single (.apply (par_value pf hf) (par_value pv hv) ha))
  | substitute hv hp _ pv ihb ihv =>
      exact ((Reds.map (fun body ↦ .app (.fn body) _) (Red.inApplied hp) ihb).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)).trans
        (.single (.apply rfl (par_value pv hv) rfl))
  | known hk pv =>
      cases par_hasPassed hk pv
      exact .single (.known hk)
  | failFn => exact .single (.fail rfl)
  | failArg => exact .single (.fail (hasFailingPart_app_fail _))
  | failLeft => exact .single (.fail rfl)
  | failRight => exact .single (.fail (hasFailingPart_pair_fail _))
  | unfold hv pv _ ihv ihb =>
      exact ((Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)).trans
        (.single (.unfold (par_value pv hv)))
  | _ => exact .refl _

theorem par_of_hasFailingPart {context : Context} {t : Raw} (h : t.hasFailingPart = true) :
    Par context t .fail := by
  unfold Raw.hasFailingPart at h
  split at h
  · exact .failFn
  · exact .failArg
  · exact .failLeft
  · exact .failRight
  · cases h

theorem red_par {context : Context} {t t' : Raw} (h : Red context t t') :
    Par context t t' := by
  induction h with
  | apply hf hv ha => exact par_app_apply hf hv (par_refl _ _) (par_refl _ _) ha
  | fail h => exact par_of_hasFailingPart h
  | unfold hv => exact .unfold hv (par_refl _ _) (par_refl _ _)
  | known hk => exact .known hk (par_refl _ _)
  | inFn _ ih => exact .fn ih
  | inFnPair _ ih => exact .fnPair ih
  | inBlockLeft _ ih => exact .block ih (par_refl _ _)
  | inBlockRight _ ih => exact .block (par_refl _ _) ih
  | inPairLeft _ ih => exact .pair ih (par_refl _ _)
  | inPairRight _ ih => exact .pair (par_refl _ _) ih
  | inAppFn _ ih => exact par_app ih (par_refl _ _)
  | inAppArg _ ih => exact par_app (par_refl _ _) ih
  | inApplied hp _ ih => exact .applied hp ih (par_refl _ _)
  | inDefineValue _ ih => exact .define ih (par_refl _ _)
  | inDefineBody _ ih => exact .define (par_refl _ _) ih

theorem strip {context : Context} {t a b : Raw} (ha : Par context t a)
    (hb : Reds context t b) : ∃ c, Reds context a c ∧ Par context b c := by
  induction hb generalizing a with
  | refl => exact ⟨a, .refl _, ha⟩
  | step r _ ih =>
      obtain ⟨c, h1, h2⟩ := ih (par_dev (red_par r) _ (Context.Within.refl _))
      exact ⟨c, (par_reds (par_dev ha _ (Context.Within.refl _))).trans h1, h2⟩

theorem confluence {context : Context} {t a b : Raw} (ha : Reds context t a)
    (hb : Reds context t b) : ∃ c, Reds context a c ∧ Reds context b c := by
  induction ha generalizing b with
  | refl => exact ⟨b, hb, .refl _⟩
  | step r _ ih =>
      obtain ⟨d, h1, h2⟩ := strip (red_par r) hb
      obtain ⟨c, h3, h4⟩ := ih h1
      exact ⟨c, h3, (par_reds h2).trans h4⟩

end Core
