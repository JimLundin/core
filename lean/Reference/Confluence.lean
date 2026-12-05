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
  | .reply _ _ => .lit 0
  | .fnOf _ _ => .fn .unit
  | .host h _ => .host h false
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
  | .reply _ _ => .lit 0
  | .fnOf _ _ => .fnOf .int .unit
  | t => t

theorem top_eq_lit {t : Raw} (h : t.top = .lit 0) :
    (∃ n, t = .lit n) ∨ ∃ a i, t = .reply a i := by
  cases t <;> simp [Raw.top] at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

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
    (h11 : ∀ i, f = .int → v = .reply .int i → False)
    (h13 : f = .unitMap → v = .unit → False)
    (h14 : ∀ a b n, f = .fnOf a b → v = .lit n → False)
    (h15 : ∀ a b c i, f = .fnOf a b → v = .reply c i → False)
    (hw : v.waits = false) (hf : f'.hd = f.hd) (hv : v'.top = v.top) :
    Raw.apply f' v' = some .fail := by
  have hw' : v'.waits = false := by rw [← waits_top, hv, waits_top, hw]
  unfold Raw.apply
  split
  case h_15 => simp [hw']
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
  case h_5.fnOf | h_6.fnOf =>
    rcases top_eq_lit hv.symm with ⟨n, rfl⟩ | ⟨a, i, rfl⟩
    · exact h14 _ _ _ rfl rfl
    · exact h15 _ _ _ _ rfl rfl
  case h_7.op => subst hf; exact h9 _ rfl
  case h_8.int | h_9.int =>
    rcases top_eq_lit hv.symm with ⟨n, rfl⟩ | ⟨a, i, rfl⟩
    · exact h10 _ rfl rfl
    · cases a; exact h11 i rfl rfl
  case h_10.unitMap => cases top_eq_unit hv.symm; exact h13 rfl rfl
  case h_11.first => exact h2 rfl
  case h_12.second => exact h3 rfl
  case h_13.name => exact h4 _ rfl
  case h_14.define => exact h5 _ _ rfl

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


theorem eval_const {o : Op} {w : View} {r : Raw} (h : o.eval w = some r) : r.isConst = true := by
  unfold Op.eval at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals first | rfl | exact ints_const _ _ _

theorem const_lift {r : Raw} (h : r.isConst = true) (c : Nat) : r.lift c = r := by
  induction r <;> simp_all [Raw.isConst, Raw.lift]
  case app f _ _ _ => cases f <;> simp_all [Raw.isCase, Raw.lift]

theorem const_subst {r : Raw} (h : r.isConst = true) (j : Nat) (s : Raw) : r.subst j s = r := by
  induction r <;> simp_all [Raw.isConst, Raw.subst]
  case app f _ _ _ => cases f <;> simp_all [Raw.isCase, Raw.subst]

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

theorem parts_result {u v r x : Raw} (h : (if u.parts v = true then some x else none) = some r) :
    u.parts v = true ∧ x = r := by
  cases hs : u.parts v <;> simp_all

theorem parts_of_settled {u : Raw} (h : u.settled = true) (v : Raw) : u.parts v = true := by
  cases u <;> simp_all [Raw.parts, Raw.settled]

theorem parts_cases {u v : Raw} (h : u.parts v = true) :
    u.settled = true ∨ u = .input ∧ ∃ a b, v = .fnOf a b := by
  unfold Raw.parts at h
  split at h
  · exact .inr ⟨rfl, ⟨_, _, rfl⟩⟩
  · exact .inl h

theorem settled_lift {u : Raw} (h : u.settled = true) (c : Nat) : (u.lift c).settled = true := by
  cases u with
  | pair x y =>
      cases x with
      | host h m => cases m <;> simp_all [Raw.settled, Raw.lift]
      | _ => simp_all [Raw.settled, Raw.lift]
  | _ => simp_all [Raw.settled, Raw.lift]

theorem settled_subst {u : Raw} (h : u.settled = true) (j : Nat) (s : Raw) :
    (u.subst j s).settled = true := by
  cases u with
  | pair x y =>
      cases x with
      | host h m => cases m <;> simp_all [Raw.settled, Raw.subst]
      | _ => simp_all [Raw.settled, Raw.subst]
  | _ => simp_all [Raw.settled, Raw.subst]

theorem settled_liftReply {u : Raw} (h : u.settled = true) (c : Nat) :
    (u.liftReply c).settled = true := by
  cases u with
  | pair x y =>
      cases x with
      | host h m => cases m <;> simp_all [Raw.settled, Raw.liftReply]
      | _ =>
          simp only [Raw.liftReply]
          (try split) <;> simp_all [Raw.settled]
  | _ =>
      simp only [Raw.liftReply]
      (try split) <;> simp_all [Raw.settled]

theorem parts_lift {u v : Raw} (h : u.parts v = true) (c : Nat) :
    (u.lift c).parts (v.lift c) = true := by
  rcases parts_cases h with hs | ⟨rfl, ⟨a', b, rfl⟩⟩
  · exact parts_of_settled (settled_lift hs c) _
  · rfl

theorem parts_subst {u v : Raw} (h : u.parts v = true) (j : Nat) (s : Raw) :
    (u.subst j s).parts (v.subst j s) = true := by
  rcases parts_cases h with hs | ⟨rfl, ⟨a', b, rfl⟩⟩
  · exact parts_of_settled (settled_subst hs j s) _
  · rfl

theorem parts_liftReply {u v : Raw} (h : u.parts v = true) (c : Nat) :
    (u.liftReply c).parts (v.liftReply c) = true := by
  rcases parts_cases h with hs | ⟨rfl, ⟨a', b, rfl⟩⟩
  · exact parts_of_settled (settled_liftReply hs c) _
  · rfl

theorem apply_lift (f v r : Raw) (c : Nat) (h : Raw.apply f v = some r) :
    Raw.apply (f.lift c) (v.lift c) = some (r.lift c) := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 => simp [Raw.apply, Raw.lift, lift_subst_hi _ 0 c _ (Nat.zero_le _)]
  case h_2 =>
    obtain ⟨hs, rfl⟩ := parts_result h
    simp [Raw.apply, Raw.lift, parts_lift hs, lift_subst_hi _ 0 c _ (Nat.zero_le _),
      lift_subst_hi _ 0 (c + 1) _ (Nat.zero_le _), lift_lift _ 0 c (Nat.zero_le _)]
  case h_5 | h_6 => simp [Raw.apply, Raw.lift, lift_substReply]
  case h_7 =>
    obtain ⟨hw, he⟩ := op_result h
    simp [Raw.apply, Raw.lift, waits_lift, view_lift, hw, he, const_lift (eval_const he)]
  case h_15 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hw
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
    obtain ⟨hs, rfl⟩ := parts_result h
    simp [Raw.apply, Raw.subst, parts_subst hs, subst_subst _ 0 j _ _ (Nat.zero_le _),
      subst_subst _ 0 (j + 1) _ _ (Nat.zero_le _), lift_subst_lo _ 0 j _ (Nat.zero_le _)]
  case h_5 | h_6 => simp [Raw.apply, Raw.subst, substReply_subst]
  case h_7 =>
    obtain ⟨hw, he⟩ := op_result h
    simp [Raw.apply, Raw.subst, waits_subst _ _ _ hv hw, view_subst _ _ _ hw, he,
      const_subst (eval_const he)]
  case h_15 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hw
      (hd_subst _ _ _ (by assumption)) (top_subst _ _ _ hv hw)
  all_goals simp [Raw.apply, Raw.subst]

theorem isValue_liftReply (t : Raw) : ∀ c, (t.liftReply c).isValue = t.isValue := by
  induction t with
  | app f v ihf ihv =>
    intro c
    cases f <;> simp only [Raw.liftReply] <;> (try split) <;> simp_all [Raw.isValue]
  | pair u v ihu ihv => intro c; simp_all [Raw.liftReply, Raw.isValue]
  | define v b ihv ihb => intro c; simp_all [Raw.liftReply, Raw.isValue]
  | reply a n => intro c; simp only [Raw.liftReply]; split <;> rfl
  | _ => intro c; simp_all [Raw.liftReply, Raw.isValue]

theorem waits_liftReply (t : Raw) : ∀ c, (t.liftReply c).waits = t.waits := by
  induction t with
  | app f v ihf ihv =>
    intro c
    cases f <;> simp only [Raw.liftReply] <;> (try split) <;> simp_all [Raw.waits]
  | pair u v ihu ihv => intro c; simp_all [Raw.liftReply, Raw.waits]
  | reply a n => intro c; simp only [Raw.liftReply]; split <;> rfl
  | _ => intro c; simp_all [Raw.liftReply, Raw.waits]

theorem val_liftReply (t : Raw) (c : Nat) : (t.liftReply c).val = t.val := by
  cases t
  case reply a n => simp only [Raw.liftReply]; split <;> rfl
  all_goals rfl

theorem view_liftReply (t : Raw) (c : Nat) : (t.liftReply c).view = t.view := by
  cases t
  case reply a n => simp only [Raw.liftReply]; split <;> rfl
  case pair u w => simp [Raw.liftReply, Raw.view, val_liftReply]
  all_goals rfl

theorem hd_liftReply (t : Raw) (c : Nat) : (t.liftReply c).hd = t.hd := by
  cases t
  case reply a n => simp only [Raw.liftReply]; split <;> rfl
  all_goals rfl

theorem top_liftReply (t : Raw) : ∀ c, (t.liftReply c).top = t.top := by
  induction t with
  | reply a n => intro c; simp only [Raw.liftReply]; split <;> rfl
  | pair u v ihu ihv => intro c; simp [Raw.liftReply, Raw.top, ihu, ihv]
  | app f v ihf ihv => intro c; simp [Raw.liftReply, Raw.top, ihf, ihv]
  | _ => intro c; rfl

theorem const_liftReply {r : Raw} (h : r.isConst = true) (c : Nat) : r.liftReply c = r := by
  induction r <;> simp_all [Raw.isConst, Raw.liftReply]
  case app f _ _ _ => cases f <;> simp_all [Raw.isCase, Raw.liftReply]

theorem apply_liftReply (f v r : Raw) (c : Nat) (h : Raw.apply f v = some r) :
    Raw.apply (f.liftReply c) (v.liftReply c) = some (r.liftReply c) := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 => simp [Raw.apply, Raw.liftReply, subst_liftReply]
  case h_2 =>
    obtain ⟨hs, rfl⟩ := parts_result h
    simp [Raw.apply, Raw.liftReply, parts_liftReply hs, subst_liftReply, liftReply_lift]
  case h_5 => simp [Raw.apply, Raw.liftReply, liftReply_substReply_hi _ 0 c _ (Nat.zero_le _)]
  case h_6 =>
    simp only [Raw.liftReply]
    split <;> simp [Raw.apply, liftReply_substReply_hi _ 0 c _ (Nat.zero_le _), Raw.liftReply, *]
  case h_7 =>
    obtain ⟨hw, he⟩ := op_result h
    simp [Raw.apply, Raw.liftReply, waits_liftReply, view_liftReply, hw, he,
      const_liftReply (eval_const he)]
  case h_9 => simp only [Raw.liftReply]; split <;> simp [Raw.apply]
  case h_15 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    refine apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hw
      (hd_liftReply _ _) (top_liftReply _ _)
  all_goals simp [Raw.apply, Raw.liftReply]

theorem fits_cases {s : Raw} (hs : Atom.fits .int s = true) :
    (∃ n, s = .lit n) ∨ ∃ i, s = .reply .int i := by
  cases s with
  | lit n => exact .inl ⟨n, rfl⟩
  | reply a i => cases a; exact .inr ⟨i, rfl⟩
  | _ => simp [Atom.fits] at hs

theorem fits_lift {s : Raw} (hs : Atom.fits .int s = true) (c : Nat) : s.lift c = s := by
  rcases fits_cases hs with ⟨n, rfl⟩ | ⟨i, rfl⟩ <;> rfl

theorem fits_liftReply {s : Raw} (hs : Atom.fits .int s = true) (c : Nat) :
    Atom.fits .int (s.liftReply c) = true := by
  rcases fits_cases hs with ⟨n, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · simp only [Raw.liftReply]; split <;> rfl

theorem settled_substReply {s u : Raw} (hs : Atom.fits .int s = true) (h : u.settled = true)
    (j : Nat) : (u.substReply j s).settled = true := by
  cases u with
  | pair x y =>
      cases x with
      | host h m => cases m <;> simp_all [Raw.settled, Raw.substReply]
      | _ =>
          simp only [Raw.substReply]
          (try repeat' split) <;> simp_all [Raw.settled]
          all_goals rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;> rfl
  | _ =>
      simp only [Raw.substReply]
      (try repeat' split) <;> simp_all [Raw.settled]
      all_goals rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;> rfl

theorem parts_substReply {s u v : Raw} (hs : Atom.fits .int s = true) (h : u.parts v = true)
    (j : Nat) : (u.substReply j s).parts (v.substReply j s) = true := by
  rcases parts_cases h with hu | ⟨rfl, ⟨a', b, rfl⟩⟩
  · exact parts_of_settled (settled_substReply hs hu j) _
  · rfl

theorem isValue_substReply {s : Raw} (hs : Atom.fits .int s = true) (t : Raw) :
    ∀ j, (t.substReply j s).isValue = t.isValue := by
  induction t with
  | app f v ihf ihv =>
    intro j
    cases f <;> simp only [Raw.substReply] <;> (repeat' split) <;>
      (try rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩) <;> simp_all [Raw.isValue]
  | pair u v ihu ihv => intro j; simp_all [Raw.substReply, Raw.isValue]
  | define v b ihv ihb => intro j; simp [Raw.substReply, Raw.isValue, fits_lift hs, ihv, ihb]
  | reply a n =>
    intro j
    rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [Raw.substReply] <;> repeat' split
    all_goals rfl
  | _ => intro j; simp_all [Raw.substReply, Raw.isValue]

theorem waits_substReply {s : Raw} (hs : Atom.fits .int s = true) (t : Raw) :
    ∀ j, (t.substReply j s).waits = t.waits := by
  induction t with
  | app f v ihf ihv =>
    intro j
    cases f <;> simp only [Raw.substReply] <;> (repeat' split) <;>
      (try rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩) <;> simp_all [Raw.waits]
  | pair u v ihu ihv => intro j; simp_all [Raw.substReply, Raw.waits]
  | reply a n =>
    intro j
    rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [Raw.substReply] <;> repeat' split
    all_goals rfl
  | _ => intro j; simp_all [Raw.substReply, Raw.waits]

theorem top_substReply {s : Raw} (hs : Atom.fits .int s = true) (t : Raw) :
    ∀ j, (t.substReply j s).top = t.top := by
  induction t with
  | reply a n =>
    intro j
    rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [Raw.substReply] <;> repeat' split
    all_goals rfl
  | pair u v ihu ihv => intro j; simp [Raw.substReply, Raw.top, ihu, ihv]
  | app f v ihf ihv => intro j; simp [Raw.substReply, Raw.top, ihf, ihv]
  | _ => intro j; rfl

theorem hd_substReply {s : Raw} (hs : Atom.fits .int s = true) (t : Raw) (j : Nat) :
    (t.substReply j s).hd = t.hd := by
  cases t
  case reply a n =>
    rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [Raw.substReply] <;> repeat' split
    all_goals rfl
  all_goals rfl

theorem const_substReply {r : Raw} (h : r.isConst = true) (j : Nat) (s : Raw) :
    r.substReply j s = r := by
  induction r <;> simp_all [Raw.isConst, Raw.substReply]
  case app f _ _ _ => cases f <;> simp_all [Raw.isCase, Raw.substReply]

theorem val_substReply {s : Raw} (hs : Atom.fits .int s = true) (t : Raw) (j : Nat) :
    (t.substReply j s).val = t.val ∨ (t.val = .reply ∧ ∃ m, (t.substReply j s).val = .int m) := by
  cases t
  case reply a n =>
    rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [Raw.substReply] <;> repeat' split
    all_goals simp [Raw.val]
  all_goals exact .inl rfl

theorem eval_substReply {o : Op} {a a' b b' : Val} {r : Raw}
    (ha : a' = a ∨ (a = .reply ∧ ∃ m, a' = .int m))
    (hb : b' = b ∨ (b = .reply ∧ ∃ m, b' = .int m))
    (h : o.eval (.two a b) = some r) : o.eval (.two a' b') = some r := by
  rcases ha with rfl | ⟨rfl, m, rfl⟩ <;> rcases hb with rfl | ⟨rfl, k, rfl⟩
  · exact h
  · cases a' <;> simp_all [Op.eval, Val.intLike]
  · cases b' <;> simp_all [Op.eval, Val.intLike]
  · simp_all [Op.eval, Val.intLike]

theorem eval_view_substReply {s : Raw} (hs : Atom.fits .int s = true) (v : Raw) (j : Nat)
    {o : Op} {r : Raw} (h : o.eval v.view = some r) : o.eval (v.substReply j s).view = some r := by
  cases v
  case pair u w =>
    simp only [Raw.substReply, Raw.view] at h ⊢
    exact eval_substReply (val_substReply hs u j) (val_substReply hs w j) h
  case reply a n =>
    rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [Raw.substReply] <;> repeat' split
    all_goals simp_all [Raw.view, Raw.val, Op.eval]
  all_goals exact h

theorem apply_substReply {s : Raw} (hs : Atom.fits .int s = true) (f v r : Raw) (j : Nat)
    (h : Raw.apply f v = some r) :
    Raw.apply (f.substReply j s) (v.substReply j s) = some (r.substReply j s) := by
  unfold Raw.apply at h
  split at h <;> (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals try subst h
  case h_1 => simp [Raw.apply, Raw.substReply, subst_substReply]
  case h_2 =>
    obtain ⟨hu, rfl⟩ := parts_result h
    simp [Raw.apply, Raw.substReply, parts_substReply hs hu, subst_substReply, lift_substReply]
  case h_5 => simp [Raw.apply, Raw.substReply, substReply_substReply _ 0 j _ _ (Nat.zero_le _)]
  case h_6 =>
    simp only [Raw.substReply]
    rw [substReply_substReply _ 0 j _ _ (Nat.zero_le _)]
    simp only [Raw.substReply]
    repeat' split
    · rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;> simp [Raw.apply, *]
    all_goals simp [Raw.apply, *]
  case h_7 =>
    obtain ⟨hw, he⟩ := op_result h
    simp [Raw.apply, Raw.substReply, waits_substReply hs, hw, eval_view_substReply hs _ _ he,
      const_substReply (eval_const he)]
  case h_9 =>
    simp only [Raw.substReply]
    repeat' split
    · rcases fits_cases hs with ⟨m, rfl⟩ | ⟨i, rfl⟩ <;> simp [Raw.apply]
    all_goals simp [Raw.apply]
  case h_15 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    exact apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hw
      (hd_substReply hs _ _) (top_substReply hs _ _)
  all_goals simp [Raw.apply, Raw.substReply]

theorem wrapped_cases {u v p : Raw} (h : Raw.wrapped u v = some p) :
    (u = .input ∧ ∃ b, v = .fn b ∧ p = .pair .input (.fnOf .int (b.hold .int))) ∨
    ∃ k a b, u = .pair (.host k false) a ∧ a.isValue = true ∧ v = .fn b ∧
      p = .pair (.pair (.host k true) a) (Raw.guarded k b) := by
  unfold Raw.wrapped at h
  split at h
  · simp only [Option.some.injEq] at h; exact .inl ⟨rfl, _, rfl, h.symm⟩
  · split at h
    · simp only [Option.some.injEq] at h
      exact .inr ⟨_, _, _, rfl, by assumption, rfl, h.symm⟩
    · simp at h
  · simp at h

theorem wrapped_lift {u v p : Raw} (h : Raw.wrapped u v = some p) (c : Nat) :
    Raw.wrapped (u.lift c) (v.lift c) = some (p.lift c) := by
  rcases wrapped_cases h with ⟨rfl, b, rfl, rfl⟩ | ⟨k, a, b, rfl, ha, rfl, rfl⟩
  · simp [Raw.wrapped, Raw.lift, lift_hold]
  · simp [Raw.wrapped, Raw.lift, lift_guarded, isValue_lift, ha]

theorem wrapped_subst {u v p : Raw} (h : Raw.wrapped u v = some p) (j : Nat) {s : Raw}
    (hs : s.isValue = true) : Raw.wrapped (u.subst j s) (v.subst j s) = some (p.subst j s) := by
  rcases wrapped_cases h with ⟨rfl, b, rfl, rfl⟩ | ⟨k, a, b, rfl, ha, rfl, rfl⟩
  · simp [Raw.wrapped, Raw.subst, subst_hold]
  · simp [Raw.wrapped, Raw.subst, subst_guarded, isValue_subst _ _ _ ha hs]

theorem wrapped_liftReply {u v p : Raw} (h : Raw.wrapped u v = some p) (c : Nat) :
    Raw.wrapped (u.liftReply c) (v.liftReply c) = some (p.liftReply c) := by
  rcases wrapped_cases h with ⟨rfl, b, rfl, rfl⟩ | ⟨k, a, b, rfl, ha, rfl, rfl⟩
  · simp [Raw.wrapped, Raw.liftReply, liftReply_hold]
  · simp [Raw.wrapped, Raw.liftReply, liftReply_guarded, isValue_liftReply, ha]

theorem wrapped_substReply {u v p s : Raw} (h : Raw.wrapped u v = some p) (j : Nat)
    (hs : Atom.fits .int s = true) :
    Raw.wrapped (u.substReply j s) (v.substReply j s) = some (p.substReply j s) := by
  rcases wrapped_cases h with ⟨rfl, b, rfl, rfl⟩ | ⟨k, a, b, rfl, ha, rfl, rfl⟩
  · simp [Raw.wrapped, Raw.substReply, substReply_hold]
  · simp [Raw.wrapped, Raw.substReply, substReply_guarded, isValue_substReply hs, ha]

theorem wrapped_settled {u v p : Raw} (h : Raw.wrapped u v = some p) : u.settled = false := by
  rcases wrapped_cases h with ⟨rfl, -⟩ | ⟨k, a, b, rfl, -⟩ <;> rfl

theorem wrapped_fn {u v p : Raw} (h : Raw.wrapped u v = some p) : ∃ b, v = .fn b := by
  rcases wrapped_cases h with ⟨-, b, rfl, -⟩ | ⟨k, a, b, -, -, rfl, -⟩ <;> exact ⟨_, rfl⟩

theorem wrapped_result {u v p : Raw} (h : Raw.wrapped u v = some p) :
    p.isValue = u.isValue ∧ p.settled = true ∧ p.top = (Raw.pair u v).top ∧
      p.view = (Raw.pair u v).view := by
  rcases wrapped_cases h with ⟨rfl, b, rfl, rfl⟩ | ⟨k, a, b, rfl, ha, rfl, rfl⟩ <;>
    simp [Raw.isValue, Raw.settled, Raw.top, Raw.view, Raw.val, Raw.guarded, *]

inductive Par : Raw → Raw → Prop where
  | name (n : Nat) : Par (.name n) (.name n)
  | noArms : Par .noArms .noArms
  | unit : Par .unit .unit
  | first : Par .first .first
  | second : Par .second .second
  | fail : Par .fail .fail
  | lit (n : Int) : Par (.lit n) (.lit n)
  | int : Par .int .int
  | unitMap : Par .unitMap .unitMap
  | op (o : Op) : Par (.op o) (.op o)
  | host (h : HostOp) (m : Bool) : Par (.host h m) (.host h m)
  | input : Par .input .input
  | reply (a : Atom) (n : Nat) : Par (.reply a n) (.reply a n)
  | fn {b b' : Raw} : Par b b' → Par (.fn b) (.fn b')
  | fnPair {b b' : Raw} : Par b b' → Par (.fnPair b) (.fnPair b')
  | fnOf {a : Atom} {b b' : Raw} : Par b b' → Par (.fnOf a b) (.fnOf a b')
  | block {f f' g g' : Raw} : Par f f' → Par g g' → Par (.block f g) (.block f' g')
  | pair {u u' v v' : Raw} : Par u u' → Par v v' → Par (.pair u v) (.pair u' v')
  | app {f f' v v' : Raw} : Par f f' → Par v v' → Par (.app f v) (.app f' v')
  | define {v v' b b' : Raw} : Par v v' → Par b b' → Par (.define v b) (.define v' b')
  | apply {f f' v v' r : Raw} : f.isValue = true → v.isValue = true → Par f f' → Par v v' →
      Raw.apply f' v' = some r → Par (.app f v) r
  | wrap {u u₀ v v₀ p : Raw} : Par u u₀ → Par v v₀ → Raw.wrapped u₀ v₀ = some p →
      Par (.pair u v) p
  | failFn {v : Raw} : Par (.app .fail v) .fail
  | failArg {f : Raw} : Par (.app f .fail) .fail
  | failLeft {v : Raw} : Par (.pair .fail v) .fail
  | failRight {u : Raw} : Par (.pair u .fail) .fail
  | unfold {v v' b b' : Raw} : v.isValue = true → Par v v' → Par b b' →
      Par (.define v b) (b'.subst 0 (.define v' v'))

theorem par_refl (t : Raw) : Par t t := by
  induction t with
  | name n => exact .name n
  | fn b ih => exact .fn ih
  | fnPair b ih => exact .fnPair ih
  | fnOf a b ih => exact .fnOf ih
  | block f g ihf ihg => exact .block ihf ihg
  | noArms => exact .noArms
  | app f v ihf ihv => exact .app ihf ihv
  | pair u v ihu ihv => exact .pair ihu ihv
  | unit => exact .unit
  | first => exact .first
  | second => exact .second
  | define v b ihv ihb => exact .define ihv ihb
  | fail => exact .fail
  | lit n => exact .lit n
  | int => exact .int
  | unitMap => exact .unitMap
  | op o => exact .op o
  | host h m => exact .host h m
  | input => exact .input
  | reply a n => exact .reply a n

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
  | wrap _ _ hw ihu _ =>
      intro hv
      simp only [Raw.isValue, Bool.and_eq_true] at hv
      rw [(wrapped_result hw).1]; exact ihu hv.1
  | failFn => intro hv; simp [Raw.isValue] at hv
  | failArg => intro hv; have := (isValue_app hv).2; simp [Raw.isValue] at this
  | failLeft => intro hv; simp [Raw.isValue] at hv
  | failRight => intro hv; simp [Raw.isValue] at hv
  | _ => intro hv; simp_all [Raw.isValue]

theorem par_lift {t t' : Raw} (h : Par t t') : ∀ c, Par (t.lift c) (t'.lift c) := by
  induction h with
  | name n => intro c; simp only [Raw.lift]; split <;> exact .name _
  | fn _ ih => intro c; exact .fn (ih _)
  | fnPair _ ih => intro c; exact .fnPair (ih _)
  | fnOf _ ih => intro c; exact .fnOf (ih _)
  | block _ _ ihf ihg => intro c; exact .block (ihf _) (ihg _)
  | pair _ _ ihu ihv => intro c; exact .pair (ihu _) (ihv _)
  | app _ _ ihf ihv => intro c; exact .app (ihf _) (ihv _)
  | define _ _ ihv ihb => intro c; exact .define (ihv _) (ihb _)
  | apply hf hv _ _ ha ihf ihv =>
      intro c
      exact .apply (by rw [isValue_lift]; exact hf) (by rw [isValue_lift]; exact hv)
        (ihf c) (ihv c) (apply_lift _ _ _ c ha)
  | wrap _ _ hw ihu ihv => intro c; exact .wrap (ihu c) (ihv c) (wrapped_lift hw c)
  | failFn => intro c; exact .failFn
  | failArg => intro c; exact .failArg
  | failLeft => intro c; exact .failLeft
  | failRight => intro c; exact .failRight
  | unfold hv _ _ ihv ihb =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .unfold (by rw [isValue_lift]; exact hv) (ihv _) (ihb _)
  | _ => intro c; exact par_refl _

theorem par_liftReply {t t' : Raw} (h : Par t t') : ∀ c, Par (t.liftReply c) (t'.liftReply c) := by
  induction h with
  | reply a n => intro c; simp only [Raw.liftReply]; split <;> exact .reply _ _
  | fn _ ih => intro c; exact .fn (ih _)
  | fnPair _ ih => intro c; exact .fnPair (ih _)
  | fnOf _ ih => intro c; exact .fnOf (ih _)
  | block _ _ ihf ihg => intro c; exact .block (ihf _) (ihg _)
  | pair _ _ ihu ihv => intro c; exact .pair (ihu _) (ihv _)
  | app _ _ ihf ihv => intro c; exact .app (ihf _) (ihv _)
  | define _ _ ihv ihb => intro c; exact .define (ihv _) (ihb _)
  | apply hf hv _ _ ha ihf ihv =>
      intro c
      exact .apply (by rw [isValue_liftReply]; exact hf) (by rw [isValue_liftReply]; exact hv)
        (ihf c) (ihv c) (apply_liftReply _ _ _ c ha)
  | wrap _ _ hw ihu ihv => intro c; exact .wrap (ihu c) (ihv c) (wrapped_liftReply hw c)
  | failFn => intro c; exact .failFn
  | failArg => intro c; exact .failArg
  | failLeft => intro c; exact .failLeft
  | failRight => intro c; exact .failRight
  | unfold hv _ _ ihv ihb =>
      intro c
      rw [subst_liftReply]
      exact .unfold (by rw [isValue_liftReply]; exact hv) (ihv _) (ihb _)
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
  | fnOf _ ih =>
      intro j s s' hs hp
      exact .fnOf (ih _ _ _ (by rw [isValue_liftReply]; exact hs) (par_liftReply hp 0))
  | block _ _ ihf ihg => intro j s s' hs hp; exact .block (ihf j s s' hs hp) (ihg j s s' hs hp)
  | pair _ _ ihu ihv => intro j s s' hs hp; exact .pair (ihu j s s' hs hp) (ihv j s s' hs hp)
  | app _ _ ihf ihv => intro j s s' hs hp; exact .app (ihf j s s' hs hp) (ihv j s s' hs hp)
  | define _ _ ihv ihb =>
      intro j s s' hs hp
      have hs0 : (s.lift 0).isValue = true := by rw [isValue_lift]; exact hs
      exact .define (ihv _ _ _ hs0 (par_lift hp 0)) (ihb _ _ _ hs0 (par_lift hp 0))
  | apply hf hv pf pv ha ihf ihv =>
      intro j s s' hs hp
      exact .apply (isValue_subst _ _ _ hf hs) (isValue_subst _ _ _ hv hs)
        (ihf j s s' hs hp) (ihv j s s' hs hp)
        (apply_subst _ _ _ j s' (par_value pv hv) ha)
  | wrap _ _ hw ihu ihv =>
      intro j s s' hs hp
      exact .wrap (ihu j s s' hs hp) (ihv j s s' hs hp) (wrapped_subst hw j (par_value hp hs))
  | failFn => intro j s s' hs hp; exact .failFn
  | failArg => intro j s s' hs hp; exact .failArg
  | failLeft => intro j s s' hs hp; exact .failLeft
  | failRight => intro j s s' hs hp; exact .failRight
  | unfold hv _ _ ihv ihb =>
      intro j s s' hs hp
      have hs0 : (s.lift 0).isValue = true := by rw [isValue_lift]; exact hs
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .unfold (isValue_subst _ _ _ hv hs0) (ihv _ _ _ hs0 (par_lift hp 0))
        (ihb _ _ _ hs0 (par_lift hp 0))
  | _ => intro j s s' hs hp; exact par_refl _

theorem par_substReply {t t' : Raw} (h : Par t t') :
    ∀ j s, Atom.fits .int s = true → Par (t.substReply j s) (t'.substReply j s) := by
  induction h with
  | reply a n =>
      intro j s hs
      simp only [Raw.substReply]
      repeat' split
      all_goals exact par_refl _
  | fn _ ih => intro j s hs; simp only [Raw.substReply, fits_lift hs]; exact .fn (ih _ _ hs)
  | fnPair _ ih =>
      intro j s hs; simp only [Raw.substReply, fits_lift hs]; exact .fnPair (ih _ _ hs)
  | fnOf _ ih => intro j s hs; exact .fnOf (ih _ _ (fits_liftReply hs 0))
  | block _ _ ihf ihg => intro j s hs; exact .block (ihf j s hs) (ihg j s hs)
  | pair _ _ ihu ihv => intro j s hs; exact .pair (ihu j s hs) (ihv j s hs)
  | app _ _ ihf ihv => intro j s hs; exact .app (ihf j s hs) (ihv j s hs)
  | define _ _ ihv ihb =>
      intro j s hs
      simp only [Raw.substReply, fits_lift hs]
      exact .define (ihv _ _ hs) (ihb _ _ hs)
  | apply hf hv _ _ ha ihf ihv =>
      intro j s hs
      exact .apply (by rw [isValue_substReply hs]; exact hf)
        (by rw [isValue_substReply hs]; exact hv)
        (ihf j s hs) (ihv j s hs) (apply_substReply hs _ _ _ j ha)
  | wrap _ _ hw ihu ihv =>
      intro j s hs; exact .wrap (ihu j s hs) (ihv j s hs) (wrapped_substReply hw j hs)
  | failFn => intro j s hs; exact .failFn
  | failArg => intro j s hs; exact .failArg
  | failLeft => intro j s hs; exact .failLeft
  | failRight => intro j s hs; exact .failRight
  | unfold hv _ _ ihv ihb =>
      intro j s hs
      have e := fits_lift hs 0
      simp only [Raw.substReply, e]
      rw [subst_substReply, e]
      simp only [Raw.substReply, e]
      exact .unfold (by rw [isValue_substReply hs]; exact hv) (ihv _ _ hs) (ihb _ _ hs)
  | _ => intro j s hs; exact par_refl _

theorem par_hold (a : Atom) {b b' : Raw} (h : Par b b') : Par (b.hold a) (b'.hold a) :=
  par_subst (par_liftReply h 0) 0 _ _ rfl (.reply a 0)

theorem par_settled {u u' : Raw} (h : Par u u') (hv : u.isValue = true)
    (hs : u.settled = true) : u'.settled = true := by
  cases h with
  | apply _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | unfold => simp [Raw.settled] at hs
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | wrap _ _ hw => exact (wrapped_result hw).2.1
  | pair pu pw =>
      simp only [Raw.isValue, Bool.and_eq_true] at hv
      cases pu with
      | apply _ _ hf _ ha =>
          rcases (isValue_app hv.1).1 with rfl | rfl
          · cases par_first hf; simp [Raw.apply] at ha
          · cases par_second hf; simp [Raw.apply] at ha
      | unfold => simp [Raw.settled] at hs
      | failArg => have := (isValue_app hv.1).2; simp [Raw.isValue] at this
      | host k m => cases m <;> simp_all [Raw.settled]
      | wrap _ _ hw' =>
          rcases wrapped_cases hw' with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩ <;> rfl
      | _ => first | rfl | simp_all [Raw.settled]
  | _ => first | rfl | simp_all [Raw.settled, Raw.isValue]

theorem par_input {t : Raw} (h : Par .input t) : t = .input := by cases h; rfl

theorem par_fnOf {a : Atom} {b t : Raw} (h : Par (.fnOf a b) t) : ∃ c, t = .fnOf a c ∧ Par b c := by
  cases h with
  | fnOf h => exact ⟨_, rfl, h⟩

theorem par_parts {u u' v v' : Raw} (pu : Par u u') (pv : Par v v') (hu : u.isValue = true)
    (h : u.parts v = true) : u'.parts v' = true := by
  rcases parts_cases h with hs | ⟨rfl, ⟨a', b, rfl⟩⟩
  · exact parts_of_settled (par_settled pu hu hs) _
  · cases par_input pu
    obtain ⟨c, rfl, -⟩ := par_fnOf pv
    rfl

theorem par_fn {b t : Raw} (h : Par (.fn b) t) : ∃ c, t = .fn c ∧ Par b c := by
  cases h with
  | fn h => exact ⟨_, rfl, h⟩

theorem par_guarded (k : HostOp) {b b' : Raw} (h : Par b b') :
    Par (Raw.guarded k b) (Raw.guarded k b') :=
  .fn (.app (par_lift (.fn h) 0) (par_refl _))

theorem par_hostOp {k : HostOp} {a t : Raw} (h : Par (.pair (.host k false) a) t)
    (ha : a.isValue = true) : ∃ a', t = .pair (.host k false) a' ∧ Par a a' := by
  cases h with
  | pair ph pa => cases ph; exact ⟨_, rfl, pa⟩
  | wrap ph _ hw => cases ph; simp [Raw.wrapped] at hw
  | failRight => simp [Raw.isValue] at ha

theorem par_wrapped {u₀ v₀ p u₁ v₁ : Raw} (hw : Raw.wrapped u₀ v₀ = some p) (pu : Par u₀ u₁)
    (pv : Par v₀ v₁) : ∃ p₁, Raw.wrapped u₁ v₁ = some p₁ ∧ Par p p₁ := by
  rcases wrapped_cases hw with ⟨rfl, b, rfl, rfl⟩ | ⟨k, a, b, rfl, ha, rfl, rfl⟩
  · cases par_input pu
    obtain ⟨c, rfl, pc⟩ := par_fn pv
    exact ⟨_, rfl, .pair .input (.fnOf (par_hold .int pc))⟩
  · obtain ⟨c, rfl, pc⟩ := par_fn pv
    obtain ⟨a', rfl, pa⟩ := par_hostOp pu ha
    exact ⟨_, by simp [Raw.wrapped, par_value pa ha],
      .pair (.pair (.host k true) pa) (par_guarded k pc)⟩

theorem par_hd {f f' : Raw} (h : Par f f') (hv : f.isValue = true)
    (hd : ∀ a b, f = .define a b → False) : f'.hd = f.hd := by
  cases h with
  | apply _ _ hf _ ha =>
      rcases (isValue_app hv).1 with rfl | rfl
      · cases par_first hf; simp [Raw.apply] at ha
      · cases par_second hf; simp [Raw.apply] at ha
  | unfold => exact absurd rfl (hd _ _)
  | wrap _ _ hw => rcases wrapped_cases hw with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩ <;> rfl
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => first | rfl | simp [Raw.isValue] at hv

theorem par_top {v v' : Raw} (h : Par v v') : v.isValue = true → v.waits = false →
    v'.top = v.top := by
  induction h with
  | apply _ _ hf pv ha =>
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
  | wrap _ _ hp ihu ihv =>
      intro hv hw
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      rw [(wrapped_result hp).2.2.1]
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
  | wrap _ _ hw => rcases wrapped_cases hw with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩ <;> rfl
  | unfold => simp [Raw.waits] at hw
  | failArg => have := (isValue_app hv).2; simp [Raw.isValue] at this
  | _ => rfl

theorem par_view {t t' : Raw} (h : Par t t') (hv : t.isValue = true) (hw : t.waits = false) :
    t'.view = t.view := by
  cases h with
  | pair pu pw =>
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      simp [Raw.view, par_val pu hv.1 hw.1, par_val pw hv.2 hw.2]
  | wrap pu pw hp =>
      simp only [Raw.isValue, Raw.waits, Bool.and_eq_true, Bool.or_eq_false_iff] at hv hw
      rw [(wrapped_result hp).2.2.2]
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
    obtain ⟨hs, rfl⟩ := parts_result h
    simp only [Raw.isValue, Bool.and_eq_true] at hv
    cases pf with
    | fnPair pb =>
      cases pv with
      | pair pu pw =>
        exact ⟨_, by simp [Raw.apply, par_parts pu pw hv.1 hs],
          par_subst (par_subst pb 0 _ _ (by rw [isValue_lift]; exact hv.2)
          (par_lift pw 0)) 0 _ _ hv.1 pu⟩
      | wrap pu pw hp =>
          rcases parts_cases hs with hs | ⟨rfl, ⟨a', b, rfl⟩⟩
          · have := par_settled pu hv.1 hs; rw [wrapped_settled hp] at this; cases this
          · obtain ⟨c, hc, -⟩ := par_fnOf pw; obtain ⟨d, rfl⟩ := wrapped_fn hp; cases hc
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
  case h_5 =>
    cases pf with
    | fnOf pb => cases pv; exact ⟨_, rfl, par_substReply pb 0 _ rfl⟩
  case h_6 =>
    cases pf with
    | fnOf pb => cases pv; exact ⟨_, rfl, par_substReply pb 0 _ rfl⟩
  case h_15 =>
    obtain ⟨rfl, hw⟩ := catch_result h
    refine ⟨_, apply_catch (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hw
      (par_hd pf hf (by assumption)) (par_top pv hv hw), .fail⟩
  case h_7 =>
    obtain ⟨hw, he⟩ := op_result h
    cases pf
    have hw' : v'.waits = false := by rw [← waits_top, par_top pv hv hw, waits_top, hw]
    exact ⟨_, by simp [Raw.apply, hw', par_view pv hv hw, he], par_refl _⟩
  case h_8 | h_9 | h_10 => cases pf; cases pv; exact ⟨_, rfl, par_refl _⟩

def Raw.pairUp (u v : Raw) : Raw := (Raw.wrapped u v).getD (.pair u v)

def Raw.dev : Raw → Raw
  | .fn b => .fn b.dev
  | .fnPair b => .fnPair b.dev
  | .fnOf a b => .fnOf a b.dev
  | .block f g => .block f.dev g.dev
  | .pair u v => if u = .fail ∨ v = .fail then .fail else Raw.pairUp u.dev v.dev
  | .app f v =>
      if f = .fail ∨ v = .fail then .fail
      else if f.isValue && v.isValue then (Raw.apply f.dev v.dev).getD (.app f.dev v.dev)
      else .app f.dev v.dev
  | .define v b => if v.isValue then b.dev.subst 0 (.define v.dev v.dev) else .define v.dev b.dev
  | t => t

theorem value_ne_fail {t : Raw} (h : t.isValue = true) : t ≠ .fail := by
  rintro rfl; simp [Raw.isValue] at h

theorem par_dev {t t' : Raw} (h : Par t t') : Par t' t.dev := by
  induction h with
  | fn _ ih => exact .fn ih
  | fnPair _ ih => exact .fnPair ih
  | fnOf _ ih => exact .fnOf ih
  | block _ _ ihf ihg => exact .block ihf ihg
  | @pair u u' v v' pu pv ihu ihv =>
      simp only [Raw.dev]
      split
      · rename_i hc
        rcases hc with rfl | rfl
        · cases par_fail pu; exact .failLeft
        · cases par_fail pv; exact .failRight
      · simp only [Raw.pairUp]
        cases hw : Raw.wrapped u.dev v.dev with
        | some p => exact .wrap ihu ihv hw
        | none => exact .pair ihu ihv
  | @wrap u u₀ v v₀ p pu pv hw ihu ihv =>
      obtain ⟨p₁, hw₁, pp⟩ := par_wrapped hw ihu ihv
      simp only [Raw.dev]
      split
      · rename_i h
        obtain ⟨d, rfl⟩ := wrapped_fn hw
        rcases h with rfl | rfl
        · cases par_fail pu; simp [Raw.wrapped] at hw
        · cases par_fail pv
      · simp only [Raw.pairUp, hw₁, Option.getD_some]; exact pp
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
  | @apply f f' v v' r hf hv pf pv ha ihf ihv =>
      obtain ⟨r', ha', pr⟩ := par_apply (par_value pf hf) (par_value pv hv) ihf ihv ha
      simp [Raw.dev, value_ne_fail hf, value_ne_fail hv, hf, hv, ha', pr]
  | failFn => simp [Raw.dev]; exact .fail
  | failArg => simp [Raw.dev]; exact .fail
  | failLeft => simp [Raw.dev]; exact .fail
  | failRight => simp [Raw.dev]; exact .fail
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
  | fnOf _ ih => exact Reds.map (Raw.fnOf _) Red.inFnOf ih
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
  | apply hf hv pf pv ha ihf ihv =>
      exact ((Reds.map (Raw.app · _) Red.inAppFn ihf).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)).trans
        (.single (.apply (par_value pf hf) (par_value pv hv) ha))
  | wrap _ _ hw ihu ihv =>
      exact ((Reds.map (Raw.pair · _) Red.inPairLeft ihu).trans
        (Reds.map (Raw.pair _) Red.inPairRight ihv)).trans (.single (.wrap hw))
  | failFn => exact .single .failFn
  | failArg => exact .single .failArg
  | failLeft => exact .single .failLeft
  | failRight => exact .single .failRight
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
  | unfold hv => exact .unfold hv (par_refl _) (par_refl _)
  | wrap hw => exact .wrap (par_refl _) (par_refl _) hw
  | inFn _ ih => exact .fn ih
  | inFnPair _ ih => exact .fnPair ih
  | inFnOf _ ih => exact .fnOf ih
  | inBlockLeft _ ih => exact .block ih (par_refl _)
  | inBlockRight _ ih => exact .block (par_refl _) ih
  | inPairLeft _ ih => exact .pair ih (par_refl _)
  | inPairRight _ ih => exact .pair (par_refl _) ih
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
