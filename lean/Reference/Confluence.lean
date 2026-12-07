import Reference.Reduce
import Reference.Subst

namespace Core

theorem headIsIndex_lift (t : Raw) : ∀ c, (t.lift c).headIsIndex = t.headIsIndex := by
  induction t with
  | name n => intro c; simp only [Raw.lift]; split <;> rfl
  | app f v ihf _ => intro c; simp [Raw.lift, Raw.headIsIndex, ihf]
  | _ => intro c; rfl

theorem headIsIndex_subst {t : Raw} (h : t.headIsIndex = true) :
    ∀ j s, (t.subst j s).headIsIndex = true := by
  induction t with
  | app f v ihf _ =>
      intro j s
      simp only [Raw.headIsIndex] at h
      simp [Raw.subst, Raw.headIsIndex, ihf h]
  | _ => intro j s; simp_all [Raw.headIsIndex, Raw.subst]

theorem misses_lift (label : String) (t : Raw) (c : Nat) :
    (t.lift c).misses label = t.misses label := by
  cases t
  case name n => simp only [Raw.lift]; split <;> rfl
  all_goals rfl

theorem misses_subst {label : String} {t : Raw} (h : t.misses label = true) (j : Nat)
    (s : Raw) : (t.subst j s).misses label = true := by
  cases t <;> simp_all [Raw.misses, Raw.subst]

inductive Par : Raw → Raw → Prop where
  | name (n : Nat) : Par (.name n) (.name n)
  | index (label : String) : Par (.index label) (.index label)
  | empty : Par .empty .empty
  | fn {b b' : Raw} : Par b b' → Par (.fn b) (.fn b')
  | entry {label : String} {value value' rest rest' : Raw} : Par value value' →
      Par rest rest' → Par (.entry label value rest) (.entry label value' rest')
  | app {f f' v v' : Raw} : Par f f' → Par v v' → Par (.app f v) (.app f' v')
  | define {v v' b b' : Raw} : Par v v' → Par b b' → Par (.define v b) (.define v' b')
  | substitute {b b' v v' : Raw} : Par b b' → Par v v' →
      Par (.app (.fn b) v) (b'.subst 0 v')
  | found {label : String} {value value' rest : Raw} : Par value value' →
      Par (.app (.entry label value rest) (.index label)) value'
  | pass {label : String} {value rest rest' argument argument' : Raw} :
      argument.misses label = true → Par rest rest' → Par argument argument' →
      Par (.app (.entry label value rest) argument) (.app rest' argument')
  | nothing {argument : Raw} : Par (.app .empty argument) .empty
  | choose {label : String} {value value' rest rest' tag tag' held held' : Raw} :
      tag.headIsIndex = true → Par value value' → Par rest rest' → Par tag tag' →
      Par held held' →
      Par (.app (.entry label value rest) (.app tag held))
        (.app (.app (.entry label value' rest') tag') held')
  | unfold {v v' b b' : Raw} : Par v v' → Par b b' →
      Par (.define v b) (b'.subst 0 (.define v' v'))

theorem par_refl (t : Raw) : Par t t := by
  induction t with
  | name n => exact .name n
  | index label => exact .index label
  | fn b ih => exact .fn ih
  | empty => exact .empty
  | entry label value rest ihv ihr => exact .entry ihv ihr
  | app f v ihf ihv => exact .app ihf ihv
  | define v b ihv ihb => exact .define ihv ihb

theorem par_lift {t t' : Raw} (h : Par t t') : ∀ c, Par (t.lift c) (t'.lift c) := by
  induction h with
  | name n => intro c; simp only [Raw.lift]; split <;> exact .name _
  | index label => intro c; exact .index label
  | empty => intro c; exact .empty
  | fn _ ih => intro c; exact .fn (ih _)
  | entry _ _ ihv ihr => intro c; exact .entry (ihv c) (ihr c)
  | app _ _ ihf ihv => intro c; exact .app (ihf c) (ihv c)
  | define _ _ ihv ihb => intro c; exact .define (ihv _) (ihb _)
  | substitute _ _ ihb ihv =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .substitute (ihb _) (ihv c)
  | found _ ih => intro c; exact .found (ih c)
  | pass hm _ _ ihr iha =>
      intro c
      exact .pass (by rw [misses_lift]; exact hm) (ihr c) (iha c)
  | nothing => intro c; exact .nothing
  | choose hk _ _ _ _ ihv ihr ihk ihh =>
      intro c
      exact .choose (by rw [headIsIndex_lift]; exact hk) (ihv c) (ihr c) (ihk c) (ihh c)
  | unfold _ _ ihv ihb =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .unfold (ihv _) (ihb _)

theorem par_subst {t t' : Raw} (h : Par t t') :
    ∀ (j : Nat) (s s' : Raw), Par s s' → Par (t.subst j s) (t'.subst j s') := by
  induction h with
  | name n =>
      intro j s s' hp
      simp only [Raw.subst]
      split
      · exact hp
      · split <;> exact .name _
  | index label => intro j s s' hp; exact .index label
  | empty => intro j s s' hp; exact .empty
  | fn _ ih => intro j s s' hp; exact .fn (ih _ _ _ (par_lift hp 0))
  | entry _ _ ihv ihr => intro j s s' hp; exact .entry (ihv j s s' hp) (ihr j s s' hp)
  | app _ _ ihf ihv => intro j s s' hp; exact .app (ihf j s s' hp) (ihv j s s' hp)
  | define _ _ ihv ihb =>
      intro j s s' hp
      exact .define (ihv _ _ _ (par_lift hp 0)) (ihb _ _ _ (par_lift hp 0))
  | substitute _ _ ihb ihv =>
      intro j s s' hp
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .substitute (ihb _ _ _ (par_lift hp 0)) (ihv j s s' hp)
  | found _ ih => intro j s s' hp; exact .found (ih j s s' hp)
  | pass hm _ _ ihr iha =>
      intro j s s' hp
      exact .pass (misses_subst hm j s) (ihr j s s' hp) (iha j s s' hp)
  | nothing => intro j s s' hp; exact .nothing
  | choose hk _ _ _ _ ihv ihr ihk ihh =>
      intro j s s' hp
      exact .choose (headIsIndex_subst hk j s) (ihv j s s' hp) (ihr j s s' hp) (ihk j s s' hp)
        (ihh j s s' hp)
  | unfold _ _ ihv ihb =>
      intro j s s' hp
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .unfold (ihv _ _ _ (par_lift hp 0)) (ihb _ _ _ (par_lift hp 0))

theorem par_headIsIndex {k k' : Raw} (h : Par k k') (hk : k.headIsIndex = true) :
    k'.headIsIndex = true := by
  induction h with
  | index label => rfl
  | app _ _ ihf _ =>
      simp only [Raw.headIsIndex] at hk ⊢
      exact ihf hk
  | _ => simp [Raw.headIsIndex] at hk

theorem par_misses {label : String} {v v' : Raw} (h : Par v v') (hm : v.misses label = true) :
    v'.misses label = true := by
  cases h <;> simp_all [Raw.misses]

theorem par_case_inversion {tag held t : Raw} (hk : tag.headIsIndex = true)
    (h : Par (.app tag held) t) :
    ∃ tag' held', t = .app tag' held' ∧ Par tag tag' ∧ Par held held' := by
  cases h with
  | app pk ph => exact ⟨_, _, rfl, pk, ph⟩
  | _ => simp [Raw.headIsIndex] at hk

theorem par_fn_inversion {b t : Raw} (h : Par (.fn b) t) : ∃ b', t = .fn b' ∧ Par b b' := by
  cases h with
  | fn pb => exact ⟨_, rfl, pb⟩

theorem par_entry_inversion {label : String} {value rest t : Raw}
    (h : Par (.entry label value rest) t) :
    ∃ value' rest', t = .entry label value' rest' ∧ Par value value' ∧ Par rest rest' := by
  cases h with
  | entry pv pr => exact ⟨_, _, rfl, pv, pr⟩

theorem par_index_inversion {label : String} {t : Raw} (h : Par (.index label) t) :
    t = .index label := by
  cases h
  rfl

def Raw.dev : Raw → Raw
  | .fn b => .fn b.dev
  | .entry label value rest => .entry label value.dev rest.dev
  | .define v b => b.dev.subst 0 (.define v.dev v.dev)
  | .app (.fn b) v => b.dev.subst 0 v.dev
  | .app .empty _ => .empty
  | .app (.entry label value rest) (.app tag held) =>
      if tag.headIsIndex then .app (.app (.entry label value.dev rest.dev) tag.dev) held.dev
      else .app (.entry label value.dev rest.dev) (Raw.app tag held).dev
  | .app (.entry label value rest) argument =>
      if argument = .index label then value.dev
      else if argument.misses label then .app rest.dev argument.dev
      else .app (.entry label value.dev rest.dev) argument.dev
  | .app f v => .app f.dev v.dev
  | t => t

theorem dev_app {f : Raw} (hf : f.headIsIndex = true) (v : Raw) :
    (Raw.app f v).dev = .app f.dev v.dev := by
  cases f <;> simp_all [Raw.headIsIndex, Raw.dev]

theorem dev_app_other {f : Raw} (hb : ∀ b, f ≠ .fn b) (he : f ≠ .empty)
    (hl : ∀ label value rest, f ≠ .entry label value rest) (v : Raw) :
    (Raw.app f v).dev = .app f.dev v.dev := by
  cases f
  case fn b => exact absurd rfl (hb b)
  case empty => exact absurd rfl he
  case entry label value rest => exact absurd rfl (hl label value rest)
  all_goals simp only [Raw.dev]

theorem par_dev_entry_app {label : String} {value value' rest rest' v v' : Raw}
    (pu : Par value' value.dev) (pr : Par rest' rest.dev) (pv : Par v v')
    (ihv : Par v' v.dev) :
    Par (.app (.entry label value' rest') v') (Raw.app (.entry label value rest) v).dev := by
  cases v with
  | app tag held =>
      simp only [Raw.dev]
      split
      · rename_i hk
        obtain ⟨tag', held', rfl, pk, _⟩ := par_case_inversion hk pv
        rw [dev_app hk] at ihv
        obtain ⟨tag'', held'', he, pk', ph'⟩ := par_case_inversion (par_headIsIndex pk hk) ihv
        cases he
        exact .choose (par_headIsIndex pk hk) pu pr pk' ph'
      · exact .app (.entry pu pr) ihv
  | index other =>
      cases par_index_inversion pv
      simp only [Raw.dev, Raw.index.injEq]
      split
      · rename_i he
        subst he
        exact .found pu
      · rename_i he
        simp only [Raw.misses, bne_iff_ne, ne_eq, he, not_false_eq_true, ite_true]
        exact .pass (by simp [Raw.misses, he]) pr (.index other)
  | fn b =>
      simp only [Raw.dev, reduceCtorEq, Raw.misses, ite_false, ite_true]
      exact .pass (par_misses pv rfl) pr ihv
  | empty =>
      simp only [Raw.dev, reduceCtorEq, Raw.misses, ite_false, ite_true]
      exact .pass (par_misses pv rfl) pr ihv
  | entry other value rest =>
      simp only [Raw.dev, reduceCtorEq, Raw.misses, ite_false, ite_true]
      exact .pass (par_misses pv rfl) pr ihv
  | name n =>
      simp only [Raw.dev, reduceCtorEq, Raw.misses, ite_false]
      exact .app (.entry pu pr) ihv
  | define a b =>
      simp only [Raw.dev, reduceCtorEq, Raw.misses, ite_false]
      exact .app (.entry pu pr) ihv

theorem par_dev {t t' : Raw} (h : Par t t') : Par t' t.dev := by
  induction h with
  | name n => exact .name n
  | index label => exact .index label
  | empty => exact .empty
  | fn _ ih => exact .fn ih
  | entry _ _ ihv ihr => exact .entry ihv ihr
  | define _ _ ihv ihb => exact .unfold ihv ihb
  | unfold _ _ ihv ihb => exact par_subst ihb 0 _ _ (.define ihv ihv)
  | substitute _ _ ihb ihv => exact par_subst ihb 0 _ _ ihv
  | found _ ih => simpa [Raw.dev] using ih
  | @pass label value rest rest' argument argument' hm _ _ ihr iha =>
      cases argument with
      | app tag held => simp [Raw.misses] at hm
      | index other =>
          have he : other ≠ label := by simpa [Raw.misses] using hm
          simp only [Raw.dev, Raw.index.injEq, he, ite_false, hm, ite_true]
          exact .app ihr iha
      | _ =>
          simp only [Raw.dev, reduceCtorEq, hm, ite_false, ite_true]
          exact .app ihr iha
  | nothing => exact .empty
  | choose hk _ _ _ _ ihv ihr ihk ihh =>
      simp only [Raw.dev, hk, ite_true]
      exact .app (.app (.entry ihv ihr) ihk) ihh
  | @app f f' v v' pf pv ihf ihv =>
      cases f with
      | fn b =>
          obtain ⟨b', rfl, _⟩ := par_fn_inversion pf
          obtain ⟨b'', he, pb⟩ := par_fn_inversion ihf
          cases he
          exact .substitute pb ihv
      | empty =>
          cases pf
          exact .nothing
      | entry label value rest =>
          obtain ⟨value', rest', rfl, _, _⟩ := par_entry_inversion pf
          obtain ⟨value'', rest'', he, pu, pr⟩ := par_entry_inversion ihf
          cases he
          exact par_dev_entry_app pu pr pv ihv
      | _ =>
          rw [dev_app_other (by simp) (by simp) (by simp)]
          exact .app ihf ihv

theorem par_reds {t t' : Raw} (h : Par t t') : Reds t t' := by
  induction h with
  | fn _ ih => exact Reds.map Raw.fn Red.inFn ih
  | entry _ _ ihv ihr =>
      exact (Reds.map (Raw.entry _ · _) Red.inEntryValue ihv).trans
        (Reds.map (Raw.entry _ _) Red.inEntryRest ihr)
  | app _ _ ihf ihv =>
      exact (Reds.map (Raw.app · _) Red.inAppFn ihf).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)
  | define _ _ ihv ihb =>
      exact (Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)
  | substitute _ _ ihb ihv =>
      exact ((Reds.map (fun body ↦ .app (.fn body) _) (fun r ↦ .inAppFn (.inFn r)) ihb).trans
        (Reds.map (Raw.app _) Red.inAppArg ihv)).trans
        (.single .substitute)
  | found _ ih => exact .step .found ih
  | pass hm _ _ ihr iha =>
      exact .step (.pass hm) ((Reds.map (Raw.app · _) Red.inAppFn ihr).trans
        (Reds.map (Raw.app _) Red.inAppArg iha))
  | nothing => exact .single .nothing
  | choose hk _ _ _ _ ihv ihr ihk ihh =>
      refine .step (.choose hk) ?_
      refine (Reds.map (fun x ↦ .app (.app (.entry _ x _) _) _)
        (fun r ↦ .inAppFn (.inAppFn (.inEntryValue r))) ihv).trans ?_
      refine (Reds.map (fun x ↦ .app (.app (.entry _ _ x) _) _)
        (fun r ↦ .inAppFn (.inAppFn (.inEntryRest r))) ihr).trans ?_
      refine (Reds.map (fun x ↦ .app (.app _ x) _) (fun r ↦ .inAppFn (.inAppArg r)) ihk).trans ?_
      exact Reds.map (Raw.app _) Red.inAppArg ihh
  | unfold _ _ ihv ihb =>
      exact ((Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)).trans
        (.single .unfold)
  | _ => exact .refl _

theorem red_par {t t' : Raw} (h : Red t t') : Par t t' := by
  induction h with
  | substitute => exact .substitute (par_refl _) (par_refl _)
  | found => exact .found (par_refl _)
  | pass hm => exact .pass hm (par_refl _) (par_refl _)
  | nothing => exact .nothing
  | choose hk => exact .choose hk (par_refl _) (par_refl _) (par_refl _) (par_refl _)
  | unfold => exact .unfold (par_refl _) (par_refl _)
  | inFn _ ih => exact .fn ih
  | inEntryValue _ ih => exact .entry ih (par_refl _)
  | inEntryRest _ ih => exact .entry (par_refl _) ih
  | inAppFn _ ih => exact .app ih (par_refl _)
  | inAppArg _ ih => exact .app (par_refl _) ih
  | inDefineValue _ ih => exact .define ih (par_refl _)
  | inDefineBody _ ih => exact .define (par_refl _) ih

theorem strip {t a b : Raw} (ha : Par t a) (hb : Reds t b) : ∃ c, Reds a c ∧ Par b c := by
  induction hb generalizing a with
  | refl => exact ⟨a, .refl _, ha⟩
  | step r _ ih =>
      obtain ⟨c, h1, h2⟩ := ih (par_dev (red_par r))
      exact ⟨c, (par_reds (par_dev ha)).trans h1, h2⟩

theorem confluence {t a b : Raw} (ha : Reds t a) (hb : Reds t b) :
    ∃ c, Reds a c ∧ Reds b c := by
  induction ha generalizing b with
  | refl => exact ⟨b, hb, .refl _⟩
  | step r _ ih =>
      obtain ⟨d, h1, h2⟩ := strip (red_par r) hb
      obtain ⟨c, h3, h4⟩ := ih h1
      exact ⟨c, h3, (par_reds h2).trans h4⟩

end Core
