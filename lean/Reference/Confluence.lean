import Reference.Reduce
import Reference.Subst

namespace Core

inductive Par : Raw → Raw → Prop where
  | name (n : Nat) : Par (.name n) (.name n)
  | filled {label : String} {content content' : Raw} : Par content content' →
      Par (.filled label content) (.filled label content')
  | opened {label : String} {body body' : Raw} : Par body body' →
      Par (.opened label body) (.opened label body')
  | empty : Par .empty .empty
  | merge {left left' right right' : Raw} : Par left left' → Par right right' →
      Par (.merge left right) (.merge left' right')
  | app {f f' v v' : Raw} : Par f f' → Par v v' → Par (.app f v) (.app f' v')
  | define {v v' b b' : Raw} : Par v v' → Par b b' → Par (.define v b) (.define v' b')
  | meet {label : String} {f v body content : Raw} : Par f (.opened label body) →
      Par v (.filled label content) → Par (.app f v) (body.subst 0 content)
  | miss {label other : String} {f v body content : Raw} : other ≠ label →
      Par f (.opened label body) → Par v (.filled other content) → Par (.app f v) .empty
  | mapOnMap {label other : String} {f v body body' : Raw} : Par f (.opened label body) →
      Par v (.opened other body') → Par (.app f v) .empty
  | distributeLeft {f v first second v' : Raw} : Par f (.merge first second) → Par v v' →
      Par (.app f v) (.merge (.app first v') (.app second v'))
  | distributeRight {label : String} {f v body first second : Raw} :
      Par f (.opened label body) → Par v (.merge first second) →
      Par (.app f v) (.merge (.app (.opened label body) first) (.app (.opened label body) second))
  | nothingLeft {f v : Raw} : Par f .empty → Par (.app f v) .empty
  | nothingRight {label : String} {f v body : Raw} : Par f (.opened label body) →
      Par v .empty → Par (.app f v) .empty
  | unitLeft {left right right' : Raw} : Par left .empty → Par right right' →
      Par (.merge left right) right'
  | unitRight {left left' right : Raw} : Par left left' → Par right .empty →
      Par (.merge left right) left'
  | unfold {v v' b b' : Raw} : Par v v' → Par b b' →
      Par (.define v b) (b'.subst 0 (.define v' v'))

theorem par_refl (t : Raw) : Par t t := by
  induction t with
  | name n => exact .name n
  | filled label content ih => exact .filled ih
  | opened label body ih => exact .opened ih
  | empty => exact .empty
  | merge left right ihl ihr => exact .merge ihl ihr
  | app f v ihf ihv => exact .app ihf ihv
  | define v b ihv ihb => exact .define ihv ihb

theorem par_lift {t t' : Raw} (h : Par t t') : ∀ c, Par (t.lift c) (t'.lift c) := by
  induction h with
  | name n => intro c; simp only [Raw.lift]; split <;> exact .name _
  | filled _ ih => intro c; exact .filled (ih c)
  | opened _ ih => intro c; exact .opened (ih _)
  | empty => intro c; exact .empty
  | merge _ _ ihl ihr => intro c; exact .merge (ihl c) (ihr c)
  | app _ _ ihf ihv => intro c; exact .app (ihf c) (ihv c)
  | define _ _ ihv ihb => intro c; exact .define (ihv _) (ihb _)
  | meet _ _ ihf ihv =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .meet (ihf c) (ihv c)
  | miss hne _ _ ihf ihv => intro c; exact .miss hne (ihf c) (ihv c)
  | mapOnMap _ _ ihf ihv => intro c; exact .mapOnMap (ihf c) (ihv c)
  | distributeLeft _ _ ihf ihv => intro c; exact .distributeLeft (ihf c) (ihv c)
  | distributeRight _ _ ihf ihv => intro c; exact .distributeRight (ihf c) (ihv c)
  | nothingLeft _ ihf => intro c; exact .nothingLeft (ihf c)
  | nothingRight _ _ ihf ihv => intro c; exact .nothingRight (ihf c) (ihv c)
  | unitLeft _ _ ihl ihr => intro c; exact .unitLeft (ihl c) (ihr c)
  | unitRight _ _ ihl ihr => intro c; exact .unitRight (ihl c) (ihr c)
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
  | filled _ ih => intro j s s' hp; exact .filled (ih j s s' hp)
  | opened _ ih => intro j s s' hp; exact .opened (ih _ _ _ (par_lift hp 0))
  | empty => intro j s s' hp; exact .empty
  | merge _ _ ihl ihr => intro j s s' hp; exact .merge (ihl j s s' hp) (ihr j s s' hp)
  | app _ _ ihf ihv => intro j s s' hp; exact .app (ihf j s s' hp) (ihv j s s' hp)
  | define _ _ ihv ihb =>
      intro j s s' hp
      exact .define (ihv _ _ _ (par_lift hp 0)) (ihb _ _ _ (par_lift hp 0))
  | meet _ _ ihf ihv =>
      intro j s s' hp
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .meet (ihf j s s' hp) (ihv j s s' hp)
  | miss hne _ _ ihf ihv => intro j s s' hp; exact .miss hne (ihf j s s' hp) (ihv j s s' hp)
  | mapOnMap _ _ ihf ihv => intro j s s' hp; exact .mapOnMap (ihf j s s' hp) (ihv j s s' hp)
  | distributeLeft _ _ ihf ihv =>
      intro j s s' hp
      exact .distributeLeft (ihf j s s' hp) (ihv j s s' hp)
  | distributeRight _ _ ihf ihv =>
      intro j s s' hp
      exact .distributeRight (ihf j s s' hp) (ihv j s s' hp)
  | nothingLeft _ ihf => intro j s s' hp; exact .nothingLeft (ihf j s s' hp)
  | nothingRight _ _ ihf ihv =>
      intro j s s' hp
      exact .nothingRight (ihf j s s' hp) (ihv j s s' hp)
  | unitLeft _ _ ihl ihr => intro j s s' hp; exact .unitLeft (ihl j s s' hp) (ihr j s s' hp)
  | unitRight _ _ ihl ihr => intro j s s' hp; exact .unitRight (ihl j s s' hp) (ihr j s s' hp)
  | unfold _ _ ihv ihb =>
      intro j s s' hp
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .unfold (ihv _ _ _ (par_lift hp 0)) (ihb _ _ _ (par_lift hp 0))

theorem par_opened_inversion {label : String} {body t : Raw} (h : Par (.opened label body) t) :
    ∃ body', t = .opened label body' ∧ Par body body' := by
  cases h with
  | opened pb => exact ⟨_, rfl, pb⟩

theorem par_filled_inversion {label : String} {content t : Raw}
    (h : Par (.filled label content) t) :
    ∃ content', t = .filled label content' ∧ Par content content' := by
  cases h with
  | filled pc => exact ⟨_, rfl, pc⟩

theorem par_empty_inversion {t : Raw} (h : Par .empty t) : t = .empty := by
  cases h
  rfl

theorem par_merge_inversion {left right t : Raw} (h : Par (.merge left right) t) :
    (∃ left' right', t = .merge left' right' ∧ Par left left' ∧ Par right right') ∨
      (Par left .empty ∧ Par right t) ∨ (Par left t ∧ Par right .empty) := by
  cases h with
  | merge pl pr => exact .inl ⟨_, _, rfl, pl, pr⟩
  | unitLeft pl pr => exact .inr (.inl ⟨pl, pr⟩)
  | unitRight pl pr => exact .inr (.inr ⟨pl, pr⟩)

def Raw.applied (f v : Raw) : Raw := (Raw.apply f v).getD (.app f v)

def Raw.joined (left right : Raw) : Raw :=
  if right = .empty then left else if left = .empty then right else .merge left right

theorem joined_empty_left (right : Raw) : Raw.joined .empty right = right := by
  unfold Raw.joined
  split
  · rename_i h
    exact h.symm
  · rfl

theorem joined_empty_right (left : Raw) : Raw.joined left .empty = left := by
  simp [Raw.joined]

theorem par_joined {left left' right right' : Raw} (hl : Par left left')
    (hr : Par right right') : Par (.merge left right) (Raw.joined left' right') := by
  unfold Raw.joined
  split
  · rename_i h
    subst h
    exact .unitRight hl hr
  · split
    · rename_i h
      subst h
      exact .unitLeft hl hr
    · exact .merge hl hr

theorem par_applied {f f' v v' : Raw} (hf : Par f f') (hv : Par v v') :
    Par (.app f v) (Raw.applied f' v') := by
  unfold Raw.applied Raw.apply
  split
  · split
    · rename_i he
      subst he
      exact .meet hf hv
    · rename_i he
      exact .miss he hf hv
  · exact .mapOnMap hf hv
  · exact .distributeRight hf hv
  · exact .nothingRight hf hv
  · exact .distributeLeft hf hv
  · exact .nothingLeft hf
  · exact .app hf hv

def Raw.dev : Raw → Raw
  | .filled label content => .filled label content.dev
  | .opened label body => .opened label body.dev
  | .merge left right => Raw.joined left.dev right.dev
  | .app f v => Raw.applied f.dev v.dev
  | .define v b => b.dev.subst 0 (.define v.dev v.dev)
  | t => t

theorem par_dev {t t' : Raw} (h : Par t t') : Par t' t.dev := by
  induction h with
  | name n => exact .name n
  | filled _ ih => exact .filled ih
  | opened _ ih => exact .opened ih
  | empty => exact .empty
  | merge _ _ ihl ihr => exact par_joined ihl ihr
  | app _ _ ihf ihv => exact par_applied ihf ihv
  | define _ _ ihv ihb => exact .unfold ihv ihb
  | unfold _ _ ihv ihb => exact par_subst ihb 0 _ _ (.define ihv ihv)
  | meet _ _ ihf ihv =>
      obtain ⟨body', hf, pb⟩ := par_opened_inversion ihf
      obtain ⟨content', hv, pc⟩ := par_filled_inversion ihv
      simp only [Raw.dev, hf, hv, Raw.applied, Raw.apply, ite_true, Option.getD_some]
      exact par_subst pb 0 _ _ pc
  | miss hne _ _ ihf ihv =>
      obtain ⟨body', hf, _⟩ := par_opened_inversion ihf
      obtain ⟨content', hv, _⟩ := par_filled_inversion ihv
      simp only [Raw.dev, hf, hv, Raw.applied, Raw.apply, hne, ite_false, Option.getD_some]
      exact .empty
  | mapOnMap _ _ ihf ihv =>
      obtain ⟨body', hf, _⟩ := par_opened_inversion ihf
      obtain ⟨_, hv, _⟩ := par_opened_inversion ihv
      simp only [Raw.dev, hf, hv, Raw.applied, Raw.apply, Option.getD_some]
      exact .empty
  | nothingLeft _ ihf =>
      simp only [Raw.dev, par_empty_inversion ihf, Raw.applied, Raw.apply, Option.getD_some]
      exact .empty
  | nothingRight _ _ ihf ihv =>
      obtain ⟨body', hf, _⟩ := par_opened_inversion ihf
      simp only [Raw.dev, hf, par_empty_inversion ihv, Raw.applied, Raw.apply,
        Option.getD_some]
      exact .empty
  | distributeLeft _ _ ihf ihv =>
      simp only [Raw.dev]
      rcases par_merge_inversion ihf with ⟨first', second', hf, pf, ps⟩ | ⟨pf, ps⟩ | ⟨pf, ps⟩
      · rw [hf]
        exact .merge (.app pf ihv) (.app ps ihv)
      · exact .unitLeft (.nothingLeft pf) (par_applied ps ihv)
      · exact .unitRight (par_applied pf ihv) (.nothingLeft ps)
  | distributeRight _ _ ihf ihv =>
      obtain ⟨body', hf, pb⟩ := par_opened_inversion ihf
      simp only [Raw.dev, hf]
      rcases par_merge_inversion ihv with ⟨first', second', hv, pf, ps⟩ | ⟨pf, ps⟩ | ⟨pf, ps⟩
      · rw [hv]
        exact .merge (.app (.opened pb) pf) (.app (.opened pb) ps)
      · exact .unitLeft (.nothingRight (par_refl _) pf) (par_applied (.opened pb) ps)
      · exact .unitRight (par_applied (.opened pb) pf) (.nothingRight (par_refl _) ps)
  | unitLeft _ _ ihl ihr =>
      simp only [Raw.dev]
      rw [par_empty_inversion ihl, joined_empty_left]
      exact ihr
  | unitRight _ _ ihl ihr =>
      simp only [Raw.dev]
      rw [par_empty_inversion ihr, joined_empty_right]
      exact ihl

theorem par_reds {t t' : Raw} (h : Par t t') : Reds t t' := by
  have app_reds : ∀ {f f' v v' : Raw}, Reds f f' → Reds v v' → Reds (.app f v) (.app f' v') :=
    fun hf hv ↦ (Reds.map (Raw.app · _) Red.inAppFunction hf).trans
      (Reds.map (Raw.app _) Red.inAppArgument hv)
  have merge_reds : ∀ {l l' r r' : Raw}, Reds l l' → Reds r r' →
      Reds (.merge l r) (.merge l' r') :=
    fun hl hr ↦ (Reds.map (Raw.merge · _) Red.inMergeLeft hl).trans
      (Reds.map (Raw.merge _) Red.inMergeRight hr)
  induction h with
  | filled _ ih => exact Reds.map (Raw.filled _) Red.inFilled ih
  | opened _ ih => exact Reds.map (Raw.opened _) Red.inOpened ih
  | merge _ _ ihl ihr => exact merge_reds ihl ihr
  | app _ _ ihf ihv => exact app_reds ihf ihv
  | define _ _ ihv ihb =>
      exact (Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)
  | meet _ _ ihf ihv => exact (app_reds ihf ihv).trans (.single .meet)
  | miss hne _ _ ihf ihv => exact (app_reds ihf ihv).trans (.single (.miss hne))
  | mapOnMap _ _ ihf ihv => exact (app_reds ihf ihv).trans (.single .mapOnMap)
  | distributeLeft _ _ ihf ihv =>
      exact (app_reds ihf ihv).trans (.single .distributeLeft)
  | distributeRight _ _ ihf ihv =>
      exact (app_reds ihf ihv).trans (.single .distributeRight)
  | nothingLeft _ ihf => exact (app_reds ihf (.refl _)).trans (.single .nothingLeft)
  | nothingRight _ _ ihf ihv => exact (app_reds ihf ihv).trans (.single .nothingRight)
  | unitLeft _ _ ihl ihr => exact (merge_reds ihl ihr).trans (.single .unitLeft)
  | unitRight _ _ ihl ihr => exact (merge_reds ihl ihr).trans (.single .unitRight)
  | unfold _ _ ihv ihb =>
      exact ((Reds.map (Raw.define · _) Red.inDefineValue ihv).trans
        (Reds.map (Raw.define _) Red.inDefineBody ihb)).trans
        (.single .unfold)
  | _ => exact .refl _

theorem red_par {t t' : Raw} (h : Red t t') : Par t t' := by
  induction h with
  | meet => exact .meet (par_refl _) (par_refl _)
  | miss hne => exact .miss hne (par_refl _) (par_refl _)
  | mapOnMap => exact .mapOnMap (par_refl _) (par_refl _)
  | distributeLeft => exact .distributeLeft (par_refl _) (par_refl _)
  | distributeRight => exact .distributeRight (par_refl _) (par_refl _)
  | nothingLeft => exact .nothingLeft .empty
  | nothingRight => exact .nothingRight (par_refl _) .empty
  | unitLeft => exact .unitLeft .empty (par_refl _)
  | unitRight => exact .unitRight (par_refl _) .empty
  | unfold => exact .unfold (par_refl _) (par_refl _)
  | inFilled _ ih => exact .filled ih
  | inOpened _ ih => exact .opened ih
  | inMergeLeft _ ih => exact .merge ih (par_refl _)
  | inMergeRight _ ih => exact .merge (par_refl _) ih
  | inAppFunction _ ih => exact .app ih (par_refl _)
  | inAppArgument _ ih => exact .app (par_refl _) ih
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
