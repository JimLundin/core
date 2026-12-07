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
  | meet {left left' right right' : Raw} : Par left left' → Par right right' →
      Par (.meet left right) (.meet left' right')
  | fill {label : String} {left right body content : Raw} : Par left (.opened label body) →
      Par right (.filled label content) →
      Par (.meet left right) (body.subst 0 (Raw.unrolled label content))
  | miss {label other : String} {left right body content : Raw} : other ≠ label →
      Par left (.opened label body) → Par right (.filled other content) →
      Par (.meet left right) .empty
  | mapOnMap {label other : String} {left right body body' : Raw} :
      Par left (.opened label body) → Par right (.opened other body') →
      Par (.meet left right) .empty
  | filledLeft {label : String} {left right content : Raw} :
      Par left (.filled label content) → Par (.meet left right) .empty
  | distributeLeft {left right first second right' : Raw} : Par left (.merge first second) →
      Par right right' → Par (.meet left right) (.merge (.meet first right') (.meet second right'))
  | distributeRight {label : String} {left right body first second : Raw} :
      Par left (.opened label body) → Par right (.merge first second) →
      Par (.meet left right)
        (.merge (.meet (.opened label body) first) (.meet (.opened label body) second))
  | nothingLeft {left right : Raw} : Par left .empty → Par (.meet left right) .empty
  | nothingRight {left right : Raw} : Par right .empty → Par (.meet left right) .empty
  | unitLeft {left right right' : Raw} : Par left .empty → Par right right' →
      Par (.merge left right) right'
  | unitRight {left left' right : Raw} : Par left left' → Par right .empty →
      Par (.merge left right) left'

theorem par_refl (t : Raw) : Par t t := by
  induction t with
  | name n => exact .name n
  | filled label content ih => exact .filled ih
  | opened label body ih => exact .opened ih
  | empty => exact .empty
  | merge left right ihl ihr => exact .merge ihl ihr
  | meet left right ihl ihr => exact .meet ihl ihr

theorem par_held {content content' : Raw} (label : String) (h : Par content content') :
    Par (Raw.held label content) (Raw.held label content') :=
  .meet (.opened (.name 0)) (.filled h)

theorem par_lift {t t' : Raw} (h : Par t t') : ∀ c, Par (t.lift c) (t'.lift c) := by
  induction h with
  | name n => intro c; simp only [Raw.lift]; split <;> exact .name _
  | filled _ ih => intro c; exact .filled (ih _)
  | opened _ ih => intro c; exact .opened (ih _)
  | empty => intro c; exact .empty
  | merge _ _ ihl ihr => intro c; exact .merge (ihl c) (ihr c)
  | meet _ _ ihl ihr => intro c; exact .meet (ihl c) (ihr c)
  | fill _ _ ihl ihr =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _), unrolled_lift]
      exact .fill (ihl c) (ihr c)
  | miss hne _ _ ihl ihr => intro c; exact .miss hne (ihl c) (ihr c)
  | mapOnMap _ _ ihl ihr => intro c; exact .mapOnMap (ihl c) (ihr c)
  | filledLeft _ ihl => intro c; exact .filledLeft (ihl c)
  | distributeLeft _ _ ihl ihr => intro c; exact .distributeLeft (ihl c) (ihr c)
  | distributeRight _ _ ihl ihr => intro c; exact .distributeRight (ihl c) (ihr c)
  | nothingLeft _ ihl => intro c; exact .nothingLeft (ihl c)
  | nothingRight _ ihr => intro c; exact .nothingRight (ihr c)
  | unitLeft _ _ ihl ihr => intro c; exact .unitLeft (ihl c) (ihr c)
  | unitRight _ _ ihl ihr => intro c; exact .unitRight (ihl c) (ihr c)

theorem par_subst {t t' : Raw} (h : Par t t') :
    ∀ (j : Nat) (s s' : Raw), Par s s' → Par (t.subst j s) (t'.subst j s') := by
  induction h with
  | name n =>
      intro j s s' hp
      simp only [Raw.subst]
      split
      · exact hp
      · split <;> exact .name _
  | filled _ ih => intro j s s' hp; exact .filled (ih _ _ _ (par_lift hp 0))
  | opened _ ih => intro j s s' hp; exact .opened (ih _ _ _ (par_lift hp 0))
  | empty => intro j s s' hp; exact .empty
  | merge _ _ ihl ihr => intro j s s' hp; exact .merge (ihl j s s' hp) (ihr j s s' hp)
  | meet _ _ ihl ihr => intro j s s' hp; exact .meet (ihl j s s' hp) (ihr j s s' hp)
  | fill _ _ ihl ihr =>
      intro j s s' hp
      rw [subst_subst _ 0 j _ _ (Nat.zero_le _), unrolled_subst]
      exact .fill (ihl j s s' hp) (ihr j s s' hp)
  | miss hne _ _ ihl ihr => intro j s s' hp; exact .miss hne (ihl j s s' hp) (ihr j s s' hp)
  | mapOnMap _ _ ihl ihr => intro j s s' hp; exact .mapOnMap (ihl j s s' hp) (ihr j s s' hp)
  | filledLeft _ ihl => intro j s s' hp; exact .filledLeft (ihl j s s' hp)
  | distributeLeft _ _ ihl ihr =>
      intro j s s' hp
      exact .distributeLeft (ihl j s s' hp) (ihr j s s' hp)
  | distributeRight _ _ ihl ihr =>
      intro j s s' hp
      exact .distributeRight (ihl j s s' hp) (ihr j s s' hp)
  | nothingLeft _ ihl => intro j s s' hp; exact .nothingLeft (ihl j s s' hp)
  | nothingRight _ ihr => intro j s s' hp; exact .nothingRight (ihr j s s' hp)
  | unitLeft _ _ ihl ihr => intro j s s' hp; exact .unitLeft (ihl j s s' hp) (ihr j s s' hp)
  | unitRight _ _ ihl ihr => intro j s s' hp; exact .unitRight (ihl j s s' hp) (ihr j s s' hp)

theorem par_unrolled {content content' : Raw} (label : String) (h : Par content content') :
    Par (Raw.unrolled label content) (Raw.unrolled label content') :=
  par_subst h 0 _ _ (par_held label h)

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

def Raw.applied (left right : Raw) : Raw := (Raw.apply left right).getD (.meet left right)

theorem applied_empty_right (left : Raw) : Raw.applied left .empty = .empty := by
  cases left <;> rfl

theorem applied_empty_left (right : Raw) : Raw.applied .empty right = .empty := by
  cases right <;> rfl

theorem applied_filled_left (label : String) (content right : Raw) :
    Raw.applied (.filled label content) right = .empty := by
  cases right <;> rfl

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

theorem par_applied {left left' right right' : Raw} (hl : Par left left')
    (hr : Par right right') : Par (.meet left right) (Raw.applied left' right') := by
  unfold Raw.applied Raw.apply
  split
  · exact .nothingRight hr
  · split
    · rename_i he
      subst he
      exact .fill hl hr
    · rename_i he
      exact .miss he hl hr
  · exact .mapOnMap hl hr
  · exact .distributeRight hl hr
  · exact .distributeLeft hl hr
  · exact .filledLeft hl
  · exact .nothingLeft hl
  · exact .meet hl hr

def Raw.dev : Raw → Raw
  | .filled label content => .filled label content.dev
  | .opened label body => .opened label body.dev
  | .merge left right => Raw.joined left.dev right.dev
  | .meet left right => Raw.applied left.dev right.dev
  | t => t

theorem par_dev {t t' : Raw} (h : Par t t') : Par t' t.dev := by
  induction h with
  | name n => exact .name n
  | filled _ ih => exact .filled ih
  | opened _ ih => exact .opened ih
  | empty => exact .empty
  | merge _ _ ihl ihr => exact par_joined ihl ihr
  | meet _ _ ihl ihr => exact par_applied ihl ihr
  | fill _ _ ihl ihr =>
      obtain ⟨body', hl, pb⟩ := par_opened_inversion ihl
      obtain ⟨content', hr, pc⟩ := par_filled_inversion ihr
      simp only [Raw.dev, hl, hr, Raw.applied, Raw.apply, ite_true, Option.getD_some]
      exact par_subst pb 0 _ _ (par_unrolled _ pc)
  | miss hne _ _ ihl ihr =>
      obtain ⟨body', hl, _⟩ := par_opened_inversion ihl
      obtain ⟨content', hr, _⟩ := par_filled_inversion ihr
      simp only [Raw.dev, hl, hr, Raw.applied, Raw.apply, hne, ite_false, Option.getD_some]
      exact .empty
  | mapOnMap _ _ ihl ihr =>
      obtain ⟨body', hl, _⟩ := par_opened_inversion ihl
      obtain ⟨_, hr, _⟩ := par_opened_inversion ihr
      simp only [Raw.dev, hl, hr, Raw.applied, Raw.apply, Option.getD_some]
      exact .empty
  | filledLeft _ ihl =>
      obtain ⟨content', hl, _⟩ := par_filled_inversion ihl
      simp only [Raw.dev, hl, applied_filled_left]
      exact .empty
  | nothingLeft _ ihl =>
      simp only [Raw.dev, par_empty_inversion ihl, applied_empty_left]
      exact .empty
  | nothingRight _ ihr =>
      simp only [Raw.dev, par_empty_inversion ihr, applied_empty_right]
      exact .empty
  | @distributeLeft left right first second right' _ _ ihl ihr =>
      simp only [Raw.dev]
      by_cases he : right.dev = .empty
      · rw [he, applied_empty_right]
        rw [he] at ihr
        exact .unitLeft (.nothingRight ihr) (.nothingRight ihr)
      rcases par_merge_inversion ihl with ⟨first', second', hl, pf, ps⟩ | ⟨pf, ps⟩ | ⟨pf, ps⟩
      · rw [hl]
        have e : Raw.applied (.merge first' second') right.dev =
            .merge (.meet first' right.dev) (.meet second' right.dev) := by
          cases hr : right.dev <;> simp_all [Raw.applied, Raw.apply]
        rw [e]
        exact .merge (.meet pf ihr) (.meet ps ihr)
      · exact .unitLeft (.nothingLeft pf) (par_applied ps ihr)
      · exact .unitRight (par_applied pf ihr) (.nothingLeft ps)
  | distributeRight _ _ ihl ihr =>
      obtain ⟨body', hl, pb⟩ := par_opened_inversion ihl
      simp only [Raw.dev, hl]
      rcases par_merge_inversion ihr with ⟨first', second', hr, pf, ps⟩ | ⟨pf, ps⟩ | ⟨pf, ps⟩
      · rw [hr]
        exact .merge (.meet (.opened pb) pf) (.meet (.opened pb) ps)
      · exact .unitLeft (.nothingRight pf) (par_applied (.opened pb) ps)
      · exact .unitRight (par_applied (.opened pb) pf) (.nothingRight ps)
  | unitLeft _ _ ihl ihr =>
      simp only [Raw.dev]
      rw [par_empty_inversion ihl, joined_empty_left]
      exact ihr
  | unitRight _ _ ihl ihr =>
      simp only [Raw.dev]
      rw [par_empty_inversion ihr, joined_empty_right]
      exact ihl

theorem par_reds {t t' : Raw} (h : Par t t') : Reds t t' := by
  have meet_reds : ∀ {l l' r r' : Raw}, Reds l l' → Reds r r' →
      Reds (.meet l r) (.meet l' r') :=
    fun hl hr ↦ (Reds.map (Raw.meet · _) Red.inMeetLeft hl).trans
      (Reds.map (Raw.meet _) Red.inMeetRight hr)
  have merge_reds : ∀ {l l' r r' : Raw}, Reds l l' → Reds r r' →
      Reds (.merge l r) (.merge l' r') :=
    fun hl hr ↦ (Reds.map (Raw.merge · _) Red.inMergeLeft hl).trans
      (Reds.map (Raw.merge _) Red.inMergeRight hr)
  induction h with
  | filled _ ih => exact Reds.map (Raw.filled _) Red.inFilled ih
  | opened _ ih => exact Reds.map (Raw.opened _) Red.inOpened ih
  | merge _ _ ihl ihr => exact merge_reds ihl ihr
  | meet _ _ ihl ihr => exact meet_reds ihl ihr
  | fill _ _ ihl ihr => exact (meet_reds ihl ihr).trans (.single .fill)
  | miss hne _ _ ihl ihr => exact (meet_reds ihl ihr).trans (.single (.miss hne))
  | mapOnMap _ _ ihl ihr => exact (meet_reds ihl ihr).trans (.single .mapOnMap)
  | filledLeft _ ihl => exact (meet_reds ihl (.refl _)).trans (.single .filledLeft)
  | distributeLeft _ _ ihl ihr =>
      exact (meet_reds ihl ihr).trans (.single .distributeLeft)
  | distributeRight _ _ ihl ihr =>
      exact (meet_reds ihl ihr).trans (.single .distributeRight)
  | nothingLeft _ ihl => exact (meet_reds ihl (.refl _)).trans (.single .nothingLeft)
  | nothingRight _ ihr => exact (meet_reds (.refl _) ihr).trans (.single .nothingRight)
  | unitLeft _ _ ihl ihr => exact (merge_reds ihl ihr).trans (.single .unitLeft)
  | unitRight _ _ ihl ihr => exact (merge_reds ihl ihr).trans (.single .unitRight)
  | _ => exact .refl _

theorem red_par {t t' : Raw} (h : Red t t') : Par t t' := by
  induction h with
  | fill => exact .fill (par_refl _) (par_refl _)
  | miss hne => exact .miss hne (par_refl _) (par_refl _)
  | mapOnMap => exact .mapOnMap (par_refl _) (par_refl _)
  | filledLeft => exact .filledLeft (par_refl _)
  | distributeLeft => exact .distributeLeft (par_refl _) (par_refl _)
  | distributeRight => exact .distributeRight (par_refl _) (par_refl _)
  | nothingLeft => exact .nothingLeft .empty
  | nothingRight => exact .nothingRight .empty
  | unitLeft => exact .unitLeft .empty (par_refl _)
  | unitRight => exact .unitRight (par_refl _) .empty
  | inFilled _ ih => exact .filled ih
  | inOpened _ ih => exact .opened ih
  | inMergeLeft _ ih => exact .merge ih (par_refl _)
  | inMergeRight _ ih => exact .merge (par_refl _) ih
  | inMeetLeft _ ih => exact .meet ih (par_refl _)
  | inMeetRight _ ih => exact .meet (par_refl _) ih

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
      obtain ⟨c, h1, h2⟩ := strip (red_par r) hb
      obtain ⟨c, h3, h4⟩ := ih h1
      exact ⟨c, h3, (par_reds h2).trans h4⟩

end Core
