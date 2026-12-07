import Reference.Reduce
import Reference.Subst

namespace Core

def Raw.isUnits : Raw → Bool
  | .empty => true
  | .merge left right => left.isUnits && right.isUnits
  | _ => false

def Raw.contracted : Raw → Raw → Raw
  | .opened label body, .filled other content =>
      if other = label then body.subst 0 (Raw.unrolled label content) else .empty
  | .filled other content, .opened label body =>
      if other = label then body.subst 0 (Raw.unrolled label content) else .empty
  | .opened _ _, .opened _ _ => .empty
  | .filled _ _, .filled _ _ => .empty
  | left, right => .meet left right

def Raw.spreadRight (left : Raw) : Raw → Raw
  | .merge first second =>
      if (Raw.merge first second).isUnits then .empty
      else .merge (left.spreadRight first) (left.spreadRight second)
  | .empty => .empty
  | right => Raw.contracted left right

def Raw.spread : Raw → Raw → Raw
  | .merge first second, right =>
      if (Raw.merge first second).isUnits || right.isUnits then .empty
      else .merge (first.spread right) (second.spread right)
  | .empty, _ => .empty
  | .opened label body, right => (Raw.opened label body).spreadRight right
  | .filled label content, right => (Raw.filled label content).spreadRight right
  | left, right => if right.isUnits then .empty else .meet left right

inductive Spread : Raw → Raw → Raw → Prop where
  | keep {left right : Raw} : Spread left right (.meet left right)
  | unitsLeft {left right : Raw} : left.isUnits = true → Spread left right .empty
  | unitsRight {left right : Raw} : right.isUnits = true → Spread left right .empty
  | distributeLeft {first second right first' second' : Raw} : Spread first right first' →
      Spread second right second' → Spread (.merge first second) right (.merge first' second')
  | distributeRight {left first second first' second' : Raw} : left.isNamed = true →
      Spread left first first' → Spread left second second' →
      Spread left (.merge first second) (.merge first' second')
  | contract {left right : Raw} : left.isNamed = true → right.isNamed = true →
      Spread left right (Raw.contracted left right)

inductive Par : Raw → Raw → Prop where
  | name (n : Nat) : Par (.name n) (.name n)
  | filled {label : String} {content content' : Raw} : Par content content' →
      Par (.filled label content) (.filled label content')
  | opened {label : String} {body body' : Raw} : Par body body' →
      Par (.opened label body) (.opened label body')
  | empty : Par .empty .empty
  | merge {left left' right right' : Raw} : Par left left' → Par right right' →
      Par (.merge left right) (.merge left' right')
  | unitLeft {left right right' : Raw} : Par left .empty → Par right right' →
      Par (.merge left right) right'
  | unitRight {left left' right : Raw} : Par left left' → Par right .empty →
      Par (.merge left right) left'
  | meet {left left' right right' result : Raw} : Par left left' → Par right right' →
      Spread left' right' result → Par (.meet left right) result

theorem par_refl (t : Raw) : Par t t := by
  induction t with
  | name n => exact .name n
  | filled label content ih => exact .filled ih
  | opened label body ih => exact .opened ih
  | empty => exact .empty
  | merge left right ihl ihr => exact .merge ihl ihr
  | meet left right ihl ihr => exact .meet ihl ihr .keep

theorem par_held {content content' : Raw} (label : String) (h : Par content content') :
    Par (Raw.held label content) (Raw.held label content') :=
  .meet (.opened (.name 0)) (.filled h) .keep

theorem isUnits_lift {t : Raw} (h : t.isUnits = true) (c : Nat) : t.lift c = t := by
  induction t with
  | empty => rfl
  | merge left right ihl ihr =>
      simp only [Raw.isUnits, Bool.and_eq_true] at h
      simp [Raw.lift, ihl h.1, ihr h.2]
  | _ => simp [Raw.isUnits] at h

theorem isUnits_subst {t : Raw} (h : t.isUnits = true) (j : Nat) (s : Raw) :
    t.subst j s = t := by
  induction t with
  | empty => rfl
  | merge left right ihl ihr =>
      simp only [Raw.isUnits, Bool.and_eq_true] at h
      simp [Raw.subst, ihl h.1, ihr h.2]
  | _ => simp [Raw.isUnits] at h

theorem contracted_lift {left right : Raw} (hl : left.isNamed = true)
    (hr : right.isNamed = true) (c : Nat) :
    (Raw.contracted left right).lift c = Raw.contracted (left.lift c) (right.lift c) := by
  cases left <;> simp [Raw.isNamed] at hl <;> cases right <;> simp [Raw.isNamed] at hr <;>
    simp only [Raw.contracted, Raw.lift] <;> (try split) <;>
    simp_all [Raw.lift, lift_subst_hi _ 0 c _ (Nat.zero_le _), unrolled_lift]

theorem contracted_subst {left right : Raw} (hl : left.isNamed = true)
    (hr : right.isNamed = true) (j : Nat) (s : Raw) :
    (Raw.contracted left right).subst j s =
      Raw.contracted (left.subst j s) (right.subst j s) := by
  cases left <;> simp [Raw.isNamed] at hl <;> cases right <;> simp [Raw.isNamed] at hr <;>
    simp only [Raw.contracted, Raw.subst] <;> (try split) <;>
    simp_all [Raw.subst, subst_subst _ 0 j _ _ (Nat.zero_le _), unrolled_subst]

theorem spread_lift {left right result : Raw} (h : Spread left right result) (c : Nat) :
    Spread (left.lift c) (right.lift c) (result.lift c) := by
  induction h with
  | keep => exact .keep
  | unitsLeft hu => rw [isUnits_lift hu]; exact .unitsLeft hu
  | unitsRight hu => rw [isUnits_lift hu]; exact .unitsRight hu
  | distributeLeft _ _ ihf ihs => exact .distributeLeft ihf ihs
  | distributeRight hn _ _ ihf ihs => exact .distributeRight (isNamed_lift hn c) ihf ihs
  | contract hl hr =>
      rw [contracted_lift hl hr]
      exact .contract (isNamed_lift hl c) (isNamed_lift hr c)

theorem spread_subst {left right result : Raw} (h : Spread left right result) (j : Nat)
    (s : Raw) : Spread (left.subst j s) (right.subst j s) (result.subst j s) := by
  induction h with
  | keep => exact .keep
  | unitsLeft hu => rw [isUnits_subst hu]; exact .unitsLeft hu
  | unitsRight hu => rw [isUnits_subst hu]; exact .unitsRight hu
  | distributeLeft _ _ ihf ihs => exact .distributeLeft ihf ihs
  | distributeRight hn _ _ ihf ihs => exact .distributeRight (isNamed_subst hn j s) ihf ihs
  | contract hl hr =>
      rw [contracted_subst hl hr]
      exact .contract (isNamed_subst hl j s) (isNamed_subst hr j s)

theorem par_lift {t t' : Raw} (h : Par t t') : ∀ c, Par (t.lift c) (t'.lift c) := by
  induction h with
  | name n => intro c; simp only [Raw.lift]; split <;> exact .name _
  | filled _ ih => intro c; exact .filled (ih _)
  | opened _ ih => intro c; exact .opened (ih _)
  | empty => intro c; exact .empty
  | merge _ _ ihl ihr => intro c; exact .merge (ihl c) (ihr c)
  | unitLeft _ _ ihl ihr => intro c; exact .unitLeft (ihl c) (ihr c)
  | unitRight _ _ ihl ihr => intro c; exact .unitRight (ihl c) (ihr c)
  | meet _ _ hs ihl ihr => intro c; exact .meet (ihl c) (ihr c) (spread_lift hs c)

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
  | unitLeft _ _ ihl ihr => intro j s s' hp; exact .unitLeft (ihl j s s' hp) (ihr j s s' hp)
  | unitRight _ _ ihl ihr => intro j s s' hp; exact .unitRight (ihl j s s' hp) (ihr j s s' hp)
  | meet _ _ hs ihl ihr =>
      intro j s s' hp
      exact .meet (ihl j s s' hp) (ihr j s s' hp) (spread_subst hs j s')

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

theorem par_isUnits {t t' : Raw} (h : Par t t') (hu : t.isUnits = true) : t'.isUnits = true := by
  induction h with
  | empty => rfl
  | merge _ _ ihl ihr =>
      simp only [Raw.isUnits, Bool.and_eq_true] at hu ⊢
      exact ⟨ihl hu.1, ihr hu.2⟩
  | unitLeft _ _ _ ihr =>
      simp only [Raw.isUnits, Bool.and_eq_true] at hu
      exact ihr hu.2
  | unitRight _ _ ihl _ =>
      simp only [Raw.isUnits, Bool.and_eq_true] at hu
      exact ihl hu.1
  | _ => simp [Raw.isUnits] at hu

theorem par_named_inversion {t t' : Raw} (h : Par t t') (hn : t.isNamed = true) :
    t'.isNamed = true := by
  cases h <;> simp_all [Raw.isNamed]

theorem par_contracted {left left' right right' : Raw} (hl : left.isNamed = true)
    (hr : right.isNamed = true) (pl : Par left left') (pr : Par right right') :
    Par (Raw.contracted left right) (Raw.contracted left' right') := by
  cases pl <;> simp [Raw.isNamed] at hl <;> cases pr <;> simp [Raw.isNamed] at hr <;>
    simp only [Raw.contracted] <;> (try split) <;> (try exact .empty)
  all_goals exact par_subst (by assumption) 0 _ _ (par_unrolled _ (by assumption))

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

theorem spread_units_left {left : Raw} (h : left.isUnits = true) (right : Raw) :
    left.spread right = .empty := by
  cases left <;> simp_all [Raw.isUnits, Raw.spread]

theorem spreadRight_units {right : Raw} (h : right.isUnits = true) (left : Raw) :
    left.spreadRight right = .empty := by
  cases right <;> simp_all [Raw.isUnits, Raw.spreadRight]

theorem spread_units_right (left : Raw) {right : Raw} (h : right.isUnits = true) :
    left.spread right = .empty := by
  cases left <;> simp_all [Raw.isUnits, Raw.spread, spreadRight_units]

theorem spread_named {left : Raw} (h : left.isNamed = true) (right : Raw) :
    left.spread right = left.spreadRight right := by
  cases left <;> simp_all [Raw.isNamed, Raw.spread]

theorem spreadRight_merge (left first second : Raw)
    (h : (Raw.merge first second).isUnits = false) :
    left.spreadRight (.merge first second) =
      .merge (left.spreadRight first) (left.spreadRight second) := by
  simp [Raw.spreadRight, h]

theorem spreadRight_named (left : Raw) {right : Raw} (h : right.isNamed = true) :
    left.spreadRight right = Raw.contracted left right := by
  cases right <;> simp_all [Raw.isNamed, Raw.spreadRight]

theorem contracted_not_named (left : Raw) {right : Raw} (h : right.isNamed = false) :
    Raw.contracted left right = .meet left right := by
  cases left <;> cases right <;> simp_all [Raw.isNamed, Raw.contracted]

theorem spread_spreadRight {left : Raw} (h : left.isNamed = true) (right : Raw) :
    Spread left right (left.spreadRight right) := by
  induction right with
  | merge first second ihf ihs =>
      cases hu : (Raw.merge first second).isUnits
      · rw [spreadRight_merge _ _ _ hu]
        exact .distributeRight h ihf ihs
      · rw [spreadRight_units hu]
        exact .unitsRight hu
  | empty => exact .unitsRight rfl
  | opened label body =>
      rw [spreadRight_named _ rfl]
      exact .contract h rfl
  | filled label content =>
      rw [spreadRight_named _ rfl]
      exact .contract h rfl
  | name n =>
      rw [show left.spreadRight (.name n) = Raw.contracted left (.name n) from rfl,
        contracted_not_named _ rfl]
      exact .keep
  | meet f v =>
      rw [show left.spreadRight (.meet f v) = Raw.contracted left (.meet f v) from rfl,
        contracted_not_named _ rfl]
      exact .keep

theorem spread_spread (left right : Raw) : Spread left right (left.spread right) := by
  induction left with
  | merge first second ihf ihs =>
      cases hu : (Raw.merge first second).isUnits
      · cases hv : right.isUnits
        · simp only [Raw.spread, hu, hv, Bool.or_self, Bool.false_eq_true, ite_false]
          exact .distributeLeft ihf ihs
        · rw [spread_units_right _ hv]
          exact .unitsRight hv
      · rw [spread_units_left hu]
        exact .unitsLeft hu
  | empty => exact .unitsLeft rfl
  | opened label body =>
      rw [spread_named rfl]
      exact spread_spreadRight rfl right
  | filled label content =>
      rw [spread_named rfl]
      exact spread_spreadRight rfl right
  | name n =>
      simp only [Raw.spread]
      split
      · exact .unitsRight (by assumption)
      · exact .keep
  | meet f v =>
      simp only [Raw.spread]
      split
      · exact .unitsRight (by assumption)
      · exact .keep

theorem par_spread {left right result : Raw} (h : Spread left right result) :
    ∀ {left' right' : Raw}, Par left left' → Par right right' →
      Par result (left'.spread right') := by
  induction h with
  | keep => intro left' right' pl pr; exact .meet pl pr (spread_spread _ _)
  | unitsLeft hu =>
      intro left' right' pl pr
      rw [spread_units_left (par_isUnits pl hu)]
      exact .empty
  | unitsRight hu =>
      intro left' right' pl pr
      rw [spread_units_right _ (par_isUnits pr hu)]
      exact .empty
  | @distributeLeft first second right first' second' _ _ ihf ihs =>
      intro left' right' pl pr
      rcases par_merge_inversion pl with ⟨left₁, left₂, rfl, pf, ps⟩ | ⟨pf, ps⟩ | ⟨pf, ps⟩
      · cases hu : (Raw.merge left₁ left₂).isUnits
        · cases hv : right'.isUnits
          · simp only [Raw.spread, hu, hv, Bool.or_self, Bool.false_eq_true, ite_false]
            exact .merge (ihf pf pr) (ihs ps pr)
          · rw [spread_units_right _ hv]
            have hf := ihf pf pr
            have hs := ihs ps pr
            rw [spread_units_right _ hv] at hf hs
            exact .unitLeft hf hs
        · rw [spread_units_left hu]
          simp only [Raw.isUnits, Bool.and_eq_true] at hu
          have hf := ihf pf pr
          have hs := ihs ps pr
          rw [spread_units_left hu.1] at hf
          rw [spread_units_left hu.2] at hs
          exact .unitLeft hf hs
      · have hf := ihf pf pr
        rw [spread_units_left rfl] at hf
        exact .unitLeft hf (ihs ps pr)
      · have hs := ihs ps pr
        rw [spread_units_left rfl] at hs
        exact .unitRight (ihf pf pr) hs
  | @distributeRight left first second first' second' hn _ _ ihf ihs =>
      intro left' right' pl pr
      have hn' := par_named_inversion pl hn
      rcases par_merge_inversion pr with ⟨right₁, right₂, rfl, pf, ps⟩ | ⟨pf, ps⟩ | ⟨pf, ps⟩
      · have hf := ihf pl pf
        have hs := ihs pl ps
        rw [spread_named hn'] at hf hs ⊢
        cases hu : (Raw.merge right₁ right₂).isUnits
        · rw [spreadRight_merge _ _ _ hu]
          exact .merge hf hs
        · rw [spreadRight_units hu]
          simp only [Raw.isUnits, Bool.and_eq_true] at hu
          rw [spreadRight_units hu.1] at hf
          rw [spreadRight_units hu.2] at hs
          exact .unitLeft hf hs
      · have hf := ihf pl pf
        rw [spread_units_right _ rfl] at hf
        exact .unitLeft hf (ihs pl ps)
      · have hs := ihs pl ps
        rw [spread_units_right _ rfl] at hs
        exact .unitRight (ihf pl pf) hs
  | contract hl hr =>
      intro left' right' pl pr
      rw [spread_named (par_named_inversion pl hl),
        spreadRight_named _ (par_named_inversion pr hr)]
      exact par_contracted hl hr pl pr

def Raw.dev : Raw → Raw
  | .filled label content => .filled label content.dev
  | .opened label body => .opened label body.dev
  | .merge left right => Raw.joined left.dev right.dev
  | .meet left right => left.dev.spread right.dev
  | t => t

theorem par_dev {t t' : Raw} (h : Par t t') : Par t' t.dev := by
  induction h with
  | name n => exact .name n
  | filled _ ih => exact .filled ih
  | opened _ ih => exact .opened ih
  | empty => exact .empty
  | merge _ _ ihl ihr => exact par_joined ihl ihr
  | unitLeft _ _ ihl ihr =>
      simp only [Raw.dev]
      rw [par_empty_inversion ihl, joined_empty_left]
      exact ihr
  | unitRight _ _ ihl ihr =>
      simp only [Raw.dev]
      rw [par_empty_inversion ihr, joined_empty_right]
      exact ihl
  | meet _ _ hs ihl ihr => exact par_spread hs ihl ihr

theorem Reds.meet {left left' right right' : Raw} (hl : Reds left left')
    (hr : Reds right right') : Reds (.meet left right) (.meet left' right') :=
  (Reds.map (Raw.meet · _) Red.inMeetLeft hl).trans (Reds.map (Raw.meet _) Red.inMeetRight hr)

theorem Reds.merge {left left' right right' : Raw} (hl : Reds left left')
    (hr : Reds right right') : Reds (.merge left right) (.merge left' right') :=
  (Reds.map (Raw.merge · _) Red.inMergeLeft hl).trans
    (Reds.map (Raw.merge _) Red.inMergeRight hr)

theorem reds_units {t : Raw} (h : t.isUnits = true) : Reds t .empty := by
  induction t with
  | empty => exact .refl _
  | merge left right ihl ihr =>
      simp only [Raw.isUnits, Bool.and_eq_true] at h
      exact (Reds.merge (ihl h.1) (ihr h.2)).trans (.single .unitLeft)
  | _ => simp [Raw.isUnits] at h

theorem red_contracted {left right : Raw} (hl : left.isNamed = true)
    (hr : right.isNamed = true) : Red (.meet left right) (Raw.contracted left right) := by
  cases left <;> simp [Raw.isNamed] at hl <;> cases right <;> simp [Raw.isNamed] at hr <;>
    simp only [Raw.contracted] <;> (try split) <;> (try subst_vars)
  all_goals first
    | exact .mapOnMap
    | exact .filledOnFilled
    | exact .fill
    | exact .fillExchanged
    | exact .miss (by assumption)
    | exact .missExchanged (by assumption)

theorem spread_reds {left right result : Raw} (h : Spread left right result) :
    Reds (.meet left right) result := by
  induction h with
  | keep => exact .refl _
  | unitsLeft hu => exact (Reds.meet (reds_units hu) (.refl _)).trans (.single .nothingLeft)
  | unitsRight hu => exact (Reds.meet (.refl _) (reds_units hu)).trans (.single .nothingRight)
  | distributeLeft _ _ ihf ihs => exact .step .distributeLeft (Reds.merge ihf ihs)
  | distributeRight hn _ _ ihf ihs => exact .step (.distributeRight hn) (Reds.merge ihf ihs)
  | contract hl hr => exact .single (red_contracted hl hr)

theorem par_reds {t t' : Raw} (h : Par t t') : Reds t t' := by
  induction h with
  | filled _ ih => exact Reds.map (Raw.filled _) Red.inFilled ih
  | opened _ ih => exact Reds.map (Raw.opened _) Red.inOpened ih
  | merge _ _ ihl ihr => exact Reds.merge ihl ihr
  | unitLeft _ _ ihl ihr => exact (Reds.merge ihl ihr).trans (.single .unitLeft)
  | unitRight _ _ ihl ihr => exact (Reds.merge ihl ihr).trans (.single .unitRight)
  | meet _ _ hs ihl ihr => exact (Reds.meet ihl ihr).trans (spread_reds hs)
  | _ => exact .refl _

theorem red_par {t t' : Raw} (h : Red t t') : Par t t' := by
  induction h with
  | @fill label body content =>
      have h := Spread.contract (left := .opened label body)
        (right := .filled label content) rfl rfl
      simp only [Raw.contracted, ite_true] at h
      exact .meet (par_refl _) (par_refl _) h
  | @fillExchanged label body content =>
      have h := Spread.contract (left := .filled label content)
        (right := .opened label body) rfl rfl
      simp only [Raw.contracted, ite_true] at h
      exact .meet (par_refl _) (par_refl _) h
  | @miss label other body content hne =>
      have h := Spread.contract (left := .opened label body)
        (right := .filled other content) rfl rfl
      simp only [Raw.contracted, hne, ite_false] at h
      exact .meet (par_refl _) (par_refl _) h
  | @missExchanged label other body content hne =>
      have h := Spread.contract (left := .filled other content)
        (right := .opened label body) rfl rfl
      simp only [Raw.contracted, hne, ite_false] at h
      exact .meet (par_refl _) (par_refl _) h
  | mapOnMap => exact .meet (par_refl _) (par_refl _) (.contract rfl rfl)
  | filledOnFilled => exact .meet (par_refl _) (par_refl _) (.contract rfl rfl)
  | distributeLeft => exact .meet (par_refl _) (par_refl _) (.distributeLeft .keep .keep)
  | distributeRight hn =>
      exact .meet (par_refl _) (par_refl _) (.distributeRight hn .keep .keep)
  | nothingLeft => exact .meet .empty (par_refl _) (.unitsLeft rfl)
  | nothingRight => exact .meet (par_refl _) .empty (.unitsRight rfl)
  | unitLeft => exact .unitLeft .empty (par_refl _)
  | unitRight => exact .unitRight (par_refl _) .empty
  | inFilled _ ih => exact .filled ih
  | inOpened _ ih => exact .opened ih
  | inMergeLeft _ ih => exact .merge ih (par_refl _)
  | inMergeRight _ ih => exact .merge (par_refl _) ih
  | inMeetLeft _ ih => exact .meet ih (par_refl _) .keep
  | inMeetRight _ ih => exact .meet (par_refl _) ih .keep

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
