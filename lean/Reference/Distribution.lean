import Reference.Confluence

namespace Core

private def Raw.weight : Raw → Nat
  | .name _ | .zero | .one => 3
  | .opened _ t | .closed _ t => t.weight + 1
  | .sum a b => a.weight + b.weight + 1
  | .product a b => a.weight * b.weight
  | .meet a b => 2 ^ (a.weight * b.weight)

private theorem sum_lt_product {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) : a + b < a * b := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem weight_bound (t : Raw) : 3 ≤ t.weight := by
  induction t with
  | product a b ha hb => exact Nat.le_trans (by decide : 3 ≤ 3 * 3) (Nat.mul_le_mul ha hb)
  | meet a b ha hb =>
      exact Nat.le_trans (by decide : 3 ≤ 2 ^ (3 * 3))
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ha hb))
  | _ => simp_all [Raw.weight] <;> omega

private theorem distribute_product {a b c : Nat} (hc : 3 ≤ c) :
    a * c + b * c + 1 < (a + b + 1) * c := by
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem distribute_meet_product {a b c : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) :
    2 ^ (a * c) * 2 ^ (b * c) < 2 ^ ((a * b) * c) := by
  rw [← Nat.pow_add, ← Nat.add_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right (sum_lt_product ha hb)
    (by omega))

private theorem distribute_meet_sum {a b c : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) :
    2 ^ (a * c) + 2 ^ (b * c) + 1 < 2 ^ ((a + b + 1) * c) := by
  have bound (x : Nat) (hx : 3 ≤ x) : 3 ≤ 2 ^ (x * c) :=
    Nat.le_trans (by decide : 3 ≤ 2 ^ (3 * 3)) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul hx hc))
  have h := sum_lt_product (bound a ha) (bound b hb)
  rw [← Nat.pow_add, ← Nat.add_mul] at h
  have h' := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.mul_lt_mul_of_pos_right (show a + b < a + b + 1 by omega) (show 0 < c by omega))
  omega

inductive Distributes : Raw → Raw → Prop where
  | miss {label other : String} {body content : Raw} : other ≠ label →
      Distributes (.meet (.opened label body) (.closed other content)) .one
  | missExchanged {label other : String} {body content : Raw} : other ≠ label →
      Distributes (.meet (.closed other content) (.opened label body)) .one
  | openedOnOpened {label other : String} {body body' : Raw} :
      Distributes (.meet (.opened label body) (.opened other body')) .one
  | closedOnClosed {label other : String} {content content' : Raw} :
      Distributes (.meet (.closed label content) (.closed other content')) .one
  | meetZeroLeft {right : Raw} : Distributes (.meet .zero right) .zero
  | meetZeroRight {left : Raw} : Distributes (.meet left .zero) .zero
  | meetSumLeft {first second right : Raw} :
      Distributes (.meet (.sum first second) right) (.sum (.meet first right) (.meet second right))
  | meetSumRight {left first second : Raw} :
      Distributes (.meet left (.sum first second)) (.sum (.meet left first) (.meet left second))
  | meetOneLeft {right : Raw} : right.isNames = true → Distributes (.meet .one right) .one
  | meetOneRight {left : Raw} : left.isNames = true → Distributes (.meet left .one) .one
  | meetProductLeft {first second right : Raw} : right.isNames = true →
      Distributes (.meet (.product first second) right)
        (.product (.meet first right) (.meet second right))
  | meetProductRight {left first second : Raw} : left.isNames = true →
      Distributes (.meet left (.product first second))
        (.product (.meet left first) (.meet left second))
  | sumZeroLeft {right : Raw} : Distributes (.sum .zero right) right
  | sumZeroRight {left : Raw} : Distributes (.sum left .zero) left
  | productZeroLeft {right : Raw} : Distributes (.product .zero right) .zero
  | productZeroRight {left : Raw} : Distributes (.product left .zero) .zero
  | productOneLeft {right : Raw} : Distributes (.product .one right) right
  | productOneRight {left : Raw} : Distributes (.product left .one) left
  | productSumLeft {first second right : Raw} :
      Distributes (.product (.sum first second) right)
        (.sum (.product first right) (.product second right))
  | productSumRight {left first second : Raw} :
      Distributes (.product left (.sum first second))
        (.sum (.product left first) (.product left second))
  | inClosed {label : String} {content content' : Raw} : Distributes content content' →
      Distributes (.closed label content) (.closed label content')
  | inOpened {label : String} {body body' : Raw} : Distributes body body' →
      Distributes (.opened label body) (.opened label body')
  | inSumLeft {left left' right : Raw} : Distributes left left' →
      Distributes (.sum left right) (.sum left' right)
  | inSumRight {left right right' : Raw} : Distributes right right' →
      Distributes (.sum left right) (.sum left right')
  | inProductLeft {left left' right : Raw} : Distributes left left' →
      Distributes (.product left right) (.product left' right)
  | inProductRight {left right right' : Raw} : Distributes right right' →
      Distributes (.product left right) (.product left right')
  | inMeetLeft {left left' right : Raw} : Distributes left left' →
      Distributes (.meet left right) (.meet left' right)
  | inMeetRight {left right right' : Raw} : Distributes right right' →
      Distributes (.meet left right) (.meet left right')

private theorem meet_bound (a b : Raw) : 3 < 2 ^ (a.weight * b.weight) :=
  Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ (3 * 3))
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (weight_bound a) (weight_bound b)))

theorem Distributes.decreases {t u} (step : Distributes t u) : u.weight < t.weight := by
  induction step with
  | miss => exact meet_bound _ _
  | missExchanged => exact meet_bound _ _
  | openedOnOpened => exact meet_bound _ _
  | closedOnClosed => exact meet_bound _ _
  | meetZeroLeft => exact meet_bound _ _
  | meetZeroRight => exact meet_bound _ _
  | meetOneLeft => exact meet_bound _ _
  | meetOneRight => exact meet_bound _ _
  | meetSumLeft => exact distribute_meet_sum (weight_bound _) (weight_bound _) (weight_bound _)
  | @meetSumRight l a b =>
      simpa only [Raw.weight, Nat.mul_comm l.weight] using
        distribute_meet_sum (weight_bound a) (weight_bound b) (weight_bound l)
  | meetProductLeft =>
      exact distribute_meet_product (weight_bound _) (weight_bound _) (weight_bound _)
  | @meetProductRight l a b _ =>
      simpa only [Raw.weight, Nat.mul_comm l.weight] using
        distribute_meet_product (weight_bound a) (weight_bound b) (weight_bound l)
  | sumZeroLeft | sumZeroRight => simp [Raw.weight] ; omega
  | productZeroLeft | productZeroRight =>
      exact Nat.lt_of_lt_of_le (by decide : 3 < 3 * 3)
        (Nat.mul_le_mul (weight_bound _) (weight_bound _))
  | @productOneLeft a | @productOneRight a =>
      simp [Raw.weight, Nat.mul_comm] ; have := weight_bound a ; omega
  | productSumLeft => exact distribute_product (weight_bound _)
  | @productSumRight l a b =>
      simpa only [Raw.weight, Nat.mul_comm l.weight] using
        distribute_product (a := a.weight) (b := b.weight) (weight_bound l)
  | inClosed _ ih | inOpened _ ih | inSumLeft _ ih | inSumRight _ ih =>
      simp only [Raw.weight] ; omega
  | inProductLeft _ ih =>
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.lt_of_lt_of_le (by decide : 0 < 3) (weight_bound _))
  | inProductRight _ ih =>
      exact Nat.mul_lt_mul_of_pos_left ih (Nat.lt_of_lt_of_le (by decide : 0 < 3) (weight_bound _))
  | inMeetLeft _ ih =>
      exact Nat.pow_lt_pow_right (by decide)
        (Nat.mul_lt_mul_of_pos_right ih (Nat.lt_of_lt_of_le (by decide : 0 < 3) (weight_bound _)))
  | inMeetRight _ ih =>
      exact Nat.pow_lt_pow_right (by decide)
        (Nat.mul_lt_mul_of_pos_left ih (Nat.lt_of_lt_of_le (by decide : 0 < 3) (weight_bound _)))

theorem distribution_terminates : WellFounded (fun u t ↦ Distributes t u) :=
  Subrelation.wf (fun h ↦ h.decreases) (measure Raw.weight).wf

inductive Contracts : Raw → Raw → Prop where
  | close {label : String} {body content : Raw} :
      Contracts (.meet (.opened label body) (.closed label content))
        (body.subst 0 (Raw.held label content))
  | closeExchanged {label : String} {body content : Raw} :
      Contracts (.meet (.closed label content) (.opened label body))
        (body.subst 0 (Raw.held label content))
  | inClosed {label : String} {content content' : Raw} : Contracts content content' →
      Contracts (.closed label content) (.closed label content')
  | inOpened {label : String} {body body' : Raw} : Contracts body body' →
      Contracts (.opened label body) (.opened label body')
  | inSumLeft {left left' right : Raw} : Contracts left left' →
      Contracts (.sum left right) (.sum left' right)
  | inSumRight {left right right' : Raw} : Contracts right right' →
      Contracts (.sum left right) (.sum left right')
  | inProductLeft {left left' right : Raw} : Contracts left left' →
      Contracts (.product left right) (.product left' right)
  | inProductRight {left right right' : Raw} : Contracts right right' →
      Contracts (.product left right) (.product left right')
  | inMeetLeft {left left' right : Raw} : Contracts left left' →
      Contracts (.meet left right) (.meet left' right)
  | inMeetRight {left right right' : Raw} : Contracts right right' →
      Contracts (.meet left right) (.meet left right')

theorem Red.split {t u} (h : Red t u) : Contracts t u ∨ Distributes t u := by
  induction h with
  | close => exact .inl .close
  | closeExchanged => exact .inl .closeExchanged
  | miss h => exact .inr (.miss h)
  | missExchanged h => exact .inr (.missExchanged h)
  | openedOnOpened => exact .inr .openedOnOpened
  | closedOnClosed => exact .inr .closedOnClosed
  | meetZeroLeft => exact .inr .meetZeroLeft
  | meetZeroRight => exact .inr .meetZeroRight
  | meetSumLeft => exact .inr .meetSumLeft
  | meetSumRight => exact .inr .meetSumRight
  | meetOneLeft h => exact .inr (.meetOneLeft h)
  | meetOneRight h => exact .inr (.meetOneRight h)
  | meetProductLeft h => exact .inr (.meetProductLeft h)
  | meetProductRight h => exact .inr (.meetProductRight h)
  | sumZeroLeft => exact .inr .sumZeroLeft
  | sumZeroRight => exact .inr .sumZeroRight
  | productZeroLeft => exact .inr .productZeroLeft
  | productZeroRight => exact .inr .productZeroRight
  | productOneLeft => exact .inr .productOneLeft
  | productOneRight => exact .inr .productOneRight
  | productSumLeft => exact .inr .productSumLeft
  | productSumRight => exact .inr .productSumRight
  | inClosed _ ih => exact ih.imp Contracts.inClosed Distributes.inClosed
  | inOpened _ ih => exact ih.imp Contracts.inOpened Distributes.inOpened
  | inSumLeft _ ih => exact ih.imp Contracts.inSumLeft Distributes.inSumLeft
  | inSumRight _ ih => exact ih.imp Contracts.inSumRight Distributes.inSumRight
  | inProductLeft _ ih => exact ih.imp Contracts.inProductLeft Distributes.inProductLeft
  | inProductRight _ ih => exact ih.imp Contracts.inProductRight Distributes.inProductRight
  | inMeetLeft _ ih => exact ih.imp Contracts.inMeetLeft Distributes.inMeetLeft
  | inMeetRight _ ih => exact ih.imp Contracts.inMeetRight Distributes.inMeetRight

theorem Rearranges.weight_eq {t u} (h : Rearranges t u) : t.weight = u.weight := by
  induction h <;> simp_all [Raw.weight, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    Nat.mul_assoc, Nat.mul_comm]

end Core
