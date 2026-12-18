import Reference.Local

namespace Core

inductive Regroups : Raw → Raw → Prop where
  | sumComm (a b) : Regroups (.sum a b) (.sum b a)
  | productComm (a b) : Regroups (.product a b) (.product b a)
  | meetComm (a b) : Regroups (.meet a b) (.meet b a)
  | sumAssoc (a b c) : Regroups (.sum a (.sum b c)) (.sum (.sum a b) c)
  | productAssoc (a b c) : Regroups (.product a (.product b c)) (.product (.product a b) c)
  | sumUnassoc (a b c) : Regroups (.sum (.sum a b) c) (.sum a (.sum b c))
  | productUnassoc (a b c) : Regroups (.product (.product a b) c) (.product a (.product b c))
  | opened (l : String) {a b} : Regroups a b → Regroups (.opened l a) (.opened l b)
  | closed (l : String) {a b} : Regroups a b → Regroups (.closed l a) (.closed l b)
  | sumLeft {a b c} : Regroups a b → Regroups (.sum a c) (.sum b c)
  | sumRight {a b c} : Regroups a b → Regroups (.sum c a) (.sum c b)
  | productLeft {a b c} : Regroups a b → Regroups (.product a c) (.product b c)
  | productRight {a b c} : Regroups a b → Regroups (.product c a) (.product c b)
  | meetLeft {a b c} : Regroups a b → Regroups (.meet a c) (.meet b c)
  | meetRight {a b c} : Regroups a b → Regroups (.meet c a) (.meet c b)

theorem Regroups.reverse {a b} (h : Regroups a b) : Regroups b a := by
  induction h with
  | sumComm _ _ => exact .sumComm _ _
  | meetComm _ _ => exact .meetComm _ _
  | productComm _ _ => exact .productComm _ _
  | sumAssoc _ _ _ => exact .sumUnassoc _ _ _
  | sumUnassoc _ _ _ => exact .sumAssoc _ _ _
  | productAssoc _ _ _ => exact .productUnassoc _ _ _
  | productUnassoc _ _ _ => exact .productAssoc _ _ _
  | _ => constructor! ; assumption

theorem Regroups.rearranges {a b} (h : Regroups a b) : Rearranges a b := by
  induction h with
  | sumUnassoc _ _ _ => exact .symm (.sumAssoc _ _ _)
  | productUnassoc _ _ _ => exact .symm (.productAssoc _ _ _)
  | sumComm a b => exact .sumComm a b
  | sumAssoc a b c => exact .sumAssoc a b c
  | sumLeft _ ih => exact .sum ih (.refl _)
  | sumRight _ ih => exact .sum (.refl _) ih
  | productComm a b => exact .productComm a b
  | productAssoc a b c => exact .productAssoc a b c
  | productLeft _ ih => exact .product ih (.refl _)
  | productRight _ ih => exact .product (.refl _) ih
  | meetComm a b => exact .meetComm a b
  | meetLeft _ ih => exact .meet ih (.refl _)
  | meetRight _ ih => exact .meet (.refl _) ih
  | opened l _ ih => exact .opened l ih
  | closed l _ ih => exact .closed l ih

theorem Rearranges.regroups {a b} (h : Rearranges a b) : Steps Regroups a b := by
  induction h with
  | refl => exact .refl _
  | symm e ih =>
      clear e
      induction ih with
      | refl => exact .refl _
      | step r _ ih => exact ih.trans (.single (.reverse r))
  | trans _ _ ih jh => exact ih.trans jh
  | opened l _ ih => exact ih.map (Raw.opened l) (Regroups.opened l)
  | closed l _ ih => exact ih.map (Raw.closed l) (Regroups.closed l)
  | sum _ _ l r =>
      exact (l.map (Raw.sum · _) Regroups.sumLeft).trans (r.map (Raw.sum _) Regroups.sumRight)
  | product _ _ l r =>
      exact (l.map (Raw.product · _) Regroups.productLeft).trans
        (r.map (Raw.product _) Regroups.productRight)
  | meet _ _ l r =>
      exact (l.map (Raw.meet · _) Regroups.meetLeft).trans (r.map (Raw.meet _) Regroups.meetRight)
  | _ => apply Steps.single; constructor!

def DistNormal (a : Raw) := ∀ b, ¬ Distributes a b

theorem distribution_normalizes (a : Raw) : ∃ b, Steps Distributes a b ∧ DistNormal b := by
  induction a using distribution_terminates.induction with
  | h a ih =>
      by_cases normal : DistNormal a
      · exact ⟨_, .refl _, normal⟩
      · simp only [DistNormal, Classical.not_forall] at normal
        obtain ⟨b, step⟩ := normal
        replace step := Classical.byContradiction step
        obtain ⟨c, path, hc⟩ := ih b step
        exact ⟨c, .step step path, hc⟩

private theorem weight_le {a b} (h : Steps Distributes a b) : b.weight ≤ a.weight := by
  induction h with
  | refl => exact Nat.le_refl _
  | step r _ ih => exact Nat.le_trans ih (Nat.le_of_lt r.decreases)

private def SameNormals (a b : Raw) : Prop :=
  ∀ {u v}, Steps Distributes a u → Steps Distributes b v → DistNormal u → DistNormal v →
    Rearranges u v

private theorem SameNormals.chain {a b c} (ab : SameNormals a b) (bc : SameNormals b c) :
    SameNormals a c := by
  obtain ⟨v, path, normal⟩ := distribution_normalizes b
  exact fun l r nl nr ↦ .trans (ab l path nl normal) (bc path r normal nr)

theorem distribution_confluence_of_coherence
    (cohere : ∀ {a b c}, Regroups a b → Distributes a c → DistJoin c b)
    {a b u v} (eqv : Rearranges a b) (au : Steps Distributes a u) (bv : Steps Distributes b v) :
    DistJoin u v := by
  have general (n : Nat) : ∀ {x y : Raw}, x.weight = n → Rearranges x y → SameNormals x y := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have unique (x : Raw) (hx : x.weight = n) : SameNormals x x := by
        intro u v l r nu nv
        cases l with
        | refl =>
            cases r with
            | refl => exact .refl _
            | step h _ => exact False.elim (nu _ h)
        | step h l =>
            cases r with
            | refl => exact False.elim (nv _ h)
            | step k r =>
              obtain ⟨c, d, lc, rd, cd⟩ := distribution_local h k
              obtain ⟨i, ci, ni⟩ := distribution_normalizes c
              obtain ⟨j, dj, nj⟩ := distribution_normalizes d
              have low := Nat.lt_of_le_of_lt (weight_le lc) h.decreases
              rw [hx] at low
              exact .trans (ih _ (hx ▸ h.decreases) rfl (.refl _) l (lc.trans ci) nu ni)
                (.trans (ih _ low rfl cd ci dj ni nj)
                  (ih _ (hx ▸ k.decreases) rfl (.refl _) (rd.trans dj) r nj nv))
      have one {x y : Raw} (hx : x.weight = n) (s : Regroups x y) : SameNormals x y := by
        intro u v l r nu nv
        have hy := s.rearranges.weight_eq.symm.trans hx
        cases l with
        | refl =>
            cases r with
            | refl => exact s.rearranges
            | step k _ =>
                obtain ⟨c, d, sc, sd, eq⟩ := cohere (.reverse s) k
                cases sd with
                | step h _ => exact False.elim (nu _ h)
                | refl =>
                    have le := weight_le sc
                    have lt := k.decreases
                    have same := eq.weight_eq
                    omega
        | step h l =>
            obtain ⟨c, d, sc, sd, eq⟩ := cohere s h
            obtain ⟨i, ci, ni⟩ := distribution_normalizes c
            obtain ⟨j, dj, nj⟩ := distribution_normalizes d
            have low := Nat.lt_of_le_of_lt (weight_le sc) h.decreases
            rw [hx] at low
            exact .trans (ih _ (hx ▸ h.decreases) rfl (.refl _) l (sc.trans ci) nu ni)
              (.trans (ih _ low rfl eq ci dj ni nj) (unique y hy (sd.trans dj) r nj nv))
      intro x y hx e
      have path := e.regroups
      clear e
      induction path with
      | refl => intro u v; exact unique _ hx
      | step s _ rest =>
          intro u v
          exact SameNormals.chain (one hx s) (rest (s.rearranges.weight_eq.symm.trans hx))
  obtain ⟨c, uc, nc⟩ := distribution_normalizes u
  obtain ⟨d, vd, nd⟩ := distribution_normalizes v
  exact ⟨c, d, uc, vd, general _ rfl eqv (au.trans uc) (bv.trans vd) nc nd⟩

end Core
