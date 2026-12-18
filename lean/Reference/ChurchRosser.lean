import Reference.Coherence

namespace Core

theorem Rearranges.lift {a b} (h : Rearranges a b) (j : Nat) :
    Rearranges (a.lift j) (b.lift j) := by
  induction h generalizing j with
  | refl => exact .refl _
  | symm _ hl => exact .symm (hl _)
  | trans _ _ hl hr => exact .trans (hl _) (hr _)
  | opened l _ hl => exact .opened l (hl _)
  | closed l _ hl => exact .closed l (hl _)
  | sum _ _ hl hr => exact .sum (hl _) (hr _)
  | product _ _ hl hr => exact .product (hl _) (hr _)
  | meet _ _ hl hr => exact .meet (hl _) (hr _)
  | sumComm => exact .sumComm _ _
  | productComm => exact .productComm _ _
  | meetComm => exact .meetComm _ _
  | sumAssoc => exact .sumAssoc _ _ _
  | productAssoc => exact .productAssoc _ _ _

theorem Rearranges.subst {a b} (h : Rearranges a b) {u v} (uv : Rearranges u v) (j : Nat) :
    Rearranges (a.subst j u) (b.subst j v) := by
  have same (t : Raw) {u v} (e : Rearranges u v) (k : Nat) :
      Rearranges (t.subst k u) (t.subst k v) := by
    induction t generalizing k u v with
    | name n => simp only [Raw.subst]; split <;> first | exact e | exact .refl _
    | opened l _ ih => exact .opened l (ih (e.lift 0) _)
    | closed l _ ih => exact .closed l (ih (e.lift 0) _)
    | sum _ _ l r => exact .sum (l e _) (r e _)
    | product _ _ l r => exact .product (l e _) (r e _)
    | meet _ _ l r => exact .meet (l e _) (r e _)
    | _ => exact .refl _
  apply Rearranges.trans _ (same b uv j)
  clear uv v
  induction h generalizing j u with
  | refl => exact .refl _
  | symm _ hl => exact .symm (hl _)
  | trans _ _ hl hr => exact .trans (hl _) (hr _)
  | opened l _ hl => exact .opened l (hl _)
  | closed l _ hl => exact .closed l (hl _)
  | sum _ _ hl hr => exact .sum (hl _) (hr _)
  | product _ _ hl hr => exact .product (hl _) (hr _)
  | meet _ _ hl hr => exact .meet (hl _) (hr _)
  | sumComm => exact .sumComm _ _
  | productComm => exact .productComm _ _
  | meetComm => exact .meetComm _ _
  | sumAssoc => exact .sumAssoc _ _ _
  | productAssoc => exact .productAssoc _ _ _

private theorem rearrange_result {f g a b} (fg : Rearranges f g) (ab : Rearranges a b)
    (l : String) : Rearranges (f.subst 0 (Raw.held l a)) (g.subst 0 (Raw.held l b)) :=
  fg.subst (ab.subst (.closed l ab) 0) 0

private theorem regroup_contract {a b c} (g : Regroups a b) (h : Contracts a c) :
    ∃ d, Contracts b d ∧ Rearranges c d := by
  induction g generalizing c with
  | sumComm _ _ =>
      cases h with
      | inSumLeft d => exact ⟨_, .inSumRight d, .sumComm _ _⟩
      | inSumRight d => exact ⟨_, .inSumLeft d, .sumComm _ _⟩
  | sumAssoc _ _ _ =>
      cases h with
      | inSumLeft h => exact ⟨_, .inSumLeft (.inSumLeft h), .sumAssoc _ _ _⟩
      | inSumRight h =>
          cases h with
          | inSumRight h => exact ⟨_, .inSumRight h, .sumAssoc _ _ _⟩
          | inSumLeft h => exact ⟨_, .inSumLeft (.inSumRight h), .sumAssoc _ _ _⟩
  | sumUnassoc _ _ _ =>
      cases h with
      | inSumRight h => exact ⟨_, .inSumRight (.inSumRight h), .symm (.sumAssoc _ _ _)⟩
      | inSumLeft h =>
          cases h with
          | inSumLeft h => exact ⟨_, .inSumLeft h, .symm (.sumAssoc _ _ _)⟩
          | inSumRight h => exact ⟨_, .inSumRight (.inSumLeft h), .symm (.sumAssoc _ _ _)⟩
  | productComm _ _ =>
      cases h with
      | inProductLeft d => exact ⟨_, .inProductRight d, .productComm _ _⟩
      | inProductRight d => exact ⟨_, .inProductLeft d, .productComm _ _⟩
  | productAssoc _ _ _ =>
      cases h with
      | inProductLeft h => exact ⟨_, .inProductLeft (.inProductLeft h), .productAssoc _ _ _⟩
      | inProductRight h =>
          cases h with
          | inProductRight h => exact ⟨_, .inProductRight h, .productAssoc _ _ _⟩
          | inProductLeft h => exact ⟨_, .inProductLeft (.inProductRight h), .productAssoc _ _ _⟩
  | productUnassoc _ _ _ =>
      cases h with
      | inProductRight h =>
          exact ⟨_, .inProductRight (.inProductRight h), .symm (.productAssoc _ _ _)⟩
      | inProductLeft h =>
          cases h with
          | inProductLeft h => exact ⟨_, .inProductLeft h, .symm (.productAssoc _ _ _)⟩
          | inProductRight h =>
              exact ⟨_, .inProductRight (.inProductLeft h), .symm (.productAssoc _ _ _)⟩
  | meetComm _ _ =>
      cases h with
      | inMeetLeft d => exact ⟨_, .inMeetRight d, .meetComm _ _⟩
      | inMeetRight d => exact ⟨_, .inMeetLeft d, .meetComm _ _⟩
      | close => exact ⟨_, .closeExchanged, .refl _⟩
      | closeExchanged => exact ⟨_, .close, .refl _⟩
  | opened l g ih =>
      cases h with
      | inOpened h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inOpened d, .opened l e⟩
  | closed l g ih =>
      cases h with
      | inClosed h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inClosed d, .closed l e⟩
  | sumLeft g ih =>
      cases h with
      | inSumLeft h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inSumLeft d, .sum e (.refl _)⟩
      | inSumRight h => exact ⟨_, .inSumRight h, .sum g.rearranges (.refl _)⟩
  | sumRight g ih =>
      cases h with
      | inSumRight h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inSumRight d, .sum (.refl _) e⟩
      | inSumLeft h => exact ⟨_, .inSumLeft h, .sum (.refl _) g.rearranges⟩
  | productLeft g ih =>
      cases h with
      | inProductLeft h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inProductLeft d, .product e (.refl _)⟩
      | inProductRight h => exact ⟨_, .inProductRight h, .product g.rearranges (.refl _)⟩
  | productRight g ih =>
      cases h with
      | inProductRight h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inProductRight d, .product (.refl _) e⟩
      | inProductLeft h => exact ⟨_, .inProductLeft h, .product (.refl _) g.rearranges⟩
  | meetLeft g ih =>
      cases h with
      | inMeetLeft h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inMeetLeft d, .meet e (.refl _)⟩
      | inMeetRight h => exact ⟨_, .inMeetRight h, .meet g.rearranges (.refl _)⟩
      | close =>
          cases g with
          | opened l g => exact ⟨_, .close, rearrange_result g.rearranges (.refl _) _⟩
      | closeExchanged =>
          cases g with
          | closed l g => exact ⟨_, .closeExchanged, rearrange_result (.refl _) g.rearranges _⟩
  | meetRight g ih =>
      cases h with
      | inMeetRight h =>
          obtain ⟨_, d, e⟩ := ih h
          exact ⟨_, .inMeetRight d, .meet (.refl _) e⟩
      | inMeetLeft h => exact ⟨_, .inMeetLeft h, .meet (.refl _) g.rearranges⟩
      | close =>
          cases g with
          | closed l g => exact ⟨_, .close, rearrange_result (.refl _) g.rearranges _⟩
      | closeExchanged =>
          cases g with
          | opened l g => exact ⟨_, .closeExchanged, rearrange_result g.rearranges (.refl _) _⟩

private theorem Rearranges.contract {a b c} (e : Rearranges a b) (h : Contracts a c) :
    ∃ d, Contracts b d ∧ Rearranges c d := by
  have path := e.regroups
  clear e
  induction path generalizing c with
  | refl => exact ⟨_, h, .refl _⟩
  | step g _ ih =>
      obtain ⟨_, k, ek⟩ := regroup_contract g h
      obtain ⟨_, l, el⟩ := ih k
      exact ⟨_, l, .trans ek el⟩

theorem Rearranges.contracts {a b c} (e : Rearranges a b) (h : Steps Contracts a c) :
    ∃ d, Steps Contracts b d ∧ Rearranges c d := by
  induction h generalizing b with
  | refl => exact ⟨_, .refl _, e⟩
  | step k _ ih =>
      obtain ⟨_, d, ed⟩ := e.contract k
      obtain ⟨_, path, eqv⟩ := ih ed
      exact ⟨_, .step d path, eqv⟩

private theorem DistNormal.stays {a b} (normal : DistNormal a) (s : Steps Distributes a b) :
    b = a := by
  cases s with
  | refl => rfl
  | step h _ => exact False.elim (normal _ h)

private theorem normal_unique {a b u v} (eqv : Rearranges a b)
    (l : Steps Distributes a u) (r : Steps Distributes b v)
    (nu : DistNormal u) (nv : DistNormal v) : Rearranges u v := by
  obtain ⟨_, _, sc, sd, e⟩ := distribution_confluence eqv l r
  simpa only [nu.stays sc, nv.stays sd] using e

private def Round (a b : Raw) : Prop :=
  ∃ m n, Steps Contracts a m ∧ Steps Distributes m n ∧ DistNormal n ∧ Rearranges n b ∧ DistNormal b

private theorem round_move {a b c} (eqv : Rearranges a b) (r : Round a c) : Round b c := by
  obtain ⟨m, n, am, mn, nn, e, nc⟩ := r
  obtain ⟨m', bm, em⟩ := eqv.contracts am
  obtain ⟨n', sn, hn⟩ := distribution_normalizes m'
  exact ⟨m', n', bm, sn, hn, .trans (.symm (normal_unique em mn sn nn hn)) e, nc⟩

private theorem round_diamond {t a b} (l : Round t a) (r : Round t b) :
    ∃ c, Round a c ∧ Round b c := by
  obtain ⟨m, u, tm, mu, nu, ua, _⟩ := l
  obtain ⟨k, v, tk, kv, nv, vb, _⟩ := r
  obtain ⟨j, mj, kj⟩ := matching_paths_confluent tm tk
  obtain ⟨p, jp, up⟩ := matching_distribution_commute mj mu
  obtain ⟨q, jq, vq⟩ := matching_distribution_commute kj kv
  obtain ⟨x, px, nx⟩ := distribution_normalizes p
  obtain ⟨y, qy, ny⟩ := distribution_normalizes q
  have xy := normal_unique (.refl _) (jp.trans px) (jq.trans qy) nx ny
  exact ⟨x, round_move ua ⟨p, x, up, px, nx, .refl _, nx⟩,
    round_move vb ⟨q, y, vq, qy, ny, .symm xy, nx⟩⟩

private theorem round_strip {a b c} (h : Round a b) (path : Steps Round a c) :
    ∃ d, Steps Round b d ∧ Round c d := by
  induction path generalizing b with
  | refl => exact ⟨_, .refl _, h⟩
  | step s _ ih =>
      obtain ⟨_, rl, rr⟩ := round_diamond h s
      obtain ⟨d, sl, sr⟩ := ih rr
      exact ⟨d, .step rl sl, sr⟩

private theorem round_paths {a b c} (l : Steps Round a b) (r : Steps Round a c) :
    ∃ d, Steps Round b d ∧ Steps Round c d := by
  induction l generalizing c with
  | refl => exact ⟨_, r, .refl _⟩
  | step h _ ih =>
      obtain ⟨_, sl, sr⟩ := round_strip h r
      obtain ⟨d, hl, hr⟩ := ih sl
      exact ⟨d, hl, .step sr hr⟩

private theorem normalize_path {t u n} (s : Reds t u) (tn : Steps Distributes t n)
    (nn : DistNormal n) : ∃ v, Steps Round n v ∧ Steps Distributes u v ∧ DistNormal v := by
  induction s generalizing n with
  | refl => exact ⟨_, .refl _, tn, nn⟩
  | step h _ ih =>
      obtain ⟨v, sv, nv⟩ := distribution_normalizes _
      rcases h.split with m | d
      · obtain ⟨p, sp, np⟩ := matching_distribution_commute (.single m) tn
        obtain ⟨q, pq, nq⟩ := distribution_normalizes p
        have eqv := normal_unique (.refl _) (sp.trans pq) sv nq nv
        obtain ⟨w, vw, uw, nw⟩ := ih sv nv
        exact ⟨w, .step ⟨p, q, np, pq, nq, eqv, nv⟩ vw, uw, nw⟩
      · have eqv := normal_unique (.refl _) tn (.step d sv) nn nv
        obtain ⟨w, vw, uw, nw⟩ := ih sv nv
        exact ⟨w, .step ⟨n, n, .refl _, .refl _, nn, eqv, nv⟩ vw, uw, nw⟩

private theorem Contracts.red {a b} (s : Contracts a b) : Red a b := by
  induction s <;> constructor! <;> assumption

private theorem Distributes.red {a b} (s : Distributes a b) : Red a b := by
  induction s <;> constructor! <;> assumption

private theorem Steps.reds {r a b} (s : Steps r a b) (map : ∀ {x y}, r x y → Red x y) :
    Reds a b := by
  induction s with
  | refl => exact .refl _
  | step h _ ih => exact .step (map h) ih

private theorem round_realize {a b c} (p : Steps Round a b) (e : Rearranges a c) :
    ∃ d, Reds c d ∧ Rearranges b d := by
  induction p generalizing c with
  | refl => exact ⟨_, .refl _, e⟩
  | step h _ ih =>
      obtain ⟨m, n, cm, mn, _, en, _⟩ := round_move e h
      obtain ⟨d, nd, ed⟩ := ih (.symm en)
      exact ⟨d, (cm.reds Contracts.red).trans ((mn.reds Distributes.red).trans nd), ed⟩

theorem confluence : ConfluentUpTo Rearranges := by
  intro t a b ta tb
  obtain ⟨n, tn, nn⟩ := distribution_normalizes t
  obtain ⟨u, nu, au, _⟩ := normalize_path ta tn nn
  obtain ⟨v, nv, bv, _⟩ := normalize_path tb tn nn
  obtain ⟨_, left, right⟩ := round_paths nu nv
  obtain ⟨c, uc, ec⟩ := round_realize left (.refl _)
  obtain ⟨d, vd, ed⟩ := round_realize right (.refl _)
  exact ⟨c, d, (au.reds Distributes.red).trans uc, (bv.reds Distributes.red).trans vd,
    .trans (.symm ec) ed⟩
end Core
