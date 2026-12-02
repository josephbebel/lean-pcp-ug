import PCP.MRLowDegree.Section9.Claim91.Statements

/-!
# Lemma 9.1: the Claim 1 / Claim 2 induction

This file contains the abstract induction on the dimension in the proof of Lemma 9.1 of
Moshkovitz--Raz, "Sub-Constant Error Low Degree Test of Almost Linear Size".  It works with the
universal Claim1/Claim2 statements of `PCP.MRLowDegree.Section9.Claim91.Statements`, quantified
over all plane oracles of a given dimension, rather than with a single fixed oracle.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The two induction steps of Lemma 9.1, Claim 9.1.1 and Claim 9.1.2, propagate Claim2 from
dimension `2` to every dimension `q ≥ 2`.
-/
theorem planeOracleClaim1Claim2_of_steps
    {d0 : ℕ}
    (hbase : PlaneOracleClaim2At (K := K) (F := F) 2 d0)
    (hClaim1ToClaim2 :
      ∀ {q : ℕ}, 2 ≤ q →
        PlaneOracleClaim1ToClaim2At (K := K) (F := F) q d0)
    (hClaim2ToNextClaim1 :
      ∀ {q : ℕ}, 2 ≤ q →
        PlaneOracleClaim2ToNextClaim1At (K := K) (F := F) q d0) :
    ∀ {q : ℕ}, 2 ≤ q →
        PlaneOracleClaim2At (K := K) (F := F) q d0 := by
  -- Paper base case (proof of Lemma 9.1): `Claim2[2]` is supplied directly,
  -- with the degenerate-direction mass charged to its `6θ_2` loss.  The induction
  -- then only tracks `Claim2[q]`; `Claim1[q+1]` is an on-the-fly intermediate.
  intro q hq
  induction q with
  | zero =>
      omega
  | succ q ih =>
      by_cases hq_prev : 2 ≤ q
      · have hprev : PlaneOracleClaim2At (K := K) (F := F) q d0 := ih hq_prev
        have hclaim1 :
            PlaneOracleClaim1At (K := K) (F := F) (q + 1) d0 :=
          hClaim2ToNextClaim1 hq_prev hprev
        have hq_succ : 2 ≤ q + 1 := by omega
        exact hClaim1ToClaim2 hq_succ hclaim1
      · have hq_eq_one : q = 1 := by omega
        subst q
        exact hbase

omit [DecidableEq F] [Fintype Fˣ] in
/--
Dimension-*bounded* form of the Claim1/Claim2 induction: from Claim2[2] and the
two Section 9 induction steps available only at dimensions `q ≤ N`, propagate
Claim2 up to every `q ≤ N`.

This is the form that matches the paper when the field-size assumptions are stated for a
fixed maximum dimension `N` (the ambient dimension of the represented tester),
so the `q`-quantified field bounds `1048576·q·d₀ ≤ |F|` only need to hold for
`q ≤ N`, which a single bound `1048576·N·d₀ ≤ |F|` supplies.
-/
theorem planeOracleClaim1Claim2_bounded_of_steps
    {d0 N : ℕ}
    (hbase : PlaneOracleClaim2At (K := K) (F := F) 2 d0)
    (hClaim1ToClaim2 :
      ∀ {q : ℕ}, 2 ≤ q → q ≤ N →
        PlaneOracleClaim1ToClaim2At (K := K) (F := F) q d0)
    (hClaim2ToNextClaim1 :
      ∀ {q : ℕ}, 2 ≤ q → q + 1 ≤ N →
        PlaneOracleClaim2ToNextClaim1At (K := K) (F := F) q d0) :
    ∀ {q : ℕ}, 2 ≤ q → q ≤ N →
        PlaneOracleClaim2At (K := K) (F := F) q d0 := by
  -- Paper base case (proof of Lemma 9.1): `Claim2[2]` supplied directly; only
  -- `Claim2[q]` is carried, `Claim1[q+1]` being an on-the-fly intermediate.
  intro q hq hqN
  induction q with
  | zero => omega
  | succ q ih =>
      by_cases hq_prev : 2 ≤ q
      · have hqN_prev : q ≤ N := by omega
        have hprev : PlaneOracleClaim2At (K := K) (F := F) q d0 :=
          ih hq_prev hqN_prev
        have hclaim1 :
            PlaneOracleClaim1At (K := K) (F := F) (q + 1) d0 :=
          hClaim2ToNextClaim1 hq_prev hqN hprev
        have hq_succ : 2 ≤ q + 1 := by omega
        exact hClaim1ToClaim2 hq_succ hqN hclaim1
      · have hq_eq_one : q = 1 := by omega
        subst q
        exact hbase

omit [DecidableEq F] [Fintype Fˣ] in
/--
Lemma 9.1 of the paper follows from Claim2[2] and the two Section 9 induction steps.
-/
theorem planeOracleLemma91_of_steps
    {d0 : ℕ}
    (hbase : PlaneOracleClaim2At (K := K) (F := F) 2 d0)
    (hClaim1ToClaim2 :
      ∀ {q : ℕ}, 2 ≤ q →
        PlaneOracleClaim1ToClaim2At (K := K) (F := F) q d0)
    (hClaim2ToNextClaim1 :
      ∀ {q : ℕ}, 2 ≤ q →
        PlaneOracleClaim2ToNextClaim1At (K := K) (F := F) q d0) :
    PlaneOracleLemma91 (K := K) (F := F) d0 := by
  intro q hq
  exact
    planeOracleClaim1Claim2_of_steps
      (K := K) (F := F) (d0 := d0)
      hbase hClaim1ToClaim2 hClaim2ToNextClaim1 hq

end

end
end PCP.MRLowDegree
