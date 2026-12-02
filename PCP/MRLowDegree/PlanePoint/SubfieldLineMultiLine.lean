import PCP.MRLowDegree.PlanePoint.MultiLineVariance

/-!
# Variance bound for the subfield-line subspaces

This file instantiates the multi-line subspace variance bound
`pointSetAgreementRate_subspaceVariance_le_inv_card_of_multiLine` at the multi-line subspaces of
Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*):

* subspaces are indexed by base points `z : Fin m → F` (`Ω := Fin m → F`);
* the points of the subspace at `z` are `z + subfieldLineMap m y t = z + t·y` for directions
  `y : Fin m → K` and scalars `t : F`, the union of the subfield lines through `z`
  (`L := Fin m → K`);
* the candidate and prover values are `eval (z + subfieldLineMap m y t) Q₀` and
  `B₀ (z + subfieldLineMap m y t)`.

The identifying equivalence is the coordinate swap `Equiv.prodComm`, under which `hq` and `hb`
hold by `rfl`. The conclusion is
`avg_z (pointSetAgreementRate … - g)² ≤ 1/|K|`, with no further hypotheses.
-/

namespace PCP.MRLowDegree
section

open DHK

open scoped BigOperators
open Codes.ReedMuller

noncomputable section

/--
**Variance bound for the subfield-line subspaces.**

For the subspace at base point `z : Fin m → F` with points `z + subfieldLineMap m y t = z + t·y`
(`y : Fin m → K`, `t : F`), the variance over `z` of the agreement rate of the candidate
`eval (·) Q₀` against the prover `B₀` on that subspace, centered at
`g = lowDegreeAgreementProb B₀ Q₀`, is at most `1 / |K|`.
-/
theorem pointSetAgreementRate_subspaceVariance_le_inv_card_subfieldLineSelf
    {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
    [Algebra K F] {m : ℕ} {g : ℝ}
    (B₀ : (Fin m → F) → F) (Q₀ : MvPolynomial (Fin m) F)
    (hg : g = lowDegreeAgreementProb (K := F) (n := m) B₀ Q₀) :
    Probability.avg (fun z : (Fin m → F) =>
        (pointSetAgreementRate
            (fun ℓt : (Fin m → K) × F =>
              MvPolynomial.eval
                (z + subfieldLineMap (K := K) (F := F) m ℓt.1 ℓt.2) Q₀)
            (fun ℓt : (Fin m → K) × F =>
              B₀ (z + subfieldLineMap (K := K) (F := F) m ℓt.1 ℓt.2)) - g) ^
        (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  exact pointSetAgreementRate_subspaceVariance_le_inv_card_of_multiLine
    (Ω := Fin m → F) (L := Fin m → K) (m := m)
    (q := fun z ℓt =>
      MvPolynomial.eval (z + subfieldLineMap (K := K) (F := F) m ℓt.1 ℓt.2) Q₀)
    (b := fun z ℓt => B₀ (z + subfieldLineMap (K := K) (F := F) m ℓt.1 ℓt.2))
    (g := g) B₀ Q₀ (Equiv.prodComm (Fin m → F) (Fin m → K)) hg
    (fun _ _ => rfl) (fun _ _ => rfl)

end

end
end PCP.MRLowDegree
