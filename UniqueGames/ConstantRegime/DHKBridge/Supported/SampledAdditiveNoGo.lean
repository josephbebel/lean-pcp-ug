import UniqueGames.ConstantRegime.DHKBridge.GoodCandidateDecodedOutput
import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.ProjectionBridge

/-!
# No-go for the sampled additive decoded-output producer

Moving the additive route from bare quotient edges to the genuine sampled projection-edge space
repairs the projection-value identity, but it does not identify the binary projection equality
test with the large-field supported QF verifier.  This file gives a concrete guard against that
remaining false route.

At `ρ = 1`, the long-code noise kernel is the diagonal kernel.  Hence a labeling constant across
all auxiliary vertices gives sampled projection mass exactly one.  If the encoded outer quadratic
system has no valid vector, a `GoodCandidateDecodedOutput` can have no good candidate, so its
explained mass is zero.  Its additive `hAccept` field would then force `1 ≤ εDHK`.

No `axiom`, no `sorry`.
-/

namespace UniqueGames.ConstantRegime
namespace SupportedSampledAdditiveNoGo

open scoped BigOperators
open AffineProjectionQuotientEdge
open GoodCandidateDecodedOutput
open SupportedSemantics

noncomputable section

local instance instFactNatPrimeTwo_sampledAdditiveNoGo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_sampledAdditiveNoGo : NeZero 2 :=
  ⟨by decide⟩

/-- At `ρ = 1`, the long-code noise kernel has unit mass on its diagonal. -/
theorem longCodeKernel_one_self {q R : ℕ} [NeZero q] (x : LongCodePoint q R) :
    longCodeKernel (q := q) (R := R) 1 x x = 1 := by
  simp [longCodeKernel, longCodeCoordKernel]

/-- At `ρ = 1`, the long-code noise kernel vanishes off its diagonal. -/
theorem longCodeKernel_one_eq_zero_of_ne {q R : ℕ} [NeZero q]
    {x y : LongCodePoint q R} (hxy : x ≠ y) :
    longCodeKernel (q := q) (R := R) 1 x y = 0 := by
  classical
  rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
  unfold longCodeKernel
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [longCodeCoordKernel, hi.symm]

/-- Every long-code table has acceptance one under the diagonal (`ρ = 1`) noise kernel. -/
theorem longCodeAcceptance_one {q R : ℕ} [NeZero q] (F : LongCodeFunc q R) :
    longCodeAcceptance (q := q) (R := R) 1 F = 1 := by
  classical
  unfold longCodeAcceptance
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        ∑ y : LongCodePoint q R,
          longCodeKernel (q := q) 1 x y * if F x = F y then 1 else 0) =
      Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
        apply avg_congr
        intro x
        rw [Finset.sum_eq_single x]
        · simp [longCodeKernel_one_self]
        · intro y _ hy
          rw [longCodeKernel_one_eq_zero_of_ne hy.symm]
          simp
        · intro hx
          exact absurd (Finset.mem_univ x) hx
    _ = 1 := avg_const 1

/--
A labeling constant across all auxiliary vertices has sampled projection mass one at `ρ = 1`.
The two endpoint folded tables are identical, and the projection-surface Fubini theorem reduces
their contribution to `longCodeAcceptance 1`.
-/
theorem auxiliaryProjectionSampledMass_const_one
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (c : AuxiliaryNativeMixedGrassmannLabel) :
    CompatibleEdgeMass.weightedMass
        (projectionSampledWeight (G := G) (r := r) ιA
          (show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num))
        (auxiliaryProjectionSampledSat (G := G) (r := r) ιA
          (show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num) (fun _ => c)) = 1 := by
  rw [auxiliaryProjectionWeightedMass_eq_baseSumCrossAcc
    (G := G) (r := r) ιA
    (show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num) (fun _ => c)]
  have hcross : ∀ base : AffineProjectionQuotientEdge G r,
      localQuotientCrossAcceptance (q := 2) ιA
        (Equiv.refl (SmallLabelSpace 2 r)) 1
        (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA (fun _ => c)
          (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
            (baseRepEdge (G := G) (r := r) base)))
        (auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA (fun _ => c)
          (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
            (baseRepEdge (G := G) (r := r) base))) = 1 := by
    intro base
    let t := auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA (fun _ => c)
      (auxiliaryProjectionSampledSrcPatch (G := G) (r := r)
        (baseRepEdge (G := G) (r := r) base))
    have htgt :
        auxiliaryPatchFoldedLongCodeTable (G := G) (r := r) ιA (fun _ => c)
          (auxiliaryProjectionSampledTgtPatch (G := G) (r := r)
            (baseRepEdge (G := G) (r := r) base)) = t := by
      rfl
    rw [htgt]
    have htransport :
        localQuotientTransportTable (q := 2) ιA
          (Equiv.refl (SmallLabelSpace 2 r)).symm t = t := by
      ext x
      unfold localQuotientTransportTable
      congr 1
      funext i
      simp [longCodePermutePoint, localQuotientTransportFin]
    rw [← htransport, localQuotientCrossAcceptance_self_eq_longCodeAcceptance]
    exact longCodeAcceptance_one t
  simp_rw [hcross, mul_one]
  unfold uniformEdgeWeight
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (AffineProjectionQuotientEdge G r) ≠ 0)
  exact mul_inv_cancel₀ hcard

/--
The active sampled additive producer is uninhabited in the decisive NO-case specialization: if the
outer quadratic system has no valid vector, constant projection labels at `ρ = 1` cannot satisfy
the decoded output's additive explanation inequality with error below one.
-/
theorem not_nonempty_goodCandidateDecodedOutput_const_of_no_validVector
    {D r R : ℕ} {G : AffineProjectionOuter 2 D}
    [DecidableEq G.U] [DecidableEq G.V]
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (c : AuxiliaryNativeMixedGrassmannLabel)
    (hNoValid : ∀ π : outerCoord G → ZMod 2, ¬ (systemOfOuter G).validVector π)
    {εDHK : ℝ} (hεDHK : εDHK < 1) {NU NV : ℕ} :
    ¬ Nonempty (GoodCandidateDecodedOutput G ιA
      (show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num)
      (fun _ => c) εDHK NU NV) := by
  rintro ⟨out⟩
  have hGood : out.Good = ∅ := by
    ext i
    constructor
    · intro _hi
      exact (hNoValid (out.Dec.candProof i) (out.Dec.valid i)).elim
    · intro hi
      simp at hi
  have hAccept := out.hAccept
  rw [auxiliaryProjectionSampledMass_const_one ιA c] at hAccept
  simp [explainedByGood, hGood, CompatibleEdgeMass.weightedMass,
    CompatibleEdgeMass.weightedValue] at hAccept
  linarith

end

end SupportedSampledAdditiveNoGo
end UniqueGames.ConstantRegime
