import Slice.LowDegreeTest.Lemma62.Claim67MixedBasisUniqueness

/-!
# TR26-152 Claim 6.7 with fixed endpoint values

The core step of Claim 6.7 of TR26-152 (Amireddy, Behera, Srinivasan, Sudan, Willumsgaard,
*Low-Degree Testing Over Boolean Slices*) for one assignment of the edge endpoints. The
coordinates in `pset` are set to `1` and those in `qset` to `0`; `M` coordinates remain. If two
degree-`d` functions agree on the remaining slice, then their representations in the ballot basis
(`mixedBallotPolynomial`), restricted by these endpoint values, agree on the whole residual Boolean
cube. The proof uses Lemma 6.8 (the restricted monomials stay in the ballot basis of the residual
slice) and uniqueness of representation in that basis.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The ordered residual coordinate used by the canonical restriction is the
source coordinate of the fixed-endpoint slice map. -/
lemma claim67_fixedEndpointSourceCoordinate_sliceMap
    {n₁ n₀ M r k : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + k = r)
    (z : BooleanCube n₁ × Slice M k) :
    claim67_fixedEndpointSourceCoordinate pset qset hdisjoint hcard
        (z.1, sliceCoordinate z.2) =
      sourceCoordinate
        (z.1, fixedEndpointSliceMap
          pset qset hdisjoint hcard hpr z.2) := by
  funext v
  cases v with
  | inl a =>
      rfl
  | inr i =>
      by_cases hip : i ∈ pset
      · simp [claim67_fixedEndpointSourceCoordinate,
          claim65_sourceCoordinate_fixedEndpointSliceMap_included
            pset qset hdisjoint hcard hpr z.1 z.2 hip, hip]
      · by_cases hiq : i ∈ qset
        · simp [claim67_fixedEndpointSourceCoordinate,
            claim65_sourceCoordinate_fixedEndpointSliceMap_excluded
              pset qset hdisjoint hcard hpr z.1 z.2 hiq, hip, hiq]
        · have hir : i ∈ fixedEndpointResidual pset qset := by
            simp [fixedEndpointResidual, hip, hiq]
          let m := ((fixedEndpointResidual pset qset).orderIsoOfFin
            hcard).symm ⟨i, hir⟩
          have hiembed :
              fixedEndpointEmbed pset qset hdisjoint hcard m = i := by
            change (((fixedEndpointResidual pset qset).orderIsoOfFin hcard)
              (((fixedEndpointResidual pset qset).orderIsoOfFin hcard).symm
                ⟨i, hir⟩)).1 = i
            exact congrArg Subtype.val
              (((fixedEndpointResidual pset qset).orderIsoOfFin hcard)
                |>.apply_symm_apply ⟨i, hir⟩)
          have hrhs :=
            claim65_sourceCoordinate_fixedEndpointSliceMap_residual
              pset qset hdisjoint hcard hpr z.1 z.2 m
          rw [hiembed] at hrhs
          rw [hrhs]
          simp [claim67_fixedEndpointSourceCoordinate, sliceCoordinate,
            hip, hiq, hir, m]

/-- Restricting a Boolean assignment to the ordered residual coordinates and
then reinserting its prescribed endpoint values recovers the assignment. -/
lemma claim67_fixedEndpointSourceCoordinate_restrict
    {n₁ n₀ M : ℕ}
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (z : BooleanCube n₁ × BooleanCube (2 * n₀))
    (hp : ∀ i ∈ pset, z.2 i = true)
    (hq : ∀ i ∈ qset, z.2 i = false) :
    claim67_fixedEndpointSourceCoordinate pset qset hdisjoint hcard
        (z.1, fun m =>
          z.2 (fixedEndpointEmbed pset qset hdisjoint hcard m)) =
      fun v => Sum.elim z.1 z.2 v := by
  funext v
  cases v with
  | inl a =>
      rfl
  | inr i =>
      by_cases hip : i ∈ pset
      · simp [claim67_fixedEndpointSourceCoordinate, hip, hp i hip]
      · by_cases hiq : i ∈ qset
        · simp [claim67_fixedEndpointSourceCoordinate, hip, hiq, hq i hiq]
        · have hir : i ∈ fixedEndpointResidual pset qset := by
            simp [fixedEndpointResidual, hip, hiq]
          let m := ((fixedEndpointResidual pset qset).orderIsoOfFin
            hcard).symm ⟨i, hir⟩
          have hiembed :
              fixedEndpointEmbed pset qset hdisjoint hcard m = i := by
            change (((fixedEndpointResidual pset qset).orderIsoOfFin hcard)
              (((fixedEndpointResidual pset qset).orderIsoOfFin hcard).symm
                ⟨i, hir⟩)).1 = i
            exact congrArg Subtype.val
              (((fixedEndpointResidual pset qset).orderIsoOfFin hcard)
                |>.apply_symm_apply ⟨i, hir⟩)
          simp [claim67_fixedEndpointSourceCoordinate, hip, hiq, hir, m,
            hiembed]

/-- Claim 6.7 of TR26-152 for one assignment of endpoint values. Let `pset` (set to `1`) and
`qset` (set to `0`) be disjoint, with all their coordinates among the first `2n₀ - 2d`, leaving
`M` residual coordinates and residual weight `k` with `d ≤ k ≤ M - d`. If two degree-`d`
polynomials `p, q` agree on every point of `{0,1}^{n₁} × {0,1}^M_k` (placed in the ambient slice by
`fixedEndpointSliceMap`), then the restrictions `claim67_fixedEndpointSourceSubstitutePolynomial`
of their ballot-basis representations agree at every point of `{0,1}^{n₁} × {0,1}^M`. -/
theorem claim67_fixedEndpointCanonical_eval_eq_on_booleanCube_of_eq_on_slice
    {n₁ n₀ M k d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : n₀ ≤ 2 * n₀)
    (pset qset : Finset (Fin (2 * n₀)))
    (hdisjoint : Disjoint pset qset)
    (hcard : (fixedEndpointResidual pset qset).card = M)
    (hpr : pset.card + k = n₀)
    (hkm : k ≤ M)
    (h2d : 2 * d ≤ 2 * n₀)
    (hdeleted : ∀ i ∈ (fixedEndpointResidual pset qset)ᶜ,
      i.val < 2 * n₀ - 2 * d)
    (hdK : d ≤ k) (hdMK : d ≤ M - k)
    (p q : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (heq : ∀ z : BooleanCube n₁ × Slice M k,
      GroupPolynomial.eval p sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2) =
        GroupPolynomial.eval q sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2)) :
    ∀ z : BooleanCube n₁ × BooleanCube M,
      GroupPolynomial.eval
          (claim67_fixedEndpointSourceSubstitutePolynomial
            pset qset hdisjoint hcard
            (mixedBallotPolynomial hN
              (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))))
          (fun z => Sum.elim z.1 z.2) z =
        GroupPolynomial.eval
          (claim67_fixedEndpointSourceSubstitutePolynomial
            pset qset hdisjoint hcard
            (mixedBallotPolynomial hN
              (fun x y => GroupPolynomial.eval q sourceCoordinate (x, y))))
          (fun z => Sum.elim z.1 z.2) z := by
  let pCanon := mixedBallotPolynomial hN
    (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))
  let qCanon := mixedBallotPolynomial hN
    (fun x y => GroupPolynomial.eval q sourceCoordinate (x, y))
  let pRestr := claim67_fixedEndpointSourceSubstitutePolynomial
    pset qset hdisjoint hcard pCanon
  let qRestr := claim67_fixedEndpointSourceSubstitutePolynomial
    pset qset hdisjoint hcard qCanon
  have hpSupport : ∀ t ∈ pRestr.terms,
      ∃ (A : Finset (Fin n₁)) (U : ars02Supports M k),
        t.2 = A.image (fun i =>
            (Sum.inl i : MixedSliceVariable n₁ M)) ∪
          U.1.image (fun i =>
            (Sum.inr i : MixedSliceVariable n₁ M)) := by
    intro t ht
    exact claim67_fixedEndpointSourceSubstitutePolynomial_basis_supported
      hN pset qset hdisjoint hcard h2d hdeleted hdK hdMK p hp t
      (by simpa [pRestr, pCanon] using ht)
  have hqSupport : ∀ t ∈ qRestr.terms,
      ∃ (A : Finset (Fin n₁)) (U : ars02Supports M k),
        t.2 = A.image (fun i =>
            (Sum.inl i : MixedSliceVariable n₁ M)) ∪
          U.1.image (fun i =>
            (Sum.inr i : MixedSliceVariable n₁ M)) := by
    intro t ht
    exact claim67_fixedEndpointSourceSubstitutePolynomial_basis_supported
      hN pset qset hdisjoint hcard h2d hdeleted hdK hdMK q hq t
      (by simpa [qRestr, qCanon] using ht)
  have hslice : ∀ z : BooleanCube n₁ × Slice M k,
      GroupPolynomial.eval pRestr mixedSliceCoordinate z =
        GroupPolynomial.eval qRestr mixedSliceCoordinate z := by
    intro z
    have hcoord := claim67_fixedEndpointSourceCoordinate_sliceMap
      pset qset hdisjoint hcard hpr z
    have hpRestrTransport :
        GroupPolynomial.eval pRestr mixedSliceCoordinate z =
          GroupPolynomial.eval pRestr
            (fun z : BooleanCube n₁ × BooleanCube M =>
              Sum.elim z.1 z.2)
            (z.1, sliceCoordinate z.2) :=
      eval_groupPolynomial_congr pRestr mixedSliceCoordinate
        (fun z : BooleanCube n₁ × BooleanCube M => Sum.elim z.1 z.2)
        z (z.1, sliceCoordinate z.2) (by
          intro v
          cases v <;> rfl)
    have hqRestrTransport :
        GroupPolynomial.eval qRestr mixedSliceCoordinate z =
          GroupPolynomial.eval qRestr
            (fun z : BooleanCube n₁ × BooleanCube M =>
              Sum.elim z.1 z.2)
            (z.1, sliceCoordinate z.2) :=
      eval_groupPolynomial_congr qRestr mixedSliceCoordinate
        (fun z : BooleanCube n₁ × BooleanCube M => Sum.elim z.1 z.2)
        z (z.1, sliceCoordinate z.2) (by
          intro v
          cases v <;> rfl)
    have hptransport :
        GroupPolynomial.eval pCanon
            (claim67_fixedEndpointSourceCoordinate
              pset qset hdisjoint hcard)
            (z.1, sliceCoordinate z.2) =
          GroupPolynomial.eval pCanon sourceCoordinate
            (z.1, fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr z.2) :=
      eval_groupPolynomial_congr pCanon
        (claim67_fixedEndpointSourceCoordinate
          pset qset hdisjoint hcard)
        sourceCoordinate
        (z.1, sliceCoordinate z.2)
        (z.1, fixedEndpointSliceMap
          pset qset hdisjoint hcard hpr z.2)
        (fun v => congrFun hcoord v)
    have hqtransport :
        GroupPolynomial.eval qCanon
            (claim67_fixedEndpointSourceCoordinate
              pset qset hdisjoint hcard)
            (z.1, sliceCoordinate z.2) =
          GroupPolynomial.eval qCanon sourceCoordinate
            (z.1, fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr z.2) :=
      eval_groupPolynomial_congr qCanon
        (claim67_fixedEndpointSourceCoordinate
          pset qset hdisjoint hcard)
        sourceCoordinate
        (z.1, sliceCoordinate z.2)
        (z.1, fixedEndpointSliceMap
          pset qset hdisjoint hcard hpr z.2)
        (fun v => congrFun hcoord v)
    calc
      GroupPolynomial.eval pRestr mixedSliceCoordinate z =
          GroupPolynomial.eval pRestr
            (fun z : BooleanCube n₁ × BooleanCube M =>
              Sum.elim z.1 z.2)
            (z.1, sliceCoordinate z.2) := hpRestrTransport
      _ = GroupPolynomial.eval pCanon
            (claim67_fixedEndpointSourceCoordinate
              pset qset hdisjoint hcard)
            (z.1, sliceCoordinate z.2) :=
        eval_claim67_fixedEndpointSourceSubstitutePolynomial
          pset qset hdisjoint hcard pCanon
          (z.1, sliceCoordinate z.2)
      _ = GroupPolynomial.eval pCanon sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2) := hptransport
      _ = GroupPolynomial.eval p sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2) := by
        simpa only [pCanon] using
          (eval_mixedBallotPolynomial hN
            (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y))
            z.1 (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr z.2))
      _ = GroupPolynomial.eval q sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2) := heq z
      _ = GroupPolynomial.eval qCanon sourceCoordinate
          (z.1, fixedEndpointSliceMap
            pset qset hdisjoint hcard hpr z.2) := by
        symm
        simpa only [qCanon] using
          (eval_mixedBallotPolynomial hN
            (fun x y => GroupPolynomial.eval q sourceCoordinate (x, y))
            z.1 (fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr z.2))
      _ = GroupPolynomial.eval qCanon
          (claim67_fixedEndpointSourceCoordinate
            pset qset hdisjoint hcard)
          (z.1, sliceCoordinate z.2) := hqtransport.symm
      _ = GroupPolynomial.eval qRestr
          (fun z : BooleanCube n₁ × BooleanCube M =>
            Sum.elim z.1 z.2)
          (z.1, sliceCoordinate z.2) :=
        (eval_claim67_fixedEndpointSourceSubstitutePolynomial
          pset qset hdisjoint hcard qCanon
          (z.1, sliceCoordinate z.2)).symm
      _ = GroupPolynomial.eval qRestr mixedSliceCoordinate z :=
        hqRestrTransport.symm
  simpa [pRestr, qRestr, pCanon, qCanon] using
    claim67_mixedBasisSupported_eval_eq_on_booleanCube_of_eq_on_slice
      hkm pRestr qRestr hpSupport hqSupport hslice

end

end Slice.LowDegreeTest
