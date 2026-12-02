import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear
import Grassmann.Pseudorandom.FinePartition.A11.Support

/-!
# The strong A₁₁ ambient shear does not preserve the eq. (26) blocks `M₁`, `M₃`

This file concerns the basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §5.5, and specifically Step 3, which treats the
family `A₁₁ = {q_j + σ(v,u) | j ∈ Ω₂}` of the basis of `rowspan(M₄)` (eq. (19) after Step 1).
It shows that the eq. (26) blocks are not preserved by
`FinePartition.A11.AmbientShear.fineA11AmbientShearStrong`, a stronger shear than the one used in
the construction. The map used by `fullBasis26CoordinateEquiv` is
`FinePartition.A11.AmbientShear.fineA11AmbientShear`, the Step-3 ambient map, which is the
identity.

The strong shear is `id + N` with

```text
N = fineA11AmbientCorrectionStrong ∘ fineA11PureLeftRangeProj ∘ pureLeftProj,
fineA11AmbientCorrectionStrong r = pureLeftAxisMap r - fineA11AmbientNoise r,
```

so `N` reads only the pure-left (`u`) coordinates and adds a full `A₁₁` lift. In characteristic
two the two `pureLeftAxisMap` terms cancel, and the shear sends the pure-`u` axis lift (the vector
supported on the `u` coordinates) of an `A₁₁` image-basis vector to the whole `A₁₁` coefficient
lift (`fineA11AmbientShearStrong_pureLeftAxis_imageBasis`).

The input lies in both blocks: by eq. (26) `M₁x = g, r(1), v, p, u, y` and
`M₃x = g, r(3), a, p+q, u, w`, so the `u` block lies in both `M1Block` and `M3Block` (the sets of
form-(18) variables read by `M₁` and by `M₃`). The output does not lie in `M₁`: `A₁₁` has `q_j`
as a pivot (`fineA11PairFamily_coreQ_eq_basis`), so the core-`q` readout of the `A₁₁` lift is
nonzero (`fineA11CanonicalImageCoefficient_coreQ_ne_zero`), while `M1Block` excludes every `q`
variable (`Basis26.NormalForm.M1Block`, `NormalForm.FirstThree.coreTailFullVariableIsFirstRow`).

The paper does not perform this shear. Its §5.5 Step 3 only makes "a change of basis on
`u_{\barΓ}` variables", an automorphism of `Span(u)`, and then re-partitions the rows of `M₄`:
the `u`-pivoted part of `Span(A₁₁)` is moved into `A₁₂` (whose eq. (20) shape
`{u_i + σ(q_{Ω₂}, v, w)}` keeps the `σ` tails), with `Γ` redefined as `Γ ∪ \barΓ₀`. Every
ambient change of basis in §5.5 maps each variable family into itself (`p ↦ p` matched with
`q ↦ q` in Step 2, `u ↦ u` in Step 3), so the eq. (26) blocks stay coordinate subspaces. The
strong shear instead normalises the `A₁₁` image rows all the way to pure `u` axes
(`fineA11AmbientShearStrong_apply_image`), which is stronger than Step 3 and destroys the block
structure.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/-- Every vector of an `F₂`-module is its own inverse. -/
private theorem Basis26.A11Obstruction.add_self_f2
    {V : Type v} [AddCommGroup V] [Module F2 V] (x : V) : x + x = 0 := by
  have h2 : (2 : F2) = 0 := by decide
  have h : (2 : F2) • x = (0 : F2) • x := congrArg (fun a : F2 => a • x) h2
  simpa [two_smul] using h

/-- `x + (x - y) = y` in an `F₂`-module. -/
private theorem Basis26.A11Obstruction.add_sub_self_f2
    {V : Type v} [AddCommGroup V] [Module F2 V] (x y : V) : x + (x - y) = y := by
  have hxx : x + x = (0 : V) := Basis26.A11Obstruction.add_self_f2 x
  have hyy : y + y = (0 : V) := Basis26.A11Obstruction.add_self_f2 y
  have hstep : x + (x - y) = (x + x) - y := by abel
  rw [hstep, hxx, zero_sub]
  exact neg_eq_of_add_eq_zero_left hyy

/--
The strong `A₁₁` ambient shear maps the pure-`u` axis lift of an `A₁₁` image-basis vector onto
the whole `A₁₁` coefficient lift.

The input is supported on the pure-left (`u`) block, which eq. (26) places inside both `M1Block`
and `M3Block`; the output, by the shape `A₁₁ = {q_j + σ(v,u)}`, has a `q_{Ω₂}` pivot (excluded
from `M1Block`) and a `σ(v)` tail (excluded from `M3Block`).
-/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShearStrong_pureLeftAxis_imageBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    FinePartition.A11.AmbientShear.fineA11AmbientShearStrong A H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          ((FinePartition.A11.CoordinateBasis.imageBasis
              (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H) j :
            FinePartition.A11.AmbientShear.FineA11PureLeftRange A H) :
              FinePartition.FourthRowRank.PureLeftCoeff A)) =
      FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j := by
  change FinePartition.A11.AmbientShear.pureLeftAxisMap A U _ +
      FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U _) = _
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong,
    LinearMap.comp_apply, LinearMap.comp_apply,
    FinePartition.A11.AmbientShear.pureLeftProj_axisMap,
    FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj_apply,
    FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong_apply_imageBasis]
  exact Basis26.A11Obstruction.add_sub_self_f2 _ _

/--
Core-`q` rigidity of the `A₁₁` submodule: a pair in the `A₁₁` subspace with vanishing core-`q`
readout is zero. The generating `omega2` family has the matched `q`-basis vectors as its core-`q`
readouts (`fineA11PairFamily_coreQ_eq_basis`), and those are linearly independent.

This is the formal form of "`A₁₁ = {q_j + σ(v,u) | j ∈ Ω₂}` has `q_j` as a pivot", so no nonzero
`A₁₁` vector lies inside `Span(v, u)`.
-/
theorem FinePartition.A11.Support.fineA11Submodule_eq_zero_of_coreQ_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x :
      FinePartition.FourthRowRank.PureLeftCoeff A ×
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))
    (hmem : x ∈ FinePartition.A11.ConcreteLift.fineA11Submodule A H)
    (hzero : FinePartition.A11.Support.fineA11PairCoreQ A U x = 0) :
    x = 0 := by
  have hLI :
      LinearIndependent F2
        (fun j : H.omega2 => H.qBasis (H.partition.symm (Sum.inr j))) := by
    apply H.qBasis.linearIndependent.comp
    intro a b hab
    have := H.partition.symm.injective hab
    exact (Sum.inr_injective this)
  rw [FinePartition.A11.ConcreteLift.fineA11Submodule,
    Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hcoreQ :
      (c.sum fun j a =>
        a • H.qBasis (H.partition.symm (Sum.inr j))) = 0 := by
    have hmap :
        FinePartition.A11.Support.fineA11PairCoreQ A U
            (c.sum fun j a => a • FinePartition.A11.ConcreteLift.fineA11PairFamily A H j) =
          c.sum fun j a =>
            a • FinePartition.A11.Support.fineA11PairCoreQ A U
              (FinePartition.A11.ConcreteLift.fineA11PairFamily A H j) := by
      simp only [Finsupp.sum, map_sum, map_smul]
    rw [hc] at hmap
    rw [hzero] at hmap
    have hfam : ∀ j : H.omega2,
        FinePartition.A11.Support.fineA11PairCoreQ A U
            (FinePartition.A11.ConcreteLift.fineA11PairFamily A H j) =
          H.qBasis (H.partition.symm (Sum.inr j)) :=
      FinePartition.A11.Support.fineA11PairFamily_coreQ_eq_basis A H
    calc
      (c.sum fun j a => a • H.qBasis (H.partition.symm (Sum.inr j)))
          = c.sum fun j a =>
              a • FinePartition.A11.Support.fineA11PairCoreQ A U
                (FinePartition.A11.ConcreteLift.fineA11PairFamily A H j) :=
            Finsupp.sum_congr fun j _ => by rw [hfam j]
      _ = 0 := hmap.symm
  have hczero : c = 0 := by
    have := linearIndependent_iff.mp hLI c
    apply this
    rw [Finsupp.linearCombination_apply]
    exact hcoreQ
  rw [← hc, hczero]
  simp

/--
The `A₁₁` lift has a nonzero `q_{Ω₂}` component.  Hence the image
of the pure-`u` axis vector under the strong `A₁₁` ambient shear leaves the eq. (26) `M₁`
block, whose form-(18) predicate `coreTailFullVariableIsFirstRow` is `False` on every
mixed-`q` variable.
-/
theorem FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient_coreQ_ne_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : FinePartition.A11.CoordinateBasis.ImageIndex
      (FinePartition.A11.AmbientShear.FineA11PairSubmodule A H)) :
    NormalForm.BlockCount.coreQProj A U
        (FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient A H j) ≠ 0 := by
  intro hzero
  let C := FinePartition.A11.AmbientShear.FineA11PairSubmodule A H
  have hpairzero :
      FinePartition.A11.Support.fineA11PairCoreQ A U
        ((FinePartition.A11.CoordinateBasis.imageLift C j : C) :
          FinePartition.FourthRowRank.PureLeftCoeff A ×
            (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) = 0 := by
    simpa [FinePartition.A11.Support.fineA11PairCoreQ,
      FinePartition.A11.AmbientShear.fineA11CanonicalImageCoefficient] using hzero
  have hxzero :
      ((FinePartition.A11.CoordinateBasis.imageLift C j : C) :
        FinePartition.FourthRowRank.PureLeftCoeff A ×
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)) =
        0 :=
    FinePartition.A11.Support.fineA11Submodule_eq_zero_of_coreQ_eq_zero A H _
      (FinePartition.A11.CoordinateBasis.imageLift C j).2 hpairzero
  have hliftzero : FinePartition.A11.CoordinateBasis.imageLift C j = 0 :=
    Subtype.ext hxzero
  have hproj :
      FinePartition.GraphSplits.a11Projection C
          (FinePartition.A11.CoordinateBasis.imageLift C j) =
        FinePartition.A11.CoordinateBasis.imageBasis C j :=
    FinePartition.A11.AmbientShear.projection_apply_canonicalImageLift C j
  rw [hliftzero, map_zero] at hproj
  exact (FinePartition.A11.CoordinateBasis.imageBasis C).ne_zero j
    (Submodule.coe_eq_zero.mp hproj.symm)

/-- The pure-`u` axis lift is supported inside the pure-left variable block. -/
theorem FinePartition.A11.AmbientShear.pureLeftAxisMap_support_subset
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (x : FinePartition.FourthRowRank.PureLeftCoeff A) :
    ↑((FinePartition.A11.AmbientShear.pureLeftAxisMap A U x).support) ⊆
      Set.range (FinePartition.FourthRowRank.pureLeftVariableIncl A U) := by
  classical
  intro k hk
  simp only [Finset.mem_coe, FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply] at hk
  obtain ⟨pl, _, hpl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
  exact ⟨pl, hpl⟩

/-- Every pure-left (`u`) form-(18) variable is an `M₁` variable of eq. (26)
(`M₁x = g, r(1), v, p, u, y`). -/
theorem FinePartition.A11.AmbientShear.pureLeftVariable_isFirstRow
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    NormalForm.FirstThree.coreTailFullVariableIsFirstRow
      (FinePartition.FourthRowRank.pureLeftVariableIncl A U pl) :=
  trivial

end Grassmann.Pseudorandom
