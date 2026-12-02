import Grassmann.Pseudorandom.Theorem215.Boundary.GeneratedSpanPairTermBound

/-!
# Row-space dependence of the Theorem 2.15 correlation

For Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006): if two families of four full-row-rank maps have pointwise equal row
spaces, they have the same generated span and the same other-three spans. Hence the condition
that every row space lies in the span of the other three, and, for basis-invariant `F`, the local
four-correlation, its common-ambient versions, pair-square masses and fourth moments depend only
on the four row spaces, not on the matrices representing them. The file also identifies the
generated-coordinate quantities with the common-ambient ones for the factor maps
`fourRowSpaceFactorMap A s`, and reduces the local correlation to an average over the
generated-span coordinates
(`MainTheorem.Boundary.levelCorrelation_eq_generatedSpanCorrelation`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

section
open Grassmann.FullRowRankMap

/--
Pointwise equality of the four row spaces preserves their generated span, so the dimension
parameter of Theorem 2.15 depends only on the four row spaces, not on the full-row-rank matrices
representing them.
-/
theorem _root_.Grassmann.FullRowRankMap.fourRowSpaceSpan_eq_of_pointwise_rowSpace_eq {i l : ℕ}
    (A C : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hrow : ∀ s : Fin 4, (A s).rowSpace = (C s).rowSpace) :
    fourRowSpaceSpan A = fourRowSpaceSpan C := by
  unfold fourRowSpaceSpan
  rw [hrow 0, hrow 1, hrow 2, hrow 3]

/-- Pointwise equality of the four rowspaces preserves the generated dimension. -/
theorem _root_.Grassmann.FullRowRankMap.fourRowSpaceDim_eq_of_pointwise_rowSpace_eq {i l : ℕ}
    (A C : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hrow : ∀ s : Fin 4, (A s).rowSpace = (C s).rowSpace) :
    fourRowSpaceDim A = fourRowSpaceDim C := by
  unfold fourRowSpaceDim
  rw [fourRowSpaceSpan_eq_of_pointwise_rowSpace_eq A C hrow]

/-- Pointwise equality of the four rowspaces preserves each other-three span. -/
theorem _root_.Grassmann.FullRowRankMap.otherThreeRowSpaceSpan_eq_of_pointwise_rowSpace_eq {i l : ℕ}
    (A C : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hrow : ∀ s : Fin 4, (A s).rowSpace = (C s).rowSpace) (s : Fin 4) :
    otherThreeRowSpaceSpan A s = otherThreeRowSpaceSpan C s := by
  fin_cases s
  · simp [otherThreeRowSpaceSpan, hrow 1, hrow 2, hrow 3]
  · simp [otherThreeRowSpaceSpan, hrow 0, hrow 2, hrow 3]
  · simp [otherThreeRowSpaceSpan, hrow 0, hrow 1, hrow 3]
  · simp [otherThreeRowSpaceSpan, firstThreeRowSpaceSpan, hrow 0, hrow 1, hrow 2]

/--
The condition that each row space lies in the span of the other three is unchanged when each
full-row-rank map is replaced by one with the same row space.
-/
theorem _root_.Grassmann.FullRowRankMap.forall_rowSpace_le_otherThreeRowSpaceSpan_iff_of_pointwise_rowSpace_eq
    {i l : ℕ} (A C : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hrow : ∀ s : Fin 4, (A s).rowSpace = (C s).rowSpace) :
    (∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s) ↔
      ∀ s : Fin 4, (C s).rowSpace ≤ otherThreeRowSpaceSpan C s := by
  constructor
  · intro h s
    rw [← hrow s, ← otherThreeRowSpaceSpan_eq_of_pointwise_rowSpace_eq A C hrow s]
    exact h s
  · intro h s
    rw [hrow s, otherThreeRowSpaceSpan_eq_of_pointwise_rowSpace_eq A C hrow s]
    exact h s

end

/--
For basis-invariant `F`, the local four-correlation depends only on the four row spaces of the
full-row-rank maps along which the zoom-level table is evaluated.
-/
theorem MainTheorem.Boundary.levelCorrelation_eq_of_pointwise_rowSpace_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hrow : ∀ s : Fin 4, (A s).rowSpace = (C s).rowSpace) :
    MainTheorem.Boundary.levelCorrelation F idx A =
      MainTheorem.Boundary.levelCorrelation F idx C := by
  unfold MainTheorem.Boundary.levelCorrelation
  apply Probability.avg_eq_of_const
  intro x
  apply Finset.prod_congr rfl
  intro s _hs
  exact theorem213ZoomLevelTable_tupleLinearMapAction_of_rowSpace_eq hBasis idx
    (A s) (C s) (hrow s) x

/--
Change of representatives for Theorem 2.15 of TR18-006: for basis-invariant `F`, the bound
`|levelCorrelation| ≤ 2^(7 i³) η ε / 2^(d l)` for maps `C` transfers to maps `A` with the same
four row spaces.
-/
theorem MainTheorem.Boundary.levelCorrelation_bound_of_pointwise_rowSpace_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) {eta eps : ℝ}
    (A C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hrow : ∀ s : Fin 4, (A s).rowSpace = (C s).rowSpace)
    (hC :
      |MainTheorem.Boundary.levelCorrelation F idx C| ≤
        ((2 : ℝ) ^ (7 * idx.1 ^ 3) * eta * eps) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim C * l)) :
    |MainTheorem.Boundary.levelCorrelation F idx A| ≤
      ((2 : ℝ) ^ (7 * idx.1 ^ 3) * eta * eps) /
        (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
  rw [MainTheorem.Boundary.levelCorrelation_eq_of_pointwise_rowSpace_eq hBasis idx A C hrow]
  rw [FullRowRankMap.fourRowSpaceDim_eq_of_pointwise_rowSpace_eq A C hrow]
  exact hC

/--
For basis-invariant `F`, a common-ambient Theorem 2.15 factor depends only on the row space of
the full-row-rank map along which it is evaluated.
-/
theorem MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C D : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (s : Fin 4) (hrow : (C s).rowSpace = (D s).rowSpace)
    (y : HVertex (Fin d) V) :
    CommonAmbient.Factor.commonAmbientFactor F idx C s y =
      CommonAmbient.Factor.commonAmbientFactor F idx D s y := by
  exact FullRowRankMap.basisInvariant_tupleLinearMapAction_of_rowSpace_eq
    (theorem213ZoomLevelTable_basisInvariant hBasis idx) (C s) (D s) hrow y

/--
The common-ambient Theorem 2.15 four-correlation depends only on the four
rowspaces of the common-ambient maps.
-/
theorem MainTheorem.Boundary.commonAmbientCorrelation_eq_of_pointwise_rowSpace_eq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C D : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (hrow : ∀ s : Fin 4, (C s).rowSpace = (D s).rowSpace) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx C =
      MainTheorem.Boundary.commonAmbientCorrelation F idx D := by
  unfold MainTheorem.Boundary.commonAmbientCorrelation
  apply Probability.avg_eq_of_const
  intro y
  apply Finset.prod_congr rfl
  intro s _hs
  exact MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq hBasis idx C D
    s (hrow s) y

/--
Common-ambient pair square masses depend only on the two corresponding
rowspaces.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_eq_of_pair_rowSpace_eq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C D : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    {s t : Fin 4}
    (hs : (C s).rowSpace = (D s).rowSpace)
    (ht : (C t).rowSpace = (D t).rowSpace) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx D s t := by
  unfold MainTheorem.Boundary.commonAmbientPairSqMass
  apply Probability.avg_eq_of_const
  intro y
  have hs' :
      CommonAmbient.Factor.commonAmbientFactor F idx C s y =
        CommonAmbient.Factor.commonAmbientFactor F idx D s y :=
    MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq hBasis idx C D
      s hs y
  have ht' :
      CommonAmbient.Factor.commonAmbientFactor F idx C t y =
        CommonAmbient.Factor.commonAmbientFactor F idx D t y :=
    MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq hBasis idx C D
      t ht y
  rw [hs', ht']

/--
Common-ambient fourth moments depend only on the rowspace of the corresponding
full-row-rank map.
-/
theorem MainTheorem.Boundary.commonAmbientFourthMoment_eq_of_rowSpace_eq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C D : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    (s : Fin 4) (hrow : (C s).rowSpace = (D s).rowSpace) :
    MainTheorem.Boundary.commonAmbientFourthMoment F idx C s =
      MainTheorem.Boundary.commonAmbientFourthMoment F idx D s := by
  unfold MainTheorem.Boundary.commonAmbientFourthMoment
  apply Probability.avg_eq_of_const
  intro y
  rw [MainTheorem.Boundary.commonAmbientFactor_eq_of_rowSpace_eq hBasis idx C D
    s hrow y]

/--
Common-ambient fourth-moment products depend only on the two corresponding
rowspaces.
-/
theorem MainTheorem.Boundary.commonAmbientFourthMomentProduct_eq_of_pair_rowSpace_eq
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (C D : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d))
    {s t : Fin 4}
    (hs : (C s).rowSpace = (D s).rowSpace)
    (ht : (C t).rowSpace = (D t).rowSpace) :
    MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx C s t =
      MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx D s t := by
  unfold MainTheorem.Boundary.commonAmbientFourthMomentProduct
  rw [MainTheorem.Boundary.commonAmbientFourthMoment_eq_of_rowSpace_eq hBasis idx C D
    s hs]
  rw [MainTheorem.Boundary.commonAmbientFourthMoment_eq_of_rowSpace_eq hBasis idx C D
    t ht]

/--
The generated-span factor is the common-ambient factor for the canonical
generated-span factor maps.
-/
theorem MainTheorem.Boundary.generatedSpanFactor_eq_commonAmbientFactor
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4)
    (y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V) :
    MainTheorem.Boundary.generatedSpanFactor F idx A s y =
      CommonAmbient.Factor.commonAmbientFactor F idx
        (fun t : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A t) s y := by
  rfl

/--
The generated-span correlation is the common-ambient correlation for the
canonical generated-span factor maps.
-/
theorem MainTheorem.Boundary.generatedSpanCorrelation_eq_commonAmbientCorrelation
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) :
    MainTheorem.Boundary.generatedSpanCorrelation F idx A =
      MainTheorem.Boundary.commonAmbientCorrelation F idx
        (fun t : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A t) := by
  rfl

/--
Generated-span pair square masses are common-ambient pair square masses for the
canonical generated-span factor maps.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_eq_commonAmbientPairSqMass
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx
        (fun u : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A u) s t := by
  rfl

/--
Generated-span fourth moments are common-ambient fourth moments for the
canonical generated-span factor maps.
-/
theorem MainTheorem.Boundary.generatedSpanFourthMoment_eq_commonAmbientFourthMoment
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s : Fin 4) :
    MainTheorem.Boundary.generatedSpanFourthMoment F idx A s =
      MainTheorem.Boundary.commonAmbientFourthMoment F idx
        (fun u : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A u) s := by
  rfl

/--
Generated-span fourth-moment products are common-ambient fourth-moment products
for the canonical generated-span factor maps.
-/
theorem MainTheorem.Boundary.generatedSpanFourthMomentProduct_eq_commonAmbientFourthMomentProduct
    {l : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4) :
    MainTheorem.Boundary.generatedSpanFourthMomentProduct F idx A s t =
      MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx
        (fun u : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A u) s t := by
  rfl

/--
For basis-invariant `F`, the generated-span correlation equals the common-ambient correlation of
any maps `C` with the same four row spaces as the factor maps `fourRowSpaceFactorMap A s`.

This lets the Section 5 normal form choose new coordinates for the four row spaces.
-/
theorem MainTheorem.Boundary.generatedSpanCorrelation_eq_commonAmbientCorrelation_of_rowSpace_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (C : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (hrow : ∀ s : Fin 4,
      (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace) :
    MainTheorem.Boundary.generatedSpanCorrelation F idx A =
      MainTheorem.Boundary.commonAmbientCorrelation F idx C := by
  rw [MainTheorem.Boundary.generatedSpanCorrelation_eq_commonAmbientCorrelation F idx A]
  exact MainTheorem.Boundary.commonAmbientCorrelation_eq_of_pointwise_rowSpace_eq
    hBasis idx
    (fun s : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A s) C
    (fun s => (hrow s).symm)

/--
Generated-span pair square masses can be computed using any common-ambient
representative with the same two rowspaces as the corresponding canonical
generated factor maps.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_eq_commonAmbientPairSqMass_of_pair_rowSpace_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (C : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    {s t : Fin 4}
    (hs : (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace)
    (ht : (C t).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A t).rowSpace) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t := by
  rw [MainTheorem.Boundary.generatedSpanPairSqMass_eq_commonAmbientPairSqMass F idx A s t]
  exact MainTheorem.Boundary.commonAmbientPairSqMass_eq_of_pair_rowSpace_eq
    hBasis idx
    (fun u : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A u) C
    hs.symm ht.symm

/--
Generated-span fourth moments can be computed using any common-ambient
representative with the same rowspace as the corresponding canonical generated
factor map.
-/
theorem MainTheorem.Boundary.generatedSpanFourthMoment_eq_commonAmbientFourthMoment_of_rowSpace_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (C : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    (s : Fin 4)
    (hs : (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace) :
    MainTheorem.Boundary.generatedSpanFourthMoment F idx A s =
      MainTheorem.Boundary.commonAmbientFourthMoment F idx C s := by
  rw [MainTheorem.Boundary.generatedSpanFourthMoment_eq_commonAmbientFourthMoment F idx A s]
  exact MainTheorem.Boundary.commonAmbientFourthMoment_eq_of_rowSpace_eq hBasis idx
    (fun u : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A u) C s hs.symm

/--
Generated-span fourth-moment products can be computed using any common-ambient
representative with the same two rowspaces as the corresponding canonical
generated factor maps.
-/
theorem MainTheorem.Boundary.generatedSpanFourthMomentProduct_eq_commonAmbientFourthMomentProduct_of_pair_rowSpace_eq
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (C : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    {s t : Fin 4}
    (hs : (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace)
    (ht : (C t).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A t).rowSpace) :
    MainTheorem.Boundary.generatedSpanFourthMomentProduct F idx A s t =
      MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx C s t := by
  rw [MainTheorem.Boundary.generatedSpanFourthMomentProduct_eq_commonAmbientFourthMomentProduct
    F idx A s t]
  exact MainTheorem.Boundary.commonAmbientFourthMomentProduct_eq_of_pair_rowSpace_eq
    hBasis idx
    (fun u : Fin 4 => FullRowRankMap.fourRowSpaceFactorMap A u) C
    hs.symm ht.symm

/--
A bound on the common-ambient correlation of maps with the same row spaces as the generated
factor maps is a bound on the generated-span correlation.
-/
theorem MainTheorem.Boundary.generatedSpanCorrelation_bound_of_commonAmbient_bound
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (C : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A)))
    {rhs : ℝ}
    (hrow : ∀ s : Fin 4,
      (C s).rowSpace = (FullRowRankMap.fourRowSpaceFactorMap A s).rowSpace)
    (hC : |MainTheorem.Boundary.commonAmbientCorrelation F idx C| ≤ rhs) :
    |MainTheorem.Boundary.generatedSpanCorrelation F idx A| ≤ rhs := by
  rw [MainTheorem.Boundary.generatedSpanCorrelation_eq_commonAmbientCorrelation_of_rowSpace_eq
    hBasis idx A C hrow]
  exact hC

/--
Generated-span reduction for the Theorem 2.15 local correlation.

Each map `A s` factors as `fourRowSpaceFactorMap A s` followed by the full-row-rank map
`fourRowSpaceFullRowRankMap A` from the `fourRowSpaceDim A`-dimensional generated span. The tuple
action of the latter is surjective, so the average over `V^l` equals the average over the
generated-span coordinates.
-/
theorem MainTheorem.Boundary.levelCorrelation_eq_generatedSpanAverage
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) :
    MainTheorem.Boundary.levelCorrelation F idx A =
      Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
        ∏ s : Fin 4,
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((FullRowRankMap.fourRowSpaceFactorMap A s :
                  FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
                (Fin idx.1 → F2) →ₗ[F2]
                  (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) y)) := by
  unfold MainTheorem.Boundary.levelCorrelation
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))
        = Probability.avg (fun x : HVertex (Fin l) V =>
            ∏ s : Fin 4,
              theorem213ZoomLevelTable F idx
                (tupleLinearMapAction
                  ((FullRowRankMap.fourRowSpaceFactorMap A s :
                      FullRowRankMap (Fin idx.1)
                        (Fin (FullRowRankMap.fourRowSpaceDim A))) :
                    (Fin idx.1 → F2) →ₗ[F2]
                      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
                  (tupleLinearMapAction
                    ((FullRowRankMap.fourRowSpaceFullRowRankMap A :
                        FullRowRankMap (Fin (FullRowRankMap.fourRowSpaceDim A))
                          (Fin l)) :
                      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
                        (Fin l → F2)) x))) := by
          apply Probability.avg_eq_of_const
          intro x
          apply Finset.prod_congr rfl
          intro s _hs
          exact congrArg (theorem213ZoomLevelTable F idx)
            (FullRowRankMap.tupleLinearMapAction_fourRowSpaceFactorMap A s x)
    _ = Probability.avg (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((FullRowRankMap.fourRowSpaceFactorMap A s :
                    FullRowRankMap (Fin idx.1)
                      (Fin (FullRowRankMap.fourRowSpaceDim A))) :
                  (Fin idx.1 → F2) →ₗ[F2]
                    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) y)) := by
          exact FullRowRankMap.avg_tupleLinearMapAction
            (FullRowRankMap.fourRowSpaceFullRowRankMap A)
            (fun y : HVertex (Fin (FullRowRankMap.fourRowSpaceDim A)) V =>
              ∏ s : Fin 4,
                theorem213ZoomLevelTable F idx
                  (tupleLinearMapAction
                    ((FullRowRankMap.fourRowSpaceFactorMap A s :
                        FullRowRankMap (Fin idx.1)
                          (Fin (FullRowRankMap.fourRowSpaceDim A))) :
                      (Fin idx.1 → F2) →ₗ[F2]
                        (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) y))

/--
The local four-correlation of Theorem 2.15 equals the generated-coordinate correlation
`MainTheorem.Boundary.generatedSpanCorrelation`.
-/
theorem MainTheorem.Boundary.levelCorrelation_eq_generatedSpanCorrelation
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) :
    MainTheorem.Boundary.levelCorrelation F idx A =
      MainTheorem.Boundary.generatedSpanCorrelation F idx A := by
  rw [MainTheorem.Boundary.levelCorrelation_eq_generatedSpanAverage F idx A]
  rfl


end Grassmann.Pseudorandom
