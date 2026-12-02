import Grassmann.HGraph.TupleAction
import Grassmann.HGraph.Beta

/-!
# Pairwise row-space reductions

Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), uses throughout that two full-row-rank matrices with the same row space differ by an
invertible change of row coordinates. This file proves that fact coordinate-free
(`FullRowRankMap.rowSpaceChangeEquiv`) and its consequences:

* counts of the maps, and of the ordered pairs of maps, sharing a row space;
* basis-invariant functions do not distinguish tuple actions with the same row space;
* the averaged lift `FullRowRankMap.averageLift` of Lemma 3.13, its mean, its basis invariance and
  its composition identity `FullRowRankMap.averageLift_averageLift_fin`;
* the pair-correlation identities of Lemma 4.2 and the norm bound of Lemma 4.3, for a
  basis-invariant function whose correlations across distinct row spaces vanish.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

section
open Grassmann.FullRowRankMap

/--
If two full-row-rank coefficient maps have the same row space, the second factors
through the first by an invertible change of row coordinates.
-/
def _root_.Grassmann.FullRowRankMap.rowSpaceChangeEquiv {κ : Type w} {ι : Type u}
    (A B : FullRowRankMap κ ι) (hAB : A.rowSpace = B.rowSpace) :
    (κ → F2) ≃ₗ[F2] (κ → F2) :=
  (LinearEquiv.ofInjective B.1 B.2).trans
    ((LinearEquiv.ofEq B.rowSpace A.rowSpace hAB.symm).trans
      (LinearEquiv.ofInjective A.1 A.2).symm)

/-- The row-space change equivalence realizes `B = A ∘ C`. -/
theorem _root_.Grassmann.FullRowRankMap.comp_rowSpaceChangeEquiv {κ : Type w} {ι : Type u}
    (A B : FullRowRankMap κ ι) (hAB : A.rowSpace = B.rowSpace) :
    (A : (κ → F2) →ₗ[F2] (ι → F2)).comp (rowSpaceChangeEquiv A B hAB).toLinearMap =
      (B : (κ → F2) →ₗ[F2] (ι → F2)) := by
  apply LinearMap.ext
  intro c
  unfold rowSpaceChangeEquiv
  change A.1
      ((LinearEquiv.ofInjective A.1 A.2).symm
        ((LinearEquiv.ofEq B.rowSpace A.rowSpace hAB.symm)
          ((LinearEquiv.ofInjective B.1 B.2) c))) = B.1 c
  let x : A.1.range :=
    (LinearEquiv.ofEq B.rowSpace A.rowSpace hAB.symm)
      ((LinearEquiv.ofInjective B.1 B.2) c)
  change A.1 ((LinearEquiv.ofInjective A.1 A.2).symm x) = B.1 c
  calc
    _ = (x : ι → F2) := LinearEquiv.ofInjective_symm_apply A.1 x
    _ = B.1 c := by
      dsimp [x]
      change ((LinearEquiv.ofInjective B.1 B.2) c : ι → F2) = B.1 c
      exact LinearEquiv.ofInjective_apply B.1 c

/-- Composing by a square full-row-rank row change does not change row space. -/
theorem _root_.Grassmann.FullRowRankMap.rowSpace_comp_square {κ : Type w} {ι : Type u} [Fintype κ]
    (A : FullRowRankMap κ ι) (C : FullRowRankMap κ κ) :
    (A.comp C).rowSpace = A.rowSpace := by
  unfold rowSpace
  rw [coe_comp]
  exact LinearMap.range_comp_of_range_eq_top
    (A : (κ → F2) →ₗ[F2] (ι → F2))
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp (LinearMap.ker_eq_bot.mpr C.2))

/-- A full-row-rank square map realizing the row-space change from `A` to `B`. -/
def _root_.Grassmann.FullRowRankMap.rowSpaceChangeFullRowRankMap {κ : Type w} {ι : Type u}
    (A B : FullRowRankMap κ ι) (hAB : A.rowSpace = B.rowSpace) :
    FullRowRankMap κ κ :=
  ⟨(rowSpaceChangeEquiv A B hAB).toLinearMap, (rowSpaceChangeEquiv A B hAB).injective⟩

/-- The square row-space change realizes `B` as `A` composed with that change. -/
theorem _root_.Grassmann.FullRowRankMap.comp_rowSpaceChangeFullRowRankMap {κ : Type w} {ι : Type u}
    (A B : FullRowRankMap κ ι) (hAB : A.rowSpace = B.rowSpace) :
    A.comp (rowSpaceChangeFullRowRankMap A B hAB) = B := by
  apply Subtype.ext
  exact comp_rowSpaceChangeEquiv A B hAB

/--
For a fixed full-row-rank map `A`, choosing another full-row-rank map with the
same row space is equivalent to choosing an invertible row-coordinate change.
-/
def _root_.Grassmann.FullRowRankMap.sameRowSpaceEquiv {κ : Type w} {ι : Type u} [Fintype κ] (A : FullRowRankMap κ ι) :
    FullRowRankMap κ κ ≃ {B : FullRowRankMap κ ι // B.rowSpace = A.rowSpace} where
  toFun C := ⟨A.comp C, rowSpace_comp_square A C⟩
  invFun B := rowSpaceChangeFullRowRankMap A B.1 B.2.symm
  left_inv C := by
    apply Subtype.ext
    change (rowSpaceChangeEquiv A (A.comp C) (rowSpace_comp_square A C).symm).toLinearMap =
      (C : (κ → F2) →ₗ[F2] (κ → F2))
    apply LinearMap.ext
    intro c
    apply A.2
    have hcomp := congrArg (fun L : (κ → F2) →ₗ[F2] (ι → F2) => L c)
      (comp_rowSpaceChangeEquiv A (A.comp C) (rowSpace_comp_square A C).symm)
    exact hcomp
  right_inv B := by
    apply Subtype.ext
    exact comp_rowSpaceChangeFullRowRankMap A B.1 B.2.symm

instance _root_.Grassmann.FullRowRankMap.fintypeSameRowSpaceFiber {κ : Type w} {ι : Type u}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (A : FullRowRankMap κ ι) :
    Fintype {B : FullRowRankMap κ ι // B.rowSpace = A.rowSpace} := by
  classical
  exact Fintype.ofFinite _

/-- Every row space of a full-row-rank map `κ → ι` has exactly `|M[κ,κ]|` ordered full-rank
bases, where `M[κ,κ]` is the set of invertible `κ × κ` matrices. -/
theorem _root_.Grassmann.FullRowRankMap.card_sameRowSpaceFiber {κ : Type w} {ι : Type u}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (A : FullRowRankMap κ ι) :
    Fintype.card {B : FullRowRankMap κ ι // B.rowSpace = A.rowSpace} =
      Fintype.card (FullRowRankMap κ κ) :=
  Fintype.card_congr (sameRowSpaceEquiv A).symm

/--
Ordered pairs of full-row-rank maps with equal row space are the same as one
full-row-rank map together with an invertible row-coordinate change.
-/
def _root_.Grassmann.FullRowRankMap.sameRowSpacePairEquiv {κ : Type w} {ι : Type u} [Fintype κ] :
    FullRowRankMap κ ι × FullRowRankMap κ κ ≃
      {P : FullRowRankMap κ ι × FullRowRankMap κ ι // P.1.rowSpace = P.2.rowSpace} where
  toFun AC := ⟨(AC.1, AC.1.comp AC.2), (rowSpace_comp_square AC.1 AC.2).symm⟩
  invFun P := (P.1.1, rowSpaceChangeFullRowRankMap P.1.1 P.1.2 P.2)
  left_inv AC := by
    rcases AC with ⟨A, C⟩
    simp only [Prod.mk.injEq, true_and]
    apply Subtype.ext
    change (rowSpaceChangeEquiv A (A.comp C) (rowSpace_comp_square A C).symm).toLinearMap =
      (C : (κ → F2) →ₗ[F2] (κ → F2))
    apply LinearMap.ext
    intro c
    apply A.2
    have hcomp := congrArg (fun L : (κ → F2) →ₗ[F2] (ι → F2) => L c)
      (comp_rowSpaceChangeEquiv A (A.comp C) (rowSpace_comp_square A C).symm)
    exact hcomp
  right_inv P := by
    rcases P with ⟨⟨A, B⟩, hAB⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact comp_rowSpaceChangeFullRowRankMap A B hAB

instance _root_.Grassmann.FullRowRankMap.fintypeSameRowSpacePairs {κ : Type w} {ι : Type u}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :
    Fintype {P : FullRowRankMap κ ι × FullRowRankMap κ ι //
        P.1.rowSpace = P.2.rowSpace} := by
  classical
  exact Fintype.ofFinite _

/-- There are `|M[κ,ι]| · |M[κ,κ]|` ordered pairs of full-row-rank maps `κ → ι` with the same
row space. -/
theorem _root_.Grassmann.FullRowRankMap.card_sameRowSpacePairs {κ : Type w} {ι : Type u} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] :
    Fintype.card {P : FullRowRankMap κ ι × FullRowRankMap κ ι //
        P.1.rowSpace = P.2.rowSpace} =
      Fintype.card (FullRowRankMap κ ι) * Fintype.card (FullRowRankMap κ κ) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr sameRowSpacePairEquiv.symm

/-- TR18-006 notation form: there are `β_{i,l} * β_{i,i}` same-row-space pairs. -/
theorem _root_.Grassmann.FullRowRankMap.card_sameRowSpacePairs_fin (i l : ℕ) :
    Fintype.card {P : FullRowRankMap (Fin i) (Fin l) × FullRowRankMap (Fin i) (Fin l) //
        P.1.rowSpace = P.2.rowSpace} = beta i l * beta i i := by
  rw [card_sameRowSpacePairs]
  rfl

/-- Equal row spaces make the two tuple actions differ by an invertible row change. -/
theorem _root_.Grassmann.FullRowRankMap.tupleLinearMapAction_rowSpaceChangeEquiv {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (A B : FullRowRankMap κ ι)
    (hAB : A.rowSpace = B.rowSpace) (x : HVertex ι V) :
    tupleLinearMapAction (rowSpaceChangeEquiv A B hAB).toLinearMap
        (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) =
      tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x := by
  rw [tupleLinearMapAction_comp]
  rw [comp_rowSpaceChangeEquiv]

/--
Basis-invariant functions cannot distinguish full-row-rank tuple actions with the
same row space.
-/
theorem _root_.Grassmann.FullRowRankMap.basisInvariant_apply_tupleLinearMapAction_of_rowSpace_eq {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] {F : HVertex κ V → ℝ} (hF : BasisInvariant F)
    (A B : FullRowRankMap κ ι) (hAB : A.rowSpace = B.rowSpace) (x : HVertex ι V) :
    F (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x) =
      F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) := by
  rw [← tupleLinearMapAction_rowSpaceChangeEquiv A B hAB x]
  change F (tupleLinearEquivAction (rowSpaceChangeEquiv A B hAB)
      (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
    F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)
  exact hF (rowSpaceChangeEquiv A B hAB)
    (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)

/--
If a linearly independent frequency tuple has the same transported frequency
under two full-row-rank maps, then the two maps are equal as coefficient maps.
-/
theorem _root_.Grassmann.FullRowRankMap.map_eq_of_dualFrequencyAction_eq_of_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V] (A B : FullRowRankMap κ ι) {T : κ → V}
    (hT : LinearIndependent F2 T)
    (hAB : dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T =
      dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T) :
    (A : (κ → F2) →ₗ[F2] (ι → F2)) =
      (B : (κ → F2) →ₗ[F2] (ι → F2)) := by
  classical
  have hcoeff : ∀ k j,
      (A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2)) j =
        (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2)) j := by
    intro k j
    have hj := congr_fun hAB j
    unfold dualFrequencyAction at hj
    have hzero :
        (∑ l, (((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j -
            (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l)) = 0 := by
      calc
        (∑ l, (((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j -
            (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l))
            = (∑ l, ((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l) -
                ∑ l, ((B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro l _
              rw [sub_smul]
        _ = 0 := sub_eq_zero.mpr hj
    have hk := (Fintype.linearIndependent_iff.mp hT)
      (fun l => (A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j -
        (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) hzero k
    exact sub_eq_zero.mp hk
  rw [linearMap_eq_frequencyCombination_rows
    (A : (κ → F2) →ₗ[F2] (ι → F2))]
  rw [linearMap_eq_frequencyCombination_rows
    (B : (κ → F2) →ₗ[F2] (ι → F2))]
  congr 1
  ext k j
  exact hcoeff k j

/--
For a linearly independent source frequency tuple, the full-row-rank transport
map into a fixed transported frequency tuple is unique.
-/
theorem _root_.Grassmann.FullRowRankMap.card_dualFrequencyAction_fiber_eq_one_of_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] [AddCommGroup V] [Module F2 V] (A : FullRowRankMap κ ι)
    {T : κ → V} (hT : LinearIndependent F2 T) :
    Fintype.card {B : FullRowRankMap κ ι //
      dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T =
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T} = 1 := by
  apply Fintype.card_eq_one_of_forall_eq
    (i := ⟨A, rfl⟩)
  intro B
  apply Subtype.ext
  apply Subtype.ext
  exact map_eq_of_dualFrequencyAction_eq_of_linearIndependent B.1 A hT B.2

/--
If a linearly independent frequency tuple has the same transported frequency
under two full-row-rank maps, then the two maps have the same row space.
-/
theorem _root_.Grassmann.FullRowRankMap.rowSpace_eq_of_dualFrequencyAction_eq_of_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V] (A B : FullRowRankMap κ ι) {T : κ → V}
    (hT : LinearIndependent F2 T)
    (hAB : dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T =
      dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T) :
    A.rowSpace = B.rowSpace := by
  classical
  have hcoeff : ∀ k j,
      (A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2)) j =
        (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single k (1 : F2)) j := by
    intro k j
    have hj := congr_fun hAB j
    unfold dualFrequencyAction at hj
    have hzero :
        (∑ l, (((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j -
            (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l)) = 0 := by
      calc
        (∑ l, (((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j -
            (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l))
            = (∑ l, ((A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l) -
                ∑ l, ((B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) • T l := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro l _
              rw [sub_smul]
        _ = 0 := sub_eq_zero.mpr hj
    have hk := (Fintype.linearIndependent_iff.mp hT)
      (fun l => (A : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j -
        (B : (κ → F2) →ₗ[F2] (ι → F2)) (Pi.single l (1 : F2)) j) hzero k
    exact sub_eq_zero.mp hk
  have hmap :
      (A : (κ → F2) →ₗ[F2] (ι → F2)) =
        (B : (κ → F2) →ₗ[F2] (ι → F2)) := by
    rw [linearMap_eq_frequencyCombination_rows
      (A : (κ → F2) →ₗ[F2] (ι → F2))]
    rw [linearMap_eq_frequencyCombination_rows
      (B : (κ → F2) →ₗ[F2] (ι → F2))]
    congr 1
    ext k j
    exact hcoeff k j
  exact congrArg LinearMap.range hmap

/--
If `A` and `B` have the same row space and `G` is basis-invariant, the correlation
`E_x[F(A x) G(B x)]` equals the average `E_y[F(y) G(y)]` over the smaller tuple space.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_mul_tupleLinearMapAction_of_rowSpace_eq {κ : Type w} {ι : Type u}
    {V : Type v} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (A B : FullRowRankMap κ ι) (hAB : A.rowSpace = B.rowSpace)
    (F G : HVertex κ V → ℝ) (hG : BasisInvariant G) :
    Probability.avg (fun x : HVertex ι V =>
      F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
        G (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
    Probability.avg (fun y : HVertex κ V => F y * G y) := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
          G (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x))
        = Probability.avg (fun x : HVertex ι V =>
            F (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
              G (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [basisInvariant_apply_tupleLinearMapAction_of_rowSpace_eq hG A B hAB x]
    _ = Probability.avg (fun y : HVertex κ V => F y * G y) := by
          exact avg_tupleLinearMapAction A (fun y : HVertex κ V => F y * G y)

/--
The averaged lift of `f : HVertex κ V → ℝ` to `ι`-tuples:
`x ↦ |M[κ,κ]|⁻¹ · ∑_A f(A x)`, the sum over all full-row-rank `A : κ → ι`. This is the
normalization used in TR18-006 Lemma 3.13.
-/
def _root_.Grassmann.FullRowRankMap.averageLift {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (f : HVertex κ V → ℝ) :
    HVertex ι V → ℝ :=
  fun x => ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) *
    ∑ A : FullRowRankMap κ ι,
      f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)

/-- `averageLift` preserves pointwise subtraction. -/
theorem _root_.Grassmann.FullRowRankMap.averageLift_sub {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (f g : HVertex κ V → ℝ) (x : HVertex ι V) :
    averageLift (κ := κ) (ι := ι) (V := V) (fun y => f y - g y) x =
      averageLift (κ := κ) (ι := ι) (V := V) f x -
        averageLift (κ := κ) (ι := ι) (V := V) g x := by
  classical
  dsimp [averageLift]
  rw [Finset.sum_sub_distrib]
  ring

/-- Pulling a scalar through `averageLift`. -/
theorem _root_.Grassmann.FullRowRankMap.averageLift_const_mul {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (c : ℝ) (f : HVertex κ V → ℝ)
    (x : HVertex ι V) :
    averageLift (κ := κ) (ι := ι) (V := V) (fun y => c * f y) x =
      c * averageLift (κ := κ) (ι := ι) (V := V) f x := by
  classical
  dsimp [averageLift]
  rw [← Finset.mul_sum]
  ring

/-- `averageLift` commutes with finite sums. -/
theorem _root_.Grassmann.FullRowRankMap.averageLift_sum {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (f : σ → HVertex κ V → ℝ) (x : HVertex ι V) :
    averageLift (κ := κ) (ι := ι) (V := V) (fun y => ∑ s, f s y) x =
      ∑ s, averageLift (κ := κ) (ι := ι) (V := V) (f s) x := by
  classical
  dsimp [averageLift]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]

/--
The sum `∑_A f(A x)` over all full-row-rank `A` equals `|M[κ,κ]|` times the averaged lift of `f`
at `x`. This is the normalization used in TR18-006 Lemma 3.13.
-/
theorem _root_.Grassmann.FullRowRankMap.sum_tupleLinearMapAction_eq_card_mul_averageLift
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (f : HVertex κ V → ℝ) (x : HVertex ι V) :
    (∑ A : FullRowRankMap κ ι,
      f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
      (Fintype.card (FullRowRankMap κ κ) : ℝ) *
        averageLift (κ := κ) (ι := ι) (V := V) f x := by
  classical
  have : Nonempty (FullRowRankMap κ κ) := ⟨FullRowRankMap.id κ⟩
  have hcard : (Fintype.card (FullRowRankMap κ κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (FullRowRankMap κ κ) ≠ 0)
  dsimp [averageLift]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/--
Fin-indexed beta form of `sum_tupleLinearMapAction_eq_card_mul_averageLift`.
-/
theorem _root_.Grassmann.FullRowRankMap.sum_tupleLinearMapAction_eq_beta_mul_averageLift_fin
    {i l : ℕ} {V : Type v} [AddCommMonoid V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) (x : HVertex (Fin l) V) :
    (∑ A : FullRowRankMap (Fin i) (Fin l),
      f (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) =
      (beta i i : ℝ) *
        averageLift (κ := Fin i) (ι := Fin l) (V := V) f x := by
  simpa [beta] using
    (sum_tupleLinearMapAction_eq_card_mul_averageLift
      (κ := Fin i) (ι := Fin l) (V := V) f x)

/--
The averaged lift is basis-invariant in the larger tuple coordinates. The proof reindexes the
averaging sum by the ambient coordinate change.
-/
theorem _root_.Grassmann.FullRowRankMap.averageLift_basisInvariant {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (f : HVertex κ V → ℝ) :
    BasisInvariant (averageLift (κ := κ) (ι := ι) (V := V) f) := by
  classical
  intro E x
  unfold averageLift tupleLinearEquivAction
  congr 1
  calc
    ∑ A : FullRowRankMap κ ι,
        f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2))
          (tupleLinearMapAction E.toLinearMap x))
        = ∑ A : FullRowRankMap κ ι,
            f (tupleLinearMapAction
              ((FullRowRankMap.codomainLinearEquivAction E A :
                (κ → F2) →ₗ[F2] (ι → F2))) x) := by
          apply Finset.sum_congr rfl
          intro A _
          rw [tupleLinearMapAction_comp]
          rfl
    _ = ∑ A : FullRowRankMap κ ι,
        f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) := by
          exact Equiv.sum_comp (FullRowRankMap.codomainLinearEquivActionEquiv E)
            (fun A : FullRowRankMap κ ι =>
              f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x))

/--
The uniform mean of an averaged lift is the original mean times the ratio of the
number of rectangular and square full-row-rank maps.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_eq_card_ratio_mul_avg {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex κ V → ℝ) :
    Probability.avg (fun x : HVertex ι V => averageLift (κ := κ) (ι := ι) (V := V) f x) =
      ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
          (Fintype.card (FullRowRankMap κ κ) : ℝ)) *
        Probability.avg f := by
  classical
  have : Nonempty (FullRowRankMap κ κ) := ⟨FullRowRankMap.id κ⟩
  let c : ℝ := ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹)
  have hcard_square : (Fintype.card (FullRowRankMap κ κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (FullRowRankMap κ κ) ≠ 0)
  calc
    Probability.avg (fun x : HVertex ι V => averageLift (κ := κ) (ι := ι) (V := V) f x)
        = c * ∑ A : FullRowRankMap κ ι,
            Probability.avg (fun x : HVertex ι V =>
              f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) := by
          dsimp [averageLift, c]
          rw [Probability.avg_mul_left]
          rw [Probability.avg_sum_comm]
    _ = c * ∑ _A : FullRowRankMap κ ι, Probability.avg f := by
          apply congrArg (c * ·)
          apply Finset.sum_congr rfl
          intro A _
          exact FullRowRankMap.avg_tupleLinearMapAction A f
    _ = ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
          (Fintype.card (FullRowRankMap κ κ) : ℝ)) *
        Probability.avg f := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          dsimp [c]
          field_simp [hcard_square]

/-- Fin-indexed beta-ratio form of `avg_averageLift_eq_card_ratio_mul_avg`. -/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_eq_beta_ratio_mul_avg {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (f : HVertex (Fin i) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin l) V =>
      averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) =
      ((beta i l : ℝ) / (beta i i : ℝ)) * Probability.avg f := by
  simpa [beta] using
    (avg_averageLift_eq_card_ratio_mul_avg (κ := Fin i) (ι := Fin l) (V := V) f)

/--
TR18-006 Lemma 3.13 composition identity for the averaged lift: for `i ≤ l`, lifting an
`i`-tuple function to `r` coordinates and then to `l` coordinates equals
`(β_{i,r}/β_{r,r}) · (β_{r,l}/β_{i,l})` times its direct lift from `i` to `l` coordinates.
-/
theorem _root_.Grassmann.FullRowRankMap.averageLift_averageLift_fin {i r l : ℕ} {V : Type v}
    [AddCommMonoid V] [Module F2 V] (hil : i ≤ l) (f : HVertex (Fin i) V → ℝ)
    (x : HVertex (Fin l) V) :
    averageLift (κ := Fin r) (ι := Fin l) (V := V)
        (averageLift (κ := Fin i) (ι := Fin r) (V := V) f) x =
      ((beta i r : ℝ) / (beta r r : ℝ)) * ((beta r l : ℝ) / (beta i l : ℝ)) *
        averageLift (κ := Fin i) (ι := Fin l) (V := V) f x := by
  classical
  have hscaled :=
    FullRowRankMap.scaled_sum_sum_tupleLinearMapAction_comp_eq_beta_weight_fin
      (V := V) (i := i) (r := r) (l := l) hil f x
  calc
    averageLift (κ := Fin r) (ι := Fin l) (V := V)
        (averageLift (κ := Fin i) (ι := Fin r) (V := V) f) x
        = ((1 : ℝ) / (beta r r : ℝ)) * ((1 : ℝ) / (beta i i : ℝ)) *
            (∑ A : FullRowRankMap (Fin r) (Fin l),
              ∑ Q : FullRowRankMap (Fin i) (Fin r),
                f (tupleLinearMapAction (Q : (Fin i → F2) →ₗ[F2] (Fin r → F2))
                  (tupleLinearMapAction (A : (Fin r → F2) →ₗ[F2] (Fin l → F2)) x))) := by
          dsimp [averageLift, beta]
          rw [← Finset.mul_sum]
          ring
    _ = ((beta i r : ℝ) / (beta r r : ℝ)) * ((beta r l : ℝ) / (beta i l : ℝ)) *
        ((1 : ℝ) / (beta i i : ℝ)) *
          ∑ B : FullRowRankMap (Fin i) (Fin l),
            f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) := hscaled
    _ = ((beta i r : ℝ) / (beta r r : ℝ)) * ((beta r l : ℝ) / (beta i l : ℝ)) *
        averageLift (κ := Fin i) (ι := Fin l) (V := V) f x := by
          dsimp [averageLift, beta]
          ring

/--
For basis-invariant `f`, if `E_x[f(A x) f(B x)] = 0` whenever `rowSpace A ≠ rowSpace B`, then the
sum of these correlations over all pairs `(A, B)` is `|M[κ,ι]| · |M[κ,κ]| · E_y[f(y)²]`. This is
the counting step in TR18-006 Lemma 4.2.
-/
theorem _root_.Grassmann.FullRowRankMap.sum_pair_correlations_eq {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {f : HVertex κ V → ℝ} (hf : BasisInvariant f)
    (hzero : ∀ A B : FullRowRankMap κ ι, A.rowSpace ≠ B.rowSpace →
      Probability.avg (fun x : HVertex ι V =>
        f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
          f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)) = 0) :
    (∑ A : FullRowRankMap κ ι, ∑ B : FullRowRankMap κ ι,
      Probability.avg (fun x : HVertex ι V =>
        f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
          f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x))) =
      (Fintype.card (FullRowRankMap κ ι) * Fintype.card (FullRowRankMap κ κ) : ℝ) *
        Probability.avg (fun y : HVertex κ V => f y * f y) := by
  classical
  let corr : FullRowRankMap κ ι × FullRowRankMap κ ι → ℝ := fun P =>
    Probability.avg (fun x : HVertex ι V =>
      f (tupleLinearMapAction (P.1 : (κ → F2) →ₗ[F2] (ι → F2)) x) *
        f (tupleLinearMapAction (P.2 : (κ → F2) →ₗ[F2] (ι → F2)) x))
  let same : Finset (FullRowRankMap κ ι × FullRowRankMap κ ι) :=
    Finset.univ.filter (fun P => P.1.rowSpace = P.2.rowSpace)
  have hsplit :
      (∑ P : FullRowRankMap κ ι × FullRowRankMap κ ι, corr P) =
        ∑ P ∈ same, corr P := by
    calc
      (∑ P : FullRowRankMap κ ι × FullRowRankMap κ ι, corr P)
          = ∑ P : FullRowRankMap κ ι × FullRowRankMap κ ι,
              if P.1.rowSpace = P.2.rowSpace then corr P else 0 := by
            apply Finset.sum_congr rfl
            intro P _
            by_cases hP : P.1.rowSpace = P.2.rowSpace
            · simp [hP]
            · simp [hP, corr, hzero P.1 P.2 hP]
      _ = ∑ P ∈ same, corr P := by
            simp [same, Finset.sum_filter]
  have hsame_const : ∀ P ∈ same, corr P = Probability.avg (fun y : HVertex κ V => f y * f y) := by
    intro P hP
    have hrow : P.1.rowSpace = P.2.rowSpace := by
      exact (Finset.mem_filter.mp hP).2
    exact avg_mul_tupleLinearMapAction_of_rowSpace_eq P.1 P.2 hrow f f hf
  calc
    (∑ A : FullRowRankMap κ ι, ∑ B : FullRowRankMap κ ι,
      Probability.avg (fun x : HVertex ι V =>
        f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
          f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)))
        = ∑ P : FullRowRankMap κ ι × FullRowRankMap κ ι, corr P := by
          rw [Fintype.sum_prod_type]
    _ = ∑ P ∈ same, corr P := hsplit
    _ = ∑ P ∈ same, Probability.avg (fun y : HVertex κ V => f y * f y) := by
          apply Finset.sum_congr rfl
          intro P hP
          exact hsame_const P hP
    _ = same.card • Probability.avg (fun y : HVertex κ V => f y * f y) := by
          rw [Finset.sum_const]
    _ = (Fintype.card (FullRowRankMap κ ι) * Fintype.card (FullRowRankMap κ κ) : ℝ) *
        Probability.avg (fun y : HVertex κ V => f y * f y) := by
          rw [nsmul_eq_mul]
          congr 1
          rw [← Fintype.card_subtype (fun P : FullRowRankMap κ ι × FullRowRankMap κ ι =>
            P.1.rowSpace = P.2.rowSpace)]
          rw [card_sameRowSpacePairs]
          norm_num

/--
Under the hypotheses of `sum_pair_correlations_eq`, the averaged lift satisfies
`E_x[(averageLift f x)²] = (|M[κ,ι]| / |M[κ,κ]|) · E_y[f(y)²]`. This is the pair-sum calculation
behind TR18-006 Lemma 4.2.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_mul_self_eq {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {f : HVertex κ V → ℝ} (hf : BasisInvariant f)
    (hzero : ∀ A B : FullRowRankMap κ ι, A.rowSpace ≠ B.rowSpace →
      Probability.avg (fun x : HVertex ι V =>
        f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
          f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)) = 0) :
    Probability.avg (fun x : HVertex ι V =>
      averageLift (κ := κ) (ι := ι) (V := V) f x *
        averageLift (κ := κ) (ι := ι) (V := V) f x) =
      ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
          (Fintype.card (FullRowRankMap κ κ) : ℝ)) *
        Probability.avg (fun y : HVertex κ V => f y * f y) := by
  classical
  have : Nonempty (FullRowRankMap κ κ) := ⟨FullRowRankMap.id κ⟩
  let c : ℝ := ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹)
  have hcard_square : (Fintype.card (FullRowRankMap κ κ) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (FullRowRankMap κ κ) ≠ 0)
  calc
    Probability.avg (fun x : HVertex ι V =>
      averageLift (κ := κ) (ι := ι) (V := V) f x *
        averageLift (κ := κ) (ι := ι) (V := V) f x)
        = Probability.avg (fun x : HVertex ι V =>
            c ^ 2 * ∑ A : FullRowRankMap κ ι, ∑ B : FullRowRankMap κ ι,
              f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
                f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)) := by
          apply Probability.avg_eq_of_const
          intro x
          dsimp [averageLift]
          change (c * ∑ A : FullRowRankMap κ ι,
              f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) *
              (c * ∑ A : FullRowRankMap κ ι,
                f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
            c ^ 2 * ∑ A : FullRowRankMap κ ι, ∑ B : FullRowRankMap κ ι,
              f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
                f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)
          rw [← Fintype.sum_mul_sum
            (fun A : FullRowRankMap κ ι =>
              f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x))
            (fun B : FullRowRankMap κ ι =>
              f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x))]
          ring
    _ = c ^ 2 * (∑ A : FullRowRankMap κ ι, ∑ B : FullRowRankMap κ ι,
          Probability.avg (fun x : HVertex ι V =>
            f (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
              f (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x))) := by
          rw [Probability.avg_mul_left]
          rw [Probability.avg_sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro A _
          rw [Probability.avg_sum_comm]
    _ = c ^ 2 *
        ((Fintype.card (FullRowRankMap κ ι) * Fintype.card (FullRowRankMap κ κ) : ℝ) *
          Probability.avg (fun y : HVertex κ V => f y * f y)) := by
          rw [sum_pair_correlations_eq hf hzero]
    _ = ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
          (Fintype.card (FullRowRankMap κ κ) : ℝ)) *
        Probability.avg (fun y : HVertex κ V => f y * f y) := by
          dsimp [c]
          field_simp [hcard_square]

/--
TR18-006 Lemma 4.2 in `β` notation: for basis-invariant `f` whose correlations across distinct row
spaces vanish, `E_x[(averageLift f x)²] = (β_{i,l}/β_{i,i}) · E_y[f(y)²]`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_mul_self_eq_beta_ratio {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {f : HVertex (Fin i) V → ℝ} (hf : BasisInvariant f)
    (hzero : ∀ A B : FullRowRankMap (Fin i) (Fin l), A.rowSpace ≠ B.rowSpace →
      Probability.avg (fun x : HVertex (Fin l) V =>
        f (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) *
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) = 0) :
    Probability.avg (fun x : HVertex (Fin l) V =>
      averageLift (κ := Fin i) (ι := Fin l) (V := V) f x *
        averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) =
      ((beta i l : ℝ) / (beta i i : ℝ)) *
        Probability.avg (fun y : HVertex (Fin i) V => f y * f y) := by
  simpa [beta] using
    (avg_averageLift_mul_self_eq (κ := Fin i) (ι := Fin l) (V := V) hf hzero)

/--
TR18-006 Lemma 4.2 solved for the small-space norm, matching the statement
`E_x[f(Mx)^2] = β_{i,i}/β_{i,l} * ||F_{=i}||₂²`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_mul_self_eq_beta_self_div_beta_mul_avg_averageLift
    {i l : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hil : i ≤ l) {f : HVertex (Fin i) V → ℝ} (hf : BasisInvariant f)
    (hzero : ∀ A B : FullRowRankMap (Fin i) (Fin l), A.rowSpace ≠ B.rowSpace →
      Probability.avg (fun x : HVertex (Fin l) V =>
        f (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) *
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) = 0) :
    Probability.avg (fun y : HVertex (Fin i) V => f y * f y) =
      ((beta i i : ℝ) / (beta i l : ℝ)) *
        Probability.avg (fun x : HVertex (Fin l) V =>
          averageLift (κ := Fin i) (ι := Fin l) (V := V) f x *
            averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) := by
  have hlift := avg_averageLift_mul_self_eq_beta_ratio (i := i) (l := l) (V := V) hf hzero
  have hbeta_square : (beta i i : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero i
  have hbeta_rect : (beta i l : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (beta_pos_of_le hil)
  rw [hlift]
  field_simp [hbeta_square, hbeta_rect]

/--
TR18-006 Lemma 4.3: for `i < l` and basis-invariant `f` whose correlations across distinct row
spaces vanish, `E_y[f(y)²] ≤ (2^(i·i) / 2^(i·l)) · E_x[(averageLift f x)²]`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_mul_self_le_pow_ratio_mul_avg_averageLift {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] (hil : i < l)
    {f : HVertex (Fin i) V → ℝ} (hf : BasisInvariant f)
    (hzero : ∀ A B : FullRowRankMap (Fin i) (Fin l), A.rowSpace ≠ B.rowSpace →
      Probability.avg (fun x : HVertex (Fin l) V =>
        f (tupleLinearMapAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x) *
          f (tupleLinearMapAction (B : (Fin i → F2) →ₗ[F2] (Fin l → F2)) x)) = 0) :
    Probability.avg (fun y : HVertex (Fin i) V => f y * f y) ≤
      ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
        Probability.avg (fun x : HVertex (Fin l) V =>
          averageLift (κ := Fin i) (ι := Fin l) (V := V) f x *
            averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) := by
  classical
  have : Nonempty (HVertex (Fin l) V) := ⟨fun _ => 0⟩
  have hnorm_eq :
      Probability.avg (fun y : HVertex (Fin i) V => f y * f y) =
        ((beta i i : ℝ) / (beta i l : ℝ)) *
          Probability.avg (fun x : HVertex (Fin l) V =>
            averageLift (κ := Fin i) (ι := Fin l) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) :=
    avg_mul_self_eq_beta_self_div_beta_mul_avg_averageLift hil.le hf hzero
  have hlift_nonneg :
      0 ≤ Probability.avg (fun x : HVertex (Fin l) V =>
        averageLift (κ := Fin i) (ι := Fin l) (V := V) f x *
          averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) := by
    apply Probability.avg_nonneg
    intro x
    nlinarith [sq_nonneg (averageLift (κ := Fin i) (ι := Fin l) (V := V) f x)]
  calc
    Probability.avg (fun y : HVertex (Fin i) V => f y * f y)
        = ((beta i i : ℝ) / (beta i l : ℝ)) *
          Probability.avg (fun x : HVertex (Fin l) V =>
            averageLift (κ := Fin i) (ι := Fin l) (V := V) f x *
              averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) := hnorm_eq
    _ ≤ ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
        Probability.avg (fun x : HVertex (Fin l) V =>
          averageLift (κ := Fin i) (ι := Fin l) (V := V) f x *
            averageLift (κ := Fin i) (ι := Fin l) (V := V) f x) := by
          exact mul_le_mul_of_nonneg_right (real_beta_self_div_beta_le_pow_ratio hil)
            hlift_nonneg

end

end Grassmann.Pseudorandom
