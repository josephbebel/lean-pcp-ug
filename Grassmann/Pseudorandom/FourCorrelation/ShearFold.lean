import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.SignedBatchBound.Equation29AffineReindex

/-!
# Fourth-static Fourier folding under a triangular shear

The sum over sheared frequencies `Sum.elim (k + dualFrequencyAction T fs) fs`
folds to a `K4` partial Fourier coefficient for the source map

```
fourthAbsorbedK4SourceMap
  = (funLeft Sum.inl + T ∘ funLeft Sum.inr) ∘ fourthCoefficientSourceMap.
```

`sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor_shear` holds for every
`T`. At `T = 0` it recovers the fold for `fourthK4SourceMap`.
Surjectivity of `fourthCoefficientSourceMap` gives the converse:
`fourthAbsorbedK4SourceMap_eq_fourthK4SourceMap_iff` identifies the absorbed
map with `fourthK4SourceMap` exactly when `T = 0`.

For the joint equation-(29) roles to remain in the zero-sum kernel, write
`M := data.source.fourthSourceLiveMap A hnormal data.hUsup`. The shear must
satisfy `M ∘ Sum.inr = (M ∘ Sum.inl) ∘ T`. Since
`fourthSourceLiveMap_static_eq_zero` gives `M ∘ Sum.inr = 0`, this is a
restriction on the image of `T`, not a condition available for arbitrary `T`.
`Scratch/W42TForced.lean` shows that such a `T` must vanish on the `Ψ7b`
static block. Introducing a free shear therefore does not remove the
static-vanishing obligation; the unconditional fold uses `T = 0`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

namespace MainTheorem.Eq30

/-- The triangular assignment shear attached to `T`: it fixes the `L` block and
adds the transposed `T`-image of that block to the `S` block. -/
def sumShearAssignment {L S : Type*} {V : Type*}
    [Fintype L] [DecidableEq S] [AddCommMonoid V] [Module F2 V]
    (T : (S → F2) →ₗ[F2] (L → F2)) (x : HVertex (L ⊕ S) V) :
    HVertex (L ⊕ S) V :=
  Sum.elim (fun j => x (Sum.inl j))
    (fun s =>
      x (Sum.inr s) +
        tupleLinearMapAction T (fun j => x (Sum.inl j)) s)

theorem sumShearAssignment_involutive {L S : Type*} {V : Type*}
    [Fintype L] [DecidableEq S] [AddCommGroup V] [Module F2 V]
    (T : (S → F2) →ₗ[F2] (L → F2)) (x : HVertex (L ⊕ S) V) :
    sumShearAssignment T (sumShearAssignment T x) = x := by
  funext coordinate
  rcases coordinate with j | s
  · rfl
  · show x (Sum.inr s) +
        tupleLinearMapAction T (fun j => x (Sum.inl j)) s +
        tupleLinearMapAction T (fun j => x (Sum.inl j)) s = x (Sum.inr s)
    rw [add_assoc, add_self_eq_zero_of_f2, add_zero]

/-- The triangular assignment shear as an involutive equivalence. -/
def sumShearEquiv {L S : Type*} {V : Type*}
    [Fintype L] [DecidableEq S] [AddCommGroup V] [Module F2 V]
    (T : (S → F2) →ₗ[F2] (L → F2)) :
    HVertex (L ⊕ S) V ≃ HVertex (L ⊕ S) V where
  toFun := sumShearAssignment T
  invFun := sumShearAssignment T
  left_inv := sumShearAssignment_involutive T
  right_inv := sumShearAssignment_involutive T

/-- Reading a `Sum.elim` frequency against a sheared assignment is the same as
reading the sheared frequency against the original assignment.  This is the
character identity behind the triangular fold. -/
theorem hCharacter_sumElim_sumShearAssignment {L S : Type*} {V : Type*}
    [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T : (S → F2) →ₗ[F2] (L → F2))
    (k : L → V) (fs : S → V) (x : HVertex (L ⊕ S) V) :
    hCharacter B (Sum.elim k fs) (sumShearAssignment T x) =
      hCharacter B
        (Sum.elim (fun j => k j + dualFrequencyAction T fs j) fs) x := by
  classical
  have hx : x = Sum.elim (fun j => x (Sum.inl j)) (fun s => x (Sum.inr s)) := by
    funext coordinate
    rcases coordinate with j | s <;> rfl
  have hRHS :
      hCharacter B
          (Sum.elim (fun j => k j + dualFrequencyAction T fs j) fs) x =
        hCharacter B k (fun j => x (Sum.inl j)) *
            hCharacter B (dualFrequencyAction T fs)
              (fun j => x (Sum.inl j)) *
          hCharacter B fs (fun s => x (Sum.inr s)) := by
    conv_lhs => rw [hx]
    rw [hCharacter_sumElim]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hCharacter_add B k (dualFrequencyAction T fs)
      (fun j => x (Sum.inl j))]
  rw [hRHS]
  rw [sumShearAssignment]
  rw [hCharacter_sumElim B (Sum.elim k fs)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hCharacter_add_right B fs (fun s => x (Sum.inr s))
    (tupleLinearMapAction T (fun j => x (Sum.inl j)))]
  rw [hCharacter_tupleLinearMapAction B T fs (fun j => x (Sum.inl j))]
  ring

/-- One sheared Fourier coefficient is the coefficient of the sheared
function at the unsheared frequency. -/
theorem fourierCoeff_sumElim_shear {L S : Type*} {V : Type v}
    [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T : (S → F2) →ₗ[F2] (L → F2))
    (G : HVertex (L ⊕ S) V → ℝ) (k : L → V) (fs : S → V) :
    fourierCoeff B G
        (Sum.elim (fun j => k j + dualFrequencyAction T fs j) fs) =
      fourierCoeff B (fun x => G (sumShearAssignment T x))
        (Sum.elim k fs) := by
  classical
  unfold fourierCoeff
  rw [← avg_comp_equiv (sumShearEquiv (V := V) T)
    (fun x : HVertex (L ⊕ S) V =>
      G x * hCharacter B
        (Sum.elim (fun j => k j + dualFrequencyAction T fs j) fs) x)]
  apply congrArg Probability.avg
  funext x
  have h := hCharacter_sumElim_sumShearAssignment B T k fs
    (sumShearAssignment T x)
  rw [sumShearAssignment_involutive] at h
  show G (sumShearAssignment T x) *
      hCharacter B
        (Sum.elim (fun j => k j + dualFrequencyAction T fs j) fs)
        (sumShearAssignment T x) = _
  rw [← h]

/-- **The triangular-shear fourth-static fold.**  Summing the complete
`L ⊕ S` coefficient over the whole `S` block along the sheared frequency line
`Sum.elim (k + dualFrequencyAction T fs) fs` gives the `L` coefficient of the
function restricted to the graph of the transposed shear.

At `T = 0` this is `sum_fourierCoeff_sumElim_right`. -/
theorem sum_fourierCoeff_sumElim_shear {L S : Type u} {V : Type v}
    [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (T : (S → F2) →ₗ[F2] (L → F2))
    (G : HVertex (L ⊕ S) V → ℝ) (k : L → V) :
    (∑ fs : S → V,
      fourierCoeff B G
        (Sum.elim (fun j => k j + dualFrequencyAction T fs j) fs)) =
      fourierCoeff B
        (fun u : HVertex L V =>
          G (Sum.elim u (tupleLinearMapAction T u))) k := by
  classical
  rw [Finset.sum_congr rfl
    (fun fs _ => fourierCoeff_sumElim_shear B T G k fs)]
  rw [sum_fourierCoeff_sumElim_right B hB
    (fun x : HVertex (L ⊕ S) V => G (sumShearAssignment T x)) k]
  refine congrArg (fun H => fourierCoeff B H k) ?_
  funext u
  refine congrArg G ?_
  funext coordinate
  rcases coordinate with j | s
  · rfl
  · show (0 : V) + tupleLinearMapAction T (fun j => u j) s =
      tupleLinearMapAction T u s
    rw [zero_add]

/-- The `L`-projection twisted by `T`: read the `L` block and add the
`T`-image of the `S` block. -/
def sumShearProjection {L S : Type*}
    (T : (S → F2) →ₗ[F2] (L → F2)) : ((L ⊕ S) → F2) →ₗ[F2] (L → F2) :=
  LinearMap.funLeft F2 F2 (fun j : L => (Sum.inl j : L ⊕ S)) +
    T.comp (LinearMap.funLeft F2 F2 (fun s : S => (Sum.inr s : L ⊕ S)))

theorem sumShearProjection_zero {L S : Type*} :
    sumShearProjection (0 : (S → F2) →ₗ[F2] (L → F2)) =
      LinearMap.funLeft F2 F2 (fun j : L => (Sum.inl j : L ⊕ S)) := by
  unfold sumShearProjection
  simp

/-- The tuple action of the twisted projection is the graph embedding of the
transposed shear. -/
theorem tupleLinearMapAction_sumShearProjection {L S : Type*} {V : Type v}
    [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    [DecidableEq (L ⊕ S)] [AddCommMonoid V] [Module F2 V]
    (T : (S → F2) →ₗ[F2] (L → F2)) (u : HVertex L V) :
    tupleLinearMapAction (sumShearProjection T) u =
      Sum.elim u (tupleLinearMapAction T u) := by
  classical
  funext coordinate
  rcases coordinate with j | s
  · show frequencyCombination u (sumShearProjection T (Pi.single (Sum.inl j) 1)) = u j
    have harg : sumShearProjection T
        (Pi.single (Sum.inl j) (1 : F2)) = Pi.single j (1 : F2) := by
      have hleft :
          LinearMap.funLeft F2 F2 (fun i : L => (Sum.inl i : L ⊕ S))
              (Pi.single (Sum.inl j) (1 : F2)) = Pi.single j (1 : F2) := by
        funext i
        rw [LinearMap.funLeft_apply]
        by_cases hi : i = j
        · subst hi
          simp
        · rw [Pi.single_eq_of_ne (by simpa using hi), Pi.single_eq_of_ne hi]
      have hright :
          LinearMap.funLeft F2 F2 (fun t : S => (Sum.inr t : L ⊕ S))
              (Pi.single (Sum.inl j) (1 : F2)) = 0 := by
        funext t
        rw [LinearMap.funLeft_apply, Pi.single_eq_of_ne (by simp)]
        rfl
      show LinearMap.funLeft F2 F2 (fun i : L => (Sum.inl i : L ⊕ S))
            (Pi.single (Sum.inl j) (1 : F2)) +
          T (LinearMap.funLeft F2 F2 (fun t : S => (Sum.inr t : L ⊕ S))
            (Pi.single (Sum.inl j) (1 : F2))) = _
      rw [hleft, hright, map_zero, add_zero]
    rw [harg, frequencyCombination_piSingle]
  · show frequencyCombination u (sumShearProjection T (Pi.single (Sum.inr s) 1)) =
      tupleLinearMapAction T u s
    have harg : sumShearProjection T
        (Pi.single (Sum.inr s) (1 : F2)) = T (Pi.single s (1 : F2)) := by
      have hleft :
          LinearMap.funLeft F2 F2 (fun i : L => (Sum.inl i : L ⊕ S))
              (Pi.single (Sum.inr s) (1 : F2)) = 0 := by
        funext i
        rw [LinearMap.funLeft_apply, Pi.single_eq_of_ne (by simp)]
        rfl
      have hright :
          LinearMap.funLeft F2 F2 (fun t : S => (Sum.inr t : L ⊕ S))
              (Pi.single (Sum.inr s) (1 : F2)) = Pi.single s (1 : F2) := by
        funext t
        rw [LinearMap.funLeft_apply]
        by_cases ht : t = s
        · subst ht
          simp
        · rw [Pi.single_eq_of_ne (by simpa using ht), Pi.single_eq_of_ne ht]
      show LinearMap.funLeft F2 F2 (fun i : L => (Sum.inl i : L ⊕ S))
            (Pi.single (Sum.inr s) (1 : F2)) +
          T (LinearMap.funLeft F2 F2 (fun t : S => (Sum.inr t : L ⊕ S))
            (Pi.single (Sum.inr s) (1 : F2))) = _
      rw [hleft, hright, zero_add]
    rw [harg]
    rfl

/-- **The `K4`-absorbed fourth source map.**  The `K4` coordinates of the
fourth row's coefficient source, corrected by the `T`-image of its static
coordinates.  At `T = 0` this is `Basis26.NormalForm.fourthK4SourceMap`. -/
noncomputable def fourthAbsorbedK4SourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (T : (Basis26.FourthRow.StaticIndex data.source.sharedA2
          data.source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → F2)) :
    (Fin idx.1 → F2) →ₗ[F2]
      (Basis26.FourthRow.K4Index data.source.sharedA2
        data.source.finePartition → F2) :=
  (sumShearProjection T).comp (data.fourthCoefficientSourceMap hnormal)

theorem fourthAbsorbedK4SourceMap_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    fourthAbsorbedK4SourceMap data hnormal 0 =
      data.fourthK4SourceMap hnormal := by
  unfold fourthAbsorbedK4SourceMap Basis26.NormalForm.fourthK4SourceMap
  rw [sumShearProjection_zero]

/-- **The absorbed `K4` source map is the paper's `fourthK4SourceMap` only for
the trivial absorption.**

`Basis26.NormalForm.fourthCoefficientSourceMap_surjective` makes the static
component of the fourth coefficient source onto, so no nonzero absorption is
invisible to the row factor.  Combined with
`sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor_shear` this pins the
input needed by
`MainTheorem.Eq30.abs_signedBatchDiagonal_le_paperRoleAbsoluteSum`: the
`fs`-summed fourth factor produced by *any* absorbing eleven-role translation
is the paper's `fourthK4SourceMap` coefficient iff `T = 0`, i.e. iff
`fourthSourceLiveMap ∘ Sum.inr = 0` — which is exactly
`Basis26.Source.fourthSourceLiveMap_static_eq_zero`, proved unconditionally in
`Eq30/FourthStaticLiveVanishing.lean`.  So no signed aggregate reindex avoids
that input, and none needs to. -/
theorem fourthAbsorbedK4SourceMap_eq_fourthK4SourceMap_iff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (T : (Basis26.FourthRow.StaticIndex data.source.sharedA2
          data.source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → F2)) :
    fourthAbsorbedK4SourceMap data hnormal T =
        data.fourthK4SourceMap hnormal ↔ T = 0 := by
  constructor
  · intro heq
    apply LinearMap.ext
    intro w
    obtain ⟨x, hx⟩ := data.fourthCoefficientSourceMap_surjective hnormal
      (Sum.elim
        (0 : Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → F2) w)
    have hleft : fourthAbsorbedK4SourceMap data hnormal T x = T w := by
      unfold fourthAbsorbedK4SourceMap sumShearProjection
      rw [LinearMap.comp_apply, hx]
      show (fun j => (Sum.elim
            (0 : Basis26.FourthRow.K4Index data.source.sharedA2
              data.source.finePartition → F2) w) (Sum.inl j)) +
          T (fun s => (Sum.elim
            (0 : Basis26.FourthRow.K4Index data.source.sharedA2
              data.source.finePartition → F2) w) (Sum.inr s)) = T w
      show (0 : Basis26.FourthRow.K4Index data.source.sharedA2
            data.source.finePartition → F2) + T w = T w
      rw [zero_add]
    have hright : data.fourthK4SourceMap hnormal x = 0 := by
      unfold Basis26.NormalForm.fourthK4SourceMap
      rw [LinearMap.comp_apply, hx]
      rfl
    rw [← hleft, heq, hright]
    rfl
  · intro h
    subst h
    exact fourthAbsorbedK4SourceMap_zero data hnormal

/-- The absorbed restricted row factor is the complete restricted row factor
read along the graph of the transposed shear. -/
theorem restrictedPaperRowFactor_absorbed_eq_graph
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (T : (Basis26.FourthRow.StaticIndex data.source.sharedA2
          data.source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → F2))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (u : HVertex (Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition) V) :
    MainTheorem.Eq30.restrictedPaperRowFactor data F C
        (fourthAbsorbedK4SourceMap data hnormal T) static u =
      MainTheorem.Eq30.restrictedPaperRowFactor data F C
        (data.fourthCoefficientSourceMap hnormal) static
        (Sum.elim u (tupleLinearMapAction T u)) := by
  classical
  obtain rfl := Subsingleton.elim
    (instDecidableEqSum : DecidableEq
      (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition))
    ‹DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)›
  have hmap :
      tupleLinearMapAction (fourthAbsorbedK4SourceMap data hnormal T) u =
        tupleLinearMapAction (data.fourthCoefficientSourceMap hnormal)
          (Sum.elim u (tupleLinearMapAction T u)) := by
    unfold fourthAbsorbedK4SourceMap
    rw [← tupleLinearMapAction_comp]
    rw [tupleLinearMapAction_sumShearProjection]
  unfold MainTheorem.Eq30.restrictedPaperRowFactor
  rw [hmap]

/-- **The triangular-shear form of the retained fourth-static fold, for the
genuine fourth paper row.**  Summing the complete `K4 ⊕ Static` fourth partial
coefficient along the sheared frequency line gives the `K4` partial coefficient
of the absorbed fourth source map.

At `T = 0` this is
`MainTheorem.Eq30.sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor`.
For `T ≠ 0` the two endpoints genuinely differ, because
`Basis26.NormalForm.fourthCoefficientSourceMap_surjective` makes the static
component of `fourthCoefficientSourceMap` onto. -/
theorem sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor_shear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (T : (Basis26.FourthRow.StaticIndex data.source.sharedA2
          data.source.finePartition → F2) →ₗ[F2]
        (Basis26.FourthRow.K4Index data.source.sharedA2
          data.source.finePartition → F2))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (k : Basis26.FourthRow.K4Index data.source.sharedA2
      data.source.finePartition → V) :
    (∑ fs : Basis26.FourthRow.StaticIndex data.source.sharedA2
        data.source.finePartition → V,
      fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F C
          (data.fourthCoefficientSourceMap hnormal) static)
        (Sum.elim (fun j => k j + dualFrequencyAction T fs j) fs)) =
      fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F C
          (fourthAbsorbedK4SourceMap data hnormal T) static) k := by
  classical
  obtain rfl := Subsingleton.elim
    (instDecidableEqSum : DecidableEq
      (Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition))
    ‹DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)›
  rw [sum_fourierCoeff_sumElim_shear B hB T
    (MainTheorem.Eq30.restrictedPaperRowFactor data F C
      (data.fourthCoefficientSourceMap hnormal) static) k]
  refine congrArg (fun H => fourierCoeff B H k) ?_
  funext u
  exact (restrictedPaperRowFactor_absorbed_eq_graph
    data hnormal F C T static u).symm

end MainTheorem.Eq30

end Grassmann.Pseudorandom
