import Grassmann.HGraph.FourierCoeff
import Grassmann.HGraph.CharacterOrthogonality
import Grassmann.HGraph.FullRowRank

/-!
# Fourier support consequences of conditional mean zero

This file proves the finite Fourier facts behind Lemmas 3.16 and 3.17 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).

* Linear algebra: a linearly dependent frequency tuple can be moved by an invertible coordinate
  change (`coordinateReplacementEquiv`) to one with a zero coordinate, and two independent tuples
  with the same span differ by an invertible coordinate change.
* Lemma 3.16: for a basis-invariant function, the Fourier coefficient of an independent frequency
  tuple depends only on its span (`fourierCoeff_eq_of_span_eq_of_linearIndependent`).
* Lemma 3.17: if the function also has zero conditional mean in every coordinate, the coefficient
  of every dependent tuple vanishes (`fourierCoeff_eq_zero_of_not_linearIndependent`).
* The same statements for injectively indexed finite character expansions, and the consequence
  that such an expansion is an eigenfunction of `HOperator` with eigenvalue `2^(-#ι)`.
-/

noncomputable section

open scoped BigOperators

namespace Grassmann.Pseudorandom
open Probability

/-- The uniform average over a product is the iterated uniform average. -/
theorem _root_.Probability.avg_prod_eq_avg_avg {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (f : A → B → ℝ) :
    avg (fun p : A × B => f p.1 p.2) = avg (fun a : A => avg (fun b : B => f a b)) := by
  classical
  unfold avg
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  rw [Nat.cast_mul]
  field_simp [hA, hB]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  field_simp [hB]

end Grassmann.Pseudorandom

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/-- Finite Fubini for an average over `X`, after identifying `X` with `(Y × Z) × K`. -/
theorem avg_eq_avg_avg_avg_comp_equiv
    {X Y Z K : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
    [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty K]
    (e : X ≃ (Y × Z) × K) (G : X → ℝ) :
    Probability.avg G =
      Probability.avg (fun y : Y =>
        Probability.avg (fun z : Z =>
          Probability.avg (fun k : K => G (e.symm ((y, z), k))))) := by
  calc
    Probability.avg G =
        Probability.avg (fun x : (Y × Z) × K => G (e.symm x)) := by
          convert avg_comp_equiv e (fun x => G (e.symm x)) using 1
          simp
    _ = Probability.avg (fun yz : Y × Z =>
          Probability.avg (fun k : K => G (e.symm (yz, k)))) := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun yz k => G (e.symm (yz, k)))
    _ = Probability.avg (fun y : Y =>
          Probability.avg (fun z : Z =>
            Probability.avg (fun k : K => G (e.symm ((y, z), k))))) := by
          exact Probability.avg_prod_eq_avg_avg
            (f := fun y z => Probability.avg (fun k : K => G (e.symm ((y, z), k))))

/-- Dot product on coefficient vectors over `F₂`. -/
def coeffDot {ι : Type u} [Fintype ι] (c x : ι → F2) : F2 :=
  ∑ k, c k * x k

/-- Dot product with one coordinate omitted. -/
def coeffDotExcept {ι : Type u} [Fintype ι] [DecidableEq ι]
    (i : ι) (c x : ι → F2) : F2 :=
  ∑ k ∈ (Finset.univ : Finset ι) \ {i}, c k * x k

/-- Split the coefficient dot product into one coordinate and the remaining coordinates. -/
theorem coeffDot_eq_coord_add_except {ι : Type u} [Fintype ι] [DecidableEq ι]
    (c x : ι → F2) (i : ι) :
    coeffDot c x = c i * x i + coeffDotExcept i c x := by
  unfold coeffDot coeffDotExcept
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
    (fun k => c k * x k)]

@[simp] theorem coeffDot_piSingle {ι : Type u} [Fintype ι] [DecidableEq ι]
    (c : ι → F2) (i : ι) :
    coeffDot c (Pi.single i (1 : F2)) = c i := by
  unfold coeffDot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · intro hi
    simp at hi

/-- Replacing one coordinate by `coeffDot c` and leaving the rest fixed. -/
def coordinateReplacementMap {ι : Type u} [Fintype ι] [DecidableEq ι]
    (i : ι) (c : ι → F2) : (ι → F2) →ₗ[F2] (ι → F2) where
  toFun x := fun j => if j = i then coeffDot c x else x j
  map_add' x y := by
    ext j
    by_cases hji : j = i
    · simp [hji, coeffDot, mul_add, Finset.sum_add_distrib]
    · simp [hji]
  map_smul' a x := by
    ext j
    by_cases hji : j = i
    · simp [hji, coeffDot, Finset.mul_sum, mul_left_comm]
    · simp [hji]

@[simp] theorem coordinateReplacementMap_apply_self {ι : Type u}
    [Fintype ι] [DecidableEq ι] (i : ι) (c x : ι → F2) :
    coordinateReplacementMap i c x i = coeffDot c x := by
  simp [coordinateReplacementMap]

@[simp] theorem coordinateReplacementMap_apply_ne {ι : Type u}
    [Fintype ι] [DecidableEq ι] (i j : ι) (c x : ι → F2) (hji : j ≠ i) :
    coordinateReplacementMap i c x j = x j := by
  simp [coordinateReplacementMap, hji]

/-- Inverse function for `coordinateReplacementMap` when `c i = 1`. -/
def coordinateReplacementInverse {ι : Type u} [Fintype ι] [DecidableEq ι]
    (i : ι) (c : ι → F2) (x : ι → F2) : ι → F2 :=
  fun j => if j = i then x i + coeffDotExcept i c x else x j

theorem coeffDotExcept_coordinateReplacementMap {ι : Type u}
    [Fintype ι] [DecidableEq ι] (i : ι) (c x : ι → F2) :
    coeffDotExcept i c (coordinateReplacementMap i c x) = coeffDotExcept i c x := by
  unfold coeffDotExcept
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := by
    intro h
    exact (Finset.mem_sdiff.mp hj).2 (by simp [h])
  simp [hji]

theorem coeffDotExcept_coordinateReplacementInverse {ι : Type u}
    [Fintype ι] [DecidableEq ι] (i : ι) (c x : ι → F2) :
    coeffDotExcept i c (coordinateReplacementInverse i c x) = coeffDotExcept i c x := by
  unfold coeffDotExcept coordinateReplacementInverse
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := by
    intro h
    exact (Finset.mem_sdiff.mp hj).2 (by simp [h])
  simp [hji]

theorem coordinateReplacementInverse_left {ι : Type u}
    [Fintype ι] [DecidableEq ι] {i : ι} {c : ι → F2} (hi : c i = 1) :
    Function.LeftInverse (coordinateReplacementInverse i c)
      (coordinateReplacementMap i c) := by
  intro x
  ext j
  by_cases hji : j = i
  · subst j
    simp [coordinateReplacementInverse, coeffDotExcept_coordinateReplacementMap]
    rw [coeffDot_eq_coord_add_except c x i, hi]
    simp [add_assoc, add_self_eq_zero_of_f2]
  · simp [coordinateReplacementInverse, hji]

theorem coeffDot_coordinateReplacementInverse {ι : Type u}
    [Fintype ι] [DecidableEq ι] {i : ι} {c : ι → F2} (hi : c i = 1)
    (x : ι → F2) :
    coeffDot c (coordinateReplacementInverse i c x) = x i := by
  rw [coeffDot_eq_coord_add_except c (coordinateReplacementInverse i c x) i, hi]
  simp [coordinateReplacementInverse, coeffDotExcept_coordinateReplacementInverse,
    add_assoc, add_self_eq_zero_of_f2]

theorem coordinateReplacementInverse_right {ι : Type u}
    [Fintype ι] [DecidableEq ι] {i : ι} {c : ι → F2} (hi : c i = 1) :
    Function.RightInverse (coordinateReplacementInverse i c)
      (coordinateReplacementMap i c) := by
  intro x
  ext j
  by_cases hji : j = i
  · subst j
    simp [coordinateReplacementMap, coeffDot_coordinateReplacementInverse hi]
  · simp [coordinateReplacementMap, coordinateReplacementInverse, hji]

/--
The row operation replacing coordinate `i` by the dot product with `c`.
It is invertible exactly when the coefficient of `i` in `c` is one.
-/
def coordinateReplacementEquiv {ι : Type u} [Fintype ι] [DecidableEq ι]
    (i : ι) (c : ι → F2) (hi : c i = 1) : (ι → F2) ≃ₗ[F2] (ι → F2) :=
  LinearEquiv.mk (coordinateReplacementMap i c) (coordinateReplacementInverse i c)
    (coordinateReplacementInverse_left hi) (coordinateReplacementInverse_right hi)

/-- The replaced coordinate in the dual action is the original dependency combination. -/
theorem dualFrequencyAction_coordinateReplacementEquiv_self {ι : Type u}
    [Fintype ι] [DecidableEq ι] {V : Type v} [AddCommMonoid V] [Module F2 V]
    (T : ι → V) {i : ι} {c : ι → F2} (hi : c i = 1) :
    dualFrequencyAction (coordinateReplacementEquiv i c hi).toLinearMap T i =
      frequencyCombination T c := by
  classical
  unfold dualFrequencyAction frequencyCombination
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hcoord :
      (coordinateReplacementEquiv i c hi).toLinearMap (Pi.single k (1 : F2)) i = c k := by
    simp [coordinateReplacementEquiv, coordinateReplacementMap]
  rw [hcoord]

/--
A nonzero linear dependency among the frequencies can be moved to a zero
coordinate by an invertible coordinate change.

This is the linear-algebra step behind TR18-006 Lemma 3.17.
-/
theorem exists_dualFrequencyAction_eq_zero_of_frequencyCombination_eq_zero
    {ι : Type u} [Fintype ι] [DecidableEq ι] {V : Type v}
    [AddCommMonoid V] [Module F2 V] (T : ι → V) {c : ι → F2}
    (hc_ne : c ≠ 0) (hc : frequencyCombination T c = 0) :
    ∃ (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (i : ι),
      dualFrequencyAction A.toLinearMap T i = 0 := by
  classical
  have hc_exists : ∃ i, c i ≠ 0 := by
    contrapose! hc_ne
    funext i
    exact hc_ne i
  rcases hc_exists with ⟨i, hi_ne⟩
  have hi : c i = 1 := by
    generalize ha : c i = a
    fin_cases a
    · exact False.elim (hi_ne ha)
    · rfl
  refine ⟨coordinateReplacementEquiv i c hi, i, ?_⟩
  rw [dualFrequencyAction_coordinateReplacementEquiv_self T hi, hc]

/-- A linearly dependent finite frequency tuple has a nonzero zero-combination. -/
theorem exists_frequencyCombination_eq_zero_of_not_linearIndependent
    {ι : Type u} [Fintype ι] {V : Type v} [AddCommGroup V] [Module F2 V]
    {T : ι → V} (hdep : ¬ LinearIndependent F2 T) :
    ∃ c : ι → F2, c ≠ 0 ∧ frequencyCombination T c = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨c, hc_sum, hc_nonzero⟩
  refine ⟨c, ?_, ?_⟩
  · intro hc_zero
    rcases hc_nonzero with ⟨i, hi⟩
    exact hi (congr_fun hc_zero i)
  · unfold frequencyCombination
    rw [Fintype.linearCombination_apply]
    exact hc_sum

/--
Dependent frequency tuples can be moved by an invertible coordinate change to
one with a zero coordinate.
-/
theorem exists_dualFrequencyAction_eq_zero_of_not_linearIndependent
    {ι : Type u} [Fintype ι] [DecidableEq ι] {V : Type v}
    [AddCommGroup V] [Module F2 V] {T : ι → V}
    (hdep : ¬ LinearIndependent F2 T) :
    ∃ (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (i : ι),
      dualFrequencyAction A.toLinearMap T i = 0 := by
  rcases exists_frequencyCombination_eq_zero_of_not_linearIndependent (T := T) hdep with
    ⟨c, hc_ne, hc⟩
  exact exists_dualFrequencyAction_eq_zero_of_frequencyCombination_eq_zero T hc_ne hc

@[simp] theorem frequencyCombination_piSingle {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : Type v} [AddCommMonoid V] [Module F2 V] (T : ι → V) (i : ι) :
    frequencyCombination T (Pi.single i (1 : F2)) = T i := by
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · intro hi
    simp at hi

/-- A linearly independent frequency tuple gives an injective coefficient map. -/
theorem frequencyCombination_injective_of_linearIndependent
    {ι : Type u} [Fintype ι] {V : Type v} [AddCommGroup V] [Module F2 V]
    {T : ι → V} (hT : LinearIndependent F2 T) :
    Function.Injective (frequencyCombination T) := by
  intro c d hcd
  have hzero : frequencyCombination T (c - d) = 0 := by
    rw [map_sub, hcd, sub_self]
  have hcoeff :
      ∀ i, (c - d) i = 0 := by
    apply Fintype.linearIndependent_iff.mp hT
    simpa [frequencyCombination, Fintype.linearCombination_apply] using hzero
  funext i
  exact sub_eq_zero.mp (hcoeff i)

/-- The coefficient map of an independent frequency tuple as an equivalence onto its span. -/
def frequencyCombinationEquivSpan {ι : Type u} [Fintype ι] {V : Type v}
    [AddCommGroup V] [Module F2 V] (T : ι → V) (hT : LinearIndependent F2 T) :
    (ι → F2) ≃ₗ[F2] Submodule.span F2 (Set.range T) :=
  (LinearEquiv.ofInjective (frequencyCombination T)
      (frequencyCombination_injective_of_linearIndependent hT)).trans
    (LinearEquiv.ofEq _ _ (range_frequencyCombination T))

@[simp] theorem frequencyCombinationEquivSpan_apply_coe {ι : Type u}
    [Fintype ι] {V : Type v} [AddCommGroup V] [Module F2 V]
    (T : ι → V) (hT : LinearIndependent F2 T) (c : ι → F2) :
    (frequencyCombinationEquivSpan T hT c : V) = frequencyCombination T c := by
  simp [frequencyCombinationEquivSpan]

/--
Two independent frequency tuples with the same span differ by an invertible
source-coordinate change.  The displayed equality says that each `T i` is the
linear combination of the `S` basis with coefficient vector `A e_i`.
-/
theorem exists_frequencyBasisCoordinateChange_of_span_eq_of_linearIndependent
    {ι : Type u} [Fintype ι] [DecidableEq ι] {V : Type v}
    [AddCommGroup V] [Module F2 V] {S T : ι → V}
    (hS : LinearIndependent F2 S) (hT : LinearIndependent F2 T)
    (hspan : Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    ∃ A : (ι → F2) ≃ₗ[F2] (ι → F2),
      ∀ i, frequencyCombination S (A (Pi.single i (1 : F2))) = T i := by
  classical
  let eS := frequencyCombinationEquivSpan S hS
  let eT := frequencyCombinationEquivSpan T hT
  let A : (ι → F2) ≃ₗ[F2] (ι → F2) :=
    eT.trans ((LinearEquiv.ofEq _ _ hspan.symm).trans eS.symm)
  refine ⟨A, ?_⟩
  intro i
  change (eS (A (Pi.single i (1 : F2))) : V) = T i
  dsimp [A, eS, eT]
  simp

/-- Transpose of a coefficient-space linear map, in the standard coordinate basis. -/
def coeffLinearMapTranspose {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : (ι → F2) →ₗ[F2] (ι → F2)) : (ι → F2) →ₗ[F2] (ι → F2) where
  toFun x := fun k => ∑ i, x i * A (Pi.single k (1 : F2)) i
  map_add' x y := by
    ext k
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    ext k
    simp [Finset.mul_sum, mul_assoc]

@[simp] theorem coeffLinearMapTranspose_piSingle {ι : Type u}
    [Fintype ι] [DecidableEq ι] (A : (ι → F2) →ₗ[F2] (ι → F2)) (i k : ι) :
    coeffLinearMapTranspose A (Pi.single i (1 : F2)) k = A (Pi.single k (1 : F2)) i := by
  unfold coeffLinearMapTranspose
  change (∑ j, (Pi.single i (1 : F2) : ι → F2) j * A (Pi.single k (1 : F2)) j) =
    A (Pi.single k (1 : F2)) i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · intro hi
    simp at hi

/-- Linear maps on finite coordinate spaces are determined by the standard basis. -/
theorem linearMap_ext_piSingle {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A B : (ι → F2) →ₗ[F2] (ι → F2)}
    (h : ∀ i, A (Pi.single i (1 : F2)) = B (Pi.single i (1 : F2))) :
    A = B := by
  apply LinearMap.ext
  intro x
  calc
    A x = A (∑ i, x i • Pi.single i (1 : F2)) := by
      rw [piSingleExpansion x]
    _ = ∑ i, x i • A (Pi.single i (1 : F2)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
    _ = ∑ i, x i • B (Pi.single i (1 : F2)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h i]
    _ = B (∑ i, x i • Pi.single i (1 : F2)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
    _ = B x := by
      rw [piSingleExpansion x]

@[simp] theorem coeffLinearMapTranspose_id {ι : Type u} [Fintype ι] [DecidableEq ι] :
    coeffLinearMapTranspose (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) =
      (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
  apply linearMap_ext_piSingle
  intro i
  ext k
  rw [coeffLinearMapTranspose_piSingle]
  by_cases hki : k = i
  · subst k
    simp
  · change (Pi.single k (1 : F2) : ι → F2) i =
      (Pi.single i (1 : F2) : ι → F2) k
    rw [Pi.single_eq_of_ne hki]
    rw [Pi.single_eq_of_ne (Ne.symm hki)]

theorem coeffLinearMapTranspose_comp {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A B : (ι → F2) →ₗ[F2] (ι → F2)) :
    coeffLinearMapTranspose (A.comp B) =
      (coeffLinearMapTranspose B).comp (coeffLinearMapTranspose A) := by
  apply linearMap_ext_piSingle
  intro i
  ext k
  have hright :
      (coeffLinearMapTranspose B).comp (coeffLinearMapTranspose A)
          (Pi.single i (1 : F2)) k =
        ∑ j, A (Pi.single j (1 : F2)) i * B (Pi.single k (1 : F2)) j := by
    unfold coeffLinearMapTranspose
    apply Finset.sum_congr rfl
    intro j _
    change (∑ l, (Pi.single i (1 : F2) : ι → F2) l *
        A (Pi.single j (1 : F2)) l) * B (Pi.single k (1 : F2)) j =
      A (Pi.single j (1 : F2)) i * B (Pi.single k (1 : F2)) j
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      rw [Pi.single_eq_of_ne hli]
      simp
    · intro hi
      simp at hi
  calc
    coeffLinearMapTranspose (A.comp B) (Pi.single i (1 : F2)) k
        = A (B (Pi.single k (1 : F2))) i := by
          simp [LinearMap.comp_apply]
    _ = A (∑ j, (B (Pi.single k (1 : F2))) j • Pi.single j (1 : F2)) i := by
          rw [piSingleExpansion (B (Pi.single k (1 : F2)))]
    _ = (∑ j, (B (Pi.single k (1 : F2))) j • A (Pi.single j (1 : F2))) i := by
          have hmap :
              A (∑ j, (B (Pi.single k (1 : F2))) j • Pi.single j (1 : F2)) =
                ∑ j, (B (Pi.single k (1 : F2))) j • A (Pi.single j (1 : F2)) := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [map_smul]
          exact congrArg (fun f : ι → F2 => f i) hmap
    _ = ∑ j, A (Pi.single j (1 : F2)) i * B (Pi.single k (1 : F2)) j := by
          simp [mul_comm]
    _ = (coeffLinearMapTranspose B).comp (coeffLinearMapTranspose A)
          (Pi.single i (1 : F2)) k := by
          rw [hright]

/-- Transpose sends linear equivalences to linear equivalences. -/
def coeffLinearEquivTranspose {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) : (ι → F2) ≃ₗ[F2] (ι → F2) :=
  LinearEquiv.mk (coeffLinearMapTranspose A.toLinearMap)
    (coeffLinearMapTranspose A.symm.toLinearMap)
    (by
      intro x
      change (coeffLinearMapTranspose A.symm.toLinearMap).comp
          (coeffLinearMapTranspose A.toLinearMap) x = x
      rw [← coeffLinearMapTranspose_comp A.toLinearMap A.symm.toLinearMap]
      have hcomp : A.toLinearMap.comp A.symm.toLinearMap =
          (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
        ext y i
        simp
      rw [hcomp, coeffLinearMapTranspose_id]
      rfl)
    (by
      intro x
      change (coeffLinearMapTranspose A.toLinearMap).comp
          (coeffLinearMapTranspose A.symm.toLinearMap) x = x
      rw [← coeffLinearMapTranspose_comp A.symm.toLinearMap A.toLinearMap]
      have hcomp : A.symm.toLinearMap.comp A.toLinearMap =
          (LinearMap.id : (ι → F2) →ₗ[F2] (ι → F2)) := by
        ext y i
        simp
      rw [hcomp, coeffLinearMapTranspose_id]
      rfl)

@[simp] theorem coeffLinearEquivTranspose_piSingle {ι : Type u}
    [Fintype ι] [DecidableEq ι] (A : (ι → F2) ≃ₗ[F2] (ι → F2)) (i k : ι) :
    coeffLinearEquivTranspose A (Pi.single i (1 : F2)) k = A (Pi.single k (1 : F2)) i := by
  simp [coeffLinearEquivTranspose]

/--
Two independent frequency tuples with the same span differ by an invertible
coordinate change in the dual action.
-/
theorem exists_dualFrequencyAction_eq_of_span_eq_of_linearIndependent
    {ι : Type u} [Fintype ι] [DecidableEq ι] {V : Type v}
    [AddCommGroup V] [Module F2 V] {S T : ι → V}
    (hS : LinearIndependent F2 S) (hT : LinearIndependent F2 T)
    (hspan : Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    ∃ A : (ι → F2) ≃ₗ[F2] (ι → F2),
      dualFrequencyAction A.toLinearMap S = T := by
  classical
  rcases exists_frequencyBasisCoordinateChange_of_span_eq_of_linearIndependent hS hT hspan with
    ⟨A, hA⟩
  refine ⟨coeffLinearEquivTranspose A, ?_⟩
  ext i
  unfold dualFrequencyAction
  calc
    (∑ k, (coeffLinearEquivTranspose A (Pi.single k (1 : F2)) i) • S k)
        = ∑ k, (A (Pi.single i (1 : F2)) k) • S k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [coeffLinearEquivTranspose_piSingle]
    _ = T i := by
          rw [← hA i]
          unfold frequencyCombination
          rw [Fintype.linearCombination_apply]

/--
TR18-006 Lemma 3.16 in support form: for basis-invariant functions, Fourier
coefficients of independent frequency tuples depend only on the span.
-/
theorem fourierCoeff_eq_of_span_eq_of_linearIndependent
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex ι V → ℝ} (hF : BasisInvariant F)
    {S T : ι → V} (hS : LinearIndependent F2 S) (hT : LinearIndependent F2 T)
    (hspan : Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    fourierCoeff B F S = fourierCoeff B F T := by
  rcases exists_dualFrequencyAction_eq_of_span_eq_of_linearIndependent hS hT hspan with
    ⟨A, hA⟩
  calc
    fourierCoeff B F S =
        fourierCoeff B F (dualFrequencyAction A.toLinearMap S) :=
          fourierCoeff_eq_dualFrequencyAction B hF A S
    _ = fourierCoeff B F T := by
          rw [hA]

/--
If a tuple function has zero conditional mean in coordinate `i`, then every
Fourier coefficient whose `i`th frequency is zero vanishes.

This is the averaging step of TR18-006 Lemma 3.17, applied after basis-invariance
has moved a linear dependence to a zero coordinate.
-/
theorem fourierCoeff_eq_zero_of_zero_coordinate_conditional_avg_zero
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex ι V → ℝ) (T : ι → V) {i : ι} (hi : T i = 0)
    (hmean : ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V => F ((hVertexSplitEquiv (V := V) i).symm (v, r))) = 0) :
    fourierCoeff B F T = 0 := by
  classical
  let Rest := HVertex {j // j ≠ i} V
  have : Nonempty V := ⟨0⟩
  have : Nonempty Rest := ⟨fun _ => 0⟩
  let restFactor : Rest → ℝ := fun r =>
    ∏ j : {j // j ≠ i}, walsh B (T j.1) (r j)
  have hchar : ∀ p : V × Rest,
      hCharacter B T ((hVertexSplitEquiv (V := V) i).symm p) = restFactor p.2 := by
    intro p
    unfold hCharacter restFactor
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i (fun j =>
      walsh B (T j) (((hVertexSplitEquiv (V := V) i).symm p) j))]
    · rw [hi]
      rw [show walsh B 0 (((hVertexSplitEquiv (V := V) i).symm p) i) = 1 by
        simp [walsh]]
      rw [one_mul]
      rw [Finset.prod_subtype
        (s := Finset.univ \ {i}) (p := fun x => x ≠ i)
        (f := fun j => walsh B (T j) (((hVertexSplitEquiv (V := V) i).symm p) j))
        (h := by
          intro x
          simp)]
      apply Finset.prod_congr rfl
      intro j _hj
      have hji : j.1 ≠ i := j.2
      simp [hji]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  unfold fourierCoeff
  have hsplit := avg_comp_equiv (hVertexSplitEquiv (V := V) i).symm
    (fun x : HVertex ι V => F x * hCharacter B T x)
  rw [← hsplit]
  calc
    Probability.avg (fun p : V × Rest =>
        F ((hVertexSplitEquiv (V := V) i).symm p) *
          hCharacter B T ((hVertexSplitEquiv (V := V) i).symm p))
        = Probability.avg (fun p : V × Rest =>
            F ((hVertexSplitEquiv (V := V) i).symm p) * restFactor p.2) := by
          apply Probability.avg_eq_of_const
          intro p
          rw [hchar p]
    _ = Probability.avg (fun v : V =>
          Probability.avg (fun r : Rest =>
            F ((hVertexSplitEquiv (V := V) i).symm (v, r)) * restFactor r)) := by
          change Probability.avg (fun p : V × Rest =>
              (fun v : V => fun r : Rest =>
                F ((hVertexSplitEquiv (V := V) i).symm (v, r)) * restFactor r)
                p.1 p.2) =
            Probability.avg (fun v : V =>
              Probability.avg (fun r : Rest =>
                F ((hVertexSplitEquiv (V := V) i).symm (v, r)) * restFactor r))
          exact Probability.avg_prod_eq_avg_avg
            (fun v : V => fun r : Rest =>
              F ((hVertexSplitEquiv (V := V) i).symm (v, r)) * restFactor r)
    _ = Probability.avg (fun r : Rest =>
          Probability.avg (fun v : V =>
            F ((hVertexSplitEquiv (V := V) i).symm (v, r)) * restFactor r)) := by
          exact Probability.avg_avg_comm
            (fun v : V => fun r : Rest =>
              F ((hVertexSplitEquiv (V := V) i).symm (v, r)) * restFactor r)
    _ = Probability.avg (fun _ : Rest => 0) := by
          apply Probability.avg_eq_of_const
          intro r
          calc
            Probability.avg (fun v : V =>
                F ((hVertexSplitEquiv (V := V) i).symm (v, r)) * restFactor r)
                = Probability.avg (fun v : V =>
                    restFactor r * F ((hVertexSplitEquiv (V := V) i).symm (v, r))) := by
                  apply Probability.avg_eq_of_const
                  intro v
                  ring
            _ = restFactor r *
                Probability.avg (fun v : V =>
                  F ((hVertexSplitEquiv (V := V) i).symm (v, r))) := by
                  rw [Probability.avg_mul_left]
            _ = 0 := by
                  rw [hmean r]
                  ring
    _ = 0 := by
          simp [Probability.avg]

/--
Basis-invariant form of the zero-coordinate support lemma: if an invertible
coordinate change moves a frequency tuple to one with a zero coordinate, the same
conditional mean-zero hypothesis kills the original Fourier coefficient.
-/
theorem fourierCoeff_eq_zero_of_dual_zero_coordinate_conditional_avg_zero
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex ι V → ℝ} (hF : BasisInvariant F) (T : ι → V)
    (A : (ι → F2) ≃ₗ[F2] (ι → F2)) {i : ι}
    (hi : dualFrequencyAction A.toLinearMap T i = 0)
    (hmean : ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V => F ((hVertexSplitEquiv (V := V) i).symm (v, r))) = 0) :
    fourierCoeff B F T = 0 := by
  rw [fourierCoeff_eq_dualFrequencyAction B hF A T]
  exact fourierCoeff_eq_zero_of_zero_coordinate_conditional_avg_zero B F
    (dualFrequencyAction A.toLinearMap T) hi hmean

/--
Explicit-dependency form of TR18-006 Lemma 3.17: a nonzero dependency among the
frequencies forces the corresponding Fourier coefficient to vanish, provided the
function has zero conditional mean in every coordinate.
-/
theorem fourierCoeff_eq_zero_of_frequencyCombination_eq_zero
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex ι V → ℝ} (hF : BasisInvariant F) (T : ι → V)
    {c : ι → F2} (hc_ne : c ≠ 0) (hc : frequencyCombination T c = 0)
    (hmean : ∀ i : ι, ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V => F ((hVertexSplitEquiv (V := V) i).symm (v, r))) = 0) :
    fourierCoeff B F T = 0 := by
  rcases exists_dualFrequencyAction_eq_zero_of_frequencyCombination_eq_zero T hc_ne hc with
    ⟨A, i, hi⟩
  exact fourierCoeff_eq_zero_of_dual_zero_coordinate_conditional_avg_zero B hF T A hi
    (hmean i)

/--
TR18-006 Lemma 3.17 in support form: if the frequency tuple is linearly
dependent, then its Fourier coefficient vanishes for any basis-invariant function
with zero conditional mean in every coordinate.
-/
theorem fourierCoeff_eq_zero_of_not_linearIndependent
    {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex ι V → ℝ} (hF : BasisInvariant F) (T : ι → V)
    (hdep : ¬ LinearIndependent F2 T)
    (hmean : ∀ i : ι, ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V => F ((hVertexSplitEquiv (V := V) i).symm (v, r))) = 0) :
    fourierCoeff B F T = 0 := by
  rcases exists_frequencyCombination_eq_zero_of_not_linearIndependent (T := T) hdep with
    ⟨c, hc_ne, hc⟩
  exact fourierCoeff_eq_zero_of_frequencyCombination_eq_zero B hF T hc_ne hc hmean

/--
Fourier coefficients of a finite character combination are the sum of the
coefficients on matching frequencies.
-/
theorem fourierCoeff_hCharacterCombination {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (S : ι → V) :
    fourierCoeff B (hCharacterCombination B coeff T) S =
      ∑ s : σ, coeff s * (if T s = S then 1 else 0) := by
  classical
  unfold fourierCoeff
  calc
    Probability.avg (fun x : HVertex ι V =>
        hCharacterCombination B coeff T x * hCharacter B S x)
        = Probability.avg (fun x : HVertex ι V =>
            hCharacterCombination B coeff T x *
              hCharacterCombination B (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => S) x) := by
          apply Probability.avg_eq_of_const
          intro x
          congr 1
          unfold hCharacterCombination
          simp
    _ = ∑ p : σ × Unit, coeff p.1 * (fun _ : Unit => (1 : ℝ)) p.2 *
          (if T p.1 = (fun _ : Unit => S) p.2 then 1 else 0) :=
          avg_hCharacterCombination_mul B hB coeff (fun _ : Unit => (1 : ℝ)) T
            (fun _ : Unit => S)
    _ = ∑ s : σ, coeff s * (if T s = S then 1 else 0) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro s _
          simp

/-- A finite character combination has no coefficient at a missing frequency. -/
theorem fourierCoeff_hCharacterCombination_eq_zero_of_ne {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (S : ι → V) (hdis : ∀ s, T s ≠ S) :
    fourierCoeff B (hCharacterCombination B coeff T) S = 0 := by
  rw [fourierCoeff_hCharacterCombination B hB coeff T S]
  apply Finset.sum_eq_zero
  intro s _
  rw [ite_eq_right (hdis s)]
  ring

/-- With injective support, the Fourier coefficient at a retained frequency is its coefficient. -/
theorem fourierCoeff_hCharacterCombination_of_injective {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (hT : Function.Injective T) (s : σ) :
    fourierCoeff B (hCharacterCombination B coeff T) (T s) = coeff s := by
  rw [fourierCoeff_hCharacterCombination B hB coeff T (T s)]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [ite_eq_right]
    · ring
    · intro ht
      exact hts (hT ht)
  · intro hs
    simp at hs

/--
Finite-support form of TR18-006 Lemma 3.16: in an injectively indexed finite
character expansion of a basis-invariant function, coefficients of independent
frequency tuples depend only on their span.
-/
theorem hCharacterCombination_coeff_eq_of_span_eq_of_linearIndependent {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (hcomb : BasisInvariant (hCharacterCombination B coeff T))
    (hT : Function.Injective T) {s t : σ}
    (hs : LinearIndependent F2 (T s)) (ht : LinearIndependent F2 (T t))
    (hspan : Submodule.span F2 (Set.range (T s)) =
      Submodule.span F2 (Set.range (T t))) :
    coeff s = coeff t := by
  have hfourier :=
    fourierCoeff_eq_of_span_eq_of_linearIndependent B hcomb hs ht hspan
  rw [fourierCoeff_hCharacterCombination_of_injective B hB coeff T hT s] at hfourier
  rw [fourierCoeff_hCharacterCombination_of_injective B hB coeff T hT t] at hfourier
  exact hfourier

/--
Finite-support form of TR18-006 Lemma 3.17: in an injectively indexed finite
character expansion of a basis-invariant, coordinate-mean-zero function, every
dependent retained frequency has zero coefficient.
-/
theorem hCharacterCombination_coeff_eq_zero_of_not_linearIndependent {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (hcomb : BasisInvariant (hCharacterCombination B coeff T))
    (hT : Function.Injective T) (s : σ) (hdep : ¬ LinearIndependent F2 (T s))
    (hmean : ∀ i : ι, ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V =>
        hCharacterCombination B coeff T ((hVertexSplitEquiv (V := V) i).symm (v, r))) =
          0) :
    coeff s = 0 := by
  have hzero :=
    fourierCoeff_eq_zero_of_not_linearIndependent B hcomb (T s) hdep hmean
  rw [fourierCoeff_hCharacterCombination_of_injective B hB coeff T hT s] at hzero
  exact hzero

/--
Contrapositive support form: every nonzero coefficient in such a finite expansion
is supported on a linearly independent frequency tuple.
-/
theorem linearIndependent_of_hCharacterCombination_coeff_ne_zero {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (hcomb : BasisInvariant (hCharacterCombination B coeff T))
    (hT : Function.Injective T) (s : σ)
    (hmean : ∀ i : ι, ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V =>
        hCharacterCombination B coeff T ((hVertexSplitEquiv (V := V) i).symm (v, r))) =
          0)
    (hs : coeff s ≠ 0) :
    LinearIndependent F2 (T s) := by
  by_contra hdep
  exact hs (hCharacterCombination_coeff_eq_zero_of_not_linearIndependent
    B hB coeff T hcomb hT s hdep hmean)

/--
For an injective finite expansion satisfying the Lemma 3.17 mean-zero
hypothesis, nonzero coefficients depend only on the span of their frequency
tuples.
-/
theorem hCharacterCombination_coeff_eq_of_span_eq_of_coeff_ne_zero {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (hcomb : BasisInvariant (hCharacterCombination B coeff T))
    (hT : Function.Injective T)
    (hmean : ∀ i : ι, ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V =>
        hCharacterCombination B coeff T ((hVertexSplitEquiv (V := V) i).symm (v, r))) =
          0)
    {s t : σ} (hs_ne : coeff s ≠ 0) (ht_ne : coeff t ≠ 0)
    (hspan : Submodule.span F2 (Set.range (T s)) =
      Submodule.span F2 (Set.range (T t))) :
    coeff s = coeff t := by
  have hs_li :=
    linearIndependent_of_hCharacterCombination_coeff_ne_zero
      B hB coeff T hcomb hT s hmean hs_ne
  have ht_li :=
    linearIndependent_of_hCharacterCombination_coeff_ne_zero
      B hB coeff T hcomb hT t hmean ht_ne
  exact hCharacterCombination_coeff_eq_of_span_eq_of_linearIndependent
    B hB coeff T hcomb hT hs_li ht_li hspan

/--
Level consequence of Lemma 3.17: an injectively indexed finite character expansion that is
basis-invariant and has zero conditional mean in every coordinate is an eigenfunction of
`HOperator` with eigenvalue `2^(-#ι)`.
-/
theorem HOperator_hCharacterCombination_of_basisInvariant_mean_zero {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (hcomb : BasisInvariant (hCharacterCombination B coeff T))
    (hT : Function.Injective T)
    (hmean : ∀ i : ι, ∀ r : HVertex {j // j ≠ i} V,
      Probability.avg (fun v : V =>
        hCharacterCombination B coeff T ((hVertexSplitEquiv (V := V) i).symm (v, r))) =
          0) :
    HOperator (hCharacterCombination B coeff T) =
      fun x => ((2 : ℝ) ^ Fintype.card ι)⁻¹ * hCharacterCombination B coeff T x := by
  exact HOperator_hCharacterCombination_level_of_coeff_ne_zero B hB coeff T
    (Fintype.card ι) (fun s hs =>
      frequencyRank_eq_card_of_linearIndependent
        (linearIndependent_of_hCharacterCombination_coeff_ne_zero
          B hB coeff T hcomb hT s hmean hs))

end Grassmann.Pseudorandom
