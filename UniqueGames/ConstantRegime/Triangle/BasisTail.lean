import UniqueGames.ConstantRegime.Triangle.LocalCodebook
import UniqueGames.ConstantRegime.Pinning.RankOne.BilinearRankCard
import UniqueGames.ConstantRegime.Pinning.TailForcing.TwoFactor
import UniqueGames.LongCode.CosetRounding
import UniqueGames.ConstantRegime.Pinning.RankOne.PureBiasBounds
import Slice.BlockBump.AvgMinTail

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# UniqueGames.ConstantRegime.Triangle.BasisTail

Concrete basis-tail codebook lemmas for the explicit `d = 4` local model.

This file keeps the stable part of the old `Core2` attempt:

* concrete basis-tail generators `q_i ⊗ e_{u_i,v_i}`;
* exact slice-map support formulas;
* the singleton kill probability `= 1/2`;
* the singleton raw pure eigenvalue `= 3/4`.

The more ambitious multi-generator spectral-gap route was superseded by the concrete statements
formalized here and in the later pinning modules.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators
open Submodule

noncomputable section

section ConcreteCodebook

variable {m n2 n3 n4 : ℕ}

local instance instAddCommGroupTensorHead :
    AddCommGroup (Tensor [n2]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n2])

local instance instModuleTensorHead :
    Module F2 (Tensor [n2]) :=
  UniqueGames.instModuleTensor (dims := [n2])

local instance instFintypeTensorHead :
    Fintype (Tensor [n2]) :=
  UniqueGames.instFintypeTensor (dims := [n2])

local instance instDecidableEqTensorHead :
    DecidableEq (Tensor [n2]) :=
  UniqueGames.instDecidableEqTensor (dims := [n2])

local instance instAddCommGroupTensorTail :
    AddCommGroup (Tensor [n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n3, n4])

local instance instModuleTensorTail :
    Module F2 (Tensor [n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n3, n4])

local instance instFintypeTensorTail :
    Fintype (Tensor [n3, n4]) :=
  UniqueGames.instFintypeTensor (dims := [n3, n4])

local instance instDecidableEqTensorTail :
    DecidableEq (Tensor [n3, n4]) :=
  UniqueGames.instDecidableEqTensor (dims := [n3, n4])

local instance instAddCommGroupTensorCode :
    AddCommGroup (Tensor [n2, n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])

local instance instModuleTensorCode :
    Module F2 (Tensor [n2, n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n2, n3, n4])

local instance instFintypeTensorCode :
    Fintype (Tensor [n2, n3, n4]) :=
  UniqueGames.instFintypeTensor (dims := [n2, n3, n4])

local instance instDecidableEqTensorCode :
    DecidableEq (Tensor [n2, n3, n4]) :=
  UniqueGames.instDecidableEqTensor (dims := [n2, n3, n4])

local instance instFiniteDimensionalTensorHead :
    @FiniteDimensional F2 (Tensor [n2]) inferInstance instAddCommGroupTensorHead
      instModuleTensorHead := by
  delta Tensor
  infer_instance

local instance instFiniteDimensionalTensorTail :
    @FiniteDimensional F2 (Tensor [n3, n4]) inferInstance instAddCommGroupTensorTail
      instModuleTensorTail := by
  delta Tensor
  infer_instance

local instance instFiniteDimensionalTensorCode :
    @FiniteDimensional F2 (Tensor [n2, n3, n4]) inferInstance instAddCommGroupTensorCode
      instModuleTensorCode := by
  delta Tensor
  infer_instance

/-- The span of the active head vectors in a selected codeword. -/
def activeHeadSpan
    (q : Fin m → Tensor [n2]) (S : Finset (Fin m)) :
    Submodule F2 (Tensor [n2]) :=
  Submodule.span F2 (Set.range fun i : S => q i.1)

/-- The canonical coordinate of the empty tensor-index product. -/
@[simp] def emptyTensorIndex : Idx [] := PUnit.unit

/-- The canonical coordinate of a two-factor tensor-index product. -/
abbrev tailTensorIndex {n₃ n₄ : ℕ} (j : Fin n₃) (k : Fin n₄) :
    Idx [n₃, n₄] :=
  (j, (k, PUnit.unit))

/-- The concrete tail basis tensor at coordinate `(u i, v i)`. -/
def codeTail (u : Fin m → Fin n3) (v : Fin m → Fin n4) (i : Fin m) :
    Tensor [n3, n4] :=
  basisTensor (tailTensorIndex (u i) (v i))

/-- The concrete separated generator `q_i ⊗ e_{u_i,v_i}`. -/
def codeGenerator
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4) :
    Fin m → Tensor [n2, n3, n4] :=
  fun i => tensorConcat [n2] [n3, n4] (q i) (codeTail u v i)

/-- A selected codeword is the sum of generators over a finite support set. -/
def selectedCodeword
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m)) : Tensor [n2, n3, n4] :=
  Finset.sum S fun i => codeGenerator q u v i

/-- The raw pure-step eigenvalue, written as an average of tail pure biases. -/
def rawPureEigenvalue (s : Tensor [n2, n3, n4]) : ℝ :=
  avg fun p : Tensor [n2] =>
    pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s)

@[simp] lemma selectedCodeword_singleton
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (i : Fin m) :
    selectedCodeword q u v ({i} : Finset (Fin m)) = codeGenerator q u v i := by
  simp [selectedCodeword]

@[simp] lemma codeTail_apply_self
    (u : Fin m → Fin n3) (v : Fin m → Fin n4) (i : Fin m) :
    codeTail u v i (tailTensorIndex (u i) (v i)) = 1 := by
  simp [codeTail]

lemma codeTail_apply_other
    (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (hcoord : Function.Injective fun i : Fin m => (u i, v i))
    {i j : Fin m} (hij : j ≠ i) :
    codeTail u v j (tailTensorIndex (u i) (v i)) = 0 := by
  rw [codeTail, basisTensor_apply]
  refine ite_eq_right ?_
  intro h
  apply hij
  apply hcoord
  simpa using (congrArg (fun x : Idx [n3, n4] => (x.1, x.2.1)) h).symm

lemma codeTail_ne_zero
    (u : Fin m → Fin n3) (v : Fin m → Fin n4) (i : Fin m) :
    codeTail u v i ≠ 0 := by
  simp [codeTail]

theorem linearIndependent_codeTail
    (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (hcoord : Function.Injective fun i : Fin m => (u i, v i)) :
    LinearIndependent F2 (codeTail u v) := by
  let coord : Fin m → Idx [n3, n4] :=
    fun i => tailTensorIndex (u i) (v i)
  have hBasis :
      LinearIndependent F2 (fun q : Idx [n3, n4] => basisTensor q) := by
    let e :
        (fun q : Idx [n3, n4] => basisTensor q)
          =
        (fun q : Idx [n3, n4] => (Pi.basisFun F2 (Idx [n3, n4]) q : Tensor [n3, n4])) := by
      funext q
      ext q'
      by_cases h : q' = q
      · subst h
        simp [basisTensor, Pi.basisFun]
      · simp [basisTensor, Pi.basisFun, h]
    rw [e]
    exact (Pi.basisFun F2 (Idx [n3, n4])).linearIndependent
  have hEq : codeTail u v = fun i : Fin m => basisTensor (coord i) := by
    funext i
    rfl
  rw [hEq]
  exact hBasis.comp coord (by
    intro i j hij
    apply hcoord
    simpa using congrArg (fun x : Idx [n3, n4] => (x.1, x.2.1)) hij)

lemma sliceMap_selectedCodeword_eq_sum
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m)) (p : Tensor [n2]) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S)
      =
    Finset.sum S fun i => (tensorPairingDims [n2] (q i) p) • codeTail u v i := by
  simp [selectedCodeword, codeGenerator, coreSliceMap_tensorConcat_eq_smul]

lemma sliceMap_selectedCodeword_eq_zero_iff
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m))
    (hcoord : Function.Injective fun i : Fin m => (u i, v i))
    (p : Tensor [n2]) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S) = 0
      ↔
    ∀ i ∈ S, tensorPairingDims [n2] (q i) p = 0 := by
  constructor
  · intro hs i hi
    have hval := congrFun hs (tailTensorIndex (u i) (v i))
    rw [sliceMap_selectedCodeword_eq_sum] at hval
    simp only [Finset.sum_apply] at hval
    have hmain :
        (Finset.sum S fun j => ((tensorPairingDims [n2] (q j) p) • codeTail u v j)
            (tailTensorIndex (u i) (v i)))
          =
        tensorPairingDims [n2] (q i) p := by
      rw [Finset.sum_eq_single i]
      · simp [codeTail_apply_self]
      · intro j hj hji
        have htail :
            codeTail u v j (tailTensorIndex (u i) (v i)) = 0 :=
          codeTail_apply_other (u := u) (v := v) hcoord hji
        rw [Pi.smul_apply, htail, smul_zero]
      · intro hnot
        exact (hnot hi).elim
    rw [hmain] at hval
    exact hval
  · intro hs
    ext idx
    rw [sliceMap_selectedCodeword_eq_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro i hi
    simp [hs i hi]

lemma codeGenerator_ne_zero
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    {i : Fin m} (hqi : q i ≠ 0) :
    codeGenerator q u v i ≠ 0 := by
  exact tensorConcat_ne_zero_of_ne_zero hqi (codeTail_ne_zero u v i)

@[simp] lemma sliceMap_codeGenerator_eq_zero_iff_pairing_zero
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (i : Fin m) (p : Tensor [n2]) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (codeGenerator q u v i) = 0
      ↔
    tensorPairingDims [n2] (q i) p = 0 := by
  constructor
  · intro hs
    by_cases hp : tensorPairingDims [n2] (q i) p = 0
    · exact hp
    · have hp1 : tensorPairingDims [n2] (q i) p = 1 := by
        rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] (q i) p) with h0 | h1
        · exact (hp h0).elim
        · exact h1
      rw [codeGenerator, coreSliceMap_tensorConcat_eq_tail_of_pairing_one
        (p := p) (q := q i) (t := codeTail u v i) hp1] at hs
      exact False.elim ((codeTail_ne_zero u v i) hs)
  · intro hp
    rw [codeGenerator, coreSliceMap_tensorConcat_eq_zero_of_pairing_zero
      (p := p) (q := q i) (t := codeTail u v i) hp]

lemma activeHeadSpan_mem_orthogonal_iff
    (q : Fin m → Tensor [n2]) (S : Finset (Fin m)) (p : Tensor [n2]) :
    p ∈ (dotPairing (ι := Idx [n2])).orthogonal (activeHeadSpan q S)
      ↔
    ∀ i ∈ S, tensorPairingDims [n2] (q i) p = 0 := by
  constructor
  · intro hp i hi
    have hqi : q i ∈ activeHeadSpan q S := by
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hp' := hp (q i) hqi
    change dot (ι := Idx [n2]) (q i) p = 0
    exact hp'
  · intro hp
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    change dotPairing (ι := Idx [n2]) x p = 0
    refine @Submodule.span_induction F2 (Tensor [n2]) _ _ _ (Set.range fun i : S => q i.1)
      (fun y _ => dotPairing (ι := Idx [n2]) y p = 0) ?_ ?_ ?_ ?_ x hx
    · intro y hy
      rcases hy with ⟨i, rfl⟩
      change dot (ι := Idx [n2]) (q i.1) p = 0
      exact hp i.1 i.2
    · simp
    · intro x' y' _ _ hx' hy'
      simp [hx', hy']
    · intro a x' _ hx'
      rcases zmod2_eq_zero_or_one a with h0 | h1
      · simp [h0]
      · simp [h1, hx']

lemma avg_indicator_eq_card_subspace_div
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    (W : Submodule F2 V) [DecidablePred fun x : V => x ∈ W] :
    avg (fun x : V => if x ∈ W then (1 : ℝ) else 0)
      =
    (Nat.card W : ℝ) / (Fintype.card V : ℝ) := by
  let : Fintype W := Fintype.ofFinite W
  have hfilter :
      (Finset.univ.filter fun x : V => x ∈ W) = (W : Set V).toFinset := by
    ext x
    simp
  simpa [hfilter, Boolean.avg, Nat.card_eq_fintype_card, Set.toFinset_card] using
    (Probability.avg_dite_indicator (α := V) (fun x : V => x ∈ W))

lemma card_orthogonal_eq_pow_finrank_sub
    {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : LinearMap.BilinForm F2 V) (hNondeg : B.Nondegenerate)
    (W : Submodule F2 V) :
    Nat.card (B.orthogonal W) =
      2 ^ (Module.finrank F2 V - Module.finrank F2 W) := by
  have hfin :
      Module.finrank F2 (B.orthogonal W) =
        Module.finrank F2 V - Module.finrank F2 W :=
    LinearMap.BilinForm.finrank_orthogonal (B := B) hNondeg W
  rw [Module.natCard_eq_pow_finrank (K := F2) (V := B.orthogonal W)]
  simp [hfin]

lemma avg_indicator_orthogonal_eq_pow_neg_finrank
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    [FiniteDimensional F2 V]
    (B : LinearMap.BilinForm F2 V) (hNondeg : B.Nondegenerate)
    (W : Submodule F2 V)
    [DecidablePred fun x : V => x ∈ B.orthogonal W] :
    avg (fun x : V => if x ∈ B.orthogonal W then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ Module.finrank F2 W := by
  rw [avg_indicator_eq_card_subspace_div (W := B.orthogonal W)]
  rw [card_orthogonal_eq_pow_finrank_sub (B := B) hNondeg (W := W)]
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := F2) (V := V)]
  norm_num
  have hle : Module.finrank F2 W ≤ Module.finrank F2 V :=
    Submodule.finrank_le W
  have hpow :
      (2 : ℝ) ^ Module.finrank F2 V =
        (2 : ℝ) ^ (Module.finrank F2 V - Module.finrank F2 W) *
          (2 : ℝ) ^ Module.finrank F2 W := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, div_eq_mul_inv]
  field_simp
  rw [← mul_pow]
  simp

lemma pureBias_codeTail_eq_half
    (u : Fin m → Fin n3) (v : Fin m → Fin n4) (i : Fin m) :
    pureBias [n3, n4] (codeTail u v i) = (1 : ℝ) / 2 := by
  have htail :
      codeTail u v i =
        rankOne [n3, n4]
          (coreBasisVec (u i), (coreBasisVec (v i), emptyTensorIndex)) := by
    ext q
    rcases q with ⟨j, ⟨k, u'⟩⟩
    cases u'
    by_cases hj : j = u i
    · by_cases hk : k = v i
      · simp [codeTail, rankOne, tensorHead, coreBasisVec, basisTensor, hj, hk]
        rfl
      · have hneq :
            tailTensorIndex (u i) k ≠ tailTensorIndex (u i) (v i) := by
          intro h
          apply hk
          simpa using congrArg (fun x : Idx [n3, n4] => x.2.1) h
        simp [codeTail, rankOne, tensorHead, coreBasisVec, basisTensor, hj, hk]
        exact hneq
    · have hneq :
          tailTensorIndex j k ≠ tailTensorIndex (u i) (v i) := by
        intro h
        apply hj
        simpa using congrArg (fun x : Idx [n3, n4] => x.1) h
      simp [codeTail, rankOne, tensorHead, coreBasisVec, basisTensor, hj]
      exact hneq
  calc
    pureBias [n3, n4] (codeTail u v i)
      =
    pureBias [n3, n4]
      (rankOne [n3, n4]
        (coreBasisVec (u i), (coreBasisVec (v i), emptyTensorIndex))) := by
      rw [htail]
    _ = (1 : ℝ) - 2 / 2 ^ 2 := by
      simpa using
        (pureBias_rankOne_eq_of_nonzero_factors [n3, n4]
          (coreBasisVec (u i), (coreBasisVec (v i), emptyTensorIndex))
          (by simp [everyFactorNonzero, coreBasisVec_ne_zero]))
    _ = (1 : ℝ) / 2 := by
      norm_num

theorem killProbability_selectedCodeword_eq_pow_neg_finrank
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m))
    (hcoord : Function.Injective fun i : Fin m => (u i, v i)) :
    avg (fun p : Tensor [n2] =>
      if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S) = 0
      then (1 : ℝ) else 0)
      =
    (1 / 2 : ℝ) ^ Module.finrank F2 (activeHeadSpan q S) := by
  classical
  let W := activeHeadSpan q S
  let B : LinearMap.BilinForm F2 (Tensor [n2]) := dotPairing (ι := Idx [n2])
  have hNondeg : B.Nondegenerate := by
    refine (LinearMap.BilinForm.nondegenerate_flip_iff (B := B)).mp ?_
    change
      (LinearMap.BilinForm.flip
        (dotPairing (ι := Idx [n2]) :
          LinearMap.BilinForm F2 (Idx [n2] → F2))).Nondegenerate
    exact dotPairing_flip_nondegenerate (ι := Idx [n2])
  let : DecidablePred fun p : Tensor [n2] => p ∈ B.orthogonal W := Classical.decPred _
  have hkill :
      (fun p : Tensor [n2] =>
        if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S) = 0
        then (1 : ℝ) else 0)
        =
      (fun p : Tensor [n2] =>
        if p ∈ B.orthogonal W then (1 : ℝ) else 0) := by
    funext p
    have hsiff :=
      sliceMap_selectedCodeword_eq_zero_iff (q := q) (u := u) (v := v) (S := S) hcoord p
    have horthiff := activeHeadSpan_mem_orthogonal_iff (q := q) (S := S) (p := p)
    by_cases hpW : p ∈ B.orthogonal W
    · have hs0 :
          coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
            (selectedCodeword q u v S) = 0 := by
        exact hsiff.mpr (horthiff.mp hpW)
      simp [hpW, hs0]
    · have hsne :
          coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
            (selectedCodeword q u v S) ≠ 0 := by
        intro hs0
        exact hpW (horthiff.mpr (hsiff.mp hs0))
      simp [hpW, hsne]
  rw [hkill]
  exact
    @avg_indicator_orthogonal_eq_pow_neg_finrank
      (Tensor [n2]) instAddCommGroupTensorHead instModuleTensorHead
      instFintypeTensorHead instDecidableEqTensorHead instFiniteDimensionalTensorHead
      B hNondeg W (Classical.decPred _)

theorem killProbability_generator_eq_half
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (hcoord : Function.Injective fun i : Fin m => (u i, v i))
    {i : Fin m} (hqi : q i ≠ 0) :
    avg (fun p : Tensor [n2] =>
      if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
          (selectedCodeword q u v ({i} : Finset (Fin m))) = 0
      then (1 : ℝ) else 0)
      = (1 : ℝ) / 2 := by
  have hspan :
      Module.finrank F2 (activeHeadSpan q ({i} : Finset (Fin m))) = 1 := by
    have hrange :
        Set.range (fun j : ({i} : Finset (Fin m)) => q j.1) = ({q i} : Set (Tensor [n2])) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        rcases j with ⟨j, hj⟩
        simp at hj
        rcases hj with rfl
        simp
      · intro hx
        simp at hx
        rcases hx with rfl
        exact ⟨⟨i, by simp⟩, by simp⟩
    rw [activeHeadSpan, hrange]
    change Module.finrank F2 (Submodule.span F2 ({q i} : Set (Tensor [n2]))) = 1
    exact
      @finrank_span_singleton F2 (Tensor [n2]) inferInstance
        instAddCommGroupTensorHead instModuleTensorHead (q i) hqi
  rw [killProbability_selectedCodeword_eq_pow_neg_finrank
    (q := q) (u := u) (v := v) ({i} : Finset (Fin m)) hcoord, hspan]
  norm_num

theorem rawPureEigenvalue_generator_eq_threeQuarters
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (hcoord : Function.Injective fun i : Fin m => (u i, v i))
    {i : Fin m} (hqi : q i ≠ 0) :
    rawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      (selectedCodeword q u v ({i} : Finset (Fin m)))
      =
    (3 : ℝ) / 4 := by
  unfold rawPureEigenvalue
  let s := selectedCodeword q u v ({i} : Finset (Fin m))
  have hs :
      ∀ p : Tensor [n2],
        pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s)
          =
        if tensorPairingDims [n2] (q i) p = 0 then 1 else (1 : ℝ) / 2 := by
    intro p
    by_cases hp : tensorPairingDims [n2] (q i) p = 0
    · rw [show s = codeGenerator q u v i by simp [s, selectedCodeword_singleton]]
      have hs0 :
          coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (codeGenerator q u v i) = 0 :=
        (sliceMap_codeGenerator_eq_zero_iff_pairing_zero (q := q) (u := u) (v := v)
          (i := i) (p := p)).2 hp
      simpa [hs0, hp] using (pureBias_zero_eq_one [n3, n4])
    · rw [show s = codeGenerator q u v i by simp [s, selectedCodeword_singleton]]
      have hp1 : tensorPairingDims [n2] (q i) p = 1 := by
        rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] (q i) p) with h0 | h1
        · exact (hp h0).elim
        · exact h1
      have hp0 : tensorPairingDims [n2] (q i) p ≠ 0 := hp
      rw [codeGenerator]
      rw [coreSliceMap_tensorConcat_eq_tail_of_pairing_one
        (p := p) (q := q i) (t := codeTail u v i) hp1]
      rw [pureBias_codeTail_eq_half (u := u) (v := v) (i := i), ite_eq_right hp0]
  have hprob := killProbability_generator_eq_half
    (q := q) (u := u) (v := v) hcoord (i := i) hqi
  have hsiff :
      ∀ p : Tensor [n2],
        coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
          ↔ tensorPairingDims [n2] (q i) p = 0 := by
    intro p
    have hsgen : s = codeGenerator q u v i := by
      simp [s, selectedCodeword_singleton]
    rw [hsgen]
    exact
      (sliceMap_codeGenerator_eq_zero_iff_pairing_zero
        (q := q) (u := u) (v := v) (i := i) (p := p))
  have hrewrite :
      (fun p : Tensor [n2] =>
        pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s))
        =
      (fun p : Tensor [n2] =>
        (1 : ℝ) / 2
          + (if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
              then (1 : ℝ) / 2 else 0)) := by
    funext p
    by_cases hs0 :
        coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
    · have hp0 : tensorPairingDims [n2] (q i) p = 0 := hsiff p |>.mp hs0
      rw [hs p, hp0, ite_eq_left hs0]
      have hhalf : ((1 : ℝ) / 2) + ((1 : ℝ) / 2) = 1 := by
        norm_num
      rw [hhalf]
      simp
    · have hp0 : tensorPairingDims [n2] (q i) p ≠ 0 := by
        intro h0
        exact hs0 (hsiff p |>.mpr h0)
      rw [hs p, ite_eq_right hp0, ite_eq_right hs0]
      simp
  have hscale :
      avg (fun p : Tensor [n2] =>
        if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
        then (1 : ℝ) / 2 else 0)
        =
      (1 : ℝ) / 2 *
        avg (fun p : Tensor [n2] =>
          if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0 then (1 : ℝ) else 0) := by
    calc
      avg (fun p : Tensor [n2] =>
          if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0 then (1 : ℝ) / 2 else 0)
          =
        avg (fun p : Tensor [n2] =>
          (1 : ℝ) / 2 *
            (if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
              then (1 : ℝ) else 0)) := by
          refine congrArg avg ?_
          funext p
          by_cases hp :
              coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
          · simp [hp]
          · simp [hp]
      _ =
        (1 : ℝ) / 2 *
          avg (fun p : Tensor [n2] =>
            if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
            then (1 : ℝ) else 0) := by
          simpa [mul_comm] using
            (Probability.avg_mul_const
              (fun p : Tensor [n2] =>
                if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
                then (1 : ℝ) else 0)
              ((1 : ℝ) / 2)).symm
  calc
    avg (fun p : Tensor [n2] =>
      pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s))
        =
    avg (fun p : Tensor [n2] =>
      (1 : ℝ) / 2
        + (if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
          then (1 : ℝ) / 2 else 0)) := by
      simpa using congrArg avg hrewrite
    _ =
    avg (fun _ : Tensor [n2] => (1 : ℝ) / 2)
      + avg (fun p : Tensor [n2] =>
          if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
          then (1 : ℝ) / 2 else 0) := by
      simpa using Probability.avg_add
        (f := fun _ : Tensor [n2] => (1 : ℝ) / 2)
        (g := fun p : Tensor [n2] =>
          if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
          then (1 : ℝ) / 2 else 0)
    _ = (1 : ℝ) / 2
        + avg (fun p : Tensor [n2] =>
            if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s = 0
            then (1 : ℝ) / 2 else 0) := by
      simp [Probability.avg_const]
    _ = (1 : ℝ) / 2 + (1 : ℝ) / 2 * ((1 : ℝ) / 2) := by
      rw [hscale, hprob]
    _ = (3 : ℝ) / 4 := by
      norm_num

lemma sliceMap_selectedCodeword_apply_diag
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m))
    (hcoord : Function.Injective fun i : Fin m => (u i, v i))
    (p : Tensor [n2]) {i : Fin m} (hi : i ∈ S) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S)
      (tailTensorIndex (u i) (v i))
      =
    tensorPairingDims [n2] (q i) p := by
  rw [sliceMap_selectedCodeword_eq_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Pi.smul_apply, codeTail_apply_self]
  · intro j hj hji
    have htail :
        codeTail u v j (tailTensorIndex (u i) (v i)) = 0 :=
      codeTail_apply_other (u := u) (v := v) hcoord hji
    rw [Pi.smul_apply, htail]
    simp
  · intro hnot
    exact (hnot hi).elim

lemma sliceMap_selectedCodeword_apply_cross_eq_zero
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m))
    (hu : Function.Injective u) (hv : Function.Injective v)
    (p : Tensor [n2]) {i j : Fin m} (hij : i ≠ j) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S)
      (tailTensorIndex (u i) (v j))
      =
    0 := by
  rw [sliceMap_selectedCodeword_eq_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hneqPair : (u k, v k) ≠ (u i, v j) := by
    intro hEq
    have hki : k = i := hu (by simpa using congrArg Prod.fst hEq)
    have hkj : k = j := hv (by simpa using congrArg Prod.snd hEq)
    exact hij (hki.symm.trans hkj)
  have hneqIdx :
      tailTensorIndex (u k) (v k) ≠ tailTensorIndex (u i) (v j) := by
    intro hEq
    apply hneqPair
    simpa using congrArg (fun x : Idx [n3, n4] => (x.1, x.2.1)) hEq
  rw [Pi.smul_apply, codeTail, basisTensor_apply]
  rw [ite_eq_right (by
    intro hEq
    exact hneqIdx hEq.symm)]
  simp

lemma activeHeadSpan_pair_finrank_eq_two_of_ne_zero_ne
    (q : Fin m → Tensor [n2]) {i j : Fin m}
    (hij : i ≠ j) (hqi : q i ≠ 0) (hqj : q j ≠ 0) (hqij : q i ≠ q j) :
    Module.finrank F2 (activeHeadSpan q ({i, j} : Finset (Fin m))) = 2 := by
  let fam : Fin 2 → Tensor [n2] := ![q i, q j]
  have hLI' : LinearIndependent F2 ![q i, q j] := by
    refine
      (@LinearIndependent.pair_iff F2 (Tensor [n2]) inferInstance
        instAddCommGroupTensorHead instModuleTensorHead (q i) (q j)).2 ?_
    intro a b hab
    have hsum : a • q i + b • q j = 0 := by
      change a • q i + b • q j = 0 at hab
      exact hab
    have ha : a = 0 := by
      rcases zmod2_eq_zero_or_one a with h0 | h0
      · exact h0
      · rcases zmod2_eq_zero_or_one b with h1 | h1
        · simp [h0, h1] at hsum
          exact (hqi hsum).elim
        · simp [h0, h1] at hsum
          exact (hqij ((tensor_add_eq_zero_iff_eq).1 hsum)).elim
    have hb : b = 0 := by
      rcases zmod2_eq_zero_or_one b with h1 | h1
      · exact h1
      · rcases zmod2_eq_zero_or_one a with h0 | h0
        · simp [h0, h1] at hsum
          exact (hqj hsum).elim
        · simp [h0, h1] at hsum
          exact (hqij ((tensor_add_eq_zero_iff_eq).1 hsum)).elim
    exact ⟨ha, hb⟩
  have hLI : LinearIndependent F2 fam := by
    simpa [fam] using hLI'
  have hspanLeft :
      Submodule.span F2 (Set.range fam) ≤ activeHeadSpan q ({i, j} : Finset (Fin m)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.subset_span ⟨⟨i, by simp⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨j, by simp⟩, rfl⟩
  have hspanRight :
      activeHeadSpan q ({i, j} : Finset (Fin m)) ≤ Submodule.span F2 (Set.range fam) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk⟩
    rcases k with ⟨k, hkmem⟩
    simp at hkmem
    rcases hkmem with rfl | rfl
    · rw [← hk]
      exact Submodule.subset_span ⟨0, by simp [fam]⟩
    · rw [← hk]
      exact Submodule.subset_span ⟨1, by simp [fam]⟩
  have hspanEq :
      activeHeadSpan q ({i, j} : Finset (Fin m)) = Submodule.span F2 (Set.range fam) :=
    le_antisymm hspanRight hspanLeft
  rw [hspanEq]
  simpa using finrank_span_eq_card hLI

lemma pureBias_selectedCodeword_le_quarter_of_two_active
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m))
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hcoord : Function.Injective fun i : Fin m => (u i, v i))
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    {p : Tensor [n2]}
    (hpi : tensorPairingDims [n2] (q i) p = 1)
    (hpj : tensorPairingDims [n2] (q j) p = 1) :
    pureBias [n3, n4]
      (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S))
      ≤
    (1 : ℝ) / 4 := by
  let t : Tensor [n3, n4] :=
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p (selectedCodeword q u v S)
  let β := bilinOfTensor (m := n3) (n := n4) t
  let wi : Vec n4 →ₗ[F2] F2 := β (basisVecU (m := n3) (u i))
  let wj : Vec n4 →ₗ[F2] F2 := β (basisVecU (m := n3) (u j))
  have hwii : wi (basisVecV (n := n4) (v i)) = 1 := by
    simp [wi, β, t, bilinOfTensor_apply_basisVec_basisVec,
      sliceMap_selectedCodeword_apply_diag (q := q) (u := u) (v := v) (S := S)
        hcoord p hi, hpi]
  have hwjj : wj (basisVecV (n := n4) (v j)) = 1 := by
    simp [wj, β, t, bilinOfTensor_apply_basisVec_basisVec,
      sliceMap_selectedCodeword_apply_diag (q := q) (u := u) (v := v) (S := S)
        hcoord p hj, hpj]
  have hwij : wi (basisVecV (n := n4) (v j)) = 0 := by
    simp [wi, β, t, bilinOfTensor_apply_basisVec_basisVec,
      sliceMap_selectedCodeword_apply_cross_eq_zero (q := q) (u := u) (v := v) (S := S)
        hu hv p hij]
  have hwji : wj (basisVecV (n := n4) (v i)) = 0 := by
    simp [wj, β, t, bilinOfTensor_apply_basisVec_basisVec,
      sliceMap_selectedCodeword_apply_cross_eq_zero (q := q) (u := u) (v := v) (S := S)
        hu hv p hij.symm]
  let f : F2 × F2 → ↥(LinearMap.range β) := fun ab =>
    ⟨ab.1 • wi + ab.2 • wj, by
      refine ⟨ab.1 • basisVecU (m := n3) (u i) + ab.2 • basisVecU (m := n3) (u j), by
        simp [wi, wj, β, map_add, map_smul]⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Prod.ext
    · have hEq :=
        congrArg
          (fun z : Vec n4 →ₗ[F2] F2 => z (basisVecV (n := n4) (v i)))
          (congrArg Subtype.val hab)
      simpa [f, hwii, hwji] using hEq
    · have hEq :=
        congrArg
          (fun z : Vec n4 →ₗ[F2] F2 => z (basisVecV (n := n4) (v j)))
          (congrArg Subtype.val hab)
      simpa [f, hwjj, hwij] using hEq
  have hfiniteRange : Set.Finite (LinearMap.range β : Set (Vec n4 →ₗ[F2] F2)) := by
    change Set.Finite (Set.range ⇑β)
    exact Set.finite_range β
  let : Fintype ↥(LinearMap.range β) := hfiniteRange.fintype
  have hcard :
      Fintype.card (F2 × F2) ≤ Fintype.card ↥(LinearMap.range β) :=
    Fintype.card_le_of_injective f hf
  have hcardNat : 4 ≤ Nat.card ↥(LinearMap.range β) := by
    rw [Nat.card_eq_fintype_card]
    exact hcard
  have hcardR : (4 : ℝ) ≤ (Nat.card ↥(LinearMap.range β) : ℝ) := by
    exact_mod_cast hcardNat
  have hle :
      (1 : ℝ) / (Nat.card ↥(LinearMap.range β) : ℝ) ≤ (1 : ℝ) / 4 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hcardR
  simpa [t, pureBias_two_eq_inv_card_range (m := n3) (n := n4)] using hle

theorem rawPureEigenvalue_selectedCodeword_le_nineSixteenths_of_two_active
    (q : Fin m → Tensor [n2]) (u : Fin m → Fin n3) (v : Fin m → Fin n4)
    (S : Finset (Fin m))
    (hu : Function.Injective u) (hv : Function.Injective v)
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hqi : q i ≠ 0) (hqj : q j ≠ 0) (hqij : q i ≠ q j) :
    rawPureEigenvalue
      (n2 := n2) (n3 := n3) (n4 := n4)
      (selectedCodeword q u v S)
      ≤
    (9 : ℝ) / 16 := by
  let s := selectedCodeword q u v S
  have hcoord : Function.Injective fun k : Fin m => (u k, v k) := by
    intro a b hEq
    exact hu (by simpa using congrArg Prod.fst hEq)
  have hpairFinrank :
      Module.finrank F2 (activeHeadSpan q ({i, j} : Finset (Fin m))) = 2 :=
    activeHeadSpan_pair_finrank_eq_two_of_ne_zero_ne
      (q := q) hij hqi hqj hqij
  have hprobI :
      avg (fun p : Tensor [n2] =>
        if tensorPairingDims [n2] (q i) p = 0
        then (1 : ℝ) else 0)
        =
      (1 : ℝ) / 2 := by
    simpa [selectedCodeword_singleton, sliceMap_selectedCodeword_eq_zero_iff]
      using
      killProbability_generator_eq_half (q := q) (u := u) (v := v) hcoord (i := i) hqi
  have hprobJ :
      avg (fun p : Tensor [n2] =>
        if tensorPairingDims [n2] (q j) p = 0
        then (1 : ℝ) else 0)
        =
      (1 : ℝ) / 2 := by
    simpa [selectedCodeword_singleton, sliceMap_selectedCodeword_eq_zero_iff]
      using
      killProbability_generator_eq_half (q := q) (u := u) (v := v) hcoord (i := j) hqj
  have hprobIJ :
      avg (fun p : Tensor [n2] =>
        if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
        then (1 : ℝ) else 0)
        =
      (1 : ℝ) / 4 := by
    have hkill :
        (fun p : Tensor [n2] =>
          if coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
              (selectedCodeword q u v ({i, j} : Finset (Fin m))) = 0
          then (1 : ℝ) else 0)
          =
        (fun p : Tensor [n2] =>
          if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
          then (1 : ℝ) else 0) := by
      funext p
      have hsiff :
          coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
              (selectedCodeword q u v ({i, j} : Finset (Fin m))) = 0
            ↔
          tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0 := by
        rw [sliceMap_selectedCodeword_eq_zero_iff (q := q) (u := u) (v := v)
          (S := ({i, j} : Finset (Fin m))) hcoord p]
        constructor
        · intro h
          exact ⟨h i (by simp), h j (by simp)⟩
        · rintro ⟨hi0, hj0⟩ k hk
          simp at hk
          rcases hk with rfl | rfl
          · exact hi0
          · exact hj0
      by_cases hpair0 :
          tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
      · have hs0 :
            coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
              (selectedCodeword q u v ({i, j} : Finset (Fin m))) = 0 :=
          hsiff.mpr hpair0
        simp [hs0, hpair0]
      · have hs0 :
            coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
              (selectedCodeword q u v ({i, j} : Finset (Fin m))) ≠ 0 := by
          intro hs0
          exact hpair0 (hsiff.mp hs0)
        rcases not_and_or.mp hpair0 with hi0 | hj0
        · have hpairFalse :
              ¬(tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0) := by
            intro h
            exact hi0 h.1
          rw [ite_eq_right hs0, ite_eq_right hpairFalse]
        · have hpairFalse :
              ¬(tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0) := by
            intro h
            exact hj0 h.2
          rw [ite_eq_right hs0, ite_eq_right hpairFalse]
    rw [← hkill]
    rw [killProbability_selectedCodeword_eq_pow_neg_finrank
      (q := q) (u := u) (v := v) ({i, j} : Finset (Fin m)) hcoord, hpairFinrank]
    norm_num
  let g : Tensor [n2] → ℝ := fun p =>
    (1 : ℝ) / 4
      + (if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) / 4 else 0)
      + (if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) / 4 else 0)
      + (if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
          then (1 : ℝ) / 4 else 0)
  have hpoint :
      ∀ p : Tensor [n2],
        pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s) ≤
          g p := by
    intro p
    by_cases hpi0 : tensorPairingDims [n2] (q i) p = 0
    · by_cases hpj0 : tensorPairingDims [n2] (q j) p = 0
      · have htop :
            pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s) ≤
              1 := by
          exact pureBias_le_one [n3, n4] _
        have hg : g p = 1 := by
          unfold g
          rw [ite_eq_left hpi0, ite_eq_left hpj0, ite_eq_left ⟨hpi0, hpj0⟩]
          norm_num
        rw [hg]
        exact htop
      · have hsNonzero :
            coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s ≠ 0 := by
          intro hs0
          have hval :=
            sliceMap_selectedCodeword_apply_diag
              (q := q) (u := u) (v := v) (S := S) hcoord p (i := j) hj
          have : tensorPairingDims [n2] (q j) p = 0 := by
            rw [hs0] at hval
            have hzero :
                (0 : Tensor [n3, n4])
                    (tailTensorIndex (u j) (v j)) = (0 : F2) := rfl
            rw [hzero] at hval
            exact hval.symm
          exact hpj0 this
        have hhalf :
            pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s) ≤
              (1 : ℝ) / 2 := by
          exact pureBias_two_le_half_of_ne_zero (m := n3) (n := n4) _ hsNonzero
        have hg : g p = (1 : ℝ) / 2 := by
          unfold g
          rw [ite_eq_left hpi0, ite_eq_right hpj0]
          rw [ite_eq_right (by
            rintro ⟨_, hj0⟩
            exact hpj0 hj0)]
          norm_num
        rw [hg]
        exact hhalf
    · by_cases hpj0 : tensorPairingDims [n2] (q j) p = 0
      · have hsNonzero :
            coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s ≠ 0 := by
          intro hs0
          have hval :=
            sliceMap_selectedCodeword_apply_diag
              (q := q) (u := u) (v := v) (S := S) hcoord p (i := i) hi
          have : tensorPairingDims [n2] (q i) p = 0 := by
            rw [hs0] at hval
            have hzero :
                (0 : Tensor [n3, n4])
                    (tailTensorIndex (u i) (v i)) = (0 : F2) := rfl
            rw [hzero] at hval
            exact hval.symm
          exact hpi0 this
        have hhalf :
            pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s) ≤
              (1 : ℝ) / 2 := by
          exact pureBias_two_le_half_of_ne_zero (m := n3) (n := n4) _ hsNonzero
        have hg : g p = (1 : ℝ) / 2 := by
          unfold g
          rw [ite_eq_right hpi0, ite_eq_left hpj0]
          rw [ite_eq_right (by
            rintro ⟨hi0, _⟩
            exact hpi0 hi0)]
          norm_num
        rw [hg]
        exact hhalf
      · have hpi : tensorPairingDims [n2] (q i) p = 1 := by
          rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] (q i) p) with h0 | h1
          · exact (hpi0 h0).elim
          · exact h1
        have hpj : tensorPairingDims [n2] (q j) p = 1 := by
          rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] (q j) p) with h0 | h1
          · exact (hpj0 h0).elim
          · exact h1
        have hquarter :
            pureBias [n3, n4] (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p s) ≤
              (1 : ℝ) / 4 := by
          exact pureBias_selectedCodeword_le_quarter_of_two_active
            (q := q) (u := u) (v := v) (S := S) hu hv hcoord hi hj hij hpi hpj
        have hg : g p = (1 : ℝ) / 4 := by
          unfold g
          rw [ite_eq_right hpi0, ite_eq_right hpj0]
          rw [ite_eq_right (by
            rintro ⟨hi0, _⟩
            exact hpi0 hi0)]
          norm_num
        rw [hg]
        exact hquarter
  have havg :
      rawPureEigenvalue (n2 := n2) (n3 := n3) (n4 := n4) s ≤ avg g := by
    unfold rawPureEigenvalue
    unfold Boolean.avg Probability.avg
    refine div_le_div_of_nonneg_right ?_ ?_
    · exact Finset.sum_le_sum (fun p _ => hpoint p)
    · positivity
  have hconst :
      avg (fun _ : Tensor [n2] => (1 : ℝ) / 4) = (1 : ℝ) / 4 := by
    simp [Probability.avg_const]
  have hscaleI :
      avg (fun p : Tensor [n2] =>
        if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) / 4 else 0)
        =
      (1 : ℝ) / 4 *
        avg (fun p : Tensor [n2] =>
          if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) else 0) := by
    calc
      avg (fun p : Tensor [n2] =>
          if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) / 4 else 0)
          =
        avg (fun p : Tensor [n2] =>
          (1 : ℝ) / 4 *
            (if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) else 0)) := by
          refine congrArg avg ?_
          funext p
          by_cases hi0 : tensorPairingDims [n2] (q i) p = 0 <;> simp [hi0]
      _ =
        (1 : ℝ) / 4 *
          avg (fun p : Tensor [n2] =>
            if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) else 0) := by
          simpa [mul_comm] using
            (Probability.avg_mul_const
              (fun p : Tensor [n2] =>
                if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) else 0)
              ((1 : ℝ) / 4)).symm
  have hscaleJ :
      avg (fun p : Tensor [n2] =>
        if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) / 4 else 0)
        =
      (1 : ℝ) / 4 *
        avg (fun p : Tensor [n2] =>
          if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) else 0) := by
    calc
      avg (fun p : Tensor [n2] =>
          if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) / 4 else 0)
          =
        avg (fun p : Tensor [n2] =>
          (1 : ℝ) / 4 *
            (if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) else 0)) := by
          refine congrArg avg ?_
          funext p
          by_cases hj0 : tensorPairingDims [n2] (q j) p = 0 <;> simp [hj0]
      _ =
        (1 : ℝ) / 4 *
          avg (fun p : Tensor [n2] =>
            if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) else 0) := by
          simpa [mul_comm] using
            (Probability.avg_mul_const
              (fun p : Tensor [n2] =>
                if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) else 0)
              ((1 : ℝ) / 4)).symm
  have hscaleIJ :
      avg (fun p : Tensor [n2] =>
        if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
        then (1 : ℝ) / 4 else 0)
        =
      (1 : ℝ) / 4 *
        avg (fun p : Tensor [n2] =>
          if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
          then (1 : ℝ) else 0) := by
    calc
      avg (fun p : Tensor [n2] =>
          if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
          then (1 : ℝ) / 4 else 0)
          =
        avg (fun p : Tensor [n2] =>
          (1 : ℝ) / 4 *
            (if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
              then (1 : ℝ) else 0)) := by
          refine congrArg avg ?_
          funext p
          by_cases h0 :
              tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0 <;>
            simp [h0]
      _ =
        (1 : ℝ) / 4 *
          avg (fun p : Tensor [n2] =>
            if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
            then (1 : ℝ) else 0) := by
          simpa [mul_comm] using
            (Probability.avg_mul_const
              (fun p : Tensor [n2] =>
                if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
                then (1 : ℝ) else 0)
              ((1 : ℝ) / 4)).symm
  have hgBound : avg g ≤ (9 : ℝ) / 16 := by
    calc
      avg g
          =
        avg (fun _ : Tensor [n2] => (1 : ℝ) / 4)
          + avg (fun p : Tensor [n2] =>
              if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) / 4 else 0)
          + avg (fun p : Tensor [n2] =>
              if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) / 4 else 0)
          + avg (fun p : Tensor [n2] =>
              if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
              then (1 : ℝ) / 4 else 0) := by
        simp [g, Probability.avg_add, add_assoc, add_left_comm, add_comm]
      _ = (1 : ℝ) / 4
          + (1 : ℝ) / 4 *
              avg (fun p : Tensor [n2] =>
                if tensorPairingDims [n2] (q i) p = 0 then (1 : ℝ) else 0)
          + (1 : ℝ) / 4 *
              avg (fun p : Tensor [n2] =>
                if tensorPairingDims [n2] (q j) p = 0 then (1 : ℝ) else 0)
          + (1 : ℝ) / 4 *
              avg (fun p : Tensor [n2] =>
                if tensorPairingDims [n2] (q i) p = 0 ∧ tensorPairingDims [n2] (q j) p = 0
                then (1 : ℝ) else 0) := by
        rw [hconst, hscaleI, hscaleJ, hscaleIJ]
      _ = (1 : ℝ) / 4 + (1 : ℝ) / 4 * ((1 : ℝ) / 2)
          + (1 : ℝ) / 4 * ((1 : ℝ) / 2)
          + (1 : ℝ) / 4 * ((1 : ℝ) / 4) := by
        rw [hprobI, hprobJ, hprobIJ]
      _ ≤ (9 : ℝ) / 16 := by norm_num
  exact havg.trans hgBound

end ConcreteCodebook

end

end UniqueGames.ConstantRegime
