import UniqueGames.Walk.DotPairingNondegenerate
import UniqueGames.LinearAlgebraF2.GeneratorSplit.KilledSetInjective
import UniqueGames.ConstantRegime.Walk.RankOneEigenvalues
import UniqueGames.ConstantRegime.Walk.PrefixContract
import UniqueGames.Walk.TensorCoordinates

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-!
# UniqueGames.ConstantRegime.Triangle.LocalCodebook

This file develops local codebooks for `d = 4` tensors:

* the three-tail forcing obstruction at the `3/4` threshold;
* the abstract separated-generator local theorem;
* the concrete triangle codebook and its exact local line theorem.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators
open GeneratorSplit

noncomputable section

local instance instAddCommGroupTensorCore (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorCore (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorCore (dims : List ℕ) :
    Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorCore (dims : List ℕ) :
    DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

section BasicLemmas

def coreBasisVec {n : ℕ} (i : Fin n) : Vec n :=
  fun j => if j = i then 1 else 0

def coreBasisVecList3
    {n2 n3 n4 : ℕ} (i : Fin n2) (j : Fin n3) (k : Fin n4) :
    VecList [n2, n3, n4] :=
  (coreBasisVec i, (coreBasisVec j, (coreBasisVec k, PUnit.unit)))

@[simp] theorem coreBasisVec_ne_zero
    {n : ℕ} (i : Fin n) :
    coreBasisVec i ≠ (0 : Vec n) := by
  intro h
  have hi := congrFun h i
  simp [coreBasisVec] at hi

@[simp] theorem basisTensor_ne_zero
    {dims : List ℕ} (q : Idx dims) :
    basisTensor q ≠ (0 : Tensor dims) := by
  intro h
  have hq := congrFun h q
  simp [basisTensor] at hq

@[simp] theorem rankOne_basisVec_eq_basisTensor
    {n : ℕ} (i : Fin n) :
    rankOne [n] (coreBasisVec i, PUnit.unit) =
      basisTensor (dims := [n]) (((i, PUnit.unit) : Idx [n])) := by
  ext q
  rcases q with ⟨j, u⟩
  cases u
  by_cases h : j = i
  · subst h
    simp [rankOne, tensorHead, coreBasisVec, basisTensor]
    rfl
  · have hq : (((j, PUnit.unit) : Idx [n]) ≠ (i, PUnit.unit)) := by
      intro h'
      cases h'
      exact h rfl
    simp [rankOne, tensorHead, coreBasisVec, basisTensor, h]
    exact hq

@[simp] theorem rankOne_three_basisVec_eq_basisTensor
    {n2 n3 n4 : ℕ} (i : Fin n2) (j : Fin n3) (k : Fin n4) :
    rankOne [n2, n3, n4]
        (coreBasisVecList3 i j k)
      =
    basisTensor (dims := [n2, n3, n4])
      (((i, (j, (k, PUnit.unit))) : Idx [n2, n3, n4])) := by
  ext q
  rcases q with ⟨i', ⟨j', ⟨k', u⟩⟩⟩
  cases u
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj
      by_cases hk : k' = k
      · subst hk
        simp [rankOne, tensorHead, coreBasisVec, basisTensor, coreBasisVecList3]
        rfl
      · have hq :
            (((i', (j', (k', PUnit.unit))) : Idx [n2, n3, n4]) ≠
              ((i', (j', (k, PUnit.unit))) : Idx [n2, n3, n4])) := by
          intro h'
          cases h'
          exact hk rfl
        simp [rankOne, tensorHead, coreBasisVec, basisTensor, coreBasisVecList3, hk]
        exact hq
    · have hq :
          (((i', (j', (k', PUnit.unit))) : Idx [n2, n3, n4]) ≠
            ((i', (j, (k, PUnit.unit))) : Idx [n2, n3, n4])) := by
        intro h'
        cases h'
        exact hj rfl
      simp [rankOne, tensorHead, coreBasisVec, basisTensor, coreBasisVecList3, hj]
      exact hq
  · have hq :
        (((i', (j', (k', PUnit.unit))) : Idx [n2, n3, n4]) ≠
          ((i, (j, (k, PUnit.unit))) : Idx [n2, n3, n4])) := by
      intro h'
      cases h'
      exact hi rfl
    simp [rankOne, tensorHead, coreBasisVec, basisTensor, coreBasisVecList3, hi]
    exact hq

theorem exists_tensorPairingDims_eq_one_of_ne_zero
    {n : ℕ} {q : Tensor [n]} (hq : q ≠ 0) :
    ∃ p : Tensor [n], tensorPairingDims [n] q p = 1 := by
  classical
  by_contra h
  have hzero : ∀ p : Tensor [n], tensorPairingDims [n] q p = 0 := by
    intro p
    rcases zmod2_eq_zero_or_one (tensorPairingDims [n] q p) with hp | hp
    · exact hp
    · exfalso
      exact h ⟨p, hp⟩
  have hdot : ∀ p : Tensor [n], dotPairing (ι := Idx [n]) p q = 0 := by
    intro p
    simpa [dotPairing_apply, dot, tensorPairingDims_apply, mul_comm] using hzero p
  exact hq ((dotPairing_flip_nondegenerate (ι := Idx [n])).1 q hdot)

theorem tensor_add_eq_zero_iff_eq
    {dims : List ℕ} {x y : Tensor dims} :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    ext i
    have hi : x i + y i = 0 := by
      simpa using congrFun h i
    rcases zmod2_eq_zero_or_one (x i) with hx0 | hx1
    · rcases zmod2_eq_zero_or_one (y i) with hy0 | hy1
      · simp [hx0, hy0]
      · simp [hx0, hy1] at hi
    · rcases zmod2_eq_zero_or_one (y i) with hy0 | hy1
      · simp [hx1, hy0] at hi
      · simp [hx1, hy1]
  · intro h
    subst h
    ext i
    exact CharTwo.add_self_eq_zero (x i)

@[simp] theorem pureBias_basisTensor_eq_threeQuarters
    {n2 n3 n4 : ℕ} (idx : Idx [n2, n3, n4]) :
    pureBias [n2, n3, n4] (basisTensor idx : Tensor [n2, n3, n4]) = (3 : ℝ) / 4 := by
  rcases idx with ⟨i, ⟨j, ⟨k, u⟩⟩⟩
  cases u
  let v : VecList [n2, n3, n4] := coreBasisVecList3 i j k
  have hfac :
      everyFactorNonzero v := by
    subst v
    simp [coreBasisVecList3, everyFactorNonzero, coreBasisVec_ne_zero]
  calc
    pureBias [n2, n3, n4]
        (basisTensor
          (dims := [n2, n3, n4])
          (((i, (j, (k, PUnit.unit))) : Idx [n2, n3, n4])) :
          Tensor [n2, n3, n4])
      =
    pureBias [n2, n3, n4]
        (rankOne [n2, n3, n4] v) := by
      rw [rankOne_three_basisVec_eq_basisTensor]
    _ = 1 - 2 / (2 : ℝ) ^ (List.length [n2, n3, n4]) := by
      rw [pureBias_rankOne_eq_of_nonzero_factors
        [n2, n3, n4] v hfac]
    _ = (3 : ℝ) / 4 := by
      norm_num

end BasicLemmas

section ForcingObstruction

theorem submodule_eq_top_of_pureBias_ge_threeQuarters
    {n2 n3 n4 : ℕ}
    (T : Submodule F2 (Tensor [n2, n3, n4]))
    (hT :
      ∀ s : Tensor [n2, n3, n4],
        (3 : ℝ) / 4 ≤ pureBias [n2, n3, n4] s → s ∈ T) :
    T = ⊤ := by
  classical
  apply Submodule.eq_top_iff'.2
  intro x
  have hbasis :
      ∀ idx : Idx [n2, n3, n4], basisTensor idx ∈ T := by
    intro idx
    exact hT _ (by simp [pureBias_basisTensor_eq_threeQuarters])
  have hx :
      x = ∑ idx : Idx [n2, n3, n4], x idx • basisTensor idx := by
    ext idx
    simp [basisTensor]
  rw [hx]
  refine Submodule.sum_mem T ?_
  intro idx _hidx
  exact Submodule.smul_mem T _ (hbasis idx)

end ForcingObstruction

section SliceKer

variable {n2 n3 n4 : ℕ}

noncomputable def coreSliceMap (p : Tensor [n2]) :
    Tensor [n2, n3, n4] →ₗ[F2] Tensor [n3, n4] :=
  prefixContractLinear (dims₁ := [n2]) (dims₂ := [n3, n4]) p

noncomputable def coreSliceKer (p : Tensor [n2]) : Submodule F2 (Tensor [n2, n3, n4]) :=
  (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).ker

@[simp] theorem coreSliceKer_eq_ker_coreSliceMap (p : Tensor [n2]) :
    coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p =
      LinearMap.ker (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p) := rfl

lemma corePrefixContract_tensorConcat_eq_smul_d4_aux
    (p q : Tensor [n2]) (t : Tensor [n3, n4]) :
    prefixContract (dims₁ := [n2]) (dims₂ := [n3, n4]) p
      (tensorConcat [n2] [n3, n4] q t)
      =
    (tensorPairingDims [n2] q p) • t := by
  ext idx
  calc
    prefixContract (dims₁ := [n2]) (dims₂ := [n3, n4]) p
        (tensorConcat [n2] [n3, n4] q t) idx
        =
      ∑ idx₁ : Idx [n2], (p idx₁ * q idx₁) * t idx := by
          simp [prefixContract, tensorConcat_appendIdx, mul_assoc]
    _ = (∑ idx₁ : Idx [n2], p idx₁ * q idx₁) * t idx := by
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset (Idx [n2])))
              (f := fun idx₁ : Idx [n2] => p idx₁ * q idx₁) (a := t idx)).symm
    _ = ((tensorPairingDims [n2] q p) • t) idx := by
          simp [tensorPairingDims_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

@[simp] theorem coreSliceMap_tensorConcat_eq_smul
    (p q : Tensor [n2]) (t : Tensor [n3, n4]) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
      (tensorConcat [n2] [n3, n4] q t)
      =
    (tensorPairingDims [n2] q p) • t := by
  ext idx
  change
    prefixContract (dims₁ := [n2]) (dims₂ := [n3, n4]) p
        (tensorConcat [n2] [n3, n4] q t) idx =
      ((tensorPairingDims [n2] q p) • t) idx
  exact congrFun
    (corePrefixContract_tensorConcat_eq_smul_d4_aux
      (n2 := n2) (n3 := n3) (n4 := n4) p q t) idx

@[simp] theorem coreSliceMap_tensorConcat_eq_zero_of_pairing_zero
    (p q : Tensor [n2]) (t : Tensor [n3, n4])
    (hpair : tensorPairingDims [n2] q p = 0) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
      (tensorConcat [n2] [n3, n4] q t)
      = 0 := by
  rw [coreSliceMap_tensorConcat_eq_smul, hpair, zero_smul]

@[simp] theorem coreSliceMap_tensorConcat_eq_tail_of_pairing_one
    (p q : Tensor [n2]) (t : Tensor [n3, n4])
    (hpair : tensorPairingDims [n2] q p = 1) :
    coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
      (tensorConcat [n2] [n3, n4] q t)
      = t := by
  rw [coreSliceMap_tensorConcat_eq_smul, hpair, one_smul]

end SliceKer

section SeparatedLocalTheorem

variable {m n2 n3 n4 : ℕ}

local instance instAddCommGroupTensorSeparated :
    AddCommGroup (Tensor [n2, n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])

local instance instModuleTensorSeparated :
    Module F2 (Tensor [n2, n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n2, n3, n4])

local instance instAddCommGroupTensorTailSeparated :
    AddCommGroup (Tensor [n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n3, n4])

local instance instModuleTensorTailSeparated :
    Module F2 (Tensor [n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n3, n4])

def separatedGenerator
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4]) :
    Fin m → Tensor [n2, n3, n4] :=
  fun i => tensorConcat [n2] [n3, n4] (q i) (t i)

def separatedSpan
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4]) :
    Submodule F2 (Tensor [n2, n3, n4]) :=
  Submodule.span F2 (Set.range (separatedGenerator q t))

def separatedKilledFinset
    (q : Fin m → Tensor [n2]) (p : Tensor [n2]) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => tensorPairingDims [n2] (q i) p = 0

def separatedKilledFamily
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (p : Tensor [n2]) :
    {i : Fin m // tensorPairingDims [n2] (q i) p = 0} → Tensor [n2, n3, n4] :=
  fun i => separatedGenerator q t i.1

def separatedKilledSpan
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (p : Tensor [n2]) :
    Submodule F2 (Tensor [n2, n3, n4]) :=
  Submodule.span F2 (Set.range (separatedKilledFamily q t p))

@[simp] theorem mem_separatedKilledFinset
    (q : Fin m → Tensor [n2]) (p : Tensor [n2]) (i : Fin m) :
    i ∈ separatedKilledFinset q p ↔ tensorPairingDims [n2] (q i) p = 0 := by
  simp [separatedKilledFinset]

@[simp] theorem separatedKilledSpan_eq_killedSpan
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (p : Tensor [n2]) :
    separatedKilledSpan q t p
      =
    Submodule.span F2
      ((((↑(separatedKilledFinset q p) : Set (Fin m)).image (separatedGenerator q t)) :
        Set (Tensor [n2, n3, n4]))) := by
  classical
  have hset :
      Set.range (separatedKilledFamily q t p) =
        ((↑(separatedKilledFinset q p) : Set (Fin m)).image (separatedGenerator q t)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, (mem_separatedKilledFinset q p i.1).2 i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, (mem_separatedKilledFinset q p i).1 hi⟩, rfl⟩
  simpa [separatedKilledSpan] using
    congrArg (fun s : Set (Tensor [n2, n3, n4]) => Submodule.span F2 s) hset

theorem linearIndependent_separatedGenerator_of_nonzero_of_tail_linearIndependent
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (hq : ∀ i : Fin m, q i ≠ 0)
    (hLI : LinearIndependent F2 t) :
    LinearIndependent F2 (separatedGenerator q t) := by
  classical
  exact (@Fintype.linearIndependent_iff
      (Fin m) F2 (Tensor [n2, n3, n4])
      inferInstance instAddCommGroupTensorSeparated instModuleTensorSeparated
      (separatedGenerator q t) inferInstance).2 <| by
    intro c hc i
    rcases exists_tensorPairingDims_eq_one_of_ne_zero (hq i) with ⟨p, hp⟩
    have hslice := congrArg (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p) hc
    have hsum :
        ∑ j : Fin m,
          (c j * tensorPairingDims [n2] (q j) p) • t j = 0 := by
      simpa [separatedGenerator, coreSliceMap_tensorConcat_eq_smul,
        Pi.smul_apply, smul_eq_mul, mul_smul, mul_assoc, mul_left_comm, mul_comm] using hslice
    have hcoeffs :=
      (@Fintype.linearIndependent_iff
        (Fin m) F2 (Tensor [n3, n4])
        inferInstance instAddCommGroupTensorTailSeparated instModuleTensorTailSeparated
        t inferInstance).1 hLI
        (fun j => c j * tensorPairingDims [n2] (q j) p) hsum
    simpa [hp] using hcoeffs i

theorem inter_sliceKer_le_separatedKilledSpan_of_tail_linearIndependent
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (p : Tensor [n2])
    (hLI : LinearIndependent F2 t) :
    separatedSpan q t ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      ≤
    separatedKilledSpan q t p := by
  classical
  let S := separatedKilledFinset q p
  have hKill :
      ∀ i : Fin m, i ∈ S →
        coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
          (separatedGenerator q t i) = 0 := by
    intro i hi
    exact coreSliceMap_tensorConcat_eq_zero_of_pairing_zero
      (n2 := n2) (n3 := n3) (n4 := n4) p (q i) (t i)
      ((mem_separatedKilledFinset q p i).1 hi)
  have hLIrestBase : LinearIndependent F2 (fun j : restFinsetIndex S => t j.1) := by
    change LinearIndependent F2 (t ∘ fun j : restFinsetIndex S => j.1)
    exact hLI.comp (fun j : restFinsetIndex S => j.1) Subtype.val_injective
  let restImage : restFinsetIndex S → Tensor [n3, n4] :=
    fun j =>
      coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
        (separatedGenerator q t j.1)
  have hLIrest : LinearIndependent F2 restImage := by
    let hEq :
        restImage
          =
        (fun j : restFinsetIndex S => t j.1) := by
      funext j
      have hpair1 : tensorPairingDims [n2] (q j.1) p = 1 := by
        rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] (q j.1) p) with h0 | h1
        · exfalso
          exact j.2 ((mem_separatedKilledFinset q p j.1).2 h0)
        · exact h1
      change
        coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
          (separatedGenerator q t j.1) = t j.1
      simpa [separatedGenerator] using
        coreSliceMap_tensorConcat_eq_tail_of_pairing_one
          (n2 := n2) (n3 := n3) (n4 := n4) p (q j.1) (t j.1) hpair1
    simpa [hEq] using hLIrestBase
  have hmain := @GeneratorSplit.inter_ker_le_span_killed_of_generator_split_of_linearIndependent
      (Tensor [n2, n3, n4]) (Tensor [n3, n4])
      instAddCommGroupTensorSeparated
      instModuleTensorSeparated
      instAddCommGroupTensorTailSeparated
      instModuleTensorTailSeparated
      (K := m)
      (T := separatedSpan q t)
      (L := coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p)
      (ys := separatedGenerator q t)
      (S := S)
      le_rfl hKill (by
        change LinearIndependent F2 restImage
        exact hLIrest)
  rw [separatedKilledSpan_eq_killedSpan]
  change
    Submodule.span F2 (Set.range (separatedGenerator q t)) ⊓
        (coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p).ker
      ≤
    Submodule.span F2 (separatedGenerator q t '' ↑(separatedKilledFinset q p))
  exact hmain

theorem separatedKilledSpan_le_inter_sliceKer
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (p : Tensor [n2]) :
    separatedKilledSpan q t p
      ≤
    separatedSpan q t ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p := by
  classical
  refine Submodule.span_le.2 ?_
  intro y hy
  rcases hy with ⟨i, rfl⟩
  constructor
  · exact Submodule.subset_span ⟨i.1, rfl⟩
  · change
      coreSliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
        (tensorConcat [n2] [n3, n4] (q i.1) (t i.1)) = 0
    simpa using
      coreSliceMap_tensorConcat_eq_zero_of_pairing_zero
        (n2 := n2) (n3 := n3) (n4 := n4) p (q i.1) (t i.1) i.2

theorem inter_sliceKer_eq_separatedKilledSpan_of_tail_linearIndependent
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (p : Tensor [n2])
    (hLI : LinearIndependent F2 t) :
    separatedSpan q t ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p
      =
    separatedKilledSpan q t p := by
  exact le_antisymm
    (inter_sliceKer_le_separatedKilledSpan_of_tail_linearIndependent
      (q := q) (t := t) (p := p) hLI)
    (separatedKilledSpan_le_inter_sliceKer (q := q) (t := t) (p := p))

theorem finrank_inter_sliceKer_eq_card_killed_of_nonzero_of_tail_linearIndependent
    (q : Fin m → Tensor [n2])
    (t : Fin m → Tensor [n3, n4])
    (p : Tensor [n2])
    (hq : ∀ i : Fin m, q i ≠ 0)
    (hLI : LinearIndependent F2 t) :
    Module.finrank F2
        ↥(separatedSpan q t ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    Fintype.card {i : Fin m // tensorPairingDims [n2] (q i) p = 0} := by
  classical
  rw [inter_sliceKer_eq_separatedKilledSpan_of_tail_linearIndependent
    (q := q) (t := t) (p := p) hLI]
  have hsepLI :
      LinearIndependent F2 (separatedGenerator q t) :=
    linearIndependent_separatedGenerator_of_nonzero_of_tail_linearIndependent
      (q := q) (t := t) hq hLI
  have hKilledLI :
      LinearIndependent F2 (separatedKilledFamily q t p) := by
    change
      LinearIndependent F2
        (separatedGenerator q t ∘
          fun i : {i : Fin m // tensorPairingDims [n2] (q i) p = 0} => i.1)
    exact hsepLI.comp
      (fun i : {i : Fin m // tensorPairingDims [n2] (q i) p = 0} => i.1)
      Subtype.val_injective
  change
    Module.finrank F2
        ↥(Submodule.span F2 (Set.range (separatedKilledFamily q t p)))
      =
    Fintype.card {i : Fin m // tensorPairingDims [n2] (q i) p = 0}
  exact finrank_span_eq_card hKilledLI

end SeparatedLocalTheorem

section TriangleCodebook

variable {n2 n3 n4 : ℕ}

def triangleHead (a b : Tensor [n2]) : Fin 3 → Tensor [n2] :=
  ![a, b, a + b]

def triangleSpan
    (a b : Tensor [n2]) (t : Fin 3 → Tensor [n3, n4]) :
    Submodule F2 (Tensor [n2, n3, n4]) :=
  separatedSpan (triangleHead a b) t

def triangleKilledIndex (a b : Tensor [n2]) (p : Tensor [n2]) : Fin 3 :=
  if tensorPairingDims [n2] a p = 0 then 0
  else if tensorPairingDims [n2] b p = 0 then 1 else 2

theorem exists_idx_eq_one_of_ne_zero
    {dims : List ℕ} {x : Tensor dims} (hx : x ≠ 0) :
    ∃ idx : Idx dims, x idx = 1 := by
  classical
  by_contra h
  have hzero : ∀ idx : Idx dims, x idx = 0 := by
    intro idx
    rcases zmod2_eq_zero_or_one (x idx) with h0 | h1
    · exact h0
    · exfalso
      exact h ⟨idx, h1⟩
  exact hx <| by
    ext idx
    exact hzero idx

theorem tensorConcat_ne_zero_of_ne_zero
    {dims₁ dims₂ : List ℕ}
    {x : Tensor dims₁} {y : Tensor dims₂}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    tensorConcat dims₁ dims₂ x y ≠ 0 := by
  rcases exists_idx_eq_one_of_ne_zero hx with ⟨idx₁, hx1⟩
  rcases exists_idx_eq_one_of_ne_zero hy with ⟨idx₂, hy1⟩
  intro hxy
  have hval := congrFun hxy (appendIdx dims₁ dims₂ idx₁ idx₂)
  simp [tensorConcat_appendIdx, hx1, hy1] at hval

@[simp] theorem tensorPairingDims_add_left
    (q₁ q₂ p : Tensor [n2]) :
    tensorPairingDims [n2] (q₁ + q₂) p =
      tensorPairingDims [n2] q₁ p + tensorPairingDims [n2] q₂ p := by
  simp [tensorPairingDims_apply]

theorem eq_zero_iff_false_of_eq_one {x : F2} (hx : x = 1) :
    x = 0 ↔ False := by
  constructor
  · intro hx0
    simp [hx] at hx0
  · intro hfalse
    cases hfalse

@[simp] theorem triangleHead_zero
    (a b : Tensor [n2]) :
    triangleHead a b 0 = a := by
  simp [triangleHead]

@[simp] theorem triangleHead_one
    (a b : Tensor [n2]) :
    triangleHead a b 1 = b := by
  simp [triangleHead]

@[simp] theorem triangleHead_two
    (a b : Tensor [n2]) :
    triangleHead a b 2 = a + b := by
  simp [triangleHead]

@[simp] theorem tensorPairingDims_triangleHead_two
    (a b p : Tensor [n2]) :
    tensorPairingDims [n2] (triangleHead a b 2) p =
      tensorPairingDims [n2] a p + tensorPairingDims [n2] b p := by
  simp [triangleHead]

theorem triangleKilledFinset_eq_singleton_of_not_both_zero
    (a b : Tensor [n2]) (p : Tensor [n2])
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    separatedKilledFinset (triangleHead a b) p = {triangleKilledIndex a b p} := by
  rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] a p) with ha0 | ha1
  · rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] b p) with hb0 | hb1
    · exact (hgood ⟨ha0, hb0⟩).elim
    · have h2 : tensorPairingDims [n2] (triangleHead a b 2) p = 1 := by
        simp [triangleHead, ha0, hb1]
      have hi0 : triangleKilledIndex a b p = 0 := by
        simp [triangleKilledIndex, ha0]
      ext i
      fin_cases i
      · simp [mem_separatedKilledFinset, triangleHead, ha0, hi0]
      · simp [mem_separatedKilledFinset, triangleHead, hb1, hi0]
      · rw [mem_separatedKilledFinset]
        simpa [hi0] using
          (show tensorPairingDims [n2] (triangleHead a b (2 : Fin 3)) p = 0 ↔ False by
            rw [h2]
            simp)
  · rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] b p) with hb0 | hb1
    · have h2 : tensorPairingDims [n2] (triangleHead a b 2) p = 1 := by
        simp [triangleHead, ha1, hb0]
      have hi0 : triangleKilledIndex a b p = 1 := by
        simp [triangleKilledIndex, ha1, hb0]
      ext i
      fin_cases i
      · simp [mem_separatedKilledFinset, triangleHead, ha1, hi0]
      · simp [mem_separatedKilledFinset, triangleHead, hb0, hi0]
      · rw [mem_separatedKilledFinset]
        simpa [hi0] using
          (show tensorPairingDims [n2] (triangleHead a b (2 : Fin 3)) p = 0 ↔ False by
            rw [h2]
            simp)
    · have h2 : tensorPairingDims [n2] (triangleHead a b 2) p = 0 := by
        have : (1 : F2) + 1 = 0 := by decide
        simpa [triangleHead, ha1, hb1] using this
      have hi0 : triangleKilledIndex a b p = 2 := by
        simp [triangleKilledIndex, ha1, hb1]
      ext i
      fin_cases i
      · simp [mem_separatedKilledFinset, triangleHead, ha1, hi0]
      · simp [mem_separatedKilledFinset, triangleHead, hb1, hi0]
      · rw [mem_separatedKilledFinset]
        simpa [hi0] using
          (show tensorPairingDims [n2] (triangleHead a b (2 : Fin 3)) p = 0 ↔ True by
            rw [h2]
            simp)

theorem separatedKilledSpan_triangle_eq_span_singleton
    (a b : Tensor [n2]) (t : Fin 3 → Tensor [n3, n4]) (p : Tensor [n2])
    (hkill :
      separatedKilledFinset (triangleHead a b) p = {triangleKilledIndex a b p}) :
    separatedKilledSpan (triangleHead a b) t p =
      Submodule.span F2
        ({separatedGenerator (triangleHead a b) t (triangleKilledIndex a b p)} :
          Set (Tensor [n2, n3, n4])) := by
  rw [separatedKilledSpan_eq_killedSpan, hkill]
  congr
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp at hi
    subst i
    simp
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨triangleKilledIndex a b p, by simp, rfl⟩

theorem inter_sliceKer_eq_triangleLine_of_not_both_zero
    (a b : Tensor [n2])
    (t : Fin 3 → Tensor [n3, n4])
    (p : Tensor [n2])
    (hTailLI : LinearIndependent F2 t)
  (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    triangleSpan a b t ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p =
      Submodule.span F2
        ({separatedGenerator (triangleHead a b) t (triangleKilledIndex a b p)} :
          Set (Tensor [n2, n3, n4])) := by
  change
    separatedSpan (triangleHead a b) t ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p =
      Submodule.span F2
        ({separatedGenerator (triangleHead a b) t (triangleKilledIndex a b p)} :
          Set (Tensor [n2, n3, n4]))
  rw [inter_sliceKer_eq_separatedKilledSpan_of_tail_linearIndependent
    (q := triangleHead a b) (t := t) (p := p) hTailLI]
  exact separatedKilledSpan_triangle_eq_span_singleton
    (a := a) (b := b) (t := t) (p := p)
    (triangleKilledFinset_eq_singleton_of_not_both_zero
      (a := a) (b := b) (p := p) hgood)

theorem triangleHead_ne_zero
    (a b : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∀ i : Fin 3, triangleHead a b i ≠ 0 := by
  intro i
  fin_cases i
  · simpa [triangleHead] using ha
  · simpa [triangleHead] using hb
  · intro h
    exact hab ((tensor_add_eq_zero_iff_eq).1 (by simpa [triangleHead] using h))

theorem triangleGenerator_ne_zero_of_heads_and_tails
    (a b : Tensor [n2])
    (t : Fin 3 → Tensor [n3, n4])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hTailLI : LinearIndependent F2 t) :
    ∀ i : Fin 3, separatedGenerator (triangleHead a b) t i ≠ 0 := by
  intro i
  exact tensorConcat_ne_zero_of_ne_zero
    ((triangleHead_ne_zero (a := a) (b := b) ha hb hab) i)
    (hTailLI.ne_zero i)

theorem finrank_inter_sliceKer_triangle_eq_one_of_not_both_zero
    (a b : Tensor [n2])
    (t : Fin 3 → Tensor [n3, n4])
    (p : Tensor [n2])
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hTailLI : LinearIndependent F2 t)
    (hgood :
      ¬ (tensorPairingDims [n2] a p = 0 ∧ tensorPairingDims [n2] b p = 0)) :
    Module.finrank F2
      ↥(triangleSpan a b t ⊓ coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 1 := by
  have hq :
      ∀ i : Fin 3, triangleHead a b i ≠ 0 :=
    triangleHead_ne_zero (a := a) (b := b) ha hb hab
  change Module.finrank F2
      ↥(separatedSpan (triangleHead a b) t ⊓
        coreSliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) = 1
  rw [finrank_inter_sliceKer_eq_card_killed_of_nonzero_of_tail_linearIndependent
    (q := triangleHead a b) (t := t) (p := p) hq hTailLI]
  have hkill := triangleKilledFinset_eq_singleton_of_not_both_zero
    (a := a) (b := b) (p := p) hgood
  have hcard :
      Fintype.card {i : Fin 3 // tensorPairingDims [n2] (triangleHead a b i) p = 0} =
        (separatedKilledFinset (triangleHead a b) p).card := by
    exact Fintype.card_of_subtype
      (s := separatedKilledFinset (triangleHead a b) p)
      (H := by
        intro i
        simp [separatedKilledFinset])
  rw [hcard]
  simpa using congrArg Finset.card hkill

end TriangleCodebook

end

end UniqueGames.ConstantRegime
