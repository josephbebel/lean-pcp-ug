import Grassmann.BilinearForms.RankOne.Walk
import Grassmann.BilinearForms.Tensor.VectorEndpoint

/-!
# Spectrum of the rank-one tensor walk

The rank-one tensor walk on `F₂^{p×r×q}` adds a uniformly random pure tensor `a ⊗ b ⊗ c`
(`rankOneTensorWalk`). This file shows that every tensor character is an eigenfunction, with
eigenvalue (`rankOneTensorWalkBias A`) equal to the average over `b` of `2^{-rank A(·, b, ·)}`, and
computes the density of zero slices from the dimension of the slice space. It then determines the
top of the spectrum: every nonzero pure tensor frequency has eigenvalue exactly `3/4`, every nonzero
frequency has eigenvalue at most `3/4`, and every frequency that is neither zero nor pure has
eigenvalue at most `5/8` (`rankOneTensorWalkBias_le_five_eighths_of_not_pure`). Hence among nonzero
frequencies the eigenvalue `3/4` characterizes pure tensors.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The Walsh character `T ↦ (-1)^{⟨A, T⟩}` of a tensor frequency `A`, defined through the
`UV | W` flattening. -/
def tensorCharacter {p r q : ℕ} (A : TensorSpace p r q) :
    TensorSpace p r q → ℝ :=
  fun T => matrixCharacter (tensorFlattenUV p r q A) (tensorFlattenUV p r q T)

/-- The rank-one tensor walk: `f` is averaged over `T + a ⊗ b ⊗ c` for uniform `a`, `b`, `c`. -/
def rankOneTensorWalk {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    TensorSpace p r q → ℝ :=
  fun T => Probability.avg fun c : Fin q → F2 =>
    Probability.avg fun b : Fin r → F2 =>
      Probability.avg fun a : Fin p → F2 => f (T + pureTensor a b c)

/-- The eigenvalue of the character of `A` under the rank-one tensor walk: the average of the
character over pure tensors `a ⊗ b ⊗ c`. -/
def rankOneTensorWalkBias {p r q : ℕ} (A : TensorSpace p r q) : ℝ :=
  Probability.avg fun c : Fin q → F2 =>
    Probability.avg fun b : Fin r → F2 =>
      Probability.avg fun a : Fin p → F2 => tensorCharacter A (pureTensor a b c)

/-- Tensor characters turn tensor addition into multiplication. -/
theorem tensorCharacter_add {p r q : ℕ} (A S T : TensorSpace p r q) :
    tensorCharacter A (S + T) = tensorCharacter A S * tensorCharacter A T := by
  have hflatten : tensorFlattenUV p r q (S + T) =
      tensorFlattenUV p r q S + tensorFlattenUV p r q T := by
    rfl
  rw [tensorCharacter, hflatten, matrixCharacter_add_right]
  rfl

/-- Every tensor character is an eigenfunction of the rank-one tensor walk. -/
theorem rankOneTensorWalk_tensorCharacter {p r q : ℕ}
    (A T : TensorSpace p r q) :
    rankOneTensorWalk (tensorCharacter A) T =
      rankOneTensorWalkBias A * tensorCharacter A T := by
  unfold rankOneTensorWalk rankOneTensorWalkBias
  calc
    Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            tensorCharacter A (T + pureTensor a b c)))) =
      Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            tensorCharacter A T * tensorCharacter A (pureTensor a b c)))) := by
      apply Probability.avg_eq_of_const
      intro c
      apply Probability.avg_eq_of_const
      intro b
      apply Probability.avg_eq_of_const
      intro a
      rw [tensorCharacter_add]
    _ = Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          tensorCharacter A T *
            Probability.avg (fun a : Fin p → F2 =>
              tensorCharacter A (pureTensor a b c)))) := by
      apply Probability.avg_eq_of_const
      intro c
      apply Probability.avg_eq_of_const
      intro b
      rw [Probability.avg_mul_left]
    _ = Probability.avg (fun c : Fin q → F2 =>
        tensorCharacter A T *
          Probability.avg (fun b : Fin r → F2 =>
            Probability.avg (fun a : Fin p → F2 =>
              tensorCharacter A (pureTensor a b c)))) := by
      apply Probability.avg_eq_of_const
      intro c
      rw [Probability.avg_mul_left]
    _ = tensorCharacter A T *
        Probability.avg (fun c : Fin q → F2 =>
          Probability.avg (fun b : Fin r → F2 =>
            Probability.avg (fun a : Fin p → F2 =>
              tensorCharacter A (pureTensor a b c)))) := by
      rw [Probability.avg_mul_left]
    _ = rankOneTensorWalkBias A * tensorCharacter A T := by
      rw [rankOneTensorWalkBias]
      ring

/-- Fixing the middle tensor factor turns evaluation on a pure tensor into the
matrix character of the corresponding `V`-contraction. -/
theorem tensorCharacter_pureTensor_eq_matrixCharacter_contractV
    {p r q : ℕ} (A : TensorSpace p r q) (a : Fin p → F2)
    (b : Fin r → F2) (c : Fin q → F2) :
    tensorCharacter A (pureTensor a b c) =
      matrixCharacter (tensorContractV b A) (outerProduct a c) := by
  unfold tensorCharacter matrixCharacter
  rw [tensorFlattenUV_pureTensor]
  congr 1
  calc
    frobeniusPairing (tensorFlattenUV p r q A)
        (outerProduct (tensorPairVector a b) c) =
        frobeniusPairing (outerProduct (tensorPairVector a b) c)
          (tensorFlattenUV p r q A) :=
      frobeniusPairing_comm _ _
    _ = dotProduct c
        (rowReadout (tensorPairVector a b) (tensorFlattenUV p r q A)) :=
      frobeniusPairing_outerProduct_eq_dotProduct_rowReadout _ _ _
    _ = dotProduct c (tensorUVReadout a b A) := by
      rw [rowReadout_tensorFlattenUV_tensorPairVector]
    _ = dotProduct c (rowReadout a (tensorContractV b A)) := by
      rw [tensorUVReadout_eq_rowReadout_contractV]
    _ = frobeniusPairing (outerProduct a c) (tensorContractV b A) :=
      (frobeniusPairing_outerProduct_eq_dotProduct_rowReadout _ _ _).symm
    _ = frobeniusPairing (tensorContractV b A) (outerProduct a c) :=
      frobeniusPairing_comm _ _

/-- The tensor-walk eigenvalue of `A` is the average over `b ∈ F₂^r` of `2^{-rank A(·, b, ·)}`,
where `A(·, b, ·)` is the middle-coordinate slice. -/
theorem rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV
    {p r q : ℕ} (A : TensorSpace p r q) :
    rankOneTensorWalkBias A =
      Probability.avg (fun b : Fin r → F2 => ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹) := by
  unfold rankOneTensorWalkBias
  rw [Probability.avg_avg_comm]
  apply Probability.avg_eq_of_const
  intro b
  calc
    Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun a : Fin p → F2 => tensorCharacter A (pureTensor a b c))) =
        rankOneMatrixWalk (matrixCharacter (tensorContractV b A))
          (0 : MatrixSpace p q) := by
      unfold rankOneMatrixWalk
      apply Probability.avg_eq_of_const
      intro c
      apply Probability.avg_eq_of_const
      intro a
      rw [zero_add, tensorCharacter_pureTensor_eq_matrixCharacter_contractV]
    _ = ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹ *
        matrixCharacter (tensorContractV b A) (0 : MatrixSpace p q) :=
      rankOneMatrixWalk_matrixCharacter _ _
    _ = ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹ := by
      simp [matrixCharacter]

/-- The family of middle-coordinate contractions of a tensor, as a linear map. -/
def tensorContractVLinearMap {p r q : ℕ} (A : TensorSpace p r q) :
    (Fin r → F2) →ₗ[F2] MatrixSpace p q where
  toFun b := tensorContractV b A
  map_add' b d := by
    ext i k
    simp [tensorContractV, add_mul, Finset.sum_add_distrib]
  map_smul' s b := by
    ext i k
    simp [tensorContractV, Finset.mul_sum, mul_assoc]

@[simp] theorem tensorContractVLinearMap_apply {p r q : ℕ}
    (A : TensorSpace p r q) (b : Fin r → F2) :
    tensorContractVLinearMap A b = tensorContractV b A := by
  rfl

/-- The density of `b` with zero slice `A(·, b, ·)` is `2^{-d}`, where `d` is the dimension of the
space of slices. -/
theorem avg_tensorContractV_zero_indicator {p r q : ℕ} (A : TensorSpace p r q) :
    Probability.avg (fun b : Fin r → F2 =>
      if tensorContractV b A = 0 then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)))⁻¹ := by
  rw [Probability.avg_dite_indicator]
  rw [← Fintype.card_subtype (fun b : Fin r → F2 => tensorContractV b A = 0)]
  let e : {b : Fin r → F2 // tensorContractV b A = 0} ≃
      LinearMap.ker (tensorContractVLinearMap A) := {
    toFun b := ⟨b.1, by
      rw [LinearMap.mem_ker]
      exact b.2⟩
    invFun b := ⟨b.1, by
      change tensorContractVLinearMap A b.1 = 0
      exact (LinearMap.mem_ker.mp b.2)⟩
    left_inv b := by rfl
    right_inv b := by rfl }
  rw [Fintype.card_congr e]
  change (Fintype.card (LinearMap.ker (tensorContractVLinearMap A)) : ℝ) /
    Fintype.card (Fin r → F2) =
      ((2 : ℝ) ^
        Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)))⁻¹
  have hkernel : Fintype.card (LinearMap.ker (tensorContractVLinearMap A)) =
      2 ^ Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A)) := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    norm_num
  have hdomain : Fintype.card (Fin r → F2) = 2 ^ r := by
    rw [Module.card_eq_pow_finrank (K := F2) (V := Fin r → F2)]
    norm_num
  have hdimension :
      Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)) +
          Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A)) = r := by
    have h := (tensorContractVLinearMap A).finrank_range_add_finrank_ker
    simpa using h
  have hpow :
      (2 : ℝ) ^ Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)) *
          (2 : ℝ) ^ Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A)) =
        (2 : ℝ) ^ r := by
    calc
      (2 : ℝ) ^ Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)) *
          (2 : ℝ) ^ Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A)) =
          (2 : ℝ) ^
            (Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)) +
              Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A))) := by
        rw [pow_add]
      _ = (2 : ℝ) ^ r := congrArg (fun n : ℕ => (2 : ℝ) ^ n) hdimension
  rw [hkernel, hdomain]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℝ) ^ Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A)) /
        (2 : ℝ) ^ r =
        (2 : ℝ) ^ Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A)) /
          ((2 : ℝ) ^ Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)) *
            (2 : ℝ) ^ Module.finrank F2
              (LinearMap.ker (tensorContractVLinearMap A))) := by
      exact congrArg
        (fun x : ℝ =>
          (2 : ℝ) ^ Module.finrank F2 (LinearMap.ker (tensorContractVLinearMap A)) / x)
        hpow.symm
    _ = ((2 : ℝ) ^
        Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A)))⁻¹ := by
      field_simp

/-- The flattened dot product of two decomposable `UV` vectors factors into
the product of their two coordinate dot products. -/
theorem dotProduct_tensorPairVector {p r : ℕ}
    (a x : Fin p → F2) (b y : Fin r → F2) :
    dotProduct (tensorPairVector a b) (tensorPairVector x y) =
      dotProduct a x * dotProduct b y := by
  simp only [dotProduct, tensorPairVector]
  rw [(finProdFinEquiv.symm.sum_comp (fun ij : Fin p × Fin r =>
    a ij.1 * b ij.2 * (x ij.1 * y ij.2)))]
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin p, ∑ j : Fin r, a i * b j * (x i * y j)) =
        ∑ i : Fin p, (a i * x i) * ∑ j : Fin r, b j * y j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i : Fin p, a i * x i) * ∑ j : Fin r, b j * y j := by
      rw [Finset.sum_mul]

/-- Pairing two pure tensor frequencies is the product of the three scalar
factor pairings. -/
theorem tensorCharacter_pureTensor {p r q : ℕ}
    (a x : Fin p → F2) (b y : Fin r → F2) (c z : Fin q → F2) :
    tensorCharacter (pureTensor a b c) (pureTensor x y z) =
      Grassmann.f2Sign
        (dotProduct a x * dotProduct b y * dotProduct c z) := by
  rw [tensorCharacter, tensorFlattenUV_pureTensor, tensorFlattenUV_pureTensor]
  rw [matrixCharacter_outerProduct, rowReadout_outerProduct]
  rw [show dotProduct c (fun j =>
      dotProduct (tensorPairVector a b) (tensorPairVector x y) * z j) =
      dotProduct (tensorPairVector a b) (tensorPairVector x y) * dotProduct c z by
    simp only [dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring]
  rw [dotProduct_tensorPairVector]

/-- A nonzero binary functional vanishes on exactly half of its domain. -/
theorem avg_dotProduct_zero_indicator_eq_half {n : ℕ} (w : NonzeroVector n) :
    Probability.avg (fun x : Fin n → F2 =>
      if dotProduct w.1 x = 0 then (1 : ℝ) else 0) = 1 / 2 := by
  have hpoint : (fun x : Fin n → F2 =>
      if dotProduct w.1 x = 0 then (1 : ℝ) else 0) =
      fun x => 1 / 2 + 1 / 2 *
        Grassmann.f2Sign (dotProduct w.1 x) := by
    funext x
    rcases f2_eq_zero_or_one (dotProduct w.1 x) with hzero | hone
    · norm_num [hzero, Grassmann.f2Sign_zero]
    · norm_num [hone, Grassmann.f2Sign_one]
  rw [hpoint, Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
  rw [avg_f2Sign_dotProduct_eq_zero w.1 w.2]
  norm_num

/-- Tensor-walk spectrum, pure case: every nonzero pure tensor frequency has rank-one tensor-walk
eigenvalue exactly `3/4`. -/
theorem rankOneTensorWalkBias_pureTensor_eq_three_quarters
    {p r q : ℕ} (a : NonzeroVector p) (b : NonzeroVector r)
    (c : NonzeroVector q) :
    rankOneTensorWalkBias (pureTensor a.1 b.1 c.1) = 3 / 4 := by
  unfold rankOneTensorWalkBias
  rw [show (fun z : Fin q → F2 =>
      Probability.avg (fun y : Fin r → F2 =>
        Probability.avg (fun x : Fin p → F2 =>
          tensorCharacter (pureTensor a.1 b.1 c.1) (pureTensor x y z)))) =
      fun z => if dotProduct c.1 z = 0 then 1 else 1 / 2 by
    funext z
    rw [show (fun y : Fin r → F2 =>
        Probability.avg (fun x : Fin p → F2 =>
          tensorCharacter (pureTensor a.1 b.1 c.1) (pureTensor x y z))) =
        fun y => if dotProduct b.1 y * dotProduct c.1 z = 0 then 1 else 0 by
      funext y
      rw [show (fun x : Fin p → F2 =>
          tensorCharacter (pureTensor a.1 b.1 c.1) (pureTensor x y z)) =
          fun x => Grassmann.f2Sign
            (dotProduct a.1 x * (dotProduct b.1 y * dotProduct c.1 z)) by
        funext x
        rw [tensorCharacter_pureTensor]
        congr 1
        ring]
      by_cases hscalar : dotProduct b.1 y * dotProduct c.1 z = 0
      · rw [ite_eq_left hscalar]
        rw [show (fun x : Fin p → F2 =>
            Grassmann.f2Sign
              (dotProduct a.1 x * (dotProduct b.1 y * dotProduct c.1 z))) =
            fun _ => 1 by
          funext x
          rw [hscalar, mul_zero, Grassmann.f2Sign_zero]]
        exact Probability.avg_const 1
      · rw [ite_eq_right hscalar]
        have hscalarOne : dotProduct b.1 y * dotProduct c.1 z = 1 := by
          rcases f2_eq_zero_or_one (dotProduct b.1 y * dotProduct c.1 z) with
            hzero | hone
          · exact (hscalar hzero).elim
          · exact hone
        rw [show (fun x : Fin p → F2 =>
            Grassmann.f2Sign
              (dotProduct a.1 x * (dotProduct b.1 y * dotProduct c.1 z))) =
            fun x => Grassmann.f2Sign (dotProduct a.1 x) by
          funext x
          rw [hscalarOne, mul_one]]
        exact avg_f2Sign_dotProduct_eq_zero a.1 a.2]
    by_cases hz : dotProduct c.1 z = 0
    · rw [ite_eq_left hz]
      rw [show (fun y : Fin r → F2 =>
          if dotProduct b.1 y * dotProduct c.1 z = 0 then (1 : ℝ) else 0) =
          fun _ => 1 by
        funext y
        simp [hz]]
      exact Probability.avg_const 1
    · rw [ite_eq_right hz]
      have hzOne : dotProduct c.1 z = 1 := by
        rcases f2_eq_zero_or_one (dotProduct c.1 z) with hzero | hone
        · exact (hz hzero).elim
        · exact hone
      rw [show (fun y : Fin r → F2 =>
          if dotProduct b.1 y * dotProduct c.1 z = 0 then (1 : ℝ) else 0) =
          fun y => if dotProduct b.1 y = 0 then 1 else 0 by
        funext y
        rw [hzOne, mul_one]]
      exact avg_dotProduct_zero_indicator_eq_half b]
  rw [show (fun z : Fin q → F2 =>
      if dotProduct c.1 z = 0 then (1 : ℝ) else 1 / 2) =
      fun z => 1 / 2 + 1 / 2 *
        (if dotProduct c.1 z = 0 then 1 else 0) by
    funext z
    by_cases hz : dotProduct c.1 z = 0 <;> norm_num [hz]]
  rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
  rw [avg_dotProduct_zero_indicator_eq_half c]
  norm_num

/-- Tensor-walk spectrum, universal bound: every nonzero tensor frequency has rank-one tensor-walk
eigenvalue at most `3/4`. -/
theorem rankOneTensorWalkBias_le_three_quarters_of_ne_zero
    {p r q : ℕ} (A : TensorSpace p r q) (hA : A ≠ 0) :
    rankOneTensorWalkBias A ≤ 3 / 4 := by
  obtain ⟨i, j, k, hijk⟩ : ∃ i j k, A i j k ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    funext i j k
    exact h i j k
  let w : NonzeroVector r := ⟨fun j' => A i j' k, by
    intro hw
    exact hijk (congrFun hw j)⟩
  have hzeroSlices :
      Probability.avg (fun b : Fin r → F2 =>
        if tensorContractV b A = 0 then (1 : ℝ) else 0) ≤ 1 / 2 := by
    calc
      Probability.avg (fun b : Fin r → F2 =>
          if tensorContractV b A = 0 then (1 : ℝ) else 0) ≤
          Probability.avg (fun b : Fin r → F2 =>
            if dotProduct w.1 b = 0 then (1 : ℝ) else 0) := by
        apply Probability.avg_le_avg
        intro b
        by_cases hslice : tensorContractV b A = 0
        · rw [ite_eq_left hslice]
          have hentry := congrFun (congrFun hslice i) k
          have hdot : dotProduct w.1 b = 0 := by
            change dotProduct (fun j' => A i j' k) b = 0
            rw [dotProduct_comm]
            exact hentry
          rw [ite_eq_left hdot]
        · rw [ite_eq_right hslice]
          split <;> norm_num
      _ = 1 / 2 := avg_dotProduct_zero_indicator_eq_half w
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  calc
    Probability.avg (fun b : Fin r → F2 =>
        ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹) ≤
        Probability.avg (fun b : Fin r → F2 =>
          1 / 2 + 1 / 2 *
            (if tensorContractV b A = 0 then (1 : ℝ) else 0)) := by
      apply Probability.avg_le_avg
      intro b
      by_cases hslice : tensorContractV b A = 0
      · simp [hslice]
        norm_num
      · rw [ite_eq_right hslice, mul_zero, add_zero]
        have hrankZero : (tensorContractV b A).rank ≠ 0 := by
          intro hrank
          exact hslice (matrix_eq_zero_of_rank_eq_zero _ hrank)
        have hrankPos : 1 ≤ (tensorContractV b A).rank :=
          Nat.one_le_iff_ne_zero.mpr hrankZero
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (tensorContractV b A).rank := by
          calc
            (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (tensorContractV b A).rank :=
              pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hrankPos
        calc
          ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹ ≤ (2 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) hpow
          _ = 1 / 2 := by norm_num
    _ = 1 / 2 + 1 / 2 *
        Probability.avg (fun b : Fin r → F2 =>
          if tensorContractV b A = 0 then (1 : ℝ) else 0) := by
      rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
    _ ≤ 3 / 4 := by
      nlinarith

/-- Tensor-walk spectrum, slice space of dimension at least two: then the rank-one tensor-walk
eigenvalue is at most `5/8`. -/
theorem rankOneTensorWalkBias_le_five_eighths_of_two_le_sliceFinrank
    {p r q : ℕ} (A : TensorSpace p r q)
    (hdim : 2 ≤ Module.finrank F2
      (LinearMap.range (tensorContractVLinearMap A))) :
    rankOneTensorWalkBias A ≤ 5 / 8 := by
  have hpow : (4 : ℝ) ≤
      (2 : ℝ) ^ Module.finrank F2
        (LinearMap.range (tensorContractVLinearMap A)) := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ Module.finrank F2
          (LinearMap.range (tensorContractVLinearMap A)) :=
        pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hdim
  have hzeroSlices :
      Probability.avg (fun b : Fin r → F2 =>
        if tensorContractV b A = 0 then (1 : ℝ) else 0) ≤ 1 / 4 := by
    rw [avg_tensorContractV_zero_indicator]
    calc
      ((2 : ℝ) ^ Module.finrank F2
          (LinearMap.range (tensorContractVLinearMap A)))⁻¹ ≤ (4 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hpow
      _ = 1 / 4 := by norm_num
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  calc
    Probability.avg (fun b : Fin r → F2 =>
        ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹) ≤
        Probability.avg (fun b : Fin r → F2 =>
          1 / 2 + 1 / 2 *
            (if tensorContractV b A = 0 then (1 : ℝ) else 0)) := by
      apply Probability.avg_le_avg
      intro b
      by_cases hslice : tensorContractV b A = 0
      · simp [hslice]
        norm_num
      · rw [ite_eq_right hslice, mul_zero, add_zero]
        have hrankZero : (tensorContractV b A).rank ≠ 0 := by
          intro hrank
          exact hslice (matrix_eq_zero_of_rank_eq_zero _ hrank)
        have hrankPos : 1 ≤ (tensorContractV b A).rank :=
          Nat.one_le_iff_ne_zero.mpr hrankZero
        have hslicePow : (2 : ℝ) ≤ (2 : ℝ) ^ (tensorContractV b A).rank := by
          calc
            (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (tensorContractV b A).rank :=
              pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hrankPos
        calc
          ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹ ≤ (2 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) hslicePow
          _ = 1 / 2 := by norm_num
    _ = 1 / 2 + 1 / 2 *
        Probability.avg (fun b : Fin r → F2 =>
          if tensorContractV b A = 0 then (1 : ℝ) else 0) := by
      rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
    _ ≤ 5 / 8 := by
      nlinarith

/-- Tensor-walk spectrum, slice space of dimension one: a nonzero tensor whose middle-coordinate
slices span a one-dimensional space is `tensorOfV v M` for some nonzero `v ∈ F₂^r` and some
nonzero matrix `M`. -/
theorem exists_tensorOfV_eq_of_sliceFinrank_eq_one
    {p r q : ℕ} (A : TensorSpace p r q) (hA : A ≠ 0)
    (hdim : Module.finrank F2
      (LinearMap.range (tensorContractVLinearMap A)) = 1) :
    ∃ v : NonzeroVector r, ∃ M : MatrixSpace p q,
      M ≠ 0 ∧ A = tensorOfV v.1 M := by
  obtain ⟨i, j, k, hijk⟩ : ∃ i j k, A i j k ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    funext i j k
    exact h i j k
  let b₀ : Fin r → F2 := Pi.single j 1
  let M : MatrixSpace p q := tensorContractV b₀ A
  have hMentry : M i k = A i j k := by
    simp [M, b₀, tensorContractV, Pi.single_apply]
  have hM : M ≠ 0 := by
    intro hzero
    exact hijk (hMentry ▸ congrFun (congrFun hzero i) k)
  let MRange : LinearMap.range (tensorContractVLinearMap A) :=
    ⟨M, ⟨b₀, rfl⟩⟩
  have hMRange : MRange ≠ 0 := by
    intro hzero
    exact hM (congrArg Subtype.val hzero)
  have hspan : ∀ S : LinearMap.range (tensorContractVLinearMap A),
      ∃ c : F2, c • MRange = S :=
    (finrank_eq_one_iff_of_nonzero' MRange hMRange).mp hdim
  have hMentryOne : M i k = 1 := by
    have hMentryNe : M i k ≠ 0 := by
      rw [hMentry]
      exact hijk
    rcases f2_eq_zero_or_one (M i k) with hzero | hone
    · exact (hMentryNe hzero).elim
    · exact hone
  let v : NonzeroVector r := ⟨fun j' => A i j' k, by
    intro hzero
    exact hijk (congrFun hzero j)⟩
  refine ⟨v, M, hM, ?_⟩
  ext i' j' k'
  let b : Fin r → F2 := Pi.single j' 1
  let SRange : LinearMap.range (tensorContractVLinearMap A) :=
    ⟨tensorContractV b A, ⟨b, rfl⟩⟩
  obtain ⟨c, hc⟩ := hspan SRange
  have hcval : c • M = tensorContractV b A := congrArg Subtype.val hc
  have hcoefficient : c = dotProduct v.1 b := by
    have hentry := congrFun (congrFun hcval i) k
    have hcontract : tensorContractV b A i k = dotProduct v.1 b := by
      change (∑ j'', b j'' * A i j'' k) = dotProduct v.1 b
      rw [dotProduct_comm]
      rfl
    change c * M i k = tensorContractV b A i k at hentry
    rw [hMentryOne, mul_one, hcontract] at hentry
    exact hentry
  have hslice : tensorContractV b A = dotProduct v.1 b • M := by
    rw [← hcoefficient]
    exact hcval.symm
  have hentry := congrFun (congrFun hslice i') k'
  simpa [b, v, tensorContractV, dotProduct, Pi.single_apply, tensorOfV] using hentry

/-- Tensor-walk spectrum, slice space of dimension one: for nonzero `v`, the eigenvalue of
`tensorOfV v M` is `1/2 + 2^{-rank M}/2`, the average of the zero-slice value `1` and the matrix
value `2^{-rank M}`. -/
theorem rankOneTensorWalkBias_tensorOfV
    {p r q : ℕ} (v : NonzeroVector r) (M : MatrixSpace p q) :
    rankOneTensorWalkBias (tensorOfV v.1 M) =
      1 / 2 + 1 / 2 * ((2 : ℝ) ^ M.rank)⁻¹ := by
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  rw [show (fun b : Fin r → F2 =>
      ((2 : ℝ) ^ (tensorContractV b (tensorOfV v.1 M)).rank)⁻¹) =
      fun b => if dotProduct v.1 b = 0 then 1 else ((2 : ℝ) ^ M.rank)⁻¹ by
    funext b
    by_cases hdot : dotProduct v.1 b = 0
    · rw [ite_eq_left hdot]
      have hdot' : dotProduct b v.1 = 0 := by
        rw [dotProduct_comm]
        exact hdot
      have hslice : tensorContractV b (tensorOfV v.1 M) = 0 := by
        ext i k
        simp [hdot']
      rw [hslice]
      norm_num
    · rw [ite_eq_right hdot]
      have hdotOne : dotProduct v.1 b = 1 := by
        rcases f2_eq_zero_or_one (dotProduct v.1 b) with hzero | hone
        · exact (hdot hzero).elim
        · exact hone
      have hdotOne' : dotProduct b v.1 = 1 := by
        rw [dotProduct_comm]
        exact hdotOne
      simp [hdotOne']]
  rw [show (fun b : Fin r → F2 =>
      if dotProduct v.1 b = 0 then (1 : ℝ) else ((2 : ℝ) ^ M.rank)⁻¹) =
      fun b => ((2 : ℝ) ^ M.rank)⁻¹ +
        (1 - ((2 : ℝ) ^ M.rank)⁻¹) *
          (if dotProduct v.1 b = 0 then 1 else 0) by
    funext b
    by_cases hdot : dotProduct v.1 b = 0
    · simp [hdot]
    · simp [hdot]]
  rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
  rw [avg_dotProduct_zero_indicator_eq_half v]
  ring

/-- Tensor-walk spectrum, non-pure gap: every tensor frequency that is neither zero nor pure has
rank-one tensor-walk eigenvalue at most `5/8`. -/
theorem rankOneTensorWalkBias_le_five_eighths_of_not_pure
    {p r q : ℕ} (A : TensorSpace p r q)
    (hnotPure : ¬ IsPureTensorFrequency A) :
    rankOneTensorWalkBias A ≤ 5 / 8 := by
  have hA : A ≠ 0 := by
    intro hzero
    exact hnotPure (Or.inl hzero)
  let d := Module.finrank F2 (LinearMap.range (tensorContractVLinearMap A))
  by_cases hdimHigh : 2 ≤ d
  · exact rankOneTensorWalkBias_le_five_eighths_of_two_le_sliceFinrank A hdimHigh
  · have hdimNe : d ≠ 0 := by
      intro hdimZero
      have hrange : LinearMap.range (tensorContractVLinearMap A) = ⊥ :=
        Submodule.finrank_eq_zero.mp hdimZero
      obtain ⟨i, j, k, hijk⟩ : ∃ i j k, A i j k ≠ 0 := by
        by_contra h
        push Not at h
        apply hA
        funext i j k
        exact h i j k
      let b : Fin r → F2 := Pi.single j 1
      have hmem : tensorContractVLinearMap A b ∈
          LinearMap.range (tensorContractVLinearMap A) := ⟨b, rfl⟩
      rw [hrange] at hmem
      have hslice : tensorContractV b A = 0 := hmem
      have hentry := congrFun (congrFun hslice i) k
      have hzero : A i j k = 0 := by
        simpa [b, tensorContractV, Pi.single_apply] using hentry
      exact hijk hzero
    have hdimOne : d = 1 := by omega
    obtain ⟨v, M, hM, hAM⟩ :=
      exists_tensorOfV_eq_of_sliceFinrank_eq_one A hA hdimOne
    by_cases hrankHigh : 2 ≤ M.rank
    · have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ M.rank := by
        calc
          (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ M.rank :=
            pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hrankHigh
      have hinv : ((2 : ℝ) ^ M.rank)⁻¹ ≤ 1 / 4 := by
        calc
          ((2 : ℝ) ^ M.rank)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
          _ = 1 / 4 := by norm_num
      rw [hAM, rankOneTensorWalkBias_tensorOfV]
      nlinarith
    · have hrankLe : M.rank ≤ 1 := by omega
      obtain ⟨u, w, hu, hw, hMouter⟩ :=
        exists_outerProduct_eq_of_rank_le_one M hM hrankLe
      exfalso
      apply hnotPure
      refine Or.inr ⟨⟨u, hu⟩, v, ⟨w, hw⟩, ?_⟩
      rw [hAM, hMouter]
      ext i j k
      simp only [tensorOfV, outerProduct, pureTensor]
      ring

/-- Tensor-walk spectrum, extremizers: a nonzero tensor frequency has rank-one tensor-walk
eigenvalue exactly `3/4` if and only if it is pure. -/
theorem rankOneTensorWalkBias_eq_three_quarters_iff_isPureTensorFrequency
    {p r q : ℕ} (A : TensorSpace p r q) (hA : A ≠ 0) :
    rankOneTensorWalkBias A = 3 / 4 ↔ IsPureTensorFrequency A := by
  constructor
  · intro hbias
    by_contra hnotPure
    have hgap := rankOneTensorWalkBias_le_five_eighths_of_not_pure A hnotPure
    rw [hbias] at hgap
    norm_num at hgap
  · rintro (hzero | ⟨a, b, c, hfrequency⟩)
    · exact (hA hzero).elim
    · rw [hfrequency]
      exact rankOneTensorWalkBias_pureTensor_eq_three_quarters a b c

end
end Grassmann.BilinearForms
