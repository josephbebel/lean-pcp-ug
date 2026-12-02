import Invariance.Mossel.BooleanCube.Source

/-!
# The Walsh basis in the finite-source theorem

The constant function and the sign form a complete orthonormal ensemble
on a uniform bit. The binary multi-indices on a tensor prefix are
equivalent to Walsh support sets, so the finite-source low-degree
influences are the usual truncated Walsh sums.
-/

namespace Invariance.Mossel.BooleanNoise

open Boolean.Cube Probability Invariance.Mossel.FiniteProbabilityMass
open scoped BigOperators

noncomputable section

local notation "tensorEquiv" => nonemptyTensorPowerFinEquiv

def bitBasis (a : Fin 2) (b : Bool) : ℝ :=
  if a = 0 then 1 else sgn b

/-- The complete basis on a uniform bit is the constant and sign. -/
def bitEnsemble (P : FiniteProbabilityMass Bool)
    (hP : ∀ b, P.weight b = 1 / 2) : CompleteFiniteOrthonormalEnsemble P 1 where
  ensemble :=
    { basis := bitBasis
      basis_zero := by funext b; simp [bitBasis]
      orthonormal := by
        intro a b
        fin_cases a <;> fin_cases b <;>
          norm_num [FiniteProbabilityMass.avg, hP, bitBasis] }
  complete := by
    intro f
    funext b
    change (∑ a : Fin 2, P.avg (fun ω => f ω * bitBasis a ω) * bitBasis a b) = f b
    cases b <;> norm_num [FiniteProbabilityMass.avg, hP, bitBasis, Fin.sum_univ_two] <;> ring

lemma tensorPrefix_weight_uniform (P : ℕ → FiniteProbabilityMass Bool)
    (hP : ∀ i b, (P i).weight b = 1 / 2) (n : ℕ) (x : NonemptyTensorPowerType Bool n) :
    (tensorPrefixMass P n).weight x = (1 / 2 : ℝ) ^ (n + 1) := by
  induction n generalizing P with
  | zero =>
    change (P 0).weight x = _
    simpa using hP 0 x
  | succ n ih =>
    change (P 0).weight x.1 * (tensorPrefixMass (fun i => P (i + 1)) n).weight x.2 = _
    rw [hP, ih _ (fun i => hP (i + 1)) x.2]
    exact (pow_succ' (1 / 2 : ℝ) (n + 1)).symm

lemma tensorPrefix_avg_eq_cubeAvg (P : ℕ → FiniteProbabilityMass Bool)
    (hP : ∀ i b, (P i).weight b = 1 / 2) (n : ℕ) (f : Ω (Fin (n + 1)) → ℝ) :
    (tensorPrefixMass P n).avg (f ∘ tensorEquiv Bool n) = Boolean.Cube.avg f := by
  unfold FiniteProbabilityMass.avg Boolean.Cube.avg
  simp_rw [tensorPrefix_weight_uniform P hP n, Function.comp_apply]
  rw [← Finset.mul_sum, (tensorEquiv Bool n).sum_comp f]
  congr 1
  simp

lemma bitBasisTensor_eq_prod (P : ℕ → FiniteProbabilityMass Bool)
    (hP : ∀ i b, (P i).weight b = 1 / 2) (n : ℕ)
    (a : NonemptyTensorPowerType (Fin 2) n) (x : NonemptyTensorPowerType Bool n) :
    FiniteOrthonormalEnsemble.tensorPrefixBasis P
        (fun i => (bitEnsemble (P i) (hP i)).ensemble) n a x =
      ∏ i, bitBasis (tensorEquiv (Fin 2) n a i) (tensorEquiv Bool n x i) := by
  induction n generalizing P with
  | zero =>
    rw [Fin.prod_univ_one]
    rfl
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change bitBasis a.1 x.1 *
      FiniteOrthonormalEnsemble.tensorPrefixBasis (fun i => P (i + 1))
        (fun i => (bitEnsemble (P (i + 1)) (hP (i + 1))).ensemble) n a.2 x.2 = _
    rw [ih _ (fun i => hP (i + 1)) a.2 x.2]
    rfl

/-- A binary multi-index is determined by the coordinates using the sign. -/
def walshIndexEquiv (n : ℕ) : MultiIndex n 1 ≃ Finset (Fin n) where
  toFun a := Finset.univ.filter fun i => a i ≠ 0
  invFun S i := if i ∈ S then 1 else 0
  left_inv a := by
    funext i
    change (if i ∈ Finset.univ.filter (fun j => a j ≠ 0) then (1 : Fin 2) else 0) = a i
    have h : a i = 0 ∨ a i = 1 := by
      generalize a i = b
      fin_cases b <;> decide
    rcases h with h | h <;> simp [h]
  right_inv S := by
    ext i
    change i ∈ Finset.univ.filter (fun j => (if j ∈ S then (1 : Fin 2) else 0) ≠ 0) ↔ i ∈ S
    by_cases h : i ∈ S <;> simp [h]

lemma prefixCoefficientModel_coeff_eq_fhat (P : ℕ → FiniteProbabilityMass Bool)
    (hP : ∀ i b, (P i).weight b = 1 / 2) (n : ℕ) (f : Ω (Fin (n + 1)) → ℝ)
    (a : MultiIndex (n + 1) 1) :
    (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
      (fun i => bitEnsemble (P i) (hP i)) n (f ∘ tensorEquiv Bool n)).coeff a =
      fhat f (walshIndexEquiv (n + 1) a) := by
  let E := fun i => bitEnsemble (P i) (hP i)
  let b := (tensorEquiv (Fin 2) n).symm a
  change (tensorPrefixMass P n).avg
      (fun x => f (tensorEquiv Bool n x) *
        FiniteOrthonormalEnsemble.tensorPrefixBasis P (fun i => (E i).ensemble) n b x) = _
  have hb (x : NonemptyTensorPowerType Bool n) :
      FiniteOrthonormalEnsemble.tensorPrefixBasis P (fun i => (E i).ensemble) n b x =
        χ (walshIndexEquiv (n + 1) a) (tensorEquiv Bool n x) := by
    rw [bitBasisTensor_eq_prod P hP n]
    simp only [b, Equiv.apply_symm_apply]
    rw [χ]
    change (∏ i, bitBasis (a i) (tensorEquiv Bool n x i)) =
      ∏ i ∈ Finset.univ.filter (fun j => a j ≠ 0), sgn (tensorEquiv Bool n x i)
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : a i = 0 <;> simp [bitBasis, h]
  simp_rw [hb]
  exact tensorPrefix_avg_eq_cubeAvg P hP n
    (fun x => f x * χ (walshIndexEquiv (n + 1) a) x)

/-- The squared Walsh mass involving a coordinate at degrees at most `d`. -/
def walshLowDegreeInfluence {n : ℕ} (f : Ω (Fin n) → ℝ) (d : ℕ) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n), if S.card ≤ d ∧ i ∈ S then (fhat f S) ^ 2 else 0

theorem prefixCoefficientModel_lowDegreeInfluence_eq (P : ℕ → FiniteProbabilityMass Bool)
    (hP : ∀ i b, (P i).weight b = 1 / 2) (n : ℕ) (f : Ω (Fin (n + 1)) → ℝ)
    (d : ℕ) (i : Fin (n + 1)) :
    (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
      (fun j => bitEnsemble (P j) (hP j)) n (f ∘ tensorEquiv Bool n)).lowDegreeInfluence d i =
      walshLowDegreeInfluence f d i := by
  simp only [MultilinearCoefficientModel.lowDegreeInfluence, MultilinearCoefficientModel.coeffSq,
    prefixCoefficientModel_coeff_eq_fhat P hP, walshLowDegreeInfluence]
  let e := walshIndexEquiv (n + 1)
  rw [← e.sum_comp (fun S => if S.card ≤ d ∧ i ∈ S then (fhat f S) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if (e a).card ≤ d ∧ a i ≠ 0 then fhat f (e a) ^ 2 else 0) =
    (if (e a).card ≤ d ∧ i ∈ e a then fhat f (e a) ^ 2 else 0)
  simp [e, walshIndexEquiv]

end

end Invariance.Mossel.BooleanNoise
