import Boolean.Friedgut.Basics
import Boolean.Cube.Parseval

/-!
# Dictionary between `Finset (Fin n)` cube points and `Fin n → Bool` cube points

The Kindler–Safra files work on `Finset (Fin n)`; the cube toolkit (`Boolean.cubeMeanP`,
`Boolean.MultilinearPoly.cubeFourierCoeff`) works on `Fin n → Bool`. Under the equivalence
`boolEquiv`, `μ_p` expectations agree (`expect_eq`, `expect_sq_eq`), characters and Fourier
coefficients agree up to the sign `(-1)^|S|` (`chi_eq`, `fhat_eq`), and Parseval transfers
(`sum_fhat_sq`).
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ}

/-- Characteristic vector of a finite set. -/
def toBool (x : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ x)

/-- The set of coordinates equal to `true`. -/
def ofBool (y : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => y i = true

@[simp] theorem toBool_ofBool (y : Fin n → Bool) : toBool (ofBool y) = y := by
  funext i; simp [toBool, ofBool]

@[simp] theorem ofBool_toBool (x : Finset (Fin n)) : ofBool (toBool x) = x := by
  ext i; simp [toBool, ofBool]

/-- The equivalence between sets and Boolean vectors. -/
def boolEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := toBool
  invFun := ofBool
  left_inv := ofBool_toBool
  right_inv := toBool_ofBool

theorem pointMass_eq (p : ℝ) (x : Finset (Fin n)) :
    pointMass p x = ∏ i, if toBool x i then p else 1 - p := by
  rw [pointMass_eq_prod]; simp [toBool]

theorem sum_boolEquiv (g : (Fin n → Bool) → ℝ) :
    ∑ x : Finset (Fin n), g (toBool x) = ∑ y : Fin n → Bool, g y :=
  Fintype.sum_equiv (boolEquiv n) _ _ (fun _ => rfl)

theorem expect_eq (p : ℝ) (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p f = Boolean.cubeMeanP n p (f ∘ ofBool) := by
  unfold Boolean.Friedgut.expect Boolean.cubeMeanP
  rw [← sum_boolEquiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pointMass_eq, mul_comm]; simp

theorem expect_sq_eq (p : ℝ) (f : Finset (Fin n) → ℝ) :
    Boolean.Friedgut.expect p (fun x => f x ^ 2) = Boolean.cubeL2Sq n p (f ∘ ofBool) := by
  rw [expect_eq, ← Boolean.cubeMeanP_sq_eq_cubeL2Sq]; rfl

theorem chi_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (S x : Finset (Fin n)) :
    chi p S x = (-1) ^ S.card * Boolean.MultilinearPoly.cubeCharacter n p S (toBool x) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  unfold chi Boolean.MultilinearPoly.cubeCharacter
  rw [← Finset.prod_const (b := (-1 : ℝ)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hs : Real.sqrt (p * (1 - p)) = Real.sqrt p * Real.sqrt (1 - p) :=
    Real.sqrt_mul hp0.le _
  have hsp := Real.sqrt_pos.mpr hp0
  have hsq := Real.sqrt_pos.mpr hq
  have h1 := Real.sq_sqrt hp0.le
  have h2 := Real.sq_sqrt hq.le
  by_cases h : i ∈ x
  · simp only [toBool, h, decide_true, ite_true,  Real.sqrt_div hq.le, Real.sqrt_div hp0.le, hs]
    field_simp
    nlinarith [h1, h2]
  · simp only [toBool, h, decide_false, ite_false, Bool.false_eq_true, Real.sqrt_div hq.le, Real.sqrt_div hp0.le, hs]
    field_simp
    nlinarith [h1, h2]

theorem fhat_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) :
    fhat p f S = (-1) ^ S.card * Boolean.MultilinearPoly.cubeFourierCoeff n p (f ∘ ofBool) S := by
  unfold fhat inner'
  rw [expect_eq]
  unfold Boolean.MultilinearPoly.cubeFourierCoeff Boolean.MultilinearPoly.cubeInner Boolean.cubeMeanP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.comp, chi_eq p hp0 hp1, toBool_ofBool, Boolean.MultilinearPoly.cubeWeight]
  ring

theorem sum_fhat_sq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), fhat p f S ^ 2 = Boolean.Friedgut.expect p (fun x => f x ^ 2) := by
  rw [expect_sq_eq, Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp0 hp1]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fhat_eq p hp0 hp1, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]; simp

end

end
end Boolean.KindlerSafra
