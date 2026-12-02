import Grassmann.Pseudorandom.AppendixA.Inequalities
import Grassmann.Pseudorandom.FourWise.Bookkeeping

/-!
# Final scalar bounds for the four-wise correlation estimate

Sections 6 and 7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), end the proof of Theorem 2.15 with the same scalar calculation. Two
Cauchy–Schwarz terms are bounded by `termBound`, with denominator exponents `(d₁ + i) ℓ` and
`(d₂ + i) ℓ`; the dimension identity `d₁ + i + d₂ + i = 2d` (Lemma 6.2 in Section 6, Lemma 7.4
in Section 7) turns their geometric mean into `finalBound`, `2^{7r³} η ε / 2^{dℓ}` once the level
`i` is replaced by the rank bound `r ≥ i`.

The file proves this calculation in several forms: for the two square roots, for the averaged
four-square-root sum left by the last Cauchy–Schwarz step, and for the absolute value of an
averaged correlation bounded pointwise by that sum, in each case also with the Section 6
(`FourWiseSimplified`) and Section 7 (`FourWiseGeneral`) dimension identities inlined.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FourWiseScalar

/-- The bound `2^power η ε / 2^{(d + i) ℓ}` of the paper for a single Cauchy–Schwarz term. -/
def termBound (power d i ell : ℕ) (eta eps : ℝ) : ℝ :=
  ((2 : ℝ) ^ power * eta * eps) / (2 : ℝ) ^ ((d + i) * ell)

/-- The final four-wise correlation bound `2^power η ε / 2^{d ℓ}`, the geometric mean of two
`termBound`s. -/
def finalBound (power d ell : ℕ) (eta eps : ℝ) : ℝ :=
  ((2 : ℝ) ^ power * eta * eps) / (2 : ℝ) ^ (d * ell)

theorem termBound_nonneg {power d i ell : ℕ} {eta eps : ℝ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) :
    0 ≤ termBound power d i ell eta eps := by
  dsimp [termBound]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) power) heta) heps)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((d + i) * ell))

theorem finalBound_nonneg {power d ell : ℕ} {eta eps : ℝ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) :
    0 ≤ finalBound power d ell eta eps := by
  dsimp [finalBound]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) power) heta) heps)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d * ell))

/--
The single-term bound of Sections 6 and 7: the product of the Lemma 3.20 factor
`2^{6i³} ε / 2^{dℓ}` and the level-`i` `L²` factor `2^{i²} η / 2^{iℓ}` is at most
`termBound (7 i³) d i ℓ η ε`, since `i² ≤ i³`.
-/
theorem lemma320Bound_mul_l2Bound_le_termBound
    (d i ell : ℕ) {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps) :
    (((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (d * ell)) *
        (((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) ≤
      termBound (7 * i ^ 3) d i ell eta eps := by
  let D : ℝ := (2 : ℝ) ^ (d * ell)
  let I : ℝ := (2 : ℝ) ^ (i * ell)
  have hD : D ≠ 0 := by
    dsimp [D]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hI : I ≠ 0 := by
    dsimp [I]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hDI_pos : 0 < D * I := by
    dsimp [D, I]
    positivity
  have hexp : 6 * i ^ 3 + i ^ 2 ≤ 7 * i ^ 3 := by
    have hi2_le_hi3 : i ^ 2 ≤ i ^ 3 := by
      by_cases hi : i = 0
      · subst i
        norm_num
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi
        nlinarith [Nat.succ_le_of_lt hi_pos]
    nlinarith
  have hpow :
      (2 : ℝ) ^ (6 * i ^ 3 + i ^ 2) ≤ (2 : ℝ) ^ (7 * i ^ 3) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hmass_nonneg : 0 ≤ eta * eps := mul_nonneg heta heps
  calc
    (((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (d * ell)) *
        (((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell))
        = ((2 : ℝ) ^ (6 * i ^ 3 + i ^ 2) * (eta * eps)) / (D * I) := by
          have hpowers :
              (2 : ℝ) ^ (6 * i ^ 3) * (2 : ℝ) ^ (i ^ 2) =
                (2 : ℝ) ^ (6 * i ^ 3 + i ^ 2) := by
            rw [← pow_add]
          dsimp [D, I]
          field_simp [hD, hI]
          rw [← hpowers]
          ring
    _ ≤ ((2 : ℝ) ^ (7 * i ^ 3) * (eta * eps)) / (D * I) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow hmass_nonneg) (le_of_lt hDI_pos)
    _ = termBound (7 * i ^ 3) d i ell eta eps := by
          dsimp [termBound, D, I]
          have hden : (2 : ℝ) ^ ((d + i) * ell) =
              (2 : ℝ) ^ (d * ell) * (2 : ℝ) ^ (i * ell) := by
            rw [← pow_add]
            congr 1
            ring
          rw [hden]
          ring

/--
If `baseMass ≤ 2^{6i³} ε / 2^{dℓ}` (the Lemma 3.20 factor) and `0 ≤ l2Mass ≤ 2^{i²} η / 2^{iℓ}`
(the level-`i` Fourier mass factor), then `baseMass * l2Mass ≤ termBound (7 i³) d i ℓ η ε`.
-/
theorem mul_le_termBound_of_le_lemma320Bound_of_le_l2Bound
    {baseMass l2Mass eta eps : ℝ} {d i ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hl2_nonneg : 0 ≤ l2Mass)
    (hbase : baseMass ≤ ((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (d * ell))
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    baseMass * l2Mass ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  have hbase_bound_nonneg :
      0 ≤ ((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (d * ell) := by
    exact div_nonneg (mul_nonneg (by positivity) heps) (by positivity)
  calc
    baseMass * l2Mass
        ≤ (((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (d * ell)) *
            (((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) := by
          exact mul_le_mul hbase hl2 hl2_nonneg hbase_bound_nonneg
    _ ≤ termBound (7 * i ^ 3) d i ell eta eps :=
          lemma320Bound_mul_l2Bound_le_termBound d i ell heta heps

/--
If `d₁ + i + d₂ + i = 2d`, the product of the two term bounds is the square of the final bound
with the same numerator power.
-/
theorem termBound_mul_termBound_eq_finalBound_sq
    (power d1 d2 i d ell : ℕ) (eta eps : ℝ)
    (hdim : d1 + i + (d2 + i) = 2 * d) :
    termBound power d1 i ell eta eps * termBound power d2 i ell eta eps =
      (finalBound power d ell eta eps) ^ 2 := by
  let C : ℝ := (2 : ℝ) ^ power
  let mass : ℝ := eta * eps
  let A : ℝ := (2 : ℝ) ^ ((d1 + i) * ell)
  let B : ℝ := (2 : ℝ) ^ ((d2 + i) * ell)
  let D : ℝ := (2 : ℝ) ^ (d * ell)
  have hA : A ≠ 0 := by
    dsimp [A]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hD : D ≠ 0 := by
    dsimp [D]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hdenExp : (d1 + i) * ell + (d2 + i) * ell = 2 * (d * ell) := by
    calc
      (d1 + i) * ell + (d2 + i) * ell = (d1 + i + (d2 + i)) * ell := by
        ring
      _ = (2 * d) * ell := by
        rw [hdim]
      _ = 2 * (d * ell) := by
        ring
  have hden : A * B = D ^ 2 := by
    dsimp [A, B, D]
    rw [← pow_add, hdenExp]
    have hcomm : 2 * (d * ell) = (d * ell) * 2 := by
      omega
    rw [hcomm, pow_mul]
  calc
    termBound power d1 i ell eta eps * termBound power d2 i ell eta eps
        = (C * mass) ^ 2 / (A * B) := by
          dsimp [termBound, C, mass, A, B]
          field_simp [hA, hB]
    _ = (C * mass) ^ 2 / D ^ 2 := by
          rw [hden]
    _ = (finalBound power d ell eta eps) ^ 2 := by
          dsimp [finalBound, C, mass, D]
          field_simp [hD]

/--
The form of `termBound_mul_termBound_eq_finalBound_sq` with separate row counts `i₁, i₂`: if
`d₁ + i₁ + d₂ + i₂ = 2d`, the product of the two term bounds is the square of the final bound.
The dimension bookkeeping of Sections 6 and 7 produces the two row counts as different
expressions.
-/
theorem termBound_mul_termBound_eq_finalBound_sq_twoRows
    (power d1 d2 i1 i2 d ell : ℕ) (eta eps : ℝ)
    (hdim : d1 + i1 + (d2 + i2) = 2 * d) :
    termBound power d1 i1 ell eta eps * termBound power d2 i2 ell eta eps =
      (finalBound power d ell eta eps) ^ 2 := by
  let C : ℝ := (2 : ℝ) ^ power
  let mass : ℝ := eta * eps
  let A : ℝ := (2 : ℝ) ^ ((d1 + i1) * ell)
  let B : ℝ := (2 : ℝ) ^ ((d2 + i2) * ell)
  let D : ℝ := (2 : ℝ) ^ (d * ell)
  have hA : A ≠ 0 := by
    dsimp [A]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hD : D ≠ 0 := by
    dsimp [D]
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)
  have hdenExp : (d1 + i1) * ell + (d2 + i2) * ell = 2 * (d * ell) := by
    calc
      (d1 + i1) * ell + (d2 + i2) * ell = (d1 + i1 + (d2 + i2)) * ell := by
        ring
      _ = (2 * d) * ell := by
        rw [hdim]
      _ = 2 * (d * ell) := by
        ring
  have hden : A * B = D ^ 2 := by
    dsimp [A, B, D]
    rw [← pow_add, hdenExp]
    have hcomm : 2 * (d * ell) = (d * ell) * 2 := by
      omega
    rw [hcomm, pow_mul]
  calc
    termBound power d1 i1 ell eta eps * termBound power d2 i2 ell eta eps
        = (C * mass) ^ 2 / (A * B) := by
          dsimp [termBound, C, mass, A, B]
          field_simp [hA, hB]
    _ = (C * mass) ^ 2 / D ^ 2 := by
          rw [hden]
    _ = (finalBound power d ell eta eps) ^ 2 := by
          dsimp [finalBound, C, mass, D]
          field_simp [hD]

/--
If `d₁ + i + d₂ + i = 2d`, the product of the square roots of the two term bounds equals the
final bound, for the level `i` (before it is replaced by the rank bound `r`).
-/
theorem sqrt_termBound_mul_sqrt_termBound_eq_finalBound
    (power d1 d2 i d ell : ℕ) {eta eps : ℝ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hdim : d1 + i + (d2 + i) = 2 * d) :
    √(termBound power d1 i ell eta eps) *
        √(termBound power d2 i ell eta eps) =
      finalBound power d ell eta eps := by
  have hleft_nonneg :
      0 ≤ √(termBound power d1 i ell eta eps) *
        √(termBound power d2 i ell eta eps) := by
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hright_nonneg : 0 ≤ finalBound power d ell eta eps :=
    finalBound_nonneg heta heps
  have hsq :
      (√(termBound power d1 i ell eta eps) *
          √(termBound power d2 i ell eta eps)) ^ 2 =
        (finalBound power d ell eta eps) ^ 2 := by
    calc
      (√(termBound power d1 i ell eta eps) *
          √(termBound power d2 i ell eta eps)) ^ 2
          = termBound power d1 i ell eta eps *
              termBound power d2 i ell eta eps := by
            rw [mul_pow]
            rw [Real.sq_sqrt (termBound_nonneg heta heps)]
            rw [Real.sq_sqrt (termBound_nonneg heta heps)]
      _ = (finalBound power d ell eta eps) ^ 2 :=
            termBound_mul_termBound_eq_finalBound_sq power d1 d2 i d ell eta eps hdim
  nlinarith [hleft_nonneg, hright_nonneg, hsq]

/--
The form of `sqrt_termBound_mul_sqrt_termBound_eq_finalBound` with separate row counts `i₁, i₂`.
-/
theorem sqrt_termBound_mul_sqrt_termBound_eq_finalBound_twoRows
    (power d1 d2 i1 i2 d ell : ℕ) {eta eps : ℝ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hdim : d1 + i1 + (d2 + i2) = 2 * d) :
    √(termBound power d1 i1 ell eta eps) *
        √(termBound power d2 i2 ell eta eps) =
      finalBound power d ell eta eps := by
  have hleft_nonneg :
      0 ≤ √(termBound power d1 i1 ell eta eps) *
        √(termBound power d2 i2 ell eta eps) := by
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hright_nonneg : 0 ≤ finalBound power d ell eta eps :=
    finalBound_nonneg heta heps
  have hsq :
      (√(termBound power d1 i1 ell eta eps) *
          √(termBound power d2 i2 ell eta eps)) ^ 2 =
        (finalBound power d ell eta eps) ^ 2 := by
    calc
      (√(termBound power d1 i1 ell eta eps) *
          √(termBound power d2 i2 ell eta eps)) ^ 2
          = termBound power d1 i1 ell eta eps *
              termBound power d2 i2 ell eta eps := by
            rw [mul_pow]
            rw [Real.sq_sqrt (termBound_nonneg heta heps)]
            rw [Real.sq_sqrt (termBound_nonneg heta heps)]
      _ = (finalBound power d ell eta eps) ^ 2 :=
            termBound_mul_termBound_eq_finalBound_sq_twoRows power d1 d2 i1 i2 d ell
              eta eps hdim
  nlinarith [hleft_nonneg, hright_nonneg, hsq]

/-- If the two terms satisfy their term bounds and `d₁ + i + d₂ + i = 2d`, then
`√term1 * √term2 ≤ finalBound power d ℓ η ε`. -/
theorem sqrt_term_product_le_finalBound
    {term1 term2 eta eps : ℝ} {power d1 d2 i d ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hterm1 : term1 ≤ termBound power d1 i ell eta eps)
    (hterm2 : term2 ≤ termBound power d2 i ell eta eps)
    (hdim : d1 + i + (d2 + i) = 2 * d) :
    √term1 * √term2 ≤ finalBound power d ell eta eps := by
  have hsqrt1 : √term1 ≤ √(termBound power d1 i ell eta eps) :=
    Real.sqrt_le_sqrt hterm1
  have hsqrt2 : √term2 ≤ √(termBound power d2 i ell eta eps) :=
    Real.sqrt_le_sqrt hterm2
  calc
    √term1 * √term2
        ≤ √(termBound power d1 i ell eta eps) *
            √(termBound power d2 i ell eta eps) := by
          exact mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
    _ = finalBound power d ell eta eps :=
          sqrt_termBound_mul_sqrt_termBound_eq_finalBound power d1 d2 i d ell
            heta heps hdim

/-- The form of `sqrt_term_product_le_finalBound` with separate row counts `i₁, i₂`. -/
theorem sqrt_term_product_le_finalBound_twoRows
    {term1 term2 eta eps : ℝ} {power d1 d2 i1 i2 d ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hterm1 : term1 ≤ termBound power d1 i1 ell eta eps)
    (hterm2 : term2 ≤ termBound power d2 i2 ell eta eps)
    (hdim : d1 + i1 + (d2 + i2) = 2 * d) :
    √term1 * √term2 ≤ finalBound power d ell eta eps := by
  have hsqrt1 : √term1 ≤ √(termBound power d1 i1 ell eta eps) :=
    Real.sqrt_le_sqrt hterm1
  have hsqrt2 : √term2 ≤ √(termBound power d2 i2 ell eta eps) :=
    Real.sqrt_le_sqrt hterm2
  calc
    √term1 * √term2
        ≤ √(termBound power d1 i1 ell eta eps) *
            √(termBound power d2 i2 ell eta eps) := by
          exact mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
    _ = finalBound power d ell eta eps :=
          sqrt_termBound_mul_sqrt_termBound_eq_finalBound_twoRows power d1 d2 i1 i2 d ell
            heta heps hdim

/--
The bound after the last Cauchy–Schwarz step of Sections 6 and 7. For nonnegative `A, B, C, D`,
if `E_g ∑_t A C ≤ term1` and `E_g ∑_t D B ≤ term2`, and these satisfy their term bounds with
`d₁ + i₁ + d₂ + i₂ = 2d`, then `E_g ∑_t √A √B √C √D ≤ finalBound power d ℓ η ε`.
-/
theorem avg_sum_four_sqrt_mul_le_finalBound_twoRows
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {power d1 d2 i1 i2 d ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hA : ∀ g t, 0 ≤ A g t) (hB : ∀ g t, 0 ≤ B g t)
    (hC : ∀ g t, 0 ≤ C g t) (hD : ∀ g t, 0 ≤ D g t)
    (hterm1 :
      Probability.avg (fun g : G => ∑ t : T, A g t * C g t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g : G => ∑ t : T, D g t * B g t) ≤ term2)
    (hterm1_bound : term1 ≤ termBound power d1 i1 ell eta eps)
    (hterm2_bound : term2 ≤ termBound power d2 i2 ell eta eps)
    (hdim : d1 + i1 + (d2 + i2) = 2 * d) :
    Probability.avg (fun g : G => ∑ t : T,
      √(A g t) * √(B g t) * √(C g t) * √(D g t)) ≤
      finalBound power d ell eta eps := by
  have hcs :=
    avg_sum_four_sqrt_mul_le_sqrt_avg_pair_sums
      (A := A) (B := B) (C := C) (D := D) hA hB hC hD
  have hsqrt :
      √(Probability.avg (fun g : G => ∑ t : T, A g t * C g t)) *
          √(Probability.avg (fun g : G => ∑ t : T, D g t * B g t)) ≤
        finalBound power d ell eta eps := by
    exact sqrt_term_product_le_finalBound_twoRows
      (term1 := Probability.avg (fun g : G => ∑ t : T, A g t * C g t))
      (term2 := Probability.avg (fun g : G => ∑ t : T, D g t * B g t))
      heta heps (hterm1.trans hterm1_bound) (hterm2.trans hterm2_bound) hdim
  exact hcs.trans hsqrt

/-- The Section 6 case of `sqrt_term_product_le_finalBound_twoRows`, with the Lemma 6.2
dimension identity (`FourWiseSimplified.term_dims_add_rows_eq_two_ambient`) inlined. -/
theorem sqrt_term_product_le_simplified_finalBound
    {term1 term2 eta eps : ℝ}
    {g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7 r13 r24 r3 r2 ell power : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hterm1 : term1 ≤
      termBound power
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        (FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block
          gammaBar w sigma1 sigma2 sigma3 d0)
        ell eta eps)
    (hterm2 : term2 ≤
      termBound power
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        (FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0
          sigma1 sigma3 phi5)
        ell eta eps) :
    √term1 * √term2 ≤
      finalBound power
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  have hdim :
      FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5 +
        FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
          sigma1 sigma2 sigma3 d0 +
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
            sigma1 sigma3 phi5 sigma2 +
          FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
            sigma3 phi5) =
        2 *
          FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7 := by
    dsimp [FourWiseSimplified.termOneDim, FourWiseSimplified.thirdInputRows,
      FourWiseSimplified.termTwoDim, FourWiseSimplified.secondInputRows,
      FourWiseSimplified.ambientDim]
    omega
  exact sqrt_term_product_le_finalBound_twoRows
    (power := power)
    (d1 := FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
      sigma2 d0 phi5)
    (d2 := FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
      sigma1 sigma3 phi5 sigma2)
    (i1 := FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar
      w sigma1 sigma2 sigma3 d0)
    (i2 := FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
      sigma3 phi5)
    (d := FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
    heta heps hterm1 hterm2 hdim

/-- The Section 7 case of `sqrt_term_product_le_finalBound_twoRows`, with the Lemma 7.4
dimension identity (`FourWiseGeneral.term_dims_add_rows_eq_two_ambient`) inlined; it assumes
`psi7a = d0Left`. -/
theorem sqrt_term_product_le_general_finalBound
    {term1 term2 eta eps : ℝ}
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1
      sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2 ell power : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hterm1 : term1 ≤
      termBound power
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        (FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
          d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w)
        ell eta eps)
    (hterm2 : term2 ≤
      termBound power
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        (FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail
          omega1 omega2 w sigma1 sigma3 phi5 psi7a psi7b)
        ell eta eps) :
    √term1 * √term2 ≤
      finalBound power
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps := by
  have hdim :
      FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
          d0Right psi7a delta1 phi5 phi6 +
        FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right
          delta1 deltaTail omega1 omega2 gamma gammaBar w +
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
            sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
          FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
            omega2 w sigma1 sigma3 phi5 psi7a psi7b) =
        2 *
          FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
            omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            psi7b := by
    dsimp [FourWiseGeneral.termOneDim, FourWiseGeneral.thirdInputRows,
      FourWiseGeneral.termTwoDim, FourWiseGeneral.secondInputRows, FourWiseGeneral.ambientDim]
    omega
  exact sqrt_term_product_le_finalBound_twoRows
    (power := power)
    (d1 := FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6)
    (d2 := FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
    (i1 := FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
      d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w)
    (i2 := FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
      omega2 w sigma1 sigma3 phi5 psi7a psi7b)
    (d := FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
    heta heps hterm1 hterm2 hdim

/-- `finalBound` is monotone in the numerator power; this replaces the level `i` by the rank
bound `r`. -/
theorem finalBound_mono_power {p q d ell : ℕ} {eta eps : ℝ}
    (hpq : p ≤ q) (heta : 0 ≤ eta) (heps : 0 ≤ eps) :
    finalBound p d ell eta eps ≤ finalBound q d ell eta eps := by
  have hpow : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ q :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpq
  have hmass : 0 ≤ eta * eps := mul_nonneg heta heps
  have hnum : (2 : ℝ) ^ p * eta * eps ≤ (2 : ℝ) ^ q * eta * eps := by
    calc
      (2 : ℝ) ^ p * eta * eps = (2 : ℝ) ^ p * (eta * eps) := by
        ring
      _ ≤ (2 : ℝ) ^ q * (eta * eps) :=
        mul_le_mul_of_nonneg_right hpow hmass
      _ = (2 : ℝ) ^ q * eta * eps := by
        ring
  dsimp [finalBound]
  exact div_le_div_of_nonneg_right hnum
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d * ell))

/--
If the two Cauchy–Schwarz terms are bounded by `termBound (7 i³)`, `d₁ + i + d₂ + i = 2d` and
`i ≤ r`, then `√term1 * √term2 ≤ finalBound (7 r³) d ℓ η ε`.
-/
theorem sqrt_term_product_le_paper_finalBound
    {term1 term2 eta eps : ℝ} {d1 d2 i d ell r : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hterm1 : term1 ≤ termBound (7 * i ^ 3) d1 i ell eta eps)
    (hterm2 : term2 ≤ termBound (7 * i ^ 3) d2 i ell eta eps)
    (hdim : d1 + i + (d2 + i) = 2 * d)
    (hir : i ≤ r) :
    √term1 * √term2 ≤ finalBound (7 * r ^ 3) d ell eta eps := by
  have hbase :
      √term1 * √term2 ≤ finalBound (7 * i ^ 3) d ell eta eps :=
    sqrt_term_product_le_finalBound heta heps hterm1 hterm2 hdim
  have hexp : 7 * i ^ 3 ≤ 7 * r ^ 3 := by
    exact Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hir 3)
  exact hbase.trans (finalBound_mono_power hexp heta heps)

/--
The bound of Sections 6 and 7 after the last Cauchy–Schwarz step, with the paper's constants:
under the hypotheses of `avg_sum_four_sqrt_mul_le_finalBound_twoRows` with term bounds
`termBound (7 i³)` and `i ≤ r`, `E_g ∑_t √A √B √C √D ≤ finalBound (7 r³) d ℓ η ε`.
-/
theorem avg_sum_four_sqrt_mul_le_paper_finalBound_twoRows
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {d1 d2 i1 i2 i d ell r : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hA : ∀ g t, 0 ≤ A g t) (hB : ∀ g t, 0 ≤ B g t)
    (hC : ∀ g t, 0 ≤ C g t) (hD : ∀ g t, 0 ≤ D g t)
    (hterm1 :
      Probability.avg (fun g : G => ∑ t : T, A g t * C g t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g : G => ∑ t : T, D g t * B g t) ≤ term2)
    (hterm1_bound : term1 ≤ termBound (7 * i ^ 3) d1 i1 ell eta eps)
    (hterm2_bound : term2 ≤ termBound (7 * i ^ 3) d2 i2 ell eta eps)
    (hdim : d1 + i1 + (d2 + i2) = 2 * d)
    (hir : i ≤ r) :
    Probability.avg (fun g : G => ∑ t : T,
      √(A g t) * √(B g t) * √(C g t) * √(D g t)) ≤
      finalBound (7 * r ^ 3) d ell eta eps := by
  have hbase :
      Probability.avg (fun g : G => ∑ t : T,
        √(A g t) * √(B g t) * √(C g t) * √(D g t)) ≤
        finalBound (7 * i ^ 3) d ell eta eps :=
    avg_sum_four_sqrt_mul_le_finalBound_twoRows
      (A := A) (B := B) (C := C) (D := D)
      (term1 := term1) (term2 := term2)
      heta heps hA hB hC hD hterm1 hterm2 hterm1_bound hterm2_bound hdim
  have hexp : 7 * i ^ 3 ≤ 7 * r ^ 3 := by
    exact Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hir 3)
  exact hbase.trans (finalBound_mono_power hexp heta heps)

/--
The absolute-correlation form of the bound of Sections 6 and 7. If each `|corr g|` is at most
`∑_t √A √B √C √D` (what the Fourier expansion and the repeated Cauchy–Schwarz steps give), and
the hypotheses of `avg_sum_four_sqrt_mul_le_paper_finalBound_twoRows` hold, then
`|E_g corr g| ≤ finalBound (7 r³) d ℓ η ε = 2^{7r³} η ε / 2^{dℓ}`.
-/
theorem abs_avg_le_paper_finalBound_twoRows_of_pointwise_sqrt_bound
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {d1 d2 i1 i2 i d ell r : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hA : ∀ g t, 0 ≤ A g t) (hB : ∀ g t, 0 ≤ B g t)
    (hC : ∀ g t, 0 ≤ C g t) (hD : ∀ g t, 0 ≤ D g t)
    (hcorr : ∀ g : G,
      |corr g| ≤ ∑ t : T, √(A g t) * √(B g t) * √(C g t) * √(D g t))
    (hterm1 :
      Probability.avg (fun g : G => ∑ t : T, A g t * C g t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g : G => ∑ t : T, D g t * B g t) ≤ term2)
    (hterm1_bound : term1 ≤ termBound (7 * i ^ 3) d1 i1 ell eta eps)
    (hterm2_bound : term2 ≤ termBound (7 * i ^ 3) d2 i2 ell eta eps)
    (hdim : d1 + i1 + (d2 + i2) = 2 * d)
    (hir : i ≤ r) :
    |Probability.avg corr| ≤ finalBound (7 * r ^ 3) d ell eta eps := by
  calc
    |Probability.avg corr| ≤ Probability.avg (fun g : G => |corr g|) :=
      Probability.abs_avg_le_avg_abs corr
    _ ≤ Probability.avg (fun g : G => ∑ t : T,
        √(A g t) * √(B g t) * √(C g t) * √(D g t)) :=
          Probability.avg_le_avg hcorr
    _ ≤ finalBound (7 * r ^ 3) d ell eta eps :=
          avg_sum_four_sqrt_mul_le_paper_finalBound_twoRows
            (A := A) (B := B) (C := C) (D := D)
            (term1 := term1) (term2 := term2)
            heta heps hA hB hC hD hterm1 hterm2 hterm1_bound hterm2_bound hdim hir

/--
The Section 6 form of `sqrt_term_product_le_paper_finalBound`, with the Lemma 6.2 dimension
identity inlined: if both input row counts equal `i ≤ rankBound` and the two Section 6 term
estimates hold for the simplified normal form, then `√term1 * √term2` is at most
`finalBound (7 rankBound³)` at the ambient dimension. This finishes the special case of
Theorem 2.15.
-/
theorem sqrt_term_product_le_simplified_paper_finalBound
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hterm1 : term1 ≤
      termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2 : term2 ≤
      termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    √term1 * √term2 ≤
      finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  have hdimBook :=
    FourWiseSimplified.term_dims_add_rows_eq_two_ambient
      (g := g) (rRows := rRows) (v := v) (d0 := d0) (d1 := d1Block)
      (d2 := d2Block) (gamma := gamma) (gammaBar := gammaBar) (w := w)
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3) (sigma4 := sigma4)
      (phi5 := phi5) (phi6 := phi6) (psi7 := psi7) (r13 := r13) (r24 := r24)
      (r3 := r3) (r2 := r2) hr13 hr24
  have hdim :
      FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5 +
        i +
          (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
              sigma1 sigma3 phi5 sigma2 +
            i) =
        2 *
          FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7 := by
    omega
  exact sqrt_term_product_le_paper_finalBound
    (d1 := FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
      sigma2 d0 phi5)
    (d2 := FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
      sigma1 sigma3 phi5 sigma2)
    (i := i)
    (d := FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
    heta heps hterm1 hterm2 hdim hir

/--
The Section 6 form of `avg_sum_four_sqrt_mul_le_paper_finalBound_twoRows`, with the Lemma 6.2
dimension identity inlined: after the two Section 6 term estimates, the averaged
four-square-root sum is at most `finalBound (7 rankBound³)` at the ambient dimension.
-/
theorem avg_sum_four_sqrt_mul_le_simplified_paper_finalBound
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hA : ∀ g0 t, 0 ≤ A g0 t) (hB : ∀ g0 t, 0 ≤ B g0 t)
    (hC : ∀ g0 t, 0 ≤ C g0 t) (hD : ∀ g0 t, 0 ≤ D g0 t)
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, A g0 t * C g0 t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, D g0 t * B g0 t) ≤ term2)
    (hterm1_bound : term1 ≤
      termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    Probability.avg (fun g0 : G => ∑ t : T,
      √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t)) ≤
      finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  have hdimBook :=
    FourWiseSimplified.term_dims_add_rows_eq_two_ambient
      (g := g) (rRows := rRows) (v := v) (d0 := d0) (d1 := d1Block)
      (d2 := d2Block) (gamma := gamma) (gammaBar := gammaBar) (w := w)
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3) (sigma4 := sigma4)
      (phi5 := phi5) (phi6 := phi6) (psi7 := psi7) (r13 := r13) (r24 := r24)
      (r3 := r3) (r2 := r2) hr13 hr24
  have hdim :
      FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5 +
        i +
          (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
              sigma1 sigma3 phi5 sigma2 +
            i) =
        2 *
          FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
            sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7 := by
    omega
  exact avg_sum_four_sqrt_mul_le_paper_finalBound_twoRows
    (A := A) (B := B) (C := C) (D := D)
    (term1 := term1) (term2 := term2)
    (d1 := FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
      sigma2 d0 phi5)
    (d2 := FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
      sigma1 sigma3 phi5 sigma2)
    (i1 := i) (i2 := i) (i := i)
    (d := FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
    (r := rankBound)
    heta heps hA hB hC hD hterm1 hterm2 hterm1_bound hterm2_bound hdim hir

/--
The Section 6 form of `abs_avg_le_paper_finalBound_twoRows_of_pointwise_sqrt_bound`: if the
local correlation is bounded pointwise by the four-square-root sum and the two Section 6 term
estimates hold, its average has absolute value at most `finalBound (7 rankBound³)` at the
ambient dimension. This is the form that finishes the simplified case of Theorem 2.15.
-/
theorem abs_avg_le_simplified_paper_finalBound_of_pointwise_sqrt_bound
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0 d1Block d2Block gamma gammaBar w sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7 r13 r24 r3 r2 ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hthird :
      FourWiseSimplified.thirdInputRows g r3 gamma sigma4 d1Block d2Block gammaBar w
        sigma1 sigma2 sigma3 d0 =
        i)
    (hsecond :
      FourWiseSimplified.secondInputRows g r2 v d1Block d2Block w psi7 d0 sigma1
        sigma3 phi5 =
        i)
    (hir : i ≤ rankBound)
    (hA : ∀ g0 t, 0 ≤ A g0 t) (hB : ∀ g0 t, 0 ≤ B g0 t)
    (hC : ∀ g0 t, 0 ≤ C g0 t) (hD : ∀ g0 t, 0 ≤ D g0 t)
    (hcorr : ∀ g0 : G,
      |corr g0| ≤ ∑ t : T,
        √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t))
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, A g0 t * C g0 t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, D g0 t * B g0 t) ≤ term2)
    (hterm1_bound : term1 ≤
      termBound (7 * i ^ 3)
        (FourWiseSimplified.termOneDim v d1Block d2Block gammaBar phi6 r13 sigma1
          sigma2 d0 phi5)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      termBound (7 * i ^ 3)
        (FourWiseSimplified.termTwoDim sigma4 phi6 psi7 d1Block d2Block r24 gamma
          sigma1 sigma3 phi5 sigma2)
        i ell eta eps) :
    |Probability.avg corr| ≤
      finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps := by
  calc
    |Probability.avg corr| ≤ Probability.avg (fun g0 : G => |corr g0|) :=
      Probability.abs_avg_le_avg_abs corr
    _ ≤ Probability.avg (fun g0 : G => ∑ t : T,
        √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t)) :=
          Probability.avg_le_avg hcorr
    _ ≤ finalBound (7 * rankBound ^ 3)
        (FourWiseSimplified.ambientDim g rRows v d0 d1Block d2Block gamma gammaBar w
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7)
        ell eta eps :=
          avg_sum_four_sqrt_mul_le_simplified_paper_finalBound
            (A := A) (B := B) (C := C) (D := D)
            (term1 := term1) (term2 := term2)
            heta heps hr13 hr24 hthird hsecond hir hA hB hC hD
            hterm1 hterm2 hterm1_bound hterm2_bound

/--
The Section 7 form of `sqrt_term_product_le_paper_finalBound`, with the Lemma 7.4 dimension
identity inlined, for the general case of Theorem 2.15. It assumes the two term estimates and
`psi7a = d0Left` (the equality `|Ψ_7a| = |Δ_0'|`).
-/
theorem sqrt_term_product_le_general_paper_finalBound
    {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i)
    (hir : i ≤ rankBound)
    (hterm1 : term1 ≤
      termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps)
    (hterm2 : term2 ≤
      termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps) :
    √term1 * √term2 ≤
      finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps := by
  have hdimBook :=
    FourWiseGeneral.term_dims_add_rows_eq_two_ambient
      (g := g) (rRows := rRows) (v := v) (d0Left := d0Left)
      (d0Right := d0Right) (delta1 := delta1) (deltaTail := deltaTail)
      (omega1 := omega1) (omega2 := omega2) (gamma := gamma)
      (gammaBar := gammaBar) (w := w) (sigma1 := sigma1) (sigma2 := sigma2)
      (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (psi7b := psi7b) (r13 := r13) (r24 := r24)
      (r3 := r3) (r2 := r2) hr13 hr24 hpsi
  have hdim :
      FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
          d0Right psi7a delta1 phi5 phi6 +
        i +
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
              sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
            i) =
        2 *
          FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
            omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            psi7b := by
    omega
  exact sqrt_term_product_le_paper_finalBound
    (d1 := FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6)
    (d2 := FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
    (i := i)
    (d := FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
    heta heps hterm1 hterm2 hdim hir

/--
The Section 7 form of `avg_sum_four_sqrt_mul_le_paper_finalBound_twoRows`, with the Lemma 7.4
dimension identity inlined; it assumes the two Section 7 term estimates and `psi7a = d0Left`.
-/
theorem avg_sum_four_sqrt_mul_le_general_paper_finalBound
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i)
    (hir : i ≤ rankBound)
    (hA : ∀ g0 t, 0 ≤ A g0 t) (hB : ∀ g0 t, 0 ≤ B g0 t)
    (hC : ∀ g0 t, 0 ≤ C g0 t) (hD : ∀ g0 t, 0 ≤ D g0 t)
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, A g0 t * C g0 t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, D g0 t * B g0 t) ≤ term2)
    (hterm1_bound : term1 ≤
      termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps) :
    Probability.avg (fun g0 : G => ∑ t : T,
      √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t)) ≤
      finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps := by
  have hdimBook :=
    FourWiseGeneral.term_dims_add_rows_eq_two_ambient
      (g := g) (rRows := rRows) (v := v) (d0Left := d0Left)
      (d0Right := d0Right) (delta1 := delta1) (deltaTail := deltaTail)
      (omega1 := omega1) (omega2 := omega2) (gamma := gamma)
      (gammaBar := gammaBar) (w := w) (sigma1 := sigma1) (sigma2 := sigma2)
      (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (psi7b := psi7b) (r13 := r13) (r24 := r24)
      (r3 := r3) (r2 := r2) hr13 hr24 hpsi
  have hdim :
      FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
          d0Right psi7a delta1 phi5 phi6 +
        i +
          (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
              sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 +
            i) =
        2 *
          FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
            omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
            psi7b := by
    omega
  exact avg_sum_four_sqrt_mul_le_paper_finalBound_twoRows
    (A := A) (B := B) (C := C) (D := D)
    (term1 := term1) (term2 := term2)
    (d1 := FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
      sigma2 d0Right psi7a delta1 phi5 phi6)
    (d2 := FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
      sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
    (i1 := i) (i2 := i) (i := i)
    (d := FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
    (r := rankBound)
    heta heps hA hB hC hD hterm1 hterm2 hterm1_bound hterm2_bound hdim hir

/--
The Section 7 form of `abs_avg_le_paper_finalBound_twoRows_of_pointwise_sqrt_bound`: the
pointwise four-square-root bound, the two Section 7 term estimates and the Lemma 7.4 dimension
identity give the paper's final bound on the absolute averaged correlation. This is the form
that finishes the general case of Theorem 2.15.
-/
theorem abs_avg_le_general_paper_finalBound_of_pointwise_sqrt_bound
    {G T : Type*} [Fintype G] [Fintype T] [Nonempty G]
    {corr : G → ℝ} {A B C D : G → T → ℝ} {term1 term2 eta eps : ℝ}
    {i rankBound g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
      gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2
      ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hr13 : rRows = r3 + r13) (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left)
    (hthird :
      FourWiseGeneral.thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left
        d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w =
        i)
    (hsecond :
      FourWiseGeneral.secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1
        omega2 w sigma1 sigma3 phi5 psi7a psi7b =
        i)
    (hir : i ≤ rankBound)
    (hA : ∀ g0 t, 0 ≤ A g0 t) (hB : ∀ g0 t, 0 ≤ B g0 t)
    (hC : ∀ g0 t, 0 ≤ C g0 t) (hD : ∀ g0 t, 0 ≤ D g0 t)
    (hcorr : ∀ g0 : G,
      |corr g0| ≤ ∑ t : T,
        √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t))
    (hterm1 :
      Probability.avg (fun g0 : G => ∑ t : T, A g0 t * C g0 t) ≤ term1)
    (hterm2 :
      Probability.avg (fun g0 : G => ∑ t : T, D g0 t * B g0 t) ≤ term2)
    (hterm1_bound : term1 ≤
      termBound (7 * i ^ 3)
        (FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1
          sigma2 d0Right psi7a delta1 phi5 phi6)
        i ell eta eps)
    (hterm2_bound : term2 ≤
      termBound (7 * i ^ 3)
        (FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1
          sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1)
        i ell eta eps) :
    |Probability.avg corr| ≤
      finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps := by
  calc
    |Probability.avg corr| ≤ Probability.avg (fun g0 : G => |corr g0|) :=
      Probability.abs_avg_le_avg_abs corr
    _ ≤ Probability.avg (fun g0 : G => ∑ t : T,
        √(A g0 t) * √(B g0 t) * √(C g0 t) * √(D g0 t)) :=
          Probability.avg_le_avg hcorr
    _ ≤ finalBound (7 * rankBound ^ 3)
        (FourWiseGeneral.ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1
          omega2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b)
        ell eta eps :=
          avg_sum_four_sqrt_mul_le_general_paper_finalBound
            (A := A) (B := B) (C := C) (D := D)
            (term1 := term1) (term2 := term2)
            heta heps hr13 hr24 hpsi hthird hsecond hir hA hB hC hD
            hterm1 hterm2 hterm1_bound hterm2_bound

end FourWiseScalar
end Grassmann.Pseudorandom
