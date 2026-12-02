import Grassmann.Pseudorandom.AppendixA.Inequalities
import Grassmann.Pseudorandom.ThreeWise.PairwiseZoomLevel

/-!
# Scalar bounds for the three-wise argument

Theorem 4.4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), combines the finite Cauchy–Schwarz estimate of Appendix A
(`avg_sum_abs_threewise_convolution_le_sqrt_bound_mul_avg_sq`) with two numerical inputs:

* an `A₁` bound of the form `2^(2p) ε / 2^(2mℓ)` (`a1Bound`);
* an averaged `A₂` bound of the form `2^q η / 2^(iℓ)` (`a2Bound`).

This file carries out the arithmetic that combines them. With `d = m + i`, the result is
`2^(p+q) η √ε / 2^(dℓ)` (`finalBound`). With `p = 3r³` and `q = r²` (after replacing `i` by
`r`), the exponent is `3r³ + r²`; the theorems of this file are stated with this exponent and do
not compress it further.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace ThreeWiseScalar

open Boolean

/--
The uniform `A₁` bound `(2^p)² ε / (2^(mℓ))²`. It is written with squares so that its square
root is `2^p √ε / 2^(mℓ)`; choosing `p = 3r³` gives the paper's displayed numerator `2^(6r³)`.
-/
def a1Bound (p m ell : ℕ) (eps : ℝ) : ℝ :=
  (((2 : ℝ) ^ p) ^ 2 * eps) / (((2 : ℝ) ^ (m * ell)) ^ 2)

/-- The averaged `A₂` bound `2^q η / 2^(iℓ)`, of the form given by Lemma 4.3. -/
def a2Bound (q i ell : ℕ) (eta : ℝ) : ℝ :=
  ((2 : ℝ) ^ q * eta) / (2 : ℝ) ^ (i * ell)

/-- The three-wise bound `2^(p+q) η √ε / 2^(dℓ)` obtained by combining the `A₁` and `A₂`
bounds. -/
def finalBound (p q d ell : ℕ) (eta eps : ℝ) : ℝ :=
  ((2 : ℝ) ^ (p + q) * eta * √eps) / (2 : ℝ) ^ (d * ell)

theorem a1Bound_nonneg {p m ell : ℕ} {eps : ℝ} (heps : 0 ≤ eps) :
    0 ≤ a1Bound p m ell eps := by
  dsimp [a1Bound]
  exact div_nonneg
    (mul_nonneg (sq_nonneg ((2 : ℝ) ^ p)) heps)
    (sq_nonneg ((2 : ℝ) ^ (m * ell)))

theorem a2Bound_nonneg {q i ell : ℕ} {eta : ℝ} (heta : 0 ≤ eta) :
    0 ≤ a2Bound q i ell eta := by
  dsimp [a2Bound]
  exact div_nonneg
    (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q) heta)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (i * ell))

/--
Lemma 4.3 gives the `A₂` bound: if `0 < n`, `F` is basis-invariant and `E[(F^{=i})²] ≤ η`, then
`E_y[zoomLevel i n F y²] ≤ a2Bound (i·i) i (i + n) η`.
-/
theorem avg_zoomLevel_sq_le_a2Bound
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    {eta : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin (i + n)) V =>
      (fourierLevel P F i x) ^ 2) ≤ eta) :
    Probability.avg (fun y : HVertex (Fin i) V => (zoomLevel i n F y) ^ 2) ≤
      a2Bound (i * i) i (i + n) eta := by
  simpa [a2Bound] using
    FullRowRankMap.avg_zoomLevel_sq_le_pow_mul_eta_div hn P hP hF heta

/--
Lemma 4.3 gives the `A₂` bound after applying a full-row-rank matrix `M ∈ M[i,ℓ]`: the same
bound holds for the zoom level composed with `M`.
-/
theorem avg_zoomLevel_tupleLinearMapAction_sq_le_a2Bound
    {i n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hn : 0 < n) (P : Pairing V) (hP : PairingOrthogonal P)
    {F : HVertex (Fin (i + n)) V → ℝ} (hF : BasisInvariant F)
    (A : FullRowRankMap (Fin i) (Fin (i + n))) {eta : ℝ}
    (heta : Probability.avg (fun x : HVertex (Fin (i + n)) V =>
      (fourierLevel P F i x) ^ 2) ≤ eta) :
    Probability.avg (fun x : HVertex (Fin (i + n)) V =>
        (zoomLevel i n F
          (tupleLinearMapAction
            (A : (Fin i → F2) →ₗ[F2] (Fin (i + n) → F2)) x)) ^ 2) ≤
      a2Bound (i * i) i (i + n) eta := by
  simpa [a2Bound] using
    FullRowRankMap.avg_zoomLevel_tupleLinearMapAction_sq_le_pow_mul_eta_div
      hn P hP hF A heta

theorem finalBound_nonneg {p q d ell : ℕ} {eta eps : ℝ}
    (heta : 0 ≤ eta) :
    0 ≤ finalBound p q d ell eta eps := by
  dsimp [finalBound]
  exact div_nonneg
    (mul_nonneg
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p + q)) heta)
      (Real.sqrt_nonneg eps))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d * ell))

/-- `a1Bound p m ℓ ε = 2^(2p) ε / 2^(2mℓ)`, the displayed power form. -/
theorem a1Bound_eq_power (p m ell : ℕ) (eps : ℝ) :
    a1Bound p m ell eps =
      ((2 : ℝ) ^ (2 * p) * eps) / (2 : ℝ) ^ (2 * (m * ell)) := by
  dsimp [a1Bound]
  rw [show (2 : ℝ) ^ (2 * p) = ((2 : ℝ) ^ p) ^ 2 by
    rw [show 2 * p = p * 2 by omega, pow_mul]]
  rw [show (2 : ℝ) ^ (2 * (m * ell)) = ((2 : ℝ) ^ (m * ell)) ^ 2 by
    rw [show 2 * (m * ell) = (m * ell) * 2 by omega, pow_mul]]

/--
Denominator arithmetic for Theorem 4.4: if `m + i = d`, the product of the `A₁` square-root
denominator `2^(mℓ)` and the `A₂` denominator `2^(iℓ)` is `2^(dℓ)`.
-/
theorem denominator_mul_eq_final (m i d ell : ℕ) (hdim : m + i = d) :
    (2 : ℝ) ^ (m * ell) * (2 : ℝ) ^ (i * ell) = (2 : ℝ) ^ (d * ell) := by
  calc
    (2 : ℝ) ^ (m * ell) * (2 : ℝ) ^ (i * ell)
        = (2 : ℝ) ^ (m * ell + i * ell) := by
          rw [← pow_add]
    _ = (2 : ℝ) ^ ((m + i) * ell) := by
          ring_nf
    _ = (2 : ℝ) ^ (d * ell) := by
          rw [hdim]

/--
Square identity behind the three-wise bound: if `m + i = d`, then
`a1Bound p m ℓ ε · (a2Bound q i ℓ η)² = (finalBound p q d ℓ η ε)²`. The exponent is not
weakened: the square root of the `A₁` power contributes `p` and the `A₂` power contributes `q`.
-/
theorem a1Bound_mul_a2Bound_sq_eq_finalBound_sq
    (p q m i d ell : ℕ) {eta eps : ℝ} (heps : 0 ≤ eps)
    (hdim : m + i = d) :
    a1Bound p m ell eps * (a2Bound q i ell eta) ^ 2 =
      (finalBound p q d ell eta eps) ^ 2 := by
  let P : ℝ := (2 : ℝ) ^ p
  let Q : ℝ := (2 : ℝ) ^ q
  let A : ℝ := (2 : ℝ) ^ (m * ell)
  let B : ℝ := (2 : ℝ) ^ (i * ell)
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
  have hden : A * B = D := by
    dsimp [A, B, D]
    exact denominator_mul_eq_final m i d ell hdim
  calc
    a1Bound p m ell eps * (a2Bound q i ell eta) ^ 2
        = (P ^ 2 * eps) * (Q * eta) ^ 2 / (A * B) ^ 2 := by
          dsimp [a1Bound, a2Bound, P, Q, A, B]
          field_simp [hA, hB]
    _ = (P ^ 2 * eps) * (Q * eta) ^ 2 / D ^ 2 := by
          rw [hden]
    _ = (finalBound p q d ell eta eps) ^ 2 := by
          dsimp [finalBound, P, Q, D]
          rw [pow_add]
          field_simp [hD]
          ring_nf
          rw [Real.sq_sqrt heps]
          ring

/-- If `m + i = d`, then `√(a1Bound p m ℓ ε) · a2Bound q i ℓ η = finalBound p q d ℓ η ε`. -/
theorem sqrt_a1Bound_mul_a2Bound_eq_finalBound
    (p q m i d ell : ℕ) {eta eps : ℝ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (hdim : m + i = d) :
    √(a1Bound p m ell eps) * a2Bound q i ell eta =
      finalBound p q d ell eta eps := by
  have hleft_nonneg :
      0 ≤ √(a1Bound p m ell eps) * a2Bound q i ell eta := by
    exact mul_nonneg (Real.sqrt_nonneg _) (a2Bound_nonneg heta)
  have hright_nonneg : 0 ≤ finalBound p q d ell eta eps :=
    finalBound_nonneg heta
  have hsq :
      (√(a1Bound p m ell eps) * a2Bound q i ell eta) ^ 2 =
        (finalBound p q d ell eta eps) ^ 2 := by
    calc
      (√(a1Bound p m ell eps) * a2Bound q i ell eta) ^ 2
          = a1Bound p m ell eps * (a2Bound q i ell eta) ^ 2 := by
            rw [mul_pow]
            rw [Real.sq_sqrt (a1Bound_nonneg heps)]
      _ = (finalBound p q d ell eta eps) ^ 2 :=
            a1Bound_mul_a2Bound_sq_eq_finalBound_sq p q m i d ell heps hdim
  nlinarith [hleft_nonneg, hright_nonneg, hsq]

/--
If `β ≤ a1Bound p m ℓ ε`, `0 ≤ α ≤ a2Bound q i ℓ η` and `m + i = d`, then
`√β · α ≤ finalBound p q d ℓ η ε`. This is the step after the Appendix A Cauchy–Schwarz lemma has
bounded a three-wise average by `√β · α`.
-/
theorem sqrt_mul_le_finalBound
    {beta alpha eta eps : ℝ} {p q m i d ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (halpha_nonneg : 0 ≤ alpha)
    (hbeta : beta ≤ a1Bound p m ell eps)
    (halpha : alpha ≤ a2Bound q i ell eta)
    (hdim : m + i = d) :
    √beta * alpha ≤ finalBound p q d ell eta eps := by
  have hsqrt : √beta ≤ √(a1Bound p m ell eps) :=
    Real.sqrt_le_sqrt hbeta
  calc
    √beta * alpha
        ≤ √(a1Bound p m ell eps) * a2Bound q i ell eta := by
          exact mul_le_mul hsqrt halpha halpha_nonneg (Real.sqrt_nonneg _)
    _ = finalBound p q d ell eta eps :=
          sqrt_a1Bound_mul_a2Bound_eq_finalBound p q m i d ell heta heps hdim

/--
Three-wise convolution bound: if every `∑_{p,q} c(g,t,p,q)²` is at most `β ≤ a1Bound`, and the
average over `g` of `∑_{t,w,p} a(g,w,t,p)²` is at most `α ≤ a2Bound`, then the average over `g`
of `∑_t |∑_{w,p,q} a(g,w,t,p) a(g,w,t,q) c(g,t,p,q)|` is at most `finalBound p q d ℓ η ε`.

The proof composes the Appendix A Cauchy–Schwarz estimate with `sqrt_mul_le_finalBound`.
-/
theorem avg_sum_abs_threewise_convolution_le_finalBound
    {G T W P : Type*} [Fintype G] [Fintype T] [Fintype W] [Fintype P]
    (a : G → W → T → P → ℝ) (c : G → T → P → P → ℝ)
    {beta alpha eta eps : ℝ} {p q m i d ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (halpha_nonneg : 0 ≤ alpha)
    (hC : ∀ g t, (∑ p : P, ∑ q : P, (c g t p q) ^ 2) ≤ beta)
    (hA : Probability.avg (fun g : G => ∑ t : T, ∑ w : W, ∑ p : P,
      (a g w t p) ^ 2) ≤ alpha)
    (hbeta : beta ≤ a1Bound p m ell eps)
    (halpha : alpha ≤ a2Bound q i ell eta)
    (hdim : m + i = d) :
    Probability.avg (fun g : G => ∑ t : T,
      |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|) ≤
      finalBound p q d ell eta eps := by
  have hcore :
      Probability.avg (fun g : G => ∑ t : T,
        |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|) ≤
        √beta * alpha :=
    avg_sum_abs_threewise_convolution_le_sqrt_bound_mul_avg_sq a c hC hA
  exact hcore.trans
    (sqrt_mul_le_finalBound heta heps halpha_nonneg hbeta halpha hdim)

/-- Monotonicity in the numerator exponents. -/
theorem finalBound_mono_pq {p p' q q' d ell : ℕ} {eta eps : ℝ}
    (hp : p ≤ p') (hq : q ≤ q') (heta : 0 ≤ eta) :
    finalBound p q d ell eta eps ≤ finalBound p' q' d ell eta eps := by
  have hpow : (2 : ℝ) ^ (p + q) ≤ (2 : ℝ) ^ (p' + q') := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add hp hq)
  have hmass : 0 ≤ eta * √eps := mul_nonneg heta (Real.sqrt_nonneg eps)
  have hnum :
      (2 : ℝ) ^ (p + q) * eta * √eps ≤
        (2 : ℝ) ^ (p' + q') * eta * √eps := by
    calc
      (2 : ℝ) ^ (p + q) * eta * √eps
          = (2 : ℝ) ^ (p + q) * (eta * √eps) := by
            ring
      _ ≤ (2 : ℝ) ^ (p' + q') * (eta * √eps) :=
            mul_le_mul_of_nonneg_right hpow hmass
      _ = (2 : ℝ) ^ (p' + q') * eta * √eps := by
            ring
  dsimp [finalBound]
  exact div_le_div_of_nonneg_right hnum
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d * ell))

/--
Rank-monotone form of `sqrt_mul_le_finalBound` with the paper's exponents: if the `A₁` and `A₂`
bounds hold at level `i` with exponents `3i³` and `i²`, and `i ≤ r`, then
`√β · α ≤ finalBound (3r³) (r²) d ℓ η ε`.
-/
theorem sqrt_mul_le_paperExactFinalBound
    {beta alpha eta eps : ℝ} {m i d ell r : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (halpha_nonneg : 0 ≤ alpha)
    (hbeta : beta ≤ a1Bound (3 * i ^ 3) m ell eps)
    (halpha : alpha ≤ a2Bound (i ^ 2) i ell eta)
    (hdim : m + i = d) (hir : i ≤ r) :
    √beta * alpha ≤ finalBound (3 * r ^ 3) (r ^ 2) d ell eta eps := by
  have hbase :
      √beta * alpha ≤ finalBound (3 * i ^ 3) (i ^ 2) d ell eta eps :=
    sqrt_mul_le_finalBound heta heps halpha_nonneg hbeta halpha hdim
  have hp : 3 * i ^ 3 ≤ 3 * r ^ 3 :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hir 3)
  have hq : i ^ 2 ≤ r ^ 2 :=
    Nat.pow_le_pow_left hir 2
  exact hbase.trans (finalBound_mono_pq hp hq heta)

/--
Rank-monotone three-wise convolution bound: the form of
`avg_sum_abs_threewise_convolution_le_finalBound` with the `A₁`, `A₂` exponents `3i³`, `i²` and
`i ≤ r`, giving the exponent `3r³ + r²`. This is the last step of Theorem 4.4.
-/
theorem avg_sum_abs_threewise_convolution_le_paperExactFinalBound
    {G T W P : Type*} [Fintype G] [Fintype T] [Fintype W] [Fintype P]
    (a : G → W → T → P → ℝ) (c : G → T → P → P → ℝ)
    {beta alpha eta eps : ℝ} {m i d ell r : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (halpha_nonneg : 0 ≤ alpha)
    (hC : ∀ g t, (∑ p : P, ∑ q : P, (c g t p q) ^ 2) ≤ beta)
    (hA : Probability.avg (fun g : G => ∑ t : T, ∑ w : W, ∑ p : P,
      (a g w t p) ^ 2) ≤ alpha)
    (hbeta : beta ≤ a1Bound (3 * i ^ 3) m ell eps)
    (halpha : alpha ≤ a2Bound (i ^ 2) i ell eta)
    (hdim : m + i = d) (hir : i ≤ r) :
    Probability.avg (fun g : G => ∑ t : T,
      |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|) ≤
      finalBound (3 * r ^ 3) (r ^ 2) d ell eta eps := by
  have hcore :
      Probability.avg (fun g : G => ∑ t : T,
        |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|) ≤
        √beta * alpha :=
    avg_sum_abs_threewise_convolution_le_sqrt_bound_mul_avg_sq a c hC hA
  exact hcore.trans
    (sqrt_mul_le_paperExactFinalBound heta heps halpha_nonneg hbeta halpha hdim hir)

/--
Dimension arithmetic after Lemma 4.6: if `s` common rows and `t` extra
`M₁ ∩ M₂` rows have been removed, the tail dimension `i - s - t` plus the
level `i` is the total span dimension `2*i - s - t`.
-/
theorem tailDim_add_level_eq_threewiseDim {i s t : ℕ} (hst : s + t ≤ i) :
    (i - s - t) + i = 2 * i - s - t := by
  omega

/--
The bound `√β · α ≤ finalBound (3r³) (r²) (2i - s - t) ℓ η ε` of Theorem 4.4 with the Lemma 4.6
parameters: the `A₁` tail dimension is `i - s - t`, and `s + t ≤ i ≤ r`.
-/
theorem sqrt_mul_le_threewiseCanonicalFinalBound
    {beta alpha eta eps : ℝ} {i s t ell r : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (halpha_nonneg : 0 ≤ alpha)
    (hst : s + t ≤ i) (hir : i ≤ r)
    (hbeta : beta ≤ a1Bound (3 * i ^ 3) (i - s - t) ell eps)
    (halpha : alpha ≤ a2Bound (i ^ 2) i ell eta) :
    √beta * alpha ≤ finalBound (3 * r ^ 3) (r ^ 2) (2 * i - s - t) ell eta eps := by
  exact sqrt_mul_le_paperExactFinalBound heta heps halpha_nonneg hbeta halpha
    (tailDim_add_level_eq_threewiseDim hst) hir

/--
The three-wise convolution bound of Theorem 4.4 with the Lemma 4.6 parameters: under
`s + t ≤ i ≤ r` and the `A₁`, `A₂` bounds at level `i`, the convolution average is at most
`finalBound (3r³) (r²) (2i - s - t) ℓ η ε`.
-/
theorem avg_sum_abs_threewise_convolution_le_threewiseCanonicalFinalBound
    {G T W P : Type*} [Fintype G] [Fintype T] [Fintype W] [Fintype P]
    (a : G → W → T → P → ℝ) (c : G → T → P → P → ℝ)
    {beta alpha eta eps : ℝ} {i s t ell r : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps) (halpha_nonneg : 0 ≤ alpha)
    (hst : s + t ≤ i) (hir : i ≤ r)
    (hC : ∀ g t, (∑ p : P, ∑ q : P, (c g t p q) ^ 2) ≤ beta)
    (hA : Probability.avg (fun g : G => ∑ t : T, ∑ w : W, ∑ p : P,
      (a g w t p) ^ 2) ≤ alpha)
    (hbeta : beta ≤ a1Bound (3 * i ^ 3) (i - s - t) ell eps)
    (halpha : alpha ≤ a2Bound (i ^ 2) i ell eta) :
    Probability.avg (fun g : G => ∑ t : T,
      |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|) ≤
      finalBound (3 * r ^ 3) (r ^ 2) (2 * i - s - t) ell eta eps := by
  have hcore :
      Probability.avg (fun g : G => ∑ t : T,
        |∑ w : W, ∑ p : P, ∑ q : P, a g w t p * a g w t q * c g t p q|) ≤
        √beta * alpha :=
    avg_sum_abs_threewise_convolution_le_sqrt_bound_mul_avg_sq a c hC hA
  exact hcore.trans
    (sqrt_mul_le_threewiseCanonicalFinalBound
      heta heps halpha_nonneg hst hir hbeta halpha)

end ThreeWiseScalar
end Grassmann.Pseudorandom
