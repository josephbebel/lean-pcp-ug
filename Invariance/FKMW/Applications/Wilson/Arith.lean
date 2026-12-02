import Invariance.FKMW.Applications.Wilson.Basic
import Invariance.FKMW.Applications.Wilson.Poly

/-!
# Arithmetic of Wilson's eigenvalues

The purely arithmetic facts about Wilson's eigenvalues `wilsonEigenvalue` of the
`t`-intersection matrix, from §9 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the
slice*: Theorem 9.5 (Wilson's eigenvalue properties), Lemma 9.6 (the size of `λ_{t+2}`) and
Lemma 9.7 (the measure gap between a `t`-star and a `(t,1)`-Frankl family). Items (c), (d) of
Theorem 9.5 and Lemma 9.6 are stated for `k ≥ t + 2`, and Lemma 9.7 is corrected at `k = t + 1`
(`ERRATA.md` E135).
-/

namespace Invariance.FKMW

section

namespace Applications

open scoped BigOperators

noncomputable section

/-- Size of the `(t,1)`-Frankl family on a `(t+2)`-set `S`: `A` meets `S` in `≥ t+1` points.
For `k = t+1` the second summand is absent (it is `C(·, -1) = 0`, not `C(·, 0) = 1`). -/
def franklCard (t k n : ℕ) : ℕ :=
  (t + 2) * Nat.choose (n - t - 2) (k - t - 1) +
    if t + 2 ≤ k then Nat.choose (n - t - 2) (k - t - 2) else 0

lemma deficit_ratio_case1 (t b r : ℝ) (ht : 2 ≤ t) (hb : 2 ≤ b) (hr : 0 < r) (hrb : r ≤ b) :
    ((t + 1) * b + 1 + r) * ((t + 1) * b + r) ≤ (t + 3) ^ 2 * (b + t) * (t * b + r + 1) := by
  have h1 : (t + 1) * b + 1 + r ≤ (t + 3) * b := by nlinarith
  have h2 : (t + 1) * b + r ≤ (t + 3) * b := by nlinarith
  have h3 : 0 ≤ (t + 1) * b + r := by positivity
  calc ((t + 1) * b + 1 + r) * ((t + 1) * b + r) ≤ ((t + 3) * b) * ((t + 3) * b) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = (t + 3) ^ 2 * (b * b) := by ring
    _ ≤ (t + 3) ^ 2 * ((b + t) * (t * b + r + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = (t + 3) ^ 2 * (b + t) * (t * b + r + 1) := by ring

lemma deficit_ratio_case2 (t b r : ℝ) (ht : 2 ≤ t) (hb : 2 ≤ b) (hr : 1 ≤ r) (hbr : b ≤ r) :
    ((t + 1) * b + 1 + r) * ((t + 1) * b + r) ≤ (t + 3) ^ 2 * (r * (r + 1 + t * b)) := by
  have h1 : (t + 1) * b + 1 + r ≤ (t + 3) * r := by nlinarith
  have h2 : (t + 1) * b + r ≤ (t + 3) * r := by nlinarith
  have h3 : 0 ≤ (t + 1) * b + r := by positivity
  calc ((t + 1) * b + 1 + r) * ((t + 1) * b + r) ≤ ((t + 3) * r) * ((t + 3) * r) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = (t + 3) ^ 2 * (r * r) := by ring
    _ ≤ (t + 3) ^ 2 * (r * (r + 1 + t * b)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ r * (1 + t * b) := by positivity
        nlinarith

lemma deficit_ratio_lower (t b r : ℝ) (ht : 2 ≤ t) (hb : 2 ≤ b) (hr : 1 ≤ r) :
    (1 / (t + 3) ^ 2) * min (r / (b + t)) 1 ≤
      r * (r + 1 + t * b) / (((t + 1) * b + 1 + r) * ((t + 1) * b + r)) := by
  have hd : 0 < ((t + 1) * b + 1 + r) * ((t + 1) * b + r) := by positivity
  rw [le_div_iff₀ hd]
  have ht3 : 0 < (t + 3) ^ 2 := by positivity
  rcases le_or_gt r b with hrb | hbr
  · have hm : min (r / (b + t)) 1 ≤ r / (b + t) := min_le_left _ _
    have key := deficit_ratio_case1 t b r ht hb (by linarith) hrb
    have hbt : 0 < b + t := by positivity
    calc 1 / (t + 3) ^ 2 * min (r / (b + t)) 1 *
          (((t + 1) * b + 1 + r) * ((t + 1) * b + r))
        ≤ 1 / (t + 3) ^ 2 * (r / (b + t)) *
          (((t + 1) * b + 1 + r) * ((t + 1) * b + r)) := by gcongr
      _ ≤ 1 / (t + 3) ^ 2 * (r / (b + t)) *
          ((t + 3) ^ 2 * (b + t) * (t * b + r + 1)) := by gcongr
      _ = r * (t * b + r + 1) := by field_simp
      _ ≤ r * (r + 1 + t * b) := by nlinarith
  · have hm : min (r / (b + t)) 1 ≤ 1 := min_le_right _ _
    have key := deficit_ratio_case2 t b r ht hb hr hbr.le
    calc 1 / (t + 3) ^ 2 * min (r / (b + t)) 1 *
          (((t + 1) * b + 1 + r) * ((t + 1) * b + r))
        ≤ 1 / (t + 3) ^ 2 * 1 * (((t + 1) * b + 1 + r) * ((t + 1) * b + r)) := by gcongr
      _ ≤ 1 / (t + 3) ^ 2 * ((t + 3) ^ 2 * (r * (r + 1 + t * b))) := by
          rw [mul_one]; gcongr
      _ = r * (r + 1 + t * b) := by field_simp

lemma frankl_deficit_eq (t B r A : ℕ) (hA : A + 1 = (t + 1) * (B + 2) + r) :
    (((Nat.choose (A + 2) (B + 2) : ℕ) : ℝ) -
        (((t : ℝ) + 2) * (Nat.choose A (B + 1) : ℝ) + (Nat.choose A B : ℝ))) *
        (((A : ℝ) + 2) * ((A : ℝ) + 1)) =
      (Nat.choose (A + 2) (B + 2) : ℝ) * ((r : ℝ) * ((r : ℝ) + 1 + t * ((B : ℝ) + 2))) := by
  have hBA : B ≤ A := by nlinarith
  set M : ℝ := (Nat.choose (A + 2) (B + 2) : ℝ) with hM
  set x : ℝ := (Nat.choose A B : ℝ) with hx
  set y : ℝ := (Nat.choose A (B + 1) : ℝ) with hy
  have h1 : (Nat.choose A B : ℕ) * ((A + 1) * (A + 2)) =
      Nat.choose (A + 2) (B + 2) * ((B + 1) * (B + 2)) := by
    have e1 := Nat.add_one_mul_choose_eq A B
    have e2 := Nat.add_one_mul_choose_eq (A + 1) (B + 1)
    calc Nat.choose A B * ((A + 1) * (A + 2))
        = (A + 2) * ((A + 1) * Nat.choose A B) := by ring
      _ = (A + 2) * (Nat.choose (A + 1) (B + 1) * (B + 1)) := by rw [e1]
      _ = ((A + 1 + 1) * Nat.choose (A + 1) (B + 1)) * (B + 1) := by ring
      _ = Nat.choose (A + 1 + 1) (B + 1 + 1) * (B + 1 + 1) * (B + 1) := by rw [e2]
      _ = Nat.choose (A + 2) (B + 2) * ((B + 1) * (B + 2)) := by ring
  have h2 : Nat.choose A (B + 1) * (B + 1) = Nat.choose A B * (A - B) :=
    Nat.choose_succ_right_eq A B
  have hxP : x * (((A : ℝ) + 2) * ((A : ℝ) + 1)) = M * (((B : ℝ) + 2) * ((B : ℝ) + 1)) := by
    have := congrArg (fun z : ℕ => (z : ℝ)) h1
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    rw [hx, hM]; linear_combination this
  have hyB : y * ((B : ℝ) + 1) = x * ((A : ℝ) - B) := by
    have := congrArg (fun z : ℕ => (z : ℝ)) h2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBA] at this
    rw [hy, hx]; exact this
  have hyP : y * (((A : ℝ) + 2) * ((A : ℝ) + 1)) = M * (((B : ℝ) + 2) * ((A : ℝ) - B)) := by
    have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hB1
    linear_combination (((A : ℝ) + 2) * ((A : ℝ) + 1)) * hyB + ((A : ℝ) - B) * hxP
  have hA' : (A : ℝ) = ((t : ℝ) + 1) * ((B : ℝ) + 2) + r - 1 := by
    have := congrArg (fun z : ℕ => (z : ℝ)) hA
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at this
    linarith
  have key : ((A : ℝ) + 2) * ((A : ℝ) + 1) - ((t : ℝ) + 2) * (((B : ℝ) + 2) * ((A : ℝ) - B)) -
      ((B : ℝ) + 2) * ((B : ℝ) + 1) - (r : ℝ) * ((r : ℝ) + 1 + t * ((B : ℝ) + 2)) = 0 := by
    rw [hA']; ring
  linear_combination (-((t : ℝ) + 2)) * hyP - hxP + M * key

lemma deficit_k_succ (t r : ℕ) (ht : 2 ≤ t) (hr : 0 < r) :
    (1 / ((t : ℝ) + 3) ^ 2) * min ((r : ℝ) / ((t + 1 : ℕ) : ℝ)) 1 * ((r : ℝ) + t + 2) ≤ (r : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hc : 0 < 1 / ((t : ℝ) + 3) ^ 2 := by positivity
  have hsq : ((t : ℝ) + 3) ^ 2 ≥ 16 := by nlinarith
  rcases le_or_gt (r : ℝ) ((t : ℝ) + 1) with h | h
  · have hm : min ((r : ℝ) / ((t + 1 : ℕ) : ℝ)) 1 ≤ (r : ℝ) / ((t : ℝ) + 1) := by
      push_cast; exact min_le_left _ _
    have : 1 / ((t : ℝ) + 3) ^ 2 * ((r : ℝ) + t + 2) ≤ ((t : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    calc 1 / ((t : ℝ) + 3) ^ 2 * min ((r : ℝ) / ((t + 1 : ℕ) : ℝ)) 1 * ((r : ℝ) + t + 2)
        ≤ 1 / ((t : ℝ) + 3) ^ 2 * ((r : ℝ) / ((t : ℝ) + 1)) * ((r : ℝ) + t + 2) := by gcongr
      _ = ((r : ℝ) / ((t : ℝ) + 1)) * (1 / ((t : ℝ) + 3) ^ 2 * ((r : ℝ) + t + 2)) := by ring
      _ ≤ ((r : ℝ) / ((t : ℝ) + 1)) * ((t : ℝ) + 1) := by gcongr
      _ = (r : ℝ) := by field_simp
  · have hm : min ((r : ℝ) / ((t + 1 : ℕ) : ℝ)) 1 ≤ 1 := min_le_right _ _
    have : 1 / ((t : ℝ) + 3) ^ 2 * ((r : ℝ) + t + 2) ≤ (r : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
    calc 1 / ((t : ℝ) + 3) ^ 2 * min ((r : ℝ) / ((t + 1 : ℕ) : ℝ)) 1 * ((r : ℝ) + t + 2)
        ≤ 1 / ((t : ℝ) + 3) ^ 2 * 1 * ((r : ℝ) + t + 2) := by gcongr
      _ ≤ (r : ℝ) := by rw [mul_one]; exact this

/-- **Lemma 9.7** (corrected for `k = t+1`, where the Frankl family has no `C(·,-1)`
summand): the relative gap between a `t`-star and a `(t,1)`-Frankl family is `Ω_t(min(r/k,1))`. -/
theorem measure_deficit' (t : ℕ) (ht : 2 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n r : ℕ}, t + 1 ≤ k → 0 < r → n = (t + 1) * (k - t + 1) + r →
      c * min ((r : ℝ) / k) 1 * (Nat.choose (n - t) (k - t) : ℝ) ≤
        (Nat.choose (n - t) (k - t) : ℝ) - (franklCard t k n : ℝ) := by
  refine ⟨1 / ((t : ℝ) + 3) ^ 2, by positivity, ?_⟩
  intro k n r hk hr hn
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
  · -- `k = t + 1`
    subst hk1
    have hn' : n = (t + 1) * 2 + r := by simpa using hn
    have hnt : n - t = r + t + 2 := by
      omega
    have hnt2 : n - t - 2 = r + t := by omega
    have hF : franklCard t (t + 1) n = t + 2 := by
      simp [franklCard, hnt2]
    rw [hF, show t + 1 - t = 1 by omega, hnt, Nat.choose_one_right]
    have := deficit_k_succ t r ht hr
    push_cast at this ⊢
    linarith
  · -- `k ≥ t + 2`
    obtain ⟨B, rfl⟩ : ∃ B, k = t + 2 + B := ⟨k - (t + 2), by omega⟩
    have hkt : t + 2 + B - t = B + 2 := by omega
    have hn' : n = (t + 1) * (B + 3) + r := by
      rw [hn, hkt]
    have hexp : (t + 1) * (B + 3) = (t + 1) * (B + 2) + (t + 1) := by ring
    have hnt : n - t = (n - t - 2) + 2 := by omega
    set A : ℕ := n - t - 2 with hAdef
    have hn2 : n = (t + 1) * (B + 2) + r + (t + 1) := by rw [hn', hexp]; ring
    have hA : A + 1 = (t + 1) * (B + 2) + r := by omega
    have hF : franklCard t (t + 2 + B) n = (t + 2) * Nat.choose A (B + 1) + Nat.choose A B := by
      have e1 : t + 2 + B - t - 1 = B + 1 := by omega
      have e2 : t + 2 + B - t - 2 = B := by omega
      simp only [franklCard, e1, e2, show t + 2 ≤ t + 2 + B by omega, ite_true]
      rfl
    rw [hF, hnt, hkt]
    have heq := frankl_deficit_eq t B r A hA
    have hBA : B + 2 ≤ (t + 1) * (B + 2) := Nat.le_mul_of_pos_left _ (by omega)
    have hMpos : (0 : ℝ) < (Nat.choose (A + 2) (B + 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hP : (0 : ℝ) < ((A : ℝ) + 2) * ((A : ℝ) + 1) := by positivity
    have hlow := deficit_ratio_lower (t : ℝ) ((B : ℝ) + 2) (r : ℝ) ht' (by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]) hr'
    have hAr : ((A : ℝ) + 1) = ((t : ℝ) + 1) * ((B : ℝ) + 2) + r := by exact_mod_cast hA
    have hkc : (((t + 2 + B : ℕ) : ℝ)) = ((B : ℝ) + 2) + t := by push_cast; ring
    rw [hkc]
    have hden : ((t + 1) * ((B : ℝ) + 2) + 1 + r) * ((t + 1) * ((B : ℝ) + 2) + r) =
        ((A : ℝ) + 2) * ((A : ℝ) + 1) := by
      rw [show ((t : ℝ) + 1) * ((B : ℝ) + 2) + 1 + r = (A : ℝ) + 2 by linarith,
        show ((t : ℝ) + 1) * ((B : ℝ) + 2) + r = (A : ℝ) + 1 by linarith]
    rw [hden] at hlow
    have hdiff : (Nat.choose (A + 2) (B + 2) : ℝ) -
        (((t : ℝ) + 2) * (Nat.choose A (B + 1) : ℝ) + (Nat.choose A B : ℝ)) =
        (Nat.choose (A + 2) (B + 2) : ℝ) *
          ((r : ℝ) * ((r : ℝ) + 1 + t * ((B : ℝ) + 2)) / (((A : ℝ) + 2) * ((A : ℝ) + 1))) := by
      rw [mul_div_assoc', eq_div_iff hP.ne', ← heq]
    push_cast
    rw [hdiff]
    calc 1 / ((t : ℝ) + 3) ^ 2 * min ((r : ℝ) / ((B : ℝ) + 2 + t)) 1 *
          (Nat.choose (A + 2) (B + 2) : ℝ)
        = (Nat.choose (A + 2) (B + 2) : ℝ) *
          (1 / ((t : ℝ) + 3) ^ 2 * min ((r : ℝ) / ((B : ℝ) + 2 + t)) 1) := by ring
      _ ≤ _ := by gcongr

/-! ### Eigenvalue terms -/

/-- The `i`-th summand of `wilsonEigenvalue`. -/
def wilsonTerm (t k n e i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (Nat.choose (k - 1 - i) (k - t) : ℝ) * (Nat.choose (k - e) i : ℝ) *
      (Nat.choose (n - k - e + i) (k - e) : ℝ) / (Nat.choose (n - k - t + i) (k - t) : ℝ)

lemma wilsonEigenvalue_eq (t k n e : ℕ) :
    wilsonEigenvalue t k n e =
      1 + (-1 : ℝ) ^ (t + 1 + e) * ∑ i ∈ Finset.range t, wilsonTerm t k n e i := rfl

/-- Term formula for `1 ≤ e ≤ t`: a polynomial in `i`. -/
lemma wilsonTerm_eq_of_le {t k n e i : ℕ} (hi : i < t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (he1 : 1 ≤ e) (het : e ≤ t) :
    wilsonTerm t k n e i =
      (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((t - 1 - i).factorial : ℝ)) *
        ((k - 1 - i).descFactorial (e - 1) : ℝ) *
          ((n - k - e + i).descFactorial (t - e) : ℝ) := by
  unfold wilsonTerm
  by_cases hik : i + e ≤ k
  · have h1 : k - t ≤ k - 1 - i := by omega
    have h2 : i ≤ k - e := by omega
    have h3 : k - e ≤ n - k - e + i := by omega
    have h4 : k - t ≤ n - k - t + i := by omega
    have h5 : e - 1 ≤ k - 1 - i := by omega
    have h6 : t - e ≤ n - k - e + i := by omega
    have e1 : k - 1 - i - (k - t) = t - 1 - i := by omega
    have e3 : n - k - e + i - (k - e) = n - 2 * k + i := by omega
    have e4 : n - k - t + i - (k - t) = n - 2 * k + i := by omega
    have e5 : k - 1 - i - (e - 1) = k - e - i := by omega
    have e6 : n - k - e + i - (t - e) = n - k - t + i := by omega
    have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
    have hd1 : ((k - e - i).factorial : ℝ) * ((k - 1 - i).descFactorial (e - 1) : ℝ) =
        ((k - 1 - i).factorial : ℝ) := by
      have := Nat.factorial_mul_descFactorial h5
      rw [e5] at this
      exact_mod_cast this
    have hd2 : ((n - k - t + i).factorial : ℝ) * ((n - k - e + i).descFactorial (t - e) : ℝ) =
        ((n - k - e + i).factorial : ℝ) := by
      have := Nat.factorial_mul_descFactorial h6
      rw [e6] at this
      exact_mod_cast this
    have hD1 : ((k - 1 - i).descFactorial (e - 1) : ℝ) =
        ((k - 1 - i).factorial : ℝ) / ((k - e - i).factorial : ℝ) := by
      rw [eq_div_iff (hf _), mul_comm]; exact hd1
    have hD2 : ((n - k - e + i).descFactorial (t - e) : ℝ) =
        ((n - k - e + i).factorial : ℝ) / ((n - k - t + i).factorial : ℝ) := by
      rw [eq_div_iff (hf _), mul_comm]; exact hd2
    rw [Nat.cast_choose ℝ h1, Nat.cast_choose ℝ h2, Nat.cast_choose ℝ h3, Nat.cast_choose ℝ h4,
      hD1, hD2, e1, e3, e4]
    field_simp
  · have h2 : k - e < i := by omega
    have h5 : k - 1 - i < e - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt h2, Nat.descFactorial_eq_zero_iff_lt.2 h5]
    simp

/-! ### Finite differences of polynomials -/

open Polynomial in
/-- The alternating binomial sum of a polynomial of degree `m` is `(-1)^m m! · lc`. -/
lemma alt_binom_sum_poly (P : ℝ[X]) (m : ℕ) (hP : P.natDegree = m) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * P.eval (i : ℝ) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * P.leadingCoeff := by
  have h := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) 0
  rw [hP, fwdDiff_iter_eq_sum_shift] at h
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Pi.smul_apply, smul_eq_mul,
    Pi.natCast_apply] at h
  have h2 : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * P.eval (i : ℝ) =
      (-1 : ℝ) ^ m * ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - i) * (m.choose i : ℝ) * P.eval (i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : (-1 : ℝ) ^ i = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - i) := by
      rw [← pow_add, show m + (m - i) = 2 * (m - i) + i by omega, pow_add, pow_mul]
      simp
    rw [this]; ring
  rw [h2, h]
  ring

/-! ### The polynomial behind the terms -/

open Polynomial in
lemma wilson_lin_neg_natDegree (a : ℝ) : (Polynomial.C a - Polynomial.X : ℝ[X]).natDegree = 1 := by
  have : (Polynomial.C a - Polynomial.X : ℝ[X]) = -(Polynomial.X - Polynomial.C a) := by ring
  rw [this, natDegree_neg, natDegree_X_sub_C]

open Polynomial in
lemma wilson_lin_neg_lc (a : ℝ) : (Polynomial.C a - Polynomial.X : ℝ[X]).leadingCoeff = -1 := by
  have : (Polynomial.C a - Polynomial.X : ℝ[X]) = -(Polynomial.X - Polynomial.C a) := by ring
  rw [this, leadingCoeff_neg, leadingCoeff_X_sub_C]

open Polynomial in
lemma wilson_lin_pos_natDegree (a : ℝ) : (Polynomial.X + Polynomial.C a : ℝ[X]).natDegree = 1 := natDegree_X_add_C a

open Polynomial in
lemma wilson_lin_pos_lc (a : ℝ) : (Polynomial.X + Polynomial.C a : ℝ[X]).leadingCoeff = 1 := leadingCoeff_X_add_C a

open Polynomial in
/-- The polynomial `i ↦ (k-1-i)^{\underline{e-1}} · (n-k-e+i)^{\underline{t-e}}`; for
`1 ≤ e ≤ t`, `i < t`, `t + 1 ≤ k` and `2k ≤ n`, `wilsonTerm t k n e i` is
`(-1)^i / (i! (t-1-i)!)` times its value at `i` (`wilsonTerm_eq_poly`). -/
def wilsonPoly (t k n e : ℕ) : ℝ[X] :=
  (descPochhammer ℝ (e - 1)).comp (Polynomial.C ((k : ℝ) - 1) - Polynomial.X) *
    (descPochhammer ℝ (t - e)).comp (Polynomial.X + Polynomial.C ((n : ℝ) - k - e))

open Polynomial in
lemma wilsonPoly_lc1 (k e : ℕ) :
    ((descPochhammer ℝ (e - 1)).comp (Polynomial.C ((k : ℝ) - 1) - Polynomial.X)).leadingCoeff = (-1) ^ (e - 1) := by
  rw [leadingCoeff_comp (by rw [wilson_lin_neg_natDegree]; exact one_ne_zero),
    (monic_descPochhammer ℝ (e - 1)).leadingCoeff, wilson_lin_neg_lc, descPochhammer_natDegree, one_mul]

open Polynomial in
lemma wilsonPoly_lc2 (t n k e : ℕ) :
    ((descPochhammer ℝ (t - e)).comp (Polynomial.X + Polynomial.C ((n : ℝ) - k - e))).leadingCoeff = 1 := by
  rw [leadingCoeff_comp (by rw [wilson_lin_pos_natDegree]; exact one_ne_zero),
    (monic_descPochhammer ℝ (t - e)).leadingCoeff, wilson_lin_pos_lc]
  simp

open Polynomial in
lemma wilsonPoly_natDegree (t k n e : ℕ) (het : e ≤ t) (he1 : 1 ≤ e) :
    (wilsonPoly t k n e).natDegree = t - 1 := by
  unfold wilsonPoly
  have h1 : ((descPochhammer ℝ (e - 1)).comp (Polynomial.C ((k : ℝ) - 1) - Polynomial.X)).natDegree = e - 1 := by
    rw [natDegree_comp, descPochhammer_natDegree, wilson_lin_neg_natDegree, mul_one]
  have h2 : ((descPochhammer ℝ (t - e)).comp (Polynomial.X + Polynomial.C ((n : ℝ) - k - e))).natDegree = t - e := by
    rw [natDegree_comp, descPochhammer_natDegree, wilson_lin_pos_natDegree, mul_one]
  have hne : (((descPochhammer ℝ (e - 1)).comp (Polynomial.C ((k : ℝ) - 1) - Polynomial.X)).leadingCoeff) *
      (((descPochhammer ℝ (t - e)).comp (Polynomial.X + Polynomial.C ((n : ℝ) - k - e))).leadingCoeff) ≠ 0 := by
    rw [wilsonPoly_lc1, wilsonPoly_lc2]; simp
  rw [natDegree_mul' hne, h1, h2]; omega

open Polynomial in
lemma wilsonPoly_lc (t k n e : ℕ) :
    (wilsonPoly t k n e).leadingCoeff = (-1) ^ (e - 1) := by
  unfold wilsonPoly
  rw [leadingCoeff_mul, wilsonPoly_lc1, wilsonPoly_lc2, mul_one]

open Polynomial in
lemma wilsonPoly_eval {t k n e i : ℕ} (hi : i < t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (he1 : 1 ≤ e) (het : e ≤ t) :
    (wilsonPoly t k n e).eval (i : ℝ) =
      ((k - 1 - i).descFactorial (e - 1) : ℝ) * ((n - k - e + i).descFactorial (t - e) : ℝ) := by
  unfold wilsonPoly
  have c1 : ((k - 1 - i : ℕ) : ℝ) = (k : ℝ) - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have c2 : ((n - k - e + i : ℕ) : ℝ) = (i : ℝ) + ((n : ℝ) - k - e) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add]
  rw [← c1, ← c2, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial]

lemma wilsonTerm_eq_poly {t k n e i : ℕ} (hi : i < t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (he1 : 1 ≤ e) (het : e ≤ t) :
    wilsonTerm t k n e i =
      (-1 : ℝ) ^ i * ((t - 1).choose i : ℝ) * (wilsonPoly t k n e).eval (i : ℝ) /
        ((t - 1).factorial : ℝ) := by
  rw [wilsonTerm_eq_of_le hi hk hn he1 het, wilsonPoly_eval hi hk hn he1 het,
    Nat.cast_choose ℝ (by omega : i ≤ t - 1)]
  have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  have : t - 1 - i = t - 1 - i := rfl
  field_simp

lemma wilson_sum_of_le {t k n e : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (he1 : 1 ≤ e) (het : e ≤ t) :
    ∑ i ∈ Finset.range t, wilsonTerm t k n e i = (-1 : ℝ) ^ (t - 1) * (-1 : ℝ) ^ (e - 1) := by
  have hrange : Finset.range t = Finset.range ((t - 1) + 1) := by
    congr 1; omega
  have hf : ((t - 1).factorial : ℝ) ≠ 0 := by positivity
  calc ∑ i ∈ Finset.range t, wilsonTerm t k n e i
      = ∑ i ∈ Finset.range ((t - 1) + 1),
          (-1 : ℝ) ^ i * ((t - 1).choose i : ℝ) * (wilsonPoly t k n e).eval (i : ℝ) /
            ((t - 1).factorial : ℝ) := by
        rw [hrange]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact wilsonTerm_eq_poly (by have := Finset.mem_range.mp hi; omega) hk hn he1 het
    _ = (∑ i ∈ Finset.range ((t - 1) + 1),
          (-1 : ℝ) ^ i * ((t - 1).choose i : ℝ) * (wilsonPoly t k n e).eval (i : ℝ)) /
            ((t - 1).factorial : ℝ) := by rw [Finset.sum_div]
    _ = (-1 : ℝ) ^ (t - 1) * (-1 : ℝ) ^ (e - 1) := by
        rw [alt_binom_sum_poly (wilsonPoly t k n e) (t - 1) (wilsonPoly_natDegree t k n e het he1),
          wilsonPoly_lc]
        field_simp

/-- **Theorem 9.5 (b)**: `λ_e = 0` for `1 ≤ e ≤ t`. -/
theorem wilsonEigenvalue_eq_zero {t k n e : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (he1 : 1 ≤ e) (het : e ≤ t) : wilsonEigenvalue t k n e = 0 := by
  rw [wilsonEigenvalue_eq, wilson_sum_of_le ht hk hn he1 het]
  have : (-1 : ℝ) ^ (t + 1 + e) * ((-1 : ℝ) ^ (t - 1) * (-1 : ℝ) ^ (e - 1)) = -1 := by
    rw [← pow_add, ← pow_add]
    have : (-1 : ℝ) ^ (t + 1 + e + (t - 1 + (e - 1))) = (-1) ^ (2 * (t + e - 1) + 1) := by
      congr 1; omega
    rw [this, pow_succ, pow_mul]; simp
  rw [this]; ring

/-! ### The eigenvalue `λ_0` -/

lemma wilsonTerm_zero {t k n i : ℕ} (hi : i < t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n) :
    wilsonTerm t k n 0 i =
      (-1 : ℝ) ^ i * ((t - 1).choose i : ℝ) * ((n - k + i).descFactorial t : ℝ) /
        (((t - 1).factorial : ℝ) * ((k - i : ℕ) : ℝ)) := by
  unfold wilsonTerm
  simp only [Nat.sub_zero]
  have h1 : k - t ≤ k - 1 - i := by omega
  have h2 : i ≤ k := by omega
  have h3' : k ≤ n - k + i := by omega
  have h4 : k - t ≤ n - k - t + i := by omega
  have h6 : t ≤ n - k + i := by omega
  have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  have e1 : k - 1 - i - (k - t) = t - 1 - i := by omega
  have e3 : n - k + i - k = n - 2 * k + i := by omega
  have e4 : n - k - t + i - (k - t) = n - 2 * k + i := by omega
  have e6 : n - k + i - t = n - k - t + i := by omega
  have hd2 : ((n - k - t + i).factorial : ℝ) * ((n - k + i).descFactorial t : ℝ) =
      ((n - k + i).factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial h6
    rw [e6] at this
    exact_mod_cast this
  have hD2 : ((n - k + i).descFactorial t : ℝ) =
      ((n - k + i).factorial : ℝ) / ((n - k - t + i).factorial : ℝ) := by
    rw [eq_div_iff (hf _), mul_comm]; exact hd2
  have hkf : ((k - i).factorial : ℝ) = ((k - i : ℕ) : ℝ) * ((k - 1 - i).factorial : ℝ) := by
    have : k - i = (k - 1 - i) + 1 := by omega
    rw [this, Nat.factorial_succ]; push_cast; ring
  have hki : ((k - i : ℕ) : ℝ) ≠ 0 := by
    have : 0 < k - i := by omega
    positivity
  rw [Nat.cast_choose ℝ h1, Nat.cast_choose ℝ h2,
    Nat.cast_choose ℝ h3', Nat.cast_choose ℝ h4, Nat.cast_choose ℝ (by omega : i ≤ t - 1),
    hD2, e1, e3, e4, hkf]
  field_simp

open Polynomial in
/-- The polynomial `i ↦ (n-k+i)^{\underline t}` behind the `e = 0` terms. -/
def wilsonQ (t k n : ℕ) : ℝ[X] :=
  (descPochhammer ℝ t).comp (Polynomial.X + Polynomial.C ((n : ℝ) - k))

open Polynomial in
lemma wilsonQ_natDegree (t k n : ℕ) : (wilsonQ t k n).natDegree = t := by
  unfold wilsonQ
  rw [natDegree_comp, descPochhammer_natDegree, wilson_lin_pos_natDegree, mul_one]

open Polynomial in
lemma wilsonQ_lc (t k n : ℕ) : (wilsonQ t k n).leadingCoeff = 1 := by
  unfold wilsonQ
  rw [leadingCoeff_comp (by rw [wilson_lin_pos_natDegree]; exact one_ne_zero),
    (monic_descPochhammer ℝ t).leadingCoeff, wilson_lin_pos_lc]
  simp

open Polynomial in
lemma wilsonQ_eval {t k n : ℕ} (hn : k ≤ n) (i : ℕ) :
    (wilsonQ t k n).eval (i : ℝ) = ((n - k + i).descFactorial t : ℝ) := by
  unfold wilsonQ
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  have : ((n - k + i : ℕ) : ℝ) = (i : ℝ) + ((n : ℝ) - k) := by
    rw [Nat.cast_add, Nat.cast_sub hn]; ring
  rw [← this, descPochhammer_eval_eq_descFactorial]

open Polynomial in
lemma wilsonQ_eval_k {t k n : ℕ} (hn : k ≤ n) :
    (wilsonQ t k n).eval (k : ℝ) = (n.descFactorial t : ℝ) := by
  have := wilsonQ_eval (t := t) hn k
  rw [this, Nat.sub_add_cancel hn]

lemma wilson_sum_zero {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n) :
    ∑ i ∈ Finset.range t, wilsonTerm t k n 0 i =
      (-1 : ℝ) ^ (t - 1) * ((n.descFactorial t : ℝ) / (k.descFactorial t : ℝ) - 1) := by
  have hrange : Finset.range t = Finset.range ((t - 1) + 1) := by
    congr 1; omega
  obtain ⟨m, hm⟩ : ∃ m, m = t - 1 := ⟨_, rfl⟩
  have htm : t = m + 1 := by omega
  rw [hrange, ← hm]
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hQdeg1 : 1 ≤ (wilsonQ t k n).natDegree := by rw [wilsonQ_natDegree]; exact ht
  obtain ⟨R, hRdeg, hRlc, hR⟩ := pole_peel (wilsonQ t k n) hQdeg1 (-(k : ℝ))
  have hQk := wilsonQ_eval_k (t := t) (k := k) (n := n) (by omega)
  have hkpos : ∀ i ∈ Finset.range (m + 1), ((k : ℝ) - i) ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    have : (i : ℝ) < k := by exact_mod_cast (by omega : i < k)
    linarith
  have hterm : ∀ i ∈ Finset.range (m + 1), wilsonTerm t k n 0 i =
      (-1 : ℝ) ^ i * (m.choose i : ℝ) / (m.factorial : ℝ) *
        ((n.descFactorial t : ℝ) / ((k : ℝ) - i) - R.eval (i : ℝ)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [wilsonTerm_zero (by omega) hk hn, ← hm, ← wilsonQ_eval (t := t) (by omega : k ≤ n) i,
      hR (i : ℝ), neg_neg, hQk, Nat.cast_sub (by omega : i ≤ k)]
    have := hkpos i hi
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (m.factorial : ℝ) *
        ((n.descFactorial t : ℝ) / ((k : ℝ) - i) - R.eval (i : ℝ)) =
      ((n.descFactorial t : ℝ) * ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / ((k : ℝ) - i) -
        ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * R.eval (i : ℝ)) /
          (m.factorial : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hsplit]
  have hB : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * R.eval (i : ℝ) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
    rw [alt_binom_sum_poly R m (by rw [hRdeg, wilsonQ_natDegree]; omega), hRlc, wilsonQ_lc]
    ring
  have hProd : ∏ i ∈ Finset.range (m + 1), ((k : ℝ) - i) = (k.descFactorial t : ℝ) := by
    rw [← descPochhammer_eval_eq_descFactorial ℝ k t, descPochhammer_eval_eq_prod_range, htm]
  have hPi : (k.descFactorial t : ℝ) ≠ 0 := by
    have : 0 < k.descFactorial t := Nat.descFactorial_pos.mpr (by omega)
    positivity
  have hA : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / ((k : ℝ) - i) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) / (k.descFactorial t : ℝ) := by
    have h1 := alt_sum_inv m (-(k : ℝ)) (by
      intro i hi h
      have := hkpos i (Finset.mem_range.mpr (by omega))
      apply this; linarith)
    have h2 : ∏ i ∈ Finset.range (m + 1), (-(k : ℝ) + i) =
        (-1 : ℝ) ^ (m + 1) * ∏ i ∈ Finset.range (m + 1), ((k : ℝ) - i) := by
      rw [show (-1 : ℝ) ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), (-1 : ℝ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    have h3 : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / ((k : ℝ) - i) =
        -∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (-(k : ℝ) + i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hkpos i hi
      have h4 : (-(k : ℝ) + i) = -((k : ℝ) - i) := by ring
      rw [h4, div_neg]
      simp
    rw [h3, h1, h2, hProd, pow_succ]
    rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> field_simp
  rw [hA, hB]
  field_simp

lemma descFactorial_mul_choose {t k n : ℕ} (htk : t ≤ k) (hkn : k ≤ n) :
    n.descFactorial t * (n - t).choose (k - t) = k.descFactorial t * n.choose k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, ← Nat.choose_mul htk]
  ring

/-- **Theorem 9.5 (a)**: `λ_0 = C(n,k)/C(n-t,k-t)`. -/
theorem wilsonEigenvalue_zero_eq {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n) :
    wilsonEigenvalue t k n 0 = (n.choose k : ℝ) / ((n - t).choose (k - t) : ℝ) := by
  rw [wilsonEigenvalue_eq, wilson_sum_zero ht hk hn]
  have hsign : (-1 : ℝ) ^ (t + 1 + 0) * (-1 : ℝ) ^ (t - 1) = 1 := by
    rw [← pow_add, show t + 1 + 0 + (t - 1) = 2 * t by omega, pow_mul]; simp
  have hPi : (k.descFactorial t : ℝ) ≠ 0 := by
    have : 0 < k.descFactorial t := Nat.descFactorial_pos.mpr (by omega)
    positivity
  have hC : ((n - t).choose (k - t) : ℝ) ≠ 0 := by
    have : 0 < (n - t).choose (k - t) := Nat.choose_pos (by omega)
    positivity
  have hid := descFactorial_mul_choose (by omega : t ≤ k) (by omega : k ≤ n)
  have hid' : (n.descFactorial t : ℝ) * ((n - t).choose (k - t) : ℝ) =
      (k.descFactorial t : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hid
  calc 1 + (-1 : ℝ) ^ (t + 1 + 0) * ((-1 : ℝ) ^ (t - 1) *
        ((n.descFactorial t : ℝ) / (k.descFactorial t : ℝ) - 1))
      = 1 + ((-1 : ℝ) ^ (t + 1 + 0) * (-1 : ℝ) ^ (t - 1)) *
        ((n.descFactorial t : ℝ) / (k.descFactorial t : ℝ) - 1) := by ring
    _ = (n.descFactorial t : ℝ) / (k.descFactorial t : ℝ) := by rw [hsign]; ring
    _ = (n.choose k : ℝ) / ((n - t).choose (k - t) : ℝ) := by
        rw [div_eq_div_iff hPi hC]; linarith

/-! ### The eigenvalues `λ_e`, `e > t` -/

/-- Term formula for `t < e ≤ k`: a polynomial over a product of linear factors. -/
lemma wilsonTerm_eq_of_gt {t k n e i : ℕ} (hi : i < t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (het : t < e) (hek : e ≤ k) :
    wilsonTerm t k n e i =
      (-1 : ℝ) ^ i / ((i.factorial : ℝ) * ((t - 1 - i).factorial : ℝ)) *
        ((k - 1 - i).descFactorial (e - 1) : ℝ) /
          ((n - k - t + i).descFactorial (e - t) : ℝ) := by
  unfold wilsonTerm
  have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  have h6 : e - t ≤ n - k - t + i := by omega
  have e6 : n - k - t + i - (e - t) = n - k - e + i := by omega
  have hd2 : ((n - k - e + i).factorial : ℝ) * ((n - k - t + i).descFactorial (e - t) : ℝ) =
      ((n - k - t + i).factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial h6
    rw [e6] at this
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((n - k - t + i).descFactorial (e - t) : ℝ) := by
    have : 0 < (n - k - t + i).descFactorial (e - t) := Nat.descFactorial_pos.mpr h6
    positivity
  have hD2 : ((n - k - t + i).descFactorial (e - t) : ℝ) =
      ((n - k - t + i).factorial : ℝ) / ((n - k - e + i).factorial : ℝ) := by
    rw [eq_div_iff (hf _), mul_comm]; exact hd2
  by_cases hik : i + e ≤ k
  · have h1 : k - t ≤ k - 1 - i := by omega
    have h2 : i ≤ k - e := by omega
    have h3 : k - e ≤ n - k - e + i := by omega
    have h4 : k - t ≤ n - k - t + i := by omega
    have h5 : e - 1 ≤ k - 1 - i := by omega
    have e1 : k - 1 - i - (k - t) = t - 1 - i := by omega
    have e3 : n - k - e + i - (k - e) = n - 2 * k + i := by omega
    have e4 : n - k - t + i - (k - t) = n - 2 * k + i := by omega
    have e5 : k - 1 - i - (e - 1) = k - e - i := by omega
    have hd1 : ((k - e - i).factorial : ℝ) * ((k - 1 - i).descFactorial (e - 1) : ℝ) =
        ((k - 1 - i).factorial : ℝ) := by
      have := Nat.factorial_mul_descFactorial h5
      rw [e5] at this
      exact_mod_cast this
    have hD1 : ((k - 1 - i).descFactorial (e - 1) : ℝ) =
        ((k - 1 - i).factorial : ℝ) / ((k - e - i).factorial : ℝ) := by
      rw [eq_div_iff (hf _), mul_comm]; exact hd1
    rw [Nat.cast_choose ℝ h1, Nat.cast_choose ℝ h2, Nat.cast_choose ℝ h3, Nat.cast_choose ℝ h4,
      hD1, hD2, e1, e3, e4]
    field_simp
  · have h2 : k - e < i := by omega
    have h5 : k - 1 - i < e - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt h2, Nat.descFactorial_eq_zero_iff_lt.2 h5]
    simp

open Polynomial in
/-- The numerator polynomial `i ↦ (k-1-i)^{\underline{e-1}}`. -/
def wilsonP1 (k e : ℕ) : ℝ[X] :=
  (descPochhammer ℝ (e - 1)).comp (Polynomial.C ((k : ℝ) - 1) - Polynomial.X)

open Polynomial in
lemma wilsonP1_natDegree (k e : ℕ) : (wilsonP1 k e).natDegree = e - 1 := by
  unfold wilsonP1
  rw [natDegree_comp, descPochhammer_natDegree, wilson_lin_neg_natDegree, mul_one]

open Polynomial in
lemma wilsonP1_lc (k e : ℕ) : (wilsonP1 k e).leadingCoeff = (-1) ^ (e - 1) := by
  unfold wilsonP1
  exact wilsonPoly_lc1 k e

open Polynomial in
lemma wilsonP1_eval {k e i : ℕ} (hi : i + 1 ≤ k) :
    (wilsonP1 k e).eval (i : ℝ) = ((k - 1 - i).descFactorial (e - 1) : ℝ) := by
  unfold wilsonP1
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have : ((k - 1 - i : ℕ) : ℝ) = (k : ℝ) - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [← this, descPochhammer_eval_eq_descFactorial]

open Polynomial in
/-- Value of `wilsonP1` at `-a` with `a = c - k + 1`, i.e. at the point where `k - 1 - x = c`. -/
lemma wilsonP1_eval_neg {k e c : ℕ} (hc : k ≤ c + 1) :
    (wilsonP1 k e).eval (-((c : ℝ) - k + 1)) = (c.descFactorial (e - 1) : ℝ) := by
  unfold wilsonP1
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have : (k : ℝ) - 1 - -((c : ℝ) - k + 1) = (c : ℝ) := by ring
  rw [this, descPochhammer_eval_eq_descFactorial]

lemma wilson_sum_tp1 {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n) :
    ∑ i ∈ Finset.range t, wilsonTerm t k n (t + 1) i =
      ((n - t - 1).descFactorial t : ℝ) /
          (∏ i ∈ Finset.range t, (((n - k - t : ℕ) : ℝ) + i)) - 1 := by
  have hrange : Finset.range t = Finset.range ((t - 1) + 1) := by
    congr 1; omega
  obtain ⟨m, hm⟩ : ∃ m, m = t - 1 := ⟨_, rfl⟩
  have htm : t = m + 1 := by omega
  rw [hrange, ← hm]
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  set a : ℝ := ((n - k - t : ℕ) : ℝ) with ha
  have hapos : 0 < a := by
    have : 0 < n - k - t := by omega
    rw [ha]; exact_mod_cast this
  have hdeg1 : 1 ≤ (wilsonP1 k (t + 1)).natDegree := by
    rw [wilsonP1_natDegree]; simpa using ht
  obtain ⟨R, hRdeg, hRlc, hR⟩ := pole_peel (wilsonP1 k (t + 1)) hdeg1 a
  have e1 : ((n - t - 1 : ℕ) : ℝ) = (n : ℝ) - t - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have e2 : a = (n : ℝ) - k - t := by
    rw [ha, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hcc : ((n - t - 1 : ℕ) : ℝ) - k + 1 = a := by rw [e1, e2]; ring
  have hval := wilsonP1_eval_neg (k := k) (e := t + 1) (c := n - t - 1) (by omega)
  rw [hcc] at hval
  simp only [Nat.add_sub_cancel] at hval
  have hapos' : ∀ i : ℕ, a + (i : ℝ) ≠ 0 := fun i => by positivity
  have hterm : ∀ i ∈ Finset.range (m + 1), wilsonTerm t k n (t + 1) i =
      (-1 : ℝ) ^ i * (m.choose i : ℝ) / (m.factorial : ℝ) *
        ((((n - t - 1).descFactorial t : ℝ)) / (a + i) + R.eval (i : ℝ)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [wilsonTerm_eq_of_gt (by omega) hk hn (by omega) hk, show t + 1 - 1 = t by omega,
      show t + 1 - t = 1 by omega, Nat.descFactorial_one]
    have hP1e : (((k - 1 - i).descFactorial t : ℕ) : ℝ) = (wilsonP1 k (t + 1)).eval (i : ℝ) := by
      rw [wilsonP1_eval (e := t + 1) (by omega)]; simp
    rw [hP1e, hR (i : ℝ), hval, ← hm, Nat.cast_choose ℝ (by omega : i ≤ m)]
    have hcast : (((n - k - t + i : ℕ)) : ℝ) = a + i := by rw [ha]; push_cast; ring
    rw [hcast]
    have := hapos' i
    have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (m.factorial : ℝ) *
        (((n - t - 1).descFactorial t : ℝ) / (a + i) + R.eval (i : ℝ)) =
      (((n - t - 1).descFactorial t : ℝ) * ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * (m.choose i : ℝ) / (a + i) +
        ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * R.eval (i : ℝ)) /
          (m.factorial : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hsplit]
  have hB : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * R.eval (i : ℝ) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * (-1) ^ t := by
    rw [alt_binom_sum_poly R m (by rw [hRdeg, wilsonP1_natDegree]; omega), hRlc, wilsonP1_lc]
    simp
  have hA := alt_sum_inv m a (fun i _ => hapos' i)
  rw [hA, hB]
  have hsgn : (-1 : ℝ) ^ m * (-1) ^ t = -1 := by
    rw [← pow_add, show m + t = 2 * m + 1 by omega, pow_succ, pow_mul]; simp
  have hprod : ∏ i ∈ Finset.range (m + 1), (a + (i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hapos' i
  field_simp
  linear_combination (∏ i ∈ Finset.range (m + 1), (a + (i : ℝ))) * hsgn

/-- **`λ_{t+1}`** in closed form. -/
theorem wilsonEigenvalue_tp1 {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n) :
    wilsonEigenvalue t k n (t + 1) = ((n - t - 1).descFactorial t : ℝ) /
      (∏ i ∈ Finset.range t, (((n - k - t : ℕ) : ℝ) + i)) := by
  rw [wilsonEigenvalue_eq, wilson_sum_tp1 ht hk hn]
  have : (-1 : ℝ) ^ (t + 1 + (t + 1)) = 1 := by
    rw [← two_mul, pow_mul]; simp
  rw [this]; ring

lemma wilson_sum_tp2 {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 2 ≤ k) (hn : 2 * k ≤ n) :
    ∑ i ∈ Finset.range t, wilsonTerm t k n (t + 2) i =
      1 + ((n - t - 2).descFactorial (t + 1) : ℝ) /
            (∏ i ∈ Finset.range t, (((n - k - t : ℕ) : ℝ) - 1 + i)) -
        ((n - t - 1).descFactorial (t + 1) : ℝ) /
            (∏ i ∈ Finset.range t, (((n - k - t : ℕ) : ℝ) + i)) := by
  have hrange : Finset.range t = Finset.range ((t - 1) + 1) := by
    congr 1; omega
  obtain ⟨m, hm⟩ : ∃ m, m = t - 1 := ⟨_, rfl⟩
  have htm : t = m + 1 := by omega
  rw [hrange, ← hm]
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  set A : ℝ := ((n - k - t : ℕ) : ℝ) with hA
  have hA2 : 2 ≤ A := by
    have : 2 ≤ n - k - t := by omega
    rw [hA]; exact_mod_cast this
  have hdeg : 1 ≤ (wilsonP1 k (t + 2)).natDegree := by
    rw [wilsonP1_natDegree]; omega
  have e1 : ((n - t - 1 : ℕ) : ℝ) = (n : ℝ) - t - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have e1' : ((n - t - 2 : ℕ) : ℝ) = (n : ℝ) - t - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have e2 : A = (n : ℝ) - k - t := by
    rw [hA, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hvA := wilsonP1_eval_neg (k := k) (e := t + 2) (c := n - t - 1) (by omega)
  have hvb := wilsonP1_eval_neg (k := k) (e := t + 2) (c := n - t - 2) (by omega)
  have hcA : ((n - t - 1 : ℕ) : ℝ) - k + 1 = A := by rw [e1, e2]; ring
  have hcb : ((n - t - 2 : ℕ) : ℝ) - k + 1 = A - 1 := by rw [e1', e2]; ring
  rw [hcA] at hvA
  rw [hcb] at hvb
  simp only [show t + 2 - 1 = t + 1 by omega] at hvA hvb
  -- two pole peelings
  obtain ⟨P1, hP1deg, hP1lc, hP1⟩ := pole_peel (wilsonP1 k (t + 2)) hdeg A
  have hdeg1 : 1 ≤ P1.natDegree := by rw [hP1deg, wilsonP1_natDegree]; omega
  obtain ⟨R, hRdeg, hRlc, hR⟩ := pole_peel P1 hdeg1 (A - 1)
  have hP1b : P1.eval (-(A - 1)) = ((n - t - 2).descFactorial (t + 1) : ℝ) -
      ((n - t - 1).descFactorial (t + 1) : ℝ) := by
    have := hP1 (-(A - 1))
    rw [hvA, hvb] at this
    linarith
  have hpos1 : ∀ i : ℕ, A + (i : ℝ) ≠ 0 := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    intro h; linarith
  have hpos2 : ∀ i : ℕ, A - 1 + (i : ℝ) ≠ 0 := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    intro h; linarith
  have hterm : ∀ i ∈ Finset.range (m + 1), wilsonTerm t k n (t + 2) i =
      (-1 : ℝ) ^ i * (m.choose i : ℝ) / (m.factorial : ℝ) *
        (((n - t - 2).descFactorial (t + 1) : ℝ) / (A - 1 + i) -
          ((n - t - 1).descFactorial (t + 1) : ℝ) / (A + i) + R.eval (i : ℝ)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [wilsonTerm_eq_of_gt (by omega) (by omega : t + 1 ≤ k) hn (by omega) hk,
      show t + 2 - 1 = t + 1 by omega,
      show t + 2 - t = 2 by omega]
    have hP1e : (((k - 1 - i).descFactorial (t + 1) : ℕ) : ℝ) =
        (wilsonP1 k (t + 2)).eval (i : ℝ) := by
      rw [wilsonP1_eval (e := t + 2) (by omega)]; simp
    have hcast : (((n - k - t + i : ℕ)) : ℝ) = A + i := by rw [hA]; push_cast; ring
    rw [hP1e, hP1 (i : ℝ), hvA, hR (i : ℝ), hP1b, ← hm, Nat.cast_choose ℝ (by omega : i ≤ m),
      Nat.cast_descFactorial_two, hcast]
    have h1 := hpos1 i
    have h2 := hpos2 i
    have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
    have h3 : A + (i : ℝ) - 1 ≠ 0 := by intro h; apply h2; linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) / (m.factorial : ℝ) *
        (((n - t - 2).descFactorial (t + 1) : ℝ) / (A - 1 + i) -
          ((n - t - 1).descFactorial (t + 1) : ℝ) / (A + i) + R.eval (i : ℝ)) =
      (((n - t - 2).descFactorial (t + 1) : ℝ) * ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * (m.choose i : ℝ) / (A - 1 + i) -
        ((n - t - 1).descFactorial (t + 1) : ℝ) * ∑ i ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ i * (m.choose i : ℝ) / (A + i) +
        ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * R.eval (i : ℝ)) /
          (m.factorial : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hsplit]
  have hB : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (m.choose i : ℝ) * R.eval (i : ℝ) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * (-1) ^ (t + 1) := by
    rw [alt_binom_sum_poly R m (by rw [hRdeg, hP1deg, wilsonP1_natDegree]; omega), hRlc, hP1lc,
      wilsonP1_lc]
    simp
  have hA' := alt_sum_inv m A (fun i _ => hpos1 i)
  have hb' := alt_sum_inv m (A - 1) (fun i _ => hpos2 i)
  have hsgn : (-1 : ℝ) ^ m * (-1) ^ (t + 1) = 1 := by
    rw [← pow_add, show m + (t + 1) = 2 * (m + 1) by omega, pow_mul]; simp
  have hsgn' : (-1 : ℝ) ^ m * (m.factorial : ℝ) * (-1) ^ (t + 1) = (m.factorial : ℝ) := by
    calc (-1 : ℝ) ^ m * (m.factorial : ℝ) * (-1) ^ (t + 1)
        = ((-1 : ℝ) ^ m * (-1) ^ (t + 1)) * (m.factorial : ℝ) := by ring
      _ = (m.factorial : ℝ) := by rw [hsgn, one_mul]
  rw [hA', hb', hB, hsgn']
  have hprod1 : ∏ i ∈ Finset.range (m + 1), (A + (i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hpos1 i
  have hprod2 : ∏ i ∈ Finset.range (m + 1), (A - 1 + (i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hpos2 i
  field_simp
  ring

/-- **`λ_{t+2}`**, two-term closed form. -/
theorem wilsonEigenvalue_tp2_two_term {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 2 ≤ k) (hn : 2 * k ≤ n) :
    wilsonEigenvalue t k n (t + 2) =
      ((n - t - 1).descFactorial (t + 1) : ℝ) /
          (∏ i ∈ Finset.range t, (((n - k - t : ℕ) : ℝ) + i)) -
        ((n - t - 2).descFactorial (t + 1) : ℝ) /
          (∏ i ∈ Finset.range t, (((n - k - t : ℕ) : ℝ) - 1 + i)) := by
  rw [wilsonEigenvalue_eq, wilson_sum_tp2 ht hk hn]
  have : (-1 : ℝ) ^ (t + 1 + (t + 2)) = -1 := by
    rw [show t + 1 + (t + 2) = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]; simp
  rw [this]; ring

/-- **`λ_{t+2}`**: `λ_{t+2} = r (n-t-2)^{\underline t} / ∏_{i ≤ t} (n-k-t-1+i)`, with
`r = n - (t+1)(k-t+1)`. -/
theorem wilsonEigenvalue_tp2 {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 2 ≤ k) (hn : 2 * k ≤ n) :
    wilsonEigenvalue t k n (t + 2) =
      ((n : ℝ) - (t + 1) * ((k : ℝ) - t + 1)) * ((n - t - 2).descFactorial t : ℝ) /
        (∏ i ∈ Finset.range (t + 1), (((n - k - t : ℕ) : ℝ) - 1 + i)) := by
  rw [wilsonEigenvalue_tp2_two_term ht hk hn]
  set A : ℝ := ((n - k - t : ℕ) : ℝ) with hA
  have hA2 : 2 ≤ A := by
    have : 2 ≤ n - k - t := by omega
    rw [hA]; exact_mod_cast this
  have e2 : A = (n : ℝ) - k - t := by
    rw [hA, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  -- the descending factorials
  have hvb : ((n - t - 2).descFactorial (t + 1) : ℝ) =
      ((n : ℝ) - 2 * t - 2) * ((n - t - 2).descFactorial t : ℝ) := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  have hvA : ((n - t - 1).descFactorial (t + 1) : ℝ) =
      ((n : ℝ) - t - 1) * ((n - t - 2).descFactorial t : ℝ) := by
    have : n - t - 1 = (n - t - 2) + 1 := by omega
    rw [this, Nat.succ_descFactorial_succ, Nat.cast_mul]
    push_cast
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hp1 : ∏ i ∈ Finset.range (t + 1), (A - 1 + (i : ℝ)) =
      (∏ i ∈ Finset.range t, (A + (i : ℝ))) * (A - 1) := by
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    · simp
  have hp0 : ∏ i ∈ Finset.range (t + 1), (A - 1 + (i : ℝ)) =
      (∏ i ∈ Finset.range t, (A - 1 + (i : ℝ))) * (A - 1 + t) := by
    rw [Finset.prod_range_succ]
  have hpos1 : ∏ i ∈ Finset.range t, (A + (i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      intro h; linarith
  have hpos0 : ∏ i ∈ Finset.range t, (A - 1 + (i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      intro h; linarith
  have hAm : A - 1 ≠ 0 := by intro h; linarith
  have hAt : A - 1 + t ≠ 0 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    intro h; linarith
  rw [hvb, hvA]
  have hP : ∏ i ∈ Finset.range (t + 1), (A - 1 + (i : ℝ)) ≠ 0 := by
    rw [hp1]; exact mul_ne_zero hpos1 hAm
  set Pi' : ℝ := ∏ i ∈ Finset.range (t + 1), (A - 1 + (i : ℝ)) with hPi'
  have hq1 : ∏ i ∈ Finset.range t, (A + (i : ℝ)) = Pi' / (A - 1) := by
    rw [eq_div_iff hAm]; exact hp1.symm
  have hq0 : ∏ i ∈ Finset.range t, (A - 1 + (i : ℝ)) = Pi' / (A - 1 + t) := by
    rw [eq_div_iff hAt]; exact hp0.symm
  rw [hq1, hq0]
  have hPne : Pi' ≠ 0 := hP
  field_simp
  rw [e2]
  ring

/-! ### Comparison of rising and falling products -/

lemma prod_rise_le_fall (x y : ℝ) (t : ℕ) (hx : 0 ≤ x) (h : x + t - 1 ≤ y) :
    ∏ i ∈ Finset.range t, (x + (i : ℝ)) ≤ ∏ j ∈ Finset.range t, (y - (j : ℝ)) := by
  rw [← Finset.prod_range_reflect (fun i : ℕ => x + (i : ℝ)) t]
  refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
  · positivity
  · have hj' := Finset.mem_range.mp hj
    have : ((t - 1 - j : ℕ) : ℝ) = (t : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    simp only [this]
    linarith

lemma descFactorial_cast_eq_prod (c t : ℕ) :
    (c.descFactorial t : ℝ) = ∏ j ∈ Finset.range t, ((c : ℝ) - (j : ℝ)) := by
  rw [← descPochhammer_eval_eq_descFactorial ℝ c t, descPochhammer_eval_eq_prod_range]

/-- `λ_{t+1} ≥ 1`. -/
theorem wilsonEigenvalue_tp1_ge_one {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n) :
    1 ≤ wilsonEigenvalue t k n (t + 1) := by
  rw [wilsonEigenvalue_tp1 ht hk hn, descFactorial_cast_eq_prod]
  have hA : (0 : ℝ) ≤ ((n - k - t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpos : 0 < ∏ i ∈ Finset.range t, (((n - k - t : ℕ) : ℝ) + i) := by
    refine Finset.prod_pos fun i _ => ?_
    have : (0 : ℝ) < ((n - k - t : ℕ) : ℝ) := by
      have : 0 < n - k - t := by omega
      exact_mod_cast this
    positivity
  rw [le_div_iff₀ hpos, one_mul]
  apply prod_rise_le_fall _ _ _ hA
  have e1 : ((n - t - 1 : ℕ) : ℝ) = (n : ℝ) - t - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have e2 : ((n - k - t : ℕ) : ℝ) = (n : ℝ) - k - t := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [e1, e2]
  have : (t : ℝ) ≤ k := by exact_mod_cast (by omega : t ≤ k)
  linarith

lemma two_mul_le_of_boundary {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) : 2 * k ≤ n := by
  obtain ⟨b, rfl⟩ : ∃ b, k = t + 1 + b := ⟨k - (t + 1), by omega⟩
  rw [show t + 1 + b - t + 1 = b + 2 by omega] at hn
  have h3 : 2 * b ≤ (t + 1) * b := Nat.mul_le_mul_right b (by omega)
  have h4 : (t + 1) * (b + 2) = (t + 1) * b + 2 * t + 2 := by ring
  omega

/-- `λ_{t+2} ≥ r/(n-k-1)`. -/
theorem wilsonEigenvalue_tp2_ge {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 2 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) :
    ((n : ℝ) - (t + 1) * ((k : ℝ) - t + 1)) / ((n : ℝ) - k - 1) ≤
      wilsonEigenvalue t k n (t + 2) := by
  have hn2 : 2 * k ≤ n := two_mul_le_of_boundary ht (by omega) hn
  rw [wilsonEigenvalue_tp2 ht hk hn2]
  set A : ℝ := ((n - k - t : ℕ) : ℝ) with hA
  have e2 : A = (n : ℝ) - k - t := by
    rw [hA, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hA2 : 2 ≤ A := by
    have : 2 ≤ n - k - t := by omega
    rw [hA]; exact_mod_cast this
  have hr : 0 ≤ (n : ℝ) - (t + 1) * ((k : ℝ) - t + 1) := by
    have : (((t + 1) * (k - t + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have e : (((t + 1) * (k - t + 1) : ℕ) : ℝ) = ((t : ℝ) + 1) * ((k : ℝ) - t + 1) := by
      push_cast [Nat.cast_sub (by omega : t ≤ k)]; ring
    linarith
  have hp0 : ∏ i ∈ Finset.range (t + 1), (A - 1 + (i : ℝ)) =
      (∏ i ∈ Finset.range t, (A - 1 + (i : ℝ))) * (A - 1 + t) := by
    rw [Finset.prod_range_succ]
  have hpos0 : 0 < ∏ i ∈ Finset.range t, (A - 1 + (i : ℝ)) :=
    Finset.prod_pos fun i _ => by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
  have hU : ∏ i ∈ Finset.range t, (A - 1 + (i : ℝ)) ≤ ((n - t - 2).descFactorial t : ℝ) := by
    rw [descFactorial_cast_eq_prod]
    apply prod_rise_le_fall _ _ _ (by linarith)
    have e1 : ((n - t - 2 : ℕ) : ℝ) = (n : ℝ) - t - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [e1, e2]
    have : (t : ℝ) ≤ k := by exact_mod_cast (by omega : t ≤ k)
    linarith
  have hnk : 0 < (n : ℝ) - k - 1 := by linarith
  have hAt : A - 1 + (t : ℝ) = (n : ℝ) - k - 1 := by rw [e2]; ring
  rw [hp0, hAt]
  rw [div_le_div_iff₀ hnk (mul_pos hpos0 hnk)]
  have : (∏ i ∈ Finset.range t, (A - 1 + (i : ℝ))) *
      ((n : ℝ) - (t + 1) * ((k : ℝ) - t + 1)) ≤
      ((n : ℝ) - (t + 1) * ((k : ℝ) - t + 1)) * ((n - t - 2).descFactorial t : ℝ) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hU hr
  nlinarith [this]

lemma ev_ratio_lower (t m r : ℝ) (ht : 0 ≤ t) (hm : 0 < m) (hr : 0 < r) :
    (1 / (t + 1)) * min (r / m) 1 ≤ r / (t * m + r) := by
  have hd : 0 < t * m + r := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hd]
  rcases le_total r m with h | h
  · rw [min_eq_left ((div_le_one hm).mpr h), div_mul_eq_mul_div, div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  · rw [min_eq_right ((one_le_div hm).mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left h ht]

/-- **Lemma 9.6** (for `k ≥ t + 2`, where `λ_{t+2}` is an eigenvalue):
`λ_{t+2} = Ω_t(min(ρ, 1))`, `ρ = r/(k-t+1)`. -/
theorem wilson_ev_lower' (t : ℕ) (ht : 2 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n r : ℕ}, t + 2 ≤ k → 0 < r → n = (t + 1) * (k - t + 1) + r →
      c * min ((r : ℝ) / (k - t + 1)) 1 ≤ wilsonEigenvalue t k n (t + 2) := by
  refine ⟨1 / ((t : ℝ) + 1), by positivity, ?_⟩
  intro k n r hk hr hn
  have hbd : (t + 1) * (k - t + 1) ≤ n := by omega
  have h := wilsonEigenvalue_tp2_ge (by omega : 1 ≤ t) hk hbd
  refine le_trans ?_ h
  have hkt : (t : ℝ) ≤ k := by exact_mod_cast (by omega : t ≤ k)
  have hnR : (n : ℝ) = ((t : ℝ) + 1) * ((k : ℝ) - t + 1) + r := by
    rw [hn]; push_cast [Nat.cast_sub (by omega : t ≤ k)]; ring
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hm : (0 : ℝ) < (k : ℝ) - t + 1 := by linarith
  have hnum : (n : ℝ) - ((t : ℝ) + 1) * ((k : ℝ) - t + 1) = r := by rw [hnR]; ring
  rw [hnum]
  have hden : (n : ℝ) - k - 1 ≤ (t : ℝ) * ((k : ℝ) - t + 1) + r := by
    rw [hnR]; nlinarith
  have hden0 : 0 < (n : ℝ) - k - 1 := by
    rw [hnR]
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    nlinarith
  calc 1 / ((t : ℝ) + 1) * min ((r : ℝ) / ((k : ℝ) - t + 1)) 1
      ≤ r / ((t : ℝ) * ((k : ℝ) - t + 1) + r) :=
        ev_ratio_lower (t : ℝ) _ _ (by positivity) hm hr'
    _ ≤ r / ((n : ℝ) - k - 1) :=
        div_le_div_of_nonneg_left hr'.le hden0 hden

lemma D_pos (t k n : ℝ) (ht : 2 ≤ t) (hk : t + 2 ≤ k) (hn : (t + 1) * (k - t + 1) ≤ n) :
    0 < (n - t - 1) * (n - k - t - 1) - (n - (t + 1) * (k - t + 1)) * (n - 2 * t - 1) := by
  have key : (n - t - 1) * (n - k - t - 1) - (n - (t + 1) * (k - t + 1)) * (n - 2 * t - 1) =
      t * (k - t) * (n - 2 * t - 2) := by ring
  rw [key]
  have hb : 0 < k - t := by linarith
  have hn2 : 0 < n - 2 * t - 2 := by nlinarith
  positivity

/-- Non-negativity and vanishing of `λ_{t+2}` (Theorem 9.5 (c)), for `k ≥ t + 2`. -/
theorem wilsonEigenvalue_tp2_nonneg {t k n : ℕ} (ht : 1 ≤ t) (hk : t + 2 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) :
    0 ≤ wilsonEigenvalue t k n (t + 2) ∧
      (wilsonEigenvalue t k n (t + 2) = 0 ↔ n = (t + 1) * (k - t + 1)) := by
  have hn2 : 2 * k ≤ n := two_mul_le_of_boundary ht (by omega) hn
  rw [wilsonEigenvalue_tp2 ht hk hn2]
  have hA2 : (2 : ℝ) ≤ ((n - k - t : ℕ) : ℝ) := by
    have : 2 ≤ n - k - t := by omega
    exact_mod_cast this
  have hr : 0 ≤ (n : ℝ) - (t + 1) * ((k : ℝ) - t + 1) := by
    have : (((t + 1) * (k - t + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have e : (((t + 1) * (k - t + 1) : ℕ) : ℝ) = ((t : ℝ) + 1) * ((k : ℝ) - t + 1) := by
      push_cast [Nat.cast_sub (by omega : t ≤ k)]; ring
    linarith
  have hU : (0 : ℝ) < ((n - t - 2).descFactorial t : ℝ) := by
    have : 0 < (n - t - 2).descFactorial t := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this
  have hP : 0 < ∏ i ∈ Finset.range (t + 1), (((n - k - t : ℕ) : ℝ) - 1 + (i : ℝ)) :=
    Finset.prod_pos fun i _ => by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
  refine ⟨div_nonneg (mul_nonneg hr hU.le) hP.le, ?_⟩
  rw [div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · have e : (((t + 1) * (k - t + 1) : ℕ) : ℝ) = ((t : ℝ) + 1) * ((k : ℝ) - t + 1) := by
        push_cast [Nat.cast_sub (by omega : t ≤ k)]; ring
      have : (n : ℝ) = (((t + 1) * (k - t + 1) : ℕ) : ℝ) := by rw [e]; linarith
      exact_mod_cast this
    · exact absurd h hU.ne'
    · exact absurd h hP.ne'
  · intro h
    left; left
    have e : (((t + 1) * (k - t + 1) : ℕ) : ℝ) = ((t : ℝ) + 1) * ((k : ℝ) - t + 1) := by
      push_cast [Nat.cast_sub (by omega : t ≤ k)]; ring
    have : (n : ℝ) = (((t + 1) * (k - t + 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [e] at this; linarith

/-- `λ_{t+2} < λ_{t+1}` (Theorem 9.5 (d), first part), for `k ≥ t + 2`. -/
theorem wilsonEigenvalue_tp2_lt_tp1 {t k n : ℕ} (ht : 2 ≤ t) (hk : t + 2 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) :
    wilsonEigenvalue t k n (t + 2) < wilsonEigenvalue t k n (t + 1) := by
  have hn2 : 2 * k ≤ n := two_mul_le_of_boundary (by omega) (by omega) hn
  rw [wilsonEigenvalue_tp1 (by omega) (by omega) hn2, wilsonEigenvalue_tp2 (by omega) hk hn2]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  set A : ℝ := ((n - k - (s + 1) : ℕ) : ℝ) with hA
  have e2 : A = (n : ℝ) - k - (s + 1) := by
    rw [hA, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hA2 : 2 ≤ A := by
    have : 2 ≤ n - k - (s + 1) := by omega
    rw [hA]; exact_mod_cast this
  set W : ℝ := ((n - (s + 1) - 2).descFactorial s : ℝ) with hW
  have hWpos : 0 < W := by
    have : 0 < (n - (s + 1) - 2).descFactorial s := Nat.descFactorial_pos.mpr (by omega)
    rw [hW]; exact_mod_cast this
  have hU : ((n - (s + 1) - 2).descFactorial (s + 1) : ℝ) = ((n : ℝ) - 2 * (s + 1) - 1) * W := by
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast; ring
  have hV : ((n - (s + 1) - 1).descFactorial (s + 1) : ℝ) = ((n : ℝ) - (s + 1) - 1) * W := by
    have : n - (s + 1) - 1 = (n - (s + 1) - 2) + 1 := by omega
    rw [this, Nat.succ_descFactorial_succ, Nat.cast_mul]
    push_cast
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hp1 : ∏ i ∈ Finset.range (s + 1 + 1), (A - 1 + (i : ℝ)) =
      (∏ i ∈ Finset.range (s + 1), (A + (i : ℝ))) * (A - 1) := by
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    · simp
  have hpos1 : 0 < ∏ i ∈ Finset.range (s + 1), (A + (i : ℝ)) :=
    Finset.prod_pos fun i _ => by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
  have hAm : 0 < A - 1 := by linarith
  have hP : 0 < ∏ i ∈ Finset.range (s + 1 + 1), (A - 1 + (i : ℝ)) := by
    rw [hp1]; exact mul_pos hpos1 hAm
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hks : (s : ℝ) + 3 ≤ k := by exact_mod_cast (by omega : s + 3 ≤ k)
  have hnR : (((s + 1 + 1) * (k - (s + 1) + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR' : ((s : ℝ) + 2) * ((k : ℝ) - s) ≤ n := by
    have e : (((s + 1 + 1) * (k - (s + 1) + 1) : ℕ) : ℝ) = ((s : ℝ) + 2) * ((k : ℝ) - s) := by
      push_cast [Nat.cast_sub (by omega : s + 1 ≤ k)]; ring
    linarith
  have hDpos := D_pos ((s : ℝ) + 1) (k : ℝ) (n : ℝ) (by linarith) (by linarith)
    (by nlinarith [hnR'])
  rw [hV, hU, hp1]
  set P1 : ℝ := ∏ i ∈ Finset.range (s + 1), (A + (i : ℝ)) with hP1
  have key : ((n : ℝ) - (s + 1) - 1) * W / P1 -
      ((n : ℝ) - ((s : ℝ) + 1 + 1) * ((k : ℝ) - (s + 1) + 1)) *
        (((n : ℝ) - 2 * (s + 1) - 1) * W) / (P1 * (A - 1)) =
      W / (P1 * (A - 1)) * (((n : ℝ) - (s + 1) - 1) * (A - 1) -
        ((n : ℝ) - ((s : ℝ) + 1 + 1) * ((k : ℝ) - (s + 1) + 1)) * ((n : ℝ) - 2 * (s + 1) - 1)) := by
    have h1 := hpos1.ne'
    have h2 := hAm.ne'
    field_simp
  have hD' : 0 < ((n : ℝ) - (s + 1) - 1) * (A - 1) -
        ((n : ℝ) - ((s : ℝ) + 1 + 1) * ((k : ℝ) - (s + 1) + 1)) * ((n : ℝ) - 2 * (s + 1) - 1) := by
    have : (A - 1) = (n : ℝ) - k - ((s : ℝ) + 1) - 1 := by rw [e2]
    rw [this]
    convert hDpos using 2
  have hfin : 0 < ((n : ℝ) - (s + 1) - 1) * W / P1 -
      ((n : ℝ) - ((s : ℝ) + 1 + 1) * ((k : ℝ) - (s + 1) + 1)) *
        (((n : ℝ) - 2 * (s + 1) - 1) * W) / (P1 * (A - 1)) := by
    rw [key]
    exact mul_pos (div_pos hWpos (mul_pos hpos1 hAm)) hD'
  push_cast at hfin ⊢
  linarith

/-! ### A positive-term representation of `λ_e - 1`, `e > t`

`∑_{i<t} wilsonTerm t k n e i = ∑_{l<t} wilsonPosTerm t k n e l`, a sum of non-negative terms.
Proof: write `1/(n-k-t+i)^{\underline{e-t}}` as a Beta integral, swap sum and integral, and
re-expand the integrand by the binomial identity `choose_sum_shift`. -/

section WilsonPos

open _root_.Finset
open Polynomial

/-- `∑_i C(m,i)(-x)^i C(A-i,p) = ∑_l C(m,l)(1-x)^{m-l} C(A-m,p-l)`: compare the coefficients of
`Z^p` in `(1+Z)^{A-m}((1-x)+Z)^m = (1+Z)^{A-m}(-x+(1+Z))^m`. -/
lemma choose_sum_shift (m p A : ℕ) (x : ℝ) (hmA : m ≤ A) :
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) * (-x) ^ i * ((A - i).choose p : ℝ) =
      ∑ l ∈ range (m + 1), (m.choose l : ℝ) * (1 - x) ^ (m - l) *
        (if l ≤ p then ((A - m).choose (p - l) : ℝ) else 0) := by
  have key : ((1 + X : ℝ[X]) ^ (A - m) * (X + Polynomial.C (1 - x)) ^ m) =
      ((1 + X : ℝ[X]) ^ (A - m) * (Polynomial.C (-x) + (1 + X)) ^ m) := by
    congr 2; simp only [map_sub, map_one, map_neg]; ring
  have h1 := congrArg (fun P : ℝ[X] => P.coeff p) key
  simp only [add_pow X (Polynomial.C (1 - x)) m, add_pow (Polynomial.C (-x)) (1 + X) m,
    mul_sum, finsetSum_coeff] at h1
  convert h1.symm using 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show (1 + X : ℝ[X]) ^ (A - m) *
          (Polynomial.C (-x) ^ i * (1 + X) ^ (m - i) * (m.choose i : ℝ[X])) =
        Polynomial.C ((-x) ^ i * (m.choose i : ℝ)) * (1 + X) ^ (A - i) by
      rw [show A - i = (A - m) + (m - i) by omega, pow_add]
      simp only [map_mul, map_pow, map_natCast]; ring]
    rw [coeff_C_mul, coeff_one_add_X_pow]; ring
  · refine sum_congr rfl fun l hl => ?_
    rw [show (1 + X : ℝ[X]) ^ (A - m) *
          (X ^ l * Polynomial.C (1 - x) ^ (m - l) * (m.choose l : ℝ[X])) =
        Polynomial.C ((1 - x) ^ (m - l) * (m.choose l : ℝ)) * (X ^ l * (1 + X) ^ (A - m)) by
      simp only [map_mul, map_pow, map_natCast]; ring]
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h <;> simp only [coeff_one_add_X_pow, mul_zero]; ring

lemma prod_shift_factorial (a b : ℕ) :
    (a.factorial : ℝ) * ∏ r ∈ Finset.range (b + 1), ((a : ℝ) + 1 + r) = (a + b + 1).factorial := by
  induction b with
  | zero => simp [Nat.factorial_succ]; ring
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
      Nat.factorial_succ (a + b + 1), Nat.cast_mul]
    push_cast; ring

/-- The Beta integral at natural exponents: `∫₀¹ x^a (1-x)^b = a! b! / (a+b+1)!`. -/
lemma beta_integral_nat (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  have h1 : ∀ x : ℝ, x ^ a * (1 - x) ^ b =
      ∑ r ∈ range (b + 1), ((-1 : ℝ) ^ r * (b.choose r : ℝ)) * x ^ (a + r) := by
    intro x
    rw [sub_eq_neg_add, add_pow, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [neg_pow, pow_add]; simp; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum (fun r _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  have h2 : ∀ r ∈ range (b + 1), ∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ r * (b.choose r : ℝ) * x ^ (a + r) =
      (-1 : ℝ) ^ r * (b.choose r : ℝ) / (((a : ℝ) + 1) + r) := by
    intro r _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp only [one_pow, ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    ring
  rw [sum_congr rfl h2, alt_sum_inv b ((a : ℝ) + 1) (fun i _ => by positivity)]
  have h3 := prod_shift_factorial a b
  have hP : ∏ r ∈ range (b + 1), ((a : ℝ) + 1 + r) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ => by positivity
  have hf : (a.factorial : ℝ) ≠ 0 := by positivity
  rw [← h3]
  field_simp

/-- The non-negative terms of the representation `wilson_sum_eq_pos`. -/
def wilsonPosTerm (t k n e l : ℕ) : ℝ :=
  ((t - 1).choose l : ℝ) * ((k - t).choose (e - 1 - l) : ℝ) * ((e - 1).factorial : ℝ) *
    ((n - k - e).factorial : ℝ) * ((e - 2 - l).factorial : ℝ) /
    (((t - 1).factorial : ℝ) * ((e - t - 1).factorial : ℝ) * ((n - k - 1 - l).factorial : ℝ))

lemma wilsonPosTerm_nonneg (t k n e l : ℕ) : 0 ≤ wilsonPosTerm t k n e l := by
  unfold wilsonPosTerm; positivity

/-- Each `wilsonTerm` as a Beta integral. -/
lemma wilsonTerm_eq_integral {t k n e i : ℕ} (hi : i < t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (het : t < e) (hek : e ≤ k) :
    wilsonTerm t k n e i =
      ((e - 1).factorial : ℝ) / (((t - 1).factorial : ℝ) * ((e - t - 1).factorial : ℝ)) *
        ∫ x in (0 : ℝ)..1, (((t - 1).choose i : ℝ) * (-x) ^ i * ((k - 1 - i).choose (e - 1) : ℝ)) *
          (x ^ (n - k - e) * (1 - x) ^ (e - t - 1)) := by
  have hint : ∀ x : ℝ, (((t - 1).choose i : ℝ) * (-x) ^ i * ((k - 1 - i).choose (e - 1) : ℝ)) *
      (x ^ (n - k - e) * (1 - x) ^ (e - t - 1)) =
      (((t - 1).choose i : ℝ) * (-1) ^ i * ((k - 1 - i).choose (e - 1) : ℝ)) *
        (x ^ (n - k - e + i) * (1 - x) ^ (e - t - 1)) := by
    intro x; rw [neg_pow, pow_add]; ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul, beta_integral_nat, wilsonTerm_eq_of_gt hi hk hn het hek,
    Nat.descFactorial_eq_factorial_mul_choose]
  have e1 : n - k - e + i + (e - t - 1) + 1 = n - k - t + i := by omega
  rw [e1]
  have hd := Nat.factorial_mul_descFactorial (show e - t ≤ n - k - t + i by omega)
  rw [show n - k - t + i - (e - t) = n - k - e + i by omega] at hd
  have hd' : ((n - k - e + i).factorial : ℝ) * ((n - k - t + i).descFactorial (e - t) : ℝ) =
      ((n - k - t + i).factorial : ℝ) := by exact_mod_cast hd
  have hc := Nat.choose_mul_factorial_mul_factorial (show i ≤ t - 1 by omega)
  have hc' : ((t - 1).choose i : ℝ) * (i.factorial : ℝ) * ((t - 1 - i).factorial : ℝ) =
      ((t - 1).factorial : ℝ) := by exact_mod_cast hc
  have hC : ((t - 1).choose i : ℝ) ≠ 0 := by
    have : 0 < (t - 1).choose i := Nat.choose_pos (by omega)
    positivity
  have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  have hD : ((n - k - t + i).descFactorial (e - t) : ℝ) ≠ 0 := by
    have : 0 < (n - k - t + i).descFactorial (e - t) := Nat.descFactorial_pos.mpr (by omega)
    positivity
  rw [← hd', ← hc']
  field_simp
  push_cast
  ring

/-- **Positive-term representation** of Wilson's eigenvalue sum for `t < e ≤ k`. -/
theorem wilson_sum_eq_pos {t k n e : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k) (hn : 2 * k ≤ n)
    (het : t < e) (hek : e ≤ k) :
    ∑ i ∈ range t, wilsonTerm t k n e i = ∑ l ∈ range t, wilsonPosTerm t k n e l := by
  have hrange : range t = range ((t - 1) + 1) := by congr 1; omega
  set c : ℝ := ((e - 1).factorial : ℝ) / (((t - 1).factorial : ℝ) * ((e - t - 1).factorial : ℝ))
    with hc
  rw [sum_congr rfl fun i hi => wilsonTerm_eq_integral (mem_range.mp hi) hk hn het hek,
    ← mul_sum, hrange,
    ← intervalIntegral.integral_finsetSum (fun i _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
  have hpt : ∀ x : ℝ, ∑ i ∈ range ((t - 1) + 1),
      (((t - 1).choose i : ℝ) * (-x) ^ i * ((k - 1 - i).choose (e - 1) : ℝ)) *
        (x ^ (n - k - e) * (1 - x) ^ (e - t - 1)) =
      ∑ l ∈ range ((t - 1) + 1), (((t - 1).choose l : ℝ) * ((k - t).choose (e - 1 - l) : ℝ)) *
        (x ^ (n - k - e) * (1 - x) ^ (e - 2 - l)) := by
    intro x
    rw [← sum_mul, choose_sum_shift (t - 1) (e - 1) (k - 1) x (by omega), sum_mul]
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    simp only [show l ≤ e - 1 by omega, ↓reduceIte]
    rw [show k - 1 - (t - 1) = k - t by omega,
      show e - 2 - l = (t - 1 - l) + (e - t - 1) by omega, pow_add]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
      apply Continuous.intervalIntegrable; fun_prop), mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  rw [intervalIntegral.integral_const_mul, beta_integral_nat,
    show n - k - e + (e - 2 - l) + 1 = n - k - 1 - l by omega]
  unfold wilsonPosTerm
  have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  field_simp


/-- One step of the term-wise decay: `T_l(e+1)·(e-t)(n-k-e) ≤ T_l(e)·e(k-e)`. -/
lemma wilsonPosTerm_succ_le {t k n e l : ℕ} (hl : l < t) (het : t < e) (hek : e + 1 ≤ k)
    (hn : 2 * k ≤ n) :
    wilsonPosTerm t k n (e + 1) l * (((e - t : ℕ) : ℝ) * ((n - k - e : ℕ) : ℝ)) ≤
      wilsonPosTerm t k n e l * ((e : ℝ) * ((k - e : ℕ) : ℝ)) := by
  set F : ℝ := ((t - 1).choose l : ℝ) * ((e - 1).factorial : ℝ) * ((n - k - e).factorial : ℝ) *
      ((e - 2 - l).factorial : ℝ) /
      (((t - 1).factorial : ℝ) * ((e - t - 1).factorial : ℝ) * ((n - k - 1 - l).factorial : ℝ))
    with hF
  have hF0 : 0 ≤ F := by positivity
  have T0 : wilsonPosTerm t k n e l = ((k - t).choose (e - 1 - l) : ℝ) * F := by
    unfold wilsonPosTerm; rw [hF]; ring
  have h1 : ((e + 1 - 1).factorial : ℝ) = (e : ℝ) * ((e - 1).factorial : ℝ) := by
    rw [show e + 1 - 1 = (e - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show e - 1 + 1 = e by omega]
  have h2 : ((n - k - e).factorial : ℝ) =
      ((n - k - e : ℕ) : ℝ) * ((n - k - (e + 1)).factorial : ℝ) := by
    rw [show n - k - e = (n - k - (e + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show n - k - (e + 1) + 1 = n - k - e by omega]
  have h3 : ((e + 1 - 2 - l).factorial : ℝ) =
      ((e - 1 - l : ℕ) : ℝ) * ((e - 2 - l).factorial : ℝ) := by
    rw [show e + 1 - 2 - l = (e - 2 - l) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show e - 2 - l + 1 = e - 1 - l by omega]
  have h4 : ((e + 1 - t - 1).factorial : ℝ) =
      ((e - t : ℕ) : ℝ) * ((e - t - 1).factorial : ℝ) := by
    rw [show e + 1 - t - 1 = (e - t - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show e - t - 1 + 1 = e - t by omega]
  have T1 : wilsonPosTerm t k n (e + 1) l * (((e - t : ℕ) : ℝ) * ((n - k - e : ℕ) : ℝ)) =
      ((k - t).choose (e - l) : ℝ) * ((e - 1 - l : ℕ) : ℝ) * (e : ℝ) * F := by
    unfold wilsonPosTerm
    rw [hF, h1, h2, h3, h4, show e + 1 - 1 - l = e - l by omega,
      show n - k - (e + 1) = n - k - e - 1 by omega]
    have hf : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
    have het' : ((e - t : ℕ) : ℝ) ≠ 0 := by
      have : 0 < e - t := by omega
      positivity
    have hne : ((n - k - e : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - k - e := by omega
      positivity
    field_simp
  have hch := Nat.choose_succ_right_eq (k - t) (e - 1 - l)
  rw [show e - 1 - l + 1 = e - l by omega] at hch
  have hch' : ((k - t).choose (e - l) : ℝ) * ((e - l : ℕ) : ℝ) =
      ((k - t).choose (e - 1 - l) : ℝ) * ((k - t - (e - 1 - l) : ℕ) : ℝ) := by
    exact_mod_cast hch
  have hle1 : ((e - 1 - l : ℕ) : ℝ) ≤ ((e - l : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hle2 : ((k - t - (e - 1 - l) : ℕ) : ℝ) ≤ ((k - e : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hC1 : (0 : ℝ) ≤ ((k - t).choose (e - l) : ℝ) := by positivity
  have hC0 : (0 : ℝ) ≤ ((k - t).choose (e - 1 - l) : ℝ) := by positivity
  have key : ((k - t).choose (e - l) : ℝ) * ((e - 1 - l : ℕ) : ℝ) ≤
      ((k - t).choose (e - 1 - l) : ℝ) * ((k - e : ℕ) : ℝ) :=
    calc ((k - t).choose (e - l) : ℝ) * ((e - 1 - l : ℕ) : ℝ)
        ≤ ((k - t).choose (e - l) : ℝ) * ((e - l : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle1 hC1
      _ = ((k - t).choose (e - 1 - l) : ℝ) * ((k - t - (e - 1 - l) : ℕ) : ℝ) := hch'
      _ ≤ ((k - t).choose (e - 1 - l) : ℝ) * ((k - e : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle2 hC0
  rw [T1, T0]
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  calc ((k - t).choose (e - l) : ℝ) * ((e - 1 - l : ℕ) : ℝ) * (e : ℝ) * F
      = (((k - t).choose (e - l) : ℝ) * ((e - 1 - l : ℕ) : ℝ)) * ((e : ℝ) * F) := by ring
    _ ≤ (((k - t).choose (e - 1 - l) : ℝ) * ((k - e : ℕ) : ℝ)) * ((e : ℝ) * F) :=
        mul_le_mul_of_nonneg_right key (mul_nonneg he0 hF0)
    _ = ((k - t).choose (e - 1 - l) : ℝ) * F * ((e : ℝ) * ((k - e : ℕ) : ℝ)) := by ring

/-- The decay rate is `< 1` above `t+2`: `e(k-e) < (e-t)(n-k-e)`. -/
lemma wilson_decay_rate_lt {t k n e : ℕ} (ht : 2 ≤ t) (hte : t + 2 ≤ e) (hek : e + 1 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) :
    (e : ℝ) * ((k - e : ℕ) : ℝ) < ((e - t : ℕ) : ℝ) * ((n - k - e : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = t + d := ⟨e - t, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = t + d + a := ⟨k - (t + d), by omega⟩
  have hn' : (((t + 1) * (d + a + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
    have : t + d + a - t + 1 = d + a + 1 := by omega
    rw [this] at hn; exact_mod_cast hn
  have hnk : t + d + a + (t + d) ≤ n := by
    have : t + d + a - t + 1 = d + a + 1 := by omega
    rw [this] at hn; nlinarith
  rw [show t + d + a - (t + d) = a by omega, show t + d - t = d by omega,
    show ((n - (t + d + a) - (t + d) : ℕ) : ℝ) = (n : ℝ) - (t + d + a) - (t + d) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
  push_cast at hn' ⊢
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  nlinarith [mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 hd'),
    mul_nonneg (mul_nonneg (sub_nonneg.2 ht') (sub_nonneg.2 hd')) (sub_nonneg.2 ha'),
    mul_le_mul_of_nonneg_left hn' (show (0 : ℝ) ≤ d by linarith)]

/-- The positive sums `W_e = ∑_l T_l(e)` decrease strictly for `t+2 ≤ e < k`. -/
lemma wilsonPos_sum_succ_lt {t k n e : ℕ} (ht : 2 ≤ t) (hte : t + 2 ≤ e) (hek : e + 1 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) :
    ∑ l ∈ range t, wilsonPosTerm t k n (e + 1) l < ∑ l ∈ range t, wilsonPosTerm t k n e l := by
  have hn2 : 2 * k ≤ n := two_mul_le_of_boundary (by omega) (by omega) hn
  set D : ℝ := ((e - t : ℕ) : ℝ) * ((n - k - e : ℕ) : ℝ) with hD
  set c : ℝ := (e : ℝ) * ((k - e : ℕ) : ℝ) with hc
  have hcD : c < D := wilson_decay_rate_lt ht hte hek hn
  have hc0 : 0 ≤ c := by positivity
  have hstep : (∑ l ∈ range t, wilsonPosTerm t k n (e + 1) l) * D ≤
      (∑ l ∈ range t, wilsonPosTerm t k n e l) * c := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum fun l hl =>
      wilsonPosTerm_succ_le (mem_range.mp hl) (by omega) hek hn2
  have hpos : 0 < ∑ l ∈ range t, wilsonPosTerm t k n e l := by
    have hmem : t - 1 ∈ range t := mem_range.mpr (by omega)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun l _ => wilsonPosTerm_nonneg t k n e l) hmem)
    unfold wilsonPosTerm
    have h1 : 0 < (k - t).choose (e - 1 - (t - 1)) := Nat.choose_pos (by omega)
    have h2 : 0 < (t - 1).choose (t - 1) := Nat.choose_pos le_rfl
    positivity
  have hS1 : 0 ≤ ∑ l ∈ range t, wilsonPosTerm t k n (e + 1) l :=
    sum_nonneg fun l _ => wilsonPosTerm_nonneg t k n (e + 1) l
  have hD0 : 0 < D := lt_of_le_of_lt hc0 hcD
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_le_mul_of_nonneg_left hcon hD0.le, mul_lt_mul_of_pos_left hcD hpos]
end WilsonPos

/-- **Theorem 9.5 (d), remaining part**: `λ_e > λ_{t+2}` for `e > t+2`.

Proof: by `wilson_sum_eq_pos`, `λ_e = 1 + (-1)^{t+1+e} W_e` with `W_e ≥ 0` a sum of non-negative
terms, each of which decays by the factor `e(k-e)/((e-t)(n-k-e)) < 1` from `e` to `e+1` once
`e ≥ t+2` (`wilsonPos_sum_succ_lt`). Hence `W_e < W_{t+2}` for `e ≥ t+3`, and
`λ_e ≥ 1 - W_e > 1 - W_{t+2} = λ_{t+2}`.

(`λ_e` alternates around `1`, with `λ_{t+1} > 1 > λ_{t+2}`, and `|λ_e - 1|` decreases for
`e ≥ t+2`.  The ratio of consecutive terms of Wilson's original alternating sum is *not* bounded
by `(k-e)/(n-k-e)`, so a termwise comparison of that sum fails; the positive rewriting
`wilson_sum_eq_pos` is what makes the decay argument work.) -/
theorem wilson_ev_gt_tp2 {t k n e : ℕ} (ht : 2 ≤ t) (hk : t + 2 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) (hte : t + 2 < e) (hek : e ≤ k) :
    wilsonEigenvalue t k n (t + 2) < wilsonEigenvalue t k n e := by
  have hn2 : 2 * k ≤ n := two_mul_le_of_boundary (by omega) (by omega) hn
  set W : ℕ → ℝ := fun e => ∑ l ∈ Finset.range t, wilsonPosTerm t k n e l with hW
  have hlam : ∀ e, t < e → e ≤ k → wilsonEigenvalue t k n e = 1 + (-1 : ℝ) ^ (t + 1 + e) * W e :=
    fun e h1 h2 => by rw [wilsonEigenvalue_eq, wilson_sum_eq_pos (by omega) (by omega) hn2 h1 h2]
  have hdec : ∀ j, t + 3 + j ≤ k → W (t + 3 + j) < W (t + 2) := by
    intro j
    induction j with
    | zero => intro h; exact wilsonPos_sum_succ_lt ht le_rfl (by omega) hn
    | succ j ih =>
      intro h
      exact lt_trans (wilsonPos_sum_succ_lt (e := t + 3 + j) ht (by omega) (by omega) hn)
        (ih (by omega))
  obtain ⟨j, rfl⟩ : ∃ j, e = t + 3 + j := ⟨e - (t + 3), by omega⟩
  have hW0 : 0 ≤ W (t + 3 + j) :=
    Finset.sum_nonneg fun l _ => wilsonPosTerm_nonneg t k n _ l
  have hlt := hdec j hek
  rw [hlam _ (by omega) hek, hlam (t + 2) (by omega) hk]
  have hs : (-1 : ℝ) ^ (t + 1 + (t + 2)) = -1 := by
    rw [show t + 1 + (t + 2) = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]; simp
  rw [hs]
  rcases neg_one_pow_eq_or ℝ (t + 1 + (t + 3 + j)) with h | h <;> rw [h] <;> linarith

/-- **Theorem 9.5 (a)–(d)**, corrected (`ERRATA.md` E135): (c) and (d) concern `λ_{t+2}`, which is
an eigenvalue only when `t + 2 ≤ k` (for `k = t+1` the Lean `ℕ`-subtraction makes
`wilsonEigenvalue t k n (t+2)` meaningless, and the statement is false there). -/
theorem wilson_eigenvalue_props' {t k n : ℕ} (ht : 2 ≤ t) (hk : t + 1 ≤ k)
    (hn : (t + 1) * (k - t + 1) ≤ n) :
    wilsonEigenvalue t k n 0 = (Nat.choose n k : ℝ) / (Nat.choose (n - t) (k - t) : ℝ) ∧
    (∀ e, 1 ≤ e → e ≤ t → wilsonEigenvalue t k n e = 0) ∧
    (t + 2 ≤ k →
      0 ≤ wilsonEigenvalue t k n (t + 2) ∧
      (wilsonEigenvalue t k n (t + 2) = 0 ↔ n = (t + 1) * (k - t + 1)) ∧
      wilsonEigenvalue t k n (t + 2) < wilsonEigenvalue t k n (t + 1) ∧
      (∀ e, t + 2 < e → e ≤ k → wilsonEigenvalue t k n (t + 2) < wilsonEigenvalue t k n e)) := by
  have hn2 : 2 * k ≤ n := two_mul_le_of_boundary (by omega) hk hn
  refine ⟨wilsonEigenvalue_zero_eq (by omega) hk hn2,
    fun e he1 het => wilsonEigenvalue_eq_zero (by omega) hk hn2 he1 het, fun hk2 => ?_⟩
  have hc := wilsonEigenvalue_tp2_nonneg (by omega) hk2 hn
  exact ⟨hc.1, hc.2, wilsonEigenvalue_tp2_lt_tp1 ht hk2 hn,
    fun e hte hek => wilson_ev_gt_tp2 ht hk2 hn hte hek⟩

/-- **Uniform lower bound on the non-trivial eigenvalues**: `λ_e ≥ c · min(r/(k-t+1), 1)` for all
`t < e ≤ k`, the input to the Lovász–Friedgut spectral stability argument (`stability_fourier'`).
The case `e ≥ t+3` uses `wilson_ev_gt_tp2`. -/
theorem wilson_ev_lower_all (t : ℕ) (ht : 2 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k n r : ℕ}, t + 1 ≤ k → 0 < r → n = (t + 1) * (k - t + 1) + r →
      ∀ e, t < e → e ≤ k → c * min ((r : ℝ) / (k - t + 1)) 1 ≤ wilsonEigenvalue t k n e := by
  obtain ⟨c0, hc0, h0⟩ := wilson_ev_lower' t ht
  refine ⟨min c0 1, lt_min hc0 one_pos, ?_⟩
  intro k n r hk hr hn e hte hek
  have hbd : (t + 1) * (k - t + 1) ≤ n := by omega
  have hn2 : 2 * k ≤ n := two_mul_le_of_boundary (by omega) hk hbd
  have hmin : min ((r : ℝ) / (k - t + 1)) 1 ≤ 1 := min_le_right _ _
  have hmin0 : 0 ≤ min ((r : ℝ) / (k - t + 1)) 1 := by
    have hkt : (t : ℝ) ≤ k := by exact_mod_cast (by omega : t ≤ k)
    have hm : (0 : ℝ) < (k : ℝ) - t + 1 := by linarith
    exact le_min (div_nonneg (Nat.cast_nonneg r) hm.le) zero_le_one
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hte) with he | he
  · -- `e = t + 1`
    subst he
    have h1 := wilsonEigenvalue_tp1_ge_one (by omega) hk hn2
    calc min c0 1 * min ((r : ℝ) / (k - t + 1)) 1 ≤ 1 * 1 :=
          mul_le_mul (min_le_right _ _) hmin hmin0 zero_le_one
      _ ≤ _ := by linarith
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt he) with he2 | he2
    · -- `e = t + 2`
      have : e = t + 2 := by omega
      subst this
      have h2 := h0 (k := k) (n := n) (r := r) (by omega) hr hn
      calc min c0 1 * min ((r : ℝ) / (k - t + 1)) 1 ≤ c0 * min ((r : ℝ) / (k - t + 1)) 1 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hmin0
        _ ≤ _ := h2
    · -- `e ≥ t + 3`
      have hlt := wilson_ev_gt_tp2 ht (by omega) hbd (by omega : t + 2 < e) hek
      have h2 := h0 (k := k) (n := n) (r := r) (by omega) hr hn
      calc min c0 1 * min ((r : ℝ) / (k - t + 1)) 1 ≤ c0 * min ((r : ℝ) / (k - t + 1)) 1 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hmin0
        _ ≤ wilsonEigenvalue t k n (t + 2) := h2
        _ ≤ _ := hlt.le

end

end Applications

end

end Invariance.FKMW
