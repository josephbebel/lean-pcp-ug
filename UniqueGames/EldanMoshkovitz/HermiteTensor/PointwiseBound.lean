import UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion

/-!
# Dimension-uniform pointwise bounds for Hermite tensors

The `h₁` remainder in Proposition 6.2.1 of Eldan–Moshkovitz (*Reduction From Non-Unique Games To
Boolean Unique Games*) is estimated with the full projected Hermite tensor, before the angular
Taylor remainder is formed. This file proves the dimension-uniform Hilbert–Schmidt estimate used
at that step (`exists_sum_hermiteTensorEntry_sq_le`):

`∑_I H^{(k)}(x)_I² ≤ C_k (‖x‖² + n)^k`.

The proof uses the three-term tensor recursion to bound each entry by `C_k` times the product
of `1 + x_i²` along its indices (`exists_hermiteTensorEntry_sq_le_product`), and then sums that
product exactly.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset Matrix
open Gaussian.Hermite

noncomputable section

/-- The entrywise Hermite tensor recursion:
`H_{(a, J)}(x) = x_a H_J(x) - ∑_{j : J j = a} H_{J without j}(x)`. -/
lemma hermiteTensorEntry_cons_rec_indicator {d n : ℕ}
    (x : Fin n → ℝ) (a : Fin n) (J : Fin (d + 1) → Fin n) :
    hermiteTensorEntry x (Fin.cons a J : Fin (d + 2) → Fin n) =
      x a * hermiteTensorEntry x J -
        ∑ j : Fin (d + 1),
          if a = J j then hermiteTensorEntry x (Fin.removeNth j J) else 0 := by
  let y : Fin (d + 2) → (Fin n → ℝ) :=
    fun q i => if i = (Fin.cons a J : Fin (d + 2) → Fin n) q then 1 else 0
  have h := hermiteTensorForm_succ_succ (k := d) x y
  have htail :
      Fin.tail y = fun q i => if i = J q then (1 : ℝ) else 0 := by
    funext q i
    simp [y, Fin.tail]
  rw [hermiteTensorForm_basis] at h
  rw [htail, hermiteTensorForm_basis] at h
  have hremove (j : Fin (d + 1)) :
      Fin.removeNth j (fun q i => if i = J q then (1 : ℝ) else 0) =
        fun q i => if i = (Fin.removeNth j J) q then 1 else 0 := rfl
  simp_rw [hremove, hermiteTensorForm_basis] at h
  simpa [y, dotProduct, eq_comm] using h

/-- `H^{(k)}(x)_I² ≤ C ∏_j (1 + x_{I j}²)` for every dimension `n`, `x` and `I`, with `C > 0`
depending only on `k`. -/
theorem exists_hermiteTensorEntry_sq_le_product (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (x : Fin n → ℝ) (I : Fin k → Fin n),
      hermiteTensorEntry x I ^ 2 ≤
        C * ∏ j : Fin k, (1 + x (I j) ^ 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      match k with
      | 0 =>
          refine ⟨1, by norm_num, ?_⟩
          intro n x I
          simp [hermiteTensorEntry_zero]
      | 1 =>
          refine ⟨1, by norm_num, ?_⟩
          intro n x I
          rw [hermiteTensorEntry_one, Fin.prod_univ_succ]
          simp
      | d + 2 =>
          obtain ⟨C1, hC1, h1⟩ := ih (d + 1) (by omega)
          obtain ⟨C0, hC0, h0⟩ := ih d (by omega)
          let C : ℝ := 2 * C1 + 2 * (d + 1 : ℝ) ^ 2 * C0
          refine ⟨C, ?_, ?_⟩
          · dsimp [C]
            positivity
          · intro n x I
            let a : Fin n := I 0
            let J : Fin (d + 1) → Fin n := Fin.tail I
            let P : ℝ := ∏ j : Fin (d + 1), (1 + x (J j) ^ 2)
            let R : ℝ := ∑ j : Fin (d + 1),
              if a = J j then hermiteTensorEntry x (Fin.removeNth j J) else 0
            have hI : (Fin.cons a J : Fin (d + 2) → Fin n) = I :=
              Fin.cons_self_tail I
            have hP : 0 ≤ P := by
              dsimp [P]
              positivity
            have hprodI :
                (∏ q : Fin (d + 2), (1 + x (I q) ^ 2)) =
                  (1 + x a ^ 2) * P := by
              rw [← hI, Fin.prod_univ_succ]
              rfl
            have hmain :
                (x a * hermiteTensorEntry x J) ^ 2 ≤
                  C1 * ((1 + x a ^ 2) * P) := by
              have hJ := h1 x J
              change hermiteTensorEntry x J ^ 2 ≤ C1 * P at hJ
              calc
                (x a * hermiteTensorEntry x J) ^ 2 =
                    x a ^ 2 * hermiteTensorEntry x J ^ 2 := by ring
                _ ≤ x a ^ 2 * (C1 * P) :=
                  mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
                _ ≤ (1 + x a ^ 2) * (C1 * P) := by
                  exact mul_le_mul_of_nonneg_right
                    (show x a ^ 2 ≤ 1 + x a ^ 2 by linarith)
                    (mul_nonneg hC1.le hP)
                _ = C1 * ((1 + x a ^ 2) * P) := by ring
            have hremoveProd (j : Fin (d + 1)) :
                (∏ q : Fin d, (1 + x ((Fin.removeNth j J) q) ^ 2)) ≤ P := by
              have hfactor : 1 ≤ 1 + x (J j) ^ 2 := by
                nlinarith [sq_nonneg (x (J j))]
              have hprod :
                  P = (1 + x (J j) ^ 2) *
                    ∏ q : Fin d, (1 + x ((Fin.removeNth j J) q) ^ 2) := by
                dsimp [P]
                rw [Fin.prod_univ_succAbove (fun q => 1 + x (J q) ^ 2) j]
                rfl
              rw [hprod]
              exact le_mul_of_one_le_left (by positivity) hfactor
            have hterm (j : Fin (d + 1)) :
                (if a = J j then hermiteTensorEntry x (Fin.removeNth j J) else 0) ^ 2
                  ≤ C0 * P := by
              by_cases hj : a = J j
              · simp only [hj, ↓reduceIte]
                exact le_trans (h0 x (Fin.removeNth j J))
                  (mul_le_mul_of_nonneg_left (hremoveProd j) hC0.le)
              · simp [hj, mul_nonneg hC0.le hP]
            have hsum : R ^ 2 ≤ (d + 1 : ℝ) ^ 2 * C0 * P := by
              have hcs := sq_sum_le_card_mul_sum_sq
                (s := (Finset.univ : Finset (Fin (d + 1))))
                (f := fun j =>
                  if a = J j then hermiteTensorEntry x (Fin.removeNth j J) else 0)
              have hterms :
                  (∑ j : Fin (d + 1),
                    (if a = J j then hermiteTensorEntry x (Fin.removeNth j J) else 0) ^ 2)
                    ≤ ∑ _j : Fin (d + 1), C0 * P :=
                Finset.sum_le_sum fun j _ => hterm j
              dsimp [R]
              calc
                (∑ j : Fin (d + 1),
                    if a = J j then hermiteTensorEntry x (Fin.removeNth j J) else 0) ^ 2
                    ≤ (d + 1 : ℝ) *
                      ∑ j : Fin (d + 1),
                        (if a = J j then hermiteTensorEntry x (Fin.removeNth j J) else 0) ^ 2 := by
                      simpa using hcs
                _ ≤ (d + 1 : ℝ) * ∑ _j : Fin (d + 1), C0 * P := by
                      exact mul_le_mul_of_nonneg_left hterms (by positivity)
                _ = (d + 1 : ℝ) ^ 2 * C0 * P := by
                      simp
                      ring
            have hcorr :
                R ^ 2 ≤ ((d + 1 : ℝ) ^ 2 * C0) * ((1 + x a ^ 2) * P) := by
              calc
                R ^ 2 ≤ (d + 1 : ℝ) ^ 2 * C0 * P := hsum
                _ ≤ (d + 1 : ℝ) ^ 2 * C0 * ((1 + x a ^ 2) * P) := by
                  have hscale : P ≤ (1 + x a ^ 2) * P := by
                    exact le_mul_of_one_le_left hP (by nlinarith [sq_nonneg (x a)])
                  exact mul_le_mul_of_nonneg_left hscale
                    (mul_nonneg (sq_nonneg _) hC0.le)
                _ = ((d + 1 : ℝ) ^ 2 * C0) * ((1 + x a ^ 2) * P) := by ring
            have hrec :
                hermiteTensorEntry x I =
                  x a * hermiteTensorEntry x J - R := by
              rw [← hI]
              exact hermiteTensorEntry_cons_rec_indicator x a J
            rw [hrec, hprodI]
            have hsq :
                (x a * hermiteTensorEntry x J - R) ^ 2 ≤
                  2 * (x a * hermiteTensorEntry x J) ^ 2 + 2 * R ^ 2 := by
              nlinarith [sq_nonneg (x a * hermiteTensorEntry x J + R)]
            calc
              (x a * hermiteTensorEntry x J - R) ^ 2
                  ≤ 2 * (x a * hermiteTensorEntry x J) ^ 2 + 2 * R ^ 2 := hsq
              _ ≤ 2 * (C1 * ((1 + x a ^ 2) * P)) +
                    2 * (((d + 1 : ℝ) ^ 2 * C0) * ((1 + x a ^ 2) * P)) := by
                  gcongr
              _ = C * ((1 + x a ^ 2) * P) := by
                  dsimp [C]
                  ring

/-- `∑_I ∏_j w(I j) = (∑_i w i)^k`. -/
lemma sum_prod_apply_eq_sum_pow {n k : ℕ} (w : Fin n → ℝ) :
    (∑ I : Fin k → Fin n, ∏ j : Fin k, w (I j)) =
      (∑ i : Fin n, w i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_cons_index, pow_succ]
      simp_rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [← Finset.mul_sum]
      rw [ih, ← Finset.sum_mul]
      ring

/-- The squared Hilbert–Schmidt norm of the degree-`k` Hermite tensor at `x` is at most
`C (‖x‖² + n)^k`, with `C > 0` depending only on `k`, not on the dimension `n`. -/
theorem exists_sum_hermiteTensorEntry_sq_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (x : Fin n → ℝ),
      (∑ I : Fin k → Fin n, hermiteTensorEntry x I ^ 2) ≤
        C * ((∑ i : Fin n, x i ^ 2) + n) ^ k := by
  obtain ⟨C, hC, hentry⟩ := exists_hermiteTensorEntry_sq_le_product k
  refine ⟨C, hC, ?_⟩
  intro n x
  calc
    (∑ I : Fin k → Fin n, hermiteTensorEntry x I ^ 2)
        ≤ ∑ I : Fin k → Fin n, C * ∏ j : Fin k, (1 + x (I j) ^ 2) :=
      Finset.sum_le_sum fun I _ => hentry x I
    _ = C * ∑ I : Fin k → Fin n, ∏ j : Fin k, (1 + x (I j) ^ 2) := by
      rw [Finset.mul_sum]
    _ = C * (∑ i : Fin n, (1 + x i ^ 2)) ^ k := by
      congr 1
      exact sum_prod_apply_eq_sum_pow (fun i : Fin n => 1 + x i ^ 2)
    _ = C * ((∑ i : Fin n, x i ^ 2) + n) ^ k := by
      congr 2
      simp [Finset.sum_add_distrib]
      ring

end

end UniqueGames.EldanMoshkovitz
