import Invariance.FKMW.SliceToCube.BinomialMixture
import Slice.Harmonic.MeasureComparison
import Invariance.FKMW.Applications.FourthMoment.FiniteDiff

/-!
# Level averages of low-degree cube functions are polynomials in the level

A function `G` on `{0,1}^n` that is a combination of monomials `∏_{i ∈ T} x_i` with `|T| ≤ D`
(`LowDegBool n D G`) has level averages
`k ↦ E_{S ∈ Slice n k}[G(1_S)] = ∑_T a_T · k.descFactorial |T| / n.descFactorial |T|`,
a polynomial of degree `≤ D` in `k`. Hence its `N`-th finite differences vanish for `N > D`
(`sliceAvgBool_fd_eq_zero`). The class is closed under products (degrees add), so `H⁴` lies in
it with degree `4D` whenever `H` does with degree `D` (`LowDegBool.pow_four`).
-/

namespace Invariance.FKMW

section

namespace Applications

namespace FourthMoment
open Boolean Probability Slice

open _root_.Finset

noncomputable section

/-- The `{0,1}`-monomial `∏_{i ∈ T} x_i` on Boolean vectors. -/
def boolMon {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ T, if x i then (1 : ℝ) else 0

lemma boolMon_eq_ite {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    boolMon T x = if ∀ i ∈ T, x i = true then 1 else 0 := by
  classical
  unfold boolMon
  rw [Finset.prod_boole]
  congr

lemma boolMon_union {n : ℕ} [DecidableEq (Fin n)] (A B : Finset (Fin n)) (x : Fin n → Bool) :
    boolMon (A ∪ B) x = boolMon A x * boolMon B x := by
  rw [boolMon_eq_ite, boolMon_eq_ite, boolMon_eq_ite]
  by_cases hA : ∀ i ∈ A, x i = true <;> by_cases hB : ∀ i ∈ B, x i = true
  · rw [if_pos (fun i hi => (mem_union.1 hi).elim (hA i) (hB i)), if_pos hA, if_pos hB, one_mul]
  · rw [if_neg (fun h => hB fun i hi => h i (mem_union_right _ hi)), if_neg hB, mul_zero]
  · rw [if_neg (fun h => hA fun i hi => h i (mem_union_left _ hi)), if_neg hA, zero_mul]
  · rw [if_neg (fun h => hA fun i hi => h i (mem_union_left _ hi)), if_neg hA, zero_mul]

/-- Combinations of `{0,1}`-monomials of degree `≤ D`. -/
def LowDegBool (n D : ℕ) (G : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (T : ι → Finset (Fin n)),
    (∀ i, (T i).card ≤ D ∨ a i = 0) ∧ ∀ x, G x = ∑ i, a i * boolMon (T i) x

lemma LowDegBool.mul {n D₁ D₂ : ℕ} {G₁ G₂ : (Fin n → Bool) → ℝ}
    (h₁ : LowDegBool n D₁ G₁) (h₂ : LowDegBool n D₂ G₂) :
    LowDegBool n (D₁ + D₂) (fun x => G₁ x * G₂ x) := by
  classical
  obtain ⟨ι₁, hι₁, a₁, T₁, hd₁, he₁⟩ := h₁
  obtain ⟨ι₂, hι₂, a₂, T₂, hd₂, he₂⟩ := h₂
  refine ⟨ι₁ × ι₂, inferInstance, fun i => a₁ i.1 * a₂ i.2, fun i => T₁ i.1 ∪ T₂ i.2, ?_, ?_⟩
  · intro i
    rcases hd₁ i.1 with h1 | h1
    · rcases hd₂ i.2 with h2 | h2
      · exact Or.inl ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
      · right; simp [h2]
    · right; simp [h1]
  · intro x
    show G₁ x * G₂ x = _
    rw [he₁, he₂, sum_mul_sum, ← Finset.univ_product_univ, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [boolMon_union]; ring

lemma LowDegBool.pow_four {n D : ℕ} {G : (Fin n → Bool) → ℝ} (h : LowDegBool n D G) :
    LowDegBool n (4 * D) (fun x => G x ^ 4) := by
  have h2 := h.mul h
  have h4 := h2.mul h2
  have e : D + D + (D + D) = 4 * D := by ring
  rw [e] at h4
  convert h4 using 2 with x
  ring

/-- A multilinear polynomial of degree `≤ D`, evaluated on Boolean vectors, is in
`LowDegBool n D`. -/
lemma lowDegBool_eval {n D : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost D) :
    LowDegBool n D (fun x => q.eval (fun i => if x i then 1 else 0)) := by
  classical
  refine ⟨Finset (Fin n), inferInstance, q.coeff, id, ?_, ?_⟩
  · intro T
    by_cases h : T.card ≤ D
    · exact Or.inl h
    · exact Or.inr (hq T (by omega))
  · intro x
    unfold MultilinearPoly.eval boolMon
    refine sum_congr rfl fun T _ => ?_
    simp only [id]

lemma sliceAvgBool_eq_avg {n k : ℕ} (hk : k ≤ n) (G : (Fin n → Bool) → ℝ) :
    sliceAvgBool n k G = avg (fun S : Slice n k => G (fun i => i ∈ S.1)) := by
  unfold sliceAvgBool
  rw [dif_pos hk, dif_neg]
  rw [card_slice n k]
  exact Nat.pos_iff_ne_zero.1 (Nat.choose_pos hk)

/-- `C(n-a, k-a) / C(n, k) = k_(a) / n_(a)`. -/
lemma choose_ratio_eq_descFactorial_ratio {n k a : ℕ} (hak : a ≤ k) (hkn : k ≤ n) :
    ((n - a).choose (k - a) : ℝ) / (n.choose k : ℝ) =
      (k.descFactorial a : ℝ) / (n.descFactorial a : ℝ) := by
  have h := Nat.choose_mul (n := n) (k := k) (s := a) hak
  have hck : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hna : (n.descFactorial a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (hak.trans hkn)).ne'
  have h' : (n.choose k : ℝ) * (k.descFactorial a : ℝ) =
      (n.descFactorial a : ℝ) * ((n - a).choose (k - a) : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have : (n.choose k * k.choose a : ℝ) = (n.choose a * (n - a).choose (k - a) : ℝ) := by
      exact_mod_cast h
    push_cast
    linear_combination (a.factorial : ℝ) * this
  rw [div_eq_div_iff hck hna]
  linarith

lemma sliceAvgBool_boolMon {n k : ℕ} (hk : k ≤ n) (T : Finset (Fin n)) :
    sliceAvgBool n k (boolMon T) = (k.descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ) := by
  classical
  rw [sliceAvgBool_eq_avg hk]
  have e : (fun S : Slice n k => boolMon T (fun i => decide (i ∈ S.1))) =
      fun S : Slice n k => if T ⊆ (S : Finset (Fin n)) then (1 : ℝ) else 0 := by
    funext S
    rw [boolMon_eq_ite]
    simp only [decide_eq_true_eq]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (fun i hi => h1 i hi) h2
    · exact absurd (fun i hi => h2 hi) h1
    · rfl
  rw [e]
  by_cases hT : T.card ≤ k
  · rw [avg_indicator_subset T hT]
    exact choose_ratio_eq_descFactorial_ratio hT hk
  · push Not at hT
    rw [(Nat.descFactorial_eq_zero_iff_lt).2 hT]
    have : (fun S : Slice n k => if T ⊆ (S : Finset (Fin n)) then (1 : ℝ) else 0) = fun _ => 0 := by
      funext S
      rw [if_neg]
      intro hsub
      have := card_le_card hsub
      have hS : (S : Finset (Fin n)).card = k := S.2
      omega
    rw [this]
    unfold avg
    simp

lemma sliceAvgBool_lowDeg {n k : ℕ} (hk : k ≤ n) {G : (Fin n → Bool) → ℝ}
    {ι : Type} [Fintype ι] (a : ι → ℝ) (T : ι → Finset (Fin n))
    (hG : ∀ x, G x = ∑ i, a i * boolMon (T i) x) :
    sliceAvgBool n k G = ∑ i, a i *
      ((k.descFactorial (T i).card : ℝ) / (n.descFactorial (T i).card : ℝ)) := by
  rw [sliceAvgBool_eq_avg hk]
  simp_rw [hG]
  rw [avg_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [avg_mul_left, ← sliceAvgBool_eq_avg hk, sliceAvgBool_boolMon hk]

/-- **Vanishing finite differences of level averages.** If `G` is in `LowDegBool n D` and
`D < N`, then for every base `r` and step `s` with `r + N s ≤ n`,
`∑_{j ≤ N} (-1)^(N-j) C(N,j) E_{Slice n (r + j s)}[G] = 0`. -/
theorem sliceAvgBool_fd_eq_zero {n D N : ℕ} (hDN : D < N) {G : (Fin n → Bool) → ℝ}
    (hG : LowDegBool n D G) {r s : ℕ} (hn : r + N * s ≤ n) :
    ∑ j ∈ range (N + 1), ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) *
      sliceAvgBool n (r + j * s) G = 0 := by
  obtain ⟨ι, hι, a, T, hd, he⟩ := hG
  have hnode : ∀ j ∈ range (N + 1), r + j * s ≤ n := by
    intro j hj
    have : j * s ≤ N * s := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (mem_range.1 hj))
    omega
  have e : ∀ j ∈ range (N + 1), ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) *
      sliceAvgBool n (r + j * s) G = ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) *
      ∑ i, a i * ((((r + j * s).descFactorial (T i).card : ℕ) : ℝ) /
        ((n.descFactorial (T i).card : ℕ) : ℝ)) := fun j hj => by
    rw [sliceAvgBool_lowDeg (hnode j hj) a T he]
  rw [sum_congr rfl e]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rcases hd i with hc | ha
  · have h := sum_fd_descFactorial (lt_of_le_of_lt hc hDN) r s
    have : ∑ j ∈ range (N + 1), (-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) *
        (a i * ((((r + j * s).descFactorial (T i).card : ℕ) : ℝ) /
          ((n.descFactorial (T i).card : ℕ) : ℝ))) =
        (a i / (n.descFactorial (T i).card : ℝ)) *
          ∑ j ∈ range (N + 1), ((-1 : ℝ) ^ (N - j) * (N.choose j : ℝ)) *
            (((r + j * s).descFactorial (T i).card : ℕ) : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [this, h, mul_zero]
  · simp [ha]

end

end FourthMoment

end Applications

end

end Invariance.FKMW
