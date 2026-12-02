import Invariance.FKMW.Applications.SmallBall.PairAvg
import Invariance.FKMW.Applications.KindlerSafra.Cond

/-!
# Variance dichotomy for `±1` slice functions with small tail

The slice analogue of Lemma 3.3 of Filmus, *A simple proof of the Kindler–Safra theorem*.  If `f`
is `±1`-valued with `ε = ‖f^{>d}‖²` and `E[u⁴] ≤ K E[u²]²` for degree-`≤ d` functions `u`, then
`Var f ≤ 36 ε` or `Var f ≥ 1/(12 (2K+6))` (`var_dichotomy`).  The proof applies Filmus' difference
trick `g(S,T) = f(S) - f(T) ∈ {0, ±2}` to the average over pairs `(S, T)`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability Slice

open scoped BigOperators
open Invariance.FKMW Invariance.FKMW

noncomputable section

section VarDich

variable {n r : ℕ}

lemma avg_highPart_eq_zero (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) :
    avg (highPart k f) = 0 := by
  classical
  have := nonempty_slice hr hrn
  obtain ⟨S⟩ := this
  have h := degreeProj_highPart_of_le hr hrn k f 0 (Nat.zero_le _)
  have h2 := SpectralUtils.degreeProj_zero_eq_avg hr hrn (highPart k f)
  calc avg (highPart k f) = degreeProj 0 (highPart k f) S := (congrFun h2 S).symm
    _ = 0 := congrFun h S

lemma pt_ineq {a b G : ℝ} (hG : G = 0 ∨ G = 2 ∨ G = -2) (hab : a + b = G) :
    G ^ 2 ≤ 4 * a ^ 4 + 9 * b ^ 2 := by
  rcases hG with h | h | h
  · rw [h]
    have : 0 ≤ 4 * a ^ 4 + 9 * b ^ 2 := by positivity
    simpa using this
  · by_cases ha : 1 ≤ a ^ 2
    · have : 1 ≤ a ^ 4 := by nlinarith
      nlinarith [sq_nonneg b]
    · push Not at ha
      have hb : b = 2 - a := by linarith
      have : 1 < b ^ 2 := by
        rw [hb]
        have : a < 1 := by nlinarith
        nlinarith
      rw [h]; nlinarith [pow_nonneg (sq_nonneg a) 2]
  · by_cases ha : 1 ≤ a ^ 2
    · have : 1 ≤ a ^ 4 := by nlinarith
      nlinarith [sq_nonneg b]
    · push Not at ha
      have hb : b = -2 - a := by linarith
      have : 1 < b ^ 2 := by
        rw [hb]
        have : -1 < a := by nlinarith
        nlinarith
      rw [h]; nlinarith [pow_nonneg (sq_nonneg a) 2]

lemma var_arith {V ε B : ℝ} (hV : 0 ≤ V) (hε : 0 ≤ ε) (hB : 0 < B)
    (h : 2 * V ≤ 16 * B * (V + ε) ^ 2 + 18 * ε) :
    V ≤ 36 * ε ∨ 1 / (12 * B) ≤ V := by
  by_contra hneg
  push Not at hneg
  obtain ⟨h1, h2⟩ := hneg
  have hVpos : 0 < V := by linarith
  have hBV : B * V < 1 / 12 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * B)).1 h2
    nlinarith
  have hs : (V + ε) ^ 2 ≤ (37 / 36 * V) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : 16 * B * (V + ε) ^ 2 ≤ 16 * B * (37 / 36 * V) ^ 2 :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h4 : 16 * B * (37 / 36 * V) ^ 2 = 16 * (37 / 36) ^ 2 * (B * V) * V := by ring
  have h5 : 16 * (37 / 36) ^ 2 * (B * V) * V ≤ 16 * (37 / 36) ^ 2 * (1 / 12) * V := by
    have : 16 * (37 / 36) ^ 2 * (B * V) ≤ 16 * (37 / 36) ^ 2 * (1 / 12) :=
      mul_le_mul_of_nonneg_left hBV.le (by positivity)
    exact mul_le_mul_of_nonneg_right this hVpos.le
  nlinarith

/-- **Variance dichotomy.**  If every slice function `u` of degree `≤ d` satisfies
`E[u⁴] ≤ K E[u²]²`, then every `±1`-valued `f` has `Var f ≤ 36 ‖f^{>d}‖²` or
`Var f ≥ 1/(12 (2K+6))`. -/
theorem var_dichotomy (hr : 0 < r) (hrn : r < n) {d : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h4 : ∀ u : Slice n r → ℝ, HasDegreeAtMost d u →
      avg (fun S => u S ^ 4) ≤ K * (avg (fun S => u S ^ 2)) ^ 2)
    {f : Slice n r → ℝ} (hf : IsPlusMinusOne f) :
    sliceVar f ≤ 36 * sliceNormSq (highPart d f) ∨ 1 / (12 * (2 * K + 6)) ≤ sliceVar f := by
  classical
  have hne := nonempty_slice hr hrn
  set u := lowPart d f with hu
  set β := highPart d f with hβ
  set m := avg f with hm
  set ε := sliceNormSq β with hε
  have hε0 : 0 ≤ ε := avg_nonneg (fun S => sq_nonneg _)
  have hβ0 : avg β = 0 := avg_highPart_eq_zero hr hrn d f
  have hfu : ∀ S, f S = u S + β S := fun S => by simp [hu, hβ, highPart]
  have hum : avg u = m := by
    have : avg f = avg u + avg β := by
      rw [← avg_add]; congr 1; funext S; exact hfu S
    rw [hβ0] at this; linarith
  set ū : Slice n r → ℝ := fun S => u S - m with hū
  have hū0 : avg ū = 0 := by
    rw [hū, avg_sub, avg_const, hum]; ring
  have hūdeg : HasDegreeAtMost d ū := by
    intro s hs
    have e1 := degreeProj_sub_fun (n := n) (r := r) s u (fun _ => m)
    have e2 : degreeProj (m := n) (k := r) s u = 0 := degreeProj_lowPart_of_gt hr hrn d f s hs
    have e3 := degreeProj_const_eq_zero_of_pos (n := n) (r := r) hr hrn (by omega : 0 < s) m
    rw [hū]
    rw [e1, e2, e3]; funext S; simp
  have hEū4 : avg (fun S => ū S ^ 4) ≤ K * (avg (fun S => ū S ^ 2)) ^ 2 := h4 ū hūdeg
  -- pointwise inequality
  have hpt : ∀ S T : Slice n r, (f S - f T) ^ 2 ≤
      4 * (ū S - ū T) ^ 4 + 9 * (β S - β T) ^ 2 := by
    intro S T
    have hG : f S - f T = 0 ∨ f S - f T = 2 ∨ f S - f T = -2 := by
      rcases hf S with h1 | h1 <;> rcases hf T with h2 | h2 <;> simp [h1, h2] <;> norm_num
    refine pt_ineq (a := ū S - ū T) (b := β S - β T) hG ?_
    simp only [hū]; rw [hfu S, hfu T]; ring
  have hmono : avg (fun S => avg (fun T => (f S - f T) ^ 2)) ≤
      avg (fun S => avg (fun T => 4 * (ū S - ū T) ^ 4 + 9 * (β S - β T) ^ 2)) := by
    refine avg_le_avg fun S => avg_le_avg fun T => hpt S T
  have hlhs := avg_avg_sq_diff f
  have hX := avg_avg_fourth_diff ū hū0
  have hY := avg_avg_sq_diff β
  have hrhs : avg (fun S => avg (fun T => 4 * (ū S - ū T) ^ 4 + 9 * (β S - β T) ^ 2)) =
      4 * avg (fun S => avg (fun T => (ū S - ū T) ^ 4)) +
        9 * avg (fun S => avg (fun T => (β S - β T) ^ 2)) := by
    have : ∀ S, avg (fun T => 4 * (ū S - ū T) ^ 4 + 9 * (β S - β T) ^ 2) =
        4 * avg (fun T => (ū S - ū T) ^ 4) + 9 * avg (fun T => (β S - β T) ^ 2) := by
      intro S; rw [avg_add, avg_mul_left, avg_mul_left]
    simp_rw [this]
    rw [avg_add, avg_mul_left, avg_mul_left]
  rw [hrhs, hlhs, hX, hY, hβ0] at hmono
  -- bound on `E ū²`
  have hEū2 : avg (fun S => ū S ^ 2) ≤ 2 * sliceVar f + 2 * ε := by
    have hp : ∀ S, ū S ^ 2 ≤ 2 * (f S - m) ^ 2 + 2 * β S ^ 2 := by
      intro S; simp only [hū]; rw [show u S - m = (f S - m) - β S by rw [hfu S]; ring]
      nlinarith [sq_nonneg ((f S - m) + β S)]
    have h1 := avg_le_avg hp
    have h2 : avg (fun S => 2 * (f S - m) ^ 2 + 2 * β S ^ 2) = 2 * sliceVar f + 2 * ε := by
      rw [avg_add, avg_mul_left, avg_mul_left]
      have : avg (fun S => (f S - m) ^ 2) = sliceVar f := by
        have e : (fun S => (f S - m) ^ 2) = fun S => (f S ^ 2 + (-2 * m) * f S) + m ^ 2 := by
          funext S; ring
        rw [e, avg_add, avg_add, avg_const, avg_mul_left]
        unfold sliceVar; rw [← hm]; ring
      rw [this]; rfl
    linarith
  have hEū2_0 : 0 ≤ avg (fun S => ū S ^ 2) := avg_nonneg (fun S => sq_nonneg _)
  have hV0 : 0 ≤ sliceVar f := by
    have e : sliceVar f = avg (fun S => (f S - m) ^ 2) := by
      have e : (fun S => (f S - m) ^ 2) = fun S => (f S ^ 2 + (-2 * m) * f S) + m ^ 2 := by
        funext S; ring
      rw [e, avg_add, avg_add, avg_const, avg_mul_left]
      unfold sliceVar; rw [← hm]; ring
    rw [e]; exact avg_nonneg (fun S => sq_nonneg _)
  have hsq : (avg (fun S => ū S ^ 2)) ^ 2 ≤ (2 * sliceVar f + 2 * ε) ^ 2 :=
    pow_le_pow_left₀ hEū2_0 hEū2 2
  have hB : 0 < 2 * K + 6 := by linarith
  have key : 2 * sliceVar f ≤ 16 * (2 * K + 6) * (sliceVar f + ε) ^ 2 + 18 * ε := by
    have e1 : 2 * avg (fun S => ū S ^ 4) ≤ 2 * K * (avg (fun S => ū S ^ 2)) ^ 2 := by linarith
    have hbase : 0 ≤ (avg (fun S => ū S ^ 2)) ^ 2 := sq_nonneg _
    have : 4 * (2 * avg (fun S => ū S ^ 4) + 6 * (avg (fun S => ū S ^ 2)) ^ 2) ≤
        4 * (2 * K + 6) * (avg (fun S => ū S ^ 2)) ^ 2 := by nlinarith
    have h3 : 4 * (2 * K + 6) * (avg (fun S => ū S ^ 2)) ^ 2 ≤
        4 * (2 * K + 6) * (2 * sliceVar f + 2 * ε) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hεe : avg (fun S => β S ^ 2) = ε := rfl
    rw [hεe] at hmono
    have hvdef : sliceVar f = avg (fun S => f S ^ 2) - (avg f) ^ 2 := rfl
    have h5 : 4 * (2 * K + 6) * (2 * sliceVar f + 2 * ε) ^ 2 =
        16 * (2 * K + 6) * (sliceVar f + ε) ^ 2 := by ring
    rw [← hvdef] at hmono
    linarith
  exact var_arith hV0 hε0 hB key

end VarDich

end

end Applications

end

end Invariance.FKMW
