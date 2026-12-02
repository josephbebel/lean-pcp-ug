import Hardness.BhangaleKhot.Sparsify.FrontierAKS
import Hardness.BhangaleKhot.Sparsify.Gamma
import Hardness.BhangaleKhot.Sparsify.Params
import Hardness.BhangaleKhot.AKS.Soundness
import Hardness.ThreeLin.Regular.FrontierReduction

namespace Hardness.BhangaleKhot.Sparsify

open UniqueGames.DKKMS Cslib.Complexity BhangaleKhot.Poly.Apps.AKS
open Hardness.BhangaleKhot.IndependentSet

theorem degree_log_ratio_gt_one {C x : ℝ} (hC : 0 < C) (hx : 1 < x)
    (hlarge : (16 * C) ^ 2 < x) : 1 < x / (C * Real.log x ^ 2) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hss := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hsss := Real.sq_sqrt hs.le
  have hslarge : 16 * C < Real.sqrt x := by nlinarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs)
  rw [Real.log_sqrt hs.le, Real.log_sqrt (by linarith : 0 ≤ x)] at hlog
  have hb : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    have hp : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hp hl.le,
      mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * Real.sqrt (Real.sqrt x) by positivity)]
  rw [lt_div_iff₀ (by positivity), one_mul]
  calc C * Real.log x ^ 2 ≤ C * (16 * Real.sqrt x) := mul_le_mul_of_nonneg_left hb hC.le
    _ < x := by nlinarith [mul_lt_mul_of_pos_right hslarge hs]

/-- Bhangale–Khot Theorem 1.3 with a CSLib Frontier randomized reduction. -/
theorem theorem_1_3_frontier :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∃ a b : ℝ, 0 < b ∧ ∃ hgap : b < a,
        (D : ℝ) / (C * Real.log D ^ 2) ≤ a / b ∧
        ∀ s : ℝ, s < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ source : PromiseProblem BundledThreeLin,
          source.yes = {I | Gap3LinYes ε₀ I} ∧ source.no = {I | Gap3LinNo s I} ∧
          PromiseProblem.RPReducible bundledThreeLinEncoding.embedding bundledGraphEncoding.embedding
            source (boundedDegreeISGap D a b hgap) := by
  obtain ⟨c₀, hc₀, hc₁, hΓ⟩ := aksGamma_lower
  obtain ⟨C, hC, D₀, hD₀, hpar⟩ := params_exist c₀ hc₀ hc₁
  let D₁ := max D₀ (⌈(16 * C) ^ 2⌉₊ + 2)
  refine ⟨C, hC, D₁, fun D hD => ?_⟩
  have hbase : D₀ ≤ D := (le_max_left _ _).trans hD
  have hceil : ⌈(16 * C) ^ 2⌉₊ + 2 ≤ D := (le_max_right _ _).trans hD
  have hlarge : (16 * C) ^ 2 < (D : ℝ) := by
    have hc := Nat.le_ceil ((16 * C) ^ 2)
    exact lt_of_le_of_lt hc (by exact_mod_cast (show ⌈(16 * C) ^ 2⌉₊ < D by omega))
  have hD' : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  obtain ⟨β, ε, k, R, dRate, η, hk4, hε, hη, hR, hβ1, hβR, hκ, hα, hdeg, hratio⟩ :=
    hpar D hbase
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  let p : ℚ := 1 / k
  have hpR : (p : ℝ) = 1 / k := by dsimp [p]; push_cast; rfl
  have hp0 : (0 : ℝ) < p := by rw [hpR]; positivity
  have hp4 : (p : ℝ) ≤ 1 / 4 := by rw [hpR]; exact one_div_le_one_div_of_le (by norm_num) hkR
  have h1 : (p : ℝ) ≤ 1 / 2 := by linarith
  have hR8 : (8 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hβ : 0 < β := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hRpos.le]
  let P : Params := ⟨R, dRate, D⟩
  obtain ⟨δ₀, hδ₀, hred⟩ := threeLin_aks_sparsify_rpReducible
    hp0.le h1 (aksSoundness_holds hp0.le h1 hε)
  let δ := min δ₀ (1 / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  let a : ℝ := ((1 / 2 - δ) * p) * (1 - 3 / R)
  have ha : 1 / 4 * (1 / (k : ℝ)) * (1 - 3 / R) ≤ a := by
    have hR' : 0 ≤ 1 - 3 / (R : ℝ) := sub_nonneg.mpr ((div_le_one hRpos).mpr (by linarith))
    rw [← hpR]
    apply mul_le_mul_of_nonneg_right _ hR'
    apply mul_le_mul_of_nonneg_right _ hp0.le
    linarith [min_le_right δ₀ (1 / 4 : ℝ)]
  have hb : 0 < 3 * β := by positivity
  have hr := hratio.trans (div_le_div_of_nonneg_right ha hb.le)
  have hgap : 3 * β < a := by
    have hh := (degree_log_ratio_gt_one hC hD' hlarge).trans_le hr
    simpa only [one_mul] using (lt_div_iff₀ hb).mp hh
  refine ⟨a, 3 * β, hb, hgap, hr, fun s hs => ?_⟩
  have hx₀ : Real.exp (-(1 / (p : ℝ))) = Real.exp (-(k : ℝ)) := by
    rw [hpR, one_div_one_div]
  have hΓ' : ∀ x, 0 ≤ x → x ≤ 1 →
      c₀ * x ^ 2 - Real.exp (-(1 / (p : ℝ))) ≤ aksGamma p x :=
    fun x hx0 hx1 => hΓ p x hp0 hp4 hx0 hx1
  have hα' : 2 * β * Real.log (Real.exp 1 / β) ≤
      P.dRate * alphaS P c₀ (Real.exp (-(1 / (p : ℝ)))) (ε + η) (2 * η) β := by
    rw [hx₀]
    unfold alphaS eps0
    exact hα
  exact hred hδ (min_le_left _ _) η hη P hΓ' hc₀.le hR hβ1 hβR hα' hdeg hκ
    (hD₀.trans hbase) hgap s hs

/-- Prepend 3Lin regularization to Theorem 1.3 using a certified regularizer. -/
theorem theorem_1_3_frontier_raw (E : Hardness.ThreeLin.Regular.ExpanderFamily)
    (hwriter : Turing.MultiTapeTM.ComputableInPolyTime (Hardness.ThreeLin.Regular.regOut E)
      Hardness.ThreeLin.rawEncoding.embedding bundledThreeLinEncoding.embedding) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∃ a b : ℝ, 0 < b ∧ ∃ hgap : b < a,
        (D : ℝ) / (C * Real.log D ^ 2) ≤ a / b ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ hεgap : (3 / 4 : ℝ) < 1 - ε,
          PromiseProblem.RPReducible Hardness.ThreeLin.rawEncoding.embedding
            bundledGraphEncoding.embedding (Hardness.ThreeLin.rawThreeLinGap ε (3 / 4) hεgap)
            (boundedDegreeISGap D a b hgap) := by
  open Hardness.ThreeLin in
  let s := regularizationSoundness E
  have hs : s < 1 := regularizationSoundness_lt_one E
  obtain ⟨C, hC, D₀, h⟩ := theorem_1_3_frontier
  refine ⟨C, hC, D₀, fun D hD => ?_⟩
  obtain ⟨a, b, hb, hgap, hr, hred⟩ := h D hD
  obtain ⟨ε₀, hε₀, middle, hY, hN, hrp⟩ := hred s hs
  let ε := min ε₀ ((1 - s) / 2)
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have hε₁ : ε ≤ ε₀ := min_le_left _ _
  have hsε : s < 1 - ε := by linarith [min_le_right ε₀ ((1 - s) / 2)]
  have hraw : (3 / 4 : ℝ) < 1 - ε := by
    have hsmall : (3 / 4 : ℝ) ≤ s :=
      (show (3 / 4 : ℝ) ≤ 24 / 25 by norm_num).trans (le_max_left _ _)
    exact hsmall.trans_lt hsε
  obtain ⟨f, hf, hy, hn⟩ := Hardness.ThreeLin.regularThreeLinGap_reduces E hε hsε hwriter
  have hdet : PromiseProblem.PolyTimeReducible Hardness.ThreeLin.rawEncoding.embedding
      bundledThreeLinEncoding.embedding (Hardness.ThreeLin.rawThreeLinGap ε (3 / 4) hraw)
      middle := by
    refine ⟨f, hf, ?_, ?_⟩
    · intro I hI
      rw [hY]
      obtain ⟨_, σ, hσ⟩ := hy hI
      exact ⟨σ, (by linarith : 1 - ε₀ ≤ 1 - ε).trans hσ⟩
    · intro I hI
      rw [hN]
      exact (hn hI).2
  exact ⟨a, b, hb, hgap, hr, ε, hε, hraw, hdet.trans_rpReducibleWithError hrp⟩

open Cslib.Logic.PL Hardness.ThreeLin in
/-- Theorem 1.3 gives randomized NP-hardness when supplied with a certified regularizer and
the exact-3Lin source hardness theorem. -/
theorem theorem_1_3_frontier_npHard_of_exactThreeLin
    (E : Regular.ExpanderFamily)
    (hwriter : Turing.MultiTapeTM.ComputableInPolyTime (Regular.regOut E)
      rawEncoding.embedding bundledThreeLinEncoding.embedding)
    (hparity : ∀ ε : ℝ, 0 < ε → (3 / 4 : ℝ) < 1 - ε →
      ∃ P : PromiseProblem (CSP Bool ℕ),
        PromiseProblem.NPHard (encCSP Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encNat) P ∧
        (∀ F ∈ P.yes, (∀ c ∈ F, c.scope.length = 3) ∧
          1 - ε ≤ 1 - F.unsatVal CSP.paritySem) ∧
        (∀ F ∈ P.no, (∀ c ∈ F, c.scope.length = 3) ∧
          1 - F.unsatVal CSP.paritySem ≤ 3 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∃ a b : ℝ, 0 < b ∧ ∃ hgap : b < a,
        (D : ℝ) / (C * Real.log D ^ 2) ≤ a / b ∧
        ∀ {α : Type} {enc : α ↪ List Bool} {L : Set α}, L ∈ NP enc →
          PromiseProblem.RPReducible enc bundledGraphEncoding.embedding
            (PromiseProblem.ofSet L) (boundedDegreeISGap D a b hgap) := by
  obtain ⟨C, hC, D₀, h⟩ := theorem_1_3_frontier_raw E hwriter
  refine ⟨C, hC, D₀, fun D hD => ?_⟩
  obtain ⟨a, b, hb, hgap, hr, ε, hε, hεgap, hrp⟩ := h D hD
  obtain ⟨P, hNP, hyes, hno⟩ := hparity ε hε hεgap
  have hraw := rawThreeLinGap_reduces hεgap P hyes hno
  refine ⟨a, b, hb, hgap, hr, ?_⟩
  intro α enc L hL
  exact ((hNP enc L hL).trans hraw).trans_rpReducibleWithError hrp

end Hardness.BhangaleKhot.Sparsify
