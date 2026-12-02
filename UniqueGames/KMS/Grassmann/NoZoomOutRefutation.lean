import UniqueGames.KMS.Grassmann.NoZoomOut
import UniqueGames.DKKMS.AgreementTest.Counterexamples

/-!
# `MainHypothesisNoZoomOut` is false

This file proves `not_mainHypothesis_noZoomOut`: the single-valued-table statement
`MainHypothesisNoZoomOut` of `UniqueGames.KMS.Grassmann.NoZoomOut` is false.  The counterexample is
the coordinate hyperplane family with an arbitrary number `s` of extra ambient dimensions,
`UniqueGames.DKKMS.hyperplane_counterexample_of_extra_dimension`: at one fixed `ell` it gives, in
every large enough dimension, a table with agreement rate at least `1/1000` on which every global
linear function has agreement below the threshold `C`.  This does not refute the Khot–Minzer–Safra
Grassmann hypothesis `OuterPoints.GrassmannMain2`, which is about list assignments.
-/

noncomputable section

namespace UniqueGames.KMS

namespace NoZoomOut

open ConstantRegime Grassmann.Pseudorandom DKKMS
open scoped BigOperators
open Boolean Grassmann

universe u

/-- `MainHypothesisNoZoomOut` is false.  After `q` and the agreement threshold `C > 0` are chosen
(here for `δ = 1/1000`), the hyperplane family with extra dimensions gives a counterexample at one
fixed `ell` above every lower bound `ell₀`, in every dimension `n ≥ n₀`. -/
theorem not_mainHypothesis_noZoomOut : ¬ MainHypothesisNoZoomOut := by
  classical
  intro h
  obtain ⟨q, C, hCpos, hCle1, α, hα, ell₀, hmain⟩ :=
    h (1 / 1000) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ q * 16 / C)
  let ell := max (max (max q 6) ell₀) (2 * N)
  have hqle : q ≤ ell := by
    dsimp only [ell]
    omega
  have hell6 : 6 ≤ ell := by
    dsimp only [ell]
    omega
  have hell₀ : ell₀ ≤ ell := by
    exact le_trans (le_max_right (max q 6) ell₀)
      (le_max_left (max (max q 6) ell₀) (2 * N))
  have hNle : N ≤ ell / 2 := by
    have h2N : 2 * N ≤ ell := le_max_right _ _
    omega
  have hpow : (N : ℝ) ≤ 2 ^ (ell / 2) := by
    have h1 : (N : ℝ) ≤ 2 ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hNle)
  have hsmall : (2 : ℝ) ^ q * 16 / 2 ^ (ell / 2) < C := by
    have h2 : (2 : ℝ) ^ q * 16 < 2 ^ (ell / 2) * C := by
      have := hN.trans_le hpow
      rwa [div_lt_iff₀ hCpos] at this
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (ell / 2))]
    linarith
  obtain ⟨n₀, hgood⟩ := hmain ell hell₀
  let s := max n₀ (3 * ell)
  let n := 2 ^ (ell - 6) + (2 ^ (ell - 6) + s)
  have hn₀ : n₀ ≤ n := by
    dsimp only [n, s]
    have hs : n₀ ≤ max n₀ (3 * ell) := Nat.le_max_left _ _
    have hp : 0 ≤ 2 ^ (ell - 6) := Nat.zero_le _
    omega
  have h3ell : 3 * ell ≤ n := by
    dsimp only [n, s]
    have hs : 3 * ell ≤ max n₀ (3 * ell) := Nat.le_max_right _ _
    have hp : 0 ≤ 2 ^ (ell - 6) := Nat.zero_le _
    omega
  obtain ⟨F, hagr, hzoom⟩ :=
    DKKMS.hyperplane_counterexample_of_extra_dimension q ell s hqle hell6 (by
      simpa only [n] using h3ell)
  have hkey := hgood n hn₀ (Fin n → F2) (Module.finrank_fin_fun F2) F hagr
  have hfalse : ∀ Q : GrVertex q (Fin n → F2),
      ¬ ∃ g : (Fin n → F2) →ₗ[F2] F2,
        C ≤ Probability.avgOn (zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤)
          (agreesWith F ⟨⊤, globalRes g ⊤⟩) := by
    intro Q hQ
    obtain ⟨g, hg⟩ := hQ
    exact (not_le_of_gt hsmall) (hg.trans (hzoom Q g))
  have hzero : (Probability.avg fun Q : GrVertex q (Fin n → F2) =>
      if ∃ g : (Fin n → F2) →ₗ[F2] F2,
          C ≤ Probability.avgOn (zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤)
            (agreesWith F ⟨⊤, globalRes g ⊤⟩)
        then (1 : ℝ) else 0) = 0 := by
    rw [Probability.avg_eq_of_const (g := fun _ : GrVertex q (Fin n → F2) => (0 : ℝ))
      fun Q => ite_eq_right (hfalse Q)]
    simp [Probability.avg]
  have hαzero : α ell ≤ (0 : ℝ) := by
    refine hkey.trans (le_of_eq ?_)
    convert hzero using 2
    funext Q
    congr 1
  linarith [hα ell]

end NoZoomOut

end UniqueGames.KMS

end
