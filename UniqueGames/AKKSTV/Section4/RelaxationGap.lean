import UniqueGames.AKKSTV.Section2.LogarithmicRounding
import UniqueGames.AKKSTV.Section4.RelaxationConversion

/-!
# The one-round relaxation gap in AKKSTV Theorem 4.3

The one-round estimate behind Theorem 4.3 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi
(AKKSTV), *Unique Games on Expanding Constraint Graphs are Easy*: on a loopless regular instance
with spectral gap `λ` and optimum at most `1 − ε`, every vector family satisfying the local Gram
bound has defect at least `cλε / log(1/ε)` (`theorem_4_3_source_defect`).  The proof converts the
family with `lemma_4_2` and inverts the logarithmic rounding bound `theorem_2_4_logarithmic`
using `logarithmic_defect_inversion`, which never replaces a defect inside a logarithm.  The
resulting bound has `log(1/ε)` in the denominator, as in the statement of Theorem 4.3.  The
paper's proof of Theorem 4.3 instead prints a multiplied logarithm in its final line;
`UniqueGames/AKKSTV/ERRATA.md` E232 explains why that stronger bound does not follow.
-/

namespace UniqueGames.AKKSTV

noncomputable section

/-- For `0 < ε ≤ 1/2`, `log(1/ε) ≥ 1/2`. -/
theorem half_le_log_inv {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.log (1 / ε) := by
  have htwo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at htwo
  apply htwo.trans
  apply Real.log_le_log (by norm_num)
  apply (le_div_iff₀ hε).mpr
  linarith only [hhalf]

/-- Inversion of the logarithmic rounding bound: if `K, x > 0`, `0 < ε ≤ 1/2` and
`ε ≤ K x log(1/x)`, then `ε ≤ 2K(1 + 4K) x log(1/ε)`.  The proof splits
`log(1/x) = log(1/ε) + log(2K) + log(ε/(2Kx))` and bounds the last term by `log t ≤ t`. -/
theorem logarithmic_defect_inversion {K x ε : ℝ} (hK : 0 < K) (hx : 0 < x)
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hsource : ε ≤ K * x * Real.log (1 / x)) :
    ε ≤ 2 * K * (1 + 4 * K) * x * Real.log (1 / ε) := by
  have ha : 0 < ε / (2 * K) := by positivity
  have hsplit : Real.log (1 / x) =
      Real.log (1 / ε) + Real.log (2 * K) + Real.log ((ε / (2 * K)) / x) := by
    rw [Real.log_div one_ne_zero hx.ne', Real.log_div one_ne_zero hε.ne',
      Real.log_div ha.ne' hx.ne', Real.log_div hε.ne' (mul_ne_zero (by norm_num) hK.ne')]
    ring
  have hsmall := Real.log_le_self (show 0 ≤ (ε / (2 * K)) / x by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hK.le hx.le)
  have hcancel : K * x * ((ε / (2 * K)) / x) = ε / 2 := by field_simp
  rw [hcancel] at hscaled
  have hlog := half_le_log_inv hε hhalf
  have hlogK := Real.log_le_self (show 0 ≤ 2 * K by positivity)
  have hbound : Real.log (1 / ε) + Real.log (2 * K) ≤
      (1 + 4 * K) * Real.log (1 / ε) := by
    nlinarith only [hlog, hlogK, hK]
  have hmain := mul_le_mul_of_nonneg_left hbound (mul_nonneg hK.le hx.le)
  rw [hsplit] at hsource
  nlinarith only [hsource, hscaled, hmain]

universe u v w
open scoped BigOperators InnerProductSpace

/-- The one-round estimate for Theorem 4.3: there is a constant `c > 0` such that for every
loopless instance with uniform vertex marginals and scalar spectral gap `λ ∈ (0, 2]` whose
optimum is at most `1 − ε` (`0 < ε ≤ 1/2`), every vector family `b` with
`∑ᵢ ∑ⱼ |⟪b u i, b u j⟫| ≤ 1` at every vertex has weighted defect
`∑ₑ pₑ (1 − ∑ᵢ ⟪b_{u,i}, b_{v,π_e i}⟫)` at least `cλε / log(1/ε)`.  After conversion by
`lemma_4_2`, the cases of converted defect `0` (`theorem_2_4_zero_defect`) and of converted
defect above `λ/2` are handled separately from the rounding bound. -/
theorem theorem_4_3_source_defect :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} {Lab : Type v} {H : Type w}
        [Fintype V] [Fintype Lab] [DecidableEq V] [DecidableEq Lab]
        [Nonempty V] [Nonempty Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (U : UGInstance V Lab) (b : V → Lab → H) {lam ε : ℝ},
        (∀ u, (∑ i : Lab, ∑ j : Lab, |⟪b u i,b u j⟫_ℝ|) ≤ 1) →
        (∀ u, U.edges.p (u,u) = 0) →
        HasUniformVertexMarginals U → 0 < lam → lam ≤ 2 →
        HasScalarSpectralGap U lam → 0 < ε → ε ≤ 1 / 2 → U.opt ≤ 1 - ε →
        c * lam * ε / Real.log (1 / ε) ≤
          ∑ e : V × V, (U.edges.p e : ℝ) *
            (1 - ∑ i : Lab, ⟪b e.1 i,b e.2 (U.perm e.1 e.2 i)⟫_ℝ) := by
  obtain ⟨K, hK, hround⟩ := theorem_2_4_logarithmic.{u,v,0}
  let D := 4 * (K + 1) * (1 + 4 * K)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD4 : 4 ≤ D := by
    dsimp [D]
    nlinarith only [hK, sq_nonneg K]
  have hcoef : 4 * K * (1 + 4 * K) ≤ D := by
    dsimp [D]
    nlinarith only [hK]
  refine ⟨1 / D, by positivity, ?_⟩
  intro V Lab H _ _ _ _ _ _ _ _ U b lam ε hbudget hloop hreg hlam hlam2 hgap hε hhalf hopt
  let η := ∑ e : V × V, (U.edges.p e : ℝ) *
    (1 - ∑ i : Lab, ⟪b e.1 i,b e.2 (U.perm e.1 e.2 i)⟫_ℝ)
  obtain ⟨d, L, hconv⟩ := lemma_4_2 U b hbudget hloop
  change U.sdpDefect L ≤ 2 * η at hconv
  have hdnonneg := U.sdpDefect_nonneg L
  have heta : 0 ≤ η := by linarith only [hdnonneg, hconv]
  have hlog := half_le_log_inv hε hhalf
  have hlogpos : 0 < Real.log (1 / ε) := by linarith only [hlog]
  have hzero : U.sdpDefect L ≠ 0 := by
    intro hz
    obtain ⟨Λ, hΛ⟩ := theorem_2_4_zero_defect U L hreg hlam hgap hz
    have hv := U.value_le_opt Λ
    linarith only [hΛ, hv, hopt, hε]
  have hdpos : 0 < U.sdpDefect L := lt_of_le_of_ne hdnonneg (Ne.symm hzero)
  have hmain : lam * ε ≤ D * η * Real.log (1 / ε) := by
    by_cases hsmall : U.sdpDefect L ≤ lam / 2
    · obtain ⟨Λ, hΛ⟩ := hround U L hreg hlam hlam2 hgap hdpos hsmall
      have hv := U.value_le_opt Λ
      have hsource : ε ≤ K * (U.sdpDefect L / lam) * Real.log (lam / U.sdpDefect L) := by
        linarith only [hΛ, hv, hopt]
      have heq : 1 / (U.sdpDefect L / lam) = lam / U.sdpDefect L := by field_simp
      rw [← heq] at hsource
      have hi := logarithmic_defect_inversion hK (div_pos hdpos hlam) hε hhalf hsource
      have himul := mul_le_mul_of_nonneg_right hi hlam.le
      have hcancel :
          (2 * K * (1 + 4 * K) * (U.sdpDefect L / lam) * Real.log (1 / ε)) * lam =
          2 * K * (1 + 4 * K) * U.sdpDefect L * Real.log (1 / ε) := by field_simp
      rw [hcancel] at himul
      calc
        lam * ε = ε * lam := mul_comm _ _
        _ ≤ 2 * K * (1 + 4 * K) * U.sdpDefect L * Real.log (1 / ε) := himul
        _ ≤ 2 * K * (1 + 4 * K) * (2 * η) * Real.log (1 / ε) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hconv (by positivity)) hlogpos.le
        _ = (4 * K * (1 + 4 * K)) * η * Real.log (1 / ε) := by ring
        _ ≤ D * η * Real.log (1 / ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef heta) hlogpos.le
    · have hlameta : lam ≤ 4 * η := by linarith only [hsmall, hconv]
      have heplog : ε ≤ Real.log (1 / ε) := hhalf.trans hlog
      calc
        lam * ε ≤ lam * Real.log (1 / ε) := mul_le_mul_of_nonneg_left heplog hlam.le
        _ ≤ (4 * η) * Real.log (1 / ε) := mul_le_mul_of_nonneg_right hlameta hlogpos.le
        _ ≤ D * η * Real.log (1 / ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD4 heta) hlogpos.le
  change (1 / D) * lam * ε / Real.log (1 / ε) ≤ η
  apply (div_le_iff₀ hlogpos).mpr
  rw [show (1 / D) * lam * ε = (lam * ε) / D by ring]
  apply (div_le_iff₀ hD).mpr
  calc
    _ ≤ D * η * Real.log (1 / ε) := hmain
    _ = _ := by ring

end
end UniqueGames.AKKSTV
