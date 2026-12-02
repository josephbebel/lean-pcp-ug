import UniqueGames.AKKSTV.Section3.ShiftInvariantEmbedding
import UniqueGames.AKKSTV.Section2.Lemma21

/-!
# The rounding consequence of AKKSTV Lemma 3.1

With the scalar spectral gap, the profile of Lemma 3.1 converts local correlation into global
correlation.  For a regular translation game with gap `λ` and a shift-invariant vector solution,
a labeling of value `1 − ε` gives `1 − 3η − 6(η + 2ε)/λ ≤ roundedValue L`
(`shiftInvariant_roundedValue_ge`), hence `1 − 24ε/λ` when `η ≤ ε` and `λ ≤ 2`
(`shiftInvariant_rounding`).
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V H : Type*} {k : ℕ} [Fintype V] [Nonempty V] [NeZero k]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bound in the paragraph following Lemma 3.1: for a regular translation game with scalar
spectral gap `λ > 0`, a shift-invariant solution `L` and a labeling of value `1 − ε`,
`1 − 3η − 6(η + 2ε)/λ ≤ roundedValue L`. -/
theorem shiftInvariant_roundedValue_ge (U : UGInstance V (ZMod k))
    (L : VectorLabeling V (ZMod k) H) (hshift : IsShiftInvariant L)
    (hgame : IsTranslationGame U) (hreg : HasUniformVertexMarginals U)
    {lam ε : ℝ} (hlam : 0 < lam) (hgap : HasScalarSpectralGap U lam)
    (Λ : V → ZMod k) (hvalue : U.value Λ = 1 - ε) :
    1 - 3 * U.sdpDefect L - 6 * (U.sdpDefect L + 2 * ε) / lam ≤
      U.roundedValue L := by
  classical
  obtain ⟨hrho, henergy⟩ := lemma_3_1 U L hshift hgame Λ hvalue
  let Z := shiftInvariantProfile L Λ
  obtain ⟨d, c, hc⟩ := exists_coords Z
  have hdist (u v : V) : sqd (c u) (c v) = ‖Z u - Z v‖ ^ 2 := by
    rw [sqd_eq, hc u u, hc u v, hc v v]
    simp only [real_inner_self_eq_norm_sq]
    exact (norm_sub_sq_real _ _).symm
  let A := (∑ u : V, ∑ v : V, ‖Z u - Z v‖ ^ 2) /
    ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))
  have hsum : (∑ u : V, ∑ v : V, L.rho u v) ≤
      (∑ u : V, ∑ v : V, ‖Z u - Z v‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun v _ => hrho u v
  have hglobal : globalRho L ≤ A / 2 := calc
    _ ≤ ((∑ u : V, ∑ v : V, ‖Z u - Z v‖ ^ 2) / 2) /
        ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = A / 2 := by dsimp [A]; ring
  have hprofile := hgap.coords c
  simp only [hdist] at hprofile
  change lam * A ≤ ∑ e : V × V, (U.edges.p e : ℝ) * ‖Z e.1 - Z e.2‖ ^ 2 at hprofile
  have hedge : (∑ e : V × V, (U.edges.p e : ℝ) * ‖Z e.1 - Z e.2‖ ^ 2) / 2 ≤
      U.sdpDefect L + 2 * ε := by
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
    exact henergy
  have hρ : globalRho L ≤ (U.sdpDefect L + 2 * ε) / lam := by
    apply (le_div_iff₀ hlam).mpr
    calc
      globalRho L * lam = lam * globalRho L := mul_comm _ _
      _ ≤ lam * (A / 2) := mul_le_mul_of_nonneg_left hglobal hlam.le
      _ = (lam * A) / 2 := by ring
      _ ≤ (∑ e : V × V, (U.edges.p e : ℝ) * ‖Z e.1 - Z e.2‖ ^ 2) / 2 :=
        div_le_div_of_nonneg_right hprofile (by norm_num)
      _ ≤ U.sdpDefect L + 2 * ε := hedge
  have hround := U.lemma_2_1_of_regular L hreg
  calc
    _ = 1 - 3 * U.sdpDefect L - 6 * ((U.sdpDefect L + 2 * ε) / lam) := by ring
    _ ≤ 1 - 3 * U.sdpDefect L - 6 * globalRho L := by linarith
    _ ≤ U.roundedValue L := hround


/-- The Γ-Max-2-Lin rounding guarantee following Lemma 3.1: if moreover `λ ≤ 2` and the defect
is at most `ε`, the rounding of `L` has expected value at least `1 − 24ε/λ`, and some labeling has
value at least `1 − 24ε/λ`. -/
theorem shiftInvariant_rounding (U : UGInstance V (ZMod k))
    (L : VectorLabeling V (ZMod k) H) (hshift : IsShiftInvariant L)
    (hgame : IsTranslationGame U) (hreg : HasUniformVertexMarginals U)
    {lam ε : ℝ} (hlam : 0 < lam) (hlamUpper : lam ≤ 2)
    (hgap : HasScalarSpectralGap U lam) (Λ : V → ZMod k)
    (hvalue : U.value Λ = 1 - ε) (hdefect : U.sdpDefect L ≤ ε) :
    (1 - 24 * ε / lam ≤ U.roundedValue L) ∧
      ∃ Λout : V → ZMod k, 1 - 24 * ε / lam ≤ U.value Λout := by
  have hraw := shiftInvariant_roundedValue_ge U L hshift hgame hreg hlam hgap Λ hvalue
  have heta := U.sdpDefect_nonneg L
  have hprod := mul_le_mul_of_nonneg_left hlamUpper heta
  have hnum : 3 * U.sdpDefect L * lam + 6 * (U.sdpDefect L + 2 * ε) ≤ 24 * ε := by
    nlinarith only [hprod, hdefect]
  have hdiv := div_le_div_of_nonneg_right hnum hlam.le
  have heq : (3 * U.sdpDefect L * lam + 6 * (U.sdpDefect L + 2 * ε)) / lam =
      3 * U.sdpDefect L + 6 * (U.sdpDefect L + 2 * ε) / lam := by
    simp [add_div, hlam.ne']
  rw [heq] at hdiv
  have hsimple : 1 - 24 * ε / lam ≤ U.roundedValue L := by
    linarith only [hraw, hdiv]
  obtain ⟨Λout, hout⟩ := U.exists_labeling_ge_roundedValue L
  exact ⟨hsimple, Λout, hsimple.trans hout⟩

end
end UniqueGames.AKKSTV
