import Grassmann.BilinearForms.Fano.PolarizedIncidence

/-!
# Separation of polarized Fano profile branches

An affine-Walsh profile `a + β χ_v` is offset-dominated when `|a| ≥ 1 / 2` and `|β| ≤ η`, and
coefficient-dominated when `|β| ≥ 1 / 2` and `|a| ≤ η`. This file proves that profiles of
opposite kinds are at squared `L²` distance at least `2 (1 / 2 - η)²`, so two closer profiles
are of the same kind (and, if coefficient-dominated, have the same direction). It also refines
the classification of conditional profiles of a cross at a non-row-aligned incidence with
residual below `1 / 2`, bounding the smaller coefficient by the conditional residual
(`Cross.conditionalProfile_quantitative_branches_of_residual_lt_half`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- Exact squared distance between two affine-Walsh profiles using the same
nonzero direction. -/
theorem realL2DistanceSq_affineWalsh_same {q : ℕ}
    (v : NonzeroVector q) (a beta c delta : ℝ) :
    realL2DistanceSq
        (fun z : Fin q → F2 ↦ a + beta * f2Sign (dotProduct v.1 z))
        (fun z : Fin q → F2 ↦ c + delta * f2Sign (dotProduct v.1 z)) =
      (a - c) ^ 2 + (beta - delta) ^ 2 := by
  unfold realL2DistanceSq
  calc
    Probability.avg (fun z : Fin q → F2 ↦
        ((a + beta * f2Sign (dotProduct v.1 z)) -
          (c + delta * f2Sign (dotProduct v.1 z))) ^ 2) =
        Probability.avg (fun z : Fin q → F2 ↦
          (a - c) ^ 2 + (beta - delta) ^ 2 +
            (2 * (a - c) * (beta - delta)) *
              f2Sign (dotProduct v.1 z)) := by
      apply congrArg Probability.avg
      funext z
      nlinarith [f2Sign_sq (dotProduct v.1 z)]
    _ = (a - c) ^ 2 + (beta - delta) ^ 2 := by
      rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
      rw [avg_f2Sign_dotProduct_eq_zero v.1 v.2]
      ring

/-- For `0 ≤ η ≤ 1 / 2`, an offset-dominated profile `a + β χ_v` (`|a| ≥ 1 / 2`, `|β| ≤ η`)
and a coefficient-dominated profile `c + δ χ_w` (`|δ| ≥ 1 / 2`, `|c| ≤ η`) are at squared `L²`
distance at least `2 (1 / 2 - η)²`, whether or not `v = w`. -/
theorem two_mul_half_sub_sq_le_realL2DistanceSq_of_opposite_affineWalsh_branches
    {q : ℕ} (v w : NonzeroVector q) (eta a beta c delta : ℝ)
    (hetaNonneg : 0 ≤ eta) (hetaHalf : eta ≤ (1 : ℝ) / 2)
    (ha : (1 : ℝ) / 2 ≤ |a|) (hbeta : |beta| ≤ eta)
    (hc : |c| ≤ eta) (hdelta : (1 : ℝ) / 2 ≤ |delta|) :
    2 * ((1 : ℝ) / 2 - eta) ^ 2 ≤
      realL2DistanceSq
        (fun z : Fin q → F2 ↦ a + beta * f2Sign (dotProduct v.1 z))
        (fun z : Fin q → F2 ↦ c + delta * f2Sign (dotProduct w.1 z)) := by
  have hetaGap : 0 ≤ (1 : ℝ) / 2 - eta := by
    linarith
  have hac : (1 : ℝ) / 2 - eta ≤ |a - c| := by
    apply le_trans (show (1 : ℝ) / 2 - eta ≤ |a| - |c| by linarith)
    exact abs_sub_abs_le_abs_sub a c
  have hacSq : ((1 : ℝ) / 2 - eta) ^ 2 ≤ (a - c) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hac)
      (add_nonneg (abs_nonneg (a - c)) hetaGap), sq_abs (a - c)]
  by_cases hvw : v = w
  · subst w
    rw [realL2DistanceSq_affineWalsh_same]
    have hbetaDelta : (1 : ℝ) / 2 - eta ≤ |beta - delta| := by
      calc
        (1 : ℝ) / 2 - eta ≤ |delta| - |beta| := by
          linarith
        _ ≤ |delta - beta| := abs_sub_abs_le_abs_sub delta beta
        _ = |beta - delta| := by
          rw [abs_sub_comm]
    have hbetaDeltaSq :
        ((1 : ℝ) / 2 - eta) ^ 2 ≤ (beta - delta) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hbetaDelta)
        (add_nonneg (abs_nonneg (beta - delta)) hetaGap),
          sq_abs (beta - delta)]
    linarith
  · rw [realL2DistanceSq_affineWalsh_of_ne v w hvw]
    have hetaGapUpper : (1 : ℝ) / 2 - eta ≤ (1 : ℝ) / 2 := by
      linarith
    have hetaGapSq : ((1 : ℝ) / 2 - eta) ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hetaGapUpper)
        (add_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2) hetaGap)]
    have hdeltaSq : ((1 : ℝ) / 2) ^ 2 ≤ delta ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hdelta)
        (add_nonneg (abs_nonneg delta) (by norm_num : 0 ≤ (1 : ℝ) / 2)),
          sq_abs delta]
    nlinarith [sq_nonneg beta]

/-- Two polarized affine-Walsh profiles at squared `L²` distance below `2 (1 / 2 - η)²` are both
offset-dominated or both coefficient-dominated; in the second case their directions coincide,
by Walsh orthogonality. -/
theorem matching_affineWalsh_branch_of_realL2DistanceSq_lt
    {q : ℕ} (v w : NonzeroVector q) (eta a beta c delta : ℝ)
    (hetaNonneg : 0 ≤ eta) (hetaHalf : eta ≤ (1 : ℝ) / 2)
    (hfirst :
      ((1 : ℝ) / 2 ≤ |a| ∧ |beta| ≤ eta) ∨
        ((1 : ℝ) / 2 ≤ |beta| ∧ |a| ≤ eta))
    (hsecond :
      ((1 : ℝ) / 2 ≤ |c| ∧ |delta| ≤ eta) ∨
        ((1 : ℝ) / 2 ≤ |delta| ∧ |c| ≤ eta))
    (hclose : realL2DistanceSq
        (fun z : Fin q → F2 ↦ a + beta * f2Sign (dotProduct v.1 z))
        (fun z : Fin q → F2 ↦ c + delta * f2Sign (dotProduct w.1 z)) <
      2 * ((1 : ℝ) / 2 - eta) ^ 2) :
    (((1 : ℝ) / 2 ≤ |a| ∧ |beta| ≤ eta) ∧
        ((1 : ℝ) / 2 ≤ |c| ∧ |delta| ≤ eta)) ∨
      (((1 : ℝ) / 2 ≤ |beta| ∧ |a| ≤ eta) ∧
        ((1 : ℝ) / 2 ≤ |delta| ∧ |c| ≤ eta) ∧ v = w) := by
  rcases hfirst with hfirstOffset | hfirstCoefficient
  · rcases hsecond with hsecondOffset | hsecondCoefficient
    · exact Or.inl ⟨hfirstOffset, hsecondOffset⟩
    · exfalso
      have hseparated :=
        two_mul_half_sub_sq_le_realL2DistanceSq_of_opposite_affineWalsh_branches
          v w eta a beta c delta hetaNonneg hetaHalf
          hfirstOffset.1 hfirstOffset.2 hsecondCoefficient.2 hsecondCoefficient.1
      linarith
  · rcases hsecond with hsecondOffset | hsecondCoefficient
    · exfalso
      have hseparated :=
        two_mul_half_sub_sq_le_realL2DistanceSq_of_opposite_affineWalsh_branches
          w v eta c delta a beta hetaNonneg hetaHalf
          hsecondOffset.1 hsecondOffset.2 hfirstCoefficient.2 hfirstCoefficient.1
      rw [realL2DistanceSq_comm] at hseparated
      linarith
    · right
      refine ⟨hfirstCoefficient, hsecondCoefficient, ?_⟩
      apply affineWalsh_direction_eq_of_gap v w a beta c delta ((1 : ℝ) / 2)
        (by norm_num) hfirstCoefficient.1 hsecondCoefficient.1
      have hetaGapUpper : (1 : ℝ) / 2 - eta ≤ (1 : ℝ) / 2 := by
        linarith
      have hetaGapNonneg : 0 ≤ (1 : ℝ) / 2 - eta := by
        linarith
      have hthreshold :
          2 * ((1 : ℝ) / 2 - eta) ^ 2 ≤ 2 * ((1 : ℝ) / 2) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hetaGapUpper)
          (add_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2) hetaGapNonneg)]
      nlinarith

namespace Cross

/-- Every conditional profile of a sign-valued cross is pointwise bounded by
one in absolute value. -/
theorem abs_conditionalRowAverage_le_one {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) (z : Fin q → F2) :
    |conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z| ≤ 1 := by
  let T₀ : MatrixSpace p q :=
    Classical.choose (rowReadoutLinear_surjective (q := q) x.2 z)
  have hT₀ : rowReadout x.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) x.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout x.1 T = z} := ⟨T₀, hT₀⟩
  let : Nonempty {T : MatrixSpace p q // rowReadout x.1 T = z} := ⟨fiberPoint⟩
  unfold conditionalRowAverage
  calc
    |Probability.avg (fun T : {T : MatrixSpace p q // rowReadout x.1 T = z} ↦
        ((G T.1 : Sign) : ℝ))| ≤
        Probability.avg (fun T : {T : MatrixSpace p q // rowReadout x.1 T = z} ↦
          |((G T.1 : Sign) : ℝ)|) :=
      Probability.abs_avg_le_avg_abs _
    _ = Probability.avg (fun _ : {T : MatrixSpace p q // rowReadout x.1 T = z} ↦
        (1 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro T
      exact Sign.abs_coe (G T.1)
    _ = 1 := Probability.avg_const 1

/-- Quantitative classification of the conditional profile at a non-row-aligned incidence with
conditional residual below `1 / 2`: the profile is a constant `a` with `|a| ≥ 1 / 2`, or the
cross stores a column direction `v` and the profile is `a + β χ_v` with one coefficient at
least `1 / 2` in absolute value and the other bounded by the conditional residual. -/
theorem conditionalProfile_quantitative_branches_of_residual_lt_half
    {p q : ℕ} (G : Cross p q) (x : NonzeroVector p)
    (hnotAligned : G.rowDirection? ≠ some x)
    (hresidual : G.conditionalResidual x < (1 : ℝ) / 2) :
    (∃ a : ℝ,
      (∀ z : Fin q → F2,
        conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z = a) ∧
      (1 : ℝ) / 2 ≤ |a|) ∨
      ∃ v : NonzeroVector q, ∃ a beta : ℝ,
        G.columnDirection? = some v ∧
          (∀ z : Fin q → F2,
            conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
              a + beta * f2Sign (dotProduct v.1 z)) ∧
          (((1 : ℝ) / 2 ≤ |a| ∧ |beta| ≤ G.conditionalResidual x) ∨
            ((1 : ℝ) / 2 ≤ |beta| ∧ |a| ≤ G.conditionalResidual x)) := by
  rcases G.conditionalProfile_constant_or_polarizedAffine_of_residual_lt_half
      x hnotAligned hresidual with
    ⟨a, hprofile⟩ | ⟨v, a, beta, hdirection, hprofile, hgap⟩
  · left
    refine ⟨a, hprofile, ?_⟩
    have hresidualEq : G.conditionalResidual x = 1 - a ^ 2 := by
      rw [conditionalResidual_eq_one_sub_avg_sq]
      calc
        Probability.avg (fun z : Fin q → F2 ↦
            1 - conditionalRowAverage x.1
              (fun T ↦ ((G T : Sign) : ℝ)) z ^ 2) =
            Probability.avg (fun _ : Fin q → F2 ↦ 1 - a ^ 2) := by
          apply congrArg Probability.avg
          funext z
          rw [hprofile z]
        _ = 1 - a ^ 2 := Probability.avg_const _
    have haSq : (1 : ℝ) / 2 < a ^ 2 := by
      nlinarith
    by_contra haSmall
    have haLt : |a| < (1 : ℝ) / 2 := lt_of_not_ge haSmall
    have habsSqLt : |a| ^ 2 < ((1 : ℝ) / 2) ^ 2 := by
      nlinarith [abs_nonneg a]
    nlinarith [sq_abs a]
  · right
    refine ⟨v, a, beta, hdirection, hprofile, ?_⟩
    have hbounded : ∀ z : Fin q → F2,
        |a + beta * f2Sign (dotProduct v.1 z)| ≤ 1 := by
      intro z
      rw [← hprofile z]
      exact abs_conditionalRowAverage_le_one G x z
    have hdeficit : 1 - a ^ 2 - beta ^ 2 = G.conditionalResidual x := by
      rw [← avg_one_sub_sq_affineWalsh v a beta]
      calc
        Probability.avg (fun z : Fin q → F2 ↦
            1 - (a + beta * f2Sign (dotProduct v.1 z)) ^ 2) =
            Probability.avg (fun z : Fin q → F2 ↦
              1 - conditionalRowAverage x.1
                (fun T ↦ ((G T : Sign) : ℝ)) z ^ 2) := by
          apply congrArg Probability.avg
          funext z
          rw [hprofile z]
        _ = G.conditionalResidual x := by
          rw [conditionalResidual_eq_one_sub_avg_sq]
    rcases hgap with ha | hbeta
    · left
      refine ⟨ha, ?_⟩
      rw [← hdeficit]
      exact abs_coefficient_le_affineWalsh_deficit_of_offset_ge_half
        v a beta hbounded ha
    · right
      refine ⟨hbeta, ?_⟩
      rw [← hdeficit]
      exact abs_offset_le_affineWalsh_deficit_of_coefficient_ge_half
        v a beta hbounded hbeta

end Cross

end
end Grassmann.BilinearForms
