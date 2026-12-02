import Slice.FKN.Spectrum.ExpansionBound
import Slice.FKN.Spectrum.HigherDegreeGap

/-!
# Quantitative multislice edge-expansion stability

The excess above the sharp expansion bound controls the squared distance
to the affine coordinate functions. The multislice FKN theorem then
bounds the symmetric difference from a dictator family.
-/

noncomputable section

open scoped BigOperators

namespace Slice.FKN

theorem degreeOneResidualSq_le_transpositionExcess {n c : ℕ} {κ : Fin c → ℕ}
    (hn : 2 ≤ n) (hsum : ∑ i, κ i = n) (hpos : ∀ i, 0 < κ i)
    (f : Multislice n c κ → ℝ) (hf : Probability.avg f = 0) :
    ((n : ℝ) - 2) * degreeOneResidualSq n c κ f ≤
      ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        Probability.avg (fun u => f u * (f u - transpositionAverage f u)) -
      (n : ℝ) * Probability.avg (fun u => f u ^ 2) := by
  let g := degreeOneProjection n c κ f
  let r := f - g
  have hr : WithLp.toLp 2 r ∈ (affineCoordinateSpan κ)ᗮ := by
    rw [affineCoordinateSpan_eq_degreeOneSubspace]
    exact (degreeOneSubspace n c κ).sub_starProjection_mem_orthogonal (WithLp.toLp 2 f)
  have hmeanr : Probability.avg r = 0 := by
    unfold Probability.avg
    rw [(mem_affineCoordinateSpan_orthogonal_iff r).1 hr |>.1, zero_div]
  have hmeang : Probability.avg g = 0 := by
    have h := Probability.avg_sub f g
    change Probability.avg r = _ at h
    rw [hmeanr, hf, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  have heig : transpositionAverage g =
      fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * g u := by
    have h := transpositionAverage_degreeOne hn hsum hpos (isDegreeOne_degreeOneProjection n c κ f)
    change transpositionAverage g = (fun u => Probability.avg g +
      ((n : ℝ) - 3) / ((n : ℝ) - 1) * (g u - Probability.avg g)) at h
    simpa only [hmeang, zero_add, sub_zero] using h
  have horth : ∑ u, g u * r u = 0 := by
    have hg : WithLp.toLp 2 g ∈ affineCoordinateSpan κ := by
      rw [affineCoordinateSpan_eq_degreeOneSubspace]
      exact isDegreeOne_degreeOneProjection n c κ f
    have h := (Submodule.mem_orthogonal' _ _).1 hr _ hg
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h
  have hsplit : g + r = f := by simp [r]
  have henergy := transpositionDirichletSum_add_of_eigen_orthogonal hn hsum g r _ heig horth
  rw [hsplit, transpositionDirichletSum_eq_second hn g heig] at henergy
  have hsq : (∑ u, f u ^ 2) = (∑ u, g u ^ 2) + ∑ u, r u ^ 2 := by
    rw [← hsplit, show (∑ u, (g + r) u ^ 2) = ∑ u, (g u + r u) ^ 2 from rfl]
    exact sum_sq_add_of_sum_mul_eq_zero g r horth
  have hgap := mul_sum_sq_le_transpositionDirichletSum_of_affine_orthogonal n κ hn hsum r hr
  have hexcess : ((n : ℝ) - 2) * ∑ u, r u ^ 2 ≤
      transpositionDirichletSum f - (n : ℝ) * ∑ u, f u ^ 2 := by
    rw [henergy, hsq]
    linarith
  rw [transpositionDirichletSum_eq_inner hn] at hexcess
  have hnorm := div_le_div_of_nonneg_right hexcess
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Multislice n c κ)))
  simpa only [degreeOneResidualSq, Probability.avg, sub_div, mul_div_assoc, r, g, Pi.sub_apply]
    using hnorm

/-- The degree-one residual estimate in the stability part of Lemma 4.3. -/
theorem edge_isoperimetric_degreeOne_residual_bound
    (n c : ℕ) (κ : Fin c → ℕ) (hn : 4 ≤ n)
    (ρ : ℝ) (hρ : 0 < ρ) (hsum : ∑ i : Fin c, κ i = n)
    (hbal : IsBalanced n c κ ρ) (A : Finset (Multislice n c κ)) (hA : A.Nonempty)
    (ε : ℝ) (hε : 0 < ε)
    (hnear : expansion A ≤ (1 + ε) * (2 * (1 - vol A) / ((n : ℝ) - 1))) :
    degreeOneResidualSq n c κ (fun u => if u ∈ A then (1 : ℝ) else 0) ≤
      2 * vol A * (1 - vol A) * ε := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ i, 0 < κ i := by
    intro i
    exact_mod_cast (mul_pos hρ (by linarith : (0 : ℝ) < n)).trans_le (hbal i)
  let F : Multislice n c κ → ℝ := fun u => if u ∈ A then 1 else 0
  let f : Multislice n c κ → ℝ := fun u => F u - vol A
  let q := vol A * (1 - vol A)
  obtain ⟨hf, hvar, hinner⟩ := centeredIndicator_average_identities (by omega) hsum A hA
  have hvar' : Probability.avg (fun u => f u ^ 2) = q := hvar
  have hinner' : Probability.avg (fun u => f u * (f u - transpositionAverage f u)) =
      vol A * expansion A := hinner
  have hq : 0 ≤ q := hvar' ▸ Probability.avg_nonneg (fun u => sq_nonneg (f u))
  have hvol : 0 ≤ vol A := by unfold vol; positivity
  have hres := degreeOneResidualSq_le_transpositionExcess (by omega) hsum hpos f hf
  rw [hvar', hinner'] at hres
  have hscale : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hgap : ((n : ℝ) - 2) * degreeOneResidualSq n c κ f ≤ (n : ℝ) * q * ε := by
    calc
      _ ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (vol A * ((1 + ε) * (2 * (1 - vol A) / ((n : ℝ) - 1)))) - (n : ℝ) * q :=
        hres.trans (sub_le_sub_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnear hvol) hscale) _)
      _ = _ := by
        dsimp [q]
        field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
        ring
  let ell : Multislice n c κ → ℝ := fun u => degreeOneProjection n c κ f u + vol A
  have hell : IsDegreeOne ell :=
    (isDegreeOne_degreeOneProjection n c κ f).add (isPolyDegreeOne_const (vol A))
  have happ := degreeOneResidualSq_le n c κ F ell hell
  have hdist : (fun u => (F u - ell u) ^ 2) =
      (fun u => (f u - degreeOneProjection n c κ f u) ^ 2) := by
    funext u
    dsimp [ell, f]
    ring
  rw [hdist, ← degreeOneResidualSq] at happ
  apply happ.trans
  rw [show 2 * vol A * (1 - vol A) * ε = 2 * q * ε by dsimp [q]; ring]
  apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ) - 2 by linarith)).1
  exact hgap.trans (by nlinarith [mul_nonneg hq hε.le])

/-- **Lemma 4.3, stability.** For `c ≥ 2` colours and `ρ > 0` there are `N` and `K > 0` such that
for every `ρ`-balanced multislice with `n ≥ N` and every `A` with
`Φ(A) ≤ (1 + ε) · 2(1 - vol A)/(n - 1)` (`ε > 0`), some dictator family `A_{j,S}` satisfies
`|A △ A_{j,S}| / |U_κ| ≤ K · vol A · (1 - vol A) · ε`. The proof combines
`edge_isoperimetric_degreeOne_residual_bound` with the multislice FKN theorem `fkn_multislice`.
The paper also covers small `n` by a compactness argument; here they are excluded by the
threshold `N`. -/
theorem edge_isoperimetric_stability (c : ℕ) (hc : 2 ≤ c) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧
      ∀ (n : ℕ) (κ : Fin c → ℕ), N ≤ n → IsBalanced n c κ ρ →
        (∑ i : Fin c, κ i = n) →
        ∀ (A : Finset (Multislice n c κ)) (ε : ℝ), 0 < ε →
          expansion A ≤ (1 + ε) * (2 * (1 - vol A) / ((n : ℝ) - 1)) →
          ∃ (j : Fin n) (S : Finset (Fin c)),
            (((A \ dictatorSet j S) ∪ (dictatorSet j S \ A)).card : ℝ)
                / (Fintype.card (Multislice n c κ) : ℝ)
              ≤ K * vol A * (1 - vol A) * ε := by
  classical
  obtain ⟨Nf, Kf, hKf, hfkn⟩ := fkn_multislice c hc ρ hρ
  obtain ⟨Nρ, hNρ⟩ := exists_nat_ge (2 / ρ)
  let N : ℕ := max (max Nf Nρ) 4
  let K : ℝ := 8 + 2 * Kf
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨N, K, hKpos, ?_⟩
  intro n κ hn hbal hsum A ε hε hnear
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hn4 : 4 ≤ n := by
    dsimp [N] at hn
    exact le_trans (Nat.le_max_right _ _) hn
  have hnρ : Nρ ≤ n := by
    apply le_trans (Nat.le_max_right Nf Nρ)
    exact le_trans (Nat.le_max_left _ _) hn
  have hnF : Nf ≤ n := by
    apply le_trans (Nat.le_max_left Nf Nρ)
    exact le_trans (Nat.le_max_left _ _) hn
  have hκ2 : ∀ i, 2 ≤ κ i := by
    intro i
    have hρn : (2 : ℝ) ≤ ρ * (n : ℝ) := by
      have hNρ' : (2 : ℝ) / ρ ≤ (n : ℝ) := by
        exact le_trans hNρ (by exact_mod_cast hnρ)
      have hm := mul_le_mul_of_nonneg_left hNρ' (le_of_lt hρ)
      have hρne : ρ ≠ 0 := ne_of_gt hρ
      field_simp [hρne] at hm
      exact hm
    have hi := hbal i
    have hik : (2 : ℝ) ≤ (κ i : ℝ) := le_trans hρn hi
    exact_mod_cast hik
  by_cases hA : A.Nonempty
  · have hδnear := edge_isoperimetric_degreeOne_residual_bound n c κ hn4 ρ hρ
      hsum hbal A hA ε hε hnear
    let F : Multislice n c κ → ℝ := fun u => if u ∈ A then (1 : ℝ) else 0
    have hFbool : IsBooleanFun F := by
      intro u
      by_cases hu : u ∈ A <;> simp [F, hu]
    have hsqavg : Probability.avg (fun u => (F u - vol A) ^ 2) = vol A * (1 - vol A) :=
      (centeredIndicator_average_identities (by omega) hsum A hA).2.1
    have hδq : degreeOneResidualSq n c κ F ≤ vol A * (1 - vol A) := by
      rw [← hsqavg]
      exact degreeOneResidualSq_le n c κ F (fun _ => vol A) (isPolyDegreeOne_const (vol A))
    have hδnear' : degreeOneResidualSq n c κ F ≤ 2 * vol A * (1 - vol A) * ε := hδnear
    obtain ⟨g, hg, hgd⟩ := (hfkn n κ hnF hsum hbal).2 F
      (degreeOneResidualSq n c κ F) hFbool rfl
    have hδnonneg : 0 ≤ degreeOneResidualSq n c κ F := by
      rw [degreeOneResidualSq]
      exact Probability.avg_nonneg (fun u => sq_nonneg _)
    have hq_nonneg : 0 ≤ vol A * (1 - vol A) := hδnonneg.trans hδq
    have hq_le_one : vol A * (1 - vol A) ≤ 1 := by
      nlinarith [sq_nonneg (vol A - 1 / 2)]
    have hδsq : (degreeOneResidualSq n c κ F) ^ 2 ≤
        2 * vol A * (1 - vol A) * ε := by
      have hqε : 0 ≤ vol A * (1 - vol A) * ε :=
        mul_nonneg hq_nonneg (le_of_lt hε)
      have hmul1 := mul_le_mul_of_nonneg_right hδnear' hδnonneg
      have hmul2 := mul_le_mul_of_nonneg_left hδq hqε
      nlinarith
    have hbound : Probability.avg (fun u => (F u - g u) ^ 2) ≤
        K * vol A * (1 - vol A) * ε := by
      have hKnonneg : 0 ≤ Kf := le_of_lt hKf
      have hfirst : 4 * degreeOneResidualSq n c κ F ≤
          8 * vol A * (1 - vol A) * ε := by nlinarith [hδnear']
      have hsecond : Kf * (degreeOneResidualSq n c κ F)^2 ≤
          2 * Kf * vol A * (1 - vol A) * ε := by
        have hmul := mul_le_mul_of_nonneg_left hδsq hKnonneg
        nlinarith [hmul]
      dsimp [K]
      nlinarith [hgd, hfirst, hsecond]
    have hgddeg : IsDegreeOne g := isDegreeOne_of_isBooleanDictator hg
    obtain ⟨j, S, hgpoint⟩ := boolean_degree_one_fkn_dictator
      (hm := by omega) hsum hκ2 g hgddeg hg.2
    let D : Finset (Multislice n c κ) := dictatorSet j S
    let B : Finset (Multislice n c κ) := (A \ D) ∪ (D \ A)
    have havg_mis : Probability.avg (fun u => (F u - g u) ^ 2) =
        (B.card : ℝ) / (Fintype.card (Multislice n c κ) : ℝ) := by
      rw [show Probability.avg (fun u => (F u - g u) ^ 2) =
          Probability.avg (fun u => if u ∈ B then (1 : ℝ) else 0) by
        apply Probability.avg_eq_of_const
        intro u
        have hgD : g u = if u ∈ D then (1 : ℝ) else 0 := by
          simpa [D, dictatorSet] using hgpoint u
        by_cases huA : u ∈ A <;> by_cases huD : u ∈ D <;>
          simp [F, B, huA, huD, hgD]]
      exact Probability.avg_indicator_finset B
    refine ⟨j, S, ?_⟩
    have hcardbound : (B.card : ℝ) /
        (Fintype.card (Multislice n c κ) : ℝ) ≤
        K * vol A * (1 - vol A) * ε := by
      rw [← havg_mis]
      exact hbound
    simpa [B, D] using hcardbound
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    let j : Fin n := ⟨0, by omega⟩
    refine ⟨j, ∅, ?_⟩
    simp [hA0, vol, dictatorSet]

end Slice.FKN
