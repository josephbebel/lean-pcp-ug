import PCP.Dinur.Powering.SecondMomentDefs
import PCP.Dinur.Powering.SpectralBridge
import PCP.Dinur.Amplification.Numerics
import PCP.Dinur.Amplification.MomentBounds

/-!
# Second moment for powering in the occurrence model: Proposition 6.5 and the geometric tail

This file bounds the second moment of the hit count in the occurrence-walk model of powering
(`PCP.Dinur.Powering.Multiset`), following §6.2 of I. Dinur, *The PCP theorem by gap
amplification* (Lemma 6.3, Eq. (11), Proposition 6.5). It combines the second-moment identities
of `PCP.Dinur.Powering.SecondMomentDefs` with the decay of the component orthogonal to the
constant vector under a spectral-gap witness (`PCP.Dinur.Powering.SpectralBridge`). The result
has the form of the second-moment hypothesis `hEN2` of `UNSAT_power_ge_amplified_of_moments`.

It is the analogue, for the plain `d`-regular walk operator `normalizedAdj G d`, of the
second-moment argument for the lazy walk in `PCP.Dinur.SelfLoop.MomentBounds` /
`PCP.Dinur.SelfLoop.CrossTerm`; here the spectral decay base is `lam/d`.

## Main results

* `stationary_value_occ`: the stationary component of the quadratic form for `E[ZᵢZⱼ]` is
  `ρ²·d²·|V|` (`ρ := G.unsatFracOn σ`).
* `perp_cap_occ`: by Cauchy–Schwarz and the witness decay, the orthogonal component is at most
  `‖genVec left‖·(lam/d)^k·‖perpVec f‖`.
* `expectZiZjOcc_le_prop65`: Proposition 6.5, `E[ZᵢZⱼ] ≤ ρ·(ρ + (lam/d)^{j-i-1})`.
* `expectZcountSqOcc_le` and its corollary for `Ncount`, `expectNcountSqOcc_le_hEN2`: summing the
  diagonal and the geometric tail gives `E[Z²] ≤ c₂·√t·ρ` when `ρ ≤ 1/t` and `t ≥ 4`, with
  `c₂ = 6 + 4/(1 - lam/d)`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators RealInnerProductSpace
open Matrix

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The stationary value -/

omit [Fintype S] in
/-- **Stationary value.** The stationary component of the quadratic form for the occurrence
second moment is `ρ²·d²·|V|` (`ρ := G.unsatFracOn σ`): `M^k` fixes
`statOf fKernelWeightOcc σ • 𝟙` (the `d`-regular walk operator is stationary on constants), and
`statOf fKernelWeightOcc · ∑ leftKernelWeightOcc = (ρd)·(ρd|V|) = ρ²d²|V|`. -/
theorem stationary_value_occ (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (hd : 0 < d) [Nonempty V] (k : ℕ) :
    ⟪genVec (leftKernelWeightOcc G hreg σ),
        ((normalizedAdj G d) ^ k)
          (statOf (fKernelWeightOcc G hreg σ) •
            indicatorVec (Finset.univ : Finset V))⟫ =
      G.unsatFracOn σ ^ 2 * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [inner_indicatorVec_normalizedAdj_pow_smul_allOnes_general G d hd
    (isRegularWithLoops_of_isRegular hreg) k _ _]
  rw [PoweringData.inner_genVec_allOnes, sum_leftKernelWeightOcc_eq_unsatFracOn G hreg σ hd]
  have hVne : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [statOf, sum_fKernelWeightOcc_eq_unsatFracOn G hreg σ hd]
  field_simp

/-! ## The perpendicular Cauchy–Schwarz cap -/

omit [Fintype S] in
/-- **Bound on the orthogonal component.** The orthogonal component of the quadratic form decays
at the rate of the witness `W`:

  `⟪genVec leftKernelWeightOcc σ, M^k (perpVec fKernelWeightOcc σ)⟫
     ≤ ‖genVec leftKernelWeightOcc σ‖ · (lam/d)^k · ‖perpVec fKernelWeightOcc σ‖`.

The proof is Cauchy–Schwarz (`real_inner_le_norm`) and `perp_decay_of_witness`
(`perpVec ⟂ 𝟙`). -/
theorem perp_cap_occ (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    {lam : ℝ} (W : SignedSpectralGapWitness G d lam) (σ : Assignment V S) (k : ℕ) :
    ⟪genVec (leftKernelWeightOcc G hreg σ),
        ((normalizedAdj G d) ^ k) (perpVec (fKernelWeightOcc G hreg σ))⟫ ≤
      ‖genVec (leftKernelWeightOcc G hreg σ)‖ *
        (lam / d) ^ k * ‖perpVec (fKernelWeightOcc G hreg σ)‖ := by
  have hcs : ⟪genVec (leftKernelWeightOcc G hreg σ),
      ((normalizedAdj G d) ^ k) (perpVec (fKernelWeightOcc G hreg σ))⟫ ≤
      ‖genVec (leftKernelWeightOcc G hreg σ)‖ *
        ‖((normalizedAdj G d) ^ k) (perpVec (fKernelWeightOcc G hreg σ))‖ :=
    real_inner_le_norm _ _
  have hperp : ⟪indicatorVec (Finset.univ : Finset V),
      perpVec (fKernelWeightOcc G hreg σ)⟫ = 0 := by
    rw [real_inner_comm]; exact inner_perpVec_allOnes_eq_zero _
  have hdecay := perp_decay_of_witness W (perpVec (fKernelWeightOcc G hreg σ)) hperp k
  refine le_trans hcs ?_
  have hnn : (0 : ℝ) ≤ ‖genVec (leftKernelWeightOcc G hreg σ)‖ := norm_nonneg _
  have hstep := mul_le_mul_of_nonneg_left hdecay hnn
  refine le_trans hstep ?_
  rw [← mul_assoc]

/-! ## Proposition 6.5: the bound on each cross term -/

omit [Fintype S] in
/-- **Proposition 6.5 of Dinur (occurrence model).** For window indices `1 ≤ i < j ≤ t` (with
`2 ≤ t`),

  `E[ZᵢZⱼ] ≤ ρ · (ρ + (lam/d)^{j-i-1})`,   `ρ := G.unsatFracOn σ`.

The quadratic form of `expectZiZjOcc_eq_pow_inner` is split along
`genVec fKernelWeightOcc = statOf • 𝟙 + perpVec`; the stationary part is `ρ²d²|V|`
(`stationary_value_occ`) and the orthogonal part is bounded by `perp_cap_occ` and
`mul_le_of_sq_le` with the two norm bounds `ρd²|V|` of `PCP.Dinur.Powering.SecondMomentDefs`;
the normalization `d^{t-2}·d²·|V|/|walkSpace| = 1` finishes the proof. -/
theorem expectZiZjOcc_le_prop65 (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (σ : Assignment V S) (hd : 0 < d) [Nonempty V]
    (i j t : ℕ) (hpos : 0 < i) (hij : i < j) (hjle : j ≤ t) (ht : 2 ≤ t) :
    expectZiZjOcc G hreg t σ i j ≤
      G.unsatFracOn σ * (G.unsatFracOn σ + (lam / d) ^ (j - i - 1)) := by
  classical
  rw [expectZiZjOcc_eq_pow_inner G hreg t σ i j hd hpos hij hjle ht]
  set ρ := G.unsatFracOn σ with hρ
  set k := j - i - 1 with hkdef
  set r := lam / (d : ℝ) with hr
  set Bnorm := ρ * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) with hBnorm
  rw [genVec_eq_meanVec_add_perpVec (fKernelWeightOcc G hreg σ)]
  rw [map_add, inner_add_right]
  rw [show meanVec (fKernelWeightOcc G hreg σ) =
      statOf (fKernelWeightOcc G hreg σ) • indicatorVec (Finset.univ : Finset V) from rfl]
  rw [stationary_value_occ G hreg σ hd k]
  set pre := (d : ℝ) ^ (t - 2) with hpre
  set wcard := ((walkSpace G hreg t).card : ℝ) with hwcard
  set perpInner := ⟪genVec (leftKernelWeightOcc G hreg σ),
      ((normalizedAdj G d) ^ k) (perpVec (fKernelWeightOcc G hreg σ))⟫ with hperpInner
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hρ0 : 0 ≤ ρ := G.unsatFracOn_nonneg σ
  have hwc : wcard = (Fintype.card V : ℝ) * (d : ℝ) ^ t := by
    rw [hwcard, walkSpace_card G hreg t]; push_cast; ring
  have hwcpos : 0 < wcard := by rw [hwc]; positivity
  have hpre2 : pre * (d : ℝ) ^ 2 = (d : ℝ) ^ t := by
    rw [hpre, ← pow_add]; congr 1; omega
  have hrnn : (0 : ℝ) ≤ r := by rw [hr]; exact div_nonneg W.lam_nonneg (le_of_lt hdR)
  have hprenn : 0 ≤ pre := by rw [hpre]; positivity
  have hperp_le : perpInner ≤ Bnorm * r ^ k := by
    have hcap := perp_cap_occ G hreg W σ k
    rw [← hperpInner, ← hr] at hcap
    refine le_trans hcap ?_
    have hpownn : (0 : ℝ) ≤ r ^ k := pow_nonneg hrnn k
    have hnormprod : ‖genVec (leftKernelWeightOcc G hreg σ)‖ *
        ‖perpVec (fKernelWeightOcc G hreg σ)‖ ≤ Bnorm := by
      refine PoweringData.mul_le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_
      · rw [hBnorm]; positivity
      · rw [hBnorm]; exact norm_sq_genVec_leftKernelWeightOcc_le G hreg σ hd
      · rw [hBnorm]; exact norm_sq_perpVec_fKernelWeightOcc_le G hreg σ hd
    calc ‖genVec (leftKernelWeightOcc G hreg σ)‖ * r ^ k *
          ‖perpVec (fKernelWeightOcc G hreg σ)‖
        = (‖genVec (leftKernelWeightOcc G hreg σ)‖ *
            ‖perpVec (fKernelWeightOcc G hreg σ)‖) * r ^ k := by ring
      _ ≤ Bnorm * r ^ k := mul_le_mul_of_nonneg_right hnormprod hpownn
  rw [div_mul_eq_mul_div, div_le_iff₀ hwcpos]
  have hnum : pre * (ρ ^ 2 * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) + perpInner) ≤
      pre * (ρ ^ 2 * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) + Bnorm * r ^ k) := by
    apply mul_le_mul_of_nonneg_left _ hprenn
    linarith [hperp_le]
  refine le_trans hnum ?_
  rw [hBnorm, hwc]
  have hfactor : pre * (ρ ^ 2 * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) +
        ρ * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) * r ^ k) =
      (ρ * (ρ + r ^ k)) *
        ((pre * (d : ℝ) ^ 2) * (Fintype.card V : ℝ)) := by ring
  rw [hfactor, hpre2]
  apply le_of_eq
  ring

/-! ## Both orderings, the diagonal, and the geometric-tail sum -/

omit [Fintype S] in
/-- The per-pair second moment is symmetric in its two indices (the pointwise
product `ZiOn·ZjOn` is symmetric). -/
theorem expectZiZjOcc_symm (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (t : ℕ) (σ : Assignment V S) (i j : ℕ) :
    expectZiZjOcc G hreg t σ i j = expectZiZjOcc G hreg t σ j i := by
  unfold expectZiZjOcc
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

omit [Fintype S] in
/-- **The diagonal `i = j` collapses to the first moment.**  `ZiOn` is `{0,1}`, so
`ZiOn·ZiOn = ZiOn`, whence `E[ZᵢZᵢ] = E[Zᵢ]`. -/
theorem expectZiiOcc_eq_expectZiOcc (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (i : ℕ) :
    expectZiZjOcc G hreg t σ i i = expectZiOcc G hreg t σ i := by
  unfold expectZiZjOcc expectZiOcc
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ZiOn]
  split <;> norm_num

omit [Fintype S] in
/-- **Proposition 6.5 for distinct window indices.** For `t ≥ 4` and distinct middle-window
indices `i ∈ mw`, `j ∈ mw.erase i`, `E[ZᵢZⱼ] ≤ ρ·(ρ + (lam/d)^{|j-i|-1})`. For `i < j` this is
`expectZiZjOcc_le_prop65`; for `i > j` it follows by symmetry (`expectZiZjOcc_symm`). -/
theorem expectZiZjOcc_le_window (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (σ : Assignment V S) (hd : 0 < d) [Nonempty V] (t : ℕ) (ht4 : 4 ≤ t) (i j : ℕ)
    (hi : i ∈ PoweringData.middleWindow t)
    (hj : j ∈ (PoweringData.middleWindow t).erase i) :
    expectZiZjOcc G hreg t σ i j ≤
      G.unsatFracOn σ *
        (G.unsatFracOn σ + (lam / d) ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  have hjmem : j ∈ PoweringData.middleWindow t := Finset.mem_of_mem_erase hj
  have h2i : 2 ≤ i := PoweringData.two_le_of_four_le_window ht4 hi
  have h2j : 2 ≤ j := PoweringData.two_le_of_four_le_window ht4 hjmem
  have hit : i ≤ t := (PoweringData.mem_middleWindow.mp hi).1
  have hjt : j ≤ t := (PoweringData.mem_middleWindow.mp hjmem).1
  rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
  · have hexp : Int.natAbs ((j : ℤ) - (i : ℤ)) - 1 = j - i - 1 := by
      have : ((j : ℤ) - (i : ℤ)).natAbs = j - i := by omega
      rw [this]
    rw [hexp]
    exact expectZiZjOcc_le_prop65 G hreg W σ hd i j t (by omega) hlt hjt (by omega)
  · rw [expectZiZjOcc_symm G hreg t σ i j]
    have hexp : Int.natAbs ((j : ℤ) - (i : ℤ)) - 1 = i - j - 1 := by
      have : ((j : ℤ) - (i : ℤ)).natAbs = i - j := by omega
      rw [this]
    rw [hexp]
    exact expectZiZjOcc_le_prop65 G hreg W σ hd j i t (by omega) hgt hit (by omega)

/-- **Off-diagonal geometric-tail sum.** For any real family `f` with
`f i j ≤ rho·(rho + r^{|j-i|-1})` for distinct middle-window indices, where `rho ≥ 0` and
`0 ≤ r < 1`, the off-diagonal sum is at most `|I|²·rho² + |I|·rho·(2/(1-r))`. This is
`PoweringData.offdiag_sum_le_of` stated for an arbitrary family `f` instead of one indexed by a
`PoweringData`; the proof is the same (reindexing and `PoweringData.erase_geom_tail_le`). -/
theorem offdiag_sum_le_occ (t : ℕ) (f : ℕ → ℕ → ℝ) (rho r : ℝ)
    (hrho : 0 ≤ rho) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcross : ∀ i ∈ PoweringData.middleWindow t,
      ∀ j ∈ (PoweringData.middleWindow t).erase i,
        f i j ≤ rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) :
    (∑ i ∈ PoweringData.middleWindow t,
        ∑ j ∈ (PoweringData.middleWindow t).erase i, f i j) ≤
      ((PoweringData.middleWindow t).card : ℝ) ^ 2 * rho ^ 2 +
        ((PoweringData.middleWindow t).card : ℝ) * rho * (2 / (1 - r)) := by
  classical
  set I := PoweringData.middleWindow t with hI
  have hstep1 : (∑ i ∈ I, ∑ j ∈ I.erase i, f i j) ≤
      ∑ i ∈ I, ∑ j ∈ I.erase i,
        rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
    apply Finset.sum_le_sum; intro i hi
    apply Finset.sum_le_sum; intro j hj
    exact hcross i hi j hj
  refine le_trans hstep1 ?_
  have hden : 0 < 1 - r := by linarith
  have hrow : ∀ i ∈ I,
      (∑ j ∈ I.erase i, rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) ≤
        (I.card : ℝ) * rho ^ 2 + rho * (2 / (1 - r)) := by
    intro i hi
    have hsplit : (∑ j ∈ I.erase i,
          rho * (rho + r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1))) =
        (∑ j ∈ I.erase i, rho * rho) +
        rho * (∑ j ∈ I.erase i, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsplit]
    have hpart1 : (∑ j ∈ I.erase i, rho * rho) ≤ (I.card : ℝ) * rho ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((I.erase i).card : ℝ) ≤ (I.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset i I)
      have hsq : rho * rho = rho ^ 2 := by ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hpart2 : rho * (∑ j ∈ I.erase i, r ^ (Int.natAbs ((j : ℤ) - (i : ℤ)) - 1)) ≤
        rho * (2 / (1 - r)) := by
      apply mul_le_mul_of_nonneg_left _ hrho
      rw [hI]
      exact PoweringData.erase_geom_tail_le hr0 hr1 t i
    linarith [hpart1, hpart2]
  refine le_trans (Finset.sum_le_sum hrow) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hexpand : (I.card : ℝ) * ((I.card : ℝ) * rho ^ 2 + rho * (2 / (1 - r))) =
      (I.card : ℝ) ^ 2 * rho ^ 2 + (I.card : ℝ) * rho * (2 / (1 - r)) := by ring
  rw [hexpand]

/-- The second moment `E[Z²]` of the `Z`-hit count `ZcountOn σ` under the uniform measure on the
walk space. -/
noncomputable def expectZcountSqOcc (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) : ℝ :=
  (1 / ((walkSpace G hreg t).card : ℝ)) *
    ∑ x ∈ walkSpace G hreg t, (ZcountOn G hreg t σ x : ℝ) ^ 2

omit [Fintype S] in
/-- **Expansion of the second moment (Eq. (11)).** `E[Z²] = ∑_{i,j∈I} E[ZᵢZⱼ]`, by expanding
`ZcountOn² = (∑ᵢ ZiOn)² = ∑ᵢ∑ⱼ ZiOn·ZjOn` and exchanging with the walk-space sum. -/
theorem expectZcountSqOcc_eq_sum (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) :
    expectZcountSqOcc G hreg t σ =
      ∑ i ∈ PoweringData.middleWindow t, ∑ j ∈ PoweringData.middleWindow t,
        expectZiZjOcc G hreg t σ i j := by
  classical
  have h1 : ∀ x : WalkIndex V d t, (ZcountOn G hreg t σ x : ℝ) ^ 2 =
      ∑ i ∈ PoweringData.middleWindow t, ∑ j ∈ PoweringData.middleWindow t,
        (ZiOn G hreg t σ x i : ℝ) * (ZiOn G hreg t σ x j : ℝ) := by
    intro x
    rw [ZcountOn, Nat.cast_sum, sq, Finset.sum_mul_sum]
  have hR : (∑ i ∈ PoweringData.middleWindow t, ∑ j ∈ PoweringData.middleWindow t,
        expectZiZjOcc G hreg t σ i j) =
      (1 / ((walkSpace G hreg t).card : ℝ)) *
        ∑ i ∈ PoweringData.middleWindow t, ∑ j ∈ PoweringData.middleWindow t,
          ∑ x ∈ walkSpace G hreg t,
            (ZiOn G hreg t σ x i : ℝ) * (ZiOn G hreg t σ x j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expectZiZjOcc]
  rw [expectZcountSqOcc, hR, Finset.sum_congr rfl (fun x _ => h1 x)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

omit [Fintype S] in
/-- **Second-moment bound, for every `σ`.** If `ρ·t ≤ 1` (that is, `ρ ≤ 1/t`) and `t ≥ 4`, then

  `E[Z²] ≤ (6 + 4/(1 - lam/d)) · √t · ρ`,   `ρ := G.unsatFracOn σ`.

The diagonal is `∑ᵢ E[Zᵢ] = |I|·ρ` (`expectZiiOcc_eq_expectZiOcc` and
`expectZiOcc_eq_unsatFracOn`), the off-diagonal is bounded by `offdiag_sum_le_occ` with
`expectZiZjOcc_le_window`, and `henv_arith` combines the two. -/
theorem expectZcountSqOcc_le [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (σ : Assignment V S) (hd : 0 < d) [Nonempty V] (t : ℕ) (ht4 : 4 ≤ t)
    (hρt : G.unsatFracOn σ * (t : ℝ) ≤ 1) :
    expectZcountSqOcc G hreg t σ ≤
      (6 + 4 / (1 - lam / d)) * Real.sqrt t * G.unsatFracOn σ := by
  classical
  rw [expectZcountSqOcc_eq_sum G hreg t σ]
  set ρ := G.unsatFracOn σ with hρ
  set r := lam / (d : ℝ) with hr
  set L := ((PoweringData.middleWindow t).card : ℝ) with hL
  have hρ0 : 0 ≤ ρ := G.unsatFracOn_nonneg σ
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlamd : lam < (d : ℝ) := W.gap_lt
  have hr0 : 0 ≤ r := div_nonneg W.lam_nonneg (le_of_lt hdR)
  have hden : 0 < 1 - r := by rw [hr, sub_pos]; exact (div_lt_one hdR).mpr hlamd
  have hr1 : r < 1 := by linarith
  -- diagonal and off-diagonal parts
  have hsplit : (∑ i ∈ PoweringData.middleWindow t,
        ∑ j ∈ PoweringData.middleWindow t, expectZiZjOcc G hreg t σ i j) =
      (∑ i ∈ PoweringData.middleWindow t, expectZiZjOcc G hreg t σ i i) +
      ∑ i ∈ PoweringData.middleWindow t,
        ∑ j ∈ (PoweringData.middleWindow t).erase i, expectZiZjOcc G hreg t σ i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Finset.add_sum_erase _ (fun j => expectZiZjOcc G hreg t σ i j) hi).symm
  rw [hsplit]
  -- the diagonal terms equal `ρ`
  have hdiag_each : ∀ i ∈ PoweringData.middleWindow t,
      expectZiZjOcc G hreg t σ i i = ρ := by
    intro i hi
    rw [expectZiiOcc_eq_expectZiOcc G hreg t σ i]
    have h0i : 0 < i := by
      have := PoweringData.two_le_of_four_le_window ht4 hi; omega
    have hit : i ≤ t := (PoweringData.mem_middleWindow.mp hi).1
    exact expectZiOcc_eq_unsatFracOn G hreg t σ i hd h0i hit
  have hdiag : (∑ i ∈ PoweringData.middleWindow t, expectZiZjOcc G hreg t σ i i) = L * ρ := by
    rw [Finset.sum_congr rfl hdiag_each, Finset.sum_const, nsmul_eq_mul, hL]
  rw [hdiag]
  -- the off-diagonal sum
  have hoff := offdiag_sum_le_occ t (expectZiZjOcc G hreg t σ) ρ r hρ0 hr0 hr1
    (fun i hi j hj => expectZiZjOcc_le_window G hreg W σ hd t ht4 i j hi hj)
  have henv := PoweringData.henv_arith L ρ r t (by omega : 1 ≤ t)
    (by rw [hL]; positivity)
    (by rw [hL]; exact PoweringData.middleWindow_card_le t)
    hρ0 hρt hden
  linarith [hoff, henv]

/-! ## From `Z` to the hit count `N` -/

omit [Fintype S] in
/-- **Second-moment bound for `NcountOn`, for every `σ`.** Combines `E[N²] ≤ E[Z²]`
(`expectNcountSq_le_expectZcountSq`) with `expectZcountSqOcc_le`. -/
theorem expectNcountSqOcc_le [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (t : ℕ) (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S) (hd : 0 < d) [Nonempty V] (ht4 : 4 ≤ t)
    (hρt : G.unsatFracOn σ * (t : ℝ) ≤ 1) :
    (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((NcountOn G hreg t sigmaTilde σ x : ℝ)) ^ 2) ≤
      (6 + 4 / (1 - lam / d)) * Real.sqrt t * G.unsatFracOn σ := by
  refine le_trans (expectNcountSq_le_expectZcountSq G hreg t sigmaTilde σ) ?_
  rw [show (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((ZcountOn G hreg t σ x : ℝ)) ^ 2) =
      expectZcountSqOcc G hreg t σ from by rw [expectZcountSqOcc, Finset.mul_sum]]
  exact expectZcountSqOcc_le G hreg W σ hd t ht4 hρt

/-- **Second-moment bound for `Ncount` at the plurality decoding**, in the form of the hypothesis
`hEN2` of `UNSAT_power_ge_amplified_of_moments`, with `c₂ = 6 + 4/(1 - lam/d)` and
`rho = G.unsatFracOn (popularOpinion …)`. It follows from `expectNcountSqOcc_le` since
`Ncount = NcountOn (popularOpinion …)` (`Ncount_eq_on`). -/
theorem expectNcountSqOcc_le_hEN2 [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (t : ℕ) (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (hd : 0 < d) [Nonempty V] (ht4 : 4 ≤ t)
    (hρt : G.unsatFracOn (popularOpinion G hreg t sigmaTilde) * (t : ℝ) ≤ 1) :
    (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)) ^ 2) ≤
      (6 + 4 / (1 - lam / d)) * Real.sqrt t *
        G.unsatFracOn (popularOpinion G hreg t sigmaTilde) := by
  have hconv : ∀ x : WalkIndex V d t,
      Ncount G hreg t sigmaTilde x =
        NcountOn G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) x :=
    fun x => Ncount_eq_on G hreg t sigmaTilde x
  simp_rw [hconv]
  exact expectNcountSqOcc_le G hreg W t sigmaTilde
    (popularOpinion G hreg t sigmaTilde) hd ht4 hρt

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
