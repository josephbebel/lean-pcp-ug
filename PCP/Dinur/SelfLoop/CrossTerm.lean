import PCP.Dinur.SelfLoop.Decay
import PCP.Dinur.Amplification.KVector

/-!
# The second-moment cross term on the lazy walk operator

This module proves the spectral part of the cross-term bound in the second-moment estimate
of §6 of I. Dinur, *The PCP theorem by gap amplification* (Proposition 6.5), for the
**lazy** transition operator `lazyNormalizedAdj P.baseGraph (2d) stay move` of
`PCP.Dinur.SelfLoop.Decay`. The corresponding statements for the loopless walk operator are
`stationary_value`, `perp_cap` and the inner-product bound inside `crossTerm_le_assembled`
in `PCP.Dinur.Amplification.KVector`.

The vector geometry of that module (`genVec`/`perpVec`/`fWeight`/`leftWeight`,
`eigenCoord_perpVec_eq_zero`, the norm bounds, Pythagoras) does not involve the operator
and is reused. Only two inputs change:

* the stationary part uses `lazyNormalizedAdj_pow_smul_allOnes` in place of
  `normalizedAdj_pow_smul_allOnes`; both rest on `Mᵏ 𝟙 = 𝟙`, which holds for the lazy
  operator when `stay + move = 1` (`lazyNormalizedAdj_allOnes`);
* the decay on the orthogonal complement of `𝟙` uses `lazyNormalizedAdj_pow_perp_norm_le`
  in place of `normalizedAdj_pow_perp_norm_le`, so the decay base is
  `stay + move·(λ/2d)` instead of `λ/2d`.

The bounds are stated on the lazy quadratic form
`⟪genVec leftWeight, M_lazy^k (genVec fWeight)⟫`, not on the combinatorial `expectZiZj`,
which is the quadratic form of the loopless operator (`KVector.expectZiZj_eq_pow_inner`)
and differs from the lazy form when `stay > 0`. The lazy second moment `lazy_expectZiZj`
(`PCP.Dinur.SelfLoop.WalkMeasure`) equals this lazy quadratic form by
`lazy_expectZiZj_eq_pow_inner` (`PCP.Dinur.SelfLoop.MomentBridge`), so
`lazy_crossTerm_quadform_le` bounds the lazy `E[ZᵢZⱼ]`.

The last section repeats the three bounds for an arbitrary decoder `σ`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-! ## The lazy operator fixes the all-ones vector (`M_lazy^k 𝟙 = 𝟙`) -/

/-- **`M_lazy^k 𝟙 = 𝟙`.**  For a `d`-regular graph (`d > 0`) with `stay + move = 1`,
every iterate of the lazy operator fixes the all-ones (stationary) vector.  Proved
by induction on `k` from `lazyNormalizedAdj_allOnes`. -/
theorem lazyNormalizedAdj_pow_allOnes (G : ConstraintGraph V S) (d : ℕ)
    (stay move : ℝ) (hd0 : 0 < d) (hd : G.IsRegularWithLoops d) (hsum : stay + move = 1)
    (k : ℕ) :
    ((lazyNormalizedAdj G d stay move) ^ k) (indicatorVec (Finset.univ : Finset V)) =
      indicatorVec (Finset.univ : Finset V) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih,
        lazyNormalizedAdj_allOnes G d stay move hd0 hd hsum]

/-- **`M_lazy^k (stat • 𝟙) = stat • 𝟙`.**  The lazy iterate fixes any scalar multiple
of the all-ones vector, by linearity and `lazyNormalizedAdj_pow_allOnes`. -/
theorem lazyNormalizedAdj_pow_smul_allOnes (G : ConstraintGraph V S) (d : ℕ)
    (stay move : ℝ) (hd0 : 0 < d) (hd : G.IsRegularWithLoops d) (hsum : stay + move = 1)
    (k : ℕ) (stat : ℝ) :
    ((lazyNormalizedAdj G d stay move) ^ k)
        (stat • indicatorVec (Finset.univ : Finset V)) =
      stat • indicatorVec (Finset.univ : Finset V) := by
  rw [map_smul, lazyNormalizedAdj_pow_allOnes G d stay move hd0 hd hsum k]

/-- **Lazy stationary readout against an arbitrary `y`.**  Since `M_lazy^k` fixes
`stat • 𝟙`, `⟪y, M_lazy^k (stat • 𝟙)⟫ = stat · ⟪y, 𝟙⟫`. -/
theorem inner_indicatorVec_lazyNormalizedAdj_pow_smul_allOnes_general
    (G : ConstraintGraph V S) (d : ℕ) (stay move : ℝ) (hd0 : 0 < d)
    (hd : G.IsRegularWithLoops d) (hsum : stay + move = 1)
    (k : ℕ) (stat : ℝ) (y : EuclideanSpace ℝ V) :
    ⟪y, ((lazyNormalizedAdj G d stay move) ^ k)
        (stat • indicatorVec (Finset.univ : Finset V))⟫ =
      stat * ⟪y, indicatorVec (Finset.univ : Finset V)⟫ := by
  rw [lazyNormalizedAdj_pow_smul_allOnes G d stay move hd0 hd hsum k stat,
    inner_smul_right]

end ConstraintGraph

/-! ## The lazy cross-term bound -/

namespace PoweringData

open ConstraintGraph
open scoped BigOperators RealInnerProductSpace

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- **Lazy stationary value.**  The stationary component of the lazy
quadratic form is `ρ²·d²·|V|`, as in the loopless `stationary_value`:
`M_lazy^k` fixes `statOf fWeight • 𝟙` (when `stay + move = 1`), and
`statOf fWeight · ∑ leftWeight = (ρd)·(ρd|V|) = ρ²d²|V|`.  The value does not depend on
`stay` and `move`, because the eigenvalue of the all-ones vector is still `1`. -/
theorem lazy_stationary_value [Nonempty S] (P : PoweringData V S) (t : ℕ)
    (sigmaTilde : Assignment V (P.BallAlphabet t)) (hd : 0 < P.d) [Nonempty V]
    (stay move : ℝ) (hsum : stay + move = 1) (k : ℕ) :
    ⟪genVec (P.leftWeight t sigmaTilde),
        ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
          (statOf (P.fWeight t sigmaTilde) •
            indicatorVec (Finset.univ : Finset V))⟫ =
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph ^ 2 *
        ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [inner_indicatorVec_lazyNormalizedAdj_pow_smul_allOnes_general P.baseGraph
    (2 * P.d) stay move (by omega) P.isRegularWithLoops_baseGraph_two_mul hsum k _ _]
  rw [inner_genVec_allOnes, P.sum_leftWeight_eq_rho t sigmaTilde hd]
  have hVne : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [statOf, P.sum_fWeight_eq_rho t sigmaTilde hd]
  push_cast
  field_simp

/-- **Cauchy–Schwarz bound for the perpendicular part.**  The perpendicular component of the
lazy quadratic form is bounded using the lazy spectral decay:

  `⟪genVec leftWeight, M_lazy^k (perpVec fWeight)⟫
     ≤ ‖genVec leftWeight‖ · (stay + move·λ/2d)^k · ‖perpVec fWeight‖`.

The proof is Cauchy–Schwarz (`real_inner_le_norm`) and `lazyNormalizedAdj_pow_perp_norm_le`,
using that the all-ones vector is the top eigenvector (`hb`, which gives
`eigenCoord_perpVec_eq_zero`) and the spectral gap (`hgap`). -/
theorem lazy_perp_cap [Nonempty S] (P : PoweringData V S)
    (stay move lam : ℝ) (hstay : 0 ≤ stay) (hmove : 0 ≤ move)
    (lamHyp0 : 0 ≤ lam) (lamHyp2d : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t)) (k : ℕ) :
    ⟪genVec (P.leftWeight t sigmaTilde),
        ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
          (perpVec (P.fWeight t sigmaTilde))⟫ ≤
      ‖genVec (P.leftWeight t sigmaTilde)‖ *
        (stay + move * (lam / (2 * P.d))) ^ k *
          ‖perpVec (P.fWeight t sigmaTilde)‖ := by
  have hcs : ⟪genVec (P.leftWeight t sigmaTilde),
      ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
        (perpVec (P.fWeight t sigmaTilde))⟫ ≤
      ‖genVec (P.leftWeight t sigmaTilde)‖ *
        ‖((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
          (perpVec (P.fWeight t sigmaTilde))‖ :=
    real_inner_le_norm _ _
  have hperp : P.baseGraph.eigenCoord (perpVec (P.fWeight t sigmaTilde)) i₀ = 0 :=
    eigenCoord_perpVec_eq_zero P.baseGraph (P.fWeight t sigmaTilde) i₀ cc hb
  have hcast : lam ≤ ((2 * P.d : ℕ) : ℝ) := by push_cast; exact lamHyp2d
  have hdecay := lazyNormalizedAdj_pow_perp_norm_le P.baseGraph (2 * P.d) stay move lam
    hstay hmove lamHyp0 hcast i₀ hgap (perpVec (P.fWeight t sigmaTilde)) hperp k
  refine le_trans hcs ?_
  have hnn : (0 : ℝ) ≤ ‖genVec (P.leftWeight t sigmaTilde)‖ := norm_nonneg _
  have hstep : ‖genVec (P.leftWeight t sigmaTilde)‖ *
      ‖((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
        (perpVec (P.fWeight t sigmaTilde))‖ ≤
      ‖genVec (P.leftWeight t sigmaTilde)‖ *
        ((stay + move * (lam / ((2 * P.d : ℕ) : ℝ))) ^ k *
          ‖perpVec (P.fWeight t sigmaTilde)‖) :=
    mul_le_mul_of_nonneg_left hdecay hnn
  refine le_trans hstep ?_
  have hcast2 : ((2 * P.d : ℕ) : ℝ) = 2 * P.d := by push_cast; ring
  rw [hcast2, ← mul_assoc]

/-- **Lazy cross-term bound on the quadratic form, decay base `stay + move·λ/2d`.**
The spectral part of the lazy analogue of `crossTerm_le_assembled`, stated on the
`d`-power-rescaled lazy quadratic form
`pre/wcard · ⟪genVec leftWeight, M_lazy^{j-i-1} (genVec fWeight)⟫` (not on the
combinatorial `expectZiZj`, which is the loopless operator's quadratic form,
`KVector.expectZiZj_eq_pow_inner`, and differs from the lazy form when `stay > 0`):

  `pre/wcard · ⟪genVec leftWeight, M_lazy^{j-i-1} (genVec fWeight)⟫
       ≤ ρ · (ρ + (stay + move·λ/(2d))^{j-i-1})`.

The lazy second moment `lazy_expectZiZj` equals this lazy quadratic form
(`lazy_expectZiZj_eq_pow_inner`), so the lazy `E[ZᵢZⱼ]` bound follows by rewriting and
applying this lemma.

The proof follows the loopless one: split `genVec fWeight = statOf fWeight•𝟙 + perpVec`,
evaluate the stationary part `ρ²d²|V|` (`lazy_stationary_value`), bound the perpendicular
part by `lazy_perp_cap` and `mul_le_of_sq_le` applied to the two norm bounds `ρd²|V|`, and
finish with the same algebra. -/
theorem lazy_crossTerm_quadform_le [Nonempty S] (P : PoweringData V S) (hd : 0 < P.d)
    [Nonempty V] (t : ℕ) (sigmaTilde : Assignment V (P.BallAlphabet t))
    (stay move lam : ℝ) (hstay : 0 ≤ stay) (hmove : 0 ≤ move) (hsum : stay + move = 1)
    (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (i j : ℕ) (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hK : 1 ≤ t - (i - 1) - 1) :
    (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
        ⟪genVec (P.leftWeight t sigmaTilde),
          ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ (j - i - 1))
            (genVec (P.fWeight t sigmaTilde))⟫ /
        ((P.walkSpace t).card : ℝ) ≤
      P.rejectingEdgeFrac t sigmaTilde P.baseGraph *
        (P.rejectingEdgeFrac t sigmaTilde P.baseGraph +
          (stay + move * (lam / (2 * P.d))) ^ (j - i - 1)) := by
  classical
  set ρ := P.rejectingEdgeFrac t sigmaTilde P.baseGraph with hρ
  set k := j - i - 1 with hkdef
  set Bnorm := ρ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) with hBnorm
  set r := stay + move * (lam / (2 * P.d)) with hr
  -- Split `genVec fWeight = statOf fWeight • 𝟙 + perpVec fWeight`.
  rw [genVec_eq_meanVec_add_perpVec (P.fWeight t sigmaTilde)]
  rw [map_add, inner_add_right]
  rw [show meanVec (P.fWeight t sigmaTilde) =
      statOf (P.fWeight t sigmaTilde) • indicatorVec (Finset.univ : Finset V) from rfl]
  rw [P.lazy_stationary_value t sigmaTilde hd stay move hsum k]
  set pre := (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) with hpre
  set wcard := ((P.walkSpace t).card : ℝ) with hwcard
  set perpInner := ⟪genVec (P.leftWeight t sigmaTilde),
      ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
        (perpVec (P.fWeight t sigmaTilde))⟫ with hperpInner
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, rejectingEdgeFrac]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hwc : wcard = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t := by
    rw [hwcard, P.walkSpace_card_eq_pow]; push_cast; ring
  have hwcpos : 0 < wcard := by rw [hwc]; positivity
  have hpre2 : pre * (P.d : ℝ) ^ 2 = (P.d : ℝ) ^ t := by
    rw [hpre, ← pow_add]
    congr 1
    omega
  have hrnn : (0 : ℝ) ≤ r := by
    rw [hr]
    have : (0:ℝ) ≤ lam / (2 * P.d) := div_nonneg hlam0 (by positivity)
    nlinarith
  -- The perpendicular part is at most `Bnorm·r^k`.
  have hperp_le : perpInner ≤ Bnorm * r ^ k := by
    have hcap := P.lazy_perp_cap stay move lam hstay hmove hlam0 hlamd
      i₀ cc hb hgap t sigmaTilde k
    rw [← hperpInner, ← hr] at hcap
    refine le_trans hcap ?_
    have hpownn : (0 : ℝ) ≤ r ^ k := pow_nonneg hrnn k
    have hnormprod : ‖genVec (P.leftWeight t sigmaTilde)‖ *
        ‖perpVec (P.fWeight t sigmaTilde)‖ ≤ Bnorm := by
      refine mul_le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_
      · rw [hBnorm]; positivity
      · rw [hBnorm]; exact P.norm_sq_genVec_leftWeight_le t sigmaTilde hd
      · rw [hBnorm]; exact P.norm_sq_perpVec_fWeight_le t sigmaTilde hd
    calc ‖genVec (P.leftWeight t sigmaTilde)‖ * r ^ k *
          ‖perpVec (P.fWeight t sigmaTilde)‖
        = (‖genVec (P.leftWeight t sigmaTilde)‖ *
            ‖perpVec (P.fWeight t sigmaTilde)‖) * r ^ k := by ring
      _ ≤ Bnorm * r ^ k := mul_le_mul_of_nonneg_right hnormprod hpownn
  rw [div_le_iff₀ hwcpos]
  have hprenn : 0 ≤ pre := by rw [hpre]; positivity
  have hnum : pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) + perpInner) ≤
      pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) + Bnorm * r ^ k) := by
    apply mul_le_mul_of_nonneg_left _ hprenn
    linarith [hperp_le]
  refine le_trans hnum ?_
  rw [hBnorm, hwc]
  have hfactor : pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) +
        ρ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) * r ^ k) =
      (ρ * (ρ + r ^ k)) *
        ((pre * (P.d : ℝ) ^ 2) * (Fintype.card V : ℝ)) := by ring
  rw [hfactor, hpre2]
  apply le_of_eq
  ring

/-! ## The lazy cross term for an arbitrary decoder `σ`

Versions of `lazy_stationary_value` / `lazy_perp_cap` / `lazy_crossTerm_quadform_le` with
`leftWeight t sigmaTilde` replaced by `leftWeightOn σ`, `fWeight t sigmaTilde` by
`fWeightOn σ`, and `rejectingEdgeFrac t sigmaTilde P.baseGraph` by
`P.baseGraph.unsatFracOn σ`.  The spectral lemmas
(`inner_indicatorVec_lazyNormalizedAdj_pow_smul_allOnes_general`,
`eigenCoord_perpVec_eq_zero`, `lazyNormalizedAdj_pow_perp_norm_le`, `mul_le_of_sq_le`)
hold for any vector; the only decoder-dependent inputs are the `KVector` lemmas
`sum_{f,left}WeightOn_eq` and `norm_sq_{genVec,perpVec}_{f,left}WeightOn_le`. -/

omit [Fintype S] in
/-- **Lazy stationary value for a decoder `σ`.**  The analogue of `lazy_stationary_value`:
`⟪genVec leftWeightOn σ, M_lazy^k (statOf fWeightOn σ • 𝟙)⟫ = unsatFracOn σ²·d²·|V|`. -/
theorem lazy_stationary_valueOn (P : PoweringData V S) (σ : Assignment V S)
    (hd : 0 < P.d) [Nonempty V] (stay move : ℝ) (hsum : stay + move = 1) (k : ℕ) :
    ⟪genVec (P.leftWeightOn σ),
        ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
          (statOf (P.fWeightOn σ) •
            indicatorVec (Finset.univ : Finset V))⟫ =
      P.baseGraph.unsatFracOn σ ^ 2 *
        ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [inner_indicatorVec_lazyNormalizedAdj_pow_smul_allOnes_general P.baseGraph
    (2 * P.d) stay move (by omega) P.isRegularWithLoops_baseGraph_two_mul hsum k _ _]
  rw [inner_genVec_allOnes, P.sum_leftWeightOn_eq σ hd]
  have hVne : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [statOf, P.sum_fWeightOn_eq σ hd]
  push_cast
  field_simp

omit [Fintype S] in
/-- **Perpendicular Cauchy–Schwarz bound for a decoder `σ`.**  The analogue of
`lazy_perp_cap` with `leftWeight`/`fWeight` replaced by `leftWeightOn σ`/`fWeightOn σ`. -/
theorem lazy_perp_capOn (P : PoweringData V S)
    (stay move lam : ℝ) (hstay : 0 ≤ stay) (hmove : 0 ≤ move)
    (lamHyp0 : 0 ≤ lam) (lamHyp2d : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (σ : Assignment V S) (k : ℕ) :
    ⟪genVec (P.leftWeightOn σ),
        ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
          (perpVec (P.fWeightOn σ))⟫ ≤
      ‖genVec (P.leftWeightOn σ)‖ *
        (stay + move * (lam / (2 * P.d))) ^ k *
          ‖perpVec (P.fWeightOn σ)‖ := by
  have hcs : ⟪genVec (P.leftWeightOn σ),
      ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
        (perpVec (P.fWeightOn σ))⟫ ≤
      ‖genVec (P.leftWeightOn σ)‖ *
        ‖((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
          (perpVec (P.fWeightOn σ))‖ :=
    real_inner_le_norm _ _
  have hperp : P.baseGraph.eigenCoord (perpVec (P.fWeightOn σ)) i₀ = 0 :=
    eigenCoord_perpVec_eq_zero P.baseGraph (P.fWeightOn σ) i₀ cc hb
  have hcast : lam ≤ ((2 * P.d : ℕ) : ℝ) := by push_cast; exact lamHyp2d
  have hdecay := lazyNormalizedAdj_pow_perp_norm_le P.baseGraph (2 * P.d) stay move lam
    hstay hmove lamHyp0 hcast i₀ hgap (perpVec (P.fWeightOn σ)) hperp k
  refine le_trans hcs ?_
  have hnn : (0 : ℝ) ≤ ‖genVec (P.leftWeightOn σ)‖ := norm_nonneg _
  have hstep : ‖genVec (P.leftWeightOn σ)‖ *
      ‖((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
        (perpVec (P.fWeightOn σ))‖ ≤
      ‖genVec (P.leftWeightOn σ)‖ *
        ((stay + move * (lam / ((2 * P.d : ℕ) : ℝ))) ^ k *
          ‖perpVec (P.fWeightOn σ)‖) :=
    mul_le_mul_of_nonneg_left hdecay hnn
  refine le_trans hstep ?_
  have hcast2 : ((2 * P.d : ℕ) : ℝ) = 2 * P.d := by push_cast; ring
  rw [hcast2, ← mul_assoc]

omit [Fintype S] in
/-- **Lazy cross-term bound on the quadratic form, for a decoder `σ`.**  The analogue of
`lazy_crossTerm_quadform_le`:

  `pre/wcard · ⟪genVec leftWeightOn σ, M_lazy^{j-i-1} (genVec fWeightOn σ)⟫
       ≤ unsatFracOn σ · (unsatFracOn σ + (stay + move·λ/(2d))^{j-i-1})`.

The proof is that of `lazy_crossTerm_quadform_le`, with the `σ`-versions of the
stationary value, perpendicular bound and norm bounds. -/
theorem lazy_crossTerm_quadform_leOn (P : PoweringData V S) (hd : 0 < P.d)
    [Nonempty V] (σ : Assignment V S)
    (stay move lam : ℝ) (hstay : 0 ≤ stay) (hmove : 0 ≤ move) (hsum : stay + move = 1)
    (hlam0 : 0 ≤ lam) (hlamd : lam ≤ 2 * P.d)
    (i₀ : V) (cc : ℝ)
    (hb : (P.baseGraph.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V) = cc • indicatorVec (Finset.univ : Finset V))
    (hgap : ∀ i : V, i ≠ i₀ → |P.baseGraph.eigenvalues i| ≤ lam)
    (i j t : ℕ) (hit : i - 1 + (t - (i - 1)) = t)
    (hbb : 1 + (t - (i - 1) - 1) = t - (i - 1))
    (hK : 1 ≤ t - (i - 1) - 1) :
    (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) *
        ⟪genVec (P.leftWeightOn σ),
          ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ (j - i - 1))
            (genVec (P.fWeightOn σ))⟫ /
        ((P.walkSpace t).card : ℝ) ≤
      P.baseGraph.unsatFracOn σ *
        (P.baseGraph.unsatFracOn σ +
          (stay + move * (lam / (2 * P.d))) ^ (j - i - 1)) := by
  classical
  set ρ := P.baseGraph.unsatFracOn σ with hρ
  set k := j - i - 1 with hkdef
  set Bnorm := ρ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) with hBnorm
  set r := stay + move * (lam / (2 * P.d)) with hr
  rw [genVec_eq_meanVec_add_perpVec (P.fWeightOn σ)]
  rw [map_add, inner_add_right]
  rw [show meanVec (P.fWeightOn σ) =
      statOf (P.fWeightOn σ) • indicatorVec (Finset.univ : Finset V) from rfl]
  rw [P.lazy_stationary_valueOn σ hd stay move hsum k]
  set pre := (P.d : ℝ) ^ ((i - 1) + (t - (i - 1) - 1 - 1)) with hpre
  set wcard := ((P.walkSpace t).card : ℝ) with hwcard
  set perpInner := ⟪genVec (P.leftWeightOn σ),
      ((lazyNormalizedAdj P.baseGraph (2 * P.d) stay move) ^ k)
        (perpVec (P.fWeightOn σ))⟫ with hperpInner
  have hdR : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hρ0 : 0 ≤ ρ := P.baseGraph.unsatFracOn_nonneg σ
  have hwc : wcard = (Fintype.card V : ℝ) * (P.d : ℝ) ^ t := by
    rw [hwcard, P.walkSpace_card_eq_pow]; push_cast; ring
  have hwcpos : 0 < wcard := by rw [hwc]; positivity
  have hpre2 : pre * (P.d : ℝ) ^ 2 = (P.d : ℝ) ^ t := by
    rw [hpre, ← pow_add]
    congr 1
    omega
  have hrnn : (0 : ℝ) ≤ r := by
    rw [hr]
    have : (0:ℝ) ≤ lam / (2 * P.d) := div_nonneg hlam0 (by positivity)
    nlinarith
  have hperp_le : perpInner ≤ Bnorm * r ^ k := by
    have hcap := P.lazy_perp_capOn stay move lam hstay hmove hlam0 hlamd
      i₀ cc hb hgap σ k
    rw [← hperpInner, ← hr] at hcap
    refine le_trans hcap ?_
    have hpownn : (0 : ℝ) ≤ r ^ k := pow_nonneg hrnn k
    have hnormprod : ‖genVec (P.leftWeightOn σ)‖ *
        ‖perpVec (P.fWeightOn σ)‖ ≤ Bnorm := by
      refine mul_le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_
      · rw [hBnorm]; positivity
      · rw [hBnorm]; exact P.norm_sq_genVec_leftWeightOn_le σ hd
      · rw [hBnorm]; exact P.norm_sq_perpVec_fWeightOn_le σ hd
    calc ‖genVec (P.leftWeightOn σ)‖ * r ^ k *
          ‖perpVec (P.fWeightOn σ)‖
        = (‖genVec (P.leftWeightOn σ)‖ *
            ‖perpVec (P.fWeightOn σ)‖) * r ^ k := by ring
      _ ≤ Bnorm * r ^ k := mul_le_mul_of_nonneg_right hnormprod hpownn
  rw [div_le_iff₀ hwcpos]
  have hprenn : 0 ≤ pre := by rw [hpre]; positivity
  have hnum : pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) + perpInner) ≤
      pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) + Bnorm * r ^ k) := by
    apply mul_le_mul_of_nonneg_left _ hprenn
    linarith [hperp_le]
  refine le_trans hnum ?_
  rw [hBnorm, hwc]
  have hfactor : pre * (ρ ^ 2 * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) +
        ρ * ((P.d : ℝ) ^ 2 * (Fintype.card V : ℝ)) * r ^ k) =
      (ρ * (ρ + r ^ k)) *
        ((pre * (P.d : ℝ) ^ 2) * (Fintype.card V : ℝ)) := by ring
  rw [hfactor, hpre2]
  apply le_of_eq
  ring

end PoweringData

end
end PCP.Dinur
