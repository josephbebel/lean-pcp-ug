import Gaussian.Measure.Basic
import Gaussian.Anticoncentration.CarberyWright.Const
import Gaussian.Anticoncentration.Univariate
import Gaussian.Anticoncentration.SmallBall.Prelude
import Gaussian.Anticoncentration.SmallBall.Recursion
import Gaussian.Anticoncentration.AffineIntervalMass
import Gaussian.Anticoncentration.CarberyWright.LocalizationNonaffine
import Boolean.Polynomial.Permute
import Slice.Harmonic.Gaussian.Parseval
open Finset

/-!
# Carbery–Wright small-ball bound for degree at least two

For a multilinear polynomial `q` of degree at most `d ≥ 2` with Gaussian variance `1`,
`γ{|q - x| ≤ ε} ≤ cwConst · d · ε^(1/d)` (`gaussianPi_real_abs_sub_eval_le_of_degree_ge_two`).
The case `ε ≥ 1` holds because the right side is at least `1`, and the case of affine `q` follows
from the one-dimensional Gaussian interval estimate. The non-affine case is
`gaussianPi_real_abs_sub_eval_le_of_degree_ge_two_nonaffine`
(`Gaussian.Anticoncentration.CarberyWright.LocalizationNonaffine`), which derives it from the
log-concave localization argument.

The file also expresses the variance normalization as a sum of squared nonempty coefficients and
bounds the second moment of a coordinate slope `polySlope q`.
-/

namespace Gaussian

open scoped BigOperators Polynomial
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace CarberyWright
open Boolean Slice

open Slice.HarmonicDecomp Gaussian.SmallBall

local notation3 "γ₁" => (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))

/-!
## Variance normalization in terms of coefficients

The Carbery–Wright statement is phrased in terms of the Gaussian variance `Var(q.eval) = 1`.
For multilinear polynomials this is equivalent to the sum of squares of all nonempty
coefficients being `1`, which is the form needed in coefficient-level arguments such as the
`L²` bound on `polySlope`.
-/

/-- A multilinear polynomial with Gaussian variance `1` has `∑_{S ≠ ∅} (q.coeff S)² = 1`. -/
lemma nonemptyCoeffSqSum_eq_one_of_variance_one
    {n : ℕ} (q : MultilinearPoly n)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1) :
    nonemptyCoeffSqSum q = 1 := by
  classical
  have hsq :
      gaussianMean n (fun z => (q.eval z) ^ 2) =
        (q.coeff ∅) ^ 2 + nonemptyCoeffSqSum q :=
    gaussianMean_eval_sq_eq_coeff_empty_sq_add_sum_erase (n := n) q
  have hmean : gaussianMean n (fun z => q.eval z) = q.coeff ∅ :=
    gaussianMean_eval_eq_coeff_empty (n := n) q
  -- Expand the variance identity and cancel the empty coefficient.
  rw [hmean] at hvar
  rw [hsq] at hvar
  linarith

/-- If `q` has Gaussian variance `1`, its slope in the last coordinate,
`polySlope q = q(·, 1) - q(·, 0)`, has Gaussian second moment at most `1`. -/
lemma gaussianMean_eval_sq_polySlope_le_one_of_variance_one
    {m : ℕ} (q : MultilinearPoly (m + 1))
    (hvar :
      gaussianMean (m + 1) (fun z => (q.eval z) ^ 2) - (gaussianMean (m + 1) (fun z => q.eval z)) ^ 2 = 1) :
    gaussianMean m (fun y => ((polySlope q).eval y) ^ 2) ≤ 1 := by
  classical
  -- Use Parseval for `polySlope` and compare coefficient squares with `nonemptyCoeffSqSum q = 1`.
  have hq_nonempty : nonemptyCoeffSqSum q = 1 :=
    nonemptyCoeffSqSum_eq_one_of_variance_one (n := m + 1) q hvar
  have hslope_sq :
      gaussianMean m (fun y => ((polySlope q).eval y) ^ 2) =
        ∑ S : Finset (Fin m), ((polySlope q).coeff S) ^ 2 := by
    simpa using (gaussianMean_eval_sq_eq_sum_coeff_sq (n := m) (p := polySlope q))
  -- The map `S ↦ insert last (embedSubset S)` is injective into `univ.erase ∅`.
  have hinj :
      Function.Injective (fun S : Finset (Fin m) => insert (Fin.last m) (embedSubset S)) := by
    intro S T hST
    -- `last m ∉ embedSubset _`, so erase recovers the embedded subset.
    have hS :
        (insert (Fin.last m) (embedSubset S)).erase (Fin.last m) = embedSubset S := by
      rw [Finset.erase_insert]
      exact last_not_mem_embedSubset (S := S)
    have hT :
        (insert (Fin.last m) (embedSubset T)).erase (Fin.last m) = embedSubset T := by
      rw [Finset.erase_insert]
      exact last_not_mem_embedSubset (S := T)
    have : embedSubset S = embedSubset T := by
      simpa [hS, hT] using congrArg (fun U => U.erase (Fin.last m)) hST
    -- `embedSubset` is injective since it's `Finset.map` with an injective embedding.
    have hmap_inj : Function.Injective (embedSubset (m := m)) := by
      intro S' T' h'
      exact Finset.map_injective (f := ⟨Fin.castSucc, Fin.castSucc_injective m⟩) h'
    exact hmap_inj this
  have hcoeff_sum_le :
      (∑ S : Finset (Fin m), ((polySlope q).coeff S) ^ 2)
        ≤ nonemptyCoeffSqSum q := by
    unfold nonemptyCoeffSqSum
    have hmem :
        ∀ S : Finset (Fin m),
          insert (Fin.last m) (embedSubset S) ∈ (Finset.univ.erase ∅ : Finset (Finset (Fin (m + 1)))) := by
      intro S
      refine Finset.mem_erase.2 ?_
      constructor
      · intro h0
        -- `insert last (embedSubset S)` is never empty.
        have : (Fin.last m) ∈ insert (Fin.last m) (embedSubset S) := by simp
        simp [h0] at this
      · simp
    have hreindex :
        (∑ S : Finset (Fin m), ((polySlope q).coeff S) ^ 2)
          =
        ∑ S : Finset (Fin m),
          (q.coeff (insert (Fin.last m) (embedSubset S))) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro S _
      simp [polySlope_coeff]
    -- Reindex along the injective map `g`; its image lies in `univ.erase ∅`.
    let g : Finset (Fin m) → Finset (Fin (m + 1)) :=
      fun S => insert (Fin.last m) (embedSubset S)
    have hg_injOn :
        Set.InjOn g (↑(Finset.univ : Finset (Finset (Fin m))) : Set (Finset (Fin m))) := by
      intro S _ T _ hST
      exact hinj hST
    have hsum_image :
        (∑ T ∈ (Finset.image g (Finset.univ : Finset (Finset (Fin m)))),
              (q.coeff T) ^ 2)
          =
        ∑ S : Finset (Fin m), (q.coeff (g S)) ^ 2 := by
      simpa [g] using
        (Finset.sum_image (s := (Finset.univ : Finset (Finset (Fin m))))
          (g := g) (f := fun T : Finset (Fin (m + 1)) => (q.coeff T) ^ 2) hg_injOn)
    have hsub :
        (Finset.image g (Finset.univ : Finset (Finset (Fin m))))
          ⊆ (Finset.univ.erase ∅ : Finset (Finset (Fin (m + 1)))) := by
      intro T hT
      rcases Finset.mem_image.1 hT with ⟨S, -, rfl⟩
      exact hmem S
    have himage_le :
        (∑ T ∈ (Finset.image g (Finset.univ : Finset (Finset (Fin m)))),
              (q.coeff T) ^ 2)
          ≤
        ∑ T ∈ (Finset.univ.erase ∅ : Finset (Finset (Fin (m + 1)))),
              (q.coeff T) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have :
        (∑ S : Finset (Fin m), (q.coeff (g S)) ^ 2)
          ≤ ∑ T ∈ (Finset.univ.erase ∅ : Finset (Finset (Fin (m + 1)))), (q.coeff T) ^ 2 := by
      have hrew :
          (∑ S : Finset (Fin m), (q.coeff (g S)) ^ 2)
            = (∑ T ∈ (Finset.image g (Finset.univ : Finset (Finset (Fin m)))),
                (q.coeff T) ^ 2) := by
        simpa using hsum_image.symm
      calc
        (∑ S : Finset (Fin m), (q.coeff (g S)) ^ 2)
            = (∑ T ∈ (Finset.image g (Finset.univ : Finset (Finset (Fin m)))),
                (q.coeff T) ^ 2) := hrew
        _ ≤ ∑ T ∈ (Finset.univ.erase ∅ : Finset (Finset (Fin (m + 1)))), (q.coeff T) ^ 2 := himage_le
    simpa [hreindex, g] using this
  -- Rewrite `gaussianMean` as a coefficient sum, then use the coefficient comparison.
  rw [hslope_sq]
  have : (∑ S : Finset (Fin m), ((polySlope q).coeff S) ^ 2) ≤ 1 := by
    simpa [hq_nonempty] using hcoeff_sum_le
  exact this

/-- Carbery–Wright small-ball bound in degree `d ≥ 2`: for a multilinear polynomial `q` of degree
at most `d` with Gaussian variance `1`, and `ε > 0`,
`γ{z | |q z - x| ≤ ε} ≤ cwConst · d · ε^(1/d)`.

The cases `ε ≥ 1` and affine `q` are handled directly. The non-affine case is
`gaussianPi_real_abs_sub_eval_le_of_degree_ge_two_nonaffine`, which uses the localization
argument.
-/
theorem gaussianPi_real_abs_sub_eval_le_of_degree_ge_two
    {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hd : 2 ≤ d)
    (hqdeg : q.hasDegreeAtMost d)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1)
    (x ε : ℝ) (hε : 0 < ε) :
    (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε}
      ≤ cwConst * (d : ℝ) * (ε ^ (1 / (d : ℝ))) := by
  -- Three cases: `ε ≥ 1`; `ε < 1` and `q` affine; `ε < 1` and `q` not affine.
  classical
  by_cases hε_big : 1 ≤ ε
  · -- For `ε ≥ 1` the RHS is ≥ 1, so the claim follows from `μ(A) ≤ 1`.
    have hprob_le_one :
        (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ≤ 1 := by
      have h := MeasureTheory.measureReal_mono (μ := gaussianPi n)
        (show {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ⊆ (Set.univ : Set (Fin n → ℝ)) by
          intro z hz; exact Set.mem_univ z)
      convert h using 1; simp
    have hRHS_pos : (1 : ℝ) ≤ cwConst * (d : ℝ) * (ε ^ (1 / (d : ℝ))) := by
      have hc : (1 : ℝ) ≤ cwConst := one_le_cwConst
      have hcw_nonneg : 0 ≤ cwConst := cwConst_nonneg
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        have : (1 : ℕ) ≤ d := by omega
        exact_mod_cast this
      have hεpow : (1 : ℝ) ≤ ε ^ (1 / (d : ℝ)) := by
        have hε1 : (1 : ℝ) ≤ ε := hε_big
        have hexp : 0 ≤ (1 / (d : ℝ)) := by
          have : (0 : ℝ) < (d : ℝ) := by
            have : (0 : ℕ) < d := lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hd
            exact_mod_cast this
          positivity
        simpa using Real.one_le_rpow hε1 hexp
      have hcd : (1 : ℝ) ≤ cwConst * (d : ℝ) := by
        nlinarith [hc, hd1]
      have hcd_nonneg : 0 ≤ cwConst * (d : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hεpow hcd_nonneg
      have hcd_le :
          (cwConst * (d : ℝ)) ≤ cwConst * (d : ℝ) * (ε ^ (1 / (d : ℝ))) := by
        simpa [mul_assoc] using hmul
      exact le_trans hcd hcd_le
    exact le_trans hprob_le_one hRHS_pos
  · -- Case `ε < 1`.
    have hε_lt_one : ε < 1 := lt_of_not_ge hε_big
    by_cases hdeg1 : q.hasDegreeAtMost 1
    · -- Affine case: the mass is at most `cwConst · ε`, which is absorbed into the right side.
      -- The affine bound is proved here directly, since
      -- `Gaussian.Anticoncentration.CarberyWright.Basic`, which contains it, imports this module.
      -- Convert the small-ball set to a short interval event and use the affine interval bound.
      have hsubset :
          {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ⊆
            {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε} := by
        intro z hz
        have hz' := abs_le.mp (by simpa using hz)
        constructor <;> linarith
      have hmono :
          (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ≤
            (gaussianPi n).real {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε} :=
        MeasureTheory.measureReal_mono hsubset
      -- Identify `q` with its affine part and apply the affine interval-mass lemma.
      have hq_aff : q = Gaussian.SmallBall.affinePart q := by
        -- As in `CarberyWright.eq_affinePart_of_hasDegreeAtMost_one`.
        classical
        ext S
        by_cases hS0 : S = ∅
        · subst hS0
          simp [Finset.empty_ne_singleton, Gaussian.SmallBall.affinePart, MultilinearPoly.const, MultilinearPoly.coord]
        · by_cases hS1 : ∃ i : Fin n, S = ({i} : Finset (Fin n))
          · rcases hS1 with ⟨i, rfl⟩
            simp [Gaussian.SmallBall.affinePart, MultilinearPoly.const, MultilinearPoly.coord]
          · have hcard : 1 < S.card := by
              have hnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
              have hcard_pos : 0 < S.card := Finset.card_pos.mpr hnonempty
              by_contra hle
              have hcard_le_one : S.card ≤ 1 := Nat.le_of_not_gt hle
              have hcard_eq_one : S.card = 1 := le_antisymm hcard_le_one hcard_pos
              rcases Finset.card_eq_one.mp hcard_eq_one with ⟨i, hi⟩
              exact hS1 ⟨i, hi⟩
            have hqS : q.coeff S = 0 := hdeg1 S hcard
            have hAff : (Gaussian.SmallBall.affinePart q).coeff S = 0 := by
              exact Gaussian.SmallBall.affinePart_coeff_eq_zero_of_not_empty_or_singleton
                (q := q) (S := S) hS0 hS1
            simp [hqS, hAff]
      let a : Fin n → ℝ := fun i => q.coeff ({i} : Finset (Fin n))
      have ha : ∑ i : Fin n, (a i) ^ 2 = 1 := by
        -- Variance 1 and vanishing higher coefficients give `∑ i, a i ^ 2 = 1`.
        have hmain :=
          Gaussian.SmallBall.gaussianVariance_eval_eq_singletonCoeffSqSum_add_higherCoeffSqSum (n := n) q
        have hhigher : Gaussian.SmallBall.higherCoeffSqSum q = 0 := by
          classical
          -- As in `CarberyWright.higherCoeffSqSum_eq_zero_of_hasDegreeAtMost_one`.
          unfold Gaussian.SmallBall.higherCoeffSqSum
          refine Finset.sum_eq_zero ?_
          intro S hS
          by_cases hcard : 2 ≤ S.card
          · have : q.coeff S = 0 := hdeg1 S (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hcard)
            simp [hcard, this]
          · simp [hcard]
        rw [hhigher] at hmain
        have hsng :
            Gaussian.SmallBall.singletonCoeffSqSum q = 1 := by
          linarith [hmain, hvar]
        simpa [Gaussian.SmallBall.singletonCoeffSqSum, a] using hsng
      have hIoc :
          (gaussianPi n).real {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε}
            ≤ (1 / Real.sqrt (2 * Real.pi)) * (3 * ε) := by
        -- Expand `q.eval` as an affine functional.
        have hqeval :
            ∀ z : Fin n → ℝ,
              q.eval z = q.coeff ∅ + linearFunctional a z := by
          intro z
          have := congrArg (fun (Q : MultilinearPoly n) => Q.eval z) hq_aff
          simpa [Gaussian.SmallBall.affinePart_eval, a, add_comm, add_left_comm, add_assoc] using this
        have hset :
            {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε} =
              {z : Fin n → ℝ |
                x - 2 * ε < linearFunctional a z + q.coeff ∅ ∧
                  linearFunctional a z + q.coeff ∅ ≤ x - 2 * ε + (3 * ε)} := by
          ext z
          have hx : x + ε = x - 2 * ε + (3 * ε) := by ring
          constructor <;> intro hz
          · refine ⟨?_, ?_⟩
            · simpa [hqeval z, add_comm, add_left_comm, add_assoc] using hz.1
            · simpa [hqeval z, hx, add_comm, add_left_comm, add_assoc] using hz.2
          · refine ⟨?_, ?_⟩
            · simpa [hqeval z, add_comm, add_left_comm, add_assoc] using hz.1
            · simpa [hqeval z, hx, add_comm, add_left_comm, add_assoc] using hz.2
        rw [hset]
        have hη_nonneg : 0 ≤ 3 * ε := by nlinarith
        have hbound :=
          Gaussian.gaussianPi_real_interval_affine_le (n := n) (v := a) (hv := ha)
            (c := q.coeff ∅) (σ := x - 2 * ε) (η := 3 * ε) hη_nonneg
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hbound
      have hfinal :
          (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ≤
            cwConst * ε := by
        have hle :
            (1 / Real.sqrt (2 * Real.pi)) * (3 * ε) ≤ cwConst * ε := by
          have hconst : (3 / Real.sqrt (2 * Real.pi)) ≤ cwConst := by
            have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
              have : (1 : ℝ) ≤ (2 * Real.pi : ℝ) := by
                nlinarith [Real.pi_gt_three]
              exact (Real.one_le_sqrt).2 this
            have h1 : (1 / Real.sqrt (2 * Real.pi) : ℝ) ≤ 1 := by
              have h' :=
                one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 : ℝ)) hsqrt_ge_one
              simpa using h'
            have hdiv : (3 / Real.sqrt (2 * Real.pi)) ≤ 3 := by
              have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (3 : ℝ))
              simpa [div_eq_mul_inv, mul_assoc] using hmul
            have : (3 : ℝ) ≤ 100 := by norm_num
            exact le_trans (le_trans hdiv this) hundred_le_cwConst
          have hε_nonneg : 0 ≤ ε := le_of_lt hε
          have hrew : (1 / Real.sqrt (2 * Real.pi)) * (3 * ε) = (3 / Real.sqrt (2 * Real.pi)) * ε := by
            ring
          have hmul : (3 / Real.sqrt (2 * Real.pi)) * ε ≤ cwConst * ε :=
            mul_le_mul_of_nonneg_right hconst hε_nonneg
          calc
            (1 / Real.sqrt (2 * Real.pi)) * (3 * ε)
                = (3 / Real.sqrt (2 * Real.pi)) * ε := hrew
            _ ≤ cwConst * ε := hmul
        exact le_trans (le_trans hmono hIoc) hle
      -- Absorb `cwConst * ε` into the desired RHS using `ε < 1` and `d ≥ 2`.
      have hεpow : ε ≤ ε ^ (1 / (d : ℝ)) := by
        have hε1 : ε ≤ 1 := le_of_lt hε_lt_one
        have hexp : (1 / (d : ℝ)) ≤ 1 := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
            have : (1 : ℕ) ≤ d := by omega
            exact_mod_cast this
          have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 : ℝ)) hd1
          simpa using this
        -- `ε^1 ≤ ε^(1/d)` for `0 < ε ≤ 1` and `1/d ≤ 1`.
        have hεpos : 0 < ε := hε
        have hpow :=
          (Real.rpow_le_rpow_of_exponent_ge (x := ε) (y := (1 : ℝ)) (z := (1 / (d : ℝ)))
            hεpos hε1 (by simpa using hexp))
        simpa [Real.rpow_one] using hpow
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : (0 : ℕ) < d := lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hd
        exact_mod_cast this
      calc
        (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε}
            ≤ cwConst * ε := hfinal
        _ ≤ cwConst * (d : ℝ) * (ε ^ (1 / (d : ℝ))) := by
            have hcw_nonneg : 0 ≤ cwConst := cwConst_nonneg
            have hε0 : 0 ≤ ε := le_of_lt hε
            have hεpow' : cwConst * ε ≤ cwConst * (ε ^ (1 / (d : ℝ))) := by
              gcongr
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
              have : (1 : ℕ) ≤ d := by omega
              exact_mod_cast this
            have hnonneg : 0 ≤ cwConst * (ε ^ (1 / (d : ℝ))) := by positivity
            have hmul :=
              mul_le_mul_of_nonneg_left hd1 hnonneg
            have hle2 :
                cwConst * (ε ^ (1 / (d : ℝ))) ≤ cwConst * (d : ℝ) * (ε ^ (1 / (d : ℝ))) := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
            exact le_trans hεpow' hle2
    · -- Non-affine case: the multivariate Carbery–Wright step, via localization.
      exact
        gaussianPi_real_abs_sub_eval_le_of_degree_ge_two_nonaffine
          (q := q) (d := d) hd hqdeg hvar x ε hε

end CarberyWright

end

end

end Gaussian
