import Slice.CondCard
import Slice.Harmonic.FallingFactorialApprox
import Slice.Harmonic.MeasureComparison
open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Slice-vs-product measure comparison for coordinate events

Lemma 3.4 of Filmus, Kindler, Mossel and Wimmer (FKMW), *Invariance principle on the slice*, for
all-ones events: the probability under the slice measure `ν_{pn}` that a fixed set of `J`
coordinates are all `1` is within a factor `1 ± J²/(2p(1-p)n)` of the product probability `p^J`.
-/


/-- **Slice and product probabilities for an all-ones coordinate event** (FKMW Lemma 3.4).

For `0 < n`, `J² ≤ n`, `J ≤ r`, `p = r/n ∈ (0,1)` and a coordinate set A of size J, let E_A
be the event A ⊆ S. Then
  |ν_{pn}(E_A) - p^J| ≤ (J² / (2p(1-p)n)) · p^J.

The theorem treats only the event that all coordinates in A are 1, not arbitrary events on
J coordinates.

**Reference**: Filmus, Kindler, Mossel, Wimmer, *Invariance principle on the slice* (CCC 2016),
Lemma 3.4.

The paper states the bound with denominator `4p(1-p)n`; as printed this fails (for `pn = 3`,
`J = 3` the relative error tends to `7/9 > 3/4`), and the proof yields denominator `2`, which we
prove (`ERRATA.md` E126).

**Proof idea**: Count the slice points containing A and compare their probability
with the product probability p^J using falling-factorial estimates. -/
lemma measures_close {n r J : ℕ} (hn : 0 < n) (hJ : J^2 ≤ n) (hJr : J ≤ r)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (A : Finset (Fin n)) (hA : A.card = J) :
      let slice_prob := (Fintype.card {S : Slice n r // A ⊆ S.1} : ℝ) / Fintype.card (Slice n r)
      let prod_prob := p ^ J
      |slice_prob - prod_prob| ≤ (J^2 / (2 * p * (1 - p) * n)) * prod_prob := by
    classical
    intro slice_prob prod_prob
    -- Unfold the `let`-bindings and rewrite slice cardinalities as binomial coefficients.
    dsimp [slice_prob, prod_prob]
    rw [slice_cond_card A hA hJr, Slice.card]

    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos

    have hr_lt_n_real : (r : ℝ) < n := by
      have hdiv : (r : ℝ) / n < 1 := by
        simpa [hp] using hp_lt_one
      exact (div_lt_one hn_pos).1 hdiv
    have hr_lt_n : r < n := (Nat.cast_lt).1 hr_lt_n_real
    have hrn : r ≤ n := hr_lt_n.le

    have hr_pos_real : (0 : ℝ) < r := by
      have : 0 < (r : ℝ) / n := by
        simpa [hp] using hp_pos
      have := mul_pos this hn_pos
      simpa [div_eq_mul_inv, hn_ne] using this
    have hr : 0 < r := Nat.cast_pos.mp hr_pos_real

    have hn_gt1 : 1 < n := by
      have hr1 : 1 ≤ r := Nat.succ_le_iff.2 hr
      have hr_succ_le_n : r.succ ≤ n := Nat.succ_le_of_lt hr_lt_n
      have h2_le_rsucc : 2 ≤ r.succ := by simpa using Nat.succ_le_succ hr1
      have h2_le_n : 2 ≤ n := le_trans h2_le_rsucc hr_succ_le_n
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2) h2_le_n

    have hJ_le_n : J ≤ n := le_trans (Nat.le_self_pow two_ne_zero J) hJ
    have hJ_lt : J < n := by
      refine lt_of_le_of_ne hJ_le_n ?_
      intro hJn
      have hn_sq_le : n ^ 2 ≤ n := by
        simpa [hJn] using hJ
      have hn_lt_nsq : n < n ^ 2 := by
        have hn_pos_nat : 0 < n := hn
        calc
          n = n * 1 := (Nat.mul_one n).symm
          _ < n * n := Nat.mul_lt_mul_of_pos_left hn_gt1 hn_pos_nat
          _ = n ^ 2 := by simp [pow_two]
      exact (not_lt_of_ge hn_sq_le) hn_lt_nsq

    have hprod_pos : 0 < p ^ J := pow_pos hp_pos J
    have hprod_ne : p ^ J ≠ 0 := ne_of_gt hprod_pos

    -- Express the ratio `slice_prob / prod_prob` as a product of per-coordinate factors.
    have hratio :
        ((Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r) / (p ^ J) =
          ∏ i ∈ Finset.range J, slice_ratio_factor n r i := by
      simpa using
        (slice_prod_ratio (n := n) (r := r) (J := J) hn hr hJr hrn hJ_lt p hp hp_pos)

    set R : ℝ := ∏ i ∈ Finset.range J, slice_ratio_factor n r i
    have hratioR :
        ((Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r) / (p ^ J) = R := by
      simp [R, hratio]

    have hfac_nonneg : ∀ i ∈ Finset.range J, 0 ≤ slice_ratio_factor n r i := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi_lt_r : i < r := hi.trans_le hJr
      exact le_of_lt (slice_ratio_factor_pos hn hr hrn i hi_lt_r)

    have hfac_le_one : ∀ i ∈ Finset.range J, slice_ratio_factor n r i ≤ 1 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi_lt_n : i < n := hi.trans hJ_lt
      have hi_le_r : i ≤ r := hi.le.trans hJr
      have hsub := slice_ratio_factor_sub_one (n := n) (r := r) hr i hi_lt_n hi_le_r
      have hden_pos : 0 < (r : ℝ) * ((n : ℝ) - i) := by
        apply mul_pos hr_pos_real
        exact sub_pos.2 (by exact_mod_cast hi_lt_n)
      have hnum_nonneg : 0 ≤ (i : ℝ) * ((n : ℝ) - r) := by
        apply mul_nonneg (Nat.cast_nonneg i)
        have : 0 ≤ (n : ℝ) - r := by
          exact sub_nonneg.2 (by exact_mod_cast hrn)
        exact this
      have ht_nonneg :
          0 ≤ (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) :=
        div_nonneg hnum_nonneg (le_of_lt hden_pos)
      have hf :
          slice_ratio_factor n r i =
            1 - (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) := by
        calc
          slice_ratio_factor n r i = (slice_ratio_factor n r i - 1) + 1 := by ring
          _ =
              (-(i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i))) + 1 := by
                simp [hsub]
          _ = 1 - (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) := by ring
      rw [hf]
      linarith [ht_nonneg]

    have hR_le_one : R ≤ 1 := by
      dsimp [R]
      exact Finset.prod_le_one₀ hfac_nonneg hfac_le_one

    have hR1 :
        1 - R ≤ ∑ i ∈ Finset.range J, (1 - slice_ratio_factor n r i) := by
      have h_one_sub_prod_le_sum :
          ∀ s : Finset ℕ,
            (∀ i ∈ s, 0 ≤ slice_ratio_factor n r i) →
              (∀ i ∈ s, slice_ratio_factor n r i ≤ 1) →
                1 - (∏ i ∈ s, slice_ratio_factor n r i) ≤ ∑ i ∈ s, (1 - slice_ratio_factor n r i) := by
        intro s hnonneg hleone
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp
        | @insert a t ha ih =>
          have hnonneg_a : 0 ≤ slice_ratio_factor n r a := hnonneg a (by simp [ha])
          have hleone_a : slice_ratio_factor n r a ≤ 1 := hleone a (by simp [ha])
          have hnonneg_t : ∀ i ∈ t, 0 ≤ slice_ratio_factor n r i := by
            intro i hi
            exact hnonneg i (by simp [hi])
          have hleone_t : ∀ i ∈ t, slice_ratio_factor n r i ≤ 1 := by
            intro i hi
            exact hleone i (by simp [hi])
          have ih' := ih hnonneg_t hleone_t
          have hsum_nonneg : 0 ≤ ∑ i ∈ t, (1 - slice_ratio_factor n r i) := by
            refine Finset.sum_nonneg ?_
            intro i hi
            have : slice_ratio_factor n r i ≤ 1 := hleone_t i hi
            linarith
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          have hrewrite :
              1 - slice_ratio_factor n r a * (∏ x ∈ t, slice_ratio_factor n r x) =
                (1 - slice_ratio_factor n r a) +
                  slice_ratio_factor n r a * (1 - (∏ x ∈ t, slice_ratio_factor n r x)) := by
            ring
          rw [hrewrite]
          have hmul₁ :
              slice_ratio_factor n r a * (1 - (∏ x ∈ t, slice_ratio_factor n r x)) ≤
                slice_ratio_factor n r a * (∑ i ∈ t, (1 - slice_ratio_factor n r i)) :=
            mul_le_mul_of_nonneg_left ih' hnonneg_a
          have hmul₂ :
              slice_ratio_factor n r a * (∑ i ∈ t, (1 - slice_ratio_factor n r i)) ≤
                ∑ i ∈ t, (1 - slice_ratio_factor n r i) := by
            calc
              slice_ratio_factor n r a * (∑ i ∈ t, (1 - slice_ratio_factor n r i))
                  ≤ 1 * (∑ i ∈ t, (1 - slice_ratio_factor n r i)) := by
                    exact mul_le_mul_of_nonneg_right hleone_a hsum_nonneg
              _ = ∑ i ∈ t, (1 - slice_ratio_factor n r i) := by simp
          have hmul :
              slice_ratio_factor n r a * (1 - (∏ x ∈ t, slice_ratio_factor n r x)) ≤
                ∑ i ∈ t, (1 - slice_ratio_factor n r i) :=
            le_trans hmul₁ hmul₂
          have h' := add_le_add_left hmul (1 - slice_ratio_factor n r a)
          simpa [add_comm, add_left_comm, add_assoc] using h'
      dsimp [R]
      exact h_one_sub_prod_le_sum (Finset.range J) hfac_nonneg hfac_le_one

    have h_sum_rewrite :
        (∑ i ∈ Finset.range J, (1 - slice_ratio_factor n r i)) =
          ∑ i ∈ Finset.range J, (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      have hi_lt_n : i < n := hi.trans hJ_lt
      have hi_le_r : i ≤ r := hi.le.trans hJr
      have hsub := slice_ratio_factor_sub_one (n := n) (r := r) hr i hi_lt_n hi_le_r
      calc
        1 - slice_ratio_factor n r i = -(slice_ratio_factor n r i - 1) := by ring
        _ =
            -(-(i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i))) := by
              simp [hsub]
        _ = (i : ℝ) * ((n : ℝ) - r) / ((r : ℝ) * ((n : ℝ) - i)) := by ring

    have hsum_bound :
        ∑ i ∈ Finset.range J, (1 - slice_ratio_factor n r i) ≤
          (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) := by
      rw [h_sum_rewrite]
      exact sum_ratio_deviation_bound (n := n) (r := r) (J := J) hr hJr hrn hJ_lt

    have hR_abs :
        |R - 1| ≤ (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) := by
      have hR_le1 : R - 1 ≤ 0 := sub_nonpos.mpr hR_le_one
      have habs : |R - 1| = 1 - R := by simp [abs_of_nonpos hR_le1]
      rw [habs]
      exact le_trans hR1 hsum_bound

    have hcompare :
        (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) ≤
          (J^2 / (2 * p * (1 - p) * n)) := by
      have hnr_pos : (0 : ℝ) < (n : ℝ) - r := by
        exact sub_pos.2 (by exact_mod_cast hr_lt_n)
      have hnJ_pos : (0 : ℝ) < (n : ℝ) - J := by
        exact sub_pos.2 (by exact_mod_cast hJ_lt)
      have hfrac_le_one : ((n : ℝ) - r) / ((n : ℝ) - J) ≤ 1 := by
        have h_le : (n : ℝ) - r ≤ (n : ℝ) - J := by
          have : (J : ℝ) ≤ r := by exact_mod_cast hJr
          linarith
        exact (div_le_one hnJ_pos).2 h_le
      have hone_le : 1 ≤ (n : ℝ) / ((n : ℝ) - r) := by
        have : (n : ℝ) - r ≤ n := by linarith
        exact (one_le_div hnr_pos).2 this
      have hfrac_le : ((n : ℝ) - r) / ((n : ℝ) - J) ≤ (n : ℝ) / ((n : ℝ) - r) :=
        le_trans hfrac_le_one hone_le
      have hcoeff_nonneg : 0 ≤ (J : ℝ)^2 / (2 * (r : ℝ)) := by
        have : 0 ≤ (2 : ℝ) * (r : ℝ) := by nlinarith [le_of_lt hr_pos_real]
        exact div_nonneg (sq_nonneg _) this
      have hmain :
          (J : ℝ)^2 / (2 * (r : ℝ)) * (((n : ℝ) - r) / ((n : ℝ) - J)) ≤
            (J : ℝ)^2 / (2 * (r : ℝ)) * ((n : ℝ) / ((n : ℝ) - r)) :=
        mul_le_mul_of_nonneg_left hfrac_le hcoeff_nonneg
      have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos_real
      have hnr_ne : (n : ℝ) - r ≠ 0 := ne_of_gt hnr_pos
      have hnJ_ne : (n : ℝ) - J ≠ 0 := ne_of_gt hnJ_pos
      have hleft :
          (J : ℝ)^2 / (2 * (r : ℝ)) * (((n : ℝ) - r) / ((n : ℝ) - J)) =
            (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) := by
        field_simp [hr_ne, hnJ_ne]
      have hright :
          (J : ℝ)^2 / (2 * (r : ℝ)) * ((n : ℝ) / ((n : ℝ) - r)) =
            (J : ℝ)^2 * n / (2 * (r : ℝ) * ((n : ℝ) - r)) := by
        field_simp [hr_ne, hnr_ne]
      have hpr :
          (J : ℝ)^2 * n / (2 * (r : ℝ) * ((n : ℝ) - r)) =
            (J^2 / (2 * p * (1 - p) * n)) := by
        -- Rewrite `p = r/n` and normalize `1 - r/n = (n-r)/n`, then clear denominators.
        rw [hp]
        have h1p' : 1 - (r : ℝ) / n = ((n : ℝ) - r) / n := by
          field_simp [hn_ne]
        rw [h1p']
        field_simp [hn_ne, hnr_ne]
      have h' :
          (J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J)) ≤
            (J : ℝ)^2 * n / (2 * (r : ℝ) * ((n : ℝ) - r)) := by
        simpa [hleft, hright] using hmain
      simpa [hpr] using h'

    have hs :
        (Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r = R * (p ^ J) :=
      (div_eq_iff hprod_ne).1 hratioR
    have habs :
        |(Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r - p ^ J| = (p ^ J) * |R - 1| := by
      calc
        |(Nat.choose (n - J) (r - J) : ℝ) / Nat.choose n r - p ^ J|
            = |R * (p ^ J) - 1 * (p ^ J)| := by simp [hs]
        _ = |(R - 1) * (p ^ J)| := by ring_nf
        _ = (p ^ J) * |R - 1| := by
          rw [abs_mul, abs_of_pos hprod_pos]
          simp [mul_comm]

    rw [habs]
    have hmul_nonneg : 0 ≤ p ^ J := le_of_lt hprod_pos
    calc
      (p ^ J) * |R - 1|
          ≤ (p ^ J) * ((J : ℝ)^2 * ((n : ℝ) - r) / (2 * (r : ℝ) * ((n : ℝ) - J))) :=
            mul_le_mul_of_nonneg_left hR_abs hmul_nonneg
      _ ≤ (p ^ J) * (J^2 / (2 * p * (1 - p) * n)) :=
            mul_le_mul_of_nonneg_left hcompare hmul_nonneg
      _ = (J^2 / (2 * p * (1 - p) * n)) * (p ^ J) := by
            simp [mul_comm]

end Slice
