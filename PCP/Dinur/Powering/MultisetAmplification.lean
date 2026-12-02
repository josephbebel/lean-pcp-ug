import PCP.Dinur.Powering.FirstMoment
import PCP.Dinur.Powering.SecondMoment
import PCP.Dinur.Powering.MultisetSoundness
import PCP.Dinur.SelfLoop.Eq9Binomial

/-!
# Gap amplification by powering, for constraint graphs with multiset edges

This file proves the amplification lemma of I. Dinur, *The PCP theorem by gap amplification*
(Lemma 1.6, the powering step), for the powered graph `power G hreg t` of
`PCP.Dinur.Powering.Multiset`, in which parallel edges are kept as distinct edge occurrences
(the "occurrence model"). It is the analogue for that model of
`PoweringData.lazy_UNSAT_selfLoopPower_ge_amplified` (`PCP.Dinur.SelfLoop.Amplification`).
The proof combines the occurrence-walk first moment (`PCP.Dinur.Powering.FirstMoment`,
`expectNcountOcc_anchor_ge`, and `native_seat_readProb_ge_of_pt` from
`PCP.Dinur.Powering.Eq9`), the occurrence-walk second-moment bound
(`PCP.Dinur.Powering.SecondMoment`, `expectNcountSqOcc_le_hEN2`), the window arithmetic of
`PCP.Dinur.Amplification.Numerics`, and the abstract Paley–Zygmund step
(`PoweringData.amplification_to_unsat` / `UNSAT_power_ge_amplified_of_moments`).

## Main result

`UNSAT_power_ge_amplified_of_witness`: for a `d`-regular constraint graph `G` with self-loops
(`d ≥ 2`) carrying a signed spectral-gap witness `W` at `lam < d`,

  `∃ β > 0, ∃ T, ∀ t ≥ T, β·√t·min(G.UNSAT, 1/t) ≤ (power G hreg t).UNSAT`.

The constant `τ` of Dinur's Lemma 6.4 (from `Binomial.lemma_6_4_pointwise`) does not depend on
`t`, so `β = c₁²/c₂` with `c₁ = ((τ/(4|S|))²)/2` and `c₂ = 6 + 4/(1 - lam/d)` is fixed before
the `∀ t` quantifier. For this reason the first moment is re-derived here with `τ` chosen in
advance (`expectNcountOcc_anchor_ge_uniform`) instead of using the per-`t`
`expectNcountOcc_anchor_ge`.

The proof splits on the density `ρ` of rejected edges under the plurality decoding: the trivial
case `ρ = 0` (`min = 0`); the sparse case `0 < ρ ≤ 1/t` (`UNSAT_power_ge_amplified_of_moments`,
with the second moment from `expectNcountSqOcc_le_hEN2`); and the dense case `1/t < ρ`, which
follows Dinur's truncation of the rejecting set: the statistic is `w·Ncount` with
`w = 1/(t·ρ)`, the effective density is `ρ_w = 1/t`, the second moment is the `w²`-scaled bound
`expectZcountSqOcc_le_scaled`, and `PoweringData.amplification_to_unsat` is applied at
`ρ := 1/t`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## A first moment with the Lemma 6.4 constants fixed before `t` -/

/-- First-moment lower bound at the plurality decoding, with the pointwise constants `τ, n₀` of
Dinur's Lemma 6.4 supplied as hypotheses. These constants come from the binomial lemma and do
not depend on the graph `G`, the powered assignment, or the walk length, which is what the
uniform amplification theorem needs. -/
theorem expectNcountOcc_anchor_ge_uniform_of_pointwise [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d)
    {c τ n₀ : ℝ} (hc : moveProb d < c) (hτ0 : 0 < τ)
    (hpt : ∀ (n m : ℕ),
      n₀ < (n : ℝ) - Real.sqrt n →
      (n : ℝ) - Real.sqrt n ≤ (m : ℝ) →
      (m : ℝ) < (n : ℝ) + Real.sqrt n →
      ∀ k : ℕ, |(k : ℝ) - moveProb d * n| ≤ c * Real.sqrt n →
        k ≤ m →
        τ * Binomial.binomPMF m (moveProb d) k ≤ Binomial.binomPMF n (moveProb d) k)
    (hS : 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ))) :
    ∀ (t : ℕ) (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)), 4 ≤ t →
      (∀ i ∈ PoweringData.middleWindow t,
          (1 ≤ i - 1) ∧
          (n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
          (((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
          ((ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
          (((i - 1 : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
              / ((ballRadius t : ℝ) - moveProb d * ((i - 1 : ℕ) : ℝ)) ^ 2
            ≤ τ / (4 * (Fintype.card S : ℝ))) ∧
          (moveProb d * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ)) ∧
          (1 ≤ t - i) ∧
          (n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ)) ∧
          (((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
          ((ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) ∧
          (((t - i : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
              / ((ballRadius t : ℝ) - moveProb d * ((t - i : ℕ) : ℝ)) ^ 2
            ≤ τ / (4 * (Fintype.card S : ℝ))) ∧
          (moveProb d * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ))) →
        (((τ / (4 * (Fintype.card S : ℝ))) ^ 2) / 2) * Real.sqrt t *
            G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤
          expectNcountOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) := by
  have hd : 0 < d := by omega
  intro t sigmaTilde ht hside
  set c0 : ℝ := τ / (4 * (Fintype.card S : ℝ)) with hc0def
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  set ρ : ℝ := G.unsatFracOn (popularOpinion G hreg t sigmaTilde) with hρdef
  have hρ0 : 0 ≤ ρ := G.unsatFracOn_nonneg _
  have hper : ∀ i ∈ PoweringData.middleWindow t,
      c0 ^ 2 * ρ ≤ expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i := by
    intro i hi
    obtain ⟨hiP1, hn0P, hwP1, hwP2, hmoveP, hradP, hiS1, hn0S, hwS1, hwS2, hmoveS, hradS⟩ :=
      hside i hi
    have hi1 : 1 ≤ i := by omega
    have hit : i ≤ t := by omega
    have hdpowP : (0 : ℝ) < (d : ℝ) ^ (i - 1) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    have hdpowS : (0 : ℝ) < (d : ℝ) ^ (t - i) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    have hpref : ∀ m : V, c0 * (d : ℝ) ^ (i - 1) ≤
        (readCountSeatedOcc G hreg t sigmaTilde (i - 1) m
          (popularOpinion G hreg t sigmaTilde m) : ℝ) := by
      intro m
      have hpr := native_seat_readProb_ge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt hS
        (i - 1) hiP1 hn0P hwP1 hwP2 hmoveP hradP m
      unfold readProbSeatedOcc at hpr
      rw [le_div_iff₀ hdpowP] at hpr
      exact hpr
    have hsuf : ∀ m : V, c0 * (d : ℝ) ^ (t - i) ≤
        (readCountSeatedOcc G hreg t sigmaTilde (t - i) m
          (popularOpinion G hreg t sigmaTilde m) : ℝ) := by
      intro m
      have hsu := native_seat_readProb_ge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt hS
        (t - i) hiS1 hn0S hwS1 hwS2 hmoveS hradS m
      unfold readProbSeatedOcc at hsu
      rw [le_div_iff₀ hdpowS] at hsu
      exact hsu
    exact expectNiOcc_ge_of_marginals G hreg t sigmaTilde
      (popularOpinion G hreg t sigmaTilde) i hi1 hit hd hc0pos hpref hsuf
  rw [expectNcountOcc_eq_sum_expectNiOcc]
  have hsum : ∑ _i ∈ PoweringData.middleWindow t, (c0 ^ 2 * ρ) ≤
      ∑ i ∈ PoweringData.middleWindow t,
        expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i :=
    Finset.sum_le_sum hper
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hwin : (c0 ^ 2 / 2) * Real.sqrt t ≤ c0 ^ 2 * ((PoweringData.middleWindow t).card : ℝ) :=
    PoweringData.hwin_of_card c0 t ht hc0pos
  have hstep : (c0 ^ 2 / 2) * Real.sqrt t * ρ ≤
      ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := by
    have := mul_le_mul_of_nonneg_right hwin hρ0
    calc (c0 ^ 2 / 2) * Real.sqrt t * ρ = ((c0 ^ 2 / 2) * Real.sqrt t) * ρ := by ring
      _ ≤ (c0 ^ 2 * ((PoweringData.middleWindow t).card : ℝ)) * ρ := this
      _ = ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := by ring
  calc (c0 ^ 2 / 2) * Real.sqrt t * ρ
      ≤ ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := hstep
    _ ≤ ∑ i ∈ PoweringData.middleWindow t,
        expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i := hsum

/-- **First moment with `τ` fixed in advance.** The analogue of `expectNcountOcc_anchor_ge` in
which the constant `τ` and threshold `n₀` of Dinur's Lemma 6.4 (`Binomial.lemma_6_4_pointwise`)
are chosen before `t`: there exist `τ ∈ (0, 1)` and `n₀`, depending only on the move probability
`moveProb d` and the constant `c`, such that for every `t ≥ 4` and every powered assignment
whose middle window satisfies the side conditions of Eq. (9), the first moment
`expectNcountOcc(anchor)` is at least `((τ/(4|S|))²/2)·√t·ρ`, with `anchor := popularOpinion`
and `ρ := G.unsatFracOn anchor`. -/
theorem expectNcountOcc_anchor_ge_uniform [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d)
    {c : ℝ} (hc : moveProb d < c)
    (hS : 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ))) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      ∀ (t : ℕ) (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)), 4 ≤ t →
      (∀ i ∈ PoweringData.middleWindow t,
          (1 ≤ i - 1) ∧
          (n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
          (((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
          ((ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
          (((i - 1 : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
              / ((ballRadius t : ℝ) - moveProb d * ((i - 1 : ℕ) : ℝ)) ^ 2
            ≤ τ / (4 * (Fintype.card S : ℝ))) ∧
          (moveProb d * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ)) ∧
          (1 ≤ t - i) ∧
          (n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ)) ∧
          (((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
          ((ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) ∧
          (((t - i : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
              / ((ballRadius t : ℝ) - moveProb d * ((t - i : ℕ) : ℝ)) ^ 2
            ≤ τ / (4 * (Fintype.card S : ℝ))) ∧
          (moveProb d * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ))) →
        (((τ / (4 * (Fintype.card S : ℝ))) ^ 2) / 2) * Real.sqrt t *
            G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤
          expectNcountOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) := by
  have hp0 : 0 < moveProb d := moveProb_pos hd2
  have hp1 : moveProb d < 1 := moveProb_lt_one (by omega)
  have hd : 0 < d := by omega
  have hcpos : (0 : ℝ) < c := lt_trans hp0 hc
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hcpos
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro t sigmaTilde ht hside
  set c0 : ℝ := τ / (4 * (Fintype.card S : ℝ)) with hc0def
  have hc0pos : 0 < c0 := by rw [hc0def]; positivity
  set ρ : ℝ := G.unsatFracOn (popularOpinion G hreg t sigmaTilde) with hρdef
  have hρ0 : 0 ≤ ρ := G.unsatFracOn_nonneg _
  have hper : ∀ i ∈ PoweringData.middleWindow t,
      c0 ^ 2 * ρ ≤ expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i := by
    intro i hi
    obtain ⟨hiP1, hn0P, hwP1, hwP2, hmoveP, hradP, hiS1, hn0S, hwS1, hwS2, hmoveS, hradS⟩ :=
      hside i hi
    have hi1 : 1 ≤ i := by omega
    have hit : i ≤ t := by omega
    have hdpowP : (0 : ℝ) < (d : ℝ) ^ (i - 1) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    have hdpowS : (0 : ℝ) < (d : ℝ) ^ (t - i) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    have hpref : ∀ m : V, c0 * (d : ℝ) ^ (i - 1) ≤
        (readCountSeatedOcc G hreg t sigmaTilde (i - 1) m
          (popularOpinion G hreg t sigmaTilde m) : ℝ) := by
      intro m
      have hpr := native_seat_readProb_ge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt hS
        (i - 1) hiP1 hn0P hwP1 hwP2 hmoveP hradP m
      unfold readProbSeatedOcc at hpr
      rw [le_div_iff₀ hdpowP] at hpr
      exact hpr
    have hsuf : ∀ m : V, c0 * (d : ℝ) ^ (t - i) ≤
        (readCountSeatedOcc G hreg t sigmaTilde (t - i) m
          (popularOpinion G hreg t sigmaTilde m) : ℝ) := by
      intro m
      have hsu := native_seat_readProb_ge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt hS
        (t - i) hiS1 hn0S hwS1 hwS2 hmoveS hradS m
      unfold readProbSeatedOcc at hsu
      rw [le_div_iff₀ hdpowS] at hsu
      exact hsu
    exact expectNiOcc_ge_of_marginals G hreg t sigmaTilde
      (popularOpinion G hreg t sigmaTilde) i hi1 hit hd hc0pos hpref hsuf
  rw [expectNcountOcc_eq_sum_expectNiOcc]
  have hsum : ∑ _i ∈ PoweringData.middleWindow t, (c0 ^ 2 * ρ) ≤
      ∑ i ∈ PoweringData.middleWindow t,
        expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i :=
    Finset.sum_le_sum hper
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hwin : (c0 ^ 2 / 2) * Real.sqrt t ≤ c0 ^ 2 * ((PoweringData.middleWindow t).card : ℝ) :=
    PoweringData.hwin_of_card c0 t ht hc0pos
  have hstep : (c0 ^ 2 / 2) * Real.sqrt t * ρ ≤
      ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := by
    have := mul_le_mul_of_nonneg_right hwin hρ0
    calc (c0 ^ 2 / 2) * Real.sqrt t * ρ = ((c0 ^ 2 / 2) * Real.sqrt t) * ρ := by ring
      _ ≤ (c0 ^ 2 * ((PoweringData.middleWindow t).card : ℝ)) * ρ := this
      _ = ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := by ring
  calc (c0 ^ 2 / 2) * Real.sqrt t * ρ
      ≤ ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := hstep
    _ ≤ _ := hsum

/-! ## Second-moment positivity from a positive first moment -/

/-- **Positive first moment ⟹ positive second moment.**  Since `Ncount` is
`ℕ`-valued (`Ncount ≤ Ncount²` pointwise), `E[Ncount] > 0` forces `E[Ncount²] > 0`. -/
theorem expectNcountSq_pos_of_first_moment_pos [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (hpos : 0 < ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ)) :
    0 < ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ) ^ 2 := by
  refine lt_of_lt_of_le hpos (Finset.sum_le_sum fun x _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Nat.eq_zero_or_pos (Ncount G hreg t sigmaTilde x) with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (Ncount G hreg t sigmaTilde x : ℝ) := by exact_mod_cast h
    nlinarith [mul_nonneg (le_trans zero_le_one h1) (sub_nonneg.mpr h1)]

/-! ## The second-moment bound with a weight `w` -/

omit [Fintype S] in
/-- **`w²`-scaled occurrence second-moment bound.** For a weight `0 < w ≤ 1` and effective
density `ρ_w := w·ρ` with `ρ_w·t ≤ 1` (`ρ := G.unsatFracOn σ`), and `t ≥ 4`,

  `w²·E[Z²] ≤ (6 + 4/(1 - lam/d))·√t·ρ_w`.

The diagonal is `∑ᵢ E[Zᵢ] = L·ρ` and the off-diagonal is at most `L²ρ² + Lρ·(2/(1−r))` (as in
`expectZcountSqOcc_le`); the linear terms are absorbed using `w² ≤ w`, the quadratic term is
`w²ρ² = ρ_w²`, and `henv_arith` at `ρ_w·t ≤ 1` gives the bound. -/
theorem expectZcountSqOcc_le_scaled [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (σ : Assignment V S) (hd : 0 < d) [Nonempty V] (t : ℕ) (ht4 : 4 ≤ t)
    (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hρwt : (w * G.unsatFracOn σ) * (t : ℝ) ≤ 1) :
    w ^ 2 * expectZcountSqOcc G hreg t σ ≤
      (6 + 4 / (1 - lam / d)) * Real.sqrt t * (w * G.unsatFracOn σ) := by
  classical
  rw [expectZcountSqOcc_eq_sum G hreg t σ]
  set ρ := G.unsatFracOn σ with hρ
  set r := lam / (d : ℝ) with hr
  set L := ((PoweringData.middleWindow t).card : ℝ) with hL
  have hρ0 : 0 ≤ ρ := G.unsatFracOn_nonneg σ
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlamd : lam < (d : ℝ) := W.gap_lt
  have hr0 : 0 ≤ r := div_nonneg W.lam_nonneg hdR.le
  have hden : 0 < 1 - r := by rw [hr, sub_pos]; exact (div_lt_one hdR).mpr hlamd
  have hr1 : r < 1 := by linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hρw0 : 0 ≤ w * ρ := mul_nonneg hw0.le hρ0
  have hsplit : (∑ i ∈ PoweringData.middleWindow t,
        ∑ j ∈ PoweringData.middleWindow t, expectZiZjOcc G hreg t σ i j) =
      (∑ i ∈ PoweringData.middleWindow t, expectZiZjOcc G hreg t σ i i) +
      ∑ i ∈ PoweringData.middleWindow t,
        ∑ j ∈ (PoweringData.middleWindow t).erase i, expectZiZjOcc G hreg t σ i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (Finset.add_sum_erase _ (fun j => expectZiZjOcc G hreg t σ i j) hi).symm
  rw [hsplit, mul_add]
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
  have hoff := offdiag_sum_le_occ t (expectZiZjOcc G hreg t σ) ρ r hρ0 hr0 hr1
    (fun i hi j hj => expectZiZjOcc_le_window G hreg W σ hd t ht4 i j hi hj)
  have hLub : L ≤ Real.sqrt t + 1 := by rw [hL]; exact PoweringData.middleWindow_card_le t
  have henv := PoweringData.henv_arith L (w * ρ) r t (by omega) hL0 hLub hρw0 hρwt hden
  set K := 2 / (1 - r) with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hb_diag : w ^ 2 * (∑ i ∈ PoweringData.middleWindow t, expectZiZjOcc G hreg t σ i i)
      ≤ L * (w * ρ) := by
    rw [hdiag]
    nlinarith [mul_nonneg hL0 hρ0, hw0.le, hw1,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hw1) hw0.le) (mul_nonneg hL0 hρ0)]
  have hb_off : w ^ 2 * (∑ i ∈ PoweringData.middleWindow t,
        ∑ j ∈ (PoweringData.middleWindow t).erase i, expectZiZjOcc G hreg t σ i j)
      ≤ L ^ 2 * (w * ρ) ^ 2 + L * (w * ρ) * K := by
    have h1 : w ^ 2 * (∑ i ∈ PoweringData.middleWindow t,
          ∑ j ∈ (PoweringData.middleWindow t).erase i, expectZiZjOcc G hreg t σ i j)
        ≤ w ^ 2 * (L ^ 2 * ρ ^ 2 + L * ρ * K) := mul_le_mul_of_nonneg_left hoff (sq_nonneg w)
    refine le_trans h1 ?_
    have hquad : w ^ 2 * (L ^ 2 * ρ ^ 2) = L ^ 2 * (w * ρ) ^ 2 := by ring
    have hlin : w ^ 2 * (L * ρ * K) ≤ L * (w * ρ) * K := by
      nlinarith [mul_nonneg (mul_nonneg hL0 hρ0) hK0, hw0.le, hw1,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hw1) hw0.le) (mul_nonneg (mul_nonneg hL0 hρ0) hK0)]
    nlinarith [hquad, hlin]
  have hcombine : w ^ 2 * (∑ i ∈ PoweringData.middleWindow t, expectZiZjOcc G hreg t σ i i) +
      w ^ 2 * (∑ i ∈ PoweringData.middleWindow t,
        ∑ j ∈ (PoweringData.middleWindow t).erase i, expectZiZjOcc G hreg t σ i j) ≤
      L * (w * ρ) + (L ^ 2 * (w * ρ) ^ 2 + L * (w * ρ) * K) := by
    linarith [hb_diag, hb_off]
  exact le_trans hcombine henv

/-- **Scaled second-moment bound for `Ncount` at the plurality decoding.** Combines
`E[N²] ≤ E[Z²]` (`expectNcountSq_le_expectZcountSq`) with the scaled bound
`expectZcountSqOcc_le_scaled`, at `σ := popularOpinion`. -/
theorem expectNcountSqOcc_le_scaled_hEN2 [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (t : ℕ) (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (hd : 0 < d) [Nonempty V] (ht4 : 4 ≤ t)
    (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hρwt : (w * G.unsatFracOn (popularOpinion G hreg t sigmaTilde)) * (t : ℝ) ≤ 1) :
    w ^ 2 * (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ) ^ 2) ≤
      (6 + 4 / (1 - lam / d)) * Real.sqrt t *
        (w * G.unsatFracOn (popularOpinion G hreg t sigmaTilde)) := by
  set σ := popularOpinion G hreg t sigmaTilde with hσ
  have hconv : ∀ x : WalkIndex V d t,
      (Ncount G hreg t sigmaTilde x : ℝ) = (NcountOn G hreg t sigmaTilde σ x : ℝ) := by
    intro x; rw [hσ]; exact_mod_cast Ncount_eq_on G hreg t sigmaTilde x
  simp_rw [hconv]
  have hZeq : expectZcountSqOcc G hreg t σ =
      ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (ZcountOn G hreg t σ x : ℝ) ^ 2 := by
    rw [expectZcountSqOcc, Finset.mul_sum]
  have h1 : (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (NcountOn G hreg t sigmaTilde σ x : ℝ) ^ 2) ≤
      expectZcountSqOcc G hreg t σ := by
    rw [hZeq]; exact expectNcountSq_le_expectZcountSq G hreg t sigmaTilde σ
  have h2 : w ^ 2 * (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (NcountOn G hreg t sigmaTilde σ x : ℝ) ^ 2) ≤
      w ^ 2 * expectZcountSqOcc G hreg t σ := mul_le_mul_of_nonneg_left h1 (sq_nonneg w)
  exact le_trans h2 (expectZcountSqOcc_le_scaled G hreg W σ hd t ht4 w hw0 hw1 hρwt)

/-! ## The sparse and dense cases -/

/-- **Sparse case** `0 < ρ ≤ 1/t`, where `ρ` is the rejected-edge density of the plurality
decoding of a minimizing powered assignment. Given the first-moment bound `hEN` with constant
`c₁ > 0`, `(c₁²/(6 + 4/(1 − lam/d)))·√t·min(G.UNSAT, 1/t) ≤ (power G hreg t).UNSAT`. The proof
applies `UNSAT_power_ge_amplified_of_moments`, with the second moment from
`expectNcountSqOcc_le_hEN2`, its positivity from `expectNcountSq_pos_of_first_moment_pos`, and
`min G.UNSAT (1/t) ≤ ρ` from `UNSAT_le`. -/
theorem UNSAT_power_ge_amplified_sparse [Nonempty S] [Nonempty V]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) (hd2 : 2 ≤ d)
    {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (t : ℕ) (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (ht4 : 4 ≤ t)
    (hmin : (power G hreg t).unsatFracOn sigmaTilde = (power G hreg t).UNSAT)
    (c1 : ℝ) (hc1 : 0 < c1)
    (hEN : c1 * Real.sqrt t * G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤
      ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ))
    (hρpos : 0 < G.unsatFracOn (popularOpinion G hreg t sigmaTilde))
    (hsparse : G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤ 1 / (t : ℝ)) :
    (c1 ^ 2 / (6 + 4 / (1 - lam / d))) *
        Real.sqrt t * min G.UNSAT (1 / t) ≤ (power G hreg t).UNSAT := by
  have hd : 0 < d := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have : 0 < t := by omega
    exact_mod_cast this
  have hcard : 0 < (walkSpace G hreg t).card := by
    rw [walkSpace_card]; exact mul_pos Fintype.card_pos (pow_pos hd t)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlamd : lam < (d : ℝ) := W.gap_lt
  have hden : 0 < 1 - lam / (d : ℝ) := by rw [sub_pos]; exact (div_lt_one hdR).mpr hlamd
  have hc2pos : 0 < 6 + 4 / (1 - lam / (d : ℝ)) := by
    have : 0 < 4 / (1 - lam / (d : ℝ)) := by positivity
    linarith
  have hρt : G.unsatFracOn (popularOpinion G hreg t sigmaTilde) * (t : ℝ) ≤ 1 :=
    (le_div_iff₀ htpos).mp hsparse
  have hEN2 := expectNcountSqOcc_le_hEN2 G hreg W t sigmaTilde hd ht4 hρt
  have hEN2pos := expectNcountSq_pos_of_first_moment_pos G hreg t sigmaTilde
    (lt_of_lt_of_le
      (mul_pos (mul_pos hc1 (Real.sqrt_pos.mpr htpos)) hρpos) hEN)
  have hmin_le_rho : min G.UNSAT (1 / (t : ℝ)) ≤
      G.unsatFracOn (popularOpinion G hreg t sigmaTilde) :=
    le_trans (min_le_left _ _) (G.UNSAT_le _)
  exact UNSAT_power_ge_amplified_of_moments G hreg t sigmaTilde hmin hcard
    c1 (6 + 4 / (1 - lam / d)) (G.unsatFracOn (popularOpinion G hreg t sigmaTilde))
    hc1 hc2pos hmin_le_rho hEN hEN2pos hEN2

/-- **Dense case** `1/t < ρ`: the same conclusion as `UNSAT_power_ge_amplified_sparse`. This is
Dinur's truncation of the rejecting set, realised by the weight `w := 1/(t·ρ)` (effective
density `ρ_w = w·ρ = 1/t`): the scaled statistic `w·Ncount` is passed to
`PoweringData.amplification_to_unsat` at `rho := 1/t`. The first moment scales by linearity, the
second moment is `expectNcountSqOcc_le_scaled_hEN2`, and the rejection event is unchanged since
`{w·N > 0} = {N > 0}`. -/
theorem UNSAT_power_ge_amplified_dense [Nonempty S] [Nonempty V]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) (hd2 : 2 ≤ d)
    {lam : ℝ} (W : SignedSpectralGapWitness G d lam)
    (t : ℕ) (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (ht4 : 4 ≤ t)
    (hmin : (power G hreg t).unsatFracOn sigmaTilde = (power G hreg t).UNSAT)
    (c1 : ℝ) (hc1 : 0 < c1)
    (hEN : c1 * Real.sqrt t * G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤
      ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ))
    (hdense : (1 : ℝ) / t < G.unsatFracOn (popularOpinion G hreg t sigmaTilde)) :
    (c1 ^ 2 / (6 + 4 / (1 - lam / d))) *
        Real.sqrt t * min G.UNSAT (1 / t) ≤ (power G hreg t).UNSAT := by
  classical
  have hd : 0 < d := by omega
  set ρ := G.unsatFracOn (popularOpinion G hreg t sigmaTilde) with hρdef
  have hρ0 : 0 ≤ ρ := G.unsatFracOn_nonneg _
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have : 0 < t := by omega
    exact_mod_cast this
  have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  have hρpos : 0 < ρ := lt_trans (by positivity) hdense
  set w : ℝ := 1 / ((t : ℝ) * ρ) with hwdef
  have htρpos : 0 < (t : ℝ) * ρ := mul_pos htpos hρpos
  have hw0 : 0 < w := by rw [hwdef]; positivity
  have hwρ : w * ρ = 1 / (t : ℝ) := by rw [hwdef]; field_simp
  have htρ1 : 1 < ρ * (t : ℝ) := (div_lt_iff₀ htpos).mp hdense
  have hw1 : w ≤ 1 := by rw [hwdef, div_le_one htρpos]; nlinarith [htρ1]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlamd : lam < (d : ℝ) := W.gap_lt
  have hden : 0 < 1 - lam / (d : ℝ) := by rw [sub_pos]; exact (div_lt_one hdR).mpr hlamd
  set c2 : ℝ := 6 + 4 / (1 - lam / (d : ℝ)) with hc2def
  have hc2pos : 0 < c2 := by
    rw [hc2def]; have : 0 < 4 / (1 - lam / (d : ℝ)) := by positivity
    linarith
  have hcard : 0 < (walkSpace G hreg t).card := by
    rw [walkSpace_card]; exact mul_pos Fintype.card_pos (pow_pos hd t)
  -- scaled first moment
  have hEN_scaled : c1 * Real.sqrt t * (1 / (t : ℝ)) ≤
      ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (w * (Ncount G hreg t sigmaTilde x : ℝ)) := by
    have hrw : (∑ x ∈ walkSpace G hreg t,
          (1 / ((walkSpace G hreg t).card : ℝ)) * (w * (Ncount G hreg t sigmaTilde x : ℝ))) =
        w * ∑ x ∈ walkSpace G hreg t,
          (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hrw, ← hwρ]
    calc c1 * Real.sqrt t * (w * ρ) = w * (c1 * Real.sqrt t * ρ) := by ring
      _ ≤ w * ∑ x ∈ walkSpace G hreg t,
            (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ) :=
        mul_le_mul_of_nonneg_left hEN hw0.le
  -- scaled second moment
  have hsq_eq : (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (w * (Ncount G hreg t sigmaTilde x : ℝ)) ^ 2) =
      w ^ 2 * ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have hEN2 : (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) * (w * (Ncount G hreg t sigmaTilde x : ℝ)) ^ 2) ≤
      c2 * Real.sqrt t * (1 / (t : ℝ)) := by
    rw [hsq_eq]
    have hsc := expectNcountSqOcc_le_scaled_hEN2 G hreg W t sigmaTilde hd ht4 w hw0 hw1
      (by rw [← hρdef, hwρ]; exact le_of_eq (one_div_mul_cancel (ne_of_gt htpos)))
    rw [← hρdef, hwρ, ← hc2def] at hsc
    exact hsc
  -- second-moment positivity
  have hbasepos : 0 < ∑ x ∈ walkSpace G hreg t,
      (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos hc1 hsqrtpos) hρpos) hEN
  have hEN2pos : 0 < ∑ x ∈ walkSpace G hreg t,
      (1 / ((walkSpace G hreg t).card : ℝ)) * (w * (Ncount G hreg t sigmaTilde x : ℝ)) ^ 2 := by
    rw [hsq_eq]
    exact mul_pos (pow_pos hw0 2)
      (expectNcountSq_pos_of_first_moment_pos G hreg t sigmaTilde hbasepos)
  -- rejection event: `{0 < w·Ncount} = {0 < Ncount}`
  have hiff : ∀ x : WalkIndex V d t,
      (0 < w * (Ncount G hreg t sigmaTilde x : ℝ)) ↔ (0 < Ncount G hreg t sigmaTilde x) := by
    intro x; rw [mul_pos_iff_of_pos_left hw0, Nat.cast_pos]
  have hfe : (walkSpace G hreg t).filter
        (fun x => 0 < w * (Ncount G hreg t sigmaTilde x : ℝ)) =
      (walkSpace G hreg t).filter (fun x => 0 < Ncount G hreg t sigmaTilde x) := by
    apply Finset.filter_congr; intro x _; simp only [hiff x]
  have hrej : (∑ _x ∈ (walkSpace G hreg t).filter
        (fun x => 0 < w * (Ncount G hreg t sigmaTilde x : ℝ)),
        (1 / ((walkSpace G hreg t).card : ℝ))) ≤ (power G hreg t).UNSAT := by
    rw [hfe, PoweringData.uniform_filter_sum (walkSpace G hreg t)
      (fun x => 0 < Ncount G hreg t sigmaTilde x)]
    exact prob_Ncount_pos_le_UNSAT_power G hreg t sigmaTilde hmin hcard
  -- Paley–Zygmund step for the statistic `w·Ncount`, at `rho := 1/t`
  exact PoweringData.amplification_to_unsat
    (walkSpace G hreg t)
    (fun _ => 1 / ((walkSpace G hreg t).card : ℝ))
    (fun x => w * (Ncount G hreg t sigmaTilde x : ℝ))
    (fun x _ => by positivity)
    (fun x _ => mul_nonneg hw0.le (by positivity))
    c1 c2 (t : ℝ) G.UNSAT (1 / (t : ℝ)) (power G hreg t).UNSAT
    hc1 hc2pos (by positivity) (G.UNSAT_nonneg)
    (min_le_right _ _) hEN_scaled hEN2pos hEN2 hrej

/-! ## The amplification theorem -/

/-- **Uniform amplification constants.** For a fixed alphabet `S`, degree `d ≥ 2`, and spectral
bound `lam < d`, there are `β > 0` and `T` such that every `d`-regular constraint graph with
self-loops carrying a signed spectral-gap witness at `lam` satisfies, for all `t ≥ T`,

  `β · √t · min(G.UNSAT, 1/t) ≤ (power G hreg t).UNSAT`.

This is the occurrence-model analogue of `PoweringData.lazy_UNSAT_selfLoopPower_ge_amplified`.
The constants are `β = c₁²/c₂`, `c₁ = ((τ/(4|S|))²)/2` (with `τ` from Lemma 6.4),
`c₂ = 6 + 4/(1 − lam/d)`, and `T = max(max 4 (sizeThreshold n₀)) Tmove`. -/
theorem UNSAT_power_ge_amplified_uniform_constants [Nonempty S]
    {d : ℕ} (hd2 : 2 ≤ d) {lam : ℝ} (hlamd : lam < (d : ℝ)) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ,
      ∀ (V' : Type*) [Fintype V'] [DecidableEq V'] [Nonempty V'],
      ∀ (G : ConstraintGraph V' S) (hreg : G.IsRegular d)
        (_ : G.HasSelfLoops) (_ : SignedSpectralGapWitness G d lam)
        (t : ℕ), T ≤ t →
          β * Real.sqrt t * min G.UNSAT (1 / t) ≤ (power G hreg t).UNSAT := by
  have hd : 0 < d := by omega
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hp0 : 0 < moveProb d := moveProb_pos hd2
  have hp1 : moveProb d < 1 := moveProb_lt_one hd
  -- the constant `c` of `exists_bridge_const`
  obtain ⟨c, hcpc, hS⟩ :=
    PoweringData.exists_bridge_const hp0 hp1 (Fintype.card S) Fintype.card_pos
  -- the Lemma 6.4 constants `τ, n₀`
  have hcpos : 0 < c := lt_trans hp0 hcpc
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hcpos
  set ε : ℝ := τ / (4 * (Fintype.card S : ℝ)) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  -- second-moment constant `c₂` and first-moment constant `c₁`
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < 1 - lam / (d : ℝ) := by rw [sub_pos]; exact (div_lt_one hdR).mpr hlamd
  set c2 : ℝ := 6 + 4 / (1 - lam / (d : ℝ)) with hc2def
  have hc2pos : 0 < c2 := by
    rw [hc2def]; have : 0 < 4 / (1 - lam / (d : ℝ)) := by positivity
    linarith
  set c1 : ℝ := ε ^ 2 / 2 with hc1def
  have hc1pos : 0 < c1 := by rw [hc1def]; positivity
  -- move-tail threshold
  have hpd : moveProb d ≤ 1 - 1 / (d : ℝ) := le_of_eq rfl
  obtain ⟨Tmove, hmove_all⟩ :=
    PoweringData.moveTail_eventually hd2 hp0.le hp1.le hpd hε
  refine ⟨c1 ^ 2 / c2, ?_, max (max 4 (PoweringData.sizeThreshold n₀)) Tmove, ?_⟩
  · exact div_pos (pow_pos hc1pos 2) hc2pos
  · intro V' _ _ _ G hreg hloops W t hT
    have hT4 : 4 ≤ t :=
      le_trans (le_trans (le_max_left 4 (PoweringData.sizeThreshold n₀)) (le_max_left _ Tmove)) hT
    have hTsz : PoweringData.sizeThreshold n₀ ≤ t :=
      le_trans (le_trans (le_max_right 4 (PoweringData.sizeThreshold n₀)) (le_max_left _ Tmove)) hT
    have hTm : Tmove ≤ t :=
      le_trans (le_max_right (max 4 (PoweringData.sizeThreshold n₀)) Tmove) hT
    have htpos : (0 : ℝ) < (t : ℝ) := by
      have : 0 < t := by omega
      exact_mod_cast this
    -- minimizing powered assignment
    obtain ⟨sigmaTilde, hmin⟩ := (power G hreg t).exists_unsatFracOn_eq_UNSAT
    have hρ0 : 0 ≤ G.unsatFracOn (popularOpinion G hreg t sigmaTilde) :=
      G.unsatFracOn_nonneg _
    -- side conditions on the middle window
    have hside : ∀ i ∈ PoweringData.middleWindow t,
        (1 ≤ i - 1) ∧
        (n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
        (((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
        ((ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
        (((i - 1 : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
            / ((ballRadius t : ℝ) - moveProb d * ((i - 1 : ℕ) : ℝ)) ^ 2 ≤ ε) ∧
        (moveProb d * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ)) ∧
        (1 ≤ t - i) ∧
        (n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ)) ∧
        (((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
        ((ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) ∧
        (((t - i : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
            / ((ballRadius t : ℝ) - moveProb d * ((t - i : ℕ) : ℝ)) ^ 2 ≤ ε) ∧
        (moveProb d * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ)) := by
      intro i hi
      obtain ⟨_hi1, _hit, hiP1, hiS1⟩ := PoweringData.middleWindow_hi_bounds t hT4 hi
      obtain ⟨hn0P, hwP1, hwP2⟩ := PoweringData.middleWindow_sqrt_size_prefix n₀ t hTsz i hi
      obtain ⟨hn0S, hwS1, hwS2⟩ := PoweringData.middleWindow_sqrt_size_suffix n₀ t hTsz i hi
      obtain ⟨hmoveP, hradP, hmoveS, hradS⟩ := hmove_all t hTm i hi
      exact ⟨hiP1, hn0P, hwP1, hwP2, hmoveP, hradP, hiS1, hn0S, hwS1, hwS2, hmoveS, hradS⟩
    -- the first-moment bound `hEN`, as required by `UNSAT_power_ge_amplified_of_moments`
    have hEN : c1 * Real.sqrt t * G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤
        ∑ x ∈ walkSpace G hreg t,
          (1 / ((walkSpace G hreg t).card : ℝ)) * (Ncount G hreg t sigmaTilde x : ℝ) := by
      rw [← expectNcountOcc_popularOpinion_eq G hreg t sigmaTilde]
      exact expectNcountOcc_anchor_ge_uniform_of_pointwise G hreg hloops hd2 hcpc hτ0 hpt hS
        t sigmaTilde hT4 hside
    -- density split
    by_cases hρle : G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤ 1 / (t : ℝ)
    · rcases eq_or_lt_of_le hρ0 with hρ0eq | hρpos
      · -- ρ = 0: min = 0, LHS = 0 ≤ UNSAT(power)
        have hUle := G.UNSAT_le (popularOpinion G hreg t sigmaTilde)
        rw [← hρ0eq] at hUle
        have hU0 : G.UNSAT = 0 := le_antisymm hUle (G.UNSAT_nonneg)
        have hmin0 : min G.UNSAT (1 / (t : ℝ)) = 0 := by
          rw [hU0, min_eq_left (by positivity)]
        rw [hmin0, mul_zero]
        exact ConstraintGraph.UNSAT_nonneg _
      · exact UNSAT_power_ge_amplified_sparse G hreg hd2 W t sigmaTilde hT4 hmin
          c1 hc1pos hEN hρpos hρle
    · push Not at hρle
      exact UNSAT_power_ge_amplified_dense G hreg hd2 W t sigmaTilde hT4 hmin
        c1 hc1pos hEN hρle

/-- **Gap amplification by powering (Dinur, Lemma 1.6), occurrence model.** For a `d`-regular
constraint graph `G` with self-loops (`d ≥ 2`) carrying a signed spectral-gap witness `W` at
`lam < d`, there are `β > 0` and a threshold `T` such that for all `t ≥ T`,

  `β · √t · min(G.UNSAT, 1/t) ≤ (power G hreg t).UNSAT`.

The constants come from `UNSAT_power_ge_amplified_uniform_constants`, so they depend only on `d`,
the alphabet, and `lam`. -/
theorem UNSAT_power_ge_amplified_of_witness [Nonempty S] [Nonempty V]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) {lam : ℝ}
    (W : SignedSpectralGapWitness G d lam) :
    ∃ β : ℝ, 0 < β ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      β * Real.sqrt t * min G.UNSAT (1 / t) ≤ (power G hreg t).UNSAT := by
  obtain ⟨β, hβ, T, hT⟩ :=
    UNSAT_power_ge_amplified_uniform_constants (S := S) hd2 W.gap_lt
  exact ⟨β, hβ, T, fun t ht => hT V G hreg hloops W t ht⟩

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
