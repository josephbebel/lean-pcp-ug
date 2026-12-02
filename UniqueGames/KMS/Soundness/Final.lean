import UniqueGames.KMS.Soundness.BlockStrategy
import UniqueGames.KMS.Outer.LegitimateMass
import UniqueGames.KMS.Outer.HardCoordinate

/-!
# KMS: soundness for a fixed source instance

This file completes the soundness argument of the Khot–Minzer–Safra (KMS) reduction for one
source instance. A `(j, δ)` coloring of the block game yields strategies for the outer points game
with value at least a positive quantity `p` (the paper's `p(j, δ, ell)`), while parallel
repetition (Rao's theorem), conditioned on the event that the sampled equations form a legitimate
tuple, bounds that value from above. The only dependence on the source size is through the loss
`241 k (k - 1) / (2 |E|)` in the legitimacy probability, so once the instance has enough equations
the two bounds contradict each other
(`exists_kms_conditioned_soundness_boundary_of_jDeltaColoring`).
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Games
open GlobalColoring
open UniqueGames.KMS.TransitiveGame Games.Rao

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E]

/-- The lower bound `p(j, δ, ell) = (δ/2) · (α ell / 2) · (C/4) · (1 - 2^q / 2^k) · C / (8j)` on
the value of the points-game strategies extracted from a `(j, δ)` coloring. -/
def kmsPointsLowerEndpoint
    (δ : ℝ) (α : ℕ → ℝ) (C : ℝ) (j q ell k : ℕ) : ℝ :=
  (δ / 2) *
    ((α ell / 2) * (C / 4) *
      (1 - (2 : ℝ) ^ q / 2 ^ k)) *
    (C / (8 * (j : ℝ)))

/-- `kmsPointsLowerEndpoint` with the factor `1 - 2^q / 2^k` replaced by `1/2`, its lower bound for
`k ≥ q + 1` (`kmsPointsLowerEndpointHalf_le`). It does not depend on `k`, so the thresholds on `k`
and on the source size can be chosen from it before `k` is fixed. -/
def kmsPointsLowerEndpointHalf
    (δ : ℝ) (α : ℕ → ℝ) (C : ℝ) (j ell : ℕ) : ℝ :=
  (δ / 2) *
    ((α ell / 2) * (C / 4) * (1 / 2 : ℝ)) *
    (C / (8 * (j : ℝ)))

theorem kmsPointsLowerEndpointHalf_le
    {δ : ℝ} {α : ℕ → ℝ} {C : ℝ} {j q ell k : ℕ}
    (hδ : 0 ≤ δ) (hα : 0 ≤ α ell) (hC : 0 ≤ C) (hj : 1 ≤ j)
    (hqk : q + 1 ≤ k) :
    kmsPointsLowerEndpointHalf δ α C j ell ≤
      kmsPointsLowerEndpoint δ α C j q ell k := by
  have hpow : (2 : ℝ) ^ (q + 1) ≤ 2 ^ k := by
    exact pow_le_pow_right₀ (by norm_num) hqk
  have hpow' : (2 : ℝ) * (2 : ℝ) ^ q ≤ 2 ^ k := by
    simpa [pow_succ, mul_comm] using hpow
  have hratio : (2 : ℝ) ^ q / 2 ^ k ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hpow']
  have hfactor : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ q / 2 ^ k := by
    linarith
  have hjpos : 0 < j := by omega
  have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
  have hpref : 0 ≤
      (δ / 2) * ((α ell / 2) * (C / 4)) * (C / (8 * (j : ℝ))) := by
    positivity
  dsimp [kmsPointsLowerEndpointHalf, kmsPointsLowerEndpoint]
  calc
    (δ / 2) * ((α ell / 2) * (C / 4) * (1 / 2 : ℝ)) *
          (C / (8 * (j : ℝ))) =
        ((δ / 2) * ((α ell / 2) * (C / 4)) *
          (C / (8 * (j : ℝ)))) * (1 / 2 : ℝ) := by ring
    _ ≤ ((δ / 2) * ((α ell / 2) * (C / 4)) *
          (C / (8 * (j : ℝ)))) *
        (1 - (2 : ℝ) ^ q / 2 ^ k) := by
      exact mul_le_mul_of_nonneg_left hfactor hpref
    _ = (δ / 2) * ((α ell / 2) * (C / 4) *
          (1 - (2 : ℝ) ^ q / 2 ^ k)) *
        (C / (8 * (j : ℝ))) := by ring

/-- The loss `241 k (k - 1) / (2N)` in the probability that `k` independent uniform equations of a
regular instance with `N` equations form a legitimate tuple (see
`iid_uniform_legitImage_prob_ge_of_regular`). -/
def kmsLegitimacyLoss (k N : ℕ) : ℝ :=
  (241 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / (2 * (N : ℝ))

/-- The source-size threshold: for `s < 1` and `p > 0` there is `m₀` such that every `m ≥ m₀`
satisfies `482 k ≤ (1 - s) m` and `kmsLegitimacyLoss k m < p / 8`. -/
theorem exists_kms_source_cardinality_threshold
    {s p : ℝ} (hs1 : s < 1) (hp : 0 < p) (k : ℕ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < p / 8 := by
  have hden : 0 < 1 - s := by linarith
  let A : ℝ := (482 : ℝ) * (k : ℝ) / (1 - s)
  let B : ℝ := (964 : ℝ) * (k : ℝ) * ((k - 1 : ℕ) : ℝ) / p
  let m₀ : ℕ := ⌈max A B⌉₊ + 1
  refine ⟨m₀, ?_⟩
  intro m hm
  have hm0pos : 0 < m₀ := by
    dsimp [m₀]
    omega
  have hmposNat : 0 < m := lt_of_lt_of_le hm0pos hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmposNat
  have hceil : max A B ≤ (⌈max A B⌉₊ : ℝ) := by
    exact Nat.le_ceil _
  have hceilLt : (⌈max A B⌉₊ : ℝ) < (m : ℝ) := by
    have hnat : ⌈max A B⌉₊ < m := by
      dsimp [m₀] at hm
      omega
    exact_mod_cast hnat
  have hmaxLt : max A B < (m : ℝ) := hceil.trans_lt hceilLt
  have hAm : A ≤ (m : ℝ) := (le_max_left A B).trans hmaxLt.le
  have hBm : B < (m : ℝ) := (le_max_right A B).trans_lt hmaxLt
  have hsize : (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) := by
    dsimp [A] at hAm
    have hAm' := (div_le_iff₀ hden).1 hAm
    simpa [mul_comm] using hAm'
  have hloss : kmsLegitimacyLoss k m < p / 8 := by
    dsimp [B] at hBm
    have hBm' := (div_lt_iff₀ hp).1 hBm
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).2
    nlinarith [hBm']
  exact ⟨hsize, hloss⟩

/-- The gap `(β/3) · 2^{-q} · (1 - s)/2` of the one-round points game below `1`, the input gap
for Rao's parallel repetition theorem. -/
def kmsOneShotGap (s β : ℝ) (q : ℕ) : ℝ :=
  (β / 3) * ((1 : ℝ) / (2 : ℝ) ^ q) * ((1 - s) / 2)

/-- For `p > 0` and `ε > 0`, the parallel repetition bound `exp (-(α_Rao ε² / 2) k)` is below
`p / 4` for all large `k`. The repetition count is chosen after `p` is fixed. -/
theorem exists_kms_rao_exponential_threshold
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * k) < p / 4 := by
  have ha : 0 < raoTheorem4RealAlpha * ε ^ 2 / 2 := by
    have hrao := raoTheorem4RealAlpha_pos
    positivity
  obtain ⟨T, -, hTexp⟩ :=
    exists_target_of_exp_lt (c := raoTheorem4RealAlpha * ε ^ 2 / 2)
      (ε := p / 4) (by positivity) (by positivity) 0
  have hTexp' : Real.exp (-(raoTheorem4RealAlpha * ε ^ 2 / 2) * T) < p / 4 := by
    simpa [Real.exp_zero, ha] using hTexp
  refine ⟨⌈T⌉₊, ?_⟩
  intro k hk
  have hceil : (⌈T⌉₊ : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have hTk : T ≤ (k : ℝ) := (Nat.le_ceil T).trans hceil
  have harg :
      -(raoTheorem4RealAlpha * ε ^ 2 / 2) * (k : ℝ) ≤
        -(raoTheorem4RealAlpha * ε ^ 2 / 2) * T := by
    nlinarith [ha, hTk]
  exact (Real.exp_le_exp.2 harg).trans_lt hTexp'

/-- The threshold on `k` for the block form of parallel repetition: for all large `k`,
`6 ≤ β k / 2^q` and `exp (-(α_Rao ε₀² / 2) · ⌊k / outerBlockLen β q⌋) < p / 4`. -/
theorem exists_kms_block_exponential_threshold
    {p ε₀ β : ℝ} (hp : 0 < p) (hε0 : 0 < ε₀)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (q : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      6 ≤ β * (k : ℝ) / (2 : ℝ) ^ q ∧
        Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) < p / 4 := by
  have ha : 0 < raoTheorem4RealAlpha * ε₀ ^ 2 / 2 := by
    have hrao := raoTheorem4RealAlpha_pos
    positivity
  obtain ⟨T, hT, hTexp⟩ :=
    exists_target_of_exp_lt ha (by positivity : (0 : ℝ) < p / 4) 0
  let K : ℝ := max 6 (6 * T)
  let X : ℝ := (2 : ℝ) ^ q * K / β
  let k₀ : ℕ := ⌈X⌉₊ + 1
  refine ⟨k₀, ?_⟩
  intro k hk
  have hceilNat : ⌈X⌉₊ < k := by
    dsimp [k₀] at hk
    omega
  have hceil : (⌈X⌉₊ : ℝ) < (k : ℝ) := by
    exact_mod_cast hceilNat
  have hX : X < (k : ℝ) := (Nat.le_ceil X).trans_lt hceil
  have h2q : 0 < (2 : ℝ) ^ q := by positivity
  have hX' : (2 : ℝ) ^ q * K < (k : ℝ) * β := by
    apply (div_lt_iff₀ hβ0).mp
    simpa [X] using hX
  have hK : K < β * (k : ℝ) / (2 : ℝ) ^ q := by
    apply (lt_div_iff₀ h2q).2
    nlinarith [hX']
  have hKle : K ≤ β * (k : ℝ) / (2 : ℝ) ^ q := hK.le
  have h6 : (6 : ℝ) ≤ β * (k : ℝ) / (2 : ℝ) ^ q := by
    exact (show (6 : ℝ) ≤ K by
      dsimp [K]
      exact le_max_left _ _).trans hKle
  have h6T : 6 * T ≤ β * (k : ℝ) / (2 : ℝ) ^ q := by
    exact (show 6 * T ≤ K by
      dsimp [K]
      exact le_max_right _ _).trans hKle
  have hfloor := outerBlockLen_div_lower hβ0 hβ1 q k h6
  have hTfloor : T ≤ ((k / outerBlockLen β q : ℕ) : ℝ) := by
    have hTblock : T ≤ β * (k : ℝ) / (2 : ℝ) ^ q / 6 := by
      nlinarith [h6T]
    exact hTblock.trans hfloor
  have harg :
      -(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ) ≤
        -(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) * T := by
    nlinarith [ha, hTfloor]
  have hTexp' :
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) * T) < p / 4 := by
    simpa [Real.exp_zero] using hTexp
  refine ⟨h6, ?_⟩
  exact (Real.exp_le_exp.2 harg).trans_lt hTexp'

/-- The final scalar comparison: if `x < p / 4`, `η < p / 8` and `0 < p ≤ 1`, then
`x + η < p (1 - η)`, so `(x + η) / (1 - η) < p`. -/
theorem kms_conditioned_margin_of_small_loss
    {p η x : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hexp : x < p / 4) (hloss : η < p / 8) :
    x + η < p * (1 - η) := by
  have hη : η < (1 : ℝ) / 8 := by
    exact lt_of_lt_of_le hloss (by nlinarith)
  have hprod : 0 < p * ((1 : ℝ) / 8 - η) := by
    exact mul_pos hp (by linarith)
  have hright : 7 * p / 8 < p * (1 - η) := by
    nlinarith [hprod]
  have hleft : x + η < 3 * p / 8 := by
    linarith
  linarith

open Games.Rao
open Classical in
/-- Soundness for one source instance: if `inst` is regular with every assignment satisfying at
most an `s` fraction of its equations, then, assuming `GrassmannMain2`, a `(j, δ)` coloring of
its block game gives parameters and thresholds, including a source-size threshold `m₀`, such that
under the stated conditions on `ell` and `k` the instance has fewer than `m₀` equations. The
threshold `m₀` is given explicitly by its defining property (the conclusion's `∀ m ≥ m₀` clause).
-/
theorem exists_kms_conditioned_soundness_boundary_of_jDeltaColoring
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {s β : ℝ} {j ell k : ℕ} {δ : ℝ}
    (hs1 : s < 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hthin : inst.PairwiseThin)
    (Assigned : Finset (GlobalBlockVertex inst ell k))
    (F : ∀ U : Finset E, ∀ v : BlockVertex inst ell k U,
      Finset (BlockColor inst ell k U v))
    (hell : 1 ≤ ell)
    (hColor :
      JDeltaColoring (globalBlockGame hthin hell) Assigned
        (globalBlockFixedList F) j δ)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hlegit : (legitTuples inst k).Nonempty)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s) :
    ∃ q : ℕ, ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
      ∃ θ : ℝ, ∃ k₀ : ℕ, ∃ n₀ : ℕ, ∃ kExp m₀ : ℕ,
        0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
        0 < θ ∧
        (ell₀ ≤ ell →
          max k₀ kExp ≤ k →
          n₀ ≤ 2 * k →
          Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
          (∀ m : ℕ, m₀ ≤ m →
            (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
              kmsLegitimacyLoss k m <
                kmsPointsLowerEndpoint δ α C j q ell k / 8) ∧
          (m₀ ≤ Fintype.card E → False)) := by
  have : Nonempty E := by
    rcases hlegit with ⟨U, hU⟩
    have hcard : U.card = k := card_of_mem_legitTuples hU
    have hUpos : 0 < U.card := by omega
    rcases Finset.card_pos.mp hUpos with ⟨e, -⟩
    exact ⟨e⟩
  have hs0 : 0 ≤ s := nonneg_of_satFrac_le hsat
  obtain ⟨q, C, α, ell₀, θ, k₀, n₀, hC0, hC1, hα, hθ, hthreshold⟩ :=
    exists_points_strategy_of_jDeltaColoring_of_GrassmannMain2_numeric
      (hMain2 := hMain2) (inst := inst) (β := β) (j := j) (ell := ell)
      (k := k) (δ := δ) hβ0 hβ1 hthin Assigned F hell hColor hj hδ hlegit
  let p : ℝ := kmsPointsLowerEndpoint δ α C j q ell k
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hαell : 0 < α ell := (hα ell).1
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  let ε₀ : ℝ := (1 - s) / 6
  have hε0' : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hε1' : ε₀ ≤ 1 := by
    dsimp [ε₀]
    nlinarith
  obtain ⟨kExpRaw, hExpThreshold⟩ :=
    exists_kms_block_exponential_threshold hp₀ hε0' hβpos hβ1 q
  let kExp : ℕ := max (q + 1) kExpRaw
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
  refine ⟨q, C, α, ell₀, θ, k₀, n₀, kExp, m₀,
    hC0, hC1, hα, hθ, ?_⟩
  intro hEll hK hN hscale
  have hkExp : kExp ≤ k := le_trans (le_max_right _ _) hK
  have hqk : q + 1 ≤ k := by
    exact le_trans (le_max_left _ _) hkExp
  have hkExpRaw : kExpRaw ≤ k := by
    exact le_trans (le_max_right _ _) hkExp
  have hp₀p : p₀ ≤ p := by
    dsimp [p₀, p]
    exact kmsPointsLowerEndpointHalf_le
      hδ.le (hα ell).1.le hC0.le hj hqk
  have hp : 0 < p := lt_of_lt_of_le hp₀ hp₀p
  refine ⟨?_, ?_⟩
  · intro m hm
    have hsource := hm₀ m hm
    have hp₀p8 : p₀ / 8 ≤ p / 8 := by nlinarith [hp₀p]
    simpa [p] using ⟨hsource.1, hsource.2.trans_le hp₀p8⟩
  · intro hmE
    have hsource := hm₀ (Fintype.card E) hmE
    have hsize := hsource.1
    have hLoss₀ := hsource.2
    have hp₀p8 : p₀ / 8 ≤ p / 8 := by nlinarith [hp₀p]
    have hLoss : kmsLegitimacyLoss k (Fintype.card E) < p / 8 :=
      hLoss₀.trans_le hp₀p8
    have hN0 : 0 ≤ (Fintype.card E : ℝ) := by positivity
    have hsizeN : (482 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ) := by
      calc
        (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (Fintype.card E : ℝ) := hsize
        _ ≤ 1 * (Fintype.card E : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hN0
        _ = (Fintype.card E : ℝ) := by ring
    have hsmall : (241 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ) := by
      linarith [hsizeN]
    have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hK
    obtain ⟨s₁, s₂, -, hlower⟩ :=
      hthreshold hEll hk₀ hN hscale
    have hlower' : p ≤ pointsValue inst β q k s₁ s₂ := by
      simpa [p, kmsPointsLowerEndpoint] using hlower
    have hp1 : p ≤ 1 := by
      exact hlower'.trans (pointsValue_le_one hβ0 hβ1 hlegit s₁ s₂)
    have hLoss0 : kmsLegitimacyLoss k (Fintype.card E) < 1 := by
      have hp8 : p / 8 ≤ (1 : ℝ) / 8 := by nlinarith
      have hsmallLoss : kmsLegitimacyLoss k (Fintype.card E) < (1 : ℝ) / 8 :=
        hLoss.trans_le hp8
      linarith
    have hgap := pointBaseGame_parallelRepeat_value_le_outerBlockLen_gap
      hs1 hβ0 hβ1 hβpos inst q hsat
    have hExp :
        Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) < p / 4 := by
      have hExp' := hExpThreshold k hkExpRaw
      have hp₀p4 : p₀ / 4 ≤ p / 4 := by nlinarith [hp₀p]
      exact hExp'.2.trans_le hp₀p4
    have hmargin :
        Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) +
            kmsLegitimacyLoss k (Fintype.card E) <
          p * (1 - kmsLegitimacyLoss k (Fintype.card E)) := by
      exact kms_conditioned_margin_of_small_loss hp hp1 hExp hLoss
    have hupper := pointsValue_le_repeatedGame_block_exp_conditioned_of_regular
      (inst := inst) (β := β) (q := q) (k := k)
      hβ0 hβ1 hlegit (ε₀ := ε₀) hε0' hε1' hgap hreg hsmall hLoss0 s₁ s₂
    have hupper' :
        pointsValue inst β q k s₁ s₂ ≤
          (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
              ((k / outerBlockLen β q : ℕ) : ℝ)) +
            kmsLegitimacyLoss k (Fintype.card E)) /
            (1 - kmsLegitimacyLoss k (Fintype.card E)) := by
      simpa [kmsLegitimacyLoss] using hupper
    have hden : 0 < 1 - kmsLegitimacyLoss k (Fintype.card E) := by
      linarith
    have hquot :
        (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
            ((k / outerBlockLen β q : ℕ) : ℝ)) +
          kmsLegitimacyLoss k (Fintype.card E)) /
            (1 - kmsLegitimacyLoss k (Fintype.card E)) < p := by
      apply (div_lt_iff₀ hden).2
      exact hmargin
    exact (not_lt_of_ge hlower') (hupper'.trans_lt hquot)
end OuterPoints
end UniqueGames.KMS
