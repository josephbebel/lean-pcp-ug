import UniqueGames.KMS.Soundness.SourceFamily

/-!
# Khot–Minzer–Safra (KMS): soundness for an arbitrary regular source instance

The soundness argument of the KMS reduction is usually applied to the disjoint copy indexed by a
product. The argument itself uses only that the source 3Lin instance is regular, that it has a
legitimate `k`-tuple of equations, that every assignment satisfies at most an `s` fraction of its
equations, and the two inequalities on the number of equations and on the legitimacy loss. This
file proves the soundness statement `noJDeltaColoring_of_regular_sourceSize` under exactly these
hypotheses, for any source instance. It is applied to the copied source instance whose variables
and equations are indexed by `Fin` (`UniqueGames.KMS.ExplicitGame.CopiedSoundness`).
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Games
open Grassmann.Pseudorandom
open GlobalColoring
open TransitiveGame

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι]
  [DecidableEq E] [Fintype E]

open Boolean Grassmann Games.Rao
open Classical in
/-- Soundness of the KMS reduction at fixed parameters, for any regular 3Lin instance: if every
assignment satisfies at most an `s < 1` fraction of the equations, the instance has a legitimate
`k`-tuple, the number of equations is at least `482 k / (1 - s)`, the legitimacy loss and the
parallel-repetition exponential are small compared with the points lower endpoint, and the
Grassmann hypothesis `hMainAtGeneric` holds, then the global block game has no `(j, δ)` list
coloring.

This is `noJDeltaColoring_of_disjointCopy_of_sourceSize` for an arbitrary source type. The proof
extracts a points strategy from a coloring (`exists_points_strategy_of_fixed_parameters_at`), so
the points value is at least the lower endpoint, and contradicts this with the conditioned
parallel-repetition upper bound
(`pointsValue_le_repeatedGame_block_exp_conditioned_of_regular`).
-/
theorem noJDeltaColoring_of_regular_sourceSize
    {inst : ThreeLin ι E} {s β : ℝ} {j ell k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24)
    (hNum :
      (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α ell / 2 ≤
            (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))))
    (nMain : ℕ) (hNMain : nMain ≤ 2 * k)
    (hMainAtGeneric :
      ∀ n ≥ nMain, ∀ (V : Type u)
        [AddCommGroup V] [Module F2 V] [Finite V] [Fintype V]
        [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
          IsGrassmannListAssignment ell j (δ / 2) S F →
          α ell ≤ Probability.avg (fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
              C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0))
    (hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (hreg : inst.IsRegular)
    (hlegit : (legitTuples inst k).Nonempty)
    (hsat : ∀ y : Space ι, inst.satFrac y ≤ s)
    (hsize : (482 : ℝ) * (k : ℝ) ≤
      (1 - s) * (Fintype.card E : ℝ))
    (hLoss₀ : kmsLegitimacyLoss k (Fintype.card E) <
      kmsPointsLowerEndpointHalf δ α C j ell / 8) :
    ¬ ∃ (Assigned : Finset (GlobalBlockVertex inst ell k))
          (F : ∀ U : Finset E,
            ∀ v : BlockVertex inst ell k U,
              Finset (BlockColor inst ell k U v)),
        JDeltaColoring
          (globalBlockGame hreg.thin hell)
          Assigned (globalBlockFixedList F) j δ := by
  have hαell : 0 < α ell := (hα ell).1
  have hqk : q < k := by omega
  have hpow_lt : (2 : ℝ) ^ q < 2 ^ k := by
    exact pow_lt_pow_right₀ (by norm_num) hqk
  have hratio : (2 : ℝ) ^ q / 2 ^ k < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    simpa using hpow_lt
  have hfactor : 0 < 1 - (2 : ℝ) ^ q / 2 ^ k := by
    linarith
  have hjpos : 0 < j := by omega
  have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
  have hqkSucc : q + 1 ≤ k := by omega
  let p : ℝ := kmsPointsLowerEndpoint δ α C j q ell k
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    positivity
  have hp₀p : p₀ ≤ p := by
    dsimp [p₀, p]
    exact kmsPointsLowerEndpointHalf_le
      hδ.le hαell.le hC0.le hj hqkSucc
  have hp : 0 < p := by
    exact lt_of_lt_of_le hp₀ hp₀p
  let : Nonempty E := by
    rcases hlegit with ⟨U, hU⟩
    have hcardU : U.card = k := card_of_mem_legitTuples hU
    have hUpos : 0 < U.card := by omega
    rcases Finset.card_pos.mp hUpos with ⟨e, -⟩
    exact ⟨e⟩
  have hp₀p8 : p₀ / 8 ≤ p / 8 := by nlinarith [hp₀p]
  have hLoss : kmsLegitimacyLoss k (Fintype.card E) < p / 8 :=
    hLoss₀.trans_le hp₀p8
  have hs0 : 0 ≤ s := nonneg_of_satFrac_le hsat
  have hN0 : 0 ≤ (Fintype.card E : ℝ) := by positivity
  have hsizeN : (482 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ) := by
    calc
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (Fintype.card E : ℝ) := hsize
      _ ≤ 1 * (Fintype.card E : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hN0
      _ = (Fintype.card E : ℝ) := by ring
  have hsmall : (241 : ℝ) * (k : ℝ) ≤ (Fintype.card E : ℝ) := by
    linarith
  let ε₀ : ℝ := (1 - s) / 6
  have hε0 : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hε1 : ε₀ ≤ 1 := by
    dsimp [ε₀]
    nlinarith [hs0]
  have hMainAt2 := hMainAtGeneric (2 * k) hNMain
  have hMainAtSource :=
    commonGrassmann_blockLuckyWindow_at_parameters
      (inst := inst) (j := j) (k := k) (δ := δ / 2)
      (q := q) (C := C) (α := α) (ell := ell) (n := 2 * k) hMainAt2
  rintro ⟨Assigned, F, hColor⟩
  obtain ⟨s₁, s₂, -, hlower⟩ :=
    exists_points_strategy_of_fixed_parameters_at
      (inst := inst) (β := β) (j := j) (ell := ell)
      (k := k) (δ := δ) (q := q) (C := C) (α := α)
      hC0 hC1 hα hβ0 hβ1 hreg.thin Assigned F hell hColor hj hδ
      hlegit hellk hscaleHalf hPow hNum hMainAtSource
  have hlower' : p ≤ pointsValue inst β q k s₁ s₂ := by
    simpa [p, kmsPointsLowerEndpoint] using hlower
  have hp1 : p ≤ 1 :=
    hlower'.trans (pointsValue_le_one hβ0 hβ1 hlegit s₁ s₂)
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
    have hExp₀ :
        Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
            ((k / outerBlockLen β q : ℕ) : ℝ)) < p₀ / 4 := by
      simpa [ε₀, p₀, kmsPointsLowerEndpointHalf] using hBlockExp
    have hp₀p4 : p₀ / 4 ≤ p / 4 := by nlinarith [hp₀p]
    exact hExp₀.trans_le hp₀p4
  have hmargin :
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) +
          kmsLegitimacyLoss k (Fintype.card E) <
        p * (1 - kmsLegitimacyLoss k (Fintype.card E)) := by
    exact kms_conditioned_margin_of_small_loss hp hp1 hExp hLoss
  have hupper := pointsValue_le_repeatedGame_block_exp_conditioned_of_regular
    inst β q k hβ0 hβ1 hlegit (ε₀ := ε₀) hε0 hε1 hgap hreg hsmall hLoss0 s₁ s₂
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
