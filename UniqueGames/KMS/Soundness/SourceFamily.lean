import UniqueGames.KMS.SourceBlowup
import UniqueGames.KMS.Soundness.ColoringBridge
import UniqueGames.KMS.Outer.HardCoordinate

/-!
# KMS: soundness for the copied source instance

The Khot–Minzer–Safra (KMS) reduction applies its construction to `r` disjoint copies of the
source 3-Lin instance, which preserves regularity and the satisfiable fraction while making the
number of equations as large as the soundness argument needs. This file shows that, at fixed
parameters and for `r` large enough, the block game of the copied instance has no `(j, δ)`
coloring when the source is sound. The remaining asymptotic input is the parallel repetition
inequality `hBlockExp` (Rao's theorem) at the lower bound `kmsPointsLowerEndpointHalf`.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open SourceBlowup
open Games
open Grassmann.Pseudorandom
open GlobalColoring
open TransitiveGame

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι]
  [DecidableEq E] [Fintype E]

open Boolean Grassmann Games.Rao
open Classical in
/-- Soundness at fixed parameters for an explicit copy count `r`: if every assignment of the
copied instance satisfies at most an `s` fraction of its equations and the copied instance is
large enough (`hsize`, `hLoss₀`), then the block game of `disjointCopy r inst` has no `(j, δ)`
coloring.

The proof extracts points-game strategies from a putative coloring with value at least
`kmsPointsLowerEndpoint`, and contradicts the conditioned parallel repetition upper bound. The
Grassmann estimate `hMainAtGeneric` is quantified over all spaces before the copy is formed, and
`hBlockExp` is the block parallel repetition premise at the lower bound
`kmsPointsLowerEndpointHalf`. -/
theorem noJDeltaColoring_of_disjointCopy_of_sourceSize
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
    (r : ℕ)
    (hcopyreg : (disjointCopy r inst).IsRegular)
    (hcopylegit : (legitTuples (disjointCopy r inst) k).Nonempty)
    (hcopysat : ∀ y : Space (Fin r × ι),
      (disjointCopy r inst).satFrac y ≤ s)
    (hsize : (482 : ℝ) * (k : ℝ) ≤
      (1 - s) * (Fintype.card (Fin r × E) : ℝ))
    (hLoss₀ : kmsLegitimacyLoss k (Fintype.card (Fin r × E)) <
      kmsPointsLowerEndpointHalf δ α C j ell / 8) :
    ¬ ∃ (Assigned : Finset (GlobalBlockVertex (disjointCopy r inst) ell k))
          (F : ∀ U : Finset (Fin r × E),
            ∀ v : BlockVertex (disjointCopy r inst) ell k U,
              Finset (BlockColor (disjointCopy r inst) ell k U v)),
        JDeltaColoring
          (globalBlockGame hcopyreg.thin hell)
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
  let : Nonempty (Fin r × E) := by
    rcases hcopylegit with ⟨U, hU⟩
    have hcardU : U.card = k := card_of_mem_legitTuples hU
    have hUpos : 0 < U.card := by omega
    rcases Finset.card_pos.mp hUpos with ⟨e, -⟩
    exact ⟨e⟩
  have hp₀p8 : p₀ / 8 ≤ p / 8 := by nlinarith [hp₀p]
  have hLoss : kmsLegitimacyLoss k (Fintype.card (Fin r × E)) < p / 8 :=
    hLoss₀.trans_le hp₀p8
  have hs0 : 0 ≤ s := nonneg_of_satFrac_le hcopysat
  have hN0 : 0 ≤ (Fintype.card (Fin r × E) : ℝ) := by positivity
  have hsizeN : (482 : ℝ) * (k : ℝ) ≤
      (Fintype.card (Fin r × E) : ℝ) := by
    calc
      (482 : ℝ) * (k : ℝ) ≤
          (1 - s) * (Fintype.card (Fin r × E) : ℝ) := hsize
      _ ≤ 1 * (Fintype.card (Fin r × E) : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hN0
      _ = (Fintype.card (Fin r × E) : ℝ) := by ring
  have hsmall : (241 : ℝ) * (k : ℝ) ≤
      (Fintype.card (Fin r × E) : ℝ) := by
    linarith
  let ε₀ : ℝ := (1 - s) / 6
  have hε0 : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hε1 : ε₀ ≤ 1 := by
    dsimp [ε₀]
    nlinarith [hs0]
  have hMainAt2 := hMainAtGeneric (2 * k) hNMain
  have hMainAtCopy :=
    commonGrassmann_blockLuckyWindow_at_parameters
      (inst := disjointCopy r inst) (j := j) (k := k) (δ := δ / 2)
      (q := q) (C := C) (α := α) (ell := ell) (n := 2 * k) hMainAt2
  rintro ⟨Assigned, F, hColor⟩
  obtain ⟨s₁, s₂, -, hlower⟩ :=
    exists_points_strategy_of_fixed_parameters_at
      (inst := disjointCopy r inst) (β := β) (j := j) (ell := ell)
      (k := k) (δ := δ) (q := q) (C := C) (α := α)
      hC0 hC1 hα hβ0 hβ1 hcopyreg.thin Assigned F hell hColor hj hδ
      hcopylegit hellk hscaleHalf hPow hNum hMainAtCopy
  have hlower' : p ≤
      pointsValue (disjointCopy r inst) β q k s₁ s₂ := by
    simpa [p, kmsPointsLowerEndpoint] using hlower
  have hp1 : p ≤ 1 := by
    exact hlower'.trans (pointsValue_le_one hβ0 hβ1 hcopylegit s₁ s₂)
  have hLoss0 : kmsLegitimacyLoss k (Fintype.card (Fin r × E)) < 1 := by
    have hp8 : p / 8 ≤ (1 : ℝ) / 8 := by nlinarith
    have hsmallLoss :
        kmsLegitimacyLoss k (Fintype.card (Fin r × E)) < (1 : ℝ) / 8 :=
      hLoss.trans_le hp8
    linarith
  have hgap := pointBaseGame_parallelRepeat_value_le_outerBlockLen_gap
    hs1 hβ0 hβ1 hβpos (disjointCopy r inst) q hcopysat
  have hExp :
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) < p / 4 := by
    have hExp₀ :
        Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
            ((k / outerBlockLen β q : ℕ) : ℝ)) < p₀ / 4 := by
      simpa [ε₀, p₀, kmsPointsLowerEndpointHalf] using hBlockExp
    have hp₀p4 : p₀ / 4 ≤ p / 4 := div_le_div_of_nonneg_right hp₀p (by norm_num)
    exact hExp₀.trans_le hp₀p4
  have hmargin :
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) +
          kmsLegitimacyLoss k (Fintype.card (Fin r × E)) <
        p * (1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E))) := by
    exact kms_conditioned_margin_of_small_loss hp hp1 hExp hLoss
  have hupper := pointsValue_le_repeatedGame_block_exp_conditioned_of_regular
    (inst := disjointCopy r inst) (β := β) (q := q) (k := k)
    hβ0 hβ1 hcopylegit (ε₀ := ε₀) hε0 hε1 hgap hcopyreg hsmall hLoss0 s₁ s₂
  have hupper' :
      pointsValue (disjointCopy r inst) β q k s₁ s₂ ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
            ((k / outerBlockLen β q : ℕ) : ℝ)) +
          kmsLegitimacyLoss k (Fintype.card (Fin r × E))) /
          (1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E))) := by
    simpa [kmsLegitimacyLoss] using hupper
  have hden :
      0 < 1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E)) := by
    linarith
  have hquot :
      (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) +
        kmsLegitimacyLoss k (Fintype.card (Fin r × E))) /
          (1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E))) < p := by
    apply (div_lt_iff₀ hden).2
    exact hmargin
  exact (not_lt_of_ge hlower') (hupper'.trans_lt hquot)

open Boolean Grassmann Games.Rao
open Classical in
/-- Soundness at fixed parameters for some large copy count: for a regular, nonempty, sound
source there is `r ≥ k` such that `disjointCopy r inst` is regular and sound and its block game
has no `(j, δ)` coloring. The copy count comes from `SourceBlowup.exists_large_disjointCopy` and
the threshold `exists_kms_source_cardinality_threshold`. -/
theorem exists_large_disjointCopy_noJDeltaColoring_of_parameters
    {inst : ThreeLin ι E} {s β : ℝ} {j ell k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hE : Nonempty E)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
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
        kmsPointsLowerEndpointHalf δ α C j ell / 4) :
    ∃ r : ℕ, 0 < r ∧ k ≤ r ∧
      (disjointCopy r inst).IsRegular ∧
      (legitTuples (disjointCopy r inst) k).Nonempty ∧
      (∀ y : Space (Fin r × ι),
        (disjointCopy r inst).satFrac y ≤ s) ∧
      ¬ ∃ (Assigned : Finset (GlobalBlockVertex (disjointCopy r inst) ell k))
          (F : ∀ U : Finset (Fin r × E),
            ∀ v : BlockVertex (disjointCopy r inst) ell k U,
              Finset (BlockColor (disjointCopy r inst) ell k U v)),
        JDeltaColoring
          (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
          Assigned (globalBlockFixedList F) j δ := by
  have hαell : 0 < α ell := (hα ell).1
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
  obtain ⟨r, hr, hrk, hcard, hcopyreg, hcopylegit, hcopysat⟩ :=
    SourceBlowup.exists_large_disjointCopy
      (m₀ := m₀) (k := k) (inst := inst) (s := s) hk hE hreg hsat
  have hsource := hm₀ (Fintype.card (Fin r × E)) hcard
  refine ⟨r, hr, hrk, hcopyreg, hcopylegit, hcopysat, ?_⟩
  exact noJDeltaColoring_of_disjointCopy_of_sourceSize
    (inst := inst) (s := s) (β := β) (j := j) (ell := ell) (k := k)
    (δ := δ) (q := q) (C := C) (α := α)
    hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk hscaleHalf hPow
    hNum nMain hNMain hMainAtGeneric hBlockExp r hcopyreg hcopylegit
    hcopysat hsource.1 hsource.2

open Games.Rao
open Classical in
/-- Soundness of the KMS reduction with parameters chosen in the paper's order, assuming
`GrassmannMain2`: `q`, `C`, `α` come from the Grassmann hypothesis, `ell ≥ ell₀` is chosen next,
and then the thresholds on `k` and on `√β · k^{1/4}`; for each admissible `k` some copy count
`r ≥ k` gives a regular sound copied instance whose block game has no `(j, δ)` coloring. -/
theorem exists_kms_source_family_noJDeltaColoring_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {s β : ℝ} {j : ℕ} {δ : ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hE : Nonempty E)
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
    (hj : 1 ≤ j) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
      0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
      ∀ ell ≥ ell₀,
        ∀ hell : 1 ≤ ell,
        ∃ θ : ℝ, ∃ k₀ kExp n₀ : ℕ,
          0 < θ ∧
          ∀ k ≥ max k₀ kExp,
            n₀ ≤ 2 * k →
            Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ →
            ∃ r : ℕ, 0 < r ∧ k ≤ r ∧
              (disjointCopy r inst).IsRegular ∧
              (legitTuples (disjointCopy r inst) k).Nonempty ∧
              (∀ y : Space (Fin r × ι),
                (disjointCopy r inst).satFrac y ≤ s) ∧
              ¬ ∃ (Assigned : Finset (GlobalBlockVertex (disjointCopy r inst) ell k))
                  (F : ∀ U : Finset (Fin r × E),
                    ∀ v : BlockVertex (disjointCopy r inst) ell k U,
                      Finset (BlockColor (disjointCopy r inst) ell k U v)),
                JDeltaColoring
                  (α := GlobalBlockVertex (disjointCopy r inst) ell k)
                  (n := 2 ^ ell) (t := 2 ^ (ell - 1))
                  (globalBlockGame (inst := disjointCopy r inst)
                    (disjointCopy_isRegular hreg).thin hell)
                  Assigned
                    (globalBlockFixedList (inst := disjointCopy r inst)
                      (ell := ell) (k := k) F) j δ := by
  have hδhalf : 0 < δ / 2 := by linarith
  obtain ⟨q, C, hC0, hC1, α, hα, ellMain, hMainN⟩ :=
    exists_commonGrassmann_parameters
      (hMain2 := hMain2) (j := j) (δ := δ / 2) hj hδhalf
  obtain ⟨ellNum, hellNum⟩ :=
    exists_kms_list_decoding_regime hC0 j q
  let ell₀ : ℕ := max ellMain ellNum
  refine ⟨C, α, ell₀, hC0, hC1, hα, ?_⟩
  intro ell hEll hell
  have hEllMain : ellMain ≤ ell :=
    le_trans (le_max_left _ _) hEll
  have hEllNum : ellNum ≤ ell :=
    le_trans (le_max_right _ _) hEll
  obtain ⟨nMain, hMainAtGeneric⟩ := hMainN ell hEllMain
  obtain ⟨hellNum', hqell, hden⟩ := hellNum ell hEllNum
  have hαell : 0 < α ell := (hα ell).1
  obtain ⟨θRaw, hθRaw, kNum, hNum⟩ :=
    exists_kms_soundness_numeric_regime
      (α := α ell) (C := C) hαell hC0 hC1 q ell
  obtain ⟨kPow, hkPow⟩ :=
    exists_pow_div_le 0 (ε := α ell / 24) (by positivity)
  let θ : ℝ := min θRaw (1 / 2)
  have hθ : 0 < θ := by
    dsimp [θ]
    exact lt_min hθRaw (by norm_num)
  let k₀ : ℕ := max kNum (max ell kPow)
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  let ε₀ : ℝ := (1 - s) / 6
  have hε0 : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  obtain ⟨kExp, hExpThreshold⟩ :=
    exists_kms_block_exponential_threshold hp₀ hε0 hβpos hβ1 q
  refine ⟨θ, k₀, kExp, nMain, hθ, ?_⟩
  intro k hK hN hscale
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hK
  have hkNum : kNum ≤ k := by
    exact le_trans (le_max_left _ _) hk₀
  have hellk : ell ≤ k := by
    exact le_trans
      (le_trans (le_max_left _ _) (le_max_right kNum (max ell kPow))) hk₀
  have hkPowBound : kPow ≤ k := by
    exact le_trans
      (le_trans (le_max_right ell kPow) (le_max_right kNum (max ell kPow))) hk₀
  have hscaleRaw :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θRaw := by
    exact le_trans (by simpa [θ] using hscale) (min_le_left _ _)
  have hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
    exact le_trans (by simpa [θ] using hscale) (min_le_right _ _)
  have hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24 := by
    have hpow := hkPow k hkPowBound
    have hdenpow : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2 : ℝ) ^ k / 2 ^ (3 * k) = 1 / 2 ^ (2 * k) := by
        rw [show 3 * k = k + 2 * k by omega, pow_add]
        field_simp
      _ ≤ 1 / 2 ^ k := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        simpa using hdenpow
      _ = (2 : ℝ) ^ 0 / 2 ^ k := by norm_num
      _ ≤ α ell / 24 := hpow
  have hkExp : kExp ≤ k := le_trans (le_max_right _ _) hK
  have hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4 := by
    have hExp := (hExpThreshold k hkExp).2
    simpa [ε₀, p₀, kmsPointsLowerEndpointHalf] using hExp
  have hNum' := And.intro (show 1 ≤ ell ∧ q < ell ∧
      (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 from
      ⟨hellNum', hqell, hden⟩)
    (hNum k hkNum β hβ0 hβ1 hscaleRaw)
  have hk : 1 ≤ k := by omega
  exact exists_large_disjointCopy_noJDeltaColoring_of_parameters
    (inst := inst) (s := s) (β := β) (j := j) (ell := ell) (k := k)
    (δ := δ) (q := q) (C := C) (α := α)
    hs1 hβ0 hβ1 hβpos hE hreg hsat hj hδ hk hC0 hC1 hα hell hellk
    hscaleHalf hPow hNum' nMain hN hMainAtGeneric hBlockExp

open Boolean Grassmann Games.Rao
open Classical in
/-- `exists_large_disjointCopy_noJDeltaColoring_of_parameters` with the parallel repetition premise
stated with any `ε₀` such that `0 < ε₀ ≤ (1 - s)/6` (and `ε₀ ≤ 1`) in place of `(1 - s)/6` in
the exponent. -/
theorem exists_large_disjointCopy_noJDeltaColoring_of_parameters_of_block_gap
    {inst : ThreeLin ι E} {s β : ℝ} {j ell k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ} {ε₀ : ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    [hE : Nonempty E]
    (hreg : inst.IsRegular)
    (hsat : ∀ x : Space ι, inst.satFrac x ≤ s)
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
    (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hεgap : ε₀ ≤ (1 - s) / 6)
    (hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4) :
    ∃ r : ℕ, 0 < r ∧ k ≤ r ∧
      (disjointCopy r inst).IsRegular ∧
      (legitTuples (disjointCopy r inst) k).Nonempty ∧
      (∀ y : Space (Fin r × ι),
        (disjointCopy r inst).satFrac y ≤ s) ∧
      ¬ ∃ (Assigned : Finset (GlobalBlockVertex (disjointCopy r inst) ell k))
          (F : ∀ U : Finset (Fin r × E),
            ∀ v : BlockVertex (disjointCopy r inst) ell k U,
              Finset (BlockColor (disjointCopy r inst) ell k U v)),
        JDeltaColoring
          (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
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
      hδ.le (hα ell).1.le hC0.le hj hqkSucc
  have hp : 0 < p := by
    exact lt_of_lt_of_le hp₀ hp₀p
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
  obtain ⟨r, hr, hrk, hcard, hcopyreg, hcopylegit, hcopysat⟩ :=
    SourceBlowup.exists_large_disjointCopy
      (m₀ := m₀) (k := k) (inst := inst) (s := s) hk hE hreg hsat
  let : Nonempty (Fin r × E) := by
    rcases hcopylegit with ⟨U, hU⟩
    have hcardU : U.card = k := card_of_mem_legitTuples hU
    have hUpos : 0 < U.card := by omega
    rcases Finset.card_pos.mp hUpos with ⟨e, -⟩
    exact ⟨e⟩
  have hsource := hm₀ (Fintype.card (Fin r × E)) hcard
  have hsize := hsource.1
  have hLoss₀ := hsource.2
  have hp₀p8 : p₀ / 8 ≤ p / 8 := by nlinarith [hp₀p]
  have hLoss : kmsLegitimacyLoss k (Fintype.card (Fin r × E)) < p / 8 :=
    hLoss₀.trans_le hp₀p8
  have hs0 : 0 ≤ s := nonneg_of_satFrac_le hcopysat
  have hN0 : 0 ≤ (Fintype.card (Fin r × E) : ℝ) := by positivity
  have hsizeN : (482 : ℝ) * (k : ℝ) ≤
      (Fintype.card (Fin r × E) : ℝ) := by
    calc
      (482 : ℝ) * (k : ℝ) ≤
          (1 - s) * (Fintype.card (Fin r × E) : ℝ) := hsize
      _ ≤ 1 * (Fintype.card (Fin r × E) : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hN0
      _ = (Fintype.card (Fin r × E) : ℝ) := by ring
  have hsmall : (241 : ℝ) * (k : ℝ) ≤
      (Fintype.card (Fin r × E) : ℝ) := by
    linarith
  have hMainAt2 := hMainAtGeneric (2 * k) hNMain
  have hMainAtCopy :=
    commonGrassmann_blockLuckyWindow_at_parameters
      (inst := disjointCopy r inst) (j := j) (k := k) (δ := δ / 2)
      (q := q) (C := C) (α := α) (ell := ell) (n := 2 * k) hMainAt2
  refine ⟨r, hr, hrk, hcopyreg, hcopylegit, hcopysat, ?_⟩
  rintro ⟨Assigned, F, hColor⟩
  obtain ⟨s₁, s₂, -, hlower⟩ :=
    exists_points_strategy_of_fixed_parameters_at
      (inst := disjointCopy r inst) (β := β) (j := j) (ell := ell)
      (k := k) (δ := δ) (q := q) (C := C) (α := α)
      hC0 hC1 hα hβ0 hβ1 hcopyreg.thin Assigned F hell hColor hj hδ
      hcopylegit hellk hscaleHalf hPow hNum hMainAtCopy
  have hlower' : p ≤
      pointsValue (disjointCopy r inst) β q k s₁ s₂ := by
    simpa [p, kmsPointsLowerEndpoint] using hlower
  have hp1 : p ≤ 1 := by
    exact hlower'.trans (pointsValue_le_one hβ0 hβ1 hcopylegit s₁ s₂)
  have hLoss0 : kmsLegitimacyLoss k (Fintype.card (Fin r × E)) < 1 := by
    have hp8 : p / 8 ≤ (1 : ℝ) / 8 := by nlinarith
    have hsmallLoss :
        kmsLegitimacyLoss k (Fintype.card (Fin r × E)) < (1 : ℝ) / 8 :=
      hLoss.trans_le hp8
    linarith
  have hgapBase := pointBaseGame_parallelRepeat_value_le_outerBlockLen_gap
    hs1 hβ0 hβ1 hβpos (disjointCopy r inst) q hcopysat
  have hgap :
      ((pointBaseGame (disjointCopy r inst) β q hβ0 hβ1).parallelRepeat
        (outerBlockLen β q)).value ≤ 1 - ε₀ := by
    linarith
  have hupper := pointsValue_le_repeatedGame_block_exp_conditioned_of_regular
    (inst := disjointCopy r inst) (β := β) (q := q) (k := k)
    hβ0 hβ1 hcopylegit hε0 hε1 hgap hcopyreg hsmall hLoss0 s₁ s₂
  have hupper' :
      pointsValue (disjointCopy r inst) β q k s₁ s₂ ≤
        (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
            ((k / outerBlockLen β q : ℕ) : ℝ)) +
          kmsLegitimacyLoss k (Fintype.card (Fin r × E))) /
          (1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E))) := by
    simpa [kmsLegitimacyLoss] using hupper
  have hExp :
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) < p / 4 := by
    have hExp₀ :
        Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
            ((k / outerBlockLen β q : ℕ) : ℝ)) < p₀ / 4 := by
      simpa [p₀, kmsPointsLowerEndpointHalf] using hBlockExp
    have hp₀p4 : p₀ / 4 ≤ p / 4 := div_le_div_of_nonneg_right hp₀p (by norm_num)
    exact hExp₀.trans_le hp₀p4
  have hmargin :
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) +
          kmsLegitimacyLoss k (Fintype.card (Fin r × E)) <
        p * (1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E))) := by
    exact kms_conditioned_margin_of_small_loss hp hp1 hExp hLoss
  have hden :
      0 < 1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E)) := sub_pos.mpr hLoss0
  have hquot :
      (Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) +
        kmsLegitimacyLoss k (Fintype.card (Fin r × E))) /
          (1 - kmsLegitimacyLoss k (Fintype.card (Fin r × E))) < p := by
    apply (div_lt_iff₀ hden).2
    exact hmargin
  exact (not_lt_of_ge hlower') (hupper'.trans_lt hquot)

end OuterPoints
end UniqueGames.KMS
