import UniqueGames.KMS.Soundness.SourceFamily
import UniqueGames.KMS.Block.SourceCompleteness

/-!
# KMS: one copied game for both source promises

In the Khot–Minzer–Safra (KMS) reduction the number of disjoint copies of the source 3-Lin
instance is chosen before any satisfying assignment or coloring is seen. This file makes that
quantifier order explicit: the copy count is `max k m₀`, where `m₀` depends only on the
parameters, so the completeness and soundness clauses below refer to one and the same target
game.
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
/-- At fixed parameters, for a regular nonempty instance `inst` and copy count
`r = max k m₀`, the block game on `r` disjoint copies of `inst` satisfies both promises:
every assignment satisfying a `1 - ε` fraction of `inst` (with `ε * 227 * k ≤ δ`) gives a
`(1, 1 - δ)` coloring, and if every assignment of the copied instance satisfies at most an `s`
fraction then the game has no `(j, δ)` coloring. The threshold `m₀` enters only through `hm₀`. -/
theorem exists_kms_shared_disjointCopy_game_of_parameters
    {inst : ThreeLin ι E} {s β : ℝ} {j ell k : ℕ} {δ : ℝ}
    {q : ℕ} {C : ℝ} {α : ℕ → ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hE : Nonempty E)
    (hreg : inst.IsRegular)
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
    (m₀ : ℕ)
    (hm₀ : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m <
          kmsPointsLowerEndpointHalf δ α C j ell / 8) :
    ∃ r : ℕ, 0 < r ∧ k ≤ r ∧
      r = max k m₀ ∧
      (disjointCopy r inst).IsRegular ∧
      (legitTuples (disjointCopy r inst) k).Nonempty ∧
      (∀ ε : ℝ, ∀ x : Space ι,
        0 ≤ ε → ε * 227 * k ≤ δ →
        1 - ε ≤ inst.satFrac x →
        JDeltaColoring
          (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
          (satisfyingGlobalBlockSupport
            (inst := disjointCopy r inst) ell k (copyAssignment x))
          (globalBlockFixedList
            (satisfyingBlockColors
              (inst := disjointCopy r inst) (ell := ell) (k := k)
              (copyAssignment x)))
          1 (1 - δ)) ∧
      ((∀ y : Space (Fin r × ι),
          (disjointCopy r inst).satFrac y ≤ s) →
        ¬ ∃ (Assigned : Finset (GlobalBlockVertex (disjointCopy r inst) ell k))
            (F : ∀ U : Finset (Fin r × E),
              ∀ v : BlockVertex (disjointCopy r inst) ell k U,
                Finset (BlockColor (disjointCopy r inst) ell k U v)),
          JDeltaColoring
            (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
            Assigned (globalBlockFixedList F) j δ) := by
  let r : ℕ := max k m₀
  obtain ⟨hrpos, hrk, hcard, hcopyreg, hcopylegit⟩ :=
    disjointCopy_max_properties hk hE hreg
  have hsource := hm₀ (Fintype.card (Fin r × E)) hcard
  refine ⟨r, hrpos, hrk, ?_, hcopyreg, hcopylegit, ?_, ?_⟩
  · rfl
  · intro ε x hε hεloss hsat
    by_cases hδle : δ ≤ 1
    · exact jDeltaColoring_of_disjointCopy_assignment_at_density
        hreg hrpos hE hell hε (by linarith) hεloss x hsat
    · have hleft :
          (1 - δ) *
          ((legitTuples (disjointCopy r inst) k).card : ℝ) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · linarith
        · positivity
      have hright :
          (0 : ℝ) ≤ (satTuples (disjointCopy r inst) (copyAssignment x) k).card := by
        positivity
      apply jDeltaColoring_of_satisfyingGlobalAssignment
        hcopyreg.thin hell (copyAssignment x)
      exact hleft.trans hright
  · intro hsat
    apply noJDeltaColoring_of_disjointCopy_of_sourceSize
      (inst := inst) (s := s) (β := β) (j := j) (ell := ell) (k := k)
      (δ := δ) (q := q) (C := C) (α := α)
      hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk hscaleHalf hPow
      hNum nMain hNMain hMainAtGeneric hBlockExp r hcopyreg hcopylegit
      hsat hsource.1 hsource.2

open Games.Rao
open Classical in
/-- The shared copied game of `exists_kms_shared_disjointCopy_game_of_parameters` with the
parameters chosen in the paper's order: assuming `GrassmannMain2`, there are `C`, `α` and `ell₀`
such that for every `ell ≥ ell₀` there are `θ > 0` and thresholds `k₀`, `kExp`, `n₀` such that
for every `k ≥ max k₀ kExp` with `n₀ ≤ 2 * k` and `√β · k^{1/4} ≤ θ` some copy count `r ≥ k`
makes both promises hold. -/
theorem exists_kms_shared_disjointCopy_game_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {s β : ℝ} {j : ℕ} {δ : ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hE : Nonempty E)
    (hreg : inst.IsRegular)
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
              (∀ ε : ℝ, ∀ x : Space ι,
                0 ≤ ε → ε * 227 * k ≤ δ →
                1 - ε ≤ inst.satFrac x →
                JDeltaColoring
                  (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
                  (satisfyingGlobalBlockSupport
                    (inst := disjointCopy r inst) ell k (copyAssignment x))
                  (globalBlockFixedList
                    (satisfyingBlockColors
                      (inst := disjointCopy r inst) (ell := ell) (k := k)
                      (copyAssignment x)))
                  1 (1 - δ)) ∧
              ((∀ y : Space (Fin r × ι),
                  (disjointCopy r inst).satFrac y ≤ s) →
                ¬ ∃ (Assigned : Finset (GlobalBlockVertex (disjointCopy r inst) ell k))
                    (F : ∀ U : Finset (Fin r × E),
                      ∀ v : BlockVertex (disjointCopy r inst) ell k U,
                        Finset (BlockColor (disjointCopy r inst) ell k U v)),
                  JDeltaColoring
                    (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
                    Assigned (globalBlockFixedList F) j δ) := by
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
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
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
  obtain ⟨r, hrpos, hrk, hrEq, hcopyreg, hcopylegit, hColor, hNoColor⟩ :=
    exists_kms_shared_disjointCopy_game_of_parameters
    (inst := inst) (s := s) (β := β) (j := j) (ell := ell) (k := k)
    (δ := δ) (q := q) (C := C) (α := α)
    hs1 hβ0 hβ1 hβpos hE hreg hj hδ hk hC0 hC1 hα hell hellk
    hscaleHalf hPow hNum' nMain hN hMainAtGeneric hBlockExp m₀ hm₀
  subst r
  exact ⟨max k m₀, hrpos, hrk, hcopyreg, hcopylegit, hColor, hNoColor⟩

end OuterPoints
end UniqueGames.KMS
