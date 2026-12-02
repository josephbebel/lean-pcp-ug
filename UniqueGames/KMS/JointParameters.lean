import UniqueGames.DKKMS.Soundness.Regime
import UniqueGames.KMS.SharedReduction

/-!
# KMS: joint smoothness and repetition parameters

The numerical soundness regime quantifies over `β` after the repetition threshold, whereas the outer
block exponent requires `β * k` to be large.  This file makes the joint choice that the paper leaves
implicit: select a constant `T` for the exponential endpoint and then use `β := T / k` past one
threshold.  The covering argument and the numerical estimates can therefore use the same `β` at the
selected repetition count.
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
open UniqueGames.KMS.TransitiveGame Games.Rao

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι]
  [DecidableEq E] [Fintype E]

/-- The simultaneous choice of the smoothness parameter `β = T / k` and the repetition count `k`.
There are `T > 0` and `k₀ > 0` such that for every `k ≥ k₀` the parameter `β = T / k` satisfies
`0 < β ≤ 1`, `2 ^ ell * β ≤ 1 / 8`, `√β * k ^ (1/4) ≤ θ`, `ell ≤ k`, `β * k = T`,
`6 ≤ β * k / 2 ^ q`, and the exponential bound from Rao's parallel repetition theorem
`exp (-(α ε₀² / 2) * ⌊k / outerBlockLen β q⌋) < p / 4`, with `α = raoTheorem4RealAlpha`. -/
theorem exists_kms_joint_beta_regime
    {p ε₀ θ : ℝ} (hp : 0 < p) (hε₀ : 0 < ε₀) (hθ : 0 < θ)
    (q ell : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      0 < T / (k : ℝ) ∧
      T / (k : ℝ) ≤ 1 ∧
      (2 : ℝ) ^ ell * (T / (k : ℝ)) ≤ 1 / 8 ∧
      Real.sqrt (T / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θ ∧
      ell ≤ k ∧
      (T / (k : ℝ)) * (k : ℝ) = T ∧
      6 ≤ (T / (k : ℝ)) * (k : ℝ) / (2 : ℝ) ^ q ∧
      Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
        ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ)) < p / 4 := by
  let a : ℝ := raoTheorem4RealAlpha * ε₀ ^ 2 / 2
  have ha : 0 < a := by
    dsimp [a]
    have hrao := raoTheorem4RealAlpha_pos
    positivity
  have hp4 : 0 < p / 4 := by positivity
  have hden : 0 < (2 : ℝ) ^ q * 6 := by positivity
  obtain ⟨T₀, hT₀, hT₀exp⟩ :=
    DKKMS.exists_target_of_exp_lt
      (c := a / ((2 : ℝ) ^ q * 6)) (ε := p / 4)
      (by positivity) hp4 0
  have hT₀exp' : Real.exp (-(a * T₀ / ((2 : ℝ) ^ q * 6))) < p / 4 := by
    simpa [Real.exp_zero, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hT₀exp
  let T : ℝ := max T₀ ((2 : ℝ) ^ q * 6)
  have hT₀le : T₀ ≤ T := by
    exact le_max_left _ _
  have hTbig : (2 : ℝ) ^ q * 6 ≤ T := by
    exact le_max_right _ _
  have hT : 0 < T := by
    exact lt_of_lt_of_le (by positivity) hTbig
  have hTexp : Real.exp (-(a * T / ((2 : ℝ) ^ q * 6))) < p / 4 := by
    have hmul : a * T₀ ≤ a * T :=
      mul_le_mul_of_nonneg_left hT₀le ha.le
    have hdiv : a * T₀ / ((2 : ℝ) ^ q * 6) ≤
        a * T / ((2 : ℝ) ^ q * 6) :=
      div_le_div_of_nonneg_right hmul hden.le
    have harg : -(a * T / ((2 : ℝ) ^ q * 6)) ≤
        -(a * T₀ / ((2 : ℝ) ^ q * 6)) := neg_le_neg hdiv
    exact (Real.exp_le_exp.2 harg).trans_lt hT₀exp'
  obtain ⟨k₀, hk₀, hregime⟩ := DKKMS.exists_regime T θ hT hθ ell
  refine ⟨T, hT, k₀, hk₀, ?_⟩
  intro k hk
  obtain ⟨hβpos, hβ1, hβell, hscale, hellk, hTk⟩ := hregime k hk
  have h2q : 0 < (2 : ℝ) ^ q := by positivity
  have h6 : (6 : ℝ) ≤ (T / (k : ℝ)) * (k : ℝ) / (2 : ℝ) ^ q := by
    rw [hTk]
    apply (le_div_iff₀ h2q).2
    simpa [mul_comm] using hTbig
  have hfloor := outerBlockLen_div_lower hβpos hβ1 q k h6
  have hTfloor : T / ((2 : ℝ) ^ q * 6) ≤
      ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ) := by
    have hfloor' : T / (2 : ℝ) ^ q / 6 ≤
        ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ) := by
      simpa [hTk] using hfloor
    calc
      T / ((2 : ℝ) ^ q * 6) = T / (2 : ℝ) ^ q / 6 := by ring
      _ ≤ ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ) := hfloor'
  have hmulFloor : a * (T / ((2 : ℝ) ^ q * 6)) ≤
      a * ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hTfloor ha.le
  have hargFloor :
      -(a * ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ)) ≤
        -(a * (T / ((2 : ℝ) ^ q * 6))) := neg_le_neg hmulFloor
  have hTexp' : Real.exp (-(a * (T / ((2 : ℝ) ^ q * 6)))) < p / 4 := by
    simpa [mul_div_assoc] using hTexp
  have hblock : Real.exp (-
      (a * ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ))) < p / 4 := by
    exact (Real.exp_le_exp.2 hargFloor).trans_lt hTexp'
  have hblock' : Real.exp (-(raoTheorem4RealAlpha * ε₀ ^ 2 / 2) *
      ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ)) < p / 4 := by
    simpa [a] using hblock
  exact ⟨hβpos, hβ1, hβell, hscale, hellk, hTk, h6, hblock'⟩

open Games.Rao
open Classical in
/-- The shared disjoint-copy game with `β = T / k` chosen jointly with `k`. Assuming
`GrassmannMain2`, for a regular 3Lin instance with nonempty `E`, `s < 1`, `1 ≤ j` and `0 < δ` there
are constants `C`, `α` and `ell₀` such that for every `ell ≥ ell₀` there are `θ`, `T`, `k₀`, `n₀`
with the following property for every `k ≥ k₀` with `n₀ ≤ 2 * k`: some disjoint copy of the
instance with `r ≥ k` copies is regular and has a legitimate `k`-tuple, every assignment
satisfying a `1 - ε` fraction (with `227 ε k ≤ δ`) yields a `(1, 1 - δ)` colouring of the block
game, and if every assignment of the copy satisfies at most an `s` fraction then the block game
has no `(j, δ)` colouring. -/
theorem exists_kms_shared_disjointCopy_game_of_GrassmannMain2_joint
    (hMain2 : GrassmannMain2.{u})
    {inst : ThreeLin ι E} {s : ℝ} {j : ℕ} {δ : ℝ}
    (hs1 : s < 1)
    (hE : Nonempty E)
    (hreg : inst.IsRegular)
    (hj : 1 ≤ j) (hδ : 0 < δ) :
    ∃ C : ℝ, ∃ α : ℕ → ℝ, ∃ ell₀ : ℕ,
      0 < C ∧ C < 1 ∧ (∀ ell', 0 < α ell' ∧ α ell' ≤ 1) ∧
      ∀ ell ≥ ell₀,
        ∀ hell : 1 ≤ ell,
        ∃ θ : ℝ, ∃ T : ℝ, ∃ k₀ n₀ : ℕ,
          0 < θ ∧ 0 < T ∧
          ∀ k ≥ k₀,
            n₀ ≤ 2 * k →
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
  let θ : ℝ := min θRaw (1 / 2)
  have hθ : 0 < θ := by
    dsimp [θ]
    exact lt_min hθRaw (by norm_num)
  obtain ⟨kPow, hkPow⟩ :=
    exists_pow_div_le 0 (ε := α ell / 24) (by positivity)
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  let ε₀ : ℝ := (1 - s) / 6
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    linarith
  obtain ⟨T, hT, kBeta, hkBeta, hJoint⟩ :=
    exists_kms_joint_beta_regime hp₀ hε₀ hθ q ell
  let k₀ : ℕ := max kNum (max kPow kBeta)
  refine ⟨θ, T, k₀, nMain, hθ, hT, ?_⟩
  intro k hk hN
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
  have hkNum : kNum ≤ k := by
    exact le_trans (le_max_left _ _) hk
  have hkPowBound : kPow ≤ k := by
    exact le_trans
      (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkBeta' : kBeta ≤ k := by
    exact le_trans
      (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  obtain ⟨hβpos, hβ1, -, hscale, hellk, -, -, hBlockExp⟩ :=
    hJoint k hkBeta'
  have hβ0 : 0 ≤ T / (k : ℝ) := hβpos.le
  have hscaleRaw :
      Real.sqrt (T / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θRaw := by
    exact hscale.trans (min_le_left _ _)
  have hscaleHalf :
      Real.sqrt (T / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
    exact hscale.trans (min_le_right _ _)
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
  have hNum' := And.intro (show 1 ≤ ell ∧ q < ell ∧
      (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 from
      ⟨hellNum', hqell, hden⟩)
    (hNum k hkNum (T / (k : ℝ)) hβ0 hβ1 hscaleRaw)
  have hk : 1 ≤ k := by omega
  have hBlockExp' :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4 := by
    simpa [ε₀, p₀, kmsPointsLowerEndpointHalf] using hBlockExp
  obtain ⟨r, hrpos, hrk, hrEq, hcopyreg, hcopylegit, hColor, hNoColor⟩ :=
    exists_kms_shared_disjointCopy_game_of_parameters
    (inst := inst) (s := s) (β := T / (k : ℝ)) (j := j) (ell := ell) (k := k)
    (δ := δ) (q := q) (C := C) (α := α)
    hs1 hβ0 hβ1 hβpos hE hreg hj hδ hk hC0 hC1 hα hell hellk
    hscaleHalf hPow hNum' nMain hN hMainAtGeneric hBlockExp' m₀ hm₀
  subst r
  exact ⟨max k m₀, hrpos, hrk, hcopyreg, hcopylegit, hColor, hNoColor⟩

end OuterPoints
end UniqueGames.KMS
