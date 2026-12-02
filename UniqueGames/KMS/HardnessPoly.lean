import UniqueGames.KMS.ReductionPoly
import UniqueGames.KMS.ExplicitGame.ReductionTargets

/-!
# KMS: the 2-to-2 hardness with a polynomial-time reduction

`KmsTwoToTwoHardnessPoly` is the conclusion of `kms_main_hardness_of_regularGap3Lin`
with a CSLib Frontier polynomial-time certificate. This file derives it from
`GrassmannMain2` and the polynomial-time regular `Gap3Lin` hardness assumption.
The map returns the explicit catalogue game whose YES and NO promises are proved in
`UniqueGames.KMS.ExplicitGame.CopiedSoundness`.

## References

* S. Khot, D. Minzer, M. Safra, *On Independent Sets, 2-to-2 Games and Grassmann Graphs*.
-/

noncomputable section

namespace UniqueGames.KMS
namespace Reduction

open Classical
open Turing.MultiTapeTM
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open OuterPoints
open SourceBlowup
open Games
open Grassmann.Pseudorandom
open GlobalColoring
open TransitiveGame
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open KMS.ComputationalEncoding
open KMS.ExecutableExplicitGame

open Boolean Grassmann Games.Rao

open Boolean Grassmann Games.Rao
open Classical in
/-- The explicit polynomial-time reduction at fixed KMS parameters. -/
theorem gapReducesPoly_of_kms_parameters
    {ε s β : ℝ} {j ell k q : ℕ} {δ : ℝ} {C : ℝ} {α : ℕ → ℝ}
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
      ∀ n ≥ nMain, ∀ (V : Type)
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
    (hε : 0 ≤ ε) (hεloss : ε * 227 * k ≤ δ) :
    ∃ f : BundledThreeLin → TransitiveGame.BundledGame,
      ComputableInPolyTime f bundledThreeLinInputEncoding.embedding transitiveGameEncoding.embedding ∧
      (∀ I, Gap3LinYes ε I → JDeltaYes ell δ (f I)) ∧
      (∀ I, Gap3LinNo s I → JDeltaNo ell j δ (f I)) := by
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hαell : 0 < α ell := (hα ell).1
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
  have hm₀' : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < kmsPointsLowerEndpointHalf δ α C j ell / 8 := by
    simpa [p₀] using hm₀
  obtain ⟨hyes, hno⟩ := explicitKmsTargets_of_parameters
    hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk
    hscaleHalf hPow hNum nMain hNMain hMainAtGeneric hBlockExp m₀ hm₀' hε hεloss
  exact ⟨_, explicitKmsTargetGame_computableInPolyTime hell, hyes, hno⟩

open Games.Rao
open Classical in
/-- The KMS reduction as a polynomial-time gap reduction, assuming `GrassmannMain2`: for `s < 1`,
`1 ≤ j`, `0 < δ` and any `ellMin` there are `ε > 0` and `ell ≥ ellMin` such that
`Gap3Lin(1 - ε, s)` (on regular instances with a nonempty equation type) reduces in polynomial
time to the `(j, δ)` promise problem on transitive 2-to-2 games. The parameters are chosen
before the source instance and the reduction is applied at those fixed parameters. -/
theorem exists_kms_gap_reductionPoly_of_GrassmannMain2
    (hMain2 : GrassmannMain2.{0}) {s : ℝ} {j : ℕ} {δ : ℝ}
    (hs1 : s < 1) (hj : 1 ≤ j) (hδ : 0 < δ) (ellMin : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ell : ℕ, ellMin ≤ ell ∧
      ∃ f : BundledThreeLin → TransitiveGame.BundledGame,
        ComputableInPolyTime f bundledThreeLinInputEncoding.embedding
          transitiveGameEncoding.embedding ∧
        (∀ I, Gap3LinYes ε I → JDeltaYes ell δ (f I)) ∧
        (∀ I, Gap3LinNo s I → JDeltaNo ell j δ (f I)) := by
  have hδhalf : 0 < δ / 2 := by linarith
  obtain ⟨q, C, hC0, hC1, α, hα, ellMain, hMainN⟩ :=
    exists_commonGrassmann_parameters
      (hMain2 := hMain2) (j := j) (δ := δ / 2) hj hδhalf
  obtain ⟨ellNum, hellNum⟩ :=
    exists_kms_list_decoding_regime hC0 j q
  let ell : ℕ := max ellMin (max ellMain ellNum)
  have hEllMain : ellMain ≤ ell := by
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hEllNum : ellNum ≤ ell := by
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hEllMin : ellMin ≤ ell := by
    exact le_max_left _ _
  obtain ⟨hell, hqell, hden⟩ := hellNum ell hEllNum
  obtain ⟨nMain, hMainAtGeneric⟩ := hMainN ell hEllMain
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
  let k : ℕ := max nMain (max kNum (max kPow kBeta))
  have hkMain : nMain ≤ k := by
    dsimp [k]
    exact le_max_left _ _
  have hkNum : kNum ≤ k := by
    dsimp [k]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hkPowBound : kPow ≤ k := by
    dsimp [k]
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkBeta' : kBeta ≤ k := by
    dsimp [k]
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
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
      ⟨hell, hqell, hden⟩)
    (hNum k hkNum (T / (k : ℝ)) hβ0 hβ1 hscaleRaw)
  have hk : 1 ≤ k := by omega
  have hNMain : nMain ≤ 2 * k := by omega
  have hBlockExp' :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4 := by
    simpa [ε₀, p₀, kmsPointsLowerEndpointHalf] using hBlockExp
  let ε : ℝ := δ / ((227 : ℝ) * (k : ℝ))
  have hkpos : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεloss : ε * 227 * k ≤ δ := by
    have heq : ε * (227 : ℝ) * (k : ℝ) = δ := by
      dsimp [ε]
      field_simp [ne_of_gt hkpos]
    simpa using heq.le
  refine ⟨ε, hε, ell, hEllMin, ?_⟩
  exact gapReducesPoly_of_kms_parameters
    (ε := ε) (s := s) (β := T / (k : ℝ)) (j := j) (ell := ell) (k := k)
    (q := q) (δ := δ) (C := C) (α := α)
    hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk
    hscaleHalf hPow hNum' nMain hNMain hMainAtGeneric hBlockExp' hε.le hεloss

/-- The regular `Gap3Lin` hardness used by the paper (the theorem on regular `Gap3Lin` at the
start of Section 3, the outer PCP), in polynomial-time form: `1 / 2 < s < 1`, and for every
`ε > 0` there is a polynomial-time gap reduction from the source encoding to
`Gap3Lin(1 - ε, s)` in the KMS encoding of regular `3`-Lin instances. -/
def RegularGap3LinHardnessPoly {S : Type*} (enc : S ↪ List Bool)
    (srcYes srcNo : S → Prop) (s : ℝ) : Prop :=
  1 / 2 < s ∧ s < 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ f : S → BundledThreeLin, ComputableInPolyTime f enc bundledThreeLinInputEncoding.embedding ∧
      (∀ x, srcYes x → Gap3LinYes ε (f x)) ∧ (∀ x, srcNo x → Gap3LinNo s (f x))

/-- **The KMS 2-to-2 hardness in the polynomial-time model**, from `GrassmannMain2` and the
polynomial-time regular `Gap3Lin` hardness: the reduction is the composition of the source
reduction with the explicit KMS map, certified by `ComputableInPolyTime`. -/
theorem kmsTwoToTwoHardnessPoly_of_regularGap3LinPoly
    {S : Type*} {enc : S ↪ List Bool} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : RegularGap3LinHardnessPoly enc srcYes srcNo s)
    (hMain2 : GrassmannMain2.{0}) (ellMin : ℕ) :
    KmsTwoToTwoHardnessPoly enc srcYes srcNo ellMin := by
  intro j hj δ hδ
  obtain ⟨ε, hε, ell, hell, g, hg, hgy, hgn⟩ :=
    exists_kms_gap_reductionPoly_of_GrassmannMain2 hMain2 h3.2.1 hj hδ ellMin
  obtain ⟨f, hf, hfy, hfn⟩ := h3.2.2 ε hε
  exact ⟨ell, hell, g ∘ f, hg.comp hf, fun x hx => hgy (f x) (hfy x hx),
    fun x hx => hgn (f x) (hfn x hx)⟩

end Reduction
end UniqueGames.KMS
