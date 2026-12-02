import UniqueGames.KMS.Encoding.FrontierWires
import UniqueGames.KMS.ExplicitGame.VariableMajorSoundness
import UniqueGames.DKKMS.EncodedGapReduction

/-! Gap preservation for the Frontier-certified variable-major KMS wire. -/

set_option autoImplicit false

namespace UniqueGames.KMS
namespace ComputationalEncoding

open UniqueGames.DKKMS
open UniqueGames.DKKMS.ThreeLin
open Boolean
open Turing.MultiTapeTM
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open ExecutableExplicitGame
open OuterPoints
open Games
open Grassmann Grassmann.Pseudorandom
open Reduction

noncomputable section

/-! ## Conditional polynomial-reduction assembly -/

theorem encodedGapReducesPoly_of_variableMajor_computable
    {m₀ ell k : ℕ} {ε s δ : ℝ} {j : ℕ}
    (hell : 1 ≤ ell)
    (hFP : ComputableInPolyTime
      (explicitKmsEncodedReductionMapVariableMajor (m₀ := m₀) (ell := ell) (k := k))
      encBits encBits)
    (hyes : ∀ I, Reduction.Gap3LinYes ε I →
      Reduction.JDeltaYes ell δ
        (explicitKmsVariableMajorTargetGame (m₀ := m₀) (ell := ell) (k := k) hell I))
    (hno : ∀ I, Reduction.Gap3LinNo s I →
      Reduction.JDeltaNo ell j δ
        (explicitKmsVariableMajorTargetGame (m₀ := m₀) (ell := ell) (k := k) hell I)) :
    UniqueGames.DKKMS.EncodedGapReducesPoly bundledThreeLinInputEncoding transitiveGameEncoding
      (Reduction.Gap3LinYes ε) (Reduction.Gap3LinNo s)
      (fun G => Reduction.JDeltaYes ell δ G)
      (fun G => Reduction.JDeltaNo ell j δ G) := by
  refine ⟨explicitKmsEncodedReductionMapVariableMajor
      (m₀ := m₀) (ell := ell) (k := k), hFP, ?_, ?_⟩
  · intro I hI
    refine ⟨explicitKmsVariableMajorTargetGame
        (m₀ := m₀) (ell := ell) (k := k) hell I, ?_, hyes I hI⟩
    exact explicitKmsEncodedReductionMapVariableMajor_on_source_eq_encode hell I
  · intro I hI
    refine ⟨explicitKmsVariableMajorTargetGame
        (m₀ := m₀) (ell := ell) (k := k) hell I, ?_, hno I hI⟩
    exact explicitKmsEncodedReductionMapVariableMajor_on_source_eq_encode hell I

/-! ## Assembly from the named UniqueGames.KMS parameter boundary

The semantic UniqueGames.KMS proof already supplies the two source endpoints for the same fixed copy count.
The verified Frontier machine supplies the polynomial-time bound for the total wire. -/

set_option maxHeartbeats 1500000 in
open Classical in
theorem encodedGapReducesPoly_of_variableMajor_kms_parameters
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
      Real.exp (-(Rao.raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (m₀ : ℕ)
    (hm₀ : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < kmsPointsLowerEndpointHalf δ α C j ell / 8)
    (hε : 0 ≤ ε) (hεloss : ε * 227 * k ≤ δ) :
    UniqueGames.DKKMS.EncodedGapReducesPoly bundledThreeLinInputEncoding transitiveGameEncoding
      (Reduction.Gap3LinYes ε) (Reduction.Gap3LinNo s)
      (fun G => Reduction.JDeltaYes ell δ G)
      (fun G => Reduction.JDeltaNo ell j δ G) := by
  apply encodedGapReducesPoly_of_variableMajor_computable
    (hell := hell)
    (explicitKmsEncodedReductionMapVariableMajor_computableInPolyTime m₀ ell k)
  · intro I hI
    rcases hI with ⟨⟨hreg, hm⟩, x, hsat⟩
    have hr : 0 < max k m₀ := by omega
    have hrk : k ≤ max k m₀ := Nat.le_max_left _ _
    simpa [explicitKmsVariableMajorTargetGame] using
      (ExecutableExplicitGame.canonicalCatalogueDirectJDeltaYes_of_variableMajor_source_assignment
        (I := I) (r := max k m₀) (ell := ell) (k := k) (δ := δ) (ε := ε)
        hr hrk hm hell hellk hε hεloss x hsat)
  · intro I hI
    rcases hI with ⟨⟨hreg, hm⟩, hsat⟩
    have hr : 0 < max k m₀ := by omega
    have hrk : k ≤ max k m₀ := Nat.le_max_left _ _
    have hmr0 : m₀ ≤ max k m₀ := Nat.le_max_right _ _
    have hcopy : max k m₀ ≤ max k m₀ * I.m :=
      Nat.le_mul_of_pos_right _ hm
    have hmr : m₀ ≤ max k m₀ * I.m := hmr0.trans hcopy
    have hthreshold := hm₀ (max k m₀ * I.m) hmr
    simpa [explicitKmsVariableMajorTargetGame] using
      (ExecutableExplicitGame.canonicalCatalogueDirectJDeltaNo_of_variableMajor_disjointCopy_sourceSize
        I (max k m₀) hr hrk hm hsat hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα
        hell hellk hscaleHalf hPow hNum nMain hNMain hMainAtGeneric hBlockExp
        hthreshold.1 hthreshold.2)

end
end ComputationalEncoding
end UniqueGames.KMS
