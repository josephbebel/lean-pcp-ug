import UniqueGames.KMS.Encoding.ReductionMap
import UniqueGames.KMS.ExplicitGame.CopiedSoundness

noncomputable section

namespace UniqueGames.KMS.Reduction

open ConstantRegime DKKMS DKKMS.ThreeLin OuterPoints Games Grassmann.Pseudorandom
open GlobalColoring TransitiveGame ComputationalEncoding ExecutableExplicitGame
open Boolean Grassmann Games.Rao

open Classical in
/-- The YES/NO promises of the explicit catalogue target game, at the fixed parameters of
`gapReduces_of_kms_parameters` and a source-cardinality threshold `m₀`. -/
theorem explicitKmsTargets_of_parameters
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
    (m₀ : ℕ)
    (hm₀ : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < kmsPointsLowerEndpointHalf δ α C j ell / 8)
    (hε : 0 ≤ ε) (hεloss : ε * 227 * k ≤ δ) :
    (∀ I : BundledThreeLin, Gap3LinYes ε I →
      JDeltaYes ell δ (explicitKmsTargetGame (m₀ := m₀) (ell := ell) (k := k) hell I)) ∧
    (∀ I : BundledThreeLin, Gap3LinNo s I →
      JDeltaNo ell j δ (explicitKmsTargetGame (m₀ := m₀) (ell := ell) (k := k) hell I)) := by
  have hr : 0 < max k m₀ := lt_of_lt_of_le (by omega) (le_max_left k m₀)
  have hrk : k ≤ max k m₀ := le_max_left k m₀
  refine ⟨?_, ?_⟩
  · intro I hI
    obtain ⟨⟨hreg, hm⟩, x, hx⟩ := hI
    exact canonicalCatalogueDirectJDeltaYes_of_source_assignment (I := I) (r := max k m₀)
      (ell := ell) (k := k) (δ := δ) (ε := ε) hr hrk hm hell hellk hε hεloss x hx
  · intro I hI
    obtain ⟨⟨hreg, hm⟩, hsat⟩ := hI
    have hmr : m₀ ≤ max k m₀ * I.m := by
      calc m₀ ≤ max k m₀ := le_max_right k m₀
        _ ≤ max k m₀ * I.m := Nat.le_mul_of_pos_right _ hm
    obtain ⟨hsize, hLoss⟩ := hm₀ (max k m₀ * I.m) hmr
    exact canonicalCatalogueDirectJDeltaNo_of_disjointCopy_sourceSize (s := s) (β := β) (j := j)
      (ell := ell) (k := k) (q := q) (δ := δ) (C := C) (α := α) I (max k m₀) hr hrk hm hsat
      hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk hscaleHalf hPow hNum nMain hNMain
      hMainAtGeneric hBlockExp hsize hLoss

end UniqueGames.KMS.Reduction
