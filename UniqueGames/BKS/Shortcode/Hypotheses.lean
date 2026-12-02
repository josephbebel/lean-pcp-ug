import UniqueGames.BKS.Shortcode.NiceSet
import UniqueGames.BKS.Shortcode.Uniquifying

/-!
# Soundness hypotheses for the shortcode test

This file states the two soundness hypotheses of Barak–Kothari–Steurer (BKS) for the shortcode
test, one for the unique variant (`UniqueSoundnessHypothesis`) and one for the degree-2 test
(`ShortcodeSoundnessHypothesis`), with the quantifier order "large `ell`, then large `n`" used
by Dinur–Khot–Kindler–Minzer–Safra (DKKMS). Using the uniquifying lemma (`uniquifying`), it proves
that the first implies the second (`uniqueSoundness_implies_shortcodeSoundness`).
-/

noncomputable section

namespace UniqueGames.BKS


open scoped Matrix
open Boolean

variable {ell n : ℕ}

/-- The common decoding conclusion of the two shortcode soundness hypotheses:
on an `r`-nice conditioning set, the labeling has density at least `δ` of one
affine row-evaluation strategy. -/
def HasAffineDecoder (r : ℕ) (δ : ℝ) (F : Labeling ell n) : Prop :=
  ∃ T : NiceSet ell n, T.complexity ≤ r ∧ Nonempty T.Carrier ∧
    ∃ z : Fin n → F2, ∃ u : Fin ell → F2, δ ≤ decoderDensity T F z u

/-- Unique-test soundness at fixed parameters: every labeling passing the unique test with
probability at least `η` has an affine decoder of density at least `δ` on a nonempty nice set of
complexity at most `r` (`HasAffineDecoder r δ F`). -/
def UniqueSoundnessAt (η δ : ℝ) (r ell n : ℕ) : Prop :=
  ∀ F : Labeling ell n, η ≤ accUnique F → HasAffineDecoder r δ F

/-- Degree-2 shortcode soundness at fixed parameters: every labeling passing the degree-2 test
with probability at least `η` has an affine decoder of density at least `δ` on a nonempty nice
set of complexity at most `r` (`HasAffineDecoder r δ F`). -/
def ShortcodeSoundnessAt (η δ : ℝ) (r ell n : ℕ) : Prop :=
  ∀ F : Labeling ell n, η ≤ acc F → HasAffineDecoder r δ F

/-- **BKS soundness hypothesis for the unique test**: for every `η > 0` there are `δ > 0` and `r`
such that, for all large `ell` and then all large `n`, `UniqueSoundnessAt η δ r ell n` holds. -/
def UniqueSoundnessHypothesis : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ, ∃ ell₀ : ℕ, ∀ ell ≥ ell₀,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, UniqueSoundnessAt η δ r ell n

/-- **BKS soundness hypothesis for the degree-2 shortcode test**: for every `η > 0` there are
`δ > 0` and `r` such that, for all large `ell` and then all large `n`,
`ShortcodeSoundnessAt η δ r ell n` holds. -/
def ShortcodeSoundnessHypothesis : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ, ∃ ell₀ : ℕ, ∀ ell ≥ ell₀,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ShortcodeSoundnessAt η δ r ell n

/-- Shifting both a labeling and its affine decoder transports the decoder's
linear part from `z` to `z + h`. -/
theorem shift_eq_affine_iff (F : Labeling ell n) (h z : Fin n → F2)
    (u : Fin ell → F2) (M : Mat ell n) :
    shift F h M = affine z u M ↔ F M = affine (z + h) u M := by
  have hdouble : M *ᵥ h + M *ᵥ h = 0 := by
    ext i
    have htwo : (2 : F2) = 0 := by decide
    calc
      (M *ᵥ h) i + (M *ᵥ h) i = (2 : F2) * (M *ᵥ h) i := by ring
      _ = 0 := by rw [htwo, zero_mul]
  constructor
  · intro hEq
    change F M + M *ᵥ h = affine z u M at hEq
    calc
      F M = F M + ((M *ᵥ h) + (M *ᵥ h)) := by
        rw [hdouble]
        simp
      _ = (F M + M *ᵥ h) + M *ᵥ h := by abel
      _ = affine z u M + M *ᵥ h := by rw [hEq]
      _ = affine (z + h) u M := by
        simp only [affine_apply, Matrix.mulVec_add]
        abel
  · intro hEq
    rw [shift_apply, hEq]
    simp only [affine_apply, Matrix.mulVec_add]
    calc
      M *ᵥ z + M *ᵥ h + u + M *ᵥ h =
          M *ᵥ z + u + ((M *ᵥ h) + (M *ᵥ h)) := by abel
      _ = M *ᵥ z + u := by
        rw [hdouble]
        simp

/-- Decoder density is unchanged by transporting `z` to `z + h`. -/
theorem decoderDensity_shift (T : NiceSet ell n) (F : Labeling ell n)
    (h z : Fin n → F2) (u : Fin ell → F2) :
    decoderDensity T (shift F h) z u = decoderDensity T F (z + h) u := by
  classical
  unfold decoderDensity
  apply congrArg Probability.avg
  funext M
  simp only [shift_eq_affine_iff]

/-- Fixed-parameter form of the implication: unique-test soundness at acceptance threshold `η / 2`
gives degree-2 soundness at threshold `η`, via `uniquifying`. -/
theorem uniqueSoundnessAt_implies_shortcodeSoundnessAt {η δ : ℝ} {r ell n : ℕ}
    (hUnique : UniqueSoundnessAt (η / 2) δ r ell n) :
    ShortcodeSoundnessAt η δ r ell n := by
  intro F hF
  obtain ⟨h, hshift⟩ := uniquifying F
  have hη : η / 2 ≤ accUnique (shift F h) := by
    apply le_trans _ hshift
    linarith
  obtain ⟨T, hTr, hTne, z, u, hdecode⟩ := hUnique (shift F h) hη
  refine ⟨T, hTr, hTne, z + h, u, ?_⟩
  rw [← decoderDensity_shift]
  exact hdecode

/-- **BKS, unique soundness implies shortcode soundness.** Soundness of the unique shortcode test
implies soundness of the degree-2 shortcode test. -/
theorem uniqueSoundness_implies_shortcodeSoundness
    (hUnique : UniqueSoundnessHypothesis) : ShortcodeSoundnessHypothesis := by
  intro η hη
  obtain ⟨δ, hδ, r, ell₀, hlarge⟩ := hUnique (η / 2) (by positivity)
  refine ⟨δ, hδ, r, ell₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hn⟩ := hlarge ell hell
  exact ⟨n₀, fun n hn₀ => uniqueSoundnessAt_implies_shortcodeSoundnessAt (hn n hn₀)⟩

end UniqueGames.BKS
