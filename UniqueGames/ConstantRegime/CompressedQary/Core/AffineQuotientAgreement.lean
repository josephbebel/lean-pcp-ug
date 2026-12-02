import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.OuterReduction

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.AffineQuotientAgreement

Interface for the genuine low-density affine-quotient agreement theorem.

The generic quotient-fiber cover is not strong enough for the final compressed Grassmann route:
its list sizes make quotient-collision errors too large.  The correct hard inner theorem is a
direct transfer from compressed quotient-patch value to bounded-list value for the affine
projection outer instance.

This file does not prove that hard agreement theorem.  It records the exact statement downstream
code should consume, and proves the finite parameter step after that theorem: agreement plus
ordinary affine-projection outer soundness gives compressed soundness `≤ δ`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
An abstract quotient-patch compressed model built over affine projection outer instances.

`r` is the quotient rank/local table parameter.  The model keeps labelings for all ranks so the
rank parameter is visible in the type, while `value` is evaluated at the fixed rank `r`.
-/
structure AffineQuotientCompressedModel (q r : ℕ) [NeZero q] where
  Labeling : ℕ → {D : ℕ} → AffineProjectionOuter q D → Type*
  value : {D : ℕ} → (G : AffineProjectionOuter q D) → Labeling r G → ℝ

/--
Low-density affine-quotient agreement.

For every agreement loss `εagr`, the compressed value is bounded by `εagr` plus any certified
`(NU,NV)` bounded-list soundness bound for the same affine projection outer instance.  This is the
hard Grassmann/shortcode stitching theorem boundary for the quotient-patch route.
-/
def LowDensityAffineQuotientAgreement
    {q r : ℕ} [NeZero q] (M : AffineQuotientCompressedModel q r) : Prop :=
  ∀ εagr : ℝ, 0 < εagr →
    ∃ NU NV : ℕ,
      0 < NU ∧ 0 < NV ∧
        ∀ {D : ℕ} (G : AffineProjectionOuter q D) (ℓ : M.Labeling r G) {ν : ℝ},
          G.ListSound NU NV ν → M.value G ℓ ≤ εagr + ν

namespace LowDensityAffineQuotientAgreement

variable {q r : ℕ} [NeZero q] {M : AffineQuotientCompressedModel q r}

/--
Agreement plus ordinary affine-projection outer soundness gives compressed soundness `≤ δ`.

The agreement theorem supplies `NU,NV` for `εagr = δ/2`; ordinary-to-list soundness is then used
with outer soundness target `δ / (2 * NU * NV)`.
-/
theorem soundness_of_outerSound
    (hagr : LowDensityAffineQuotientAgreement M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ NU NV : ℕ,
      0 < NU ∧ 0 < NV ∧
        ∀ {D : ℕ} (G : AffineProjectionOuter q D),
          (∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling,
            G.value labU labV ≤ δ / (2 * (NU : ℝ) * (NV : ℝ))) →
          ∀ ℓ : M.Labeling r G, M.value G ℓ ≤ δ := by
  have hhalf : 0 < δ / 2 := by
    positivity
  rcases hagr (δ / 2) hhalf with ⟨NU, NV, hNU, hNV, htransfer⟩
  refine ⟨NU, NV, hNU, hNV, ?_⟩
  intro D G hOuterSound ℓ
  let s : ℝ := δ / (2 * (NU : ℝ) * (NV : ℝ))
  have hNU_ne : (NU : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hNU)
  have hNV_ne : (NV : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hNV)
  have hbudget : (NU : ℝ) * (NV : ℝ) * s ≤ δ / 2 := by
    dsimp [s]
    field_simp [hNU_ne, hNV_ne]
    norm_num
  have hlist : G.ListSound NU NV (δ / 2) := by
    exact AffineProjectionOuter.ListSound.of_ordinarySound
      (G := G) NU NV (s := s) (ν := δ / 2) hOuterSound hbudget
  have hval := htransfer G ℓ hlist
  linarith

/--
No-case compressed soundness for a tunable affine-projection outer reduction family.

This packages the parameter choice
`s = δ / (2 * NU * NV)`, where `NU,NV` are supplied by low-density agreement.
-/
theorem soundness_of_outerReduction
    (hagr : LowDensityAffineQuotientAgreement M)
    (F : AffineProjectionOuterGapReductionFamily q Source IsYes)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {φ : Source}
    (hno : ¬ IsYes φ) :
    ∃ NU NV : ℕ,
      0 < NU ∧ 0 < NV ∧
        let s : ℝ := δ / (2 * (NU : ℝ) * (NV : ℝ))
        ∃ hs : 0 < s,
          ∀ ℓ : M.Labeling r (F.outer ε s hε hs φ),
            M.value (F.outer ε s hε hs φ) ℓ ≤ δ := by
  rcases hagr.soundness_of_outerSound hδ with ⟨NU, NV, hNU, hNV, hsound⟩
  refine ⟨NU, NV, hNU, hNV, ?_⟩
  let s : ℝ := δ / (2 * (NU : ℝ) * (NV : ℝ))
  have hs : 0 < s := by
    dsimp [s]
    positivity
  refine ⟨hs, ?_⟩
  intro ℓ
  exact hsound (F.outer ε s hε hs φ) (F.soundness ε s hε hs φ hno) ℓ

end LowDensityAffineQuotientAgreement

end

end UniqueGames.ConstantRegime
