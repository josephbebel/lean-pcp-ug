import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Cutoff.SliceMixture

namespace Invariance.FKMW

open scoped BigOperators
open Real

/-!
# Standardized Hamming weight

The standardized Hamming weight `S = (|x| - np)/√(p(1-p)n)` (with `p = r/n`) used in the cutoff
argument of the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer. On the Boolean
cube it is a function of `hammingWeight`. This file defines it, at a slice size `k` and on the
cube, together with the rewrite lemmas that connect it to the abstract cutoff-mixture lemma of
`SliceCutoffMixture`.
-/

namespace StandardizedWeight

variable {n r : ℕ} {p : ℝ}

/-- The FKMW normalization factor `s = sqrt(p(1-p)n)`. -/
noncomputable def s (n : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (p * (1 - p) * (n : ℝ))

/-- The standardized weight `(k - r)/s` of the slice size `k`, with `s = √(p(1-p)n)`. -/
noncomputable def SAt (r : ℕ) (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - (r : ℝ)) / s n p

/-- The standardized weight `(|x| - r)/s` of a point `x` of the Boolean cube. -/
noncomputable def SBool (n r : ℕ) (p : ℝ) (x : Fin n → Bool) : ℝ :=
  SAt r n p (hammingWeight x)

@[simp] lemma s_def (n : ℕ) (p : ℝ) : s n p = Real.sqrt (p * (1 - p) * (n : ℝ)) := rfl

@[simp] lemma SAt_def (r n : ℕ) (p : ℝ) (k : ℕ) :
    SAt r n p k = ((k : ℝ) - (r : ℝ)) / Real.sqrt (p * (1 - p) * (n : ℝ)) := by
  simp [SAt, s]

@[simp] lemma SBool_def (n r : ℕ) (p : ℝ) (x : Fin n → Bool) :
    SBool n r p x =
      ((hammingWeight x : ℝ) - (r : ℝ)) / Real.sqrt (p * (1 - p) * (n : ℝ)) := by
  simp [SBool, SAt, s]

lemma cast_r_eq_n_mul_p_of_hp {n r : ℕ} (hn_pos : 0 < n) (p : ℝ) (hp : p = (r : ℝ) / n) :
    (r : ℝ) = (n : ℝ) * p := by
  -- Reuse the normalization lemma from `Invariance.FKMW.SliceToCube.Telescope`.
  simpa using (Invariance.FKMW.cast_r_eq_n_mul_p_of_hp (n := n) (r := r) hn_pos (p := p) hp)

/-- The cutoff `φ` of the standardized weight, as a function `k ↦ φ((k - r)/s)` of the slice
size `k`. -/
noncomputable def cutoffNat (φ : ℝ → ℝ) (n r : ℕ) (p : ℝ) : ℕ → ℝ :=
  fun k => φ (SAt r n p k)

@[simp] lemma cutoffNat_def (φ : ℝ → ℝ) (n r : ℕ) (p : ℝ) (k : ℕ) :
    cutoffNat φ n r p k = φ (((k : ℝ) - (r : ℝ)) / Real.sqrt (p * (1 - p) * (n : ℝ))) := by
  simp [cutoffNat, SAt_def]

/-- The cutoff evaluated on the Bool cube is just the cutoff at `hammingWeight`. -/
@[simp] lemma cutoffNat_hammingWeight (φ : ℝ → ℝ) (n r : ℕ) (p : ℝ) (x : Fin n → Bool) :
    cutoffNat φ n r p (hammingWeight x) = φ (SBool n r p x) := by
  simp [cutoffNat, SBool, SAt]

/-- For `φ = triBump σ`, the two support conditions needed by `SliceCutoffMixture` are automatic
when `0 < σ`. -/
lemma triBump_support (σ : ℝ) (hσ : 0 < σ) :
    (∀ t, 0 ≤ CutoffBump.triBump σ t) ∧ (∀ t, σ < |t| → CutoffBump.triBump σ t = 0) := by
  constructor
  · intro t; exact CutoffBump.triBump_nonneg σ t
  · intro t ht
    exact CutoffBump.triBump_eq_zero_of_abs_gt (σ := σ) (t := t) hσ ht

end StandardizedWeight

end Invariance.FKMW
