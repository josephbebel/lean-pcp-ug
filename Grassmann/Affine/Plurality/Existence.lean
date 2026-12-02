import Grassmann.Affine.Plurality.PointDecoder

/-!
# Existence of finite plurality decoders

Every function from a finite probability space to a finite set of colours has a most likely
colour, and the probability of differing from it is at most the probability that two independent
samples get different colours. In particular a function whose two independent samples disagree
with probability at most `ε` is `ε`-close to a constant; this is the degree-zero case of the
robust finite-difference low-degree test.
-/

namespace Grassmann.Affine

noncomputable section

namespace PluralityPointDecoder

variable {Ω Color : Type*}

/-- Every function `value : Ω → Color` on a finite space has a most likely colour. -/
theorem exists_plurality_value
    [Fintype Ω] [Fintype Color] [Nonempty Color]
    (value : Ω → Color) :
    ∃ plurality : Color,
      ∀ c : Color,
        Probability.eventProb (fun ω : Ω => value ω = c) ≤
          Probability.eventProb (fun ω : Ω => value ω = plurality) := by
  classical
  rcases Finset.exists_max_image (s := (Finset.univ : Finset Color))
      (f := fun c : Color => Probability.eventProb (fun ω : Ω => value ω = c))
      (by simp) with ⟨plurality, _hmem, hmax⟩
  exact ⟨plurality, fun c => hmax c (Finset.mem_univ c)⟩

/--
For every function `value : Ω → Color` on a finite space there is a colour `plurality` with
`P(value ≠ plurality) ≤ P(value ω₁ ≠ value ω₂)` for independent uniform `ω₁, ω₂`.
-/
theorem exists_plurality_error_le_pair_disagreement
    [Fintype Ω] [Nonempty Ω] [Fintype Color] [Nonempty Color] [DecidableEq Color]
    (value : Ω → Color) :
    ∃ plurality : Color,
      Probability.eventProb (fun ω : Ω => value ω ≠ plurality) ≤
        Probability.eventProb (fun pair : Ω × Ω => value pair.1 ≠ value pair.2) := by
  rcases exists_plurality_value value with ⟨plurality, hmax⟩
  exact ⟨plurality, plurality_error_le_pair_disagreement value plurality hmax⟩

/--
If two independent uniform samples of `value` differ with probability at most `ε`, then `value`
differs from some constant with probability at most `ε`.
-/
theorem exists_constant_close_of_pair_disagreement_le
    [Fintype Ω] [Nonempty Ω] [Fintype Color] [Nonempty Color] [DecidableEq Color]
    (value : Ω → Color) {ε : ℝ}
    (hpair :
      Probability.eventProb (fun pair : Ω × Ω => value pair.1 ≠ value pair.2) ≤ ε) :
    ∃ plurality : Color,
      Probability.eventProb (fun ω : Ω => value ω ≠ plurality) ≤ ε := by
  rcases exists_plurality_error_le_pair_disagreement value with ⟨plurality, hplurality⟩
  exact ⟨plurality, hplurality.trans hpair⟩

end PluralityPointDecoder

end

end Grassmann.Affine
