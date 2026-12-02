import Probability.Events.Basic
import Probability.Events.ProductConditioning
import Mathlib.Data.Finset.Max

/-!
# Plurality value over a finite sample space

Lemma 66 of Arora–Lund–Motwani–Sudan–Szegedy corrects the point table by the *plurality* of the
line-polynomial values through each point. This module defines the plurality value of a
function `g : Ω → β` on a finite, nonempty sample space and proves the property the correction
argument uses: if the plurality value is not `b`, then a uniform sample equals `b` with
probability at most `1/2`.
-/

namespace PCP.ALMSS
section

open Probability

noncomputable section

variable {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq β]

/-- A plurality (most frequent) value of `g : Ω → β`: a value whose fiber under
`g` has maximal cardinality. -/
noncomputable def pluralityValue (g : Ω → β) : β :=
  Classical.choose
    (Finset.exists_max_image (Finset.image g Finset.univ)
      (fun b => (Finset.univ.filter (fun ω => g ω = b)).card)
      (Finset.image_nonempty.mpr Finset.univ_nonempty))

/-- Every value's fiber is no larger than the plurality value's fiber. -/
theorem fiber_card_le_pluralityValue (g : Ω → β) (b : β) :
    (Finset.univ.filter (fun ω => g ω = b)).card ≤
      (Finset.univ.filter (fun ω => g ω = pluralityValue g)).card := by
  classical
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (Finset.image g Finset.univ)
      (fun b => (Finset.univ.filter (fun ω => g ω = b)).card)
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
  by_cases hb : b ∈ Finset.image g Finset.univ
  · exact hspec.2 b hb
  · have hempty : Finset.univ.filter (fun ω => g ω = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ω _ hcontra
      exact hb (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, hcontra⟩)
    rw [hempty]; simp

/-- **Plurality bound.** If the plurality value of `g` is not `b`, then a uniformly random
sample takes value `b` with probability `≤ 1/2`. -/
theorem eventProb_eq_le_half_of_pluralityValue_ne (g : Ω → β) {b : β}
    (hb : pluralityValue g ≠ b) :
    eventProb (fun ω => g ω = b) ≤ 1 / 2 := by
  classical
  have hcardpos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hdisj :
      Disjoint (Finset.univ.filter (fun ω => g ω = b))
        (Finset.univ.filter (fun ω => g ω = pluralityValue g)) := by
    rw [Finset.disjoint_left]
    intro ω hωb hωp
    rw [Finset.mem_filter] at hωb hωp
    exact hb (hωp.2.symm.trans hωb.2)
  have hsum :
      (Finset.univ.filter (fun ω => g ω = b)).card
        + (Finset.univ.filter (fun ω => g ω = pluralityValue g)).card
        ≤ Fintype.card Ω := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hle := fiber_card_le_pluralityValue g b
  have h2 : 2 * (Finset.univ.filter (fun ω => g ω = b)).card ≤ Fintype.card Ω := by omega
  have h2r : (2 : ℝ) * ((Finset.univ.filter (fun ω => g ω = b)).card : ℝ)
      ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast h2
  rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable, div_le_iff₀ hcardpos]
  linarith

end

end
end PCP.ALMSS
