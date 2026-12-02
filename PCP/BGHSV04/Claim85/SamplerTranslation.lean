import PCP.BGHSV04.Claim85.CharacterSurvival

/-!
# Claim 8.5: removing zero directions

A small-bias direction sampler whose index set is smaller than `F^m` can be translated by a common
shift so that no direction is zero; translation multiplies each character average by a unimodular
constant, so the bias is unchanged (`exists_nonzero_translate_preserving_smallBias`). This is used
for the line samplers of Claim 8.5 in §8.1 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*.
-/

namespace PCP.BGHSV04
section
open PCP.MRLowDegree

open DHK

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {Y : Type*} [Fintype Y]

/-- If `|Y| < |F^m|` and `direction` is `λ`-biased, some shift makes every `direction y + shift`
nonzero while keeping the family `λ`-biased. -/
theorem exists_nonzero_translate_preserving_smallBias {m : ℕ}
    (direction : Y → (Fin m → F)) (lambda : ℝ)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hcard : Fintype.card Y < Fintype.card (Fin m → F)) :
    ∃ shift : Fin m → F,
      (∀ y : Y, direction y + shift ≠ 0) ∧
        finiteFieldSmallBias (fun y => direction y + shift) lambda := by
  let forbidden : Finset (Fin m → F) :=
    Finset.univ.image (fun y : Y => -direction y)
  have hforbidden_card : forbidden.card ≤ Fintype.card Y := by
    dsimp [forbidden]
    exact Finset.card_image_le
  have hforbidden_lt : forbidden.card < Fintype.card (Fin m → F) :=
    hforbidden_card.trans_lt hcard
  have hex : ∃ shift : Fin m → F, shift ∉ forbidden := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin m → F)) ⊆ forbidden := by
      intro shift hshift
      exact h shift
    have hle : Fintype.card (Fin m → F) ≤ forbidden.card := by
      simpa using Finset.card_le_card hsub
    exact (Nat.not_le_of_lt hforbidden_lt) hle
  obtain ⟨shift, hshift⟩ := hex
  refine ⟨shift, ?_, ?_⟩
  · intro y hy
    apply hshift
    rw [Finset.mem_image]
    refine ⟨y, Finset.mem_univ _, ?_⟩
    exact (eq_neg_of_add_eq_zero_right hy).symm
  · intro ξ hξ
    have havg :
        complexAvg (fun y : Y =>
            finiteFieldLinearAddChar (F := F) ξ (direction y + shift)) =
          finiteFieldLinearAddChar (F := F) ξ shift *
            complexAvg (fun y : Y =>
              finiteFieldLinearAddChar (F := F) ξ (direction y)) := by
      calc
        complexAvg (fun y : Y =>
            finiteFieldLinearAddChar (F := F) ξ (direction y + shift)) =
            complexAvg (fun y : Y =>
              finiteFieldLinearAddChar (F := F) ξ shift *
                finiteFieldLinearAddChar (F := F) ξ (direction y)) := by
          apply congrArg complexAvg
          funext y
          rw [AddChar.map_add_eq_mul]
          ring
        _ = finiteFieldLinearAddChar (F := F) ξ shift *
            complexAvg (fun y : Y =>
              finiteFieldLinearAddChar (F := F) ξ (direction y)) :=
          complexAvg.const_mul _ _
    rw [havg, norm_mul, AddChar.norm_apply, one_mul]
    exact hsmall ξ hξ

end
end
end PCP.BGHSV04
