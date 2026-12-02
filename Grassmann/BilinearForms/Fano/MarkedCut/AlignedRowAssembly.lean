import Grassmann.BilinearForms.Fano.MarkedCut.AlignedRowBranch

/-!
# Installing the rounded overlap sketch in a row-aligned local cross

If the local cross of a plane `n` has row direction `x` (a point of `n`), it is a row sketch or a
mixed cross with row direction `x`. Replacing its row function by the rounded overlap sketch
`fanoRoundedConditionalOverlapSketch` at `x` gives a row or mixed cross within `343` times the
average distance from the seven local crosses to `g` (`Cross.exists_decoded_alignedCross_close`).
For a mixed cross only the half `v ⬝ z = σ` on which the row function is used changes. This is used
when the component representatives form a dual Fano line and in the two-component case of the
marked cut.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- Replacing the row function `phi` of a mixed cross with column direction `v` and bit `σ` by
`chi` moves the cross by exactly the disagreement of `phi` and `chi` on the half `v ⬝ z = σ`
(`rowBranchSelectedHalfDisagreement`). -/
theorem hammingDistance_mixedCross_rowBranchReplacement
    {p q : ℕ} (x : NonzeroVector p) (v : NonzeroVector q)
    (sigma : F2) (phi chi : FanoRowSketch q)
    (psi : (Fin p → F2) → Sign) :
    hammingDistance
        (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T)
        (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma chi psi T) =
      rowBranchSelectedHalfDisagreement v sigma phi chi := by
  unfold hammingDistance rowBranchSelectedHalfDisagreement
  change Probability.avg (fun T : MatrixSpace p q ↦
      if Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T =
          Cross.mixedCross x.1 v.1 x.2 v.2 sigma chi psi T
        then 0 else 1) =
    Probability.avg (fun z : Fin q → F2 ↦
      if dotProduct v.1 z = sigma then
        if phi z = chi z then 0 else 1
      else 0)
  calc
    Probability.avg (fun T : MatrixSpace p q ↦
        if Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T =
            Cross.mixedCross x.1 v.1 x.2 v.2 sigma chi psi T
          then 0 else 1) =
        Probability.avg (fun T : MatrixSpace p q ↦
          if dotProduct v.1 (rowReadout x.1 T) = sigma then
            if phi (rowReadout x.1 T) = chi (rowReadout x.1 T) then 0 else 1
          else 0) := by
      apply congrArg Probability.avg
      funext T
      by_cases hbranch : dotProduct v.1 (rowReadout x.1 T) = sigma
      · rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
        rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
        simp [hbranch]
      · rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
        rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
        simp [hbranch]
    _ = Probability.avg (fun z : Fin q → F2 ↦
        if dotProduct v.1 z = sigma then
          if phi z = chi z then 0 else 1
        else 0) := by
      exact avg_comp_nonzeroRowReadout x
        (fun z ↦ if dotProduct v.1 z = sigma then
          if phi z = chi z then 0 else 1
        else 0)

/-- If the local cross of a plane `n` has row direction `x ∈ n`, then the row sketch in direction
`x`, or a mixed cross with row direction `x`, whose row function is the rounded overlap sketch at
`x`, is within `343 = 336 + 7` times the average distance from the seven local crosses to `g`. -/
theorem exists_decoded_alignedCross_close
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (n x : NonzeroVector 3) (hxn : x.1 ∈ fanoPlane n)
    (hrow : (localCross n).rowDirection? = some x) :
    hammingDistance
        (fun T ↦ Cross.rowSketch x.1
          (fanoRoundedConditionalOverlapSketch
            (fun m T ↦ localCross m T) x) T) g ≤
      343 * Probability.avg (fun m : NonzeroVector 3 ↦
        hammingDistance (fun T ↦ localCross m T) g) ∨
    ∃ (v : NonzeroVector q) (sigma : F2)
        (psi : (Fin 3 → F2) → Sign),
      hammingDistance
          (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
            (fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x) psi T) g ≤
        343 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g) := by
  let localError : NonzeroVector 3 → ℝ := fun m ↦
    hammingDistance (fun T ↦ localCross m T) g
  have hlocalErrorNonneg : ∀ m, 0 ≤ localError m := by
    intro m
    exact hammingDistance_nonneg _ _
  have hnError : localError n ≤ 7 * Probability.avg localError := by
    have hselect := Probability.value_le_card_mul_avg_of_nonneg
      localError hlocalErrorNonneg n
    rw [card_nonzeroVector_three] at hselect
    exact hselect
  rcases alignedRowBranch_disagreement_to_fanoRounded_le_commonAmbient
      localCross g n x hxn hrow with
    ⟨phi, hconstructor, hbranch⟩ |
      ⟨v, sigma, phi, psi, hconstructor, hbranch⟩
  · left
    have hreplace :
        hammingDistance
            (fun T ↦ Cross.rowSketch x.1
              (fanoRoundedConditionalOverlapSketch
                (fun m T ↦ localCross m T) x) T)
            (fun T ↦ Cross.rowSketch x.1 phi T) =
          hammingDistance
            (fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x) phi := by
      unfold hammingDistance
      exact avg_comp_nonzeroRowReadout x
        (fun z ↦ if
          fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x z = phi z then 0 else 1)
    have htriangle := hammingDistance_triangle
      (fun T ↦ Cross.rowSketch x.1
        (fanoRoundedConditionalOverlapSketch
          (fun m T ↦ localCross m T) x) T)
      (fun T ↦ Cross.rowSketch x.1 phi T) g
    rw [hreplace] at htriangle
    rw [hammingDistance_symm
      (fanoRoundedConditionalOverlapSketch (fun m T ↦ localCross m T) x)
      phi] at htriangle
    rw [← hconstructor] at htriangle
    change hammingDistance
        (fun T ↦ Cross.rowSketch x.1
          (fanoRoundedConditionalOverlapSketch
            (fun m T ↦ localCross m T) x) T) g ≤
      hammingDistance phi
          (fanoRoundedConditionalOverlapSketch
            (fun m T ↦ localCross m T) x) + localError n at htriangle
    linarith
  · right
    refine ⟨v, sigma, psi, ?_⟩
    have hreplace := hammingDistance_mixedCross_rowBranchReplacement
      x v sigma phi
        (fanoRoundedConditionalOverlapSketch (fun m T ↦ localCross m T) x) psi
    have htriangle := hammingDistance_triangle
      (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
        (fanoRoundedConditionalOverlapSketch
          (fun m T ↦ localCross m T) x) psi T)
      (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T) g
    rw [hammingDistance_symm
      (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
        (fanoRoundedConditionalOverlapSketch
          (fun m T ↦ localCross m T) x) psi T)
      (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T)] at htriangle
    rw [hreplace] at htriangle
    rw [← hconstructor] at htriangle
    change hammingDistance
        (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
          (fanoRoundedConditionalOverlapSketch
            (fun m T ↦ localCross m T) x) psi T) g ≤
      rowBranchSelectedHalfDisagreement v sigma phi
          (fanoRoundedConditionalOverlapSketch
            (fun m T ↦ localCross m T) x) + localError n at htriangle
    linarith

end Cross

end
end Grassmann.BilinearForms
