import Grassmann.BilinearForms.Fano.MarkedCut.ThreeComponentPattern
import Grassmann.BilinearForms.Stage24.SketchRounding
import Probability.Average.Pointwise

/-!
# Row functions of row-aligned local crosses

A cross whose row direction (`Cross.rowDirection?`) is a point `x` is either a row sketch in
direction `x` or a mixed cross with row direction `x`. In the first case its conditional profile
along `x` is its row function; in the second it is the row function on the half `v ⬝ z = σ` where
that function is used, and a column-fibre average on the other half.

The main result, `Cross.alignedRowBranch_disagreement_to_fanoRounded_le_commonAmbient`, compares
the row function of the local cross of a plane `n` with row direction `x ∈ n` with the rounded
overlap sketch at `x`: their disagreement (everywhere for a row sketch, on the half where the row
function is used for a mixed cross) is at most `336` times the average distance from the seven
local crosses to a common sign function `g`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- The fraction of `z` with `v ⬝ z = σ` (the half on which a mixed cross with column direction `v`
and bit `σ` uses its row function) at which `phi z ≠ chi z`. -/
def rowBranchSelectedHalfDisagreement {q : ℕ}
    (v : NonzeroVector q) (sigma : F2) (phi chi : FanoRowSketch q) : ℝ :=
  Probability.avg (fun z : Fin q → F2 ↦
    if dotProduct v.1 z = sigma then
      if phi z = chi z then 0 else 1
    else 0)

/-- If `profile` equals the sign function `phi` on the half `v ⬝ z = σ`, the disagreement of `phi`
with the sign rounding of `decoded` on that half is at most the squared `L²` distance between
`profile` and `decoded`. -/
theorem rowBranchSelectedHalfDisagreement_roundSign_le_realL2DistanceSq
    {q : ℕ} (v : NonzeroVector q) (sigma : F2) (phi : FanoRowSketch q)
    (profile decoded : (Fin q → F2) → ℝ)
    (hprofile : ∀ z, dotProduct v.1 z = sigma → profile z = (phi z : ℝ)) :
    rowBranchSelectedHalfDisagreement v sigma phi (fun z ↦ roundSign (decoded z)) ≤
      realL2DistanceSq profile decoded := by
  unfold rowBranchSelectedHalfDisagreement realL2DistanceSq
  apply Probability.avg_le_avg
  intro z
  by_cases hbranch : dotProduct v.1 z = sigma
  · rw [ite_eq_left hbranch, hprofile z hbranch]
    by_cases hsame : phi z = roundSign (decoded z)
    · simp [hsame]
      positivity
    · rw [ite_eq_right hsame]
      have hgap := one_le_abs_sub_roundSign_of_ne (phi z) (decoded z) hsame
      have habsNonneg : 0 ≤ |((phi z : Sign) : ℝ) - decoded z| := abs_nonneg _
      rw [← sq_abs]
      nlinarith
  · simp [hbranch]
    positivity

/-- If `profile` equals the sign function `phi` everywhere, the Hamming distance from `phi` to the
sign rounding of `decoded` is at most the squared `L²` distance between `profile` and `decoded`. -/
theorem hammingDistance_roundSign_le_realL2DistanceSq_of_profile_eq_rowBranch
    {q : ℕ} (phi : FanoRowSketch q)
    (profile decoded : (Fin q → F2) → ℝ)
    (hprofile : ∀ z, profile z = (phi z : ℝ)) :
    hammingDistance phi (fun z ↦ roundSign (decoded z)) ≤
      realL2DistanceSq profile decoded := by
  apply (hammingDistance_roundSign_le_avg_sq_sub phi decoded).trans_eq
  unfold realL2DistanceSq
  apply Probability.avg_eq_of_const
  intro z
  rw [hprofile z]

namespace Cross

/-- A cross with row direction `x` is either a row sketch in direction `x` or a mixed cross with row
direction `x`; in each case the theorem also gives its conditional profile along `x`. -/
theorem row_or_mixed_constructor_and_conditionalProfile_of_rowDirection_eq
    {p q : ℕ} (G : Cross p q) (x : NonzeroVector p)
    (hrow : G.rowDirection? = some x) :
    (∃ phi : FanoRowSketch q,
      G = Cross.rowSketch x.1 phi ∧
        ∀ z : Fin q → F2,
          conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
            (phi z : ℝ)) ∨
      ∃ (v : NonzeroVector q) (sigma : F2)
        (phi : FanoRowSketch q) (psi : (Fin p → F2) → Sign),
        G = Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi ∧
          ∀ z : Fin q → F2,
            conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
              if dotProduct v.1 z = sigma then (phi z : ℝ)
              else dotFiberAverage x.1 (fun c ↦ (psi c : ℝ))
                (dotProduct v.1 z) := by
  cases G with
  | rowSketch u phi =>
      by_cases hu : u ≠ 0
      · have hx : (⟨u, hu⟩ : NonzeroVector p) = x := by
          apply Option.some.inj
          simpa [rowDirection?, hu] using hrow
        subst x
        left
        refine ⟨phi, rfl, ?_⟩
        intro z
        exact conditionalRowAverage_comp_rowReadout_same
          (⟨u, hu⟩ : NonzeroVector p) (fun y ↦ (phi y : ℝ)) z
      · simp [rowDirection?, hu] at hrow
  | columnSketch v psi =>
      simp [rowDirection?] at hrow
  | mixedCross u v hu hv sigma phi psi =>
      have hx : (⟨u, hu⟩ : NonzeroVector p) = x := by
        apply Option.some.inj
        exact hrow
      subst x
      right
      refine ⟨⟨v, hv⟩, sigma, phi, psi, rfl, ?_⟩
      intro z
      exact conditionalRowAverage_mixedCross
        (⟨u, hu⟩ : NonzeroVector p) (⟨v, hv⟩ : NonzeroVector q)
          sigma phi psi z

/-- For a mixed cross with row direction `x`, column direction `v` and bit `σ`, the conditional
profile along `x` equals the row function at every `z` with `v ⬝ z = σ`. -/
theorem conditionalProfile_eq_rowBranch_of_mixedCross_of_branch_eq
    {p q : ℕ} (x : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : FanoRowSketch q) (psi : (Fin p → F2) → Sign)
    (z : Fin q → F2) (hbranch : dotProduct v.1 z = sigma) :
    conditionalRowAverage x.1
        (fun T ↦
          ((Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T : Sign) : ℝ)) z =
      (phi z : ℝ) := by
  rw [conditionalRowAverage_mixedCross]
  simp [hbranch]

/-- For a mixed cross with row direction `x`, column direction `v` and bit `σ`, the conditional
profile along `x` at a `z` with `v ⬝ z ≠ σ` is the corresponding column-fibre average of the column
function. -/
theorem conditionalProfile_eq_columnFiberAverage_of_mixedCross_of_branch_ne
    {p q : ℕ} (x : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : FanoRowSketch q) (psi : (Fin p → F2) → Sign)
    (z : Fin q → F2) (hbranch : dotProduct v.1 z ≠ sigma) :
    conditionalRowAverage x.1
        (fun T ↦
          ((Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi T : Sign) : ℝ)) z =
      dotFiberAverage x.1 (fun c ↦ (psi c : ℝ)) (dotProduct v.1 z) := by
  rw [conditionalRowAverage_mixedCross]
  simp [hbranch]

/-- For a plane `n` and a point `x ∈ n`, the squared distance between the conditional profile of
`localCross n` at `x` and the decoded profile at `x` is at most `336` times the average distance
from the seven local crosses to `g`. The constant is `3 · 16 · 7`: one of three planes against
their average, the pairwise estimate
`fanoPoint_conditionalPairwise_le_sixteen_mul_commonAmbient`, and one of seven points against their
average. -/
theorem fanoConditionalOverlapProfile_decodingError_le_336_mul_commonAmbient
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign) (n x : NonzeroVector 3)
    (hxn : x.1 ∈ fanoPlane n) :
    realL2DistanceSq
        (fanoConditionalOverlapProfile
          (fun m T ↦ localCross m T) x
            (⟨n, hxn⟩ : FanoPlanesThroughPoint x))
        (fanoDecodedConditionalOverlapProfile
          (fun m T ↦ localCross m T) x) ≤
      336 * Probability.avg (fun m : NonzeroVector 3 ↦
        hammingDistance (fun T ↦ localCross m T) g) := by
  let profileError : FanoPlanesThroughPoint x → ℝ := fun m ↦
    realL2DistanceSq
      (fanoConditionalOverlapProfile (fun k T ↦ localCross k T) x m)
      (fanoDecodedConditionalOverlapProfile (fun k T ↦ localCross k T) x)
  have hprofileNonneg : ∀ m, 0 ≤ profileError m := by
    intro m
    unfold profileError realL2DistanceSq
    apply Probability.avg_nonneg
    intro z
    positivity
  have hselect := Probability.value_le_card_mul_avg_of_nonneg
    profileError hprofileNonneg (⟨n, hxn⟩ : FanoPlanesThroughPoint x)
  rw [card_fanoPlanesThroughPoint] at hselect
  have hdecode := fanoPoint_conditionalDecodingError_le_pairwise
    (fun m T ↦ localCross m T) x
  change Probability.avg profileError ≤
    fanoPointConditionalOverlapDisagreement (fun m T ↦ localCross m T) x at hdecode
  have hpairwise := fanoPoint_conditionalPairwise_le_sixteen_mul_commonAmbient
    (fun m T ↦ localCross m T) g x
  let pointError : NonzeroVector 3 → ℝ := fun y ↦
    Probability.avg (fun m : FanoPlanesThroughPoint y ↦
      hammingDistance (fun T ↦ localCross m.1 T) g)
  have hpointNonneg : ∀ y, 0 ≤ pointError y := by
    intro y
    unfold pointError
    apply Probability.avg_nonneg
    intro m
    exact hammingDistance_nonneg _ _
  have hpointSelect := Probability.value_le_card_mul_avg_of_nonneg
    pointError hpointNonneg x
  rw [card_nonzeroVector_three] at hpointSelect
  have hcomm := avg_avg_fanoIncidence_comm
    (weight := fun m (_ : FanoPlanePoint m) ↦
      hammingDistance (fun T ↦ localCross m T) g)
  have hpointAverage : Probability.avg pointError =
      Probability.avg (fun m : NonzeroVector 3 ↦
        hammingDistance (fun T ↦ localCross m T) g) := by
    rw [← hcomm]
    apply Probability.avg_eq_of_const
    intro m
    exact Probability.avg_const _
  rw [hpointAverage] at hpointSelect
  change Probability.avg profileError ≤
      fanoPointConditionalOverlapDisagreement
        (fun m T ↦ localCross m T) x at hdecode
  change fanoPointConditionalOverlapDisagreement
      (fun m T ↦ localCross m T) x ≤ 16 * pointError x at hpairwise
  change profileError ⟨n, hxn⟩ ≤ 3 * Probability.avg profileError at hselect
  change pointError x ≤ 7 * Probability.avg (fun m : NonzeroVector 3 ↦
    hammingDistance (fun T ↦ localCross m T) g) at hpointSelect
  calc
    profileError ⟨n, hxn⟩ ≤ 3 * Probability.avg profileError := hselect
    _ ≤ 3 * fanoPointConditionalOverlapDisagreement
        (fun m T ↦ localCross m T) x := by
      exact mul_le_mul_of_nonneg_left hdecode (by norm_num)
    _ ≤ 3 * (16 * pointError x) := by
      exact mul_le_mul_of_nonneg_left hpairwise (by norm_num)
    _ ≤ 3 * (16 * (7 * Probability.avg (fun m : NonzeroVector 3 ↦
        hammingDistance (fun T ↦ localCross m T) g))) := by
      gcongr
    _ = 336 * Probability.avg (fun m : NonzeroVector 3 ↦
        hammingDistance (fun T ↦ localCross m T) g) := by
      ring

/-- If the local cross of a plane `n` has row direction `x ∈ n`, then either it is a row sketch
`rowSketch x phi` with `phi` within `336 ε` of the rounded overlap sketch at `x`, or it is a mixed
cross with row direction `x` whose row function disagrees with the rounded overlap sketch on the
half where it is used with rate at most `336 ε`. Here `ε` is the average distance from the seven
local crosses to `g`. -/
theorem alignedRowBranch_disagreement_to_fanoRounded_le_commonAmbient
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (n x : NonzeroVector 3) (hxn : x.1 ∈ fanoPlane n)
    (hrow : (localCross n).rowDirection? = some x) :
    (∃ phi : FanoRowSketch q,
      localCross n = Cross.rowSketch x.1 phi ∧
        hammingDistance phi
            (fanoRoundedConditionalOverlapSketch
              (fun m T ↦ localCross m T) x) ≤
          336 * Probability.avg (fun m : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross m T) g)) ∨
      ∃ (v : NonzeroVector q) (sigma : F2)
        (phi : FanoRowSketch q) (psi : (Fin 3 → F2) → Sign),
        localCross n =
            Cross.mixedCross x.1 v.1 x.2 v.2 sigma phi psi ∧
          rowBranchSelectedHalfDisagreement v sigma phi
              (fanoRoundedConditionalOverlapSketch
                (fun m T ↦ localCross m T) x) ≤
            336 * Probability.avg (fun m : NonzeroVector 3 ↦
              hammingDistance (fun T ↦ localCross m T) g) := by
  have hprofileBound :=
    fanoConditionalOverlapProfile_decodingError_le_336_mul_commonAmbient
      localCross g n x hxn
  rcases row_or_mixed_constructor_and_conditionalProfile_of_rowDirection_eq
      (localCross n) x hrow with hrowConstructor | hmixedConstructor
  · rcases hrowConstructor with ⟨phi, hconstructor, hprofile⟩
    left
    refine ⟨phi, hconstructor, ?_⟩
    apply le_trans
      (hammingDistance_roundSign_le_realL2DistanceSq_of_profile_eq_rowBranch
        phi _ _ hprofile)
    exact hprofileBound
  · rcases hmixedConstructor with
      ⟨v, sigma, phi, psi, hconstructor, hprofile⟩
    right
    refine ⟨v, sigma, phi, psi, hconstructor, ?_⟩
    apply le_trans (rowBranchSelectedHalfDisagreement_roundSign_le_realL2DistanceSq
      v sigma phi
      (fanoConditionalOverlapProfile
        (fun m T ↦ localCross m T) x
          (⟨n, hxn⟩ : FanoPlanesThroughPoint x))
      (fanoDecodedConditionalOverlapProfile
        (fun m T ↦ localCross m T) x) (by
        intro z hbranch
        unfold fanoConditionalOverlapProfile
        rw [hprofile z]
        simp [hbranch]))
    exact hprofileBound

end Cross

end
end Grassmann.BilinearForms
