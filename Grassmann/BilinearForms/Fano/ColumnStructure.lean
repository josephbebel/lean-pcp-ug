import Grassmann.BilinearForms.Fano.ConditionalRounding
import Grassmann.BilinearForms.Stage24.HalfVariance

/-!
# Conditional profiles of column sketches and mixed crosses

Fix a nonzero row direction `u` and condition a matrix `T` on its row readout `uᵀ T = z`. For a
nonzero column direction `v`, the column readout `T v` is then uniform on the affine half
`u ⬝ c = v ⬝ z` (`conditionalRowAverage_comp_columnReadout_eq_dotFiberAverage`). Consequently
the conditional profile `z ↦ E[F(T v) | uᵀ T = z]` of a column sketch is an affine Walsh function
`a + β χ_v(z)` in its column direction, and the same holds for a mixed cross conditioned along a
row direction other than its own. The file also computes the conditional residuals of column
sketches and mixed crosses, and shows that affine Walsh profiles in distinct nonzero directions are
far apart in `L²`, so that a close pair must share its direction
(`affineWalsh_direction_eq_of_gap`). These facts give the non-row case of the Fano-plane gluing
argument. -/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- On the kernel of a row readout, the column readout lands in the perpendicular
dot-product kernel. -/
def rowKernelColumnReadoutLinear {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) :
    LinearMap.ker (rowReadoutLinear (q := q) u) →ₗ[F2]
      LinearMap.ker (dotFunctional u) where
  toFun T := ⟨columnReadout T.1 v, by
    change dotProduct u (columnReadout T.1 v) = 0
    rw [← dotProduct_rowReadout_eq_dotProduct_columnReadout]
    change dotProduct v (rowReadoutLinear u T.1) = 0
    rw [T.2]
    simp [dotProduct]⟩
  map_add' T S := by
    apply Subtype.ext
    ext i
    simp [columnReadout_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    apply Subtype.ext
    ext i
    simp [columnReadout_apply, Finset.mul_sum, mul_assoc]

/-- Every perpendicular column displacement is realized while the row readout
stays fixed. -/
theorem rowKernelColumnReadoutLinear_surjective {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) :
    Function.Surjective (rowKernelColumnReadoutLinear u.1 v.1) := by
  intro c
  let pair : CompatibleRowColumn u.1 v.1 :=
    ⟨(0, c.1), by
      change dotFunctional v.1 0 + dotFunctional u.1 c.1 = 0
      rw [c.2]
      simp⟩
  obtain ⟨T, hT⟩ := rowColumnReadoutLinear_surjective u v pair
  have hpair : (rowReadout u.1 T, columnReadout T v.1) = (0, c.1) := by
    exact congrArg Subtype.val hT
  refine ⟨⟨T, ?_⟩, ?_⟩
  · change rowReadout u.1 T = 0
    exact congrArg Prod.fst hpair
  · apply Subtype.ext
    exact congrArg Prod.snd hpair

/-- Translation by one point of a row-readout fiber identifies that affine
fiber with the kernel of the row readout. -/
def rowReadoutFiberEquivKernel {p q : ℕ} (u : Fin p → F2)
    (z : Fin q → F2) (T₀ : MatrixSpace p q) (hT₀ : rowReadout u T₀ = z) :
    {T : MatrixSpace p q // rowReadout u T = z} ≃
      LinearMap.ker (rowReadoutLinear (q := q) u) where
  toFun T := ⟨T.1 + T₀, by
    change rowReadoutLinear u (T.1 + T₀) = 0
    rw [map_add, rowReadoutLinear_apply, rowReadoutLinear_apply, T.2, hT₀]
    ext j
    exact f2_add_self (z j)⟩
  invFun S := ⟨S.1 + T₀, by
    change rowReadoutLinear u (S.1 + T₀) = z
    rw [map_add, S.2, rowReadoutLinear_apply, hT₀, zero_add]⟩
  left_inv T := by
    apply Subtype.ext
    ext i j
    change (T.1 i j + T₀ i j) + T₀ i j = T.1 i j
    rw [add_assoc, f2_add_self, add_zero]
  right_inv S := by
    apply Subtype.ext
    ext i j
    change (S.1 i j + T₀ i j) + T₀ i j = S.1 i j
    rw [add_assoc, f2_add_self, add_zero]

/-- Exact conditional pushforward law for a column readout: after fixing
`uᵀ T = z`, the vector `T v` is uniform on the affine half-fiber
`⟨u, c⟩ = ⟨v, z⟩`. -/
theorem conditionalRowAverage_comp_columnReadout_eq_dotFiberAverage {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q)
    (F : (Fin p → F2) → ℝ) (z : Fin q → F2) :
    conditionalRowAverage u.1 (fun T ↦ F (columnReadout T v.1)) z =
      dotFiberAverage u.1 F (dotProduct v.1 z) := by
  let T₀ : MatrixSpace p q :=
    Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
  have hT₀ : rowReadout u.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
  let e := rowReadoutFiberEquivKernel u.1 z T₀ hT₀
  let L := rowKernelColumnReadoutLinear u.1 v.1
  let G : LinearMap.ker (dotFunctional u.1) → ℝ :=
    fun c ↦ F (columnReadout T₀ v.1 + c.1)
  have hcolumn (S : LinearMap.ker (rowReadoutLinear u.1)) :
      F (columnReadout (S.1 + T₀) v.1) = G (L S) := by
    congr 1
    ext i
    simp [L, rowKernelColumnReadoutLinear, columnReadout_apply,
      add_mul, Finset.sum_add_distrib, add_comm]
  have htranslate (T : {T : MatrixSpace p q // rowReadout u.1 T = z}) :
      F (columnReadout T.1 v.1) =
        F (columnReadout ((e T).1 + T₀) v.1) := by
    congr 2
    ext i j
    dsimp [e, rowReadoutFiberEquivKernel]
    change T.1 i j = (T.1 i j + T₀ i j) + T₀ i j
    rw [add_assoc, f2_add_self, add_zero]
  have hbit : dotProduct u.1 (columnReadout T₀ v.1) = dotProduct v.1 z := by
    rw [← dotProduct_rowReadout_eq_dotProduct_columnReadout, hT₀]
  unfold conditionalRowAverage
  calc
    Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} ↦
        F (columnReadout T.1 v.1)) =
        Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} ↦
          F (columnReadout ((e T).1 + T₀) v.1)) := by
      exact congrArg Probability.avg (funext htranslate)
    _ =
        Probability.avg (fun S : LinearMap.ker (rowReadoutLinear u.1) ↦
          F (columnReadout (S.1 + T₀) v.1)) := by
      exact Probability.avg_equiv e
        (fun S : LinearMap.ker (rowReadoutLinear u.1) ↦
          F (columnReadout (S.1 + T₀) v.1))
    _ = Probability.avg (fun S : LinearMap.ker (rowReadoutLinear u.1) ↦ G (L S)) := by
      exact congrArg Probability.avg (funext hcolumn)
    _ = Probability.avg G := by
      exact Grassmann.avg_comp_surjective_linearMap L
        (rowKernelColumnReadoutLinear_surjective u v) G
    _ = halfAverageApproximation u.1 F (columnReadout T₀ v.1) := by
      exact subgroupAverage_dotKernel_eq_halfAverageApproximation u.1 F
        (columnReadout T₀ v.1)
    _ = dotFiberAverage u.1 F (dotProduct v.1 z) := by
      unfold halfAverageApproximation
      rw [hbit]

/-- A nonzero column readout of a uniform matrix is uniformly distributed. -/
theorem avg_comp_nonzeroColumnReadout {p q : ℕ} (v : NonzeroVector q)
    (F : (Fin p → F2) → ℝ) :
    Probability.avg (fun T : MatrixSpace p q ↦ F (columnReadout T v.1)) = Probability.avg F := by
  calc
    Probability.avg (fun T : MatrixSpace p q ↦ F (columnReadout T v.1)) =
        Probability.avg (fun S : MatrixSpace q p ↦ F (rowReadout v.1 S)) := by
      rw [← avg_comp_matrixTranspose
        (f := fun T : MatrixSpace p q ↦ F (columnReadout T v.1))]
      simp
    _ = Probability.avg F := avg_comp_nonzeroRowReadout v F

/-- The conditional residual of a column sketch is exactly the variance left
after averaging its defining function on the two halves perpendicular to `u`. -/
theorem avg_sq_columnSketch_sub_conditional_eq_halfVariance {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (F : (Fin p → F2) → ℝ) :
    Probability.avg (fun T : MatrixSpace p q ↦
        (F (columnReadout T v.1) -
          conditionalRowAverage u.1 (fun S ↦ F (columnReadout S v.1))
            (rowReadout u.1 T)) ^ 2) =
      Probability.avg (fun c : Fin p → F2 ↦
        (F c - halfAverageApproximation u.1 F c) ^ 2) := by
  let H : (Fin p → F2) → ℝ := fun c ↦
    (F c - halfAverageApproximation u.1 F c) ^ 2
  have hpoint (T : MatrixSpace p q) :
      (F (columnReadout T v.1) -
          conditionalRowAverage u.1 (fun S ↦ F (columnReadout S v.1))
            (rowReadout u.1 T)) ^ 2 = H (columnReadout T v.1) := by
    rw [conditionalRowAverage_comp_columnReadout_eq_dotFiberAverage]
    rw [dotProduct_rowReadout_eq_dotProduct_columnReadout]
    rfl
  calc
    Probability.avg (fun T : MatrixSpace p q ↦
        (F (columnReadout T v.1) -
          conditionalRowAverage u.1 (fun S ↦ F (columnReadout S v.1))
            (rowReadout u.1 T)) ^ 2) =
        Probability.avg (fun T : MatrixSpace p q ↦ H (columnReadout T v.1)) := by
      exact congrArg Probability.avg (funext hpoint)
    _ = Probability.avg H := avg_comp_nonzeroColumnReadout v H
    _ = Probability.avg (fun c : Fin p → F2 ↦
        (F c - halfAverageApproximation u.1 F c) ^ 2) := rfl

/-- The conditional profile of a column sketch is an affine Walsh function in
its column direction.  The two coefficients are the averages of the sketch on
the two affine halves perpendicular to the conditioned row direction. -/
theorem exists_affine_walsh_conditionalRowAverage_columnSketch {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (F : (Fin p → F2) → ℝ) :
    ∃ a beta : ℝ, ∀ z : Fin q → F2,
      conditionalRowAverage u.1 (fun T ↦ F (columnReadout T v.1)) z =
        a + beta * f2Sign (dotProduct v.1 z) := by
  let a₀ := dotFiberAverage u.1 F 0
  let a₁ := dotFiberAverage u.1 F 1
  refine ⟨(a₀ + a₁) / 2, (a₀ - a₁) / 2, ?_⟩
  intro z
  rw [conditionalRowAverage_comp_columnReadout_eq_dotFiberAverage]
  rcases f2_eq_zero_or_one (dotProduct v.1 z) with hzero | hone
  · simp [hzero, a₀]
    ring
  · simp [hone, a₁]
    ring

/-- The conditional profile along `u` of a mixed cross with row direction `u`, column direction `v`
and bit `σ`: at `z` with `v ⬝ z = σ` it is the row function `phi z`; otherwise it is the average of
the column function over the column fibre `u ⬝ c = v ⬝ z`. -/
theorem conditionalRowAverage_mixedCross {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin p → F2) → Sign)
    (z : Fin q → F2) :
    conditionalRowAverage u.1
        (fun T ↦ ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ)) z =
      if dotProduct v.1 z = sigma then (phi z : ℝ)
      else dotFiberAverage u.1 (fun c ↦ (psi c : ℝ)) (dotProduct v.1 z) := by
  let T₀ : MatrixSpace p q :=
    Classical.choose (rowReadoutLinear_surjective (q := q) u.2 z)
  have hT₀ : rowReadout u.1 T₀ = z :=
    Classical.choose_spec (rowReadoutLinear_surjective (q := q) u.2 z)
  let fiberPoint : {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨T₀, hT₀⟩
  let : Nonempty {T : MatrixSpace p q // rowReadout u.1 T = z} := ⟨fiberPoint⟩
  by_cases hbranch : dotProduct v.1 z = sigma
  · rw [ite_eq_left hbranch]
    unfold conditionalRowAverage
    calc
      Probability.avg (fun T : {T : MatrixSpace p q // rowReadout u.1 T = z} ↦
          ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T.1 : Sign) : ℝ)) =
          Probability.avg (fun _T : {T : MatrixSpace p q // rowReadout u.1 T = z} ↦
            (phi z : ℝ)) := by
        apply congrArg Probability.avg
        funext T
        rw [Cross.mixedCross_apply_of_branch_eq]
        · rw [T.2]
        · rw [T.2]
          exact hbranch
      _ = (phi z : ℝ) := Probability.avg_const _
  · rw [ite_eq_right hbranch]
    rw [show conditionalRowAverage u.1
        (fun T ↦ ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ)) z =
      conditionalRowAverage u.1 (fun T ↦ (psi (columnReadout T v.1) : ℝ)) z by
        unfold conditionalRowAverage
        apply congrArg Probability.avg
        funext T
        apply congrArg (fun s : Sign ↦ (s : ℝ))
        apply Cross.mixedCross_apply_of_branch_ne
        intro h
        apply hbranch
        rw [← T.2]
        exact h]
    exact conditionalRowAverage_comp_columnReadout_eq_dotFiberAverage u v
      (fun c ↦ (psi c : ℝ)) z

/-- The row-conditional residual of a mixed cross with row data `(u, σ)` vanishes on the half
`u ⬝ c = σ` where the row function is used. On the other half it is the half-variance residual of
the column function `psi`. -/
theorem avg_sq_mixedCross_sub_conditional_eq_unselectedHalfVariance {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin p → F2) → Sign) :
    let G : MatrixSpace p q → ℝ := fun T ↦
      ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ)
    Probability.avg (fun T : MatrixSpace p q ↦
        (G T - conditionalRowAverage u.1 G (rowReadout u.1 T)) ^ 2) =
      Probability.avg (fun c : Fin p → F2 ↦
        if dotProduct u.1 c = sigma then 0
        else ((psi c : ℝ) - halfAverageApproximation u.1
          (fun x ↦ (psi x : ℝ)) c) ^ 2) := by
  dsimp only
  let P : (Fin p → F2) → ℝ := fun c ↦
    if dotProduct u.1 c = sigma then 0
    else ((psi c : ℝ) - halfAverageApproximation u.1
      (fun x ↦ (psi x : ℝ)) c) ^ 2
  have hpoint (T : MatrixSpace p q) :
      (((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ) -
        conditionalRowAverage u.1
          (fun S ↦
            ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi S : Sign) : ℝ))
          (rowReadout u.1 T)) ^ 2 = P (columnReadout T v.1) := by
    rw [conditionalRowAverage_mixedCross]
    have hcompat := dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
    by_cases hbranch : dotProduct v.1 (rowReadout u.1 T) = sigma
    · rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
      rw [ite_eq_left hbranch]
      have hcolumn : dotProduct u.1 (columnReadout T v.1) = sigma := by
        rw [← hcompat]
        exact hbranch
      simp [P, hcolumn]
    · rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
      rw [ite_eq_right hbranch]
      have hcolumn : dotProduct u.1 (columnReadout T v.1) ≠ sigma := by
        rw [← hcompat]
        exact hbranch
      simp only [P, hcolumn, ite_false, halfAverageApproximation]
      rw [← hcompat]
  calc
    Probability.avg (fun T : MatrixSpace p q ↦
        (((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ) -
          conditionalRowAverage u.1
            (fun S ↦
              ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi S : Sign) : ℝ))
            (rowReadout u.1 T)) ^ 2) =
        Probability.avg (fun T : MatrixSpace p q ↦ P (columnReadout T v.1)) := by
      exact congrArg Probability.avg (funext hpoint)
    _ = Probability.avg P := avg_comp_nonzeroColumnReadout v P
    _ = Probability.avg (fun c : Fin p → F2 ↦
        if dotProduct u.1 c = sigma then 0
        else ((psi c : ℝ) - halfAverageApproximation u.1
          (fun x ↦ (psi x : ℝ)) c) ^ 2) := rfl

/-- Over the reals, a mixed cross is exactly the sum of a row-supported
part and a column-supported part.  Compatibility makes their supports
complementary, so exactly one summand is nonzero at every matrix. -/
theorem mixedCross_coe_eq_rowPart_add_columnPart {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin p → F2) → Sign)
    (T : MatrixSpace p q) :
    ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ) =
      (if dotProduct v.1 (rowReadout u.1 T) = sigma
        then (phi (rowReadout u.1 T) : ℝ) else 0) +
      (if dotProduct u.1 (columnReadout T v.1) = sigma
        then 0 else (psi (columnReadout T v.1) : ℝ)) := by
  have hcompat := dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 v.1 T
  by_cases hbranch : dotProduct v.1 (rowReadout u.1 T) = sigma
  · have hcolumn : dotProduct u.1 (columnReadout T v.1) = sigma := by
      rw [← hcompat]
      exact hbranch
    rw [Cross.mixedCross_apply_of_branch_eq _ _ _ _ _ _ _ _ hbranch]
    simp [hbranch, hcolumn]
  · have hcolumn : dotProduct u.1 (columnReadout T v.1) ≠ sigma := by
      rw [← hcompat]
      exact hbranch
    rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ hbranch]
    simp [hbranch, hcolumn]

/-- If a mixed cross with row direction `u` is conditioned along a row direction `x ≠ u`, its
conditional profile is an affine Walsh function `a + β χ_v(z)` in the cross's column direction
`v`. -/
theorem exists_affine_walsh_conditionalRowAverage_mixedCross_of_ne {p q : ℕ}
    (x u : NonzeroVector p) (v : NonzeroVector q) (hxu : x.1 ≠ u.1)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin p → F2) → Sign) :
    ∃ a beta : ℝ, ∀ z : Fin q → F2,
      conditionalRowAverage x.1
          (fun T ↦
            ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ)) z =
        a + beta * f2Sign (dotProduct v.1 z) := by
  let A : (Fin q → F2) → ℝ := fun y ↦
    if dotProduct v.1 y = sigma then (phi y : ℝ) else 0
  let B : (Fin p → F2) → ℝ := fun c ↦
    if dotProduct u.1 c = sigma then 0 else (psi c : ℝ)
  let a₀ := dotFiberAverage x.1 B 0
  let a₁ := dotFiberAverage x.1 B 1
  refine ⟨Probability.avg A + (a₀ + a₁) / 2, (a₀ - a₁) / 2, ?_⟩
  intro z
  have hdecomp :
      conditionalRowAverage x.1
          (fun T ↦
            ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ)) z =
        conditionalRowAverage x.1 (fun T ↦
          A (rowReadout u.1 T) + B (columnReadout T v.1)) z := by
    unfold conditionalRowAverage
    apply congrArg Probability.avg
    funext T
    exact mixedCross_coe_eq_rowPart_add_columnPart u v sigma phi psi T.1
  rw [hdecomp]
  have hsplit :
      conditionalRowAverage x.1 (fun T ↦
          A (rowReadout u.1 T) + B (columnReadout T v.1)) z =
        Probability.avg A + dotFiberAverage x.1 B (dotProduct v.1 z) := by
    calc
      conditionalRowAverage x.1 (fun T ↦
          A (rowReadout u.1 T) + B (columnReadout T v.1)) z =
          conditionalRowAverage x.1 (fun T ↦ A (rowReadout u.1 T)) z +
            conditionalRowAverage x.1 (fun T ↦ B (columnReadout T v.1)) z := by
        unfold conditionalRowAverage
        rw [Probability.avg_add]
      _ = Probability.avg A + dotFiberAverage x.1 B (dotProduct v.1 z) := by
        rw [conditionalRowAverage_comp_rowReadout_eq_avg_of_ne x u hxu A z]
        rw [conditionalRowAverage_comp_columnReadout_eq_dotFiberAverage x v B z]
  rw [hsplit]
  rcases f2_eq_zero_or_one (dotProduct v.1 z) with hzero | hone
  · simp [hzero, a₀]
    ring
  · simp [hone, a₁]
    ring

/-- Every row-conditional profile of a mixed cross satisfies the structural
dichotomy: the conditioning direction is the cross's row direction, or the
profile is affine Walsh in the cross's column direction. -/
theorem eq_rowDirection_or_exists_affine_walsh_conditional_mixedCross {p q : ℕ}
    (x u : NonzeroVector p) (v : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin p → F2) → Sign) :
    x = u ∨
      ∃ a beta : ℝ, ∀ z : Fin q → F2,
        conditionalRowAverage x.1
            (fun T ↦
              ((Cross.mixedCross u.1 v.1 u.2 v.2 sigma phi psi T : Sign) : ℝ)) z =
          a + beta * f2Sign (dotProduct v.1 z) := by
  by_cases hxu : x.1 = u.1
  · left
    exact Subtype.ext hxu
  · right
    exact exists_affine_walsh_conditionalRowAverage_mixedCross_of_ne
      x u v hxu sigma phi psi

/-- An affine Walsh profile `a + β χ_v` with `β ≠ 0` determines its nonzero direction `v`: if it
equals `c + δ χ_w` for a nonzero `w`, then `v = w`. -/
theorem affineWalsh_direction_unique {q : ℕ} (v w : NonzeroVector q)
    (a beta c delta : ℝ) (hbeta : beta ≠ 0)
    (hprofile : ∀ z : Fin q → F2,
      a + beta * f2Sign (dotProduct v.1 z) =
        c + delta * f2Sign (dotProduct w.1 z)) :
    v = w := by
  have havgV : Probability.avg (fun z : Fin q → F2 ↦
      a + beta * f2Sign (dotProduct v.1 z)) = a := by
    rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
    rw [avg_f2Sign_dotProduct_eq_zero v.1 v.2]
    ring
  have havgW : Probability.avg (fun z : Fin q → F2 ↦
      c + delta * f2Sign (dotProduct w.1 z)) = c := by
    rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
    rw [avg_f2Sign_dotProduct_eq_zero w.1 w.2]
    ring
  have hac : a = c := by
    rw [← havgV, ← havgW]
    exact congrArg Probability.avg (funext hprofile)
  have hbetaDelta : beta = delta := by
    have hzero := hprofile (0 : Fin q → F2)
    simp [dotProduct] at hzero
    linarith
  apply Subtype.ext
  funext i
  let z : Fin q → F2 := Pi.single i 1
  have hmul :
      beta * f2Sign (dotProduct v.1 z) =
        beta * f2Sign (dotProduct w.1 z) := by
    have hz := hprofile z
    rw [hac, ← hbetaDelta] at hz
    linarith
  have hsign : f2Sign (dotProduct v.1 z) = f2Sign (dotProduct w.1 z) := by
    exact mul_left_cancel₀ hbeta hmul
  have hdot : dotProduct v.1 z = dotProduct w.1 z := by
    rcases f2_eq_zero_or_one (dotProduct v.1 z) with hvzero | hvone
    · rcases f2_eq_zero_or_one (dotProduct w.1 z) with hwzero | hwone
      · exact hvzero.trans hwzero.symm
      · rw [hvzero, hwone] at hsign
        norm_num at hsign
    · rcases f2_eq_zero_or_one (dotProduct w.1 z) with hwzero | hwone
      · rw [hvone, hwzero] at hsign
        norm_num at hsign
      · exact hvone.trans hwone.symm
  simpa [z, dotProduct, Pi.single_apply] using hdot

/-- Walsh characters in distinct binary directions are orthogonal under the
uniform measure. -/
theorem avg_mul_f2Sign_dotProduct_eq_zero_of_ne {q : ℕ}
    (v w : Fin q → F2) (hvw : v ≠ w) :
    Probability.avg (fun z : Fin q → F2 ↦
      f2Sign (dotProduct v z) * f2Sign (dotProduct w z)) = 0 := by
  have hsum : v + w ≠ 0 := by
    intro hzero
    apply hvw
    funext i
    have hi := congrFun hzero i
    change v i + w i = 0 at hi
    exact (f2_add_eq_zero_iff_eq _ _).mp hi
  have hchars : (fun z : Fin q → F2 ↦
      f2Sign (dotProduct v z) * f2Sign (dotProduct w z)) =
      fun z ↦ f2Sign (dotProduct (v + w) z) := by
    funext z
    rw [← f2Sign_add]
    congr 1
    rw [dotProduct_comm (v + w) z, dotProduct_add,
      dotProduct_comm z v, dotProduct_comm z w]
  rw [hchars]
  exact avg_f2Sign_dotProduct_eq_zero (v + w) hsum

/-- Exact squared distance between affine Walsh profiles in distinct
nonzero directions.  The constant and both Walsh coefficients contribute
orthogonally. -/
theorem realL2DistanceSq_affineWalsh_of_ne {q : ℕ}
    (v w : NonzeroVector q) (hvw : v ≠ w) (a beta c delta : ℝ) :
    realL2DistanceSq
        (fun z : Fin q → F2 ↦ a + beta * f2Sign (dotProduct v.1 z))
        (fun z : Fin q → F2 ↦ c + delta * f2Sign (dotProduct w.1 z)) =
      (a - c) ^ 2 + beta ^ 2 + delta ^ 2 := by
  have hvwVal : v.1 ≠ w.1 := by
    intro h
    apply hvw
    exact Subtype.ext h
  unfold realL2DistanceSq
  calc
    Probability.avg (fun z : Fin q → F2 ↦
        ((a + beta * f2Sign (dotProduct v.1 z)) -
          (c + delta * f2Sign (dotProduct w.1 z))) ^ 2) =
        Probability.avg (fun z : Fin q → F2 ↦
          ((a - c) ^ 2 + beta ^ 2 + delta ^ 2) +
            (2 * (a - c) * beta) * f2Sign (dotProduct v.1 z) -
            (2 * (a - c) * delta) * f2Sign (dotProduct w.1 z) -
            (2 * beta * delta) *
              (f2Sign (dotProduct v.1 z) * f2Sign (dotProduct w.1 z))) := by
      apply congrArg Probability.avg
      funext z
      nlinarith [f2Sign_sq (dotProduct v.1 z), f2Sign_sq (dotProduct w.1 z)]
    _ = (a - c) ^ 2 + beta ^ 2 + delta ^ 2 := by
      rw [Probability.avg_sub, Probability.avg_sub, Probability.avg_add, Probability.avg_const]
      rw [Probability.avg_mul_left, Probability.avg_mul_left, Probability.avg_mul_left]
      rw [avg_f2Sign_dotProduct_eq_zero v.1 v.2]
      rw [avg_f2Sign_dotProduct_eq_zero w.1 w.2]
      rw [avg_mul_f2Sign_dotProduct_eq_zero_of_ne v.1 w.1 hvwVal]
      ring

/-- Robust direction identification: two affine Walsh profiles closer than
the sum of their squared nonconstant coefficients must use the same
nonzero direction. -/
theorem affineWalsh_direction_eq_of_realL2DistanceSq_lt {q : ℕ}
    (v w : NonzeroVector q) (a beta c delta : ℝ)
    (hclose : realL2DistanceSq
        (fun z : Fin q → F2 ↦ a + beta * f2Sign (dotProduct v.1 z))
        (fun z : Fin q → F2 ↦ c + delta * f2Sign (dotProduct w.1 z)) <
      beta ^ 2 + delta ^ 2) :
    v = w := by
  by_contra hvw
  rw [realL2DistanceSq_affineWalsh_of_ne v w hvw] at hclose
  nlinarith [sq_nonneg (a - c)]

/-- Gap form of robust direction identification.  If both nonconstant
coefficients have magnitude at least `gamma`, squared profile distance
strictly below `2 * gamma²` forces the directions to coincide. -/
theorem affineWalsh_direction_eq_of_gap {q : ℕ}
    (v w : NonzeroVector q) (a beta c delta gamma : ℝ)
    (hgamma : 0 ≤ gamma) (hbeta : gamma ≤ |beta|)
    (hdelta : gamma ≤ |delta|)
    (hclose : realL2DistanceSq
        (fun z : Fin q → F2 ↦ a + beta * f2Sign (dotProduct v.1 z))
        (fun z : Fin q → F2 ↦ c + delta * f2Sign (dotProduct w.1 z)) <
      2 * gamma ^ 2) :
    v = w := by
  have hbetaSq : gamma ^ 2 ≤ beta ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbeta)
      (add_nonneg (abs_nonneg beta) hgamma), sq_abs beta]
  have hdeltaSq : gamma ^ 2 ≤ delta ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdelta)
      (add_nonneg (abs_nonneg delta) hgamma), sq_abs delta]
  apply affineWalsh_direction_eq_of_realL2DistanceSq_lt v w a beta c delta
  nlinarith

end
end Grassmann.BilinearForms
