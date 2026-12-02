import UniqueGames.ConstantRegime.MixedGrassmann.QuotientCollisionF2
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# All-affine F2 kernel counting for mixed Grassmann quotient collisions

This file proves the exact unconditioned linear-algebra count behind the quotient-collision
budget.  For a fixed nonzero displacement `d`, a uniformly random binary affine map
`F_2^m → F_2^r` kills `d` with probability exactly `2^{-r}`.  The final
remaining step is to pass from this all-affine statement to the subtype of surjective quotient
patches.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- A binary matrix as `r` rows, each a vector in `F_2^m`. -/
abbrev BinaryMatrixRows (m r : ℕ) :=
  Fin r → AffineLabelSpace 2 m

/-- Dot product of a binary row with a fixed displacement. -/
def binaryRowDotLinear {m : ℕ} (d : AffineLabelSpace 2 m) :
    AffineLabelSpace 2 m →ₗ[ZMod 2] ZMod 2 where
  toFun row := ∑ i : Fin m, row i * d i
  map_add' x y := by
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem binaryRowDotLinear_apply {m : ℕ} (d row : AffineLabelSpace 2 m) :
    binaryRowDotLinear d row = ∑ i : Fin m, row i * d i := rfl

theorem binaryRowDotLinear_ne_zero_of_ne_zero
    {m : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    binaryRowDotLinear d ≠ 0 := by
  classical
  rcases not_forall.mp (by
    intro hzero
    apply hd
    ext i
    exact hzero i) with ⟨i0, hi0⟩
  intro hdot
  have hval : binaryRowDotLinear d (Pi.single i0 ((d i0)⁻¹)) = 1 := by
    rw [binaryRowDotLinear_apply]
    rw [Finset.sum_eq_single i0]
    · simpa using inv_mul_cancel₀ hi0
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ i0))
  rw [hdot] at hval
  simp at hval

theorem binaryRowDotLinear_surjective_of_ne_zero
    {m : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Function.Surjective (binaryRowDotLinear d) :=
  (binaryRowDotLinear d).surjective (binaryRowDotLinear_ne_zero_of_ne_zero hd)

/--
Uniform kernel probability for a surjective finite linear map.

This is the finite first-isomorphism-theorem counting step: every fiber has size equal to the
kernel, so the zero fiber has density `1 / |W|`.
-/
theorem avg_linearMap_eq_zero_of_surjective
    {K V W : Type*}
    [Field K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) :
    Probability.avg (fun v : V => if f v = 0 then (1 : ℝ) else 0) =
      1 / (Fintype.card W : ℝ) := by
  classical
  have : Nonempty V := ⟨0⟩
  have : Nonempty W := ⟨0⟩
  have hfilter :
      ((Finset.univ : Finset V).filter (fun v : V => f v = 0)).card =
        Fintype.card (LinearMap.ker f) := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [LinearMap.mem_ker]
  have hquot :
      Nat.card (V ⧸ LinearMap.ker f) = Fintype.card W := by
    calc
      Nat.card (V ⧸ LinearMap.ker f)
          = Nat.card W := Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
      _ = Fintype.card W := Nat.card_eq_fintype_card (α := W)
  have hcard :
      Fintype.card V = Fintype.card (LinearMap.ker f) * Fintype.card W := by
    have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
    rw [Nat.card_eq_fintype_card (α := V),
      Nat.card_eq_fintype_card (α := LinearMap.ker f), hquot] at h
    exact h
  have hW_ne : (Fintype.card W : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card W ≠ 0)
  have hker_ne : (Fintype.card (LinearMap.ker f) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (LinearMap.ker f) ≠ 0)
  have : Nonempty {v : V // f v = 0} := ⟨⟨0, by simp⟩⟩
  have hfiber_ne : (Fintype.card {v : V // f v = 0} : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card {v : V // f v = 0} ≠ 0)
  rw [Probability.avg_dite_indicator, hfilter]
  rw [hcard]
  norm_num [Nat.cast_mul]
  field_simp [hW_ne, hker_ne, hfiber_ne]

/-- Row-wise evaluation of a binary matrix on a fixed displacement. -/
def binaryMatrixLinearEval {m r : ℕ} (d : AffineLabelSpace 2 m) :
    BinaryMatrixRows m r →ₗ[ZMod 2] SmallLabelSpace 2 r where
  toFun rows := fun j => binaryRowDotLinear d (rows j)
  map_add' rows₁ rows₂ := by
    ext j
    exact map_add (binaryRowDotLinear d) (rows₁ j) (rows₂ j)
  map_smul' c rows := by
    ext j
    exact map_smul (binaryRowDotLinear d) c (rows j)

@[simp]
theorem binaryMatrixLinearEval_apply
    {m r : ℕ} (d : AffineLabelSpace 2 m) (rows : BinaryMatrixRows m r) (j : Fin r) :
    binaryMatrixLinearEval d rows j = binaryRowDotLinear d (rows j) := rfl

theorem binaryMatrixLinearEval_surjective_of_ne_zero
    {m r : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Function.Surjective (binaryMatrixLinearEval (r := r) d) := by
  classical
  have hrow := binaryRowDotLinear_surjective_of_ne_zero hd
  intro y
  choose row hrow_spec using fun j : Fin r => hrow (y j)
  refine ⟨row, ?_⟩
  ext j
  exact hrow_spec j

theorem binaryMatrixLinearEval_zero_avg_eq_inv_card
    {m r : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Probability.avg (fun rows : BinaryMatrixRows m r =>
        if binaryMatrixLinearEval (r := r) d rows = 0 then (1 : ℝ) else 0) =
      1 / (Fintype.card (SmallLabelSpace 2 r) : ℝ) :=
  by
    -- The generic count needs the additive monoids bundled with these groups.
    let hRowsAddCommMonoid : AddCommMonoid (BinaryMatrixRows m r) :=
      (inferInstance : AddCommGroup (BinaryMatrixRows m r)).toAddCommMonoid
    let hRowsModule : Module (ZMod 2) (BinaryMatrixRows m r) := by
      exact Pi.Function.module (Fin r) (ZMod 2) (AffineLabelSpace 2 m)
    let hOutputAddCommMonoid : AddCommMonoid (SmallLabelSpace 2 r) :=
      (inferInstance : AddCommGroup (SmallLabelSpace 2 r)).toAddCommMonoid
    let hOutputModule : Module (ZMod 2) (SmallLabelSpace 2 r) := by
      exact Pi.Function.module (Fin r) (ZMod 2) (ZMod 2)
    exact avg_linearMap_eq_zero_of_surjective
      (K := ZMod 2) (V := BinaryMatrixRows m r) (W := SmallLabelSpace 2 r)
      (binaryMatrixLinearEval (r := r) d)
      (binaryMatrixLinearEval_surjective_of_ne_zero hd)

theorem binaryMatrixLinearEval_zero_avg_eq_inv_pow
    {m r : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Probability.avg (fun rows : BinaryMatrixRows m r =>
        if binaryMatrixLinearEval (r := r) d rows = 0 then (1 : ℝ) else 0) =
      1 / (2 : ℝ) ^ r := by
  rw [binaryMatrixLinearEval_zero_avg_eq_inv_card hd]
  simp

/-- Averaging over an unused nonempty product coordinate does not change the average. -/
theorem mixedGrassmann_avg_prod_ignore_right
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → ℝ) :
    Probability.avg (fun p : α × β => f p.1) = Probability.avg f := by
  by_cases hα : Nonempty α
  · let := hα
    have hα0 : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
    have hβ0 : (Fintype.card β : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
    unfold Probability.avg
    rw [Fintype.sum_prod_type]
    simp [Fintype.card_prod, Finset.sum_const, nsmul_eq_mul]
    have hsum :
        (∑ x : α, (Fintype.card β : ℝ) * f x) =
          (Fintype.card β : ℝ) * ∑ x : α, f x := by
      exact (Finset.mul_sum (s := (Finset.univ : Finset α))
        (f := fun x => f x) (a := (Fintype.card β : ℝ))).symm
    rw [hsum]
    field_simp [hα0, hβ0]
  · have : IsEmpty α := not_nonempty_iff.mp hα
    simp [Probability.avg]

theorem affineMapData_linearEval_zero_avg_eq_binaryMatrix_avg
    {m r : ℕ} (d : AffineLabelSpace 2 m) :
    Probability.avg (fun A : AffineMapData 2 m r =>
        if A.linearEval d = 0 then (1 : ℝ) else 0) =
      Probability.avg (fun rows : BinaryMatrixRows m r =>
        if binaryMatrixLinearEval d rows = 0 then (1 : ℝ) else 0) := by
  classical
  let e := AffineMapData.equivProd 2 m r
  have hequiv :
      Probability.avg (fun A : AffineMapData 2 m r =>
          if A.linearEval d = 0 then (1 : ℝ) else 0) =
        Probability.avg (fun p : BinaryMatrixRows m r × SmallLabelSpace 2 r =>
          if binaryMatrixLinearEval d p.1 = 0 then (1 : ℝ) else 0) := by
    refine avg_equiv e
      (fun A : AffineMapData 2 m r =>
        if A.linearEval d = 0 then (1 : ℝ) else 0)
      (fun p : BinaryMatrixRows m r × SmallLabelSpace 2 r =>
        if binaryMatrixLinearEval d p.1 = 0 then (1 : ℝ) else 0)
      ?_
    intro A
    rfl
  rw [hequiv]
  exact mixedGrassmann_avg_prod_ignore_right
    (fun rows : BinaryMatrixRows m r =>
      if binaryMatrixLinearEval d rows = 0 then (1 : ℝ) else 0)

/--
Exact all-affine F2 kernel collision probability.

This is the unconditioned version of the remaining quotient-patch kernel-counting theorem:
without imposing surjectivity on the affine map, a fixed nonzero displacement is killed with
probability exactly `2^{-r}`.
-/
theorem affineMapData_linearEval_zero_avg_eq_inv_pow
    {m r : ℕ} {d : AffineLabelSpace 2 m} (hd : d ≠ 0) :
    Probability.avg (fun A : AffineMapData 2 m r =>
        if A.linearEval d = 0 then (1 : ℝ) else 0) =
      1 / (2 : ℝ) ^ r := by
  rw [affineMapData_linearEval_zero_avg_eq_binaryMatrix_avg]
  exact binaryMatrixLinearEval_zero_avg_eq_inv_pow hd

end

end UniqueGames.ConstantRegime
