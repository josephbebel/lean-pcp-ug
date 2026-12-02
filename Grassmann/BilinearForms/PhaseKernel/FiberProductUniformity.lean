import Grassmann.BilinearForms.JointRowReadout
import Probability.Average.Fubini

/-!
# Row-column fiber-product uniformity

This file studies the readout map `T ↦ (uᵀT, Tv)` used in the fiber-product rounding step
(Phase K in the outline of `Grassmann.BilinearForms.MainTheorem`). Its image is the space of
compatible pairs `(z, c)` with `⟨v, z⟩ = ⟨u, c⟩`. For nonzero `u` and `v` the map is onto this
space and pushes the uniform distribution on matrices to the uniform distribution on compatible
pairs (`avg_comp_rowColumnReadout`); conditioned on the shared bit `⟨v, z⟩ = b`, a uniform
compatible pair is a uniform element of the product of the two dot-product fibers
(`avg_compatibleRowColumnAtBit_eq_avg_avg`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



/-- The linear functional `(z, c) ↦ ⟨v, z⟩ + ⟨u, c⟩`; its kernel consists of the compatible
row-column pairs. -/
def rowColumnCompatibilityLinear {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) :
    ((Fin q → F2) × (Fin p → F2)) →ₗ[F2] F2 where
  toFun pair := dotProduct v pair.1 + dotProduct u pair.2
  map_add' x y := by
    change dotFunctional v (x.1 + y.1) + dotFunctional u (x.2 + y.2) =
      (dotFunctional v x.1 + dotFunctional u x.2) +
        (dotFunctional v y.1 + dotFunctional u y.2)
    rw [map_add, map_add]
    abel
  map_smul' c x := by
    change dotFunctional v (c • x.1) + dotFunctional u (c • x.2) =
      c • (dotFunctional v x.1 + dotFunctional u x.2)
    rw [map_smul, map_smul]
    simp only [smul_eq_mul]
    ring

/-- Compatible row-column pairs satisfying `⟨v,z⟩ = ⟨u,c⟩`. -/
abbrev CompatibleRowColumn {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) :=
  LinearMap.ker (rowColumnCompatibilityLinear u v)

/-- A level set of a binary dot-product functional. -/
abbrev DotFiber {n : ℕ} (v : Fin n → F2) (b : F2) :=
  {x : Fin n → F2 // dotProduct v x = b}

/-- Compatible row-column pairs whose common dot-product bit is fixed to `b`. -/
abbrev CompatibleRowColumnAtBit {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (b : F2) :=
  {pair : CompatibleRowColumn u v // dotProduct v pair.1.1 = b}

/-- Two vectors with the same dot-product bit form a compatible row-column pair. -/
def compatibleRowColumnOfDotFibers {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (b : F2)
    (pair : DotFiber v b × DotFiber u b) : CompatibleRowColumn u v :=
  ⟨(pair.1.1, pair.2.1), by
    change dotProduct v pair.1.1 + dotProduct u pair.2.1 = 0
    rw [pair.1.2, pair.2.2]
    exact f2_add_self b⟩

/-- Fixing the shared bit identifies the compatible row-column fiber with the product of the
corresponding row and column dot-product fibers. -/
def compatibleRowColumnAtBitEquiv {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) (b : F2) :
    CompatibleRowColumnAtBit u v b ≃ DotFiber v b × DotFiber u b where
  toFun pair :=
    (⟨pair.1.1.1, pair.2⟩, ⟨pair.1.1.2, by
      have hcompat := pair.1.2
      change dotProduct v pair.1.1.1 + dotProduct u pair.1.1.2 = 0 at hcompat
      have heq := (f2_add_eq_zero_iff_eq _ _).mp hcompat
      calc
        dotProduct u pair.1.1.2 = dotProduct v pair.1.1.1 := heq.symm
        _ = b := pair.2⟩)
  invFun pair := ⟨compatibleRowColumnOfDotFibers u v b pair, pair.1.2⟩
  left_inv pair := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv pair := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

/-- Every dot-product fiber of a nonzero binary vector is nonempty. -/
theorem nonempty_dotFiber {n : ℕ} (v : NonzeroVector n) (b : F2) :
    Nonempty (DotFiber v.1 b) := by
  obtain ⟨i, hi⟩ := exists_apply_eq_one_of_ne_zero v.2
  rcases f2_eq_zero_or_one b with rfl | rfl
  · exact ⟨⟨0, by simp [dotProduct]⟩⟩
  · exact ⟨⟨Pi.single i 1, by simp [dotProduct, Pi.single_apply, hi]⟩⟩

/-- Splitting compatible row-column pairs according to their shared bit is an equivalence. -/
def compatibleRowColumnBitSumEquiv {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) :
    CompatibleRowColumnAtBit u v 0 ⊕ CompatibleRowColumnAtBit u v 1 ≃
      CompatibleRowColumn u v where
  toFun pair := pair.elim Subtype.val Subtype.val
  invFun pair :=
    if hzero : dotProduct v pair.1.1 = 0 then Sum.inl ⟨pair, hzero⟩
    else Sum.inr ⟨pair, (f2_eq_zero_or_one _).resolve_left hzero⟩
  left_inv pair := by
    rcases pair with pair | pair
    · simp [pair.2]
    · have hne : dotProduct v pair.1.1.1 ≠ 0 := by
        rw [pair.2]
        norm_num
      simp [hne]
  right_inv pair := by
    by_cases hzero : dotProduct v pair.1.1 = 0
    · simp [hzero]
    · simp [hzero]

/-- Translation by a compatible pair with shared bit one exchanges the two shared-bit
fibers. -/
noncomputable def compatibleRowColumnAtBitFlipEquiv {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) :
    CompatibleRowColumnAtBit u.1 v.1 0 ≃ CompatibleRowColumnAtBit u.1 v.1 1 := by
  let z : DotFiber v.1 1 := Classical.choice (nonempty_dotFiber v 1)
  let c : DotFiber u.1 1 := Classical.choice (nonempty_dotFiber u 1)
  let shift := compatibleRowColumnOfDotFibers u.1 v.1 1 (z, c)
  refine
    { toFun := fun pair => ⟨pair.1 + shift, ?_⟩
      invFun := fun pair => ⟨pair.1 + shift, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change dotFunctional v.1 (pair.1.1.1 + z.1) = 1
    rw [map_add, dotFunctional_apply, dotFunctional_apply, pair.2, z.2, zero_add]
  · change dotFunctional v.1 (pair.1.1.1 + z.1) = 0
    rw [map_add, dotFunctional_apply, dotFunctional_apply, pair.2, z.2]
    exact f2_add_self 1
  · intro pair
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change (pair.1.1.1 i + z.1 i) + z.1 i = pair.1.1.1 i
      rw [add_assoc, f2_add_self, add_zero]
    · funext i
      change (pair.1.1.2 i + c.1 i) + c.1 i = pair.1.1.2 i
      rw [add_assoc, f2_add_self, add_zero]
  · intro pair
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change (pair.1.1.1 i + z.1 i) + z.1 i = pair.1.1.1 i
      rw [add_assoc, f2_add_self, add_zero]
    · funext i
      change (pair.1.1.2 i + c.1 i) + c.1 i = pair.1.1.2 i
      rw [add_assoc, f2_add_self, add_zero]

/-- A uniform compatible row-column average is the equally weighted average of its two
shared-bit conditional averages. -/
theorem avg_compatibleRowColumn_eq_half_add_half {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q)
    (F : CompatibleRowColumn u.1 v.1 → ℝ) :
    Probability.avg F =
      (Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 0 => F pair.1) +
        Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 1 => F pair.1)) / 2 := by
  let z0 : DotFiber v.1 0 := Classical.choice (nonempty_dotFiber v 0)
  let c0 : DotFiber u.1 0 := Classical.choice (nonempty_dotFiber u 0)
  let pair0 : CompatibleRowColumnAtBit u.1 v.1 0 :=
    ⟨compatibleRowColumnOfDotFibers u.1 v.1 0 (z0, c0), z0.2⟩
  let : Nonempty (CompatibleRowColumnAtBit u.1 v.1 0) := ⟨pair0⟩
  have hcard : Fintype.card (CompatibleRowColumnAtBit u.1 v.1 0) =
      Fintype.card (CompatibleRowColumnAtBit u.1 v.1 1) :=
    Fintype.card_congr (compatibleRowColumnAtBitFlipEquiv u v)
  have hcardZero : (Fintype.card (CompatibleRowColumnAtBit u.1 v.1 0) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (CompatibleRowColumnAtBit u.1 v.1 0) ≠ 0)
  have hleft : (fun pair : CompatibleRowColumnAtBit u.1 v.1 0 =>
      F (compatibleRowColumnBitSumEquiv u.1 v.1 (Sum.inl pair))) =
      fun pair => F pair.1 := by
    rfl
  have hright : (fun pair : CompatibleRowColumnAtBit u.1 v.1 1 =>
      F (compatibleRowColumnBitSumEquiv u.1 v.1 (Sum.inr pair))) =
      fun pair => F pair.1 := by
    rfl
  rw [← Probability.avg_equiv (compatibleRowColumnBitSumEquiv u.1 v.1) F]
  unfold Probability.avg
  rw [Fintype.sum_sum_type, Fintype.card_sum]
  rw [hleft, hright, Nat.cast_add]
  change
    ((∑ pair : CompatibleRowColumnAtBit u.1 v.1 0, F pair.1) +
        ∑ pair : CompatibleRowColumnAtBit u.1 v.1 1, F pair.1) /
      ((Fintype.card (CompatibleRowColumnAtBit u.1 v.1 0) : ℝ) +
        Fintype.card (CompatibleRowColumnAtBit u.1 v.1 1)) =
      (((∑ pair : CompatibleRowColumnAtBit u.1 v.1 0, F pair.1) /
          Fintype.card (CompatibleRowColumnAtBit u.1 v.1 0) +
        (∑ pair : CompatibleRowColumnAtBit u.1 v.1 1, F pair.1) /
          Fintype.card (CompatibleRowColumnAtBit u.1 v.1 1)) / 2)
  rw [← hcard]
  field_simp [hcardZero]
  ring

/-- Conditional fiber-product uniformity. Once the common compatibility bit is fixed, uniform
compatible row-column data is the product of the uniform row and column fiber measures. -/
theorem avg_compatibleRowColumnAtBit_eq_avg_avg {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (b : F2)
    (F : CompatibleRowColumn u.1 v.1 → ℝ) :
    Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b => F pair.1) =
      Probability.avg (fun z : DotFiber v.1 b => Probability.avg (fun c : DotFiber u.1 b =>
        F (compatibleRowColumnOfDotFibers u.1 v.1 b (z, c)))) := by
  let : Nonempty (DotFiber v.1 b) := nonempty_dotFiber v b
  let : Nonempty (DotFiber u.1 b) := nonempty_dotFiber u b
  calc
    Probability.avg (fun pair : CompatibleRowColumnAtBit u.1 v.1 b => F pair.1) =
        Probability.avg (fun pair : DotFiber v.1 b × DotFiber u.1 b =>
          F (compatibleRowColumnOfDotFibers u.1 v.1 b pair)) := by
      exact Probability.avg_equiv (compatibleRowColumnAtBitEquiv u.1 v.1 b)
        (fun pair => F (compatibleRowColumnOfDotFibers u.1 v.1 b pair))
    _ = Probability.avg (fun z : DotFiber v.1 b => Probability.avg (fun c : DotFiber u.1 b =>
        F (compatibleRowColumnOfDotFibers u.1 v.1 b (z, c)))) := by
      let H : DotFiber v.1 b → DotFiber u.1 b → ℝ := fun z c =>
        F (compatibleRowColumnOfDotFibers u.1 v.1 b (z, c))
      change Probability.avg (fun pair : DotFiber v.1 b × DotFiber u.1 b => H pair.1 pair.2) =
        Probability.avg (fun z : DotFiber v.1 b => Probability.avg (fun c : DotFiber u.1 b => H z c))
      exact Probability.avg_prod_eq_avg_avg H

/-- The common compatibility bit `⟨v,uᵀT⟩` as a linear functional on matrix space. -/
def sharedCompatibilityBitLinear {p q : ℕ}
    (u : Fin p → F2) (v : Fin q → F2) : MatrixSpace p q →ₗ[F2] F2 :=
  (dotFunctional v).comp (rowReadoutLinear u)

/-- For nonzero row and column directions, the common compatibility bit is surjective. -/
theorem sharedCompatibilityBitLinear_surjective {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) :
    Function.Surjective (sharedCompatibilityBitLinear u.1 v.1) := by
  intro b
  obtain ⟨z⟩ := nonempty_dotFiber v b
  obtain ⟨T, hT⟩ := rowReadoutLinear_surjective (q := q) u.2 z.1
  refine ⟨T, ?_⟩
  change dotProduct v.1 (rowReadout u.1 T) = b
  rw [← rowReadoutLinear_apply, hT, z.2]

/-- The shared compatibility bit of a uniform matrix is itself uniform. -/
theorem avg_comp_sharedCompatibilityBit {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) (F : F2 → ℝ) :
    Probability.avg (fun T : MatrixSpace p q => F (dotProduct v.1 (rowReadout u.1 T))) =
      Probability.avg F := by
  exact avg_comp_surjective_linearMap (sharedCompatibilityBitLinear u.1 v.1)
    (sharedCompatibilityBitLinear_surjective u v) F

/-- Reading an outer product along a column scales its left factor. -/
theorem columnReadout_outerProduct {p q : ℕ} (r : Fin p → F2)
    (z v : Fin q → F2) :
    columnReadout (outerProduct r z) v = fun i => dotProduct z v * r i := by
  funext i
  simp only [columnReadout_apply, outerProduct, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The row-column readout map, with compatibility included in its codomain. -/
def rowColumnReadoutLinear {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) :
    MatrixSpace p q →ₗ[F2] CompatibleRowColumn u v where
  toFun T := ⟨(rowReadout u T, columnReadout T v), by
    change dotProduct v (rowReadout u T) + dotProduct u (columnReadout T v) = 0
    rw [dotProduct_rowReadout_eq_dotProduct_columnReadout]
    exact f2_add_self _⟩
  map_add' T S := by
    apply Subtype.ext
    change (rowReadout u (T + S), columnReadout (T + S) v) =
      (rowReadout u T + rowReadout u S, columnReadout T v + columnReadout S v)
    apply Prod.ext
    · rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
    · ext i
      simp [columnReadout_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    apply Subtype.ext
    change (rowReadout u (c • T), columnReadout (c • T) v) =
      (c • rowReadout u T, c • columnReadout T v)
    apply Prod.ext
    · rw [← rowReadoutLinear_apply, map_smul, rowReadoutLinear_apply]
    · ext i
      simp [columnReadout_apply, Finset.mul_sum, mul_assoc]

/-- Every compatible row-column pair is realized by a matrix. -/
theorem rowColumnReadoutLinear_surjective {p q : ℕ}
    (u : NonzeroVector p) (v : NonzeroVector q) :
    Function.Surjective (rowColumnReadoutLinear u.1 v.1) := by
  obtain ⟨i, hui⟩ := exists_apply_eq_one_of_ne_zero u.2
  obtain ⟨j, hvj⟩ := exists_apply_eq_one_of_ne_zero v.2
  let r : Fin p → F2 := Pi.single i 1
  let w : Fin q → F2 := Pi.single j 1
  have hur : dotProduct u.1 r = 1 := by
    simp [r, dotProduct, Pi.single_apply, hui]
  have hvw : dotProduct v.1 w = 1 := by
    simp [w, dotProduct, Pi.single_apply, hvj]
  intro pair
  let z := pair.1.1
  let c := pair.1.2
  have hcompat : dotProduct v.1 z = dotProduct u.1 c := by
    have hker := pair.2
    change dotProduct v.1 z + dotProduct u.1 c = 0 at hker
    exact (f2_add_eq_zero_iff_eq _ _).mp hker
  let b : F2 := dotProduct v.1 z
  let d : Fin p → F2 := c + b • r
  have hud : dotProduct u.1 d = 0 := by
    dsimp [d]
    rw [dotProduct_add, dotProduct_smul, hur]
    simp only [smul_eq_mul, mul_one]
    change dotProduct u.1 c + b = 0
    rw [← hcompat]
    exact f2_add_self _
  let T : MatrixSpace p q := outerProduct r z + outerProduct d w
  refine ⟨T, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change rowReadout u.1 T = z
    dsimp [T]
    rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply,
      rowReadoutLinear_apply, rowReadout_outerProduct, rowReadout_outerProduct]
    ext k
    simp [hur, hud]
  · change columnReadout T v.1 = c
    dsimp [T]
    rw [show columnReadout (outerProduct r z + outerProduct d w) v.1 =
        columnReadout (outerProduct r z) v.1 + columnReadout (outerProduct d w) v.1 by
      ext k
      simp [columnReadout_apply, add_mul, Finset.sum_add_distrib]]
    rw [columnReadout_outerProduct, columnReadout_outerProduct]
    have hzv : dotProduct z v.1 = b := by
      dsimp [b]
      rw [dotProduct_comm]
    have hwv : dotProduct w v.1 = 1 := by rw [dotProduct_comm, hvw]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzv, hwv, one_mul, d]
    rw [show b * r k + (c k + b * r k) = c k + (b * r k + b * r k) by ac_rfl]
    rw [f2_add_self, add_zero]

/-- A uniform matrix induces the uniform distribution on compatible row-column pairs. -/
theorem avg_comp_rowColumnReadout {p q : ℕ} (u : NonzeroVector p)
    (v : NonzeroVector q) (F : CompatibleRowColumn u.1 v.1 → ℝ) :
    Probability.avg (fun T : MatrixSpace p q => F (rowColumnReadoutLinear u.1 v.1 T)) =
      Probability.avg F := by
  exact avg_comp_surjective_linearMap (rowColumnReadoutLinear u.1 v.1)
    (rowColumnReadoutLinear_surjective u v) F

end
end Grassmann.BilinearForms
