import Mathlib

/-!
# Disjoint cross cylinders

This file formalizes the physical-space construction in Section 2 of
`anchor_capture_counterexample.md`.  An array in the cylinder at `i` has zero
row `i` and has value `t` in column `i` away from the diagonal.
-/

namespace Grassmann.BilinearForms.Cylinders

/-- The coordinate-array presentation of a three-tensor with its third factor bundled. -/
abbrev TensorArray (n : ℕ) (W : Type*) := Fin n → Fin n → W

/-- Coordinates away from a distinguished row or column. -/
abbrev Away (n : ℕ) (i : Fin n) := {j : Fin n // j ≠ i}

/-- The unconstrained coordinates of the cross cylinder at `i`. -/
abbrev FreeCoord (n : ℕ) (i : Fin n) := Away n i × Away n i

/-- Row `i` is zero and column `i`, off the diagonal, has the fixed value `t`. -/
def crossCylinder {n : ℕ} {W : Type*} [Zero W]
    (i : Fin n) (t : W) (x : TensorArray n W) : Prop :=
  (∀ j, x i j = 0) ∧ (∀ j, j ≠ i → x j i = t)

/-- Fill the free complement of row and column `i` to produce a cylinder point. -/
def fillCrossCylinder {n : ℕ} {W : Type*} [Zero W]
    (i : Fin n) (t : W) (f : FreeCoord n i → W) : TensorArray n W :=
  fun r c =>
    if hr : r = i then 0
    else if hc : c = i then t
    else f (⟨r, hr⟩, ⟨c, hc⟩)

theorem fillCrossCylinder_mem {n : ℕ} {W : Type*} [Zero W]
    (i : Fin n) (t : W) (f : FreeCoord n i → W) :
    crossCylinder i t (fillCrossCylinder i t f) := by
  constructor
  · intro j
    simp [fillCrossCylinder]
  · intro j hji
    simp [fillCrossCylinder, hji]

/-- Restriction to the free square is an exact parametrization of a cylinder. -/
def crossCylinderEquiv {n : ℕ} {W : Type*} [Zero W]
    (i : Fin n) (t : W) :
    (FreeCoord n i → W) ≃ {x : TensorArray n W // crossCylinder i t x} where
  toFun f := ⟨fillCrossCylinder i t f, fillCrossCylinder_mem i t f⟩
  invFun x p := x.1 p.1 p.2
  left_inv f := by
    funext p
    simp [fillCrossCylinder, p.1.2, p.2.2]
  right_inv x := by
    apply Subtype.ext
    funext r c
    by_cases hr : r = i
    · subst r
      simp [fillCrossCylinder, x.2.1]
    · by_cases hc : c = i
      · subst c
        simp [fillCrossCylinder, hr, x.2.2 r hr]
      · simp [fillCrossCylinder, hr, hc]

theorem card_away {n : ℕ} (i : Fin n) :
    Fintype.card (Away n i) = n - 1 := by
  rw [Fintype.card_subtype_compl]
  simp

/-- A cylinder has one freely chosen `W`-value in each cell off its row and column. -/
theorem card_crossCylinder {n : ℕ} {W : Type*} [Zero W] [Fintype W]
    (i : Fin n) (t : W) :
    Nat.card {x : TensorArray n W // crossCylinder i t x} =
      Fintype.card W ^ ((n - 1) ^ 2) := by
  rw [Nat.card_congr (crossCylinderEquiv i t).symm, Nat.card_fun, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, pow_two]

/-- A point cannot lie in two different nonzero cross cylinders. -/
theorem crossCylinder_index_unique {n : ℕ} {W : Type*} [Zero W]
    {i j : Fin n} {t : W} {x : TensorArray n W} (ht : t ≠ 0)
    (hxi : crossCylinder i t x) (hxj : crossCylinder j t x) : i = j := by
  by_contra hij
  exact ht ((hxj.2 i hij).symm.trans (hxi.1 j))

def crossCylinderSet {n : ℕ} {W : Type*} [Zero W]
    (i : Fin n) (t : W) : Set (TensorArray n W) :=
  {x | crossCylinder i t x}

/-- The cylinders at distinct indices are pairwise disjoint when `t` is nonzero. -/
theorem pairwise_disjoint_crossCylinder {n : ℕ} {W : Type*} [Zero W]
    {t : W} (ht : t ≠ 0) :
    Set.PairwiseDisjoint Set.univ (fun i : Fin n => crossCylinderSet i t) := by
  intro i _ j _ hij
  change Disjoint (crossCylinderSet i t) (crossCylinderSet j t)
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij (crossCylinder_index_unique ht hxi hxj)

/-- The union of all cross cylinders, written as a predicate. -/
def crossCylinderUnion {n : ℕ} {W : Type*} [Zero W]
    (t : W) (x : TensorArray n W) : Prop :=
  ∃ i, crossCylinder i t x

def cylinderSigmaToUnion {n : ℕ} {W : Type*} [Zero W] (t : W) :
    (Σ i : Fin n, {x : TensorArray n W // crossCylinder i t x}) →
      {x : TensorArray n W // crossCylinderUnion t x} :=
  fun z => ⟨z.2.1, z.1, z.2.2⟩

theorem cylinderSigmaToUnion_bijective {n : ℕ} {W : Type*} [Zero W]
    {t : W} (ht : t ≠ 0) :
    Function.Bijective (cylinderSigmaToUnion (n := n) t) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ hab
    have hxy : x.1 = y.1 := congrArg Subtype.val hab
    have hij : i = j := by
      apply crossCylinder_index_unique ht x.2
      rw [hxy]
      exact y.2
    subst j
    have hsub : x = y := Subtype.ext hxy
    subst y
    rfl
  · intro x
    obtain ⟨i, hi⟩ := x.2
    exact ⟨⟨i, x.1, hi⟩, rfl⟩

noncomputable def cylinderSigmaEquivUnion {n : ℕ} {W : Type*} [Zero W]
    {t : W} (ht : t ≠ 0) :
    (Σ i : Fin n, {x : TensorArray n W // crossCylinder i t x}) ≃
      {x : TensorArray n W // crossCylinderUnion t x} :=
  Equiv.ofBijective (cylinderSigmaToUnion t) (cylinderSigmaToUnion_bijective ht)

/-- Exact size of the disjoint union of the `n` cylinders. -/
theorem card_crossCylinderUnion {n : ℕ} {W : Type*} [Zero W] [Fintype W]
    {t : W} (ht : t ≠ 0) :
    Nat.card {x : TensorArray n W // crossCylinderUnion t x} =
      n * Fintype.card W ^ ((n - 1) ^ 2) := by
  rw [← Nat.card_congr (cylinderSigmaEquivUnion ht), Nat.card_sigma]
  simp [card_crossCylinder]

theorem card_tensorArray {n : ℕ} {W : Type*} [Fintype W] :
    Nat.card (TensorArray n W) = Fintype.card W ^ (n ^ 2) := by
  rw [Nat.card_fun, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [pow_two, pow_mul]

theorem free_add_cross_exponent (n : ℕ) :
    (n - 1) ^ 2 + (2 * n - 1) = n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
      simp only [Nat.succ_sub_one]
      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [hsub]
      ring

/-- Cleared-denominator form of the exact density `|W| ^ (-(2n-1))`. -/
theorem crossCylinder_card_mul_codomain_pow {n : ℕ} {W : Type*}
    [Zero W] [Fintype W] (i : Fin n) (t : W) :
    Nat.card {x : TensorArray n W // crossCylinder i t x} *
        Fintype.card W ^ (2 * n - 1) =
      Nat.card (TensorArray n W) := by
  rw [card_crossCylinder, card_tensorArray, ← pow_add, free_add_cross_exponent]

/-- Density of a decidable event in a finite type, using exact rational arithmetic. -/
noncomputable def finiteDensity {α : Type*} [Finite α] (P : α → Prop) : ℚ :=
  (Nat.card {x : α // P x} : ℚ) / Nat.card α

/-- The exact normalized density of one cross cylinder. -/
theorem crossCylinder_density {n : ℕ} {W : Type*} [Zero W] [Fintype W]
    (i : Fin n) (t : W) :
    finiteDensity (crossCylinder i t) =
      1 / (Fintype.card W : ℚ) ^ (2 * n - 1) := by
  unfold finiteDensity
  rw [card_tensorArray]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  norm_cast
  simp only [one_mul]
  rw [← card_tensorArray]
  exact crossCylinder_card_mul_codomain_pow i t

/-- The exact normalized density of the disjoint union of all cylinders. -/
theorem crossCylinderUnion_density {n : ℕ} {W : Type*} [Zero W] [Fintype W]
    {t : W} (ht : t ≠ 0) :
    finiteDensity (crossCylinderUnion (n := n) t) =
      n / (Fintype.card W : ℚ) ^ (2 * n - 1) := by
  unfold finiteDensity
  rw [card_crossCylinderUnion ht, card_tensorArray]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  norm_cast
  rw [mul_assoc, ← pow_add, free_add_cross_exponent]

/-- The binary third factor `F_2^n` from the obstruction construction. -/
abbrev BinaryVector (n : ℕ) := Fin n → ZMod 2

theorem card_binaryVector (n : ℕ) :
    Fintype.card (BinaryVector n) = 2 ^ n := by
  simp [BinaryVector, ZMod.card]

/-- Section 2's exact binary-cylinder cardinality. -/
theorem card_binaryCrossCylinder {n : ℕ} (i : Fin n) (t : BinaryVector n) :
    Nat.card {x : TensorArray n (BinaryVector n) // crossCylinder i t x} =
      2 ^ (n * (n - 1) ^ 2) := by
  rw [card_crossCylinder, card_binaryVector, ← pow_mul]

/-- Exact size of the union indicator's support in the binary construction. -/
theorem card_binaryCrossCylinderUnion {n : ℕ} {t : BinaryVector n} (ht : t ≠ 0) :
    Nat.card {x : TensorArray n (BinaryVector n) // crossCylinderUnion t x} =
      n * 2 ^ (n * (n - 1) ^ 2) := by
  rw [card_crossCylinderUnion ht, card_binaryVector, ← pow_mul]

/-- Section 2's exact density `2^(-n(2n-1))`, written with a reciprocal. -/
theorem binaryCrossCylinder_density {n : ℕ} (i : Fin n) (t : BinaryVector n) :
    finiteDensity (crossCylinder i t) =
      1 / (2 : ℚ) ^ (n * (2 * n - 1)) := by
  rw [crossCylinder_density, card_binaryVector]
  norm_cast
  rw [pow_mul]

/-- Equation (2.4): the union has mean `n` times one cylinder's density. -/
theorem binaryCrossCylinderUnion_density {n : ℕ} {t : BinaryVector n} (ht : t ≠ 0) :
    finiteDensity (crossCylinderUnion (n := n) t) =
      n / (2 : ℚ) ^ (n * (2 * n - 1)) := by
  rw [crossCylinderUnion_density ht, card_binaryVector]
  norm_cast
  rw [pow_mul]

end Grassmann.BilinearForms.Cylinders
