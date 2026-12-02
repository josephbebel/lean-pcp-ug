import Boolean.Cube.Character
import Boolean.Cube.Functions
import UniqueGames.KMS.FixedWeightUnweighting

/-!
# A finite, source-independent cloud weight table

For a fixed alphabet `A`, bias `p`, and rounding scale `D`, the weight-only
copy count is a finite table indexed only by the Boolean-cube label.  The
semantic definition in `FixedWeightUnweighting` is deliberately phrased over
`BLCVertex H`, so it is convenient for the analytic gap transfer but still
looks source-dependent.  This leaf makes the finite-control interface
explicit: the table is built once from `(A,p,D)` and is independent of the
game's vertex count and of every independent-set witness.

This is a semantic/data boundary, not an `FP` claim.  A downstream graph-expansion
program may hard-code the resulting finite table and use the lookup theorem
below while it scans the (unbounded) game vertices.
-/

namespace UniqueGames.KMS

open UniqueGames.DKKMS Hardness
open BiasedLongCodeReduction
open scoped Classical BigOperators

noncomputable section

/-- The rounded clone count attached to one Boolean-cube label. -/
def fixedWeightCloudCount (A : ℕ) (p : ℝ) (D : ℕ) (x : Boolean.BooleanCube A) : ℕ :=
  ⌈(D : ℝ) * Boolean.MultilinearPoly.cubeWeight A p x⌉₊ + 1

/-- The canonical finite enumeration of the Boolean-cube labels. -/
noncomputable def fixedWeightCloudEquiv (A : ℕ) :
    Boolean.BooleanCube A ≃ Fin (Fintype.card (Boolean.BooleanCube A)) :=
  Fintype.equivFin _

/-- The fixed cloud table, represented in the canonical finite order. -/
noncomputable def fixedWeightCloudTableFn (A : ℕ) (p : ℝ) (D : ℕ) :
    Fin (Fintype.card (Boolean.BooleanCube A)) → ℕ :=
  fun i => fixedWeightCloudCount A p D ((fixedWeightCloudEquiv A).symm i)

/-- A list form is useful when this table is copied into a framed output. -/
noncomputable def fixedWeightCloudTable (A : ℕ) (p : ℝ) (D : ℕ) : List ℕ :=
  List.ofFn (fixedWeightCloudTableFn A p D)

/-- The integer denominator represented by the finite cloud table. -/
def fixedWeightCloudTableTotal (A : ℕ) (p : ℝ) (D : ℕ) : ℕ :=
  ∑ i : Fin (Fintype.card (Boolean.BooleanCube A)), fixedWeightCloudTableFn A p D i

@[simp] theorem fixedWeightCloudTable_length (A : ℕ) (p : ℝ) (D : ℕ) :
    (fixedWeightCloudTable A p D).length = 2 ^ A := by
  simp [fixedWeightCloudTable, fixedWeightCloudTableFn, Boolean.BooleanCube]

theorem fixedWeightCloudTableFn_pos (A : ℕ) (p : ℝ) (D : ℕ)
    (i : Fin (Fintype.card (Boolean.BooleanCube A))) :
    0 < fixedWeightCloudTableFn A p D i := by
  simp only [fixedWeightCloudTableFn, fixedWeightCloudCount]
  omega

theorem fixedWeightCloudTableFn_at_equiv (A : ℕ) (p : ℝ) (D : ℕ)
    (x : Boolean.BooleanCube A) :
    fixedWeightCloudTableFn A p D (fixedWeightCloudEquiv A x) =
      fixedWeightCloudCount A p D x := by
  simp [fixedWeightCloudTableFn]

/-! The table's total is the fixed denominator used by the clone expansion. -/

theorem fixedWeightCloudTable_total_lower (A : ℕ) (p : ℝ) (D : ℕ) :
    (D : ℝ) + (Fintype.card (Boolean.BooleanCube A) : ℝ) ≤
      ∑ i : Fin (Fintype.card (Boolean.BooleanCube A)),
        (fixedWeightCloudTableFn A p D i : ℝ) := by
  have hpoint : ∀ x : Boolean.BooleanCube A,
      (D : ℝ) * Boolean.MultilinearPoly.cubeWeight A p x + 1 ≤
        (fixedWeightCloudCount A p D x : ℝ) := by
    intro x
    unfold fixedWeightCloudCount
    rw [Nat.cast_add, Nat.cast_one]
    have h := Nat.le_ceil ((D : ℝ) * Boolean.MultilinearPoly.cubeWeight A p x)
    linarith
  have hsumEq :
      (∑ i : Fin (Fintype.card (Boolean.BooleanCube A)),
          (fixedWeightCloudTableFn A p D i : ℝ)) =
        ∑ x : Boolean.BooleanCube A, (fixedWeightCloudCount A p D x : ℝ) := by
    have h := (fixedWeightCloudEquiv A).symm.sum_comp
      (fun x : Boolean.BooleanCube A => (fixedWeightCloudCount A p D x : ℝ))
    simpa [fixedWeightCloudTableFn] using h
  rw [hsumEq]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Boolean.BooleanCube A)))
    (fun x hx => hpoint x)
  calc
    (D : ℝ) + (Fintype.card (Boolean.BooleanCube A) : ℝ) =
        ∑ x : Boolean.BooleanCube A,
          ((D : ℝ) * Boolean.MultilinearPoly.cubeWeight A p x + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Boolean.MultilinearPoly.sum_cubeWeight_eq_one]
      simp
    _ ≤ _ := hsum

theorem fixedWeightCloudTable_total_upper (A : ℕ) (p : ℝ) (D : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ i : Fin (Fintype.card (Boolean.BooleanCube A)),
        (fixedWeightCloudTableFn A p D i : ℝ)) ≤
      (D : ℝ) + 2 * (Fintype.card (Boolean.BooleanCube A) : ℝ) := by
  have hpoint : ∀ x : Boolean.BooleanCube A,
      (fixedWeightCloudCount A p D x : ℝ) ≤
        (D : ℝ) * Boolean.MultilinearPoly.cubeWeight A p x + 2 := by
    intro x
    unfold fixedWeightCloudCount
    rw [Nat.cast_add, Nat.cast_one]
    have hw : 0 ≤ (D : ℝ) * Boolean.MultilinearPoly.cubeWeight A p x :=
      mul_nonneg (Nat.cast_nonneg _)
        (Boolean.MultilinearPoly.cubeWeight_nonneg A hp0 hp1 x)
    have h := Nat.ceil_lt_add_one hw
    linarith
  have hsumEq :
      (∑ i : Fin (Fintype.card (Boolean.BooleanCube A)),
          (fixedWeightCloudTableFn A p D i : ℝ)) =
        ∑ x : Boolean.BooleanCube A, (fixedWeightCloudCount A p D x : ℝ) := by
    have h := (fixedWeightCloudEquiv A).symm.sum_comp
      (fun x : Boolean.BooleanCube A => (fixedWeightCloudCount A p D x : ℝ))
    simpa [fixedWeightCloudTableFn] using h
  rw [hsumEq]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Boolean.BooleanCube A)))
    (fun x hx => hpoint x)
  calc
    ∑ x : Boolean.BooleanCube A, (fixedWeightCloudCount A p D x : ℝ) ≤
        ∑ x : Boolean.BooleanCube A,
          ((D : ℝ) * Boolean.MultilinearPoly.cubeWeight A p x + 2) := hsum
    _ = (D : ℝ) + 2 * (Fintype.card (Boolean.BooleanCube A) : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Boolean.MultilinearPoly.sum_cubeWeight_eq_one]
      simp
      ring

theorem fixedWeightCloudTableTotal_lower (A : ℕ) (p : ℝ) (D : ℕ) :
    D + Fintype.card (Boolean.BooleanCube A) ≤ fixedWeightCloudTableTotal A p D := by
  have h := fixedWeightCloudTable_total_lower A p D
  exact_mod_cast h

theorem fixedWeightCloudTableTotal_upper (A : ℕ) (p : ℝ) (D : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fixedWeightCloudTableTotal A p D ≤
      D + 2 * Fintype.card (Boolean.BooleanCube A) := by
  have h := fixedWeightCloudTable_total_upper A p D hp0 hp1
  exact_mod_cast h

/-- On the fixed-alphabet branch, the semantic copy count is exactly a lookup
in the finite table above.  The game vertex coordinate disappears from the
right-hand side. -/
theorem weightOnlyCopyCount_eq_fixedWeightCloudTableFn
    {A : ℕ} {p : ℝ} (H : BLCGraph)
    (hA : H.game.alphabetCard = A) (hp : H.bias = p)
    (D : ℕ) (z : BLCVertex H) :
    weightOnlyCopyCount H D z =
      fixedWeightCloudTableFn A p D
        (fixedWeightCloudEquiv A (hA ▸ z.2)) := by
  cases hA
  cases hp
  simp [weightOnlyCopyCount, fixedWeightCloudTableFn, fixedWeightCloudCount,
    fixedWeightCloudEquiv, vertexWeight]

theorem weightOnlyCopyCount_function_eq_fixedWeightCloudTableFn
    {A : ℕ} {p : ℝ} (H : BLCGraph)
    (hA : H.game.alphabetCard = A) (hp : H.bias = p) (D : ℕ) :
    weightOnlyCopyCount H D =
      (fun z : BLCVertex H =>
        fixedWeightCloudTableFn A p D
          (fixedWeightCloudEquiv A (hA ▸ z.2))) := by
  funext z
  exact weightOnlyCopyCount_eq_fixedWeightCloudTableFn H hA hp D z

theorem copyCard_weightOnlyCopyCount_eq_tableTotal
    {A : ℕ} {p : ℝ} (H : BLCGraph)
    (hA : H.game.alphabetCard = A) (hp : H.bias = p) (D : ℕ) :
    copyCard H (weightOnlyCopyCount H D) =
      H.game.vertexCard * fixedWeightCloudTableTotal A p D := by
  cases hA
  cases hp
  unfold copyCard fixedWeightCloudTableTotal
  let e : BLCVertex H ≃ (Fin H.game.vertexCard × Boolean.BooleanCube H.game.alphabetCard) :=
    { toFun := fun z => z
      invFun := fun z => z
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  have hsum :
      (∑ z : BLCVertex H, weightOnlyCopyCount H D z) =
        ∑ z : Fin H.game.vertexCard × Boolean.BooleanCube H.game.alphabetCard,
          weightOnlyCopyCount H D ⟨z.1, z.2⟩ := by
    refine Fintype.sum_equiv e _ _ ?_
    intro z
    rfl
  rw [hsum]
  rw [Fintype.sum_prod_type]
  simp only [weightOnlyCopyCount, vertexWeight]
  have hcube :
      (∑ y : Boolean.BooleanCube H.game.alphabetCard,
          (⌈(D : ℝ) * Boolean.MultilinearPoly.cubeWeight H.game.alphabetCard H.bias y⌉₊ + 1)) =
        ∑ i : Fin (Fintype.card (Boolean.BooleanCube H.game.alphabetCard)),
          fixedWeightCloudTableFn H.game.alphabetCard H.bias D i := by
    have h := (fixedWeightCloudEquiv H.game.alphabetCard).symm.sum_comp
      (fun y : Boolean.BooleanCube H.game.alphabetCard =>
        (fixedWeightCloudCount H.game.alphabetCard H.bias D y : ℕ))
    simpa [fixedWeightCloudTableFn, fixedWeightCloudCount] using h.symm
  simp_rw [hcube]
  simp [Finset.sum_const]

end
end UniqueGames.KMS
