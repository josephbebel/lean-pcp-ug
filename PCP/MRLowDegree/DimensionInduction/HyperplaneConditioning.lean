import Probability.Events.ProductConditioning

/-!
# Conditioning on a nonzero coordinate in `F^3`

A counting lemma used in the dimension induction of Lemma 9.1 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*: for a linear automorphism `T` of
`F^3` and any event `E`, the probability of `E a` over uniform `a` with `a 0 ≠ 0` exceeds the
probability of `E (T a)` over the same distribution by at most `1 / |F|`
(`eventProb_coord0_ne_zero_le_linearEquiv_image_add_inv_card`). The loss is the density of the
kernel of the nonzero functional `a ↦ (T⁻¹ a) 0` inside the slice `a 0 ≠ 0`.
-/

namespace PCP.MRLowDegree
section



noncomputable section

open scoped BigOperators
open Probability

namespace FinThreeHyperplaneConditioning

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The standard coordinate vector in `F^3`. -/
def coordVec (i : Fin 3) : Fin 3 → F :=
  Pi.single i (1 : F)

/-- Coefficients of a linear functional on `F^3` in the standard basis. -/
def coordCoeff (l : (Fin 3 → F) →ₗ[F] F) (i : Fin 3) : F :=
  l (coordVec (F := F) i)

omit [Fintype F] [DecidableEq F] in
/-- Every vector in `F^3` is the sum of its standard-coordinate pieces. -/
theorem finThree_eq_sum_coordVec (a : Fin 3 → F) :
    a = ∑ i : Fin 3, a i • coordVec (F := F) i := by
  ext j
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [coordVec]

omit [Fintype F] [DecidableEq F] in
/-- Coordinate expansion of a linear functional on `F^3`. -/
theorem linearMap_apply_eq_sum_coordCoeff
    (l : (Fin 3 → F) →ₗ[F] F) (a : Fin 3 → F) :
    l a = ∑ i : Fin 3, a i * coordCoeff (F := F) l i := by
  have hdecomp := finThree_eq_sum_coordVec (F := F) a
  calc
    l a = l (∑ i : Fin 3, a i • coordVec (F := F) i) := congrArg l hdecomp
    _ = ∑ i : Fin 3, a i * coordCoeff (F := F) l i := by
          simp [coordCoeff, map_sum, map_smul]

omit [Fintype F] [DecidableEq F] in
/-- A linear functional on `F^3` is zero when all standard coefficients vanish. -/
theorem linearMap_eq_zero_of_forall_coordCoeff_eq_zero
    {l : (Fin 3 → F) →ₗ[F] F}
    (hcoeff : ∀ i : Fin 3, coordCoeff (F := F) l i = 0) :
    l = 0 := by
  apply LinearMap.ext
  intro a
  rw [linearMap_apply_eq_sum_coordCoeff (F := F) l a]
  simp [hcoeff]

omit [Fintype F] [DecidableEq F] in
/-- A nonzero linear functional on `F^3` has a nonzero standard coefficient. -/
theorem exists_coordCoeff_ne_zero_of_linearMap_ne_zero
    {l : (Fin 3 → F) →ₗ[F] F} (hl : l ≠ 0) :
    ∃ i : Fin 3, coordCoeff (F := F) l i ≠ 0 := by
  by_contra h
  push Not at h
  exact hl (linearMap_eq_zero_of_forall_coordCoeff_eq_zero (F := F) h)

/-- Nonzero first coordinate tuples. -/
abbrev Coord0Nonzero :=
  {a : Fin 3 → F // a 0 ≠ 0}

/--
The bad slice for a linear functional: tuples with nonzero first coordinate
which nevertheless lie in the functional's kernel.
-/
abbrev Coord0KernelSlice (l : (Fin 3 → F) →ₗ[F] F) :=
  {a : Coord0Nonzero (F := F) // l a.1 = 0}

instance instNonemptyCoord0Nonzero : Nonempty (Coord0Nonzero (F := F)) :=
  ⟨⟨coordVec (F := F) 0, by simp [coordVec]⟩⟩

theorem card_nonzero_field_subtype :
    Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
  classical
  rw [Fintype.card_subtype]
  have h :
      ((Finset.univ : Finset F).filter (fun x : F => x ≠ 0)) =
        ({0} : Finset F)ᶜ := by
    ext x
    simp
  rw [h, Finset.card_compl]
  simp

/--
If the coefficient of coordinate `1` is nonzero, the kernel slice injects into
`Fˣ × F` by remembering coordinates `0` and `2`.
-/
theorem card_coord0KernelSlice_le_of_coordCoeff_one_ne_zero
    {l : (Fin 3 → F) →ₗ[F] F}
    (h1 : coordCoeff (F := F) l 1 ≠ 0) :
    Fintype.card (Coord0KernelSlice (F := F) l) ≤
      (Fintype.card F - 1) * Fintype.card F := by
  classical
  let encode : Coord0KernelSlice (F := F) l → {x : F // x ≠ 0} × F := fun a =>
    (⟨a.1.1 0, a.1.2⟩, a.1.1 2)
  have hencode : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have h0 : a.1.1 0 = b.1.1 0 := by
      exact congrArg (fun p : {x : F // x ≠ 0} × F => p.1.1) hab
    have h2 : a.1.1 2 = b.1.1 2 := by
      exact congrArg Prod.snd hab
    fin_cases i
    · exact h0
    · have ha :=
        linearMap_apply_eq_sum_coordCoeff (F := F) l a.1.1
      have hb :=
        linearMap_apply_eq_sum_coordCoeff (F := F) l b.1.1
      rw [Fin.sum_univ_three] at ha hb
      have hazero : l a.1.1 = 0 := a.2
      have hbzero : l b.1.1 = 0 := b.2
      rw [hazero] at ha
      rw [hbzero] at hb
      rw [← h0, ← h2] at hb
      have hmul :
          a.1.1 1 * coordCoeff (F := F) l 1 =
            b.1.1 1 * coordCoeff (F := F) l 1 := by
        linear_combination hb - ha
      exact mul_right_cancel₀ h1 hmul
    · exact h2
  have hcard := Fintype.card_le_of_injective encode hencode
  simpa [Fintype.card_prod, card_nonzero_field_subtype] using hcard

/--
If the coefficient of coordinate `2` is nonzero, the kernel slice injects into
`Fˣ × F` by remembering coordinates `0` and `1`.
-/
theorem card_coord0KernelSlice_le_of_coordCoeff_two_ne_zero
    {l : (Fin 3 → F) →ₗ[F] F}
    (h2 : coordCoeff (F := F) l 2 ≠ 0) :
    Fintype.card (Coord0KernelSlice (F := F) l) ≤
      (Fintype.card F - 1) * Fintype.card F := by
  classical
  let encode : Coord0KernelSlice (F := F) l → {x : F // x ≠ 0} × F := fun a =>
    (⟨a.1.1 0, a.1.2⟩, a.1.1 1)
  have hencode : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have h0 : a.1.1 0 = b.1.1 0 := by
      exact congrArg (fun p : {x : F // x ≠ 0} × F => p.1.1) hab
    have h1eq : a.1.1 1 = b.1.1 1 := by
      exact congrArg Prod.snd hab
    fin_cases i
    · exact h0
    · exact h1eq
    · have ha :=
        linearMap_apply_eq_sum_coordCoeff (F := F) l a.1.1
      have hb :=
        linearMap_apply_eq_sum_coordCoeff (F := F) l b.1.1
      rw [Fin.sum_univ_three] at ha hb
      have hazero : l a.1.1 = 0 := a.2
      have hbzero : l b.1.1 = 0 := b.2
      rw [hazero] at ha
      rw [hbzero] at hb
      rw [← h0, ← h1eq] at hb
      have hmul :
          a.1.1 2 * coordCoeff (F := F) l 2 =
            b.1.1 2 * coordCoeff (F := F) l 2 := by
        linear_combination hb - ha
      exact mul_right_cancel₀ h2 hmul
  have hcard := Fintype.card_le_of_injective encode hencode
  simpa [Fintype.card_prod, card_nonzero_field_subtype] using hcard

/--
A nonzero linear functional on `F^3` has at most `(|F| - 1) · |F|` zeros `a` with `a 0 ≠ 0`.
-/
theorem card_coord0KernelSlice_le
    {l : (Fin 3 → F) →ₗ[F] F} (hl : l ≠ 0) :
    Fintype.card (Coord0KernelSlice (F := F) l) ≤
      (Fintype.card F - 1) * Fintype.card F := by
  classical
  by_cases h1 : coordCoeff (F := F) l 1 = 0
  · by_cases h2 : coordCoeff (F := F) l 2 = 0
    · have hcoeff := exists_coordCoeff_ne_zero_of_linearMap_ne_zero (F := F) hl
      rcases hcoeff with ⟨i, hi⟩
      fin_cases i
      · have hempty : IsEmpty (Coord0KernelSlice (F := F) l) := by
          refine ⟨fun a => ?_⟩
          have ha :=
            linearMap_apply_eq_sum_coordCoeff (F := F) l a.1.1
          rw [Fin.sum_univ_three] at ha
          have hazero : l a.1.1 = 0 := a.2
          rw [hazero, h1, h2] at ha
          simp only [mul_zero, add_zero] at ha
          exact (mul_ne_zero a.1.2 hi) ha.symm
        let : IsEmpty (Coord0KernelSlice (F := F) l) := hempty
        simp
      · exact False.elim (hi h1)
      · exact False.elim (hi h2)
    · exact card_coord0KernelSlice_le_of_coordCoeff_two_ne_zero (F := F) h2
  · exact card_coord0KernelSlice_le_of_coordCoeff_one_ne_zero (F := F) h1

/-- Cardinality of the nonzero first-coordinate slice of `F^3`. -/
theorem card_coord0Nonzero :
    Fintype.card (Coord0Nonzero (F := F)) =
      (Fintype.card F - 1) * Fintype.card F ^ 2 := by
  classical
  let e : Coord0Nonzero (F := F) ≃ {x : F // x ≠ 0} × (F × F) :=
    { toFun := fun a => (⟨a.1 0, a.2⟩, (a.1 1, a.1 2))
      invFun := fun p =>
        ⟨fun i =>
          if i = 0 then p.1.1 else if i = 1 then p.2.1 else p.2.2,
          by simpa using p.1.2⟩
      left_inv := by
        intro a
        apply Subtype.ext
        funext i
        fin_cases i <;> simp
      right_inv := by
        intro p
        ext <;> simp }
  calc
    Fintype.card (Coord0Nonzero (F := F))
        = Fintype.card ({x : F // x ≠ 0} × (F × F)) := Fintype.card_congr e
    _ = (Fintype.card F - 1) * Fintype.card F ^ 2 := by
          rw [Fintype.card_prod, card_nonzero_field_subtype]
          simp [Fintype.card_prod, pow_two]

/--
The bad kernel slice occupies at most a `1 / |F|` fraction of the nonzero
first-coordinate slice.
-/
theorem coord0KernelSlice_density_le_inv_card
    {l : (Fin 3 → F) →ₗ[F] F} (hl : l ≠ 0) :
    (Fintype.card (Coord0KernelSlice (F := F) l) : ℝ) /
        (Fintype.card (Coord0Nonzero (F := F)) : ℝ) ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  have hbad := card_coord0KernelSlice_le (F := F) hl
  have hcardF_pos_nat : 0 < Fintype.card F := Fintype.card_pos
  have hcardF_two : 2 ≤ Fintype.card F := Fintype.one_lt_card (α := F)
  have hcardF_sub_pos_nat : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt hcardF_two
  have hbad_real :
      (Fintype.card (Coord0KernelSlice (F := F) l) : ℝ) ≤
        ((Fintype.card F - 1) * Fintype.card F : ℕ) := by
    exact_mod_cast hbad
  rw [card_coord0Nonzero (F := F)]
  have hF_pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast hcardF_pos_nat
  have hsub_pos : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcardF_sub_pos_nat
  have hden_nonneg :
      (0 : ℝ) ≤ (((Fintype.card F - 1) * Fintype.card F ^ 2 : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  calc
    (Fintype.card (Coord0KernelSlice (F := F) l) : ℝ) /
        (((Fintype.card F - 1) * Fintype.card F ^ 2 : ℕ) : ℝ)
        ≤
      (((Fintype.card F - 1) * Fintype.card F : ℕ) : ℝ) /
        (((Fintype.card F - 1) * Fintype.card F ^ 2 : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right hbad_real hden_nonneg
    _ = 1 / (Fintype.card F : ℝ) := by
          norm_num [pow_two]
          field_simp [hF_pos.ne', hsub_pos.ne']

/-- The inverse-image first-coordinate functional attached to a linear equivalence. -/
def coord0AfterSymm (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (Fin 3 → F) →ₗ[F] F :=
  (LinearMap.proj 0).comp T.symm.toLinearMap

omit [Fintype F] [DecidableEq F] in
/-- The inverse-image first-coordinate functional is nonzero. -/
theorem coord0AfterSymm_ne_zero (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    coord0AfterSymm (F := F) T ≠ 0 := by
  classical
  intro hzero
  let e0 : Fin 3 → F := coordVec (F := F) 0
  have hval0 :
      coord0AfterSymm (F := F) T (T e0) = 0 := by
    rw [hzero]
    rfl
  have hval1 :
      coord0AfterSymm (F := F) T (T e0) = 1 := by
    simp [coord0AfterSymm, e0, coordVec]
  exact one_ne_zero (hval1.symm.trans hval0)

/--
For a linear automorphism `T` of `F^3` and an event `E`, over uniform `a` with `a 0 ≠ 0`,
`Pr[E a] ≤ Pr[E (T a)] + 1 / |F|`.
-/
theorem eventProb_coord0_ne_zero_le_linearEquiv_image_add_inv_card
    (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F))
    (E : (Fin 3 → F) → Prop) :
    eventProb (fun a : Coord0Nonzero (F := F) => E a.1) ≤
      eventProb (fun a : Coord0Nonzero (F := F) => E (T a.1)) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let U := Coord0Nonzero (F := F)
  let l := coord0AfterSymm (F := F) T
  let good : Finset U :=
    Finset.univ.filter (fun a : U => l a.1 ≠ 0 ∧ E a.1)
  let bad : Finset U :=
    Finset.univ.filter (fun a : U => l a.1 = 0)
  let rhs : Finset U :=
    Finset.univ.filter (fun a : U => E (T a.1))
  have hpartition :
      (Finset.univ.filter (fun a : U => E a.1)).card ≤ rhs.card + bad.card := by
    classical
    have hleft_subset :
        (Finset.univ.filter (fun a : U => E a.1)) ⊆ good ∪ bad := by
      intro a ha
      have hE : E a.1 := (Finset.mem_filter.mp ha).2
      by_cases hlzero : l a.1 = 0
      · exact Finset.mem_union_right _ (by simp [bad, hlzero])
      · exact Finset.mem_union_left _ (by simp [good, hlzero, hE])
    have hleft_le :
        (Finset.univ.filter (fun a : U => E a.1)).card ≤
          (good ∪ bad).card :=
      Finset.card_le_card hleft_subset
    have hunion_le : (good ∪ bad).card ≤ good.card + bad.card :=
      Finset.card_union_le good bad
    have hgood_le_rhs : good.card ≤ rhs.card := by
      let embed : {a : U // a ∈ good} ↪ {a : U // a ∈ rhs} :=
      { toFun := fun a =>
          ⟨⟨T.symm a.1.1, by
              have hgood : l a.1.1 ≠ 0 := (Finset.mem_filter.mp a.2).2.1
              simpa [l, coord0AfterSymm] using hgood⟩,
            by
              have hE : E a.1.1 := (Finset.mem_filter.mp a.2).2.2
              have hT : T (T.symm a.1.1) = a.1.1 := T.apply_symm_apply a.1.1
              simp [rhs, hT, hE]⟩
        inj' := by
          intro a b hab
          apply Subtype.ext
          have hval : T.symm a.1.1 = T.symm b.1.1 := by
            exact congrArg (fun x : {a : U // a ∈ rhs} => x.1.1) hab
          exact Subtype.ext (T.symm.injective hval) }
      have h := Fintype.card_le_of_embedding embed
      simpa using h
    omega
  have hbad_card :
      bad.card ≤ Fintype.card (Coord0KernelSlice (F := F) l) := by
    let embed :
        {a : U // a ∈ bad} ↪ Coord0KernelSlice (F := F) l :=
      { toFun := fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        inj' := by
          intro a b h
          apply Subtype.ext
          exact congrArg (fun x : Coord0KernelSlice (F := F) l => x.1) h }
    have h := Fintype.card_le_of_embedding embed
    simpa using h
  have hbad_density :
      (bad.card : ℝ) / (Fintype.card U : ℝ) ≤
        1 / (Fintype.card F : ℝ) := by
    have hle_real :
        (bad.card : ℝ) ≤ Fintype.card (Coord0KernelSlice (F := F) l) := by
      exact_mod_cast hbad_card
    have hden_nonneg : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
    calc
      (bad.card : ℝ) / (Fintype.card U : ℝ)
          ≤
        (Fintype.card (Coord0KernelSlice (F := F) l) : ℝ) /
          (Fintype.card U : ℝ) := by
            exact div_le_div_of_nonneg_right hle_real hden_nonneg
      _ ≤ 1 / (Fintype.card F : ℝ) :=
            coord0KernelSlice_density_le_inv_card (F := F)
              (l := l) (coord0AfterSymm_ne_zero (F := F) T)
  have hden_pos : (0 : ℝ) < Fintype.card U := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card U)
  rw [eventProb_eq_filter_card_div, eventProb_eq_filter_card_div]
  calc
    (((Finset.univ : Finset U).filter (fun a : U => E a.1)).card : ℝ) /
        (Fintype.card U : ℝ)
        ≤
      ((rhs.card + bad.card : ℕ) : ℝ) / (Fintype.card U : ℝ) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hpartition) hden_pos.le
    _ =
      (rhs.card : ℝ) / (Fintype.card U : ℝ) +
        (bad.card : ℝ) / (Fintype.card U : ℝ) := by
          rw [Nat.cast_add, add_div]
    _ ≤
      (rhs.card : ℝ) / (Fintype.card U : ℝ) +
        1 / (Fintype.card F : ℝ) := by
          exact add_le_add (le_refl _) hbad_density
    _ =
      (((Finset.univ : Finset U).filter (fun a : U => E (T a.1))).card : ℝ) /
          (Fintype.card U : ℝ) +
        1 / (Fintype.card F : ℝ) := by
          rfl

end FinThreeHyperplaneConditioning

end

end
end PCP.MRLowDegree
