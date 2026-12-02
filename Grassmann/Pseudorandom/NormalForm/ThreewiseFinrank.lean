import Grassmann.Pseudorandom.NormalForm.ThreewiseBlocks

/-!
# Dimensions of the three-wise intersection blocks

For four subspaces `A0, …, A3` with `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥` (in the application the row spaces of
`M₁, …, M₄`, indexed from `0`, after §5.1 of Khot–Minzer–Safra, ECCC TR18-006, has removed the
four-wise intersection), the four three-wise
blocks of `Grassmann.Pseudorandom.NormalForm.ThreewiseBlocks` form a direct sum. This file proves
the resulting dimension identities: for the sum of all blocks, for the blocks contained in each
row, and for the rows modulo the sum of the blocks. It also shows that if each row lies in the
sum of the other three, the same holds modulo the sum of the blocks.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module

noncomputable section

/-- Each row part is contained in its corresponding rowspace. -/
theorem NormalForm.Assembly.threewiseRowParts_le_rows {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E) :
    NormalForm.Assembly.threewiseRow0Part A0 A1 A2 A3 ≤ A0 ∧
      NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3 ≤ A1 ∧
      NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3 ≤ A2 ∧
      NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3 ≤ A3 := by
  constructor
  · dsimp [NormalForm.Assembly.threewiseRow0Part, NormalForm.Assembly.threewiseBlock1,
      NormalForm.Assembly.threewiseBlock2, NormalForm.Assembly.threewiseBlock3]
    exact sup_le (fun _ hx => hx.1.1)
      (sup_le (fun _ hx => hx.1.1) (fun _ hx => hx.1.1))
  constructor
  · dsimp [NormalForm.Assembly.threewiseRow1Part, NormalForm.Assembly.threewiseBlock0,
      NormalForm.Assembly.threewiseBlock2, NormalForm.Assembly.threewiseBlock3]
    exact sup_le (fun _ hx => hx.1.1)
      (sup_le (fun _ hx => hx.1.2) (fun _ hx => hx.1.2))
  constructor
  · dsimp [NormalForm.Assembly.threewiseRow2Part, NormalForm.Assembly.threewiseBlock0,
      NormalForm.Assembly.threewiseBlock1, NormalForm.Assembly.threewiseBlock3]
    exact sup_le (fun _ hx => hx.1.2)
      (sup_le (fun _ hx => hx.1.2) (fun _ hx => hx.2))
  · dsimp [NormalForm.Assembly.threewiseRow3Part, NormalForm.Assembly.threewiseBlock0,
      NormalForm.Assembly.threewiseBlock1, NormalForm.Assembly.threewiseBlock2]
    exact sup_le (fun _ hx => hx.2)
      (sup_le (fun _ hx => hx.2) (fun _ hx => hx.2))

/--
If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥`, each three-wise block is disjoint from the row it omits.
-/
theorem NormalForm.Assembly.threewiseBlocks_disjoint_omitted_of_fourfold_eq_bot
    {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    Disjoint A0 (NormalForm.Assembly.threewiseBlock0 A1 A2 A3) ∧
      Disjoint A1 (NormalForm.Assembly.threewiseBlock1 A0 A2 A3) ∧
      Disjoint A2 (NormalForm.Assembly.threewiseBlock2 A0 A1 A3) ∧
      Disjoint A3 (NormalForm.Assembly.threewiseBlock3 A0 A1 A2) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx0 hx123
    have hx : x ∈ A0 ⊓ A1 ⊓ A2 ⊓ A3 := by
      exact ⟨⟨⟨hx0, hx123.1.1⟩, hx123.1.2⟩, hx123.2⟩
    rw [hfour] at hx
    exact hx
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx1 hx023
    have hx : x ∈ A0 ⊓ A1 ⊓ A2 ⊓ A3 := by
      exact ⟨⟨⟨hx023.1.1, hx1⟩, hx023.1.2⟩, hx023.2⟩
    rw [hfour] at hx
    exact hx
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx2 hx013
    have hx : x ∈ A0 ⊓ A1 ⊓ A2 ⊓ A3 := by
      exact ⟨⟨⟨hx013.1.1, hx013.1.2⟩, hx2⟩, hx013.2⟩
    rw [hfour] at hx
    exact hx
  · rw [Submodule.disjoint_def]
    intro x hx3 hx012
    have hx : x ∈ A0 ⊓ A1 ⊓ A2 ⊓ A3 := by
      exact ⟨⟨⟨hx012.1.1, hx012.1.2⟩, hx012.2⟩, hx3⟩
    rw [hfour] at hx
    exact hx

/--
If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥`, the four three-wise blocks are independent: each is disjoint from the
sum of the later ones.
-/
theorem NormalForm.Assembly.threewiseBlocks_disjoint_tails_of_fourfold_eq_bot
    {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    Disjoint (NormalForm.Assembly.threewiseBlock0 A1 A2 A3)
        (NormalForm.Assembly.threewiseBlock1 A0 A2 A3 ⊔
          (NormalForm.Assembly.threewiseBlock2 A0 A1 A3 ⊔
            NormalForm.Assembly.threewiseBlock3 A0 A1 A2)) ∧
      Disjoint (NormalForm.Assembly.threewiseBlock1 A0 A2 A3)
        (NormalForm.Assembly.threewiseBlock2 A0 A1 A3 ⊔
          NormalForm.Assembly.threewiseBlock3 A0 A1 A2) ∧
      Disjoint (NormalForm.Assembly.threewiseBlock2 A0 A1 A3)
        (NormalForm.Assembly.threewiseBlock3 A0 A1 A2) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx0 hxTail
    rcases Submodule.mem_sup.mp hxTail with ⟨x1, hx1, x23, hx23, rfl⟩
    rcases Submodule.mem_sup.mp hx23 with ⟨x2, hx2, x3, hx3, rfl⟩
    have hxA0 : x1 + (x2 + x3) ∈ A0 := by
      exact A0.add_mem hx1.1.1 (A0.add_mem hx2.1.1 hx3.1.1)
    have hx : x1 + (x2 + x3) ∈ A0 ⊓ A1 ⊓ A2 ⊓ A3 := by
      exact ⟨⟨⟨hxA0, hx0.1.1⟩, hx0.1.2⟩, hx0.2⟩
    rw [hfour] at hx
    exact hx
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx1 hxTail
    rcases Submodule.mem_sup.mp hxTail with ⟨x2, hx2, x3, hx3, rfl⟩
    have hxA1 : x2 + x3 ∈ A1 := A1.add_mem hx2.1.2 hx3.1.2
    have hx : x2 + x3 ∈ A0 ⊓ A1 ⊓ A2 ⊓ A3 := by
      exact ⟨⟨⟨hx1.1.1, hxA1⟩, hx1.1.2⟩, hx1.2⟩
    rw [hfour] at hx
    exact hx
  · rw [Submodule.disjoint_def]
    intro x hx2 hx3
    have hx : x ∈ A0 ⊓ A1 ⊓ A2 ⊓ A3 := by
      exact ⟨⟨⟨hx2.1.1, hx2.1.2⟩, hx3.2⟩, hx2.2⟩
    rw [hfour] at hx
    exact hx

/-- If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥`, the dimension of the sum of the four three-wise blocks is the
sum of their dimensions. -/
theorem NormalForm.Assembly.threewiseRemovedSup_finrank_eq
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    Module.finrank K ↥(NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3) =
      Module.finrank K ↥(NormalForm.Assembly.threewiseBlock0 A1 A2 A3) +
        Module.finrank K ↥(NormalForm.Assembly.threewiseBlock1 A0 A2 A3) +
          Module.finrank K ↥(NormalForm.Assembly.threewiseBlock2 A0 A1 A3) +
            Module.finrank K ↥(NormalForm.Assembly.threewiseBlock3 A0 A1 A2) := by
  let T0 : Submodule K E := NormalForm.Assembly.threewiseBlock0 A1 A2 A3
  let T1 : Submodule K E := NormalForm.Assembly.threewiseBlock1 A0 A2 A3
  let T2 : Submodule K E := NormalForm.Assembly.threewiseBlock2 A0 A1 A3
  let T3 : Submodule K E := NormalForm.Assembly.threewiseBlock3 A0 A1 A2
  have hdis := NormalForm.Assembly.threewiseBlocks_disjoint_tails_of_fourfold_eq_bot
    (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  have h0bot : T0 ⊓ (T1 ⊔ (T2 ⊔ T3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hdis0 : Disjoint T0 (T1 ⊔ (T2 ⊔ T3)) := by
      simpa [T0, T1, T2, T3] using hdis.1
    rw [Submodule.disjoint_def] at hdis0
    exact hdis0 x hx.1 hx.2
  have h1bot : T1 ⊓ (T2 ⊔ T3) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hdis1 : Disjoint T1 (T2 ⊔ T3) := by
      simpa [T0, T1, T2, T3] using hdis.2.1
    rw [Submodule.disjoint_def] at hdis1
    exact hdis1 x hx.1 hx.2
  have h2bot : T2 ⊓ T3 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hdis2 : Disjoint T2 T3 := by
      simpa [T0, T1, T2, T3] using hdis.2.2
    rw [Submodule.disjoint_def] at hdis2
    exact hdis2 x hx.1 hx.2
  have hfin23 : Module.finrank K ↥(T2 ⊔ T3) =
      Module.finrank K T2 + Module.finrank K T3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T2 T3
    rw [h2bot] at h
    simp at h
    exact h
  have hfin123 : Module.finrank K ↥(T1 ⊔ (T2 ⊔ T3)) =
      Module.finrank K T1 + Module.finrank K ↥(T2 ⊔ T3) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T1 (T2 ⊔ T3)
    rw [h1bot] at h
    simp at h
    exact h
  have hfin0123 : Module.finrank K ↥(T0 ⊔ (T1 ⊔ (T2 ⊔ T3))) =
      Module.finrank K T0 + Module.finrank K ↥(T1 ⊔ (T2 ⊔ T3)) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T0 (T1 ⊔ (T2 ⊔ T3))
    rw [h0bot] at h
    simp at h
    exact h
  change Module.finrank K ↥(T0 ⊔ (T1 ⊔ (T2 ⊔ T3))) =
    Module.finrank K T0 + Module.finrank K T1 + Module.finrank K T2 +
      Module.finrank K T3
  rw [hfin0123, hfin123, hfin23]
  omega

/--
If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥`, the dimension of the sum of the three-wise blocks contained in a row
is the sum of their dimensions.

The blocks are indexed by the row they omit, so row `0` contains blocks `1, 2, 3`, row `1`
contains blocks `0, 2, 3`, and so on: each block lies in exactly three of the four rows.
-/
theorem NormalForm.Assembly.threewiseRowParts_finrank_eq
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    Module.finrank K ↥(NormalForm.Assembly.threewiseRow0Part A0 A1 A2 A3) =
        Module.finrank K ↥(NormalForm.Assembly.threewiseBlock1 A0 A2 A3) +
          Module.finrank K ↥(NormalForm.Assembly.threewiseBlock2 A0 A1 A3) +
            Module.finrank K ↥(NormalForm.Assembly.threewiseBlock3 A0 A1 A2) ∧
      Module.finrank K ↥(NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3) =
          Module.finrank K ↥(NormalForm.Assembly.threewiseBlock0 A1 A2 A3) +
            Module.finrank K ↥(NormalForm.Assembly.threewiseBlock2 A0 A1 A3) +
              Module.finrank K ↥(NormalForm.Assembly.threewiseBlock3 A0 A1 A2) ∧
        Module.finrank K ↥(NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3) =
            Module.finrank K ↥(NormalForm.Assembly.threewiseBlock0 A1 A2 A3) +
              Module.finrank K ↥(NormalForm.Assembly.threewiseBlock1 A0 A2 A3) +
                Module.finrank K ↥(NormalForm.Assembly.threewiseBlock3 A0 A1 A2) ∧
          Module.finrank K ↥(NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3) =
              Module.finrank K ↥(NormalForm.Assembly.threewiseBlock0 A1 A2 A3) +
                Module.finrank K ↥(NormalForm.Assembly.threewiseBlock1 A0 A2 A3) +
                  Module.finrank K ↥(NormalForm.Assembly.threewiseBlock2 A0 A1 A3) := by
  let T0 : Submodule K E := NormalForm.Assembly.threewiseBlock0 A1 A2 A3
  let T1 : Submodule K E := NormalForm.Assembly.threewiseBlock1 A0 A2 A3
  let T2 : Submodule K E := NormalForm.Assembly.threewiseBlock2 A0 A1 A3
  let T3 : Submodule K E := NormalForm.Assembly.threewiseBlock3 A0 A1 A2
  have hdis := NormalForm.Assembly.threewiseBlocks_disjoint_tails_of_fourfold_eq_bot
    (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  have hdis23 : Disjoint T2 T3 := by
    simpa [T0, T1, T2, T3] using hdis.2.2
  have hdis1Tail : Disjoint T1 (T2 ⊔ T3) := by
    simpa [T0, T1, T2, T3] using hdis.2.1
  have hdis0Tail : Disjoint T0 (T1 ⊔ (T2 ⊔ T3)) := by
    simpa [T0, T1, T2, T3] using hdis.1
  have hdis12 : Disjoint T1 T2 := by
    exact hdis1Tail.mono_right le_sup_left
  have hdis13 : Disjoint T1 T3 := by
    exact hdis1Tail.mono_right le_sup_right
  have hT0_T23 : Disjoint T0 (T2 ⊔ T3) := by
    exact hdis0Tail.mono_right le_sup_right
  have hT0_T13 : Disjoint T0 (T1 ⊔ T3) := by
    have hle : T1 ⊔ T3 ≤ T1 ⊔ (T2 ⊔ T3) :=
      sup_le le_sup_left (le_trans le_sup_right le_sup_right)
    exact hdis0Tail.mono_right hle
  have hT0_T12 : Disjoint T0 (T1 ⊔ T2) := by
    have hle : T1 ⊔ T2 ≤ T1 ⊔ (T2 ⊔ T3) :=
      sup_le le_sup_left (le_trans le_sup_left le_sup_right)
    exact hdis0Tail.mono_right hle
  have hbot23 : T2 ⊓ T3 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hdis23
    exact hdis23 x hx.1 hx.2
  have hbot12 : T1 ⊓ T2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hdis12
    exact hdis12 x hx.1 hx.2
  have hbot13 : T1 ⊓ T3 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hdis13
    exact hdis13 x hx.1 hx.2
  have hbot0_23 : T0 ⊓ (T2 ⊔ T3) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hT0_T23
    exact hT0_T23 x hx.1 hx.2
  have hbot0_13 : T0 ⊓ (T1 ⊔ T3) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hT0_T13
    exact hT0_T13 x hx.1 hx.2
  have hbot0_12 : T0 ⊓ (T1 ⊔ T2) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.disjoint_def] at hT0_T12
    exact hT0_T12 x hx.1 hx.2
  have hfin23 : Module.finrank K ↥(T2 ⊔ T3) =
      Module.finrank K T2 + Module.finrank K T3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T2 T3
    rw [hbot23] at h
    simp at h
    exact h
  have hfin12 : Module.finrank K ↥(T1 ⊔ T2) =
      Module.finrank K T1 + Module.finrank K T2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T1 T2
    rw [hbot12] at h
    simp at h
    exact h
  have hfin13 : Module.finrank K ↥(T1 ⊔ T3) =
      Module.finrank K T1 + Module.finrank K T3 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T1 T3
    rw [hbot13] at h
    simp at h
    exact h
  have hfin123 : Module.finrank K ↥(T1 ⊔ (T2 ⊔ T3)) =
      Module.finrank K T1 + Module.finrank K ↥(T2 ⊔ T3) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T1 (T2 ⊔ T3)
    have hbot : T1 ⊓ (T2 ⊔ T3) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hdis1 : Disjoint T1 (T2 ⊔ T3) := by
        simpa [T0, T1, T2, T3] using hdis.2.1
      rw [Submodule.disjoint_def] at hdis1
      exact hdis1 x hx.1 hx.2
    rw [hbot] at h
    simp at h
    exact h
  have hfin0_23 : Module.finrank K ↥(T0 ⊔ (T2 ⊔ T3)) =
      Module.finrank K T0 + Module.finrank K ↥(T2 ⊔ T3) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T0 (T2 ⊔ T3)
    rw [hbot0_23] at h
    simp at h
    exact h
  have hfin0_13 : Module.finrank K ↥(T0 ⊔ (T1 ⊔ T3)) =
      Module.finrank K T0 + Module.finrank K ↥(T1 ⊔ T3) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T0 (T1 ⊔ T3)
    rw [hbot0_13] at h
    simp at h
    exact h
  have hfin0_12 : Module.finrank K ↥(T0 ⊔ (T1 ⊔ T2)) =
      Module.finrank K T0 + Module.finrank K ↥(T1 ⊔ T2) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T0 (T1 ⊔ T2)
    rw [hbot0_12] at h
    simp at h
    exact h
  constructor
  · change Module.finrank K ↥(T1 ⊔ (T2 ⊔ T3)) =
      Module.finrank K T1 + Module.finrank K T2 + Module.finrank K T3
    rw [hfin123, hfin23]
    omega
  constructor
  · change Module.finrank K ↥(T0 ⊔ (T2 ⊔ T3)) =
      Module.finrank K T0 + Module.finrank K T2 + Module.finrank K T3
    rw [hfin0_23, hfin23]
    omega
  constructor
  · change Module.finrank K ↥(T0 ⊔ (T1 ⊔ T3)) =
      Module.finrank K T0 + Module.finrank K T1 + Module.finrank K T3
    rw [hfin0_13, hfin13]
    omega
  · change Module.finrank K ↥(T0 ⊔ (T1 ⊔ T2)) =
      Module.finrank K T0 + Module.finrank K T1 + Module.finrank K T2
    rw [hfin0_12, hfin12]
    omega

/--
If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥`, the dimensions of the four row parts add up to three times the
dimension of `threewiseRemovedSup`, since every three-wise block lies in exactly three rows.
-/
theorem NormalForm.Assembly.threewiseRowParts_total_finrank_eq
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    Module.finrank K ↥(NormalForm.Assembly.threewiseRow0Part A0 A1 A2 A3) +
          Module.finrank K ↥(NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3) +
        Module.finrank K ↥(NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3) +
      Module.finrank K ↥(NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3) =
        3 * Module.finrank K ↥(NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3) := by
  let T0 : Submodule K E := NormalForm.Assembly.threewiseBlock0 A1 A2 A3
  let T1 : Submodule K E := NormalForm.Assembly.threewiseBlock1 A0 A2 A3
  let T2 : Submodule K E := NormalForm.Assembly.threewiseBlock2 A0 A1 A3
  let T3 : Submodule K E := NormalForm.Assembly.threewiseBlock3 A0 A1 A2
  have hrows := NormalForm.Assembly.threewiseRowParts_finrank_eq
    (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  have hremoved := NormalForm.Assembly.threewiseRemovedSup_finrank_eq
    (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  change
    Module.finrank K ↥(T1 ⊔ (T2 ⊔ T3)) +
            Module.finrank K ↥(T0 ⊔ (T2 ⊔ T3)) +
          Module.finrank K ↥(T0 ⊔ (T1 ⊔ T3)) +
        Module.finrank K ↥(T0 ⊔ (T1 ⊔ T2)) =
      3 * Module.finrank K ↥(T0 ⊔ (T1 ⊔ (T2 ⊔ T3)))
  change Module.finrank K ↥(T0 ⊔ (T1 ⊔ (T2 ⊔ T3))) =
      Module.finrank K T0 + Module.finrank K T1 + Module.finrank K T2 +
        Module.finrank K T3 at hremoved
  change
      Module.finrank K ↥(T1 ⊔ (T2 ⊔ T3)) =
          Module.finrank K T1 + Module.finrank K T2 + Module.finrank K T3 ∧
        Module.finrank K ↥(T0 ⊔ (T2 ⊔ T3)) =
            Module.finrank K T0 + Module.finrank K T2 + Module.finrank K T3 ∧
          Module.finrank K ↥(T0 ⊔ (T1 ⊔ T3)) =
              Module.finrank K T0 + Module.finrank K T1 + Module.finrank K T3 ∧
            Module.finrank K ↥(T0 ⊔ (T1 ⊔ T2)) =
                Module.finrank K T0 + Module.finrank K T1 + Module.finrank K T2
    at hrows
  omega

/--
If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥`, the intersection of `threewiseRemovedSup` with each row is the sum
of the three blocks contained in that row.
-/
theorem NormalForm.Assembly.threewiseRemovedSup_inf_rows_eq
    {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3 ⊓ A0 =
        NormalForm.Assembly.threewiseRow0Part A0 A1 A2 A3 ∧
      NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3 ⊓ A1 =
        NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3 ∧
      NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3 ⊓ A2 =
        NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3 ∧
      NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3 ⊓ A3 =
        NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3 := by
  let T0 := NormalForm.Assembly.threewiseBlock0 A1 A2 A3
  let T1 := NormalForm.Assembly.threewiseBlock1 A0 A2 A3
  let T2 := NormalForm.Assembly.threewiseBlock2 A0 A1 A3
  let T3 := NormalForm.Assembly.threewiseBlock3 A0 A1 A2
  have hdis :=
    NormalForm.Assembly.threewiseBlocks_disjoint_omitted_of_fourfold_eq_bot
      (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  have hle := NormalForm.Assembly.threewiseRowParts_le_rows A0 A1 A2 A3
  constructor
  · have h :=
      submodule_sup_inf_eq_right_of_disjoint_left
        (A := A0) (T := T0) (R := NormalForm.Assembly.threewiseRow0Part A0 A1 A2 A3)
        (by simpa [T0] using hdis.1) hle.1
    simpa [NormalForm.Assembly.threewiseRemovedSup, NormalForm.Assembly.threewiseRow0Part,
      T0, T1, T2, T3] using h
  constructor
  · have hN :
        NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3 =
          T1 ⊔ NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3 := by
      dsimp [NormalForm.Assembly.threewiseRemovedSup, NormalForm.Assembly.threewiseRow1Part,
        T0, T1, T2, T3]
      ac_rfl
    have h :=
      submodule_sup_inf_eq_right_of_disjoint_left
        (A := A1) (T := T1) (R := NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3)
        (by simpa [T1] using hdis.2.1) hle.2.1
    rw [hN]
    exact h
  constructor
  · have hN :
        NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3 =
          T2 ⊔ NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3 := by
      dsimp [NormalForm.Assembly.threewiseRemovedSup, NormalForm.Assembly.threewiseRow2Part,
        T0, T1, T2, T3]
      ac_rfl
    have h :=
      submodule_sup_inf_eq_right_of_disjoint_left
        (A := A2) (T := T2) (R := NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3)
        (by simpa [T2] using hdis.2.2.1) hle.2.2.1
    rw [hN]
    exact h
  · have hN :
        NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3 =
          T3 ⊔ NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3 := by
      dsimp [NormalForm.Assembly.threewiseRemovedSup, NormalForm.Assembly.threewiseRow3Part,
        T0, T1, T2, T3]
      ac_rfl
    have h :=
      submodule_sup_inf_eq_right_of_disjoint_left
        (A := A3) (T := T3) (R := NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3)
        (by simpa [T3] using hdis.2.2.2) hle.2.2.2
    rw [hN]
    exact h

/--
If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥` and `N = threewiseRemovedSup`, then for each row `As`, the dimension
of its image modulo `N` plus the dimension of its row part equals `dim As`.
-/
theorem NormalForm.Assembly.threewiseRemovedSup_quotient_finrank_splits
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    let N : Submodule K E := NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3
    Module.finrank K ↥(A0.map N.mkQ) +
        Module.finrank K ↥(NormalForm.Assembly.threewiseRow0Part A0 A1 A2 A3) =
      Module.finrank K ↥A0 ∧
      Module.finrank K ↥(A1.map N.mkQ) +
          Module.finrank K ↥(NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3) =
        Module.finrank K ↥A1 ∧
      Module.finrank K ↥(A2.map N.mkQ) +
          Module.finrank K ↥(NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3) =
        Module.finrank K ↥A2 ∧
      Module.finrank K ↥(A3.map N.mkQ) +
          Module.finrank K ↥(NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3) =
        Module.finrank K ↥A3 := by
  let N : Submodule K E := NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3
  dsimp only
  have hinf := NormalForm.Assembly.threewiseRemovedSup_inf_rows_eq
    (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  have h0 := NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W := A0) (N := N)
  have hker0 :
      Module.finrank K ↥(N.comap A0.subtype) =
        Module.finrank K ↥(NormalForm.Assembly.threewiseRow0Part A0 A1 A2 A3) := by
    rw [finrank_comap_subtype_eq_inf]
    simpa [N] using congrArg (fun S : Submodule K E => Module.finrank K ↥S) hinf.1
  have h1 := NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W := A1) (N := N)
  have hker1 :
      Module.finrank K ↥(N.comap A1.subtype) =
        Module.finrank K ↥(NormalForm.Assembly.threewiseRow1Part A0 A1 A2 A3) := by
    rw [finrank_comap_subtype_eq_inf]
    simpa [N] using congrArg (fun S : Submodule K E => Module.finrank K ↥S) hinf.2.1
  have h2 := NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W := A2) (N := N)
  have hker2 :
      Module.finrank K ↥(N.comap A2.subtype) =
        Module.finrank K ↥(NormalForm.Assembly.threewiseRow2Part A0 A1 A2 A3) := by
    rw [finrank_comap_subtype_eq_inf]
    simpa [N] using congrArg (fun S : Submodule K E => Module.finrank K ↥S) hinf.2.2.1
  have h3 := NormalForm.PullbackBasis.finrank_quotientImage_add_kernelPart_eq
    (W := A3) (N := N)
  have hker3 :
      Module.finrank K ↥(N.comap A3.subtype) =
        Module.finrank K ↥(NormalForm.Assembly.threewiseRow3Part A0 A1 A2 A3) := by
    rw [finrank_comap_subtype_eq_inf]
    simpa [N] using congrArg (fun S : Submodule K E => Module.finrank K ↥S) hinf.2.2.2
  rw [hker0] at h0
  rw [hker1] at h1
  rw [hker2] at h2
  rw [hker3] at h3
  exact ⟨h0, h1, h2, h3⟩

/--
If each row lies in the sum of the other three, the same holds for their images modulo
`threewiseRemovedSup`.
-/
theorem NormalForm.Assembly.threewiseRemovedSup_quotient_noFresh
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    {A0 A1 A2 A3 : Submodule K E}
    (h0 : A0 ≤ A1 ⊔ A2 ⊔ A3)
    (h1 : A1 ≤ A0 ⊔ A2 ⊔ A3)
    (h2 : A2 ≤ A0 ⊔ A1 ⊔ A3)
    (h3 : A3 ≤ A0 ⊔ A1 ⊔ A2) :
    let N : Submodule K E := NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3
    A0.map N.mkQ ≤ A1.map N.mkQ ⊔ A2.map N.mkQ ⊔ A3.map N.mkQ ∧
      A1.map N.mkQ ≤ A0.map N.mkQ ⊔ A2.map N.mkQ ⊔ A3.map N.mkQ ∧
        A2.map N.mkQ ≤ A0.map N.mkQ ⊔ A1.map N.mkQ ⊔ A3.map N.mkQ ∧
          A3.map N.mkQ ≤ A0.map N.mkQ ⊔ A1.map N.mkQ ⊔ A2.map N.mkQ := by
  dsimp only
  exact ⟨
    submodule_map_mkQ_le_triple_sup_of_le_triple_sup h0,
    submodule_map_mkQ_le_triple_sup_of_le_triple_sup h1,
    submodule_map_mkQ_le_triple_sup_of_le_triple_sup h2,
    submodule_map_mkQ_le_triple_sup_of_le_triple_sup h3⟩

/--
If `A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥` and `N = threewiseRemovedSup`, the dimensions of the four rows modulo
`N`, plus `3 · dim N`, add up to `dim A0 + dim A1 + dim A2 + dim A3`.
-/
theorem NormalForm.Assembly.threewiseRemovedSup_quotient_total_finrank_eq
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hfour : A0 ⊓ A1 ⊓ A2 ⊓ A3 = ⊥) :
    let N : Submodule K E := NormalForm.Assembly.threewiseRemovedSup A0 A1 A2 A3
    Module.finrank K ↥(A0.map N.mkQ) +
            Module.finrank K ↥(A1.map N.mkQ) +
          Module.finrank K ↥(A2.map N.mkQ) +
        Module.finrank K ↥(A3.map N.mkQ) +
      3 * Module.finrank K ↥N =
        Module.finrank K ↥A0 + Module.finrank K ↥A1 +
          Module.finrank K ↥A2 + Module.finrank K ↥A3 := by
  dsimp only
  have hsplits := NormalForm.Assembly.threewiseRemovedSup_quotient_finrank_splits
    (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  have hparts := NormalForm.Assembly.threewiseRowParts_total_finrank_eq
    (K := K) (E := E) (A0 := A0) (A1 := A1) (A2 := A2) (A3 := A3) hfour
  omega


end

end Grassmann.Pseudorandom
