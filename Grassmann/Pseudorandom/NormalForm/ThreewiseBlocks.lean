import Grassmann.Pseudorandom.NormalForm.TripleQuotient
import Grassmann.Pseudorandom.FourCorrelation.Lemma52
import Grassmann.Pseudorandom.AppendixA.SpanFinrank
import Grassmann.Pseudorandom.AppendixA.A2.SevenBlockFamilyA1Only
import Grassmann.Pseudorandom.FinePartition.NormalForm
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# Three-wise intersection blocks

For four subspaces `A0, …, A3` (the rows: in the application the row spaces of `M₁, …, M₄`,
indexed from `0` as in `A : Fin 4 → FullRowRankMap …`), §5.1 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006),
removes the four three-wise intersections (the rows common to exactly three of the matrices).
This file defines them (`threewiseBlock0`, …, `threewiseBlock3`, where `threewiseBlock s` is the
intersection of the rows other than `s`), their sum `threewiseRemovedSup`, and for each row the
sum of the three blocks it contains (`threewiseRow0Part`, …, `threewiseRow3Part`). It also
proves the general lattice and quotient-dimension lemmas used with them.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module

noncomputable section

/-- The block common to rows `1,2,3`, hence omitted from row `0`. -/
def NormalForm.Assembly.threewiseBlock0 {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A1 A2 A3 : Submodule K E) : Submodule K E :=
  A1 ⊓ A2 ⊓ A3

/-- The block common to rows `0,2,3`, hence omitted from row `1`. -/
def NormalForm.Assembly.threewiseBlock1 {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A2 A3 : Submodule K E) : Submodule K E :=
  A0 ⊓ A2 ⊓ A3

/-- The block common to rows `0,1,3`, hence omitted from row `2`. -/
def NormalForm.Assembly.threewiseBlock2 {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A3 : Submodule K E) : Submodule K E :=
  A0 ⊓ A1 ⊓ A3

/-- The block common to rows `0,1,2`, hence omitted from row `3`. -/
def NormalForm.Assembly.threewiseBlock3 {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 : Submodule K E) : Submodule K E :=
  A0 ⊓ A1 ⊓ A2

/-- The sum of the four three-wise blocks, the subspace removed in §5.1. -/
def NormalForm.Assembly.threewiseRemovedSup {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E) : Submodule K E :=
  NormalForm.Assembly.threewiseBlock0 A1 A2 A3 ⊔
    (NormalForm.Assembly.threewiseBlock1 A0 A2 A3 ⊔
      (NormalForm.Assembly.threewiseBlock2 A0 A1 A3 ⊔
        NormalForm.Assembly.threewiseBlock3 A0 A1 A2))

/-- The sum of the three-wise blocks contained in row `0`: all blocks except
`threewiseBlock0`. -/
def NormalForm.Assembly.threewiseRow0Part {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E) : Submodule K E :=
  NormalForm.Assembly.threewiseBlock1 A0 A2 A3 ⊔
    (NormalForm.Assembly.threewiseBlock2 A0 A1 A3 ⊔
      NormalForm.Assembly.threewiseBlock3 A0 A1 A2)

/-- The sum of the three-wise blocks contained in row `1`: all blocks except
`threewiseBlock1`. -/
def NormalForm.Assembly.threewiseRow1Part {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E) : Submodule K E :=
  NormalForm.Assembly.threewiseBlock0 A1 A2 A3 ⊔
    (NormalForm.Assembly.threewiseBlock2 A0 A1 A3 ⊔
      NormalForm.Assembly.threewiseBlock3 A0 A1 A2)

/-- The sum of the three-wise blocks contained in row `2`: all blocks except
`threewiseBlock2`. -/
def NormalForm.Assembly.threewiseRow2Part {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E) : Submodule K E :=
  NormalForm.Assembly.threewiseBlock0 A1 A2 A3 ⊔
    (NormalForm.Assembly.threewiseBlock1 A0 A2 A3 ⊔
      NormalForm.Assembly.threewiseBlock3 A0 A1 A2)

/-- The sum of the three-wise blocks contained in row `3`: all blocks except
`threewiseBlock3`. -/
def NormalForm.Assembly.threewiseRow3Part {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (A0 A1 A2 A3 : Submodule K E) : Submodule K E :=
  NormalForm.Assembly.threewiseBlock0 A1 A2 A3 ⊔
    (NormalForm.Assembly.threewiseBlock1 A0 A2 A3 ⊔
      NormalForm.Assembly.threewiseBlock2 A0 A1 A3)

/--
If `T` is disjoint from `A` and `R ≤ A`, then `(T ⊔ R) ⊓ A = R`.
-/
theorem submodule_sup_inf_eq_right_of_disjoint_left {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    {A T R : Submodule K E} (hdis : Disjoint A T) (hR : R ≤ A) :
    (T ⊔ R) ⊓ A = R := by
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_sup.mp hx.1 with ⟨t, ht, r, hr, hxr⟩
    have hrA : r ∈ A := hR hr
    have htA : t ∈ A := by
      have hxA : x ∈ A := hx.2
      rw [← hxr] at hxA
      have hsub : t + r - r ∈ A := A.sub_mem hxA hrA
      simpa using hsub
    have htBot : t ∈ (⊥ : Submodule K E) := by
      rw [Submodule.disjoint_def] at hdis
      exact hdis t htA ht
    have ht0 : t = 0 := by
      simpa using htBot
    have hx_eq_r : x = r := by
      rw [← hxr, ht0, zero_add]
    rw [hx_eq_r]
    exact hr
  · intro x hxR
    exact ⟨(show R ≤ T ⊔ R from le_sup_right) hxR, hR hxR⟩

/--
If four subspaces span the ambient space, then their images span the quotient
by any subspace.
-/
theorem submodule_four_sup_map_mkQ_eq_top_of_sup_eq_top {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    {A0 A1 A2 A3 N : Submodule K E}
    (hsup : (((A0 ⊔ A1) ⊔ A2) ⊔ A3) = ⊤) :
    (((A0.map N.mkQ ⊔ A1.map N.mkQ) ⊔ A2.map N.mkQ) ⊔ A3.map N.mkQ) = ⊤ := by
  calc
    (((A0.map N.mkQ ⊔ A1.map N.mkQ) ⊔ A2.map N.mkQ) ⊔ A3.map N.mkQ) =
        (((A0 ⊔ A1) ⊔ A2) ⊔ A3).map N.mkQ := by
      rw [Submodule.map_sup, Submodule.map_sup, Submodule.map_sup]
    _ = ⊤ := by
      rw [hsup, Submodule.map_top, N.range_mkQ]

/-- The dimension of a quotient plus the dimension of the subspace quotiented out is the
dimension of the ambient space. -/
theorem submodule_quotient_finrank_add_finrank_eq {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (N : Submodule K E) :
    Module.finrank K (E ⧸ N) + Module.finrank K N = Module.finrank K E := by
  have h := LinearMap.finrank_range_add_finrank_ker N.mkQ
  rw [N.range_mkQ, Submodule.ker_mkQ] at h
  simpa using h

/--
If four subspaces span the ambient space and every rowspace lies in the span
of the other three, then each other-three span is already the whole ambient.
-/
theorem submodule_otherThree_sup_eq_top_of_four_sup_eq_top_of_forall_le
    {K E : Type*} [Ring K] [AddCommGroup E] [Module K E]
    {A0 A1 A2 A3 : Submodule K E}
    (hsup : (((A0 ⊔ A1) ⊔ A2) ⊔ A3) = ⊤)
    (h0 : A0 ≤ A1 ⊔ A2 ⊔ A3)
    (h1 : A1 ≤ A0 ⊔ A2 ⊔ A3)
    (h2 : A2 ≤ A0 ⊔ A1 ⊔ A3)
    (h3 : A3 ≤ A0 ⊔ A1 ⊔ A2) :
    ((A1 ⊔ A2) ⊔ A3 = ⊤) ∧
      ((A0 ⊔ A2) ⊔ A3 = ⊤) ∧
        ((A0 ⊔ A1) ⊔ A3 = ⊤) ∧
          ((A0 ⊔ A1) ⊔ A2 = ⊤) := by
  constructor
  · apply le_antisymm le_top
    have hle : (((A0 ⊔ A1) ⊔ A2) ⊔ A3) ≤ (A1 ⊔ A2) ⊔ A3 := by
      exact sup_le
        (sup_le
          (sup_le h0 (le_trans le_sup_left le_sup_left))
          (le_trans le_sup_right le_sup_left))
        le_sup_right
    rw [← hsup]
    exact hle
  constructor
  · apply le_antisymm le_top
    have hle : (((A0 ⊔ A1) ⊔ A2) ⊔ A3) ≤ (A0 ⊔ A2) ⊔ A3 := by
      exact sup_le
        (sup_le
          (sup_le (le_trans le_sup_left le_sup_left) h1)
          (le_trans le_sup_right le_sup_left))
        le_sup_right
    rw [← hsup]
    exact hle
  constructor
  · apply le_antisymm le_top
    have hle : (((A0 ⊔ A1) ⊔ A2) ⊔ A3) ≤ (A0 ⊔ A1) ⊔ A3 := by
      exact sup_le (sup_le le_sup_left h2) le_sup_right
    rw [← hsup]
    exact hle
  · apply le_antisymm le_top
    have hle : (((A0 ⊔ A1) ⊔ A2) ⊔ A3) ≤ (A0 ⊔ A1) ⊔ A2 := by
      exact sup_le (le_rfl : ((A0 ⊔ A1) ⊔ A2) ≤ (A0 ⊔ A1) ⊔ A2) h3
    rw [← hsup]
    exact hle


end

end Grassmann.Pseudorandom
