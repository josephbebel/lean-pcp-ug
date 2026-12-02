import Grassmann.Pseudorandom.Fourier.FrequencyRepresentation

/-!
# Fourier invariance under triangular frequency shears

Equation (29) adds linear combinations of already-present frequency blocks to
later blocks.  Such a triangular shear preserves the span of the complete
frequency tuple, so a basis-invariant function has the same Fourier
coefficient before and after the shear.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- Adding combinations of the first frequency block to the second block
preserves the span of the complete frequency tuple. -/
theorem span_range_sumElim_add_frequencyCombination
    {ι : Type u} {κ : Type v} {V : Type w}
    [Fintype ι] [Fintype κ] [AddCommGroup V] [Module F2 V]
    (core : ι → V) (tail : κ → V) (coeff : κ → ι → F2) :
    Submodule.span F2
        (Set.range (Sum.elim core
          (fun j => tail j + frequencyCombination core (coeff j)))) =
      Submodule.span F2 (Set.range (Sum.elim core tail)) := by
  classical
  let clean : ι ⊕ κ → V := Sum.elim core tail
  let sheared : ι ⊕ κ → V :=
    Sum.elim core (fun j => tail j + frequencyCombination core (coeff j))
  have hcoreClean (i : ι) :
      core i ∈ Submodule.span F2 (Set.range clean) :=
    Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hcoreSheared (i : ι) :
      core i ∈ Submodule.span F2 (Set.range sheared) :=
    Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hcombClean (j : κ) :
      frequencyCombination core (coeff j) ∈
        Submodule.span F2 (Set.range clean) := by
    have hcomb :
        frequencyCombination core (coeff j) ∈
          Submodule.span F2 (Set.range core) := by
      rw [← range_frequencyCombination]
      exact ⟨coeff j, rfl⟩
    exact Submodule.span_mono (by
      rintro x ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩) hcomb
  have hcombSheared (j : κ) :
      frequencyCombination core (coeff j) ∈
        Submodule.span F2 (Set.range sheared) := by
    have hcomb :
        frequencyCombination core (coeff j) ∈
          Submodule.span F2 (Set.range core) := by
      rw [← range_frequencyCombination]
      exact ⟨coeff j, rfl⟩
    exact Submodule.span_mono (by
      rintro x ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩) hcomb
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro x ⟨i, rfl⟩
    cases i with
    | inl i => exact hcoreClean i
    | inr j =>
        exact (Submodule.span F2 (Set.range clean)).add_mem
          (Submodule.subset_span ⟨Sum.inr j, rfl⟩) (hcombClean j)
  · apply Submodule.span_le.2
    rintro x ⟨i, rfl⟩
    cases i with
    | inl i => exact hcoreSheared i
    | inr j =>
        have hshift :
            tail j + frequencyCombination core (coeff j) ∈
              Submodule.span F2 (Set.range sheared) :=
          Submodule.subset_span ⟨Sum.inr j, rfl⟩
        have htail := (Submodule.span F2 (Set.range sheared)).sub_mem
          hshift (hcombSheared j)
        simp at htail
        exact htail

/-- A basis-invariant Fourier coefficient is unchanged by a triangular
frequency shear.  This is the exact algebraic operation used to clear the
omitted `sigma` terms in equation (29). -/
theorem fourierCoeff_sumElim_add_frequencyCombination
    {n : ℕ} {ι : Type u} {κ : Type v} {V : Type w}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin n) V → ℝ} (hF : BasisInvariant F)
    (e : Fin n ≃ ι ⊕ κ)
    (core : ι → V) (tail : κ → V) (coeff : κ → ι → F2) :
    fourierCoeff B F
        (fun i => Sum.elim core
          (fun j => tail j + frequencyCombination core (coeff j)) (e i)) =
      fourierCoeff B F (fun i => Sum.elim core tail (e i)) := by
  apply fourierCoeff_eq_of_span_eq B hF
  have range_comp (g : ι ⊕ κ → V) :
      Set.range (fun i => g (e i)) = Set.range g := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, by simp⟩
  rw [range_comp, range_comp]
  exact span_range_sumElim_add_frequencyCombination core tail coeff

/-- A translated frequency block can be moved from one factor into a
basis-invariant companion and then cleared.  This is the coupled change of
variables used in equation (29): the first factor loses its `sigma` shift,
while the induced triangular shift in the companion Fourier coefficient does
not change that coefficient. -/
theorem sum_tailTranslation_mul_fourierCoeff_eq
    {n : ℕ} {ι : Type u} {κ : Type v} {V : Type w}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin n) V → ℝ} (hF : BasisInvariant F)
    (e : Fin n ≃ ι ⊕ κ) (coeff : κ → ι → F2)
    (weight : (ι → V) → (κ → V) → ℝ) :
    (∑ core : ι → V, ∑ tail : κ → V,
        weight core
            (fun j => tail j + frequencyCombination core (coeff j)) *
          fourierCoeff B F (fun i => Sum.elim core tail (e i))) =
      ∑ core : ι → V, ∑ tail : κ → V,
        weight core tail *
          fourierCoeff B F (fun i => Sum.elim core tail (e i)) := by
  classical
  apply Finset.sum_congr rfl
  intro core _
  let shift : κ → V := fun j => frequencyCombination core (coeff j)
  let translate : (κ → V) ≃ (κ → V) := Equiv.addRight shift
  calc
    (∑ tail : κ → V,
        weight core (fun j => tail j + frequencyCombination core (coeff j)) *
          fourierCoeff B F (fun i => Sum.elim core tail (e i))) =
        ∑ tail : κ → V,
          weight core (translate tail) *
            fourierCoeff B F
              (fun i => Sum.elim core (translate.symm (translate tail)) (e i)) := by
      apply Finset.sum_congr rfl
      intro tail _
      change
        weight core (translate tail) *
            fourierCoeff B F (fun i => Sum.elim core tail (e i)) =
          weight core (translate tail) *
            fourierCoeff B F
              (fun i => Sum.elim core (translate.symm (translate tail)) (e i))
      rw [translate.symm_apply_apply]
    _ = ∑ tail : κ → V,
          weight core tail *
            fourierCoeff B F
              (fun i => Sum.elim core (translate.symm tail) (e i)) := by
      exact Equiv.sum_comp translate
        (fun tail : κ → V =>
          weight core tail *
            fourierCoeff B F
              (fun i => Sum.elim core (translate.symm tail) (e i)))
    _ = ∑ tail : κ → V,
          weight core tail *
            fourierCoeff B F (fun i => Sum.elim core tail (e i)) := by
      apply Finset.sum_congr rfl
      intro tail _
      have htranslate :
          translate.symm tail = fun j => tail j + frequencyCombination core (coeff j) := by
        ext j
        simp [translate, shift, ZModModule.neg_eq_self]
      rw [htranslate]
      rw [fourierCoeff_sumElim_add_frequencyCombination B hF e core tail coeff]

end Grassmann.Pseudorandom
