import Hardness.FourToOne.AppendixA.HypergraphCore
import Hardness.FourToOne.AppendixA.HypergraphWire

/-!
# Arithmetic vertex tests for the Appendix A hypergraph

The hypergraph `H` of Appendix A of TR26-179 is output on vertex numbers `hVertexNumbering`. This
file defines predicates on such numbers that read the mixed-radix digits of a code, proves that
each is polynomial-time in the input (`FPPred`, `UnaryFn`), and proves that each agrees with its
set-level counterpart: `inLayerAccept` with `InLayer`, `subsetAccept` with `S ⊆ Rᵢ`,
`vertexAccept` with `IsHVertex`.

The lemmas take the alphabet sizes and the coordinate count as parameters. In the reduction they
are fixed by the number of colours and the repetition parameter (`ℓ = 2c²`, alphabets `7^u` and
`2^u`), so every test is a conjunction or sum over a fixed number of digits, even
though the vertex counts vary with the input.
-/

noncomputable section

namespace Hardness.FourToOne.HypergraphEncoder

open RepeatedEncoder
open scoped BigOperators

theorem inLayerAccept_iff (p q ℓ layer : ℕ) (code : Fin ((p + q) ^ (ℓ - 1))) :
    inLayerAccept p q (ℓ - 1) layer code ↔
      AppendixA.Layered.InLayer ℓ layer
        ((Numbering.sumVecEquiv p q (ℓ - 1)).symm code) := by
  unfold inLayerAccept AppendixA.Layered.InLayer
  apply forall_congr'
  intro k
  by_cases h : k.val + 1 < layer
  · simp only [if_pos h]
    exact (Numbering.sumVecEquiv_symm_isRight p q (ℓ - 1) code k).symm
  · simp only [if_neg h]
    exact (Numbering.sumVecEquiv_symm_isLeft p q (ℓ - 1) code k).symm

theorem subsetBit_iff (a b d : ℕ) (s : Finset (Fin d → Fin a ⊕ Fin b))
    (t : Fin ((a + b) ^ d)) :
    digit 2 (Numbering.sumVecFinsetEquiv a b d s) t = 1 ↔
      (Numbering.sumVecEquiv a b d).symm t ∈ s := by
  simpa only [Equiv.apply_symm_apply, digit, TableFill.digit] using
    (Numbering.sumVecFinsetEquiv_mem_iff a b d s
      ((Numbering.sumVecEquiv a b d).symm t)).symm

theorem subsetSize_eq (a b d : ℕ) (s : Finset (Fin d → Fin a ⊕ Fin b)) :
    subsetSize a b d (Numbering.sumVecFinsetEquiv a b d s) = s.card := by
  unfold subsetSize digit
  rw [Fin.sum_univ_eq_sum_range
    (fun t => (Numbering.sumVecFinsetEquiv a b d s : ℕ) / 2 ^ t % 2) ((a + b) ^ d)]
  exact (Numbering.card_eq_sum_digit a b d s).symm

theorem layerSize_eq (a b ℓ layer : ℕ) :
    layerSize a b (ℓ - 1) layer =
      (AppendixA.Layered.layerLabels (Fin a) (Fin b) ℓ layer).card := by
  classical
  unfold layerSize AppendixA.Layered.layerLabels
  simp_rw [inLayerAccept_iff]
  rw [Equiv.sum_comp (Numbering.sumVecEquiv a b (ℓ - 1)).symm
    (fun v => if AppendixA.Layered.InLayer ℓ layer v then 1 else 0)]
  simp

theorem subsetAccept_iff (a b ℓ layer : ℕ)
    (s : Finset (Fin (ℓ - 1) → Fin a ⊕ Fin b)) :
    subsetAccept a b (ℓ - 1) layer (Numbering.sumVecFinsetEquiv a b (ℓ - 1) s) ↔
      s ⊆ AppendixA.Layered.layerLabels (Fin a) (Fin b) ℓ layer := by
  classical
  unfold subsetAccept
  simp only [subsetBit_iff, inLayerAccept_iff]
  constructor
  · intro h σ hσ
    have ht := h (Numbering.sumVecEquiv a b (ℓ - 1) σ)
    simp only [Equiv.symm_apply_apply] at ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht hσ⟩
  · intro h t ht
    exact (Finset.mem_filter.mp (h ht)).2

theorem layerField_numbering (p q a b ℓ : ℕ)
    (x : AppendixA.Layered.HVertex (Fin p) (Fin q) (Fin a) (Fin b) ℓ) :
    layerField p q a b ℓ (AppendixA.hVertexNumbering p q a b ℓ x) = x.layer := by
  have h := AppendixA.hVertexNumbering_symm_layer p q a b ℓ
    (AppendixA.hVertexNumbering p q a b ℓ x)
  simp only [Equiv.symm_apply_apply] at h
  exact congrArg (· + 1) h.symm

theorem vectorField_numbering (p q a b ℓ : ℕ)
    (x : AppendixA.Layered.HVertex (Fin p) (Fin q) (Fin a) (Fin b) ℓ) :
    vectorField p q a b ℓ (AppendixA.hVertexNumbering p q a b ℓ x) =
      (Numbering.sumVecEquiv p q (ℓ - 1) x.2.1 : ℕ) := by
  have h := AppendixA.hVertexNumbering_symm_vec p q a b ℓ
    (AppendixA.hVertexNumbering p q a b ℓ x)
  simpa only [vectorField, Equiv.symm_apply_apply] using h.symm

theorem subsetField_numbering (p q a b ℓ : ℕ)
    (x : AppendixA.Layered.HVertex (Fin p) (Fin q) (Fin a) (Fin b) ℓ) :
    subsetField p q a b ℓ (AppendixA.hVertexNumbering p q a b ℓ x) =
      (Numbering.sumVecFinsetEquiv a b (ℓ - 1) x.2.2 : ℕ) := by
  have h := AppendixA.hVertexNumbering_symm_subset p q a b ℓ
    (AppendixA.hVertexNumbering p q a b ℓ x)
  simpa only [subsetField, Equiv.symm_apply_apply] using h.symm

/-- On the code of a vertex, `vertexAccept` holds exactly when the vertex satisfies
`IsHVertex c ℓ`. -/
theorem vertexAccept_iff (c p q a b ℓ : ℕ)
    (x : AppendixA.Layered.HVertex (Fin p) (Fin q) (Fin a) (Fin b) ℓ) :
    vertexAccept c a b ℓ p q (AppendixA.hVertexNumbering p q a b ℓ x) ↔
      AppendixA.Layered.IsHVertex c ℓ x := by
  simp only [vertexAccept, layerField_numbering, vectorField_numbering, subsetField_numbering,
    inLayerAccept_iff, Equiv.symm_apply_apply, subsetAccept_iff, subsetSize_eq, layerSize_eq]
  rfl

end Hardness.FourToOne.HypergraphEncoder
