import PCP.BenSassonSudan.Recursive.DirectSum
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Structured row and column domains

The set geometry of Proposition 6.6 of the full version of Ben-Sasson–Sudan, with
`q = Z_{L0}` the linearized vanishing polynomial of `L0`. The bivariate domain of the recursive
verifier is the union of the rows `L_β × {q(β)}`, `β ∈ L₁` (`structuredRowUnion`); the proof
oracle supplies values on this union minus the graph of `q` over `L0 ⊔ L1`
(`structuredPartialDomain`), since on the graph the values are those of the input word. This
file proves that the row at height `q(β)` is `L_β` and that every column over `α ∈ L₀''` is
`q(L₁)`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- The row space `L_β = L₀'' + ⟨β⟩` of the paper, where `β` is replaced by the fixed direction
`extra` when `β ∈ L₀''`. -/
noncomputable def structuredRowSpace {F : Type*} [Field F]
    (L00 : AddSubgroup F) (extra : F) {L1 : AddSubgroup F}
    (β : L1) : AddSubgroup F := by
  classical
  exact L00 ⊔ AddSubgroup.closure
    ({if (β : F) ∈ L00 then extra else (β : F)} : Set F)

/-- The affine coset `L₀ + β`. -/
def additiveAffineCoset {F : Type*} [Field F]
    (L0 : AddSubgroup F) (β : F) : Set F :=
  {x | ∃ a : L0, (a : F) + β = x}

/-- The union over `β ∈ L₁` of the rows `L_β × {q(β)}`, with `q = Z_{L0}`. -/
def structuredRowUnion {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] : Set (F × F) :=
  {p | ∃ β : L1,
      p.1 ∈ structuredRowSpace L00 extra β ∧
        p.2 = (additiveVanishingPolynomial L0).eval (β : F)}

/-- The graph of `q = Z_{L0}` over the cosets `L₀ + β`, `β ∈ L₁`: the pairs `(x, q(β))` with
`x ∈ L₀ + β`. -/
def structuredTransversalDomain {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0] : Set (F × F) :=
  {p | ∃ β : L1,
      p.1 ∈ additiveAffineCoset L0 (β : F) ∧
        p.2 = (additiveVanishingPolynomial L0).eval (β : F)}

/-- The domain on which the proof oracle gives values: the row union minus the graph of `q`. -/
def structuredPartialDomain {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] : Set (F × F) :=
  structuredRowUnion L0 L1 L00 extra \ structuredTransversalDomain L0 L1

/-- The row of `D` at height `y`: the `x` with `(x, y) ∈ D`. -/
def bivariateRowSection {F : Type*} (D : Set (F × F)) (y : F) : Set F :=
  {x | (x, y) ∈ D}

/-- The column of `D` over `x`: the `y` with `(x, y) ∈ D`. -/
def bivariateColumnSection {F : Type*} (D : Set (F × F)) (x : F) : Set F :=
  {y | (x, y) ∈ D}

theorem additiveAffineCoset_mem_structuredRowSpace
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (a : L0) (β : L1) :
    (a : F) + (β : F) ∈ structuredRowSpace L00 extra β := by
  by_cases hβ : (β : F) ∈ L00
  · simp only [structuredRowSpace, ite_eq_left hβ]
    exact AddSubgroup.mem_sup_left (L00.add_mem (hL0 a.property) hβ)
  · simp only [structuredRowSpace, ite_eq_right hβ]
    apply (L00 ⊔ AddSubgroup.closure ({(β : F)} : Set F)).add_mem
    · exact AddSubgroup.mem_sup_left (hL0 a.property)
    · exact AddSubgroup.mem_sup_right
        (AddSubgroup.subset_closure (by simp))

theorem structuredTransversalDomain_subset_rowUnion
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) :
    structuredTransversalDomain L0 L1 ⊆
      structuredRowUnion L0 L1 L00 extra := by
  rintro p ⟨β, ⟨a, ha⟩, hp⟩
  refine ⟨β, ?_, hp⟩
  rw [← ha]
  exact additiveAffineCoset_mem_structuredRowSpace L0 L1 L00 extra hL0 a β

/-- Adding the removed graph back recovers the full row union. -/
theorem structuredPartialDomain_union_transversal_eq_rowUnion
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) :
    structuredPartialDomain L0 L1 L00 extra ∪
        structuredTransversalDomain L0 L1 =
      structuredRowUnion L0 L1 L00 extra := by
  have hsub := structuredTransversalDomain_subset_rowUnion L0 L1 L00 extra hL0
  ext p
  constructor
  · intro hp
    rcases hp with hp | hp
    · exact hp.1
    · exact hsub hp
  · intro hp
    by_cases htp : p ∈ structuredTransversalDomain L0 L1
    · exact Or.inr htp
    · exact Or.inl ⟨hp, htp⟩

/-- When `L0 ⊓ L1 = ⊥`, the row of the row union at height `q(β)` is exactly the row space `L_β`. -/
theorem bivariateRowSection_structuredRowUnion_eq_structuredRowSpace
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hdisj : L0 ⊓ L1 = ⊥) (β : L1) :
    bivariateRowSection (structuredRowUnion L0 L1 L00 extra)
        ((additiveVanishingPolynomial L0).eval (β : F)) =
      (structuredRowSpace L00 extra β : Set F) := by
  ext x
  constructor
  · intro hx
    change (x, (additiveVanishingPolynomial L0).eval (β : F)) ∈
      structuredRowUnion L0 L1 L00 extra at hx
    have hx' : ∃ γ : L1, x ∈ structuredRowSpace L00 extra γ ∧
        (additiveVanishingPolynomial L0).eval (β : F) =
          (additiveVanishingPolynomial L0).eval (γ : F) := by
      simpa [structuredRowUnion] using hx
    rcases hx' with ⟨γ, hxγ, hγ⟩
    have hγβ : γ = β :=
      additiveVanishingPolynomial_eval_injective_of_inf_eq_bot L0 L1 hdisj hγ.symm
    simpa [hγβ] using hxγ
  · intro hx
    change (x, (additiveVanishingPolynomial L0).eval (β : F)) ∈
      structuredRowUnion L0 L1 L00 extra
    simpa [structuredRowUnion] using
      (show ∃ γ : L1, x ∈ structuredRowSpace L00 extra γ ∧
        (additiveVanishingPolynomial L0).eval (β : F) =
          (additiveVanishingPolynomial L0).eval (γ : F) from ⟨β, hx, rfl⟩)

/-- For every `α ∈ L₀''`, the column of the row union over `α` is the image `q(L₁)`. -/
theorem bivariateColumnSection_structuredRowUnion_eq_range
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (α : L00) :
    bivariateColumnSection (structuredRowUnion L0 L1 L00 extra) (α : F) =
      Set.range (fun β : L1 =>
        (additiveVanishingPolynomial L0).eval (β : F)) := by
  ext y
  constructor
  · intro hy
    change ((α : F), y) ∈ structuredRowUnion L0 L1 L00 extra at hy
    change ∃ β : L1, (α : F) ∈ structuredRowSpace L00 extra β ∧
      y = (additiveVanishingPolynomial L0).eval (β : F) at hy
    rcases hy with ⟨β, hα, hβ⟩
    exact ⟨β, hβ.symm⟩
  · rintro ⟨β, rfl⟩
    change ((α : F), (additiveVanishingPolynomial L0).eval (β : F)) ∈
      structuredRowUnion L0 L1 L00 extra
    change ∃ γ : L1, (α : F) ∈ structuredRowSpace L00 extra γ ∧
      (additiveVanishingPolynomial L0).eval (β : F) =
        (additiveVanishingPolynomial L0).eval (γ : F)
    refine ⟨β, ?_, rfl⟩
    exact AddSubgroup.mem_sup_left α.property

end

end
end PCP.BenSassonSudan
