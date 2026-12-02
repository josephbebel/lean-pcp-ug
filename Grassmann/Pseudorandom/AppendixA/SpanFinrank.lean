import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finrank of the span of a finite independent family

A linearly independent family is a basis of its span, and a finite linearly independent family
spans a submodule of finrank equal to the number of vectors. These facts are used to count
dimensions in the normal forms of Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

universe u v w

variable {R : Type u} {M : Type v} {ι : Type w}
variable [Ring R] [AddCommGroup M] [Module R M]

/-- A linearly independent family is a basis of its own span. -/
noncomputable def linearIndependentSpanBasis
    (v : ι → M) (hv : LinearIndependent R v) :
    Module.Basis ι R (Submodule.span R (Set.range v)) := by
  let S : Submodule R M := Submodule.span R (Set.range v)
  let spanFamily : ι → S := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hli : LinearIndependent R spanFamily := by
    apply LinearIndependent.of_comp S.subtype
    simpa [spanFamily, Function.comp_def] using hv
  have hspan : Submodule.span R (Set.range spanFamily) = ⊤ := by
    let spanSub : Submodule R S := Submodule.span R (Set.range spanFamily)
    change spanSub = ⊤
    have hmap : spanSub.map S.subtype = S := by
      calc
        spanSub.map S.subtype = Submodule.span R (Set.range v) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          constructor
          · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
            exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩
            exact ⟨spanFamily i, ⟨i, rfl⟩, rfl⟩
        _ = S := rfl
    apply le_antisymm le_top
    intro x hx
    have hxmap : (x : M) ∈ spanSub.map S.subtype := by
      rw [hmap]
      exact x.2
    rcases hxmap with ⟨y, hy, hxy⟩
    have hyx : y = x := Subtype.ext hxy
    simpa [spanSub, hyx] using hy
  exact Module.Basis.mk hli (by rw [hspan])

/--
The span of a linearly independent family is linearly equivalent to finitely
supported coefficient functions on the index type.
-/
def linearIndependentSpanFinsuppEquiv (v : ι → M) (hv : LinearIndependent R v) :
    Submodule.span R (Set.range v) ≃ₗ[R] (ι →₀ R) :=
  LinearEquiv.ofBijective hv.repr ⟨
    LinearMap.ker_eq_bot.mp hv.repr_ker,
    LinearMap.range_eq_top.mp hv.repr_range⟩

/-- A finite independent family has span dimension equal to its cardinality. -/
theorem finrank_span_of_linearIndependent [Fintype ι]
    [StrongRankCondition R]
    (v : ι → M) (hv : LinearIndependent R v) :
    Module.finrank R (Submodule.span R (Set.range v)) = Fintype.card ι := by
  calc
    Module.finrank R (Submodule.span R (Set.range v)) = Module.finrank R (ι →₀ R) :=
      (linearIndependentSpanFinsuppEquiv v hv).finrank_eq
    _ = Module.finrank R (ι → R) := by
      exact (Finsupp.linearEquivFunOnFinite R R ι).symm.finrank_eq.symm
    _ = Fintype.card ι := by
      exact Module.finrank_fintype_fun_eq_card R

end Grassmann.Pseudorandom
