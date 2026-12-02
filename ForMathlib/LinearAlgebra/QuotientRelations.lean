import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Relations supported on a finite subfamily

If the complementary vectors are independent modulo the span of a
subfamily, every relation is the extension by zero of a relation on
that subfamily.
-/

namespace ForMathlib

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype ι]

/-- The sum over a subfamily agrees with the full linear combination when
the remaining coefficients vanish. -/
theorem linearCombination_subtype_eq_of_zero_outside
    (v : ι → V) (s : Finset ι) (c : ι → K) (hc : ∀ i, i ∉ s → c i = 0) :
    Fintype.linearCombination K (fun i : s => v i.1) (fun i => c i.1) =
      Fintype.linearCombination K v c := by
  classical
  simp only [Fintype.linearCombination_apply]
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => c i • v i)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hc i hi, zero_smul]

/-- Independence in the quotient by the subfamily span forces every
relation coefficient outside that subfamily to vanish. -/
theorem linearCombination_eq_zero_supported_on_of_quotient_independent
    (v : ι → V) (s : Finset ι)
    (h : LinearIndependent K (fun i : {i // i ∉ s} =>
      (Submodule.span K (Set.range fun j : s => v j.1)).mkQ (v i.1)))
    (c : ι → K) (hc : Fintype.linearCombination K v c = 0) :
    ∀ i, i ∉ s → c i = 0 := by
  classical
  let S := Submodule.span K (Set.range fun j : s => v j.1)
  let Q := S.mkQ
  have hfull : (∑ i, c i • Q (v i)) = 0 := by
    have he := congrArg Q hc
    simpa only [Fintype.linearCombination_apply, map_sum, map_smul, map_zero] using he
  have hcompl : (∑ i : {i // i ∉ s}, c i.1 • Q (v i.1)) = 0 := by
    rw [← Finset.sum_subtype (Finset.univ \ s) (fun i => by simp) (fun i => c i • Q (v i))]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans hfull
    have himem : i ∈ s := by simpa using hi
    have hv : v i ∈ S := Submodule.subset_span ⟨⟨i, himem⟩, rfl⟩
    have hzero : Q (v i) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hv
    rw [hzero, smul_zero]
  intro i hi
  exact Fintype.linearIndependent_iff.mp h (fun j => c j.1) hcompl ⟨i, hi⟩

/-- Restriction gives a linear equivalence between the full relation space
and the relation space of the subfamily. -/
noncomputable def linearCombinationKerEquivSubtypeOfQuotientIndependent
    (v : ι → V) (s : Finset ι)
    (h : LinearIndependent K (fun i : {i // i ∉ s} =>
      (Submodule.span K (Set.range fun j : s => v j.1)).mkQ (v i.1))) :
    LinearMap.ker (Fintype.linearCombination K v) ≃ₗ[K]
      LinearMap.ker (Fintype.linearCombination K (fun i : s => v i.1)) := by
  classical
  let restrict : LinearMap.ker (Fintype.linearCombination K v) →ₗ[K]
      LinearMap.ker (Fintype.linearCombination K (fun i : s => v i.1)) :=
    { toFun := fun c => ⟨fun i => c.1 i.1, by
        change Fintype.linearCombination K (fun i : s => v i.1) (fun i => c.1 i.1) = 0
        rw [linearCombination_subtype_eq_of_zero_outside v s c.1
          (linearCombination_eq_zero_supported_on_of_quotient_independent v s h c.1 c.2)]
        exact c.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  apply LinearEquiv.ofBijective restrict
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · have he := congrArg (fun d : LinearMap.ker
          (Fintype.linearCombination K (fun j : s => v j.1)) => d.1 ⟨i, hi⟩) hc
      exact he
    · exact linearCombination_eq_zero_supported_on_of_quotient_independent v s h c.1 c.2 i hi
  · intro c
    let extend : ι → K := fun i => if hi : i ∈ s then c.1 ⟨i, hi⟩ else 0
    have houtside (i) (hi : i ∉ s) : extend i = 0 := by simp [extend, hi]
    have hinside (i : s) : extend i.1 = c.1 i := by simp [extend, i.2]
    have hlin : Fintype.linearCombination K v extend = 0 := by
      rw [← linearCombination_subtype_eq_of_zero_outside v s extend houtside,
        funext hinside]
      exact c.2
    exact ⟨⟨extend, hlin⟩, Subtype.ext (funext hinside)⟩

end ForMathlib
