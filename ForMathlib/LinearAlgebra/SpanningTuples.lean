import ForMathlib.LinearAlgebra.IndependentRows

/-!
# Counting tuples with a prescribed span

Tuples spanning a submodule are equivalent to tuples in the submodule
spanning its whole space. This reduces the count to an independent-row
count in basis coordinates.
-/

namespace ForMathlib

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Regard a tuple with prescribed span as a spanning tuple in that submodule. -/
def spanningTuplesEquiv (M : Submodule K E) (ι : Type*) :
    {y : ι → E // Submodule.span K (Set.range y) = M} ≃
      {z : ι → M // Submodule.span K (Set.range z) = ⊤} where
  toFun y := by
    let z : ι → M := fun i => ⟨y.val i, by
      have hi := Submodule.subset_span (R := K) (Set.mem_range_self (f := y.val) i)
      rwa [y.property] at hi⟩
    refine ⟨z, ?_⟩
    apply Submodule.map_injective_of_injective M.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact y.property
  invFun z := by
    refine ⟨fun i => (z.val i : E), ?_⟩
    have h := congrArg (Submodule.map M.subtype) z.property
    rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K] [Finite E]

/-- The ordered independent-tuple product also holds for a tuple longer than
the dimension. In that case the factor indexed by the dimension is zero. -/
theorem natCard_independentTuples (r : ℕ) :
    Nat.card {v : Fin r → E // LinearIndependent K v} =
      ∏ i : Fin r, (Fintype.card K ^ Module.finrank K E - Fintype.card K ^ i.val) := by
  by_cases h : r ≤ Module.finrank K E
  · exact card_linearIndependent (K := K) (V := E) h
  · let _ : IsEmpty {v : Fin r → E // LinearIndependent K v} :=
      ⟨fun v => h (by simpa using v.property.fintype_card_le_finrank)⟩
    have hzero : (∏ i : Fin r, (Fintype.card K ^ Module.finrank K E -
        Fintype.card K ^ i.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨Module.finrank K E, by omega⟩ : Fin r))
        (Nat.sub_self _)
    rw [Nat.card_of_isEmpty, hzero]

/-- Count tuples of arbitrary length whose span is a prescribed submodule. -/
theorem natCard_spanningTuples (M : Submodule K E) (b : ℕ) :
    Nat.card {y : Fin b → E // Submodule.span K (Set.range y) = M} =
      ∏ i : Fin (Module.finrank K M), (Fintype.card K ^ b - Fintype.card K ^ i.val) := by
  let _ : Fintype M := Fintype.ofFinite M
  rw [Nat.card_congr (spanningTuplesEquiv M (Fin b)), card_spanning_tuples_top_eq]
  change Nat.card {v : Fin (Module.finrank K M) → Fin b → K // LinearIndependent K v} = _
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    natCard_independentTuples (K := K) (E := Fin b → K) (Module.finrank K M)

end ForMathlib
