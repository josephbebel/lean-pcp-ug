import Slice.LowDegreeTest.Lemma62.Claim65FamilyAgreement

/-!
# TR26-152 Observation 6.3: local errors on the set `S_i`

Completing the edge bit is a bijection from the restricted domain of an edge `(i, j)` onto the
set `S_i` of ambient points containing exactly one of `i, j`. Under this bijection the lift of a
local polynomial evaluates as the local polynomial, so the two error sets have the same
cardinality.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Observation 6.3 of TR26-152: the number of mismatches of a local polynomial `p` with the
edge restriction `f^{(i,j)}` equals the number of points of `S_i` (the ambient points containing
exactly one of `i, j`) where the lift `claim65_edgePolynomialLift` of `p` differs from `f`. -/
theorem observation63_edgeError_card_eq_mismatchError
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (i j : Fin (2 * n)) (hij : i ≠ j)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : GroupPolynomial (EdgeVariable n₁ n) G) :
    ((Finset.univ : Finset
        (BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) i j))).filter
      (fun q =>
        f (q.1,
            ⟨(edgeCompletion i j hij q.2.1 q.2.2).1, by
              calc
                _ = (n - 1) + 1 :=
                  (edgeCompletion i j hij q.2.1 q.2.2).2
                _ = n := by omega⟩) ≠
          GroupPolynomial.eval p (edgeCoordinate i j) q)).card =
      ((claim65_edgeMismatchFiber (n₁ := n₁) i j).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift i j hij (by omega) p z)).card := by
  classical
  apply Finset.card_bij
    (fun q _ =>
      (q.1,
        ⟨(edgeCompletion i j hij q.2.1 q.2.2).1, by
          calc
            _ = (n - 1) + 1 :=
              (edgeCompletion i j hij q.2.1 q.2.2).2
            _ = n := by omega⟩))
  · rintro ⟨x, edgeBit, y⟩ hq
    have herror := (Finset.mem_filter.mp hq).2
    let S : Slice (2 * n) n :=
      ⟨(edgeCompletion i j hij edgeBit y).1, by
        calc
          _ = (n - 1) + 1 := (edgeCompletion i j hij edgeBit y).2
          _ = n := by omega⟩
    have hcomplement : i ∈ S.1 ↔ ¬ j ∈ S.1 := by
      simpa [S] using edgeCompletion_mem_mismatch i j hij edgeBit y
    have hS :
        (x, S) ∈ claim65_edgeMismatchFiber (n₁ := n₁) i j := by
      rw [claim65_edgeMismatchFiber, Finset.product_eq_sprod]
      simp only [Finset.mem_product, Finset.mem_univ,
        Finset.mem_filter, true_and]
      tauto
    apply Finset.mem_filter.mpr
    refine ⟨hS, ?_⟩
    have hlift := claim65_edgePolynomialLift_on_edgeCompletion
      i j hij (by omega) p x edgeBit y
    have hlift' :
        claim65_edgePolynomialLift i j hij (by omega) p (x, S) =
          GroupPolynomial.eval p (edgeCoordinate i j) (x, (edgeBit, y)) := by
      simpa [S] using hlift
    intro heq
    apply herror
    simpa [S] using heq.trans hlift'
  · rintro ⟨x, edgeBit, y⟩ hx ⟨x', edgeBit', y'⟩ hx' heq
    apply Prod.ext
    · exact congrArg
        (fun z : BooleanCube n₁ × Slice (2 * n) n => z.1) heq
    · apply edgeCompletion_injective i j hij
      apply Subtype.ext
      exact congrArg
        (fun z : BooleanCube n₁ × Slice (2 * n) n => z.2.1) heq
  · rintro ⟨x, S⟩ hz
    have hS := (Finset.mem_filter.mp hz).1
    have herror := (Finset.mem_filter.mp hz).2
    rw [claim65_edgeMismatchFiber, Finset.product_eq_sprod] at hS
    simp only [Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and] at hS
    have hcomplement : i ∈ S.1 ↔ ¬ j ∈ S.1 := by
      tauto
    let S' : Slice (2 * n) ((n - 1) + 1) := ⟨S.1, by omega⟩
    have hcomplement' : i ∈ S'.1 ↔ ¬ j ∈ S'.1 := by
      simpa [S'] using hcomplement
    rcases edgeCompletion_surjective_on_mismatch
      i j hij S' hcomplement' with ⟨edgeBit, y, hy⟩
    let completed : Slice (2 * n) n :=
      ⟨(edgeCompletion i j hij edgeBit y).1, by
        calc
          _ = (n - 1) + 1 := (edgeCompletion i j hij edgeBit y).2
          _ = n := by omega⟩
    have hcompleted : completed = S := by
      have hyval :
          (edgeCompletion i j hij edgeBit y).1 = S'.1 :=
        congrArg Subtype.val hy
      apply Subtype.ext
      simpa [completed, S'] using hyval
    have hlift :
        claim65_edgePolynomialLift i j hij (by omega) p (x, completed) =
          GroupPolynomial.eval p (edgeCoordinate i j) (x, (edgeBit, y)) := by
      simpa [completed] using
        (claim65_edgePolynomialLift_on_edgeCompletion
          i j hij (by omega) p x edgeBit y)
    refine ⟨(x, (edgeBit, y)), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro heq
      apply herror
      rw [← hcompleted]
      exact heq.trans hlift.symm
    · apply Prod.ext
      · rfl
      · exact hcompleted

end

end Slice.LowDegreeTest
