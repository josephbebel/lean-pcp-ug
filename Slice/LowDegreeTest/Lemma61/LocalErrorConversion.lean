import Slice.LowDegreeTest.Lemma61.StarNormalization

/-!
# TR26-152 Lemma 6.1: local errors as errors on `S_i`

Observation 6.3 identifies the domain of the edge restriction `f^{(a,b)}` with the set `S_i` of
points of `{0,1}^{n₁} × {0,1}^{2n₀}_{n₀}` that contain exactly one of `a, b`
(`claim65_edgeMismatchFiber`). This file gives that equivalence and converts a normalized local
error bound `δ_d(f^{(a,b)}, p) ≤ δ` into the bound `|{z ∈ S_i : f z ≠ p̃ z}| ≤ δ·|S_i|` for the lift
`p̃` of `p`, the form used in the matching and star cases of Lemma 6.2.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The equivalence of Observation 6.3: completing the edge bit identifies the restricted
domain of the edge `(a, b)` with the points of the ambient domain containing exactly one of
`a, b`. -/
noncomputable def lemma61EdgeCompletionEquiv
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    (BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b)) ≃
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z ∈ claim65_edgeMismatchFiber (n₁ := n₁) a b} := by
  classical
  let complete :
      BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b) →
        BooleanCube n₁ × Slice (2 * n) n := fun q =>
    (q.1, ⟨(edgeCompletion a b hab q.2.1 q.2.2).1, by
      calc
        _ = (n - 1) + 1 :=
          (edgeCompletion a b hab q.2.1 q.2.2).2
        _ = n := by omega⟩)
  have hcomplete : ∀ q, complete q ∈
      claim65_edgeMismatchFiber (n₁ := n₁) a b := by
    intro q
    rw [claim65_edgeMismatchFiber, Finset.product_eq_sprod]
    simp only [Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and]
    have hm := edgeCompletion_mem_mismatch a b hab q.2.1 q.2.2
    change ¬ (a ∈ (edgeCompletion a b hab q.2.1 q.2.2).1 ↔
      b ∈ (edgeCompletion a b hab q.2.1 q.2.2).1)
    tauto
  let map : BooleanCube n₁ ×
      (Bool × EdgeSlice (2 * n) (n - 1) a b) →
      {z : BooleanCube n₁ × Slice (2 * n) n //
        z ∈ claim65_edgeMismatchFiber (n₁ := n₁) a b} :=
    fun q => ⟨complete q, hcomplete q⟩
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro q q' hq
    have hval := congrArg Subtype.val hq
    apply Prod.ext
    · exact congrArg
        (fun z : BooleanCube n₁ × Slice (2 * n) n => z.1) hval
    · apply edgeCompletion_injective a b hab
      apply Subtype.ext
      exact congrArg
        (fun z : BooleanCube n₁ × Slice (2 * n) n => z.2.1) hval
  · intro z
    have hz : ¬ (a ∈ z.1.2.1 ↔ b ∈ z.1.2.1) := by
      simpa [claim65_edgeMismatchFiber] using z.2
    have hcomplement : a ∈ z.1.2.1 ↔ ¬ b ∈ z.1.2.1 := by
      tauto
    let S' : Slice (2 * n) ((n - 1) + 1) :=
      ⟨z.1.2.1, by
        calc
          z.1.2.1.card = n := z.1.2.2
          _ = (n - 1) + 1 := by omega⟩
    have hcomplement' : a ∈ S'.1 ↔ ¬ b ∈ S'.1 := by
      simpa [S'] using hcomplement
    rcases edgeCompletion_surjective_on_mismatch
      a b hab S' hcomplement' with ⟨bit, y, hy⟩
    refine ⟨(z.1.1, (bit, y)), ?_⟩
    apply Subtype.ext
    change complete (z.1.1, (bit, y)) = z.1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      have hyval := congrArg Subtype.val hy
      simpa [complete, S'] using hyval

/-- The restricted domain of an edge and the set of ambient points containing exactly one of
its endpoints have the same cardinality. -/
lemma lemma61LocalDomain_card_eq_mismatchFiber
    {n₁ n : ℕ} (hn : 1 ≤ n)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    Fintype.card
        (BooleanCube n₁ ×
          (Bool × EdgeSlice (2 * n) (n - 1) a b)) =
      (claim65_edgeMismatchFiber (n₁ := n₁) a b).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (lemma61EdgeCompletionEquiv hn a b hab)

/-- If `p` has at most a `delta` fraction of mismatches with `f^{(a,b)}`, then its lift
`claim65_edgePolynomialLift` disagrees with `f` on at most `delta·|S|` points of the set `S` of
ambient points containing exactly one of `a, b`. -/
lemma lemma61_localError_card_le_mismatchFiber
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (a b : Fin (2 * n)) (hab : a ≠ b)
    (delta : ℝ) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (hbad :
      (lemma61EdgeMismatchCount hn f a b hab p : ℝ) /
          (Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1) a b)) : ℝ) ≤
        delta) :
    (((claim65_edgeMismatchFiber (n₁ := n₁) a b).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift a b hab (by omega) p z)).card :
      ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) a b).card := by
  have hdomainNat :
      0 < Fintype.card
        (BooleanCube n₁ ×
          (Bool × EdgeSlice (2 * n) (n - 1) a b)) := by
    rw [lemma61LocalDomain_card_eq_mismatchFiber hn a b hab,
      claim65_edgeMismatchFiber_card a b hab]
    exact Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
  have hdomain :
      (0 : ℝ) < Fintype.card
        (BooleanCube n₁ ×
          (Bool × EdgeSlice (2 * n) (n - 1) a b)) := by
    exact_mod_cast hdomainNat
  have hmul := (div_le_iff₀ hdomain).mp hbad
  have hcount :
      lemma61EdgeMismatchCount hn f a b hab p =
        ((claim65_edgeMismatchFiber (n₁ := n₁) a b).filter
          (fun z =>
            f z ≠ claim65_edgePolynomialLift a b hab (by omega) p z)).card := by
    unfold lemma61EdgeMismatchCount lemma61EdgeRestrictedFunction
    exact observation63_edgeError_card_eq_mismatchError hn a b hab f p
  rw [hcount] at hmul
  rw [lemma61LocalDomain_card_eq_mismatchFiber hn a b hab] at hmul
  exact hmul

end

end Slice.LowDegreeTest
