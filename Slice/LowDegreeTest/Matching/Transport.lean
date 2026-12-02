import Slice.LowDegreeTest.Matching.Adjacency

/-!
# Transporting a matching along a permutation

The image `matchingTransport M σ` of a perfect matching under a permutation `σ` of the vertices,
with each edge reoriented so that its smaller endpoint comes first.
-/

namespace Slice.LowDegreeTest

/-- The image of `M` under a vertex permutation `σ`: the `k`-th edge is
`{σ (M.left k), σ (M.right k)}`, with the smaller image as left endpoint. -/
def matchingTransport {n : ℕ} (M : PerfectMatching n)
    (σ : Fin (2 * n) ≃ Fin (2 * n)) : PerfectMatching n :=
  { left := fun k => min (σ (M.left k)) (σ (M.right k))
    right := fun k => max (σ (M.left k)) (σ (M.right k))
    left_lt_right := by
      intro k
      apply min_lt_max.mpr
      intro heq
      apply ne_of_lt (M.left_lt_right k)
      exact σ.injective heq
    vertices_injective := by
      let V : (Fin n ⊕ Fin n) → Fin (2 * n) := Sum.elim M.left M.right
      have hV : Function.Injective V := M.vertices_injective
      have hleft_mem : ∀ k : Fin n,
          (min (σ (M.left k)) (σ (M.right k)) = σ (V (Sum.inl k))) ∨
            (min (σ (M.left k)) (σ (M.right k)) = σ (V (Sum.inr k))) := by
        intro k
        by_cases hle : σ (M.left k) ≤ σ (M.right k)
        · left
          simp [V, min_eq_left hle]
        · right
          have hge : σ (M.right k) ≤ σ (M.left k) := le_of_not_ge hle
          simp [V, min_eq_right hge]
      have hright_mem : ∀ k : Fin n,
          (max (σ (M.left k)) (σ (M.right k)) = σ (V (Sum.inl k))) ∨
            (max (σ (M.left k)) (σ (M.right k)) = σ (V (Sum.inr k))) := by
        intro k
        by_cases hle : σ (M.left k) ≤ σ (M.right k)
        · right
          simp [V, max_eq_right hle]
        · left
          have hge : σ (M.right k) ≤ σ (M.left k) := le_of_not_ge hle
          simp [V, max_eq_left hge]
      have horig {u v : Fin n ⊕ Fin n}
          (heq : σ (V u) = σ (V v)) : u = v := by
        exact hV (σ.injective heq)
      have hnew_ne (k : Fin n) :
          min (σ (M.left k)) (σ (M.right k)) ≠
            max (σ (M.left k)) (σ (M.right k)) := by
        exact ne_of_lt (min_lt_max.mpr (by
          intro heq
          exact (ne_of_lt (M.left_lt_right k)) (σ.injective heq)))
      intro a b hab
      cases a with
      | inl i =>
          cases b with
          | inl j =>
              rcases hleft_mem i with hi | hi <;>
                rcases hleft_mem j with hj | hj
              · have huv : Sum.inl i = Sum.inl j :=
                  horig (hi.symm.trans (hab.trans hj))
                simpa using huv
              · have huv := horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv := horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv : Sum.inr i = Sum.inr j :=
                  horig (hi.symm.trans (hab.trans hj))
                simpa using huv
          | inr j =>
              rcases hleft_mem i with hi | hi <;>
                rcases hright_mem j with hj | hj
              · have huv : Sum.inl i = Sum.inl j :=
                  horig (hi.symm.trans (hab.trans hj))
                have hij : i = j := Sum.inl.inj huv
                subst j
                have hab' : min (σ (M.left i)) (σ (M.right i)) =
                    max (σ (M.left i)) (σ (M.right i)) := by simpa using hab
                exact (hnew_ne i hab').elim
              · have huv : Sum.inl i = Sum.inr j :=
                  horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv : Sum.inr i = Sum.inl j :=
                  horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv : Sum.inr i = Sum.inr j :=
                  horig (hi.symm.trans (hab.trans hj))
                have hij : i = j := Sum.inr.inj huv
                subst j
                have hab' : min (σ (M.left i)) (σ (M.right i)) =
                    max (σ (M.left i)) (σ (M.right i)) := by simpa using hab
                exact (hnew_ne i hab').elim
      | inr i =>
          cases b with
          | inl j =>
              rcases hright_mem i with hi | hi <;>
                rcases hleft_mem j with hj | hj
              · have huv : Sum.inl i = Sum.inl j :=
                  horig (hi.symm.trans (hab.trans hj))
                have hij : i = j := Sum.inl.inj huv
                subst j
                have hab' : min (σ (M.left i)) (σ (M.right i)) =
                    max (σ (M.left i)) (σ (M.right i)) := by simpa using hab
                exact (hnew_ne i hab').elim
              · have huv : Sum.inl i = Sum.inr j :=
                  horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv : Sum.inr i = Sum.inl j :=
                  horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv : Sum.inr i = Sum.inr j :=
                  horig (hi.symm.trans (hab.trans hj))
                have hij : i = j := Sum.inr.inj huv
                subst j
                have hab' : min (σ (M.left i)) (σ (M.right i)) =
                    max (σ (M.left i)) (σ (M.right i)) := by simpa using hab
                exact (hnew_ne i hab').elim
          | inr j =>
              rcases hright_mem i with hi | hi <;>
                rcases hright_mem j with hj | hj
              · have huv : Sum.inl i = Sum.inl j :=
                  horig (hi.symm.trans (hab.trans hj))
                simpa using huv
              · have huv := horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv := horig (hi.symm.trans (hab.trans hj))
                cases huv
              · have huv : Sum.inr i = Sum.inr j :=
                  horig (hi.symm.trans (hab.trans hj))
                simpa using huv
    vertices_surjective := by
      let V : (Fin n ⊕ Fin n) → Fin (2 * n) := Sum.elim M.left M.right
      have hsurjV : Function.Surjective V := M.vertices_surjective
      intro v
      obtain ⟨u, hu⟩ := hsurjV (σ.symm v)
      cases u with
      | inl k =>
          by_cases hle : σ (M.left k) ≤ σ (M.right k)
          · refine ⟨Sum.inl k, ?_⟩
            simpa [V, min_eq_left hle] using congrArg σ hu
          · have hge : σ (M.right k) ≤ σ (M.left k) := le_of_not_ge hle
            refine ⟨Sum.inr k, ?_⟩
            simpa [V, max_eq_left hge] using congrArg σ hu
      | inr k =>
          by_cases hle : σ (M.left k) ≤ σ (M.right k)
          · refine ⟨Sum.inr k, ?_⟩
            simpa [V, max_eq_right hle] using congrArg σ hu
          · have hge : σ (M.right k) ≤ σ (M.left k) := le_of_not_ge hle
            refine ⟨Sum.inl k, ?_⟩
            simpa [V, min_eq_right hge] using congrArg σ hu }

end Slice.LowDegreeTest
