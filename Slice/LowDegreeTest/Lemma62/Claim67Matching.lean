import Slice.LowDegreeTest.Lemma62.Claim67Star

/-!
# TR26-152 Claim 6.7, matching case

For two disjoint edges `(left₁, right₁)` and `(left₂, right₂)`, each of the four assignments of
values to `left₁, left₂` (with the right endpoints set to the complements) is handled by
`claim67_fixedEndpointCanonical_eval_eq_at_of_eq_on_slice`; together they give equality of the two
ballot-basis polynomials after the substitution `y_right := 1 - y_left` on both edges.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- TR26-152 Claim 6.7 for two disjoint matching edges among the first `2n - 2d` coordinates. If
two degree-`d` polynomials agree on every slice point with `y_left₁ ≠ y_right₁` and
`y_left₂ ≠ y_right₂`, then their ballot-basis representations agree at every point of
`{0,1}^{n₁} × {0,1}^{2n}` after substituting `y_right₁ := 1 - y_left₁` and
`y_right₂ := 1 - y_left₂`. -/
theorem claim67_matchingCanonical_eval_eq_of_eq_on_overlap
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4)
    (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂})
    (hleft₁Early : left₁.val < 2 * n - 2 * d)
    (hright₁Early : right₁.val < 2 * n - 2 * d)
    (hleft₂Early : left₂.val < 2 * n - 2 * d)
    (hright₂Early : right₂.val < 2 * n - 2 * d)
    (p q : GroupPolynomial (SourceVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (heq : ∀ s : BooleanCube n₁ × Slice (2 * n) n,
      (left₁ ∈ s.2.1 ↔ ¬ right₁ ∈ s.2.1) →
      (left₂ ∈ s.2.1 ↔ ¬ right₂ ∈ s.2.1) →
      GroupPolynomial.eval p sourceCoordinate s =
        GroupPolynomial.eval q sourceCoordinate s)
    (z : BooleanCube n₁ × BooleanCube (2 * n)) :
    GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval p sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k =>
          if k = right₁ then !z.2 left₁
          else if k = right₂ then !z.2 left₂ else z.2 k) =
      GroupPolynomial.eval
        (mixedBallotPolynomial (by omega)
          (fun x y => GroupPolynomial.eval q sourceCoordinate (x, y)))
        (fun z => Sum.elim z.1 z.2)
        (z.1, fun k =>
          if k = right₁ then !z.2 left₁
          else if k = right₂ then !z.2 left₂ else z.2 k) := by
  classical
  have hcross_not : ∀ x : Fin (2 * n),
      x ∈ ({left₁, right₁} : Finset (Fin (2 * n))) →
        x ∈ ({left₂, right₂} : Finset (Fin (2 * n))) → False := by
    intro x hx₁ hx₂
    exact (Finset.disjoint_left.mp hcross) hx₁ hx₂
  have hleft₁left₂ : left₁ ≠ left₂ := by
    intro h
    subst left₂
    exact hcross_not left₁ (by simp) (by simp)
  have hleft₁right₂ : left₁ ≠ right₂ := by
    intro h
    subst right₂
    exact hcross_not left₁ (by simp) (by simp)
  have hright₁left₂ : right₁ ≠ left₂ := by
    intro h
    subst left₂
    exact hcross_not right₁ (by simp) (by simp)
  have hright₁right₂ : right₁ ≠ right₂ := by
    intro h
    subst right₂
    exact hcross_not right₁ (by simp) (by simp)
  let w : BooleanCube n₁ × BooleanCube (2 * n) :=
    (z.1, fun k =>
      if k = right₁ then !z.2 left₁
      else if k = right₂ then !z.2 left₂ else z.2 k)
  let pset : Finset (Fin (2 * n)) :=
    {if z.2 left₁ = true then left₁ else right₁,
      if z.2 left₂ = true then left₂ else right₂}
  let qset : Finset (Fin (2 * n)) :=
    {if z.2 left₁ = true then right₁ else left₁,
      if z.2 left₂ = true then right₂ else left₂}
  let endpoints : Finset (Fin (2 * n)) :=
    {left₁, right₁, left₂, right₂}
  have hdisjoint : Disjoint pset qset := by
    rw [Finset.disjoint_left]
    intro x hxp hxq
    cases hL₁ : z.2 left₁ <;> cases hL₂ : z.2 left₂
    all_goals
      simp [pset, qset, hL₁, hL₂] at hxp hxq
      rcases hxp with (rfl | rfl) <;> rcases hxq with (h | h) <;>
        simp_all
  have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    cases hL₁ : z.2 left₁ <;> cases hL₂ : z.2 left₂ <;>
      simp [pset, qset, hL₁, hL₂,
        hleft₁left₂, hleft₁right₂, hright₁left₂, hright₁right₂]
    all_goals omega
  have hpr : pset.card + (n - 2) = n := by
    cases hL₁ : z.2 left₁ <;> cases hL₂ : z.2 left₂ <;>
      simp [pset, hL₁, hL₂,
        hleft₁left₂, hleft₁right₂, hright₁left₂, hright₁right₂]
    all_goals omega
  have hunion : pset ∪ qset = endpoints := by
    ext i
    cases hL₁ : z.2 left₁ <;> cases hL₂ : z.2 left₂ <;>
      simp [pset, qset, endpoints, hL₁, hL₂, or_comm, or_left_comm]
  have hEarly : ∀ i ∈ endpoints, i.val < 2 * n - 2 * d := by
    intro i hi
    change i ∈ ({left₁, right₁, left₂, right₂} :
      Finset (Fin (2 * n))) at hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · subst i
      exact hleft₁Early
    · rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        exact hright₁Early
      · rcases Finset.mem_insert.mp hi with hi | hi
        · subst i
          exact hleft₂Early
        · have hi' : i = right₂ := Finset.mem_singleton.mp hi
          subst i
          exact hright₂Early
  have hdeleted :
      ∀ i ∈ (fixedEndpointResidual pset qset)ᶜ,
        i.val < 2 * n - 2 * d := by
    intro i hi
    have hiNot : i ∉ fixedEndpointResidual pset qset := by
      simpa using hi
    have hiUnion : i ∈ pset ∪ qset := by
      by_contra hnot
      apply hiNot
      simp [fixedEndpointResidual, hnot]
    rw [hunion] at hiUnion
    exact hEarly i hiUnion
  have hzp : ∀ i ∈ pset, w.2 i = true := by
    intro i hi
    cases hL₁ : z.2 left₁ <;> cases hL₂ : z.2 left₂
    all_goals
      simp [pset, hL₁, hL₂] at hi
      rcases hi with (rfl | rfl) <;>
        simp [w, hL₁, hL₂, h₁, h₂, hleft₁right₂,
          Ne.symm hright₁left₂, Ne.symm hright₁right₂]
  have hzq : ∀ i ∈ qset, w.2 i = false := by
    intro i hi
    cases hL₁ : z.2 left₁ <;> cases hL₂ : z.2 left₂
    all_goals
      simp [qset, hL₁, hL₂] at hi
      rcases hi with (rfl | rfl) <;>
        simp [w, hL₁, hL₂, h₁, h₂, hleft₁right₂,
          Ne.symm hright₁left₂, Ne.symm hright₁right₂]
  have heqBlock :
      ∀ u : BooleanCube n₁ × Slice (2 * n - 4) (n - 2),
        GroupPolynomial.eval p sourceCoordinate
            (u.1, fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2) =
          GroupPolynomial.eval q sourceCoordinate
            (u.1, fixedEndpointSliceMap
              pset qset hdisjoint hcard hpr u.2) := by
    intro u
    let T := fixedEndpointSliceMap
      pset qset hdisjoint hcard hpr u.2
    have hfiber := fixedEndpointSliceMap_mem
      pset qset hdisjoint hcard hpr u.2
    rcases hfiber with ⟨hinc, hexc⟩
    have excluded_of_inter_empty (a b : Fin (2 * n))
        (h : T.1 ∩ {a, b} = ∅) : a ∉ T.1 ∧ b ∉ T.1 := by
      constructor
      · intro ha
        have hi : a ∈ T.1 ∩ ({a, b} : Finset (Fin (2 * n))) := by
          simp [ha]
        rw [h] at hi
        simp at hi
      · intro hb
        have hi : b ∈ T.1 ∩ ({a, b} : Finset (Fin (2 * n))) := by
          simp [hb]
        rw [h] at hi
        simp at hi
    cases hL₁ : z.2 left₁ <;> cases hL₂ : z.2 left₂
    · have hr₁ : right₁ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hr₂ : right₂ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hexc' : T.1 ∩ {left₁, left₂} = ∅ := by
        simpa [T, qset, hL₁, hL₂] using hexc
      have hnot := excluded_of_inter_empty left₁ left₂ hexc'
      apply heq
      · simp [T, hnot.1, hr₁]
      · simp [T, hnot.2, hr₂]
    · have hr₁ : right₁ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hl₂ : left₂ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hexc' : T.1 ∩ {left₁, right₂} = ∅ := by
        simpa [T, qset, hL₁, hL₂] using hexc
      have hnot := excluded_of_inter_empty left₁ right₂ hexc'
      apply heq
      · simp [T, hnot.1, hr₁]
      · simp [T, hl₂, hnot.2]
    · have hl₁ : left₁ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hr₂ : right₂ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hexc' : T.1 ∩ {right₁, left₂} = ∅ := by
        simpa [T, qset, hL₁, hL₂] using hexc
      have hnot := excluded_of_inter_empty right₁ left₂ hexc'
      apply heq
      · simp [T, hl₁, hnot.1]
      · simp [T, hnot.2, hr₂]
    · have hl₁ : left₁ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hl₂ : left₂ ∈ T.1 := hinc (by simp [pset, hL₁, hL₂])
      have hexc' : T.1 ∩ {right₁, right₂} = ∅ := by
        simpa [T, qset, hL₁, hL₂] using hexc
      have hnot := excluded_of_inter_empty right₁ right₂ hexc'
      apply heq
      · simp [T, hl₁, hnot.1]
      · simp [T, hl₂, hnot.2]
  have h2d : 2 * d ≤ 2 * n := hN.trans (by omega)
  have hd : d ≤ n - 2 := by omega
  have hmain := claim67_fixedEndpointCanonical_eval_eq_at_of_eq_on_slice
    (n₁ := n₁) (n₀ := n) (M := 2 * n - 4) (k := n - 2)
    (d := d) (by omega) pset qset hdisjoint hcard hpr
    (by omega) h2d hdeleted hd (by omega)
    p q hp hq heqBlock w hzp hzq
  simpa [w] using hmain

end

end Slice.LowDegreeTest
