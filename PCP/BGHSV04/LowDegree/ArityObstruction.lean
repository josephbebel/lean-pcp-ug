import PCP.BGHSV04.Verifier.TestPredicates

/-!
# The low-degree test of the Main Construct is not a bounded-arity check

`PCP.BGHSV05.linearCircuitPresented_of_boundedArity` turns "the verifier's local predicate is a
conjunction of `O(queryCount)` checks, each reading a constant number of the local view's symbols"
into a decision circuit of size `O(queryCount)`.  This file shows that the local predicate of the
Main Construct of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*, is
not of that form.

`PCP.BGHSV04.generalAlgebraicTestFieldAccepts` begins with the conjunct

```
(∀ i : Fin l, lowDegreeLineAccepts assignmentDegree (fun t : F => view (Sum.inl (Sum.inl (i, t)))))
```

and `PCP.BGHSV04.lowDegreeLineAccepts d values` is
`∃ p, p.natDegree ≤ d ∧ ∀ t, values t = p.eval t`, Reed–Solomon membership of the whole
`|F|`-point line.  The two theorems below show this test is sensitive at every point of the line,
so any predicate deciding it reads at least `Fintype.card F` of the line's symbols:

* `PCP.BGHSV04.lowDegreeLineAccepts_sensitive`: changing the value at one point `t₀` can change
  the verdict;
* `PCP.BGHSV04.card_le_of_lowDegreeLineAccepts_arity`: hence a selector of arity `k` deciding the
  test has `Fintype.card F ≤ k`.

The hypothesis `d + 1 < Fintype.card F` is nondegeneracy: for `d ≥ |F| - 1` every function
`F → F` is the evaluation of a polynomial of degree `≤ d`, so the test accepts everything.  It is
also what the arity bound needs, since the one-point spike used below is a counterexample only when
it is not itself low degree.  For the bound to say anything about the verifier, the inequality has
to be proved at the verifier's degrees: `succ_lt_card_assignmentDegree` and the two lemmas after it
do this at the general-`m` parameters `dA`, `dP` and `degreeBound`,
`succ_lt_card_generalWindowAssignmentDegree` and the two lemmas after it at the explicit values of
§6.2, and `PCP.BGHSV04.LowDegree.ArityInstances` combines them with the theorems below.
-/

namespace PCP.BGHSV04
section

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The function that is `1` at `t₀` and `0` elsewhere. -/
def pointIndicator (t₀ : F) : F → F := fun t => if t = t₀ then 1 else 0

/-- **A one-point spike is not low degree.** A polynomial matching it vanishes at the other
`|F| - 1 > d` points, hence is zero, hence cannot take the value `1` at `t₀`. -/
theorem not_lowDegreeLineAccepts_pointIndicator {d : ℕ} (hd : d + 1 < Fintype.card F) (t₀ : F) :
    ¬ lowDegreeLineAccepts d (pointIndicator t₀) := by
  rintro ⟨p, hdeg, hval⟩
  have hc : (({t₀}ᶜ : Finset F)).card = Fintype.card F - 1 := by
    simp [Finset.card_compl]
  have hzero : p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p {t₀}ᶜ ?_ ?_
    · intro i hi
      have hne : i ≠ t₀ := by simpa using hi
      have h := hval i
      simp only [pointIndicator, hne, ↓reduceIte] at h
      exact h.symm
    · rw [hc]; omega
  have h1 := hval t₀
  simp [pointIndicator, hzero] at h1

/-- **The low-degree test is sensitive at every point of the line**: there are `u`, `v` agreeing off
`t₀` such that `u` passes and `v` fails. -/
theorem lowDegreeLineAccepts_sensitive {d : ℕ} (hd : d + 1 < Fintype.card F) (t₀ : F) :
    ∃ u v : F → F, (∀ t, t ≠ t₀ → u t = v t) ∧
      lowDegreeLineAccepts d u ∧ ¬ lowDegreeLineAccepts d v :=
  ⟨fun _ => 0, pointIndicator t₀, fun _ ht => by simp [pointIndicator, ht],
    ⟨0, by simp, by simp⟩, not_lowDegreeLineAccepts_pointIndicator hd t₀⟩

/-- **Any decision procedure for the low-degree test reads at least `|F|` symbols.**

If the test is equivalent to a predicate `P` of the `k` symbols named by `sel`, then `sel` hits
every point of the line, since otherwise the spike at a missed point would be invisible to `P` while
changing the verdict.  So `Fintype.card F ≤ k`, and
`PCP.BGHSV05.linearCircuitPresented_of_boundedArity` does not apply to this test. -/
theorem card_le_of_lowDegreeLineAccepts_arity {d k : ℕ} (hd : d + 1 < Fintype.card F)
    (sel : Fin k → F) (P : (Fin k → F) → Prop)
    (hP : ∀ values : F → F, lowDegreeLineAccepts d values ↔ P fun i => values (sel i)) :
    Fintype.card F ≤ k := by
  have hsurj : Function.Surjective sel := by
    intro t₀
    by_contra hmiss
    push Not at hmiss
    have hfun : (fun i => (0 : F)) = fun i => pointIndicator t₀ (sel i) := by
      funext i
      simp [pointIndicator, hmiss i]
    have hu : lowDegreeLineAccepts d (fun _ : F => (0 : F)) := ⟨0, by simp, by simp⟩
    have hPu : P fun i => pointIndicator t₀ (sel i) := by
      have := (hP _).1 hu
      rwa [hfun] at this
    exact not_lowDegreeLineAccepts_pointIndicator hd t₀ ((hP _).2 hPu)
  simpa using Fintype.card_le_of_surjective sel hsurj

end

end
end PCP.BGHSV04
