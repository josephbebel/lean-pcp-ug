import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import Slice.Restrict

/-!
# Reindexing sums over `Finset.attach` and `Finset.filter`

Two sum identities for switching between subtype and filter representations.

## Main results

* `sum_attach_filter_reindex`: a sum over `(s.filter p).attach` equals the corresponding sum
  over `(s.attach).filter (fun z => p z.1)`.
* `sum_over_classes`: a sum over `s.attach` splits into the classes of a function `q`.
-/

noncomputable section
open BigOperators

namespace Slice

namespace FinsetAttach

/-- **Filtering before or after attaching.**

A sum over `(s.filter p).attach` equals the corresponding sum over
`(s.attach).filter (fun z => p z.1)`. -/
lemma sum_attach_filter_reindex
  {β : Type*} [AddCommMonoid β]
  (s : Finset α) (p : α → Prop) [DecidablePred p]
  (h : {x // x ∈ s} → β) :
  ((s.filter p).attach).sum (fun z => h ⟨z.1, (Finset.mem_filter.mp z.2).1⟩)
  =
  ((s.attach).filter (fun z : {x // x ∈ s} => p z.1)).sum (fun z => h z) := by
  classical
  -- The inclusion of `s.filter p` into `s`, on subtypes
  let f : {x // x ∈ s.filter p} → {x // x ∈ s} := fun z => ⟨z.1, (Finset.mem_filter.mp z.2).1⟩

  refine Finset.sum_bij (fun a _ => f a) ?_ ?_ ?_ ?_
  · -- maps into the target
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_attach]
    exact ⟨trivial, (Finset.mem_filter.mp a.2).2⟩
  · -- injective
    intro a _ha b _hb hab
    ext
    exact congrArg (·.val) hab
  · -- surjective
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_attach] at hb
    have hb_mem : b.1 ∈ s.filter p := by
      rw [Finset.mem_filter]
      exact ⟨b.2, hb.2⟩
    use ⟨b.1, hb_mem⟩
    simp
    ext
    simp [f]
  · -- preserves the summand
    intro a _ha
    simp [f]

/-- **Sum partition by function values.**

For `q : α → ι`, grouping the elements of `s.attach` by their `q`-value does not change the sum:
```
∑_{i : ι} ∑_{z ∈ s.attach, q z.1 = i} g(z) = ∑_{z ∈ s.attach} g(z)
```
-/
lemma sum_over_classes
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β : Type*} [AddCommMonoid β]
  (s : Finset α) (q : α → ι) (g : {x // x ∈ s} → β) :
  (∑ i : ι, ((s.attach).filter (fun z => q z.1 = i)).sum (fun z => g z))
  =
  (s.attach).sum (fun z => g z) := by
  classical
  conv_lhs => arg 2; intro i; rw [Finset.sum_filter]
  -- Exchange the sums; for each `z` exactly one `i` equals `q z.1`
  rw [Finset.sum_comm]
  congr 1
  ext z
  rw [Finset.sum_ite_eq]
  simp

end FinsetAttach
end Slice
