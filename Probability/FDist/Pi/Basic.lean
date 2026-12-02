import Probability.FDist.MapBind

/-!
# Dependent finite product distributions

This file gives the finite product distribution over a dependent family of finite spaces.  It is
the product-distribution API needed for constructions whose shared seed contains one independent
sample for each member of a finite family of target distributions.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The dependent product `∏ᵢ κ i` of finite distributions: the point `f` has mass
`∏ᵢ (κ i).p (f i)`. -/
def pi (κ : ∀ i, FDist (α i)) : FDist ((i : ι) → α i) := by
  classical
  refine
    { p := fun f => ∏ i, (κ i).p (f i)
      mass_one := ?_ }
  calc
    (∑ f : (∀ i, α i), ∏ i, (κ i).p (f i))
        = ∏ i, ∑ a : α i, (κ i).p a := by
          rw [← Fintype.prod_sum]
    _ = ∏ i, (1 : NNReal) := by
          refine Finset.prod_congr rfl ?_
          intro i _hi
          exact (κ i).mass_one
    _ = 1 := by
          simp

@[simp]
theorem pi_apply (κ : ∀ i, FDist (α i)) (f : (i : ι) → α i) :
    (pi κ).p f = ∏ i, (κ i).p (f i) := rfl

/-- Reindexing a finite product distribution along an equivalence gives the corresponding
reindexed product distribution. -/
theorem pi_reindex_equiv
    {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β]
    (e : ι ≃ κ)
    (ν : ι → FDist β) :
    (FDist.pi ν).map (fun xs : ι → β => fun j : κ => xs (e.symm j)) =
      FDist.pi (fun j : κ => ν (e.symm j)) := by
  classical
  apply FDist.ext
  intro ys
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (fun i : ι => ys (e i))]
  · simp
    exact
      Fintype.prod_equiv e
        (fun i : ι => (ν i).p (ys (e i)))
        (fun j : κ => (ν (e.symm j)).p (ys j))
        (by
          intro i
          simp)
  · intro xs _hxs hxs
    have hne :
        (fun ys' : κ => xs (e.symm ys')) ≠ ys := by
      intro hmap
      apply hxs
      funext i
      have hi := congrFun hmap (e i)
      simpa using hi
    simp [hne]
  · intro hmem
    simp at hmem

section Marginals

variable [∀ i, DecidableEq (α i)]

/-- Summing a product distribution over a fiber of one coordinate gives the coordinate mass. -/
theorem pi_fiber_sum (κ : ∀ i, FDist (α i)) (i : ι) (a : α i) :
    (∑ f : (∀ i, α i), if f i = a then ∏ j, (κ j).p (f j) else 0) = (κ i).p a := by
  classical
  let t : ∀ j, Finset (α j) :=
    Function.update (fun j => (Finset.univ : Finset (α j))) i {a}
  have hfilter :
      {f ∈ (Finset.univ : Finset ((j : ι) → α j)) | f i = a} = Fintype.piFinset t := by
    calc
      {f ∈ (Finset.univ : Finset ((j : ι) → α j)) | f i = a}
          = {f ∈ Fintype.piFinset (fun j : ι => (Finset.univ : Finset (α j))) |
              f i = a} := by
            rw [Fintype.piFinset_univ]
      _ = Fintype.piFinset t := by
            rw [← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq]
            simp
  calc
    (∑ f : (∀ i, α i), if f i = a then ∏ j, (κ j).p (f j) else 0)
        = ∑ f ∈ {f ∈ (Finset.univ : Finset ((j : ι) → α j)) | f i = a},
            ∏ j, (κ j).p (f j) := by
          rw [← Finset.sum_filter]
    _ = ∑ f ∈ Fintype.piFinset t, ∏ j, (κ j).p (f j) := by
          rw [hfilter]
    _ = ∏ j, ∑ b ∈ t j, (κ j).p b := by
          rw [Finset.prod_univ_sum]
    _ = (κ i).p a := by
          dsimp [t]
          rw [Finset.prod_eq_single i]
          · simp [Function.update]
          · intro j _hj hji
            have hji' : j ≠ i := hji
            simp [Function.update, hji', (κ j).mass_one]
          · intro hi
            simp at hi

/-- Coordinate marginals of the dependent product are the input distributions. -/
theorem pi_map_coord (κ : ∀ i, FDist (α i)) (i : ι) :
    (pi κ).map (fun f => f i) = κ i := by
  classical
  apply FDist.ext
  intro a
  rw [map_apply]
  unfold probNNReal
  exact pi_fiber_sum κ i a

omit [∀ i, DecidableEq (α i)] in
/-- Coordinatewise events factor under a dependent finite product distribution. -/
theorem pi_probNNReal_forall (κ : ∀ i, FDist (α i))
    (E : ∀ i, α i → Prop) [∀ i, DecidablePred (E i)] :
    (pi κ).probNNReal (fun f => ∀ i, E i (f i)) =
      ∏ i, (κ i).probNNReal (E i) := by
  classical
  let t : ∀ i, Finset (α i) := fun i => Finset.univ.filter (E i)
  have hfilter :
      {f ∈ (Finset.univ : Finset ((i : ι) → α i)) | ∀ i, E i (f i)} =
        Fintype.piFinset t := by
    ext f
    simp [t]
  unfold probNNReal pi
  calc
    (∑ f : ((i : ι) → α i), if (∀ i, E i (f i)) then ∏ i, (κ i).p (f i) else 0)
        = ∑ f ∈ {f ∈ (Finset.univ : Finset ((i : ι) → α i)) | ∀ i, E i (f i)},
            ∏ i, (κ i).p (f i) := by
          rw [← Finset.sum_filter]
    _ = ∑ f ∈ Fintype.piFinset t, ∏ i, (κ i).p (f i) := by
          rw [hfilter]
    _ = ∏ i, ∑ a ∈ t i, (κ i).p a := by
          rw [Finset.prod_univ_sum]
    _ = ∏ i, (κ i).probNNReal (E i) := by
          refine Finset.prod_congr rfl ?_
          intro i _hi
          unfold probNNReal
          rw [← Finset.sum_filter]

/-- The product form of `FDist.pi_probNNReal_forall`, in `ℝ`. -/
theorem prob_pi_forall {ι : Type*} [Fintype ι] {n : ℕ} (κ : Fin n → FDist ι)
    (E : Fin n → ι → Prop) [∀ i, DecidablePred (E i)] :
    (FDist.pi κ).prob (fun w => ∀ i, E i (w i)) = ∏ i, (κ i).prob (E i) := by
  classical
  have key : ((FDist.pi κ).probNNReal fun w => ∀ i, E i (w i))
      = ∏ i, (κ i).probNNReal (E i) := by
    convert FDist.pi_probNNReal_forall κ E using 2
  rw [FDist.prob, key, NNReal.coe_prod]
  rfl

end Marginals

end FDist

end

end Probability
