import Probability.FDist.Pi.Basic
import Probability.FDist.Prod
import Probability.FDist.Iid

/-!
# Updating one coordinate of a finite product distribution

This file records the finite product algebra for erasing one coordinate by `Function.update`.
The main theorem says that, under a dependent product distribution, the erased vector and the
original value of the erased coordinate split as an independent product.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

/-- The probability of a singleton event is the point mass at that singleton. -/
theorem probNNReal_singleton [DecidableEq α] (μ : FDist α) (a : α) :
    μ.probNNReal (fun x => x = a) = μ.p a := by
  classical
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _hb hb
    simp [hb]
  · intro hmem
    simp at hmem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- A product-distribution fiber after fixing `Function.update xs i a` is the product of the
unfixed coordinate events. -/
theorem pi_probNNReal_update_eq
    (κ : ∀ i, FDist (Ω i)) (i : ι) (a : Ω i)
    (y : (j : ι) → Ω j) (hy : y i = a) :
    (FDist.pi κ).probNNReal (fun xs => Function.update xs i a = y) =
      ∏ j, (κ j).probNNReal (fun v => if j = i then True else v = y j) := by
  classical
  rw [FDist.probNNReal_congr (μ := FDist.pi κ)
    (F := fun xs : (j : ι) → Ω j => ∀ j, if j = i then True else xs j = y j)]
  · exact
      FDist.pi_probNNReal_forall (κ := κ)
        (E := fun j v => if j = i then True else v = y j)
  · intro xs
    constructor
    · intro hxy j
      by_cases hji : j = i
      · simp [hji]
      · have hj := congrFun hxy j
        simp [Function.update, hji] at hj
        simp [hji, hj]
    · intro hxs
      funext j
      by_cases hji : j = i
      · subst j
        simp [hy]
      · have hj := hxs j
        simp [hji] at hj
        simp [Function.update, hji, hj]

/-- A product-distribution fiber after fixing both `Function.update xs i a` and the original
coordinate value is the product of the resulting point-coordinate events. -/
theorem pi_probNNReal_update_coord_eq
    (κ : ∀ i, FDist (Ω i)) (i : ι) (a : Ω i)
    (y : ((j : ι) → Ω j) × Ω i) (hy : y.1 i = a) :
    (FDist.pi κ).probNNReal (fun xs => (Function.update xs i a, xs i) = y) =
      ∏ j, (κ j).probNNReal (fun v => v = (Function.update y.1 i y.2) j) := by
  classical
  rw [FDist.probNNReal_congr (μ := FDist.pi κ)
    (F := fun xs : (j : ι) → Ω j => ∀ j, xs j = (Function.update y.1 i y.2) j)]
  · exact
      FDist.pi_probNNReal_forall (κ := κ)
        (E := fun j v => v = (Function.update y.1 i y.2) j)
  · intro xs
    constructor
    · intro hxy
      have hfst : Function.update xs i a = y.1 := (Prod.ext_iff.mp hxy).1
      have hsnd : xs i = y.2 := (Prod.ext_iff.mp hxy).2
      intro j
      by_cases hji : j = i
      · subst j
        simp [hsnd]
      · have hj := congrFun hfst j
        simp [Function.update, hji] at hj ⊢
        exact hj
    · intro hxs
      apply Prod.ext
      · funext j
        by_cases hji : j = i
        · subst j
          simp [hy]
        · have hj := hxs j
          simp [Function.update, hji] at hj ⊢
          exact hj
      · simpa using hxs i

/-- Under a dependent product distribution, the vector with coordinate `i` overwritten by a fixed
value `a` is independent of the original value of coordinate `i`, which has law `κ i`. -/
theorem pi_map_update_prod
    (κ : ∀ i, FDist (Ω i)) (i : ι) (a : Ω i) :
    (FDist.pi κ).map (fun xs => (Function.update xs i a, xs i)) =
      ((FDist.pi κ).map (fun xs => Function.update xs i a)).prod (κ i) := by
  classical
  apply FDist.ext
  intro y
  by_cases hy : y.1 i = a
  · rw [FDist.map_apply, FDist.prod_apply, FDist.map_apply]
    rw [FDist.pi_probNNReal_update_coord_eq κ i a y hy]
    rw [FDist.pi_probNNReal_update_eq κ i a y.1 hy]
    have hpoint : (κ i).probNNReal (fun v => v = y.2) = (κ i).p y.2 :=
      FDist.probNNReal_singleton (κ i) y.2
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
      (f := fun j => (κ j).probNNReal (fun v => v = (Function.update y.1 i y.2) j))]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)
      (f := fun j => (κ j).probNNReal (fun v => if j = i then True else v = y.1 j))]
    simp only [Function.update_self]
    rw [hpoint]
    have hprod :
        (∏ x ∈ Finset.univ \ {i}, (κ x).probNNReal fun v =>
            v = Function.update y.1 i y.2 x) =
          ∏ x ∈ Finset.univ \ {i}, (κ x).probNNReal fun v =>
            if x = i then True else v = y.1 x := by
      apply Finset.prod_congr rfl
      intro x hx
      have hxi : x ≠ i := by
        simpa using (Finset.mem_sdiff.mp hx).2
      apply FDist.probNNReal_congr
      intro v
      simp [Function.update, hxi]
    rw [hprod]
    simp [mul_comm]
  · rw [FDist.map_apply, FDist.prod_apply, FDist.map_apply]
    unfold FDist.probNNReal
    have hleft :
        (∑ x : (j : ι) → Ω j,
          if (Function.update x i a, x i) = y then (FDist.pi κ).p x else 0) = 0 := by
      rw [Finset.sum_eq_zero]
      intro x _hx
      have hne : (Function.update x i a, x i) ≠ y := by
        intro hxy
        have hfst : Function.update x i a = y.1 := (Prod.ext_iff.mp hxy).1
        have hi := congrFun hfst i
        simp at hi
        exact hy hi.symm
      simp [hne]
    have hright :
        (∑ x : (j : ι) → Ω j,
          if Function.update x i a = y.1 then (FDist.pi κ).p x else 0) = 0 := by
      rw [Finset.sum_eq_zero]
      intro x _hx
      have hne : Function.update x i a ≠ y.1 := by
        intro hxy
        have hi := congrFun hxy i
        simp at hi
        exact hy hi.symm
      simp [hne]
    rw [hleft, hright, zero_mul]

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- The recursively defined iid distribution is the constant dependent product distribution. -/
theorem iid_eq_pi (μ : FDist β) (n : ℕ) :
    FDist.iid μ n = FDist.pi (fun _ : Fin n => μ) := by
  classical
  apply FDist.ext
  intro xs
  rw [FDist.iid_apply_pointwise, FDist.pi_apply]

/-- Iid specialization of `pi_map_update_prod`: replacing one coordinate by a fixed value
leaves the erased vector independent of the original coordinate value. -/
theorem iid_map_update_prod
    (μ : FDist β) (n : ℕ) (i : Fin n) (a : β) :
    (FDist.iid μ n).map (fun xs => (Function.update xs i a, xs i)) =
      ((FDist.iid μ n).map (fun xs => Function.update xs i a)).prod μ := by
  classical
  rw [FDist.iid_eq_pi μ n]
  exact FDist.pi_map_update_prod (fun _ : Fin n => μ) i a

variable {γ δ η : Type*}
variable [Fintype γ] [Fintype δ] [Fintype η]
variable [DecidableEq γ] [DecidableEq δ] [DecidableEq η]

omit [DecidableEq γ] [DecidableEq η] in
/-- Associating a triple product and then postprocessing the first two coordinates is the same
as first postprocessing the left product and then taking the common right product. -/
theorem prod_prod_map_assoc_right
    (μ : FDist γ) (ν : FDist η) (κ : FDist δ) (f : γ → η → α) :
    (μ.prod (ν.prod κ)).map (fun z => (f z.1 z.2.1, z.2.2)) =
      ((μ.prod ν).map (fun z => f z.1 z.2)).prod κ := by
  classical
  apply FDist.ext
  intro y
  rw [FDist.map_apply, FDist.prod_apply, FDist.map_apply]
  unfold FDist.probNNReal
  calc
    (∑ z : γ × (η × δ),
        if (f z.1 z.2.1, z.2.2) = y then (μ.prod (ν.prod κ)).p z else 0) =
      ∑ a : γ, ∑ bc : η × δ,
        if (f a bc.1, bc.2) = y then (μ.prod (ν.prod κ)).p (a, bc) else 0 := by
        rw [Fintype.sum_prod_type]
    _ =
      ∑ a : γ, ∑ b : η, ∑ c : δ,
        if (f a b, c) = y then (μ.prod (ν.prod κ)).p (a, b, c) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Fintype.sum_prod_type]
    _ =
      ∑ a : γ, ∑ b : η, ∑ c : δ,
        (if (f a b, c) = y then μ.p a * ν.p b * κ.p c else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        refine Finset.sum_congr rfl ?_
        intro c _hc
        rw [FDist.prod_apply, FDist.prod_apply]
        ring_nf
    _ =
      ∑ a : γ, ∑ b : η,
        (if f a b = y.1 then μ.p a * ν.p b * κ.p y.2 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Finset.sum_eq_single y.2]
        · by_cases h : f a b = y.1
          · simp [h]
          · have hpair : ∀ c : δ, (f a b, c) ≠ y := by
              intro c hcy
              exact h (Prod.ext_iff.mp hcy).1
            simp [h, hpair]
        · intro c _hc hc
          have hne : (f a b, c) ≠ y := by
            intro hcy
            exact hc (Prod.ext_iff.mp hcy).2
          simp [hne]
        · intro hmem
          simp at hmem
    _ =
      (∑ x : γ × η, if f x.1 x.2 = y.1 then (μ.prod ν).p x else 0) * κ.p y.2 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FDist.prod_apply]
        by_cases h : f a b = y.1 <;> simp [h, mul_assoc]

omit [DecidableEq η] in
/-- Pushing a product through a function of the left coordinate and a mapped right coordinate can
be done by first pushing the right coordinate forward. -/
theorem prod_map_fst_right_fn
    (μ : FDist γ) (ν : FDist η) {ζ : Type*} [Fintype ζ] [DecidableEq ζ]
    (g : η → ζ) (f : γ → ζ → α) :
    (μ.prod ν).map (fun z => f z.1 (g z.2)) =
      (μ.prod (ν.map g)).map (fun z => f z.1 z.2) := by
  classical
  calc
    (μ.prod ν).map (fun z => f z.1 (g z.2)) =
      ((μ.prod ν).map (fun z => (z.1, g z.2))).map (fun z => f z.1 z.2) := by
        rw [FDist.map_map]
    _ = (μ.prod (ν.map g)).map (fun z => f z.1 z.2) := by
        have hpair :
            (μ.prod ν).map (fun z => (z.1, g z.2)) = μ.prod (ν.map g) := by
          simpa using FDist.prod_map_pair μ ν id g
        rw [hpair]

/-- If the right-hand iid vector is split into an erased vector and its original coordinate,
then a product source splits after any postprocessing that uses only the erased vector. -/
theorem prod_iid_map_update_right_prod
    (μ : FDist γ) (base : FDist β) (n : ℕ) (i : Fin n) (a : β)
    (f : γ → (Fin n → β) → α) :
    (μ.prod (FDist.iid base n)).map
        (fun z => (f z.1 (Function.update z.2 i a), z.2 i)) =
      ((μ.prod ((FDist.iid base n).map fun xs => Function.update xs i a)).map
          (fun z => f z.1 z.2)).prod base := by
  classical
  let split : (Fin n → β) → (Fin n → β) × β :=
    fun xs => (Function.update xs i a, xs i)
  have hpair :
      (μ.prod (FDist.iid base n)).map (fun z => (z.1, split z.2)) =
        μ.prod ((FDist.iid base n).map split) := by
    simpa [split] using
      FDist.prod_map_pair μ (FDist.iid base n) id split
  have hsplit :
      (FDist.iid base n).map split =
        ((FDist.iid base n).map fun xs => Function.update xs i a).prod base := by
    simpa [split] using FDist.iid_map_update_prod base n i a
  calc
    (μ.prod (FDist.iid base n)).map
        (fun z => (f z.1 (Function.update z.2 i a), z.2 i)) =
      ((μ.prod (FDist.iid base n)).map (fun z => (z.1, split z.2))).map
        (fun z => (f z.1 z.2.1, z.2.2)) := by
        rw [FDist.map_map]
    _ =
      (μ.prod ((FDist.iid base n).map split)).map
        (fun z => (f z.1 z.2.1, z.2.2)) := by
        rw [hpair]
    _ =
      (μ.prod (((FDist.iid base n).map fun xs => Function.update xs i a).prod base)).map
        (fun z => (f z.1 z.2.1, z.2.2)) := by
        rw [hsplit]
    _ =
      ((μ.prod ((FDist.iid base n).map fun xs => Function.update xs i a)).map
          (fun z => f z.1 z.2)).prod base := by
        let erased : FDist (Fin n → β) :=
          (FDist.iid base n).map fun xs => Function.update xs i a
        change (μ.prod (erased.prod base)).map
            (fun z => (f z.1 z.2.1, z.2.2)) =
          ((μ.prod erased).map (fun z => f z.1 z.2)).prod base
        exact FDist.prod_prod_map_assoc_right (μ := μ) (ν := erased) (κ := base) (f := f)

end FDist

end

end Probability
