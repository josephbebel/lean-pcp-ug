import Probability.FDist.Pi.Update

/-!
# A two-coordinate conditional probability bound

If an event determines two coordinates from all the others, its probability under an
independent product is bounded by the product of the two coordinatewise atom bounds.
-/

namespace Probability.FDist

noncomputable section

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

theorem pi_probNNReal_le_of_two_coordinates (κ : ι → FDist A) {i j : ι} (hij : i ≠ j)
    (a₀ : A) (P : (ι → A) → Prop) [DecidablePred P]
    (hP : Set.InjOn (fun x : ι → A => Function.update (Function.update x i a₀) j a₀)
      {x | P x})
    {c d : NNReal} (hi : ∀ a, (κ i).p a ≤ c) (hj : ∀ a, (κ j).p a ≤ d) :
    (FDist.pi κ).probNNReal P ≤ c * d := by
  classical
  let e (x : ι → A) := Function.update (Function.update x i a₀) j a₀
  let S := (Finset.univ.erase i).erase j
  let μ := (FDist.pi κ).map e
  have hpoint (x : ι → A) : μ.p (e x) = ∏ k ∈ S, (κ k).p (x k) := by
    have hS (k : ι) : k ∈ S ↔ k ≠ j ∧ k ≠ i := by simp [S]
    have hiff (y : ι → A) : e y = e x ↔
        ∀ k, if k ∈ S then y k = x k else True := by
      constructor
      · intro h k
        by_cases hk : k ∈ S
        · have hn := (hS k).mp hk
          have heq := congrFun h k
          simpa [e, Function.update_of_ne, hn.1, hn.2, hk] using heq
        · simp [hk]
      · intro h
        funext k
        by_cases hk : k ∈ S
        · have hn := (hS k).mp hk
          simpa [e, Function.update_of_ne, hn.1, hn.2, hk] using h k
        · have hnot : k = j ∨ k = i := by
            rw [hS] at hk
            simpa only [not_and_or, not_not] using hk
          rcases hnot with rfl | rfl
          · simp [e]
          · simp [e, hij, Function.update_of_ne]
    change ((FDist.pi κ).map e).p (e x) = _
    rw [map_apply, probNNReal_congr _ hiff,
      pi_probNNReal_forall κ (fun k a => if k ∈ S then a = x k else True)]
    calc
      (∏ k, (κ k).probNNReal (fun a => if k ∈ S then a = x k else True)) =
          ∏ k ∈ S, (κ k).probNNReal (fun a => if k ∈ S then a = x k else True) := by
        symm
        exact Finset.prod_subset (Finset.subset_univ S) (fun k _ hk => by
          simp [hk, probNNReal_true])
      _ = _ := by
        exact Finset.prod_congr rfl fun k hk => by simp [hk, probNNReal_singleton]
  have hfactor (x : ι → A) : (FDist.pi κ).p x = (κ i).p (x i) * (κ j).p (x j) * μ.p (e x) := by
    rw [pi_apply, hpoint]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.prod_erase_mul (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [S, mul_comm, mul_assoc]
  let T := Finset.univ.filter P
  have hinj : Set.InjOn e (↑T : Set (ι → A)) := by
    intro x hx y hy he
    exact hP (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 he
  have hsum : (∑ x ∈ T, μ.p (e x)) ≤ 1 := by
    rw [← Finset.sum_image (fun _ hx _ hy => hinj hx hy)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => zero_le)).trans_eq μ.mass_one
  unfold probNNReal
  rw [← Finset.sum_filter]
  change (∑ x ∈ T, (FDist.pi κ).p x) ≤ _
  calc
    (∑ x ∈ T, (FDist.pi κ).p x) ≤ ∑ x ∈ T, (c * d) * μ.p (e x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right (mul_le_mul' (hi _) (hj _)) zero_le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right zero_le hsum

/-- Two independent columns of a finite linear system force two scalar coordinates once
all other coordinates have been fixed. -/
theorem pi_probNNReal_smul_sum_eq_le_of_two_columns
    {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [DecidableEq V]
    (κ : ι → FDist K) (v : ι → V) (t : V) {i j : ι} (hij : i ≠ j)
    (hlin : Function.Injective (fun p : K × K => p.1 • v i + p.2 • v j))
    {c d : NNReal} (hi : ∀ a, (κ i).p a ≤ c) (hj : ∀ a, (κ j).p a ≤ d) :
    (FDist.pi κ).probNNReal (fun x => (∑ k, x k • v k) = t) ≤ c * d := by
  refine pi_probNNReal_le_of_two_coordinates κ hij 0 _ ?_ hi hj
  intro x hx y hy he
  let S := (Finset.univ.erase i).erase j
  have hrest (k : ι) (hk : k ≠ i) (hl : k ≠ j) : x k = y k := by
    have h := congrFun he k
    simpa [Function.update_of_ne hk, Function.update_of_ne hl] using h
  have hsum : (∑ k ∈ S, x k • v k) = ∑ k ∈ S, y k • v k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hmem : k ≠ j ∧ k ≠ i := by simpa [S] using hk
    rw [hrest k hmem.2 hmem.1]
  have hsplit (z : ι → K) :
      (∑ k, z k • v k) = (∑ k ∈ S, z k • v k) + (z i • v i + z j • v j) := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [S, add_comm, add_assoc]
  have hh : (∑ k, x k • v k) = ∑ k, y k • v k :=
    (show (∑ k, x k • v k) = t from hx).trans (show (∑ k, y k • v k) = t from hy).symm
  rw [hsplit, hsplit, hsum] at hh
  have hxy : (x i, x j) = (y i, y j) := hlin (add_left_cancel hh)
  funext k
  by_cases hk : k = i
  · subst k
    exact congrArg Prod.fst hxy
  · by_cases hl : k = j
    · subst k
      exact congrArg Prod.snd hxy
    · exact hrest k hk hl

end

end Probability.FDist
