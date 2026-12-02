import Invariance.FKMW.Applications.Defs
import Invariance.FKMW.SliceToCube.InfluenceTransfer

/-!
# Wimmer's slice-junta lemma

Lemma 8.3 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (Wimmer,
Proposition 5.3; Filmus, Lemma 5.2): for `f` on the slice and `τ > 0` there is `J ⊆ [n]` of size
`O(Inf^s[f]/τ)` such that `Inf^s_{ij}[f] < τ` whenever `i, j ∉ J` (`slice_junta_lemma`).

Proof (a Markov variant of Wimmer's matching argument): the triangle inequality
`Inf_{ij} ≤ 9/2 (Inf_{ik} + Inf_{jk})` (`pairwise_triangle`) shows that `Inf_{ij} ≥ τ` forces
`Inf_i + Inf_j ≥ (n-2)/n · 2τ/9`, so one of `i, j` has single-coordinate influence `≥ τ/27` when
`n ≥ 3`; take `J = {i : Inf_i ≥ τ/27}` and apply Markov.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability Slice

open scoped BigOperators

noncomputable section

section Triangle

variable {n r : ℕ}

lemma avg_add' {α : Type*} [Fintype α] (u v : α → ℝ) :
    avg (fun x => u x + v x) = avg u + avg v := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

lemma avg_const_mul' {α : Type*} [Fintype α] (c : ℝ) (u : α → ℝ) :
    avg (fun x => c * u x) = c * avg u := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_le_avg' {α : Type*} [Fintype α] {u v : α → ℝ} (h : ∀ x, u x ≤ v x) :
    avg u ≤ avg v := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma avg_nonneg' {α : Type*} [Fintype α] {u : α → ℝ} (h : ∀ x, 0 ≤ u x) : 0 ≤ avg u := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

lemma avg_smul_perm' (σ : Equiv.Perm (Fin n)) (g : Slice n r → ℝ) :
    avg (fun S : Slice n r => g (σ • S)) = avg g :=
  avg_perm_invariant (MulAction.toPermHom (Equiv.Perm (Fin n)) (Slice n r) σ) g

/-- `‖f - f ∘ σ‖²` on the slice, for a permutation `σ` of the coordinates. -/
def permDiff (f : Slice n r → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  avg (fun S : Slice n r => (f S - f (σ • S)) ^ 2)

lemma permDiff_triple (f : Slice n r → ℝ) (a b : Equiv.Perm (Fin n)) :
    permDiff f (a * b * a) ≤ 3 * (2 * permDiff f a + permDiff f b) := by
  unfold permDiff
  have h1 : avg (fun S : Slice n r => (f (a • S) - f (b • (a • S))) ^ 2) =
      avg (fun S : Slice n r => (f S - f (b • S)) ^ 2) :=
    avg_smul_perm' a (fun y => (f y - f (b • y)) ^ 2)
  have h2 : avg (fun S : Slice n r => (f (b • (a • S)) - f (a • (b • (a • S)))) ^ 2) =
      avg (fun S : Slice n r => (f S - f (a • S)) ^ 2) := by
    have := avg_smul_perm' (n := n) (r := r) (b * a) (fun y => (f y - f (a • y)) ^ 2)
    simpa [mul_smul] using this
  have hle : avg (fun S : Slice n r => (f S - f ((a * b * a) • S)) ^ 2) ≤
      avg (fun S : Slice n r => 3 * ((f S - f (a • S)) ^ 2 + (f (a • S) - f (b • (a • S))) ^ 2 +
        (f (b • (a • S)) - f (a • (b • (a • S)))) ^ 2)) := by
    refine avg_le_avg' fun S => ?_
    have : (a * b * a) • S = a • (b • (a • S)) := by simp [mul_smul]
    rw [this]
    nlinarith [sq_nonneg ((f S - f (a • S)) - (f (a • S) - f (b • (a • S)))),
      sq_nonneg ((f (a • S) - f (b • (a • S))) -
        (f (b • (a • S)) - f (a • (b • (a • S))))),
      sq_nonneg ((f S - f (a • S)) -
        (f (b • (a • S)) - f (a • (b • (a • S)))))]
  refine hle.trans ?_
  rw [avg_const_mul', avg_add', avg_add', h1, h2]
  linarith

lemma swap_conj {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) :
    Equiv.swap i k * Equiv.swap j k * Equiv.swap i k = Equiv.swap i j := by
  have h := Equiv.swap_apply_apply (Equiv.swap i k) j k
  rw [Equiv.swap_apply_of_ne_of_ne hij.symm hjk, Equiv.swap_apply_right, Equiv.swap_inv] at h
  rw [Equiv.swap_comm i j]
  exact h.symm

lemma pairwise_eq_permDiff (f : Slice n r → ℝ) (i j : Fin n) :
    pairwiseSliceInfluence f i j = permDiff f (Equiv.swap i j) :=
  pairwiseSliceInfluence_eq_avg_sub_permOnSlice_swap_sq f i j

lemma pairwise_nonneg' (f : Slice n r → ℝ) (i j : Fin n) :
    0 ≤ pairwiseSliceInfluence f i j := by
  rw [pairwise_eq_permDiff]
  exact avg_nonneg' fun S => sq_nonneg _

lemma pairwise_comm' (f : Slice n r → ℝ) (i j : Fin n) :
    pairwiseSliceInfluence f i j = pairwiseSliceInfluence f j i := by
  rw [pairwise_eq_permDiff, pairwise_eq_permDiff, Equiv.swap_comm]

lemma pairwise_self' (f : Slice n r → ℝ) (i : Fin n) : pairwiseSliceInfluence f i i = 0 := by
  rw [pairwise_eq_permDiff]
  have h : ∀ S : Slice n r, (Equiv.swap i i) • S = S := fun S => by
    rw [Equiv.swap_self]
    exact permOnSlice_one S
  unfold permDiff
  have h0 : (fun S : Slice n r => (f S - f ((Equiv.swap i i) • S)) ^ 2) = fun _ => 0 :=
    funext fun S => by rw [h S]; ring
  rw [h0]
  simp [avg]

/-- Triangle inequality for pairwise influences: for distinct `i, j, k`,
`Inf_{ij}[f] ≤ 9/2 (Inf_{ik}[f] + Inf_{jk}[f])`. -/
theorem pairwise_triangle (f : Slice n r → ℝ) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    pairwiseSliceInfluence f i j ≤
      9 / 2 * (pairwiseSliceInfluence f i k + pairwiseSliceInfluence f j k) := by
  have h1 := permDiff_triple f (Equiv.swap i k) (Equiv.swap j k)
  have h2 := permDiff_triple f (Equiv.swap j k) (Equiv.swap i k)
  rw [swap_conj hij hjk] at h1
  rw [show Equiv.swap j k * Equiv.swap i k * Equiv.swap j k = Equiv.swap i j by
    have := swap_conj hij.symm hik
    rw [Equiv.swap_comm j i] at this
    exact this] at h2
  simp only [← pairwise_eq_permDiff] at h1 h2
  linarith

end Triangle

section Junta

variable {n r : ℕ}

lemma sliceInfluence_nonneg' (f : Slice n r → ℝ) (i : Fin n) : 0 ≤ sliceInfluence f i := by
  unfold sliceInfluence
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => pairwise_nonneg' f i j)

lemma sum_sliceInfluence_nonneg (f : Slice n r → ℝ) : 0 ≤ ∑ i : Fin n, sliceInfluence f i :=
  Finset.sum_nonneg fun i _ => sliceInfluence_nonneg' f i

/-- If `Inf_{ij} ≥ τ` and `n ≥ 3` then one of `i, j` has `Inf_i ≥ τ/27`. -/
lemma exists_heavy_of_pairwise_ge (f : Slice n r → ℝ) (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j)
    {τ : ℝ} (hτ : 0 < τ) (h : τ ≤ pairwiseSliceInfluence f i j) :
    τ / 27 ≤ sliceInfluence f i ∨ τ / 27 ≤ sliceInfluence f j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hi, hj⟩ := hcon
  set K : Finset (Fin n) := (Finset.univ.erase i).erase j with hK
  have hKcard : K.card = n - 2 := by
    rw [hK, Finset.card_erase_of_mem (by simp [hij.symm]), Finset.card_erase_of_mem (by simp)]
    simp; omega
  have hterm : ∀ k ∈ K, pairwiseSliceInfluence f i j ≤
      9 / 2 * (pairwiseSliceInfluence f i k + pairwiseSliceInfluence f j k) := by
    intro k hk
    simp only [hK, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact pairwise_triangle f hij (Ne.symm hk.2) (Ne.symm hk.1)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, hKcard, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hKi : ∑ k ∈ K, pairwiseSliceInfluence f i k ≤ ∑ k, pairwiseSliceInfluence f i k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => pairwise_nonneg' f i k
  have hKj : ∑ k ∈ K, pairwiseSliceInfluence f j k ≤ ∑ k, pairwiseSliceInfluence f j k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => pairwise_nonneg' f j k
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hInfi : ∑ k, pairwiseSliceInfluence f i k = n * sliceInfluence f i := by
    unfold sliceInfluence; field_simp
  have hInfj : ∑ k, pairwiseSliceInfluence f j k = n * sliceInfluence f j := by
    unfold sliceInfluence; field_simp
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [nsmul_eq_mul, Nat.cast_sub (by omega)] at hsum
  push_cast at hsum
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ n - 2)]

/-- **Wimmer's lemma** (Lemma 8.3). There is an absolute constant `C` (here `27`) such that for
every slice function `f` and every `τ > 0` there is a set `J` with `|J| ≤ C · Inf^s[f]/τ`, where
`Inf^s[f] = ∑_i Inf^s_i[f]`, and `Inf^s_{ij}[f] < τ` for all `i, j ∉ J`. -/
theorem slice_junta_lemma :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r : ℕ} (f : Slice n r → ℝ) (τ : ℝ), 0 < τ →
      ∃ J : Finset (Fin n),
        (J.card : ℝ) ≤ C * (∑ i : Fin n, sliceInfluence f i) / τ ∧
        ∀ i j : Fin n, i ∉ J → j ∉ J → pairwiseSliceInfluence f i j < τ := by
  refine ⟨27, by norm_num, ?_⟩
  intro n r f τ hτ
  set T : ℝ := ∑ i : Fin n, sliceInfluence f i with hT
  have hT0 : 0 ≤ T := sum_sliceInfluence_nonneg f
  by_cases hs : n ≤ 2 ∧ τ ≤ T
  · refine ⟨Finset.univ, ?_, fun i _ hi => absurd (Finset.mem_univ i) hi⟩
    rw [Finset.card_univ, Fintype.card_fin]
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hs.1
    rw [le_div_iff₀ hτ]
    nlinarith [hs.2]
  · set J : Finset (Fin n) := Finset.univ.filter fun i => τ / 27 ≤ sliceInfluence f i with hJ
    refine ⟨J, ?_, ?_⟩
    · have hmk : (J.card : ℝ) * (τ / 27) ≤ T := by
        calc (J.card : ℝ) * (τ / 27) = ∑ _i ∈ J, τ / 27 := by simp
          _ ≤ ∑ i ∈ J, sliceInfluence f i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
          _ ≤ T := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => sliceInfluence_nonneg' f i
      rw [le_div_iff₀ hτ]
      nlinarith
    · intro i j hi hj
      by_contra hcon
      push Not at hcon
      have hij : i ≠ j := by
        rintro rfl
        rw [pairwise_self'] at hcon
        linarith
      by_cases hn : 3 ≤ n
      · rcases exists_heavy_of_pairwise_ge f hn hij hτ hcon with h | h
        · exact hi (by simp [hJ, h])
        · exact hj (by simp [hJ, h])
      · -- n ≤ 2: `Inf_{ij} ≤ T`, so `τ ≤ T`, contradicting `hs`.
        apply hs
        refine ⟨by omega, hcon.trans ?_⟩
        have hn0 : 0 < n := Fin.pos i
        have hpair : ∑ a ∈ ({i, j} : Finset (Fin n)), ∑ b, pairwiseSliceInfluence f a b ≤
            ∑ a, ∑ b, pairwiseSliceInfluence f a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun a _ _ => Finset.sum_nonneg fun b _ => pairwise_nonneg' f a b
        rw [Finset.sum_pair hij] at hpair
        have hi1 : pairwiseSliceInfluence f i j ≤ ∑ b, pairwiseSliceInfluence f i b :=
          Finset.single_le_sum (f := fun b => pairwiseSliceInfluence f i b)
            (fun b _ => pairwise_nonneg' f i b) (Finset.mem_univ j)
        have hj1 : pairwiseSliceInfluence f j i ≤ ∑ b, pairwiseSliceInfluence f j b :=
          Finset.single_le_sum (f := fun b => pairwiseSliceInfluence f j b)
            (fun b _ => pairwise_nonneg' f j b) (Finset.mem_univ i)
        rw [pairwise_comm' f j i] at hj1
        have hTeq : T = (1 / (n : ℝ)) * ∑ a, ∑ b, pairwiseSliceInfluence f a b := by
          rw [hT]; unfold sliceInfluence
          rw [← Finset.mul_sum]
        have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
        have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [hTeq, one_div, inv_mul_eq_div, le_div_iff₀ hnp]
        nlinarith [pairwise_nonneg' f i j]

end Junta

end

end Applications

end

end Invariance.FKMW
