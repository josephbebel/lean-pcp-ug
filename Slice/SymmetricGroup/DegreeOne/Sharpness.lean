import Slice.SymmetricGroup.DegreeOne.Bridge

/-!
# Sharpness of the degree-one loss

The shifted dictator `1_{π(i) = i} - 1/2` witnesses that the uniform degree-one loss `4` in
`analyticallyGlobal_degree_one_of_pseudoRandom` cannot be lowered.
-/

namespace Slice.SymmetricGroup

open Finset UniqueGames.RichGames DegreeOneBridge
open scoped BigOperators

noncomputable section

/-- The shifted dictator `π ↦ 1_{π(i) = i} - 1/2`, a degree-one function with `F² = 1/4`. -/
def shiftedDictator {n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin n)) : ℝ :=
  (if π i = i then 1 else 0) - 1 / 2

/-- The centered indicator vector `r ↦ 1_{r = i} - 1/n`. -/
def dictatorCenteredVector {n : ℕ} (i r : Fin n) : ℝ :=
  (if r = i then 1 else 0) - 1 / (n : ℝ)

/-- The rank-one doubly normalized matrix `(r, s) ↦ v_r v_s`, with `v` the centered indicator of
`i`; it is the degree-one part of the shifted dictator (`shiftedDictator_decomposition`). -/
def dictatorCenteredMatrix {n : ℕ} (i r s : Fin n) : ℝ :=
  dictatorCenteredVector i r * dictatorCenteredVector i s

theorem sum_dictatorCenteredVector {n : ℕ} (i : Fin n) :
    ∑ r, dictatorCenteredVector i r = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  simp [dictatorCenteredVector, Finset.sum_sub_distrib, hn]

theorem dictatorCenteredMatrix_normalized {n : ℕ} (i : Fin n) :
    (∀ r, ∑ s, dictatorCenteredMatrix i r s = 0) ∧
    (∀ s, ∑ r, dictatorCenteredMatrix i r s = 0) := by
  constructor
  · intro r
    simp only [dictatorCenteredMatrix, ← Finset.mul_sum, sum_dictatorCenteredVector, mul_zero]
  · intro s
    simp only [dictatorCenteredMatrix, ← Finset.sum_mul, sum_dictatorCenteredVector, zero_mul]

theorem shiftedDictator_decomposition {n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin n)) :
    shiftedDictator i π = (1 / (n : ℝ) - 1 / 2) +
      ∑ r, dictatorCenteredMatrix i r (π r) := by
  have hsum : ∑ r, dictatorCenteredVector i (π r) = 0 := by
    rw [Equiv.sum_comp π, sum_dictatorCenteredVector]
  have hlinear : ∑ r, dictatorCenteredMatrix i r (π r) =
      dictatorCenteredVector i (π i) := by
    calc
      _ = ∑ r, ((if r = i then dictatorCenteredVector i (π r) else 0) -
          (1 / (n : ℝ)) * dictatorCenteredVector i (π r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        unfold dictatorCenteredMatrix
        unfold dictatorCenteredVector
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
        simp
  rw [hlinear]
  unfold shiftedDictator dictatorCenteredVector
  ring

theorem shiftedDictator_sq {n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin n)) :
    shiftedDictator i π ^ 2 = 1 / 4 := by
  unfold shiftedDictator
  split_ifs <;> norm_num

theorem shiftedDictator_permCondSq {k n : ℕ} (i : Fin n) (S T : OrderedTuple k n) :
    permCondSq (shiftedDictator i) S T = 1 / 4 := by
  classical
  let U := univ.filter fun π : Equiv.Perm (Fin n) => ∀ a, π (S.1 a) = T.1 a
  have hU : U.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple S T
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩⟩
  have hc : (U.card : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Finset.card_pos.mpr hU))
  change (∑ π ∈ U, shiftedDictator i π ^ 2) / (U.card : ℝ) = 1 / 4
  simp only [shiftedDictator_sq, sum_const, nsmul_eq_mul]
  field_simp

theorem shiftedDictator_mem_degree_one {n : ℕ} (i : Fin n) :
    shiftedDictator i ∈ permDegreeLE n 1 := by
  classical
  have hconst : (fun _ : Equiv.Perm (Fin n) => (1 : ℝ)) ∈ permDegreeLE n 1 := by
    apply Submodule.subset_span
    refine ⟨0, by omega, emptyTuple, emptyTuple, ?_⟩
    funext π
    simp [permMonomial]
  have hind : (fun π : Equiv.Perm (Fin n) => if π i = i then (1 : ℝ) else 0) ∈
      permDegreeLE n 1 := by
    apply Submodule.subset_span
    refine ⟨1, le_rfl, orderedTupleSingleton i, orderedTupleSingleton i, ?_⟩
    funext π
    simp [permMonomial, orderedTupleSingleton]
  have h := (permDegreeLE n 1).sub_mem hind
    ((permDegreeLE n 1).smul_mem (1 / 2 : ℝ) hconst)
  simp only [Pi.smul_def, smul_eq_mul, mul_one, Pi.sub_def] at h
  exact h

/-- For every layered normalized representation `a` of the shifted dictator, the analytic
influence at the singleton pair `((i), (i))` is `(1 - 1/n)⁴`. -/
theorem shiftedDictator_analytic_singleton {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ)
    (hrep : IsLayeredNormalizedRepresentation 1 (shiftedDictator i) a) :
    permAnalyticInfluence 1 a (orderedTupleSingleton i) (orderedTupleSingleton i) =
      (1 - 1 / (n : ℝ)) ^ 4 := by
  classical
  obtain ⟨c, hdecomp⟩ := degreeOne_decomposition hrep
  let A := degreeOneMatrix (a 1)
  have hrow : ∀ r, ∑ s, A r s = 0 :=
    fun r => target_sum_zero_degreeOne (a 1) (hrep.1 1) r
  have hcol : ∀ s, ∑ r, A r s = 0 :=
    fun s => source_sum_zero_degreeOne (a 1) (hrep.1 1) s
  have hm := dictatorCenteredMatrix_normalized i
  have hc : c = 1 / (n : ℝ) - 1 / 2 := by
    exact (degreeOne_mean_eq_constant c (shiftedDictator i) A hdecomp hrow).symm.trans
      (degreeOne_mean_eq_constant (1 / (n : ℝ) - 1 / 2) (shiftedDictator i)
        (dictatorCenteredMatrix i) (shiftedDictator_decomposition i) hm.1)
  have hcond := degreeOne_conditional_mean hn c A i i hrow hcol
  have hex := degreeOne_conditional_mean hn (1 / (n : ℝ) - 1 / 2)
    (dictatorCenteredMatrix i) i i hm.1 hm.2
  have hsum :
      (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => π i = i),
        (c + ∑ r, A r (π r))) =
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => π i = i),
        ((1 / (n : ℝ) - 1 / 2) + ∑ r, dictatorCenteredMatrix i r (π r)) := by
    apply Finset.sum_congr rfl
    intro π hπ
    exact (hdecomp π).symm.trans (shiftedDictator_decomposition i π)
  rw [hsum, hex, hc] at hcond
  have hB : 0 < ((univ.erase i : Finset (Fin n)).card : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show 0 < n - 1 by omega)
  have hfactor : ((((univ.erase i).card : ℝ) + 1) / ((univ.erase i).card : ℝ)) ≠ 0 := by
    positivity
  have hentry : A i i = dictatorCenteredMatrix i i i := by
    apply mul_left_cancel₀ hfactor
    linarith
  rw [degreeOne_analytic_singleton_eq_entry_sq]
  change A i i ^ 2 = _
  rw [hentry]
  simp only [dictatorCenteredMatrix, dictatorCenteredVector, ite_true]
  ring

/-- The loss `4` in `analyticallyGlobal_degree_one_of_pseudoRandom` is sharp: for every `K < 4`
there are `n ≥ 11` and a degree-one `F` on `S_n` with a layered normalized representation `a` such
that `F` is `1/4`-pseudo-random but `a` is not `K/4`-analytically global. -/
theorem exists_degreeOne_counterexample_of_lt_four (K : ℝ) (hK : K < 4) :
    ∃ (n : ℕ), 11 ≤ n ∧ ∃ (F : Equiv.Perm (Fin n) → ℝ)
      (a : ∀ k, OrderedTuple k n → OrderedTuple k n → ℝ),
      IsLayeredNormalizedRepresentation 1 F a ∧ IsPseudoRandomPerm 1 (1 / 4) F ∧
        ¬ IsAnalyticallyGlobal 1 (K / 4) a := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (max (10 : ℝ) (16 / (4 - K)))
  have hten : (10 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn11 : 11 ≤ n := by exact_mod_cast hten
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hgap : 0 < 4 - K := by linarith
  have hsize : 16 / (4 - K) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hsmall : (16 : ℝ) * (1 / (n : ℝ)) < 4 - K := by
    have h := (div_lt_iff₀ hgap).mp hsize
    rw [mul_one_div]
    apply (div_lt_iff₀ hnpos).mpr
    nlinarith
  have hq : (1 : ℝ) / n ≤ 1 := by
    apply (div_le_iff₀ hnpos).mpr
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hbern := one_add_mul_le_pow (a := -((1 : ℝ) / n)) (by linarith :
    (-2 : ℝ) ≤ -(1 / (n : ℝ))) 4
  have hlower : 1 - 4 * ((1 : ℝ) / n) ≤ (1 - 1 / (n : ℝ)) ^ 4 := by
    norm_num at hbern
    simp only [one_div, sub_eq_add_neg]
    linarith only [hbern]
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := exists_isLayeredNormalizedRepresentation 1 (shiftedDictator i)
    (shiftedDictator_mem_degree_one i)
  refine ⟨n, hn11, shiftedDictator i, a, ha, ?_, ?_⟩
  · intro S T
    exact (shiftedDictator_permCondSq i S T).le
  · intro hglobal
    have hentry := hglobal 1 (orderedTupleSingleton i) (orderedTupleSingleton i)
    rw [shiftedDictator_analytic_singleton (by omega) i a ha] at hentry
    linarith

end
end Slice.SymmetricGroup
