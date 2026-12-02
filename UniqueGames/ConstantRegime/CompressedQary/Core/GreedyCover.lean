import UniqueGames.LongCode.Basic

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.GreedyCover

Finite weighted dense-set covering lemmas for the quotient-patch stitching route.

The main greedy cover theorem rests on the elementary fact that a random point hits at least a
`p` fraction of the currently uncovered weighted mass on average.  This file formalizes that
reusable averaging step without any quotient-specific structure.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Weighted mass of constraints not hit by the current list `S`. -/
def finiteDenseSetUncoveredMass {Ω I : Type*} [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) (S : Finset Ω) : ℝ := by
  classical
  exact ∑ i : I, if Disjoint S (C i) then (w i : ℝ) else 0

/-- The uncovered mass is nonnegative. -/
lemma finiteDenseSetUncoveredMass_nonneg
    {Ω I : Type*} [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) (S : Finset Ω) :
    0 ≤ finiteDenseSetUncoveredMass w C S := by
  classical
  unfold finiteDenseSetUncoveredMass
  apply Finset.sum_nonneg
  intro i _
  by_cases h : Disjoint S (C i)
  · simp [h]
  · simp [h]

/-- Before any point is chosen, all constraint mass is uncovered. -/
lemma finiteDenseSetUncoveredMass_empty
    {Ω I : Type*} [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) :
    finiteDenseSetUncoveredMass w C ∅ = ∑ i : I, (w i : ℝ) := by
  classical
  unfold finiteDenseSetUncoveredMass
  simp

/-- A finite average is bounded above by at least one point value. -/
theorem exists_avg_le_value {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∃ ω : Ω, Probability.avg f ≤ f ω := by
  classical
  by_contra hnone
  push Not at hnone
  have hnonempty : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
  have hlt : (∑ ω : Ω, f ω) < ∑ _ω : Ω, Probability.avg f := by
    apply Finset.sum_lt_sum
    · intro ω _
      exact (hnone ω).le
    · rcases hnonempty with ⟨ω, hω⟩
      exact ⟨ω, hω, hnone ω⟩
  unfold Probability.avg at hlt
  have hcard_pos_nat : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr inferInstance
  have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast hcard_pos_nat
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  field_simp [ne_of_gt hcard_pos] at hlt
  change (∑ ω : Ω, f ω) * (Fintype.card Ω : ℝ) <
      (∑ ω : Ω, f ω) * (Fintype.card Ω : ℝ) at hlt
  exact (lt_irrefl _ hlt)

/-- Summing a constant over a finite-set indicator gives cardinality times the constant. -/
lemma finite_dense_sets_sum_indicator_const_eq_card_mul
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (C : Finset Ω) (a : ℝ) :
    (∑ ω : Ω, if ω ∈ C then a else 0) = (C.card : ℝ) * a := by
  classical
  have hfilter : ((Finset.univ : Finset Ω).filter (fun ω => ω ∈ C)) = C := by
    ext ω
    simp
  calc
    (∑ ω : Ω, if ω ∈ C then a else 0)
        = ((Finset.univ : Finset Ω).filter (fun ω => ω ∈ C)).sum (fun _ => a) := by
          rw [Finset.sum_filter]
    _ = (C.card : ℝ) * a := by
          simp [hfilter]

/--
Exact weighted hit average for a finite family of target sets.

The average, over `ω : Ω`, of the total weight of sets containing `ω` is the weighted sum of the
set densities.  This is the double-counting identity used at each step of the greedy cover.
-/
lemma finite_dense_sets_average_hit_eq
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) :
    Probability.avg (fun ω : Ω => ∑ i : I, if ω ∈ C i then (w i : ℝ) else 0) =
      ∑ i : I, ((C i).card / (Fintype.card Ω : ℝ)) * (w i : ℝ) := by
  classical
  have hcard_pos_nat : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr inferInstance
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard_pos_nat)
  unfold Probability.avg
  calc
    (∑ ω : Ω, ∑ i : I, if ω ∈ C i then (w i : ℝ) else 0) /
          (Fintype.card Ω : ℝ)
        = (∑ i : I, ∑ ω : Ω, if ω ∈ C i then (w i : ℝ) else 0) /
            (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_comm]
    _ = (∑ i : I, (C i).card * (w i : ℝ)) / (Fintype.card Ω : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          exact finite_dense_sets_sum_indicator_const_eq_card_mul (C i) (w i : ℝ)
    _ = ∑ i : I, ((C i).card / (Fintype.card Ω : ℝ)) * (w i : ℝ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          field_simp [hcard_ne]

/--
If each `C i` has density at least `p`, then a random point hits at least a `p` fraction of the
total weighted mass on average.

This is the core averaging lemma behind the finite dense-set greedy hitting theorem.
-/
theorem finite_dense_sets_average_hit_ge
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) {p : ℝ}
    (hdense : ∀ i : I, p ≤ (C i).card / (Fintype.card Ω : ℝ)) :
    p * (∑ i : I, (w i : ℝ)) ≤
      Probability.avg (fun ω : Ω => ∑ i : I, if ω ∈ C i then (w i : ℝ) else 0) := by
  classical
  rw [finite_dense_sets_average_hit_eq w C]
  calc
    p * (∑ i : I, (w i : ℝ)) = ∑ i : I, p * (w i : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i : I, ((C i).card / (Fintype.card Ω : ℝ)) * (w i : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hdense i) (NNReal.coe_nonneg (w i))

/--
If each `C i` has density at least `p`, then some point hits at least a `p` fraction of the
total weighted mass.

This is the point-selection step used by the greedy dense-set cover.
-/
theorem finite_dense_sets_exists_heavy_hit
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) {p : ℝ}
    (hdense : ∀ i : I, p ≤ (C i).card / (Fintype.card Ω : ℝ)) :
    ∃ ω : Ω,
      p * (∑ i : I, (w i : ℝ)) ≤
        ∑ i : I, if ω ∈ C i then (w i : ℝ) else 0 := by
  classical
  have havg := finite_dense_sets_average_hit_ge w C hdense
  rcases exists_avg_le_value
      (fun ω : Ω => ∑ i : I, if ω ∈ C i then (w i : ℝ) else 0) with ⟨ω, hω⟩
  exact ⟨ω, le_trans havg hω⟩

/--
After inserting `ω`, the old uncovered mass splits into the new uncovered mass plus the mass
newly hit by `ω`.
-/
lemma finiteDenseSetUncoveredMass_insert_add_hit
    {Ω I : Type*} [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) (S : Finset Ω) (ω : Ω) :
    finiteDenseSetUncoveredMass w C (insert ω S) +
        (∑ i : I, if Disjoint S (C i) then
          (if ω ∈ C i then (w i : ℝ) else 0) else 0) =
      finiteDenseSetUncoveredMass w C S := by
  classical
  unfold finiteDenseSetUncoveredMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hS : Disjoint S (C i)
  · by_cases hω : ω ∈ C i
    · have hnew : ¬ Disjoint (insert ω S) (C i) := by
        rw [Finset.disjoint_left]
        intro hdisj
        exact hdisj (Finset.mem_insert_self ω S) hω
      simp only [hS, hω, hnew, ite_true, ite_false, zero_add]
    · have hnew : Disjoint (insert ω S) (C i) := by
        rw [Finset.disjoint_left]
        intro a ha
        rw [Finset.mem_insert] at ha
        rcases ha with rfl | haS
        · exact hω
        · exact (Finset.disjoint_left.mp hS) haS
      simp only [hS, hω, hnew, ite_true, ite_false, add_zero]
  · have hnew : ¬ Disjoint (insert ω S) (C i) := by
      intro hnew
      have hSold : Disjoint S (C i) := by
        rw [Finset.disjoint_left]
        intro a haS
        exact (Finset.disjoint_left.mp hnew) (Finset.mem_insert_of_mem haS)
      exact hS hSold
    simp only [hS, hnew, ite_false, add_zero]

/--
If the current uncovered mass is still at least `α` times the total mass, then one more point can
reduce uncovered mass by at least `p * α` times the total mass.
-/
lemma finite_dense_sets_exists_insert_uncoveredMass_le_sub
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) {p α : ℝ}
    (hp0 : 0 ≤ p)
    (hdense : ∀ i : I, p ≤ (C i).card / (Fintype.card Ω : ℝ))
    (S : Finset Ω)
    (hlarge : α * (∑ i : I, (w i : ℝ)) ≤ finiteDenseSetUncoveredMass w C S) :
    ∃ ω : Ω,
      finiteDenseSetUncoveredMass w C (insert ω S) ≤
        finiteDenseSetUncoveredMass w C S - p * α * (∑ i : I, (w i : ℝ)) := by
  classical
  let wS : I → NNReal := fun i => if Disjoint S (C i) then w i else 0
  have hmass : (∑ i : I, (wS i : ℝ)) = finiteDenseSetUncoveredMass w C S := by
    unfold finiteDenseSetUncoveredMass
    apply Finset.sum_congr rfl
    intro i _
    by_cases hS : Disjoint S (C i) <;> simp [wS, hS]
  rcases finite_dense_sets_exists_heavy_hit wS C hdense with ⟨ω, hhit⟩
  refine ⟨ω, ?_⟩
  have hhit' :
      p * finiteDenseSetUncoveredMass w C S ≤
        ∑ i : I, if ω ∈ C i then (wS i : ℝ) else 0 := by
    rw [← hmass]
    exact hhit
  have htarget_le_hit :
      p * α * (∑ i : I, (w i : ℝ)) ≤
        ∑ i : I, if Disjoint S (C i) then
          (if ω ∈ C i then (w i : ℝ) else 0) else 0 := by
    have hp_large :
        p * (α * (∑ i : I, (w i : ℝ))) ≤
          p * finiteDenseSetUncoveredMass w C S :=
      mul_le_mul_of_nonneg_left hlarge hp0
    have hhit_eq :
        (∑ i : I, if ω ∈ C i then (wS i : ℝ) else 0) =
          ∑ i : I, if Disjoint S (C i) then
            (if ω ∈ C i then (w i : ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hS : Disjoint S (C i) <;>
        by_cases hω : ω ∈ C i <;>
          simp [wS, hS, hω]
    rw [hhit_eq] at hhit'
    nlinarith
  have hdecomp := finiteDenseSetUncoveredMass_insert_add_hit w C S ω
  nlinarith

/--
Finite greedy dense-set hitting theorem.

If every target set has density at least `p`, then a list of at most
`ceil (1 / (p * α)) + 1` points misses at most an `α` fraction of the total weighted mass.
-/
theorem finite_dense_sets_greedy_hitting_relative
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype I]
    (w : I → NNReal) (C : I → Finset Ω) {p α : ℝ}
    (hp0 : 0 < p) (hα0 : 0 < α)
    (hdense : ∀ i : I, p ≤ (C i).card / (Fintype.card Ω : ℝ)) :
    ∃ S : Finset Ω,
      S.card ≤ Nat.ceil (1 / (p * α)) + 1 ∧
      finiteDenseSetUncoveredMass w C S ≤ α * (∑ i : I, (w i : ℝ)) := by
  classical
  let M : ℝ := ∑ i : I, (w i : ℝ)
  let beta : ℝ := p * α * M
  have hM_nonneg : 0 ≤ M := by
    exact Finset.sum_nonneg (fun i _ => NNReal.coe_nonneg (w i))
  have haux : ∀ k : ℕ,
      ∃ S : Finset Ω,
        S.card ≤ k ∧
          (finiteDenseSetUncoveredMass w C S ≤ α * M ∨
            finiteDenseSetUncoveredMass w C S ≤ M - (k : ℝ) * beta) := by
    intro k
    induction k with
    | zero =>
        refine ⟨∅, ?_, ?_⟩
        · simp
        · right
          simp [finiteDenseSetUncoveredMass_empty, M]
    | succ k ih =>
        rcases ih with ⟨S, hcard, hdone | hdrop⟩
        · refine ⟨S, ?_, Or.inl hdone⟩
          exact le_trans hcard (Nat.le_succ k)
        · by_cases hdone : finiteDenseSetUncoveredMass w C S ≤ α * M
          · refine ⟨S, ?_, Or.inl hdone⟩
            exact le_trans hcard (Nat.le_succ k)
          · have hlarge :
                α * (∑ i : I, (w i : ℝ)) ≤ finiteDenseSetUncoveredMass w C S := by
              dsimp [M] at hdone ⊢
              exact le_of_lt (lt_of_not_ge hdone)
            rcases finite_dense_sets_exists_insert_uncoveredMass_le_sub
                w C (le_of_lt hp0) hdense S hlarge with ⟨ω, hω⟩
            refine ⟨insert ω S, ?_, Or.inr ?_⟩
            · calc
                (insert ω S).card ≤ S.card + 1 := Finset.card_insert_le ω S
                _ ≤ k + 1 := Nat.add_le_add_right hcard 1
            · have hstep :
                  finiteDenseSetUncoveredMass w C (insert ω S) ≤
                    (M - (k : ℝ) * beta) - beta := by
                exact le_trans hω (sub_le_sub_right hdrop beta)
              calc
                finiteDenseSetUncoveredMass w C (insert ω S) ≤
                    (M - (k : ℝ) * beta) - beta := hstep
                _ = M - ((Nat.succ k : ℕ) : ℝ) * beta := by
                    norm_num
                    ring
  let N : ℕ := Nat.ceil (1 / (p * α)) + 1
  rcases haux N with ⟨S, hcard, hdone | hdrop⟩
  · exact ⟨S, hcard, by dsimp [M] at hdone; exact hdone⟩
  · refine ⟨S, hcard, ?_⟩
    have hpα_pos : 0 < p * α := mul_pos hp0 hα0
    have hceil : (1 / (p * α) : ℝ) ≤ (Nat.ceil (1 / (p * α)) : ℝ) :=
      Nat.le_ceil _
    have hN_ge : (1 / (p * α) : ℝ) ≤ (N : ℝ) := by
      dsimp [N]
      exact le_trans hceil (by norm_num)
    have hNpa : 1 ≤ (N : ℝ) * (p * α) := by
      have := mul_le_mul_of_nonneg_right hN_ge (le_of_lt hpα_pos)
      field_simp [ne_of_gt hpα_pos] at this
      nlinarith
    have hfinal : M - (N : ℝ) * beta ≤ α * M := by
      dsimp [beta]
      nlinarith [hNpa, hM_nonneg, le_of_lt hα0]
    dsimp [M] at hdrop hfinal ⊢
    exact le_trans hdrop hfinal

end

end UniqueGames.ConstantRegime
