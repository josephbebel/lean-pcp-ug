import UniqueGames.ConstantRegime.CompressedQary.Core.GreedyCover
import UniqueGames.AffinePatch.Basic

/-!
# UniqueGames.ConstantRegime.CompressedQary.Core.AffineFiberCover

Affine quotient-fiber density lemmas for the bounded-list stitching route.

A surjective affine quotient `F_q^m → F_q^r` has equal-size fibers.  Therefore each local
quotient value cuts out a dense affine fiber of density `1 / |F_q^r|`, independent of the ambient
dimension `m`.  This is the quotient-specific input to the finite dense-set cover.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- List size produced by the quotient-fiber greedy cover for density `1 / |F_q^r|`. -/
def quotientFiberCoverListSize (q r : ℕ) [NeZero q] (α : ℝ) : ℕ :=
  Nat.ceil (1 / ((1 / (Fintype.card (SmallLabelSpace q r) : ℝ)) * α)) + 1

/-- The quotient-fiber cover list size in the paper-facing `ceil(|F_q^r| / α) + 1` form. -/
theorem quotientFiberCoverListSize_eq_card_div
    (q r : ℕ) [NeZero q] {α : ℝ} (hα0 : 0 < α) :
    quotientFiberCoverListSize q r α =
      Nat.ceil ((Fintype.card (SmallLabelSpace q r) : ℝ) / α) + 1 := by
  unfold quotientFiberCoverListSize
  congr 2
  have hsmall_pos_nat : 0 < Fintype.card (SmallLabelSpace q r) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hsmall_ne : (Fintype.card (SmallLabelSpace q r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hsmall_pos_nat)
  have hα_ne : α ≠ 0 := ne_of_gt hα0
  field_simp [hsmall_ne, hα_ne]

section
open UniqueGames.AffineMapData

/-- Translating the input of an affine map shifts the output by the corresponding difference. -/
lemma _root_.UniqueGames.AffineMapData.eval_add_sub_eval_eq
    {q m r : ℕ} [NeZero q] (A : AffineMapData q m r)
    (z x y : AffineLabelSpace q m) :
    A.eval (z + (y - x)) = A.eval z + (A.eval y - A.eval x) := by
  ext j
  simp only [eval, Pi.add_apply, Pi.sub_apply]
  simp [mul_add, Finset.sum_add_distrib, add_comm, add_left_comm, add_assoc, sub_eq_add_neg]

end

section
open UniqueGames.QuotientPatch

/-- The type of labels in the fiber over a quotient value. -/
abbrev _root_.UniqueGames.QuotientPatch.Fiber {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a : SmallLabelSpace q r) :=
  {lam : AffineLabelSpace q m // Q.eval lam = a}

/-- The finite set of labels in the fiber over a quotient value. -/
def _root_.UniqueGames.QuotientPatch.fiberFinset {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a : SmallLabelSpace q r) :
    Finset (AffineLabelSpace q m) := by
  classical
  exact Finset.univ.filter (fun lam => Q.eval lam = a)

@[simp]
theorem _root_.UniqueGames.QuotientPatch.mem_fiberFinset_iff {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a : SmallLabelSpace q r)
    (lam : AffineLabelSpace q m) :
    lam ∈ Q.fiberFinset a ↔ Q.eval lam = a := by
  classical
  simp [fiberFinset]

/-- The finset fiber has the same cardinality as the corresponding subtype fiber. -/
theorem _root_.UniqueGames.QuotientPatch.fiberFinset_card_eq {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a : SmallLabelSpace q r) :
    (Q.fiberFinset a).card = Fintype.card (Q.Fiber a) := by
  classical
  rw [Fintype.card_subtype]
  simp [fiberFinset]

/-- Any two fibers of a surjective affine quotient are equivalent by translation. -/
def _root_.UniqueGames.QuotientPatch.fiberEquiv {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a b : SmallLabelSpace q r) :
    Q.Fiber a ≃ Q.Fiber b := by
  classical
  let x0 : AffineLabelSpace q m := Classical.choose (Q.surj a)
  have hx0 : Q.eval x0 = a := Classical.choose_spec (Q.surj a)
  let y0 : AffineLabelSpace q m := Classical.choose (Q.surj b)
  have hy0 : Q.eval y0 = b := Classical.choose_spec (Q.surj b)
  refine
    { toFun := fun z => ⟨z.1 + (y0 - x0), ?_⟩
      invFun := fun z => ⟨z.1 + (x0 - y0), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [eval, AffineMapData.eval_add_sub_eval_eq]
    change Q.eval z.1 + (Q.eval y0 - Q.eval x0) = b
    rw [z.2, hx0, hy0]
    simp
  · rw [eval, AffineMapData.eval_add_sub_eval_eq]
    change Q.eval z.1 + (Q.eval x0 - Q.eval y0) = a
    rw [z.2, hx0, hy0]
    simp
  · intro z
    ext i
    simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  · intro z
    ext i
    simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

/-- All fibers of a surjective affine quotient have equal cardinality. -/
theorem _root_.UniqueGames.QuotientPatch.fiber_card_eq {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a b : SmallLabelSpace q r) :
    Fintype.card (Q.Fiber a) = Fintype.card (Q.Fiber b) :=
  Fintype.card_congr (Q.fiberEquiv a b)

/-- The domain cardinality is the sum of the quotient-fiber cardinalities. -/
theorem _root_.UniqueGames.QuotientPatch.sum_fiber_card_eq {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) :
    (∑ a : SmallLabelSpace q r, Fintype.card (Q.Fiber a)) =
      Fintype.card (AffineLabelSpace q m) := by
  have h := Fintype.sum_fiberwise (g := Q.eval)
    (f := fun _ : AffineLabelSpace q m => (1 : ℕ))
  rw [Fintype.card_eq_sum_ones]
  rw [← h]
  congr with a
  rw [Fintype.card_eq_sum_ones]

/-- A single fiber times the quotient-space cardinality is the whole label-space cardinality. -/
theorem _root_.UniqueGames.QuotientPatch.fiber_card_mul_smallLabelSpace_card {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a : SmallLabelSpace q r) :
    Fintype.card (Q.Fiber a) * Fintype.card (SmallLabelSpace q r) =
      Fintype.card (AffineLabelSpace q m) := by
  calc
    Fintype.card (Q.Fiber a) * Fintype.card (SmallLabelSpace q r)
        = ∑ b : SmallLabelSpace q r, Fintype.card (Q.Fiber a) := by
          simp [Nat.mul_comm]
    _ = ∑ b : SmallLabelSpace q r, Fintype.card (Q.Fiber b) := by
          apply Finset.sum_congr rfl
          intro b _
          exact Q.fiber_card_eq a b
    _ = Fintype.card (AffineLabelSpace q m) := Q.sum_fiber_card_eq

/-- Exact density of a quotient fiber inside the affine label space. -/
theorem _root_.UniqueGames.QuotientPatch.fiberFinset_density {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (a : SmallLabelSpace q r) :
    ((Q.fiberFinset a).card : ℝ) / (Fintype.card (AffineLabelSpace q m) : ℝ) =
      1 / (Fintype.card (SmallLabelSpace q r) : ℝ) := by
  rw [Q.fiberFinset_card_eq a]
  have hsmall_pos : 0 < Fintype.card (SmallLabelSpace q r) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hlabel_pos : 0 < Fintype.card (AffineLabelSpace q m) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hsmall_ne : (Fintype.card (SmallLabelSpace q r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hsmall_pos)
  have hlabel_ne : (Fintype.card (AffineLabelSpace q m) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hlabel_pos)
  have hmul :
      (Fintype.card (Q.Fiber a) : ℝ) * (Fintype.card (SmallLabelSpace q r) : ℝ) =
        (Fintype.card (AffineLabelSpace q m) : ℝ) := by
    exact_mod_cast (Q.fiber_card_mul_smallLabelSpace_card a)
  field_simp [hsmall_ne, hlabel_ne]
  linarith

/-- Union of the fibers over a finite candidate list of quotient values. -/
def _root_.UniqueGames.QuotientPatch.unionFiberFinset {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) (Cand : Finset (SmallLabelSpace q r)) :
    Finset (AffineLabelSpace q m) := by
  classical
  exact Finset.univ.filter (fun lam => ∃ a ∈ Cand, Q.eval lam = a)

/-- A listed quotient value's fiber is contained in the union-fiber set. -/
theorem _root_.UniqueGames.QuotientPatch.fiberFinset_subset_unionFiberFinset {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) {Cand : Finset (SmallLabelSpace q r)}
    {a : SmallLabelSpace q r} (ha : a ∈ Cand) :
    Q.fiberFinset a ⊆ Q.unionFiberFinset Cand := by
  classical
  intro lam hlam
  rw [Q.mem_fiberFinset_iff a lam] at hlam
  simp [unionFiberFinset, ha, hlam]

/--
Any nonempty union of quotient fibers has density at least that of one fiber, namely
`1 / |F_q^r|`.
-/
theorem _root_.UniqueGames.QuotientPatch.unionFiberFinset_density_ge {q m r : ℕ} [NeZero q]
    (Q : QuotientPatch q m r) {Cand : Finset (SmallLabelSpace q r)}
    {a : SmallLabelSpace q r} (ha : a ∈ Cand) :
    1 / (Fintype.card (SmallLabelSpace q r) : ℝ) ≤
      ((Q.unionFiberFinset Cand).card : ℝ) /
        (Fintype.card (AffineLabelSpace q m) : ℝ) := by
  have hcard : (Q.fiberFinset a).card ≤ (Q.unionFiberFinset Cand).card :=
    Finset.card_le_card (Q.fiberFinset_subset_unionFiberFinset ha)
  rw [← Q.fiberFinset_density a]
  gcongr

end

/--
Quotient-fiber specialization of `finite_dense_sets_average_hit_ge`.

A random affine label hits, on average, at least a `1 / |F_q^r|` fraction of any weighted
family of quotient-fiber constraints.
-/
theorem affineQuotient_fiber_average_hit_ge
    {q m r : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (w : I → NNReal)
    (Q : I → QuotientPatch q m r)
    (a : I → SmallLabelSpace q r) :
    (1 / (Fintype.card (SmallLabelSpace q r) : ℝ)) *
        (∑ i : I, (w i : ℝ)) ≤
      Probability.avg (fun lam : AffineLabelSpace q m =>
        ∑ i : I, if (Q i).eval lam = a i then (w i : ℝ) else 0) := by
  classical
  have h :=
    finite_dense_sets_average_hit_ge
      (Ω := AffineLabelSpace q m) (I := I)
      w (fun i => (Q i).fiberFinset (a i))
      (p := 1 / (Fintype.card (SmallLabelSpace q r) : ℝ))
      (fun i => le_of_eq ((Q i).fiberFinset_density (a i)).symm)
  simpa [QuotientPatch.mem_fiberFinset_iff, SmallLabelSpace] using h

/--
Union-fiber specialization for local list decoding.

If every local candidate list is nonempty, the union of its quotient fibers still has density at
least `1 / |F_q^r|`.
-/
theorem affineQuotient_unionFiber_average_hit_ge
    {q m r : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (w : I → NNReal)
    (Q : I → QuotientPatch q m r)
    (Cand : I → Finset (SmallLabelSpace q r))
    (hCand : ∀ i : I, (Cand i).Nonempty) :
    (1 / (Fintype.card (SmallLabelSpace q r) : ℝ)) *
        (∑ i : I, (w i : ℝ)) ≤
      Probability.avg (fun lam : AffineLabelSpace q m =>
        ∑ i : I, if (Q i).eval lam ∈ Cand i then (w i : ℝ) else 0) := by
  classical
  have hdense :
      ∀ i : I,
        1 / (Fintype.card (SmallLabelSpace q r) : ℝ) ≤
          ((Q i).unionFiberFinset (Cand i)).card /
            (Fintype.card (AffineLabelSpace q m) : ℝ) := by
    intro i
    rcases hCand i with ⟨ai, hai⟩
    exact (Q i).unionFiberFinset_density_ge hai
  have h :=
    finite_dense_sets_average_hit_ge
      (Ω := AffineLabelSpace q m) (I := I)
      w (fun i => (Q i).unionFiberFinset (Cand i))
      (p := 1 / (Fintype.card (SmallLabelSpace q r) : ℝ))
      hdense
  simpa [QuotientPatch.unionFiberFinset, SmallLabelSpace] using h

/-- Rewrites generic uncovered mass for quotient fibers as uncovered quotient constraints. -/
lemma finiteDenseSetUncoveredMass_fiberFinset_eq
    {q m r : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (w : I → NNReal)
    (Q : I → QuotientPatch q m r)
    (a : I → SmallLabelSpace q r)
    (Λ : Finset (AffineLabelSpace q m)) :
    finiteDenseSetUncoveredMass w (fun i => (Q i).fiberFinset (a i)) Λ =
      ∑ i : I, if ∃ lam ∈ Λ, (Q i).eval lam = a i then 0 else (w i : ℝ) := by
  classical
  unfold finiteDenseSetUncoveredMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ∃ lam ∈ Λ, (Q i).eval lam = a i
  · have hnot : ¬ Disjoint Λ ((Q i).fiberFinset (a i)) := by
      rcases h with ⟨lam, hlam, heq⟩
      rw [Finset.disjoint_left]
      intro hdisj
      exact hdisj hlam ((Q i).mem_fiberFinset_iff (a i) lam |>.2 heq)
    simp [h, hnot]
  · have hdisj : Disjoint Λ ((Q i).fiberFinset (a i)) := by
      rw [Finset.disjoint_left]
      intro lam hlam hmem
      rw [(Q i).mem_fiberFinset_iff (a i) lam] at hmem
      exact (h ⟨lam, hlam, hmem⟩).elim
    simp [h, hdisj]

/-- Rewrites generic uncovered mass for union-fibers as uncovered local candidate constraints. -/
lemma finiteDenseSetUncoveredMass_unionFiberFinset_eq
    {q m r : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (w : I → NNReal)
    (Q : I → QuotientPatch q m r)
    (Cand : I → Finset (SmallLabelSpace q r))
    (Λ : Finset (AffineLabelSpace q m)) :
    finiteDenseSetUncoveredMass w (fun i => (Q i).unionFiberFinset (Cand i)) Λ =
      ∑ i : I, if ∃ lam ∈ Λ, (Q i).eval lam ∈ Cand i then 0 else (w i : ℝ) := by
  classical
  unfold finiteDenseSetUncoveredMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ∃ lam ∈ Λ, (Q i).eval lam ∈ Cand i
  · have hnot : ¬ Disjoint Λ ((Q i).unionFiberFinset (Cand i)) := by
      rcases h with ⟨lam, hlam, hmem⟩
      rw [Finset.disjoint_left]
      intro hdisj
      have huf : lam ∈ (Q i).unionFiberFinset (Cand i) := by
        simp [QuotientPatch.unionFiberFinset, hmem]
      exact hdisj hlam huf
    simp [h, hnot]
  · have hdisj : Disjoint Λ ((Q i).unionFiberFinset (Cand i)) := by
      rw [Finset.disjoint_left]
      intro lam hlam hmem
      simp [QuotientPatch.unionFiberFinset] at hmem
      exact (h ⟨lam, hlam, hmem⟩).elim
    simp [h, hdisj]

/--
Greedy cover for weighted quotient-fiber constraints.

All but an `α` fraction of the total constraint weight is hit by a list whose size depends only on
the quotient space `F_q^r` and `α`, not on the ambient label dimension `m`.
-/
theorem affineQuotient_fiberCover
    {q m r : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (w : I → NNReal)
    (Q : I → QuotientPatch q m r)
    (a : I → SmallLabelSpace q r)
    {α : ℝ} (hα0 : 0 < α) :
    ∃ Λ : Finset (AffineLabelSpace q m),
      Λ.card ≤ quotientFiberCoverListSize q r α ∧
      (∑ i : I, if ∃ lam ∈ Λ, (Q i).eval lam = a i then 0 else (w i : ℝ))
        ≤ α * (∑ i : I, (w i : ℝ)) := by
  classical
  have hsmall_pos_nat : 0 < Fintype.card (SmallLabelSpace q r) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hsmall_pos : 0 < (Fintype.card (SmallLabelSpace q r) : ℝ) := by
    exact_mod_cast hsmall_pos_nat
  have hp0 : 0 < 1 / (Fintype.card (SmallLabelSpace q r) : ℝ) :=
    one_div_pos.mpr hsmall_pos
  rcases finite_dense_sets_greedy_hitting_relative
      (Ω := AffineLabelSpace q m) (I := I)
      w (fun i => (Q i).fiberFinset (a i))
      (p := 1 / (Fintype.card (SmallLabelSpace q r) : ℝ))
      (α := α) hp0 hα0
      (fun i => le_of_eq ((Q i).fiberFinset_density (a i)).symm) with
    ⟨Λ, hΛ_card, hΛ_mass⟩
  refine ⟨Λ, hΛ_card, ?_⟩
  rw [← finiteDenseSetUncoveredMass_fiberFinset_eq w Q a Λ]
  exact hΛ_mass

/--
Greedy cover for weighted nonempty unions of quotient fibers.

This is the version needed after local table decoding, where each local table may produce a short
candidate list of quotient values.
-/
theorem affineQuotient_unionFiberCover
    {q m r : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (w : I → NNReal)
    (Q : I → QuotientPatch q m r)
    (Cand : I → Finset (SmallLabelSpace q r))
    (hCand : ∀ i : I, (Cand i).Nonempty)
    {α : ℝ} (hα0 : 0 < α) :
    ∃ Λ : Finset (AffineLabelSpace q m),
      Λ.card ≤ quotientFiberCoverListSize q r α ∧
      (∑ i : I, if ∃ lam ∈ Λ, (Q i).eval lam ∈ Cand i then 0 else (w i : ℝ))
        ≤ α * (∑ i : I, (w i : ℝ)) := by
  classical
  have hsmall_pos_nat : 0 < Fintype.card (SmallLabelSpace q r) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hsmall_pos : 0 < (Fintype.card (SmallLabelSpace q r) : ℝ) := by
    exact_mod_cast hsmall_pos_nat
  have hp0 : 0 < 1 / (Fintype.card (SmallLabelSpace q r) : ℝ) :=
    one_div_pos.mpr hsmall_pos
  have hdense :
      ∀ i : I,
        1 / (Fintype.card (SmallLabelSpace q r) : ℝ) ≤
          ((Q i).unionFiberFinset (Cand i)).card /
            (Fintype.card (AffineLabelSpace q m) : ℝ) := by
    intro i
    rcases hCand i with ⟨ai, hai⟩
    exact (Q i).unionFiberFinset_density_ge hai
  rcases finite_dense_sets_greedy_hitting_relative
      (Ω := AffineLabelSpace q m) (I := I)
      w (fun i => (Q i).unionFiberFinset (Cand i))
      (p := 1 / (Fintype.card (SmallLabelSpace q r) : ℝ))
      (α := α) hp0 hα0 hdense with
    ⟨Λ, hΛ_card, hΛ_mass⟩
  refine ⟨Λ, hΛ_card, ?_⟩
  rw [← finiteDenseSetUncoveredMass_unionFiberFinset_eq w Q Cand Λ]
  exact hΛ_mass

end

end UniqueGames.ConstantRegime
