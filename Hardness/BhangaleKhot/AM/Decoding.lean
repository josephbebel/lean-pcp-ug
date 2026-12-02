import Hardness.BhangaleKhot.AM.PairwiseIndependent

/-!
# Austrin–Mossel soundness: weighted list decoding for Unique Games

The labeling step of the soundness proof (Lemma 6.2 of Bhangale–Khot, *UG-hardness to NP-hardness
by Losing Half*, following Austrin–Mossel, *Approximation Resistant Predicates from Pairwise
Independence*), in the weighted left-marginal form used by `PairwiseIndependent.value`:

* every "bad" left vertex `u` gets one label `lab u`;
* every right vertex `v` has a list `S v` of at most `M` candidate labels and takes the one
  maximising its incoming score.

If for every bad `u` a `c`-fraction (by weight) of its edges `e` carry `π_e⁻¹(lab u)` into the
list of their right endpoint, the labeling has value at least `c · (bad mass) / M`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.AMSoundness

open UniqueGames.DKKMS BhangaleKhot

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

open Classical in
/-- **Weighted list decoding.**  Let every right vertex `v` have a list `S v` of at most `M > 0`
labels, and let each bad left vertex `u` have a label `lab u` such that the edges `e` at `u` with
`π_e⁻¹(lab u) ∈ S (right e)` have weight at least `c · leftMass u`.  Then some labeling has value
at least `c · (mass of the bad vertices) / M`. -/
theorem exists_labeling_of_lists [Fintype A] [NeZero L]
    (bad : A → Prop) [DecidablePred bad] (lab : A → Fin L) (S : B → Finset (Fin L))
    {M : ℕ} (hM : 0 < M) (hS : ∀ v, (S v).card ≤ M) {c : ℝ}
    (hc : ∀ u, bad u → c * leftMass G.game u ≤
      ∑ e ∈ G.game.edges,
        if G.game.left e = u ∧ (G.perm e).symm (lab u) ∈ S (G.game.right e)
        then G.game.weight e else 0) :
    ∃ σ : G.Labeling,
      c * (∑ u, if bad u then leftMass G.game u else 0) / M ≤ G.val σ := by
  classical
  set E := G.game.edges
  set w := G.game.weight
  -- the score of label `j` at the right vertex `v`
  let score : B → Fin L → ℝ := fun v j =>
    ∑ e ∈ E, if G.game.right e = v ∧ bad (G.game.left e) ∧
      (G.perm e).symm (lab (G.game.left e)) = j then w e else 0
  have hscore_nn : ∀ v j, 0 ≤ score v j := fun v j =>
    Finset.sum_nonneg fun e he => by
      split_ifs
      · exact G.game.weight_nonneg e he
      · exact le_rfl
  have hex : ∀ v, ∃ j : Fin L, ∀ j' ∈ S v, score v j' ≤ score v j := by
    intro v
    by_cases hne : (S v).Nonempty
    · obtain ⟨j, -, hj⟩ := Finset.exists_max_image (S v) (score v) hne
      exact ⟨j, hj⟩
    · exact ⟨0, fun j' hj' => absurd ⟨j', hj'⟩ hne⟩
  let labB : B → Fin L := fun v => Classical.choose (hex v)
  have hlabB : ∀ v, ∀ j' ∈ S v, score v j' ≤ score v (labB v) :=
    fun v => Classical.choose_spec (hex v)
  let σ : G.Labeling := ⟨fun u => lab u, labB⟩
  refine ⟨σ, ?_⟩
  -- (1) the good-edge mass dominates `c` times the bad mass
  let good : Ed → Prop := fun e =>
    bad (G.game.left e) ∧ (G.perm e).symm (lab (G.game.left e)) ∈ S (G.game.right e)
  have hmass : c * (∑ u, if bad u then leftMass G.game u else 0)
      ≤ ∑ e ∈ E, if good e then w e else 0 := by
    rw [Finset.mul_sum]
    calc ∑ u, c * (if bad u then leftMass G.game u else 0)
        ≤ ∑ u, ∑ e ∈ E, if G.game.left e = u ∧ good e then w e else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : bad u
          · rw [if_pos hu]
            refine (hc u hu).trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
            by_cases hl : G.game.left e = u
            · subst hl; simp [good, hu]
            · simp [hl]
          · rw [if_neg hu, mul_zero]
            exact Finset.sum_nonneg fun e he => by
              split_ifs
              · exact G.game.weight_nonneg e he
              · exact le_rfl
      _ = ∑ e ∈ E, if good e then w e else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hg : good e
          · simp [hg]
          · simp [hg]
  -- (2) the good-edge mass is at most `M` times the value
  have hval : (∑ e ∈ E, if good e then w e else 0) ≤ M * G.val σ := by
    have hval_eq : G.val σ = ∑ e ∈ E, w e * (if G.game.Satisfies σ e then (1 : ℝ) else 0) := by
      show G.game.value σ = _
      rw [WeightedGame.value, wexp]
    -- per right vertex
    have hfib : ∀ v, (∑ e ∈ E, if G.game.right e = v ∧ good e then w e else 0)
        ≤ M * score v (labB v) := by
      intro v
      have hsplit : (∑ e ∈ E, if G.game.right e = v ∧ good e then w e else 0)
          = ∑ j ∈ S v, score v j := by
        simp only [score]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hr : G.game.right e = v
        · subst hr
          by_cases hb : bad (G.game.left e)
          · simp only [good, hb, true_and, true_and]
            rw [Finset.sum_ite_eq]
          · simp [good, hb]
        · simp [hr]
      rw [hsplit]
      calc ∑ j ∈ S v, score v j ≤ ∑ _j ∈ S v, score v (labB v) :=
            Finset.sum_le_sum fun j hj => hlabB v j hj
        _ = (S v).card * score v (labB v) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M * score v (labB v) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS v) (hscore_nn v _)
    -- sum over the right endpoints that occur
    let V0 := E.image G.game.right
    have hgood_fib : (∑ e ∈ E, if good e then w e else 0)
        = ∑ v ∈ V0, ∑ e ∈ E, if G.game.right e = v ∧ good e then w e else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      by_cases hg : good e
      · rw [if_pos hg]
        simp only [hg, and_true]
        rw [Finset.sum_ite_eq V0 (G.game.right e) (fun _ => w e)]
        simp [V0, Finset.mem_image_of_mem _ he]
      · simp [hg]
    have hsat_fib : (∑ v ∈ V0, score v (labB v))
        ≤ ∑ e ∈ E, w e * (if G.game.Satisfies σ e then (1 : ℝ) else 0) := by
      simp only [score]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e he => ?_
      have hv : G.game.right e ∈ V0 := Finset.mem_image_of_mem _ he
      rw [Finset.sum_eq_single (G.game.right e)]
      · simp only [true_and]
        split_ifs with h1 h2
        · simp
        · exfalso
          apply h2
          rw [G.satisfies_iff]
          show G.perm e (labB (G.game.right e)) = lab (G.game.left e)
          rw [← h1.2, Equiv.apply_symm_apply]
        · rw [mul_one]; exact G.game.weight_nonneg e he
        · simp
      · intro v _ hne
        rw [if_neg (by rintro ⟨h, -⟩; exact hne h.symm)]
      · intro h; exact absurd hv h
    calc (∑ e ∈ E, if good e then w e else 0)
        = ∑ v ∈ V0, ∑ e ∈ E, if G.game.right e = v ∧ good e then w e else 0 := hgood_fib
      _ ≤ ∑ v ∈ V0, M * score v (labB v) := Finset.sum_le_sum fun v _ => hfib v
      _ = M * ∑ v ∈ V0, score v (labB v) := by rw [Finset.mul_sum]
      _ ≤ M * G.val σ := by
          rw [hval_eq]
          exact mul_le_mul_of_nonneg_left hsat_fib (by positivity)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ hMpos, mul_comm (G.val σ)]
  exact hmass.trans hval

end Hardness.BhangaleKhot.AMSoundness
