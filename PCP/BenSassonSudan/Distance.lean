import PCP.BenSassonSudan.Basic
import PCP.Polynomial.SchwartzZippel

/-!
# Reed–Solomon distance facts

Root-counting facts about Reed–Solomon codes used by the recursive Reed–Solomon PCPP (PCP of
proximity) construction in the full version of Ben-Sasson–Sudan, *Simple PCPs with Poly-log Rate
and Query Complexity*: the code grows with the degree bound (`reedSolomonCode_mono`), and two
distinct codewords are far apart (`relativeDistance_evaluationTable_ge`). Degrees follow the
convention of `reedSolomonCode`: degree strictly less than `d`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

theorem reedSolomonCode_mono {F : Type*} [Field F]
    (S : Finset F) {d D : ℕ} (hdD : d ≤ D) :
    reedSolomonCode S d ⊆ reedSolomonCode S D := by
  intro w hw
  rcases hw with ⟨P, hP, rfl⟩
  refine ⟨P, ?_, rfl⟩
  exact lt_of_lt_of_le hP (by exact_mod_cast hdD)

/-- Two distinct polynomials of degree `< d` agree on at most `d - 1` points of a nonempty
evaluation set `S`, so their evaluation tables have relative distance at least
`1 - (d - 1) / |S|`. -/
theorem relativeDistance_evaluationTable_ge {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) {d : ℕ} (hS : 0 < S.card)
    {P Q : Polynomial F} (hP : DegreeLessThan d P)
    (hQ : DegreeLessThan d Q) (hneq : P ≠ Q) :
    1 - (d.pred : ℝ) / (S.card : ℝ) ≤
      relativeDistance (evaluationTable S P) (evaluationTable S Q) := by
  classical
  let A : Finset S :=
    (Finset.univ : Finset S).filter
      (fun z => P.eval (z : F) = Q.eval (z : F))
  let M : Finset S :=
    (Finset.univ : Finset S).filter
      (fun z => P.eval (z : F) ≠ Q.eval (z : F))
  let R : Finset F :=
    (Finset.univ : Finset F).filter
      (fun z => (P - Q).eval z = 0)
  have hdiff : DegreeLessThan d (P - Q) := by
    unfold DegreeLessThan at hP hQ ⊢
    exact lt_of_le_of_lt (Polynomial.degree_sub_le P Q) (max_lt hP hQ)
  have hdiff_ne : P - Q ≠ 0 := sub_ne_zero.mpr hneq
  have hdiff_nat : (P - Q).natDegree < d :=
    (Polynomial.natDegree_lt_iff_degree_lt hdiff_ne).mpr hdiff
  have hAroot : A.image (fun z : S => (z : F)) ⊆ R := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨z', hz', rfl⟩
    have heq : P.eval (z' : F) = Q.eval (z' : F) :=
      (Finset.mem_filter.mp hz').2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [Polynomial.eval_sub, heq]
  have hroot : A.card ≤ (P - Q).natDegree := by
    calc
      A.card = (A.image (fun z : S => (z : F))).card := by
        symm
        exact Finset.card_image_of_injective A Subtype.val_injective
      _ ≤ R.card := Finset.card_le_card hAroot
      _ ≤ (P - Q).natDegree :=
        PCP.polynomial_rootSet_card_le_natDegree (P - Q) hdiff_ne
  have hA_lt : A.card < d := lt_of_le_of_lt hroot hdiff_nat
  have hA_pred : A.card ≤ d.pred := Nat.le_pred_of_lt hA_lt
  have hpartition : A.card + M.card = S.card := by
    simpa [A, M] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset S))
        (p := fun z : S => P.eval (z : F) = Q.eval (z : F)))
  have hM : M.card = S.card - A.card :=
    Nat.eq_sub_of_add_eq' hpartition
  have hAleS : A.card ≤ S.card := by
    simpa [A] using
      (Finset.card_le_card
        (Finset.filter_subset
          (fun z : S => P.eval (z : F) = Q.eval (z : F))
          (Finset.univ : Finset S)))
  have hSreal : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast hS
  have hham :
      PCP.RobustLTC.hammingDistance (evaluationTable S P)
          (evaluationTable S Q) = M.card := by
    change ((Finset.univ : Finset S).filter
      (fun z : S => P.eval (z : F) ≠ Q.eval (z : F))).card = M.card
    rfl
  unfold relativeDistance PCP.RobustLTC.relativeDistance
  rw [hham]
  simp only [Fintype.card_coe]
  calc
    1 - (d.pred : ℝ) / (S.card : ℝ) ≤
        1 - (A.card : ℝ) / (S.card : ℝ) := by
      have hdiv : (A.card : ℝ) / (S.card : ℝ) ≤
          (d.pred : ℝ) / (S.card : ℝ) := by
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast hA_pred) (le_of_lt hSreal)
      linarith
    _ = ((S.card - A.card : ℕ) : ℝ) / (S.card : ℝ) := by
      rw [Nat.cast_sub hAleS]
      field_simp [ne_of_gt hSreal]
    _ = (M.card : ℝ) / (S.card : ℝ) := by rw [hM]

end

end
end PCP.BenSassonSudan
