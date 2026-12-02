import UniqueGames.ConstantRegime.FilteredDiagonal.Full.EdgeExpansion
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.JointProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.General.Impostors
import UniqueGames.ConstantRegime.FilteredDiagonal.General.NormalizedProofMass

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOne

Rank-one specializations of the full-frequency edge coefficients.

These lemmas bridge the exact full-frequency expansion back to the codebook/rank-one frequencies that
appear in the support-size spectral theorems.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

lemma filteredDiagCodebookFreq_weightedSum
    {q m r : ℕ} [NeZero q]
    (c : Fin m → ZMod q)
    (b : FilteredDiagAmbient q m r) :
    (∑ z : FilteredDiagTuple m r,
        filteredDiagCodebookFreq (q := q) (m := m) (r := r) c z * b z)
      =
    ∑ i : Fin m, c i * b (filteredDiagDiagTuple (r := r) i) := by
  classical
  let f : FilteredDiagTuple m r → ZMod q := fun z => c (z 0) * b z
  have hfilter :
      (∑ z : FilteredDiagTuple m r,
          filteredDiagCodebookFreq (q := q) (m := m) (r := r) c z * b z)
        =
      (Finset.univ.filter filteredDiagIsDiagTuple).sum f := by
    unfold filteredDiagCodebookFreq
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro z _hz
    by_cases hdiag : filteredDiagIsDiagTuple z
    · simp [hdiag]
    · simp [hdiag]
  let S : Finset (FilteredDiagTuple m r) :=
    Finset.univ.image (filteredDiagDiagTuple (r := r))
  have hS : S = Finset.univ.filter filteredDiagIsDiagTuple := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨i, _hi, rfl⟩
      simp [filteredDiagIsDiagTuple_diagTuple]
    · intro hz
      have hdiagz : filteredDiagIsDiagTuple z := by
        simpa using (Finset.mem_filter.mp hz).2
      refine Finset.mem_image.mpr ?_
      exact ⟨z 0, by simp, filteredDiagDiagTuple_eq_of_isDiag (r := r) hdiagz⟩
  rw [hfilter, ← hS]
  dsimp [S, f]
  rw [Finset.sum_image]
  · simp [filteredDiagDiagTuple]
  · intro i _hi j _hj hij
    exact congrArg (fun z => z 0) hij

theorem filteredDiagFullAnswerProjection_queryCharCoeff
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α y) b
      =
    fun j => (∑ z : FilteredDiagTuple m r, y z * b z) * α j := by
  funext j
  unfold filteredDiagFullAnswerProjection filteredDiagQueryCharCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro z hz
  ring

theorem filteredDiagFullAnswerProjection_codebookFreq
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ)
    (c : Fin m → ZMod q)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)) b
      =
    fun j => (∑ i : Fin m, c i * b (filteredDiagDiagTuple (r := r) i)) * α j := by
  rw [filteredDiagFullAnswerProjection_queryCharCoeff
    (q := q) (m := m) (r := r) (ℓ := ℓ) α
    (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) b]
  funext j
  rw [filteredDiagCodebookFreq_weightedSum (q := q) (m := m) (r := r) c b]

theorem filteredDiagPermuteQueryFrequency_queryCharCoeff_codebookFreq
    {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ)
    (c : Fin m → ZMod q) :
    filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ) σ
        (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c))
      =
    filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) (fun i => c (σ i))) := by
  funext p
  rcases p with ⟨z, j⟩
  simp [filteredDiagPermuteQueryFrequency, filteredDiagQueryCharCoeff,
    filteredDiagCodebookFreq, filteredDiagPermuteTuple, filteredDiagIsDiagTuple]
  by_cases hdiag : ∀ j : Fin (r + 1), z j = z 0 <;> simp [hdiag]

lemma smul_answer_eq_zero_iff
    {q ℓ : ℕ} [NeZero q] [Fact q.Prime]
    {s : ZMod q} {α : FilteredDiagAnswer q ℓ}
    (hα : α ≠ 0) :
    (fun j => s * α j) = 0 ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    have hs' : s ≠ 0 := hs
    have hα' : ∃ j : Fin ℓ, α j ≠ 0 := by
      by_contra hzero
      apply hα
      funext j
      by_contra hj
      exact hzero ⟨j, hj⟩
    rcases hα' with ⟨j, hj⟩
    have hj0 : s * α j = 0 := by
      simpa using congrArg (fun f => f j) h
    exact hs' ((mul_eq_zero.mp hj0).resolve_right hj)
  · intro hs
    subst hs
    funext j
    simp

theorem filteredDiagFullAnswerProjection_codebookFreq_eq_zero_iff
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    {α : FilteredDiagAnswer q ℓ}
    (hα : α ≠ 0)
    (c : Fin m → ZMod q)
    (b : FilteredDiagAmbient q m r) :
    filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
        (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)) b
      = 0
      ↔
    (∑ i : Fin m, c i * b (filteredDiagDiagTuple (r := r) i)) = 0 := by
  rw [filteredDiagFullAnswerProjection_codebookFreq
    (q := q) (m := m) (r := r) (ℓ := ℓ) α c b]
  exact smul_answer_eq_zero_iff (q := q) (ℓ := ℓ) hα

theorem filteredDiagFullEdgeCoeff_rankOne_codebookFreq_eq_zeroProb
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (α : FilteredDiagAnswer q ℓ)
    (hα : α ≠ 0)
    (c : Fin m → ZMod q) :
    filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m))
      (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c))
      =
    filteredDiagCodebookZeroProb (q := q) (m := m) (r := r) μ c := by
  unfold filteredDiagFullEdgeCoeff filteredDiagCodebookZeroProb wavg
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [filteredDiagPermuteQueryFrequency_queryCharCoeff_codebookFreq
    (q := q) (m := m) (r := r) (ℓ := ℓ) (Equiv.refl (Fin m)) α c]
  simp only [Equiv.refl_apply]
  change (μ b : ℝ) *
      (if filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
            (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
              (filteredDiagCodebookFreq (q := q) (m := m) (r := r)
                c)) b = 0
       then (1 : ℝ) else 0)
    =
    (μ b : ℝ) *
      (if (∑ i : Fin m, c i * b (filteredDiagDiagTuple (r := r) i)) = 0
       then (1 : ℝ) else 0)
  have hiff :
      filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
          (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)) b = 0
        ↔
      (∑ i : Fin m, c i * b (filteredDiagDiagTuple (r := r) i)) = 0 :=
    filteredDiagFullAnswerProjection_codebookFreq_eq_zero_iff
      (q := q) (m := m) (r := r) (ℓ := ℓ) hα c b
  by_cases hproj :
      filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
          (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
            (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)) b = 0
  · have hsum := hiff.mp hproj
    simp [hproj, hsum]
  · have hsum :
        (∑ i : Fin m, c i * b (filteredDiagDiagTuple (r := r) i)) ≠ 0 := by
      intro hs
      exact hproj (hiff.mpr hs)
    simp [hproj, hsum]

theorem filteredDiagFullEdgeCoeff_rankOne_codebookFreq_eq_zeroProb_perm
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ)
    (hα : α ≠ 0)
    (c : Fin m → ZMod q) :
    filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ
      (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c))
      =
    filteredDiagCodebookZeroProb (q := q) (m := m) (r := r) μ (fun i => c (σ i)) := by
  unfold filteredDiagFullEdgeCoeff
  rw [filteredDiagPermuteQueryFrequency_queryCharCoeff_codebookFreq
    (q := q) (m := m) (r := r) (ℓ := ℓ) σ α c]
  exact filteredDiagFullEdgeCoeff_rankOne_codebookFreq_eq_zeroProb
    (q := q) (m := m) (r := r) (ℓ := ℓ) μ α hα (fun i => c (σ i))

theorem filteredDiagNormalizedProofMass_eq_sum_fullJointMass_rankOne
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r) :
    filteredDiagNormalizedProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F y
      =
    ∑ α ∈ Finset.univ.erase (0 : FilteredDiagAnswer q ℓ),
      filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α
        (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α y) := by
  unfold filteredDiagNormalizedProofMass filteredDiagProofMass filteredDiagFullJointMass
    filteredDiagFullProofMassAt
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro α hα
  rw [filteredDiagFullProofCoeff_rankOne_eq (q := q) (m := m) (r := r) (ℓ := ℓ) F α y]

theorem filteredDiagNormalizedProofMass_basisVector_eq_sum_fullJointMass_singleton
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (i : Fin m) :
    filteredDiagNormalizedProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F
        (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
      =
    ∑ α ∈ Finset.univ.erase (0 : FilteredDiagAnswer q ℓ),
      filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α
        (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
          (filteredDiagBasisVector (q := q) (m := m) (r := r) i)) := by
  simpa using filteredDiagNormalizedProofMass_eq_sum_fullJointMass_rankOne
    (q := q) (m := m) (r := r) (ℓ := ℓ) F
    (filteredDiagBasisVector (q := q) (m := m) (r := r) i)

theorem filteredDiagProofMass_eq_answerSize_mul_sum_fullJointMass_rankOne
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r) :
    filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F y
      =
    (filteredDiagAnswerSize q ℓ : ℝ)
      * ∑ α ∈ Finset.univ.erase (0 : FilteredDiagAnswer q ℓ),
          filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α
            (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α y) := by
  rw [← filteredDiagNormalizedProofMass_eq_sum_fullJointMass_rankOne
    (q := q) (m := m) (r := r) (ℓ := ℓ) F y]
  unfold filteredDiagNormalizedProofMass
  have hQ : (filteredDiagAnswerSize q ℓ : ℝ) ≠ 0 := by
    unfold filteredDiagAnswerSize
    exact_mod_cast (pow_ne_zero ℓ (NeZero.ne q))
  field_simp [hQ]

theorem filteredDiagProofMass_basisVector_eq_answerSize_mul_sum_fullJointMass_singleton
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (i : Fin m) :
    filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F
        (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
      =
    (filteredDiagAnswerSize q ℓ : ℝ)
      * ∑ α ∈ Finset.univ.erase (0 : FilteredDiagAnswer q ℓ),
          filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α
            (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
              (filteredDiagBasisVector (q := q) (m := m) (r := r) i)) := by
  simpa using filteredDiagProofMass_eq_answerSize_mul_sum_fullJointMass_rankOne
    (q := q) (m := m) (r := r) (ℓ := ℓ) F
    (filteredDiagBasisVector (q := q) (m := m) (r := r) i)

end

end UniqueGames.ConstantRegime
