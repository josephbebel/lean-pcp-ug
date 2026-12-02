import Slice.Fourier.Monomial.Triangular

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-!
# Indicator monomial evaluation

Values of indicator monomials on slices, the construction of slices containing a given subset
while avoiding a set of excluded elements, and linear independence of the indicator monomials of
at most `m - k + 1` distinct `d`-subsets via a diagonal evaluation matrix
(`indicatorMonomials_linearIndependent_of_enough`).
-/

/-- If `I ⊆ S`, then `indicatorMonomial I S = 1`. -/
lemma indicatorMonomial_eq_one_of_subset {m k : ℕ} (I : Finset (Fin m)) (S : Slice m k)
    (h : I ⊆ S.val) : indicatorMonomial I S = 1 := by
  unfold indicatorMonomial
  simp only [h, ↓reduceIte]

/-- If `I ⊄ S`, then `indicatorMonomial I S = 0`. -/
lemma indicatorMonomial_eq_zero_of_not_subset {m k : ℕ} (I : Finset (Fin m)) (S : Slice m k)
    (h : ¬I ⊆ S.val) : indicatorMonomial I S = 0 := by
  unfold indicatorMonomial
  simp only [h, ↓reduceIte]

/-- For distinct finsets `I ≠ J` with `|I| = |J|`, some element of `J` is not in `I`. -/
lemma exists_mem_sdiff_of_ne_of_card_eq {α : Type*} [DecidableEq α]
    (I J : Finset α) (hne : I ≠ J) (hcard : I.card = J.card) :
    ∃ j, j ∈ J ∧ j ∉ I := by
  by_contra h_all
  push Not at h_all
  have hJI : J ⊆ I := h_all
  have hJI_eq : J = I := Finset.eq_of_subset_of_card_le hJI (by omega)
  exact hne hJI_eq.symm

/-- Functions with a diagonal evaluation matrix are linearly independent: if
`f_i(x_i) = 1` for `i ∈ s` and `f_j(x_i) = 0` for distinct `i, j ∈ s`, then the family
`(f_i)_{i ∈ s}` is linearly independent. -/
lemma linearIndependent_of_diagonal_eval {ι : Type*} {α : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℝ) (x : ι → α)
    (h_diag : ∀ i ∈ s, f i (x i) = 1)
    (h_off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f j (x i) = 0) :
    LinearIndependent ℝ (fun i : s => (f i.val : α → ℝ)) := by
  rw [linearIndependent_iff']
  intro t g h_sum i hi
  -- Evaluate the relation at `x i`; only the `j = i` term survives.
  have h_eval := congrFun h_sum (x i.val)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_eval
  have h_split : ∑ j ∈ t, g j * f j.val (x i.val) = g i * 1 := by
    have h_i_mem : i ∈ t := hi
    rw [← Finset.add_sum_erase t _ h_i_mem]
    have h_rest : ∑ j ∈ t.erase i, g j * f j.val (x i.val) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj_ne : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_mem : j.val ∈ s := j.prop
      have hi_mem : i.val ∈ s := i.prop
      rw [h_off i.val hi_mem j.val hj_mem (fun h => hj_ne (Subtype.ext h.symm)), mul_zero]
    rw [h_rest, add_zero, h_diag i.val i.prop]
  rw [h_split, mul_one] at h_eval
  exact h_eval

/-- Given a `d`-subset `I` (`d ≤ k`) and a set `B` disjoint from `I` with
`k - d ≤ m - d - |B|`, some slice `S ∈ Slice m k` contains `I` and is disjoint from `B`. -/
lemma exists_slice_extending_avoiding_bad (m k d : ℕ) (hd : d ≤ k)
    (I : Finset (Fin m)) (hI : I.card = d)
    (B : Finset (Fin m)) (hIB_disj : Disjoint I B)
    (h_enough : k - d ≤ m - d - B.card) :
    ∃ S : Slice m k, I ⊆ S.val ∧ Disjoint S.val B := by
  classical
  -- Choose `k - d` elements from `[m] \ (I ∪ B)`.
  let pool := (Finset.univ : Finset (Fin m)) \ (I ∪ B)
  have h_pool_card : pool.card = m - (I ∪ B).card := by
    simp only [pool]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h_union_card : (I ∪ B).card = d + B.card := by
    rw [Finset.card_union_of_disjoint hIB_disj, hI]
  rw [h_union_card] at h_pool_card
  have h_pool_enough : k - d ≤ pool.card := by rw [h_pool_card]; omega
  obtain ⟨extra, h_extra_sub, h_extra_card⟩ := Finset.exists_subset_card_eq h_pool_enough
  let S_val := I ∪ extra
  have h_disj_I_extra : Disjoint I extra := by
    rw [Finset.disjoint_left]
    intro a ha ha_extra
    exact (mem_sdiff_union_implies h_extra_sub ha_extra).1 ha
  have hS_card : S_val.card = k := by
    rw [Finset.card_union_of_disjoint h_disj_I_extra, hI, h_extra_card]
    omega
  let S : Slice m k := ⟨S_val, hS_card⟩
  refine ⟨S, Finset.subset_union_left, ?_⟩
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb
  have ha' : a ∈ I ∪ extra := ha
  rw [Finset.mem_union] at ha'
  rcases ha' with ha_I | ha_extra
  · intro h_eq
    subst h_eq
    exact Finset.disjoint_left.mp hIB_disj ha_I hb
  · intro h_eq
    subst h_eq
    exact (mem_sdiff_union_implies h_extra_sub ha_extra).2 hb

/-- Given a `d`-subset `I` and a family `others` of `d`-subsets different from `I` with
`k - d ≤ m - d - |others|`, some slice contains `I` and contains no member of `others`.
Pick one element of `J \ I` for each `J` and avoid these with
`exists_slice_extending_avoiding_bad`. -/
lemma exists_witness_slice_for_indicator (m k d : ℕ) (hd : d ≤ k)
    (I : Finset (Fin m)) (hI : I.card = d)
    (others : Finset (Finset (Fin m)))
    (h_others_card : ∀ J ∈ others, J.card = d)
    (h_others_ne : ∀ J ∈ others, J ≠ I)
    (h_enough : k - d ≤ m - d - others.card) :
    ∃ S : Slice m k, I ⊆ S.val ∧ (∀ J ∈ others, ¬J ⊆ S.val) := by
  classical
  -- The set `B` of chosen witnesses `w(J) ∈ J \ I`, one for each `J ∈ others`.
  have h_witness : ∀ J ∈ others, ∃ j, j ∈ J ∧ j ∉ I := fun J hJ =>
    exists_mem_sdiff_of_ne_of_card_eq I J (h_others_ne J hJ).symm (hI ▸ (h_others_card J hJ).symm)
  let pick : (J : Finset (Fin m)) → J ∈ others → Fin m := fun J hJ => (h_witness J hJ).choose
  let B : Finset (Fin m) := others.attach.image (fun ⟨J, hJ⟩ => pick J hJ)
  have hB_card : B.card ≤ others.card := by
    calc B.card ≤ others.attach.card := Finset.card_image_le
      _ = others.card := Finset.card_attach
  have hIB_disj : Disjoint I B := by
    rw [Finset.disjoint_left]
    intro a ha hB
    rw [Finset.mem_image] at hB
    obtain ⟨⟨J, hJ⟩, _, h_pick⟩ := hB
    have h_a_witness := (h_witness J hJ).choose_spec
    rw [← h_pick] at ha
    exact h_a_witness.2 ha
  have h_pool_enough : k - d ≤ m - d - B.card := by omega
  obtain ⟨S, hI_sub, hS_disj⟩ := exists_slice_extending_avoiding_bad m k d hd I hI B hIB_disj h_pool_enough
  refine ⟨S, hI_sub, fun J hJ h_J_sub => ?_⟩
  -- If `J ⊆ S`, then the witness `w(J) ∈ J` lies in both `S` and `B`.
  have h_pick_in_J : pick J hJ ∈ J := (h_witness J hJ).choose_spec.1
  have h_pick_in_S : pick J hJ ∈ S.val := h_J_sub h_pick_in_J
  have h_pick_in_B : pick J hJ ∈ B := by
    rw [Finset.mem_image]
    exact ⟨⟨J, hJ⟩, Finset.mem_attach _ _, rfl⟩
  exact Finset.disjoint_left.mp hS_disj h_pick_in_S h_pick_in_B

/-- The indicator monomials of a family `s` of distinct `d`-subsets (`d ≤ k < m`) are linearly
independent when `|s| ≤ m - k + 1`.

The bound lets `exists_witness_slice_for_indicator` build, for each `I ∈ s`, a slice `S_I`
containing `I` and no other member of `s`; the evaluation matrix at these slices is then the
identity (`linearIndependent_of_diagonal_eval`). -/
lemma indicatorMonomials_linearIndependent_of_enough (m k d : ℕ) (hkm : k < m) (hd : d ≤ k)
    (s : Finset (Finset (Fin m)))
    (hs_card : ∀ I ∈ s, I.card = d)
    (hs_enough : s.card ≤ m - k + 1) :
    LinearIndependent ℝ (fun I : s => indicatorMonomial I.val : s → Slice m k → ℝ) := by
  classical

  -- For each `I ∈ s`, a slice containing `I` and no other `J ∈ s`.
  have h_witness : ∀ I ∈ s, ∃ S : Slice m k, I ⊆ S.val ∧ (∀ J ∈ s, J ≠ I → ¬J ⊆ S.val) := by
    intro I hI
    let others := s.erase I
    have h_others_card : ∀ J ∈ others, J.card = d := fun J hJ =>
      hs_card J (Finset.mem_of_mem_erase hJ)
    have h_others_ne : ∀ J ∈ others, J ≠ I := fun J hJ =>
      Finset.ne_of_mem_erase hJ
    have h_enough : k - d ≤ m - d - others.card := by
      have : others.card ≤ s.card - 1 := by
        simp only [others]
        exact Nat.le_sub_one_of_lt (Finset.card_erase_lt_of_mem hI)
      omega
    obtain ⟨S, hI_sub, h_not_sub⟩ := exists_witness_slice_for_indicator m k d hd I (hs_card I hI)
      others h_others_card h_others_ne h_enough
    exact ⟨S, hI_sub, fun J hJ hJI => h_not_sub J (Finset.mem_erase.mpr ⟨hJI, hJ⟩)⟩

  -- A default slice, used outside `s`.
  have h_default_exists : ∃ S : Slice m k, True := by
    have h_card : k ≤ Fintype.card (Fin m) := by simp; omega
    obtain ⟨S_val, _, hS_card⟩ := Finset.exists_subset_card_eq h_card
    exact ⟨⟨S_val, hS_card⟩, trivial⟩
  let default_slice : Slice m k := h_default_exists.choose

  let x : Finset (Fin m) → Slice m k := fun I =>
    if hI : I ∈ s then (h_witness I hI).choose else default_slice
  apply linearIndependent_of_diagonal_eval s (fun I => indicatorMonomial I) x
  · intro I hI
    have hspec := (h_witness I hI).choose_spec
    simp only [x, hI, dite_true]
    exact indicatorMonomial_eq_one_of_subset I _ hspec.1
  · intro I hI J hJ hIJ
    have hspec := (h_witness I hI).choose_spec
    simp only [x, hI, dite_true]
    exact indicatorMonomial_eq_zero_of_not_subset J _ (hspec.2 J hJ hIJ.symm)


end Slice.Fourier
