import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Bounds

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.CoeffEdge

Coefficient-level edge correlations for the general filtered-diagonal gadget.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Permutation action on codebook coefficient vectors induced by a label permutation. -/
def filteredDiagPermuteCoeff
    {q m : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (c : Fin m → ZMod q) : Fin m → ZMod q :=
  fun i => c (σ i)

/-- Coefficient-space edge correlation with singleton/higher-support acceptance coefficients. -/
def filteredDiagCoeffEdgeCorrelation
    {q m d Q : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (μu μv : (Fin m → ZMod q) → ℝ) : ℝ :=
  1 / Q
    + ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
        filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card
          * Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)

/-- Singleton line mass on coefficient profiles, aligned by `σ`. -/
def filteredDiagCoeffAlignedSingletonMass
    {q m : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (μu μv : (Fin m → ZMod q) → ℝ) : ℝ :=
  ∑ i : Fin m,
    Real.sqrt
      (μu (filteredDiagSingletonCoeff (q := q) (m := m) i)
        * μv (filteredDiagSingletonCoeff (q := q) (m := m) (σ i)))

lemma filteredDiagPermuteCoeff_singleton
    {q m : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    filteredDiagPermuteCoeff (q := q) (m := m) σ
      (filteredDiagSingletonCoeff (q := q) (m := m) (σ i))
      =
    filteredDiagSingletonCoeff (q := q) (m := m) i := by
  funext j
  simp [filteredDiagPermuteCoeff, filteredDiagSingletonCoeff]

lemma filteredDiagSingletonCoeff_injective
    {q m : ℕ} [Fact (1 < q)] :
    Function.Injective (filteredDiagSingletonCoeff (q := q) (m := m)) := by
  intro i j h
  have hsupp :=
    congrArg (filteredDiagCoeffSupport (q := q) (m := m)) h
  simpa [filteredDiagCoeffSupport_singleton] using hsupp

lemma filteredDiagCoeffSupport_perm
    {q m : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (c : Fin m → ZMod q) :
    (filteredDiagCoeffSupport (filteredDiagPermuteCoeff (q := q) (m := m) σ c)).card
      =
    (filteredDiagCoeffSupport c).card := by
  classical
  have hmem :
      ∀ i : Fin m,
        i ∈ filteredDiagCoeffSupport (filteredDiagPermuteCoeff (q := q) (m := m) σ c)
          ↔ σ i ∈ filteredDiagCoeffSupport c := by
    intro i
    simp [filteredDiagCoeffSupport, filteredDiagPermuteCoeff]
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).2
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact Finset.card_bij (fun i _ => σ i)
    (fun i hi => (hmem i).1 hi)
    (fun i _ j _ hij => σ.injective hij)
    (fun j hj => ⟨σ.symm j, (hmem (σ.symm j)).2 (by simpa using hj), by simp⟩)

lemma filteredDiagCoeff_eq_zero_of_support_eq_empty
    {q m : ℕ} [NeZero q] {c : Fin m → ZMod q}
    (h : filteredDiagCoeffSupport c = ∅) :
    c = 0 := by
  funext i
  by_contra hci
  have hi : i ∈ filteredDiagCoeffSupport c :=
    (mem_filteredDiagCoeffSupport_iff).2 hci
  rw [h] at hi
  simp at hi

lemma filteredDiagCoeffSupport_zero
    {q m : ℕ} :
    filteredDiagCoeffSupport (q := q) (m := m) (0 : Fin m → ZMod q) = ∅ := by
  simp [filteredDiagCoeffSupport]

lemma filteredDiagFoldedCoeff_perm_iff
    {q m : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (c : Fin m → ZMod q) :
    filteredDiagFoldedCoeff (filteredDiagPermuteCoeff (q := q) (m := m) σ c)
      ↔
    filteredDiagFoldedCoeff c := by
  unfold filteredDiagFoldedCoeff filteredDiagPermuteCoeff
  constructor <;> intro h
  · calc
      ∑ i : Fin m, c i
        = ∑ i : Fin m, c (σ i) := by
            simpa using (Equiv.sum_comp σ (g := c)).symm
      _ = 1 := h
  · calc
      ∑ i : Fin m, c (σ i)
        = ∑ i : Fin m, c i := by
            simpa using (Equiv.sum_comp σ (g := c))
      _ = 1 := h

lemma filteredDiagCoeffSupport_card_one_iff_singleton_of_folded
    {q m : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    {c : Fin m → ZMod q} (hfold : filteredDiagFoldedCoeff c) :
    (filteredDiagCoeffSupport c).card = 1
      ↔
    ∃ i : Fin m, c = filteredDiagSingletonCoeff (q := q) (m := m) i := by
  let : Fact (1 < q) := ⟨by omega⟩
  constructor
  · intro hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hsum_single : (∑ j : Fin m, c j) = c i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j hj hji
        have hjnot : j ∉ filteredDiagCoeffSupport c := by
          rw [hi]
          simp [hji]
        by_contra hcj
        exact hjnot ((mem_filteredDiagCoeffSupport_iff).2 hcj)
      · intro hi_univ
        exact False.elim (hi_univ (Finset.mem_univ i))
    have hci : c i = 1 := by
      simpa [filteredDiagFoldedCoeff, hsum_single] using hfold
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      simp [filteredDiagSingletonCoeff, hci]
    · have hjnot : j ∉ filteredDiagCoeffSupport c := by
        simp [hi, hji]
      have : c j = 0 := by
        by_contra hcj
        exact hjnot ((mem_filteredDiagCoeffSupport_iff).2 hcj)
      simp [filteredDiagSingletonCoeff, hji, this]
  · rintro ⟨i, rfl⟩
    simp [filteredDiagCoeffSupport_singleton]

lemma filteredDiagFoldedMinSupport_le_support_card_of_nonzero_not_singleton
    {q m : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    {c : Fin m → ZMod q}
    (hc : c ≠ 0)
    (hfold : filteredDiagFoldedCoeff c)
    (hnot1 : (filteredDiagCoeffSupport c).card ≠ 1) :
    filteredDiagFoldedMinSupport q ≤ (filteredDiagCoeffSupport c).card := by
  by_cases hq2 : q = 2
  · subst hq2
    simp [filteredDiagFoldedMinSupport]
    exact three_le_card_filteredDiagCoeffSupport_of_folded_zmod2 hfold hnot1
  · have hmin : filteredDiagFoldedMinSupport q = 2 := by
      simp [filteredDiagFoldedMinSupport, hq2]
    have hcard0 : (filteredDiagCoeffSupport c).card ≠ 0 := by
      intro h0
      have hsupp : filteredDiagCoeffSupport c = ∅ := Finset.card_eq_zero.mp h0
      exact hc (filteredDiagCoeff_eq_zero_of_support_eq_empty (q := q) (m := m) hsupp)
    rw [hmin]
    omega

lemma sum_filter_card_one_eq_alignedSingletonMass
    {q m : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (σ : Equiv.Perm (Fin m))
    (μu μv : (Fin m → ZMod q) → ℝ)
    (hsuppv :
      ∀ c, μv c ≠ 0 → filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c) :
    ∑ c ∈ (Finset.univ.erase (0 : Fin m → ZMod q)).filter
        (fun c => (filteredDiagCoeffSupport c).card = 1),
      Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
      =
    filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv := by
  classical
  let : Fact (1 < q) := ⟨by omega⟩
  let g : (Fin m → ZMod q) → ℝ := fun c =>
    Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
  let allSet : Finset (Fin m → ZMod q) :=
    (Finset.univ.erase (0 : Fin m → ZMod q)).filter
      (fun c => (filteredDiagCoeffSupport c).card = 1)
  let foldedSet : Finset (Fin m → ZMod q) :=
    allSet.filter fun c => filteredDiagFoldedCoeff c
  have hdrop : ∑ c ∈ allSet, g c = ∑ c ∈ foldedSet, g c := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro c hc
      exact (Finset.mem_filter.mp hc).1
    · intro c hcAll hcNotFoldedSet
      have hnotfold : ¬ filteredDiagFoldedCoeff c := by
        intro hfold
        exact hcNotFoldedSet (Finset.mem_filter.mpr ⟨hcAll, hfold⟩)
      have hc_ne_zero : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hcAll).1).1
      have hμv : μv c = 0 := by
        by_contra hμv_ne
        rcases hsuppv c hμv_ne with hemp | hfold
        · exact hc_ne_zero (filteredDiagCoeff_eq_zero_of_support_eq_empty (q := q) (m := m) hemp)
        · exact hnotfold hfold
      simp [g, hμv]
  change ∑ c ∈ allSet, g c =
    filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv
  rw [hdrop]
  unfold filteredDiagCoeffAlignedSingletonMass
  symm
  refine Finset.sum_bij
    (fun i _ => filteredDiagSingletonCoeff (q := q) (m := m) (σ i)) ?_ ?_ ?_ ?_
  · intro i hi
    have hne :
        filteredDiagSingletonCoeff (q := q) (m := m) (σ i) ≠ 0 := by
      intro h
      have := congrArg (fun c : Fin m → ZMod q => c (σ i)) h
      simp [filteredDiagSingletonCoeff] at this
    simp [foldedSet, allSet, hne, filteredDiagCoeffSupport_singleton,
      filteredDiagFoldedCoeff_singleton]
  · intro i hi j hj hij
    have hσ : σ i = σ j := filteredDiagSingletonCoeff_injective (q := q) (m := m) hij
    exact σ.injective hσ
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hAll, hfold⟩
    have hcard : (filteredDiagCoeffSupport c).card = 1 := (Finset.mem_filter.mp hAll).2
    rcases (filteredDiagCoeffSupport_card_one_iff_singleton_of_folded
        (q := q) (m := m) hq (c := c) hfold).1 hcard with ⟨k, hk⟩
    refine ⟨σ.symm k, by simp, ?_⟩
    rw [hk]
    simp
  · intro i hi
    simp [g, filteredDiagPermuteCoeff_singleton]

lemma sum_filteredDiagPermuteCoeff_erase
    {q m : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (μ : (Fin m → ZMod q) → ℝ) :
    ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
      μ (filteredDiagPermuteCoeff (q := q) (m := m) σ c)
      =
    ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q), μ c := by
  classical
  let e : (Fin m → ZMod q) ≃ (Fin m → ZMod q) :=
    { toFun := filteredDiagPermuteCoeff (q := q) (m := m) σ
      invFun := filteredDiagPermuteCoeff (q := q) (m := m) σ.symm
      left_inv := by
        intro c
        funext i
        simp [filteredDiagPermuteCoeff]
      right_inv := by
        intro c
        funext i
        simp [filteredDiagPermuteCoeff] }
  have hzero : e 0 = 0 := by
    funext i
    simp [e, filteredDiagPermuteCoeff]
  refine Finset.sum_bij (fun c _ => e c) ?_ ?_ ?_ ?_
  · intro c hc
    have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have : e c = e 0 := by simpa [hzero] using heq
    exact hc_ne (e.injective this)
  · intro c _ c' _ hcc'
    exact e.injective hcc'
  · intro c hc
    have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
    refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hsymm
    have hc0 : c = 0 := by
      rw [← e.apply_symm_apply c, hsymm, hzero]
    exact hc_ne hc0
  · intro c hc
    rfl

lemma filteredDiagCoeffNonemptyMass_eq_one_sub_empty
    {q m Q : ℕ} [NeZero q]
    (μ : (Fin m → ZMod q) → ℝ)
    (htotal : ∑ c : Fin m → ZMod q, μ c = 1)
    (hempty : filteredDiagSupportMass μ ∅ = 1 / Q) :
    ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q), μ c = 1 - 1 / Q := by
  have hzero : μ 0 = 1 / Q := by
    have hset :
        (Finset.univ.filter (fun c : Fin m → ZMod q => filteredDiagCoeffSupport c = ∅))
          = ({0} : Finset (Fin m → ZMod q)) := by
      ext c
      constructor
      · intro hc
        have hsupp : filteredDiagCoeffSupport c = ∅ := (Finset.mem_filter.mp hc).2
        have hc0 : c = 0 := filteredDiagCoeff_eq_zero_of_support_eq_empty (q := q) (m := m) hsupp
        simp [hc0]
      · intro hc
        have hc0 : c = 0 := by simpa using hc
        simp [hc0, filteredDiagCoeffSupport_zero]
    simpa [filteredDiagSupportMass, hset] using hempty
  have hsplit :=
    Finset.sum_erase_add (Finset.univ : Finset (Fin m → ZMod q)) μ (Finset.mem_univ 0)
  rw [htotal] at hsplit
  linarith

lemma sum_sqrt_perm_mul_le_one_sub_empty
    {q m Q : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m))
    (μu μv : (Fin m → ZMod q) → ℝ)
    (hμu_nonneg : ∀ c, 0 ≤ μu c)
    (hμv_nonneg : ∀ c, 0 ≤ μv c)
    (htotalu : ∑ c : Fin m → ZMod q, μu c = 1)
    (htotalv : ∑ c : Fin m → ZMod q, μv c = 1)
    (hemptyu : filteredDiagSupportMass μu ∅ = 1 / Q)
    (hemptyv : filteredDiagSupportMass μv ∅ = 1 / Q) :
    ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
      Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
      ≤
    1 - 1 / Q := by
  let s := Finset.univ.erase (0 : Fin m → ZMod q)
  let fu : (Fin m → ZMod q) → ℝ := fun c =>
    μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c)
  let fv : (Fin m → ZMod q) → ℝ := fun c => μv c
  have hsqrt :
      ∑ c ∈ s, Real.sqrt (fu c * fv c)
        =
      ∑ c ∈ s, Real.sqrt (fu c) * Real.sqrt (fv c) := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    rw [Real.sqrt_mul (hμu_nonneg _)]
  calc
    ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
        Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
      =
    ∑ c ∈ s, Real.sqrt (fu c) * Real.sqrt (fv c) := by
      simpa [s, fu, fv] using hsqrt
    _ ≤
    Real.sqrt (∑ c ∈ s, fu c) * Real.sqrt (∑ c ∈ s, fv c) :=
      Real.sum_sqrt_mul_sqrt_le
        (s := s) (f := fu) (g := fv)
        (fun c => hμu_nonneg _) (fun c => hμv_nonneg _)
    _ ≤ 1 - 1 / Q := by
      have hsumu : ∑ c ∈ s, fu c = 1 - 1 / Q := by
        rw [show (∑ c ∈ s, fu c) =
            ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
              μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) by
              simp [s, fu]]
        rw [sum_filteredDiagPermuteCoeff_erase (q := q) (m := m) σ μu]
        exact filteredDiagCoeffNonemptyMass_eq_one_sub_empty
          (q := q) (m := m) (Q := Q) μu htotalu hemptyu
      have hsumv : ∑ c ∈ s, fv c = 1 - 1 / Q := by
        rw [show (∑ c ∈ s, fv c) =
            ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q), μv c by
              simp [s, fv]]
        exact filteredDiagCoeffNonemptyMass_eq_one_sub_empty
          (q := q) (m := m) (Q := Q) μv htotalv hemptyv
      have hnonneg : (0 : ℝ) ≤ 1 - (1 : ℝ) / Q := by
        have hmass : 0 ≤ ∑ c ∈ s, fv c :=
          Finset.sum_nonneg (fun c hc => hμv_nonneg c)
        simpa [hsumv] using hmass
      rw [hsumu, hsumv]
      rw [← Real.sqrt_mul hnonneg (1 - (1 : ℝ) / Q)]
      rw [Real.sqrt_mul_self hnonneg]

theorem filteredDiagCoeffEdgeCorrelation_le_baseline_add_gap_singleton
    {q m d Q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (σ : Equiv.Perm (Fin m))
    (μu μv : (Fin m → ZMod q) → ℝ)
    (hμu_nonneg : ∀ c, 0 ≤ μu c)
    (hμv_nonneg : ∀ c, 0 ≤ μv c)
    (hsuppv :
      ∀ c, μv c ≠ 0 → filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c)
    (hupperu : ∑ c : Fin m → ZMod q, μu c = 1)
    (hupperv : ∑ c : Fin m → ZMod q, μv c = 1)
    (hemptyu : filteredDiagSupportMass μu ∅ = 1 / Q)
    (hemptyv : filteredDiagSupportMass μv ∅ = 1 / Q) :
    filteredDiagCoeffEdgeCorrelation (q := q) (m := m) (d := d) (Q := Q) σ μu μv
      ≤
    filteredDiagBaseline q d Q
      + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
          * filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv := by
  classical
  unfold filteredDiagCoeffEdgeCorrelation filteredDiagBaseline
  have hterm :
      ∀ c : Fin m → ZMod q,
        c ≠ 0 →
        filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card
          * Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
        ≤
        if (filteredDiagCoeffSupport c).card = 1 then
          filteredDiagHonestCoeff q d
            * Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
        else
          filteredDiagBadCoeff q d
            * Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c) := by
    intro c hc
    by_cases hcard : (filteredDiagCoeffSupport c).card = 1
    · simp [hcard, filteredDiagAcceptCoeff_one]
    · by_cases hμvc : μv c = 0
      · simp [hμvc, hcard]
      · have hfolded : filteredDiagFoldedCoeff c := by
          rcases hsuppv c hμvc with hempty | hf
          · exfalso
            exact hc (filteredDiagCoeff_eq_zero_of_support_eq_empty (q := q) (m := m) hempty)
          · exact hf
        have hmin : filteredDiagFoldedMinSupport q ≤ (filteredDiagCoeffSupport c).card :=
          filteredDiagFoldedMinSupport_le_support_card_of_nonzero_not_singleton
            (q := q) (m := m) hq hc hfolded hcard
        have hcoeff :
            filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card
              ≤ filteredDiagBadCoeff q d :=
          filteredDiagAcceptCoeff_le_of_support_ge hq hmin
        have hsqrt_nonneg :
            0 ≤ Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c) :=
          Real.sqrt_nonneg _
        have := mul_le_mul_of_nonneg_right hcoeff hsqrt_nonneg
        simpa [hcard] using this
  have hbad_nonneg : 0 ≤ filteredDiagBadCoeff q d := by
    have hunif : (1 : ℝ) / q ≤ filteredDiagBadCoeff q d :=
      filteredDiagUniformCoeff_le_badCoeff (q := q) (d := d) hq
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hq
    have hdiv_nonneg : 0 ≤ (1 : ℝ) / q :=
      div_nonneg zero_le_one (le_of_lt hq0)
    exact hdiv_nonneg.trans hunif
  have hsplit :
      ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
        filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card
          * Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
      ≤
      filteredDiagHonestCoeff q d * filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv
        + filteredDiagBadCoeff q d * (1 - (1 : ℝ) / Q - filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv) := by
    let g : (Fin m → ZMod q) → ℝ := fun c =>
      Real.sqrt (μu (filteredDiagPermuteCoeff (q := q) (m := m) σ c) * μv c)
    let singSet : Finset (Fin m → ZMod q) :=
      (Finset.univ.erase (0 : Fin m → ZMod q)).filter
        (fun c => (filteredDiagCoeffSupport c).card = 1)
    let otherSet : Finset (Fin m → ZMod q) :=
      (Finset.univ.erase (0 : Fin m → ZMod q)).filter
        (fun c => (filteredDiagCoeffSupport c).card ≠ 1)
    have hsplitSets :
        ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
          filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card * g c
        ≤
        ∑ c ∈ singSet, filteredDiagHonestCoeff q d * g c
          + ∑ c ∈ otherSet, filteredDiagBadCoeff q d * g c := by
      let s : Finset (Fin m → ZMod q) := Finset.univ.erase (0 : Fin m → ZMod q)
      let p : (Fin m → ZMod q) → Prop := fun c => (filteredDiagCoeffSupport c).card = 1
      have hsum_if :
          ∑ c ∈ s,
              (if p c then filteredDiagHonestCoeff q d * g c
               else filteredDiagBadCoeff q d * g c)
            =
          ∑ c ∈ singSet, filteredDiagHonestCoeff q d * g c
            + ∑ c ∈ otherSet, filteredDiagBadCoeff q d * g c := by
        have hpart :=
          Finset.sum_filter_add_sum_filter_not
            (s := s) (p := p)
            (f := fun c =>
              if p c then filteredDiagHonestCoeff q d * g c
              else filteredDiagBadCoeff q d * g c)
        rw [← hpart]
        rw [show singSet = s.filter p by
          ext c
          simp [singSet, s, p]]
        rw [show otherSet = s.filter (fun c => ¬ p c) by
          ext c
          simp [otherSet, s, p]]
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro c hc
          have hpc : p c := (Finset.mem_filter.mp hc).2
          simp [hpc]
        · refine Finset.sum_congr rfl ?_
          intro c hc
          have hnpc : ¬ p c := (Finset.mem_filter.mp hc).2
          simp [hnpc]
      calc
        ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
            filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card * g c
          ≤
        ∑ c ∈ s,
            (if p c then filteredDiagHonestCoeff q d * g c
             else filteredDiagBadCoeff q d * g c) := by
            refine Finset.sum_le_sum ?_
            intro c hc
            simpa [s, p, g] using hterm c ((Finset.mem_erase.mp hc).1)
        _ = _ := hsum_if
    have hsing :
        ∑ c ∈ singSet, g c =
          filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv := by
      simpa [g, singSet] using
        sum_filter_card_one_eq_alignedSingletonMass (q := q) (m := m) hq σ μu μv hsuppv
    have htotg :
        ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q), g c
          ≤ 1 - (1 : ℝ) / Q := by
      simpa [g] using
        sum_sqrt_perm_mul_le_one_sub_empty (q := q) (m := m) (Q := Q) σ μu μv
          hμu_nonneg hμv_nonneg hupperu hupperv hemptyu hemptyv
    have hother :
        ∑ c ∈ otherSet, g c
          ≤ 1 - (1 : ℝ) / Q
            - filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv := by
      have hpart :
          ∑ c ∈ singSet, g c + ∑ c ∈ otherSet, g c
            = ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q), g c := by
        rw [show otherSet = (Finset.univ.erase (0 : Fin m → ZMod q)).filter
            (fun c => ¬ (filteredDiagCoeffSupport c).card = 1) by
              ext c; simp [otherSet]]
        exact Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.erase (0 : Fin m → ZMod q))
          (p := fun c => (filteredDiagCoeffSupport c).card = 1)
          (f := g)
      rw [hsing] at hpart
      linarith
    calc
      ∑ c ∈ Finset.univ.erase (0 : Fin m → ZMod q),
          filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card * g c
        ≤
      ∑ c ∈ singSet, filteredDiagHonestCoeff q d * g c
        + ∑ c ∈ otherSet, filteredDiagBadCoeff q d * g c := hsplitSets
      _ =
      filteredDiagHonestCoeff q d * filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv
        + filteredDiagBadCoeff q d * ∑ c ∈ otherSet, g c := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsing]
      _ ≤
      filteredDiagHonestCoeff q d * filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv
        + filteredDiagBadCoeff q d * (1 - (1 : ℝ) / Q - filteredDiagCoeffAlignedSingletonMass (q := q) (m := m) σ μu μv) := by
          gcongr
  linarith

end

end UniqueGames.ConstantRegime
