import UniqueGames.LongCode.Averaging

/-!
# From candidate lists to an outer labeling

Combinatorial list-to-labeling lemmas for the long-code composition theorem.

This file formalizes the outer rounding step of the long-code reduction: if a set of left
vertices of measure `μ` carries labels such that, for each of them, a `c`-fraction of its edges
lands in a right list of size at most `M`, then labelling each right vertex by the best label of
its list gives an outer labeling of value at least `μ · c / M`
(`exists_longCodeOuterLabeling_of_good_lists`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Extend a label choice on a predicate `good` by the default label `0`. -/
def longCodeExtendGoodLabel
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (ℓ : ∀ u, good u → Fin R) : G.U → Fin R :=
  fun u => if hu : good u then ℓ u hu else 0

/-- The fraction of left edges `(u, k)` with `u` good, right endpoint `v`, and the left label of
`u` mapped to `j` by the edge permutation. -/
def longCodeRightListScore
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (v : G.V) (j : Fin R) : ℝ :=
  by
    classical
    exact
      Probability.avg fun uk : G.U × Fin D =>
        if good uk.1 ∧ G.edgeVertex uk.1 uk.2 = v ∧ G.edgePerm uk.1 uk.2 (labU uk.1) = j then 1 else 0

theorem longCodeRightListScore_nonneg
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (v : G.V) (j : Fin R) :
    0 ≤ longCodeRightListScore G good labU v j := by
  unfold longCodeRightListScore Probability.avg
  apply div_nonneg
  · refine Finset.sum_nonneg ?_
    intro uk huk
    split_ifs <;> positivity
  · positivity

/-- A maximizing label inside `L v`, defaulting to `0` when the list is empty. -/
def longCodeMaxListLabel
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (L : G.V → Finset (Fin R)) (v : G.V) : Fin R :=
  by
    classical
    exact
      if hL : (L v).Nonempty then
        letI : Nonempty {j // j ∈ L v} := by
          rcases hL with ⟨j, hj⟩
          exact ⟨⟨j, hj⟩⟩
        let jmax : {j // j ∈ L v} :=
          Classical.choose (Finite.exists_max fun j : {j // j ∈ L v} =>
            longCodeRightListScore G good labU v j.1)
        jmax.1
      else 0

theorem longCodeRightListScore_le_maxListLabel
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (L : G.V → Finset (Fin R)) (v : G.V)
    {j : Fin R} (hj : j ∈ L v) :
    longCodeRightListScore G good labU v j
      ≤
    longCodeRightListScore G good labU v (longCodeMaxListLabel G good labU L v) := by
  classical
  have hL : (L v).Nonempty := ⟨j, hj⟩
  let : Nonempty {j // j ∈ L v} := by
    rcases hL with ⟨j, hj⟩
    exact ⟨⟨j, hj⟩⟩
  let hmax :
      ∃ jmax : {j // j ∈ L v},
        ∀ j' : {j // j ∈ L v},
          longCodeRightListScore G good labU v j'.1
            ≤
          longCodeRightListScore G good labU v jmax.1 :=
    Finite.exists_max fun j : {j // j ∈ L v} =>
      longCodeRightListScore G good labU v j.1
  let jmax : {j // j ∈ L v} :=
    Classical.choose hmax
  have hjmax :
      ∀ j' : {j // j ∈ L v},
        longCodeRightListScore G good labU v j'.1
          ≤
        longCodeRightListScore G good labU v jmax.1 :=
    Classical.choose_spec hmax
  simpa [longCodeMaxListLabel, hL, hmax, jmax] using hjmax ⟨j, hj⟩

theorem sum_longCodeRightListScore_le_card_mul_max
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (L : G.V → Finset (Fin R)) (v : G.V) :
    Finset.sum (L v) (fun j => longCodeRightListScore G good labU v j)
      ≤
    (L v).card * longCodeRightListScore G good labU v (longCodeMaxListLabel G good labU L v) := by
  classical
  calc
    Finset.sum (L v) (fun j => longCodeRightListScore G good labU v j)
      ≤
    Finset.sum (L v) (fun _ => longCodeRightListScore G good labU v
      (longCodeMaxListLabel G good labU L v)) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        exact longCodeRightListScore_le_maxListLabel G good labU L v hj
    _ = (L v).card * longCodeRightListScore G good labU v (longCodeMaxListLabel G good labU L v) := by
      simp

theorem sum_longCodeRightListScore_le_cardBound_mul_max
    {R D M : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (L : G.V → Finset (Fin R))
    (hL : ∀ v, (L v).card ≤ M) (v : G.V) :
    Finset.sum (L v) (fun j => longCodeRightListScore G good labU v j)
      ≤
    M * longCodeRightListScore G good labU v (longCodeMaxListLabel G good labU L v) := by
  calc
    Finset.sum (L v) (fun j => longCodeRightListScore G good labU v j)
      ≤
    (L v).card * longCodeRightListScore G good labU v (longCodeMaxListLabel G good labU L v) :=
      sum_longCodeRightListScore_le_card_mul_max G good labU L v
    _ ≤ M * longCodeRightListScore G good labU v (longCodeMaxListLabel G good labU L v) := by
      have hnonneg :=
        longCodeRightListScore_nonneg G good labU v (longCodeMaxListLabel G good labU L v)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL v) hnonneg

theorem sum_longCodeRightListScore_eq_good_list_mass
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (L : G.V → Finset (Fin R)) :
    Finset.sum Finset.univ (fun v : G.V =>
      Finset.sum (L v) (fun j => longCodeRightListScore G good labU v j))
      =
    Probability.avg (fun uk : G.U × Fin D =>
      if good uk.1 ∧ G.edgePerm uk.1 uk.2 (labU uk.1) ∈ L (G.edgeVertex uk.1 uk.2)
      then (1 : ℝ) else 0) := by
  classical
  unfold longCodeRightListScore Probability.avg
  simp only [div_eq_mul_inv, Finset.sum_mul]
  have hswap1 :
      (Finset.sum Finset.univ fun v : G.V =>
        Finset.sum (L v) fun j =>
          Finset.sum Finset.univ fun uk : G.U × Fin D =>
            (if good uk.1 ∧
                G.edgeVertex uk.1 uk.2 = v ∧
                G.edgePerm uk.1 uk.2 (labU uk.1) = j
              then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹)
        =
      (Finset.sum Finset.univ fun uk : G.U × Fin D =>
        Finset.sum Finset.univ fun v : G.V =>
          Finset.sum (L v) fun j =>
            (if good uk.1 ∧
                G.edgeVertex uk.1 uk.2 = v ∧
                G.edgePerm uk.1 uk.2 (labU uk.1) = j
              then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro uk huk
    rw [Finset.sum_comm]
  rw [hswap1]
  refine Finset.sum_congr rfl ?_
  intro uk huk
  let v := G.edgeVertex uk.1 uk.2
  let j := G.edgePerm uk.1 uk.2 (labU uk.1)
  rw [Finset.sum_eq_single v]
  · have hsingle :
        (Finset.sum (L v) fun j' =>
          (if good uk.1 ∧ G.edgePerm uk.1 uk.2 (labU uk.1) = j' then (1 : ℝ) else 0) *
            (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹)
          =
        (if good uk.1 ∧ j ∈ L v then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹ := by
      by_cases hgood : good uk.1
      · by_cases hj : j ∈ L v
        · rw [Finset.sum_eq_single j]
          · simp [hgood, hj, j]
          · intro j' hj' hjne
            have hneq : ¬ G.edgePerm uk.1 uk.2 (labU uk.1) = j' := by
              intro hEq
              exact hjne (by simpa [j] using hEq.symm)
            simp [hgood, hneq]
          · intro hjnot
            exact (hjnot hj).elim
        · rw [Finset.sum_eq_zero]
          · simp [hgood, hj, j]
          · intro j' hj'
            have hneq : ¬ G.edgePerm uk.1 uk.2 (labU uk.1) = j' := by
              intro hEq
              apply hj
              simpa [j] using hEq ▸ hj'
            simp [hgood, hneq]
      · rw [Finset.sum_eq_zero]
        · simp [hgood, j]
        · intro j' hj'
          simp [hgood]
    simpa [v, j]
      using hsingle
  · intro v' hv' hvne
    rw [Finset.sum_eq_zero]
    intro j' hj'
    have hfalse :
        ¬ (good uk.1 ∧
            G.edgeVertex uk.1 uk.2 = v' ∧
            G.edgePerm uk.1 uk.2 (labU uk.1) = j') := by
      intro h
      exact hvne h.2.1.symm
    simp [hfalse]
  · simp [v]

/-- Labelling each right vertex `v` by the best label of its list `L v` gives an outer value at
least the total score of those labels. -/
theorem sum_longCodeMaxListLabelScore_le_outerValue
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (labU : G.U → Fin R) (L : G.V → Finset (Fin R)) :
    ∑ v : G.V, longCodeRightListScore G good labU v (longCodeMaxListLabel G good labU L v)
      ≤
    longCodeOuterValue G labU (longCodeMaxListLabel G good labU L) := by
  classical
  unfold longCodeRightListScore longCodeOuterValue Probability.avg
  simp only [div_eq_mul_inv]
  have hleftExpand :
      (∑ v : G.V,
        (∑ uk : G.U × Fin D,
            if good uk.1 ∧
                G.edgeVertex uk.1 uk.2 = v ∧
                G.edgePerm uk.1 uk.2 (labU uk.1) =
                  longCodeMaxListLabel G good labU L v
              then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹)
        =
      (∑ v : G.V,
        ∑ uk : G.U × Fin D,
          (if good uk.1 ∧
              G.edgeVertex uk.1 uk.2 = v ∧
              G.edgePerm uk.1 uk.2 (labU uk.1) =
                longCodeMaxListLabel G good labU L v
            then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    rw [Finset.sum_mul]
  have hswap :
      (∑ v : G.V,
        ∑ uk : G.U × Fin D,
          (if good uk.1 ∧
              G.edgeVertex uk.1 uk.2 = v ∧
              G.edgePerm uk.1 uk.2 (labU uk.1) =
                longCodeMaxListLabel G good labU L v
            then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹)
        =
      (∑ uk : G.U × Fin D,
        ∑ v : G.V,
          (if good uk.1 ∧
              G.edgeVertex uk.1 uk.2 = v ∧
              G.edgePerm uk.1 uk.2 (labU uk.1) =
                longCodeMaxListLabel G good labU L v
            then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹) := by
    rw [Finset.sum_comm]
  rw [hleftExpand, hswap]
  have hpoint :
      ∀ uk : G.U × Fin D,
        (∑ v : G.V,
          (if good uk.1 ∧
              G.edgeVertex uk.1 uk.2 = v ∧
              G.edgePerm uk.1 uk.2 (labU uk.1) =
                longCodeMaxListLabel G good labU L v
            then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹)
          ≤
        longCodeOuterEdgeSatisfied G labU (longCodeMaxListLabel G good labU L) uk.1 uk.2 *
          (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹ := by
    intro uk
    rw [Finset.sum_eq_single (G.edgeVertex uk.1 uk.2)]
    · by_cases hgood : good uk.1
      · by_cases hs :
            G.edgePerm uk.1 uk.2 (labU uk.1) =
              longCodeMaxListLabel G good labU L (G.edgeVertex uk.1 uk.2)
        · simp [longCodeOuterEdgeSatisfied, hgood, hs]
        · simp [longCodeOuterEdgeSatisfied, hgood, hs]
      · have hnonneg :
            0 ≤
              longCodeOuterEdgeSatisfied G labU (longCodeMaxListLabel G good labU L) uk.1 uk.2 *
                (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹ := by
          have hedge :
              0 ≤ longCodeOuterEdgeSatisfied G labU (longCodeMaxListLabel G good labU L) uk.1 uk.2 := by
            unfold longCodeOuterEdgeSatisfied
            split_ifs <;> positivity
          exact mul_nonneg hedge (by positivity)
        simpa [hgood] using hnonneg
    · intro v hv hvne
      have hfalse :
          ¬ (good uk.1 ∧
              G.edgeVertex uk.1 uk.2 = v ∧
              G.edgePerm uk.1 uk.2 (labU uk.1) = longCodeMaxListLabel G good labU L v) := by
        intro h
        exact hvne h.2.1.symm
      simp [hfalse]
    · simp
  have hsum :
      (∑ uk : G.U × Fin D,
        ∑ v : G.V,
          (if good uk.1 ∧
              G.edgeVertex uk.1 uk.2 = v ∧
              G.edgePerm uk.1 uk.2 (labU uk.1) =
                longCodeMaxListLabel G good labU L v
            then (1 : ℝ) else 0) * (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹)
        ≤
      ∑ uk : G.U × Fin D,
        longCodeOuterEdgeSatisfied G labU (longCodeMaxListLabel G good labU L) uk.1 uk.2 *
          (↑(Fintype.card (G.U × Fin D)) : ℝ)⁻¹ := by
    exact Finset.sum_le_sum (fun uk huk => hpoint uk)
  simpa [Finset.sum_mul] using hsum

/-- If every good left vertex sends at least a `c`-fraction of its edges into the right lists,
then the mass of good edges landing in the lists is at least `c` times the measure of the good
set. -/
theorem good_list_mass_ge_good_measure_mul_c
    {R D : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (ℓ : ∀ u, good u → Fin R) (L : G.V → Finset (Fin R)) (c : ℝ)
    (hc :
      ∀ u, ∀ hu : good u,
        c ≤ Probability.avg (fun k : Fin D =>
          if G.edgePerm u k (ℓ u hu) ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0)) :
    Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c
      ≤
    Probability.avg (fun uk : G.U × Fin D =>
      if good uk.1 ∧
          G.edgePerm uk.1 uk.2 (longCodeExtendGoodLabel G good ℓ uk.1) ∈
            L (G.edgeVertex uk.1 uk.2)
      then (1 : ℝ) else 0) := by
  let labU := longCodeExtendGoodLabel G good ℓ
  calc
    Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c
      =
    Probability.avg (fun u : G.U => (if good u then (1 : ℝ) else 0) * c) := by
      have hsum :
          (∑ u : G.U, if good u then c else 0)
            =
          ∑ u : G.U, (if good u then (1 : ℝ) else 0) * c := by
        refine Finset.sum_congr rfl ?_
        intro u hu
        by_cases hgu : good u <;> simp [hgu]
      calc
        Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c
          = c * ((((Finset.univ : Finset G.U).filter good).card : ℝ) / (Fintype.card G.U : ℝ)) := by
            classical
            have hind := Probability.avg_dite_indicator (α := G.U) (P := good)
            rw [hind]
            ring
        _ = (∑ u : G.U, if good u then c else 0) / (Fintype.card G.U : ℝ) := by
          classical
          have hcardsum :
              (((Finset.univ : Finset G.U).filter good).card : ℝ)
                =
              ∑ u : G.U, if good u then (1 : ℝ) else 0 := by
            simp
          rw [hcardsum]
          calc
            c * ((∑ u : G.U, if good u then (1 : ℝ) else 0) * (↑(Fintype.card G.U) : ℝ)⁻¹)
              = ((∑ u : G.U, if good u then (1 : ℝ) else 0) * c) * (↑(Fintype.card G.U) : ℝ)⁻¹ := by ring
            _ = ((∑ u : G.U, (if good u then (1 : ℝ) else 0) * c)) * (↑(Fintype.card G.U) : ℝ)⁻¹ := by
              rw [← Finset.sum_mul]
            _ = (∑ u : G.U, if good u then c else 0) / (Fintype.card G.U : ℝ) := by
              simp [div_eq_mul_inv]
        _ = Probability.avg (fun u : G.U => (if good u then (1 : ℝ) else 0) * c) := by
          unfold Probability.avg
          simp [hsum]
    _ ≤ Probability.avg (fun u : G.U =>
      if hu : good u then
        Probability.avg (fun k : Fin D =>
          if G.edgePerm u k (ℓ u hu) ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0)
      else 0) := by
        unfold Probability.avg
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum ?_
        intro u hu
        by_cases hgu : good u
        · simpa [hgu] using hc u hgu
        · simp [hgu]
    _ =
    Probability.avg (fun uk : G.U × Fin D =>
      if good uk.1 ∧
          G.edgePerm uk.1 uk.2 (labU uk.1) ∈ L (G.edgeVertex uk.1 uk.2)
      then (1 : ℝ) else 0) := by
        have hrew :
            Probability.avg (fun u : G.U =>
              if hu : good u then
                Probability.avg (fun k : Fin D =>
                  if G.edgePerm u k (ℓ u hu) ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0)
              else 0)
              =
            Probability.avg (fun u : G.U =>
              Probability.avg (fun k : Fin D =>
                if good u ∧
                    G.edgePerm u k (labU u) ∈ L (G.edgeVertex u k)
                then (1 : ℝ) else 0)) := by
          refine congrArg Probability.avg ?_
          funext u
          by_cases hgu : good u
          · simp [hgu, labU, longCodeExtendGoodLabel]
          · simp [hgu, labU, longCodeExtendGoodLabel]
        rw [hrew, avg_avg_eq_avg_prod]

/-- List decoding to a labeling: if every good left vertex `u` sends at least a `c`-fraction of
its edges, under its label `ℓ u`, into right lists of size at most `M > 0`, then some outer
labeling has value at least `μ · c / M`, where `μ` is the measure of the good set. -/
theorem exists_longCodeOuterLabeling_of_good_lists
    {R D M : ℕ} [NeZero R] (G : LongCodeOuter R D)
    (good : G.U → Prop) [DecidablePred good]
    (ℓ : ∀ u, good u → Fin R) (L : G.V → Finset (Fin R))
    (c : ℝ) (hM : 0 < M) (hL : ∀ v, (L v).card ≤ M)
    (hc :
      ∀ u, ∀ hu : good u,
        c ≤ Probability.avg (fun k : Fin D =>
          if G.edgePerm u k (ℓ u hu) ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0)) :
    ∃ labU : G.U → Fin R, ∃ labV : G.V → Fin R,
      Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c / M
        ≤
      longCodeOuterValue G labU labV := by
  classical
  let labU := longCodeExtendGoodLabel G good ℓ
  let labV := longCodeMaxListLabel G good labU L
  refine ⟨labU, labV, ?_⟩
  have hmass :
      Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c
        ≤
      Probability.avg (fun uk : G.U × Fin D =>
        if good uk.1 ∧ G.edgePerm uk.1 uk.2 (labU uk.1) ∈ L (G.edgeVertex uk.1 uk.2)
        then (1 : ℝ) else 0) :=
    good_list_mass_ge_good_measure_mul_c G good ℓ L c hc
  have hscore :
      Probability.avg (fun uk : G.U × Fin D =>
        if good uk.1 ∧ G.edgePerm uk.1 uk.2 (labU uk.1) ∈ L (G.edgeVertex uk.1 uk.2)
        then (1 : ℝ) else 0)
        ≤
      M * longCodeOuterValue G labU labV := by
    calc
      Probability.avg (fun uk : G.U × Fin D =>
        if good uk.1 ∧ G.edgePerm uk.1 uk.2 (labU uk.1) ∈ L (G.edgeVertex uk.1 uk.2)
        then (1 : ℝ) else 0)
          =
        Finset.sum Finset.univ (fun v : G.V =>
          Finset.sum (L v) (fun j => longCodeRightListScore G good labU v j)) := by
            symm
            exact sum_longCodeRightListScore_eq_good_list_mass G good labU L
      _ ≤ ∑ v : G.V, M * longCodeRightListScore G good labU v (labV v) := by
            refine Finset.sum_le_sum ?_
            intro v hv
            exact sum_longCodeRightListScore_le_cardBound_mul_max G good labU L hL v
      _ = M * ∑ v : G.V, longCodeRightListScore G good labU v (labV v) := by
            rw [← Finset.mul_sum]
      _ ≤ M * longCodeOuterValue G labU labV := by
            gcongr
            exact sum_longCodeMaxListLabelScore_le_outerValue G good labU L
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfinal :
      Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c
        ≤
      longCodeOuterValue G labU labV * M := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (le_trans hmass hscore)
  exact (div_le_iff₀ hMpos).mpr hfinal

end

end
end UniqueGames
