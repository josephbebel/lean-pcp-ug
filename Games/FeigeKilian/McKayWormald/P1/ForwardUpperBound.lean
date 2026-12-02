import Games.FeigeKilian.McKayWormald.P1.SignedCorrection

/-!
# McKay--Wormald: an upper bound on forward d-switchings from the signed `P₁` correction

A valid labelled forward d-switching maps back to an initial choice that is not a bad choice
(`mckayWormaldDSwitchingForwardBadChoice`). Hence a lower bound on the number of bad initial
choices gives an upper bound on the total number of valid forward switchings out of a class. The
bad choices are bounded below by the four `P₁` events minus their pairwise intersections (the
shared-intersection aggregate plus a non-shared term `16 δ d⁴` per pairing). Combined with a
lower bound on reverse switchings, this gives a lower bound on the ratio of adjacent class sizes.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The initial choice underlying a valid forward d-switching is not a bad choice. -/
lemma mckayWormaldDSwitchingForwardInitialChoiceMap_not_bad
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (x : {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p x}) :
    ¬ mckayWormaldDSwitchingForwardBadChoice p
      (mckayWormaldDSwitchingForwardInitialChoiceMap x) := by
  rcases x.2 with ⟨hpoints, hmate15, hmate26, hmate37, hmate48, hB, hC, hcells,
    hAA, hBC, hDD, hAB, hBD, hApc, hCD⟩
  have hcell01 : x.1.p1.1 ≠ x.1.p2.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide)
  have hcell04 : x.1.p1.1 ≠ x.1.p6.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (0 : Fin 6)) (j := (4 : Fin 6)) (by decide)
  have hcell02 : x.1.p1.1 ≠ x.1.p4.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (0 : Fin 6)) (j := (2 : Fin 6)) (by decide)
  have hcell05 : x.1.p1.1 ≠ x.1.p8.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (0 : Fin 6)) (j := (5 : Fin 6)) (by decide)
  have hcell12 : x.1.p2.1 ≠ x.1.p4.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (1 : Fin 6)) (j := (2 : Fin 6)) (by decide)
  have hcell15 : x.1.p2.1 ≠ x.1.p8.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (1 : Fin 6)) (j := (5 : Fin 6)) (by decide)
  have hcell42 : x.1.p6.1 ≠ x.1.p4.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (4 : Fin 6)) (j := (2 : Fin 6)) (by decide)
  have hcell45 : x.1.p6.1 ≠ x.1.p8.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (4 : Fin 6)) (j := (5 : Fin 6)) (by decide)
  have hcell32 : x.1.p5.1 ≠ x.1.p4.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (3 : Fin 6)) (j := (2 : Fin 6)) (by decide)
  have hcell35 : x.1.p5.1 ≠ x.1.p8.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (3 : Fin 6)) (j := (5 : Fin 6)) (by decide)
  have hcell34 : x.1.p5.1 ≠ x.1.p6.1 :=
    mckayWormaldDSwitchingSixCellsDistinct_ne hcells
      (i := (3 : Fin 6)) (j := (4 : Fin 6)) (by decide)
  intro hz
  rcases hz with hz | hz
  · rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact hcell01 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell04 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell02 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell05 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell12 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell15 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell42 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell45 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell32 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell35 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
    · exact hcell34 (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingCellMap, hmate15, hmate26, hmate48] using hz)
  · rcases hz with hz | hz | hz | hz
    · exact hz (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingForwardInitialChoice, hmate15, hmate26, hmate48] using hAB)
    · exact hz (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingForwardInitialChoice, hmate15, hmate26, hmate48] using hBD)
    · exact hz (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingForwardInitialChoice, hmate15, hmate26, hmate48] using hApc)
    · exact hz (by simpa [mckayWormaldDSwitchingForwardInitialChoiceMap,
        mckayWormaldDSwitchingForwardInitialChoice, hmate15, hmate26, hmate48] using hCD)

/-- For a class with no loops and no triple links, the total number of valid forward
d-switchings out of the class is at most `|class| · 4 δ (n d - 4 δ)²` minus the signed `P₁`
correction: the four-event aggregate minus the shared pairwise intersections and
`|class| · 16 δ d⁴` (all in truncated natural subtraction). -/
theorem mckayWormaldDSwitchingForwardValidLabelClassAggregate_le_candidate_sub_p1SignedCorrection
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * (i.2.1.1 : ℕ) * (n * d - 4 * i.2.1.1) ^ 2) -
        (mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
          (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (16 * (i.2.1.1 : ℕ) * ((d * d) * (d * d))))) := by
  let P := mckayWormaldConfigurationClass i
  let candidate : ℕ := 4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2
  let valid : P → ℕ := fun p =>
    Fintype.card
      {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let bad : P → ℕ := fun p =>
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
        mckayWormaldDSwitchingForwardBadChoice p.1.1 z}
  let good : P → ℕ := fun p =>
    Fintype.card
      {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
        ¬ mckayWormaldDSwitchingForwardBadChoice p.1.1 z}
  have hvalid_le_good : ∀ p : P, valid p ≤ good p := by
    intro p
    let f :
        {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} →
        {z : mckayWormaldDSwitchingForwardInitialChoice p.1.1 //
          ¬ mckayWormaldDSwitchingForwardBadChoice p.1.1 z} :=
      fun x => ⟨mckayWormaldDSwitchingForwardInitialChoiceMap x,
        mckayWormaldDSwitchingForwardInitialChoiceMap_not_bad x⟩
    have hf : Function.Injective f := by
      intro x y hxy
      exact mckayWormaldDSwitchingForwardInitialChoiceMap_injective
        (congrArg (fun z => z.1) hxy)
    exact Fintype.card_le_of_injective f hf
  have hsum_valid :
      (∑ p : P, valid p) ≤ ∑ p : P, good p := by
    apply Finset.sum_le_sum
    intro p hp
    exact hvalid_le_good p
  have hbad_le : ∀ p : P, bad p ≤ Fintype.card
      (mckayWormaldDSwitchingForwardInitialChoice p.1.1) := by
    intro p
    exact Fintype.card_subtype_le _
  have hgood_eq : (∑ p : P, good p) =
      (∑ p : P, Fintype.card
        (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) -
        ∑ p : P, bad p := by
    calc
      (∑ p : P, good p) =
          ∑ p : P, (Fintype.card
            (mckayWormaldDSwitchingForwardInitialChoice p.1.1) - bad p) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [good, bad, P]
      _ = (∑ p : P, Fintype.card
        (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) -
          ∑ p : P, bad p := by
        rw [Finset.sum_tsub_distrib (s := Finset.univ)]
        intro p hp
        exact hbad_le p
  have hcandidate :
      (∑ p : P, Fintype.card
        (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) =
        Fintype.card P * candidate := by
    simpa [P, candidate] using
      (mckayWormaldDSwitching_cleanCandidateAggregate i (by simpa using hiell)
        (by simpa using hit))
  have hbad :
      mckayWormaldDSwitchingForwardBadChoiceClassAggregate i ≥
        mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
          (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
            Fintype.card P * (16 * i.2.1.1 * ((d * d) * (d * d)))) := by
    simpa [P] using
      (mckayWormaldDSwitchingForwardBadChoice_classAggregate_ge_p1Branches_sub_shared_add_twoStepScale
        i hiell hit)
  have hbad_def :
      (∑ p : P, bad p) =
        mckayWormaldDSwitchingForwardBadChoiceClassAggregate i := by
    rfl
  have hgood_le :
      (∑ p : P, good p) ≤
        Fintype.card P * candidate -
          (mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
            (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
              Fintype.card P * (16 * i.2.1.1 * ((d * d) * (d * d))))) := by
    calc
      (∑ p : P, good p) =
          (∑ p : P, Fintype.card
            (mckayWormaldDSwitchingForwardInitialChoice p.1.1)) -
            ∑ p : P, bad p := hgood_eq
      _ = Fintype.card P * candidate -
          mckayWormaldDSwitchingForwardBadChoiceClassAggregate i := by
        rw [hcandidate, hbad_def]
      _ ≤ _ := by
        exact Nat.sub_le_sub_left hbad _
  calc
    (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingForwardPredicate p.1.1 x}) =
        ∑ p : P, valid p := by rfl
    _ ≤ ∑ p : P, good p := hsum_valid
    _ ≤ _ := hgood_le
    _ = _ := by simp [P, candidate, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- If `0 ≤ L` is a lower bound on the averaged number of reverse switchings out of the class with
`δ - 1` double links, and `U` an upper bound on the averaged number of forward switchings out of
class `i`, then `L / U ≤ |class i| / |class (i with δ - 1)|`. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_of_forwardAverageUpperBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x})
    (L U : ℝ)
    (hL : 0 ≤ L)
    (hlower :
      L ≤
        (((∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ)))
    (hupper :
      (((∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x} : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ)) ≤ U) :
    L / U ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  let F : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let D : ℝ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i))
  change L / U ≤ C / D
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hcard
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast hpred
  have hF : 0 < F := by
    dsimp [F]
    exact hforward
  have hFpos : 0 < (F : ℝ) / C := by
    exact div_pos (by exact_mod_cast hF) hC
  have hUpos : 0 < U := lt_of_lt_of_le hFpos hupper
  have hstep1 : L / U ≤ L / ((F : ℝ) / C) := by
    exact div_le_div_of_nonneg_left hL hFpos hupper
  have hstep2 :
      L / ((F : ℝ) / C) ≤
        (((∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i),
          Fintype.card {x : mckayWormaldDSwitchingLabel n d //
            mckayWormaldDSwitchingReversePredicate q.1.1 x} : ℕ) : ℝ) / D) /
          ((F : ℝ) / C) := by
    exact div_le_div_of_nonneg_right hlower hFpos.le
  have hratio := mckayWormaldDSwitching_classRatio_eq_reverseAverage_div_forwardAverage
    i hi hcard hpred hF
  rw [hratio]
  exact hstep1.trans hstep2

/-- The lower bound on the ratio of adjacent class sizes for a class with no loops and no triple
links: `R / (U / |class i|) ≤ |class i| / |class (i with δ - 1)|`, where `R` is the explicit lower
bound on the averaged number of reverse switchings and `U` the upper bound of
`mckayWormaldDSwitchingForwardValidLabelClassAggregate_le_candidate_sub_p1SignedCorrection`. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_p1SignedCorrection
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x}) :
    let R : ℕ :=
      (n * d * (d - 1)) ^ 2 -
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * i.1.1) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
          2 * (4 * (i.2.1.1 - 1)) * d *
            (n * d * (d - 1)) +
          16 * (i.2.1.1 - 1) * (d - 2) *
            (n * d * (d - 1)))
    let U : ℕ :=
      Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2) -
        (mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
          (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (16 * i.2.1.1 * ((d * d) * (d * d)))))
    ((R : ℝ) /
        ((U : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  dsimp only
  let R : ℕ :=
    (n * d * (d - 1)) ^ 2 -
      (n * d * (d - 1) * (d * (d - 1)) +
        8 * (n * d * (d - 1)) * d ^ 2 +
        3 * (n * d * (d - 1)) * d ^ 3 +
        2 * (2 * i.1.1) * (d * (d - 1)) *
          (n * d * (d - 1)) +
        6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
        2 * (4 * (i.2.1.1 - 1)) * d *
          (n * d * (d - 1)) +
        16 * (i.2.1.1 - 1) * (d - 2) *
          (n * d * (d - 1)))
  let U : ℕ :=
    Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2) -
        (mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i -
          (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i +
            Fintype.card (mckayWormaldConfigurationClass i) *
              (16 * i.2.1.1 * ((d * d) * (d * d)))))
  let F : ℕ := ∑ p : mckayWormaldConfigurationClass i,
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let C : ℝ := Fintype.card (mckayWormaldConfigurationClass i)
  let CP : ℕ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldClassIndexDoublePred i))
  let Rsum : ℕ := ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
    Fintype.card {x : mckayWormaldDSwitchingLabel n d //
      mckayWormaldDSwitchingReversePredicate q.1.1 x}
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast hcard
  have hCP : 0 < CP := by
    dsimp [CP]
    exact hpred
  have hF : 0 < F := by
    dsimp [F]
    exact hforward
  have hupperNat :=
    mckayWormaldDSwitchingForwardValidLabelClassAggregate_le_candidate_sub_p1SignedCorrection
      i hloop htriple
  have hupper : (F : ℝ) / C ≤ (U : ℝ) / C := by
    apply (div_le_div_iff_of_pos_right hC).2
    exact_mod_cast hupperNat
  have hreverseNat :=
    mckayWormaldDSwitching_reverseClassFiber_card_ge_validLabels_sharpY4 i htriple
  have hreverse : CP * R ≤ Rsum := by
    simpa only [CP, R, Rsum] using hreverseNat
  have hreverseR : (CP : ℝ) * (R : ℝ) ≤ (Rsum : ℝ) := by
    exact_mod_cast hreverse
  have hlower : (R : ℝ) ≤ (Rsum : ℝ) / (CP : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hCP)).2
    simpa only [mul_comm] using hreverseR
  have hq :=
    mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_of_forwardAverageUpperBound
      i hi hcard hpred hF (R : ℝ) ((U : ℝ) / C)
      (by exact_mod_cast (Nat.zero_le R)) hlower hupper
  change (R : ℝ) / ((U : ℝ) / C) ≤ C / (CP : ℝ)
  exact hq

end
end
end Games.FeigeKilian
