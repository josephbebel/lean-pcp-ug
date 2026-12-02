import UniqueGames.DKKMS.TheoremB.FrontierEdges
import UniqueGames.DKKMS.TheoremB.FrontierSquare
import UniqueGames.DKKMS.Applications.WeightedSquare

namespace UniqueGames.DKKMS.TheoremB

open MultWeightedGame

noncomputable def squareSlotMultiplicity (precision : ℕ) (Q : MultWeightedGame)
    (i : Fin (squareSlots Q.nE).length) : ℕ :=
  let p := (squareSlotEquiv Q.nE).val i
  encodedSquareMultiplicity (precision * Q.nE * Q.nE + 1) Q.encode p.1.1 p.1.2

/-- The unrounded mass of a slot, before normalization and with the wire scale applied. -/
noncomputable def scaledSquareSlotMass (precision : ℕ) (Q : MultWeightedGame)
    (i : Fin (squareSlots Q.nE).length) : ℝ :=
  let p := (squareSlotEquiv Q.nE).val i
  if Q.rightIdx p.1.1 = Q.rightIdx p.1.2 then
    ((precision * Q.nE * Q.nE + 1 : ℕ) * Q.mult p.1.1 * Q.mult p.1.2 : ℕ) /
      (encodedIncidentMass Q.encode (Q.rightIdx p.1.1) : ℝ)
  else 0

theorem scaledSquareSlotMass_total (precision : ℕ) (Q : MultWeightedGame) :
    (∑ i, scaledSquareSlotMass precision Q i) =
      2 * (precision * Q.nE * Q.nE + 1 : ℕ) * (∑ i, (Q.mult i : ℝ)) := by
  let scale : ℕ := precision * Q.nE * Q.nE + 1
  let d (i : Fin Q.nE) := encodedIncidentMass Q.encode (Q.rightIdx i)
  let mass (i j : Fin Q.nE) : ℝ :=
    if Q.rightIdx i = Q.rightIdx j then (scale * Q.mult i * Q.mult j : ℕ) / (d i : ℝ)
    else 0
  have hm (i : Fin Q.nE) : (∑ j, mass i j) = (scale : ℝ) * Q.mult i := by
    have hd (j : Fin Q.nE) : d j =
        ∑ e : Fin Q.nE, if Q.rightIdx j = Q.rightIdx e then Q.mult e else 0 := by
      dsimp only [d]
      rw [encodedIncidentMass_encode]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : Q.rightIdx j = Q.rightIdx e
      · simp only [if_pos h, if_pos h.symm]
      · simp only [if_neg h, if_neg (Ne.symm h)]
    have hs : (∑ j : Fin Q.nE, if Q.rightIdx i = Q.rightIdx j then (Q.mult j : ℝ) else 0) =
        (d i : ℝ) := by
      rw [hd, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    calc
      (∑ j, mass i j) =
          ((scale : ℝ) * Q.mult i *
            ∑ j : Fin Q.nE, if Q.rightIdx i = Q.rightIdx j then (Q.mult j : ℝ) else 0) /
            (d i : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : Q.rightIdx i = Q.rightIdx j <;> simp [mass, h, Nat.cast_mul]
      _ = (scale : ℝ) * Q.mult i := by
        rw [hs]
        by_cases h : d i = 0
        · have hi : Q.mult i ≤ d i := by
            rw [hd]
            simpa using (Finset.single_le_sum (f := fun j : Fin Q.nE =>
              if Q.rightIdx i = Q.rightIdx j then Q.mult j else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          simp [h, Nat.eq_zero_of_le_zero (h ▸ hi)]
        · exact mul_div_cancel_right₀ _ (by exact_mod_cast h)
  change (∑ i, mass ((squareSlotEquiv Q.nE).val i).1.1 ((squareSlotEquiv Q.nE).val i).1.2) = _
  rw [(squareSlotEquiv Q.nE).val.sum_comp (fun p => mass p.1.1 p.1.2),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← two_mul, ← Finset.mul_sum, hm]
  rw [← mul_assoc]

open WeightedTwoToOneSquare in
theorem encodedIncidentMass_normalized (Q : MultWeightedGame) (b : Fin Q.nB) :
    rightMass Q.toWeighted.game b =
      (encodedIncidentMass Q.encode b : ℝ) / ((∑ e, Q.mult e : ℕ) : ℝ) := by
  classical
  unfold rightMass incident
  rw [encodedIncidentMass_encode, Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  have h : Q.toWeighted.game.right e = b ↔ Q.rightIdx e = b.val := Fin.ext_iff
  by_cases he : Q.rightIdx e = b.val
  · rw [if_pos (h.mpr he), if_pos he]
    rfl
  · rw [if_neg (fun hb => he (h.mp hb)), if_neg he]
    simp

open WeightedTwoToOneSquare in
theorem scaledSquareSlotMass_eq_pairWeight (precision : ℕ) (Q : MultWeightedGame)
    (p : SquareEdge Q.toWeighted.game) (flip : Bool) :
    scaledSquareSlotMass precision Q ((squareSlotEquiv Q.nE).val.symm ((p.1.val, p.2.val), flip)) =
      ((precision * Q.nE * Q.nE + 1 : ℕ) : ℝ) * ((∑ e, Q.mult e : ℕ) : ℝ) *
        pairWeight Q.toWeighted.game p := by
  have hr := (Finset.mem_filter.mp p.2.prop).2
  have he : Q.rightIdx p.1.val = Q.rightIdx p.2.val := (congrArg Fin.val hr).symm
  unfold scaledSquareSlotMass
  simp only [Equiv.apply_symm_apply, if_pos he, Nat.cast_mul]
  unfold pairWeight
  rw [encodedIncidentMass_normalized Q (Q.toWeighted.game.right p.1.val)]
  have hrval : (Q.toWeighted.game.right p.1.val).val = Q.rightIdx p.1.val := rfl
  rw [hrval]
  change _ = _ * (((Q.mult p.1.val : ℝ) / _) * ((Q.mult p.2.val : ℝ) / _) / _)
  have ht := Q.total_cast_ne_zero
  by_cases hd : encodedIncidentMass Q.encode (Q.rightIdx p.1.val) = 0
  · simp [hd]
  · have hd' : (encodedIncidentMass Q.encode (Q.rightIdx p.1.val) : ℝ) ≠ 0 := by
      exact_mod_cast hd
    field_simp [ht, hd']
    <;> ring

open WeightedTwoToOneSquare in
theorem encodedSquareAcceptance_count (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (p : SquareEdge Q.toWeighted.game) (a a' : Fin Q.sA) :
    (∑ flip : Bool, if encodedSquareAcceptance flip Q.encode p.1.val p.2.val a a' = true
      then (1 : ℝ) else 0) =
      if (squareGame Q.toWeighted.game hQ).accepts p a a' then 1 else 0 := by
  classical
  let G := Q.toWeighted.game
  let i := p.1.val
  let j := p.2.val
  have hj : j ∈ G.edges := (Finset.mem_filter.mp p.2.prop).1
  let b := edgeMap G hQ i p.1.prop a
  let b' := edgeMap G hQ j hj a'
  let sameRank := encodedFiberRank Q.encode i a b == encodedFiberRank Q.encode j a' b
  have hB : unaryVectorEntry Q.encode 3 = Q.sB := by
    simp [unaryVectorEntry, MultWeightedGame.encode, Function.iterate_succ_apply', unary]
  have htest (flip : Bool) :
      encodedSquareAcceptance flip Q.encode i j a a' = true ↔ b = b' ∧ sameRank ≠ flip := by
    unfold encodedSquareAcceptance
    rw [hB, List.any_eq_true]
    constructor
    · rintro ⟨v, hv, h⟩
      let k : Fin Q.sB := ⟨v, List.mem_range.mp hv⟩
      simp only [Bool.and_eq_true] at h
      have hi : b = k := (accepts_iff_edgeMap G hQ i p.1.prop a k).mp
        (show Q.acc i a k = true from (encodedAcceptance_encode Q i a k).symm ▸ h.1.1)
      have hj' : b' = k := (accepts_iff_edgeMap G hQ j hj a' k).mp
        (show Q.acc j a' k = true from (encodedAcceptance_encode Q j a' k).symm ▸ h.1.2)
      refine ⟨hi.trans hj'.symm, ?_⟩
      dsimp only [sameRank]
      rw [hi]
      exact bne_iff_ne.mp h.2
    · rintro ⟨h, hf⟩
      refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
      simp only [Bool.and_eq_true]
      rw [encodedAcceptance_encode Q i a b, encodedAcceptance_encode Q j a' b]
      change (G.accepts i a b ∧ G.accepts j a' b) ∧ (sameRank != flip) = true
      exact ⟨⟨(accepts_iff_edgeMap G hQ i p.1.prop a b).mpr rfl,
        (accepts_iff_edgeMap G hQ j hj a' b).mpr h.symm⟩, bne_iff_ne.mpr hf⟩
  have haccept : (squareGame Q.toWeighted.game hQ).accepts p a a' ↔ b = b' := Iff.rfl
  have htest' (flip : Bool) :
      encodedSquareAcceptance flip Q.encode p.1.val p.2.val a a' = true ↔
        b = b' ∧ sameRank ≠ flip := htest flip
  simp only [Fintype.sum_bool, htest', haccept]
  by_cases h : b = b' <;> cases hr : sameRank <;> simp [h, hr]

theorem squareSlotMultiplicity_rounding (precision : ℕ) (Q : MultWeightedGame)
    (i : Fin (squareSlots Q.nE).length) :
    (squareSlotMultiplicity precision Q i : ℝ) ≤ scaledSquareSlotMass precision Q i ∧
      scaledSquareSlotMass precision Q i < (squareSlotMultiplicity precision Q i : ℝ) + 1 := by
  unfold squareSlotMultiplicity scaledSquareSlotMass
  dsimp only
  rw [encodedSquareMultiplicity_encode, encodedIncidentMass_encode]
  split_ifs with h
  · generalize (precision * Q.nE * Q.nE + 1) * Q.mult _ * Q.mult _ = m
    generalize (∑ e : Fin Q.nE, if Q.rightIdx e = Q.rightIdx _ then Q.mult e else 0) = d
    by_cases hd : d = 0
    · subst d
      simp
    · have hdNat : 0 < d := Nat.pos_of_ne_zero hd
      have hdReal : 0 < (d : ℝ) := by exact_mod_cast hdNat
      obtain ⟨hl, hu⟩ := squareMultiplicity_rounding m d hdNat
      exact ⟨(le_div_iff₀ hdReal).2 (by exact_mod_cast hl),
        (div_lt_iff₀ hdReal).2 (by exact_mod_cast hu)⟩
  · norm_num

theorem squareSlotMultiplicity_sum_rounding (precision : ℕ) (Q : MultWeightedGame)
    (slots : Finset (Fin (squareSlots Q.nE).length)) :
    0 ≤ (∑ i ∈ slots, scaledSquareSlotMass precision Q i) -
        ∑ i ∈ slots, (squareSlotMultiplicity precision Q i : ℝ) ∧
      (∑ i ∈ slots, scaledSquareSlotMass precision Q i) -
        ∑ i ∈ slots, (squareSlotMultiplicity precision Q i : ℝ) ≤ (slots.card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (squareSlotMultiplicity_rounding precision Q i).1
  · have h := Finset.sum_le_sum (s := slots) (g := fun _ => (1 : ℝ))
      (fun i _ => (sub_le_iff_le_add.mpr (by
        simpa only [add_comm] using (squareSlotMultiplicity_rounding precision Q i).2.le) :
          scaledSquareSlotMass precision Q i - (squareSlotMultiplicity precision Q i : ℝ) ≤ 1))
    simpa using h

theorem squareSlotMultiplicity_normalized_rounding (precision : ℕ) (Q : MultWeightedGame)
    (slots : Finset (Fin (squareSlots Q.nE).length))
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i) :
    |(∑ i ∈ slots, (squareSlotMultiplicity precision Q i : ℝ)) /
        (∑ i, (squareSlotMultiplicity precision Q i : ℝ)) -
      (∑ i ∈ slots, scaledSquareSlotMass precision Q i) /
        (∑ i, scaledSquareSlotMass precision Q i)| ≤
      ((squareSlots Q.nE).length : ℝ) / ∑ i, scaledSquareSlotMass precision Q i := by
  let A := ∑ i ∈ slots, (squareSlotMultiplicity precision Q i : ℝ)
  let B := ∑ i, (squareSlotMultiplicity precision Q i : ℝ)
  let C := ∑ i ∈ slots, scaledSquareSlotMass precision Q i
  let D := ∑ i, scaledSquareSlotMass precision Q i
  let N := ((squareSlots Q.nE).length : ℝ)
  change |A / B - C / D| ≤ N / D
  have hB : 0 < B := by dsimp [B]; exact_mod_cast hpos
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hAB : A ≤ B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  obtain ⟨hDB₀, hDB⟩ := squareSlotMultiplicity_sum_rounding precision Q Finset.univ
  change 0 ≤ D - B at hDB₀
  have hDB' : D - B ≤ N := by simpa [D, B, N] using hDB
  have hD : 0 < D := by linarith
  obtain ⟨hCA₀, hCA⟩ := squareSlotMultiplicity_sum_rounding precision Q slots
  change 0 ≤ C - A at hCA₀
  have hCA' : C - A ≤ N := by
    refine hCA.trans ?_
    dsimp [N]
    exact_mod_cast (Finset.card_le_univ slots).trans_eq (Fintype.card_fin _)
  have hratio : A / B ≤ 1 := (div_le_one hB).2 hAB
  have hprod₀ : 0 ≤ A / B * (D - B) := mul_nonneg (div_nonneg hA₀ hB.le) hDB₀
  have hprod : A / B * (D - B) ≤ N :=
    (mul_le_of_le_one_left hDB₀ hratio).trans hDB'
  have heq : A / B - C / D = (A / B * (D - B) - (C - A)) / D := by
    field_simp
    <;> ring
  rw [heq, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The weighted game represented by the squared wire table. -/
noncomputable def squareGameFromSlots (precision : ℕ) (Q : MultWeightedGame)
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i) : MultWeightedGame where
  nA := Q.nA
  nB := Q.nA
  sA := Q.sA
  sB := Q.sA
  nE := (squareSlots Q.nE).length
  leftIdx i := Q.leftIdx ((squareSlotEquiv Q.nE).val i).1.1
  rightIdx i := Q.leftIdx ((squareSlotEquiv Q.nE).val i).1.2
  mult := squareSlotMultiplicity precision Q
  acc i a b :=
    let p := (squareSlotEquiv Q.nE).val i
    encodedSquareAcceptance p.2 Q.encode p.1.1 p.1.2 a b
  leftIdx_lt i := Q.leftIdx_lt _
  rightIdx_lt i := Q.leftIdx_lt _
  total_pos := hpos

/-- The score of an assignment using the exact mass on the serialized square slots. -/
noncomputable def exactSquareSlotScore (precision : ℕ) (Q : MultWeightedGame)
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i)
    (c : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment) : ℝ := by
  classical
  exact
    (∑ i ∈ Finset.univ.filter ((squareGameFromSlots precision Q hpos).toWeighted.game.Satisfies c),
      scaledSquareSlotMass precision Q i) / ∑ i, scaledSquareSlotMass precision Q i

theorem squareGameFromSlots_score_rounding (precision : ℕ) (Q : MultWeightedGame)
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i)
    (c : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment) :
    |(squareGameFromSlots precision Q hpos).toWeighted.game.value c -
        exactSquareSlotScore precision Q hpos c| ≤
      ((squareSlots Q.nE).length : ℝ) / ∑ i, scaledSquareSlotMass precision Q i := by
  classical
  let P := squareGameFromSlots precision Q hpos
  let slots := Finset.univ.filter (P.toWeighted.game.Satisfies c)
  have hscore : P.toWeighted.game.value c =
      (∑ i ∈ slots, (squareSlotMultiplicity precision Q i : ℝ)) /
        ∑ i, (squareSlotMultiplicity precision Q i : ℝ) := by
    rw [WeightedGame.value, wexp, Finset.sum_div]
    simp only [slots, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    change ((squareSlotMultiplicity precision Q i : ℝ) /
      ((∑ j, squareSlotMultiplicity precision Q j : ℕ) : ℝ)) *
        (if P.toWeighted.game.Satisfies c i then 1 else 0) = _
    rw [Nat.cast_sum]
    split <;> simp
  change |P.toWeighted.game.value c - _| ≤ _
  rw [hscore]
  exact squareSlotMultiplicity_normalized_rounding precision Q slots hpos

open WeightedTwoToOneSquare in
theorem exactSquareSlotScore_eq (precision : ℕ) (Q : MultWeightedGame)
    (hQ : Q.toWeighted.IsDTo1 2) (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i)
    (c : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment) :
    exactSquareSlotScore precision Q hpos c =
      (squareGame Q.toWeighted.game hQ).value ⟨c.labelA, c.labelB⟩ / 2 := by
  classical
  let G := Q.toWeighted.game
  let P := squareGameFromSlots precision Q hpos
  let S := squareGame G hQ
  let c' : S.Assignment := ⟨c.labelA, c.labelB⟩
  let e := (squareSlotEquiv Q.nE).val
  let f (p : Fin Q.nE × Fin Q.nE) (flip : Bool) : ℝ :=
    if encodedSquareAcceptance flip Q.encode p.1 p.2
        (c.labelA (G.left p.1)) (c.labelB (G.left p.2)) = true then
      scaledSquareSlotMass precision Q (e.symm (p, flip))
    else 0
  let scale : ℝ := ((precision * Q.nE * Q.nE + 1 : ℕ) : ℝ) * ((∑ i, Q.mult i : ℕ) : ℝ)
  let good (p : Fin Q.nE × Fin Q.nE) := Q.rightIdx p.1 = Q.rightIdx p.2
  let equiv : SquareEdge G ≃ {p : Fin Q.nE × Fin Q.nE // good p} :=
    { toFun := fun p => ⟨(p.1.val, p.2.val),
        (congrArg Fin.val (Finset.mem_filter.mp p.2.prop).2).symm⟩
      invFun := fun p => ⟨⟨p.val.1, Finset.mem_univ _⟩,
        ⟨p.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext p.prop.symm⟩⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have hbad (p : Fin Q.nE × Fin Q.nE) (hp : ¬good p) (flip : Bool) : f p flip = 0 := by
    change Q.rightIdx p.1 ≠ Q.rightIdx p.2 at hp
    have hm : scaledSquareSlotMass precision Q (e.symm (p, flip)) = 0 := by
      simpa only [scaledSquareSlotMass, e, Equiv.apply_symm_apply, if_neg hp]
    simp [f, hm]
  have hgood (p : SquareEdge G) :
      (∑ flip, f (equiv p).val flip) =
        scale * (pairWeight G p * if S.Satisfies c' p then 1 else 0) := by
    have hf (flip : Bool) : f (equiv p).val flip =
        (scale * pairWeight G p) *
          (if encodedSquareAcceptance flip Q.encode p.1.val p.2.val
            (c.labelA (G.left p.1.val)) (c.labelB (G.left p.2.val)) = true then 1 else 0) := by
      change (if encodedSquareAcceptance flip Q.encode p.1.val p.2.val
        (c.labelA (G.left p.1.val)) (c.labelB (G.left p.2.val)) = true then
        scaledSquareSlotMass precision Q (e.symm ((p.1.val, p.2.val), flip)) else 0) = _
      have hm := scaledSquareSlotMass_eq_pairWeight precision Q p flip
      change scaledSquareSlotMass precision Q (e.symm ((p.1.val, p.2.val), flip)) =
        scale * pairWeight G p at hm
      erw [hm]
      split <;> simp
    simp only [hf, ← Finset.mul_sum]
    erw [encodedSquareAcceptance_count Q hQ p]
    change scale * pairWeight G p * (if S.Satisfies c' p then 1 else 0) = _
    rw [mul_assoc]
  have hnum :
      (∑ i ∈ Finset.univ.filter (P.toWeighted.game.Satisfies c),
        scaledSquareSlotMass precision Q i) = scale * S.value c' := by
    erw [Finset.sum_filter]
    calc
      _ = ∑ i, f (e i).1 (e i).2 := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [f]
        rw [show e.symm ((e i).1, (e i).2) = i from e.symm_apply_apply i]
        congr 1
      _ = ∑ p : Fin Q.nE × Fin Q.nE, ∑ flip, f p flip := by
        rw [e.sum_comp (fun p => f p.1 p.2), Fintype.sum_prod_type]
      _ = ∑ p : {p : Fin Q.nE × Fin Q.nE // good p}, ∑ flip, f p.val flip := by
        have hu : Finset.univ.subtype good = Finset.univ := by ext; simp
        rw [← hu, Finset.sum_subtype_eq_sum_filter (fun p => ∑ flip, f p flip) (p := good),
          Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split
        · rfl
        · rename_i hp
          simp [hbad p hp]
      _ = scale * S.value c' := by
        rw [← equiv.sum_comp (fun p => ∑ flip, f p.val flip)]
        simp only [hgood, ← Finset.mul_sum]
        rfl
  change _ / _ = S.value c' / 2
  rw [hnum, scaledSquareSlotMass_total, ← Nat.cast_sum]
  rw [show (2 : ℝ) * ((precision * Q.nE * Q.nE + 1 : ℕ) : ℝ) *
    ((∑ i, Q.mult i : ℕ) : ℝ) = 2 * scale from mul_assoc _ _ _]
  have hs : scale ≠ 0 := mul_ne_zero (by positivity) Q.total_cast_ne_zero
  change scale * S.value c' / (2 * scale) = S.value c' / 2
  field_simp

theorem squareGameFromSlots_score_error_le_inv_precision (precision : ℕ) (hp : 0 < precision)
    (Q : MultWeightedGame) (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i)
    (c : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment) :
    |(squareGameFromSlots precision Q hpos).toWeighted.game.value c -
        exactSquareSlotScore precision Q hpos c| ≤ 1 / (precision : ℝ) := by
  refine (squareGameFromSlots_score_rounding precision Q hpos c).trans ?_
  rw [scaledSquareSlotMass_total, squareSlots_length]
  have ht : 1 ≤ ∑ i, (Q.mult i : ℝ) := by exact_mod_cast Q.total_pos
  have hs : 0 < ((precision * Q.nE * Q.nE + 1 : ℕ) : ℝ) := by positivity
  have hp' : 0 < (precision : ℝ) := by exact_mod_cast hp
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hs) (by linarith)) hp').2
  calc
    ((Q.nE * Q.nE * 2 : ℕ) : ℝ) * precision ≤
        2 * ((precision * Q.nE * Q.nE + 1 : ℕ) : ℝ) := by
      push_cast
      ring_nf
      linarith
    _ ≤ _ := by
      rw [one_mul]
      exact le_mul_of_one_le_right (by positivity) ht

open WeightedTwoToOneSquare in
theorem squareGameFromSlots_score_approx (precision : ℕ) (hp : 0 < precision)
    (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i)
    (c : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment) :
    |(squareGameFromSlots precision Q hpos).toWeighted.game.value c -
      (squareGame Q.toWeighted.game hQ).value ⟨c.labelA, c.labelB⟩ / 2| ≤
      1 / (precision : ℝ) := by
  rw [← exactSquareSlotScore_eq precision Q hQ hpos c]
  exact squareGameFromSlots_score_error_le_inv_precision precision hp Q hpos c

open WeightedTwoToOneSquare in
theorem squareGameFromSlots_complete (precision : ℕ) (hp : 0 < precision)
    (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i)
    (c : Q.toWeighted.game.Assignment) :
    ∃ d : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment,
      Q.toWeighted.game.value c - 1 / 2 - 1 / (precision : ℝ) ≤
        (squareGameFromSlots precision Q hpos).toWeighted.game.value d := by
  let sq := squareAssignment Q.toWeighted.game hQ c
  let d : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment :=
    ⟨sq.labelA, sq.labelB⟩
  have hd : (⟨d.labelA, d.labelB⟩ :
      (squareGame Q.toWeighted.game hQ).Assignment) = sq := rfl
  have hround := (abs_le.mp (squareGameFromSlots_score_approx precision hp Q hQ hpos d)).1
  rw [hd] at hround
  exact ⟨d, by linarith [squareGame_value_ge Q.toWeighted.game hQ c]⟩

open WeightedTwoToOneSquare in
theorem squareGameFromSlots_sound (precision : ℕ) (hp : 0 < precision)
    (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i)
    (d : (squareGameFromSlots precision Q hpos).toWeighted.game.Assignment) :
    ∃ c : Q.toWeighted.game.Assignment,
      (squareGameFromSlots precision Q hpos).toWeighted.game.value d ≤
        Q.toWeighted.game.value c / 2 + 1 / (precision : ℝ) := by
  obtain ⟨c, hc⟩ := exists_sourceAssignment_value_ge Q.toWeighted.game hQ
    ⟨d.labelA, d.labelB⟩
  have hround := (abs_le.mp (squareGameFromSlots_score_approx precision hp Q hQ hpos d)).2
  exact ⟨c, by linarith⟩

theorem squareGameFromSlots_isUniqueGame (precision : ℕ) (Q : MultWeightedGame)
    (hQ : Q.toWeighted.IsDTo1 2) (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i) :
    (squareGameFromSlots precision Q hpos).toWeighted.IsUniqueGame := by
  intro i _
  let p := (squareSlotEquiv Q.nE).val i
  let f := squarePermutation Q hQ p.2 p.1.1 p.1.2
  refine ⟨f, ?_, ?_⟩
  · exact encodedSquareAcceptance_iff Q hQ p.2 p.1.1 p.1.2
  · intro b
    let e : {a : Fin Q.sA // f a = b} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨f.symm b, f.apply_symm_apply b⟩
        left_inv := fun a => Subtype.ext (f.symm_apply_eq.mpr a.prop.symm)
        right_inv := fun u => by cases u; rfl }
    exact (Nat.card_congr e).trans (by simp)

theorem squareGameFromSlots_encode (precision : ℕ) (Q : MultWeightedGame)
    (hpos : 0 < ∑ i, squareSlotMultiplicity precision Q i) :
    (squareGameFromSlots precision Q hpos).encode = encodedSquareGame precision Q.encode := by
  let P := squareGameFromSlots precision Q hpos
  let slots := squareSlots Q.nE
  let equiv := (squareSlotEquiv Q.nE).val
  have hnA : unaryVectorEntry Q.encode 0 = Q.nA := by
    simp [unaryVectorEntry, MultWeightedGame.encode, unary]
  have hsA : unaryVectorEntry Q.encode 2 = Q.sA := encodedLeftAlphabetSize_encode Q
  let row (p : (ℕ × ℕ) × Bool) := (List.range Q.sA).flatMap fun a =>
    (List.range Q.sA).map fun b => encodedSquareAcceptance p.2 Q.encode p.1.1 p.1.2 a b
  let acc := slots.flatMap row
  have hlen (p : (ℕ × ℕ) × Bool) : (row p).length = Q.sA * Q.sA := by
    simp [row, List.length_flatMap]
  have hAccLen : acc.length = slots.length * (Q.sA * Q.sA) := by
    have h (s : List ((ℕ × ℕ) × Bool)) :
        (s.flatMap row).length = s.length * (Q.sA * Q.sA) := by
      induction s with
      | nil => simp
      | cons p s ih => simp [hlen, ih, Nat.succ_mul, Nat.add_comm]
    exact h slots
  have hbit (i : Fin slots.length) (a b : Fin Q.sA) :
      acc.getD (i.val * (Q.sA * Q.sA) + (a.val * Q.sA + b.val)) false = P.acc i a b := by
    let j : Fin (Q.sA * Q.sA) := finProdFinEquiv (a, b)
    have jval : j.val = a.val * Q.sA + b.val := by
      change b.val + Q.sA * a.val = _
      ac_rfl
    rw [← jval]
    change (slots.flatMap row).getD _ false = _
    rw [getD_flatMap_fixedWidth slots row _ (fun p _ => hlen p) i j false, jval]
    have ha : a.val < (List.range Q.sA).length := by simpa using a.isLt
    change ((List.range Q.sA).flatMap fun x => (List.range Q.sA).map fun y =>
      encodedSquareAcceptance (slots.get i).2 Q.encode (slots.get i).1.1 (slots.get i).1.2 x y).getD
        (a.val * Q.sA + b.val) false = _
    rw [getD_flatMap_fixedWidth _ _ Q.sA (fun _ _ => by simp) ⟨a.val, ha⟩ b false]
    rw [List.getD_eq_getElem _ _ (by simpa using b.isLt), List.getElem_map]
    simp only [List.get_eq_getElem, List.getElem_range]
    rfl
  have hacc : P.accBits = acc := by
    apply List.ext_getElem
    · rw [accBits, List.length_ofFn]
      exact hAccLen.symm
    · intro t ht ht'
      let index : Fin (P.nE * (P.sA * P.sB)) := ⟨t, by simpa [accBits] using ht⟩
      let ij := finProdFinEquiv.symm index
      let ab := finProdFinEquiv.symm ij.2
      have atIndex : ij.1.val * (Q.sA * Q.sA) + (ab.1.val * Q.sA + ab.2.val) = t := by
        have ho := congrArg Fin.val (finProdFinEquiv.apply_symm_apply index)
        have hi := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ij.2)
        change ij.2.val + (Q.sA * Q.sA) * ij.1.val = t at ho
        change ab.2.val + Q.sA * ab.1.val = ij.2.val at hi
        rw [← ho, ← hi]
        ac_rfl
      simp only [accBits, List.getElem_ofFn]
      change P.acc ij.1 ab.1 ab.2 = acc[t]
      have hb := hbit ij.1 ab.1 ab.2
      rw [atIndex, List.getD_eq_getElem _ _ ht'] at hb
      exact hb.symm
  unfold encodedSquareGame
  dsimp only
  rw [hnA, hsA, encodedEdgeCount_encode]
  change P.encode = _
  unfold MultWeightedGame.encode
  rw [hacc]
  simp only [flatMap_unaryFrame_eq_unaryVec]
  have hleft : P.leftIdx = fun i => encodedEdgeField 5 Q.encode (slots.get i).1.1 := by
    funext i
    exact (encodedEdgeField_left_encode Q (equiv i).1.1).symm
  have hright : P.rightIdx = fun i => encodedEdgeField 5 Q.encode (slots.get i).1.2 := by
    funext i
    exact (encodedEdgeField_left_encode Q (equiv i).1.2).symm
  rw [hleft, hright]
  rfl

theorem squareSlotMultiplicity_total_pos (precision : ℕ) (hp : 0 < precision)
    (Q : MultWeightedGame) : 0 < ∑ t, squareSlotMultiplicity precision Q t := by
  classical
  have hn : 0 < Q.nE := Q.nE_pos
  have hne : (Finset.univ : Finset (Fin Q.nE)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ Q.mult hne
  have hm : 0 < Q.mult i := by
    by_contra! h
    have ht : ∑ j, Q.mult j = 0 := Finset.sum_eq_zero fun j hj =>
      Nat.eq_zero_of_le_zero ((hmax j hj).trans h)
    exact Q.total_pos.ne' ht
  let D := ∑ j : Fin Q.nE, if Q.rightIdx j = Q.rightIdx i then Q.mult j else 0
  have hDi : Q.mult i ≤ D := by
    have h := Finset.single_le_sum (f := fun j : Fin Q.nE =>
      if Q.rightIdx j = Q.rightIdx i then Q.mult j else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa using h
  have hD : D ≤ Q.nE * Q.mult i := by
    calc
      D ≤ ∑ _ : Fin Q.nE, Q.mult i := Finset.sum_le_sum fun j hj => by
        split
        · exact hmax j hj
        · exact Nat.zero_le _
      _ = _ := by simp
  let scale := precision * Q.nE * Q.nE + 1
  have hs : Q.nE ≤ scale := by
    have h1 : Q.nE ≤ precision * Q.nE := by simpa using Nat.mul_le_mul_right Q.nE hp
    have h2 : precision * Q.nE ≤ precision * Q.nE * Q.nE := by
      simpa using Nat.mul_le_mul_left (precision * Q.nE) hn
    exact h1.trans (h2.trans (Nat.le_succ _))
  have ht : D ≤ scale * Q.mult i * Q.mult i := by
    calc
      D ≤ Q.nE * Q.mult i := hD
      _ ≤ scale * Q.mult i := Nat.mul_le_mul_right _ hs
      _ ≤ scale * Q.mult i * Q.mult i := by
        simpa using Nat.mul_le_mul_left (scale * Q.mult i) hm
  let equiv := (squareSlotEquiv Q.nE).val
  let t := equiv.symm ((i, i), false)
  have he : equiv t = ((i, i), false) := equiv.apply_symm_apply _
  have hslot : 0 < squareSlotMultiplicity precision Q t := by
    unfold squareSlotMultiplicity
    change 0 < encodedSquareMultiplicity scale Q.encode (equiv t).1.1 (equiv t).1.2
    rw [he, encodedSquareMultiplicity_encode, ite_eq_left rfl]
    change 0 < scale * Q.mult i * Q.mult i / D
    exact Nat.div_pos ht (hm.trans_le hDi)
  exact hslot.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))

theorem encodedSquareGame_decodes (precision : ℕ) (hp : 0 < precision) (Q : MultWeightedGame) :
    let P := squareGameFromSlots precision Q (squareSlotMultiplicity_total_pos precision hp Q)
    MultWeightedGame.decode? (encodedSquareGame precision Q.encode) = some P := by
  intro P
  rw [← squareGameFromSlots_encode precision Q (squareSlotMultiplicity_total_pos precision hp Q)]
  exact P.decode?_encode

theorem encodedSquareGame_gap (precision : ℕ) (hp : 0 < precision)
    (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2) (yes no : ℝ) :
    ∃ P : MultWeightedGame,
      MultWeightedGame.decode? (encodedSquareGame precision Q.encode) = some P ∧
      P.toWeighted.IsUniqueGame ∧ P.sA = Q.sA ∧
      (Q.toWeighted.Yes yes → P.toWeighted.Yes (yes - 1 / 2 - 1 / (precision : ℝ))) ∧
      (Q.toWeighted.No no → P.toWeighted.No (no / 2 + 1 / (precision : ℝ))) := by
  let hpos := squareSlotMultiplicity_total_pos precision hp Q
  refine ⟨squareGameFromSlots precision Q hpos, encodedSquareGame_decodes precision hp Q,
    squareGameFromSlots_isUniqueGame precision Q hQ hpos, rfl, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ := squareGameFromSlots_complete precision hp Q hQ hpos c
    exact ⟨d, by linarith⟩
  · intro h d
    obtain ⟨c, hc⟩ := squareGameFromSlots_sound precision hp Q hQ hpos d
    linarith [h c]

end UniqueGames.DKKMS.TheoremB
