import UniqueGames.DKKMS.TheoremB.FrontierSquareValue

namespace UniqueGames.DKKMS.TheoremB

open MultWeightedGame
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Append a fresh identity constraint and scale the old multiplicities directly on the wire. -/
def encodedPadWithIdentity (num den : ℕ) (w : List Bool) : List Bool :=
  let a := unaryVectorEntry w 0
  let b := unaryVectorEntry w 1
  let s := unaryVectorEntry w 2
  let t := unaryVectorEntry w 3
  let n := unaryVectorEntry w 4
  let left := wirePairPrefix (wirePairSuffix^[5] w) ++ wirePair (unary a) []
  let right := wirePairPrefix (wirePairSuffix^[6] w) ++ wirePair (unary b) []
  let mult := (List.range n).flatMap (fun i =>
    wirePair (unary (den * encodedEdgeField 7 w i)) []) ++
    wirePair (unary (num * multiplicitySum n (wirePairPrefix (wirePairSuffix^[7] w)))) []
  let acc := wirePairSuffix^[8] w ++
    (List.range s).flatMap fun u => (List.range t).map fun v => u == v
  wirePair (unary (a + 1)) (wirePair (unary (b + 1))
    (wirePair (unary s) (wirePair (unary t)
      (wirePair (unary (n + 1)) (wirePair left (wirePair right (wirePair mult acc)))))))

theorem encodedPadWithIdentity_computableInPolyTime (num den : ℕ) :
    ComputableInPolyTime (encodedPadWithIdentity num den) encBits encBits := by
  have header (i : ℕ) := unaryVectorEntry_computableInPolyTime (id' (encIn := encBits)) (const i)
  have suffix (i : ℕ) := unaryVectorSuffix_computableInPolyTime (id' (encIn := encBits)) (const i)
  have field (i : ℕ) := wirePairPrefix_computableInPolyTime.comp (suffix i)
  have word {A : Type} {input : A ↪ List Bool} {f : A → ℕ}
      (hf : ComputableInPolyTime f input encUnary) :=
    (bitsReplicate true).comp hf
  have frame {A : Type} {input : A ↪ List Bool} {f : A → ℕ}
      (hf : ComputableInPolyTime f input encUnary) :=
    wirePair_computableInPolyTime.comp ((word hf).prod (const []))
  have rows := range.comp (header 4)
  have hmult := flatMapToBitsWithInput
    (f := fun w i => wirePair (unary (den * encodedEdgeField 7 w i)) []) rows
    (frame (unary_mul' (const den)
      (encodedEdgeField_computableInPolyTime 7 (fst encBits encUnary) (snd encBits encUnary))))
  let row := encPair encBits encUnary
  have hacc := flatMapToBitsWithInput
    (f := fun w u => (List.range (unaryVectorEntry w 3)).map fun v => u == v)
    (range.comp (header 2))
    (mapToBitsWithInput
      (f := fun (p : List Bool × ℕ) v => p.2 == v)
      ((range.comp (header 3)).comp (fst encBits encUnary))
      (unary_beq' ((snd encBits encUnary).comp (fst row encUnary)) (snd row encUnary)))
  have pair {f g : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
      (hg : ComputableInPolyTime g encBits encBits) :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  unfold encodedPadWithIdentity
  dsimp only
  exact pair (word (unary_add' (header 0) (const 1)))
    (pair (word (unary_add' (header 1) (const 1))) (pair (word (header 2)) (pair (word (header 3))
      (pair (word (unary_add' (header 4) (const 1)))
        (pair (bitsAppend (field 5) (frame (header 0))) (pair (bitsAppend (field 6) (frame (header 1)))
          (pair (bitsAppend hmult (frame (unary_mul' (const num)
            (multiplicitySum_computableInPolyTime (header 4) (field 7)))))
            (bitsAppend (suffix 8) hacc))))))))

/-- Scale every old multiplicity by `den` and add a disjoint identity constraint with
multiplicity `num` times the old total. -/
def padWithIdentity (Q : MultWeightedGame) (num den : ℕ) (hd : 0 < den) :
    MultWeightedGame where
  nA := Q.nA + 1
  nB := Q.nB + 1
  sA := Q.sA
  sB := Q.sB
  nE := Q.nE + 1
  leftIdx := Fin.lastCases Q.nA Q.leftIdx
  rightIdx := Fin.lastCases Q.nB Q.rightIdx
  mult := Fin.lastCases (num * ∑ e, Q.mult e) (fun e => den * Q.mult e)
  acc e := Fin.lastCases (fun a b => a.val == b.val) Q.acc e
  leftIdx_lt e := by
    refine Fin.lastCases ?_ (fun i => ?_) e
    · simp
    · simpa using Nat.lt_succ_of_lt (Q.leftIdx_lt i)
  rightIdx_lt e := by
    refine Fin.lastCases ?_ (fun i => ?_) e
    · simp
    · simpa using Nat.lt_succ_of_lt (Q.rightIdx_lt i)
  total_pos := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, ← Finset.mul_sum]
    exact Nat.add_pos_left (Nat.mul_pos hd Q.total_pos) _

theorem padWithIdentity_total (Q : MultWeightedGame) (num den : ℕ) (hd : 0 < den) :
    (∑ e, (padWithIdentity Q num den hd).mult e) = (den + num) * ∑ e, Q.mult e := by
  unfold padWithIdentity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, ← Finset.mul_sum, Nat.add_mul]

theorem ofFn_finProduct {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α) :
    (List.ofFn fun k : Fin (m * n) =>
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : finProdFinEquiv (i, j) = ⟨i.val * n + j.val, by
    have hj := j.isLt
    exact (Nat.add_lt_add_left hj _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt)⟩ := by
    apply Fin.ext
    change j.val + n * i.val = _
    ac_rfl
  rw [← h, Equiv.symm_apply_apply]

theorem accBits_rows (Q : MultWeightedGame) :
    Q.accBits = (List.ofFn fun i : Fin Q.nE =>
      (List.ofFn fun a : Fin Q.sA => List.ofFn (Q.acc i a)).flatten).flatten := by
  unfold accBits
  rw [ofFn_finProduct (fun (i : Fin Q.nE) (k : Fin (Q.sA * Q.sB)) =>
    Q.acc i (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact ofFn_finProduct (Q.acc i)

theorem flatMap_unaryFrame_ofFn {m : ℕ} (g : Fin m → ℕ) :
    ((List.ofFn g).flatMap fun a => wirePair (unary a) []) = unaryVec g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.flatMap_cons, ih]
    simp [unaryVec, wirePair, List.append_assoc]

theorem unaryVec_lastCases {n : ℕ} (x : ℕ) (f : Fin n → ℕ) :
    unaryVec (Fin.lastCases x f) = unaryVec f ++ wirePair (unary x) [] := by
  rw [← flatMap_unaryFrame_ofFn, List.ofFn_succ', List.concat_eq_append, List.flatMap_append]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, flatMap_unaryFrame_ofFn, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem encodedPadWithIdentity_encode (Q : MultWeightedGame) (num den : ℕ) (hd : 0 < den) :
    encodedPadWithIdentity num den Q.encode = (padWithIdentity Q num den hd).encode := by
  have hrange (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  have hmult : ((List.range Q.nE).flatMap fun i =>
      wirePair (unary (den * encodedEdgeField 7 Q.encode i)) []) =
      unaryVec (fun i => den * Q.mult i) := by
    rw [hrange, List.flatMap, List.map_ofFn]
    rw [← flatMap_unaryFrame_ofFn (fun i => den * Q.mult i), List.flatMap, List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    change wirePair (unary (den * encodedEdgeField 7 Q.encode (i : Fin Q.nE))) [] = _
    rw [encodedEdgeField_mult_encode]
    rfl
  let P := padWithIdentity Q num den hd
  have hacc : P.accBits = Q.accBits ++
      (List.range Q.sA).flatMap fun u => (List.range Q.sB).map fun v => u == v := by
    rw [accBits_rows P, accBits_rows Q]
    change (List.ofFn (fun i : Fin (Q.nE + 1) =>
      (List.ofFn fun a : Fin Q.sA => List.ofFn fun b : Fin Q.sB => P.acc i a b).flatten)).flatten = _
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp only [P, padWithIdentity, Fin.lastCases_castSucc, Fin.lastCases_last,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hrange Q.sA, List.flatMap, List.map_ofFn]
    congr 2
    apply congrArg List.ofFn
    funext u
    dsimp only [Function.comp_apply]
    rw [hrange Q.sB, List.map_ofFn]
    rfl
  unfold encodedPadWithIdentity
  dsimp only
  rw [encodedEdgeCount_encode, hmult]
  simp only [unaryVectorEntry, MultWeightedGame.encode, Function.iterate_succ_apply',
    Function.iterate_zero_apply, wirePairSuffix_wirePair, wirePairPrefix_wirePair, unary,
    List.length_replicate]
  rw [multiplicitySum_unaryVec]
  change _ = P.encode
  unfold MultWeightedGame.encode
  rw [hacc]
  simp only [P, padWithIdentity, unaryVec_lastCases, unary]

theorem padWithIdentity_score (Q : MultWeightedGame) (num den : ℕ) (hd : 0 < den)
    (c : (padWithIdentity Q num den hd).toWeighted.game.Assignment) :
    let q : Q.toWeighted.game.Assignment :=
      ⟨fun a => c.labelA a.castSucc, fun b => c.labelB b.castSucc⟩
    (padWithIdentity Q num den hd).toWeighted.game.value c =
      (den : ℝ) / (den + num : ℝ) * Q.toWeighted.game.value q +
        (num : ℝ) / (den + num : ℝ) *
          (if (c.labelA (Fin.last Q.nA)).val = (c.labelB (Fin.last Q.nB)).val then 1 else 0) := by
  classical
  intro q
  let P := padWithIdentity Q num den hd
  let T := ((∑ i, Q.mult i : ℕ) : ℝ)
  have hT : T ≠ 0 := Q.total_cast_ne_zero
  have hdn : ((den : ℝ) + num) ≠ 0 := by positivity
  have hcast : ((∑ e, P.mult e : ℕ) : ℝ) = ((den : ℝ) + num) * T := by
    rw [padWithIdentity_total Q num den hd]
    rw [Nat.cast_mul, Nat.cast_add]
  have hw (i : Fin Q.nE) : P.toWeighted.game.weight i.castSucc =
      (den : ℝ) / (den + num : ℝ) * Q.toWeighted.game.weight i := by
    change (P.mult i.castSucc : ℝ) / ((∑ e, P.mult e : ℕ) : ℝ) = _ * ((Q.mult i : ℝ) / T)
    rw [hcast]
    simp only [P, padWithIdentity, Fin.lastCases_castSucc, Nat.cast_mul]
    field_simp
  have hwLast : P.toWeighted.game.weight (Fin.last Q.nE) = (num : ℝ) / (den + num : ℝ) := by
    change (P.mult (Fin.last Q.nE) : ℝ) / ((∑ e, P.mult e : ℕ) : ℝ) = _
    rw [hcast]
    simp only [P, padWithIdentity, Fin.lastCases_last, Nat.cast_mul]
    change (num : ℝ) * T / _ = _
    field_simp
  have hsat (i : Fin Q.nE) :
      P.toWeighted.game.Satisfies c i.castSucc ↔ Q.toWeighted.game.Satisfies q i := by
    simp only [WeightedGame.Satisfies, P, padWithIdentity, toWeighted, Fin.lastCases_castSucc]
    rfl
  have hsatLast : P.toWeighted.game.Satisfies c (Fin.last Q.nE) ↔
      (c.labelA (Fin.last Q.nA)).val = (c.labelB (Fin.last Q.nB)).val := by
    simp only [WeightedGame.Satisfies, P, padWithIdentity, toWeighted, Fin.lastCases_last,
      beq_iff_eq]
    rfl
  change P.toWeighted.game.value c = _
  unfold WeightedGame.value wexp
  change (∑ i : Fin (Q.nE + 1), _) = (den : ℝ) / (den + num : ℝ) * (∑ i : Fin Q.nE, _) + _
  rw [Fin.sum_univ_castSucc]
  simp only [hw, hwLast, hsat, hsatLast, Finset.mul_sum, mul_assoc]

theorem padWithIdentity_isUniqueGame (Q : MultWeightedGame) (num den : ℕ) (hd : 0 < den)
    (hsize : Q.sA = Q.sB) (hQ : Q.toWeighted.IsUniqueGame) :
    (padWithIdentity Q num den hd).toWeighted.IsUniqueGame := by
  intro i _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · let f := finCongr hsize
    refine ⟨f, ?_, ?_⟩
    · intro a b
      change (Fin.lastCases (fun x y => x.val == y.val) Q.acc (Fin.last Q.nE) a b = true) ↔ _
      erw [Fin.lastCases_last, beq_iff_eq]
      erw [Fin.ext_iff]
      rfl
    · intro b
      let e : {a : Fin Q.sA // f a = b} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨f.symm b, f.apply_symm_apply b⟩
          left_inv := fun a => Subtype.ext (f.symm_apply_eq.mpr a.prop.symm)
          right_inv := fun u => by cases u; rfl }
      exact (Nat.card_congr e).trans (by simp)
  · obtain ⟨f, hf, hc⟩ := hQ j (Finset.mem_univ _)
    refine ⟨f, fun a b => ?_, hc⟩
    change (Fin.lastCases (fun x y => x.val == y.val) Q.acc j.castSucc a b = true) ↔ _
    erw [Fin.lastCases_castSucc]
    exact hf a b

theorem padWithIdentity_yes (Q : MultWeightedGame) (num den : ℕ) (hd : 0 < den)
    (hsize : Q.sA = Q.sB) (yes : ℝ) (hyes : Q.toWeighted.Yes yes)
    (hpad : (den : ℝ) * (1 - 2 * yes) ≤ num) :
    (padWithIdentity Q num den hd).toWeighted.Yes (1 / 2) := by
  obtain ⟨c, hc⟩ := hyes
  let a := c.labelA ⟨0, Q.nA_pos⟩
  let d : (padWithIdentity Q num den hd).toWeighted.game.Assignment :=
    ⟨Fin.lastCases a c.labelA, Fin.lastCases (finCongr hsize a) c.labelB⟩
  refine ⟨d, ?_⟩
  have hq : (⟨fun i => d.labelA i.castSucc, fun i => d.labelB i.castSucc⟩ :
      Q.toWeighted.game.Assignment) = c := by
    change (⟨fun i => Fin.lastCases a c.labelA i.castSucc,
      fun i => Fin.lastCases (finCongr hsize a) c.labelB i.castSucc⟩ :
        Q.toWeighted.game.Assignment) = c
    have hl (i : Fin Q.nA) : Fin.lastCases a c.labelA i.castSucc = c.labelA i := by
      erw [Fin.lastCases_castSucc]
    have hr (i : Fin Q.nB) :
        Fin.lastCases (finCongr hsize a) c.labelB i.castSucc = c.labelB i := by
      erw [Fin.lastCases_castSucc]
    erw [funext hl, funext hr]
  have hlast : (d.labelA (Fin.last Q.nA)).val = (d.labelB (Fin.last Q.nB)).val := by
    change (Fin.lastCases a c.labelA (Fin.last Q.nA) : Fin Q.sA).val =
      (Fin.lastCases (finCongr hsize a) c.labelB (Fin.last Q.nB) : Fin Q.sB).val
    erw [Fin.lastCases_last, Fin.lastCases_last]
    rfl
  rw [padWithIdentity_score, hq, if_pos hlast, mul_one, div_mul_eq_mul_div,
    ← add_div]
  apply (le_div_iff₀ (by positivity : 0 < (den : ℝ) + num)).2
  have h := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg den)
  linarith

theorem padWithIdentity_no (Q : MultWeightedGame) (num den : ℕ) (hd : 0 < den)
    (no : ℝ) (hno : Q.toWeighted.No no) :
    (padWithIdentity Q num den hd).toWeighted.No
      ((den : ℝ) / (den + num : ℝ) * no + (num : ℝ) / (den + num : ℝ)) := by
  intro c
  rw [padWithIdentity_score]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hno _) (by positivity)
  · calc
      _ ≤ (num : ℝ) / (den + num : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by split <;> norm_num) (by positivity)
      _ = _ := mul_one _

/-- The polynomial-time square followed by padding to the exact completeness threshold. -/
def encodedPaddedSquare (precision num den : ℕ) (w : List Bool) : List Bool :=
  encodedPadWithIdentity num den (encodedSquareGame precision w)

theorem encodedPaddedSquare_computableInPolyTime (precision num den : ℕ) :
    ComputableInPolyTime (encodedPaddedSquare precision num den) encBits encBits :=
  (encodedPadWithIdentity_computableInPolyTime num den).comp
    (encodedSquareGame_computableInPolyTime precision)

theorem encodedPaddedSquare_gap (precision num den : ℕ) (hp : 0 < precision) (hd : 0 < den)
    (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2) (δ no : ℝ)
    (hpad : (den : ℝ) * (2 * (δ + 1 / (precision : ℝ))) ≤ num) :
    ∃ P : MultWeightedGame,
      encodedPaddedSquare precision num den Q.encode = P.encode ∧
      P.toWeighted.IsUniqueGame ∧ P.sA = Q.sA ∧
      (Q.toWeighted.Yes (1 - δ) → P.toWeighted.Yes (1 / 2)) ∧
      (Q.toWeighted.No no → P.toWeighted.No
        ((den : ℝ) / (den + num : ℝ) * (no / 2 + 1 / (precision : ℝ)) +
          (num : ℝ) / (den + num : ℝ))) := by
  let hpos := squareSlotMultiplicity_total_pos precision hp Q
  let R := squareGameFromSlots precision Q hpos
  let P := padWithIdentity R num den hd
  refine ⟨P, ?_, padWithIdentity_isUniqueGame R num den hd rfl
    (squareGameFromSlots_isUniqueGame precision Q hQ hpos), rfl, ?_, ?_⟩
  · unfold encodedPaddedSquare
    rw [← squareGameFromSlots_encode precision Q hpos, encodedPadWithIdentity_encode R num den hd]
  · rintro ⟨c, hc⟩
    obtain ⟨d, hscore⟩ := squareGameFromSlots_complete precision hp Q hQ hpos c
    apply padWithIdentity_yes R num den hd rfl (1 - δ - 1 / 2 - 1 / (precision : ℝ))
    · exact ⟨d, by linarith⟩
    · convert hpad using 1 <;> ring
  · intro hno
    apply padWithIdentity_no
    intro d
    obtain ⟨c, hc⟩ := squareGameFromSlots_sound precision hp Q hQ hpos d
    linarith [hno c]

end UniqueGames.DKKMS.TheoremB
