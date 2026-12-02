import UniqueGames.DKKMS.Weighted.UnaryVectorReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace UniqueGames.DKKMS.TheoremB

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open MultWeightedGame

/-- Sum the multiplicities of all edges incident to one right vertex. -/
def encodedIncidentMass (w : List Bool) (b : ℕ) : ℕ :=
  ((List.range (unaryVectorEntry w 4)).flatMap fun i =>
    if encodedEdgeField 6 w i == b then unary (encodedEdgeField 7 w i) else []).length

theorem encodedIncidentMass_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {b : A → ℕ}
    (hw : ComputableInPolyTime w input encBits) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun a => encodedIncidentMass (w a) (b a)) input encUnary := by
  let hp := fst input encUnary
  let hi := snd input encUnary
  have hnum := unaryVectorEntry_computableInPolyTime hw (const 4)
  have hright := encodedEdgeField_computableInPolyTime 6 (hw.comp hp) hi
  have hmult := encodedEdgeField_computableInPolyTime 7 (hw.comp hp) hi
  have hword := (unary_beq' hright (hb.comp hp)).ite' ((bitsReplicate true).comp hmult) (const [])
  exact length_bits.comp (flatMapToBitsWithInput
    (f := fun a i => if encodedEdgeField 6 (w a) i == b a
      then unary (encodedEdgeField 7 (w a) i) else []) (range.comp hnum) hword)

/-- The rounded weight of an ordered pair in the squaring step, in units of the chosen scale. -/
def encodedSquareMultiplicity (scale : ℕ) (w : List Bool) (i j : ℕ) : ℕ :=
  let b := encodedEdgeField 6 w i
  if b == encodedEdgeField 6 w j then
    scale * encodedEdgeField 7 w i * encodedEdgeField 7 w j / encodedIncidentMass w b
  else 0

theorem encodedSquareMultiplicity_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {scale : A → ℕ} {w : A → List Bool} {i j : A → ℕ}
    (hs : ComputableInPolyTime scale input encUnary)
    (hw : ComputableInPolyTime w input encBits) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => encodedSquareMultiplicity (scale a) (w a) (i a) (j a))
      input encUnary := by
  have hb := encodedEdgeField_computableInPolyTime 6 hw hi
  have htest := unary_beq' hb (encodedEdgeField_computableInPolyTime 6 hw hj)
  have hmultI := encodedEdgeField_computableInPolyTime 7 hw hi
  have hmultJ := encodedEdgeField_computableInPolyTime 7 hw hj
  have hden := encodedIncidentMass_computableInPolyTime hw hb
  exact htest.ite' (unary_div' (unary_mul' (unary_mul' hs hmultI) hmultJ) hden) (const 0)

@[simp] theorem encodedEdgeCount_encode (Q : MultWeightedGame) :
    unaryVectorEntry Q.encode 4 = Q.nE := by
  simp [unaryVectorEntry, MultWeightedGame.encode, Function.iterate_succ_apply', unary]

theorem encodedIncidentMass_encode (Q : MultWeightedGame) (b : ℕ) :
    encodedIncidentMass Q.encode b = ∑ i : Fin Q.nE, if Q.rightIdx i = b then Q.mult i else 0 := by
  unfold encodedIncidentMass
  rw [encodedEdgeCount_encode, List.length_flatMap, ← List.sum_ofFn]
  have hrows : List.range Q.nE = List.ofFn (fun i : Fin Q.nE => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [hrows, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp [Function.comp_apply, unary]
  split <;> simp

theorem encodedSquareMultiplicity_encode (scale : ℕ) (Q : MultWeightedGame)
    (i j : Fin Q.nE) :
    encodedSquareMultiplicity scale Q.encode i j =
      if Q.rightIdx i = Q.rightIdx j then
        scale * Q.mult i * Q.mult j /
          (∑ e : Fin Q.nE, if Q.rightIdx e = Q.rightIdx i then Q.mult e else 0)
      else 0 := by
  simp [encodedSquareMultiplicity, encodedIncidentMass_encode]

theorem squareMultiplicity_rounding (m d : ℕ) (hd : 0 < d) :
    (m / d : ℕ) * d ≤ m ∧ m < (m / d + 1) * d := by
  have h := Nat.mod_add_div m d
  have hr := Nat.mod_lt m hd
  rw [Nat.mul_comm d] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Read one bit of the edge-major acceptance table. -/
def encodedAcceptance (w : List Bool) (i a b : ℕ) : Bool :=
  let sA := unaryVectorEntry w 2
  let sB := unaryVectorEntry w 3
  ((wirePairSuffix^[8]) w).getD (i * (sA * sB) + a * sB + b) false

theorem encodedAcceptance_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {i a b : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hi : ComputableInPolyTime i input encUnary)
    (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => encodedAcceptance (w x) (i x) (a x) (b x)) input encBool := by
  have hA := unaryVectorEntry_computableInPolyTime hw (const 2)
  have hB := unaryVectorEntry_computableInPolyTime hw (const 3)
  have hbits := unaryVectorSuffix_computableInPolyTime hw (const 8)
  exact bitsGetDWithInput hbits
    (unary_add' (unary_add' (unary_mul' hi (unary_mul' hA hB)) (unary_mul' ha hB)) hb) false

theorem encodedAcceptance_encode (Q : MultWeightedGame)
    (i : Fin Q.nE) (a : Fin Q.sA) (b : Fin Q.sB) :
    encodedAcceptance Q.encode i a b = Q.acc i a b := by
  have hA : unaryVectorEntry Q.encode 2 = Q.sA := by
    simp [unaryVectorEntry, MultWeightedGame.encode, Function.iterate_succ_apply', unary]
  have hB : unaryVectorEntry Q.encode 3 = Q.sB := by
    simp [unaryVectorEntry, MultWeightedGame.encode, Function.iterate_succ_apply', unary]
  have htable : ((wirePairSuffix^[8]) Q.encode) = Q.accBits := by
    simp [MultWeightedGame.encode, Function.iterate_succ_apply']
  rw [encodedAcceptance, hA, hB, htable, ← Q.decodeAcc_accBits]
  change Q.accBits.getD (i.val * (Q.sA * Q.sB) + a.val * Q.sB + b.val) false =
    Q.accBits.getD ((b.val + Q.sB * a.val) + (Q.sA * Q.sB) * i.val) false
  congr 1
  ac_rfl

/-- The position of a left label among the preimages of a right label. -/
def encodedFiberRank (w : List Bool) (i a b : ℕ) : ℕ :=
  ((List.range a).filter fun t => encodedAcceptance w i t b).length

theorem encodedFiberRank_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w : A → List Bool} {i a b : A → ℕ}
    (hw : ComputableInPolyTime w input encBits) (hi : ComputableInPolyTime i input encUnary)
    (ha : ComputableInPolyTime a input encUnary) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => encodedFiberRank (w x) (i x) (a x) (b x)) input encUnary := by
  let hp := fst input encUnary
  exact (length_list encUnary).comp (filterWithInput
    (test := fun x t => encodedAcceptance (w x) (i x) t (b x)) (range.comp ha)
    (encodedAcceptance_computableInPolyTime (hw.comp hp) (hi.comp hp)
      (snd input encUnary) (hb.comp hp)))

/-- Split the squared 2-to-2 constraint into the two order-based matchings of its fibres. -/
def encodedSquareAcceptance (flip : Bool) (w : List Bool) (i j a a' : ℕ) : Bool :=
  (List.range (unaryVectorEntry w 3)).any fun b =>
    encodedAcceptance w i a b && encodedAcceptance w j a' b &&
      ((encodedFiberRank w i a b == encodedFiberRank w j a' b) != flip)

theorem encodedSquareAcceptance_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {flip : A → Bool} {w : A → List Bool} {i j a a' : A → ℕ}
    (hf : ComputableInPolyTime flip input encBool)
    (hw : ComputableInPolyTime w input encBits) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (ha : ComputableInPolyTime a input encUnary)
    (ha' : ComputableInPolyTime a' input encUnary) :
    ComputableInPolyTime (fun x => encodedSquareAcceptance (flip x) (w x) (i x) (j x) (a x) (a' x))
      input encBool := by
  let hp := fst input encUnary
  let hb := snd input encUnary
  have hl := encodedAcceptance_computableInPolyTime (hw.comp hp) (hi.comp hp) (ha.comp hp) hb
  have hr := encodedAcceptance_computableInPolyTime (hw.comp hp) (hj.comp hp) (ha'.comp hp) hb
  have hleft := encodedFiberRank_computableInPolyTime (hw.comp hp) (hi.comp hp) (ha.comp hp) hb
  have hright := encodedFiberRank_computableInPolyTime (hw.comp hp) (hj.comp hp) (ha'.comp hp) hb
  have hflip := bool_not.comp ((unary_beq' hleft hright).beq (hf.comp hp))
  exact anyWith (bool_and' (bool_and' hl hr) hflip) id'
    (range.comp (unaryVectorEntry_computableInPolyTime hw (const 3)))

theorem encodedFiberRank_encode (Q : MultWeightedGame)
    (i : Fin Q.nE) (a : Fin Q.sA) (b : Fin Q.sB) :
    encodedFiberRank Q.encode i a b =
      ((Finset.univ : Finset (Fin Q.sA)).filter fun t => t < a ∧ Q.acc i t b = true).card := by
  let S := (Finset.univ : Finset (Fin Q.sA)).filter fun t => t < a ∧ Q.acc i t b = true
  let rows := (List.range a.val).filter fun t => encodedAcceptance Q.encode i t b
  have hd : rows.Nodup := List.nodup_range.filter _
  have hset : rows.toFinset = S.map ⟨Fin.val, Fin.val_injective⟩ := by
    ext t
    simp only [List.mem_toFinset, rows, List.mem_filter, List.mem_range, Finset.mem_map,
      S, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨ht, hb⟩
      let v : Fin Q.sA := ⟨t, ht.trans a.isLt⟩
      exact ⟨v, ⟨ht, (encodedAcceptance_encode Q i v b).symm ▸ hb⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hb⟩, rfl⟩
      exact ⟨hv, encodedAcceptance_encode Q i v b ▸ hb⟩
  change rows.length = S.card
  rw [← List.toFinset_card_of_nodup hd, hset, Finset.card_map]

/-- The fibre of a right label in one edge's acceptance relation. -/
def finiteFiber (Q : MultWeightedGame) (i : Fin Q.nE) (b : Fin Q.sB) : Finset (Fin Q.sA) :=
  Finset.univ.filter fun a => Q.acc i a b

theorem finiteFiber_card (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (i : Fin Q.nE) (b : Fin Q.sB) : (finiteFiber Q i b).card = 2 := by
  obtain ⟨f, hf, hc⟩ := hQ i (Finset.mem_univ i)
  let e : ↥(finiteFiber Q i b) ≃ {a : Fin Q.sA // f a = b} :=
    Equiv.subtypeEquivRight fun a => by
      simp only [finiteFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hf a b
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using (Nat.card_congr e).trans (hc b)

theorem encodedFiberRank_orderEmb (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (i : Fin Q.nE) (b : Fin Q.sB) (j : Fin 2) :
    encodedFiberRank Q.encode i
      ((finiteFiber Q i b).orderEmbOfFin (finiteFiber_card Q hQ i b) j) b = j.val := by
  let S := finiteFiber Q i b
  let hS : S.card = 2 := finiteFiber_card Q hQ i b
  let emb := S.orderEmbOfFin hS
  let iso := S.orderIsoOfFin hS
  rw [encodedFiberRank_encode]
  have hset : ((Finset.univ : Finset (Fin Q.sA)).filter
        fun t => t < emb j ∧ Q.acc i t b = true) =
      (Finset.univ.filter fun t : Fin 2 => t < j).map emb.toEmbedding := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨ha, hacc⟩
      have hm : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩
      let t := iso.symm ⟨a, hm⟩
      have ht : emb t = a := congrArg Subtype.val (iso.apply_symm_apply ⟨a, hm⟩)
      exact ⟨t, emb.lt_iff_lt.mp (ht.symm ▸ ha), ht⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨emb.lt_iff_lt.mpr ht, (Finset.mem_filter.mp (S.orderEmbOfFin_mem hS t)).2⟩
  change ((Finset.univ : Finset (Fin Q.sA)).filter
    fun t => t < emb j ∧ Q.acc i t b = true).card = j.val
  rw [hset, Finset.card_map]
  fin_cases j <;> decide

/-- Number left labels by their right image and their position in its two-element fibre. -/
noncomputable def squareFiberEquiv (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (i : Fin Q.nE) : Fin Q.sB × Fin 2 ≃ Fin Q.sA := by
  let label (p : Fin Q.sB × Fin 2) :=
    (finiteFiber Q i p.1).orderEmbOfFin (finiteFiber_card Q hQ i p.1) p.2
  have hacc (p : Fin Q.sB × Fin 2) : Q.acc i (label p) p.1 = true :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (finiteFiber Q i p.1)
      (finiteFiber_card Q hQ i p.1) p.2)).2
  have hbij : Function.Bijective label := by
    obtain ⟨f, hf, _⟩ := hQ i (Finset.mem_univ i)
    constructor
    · intro p q hpq
      have he : p.1 = q.1 := ((hf _ _).mp (hacc p)).symm.trans
        ((congrArg f hpq).trans ((hf _ _).mp (hacc q)))
      rcases p with ⟨b, u⟩
      rcases q with ⟨b', v⟩
      change b = b' at he
      subst b'
      exact Prod.ext rfl ((Finset.orderEmbOfFin _ _).injective hpq)
    · intro a
      have ha : a ∈ finiteFiber Q i (f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf a (f a)).mpr rfl⟩
      let iso := (finiteFiber Q i (f a)).orderIsoOfFin (finiteFiber_card Q hQ i (f a))
      exact ⟨(f a, iso.symm ⟨a, ha⟩), congrArg Subtype.val (iso.apply_symm_apply ⟨a, ha⟩)⟩
  exact Equiv.ofBijective label hbij

theorem squareFiberEquiv_acc (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (i : Fin Q.nE) (p : Fin Q.sB × Fin 2) (b : Fin Q.sB) :
    Q.acc i (squareFiberEquiv Q hQ i p) b = true ↔ p.1 = b := by
  have ha : Q.acc i (squareFiberEquiv Q hQ i p) p.1 = true :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (finiteFiber Q i p.1)
      (finiteFiber_card Q hQ i p.1) p.2)).2
  obtain ⟨f, hf, _⟩ := hQ i (Finset.mem_univ i)
  have he := (hf _ _).mp ha
  change Q.toWeighted.game.accepts i (squareFiberEquiv Q hQ i p) b ↔ _
  exact (hf _ _).trans ⟨fun h => he.symm.trans h, fun h => he.trans h⟩

theorem squareFiberEquiv_rank (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (i : Fin Q.nE) (p : Fin Q.sB × Fin 2) :
    encodedFiberRank Q.encode i (squareFiberEquiv Q hQ i p) p.1 = p.2.val :=
  encodedFiberRank_orderEmb Q hQ i p.1 p.2

noncomputable def squarePermutation (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (flip : Bool) (i j : Fin Q.nE) : Equiv.Perm (Fin Q.sA) :=
  (squareFiberEquiv Q hQ i).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin Q.sB))
      (if flip then Equiv.swap (0 : Fin 2) 1 else Equiv.refl (Fin 2))).trans
      (squareFiberEquiv Q hQ j))

theorem encodedSquareAcceptance_iff (Q : MultWeightedGame) (hQ : Q.toWeighted.IsDTo1 2)
    (flip : Bool) (i j : Fin Q.nE) (a a' : Fin Q.sA) :
    encodedSquareAcceptance flip Q.encode i j a a' = true ↔
      squarePermutation Q hQ flip i j a = a' := by
  obtain ⟨p, rfl⟩ := (squareFiberEquiv Q hQ i).surjective a
  obtain ⟨q, rfl⟩ := (squareFiberEquiv Q hQ j).surjective a'
  have hB : unaryVectorEntry Q.encode 3 = Q.sB := by
    simp [unaryVectorEntry, MultWeightedGame.encode, Function.iterate_succ_apply', unary]
  let sw : Equiv.Perm (Fin 2) := if flip then Equiv.swap 0 1 else Equiv.refl _
  have hflip : ((p.2.val == q.2.val) != flip) = true ↔ sw p.2 = q.2 := by
    rcases p with ⟨_, u⟩
    rcases q with ⟨_, v⟩
    change ((u.val == v.val) != flip) = true ↔ sw u = v
    dsimp only [sw]
    cases flip <;> fin_cases u <;> fin_cases v <;> decide
  have hperm : squarePermutation Q hQ flip i j (squareFiberEquiv Q hQ i p) =
      squareFiberEquiv Q hQ j (p.1, sw p.2) := by
    simp only [squarePermutation, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [hperm, (squareFiberEquiv Q hQ j).injective.eq_iff]
  unfold encodedSquareAcceptance
  rw [hB, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    let v : Fin Q.sB := ⟨b, List.mem_range.mp hb⟩
    simp only [Bool.and_eq_true] at h
    have h₁ : p.1 = v := (squareFiberEquiv_acc Q hQ i p v).mp
      ((encodedAcceptance_encode Q i _ v).symm ▸ h.1.1)
    have h₂ : q.1 = v := (squareFiberEquiv_acc Q hQ j q v).mp
      ((encodedAcceptance_encode Q j _ v).symm ▸ h.1.2)
    have htest := h.2
    change ((encodedFiberRank Q.encode i (squareFiberEquiv Q hQ i p) v ==
      encodedFiberRank Q.encode j (squareFiberEquiv Q hQ j q) v) != flip) = true at htest
    rw [← h₁, squareFiberEquiv_rank, h₁, ← h₂, squareFiberEquiv_rank] at htest
    exact Prod.ext (h₁.trans h₂.symm) (hflip.mp htest)
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ : sw p.2 = q.2 := congrArg Prod.snd h
    refine ⟨p.1.val, List.mem_range.mpr p.1.isLt, ?_⟩
    simp only [Bool.and_eq_true, encodedAcceptance_encode, squareFiberEquiv_acc]
    refine ⟨⟨True.intro, h₁.symm⟩, ?_⟩
    rw [squareFiberEquiv_rank, h₁, squareFiberEquiv_rank]
    exact hflip.mpr h₂

/-- List all ordered source edge pairs and the two ways to match their fibres. -/
def squareSlots (n : ℕ) : List ((ℕ × ℕ) × Bool) :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j => [((i, j), false), ((i, j), true)]

def encSquareSlot : ((ℕ × ℕ) × Bool) ↪ List Bool :=
  encPair (encPair encUnary encUnary) encBool

theorem squareSlots_computableInPolyTime :
    ComputableInPolyTime squareSlots encUnary (encList encSquareSlot) := by
  let input := encPair encUnary encUnary
  let arg := encPair input encUnary
  have hpair := ((snd encUnary encUnary).comp (fst input encUnary)).prod (snd input encUnary)
  have hslot (b : Bool) : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => ((x.1.2, x.2), b))
      arg encSquareSlot := hpair.prod (const b)
  have hcons := (cons encSquareSlot).comp
    ((hslot true).prod (const (encOut := encList encSquareSlot) []))
  have htwo := (cons encSquareSlot).comp ((hslot false).prod hcons)
  exact flatMapWithInput range (flatMapWithInput (range.comp (fst encUnary encUnary)) htwo)

/-- Emit the two split games as one weighted Unique Games instance. -/
def encodedSquareGame (precision : ℕ) (w : List Bool) : List Bool :=
  let n := unaryVectorEntry w 4
  let a := unaryVectorEntry w 2
  let scale := precision * n * n + 1
  let slots := squareSlots n
  let left := slots.flatMap fun p => wirePair (unary (encodedEdgeField 5 w p.1.1)) []
  let right := slots.flatMap fun p => wirePair (unary (encodedEdgeField 5 w p.1.2)) []
  let mult := slots.flatMap fun p =>
    wirePair (unary (encodedSquareMultiplicity scale w p.1.1 p.1.2)) []
  let acc := slots.flatMap fun p => (List.range a).flatMap fun u =>
    (List.range a).map fun v => encodedSquareAcceptance p.2 w p.1.1 p.1.2 u v
  wirePair (unary (unaryVectorEntry w 0)) (wirePair (unary (unaryVectorEntry w 0))
    (wirePair (unary a) (wirePair (unary a)
      (wirePair (unary slots.length) (wirePair left (wirePair right (wirePair mult acc)))))))

theorem encodedSquareGame_computableInPolyTime (precision : ℕ) :
    ComputableInPolyTime (encodedSquareGame precision) encBits encBits := by
  let slot := encSquareSlot
  let input := encPair encBits slot
  let row := encPair input encUnary
  let cell := encPair row encUnary
  have hn := unaryVectorEntry_computableInPolyTime (id' (encIn := encBits)) (const 4)
  have hs := (squareSlots_computableInPolyTime.comp hn)
  have scale := unary_add' (unary_mul' (unary_mul' (const precision) hn) hn) (const 1)
  have hw := fst encBits slot
  have hp := snd encBits slot
  have frame {A : Type} {enc : A ↪ List Bool} {f : A → ℕ}
      (hf : ComputableInPolyTime f enc encUnary) :
      ComputableInPolyTime (fun a => wirePair (unary (f a)) []) enc encBits :=
    wirePair_computableInPolyTime.comp (((bitsReplicate true).comp hf).prod (const []))
  have hl := flatMapToBitsWithInput
    (f := fun w p => wirePair (unary (encodedEdgeField 5 w p.1.1)) []) hs
    (frame (encodedEdgeField_computableInPolyTime 5 hw hp.fst'.fst'))
  have hr := flatMapToBitsWithInput
    (f := fun w p => wirePair (unary (encodedEdgeField 5 w p.1.2)) []) hs
    (frame (encodedEdgeField_computableInPolyTime 5 hw hp.fst'.snd'))
  have hm : ComputableInPolyTime (fun w => (squareSlots (unaryVectorEntry w 4)).flatMap fun p =>
      wirePair (unary (encodedSquareMultiplicity
        (precision * unaryVectorEntry w 4 * unaryVectorEntry w 4 + 1) w p.1.1 p.1.2)) [])
      encBits encBits :=
    flatMapToBitsWithInput hs
      (frame (encodedSquareMultiplicity_computableInPolyTime
        (scale.comp hw) hw hp.fst'.fst' hp.fst'.snd'))
  have hlabels := range.comp (unaryVectorEntry_computableInPolyTime hw (const 2))
  let hsrc := (fst input encUnary).comp (fst row encUnary)
  have htest := encodedSquareAcceptance_computableInPolyTime (hp.snd'.comp hsrc) (hw.comp hsrc)
    (hp.fst'.fst'.comp hsrc) (hp.fst'.snd'.comp hsrc)
    ((snd input encUnary).comp (fst row encUnary)) (snd row encUnary)
  have hrow := mapToBitsWithInput
    (f := fun (x : (List Bool × ((ℕ × ℕ) × Bool)) × ℕ) v =>
      encodedSquareAcceptance x.1.2.2 x.1.1 x.1.2.1.1 x.1.2.1.2 x.2 v)
    (hlabels.comp (fst input encUnary)) htest
  have htable : ComputableInPolyTime (fun x : List Bool × ((ℕ × ℕ) × Bool) =>
      (List.range (unaryVectorEntry x.1 2)).flatMap fun u =>
        (List.range (unaryVectorEntry x.1 2)).map fun v =>
          encodedSquareAcceptance x.2.2 x.1 x.2.1.1 x.2.1.2 u v) input encBits :=
    flatMapToBitsWithInput hlabels hrow
  have hacc : ComputableInPolyTime (fun w =>
      (squareSlots (unaryVectorEntry w 4)).flatMap fun p =>
        (List.range (unaryVectorEntry w 2)).flatMap fun u =>
          (List.range (unaryVectorEntry w 2)).map fun v =>
            encodedSquareAcceptance p.2 w p.1.1 p.1.2 u v) encBits encBits :=
    flatMapToBitsWithInput hs htable
  have hv := (bitsReplicate true).comp (unaryVectorEntry_computableInPolyTime id' (const 0))
  have ha := (bitsReplicate true).comp (unaryVectorEntry_computableInPolyTime id' (const 2))
  have he := (bitsReplicate true).comp ((length_list slot).comp hs)
  have pair {f g : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
      (hg : ComputableInPolyTime g encBits encBits) :
      ComputableInPolyTime (fun w => wirePair (f w) (g w)) encBits encBits :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  unfold encodedSquareGame
  dsimp only
  exact pair hv (pair hv (pair ha (pair ha (pair he (pair hl (pair hr (pair hm hacc)))))))

theorem mem_squareSlots (n : ℕ) (p : (ℕ × ℕ) × Bool) :
    p ∈ squareSlots n ↔ p.1.1 < n ∧ p.1.2 < n := by
  rcases p with ⟨⟨i, j⟩, flip⟩
  cases flip <;> simp [squareSlots, List.mem_flatMap, Prod.mk.injEq]

theorem squareSlots_nodup (n : ℕ) : (squareSlots n).Nodup := by
  unfold squareSlots
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, List.nodup_range.imp ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp, List.nodup_range.imp ?_⟩
    intro j t hne p hp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ht
    rcases hp with rfl | rfl <;> rcases ht with h | h <;> simp_all
  · intro i t hne p hp ht
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hp
    obtain ⟨j', _, hj'⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj hj'
    rcases hj with rfl | rfl <;> rcases hj' with h | h <;> simp_all

theorem squareSlots_length (n : ℕ) : (squareSlots n).length = n * n * 2 := by
  have hinner (i : ℕ) (rows : List ℕ) :
      (rows.flatMap fun j => [((i, j), false), ((i, j), true)]).length = rows.length * 2 := by
    induction rows with
    | nil => rfl
    | cons j rows ih => simp [ih, Nat.succ_mul]
  have houter (rows : List ℕ) :
      (rows.flatMap fun i => (List.range n).flatMap fun j =>
        [((i, j), false), ((i, j), true)]).length = rows.length * (n * 2) := by
    induction rows with
    | nil => simp
    | cons i rows ih => simp [hinner, ih, Nat.succ_mul, Nat.add_comm]
  unfold squareSlots
  rw [houter, List.length_range, Nat.mul_assoc]

/-- Identify each serialized slot with an ordered edge pair and a choice of matching. -/
noncomputable def squareSlotEquiv (n : ℕ) :
    {f : Fin (squareSlots n).length ≃ (Fin n × Fin n) × Bool //
      ∀ i, (squareSlots n).get i = (((f i).1.1.val, (f i).1.2.val), (f i).2)} := by
  let get (i : Fin (squareSlots n).length) := (squareSlots n).get i
  let bounds (i : Fin (squareSlots n).length) :=
    (mem_squareSlots n (get i)).mp (List.get_mem _ i)
  let f (i : Fin (squareSlots n).length) : (Fin n × Fin n) × Bool :=
    ((⟨(get i).1.1, (bounds i).1⟩, ⟨(get i).1.2, (bounds i).2⟩), (get i).2)
  have h : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (squareSlots_nodup n).injective_get (congrArg
        (fun p : (Fin n × Fin n) × Bool => ((p.1.1.val, p.1.2.val), p.2)) hij)
    · rintro ⟨⟨i, j⟩, flip⟩
      obtain ⟨t, ht⟩ := List.mem_iff_get.mp
        ((mem_squareSlots n ((i.val, j.val), flip)).mpr ⟨i.isLt, j.isLt⟩)
      exact ⟨t, Prod.ext (Prod.ext
        (Fin.ext (congrArg (fun p => p.1.1) ht))
        (Fin.ext (congrArg (fun p => p.1.2) ht)))
        (congrArg (fun p : (ℕ × ℕ) × Bool => p.2) ht)⟩
  exact ⟨Equiv.ofBijective f h, fun _ => rfl⟩

end UniqueGames.DKKMS.TheoremB
