import UniqueGames.DKKMS.TheoremB.FrontierBasis
import UniqueGames.DKKMS.EncodedGapReduction
import UniqueGames.DKKMS.Weighted.Encoding

namespace UniqueGames.DKKMS.TheoremB

open BundledThreeLin Cslib.BitString
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Evaluate an equation using a bit assignment, with missing bits interpreted as false. -/
def encodedEquationHolds (w x : List Bool) (e : ℕ) : Bool :=
  let n := (wirePairPrefix w).length
  let selected := (List.range n).map (encodedIncidence w e)
  let rows := (List.range n).map fun i => [x.getD i false]
  (listXorSelected 1 selected rows).getD 0 false == encodedRhs w e

theorem encodedEquationHolds_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {w x : A → List Bool} {e : A → ℕ}
    (hw : ComputableInPolyTime w input encBits) (hx : ComputableInPolyTime x input encBits)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a => encodedEquationHolds (w a) (x a) (e a)) input encBool := by
  let hsrc := fst input encUnary
  let hi := snd input encUnary
  have hindices := range.comp (length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw))
  have hselected := mapToBitsWithInput (f := fun a i => encodedIncidence (w a) (e a) i)
    hindices (encodedIncidence_computableInPolyTime (hw.comp hsrc) (he.comp hsrc) hi)
  have hentries := bitsGetDWithInput (hx.comp hsrc) hi false
  have hrows := mapWithInput (f := fun a i => [(x a).getD i false]) hindices
    (bitsCons hentries (const []))
  have hrows' : ComputableInPolyTime
      (fun a => (List.range (wirePairPrefix (w a)).length).map fun i => [(x a).getD i false])
      input (encList encBits) := hrows
  have hvalue := bitsGetDWithInput
    (bitsXorSelected.comp ((const 1).prod (hselected.prod hrows'))) (const 0) false
  exact hvalue.beq (encodedRhs_computableInPolyTime hw he)

theorem encodedEquationHolds_encode (I : BundledThreeLin) (x : List Bool) (e : Fin I.m) :
    encodedEquationHolds I.encode x e = true ↔
      I.inst.Satisfies (fun i => bitEquiv.symm (x.getD i.val false)) e := by
  classical
  let c (i : Fin I.n) : ZMod 2 := if i ∈ I.inst.vars e then 1 else 0
  let basis (i : Fin I.n) (_ : Fin 1) := bitEquiv.symm (x.getD i.val false)
  have hrange : List.range I.n = List.ofFn (fun i : Fin I.n => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  have hselected : (List.range I.n).map (encodedIncidence I.encode e) =
      List.ofFn ((toZModSpace (Fin I.n)).symm c) := by
    rw [hrange, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change encodedIncidence I.encode e i = _
    rw [encodedIncidence_encode, toZModSpace_symm_apply]
    by_cases h : i ∈ I.inst.vars e
    · rw [decide_eq_true h, show c i = 1 from if_pos h]
      rfl
    · rw [decide_eq_false h, show c i = 0 from if_neg h]
      rfl
  have hrows : (List.range I.n).map (fun i => [x.getD i false]) =
      List.ofFn (fun i => List.ofFn ((toZModSpace (Fin 1)).symm (basis i))) := by
    rw [hrange, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply, List.ofFn_succ, List.ofFn_zero]
    change [x.getD i.val false] = [bitEquiv (bitEquiv.symm (x.getD i.val false))]
    exact congrArg (fun b => [b]) (bitEquiv.apply_symm_apply _).symm
  have hrhs : encodedRhs I.encode e = bitEquiv (I.inst.rhs e) := by
    rw [encodedRhs_encode]
    generalize h : bitEquiv (I.inst.rhs e) = b
    have he := congrArg bitEquiv.symm h
    rw [bitEquiv.symm_apply_apply] at he
    cases b <;> simp only [bitEquiv_symm_false, bitEquiv_symm_true] at he <;> simp [he]
  unfold encodedEquationHolds
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  rw [hn]
  dsimp only
  rw [hselected, hrows, xorSelected_eq_fieldSum, hrhs,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [beq_iff_eq, toZModSpace_symm_apply, bitEquiv.injective.eq_iff, ThreeLin.satisfies_iff]
  have hs : (∑ i, c i • basis i) (0 : Fin 1) =
      ∑ i ∈ I.inst.vars e, bitEquiv.symm (x.getD i.val false) := by
    have hf : Finset.univ.filter (fun i => i ∈ I.inst.vars e) = I.inst.vars e := by
      ext i
      simp
    rw [Finset.sum_apply, ← hf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ I.inst.vars e <;> simp [c, basis, hi]
  erw [hs]

theorem encodedSatisfiedCount_encode (I : BundledThreeLin) (x : List Bool) :
    ((List.range I.m).filter (encodedEquationHolds I.encode x)).length =
      (Finset.univ.filter fun e =>
        I.inst.Satisfies (fun i => bitEquiv.symm (x.getD i.val false)) e).card := by
  classical
  have hrange : (List.finRange I.m).map Fin.val = List.range I.m := by
    apply List.ext_getElem <;> simp
  rw [← hrange, List.filter_map, List.length_map]
  let p (e : Fin I.m) := encodedEquationHolds I.encode x e.val
  let l := (List.finRange I.m).filter p
  change l.length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter p)]
  congr 1
  ext e
  simp [l, p, encodedEquationHolds_encode]

/-- Test whether an assignment of the fixed width reaches the rational threshold. -/
def encodedBoundedSatisfies (width num den : ℕ) (w : List Bool) : Bool :=
  let count := encodedEquationCount w
  if count == 0 then num == 0 else
    (supportMasks width).any fun x =>
      decide (num * count ≤ den *
        ((List.range count).filter (encodedEquationHolds w x)).length)

theorem encodedBoundedSatisfies_computableInPolyTime (width num den : ℕ) :
    ComputableInPolyTime (encodedBoundedSatisfies width num den) encBits encBool := by
  let input := encPair encBits encBits
  let hw := fst encBits encBits
  let hx := snd encBits encBits
  have hcount := encodedEquationCount_computableInPolyTime.comp hw
  have hh := encodedEquationHolds_computableInPolyTime
    (hw.comp (fst input encUnary)) (hx.comp (fst input encUnary)) (snd input encUnary)
  have hs := (length_list encUnary).comp
    (filterWithInput (test := fun (p : List Bool × List Bool) e =>
      encodedEquationHolds p.1 p.2 e) (range.comp hcount) hh)
  have htest := unary_le' (unary_mul' (const num) hcount) (unary_mul' (const den) hs)
  have hfiltered := filterWithInput
    (test := fun (w x : List Bool) => decide (num * encodedEquationCount w ≤ den *
      ((List.range (encodedEquationCount w)).filter (encodedEquationHolds w x)).length))
    (const (supportMasks width) (encIn := encBits) (encOut := encList encBits)) htest
  have hnonempty := unary_le' (const 1) ((length_list encBits).comp hfiltered)
  refine ((unary_beq' encodedEquationCount_computableInPolyTime (const 0)).ite'
    (const (num == 0)) hnonempty).of_enc_eq fun w => ?_
  congr 1
  unfold encodedBoundedSatisfies
  change (if encodedEquationCount w == 0 then num == 0 else _) =
    (if encodedEquationCount w == 0 then num == 0 else _)
  split
  · rfl
  rw [Bool.eq_iff_iff, List.any_eq_true]
  have hm (l : List (List Bool)) : 1 ≤ l.length ↔ ∃ x, x ∈ l := by
    cases l <;> simp
  simp only [Function.comp_apply, decide_eq_true_eq, hm, List.mem_filter]


theorem encodedBoundedSatisfies_encode (width num den : ℕ) (I : BundledThreeLin)
    (hw : I.n ≤ width) (hd : 0 < den) :
    encodedBoundedSatisfies width num den I.encode = true ↔
      ∃ x, (num : ℝ) / den ≤ I.inst.satFrac x := by
  classical
  by_cases hzero : I.m = 0
  · have hs (x : Fin I.n → ZMod 2) : I.inst.satFrac x = 0 := by
      simp [ThreeLin.satFrac, Fintype.card_fin, hzero]
    have hd' : (0 : ℝ) < den := by exact_mod_cast hd
    have hwire : encodedBoundedSatisfies width num den I.encode = (num == 0) := by
      simp [encodedBoundedSatisfies, hzero]
    rw [hwire]
    simp [hs, div_nonpos_iff, hd'.not_ge]
  have hm : 0 < I.m := Nat.pos_of_ne_zero hzero
  have hm' : (0 : ℝ) < I.m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hthreshold (w : List Bool) :
      num * I.m ≤ den * ((List.range I.m).filter (encodedEquationHolds I.encode w)).length ↔
      (num : ℝ) / den ≤ I.inst.satFrac (fun i => bitEquiv.symm (w.getD i.val false)) := by
    rw [encodedSatisfiedCount_encode, ThreeLin.satFrac, Fintype.card_fin,
      div_le_div_iff₀ hd' hm', mul_comm _ (den : ℝ)]
    norm_cast
  simp only [encodedBoundedSatisfies, encodedEquationCount_encode, beq_iff_eq, hzero, if_false,
    List.any_eq_true,
    decide_eq_true_eq, mem_supportMasks, hthreshold]
  constructor
  · rintro ⟨w, _, h⟩
    exact ⟨_, h⟩
  · rintro ⟨x, hx⟩
    let w := List.ofFn (fun i : Fin I.n => bitEquiv (x i)) ++
      List.replicate (width - I.n) false
    refine ⟨w, by simp [w, Nat.add_sub_of_le hw], ?_⟩
    have hxw : (fun i : Fin I.n => bitEquiv.symm (w.getD i.val false)) = x := by
      funext i
      have hlen : i.val < w.length := by simp [w]; omega
      rw [List.getD_eq_getElem _ _ hlen]
      dsimp only [w]
      rw [List.getElem_append_left (by simpa using i.isLt), List.getElem_ofFn]
      exact bitEquiv.symm_apply_apply _
    rw [hxw]
    exact hx

theorem encodedGapReducesPoly_addFallback {T : Type*} {ET : InstanceEncoding T}
    {yes no : T → Prop} {ε₀ s : ℝ} {k num den : ℕ}
    (hk : 13 ≤ k) (hd : 0 < den) (hlo : s < (num : ℝ) / den)
    (hhi : (num : ℝ) / den ≤ 1 - ε₀)
    {p q : T} (hp : yes p) (hq : no q)
    (h : EncodedGapReducesPoly bundledThreeLinEncoding ET
      (fun I => Gap3LinYes ε₀ I ∧ NonDegenerate k I)
      (fun I => Gap3LinNo s I ∧ NonDegenerate k I) yes no) :
    EncodedGapReducesPoly bundledThreeLinEncoding ET (Gap3LinYes ε₀) (Gap3LinNo s) yes no := by
  obtain ⟨f, hf, hy, hn⟩ := h
  let g := fun w => if encodedNonDegenerate k w then f w
    else if encodedBoundedSatisfies (k ^ 3) num den w then ET.encode p else ET.encode q
  have hg : ComputableInPolyTime g encBits encBits :=
    (encodedNonDegenerate_computableInPolyTime k).ite' hf
      ((encodedBoundedSatisfies_computableInPolyTime (k ^ 3) num den).ite'
        (const (ET.encode p)) (const (ET.encode q)))
  have hwidth (I : BundledThreeLin) (hnd : ¬NonDegenerate k I) : I.n ≤ k ^ 3 := by
    rw [nonDegenerate_iff_cube_le hk] at hnd
    omega
  refine ⟨g, hg, ?_, ?_⟩
  · intro I h
    by_cases hnd : NonDegenerate k I
    · obtain ⟨t, ht, hty⟩ := hy I ⟨h, hnd⟩
      exact ⟨t, by simpa [g, bundledThreeLinEncoding,
        (encodedNonDegenerate_encode hk I).2 hnd] using ht, hty⟩
    · have hgate : encodedNonDegenerate k I.encode = false := by
        exact Bool.eq_false_iff.mpr fun ht => hnd ((encodedNonDegenerate_encode hk I).1 ht)
      obtain ⟨x, hx⟩ := h
      have htest := (encodedBoundedSatisfies_encode (k ^ 3) num den I (hwidth I hnd) hd).2
        ⟨x, hhi.trans hx⟩
      exact ⟨p, by simp [g, bundledThreeLinEncoding, hgate, htest], hp⟩
  · intro I h
    by_cases hnd : NonDegenerate k I
    · obtain ⟨t, ht, htn⟩ := hn I ⟨h, hnd⟩
      exact ⟨t, by simpa [g, bundledThreeLinEncoding,
        (encodedNonDegenerate_encode hk I).2 hnd] using ht, htn⟩
    · have hgate : encodedNonDegenerate k I.encode = false := by
        exact Bool.eq_false_iff.mpr fun ht => hnd ((encodedNonDegenerate_encode hk I).1 ht)
      have htest : encodedBoundedSatisfies (k ^ 3) num den I.encode = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨x, hx⟩ :=
          (encodedBoundedSatisfies_encode (k ^ 3) num den I (hwidth I hnd) hd).1 ht
        exact (hlo.trans_le hx).not_ge (h x)
      exact ⟨q, by simp [g, bundledThreeLinEncoding, hgate, htest], hq⟩

/-- Parallel cyclic-shift constraints, exactly one of which any label pair satisfies. -/
def cyclicUniqueFallback (K : ℕ) [NeZero K] : MultWeightedGame where
  nA := 1
  nB := 1
  sA := K
  sB := K
  nE := K
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun _ => 1
  acc i a b := decide (a + i = b)
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by simpa using Nat.pos_of_ne_zero (NeZero.ne K)

theorem cyclicUniqueFallback_isUniqueGame (K : ℕ) [NeZero K] :
    (cyclicUniqueFallback K).toWeighted.IsUniqueGame := by
  intro i _
  let j : Fin K := i
  let f : Equiv.Perm (Fin K) := Equiv.addRight j
  refine ⟨f, ?_, fun b => ?_⟩
  · change ∀ a b : Fin K, decide (a + j = b) = true ↔ a + j = b
    exact fun _ _ => decide_eq_true_iff
  · let e : {a : Fin K // f a = b} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨f.symm b, f.apply_symm_apply b⟩
        left_inv := fun a => Subtype.ext (f.symm_apply_eq.mpr a.prop.symm)
        right_inv := fun u => by cases u; rfl }
    exact (Nat.card_congr e).trans (by simp)

theorem cyclicUniqueFallback_score (K : ℕ) [NeZero K]
    (c : (cyclicUniqueFallback K).toWeighted.game.Assignment) :
    (cyclicUniqueFallback K).toWeighted.game.value c = 1 / (K : ℝ) := by
  classical
  let a : Fin K := c.labelA (0 : Fin 1)
  let b : Fin K := c.labelB (0 : Fin 1)
  have h (i : Fin K) : (cyclicUniqueFallback K).toWeighted.game.Satisfies c i ↔
      i = b - a := by
    change decide (a + i = b) = true ↔ _
    rw [decide_eq_true_eq, add_comm, eq_sub_iff_add_eq]
  unfold WeightedGame.value wexp
  have hw (i : Fin K) :
      (cyclicUniqueFallback K).toWeighted.game.weight i = 1 / (K : ℝ) := by
    change (1 : ℝ) / ((∑ _ : Fin K, (1 : ℕ) : ℕ) : ℝ) = _
    simp
  change (∑ i : Fin K, (cyclicUniqueFallback K).toWeighted.game.weight i *
    (if (cyclicUniqueFallback K).toWeighted.game.Satisfies c i then 1 else 0)) = _
  simp only [h, hw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- A single identity edge gives a satisfiable fallback at any positive alphabet size. -/
def identityUniqueFallback (K : ℕ) : MultWeightedGame where
  nA := 1
  nB := 1
  sA := K
  sB := K
  nE := 1
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun _ => 1
  acc _ a b := decide (a = b)
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by simp

theorem identityUniqueFallback_isUniqueGame (K : ℕ) :
    (identityUniqueFallback K).toWeighted.IsUniqueGame := by
  intro i _
  refine ⟨Equiv.refl (Fin K), ?_, fun b => ?_⟩
  · change ∀ a b : Fin K, decide (a = b) = true ↔ a = b
    exact fun _ _ => decide_eq_true_iff
  ·
    change Nat.card {a : Fin K // a = b} = 1
    let e : {a : Fin K // a = b} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨b, rfl⟩
        left_inv := fun a => Subtype.ext a.prop.symm
        right_inv := fun u => by cases u; rfl }
    exact (Nat.card_congr e).trans (by simp)

theorem identityUniqueFallback_yes (K : ℕ) [NeZero K] :
    (identityUniqueFallback K).toWeighted.Yes (1 / 2) := by
  classical
  let c : (identityUniqueFallback K).toWeighted.game.Assignment :=
    ⟨fun _ => (0 : Fin K), fun _ => (0 : Fin K)⟩
  refine ⟨c, ?_⟩
  have hs (i : Fin 1) : (identityUniqueFallback K).toWeighted.game.Satisfies c i := by
    change decide ((0 : Fin K) = 0) = true
    simp
  have hw (i : Fin 1) : (identityUniqueFallback K).toWeighted.game.weight i = 1 := by
    change (1 : ℝ) / ((∑ _ : Fin 1, (1 : ℕ) : ℕ) : ℝ) = _
    simp
  unfold WeightedGame.value wexp
  change (1 : ℝ) / 2 ≤ ∑ i : Fin 1, (identityUniqueFallback K).toWeighted.game.weight i *
    (if (identityUniqueFallback K).toWeighted.game.Satisfies c i then 1 else 0)
  norm_num [hs, hw]

/-- Both fallback games can use the same prescribed alphabet whenever it supports the gap. -/
theorem uniqueFallbackGames_fixedAlphabet (K : ℕ) [NeZero K] (γ : ℝ)
    (hγ : 1 / (K : ℝ) ≤ γ) :
    ∃ p q : MultWeightedGame,
      p.sA = K ∧ p.toWeighted.IsUniqueGame ∧ p.toWeighted.Yes (1 / 2) ∧
      q.sA = K ∧ q.toWeighted.IsUniqueGame ∧ q.toWeighted.No γ := by
  refine ⟨identityUniqueFallback K, cyclicUniqueFallback K, rfl,
    identityUniqueFallback_isUniqueGame K, identityUniqueFallback_yes K, rfl,
    cyclicUniqueFallback_isUniqueGame K, ?_⟩
  intro c
  rw [cyclicUniqueFallback_score]
  exact hγ

theorem exists_uniqueFallbackGames (γ : ℝ) (hγ : 0 < γ) :
    ∃ p q : MultWeightedGame, p.toWeighted.IsUniqueGame ∧ p.toWeighted.Yes (1 / 2) ∧
      q.toWeighted.IsUniqueGame ∧ q.toWeighted.No γ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / γ)
  have hKreal : (0 : ℝ) < K := (one_div_pos.mpr hγ).trans hK
  have hKnat : 0 < K := by exact_mod_cast hKreal
  let : NeZero K := ⟨hKnat.ne'⟩
  have hsound : 1 / (K : ℝ) ≤ γ :=
    (div_le_iff₀ hKreal).2 (by
      have h := (div_lt_iff₀ hγ).mp hK
      simpa only [mul_comm γ] using h.le)
  obtain ⟨p, q, _, hpu, hpy, _, hqu, hqn⟩ := uniqueFallbackGames_fixedAlphabet K γ hsound
  exact ⟨p, q, hpu, hpy, hqu, hqn⟩

/-- Averaging constant left labels against one fixed right label gives value `1/sA`. -/
theorem uniqueGame_one_div_le_soundness {G : WeightedBundledGame} {γ : ℝ}
    (hA : 0 < G.sA) (hu : G.IsUniqueGame) (hn : G.No γ) :
    1 / (G.sA : ℝ) ≤ γ := by
  classical
  have he : G.game.edges.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [hz] using G.game.weight_total
  obtain ⟨e, he⟩ := he
  obtain ⟨f, _, _⟩ := hu e he
  let b : Fin G.sB := f ⟨0, hA⟩
  let c (a : Fin G.sA) : G.game.Assignment := ⟨fun _ => a, fun _ => b⟩
  have hed (e : Fin G.nE) (he : e ∈ G.game.edges) :
      (∑ a : Fin G.sA, if G.game.Satisfies (c a) e then (1 : ℝ) else 0) = 1 := by
    obtain ⟨g, hg, hf⟩ := hu e he
    have hcard := hf b
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.mp hcard
    have hsat (a : Fin G.sA) : G.game.Satisfies (c a) e ↔ a = w.val := by
      change G.game.accepts e a b ↔ _
      rw [hg]
      exact ⟨fun h => congrArg Subtype.val (hw ⟨a, h⟩), fun h => h.symm ▸ w.prop⟩
    simp only [hsat, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : (∑ a, G.game.value (c a)) = 1 := by
    unfold WeightedGame.value wexp
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun e he => by rw [hed e he, mul_one])]
    exact G.game.weight_total
  have hle := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin G.sA))) => hn (c a))
  rw [hsum] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact (div_le_iff₀ (by exact_mod_cast hA : (0 : ℝ) < G.sA)).2 (by simpa [mul_comm] using hle)

theorem encodedGapReducesPoly_addFixedAlphabetFallback {ε₀ s γ : ℝ} {k num den K : ℕ}
    [NeZero K] (hk : 13 ≤ k) (hd : 0 < den) (hlo : s < (num : ℝ) / den)
    (hhi : (num : ℝ) / den ≤ 1 - ε₀) (hγ : 1 / (K : ℝ) ≤ γ)
    (h : EncodedGapReducesPoly bundledThreeLinEncoding multWeightedGameEncoding
      (fun I => Gap3LinYes ε₀ I ∧ NonDegenerate k I)
      (fun I => Gap3LinNo s I ∧ NonDegenerate k I)
      (fun Q => Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2))
      (fun Q => Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No γ)) :
    EncodedGapReducesPoly bundledThreeLinEncoding multWeightedGameEncoding
      (Gap3LinYes ε₀) (Gap3LinNo s)
      (fun Q => Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.Yes (1 / 2))
      (fun Q => Q.sA = K ∧ Q.toWeighted.IsUniqueGame ∧ Q.toWeighted.No γ) := by
  obtain ⟨p, q, hpK, hpu, hpy, hqK, hqu, hqn⟩ := uniqueFallbackGames_fixedAlphabet K γ hγ
  exact encodedGapReducesPoly_addFallback hk hd hlo hhi ⟨hpK, hpu, hpy⟩ ⟨hqK, hqu, hqn⟩ h

end UniqueGames.DKKMS.TheoremB
