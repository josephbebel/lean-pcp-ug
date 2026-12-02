import PCP.BenSassonSudan.Routing.Address
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder

namespace PCP.BenSassonSudan

open Cslib.BitString

def routingLexBool : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | x :: xs, y :: ys => if x = y then routingLexBool xs ys else (!x && y)

theorem routingWordLt_eq_lexBool (xs : List Bool) :
    ∀ ys, xs.length = ys.length → Cslib.BitString.wordLt xs ys = routingLexBool xs ys := by
  induction xs with
  | nil =>
    intro ys h
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    rfl
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using h
      cases x <;> cases y <;>
        simp [Cslib.BitString.wordLt, routingLexBool, List.range_succ_eq_map, List.any_map,
          List.all_map, Function.comp_def, ← List.getD_eq_getElem?_getD]
      all_goals simpa [Cslib.BitString.wordLt] using ih ys hlen

theorem routingLexBool_eq_binaryValue_lt (xs ys : List Bool) (h : xs.length = ys.length) :
    routingLexBool xs ys = decide (binaryValue xs < binaryValue ys) := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp h.symm
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using h
      have hx := binaryValue_lt_two_pow xs
      have hy := binaryValue_lt_two_pow ys
      rw [ht] at hx
      cases x <;> cases y
      · simpa [routingLexBool, binaryValue_cons] using ih ys ht
      · have hl : binaryValue xs < 2 ^ ys.length + binaryValue ys := by omega
        simp [routingLexBool, binaryValue_cons, hl]
      · have hn : ¬ 2 ^ xs.length + binaryValue xs < binaryValue ys := by rw [ht]; omega
        simp [routingLexBool, binaryValue_cons, hn]
      · simpa [routingLexBool, binaryValue_cons, ht] using ih ys ht

theorem wordLt_eq_decide_binaryValue_lt (xs ys : List Bool) (h : xs.length = ys.length) :
    wordLt xs ys = decide (binaryValue xs < binaryValue ys) := by
  rw [routingWordLt_eq_lexBool _ _ h, routingLexBool_eq_binaryValue_lt _ _ h]

theorem wordLt_routingAddressWord (k : ℕ) (a b : Fin (2 ^ k)) :
    wordLt (routingAddressWord k a) (routingAddressWord k b) = decide (a.val < b.val) := by
  rw [wordLt_eq_decide_binaryValue_lt _ _ (by simp [routingAddressWord])]
  simp [routingAddressWord, binaryValue_ofFn_eq_wnum]

theorem routingFrontierOrbitStep_permutationRows (k : ℕ) (g : Equiv.Perm (Fin (2 ^ k)))
    (a b : Fin (2 ^ k)) :
    routingFrontierOrbitStep (routingPermutationRows k g)
        (routingAddressWord k a, routingAddressWord k b) =
      (routingAddressWord k (g.symm a),
        if (g.symm a).val < b.val then routingAddressWord k (g.symm a) else routingAddressWord k b) := by
  simp only [routingFrontierOrbitStep, routingFirstMatch_permutationRows, wordLt_routingAddressWord,
    decide_eq_true_eq]

theorem routingFrontierOrbitIter_reflect (k : ℕ)
    (g : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    ∀ n, ∃ b : Fin (2 ^ k),
      (routingFrontierOrbitStep (routingPermutationRows k g))^[n]
          (routingAddressWord k i, routingAddressWord k i) =
        (routingAddressWord k ((g.symm^[n]) i), routingAddressWord k b) ∧
      (∀ m ≤ n, b.val ≤ ((g.symm^[m]) i).val) ∧
      ∃ r ≤ n, b = (g.symm^[r]) i := by
  intro n
  induction n with
  | zero =>
    refine ⟨i, by simp, ?_, 0, by omega, by simp⟩
    intro m hm
    have hm0 : m = 0 := by omega
    subst m
    simp
  | succ n ih =>
    obtain ⟨b, hs, hmin, hmem⟩ := ih
    let current := (g.symm^[n]) i
    let next := (g.symm^[n.succ]) i
    let b' := if next.val < b.val then next else b
    have hnext : next = g.symm current := by
      simp [next, current, Function.iterate_succ_apply']
    refine ⟨b', ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hs]
      rw [Function.iterate_succ_apply']
      have hstep := routingFrontierOrbitStep_permutationRows k g current b
      rw [hstep, ← hnext]
      by_cases h : next.val < b.val
      · simp [b', h]
      · simp [b', h]
    · intro m hm
      by_cases heq : m = n.succ
      · subst m
        change b'.val ≤ next.val
        dsimp [b']
        split_ifs with hnew
        · rfl
        · omega
      · have hm' : m ≤ n := by omega
        have hold := hmin m hm'
        change b'.val ≤ ((g.symm^[m]) i).val
        dsimp [b']
        split_ifs with hnew
        · omega
        · exact hold
    · by_cases hnew : next.val < b.val
      · refine ⟨n.succ, le_rfl, ?_⟩
        have hb' : b' = next := by simp [b', hnew]
        rw [hb']
      · obtain ⟨r, hr, hrb⟩ := hmem
        refine ⟨r, by omega, ?_⟩
        have hb' : b' = b := by simp [b', hnew]
        rw [hb']
        exact hrb


theorem routingFrontierOrbitMin_rank (k : ℕ)
    (g : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) (n : ℕ) (hn : 2 ^ k ≤ n) :
    ∃ b : Fin (2 ^ k),
      routingFrontierOrbitMin (routingPermutationRows k g) (routingAddressWord k i) n =
        routingAddressWord k b ∧
      b.val = boundedOrbitRank (fun x : Fin (2 ^ k) => x.val) g i := by
  obtain ⟨b, hstate, hmin, hmem⟩ := routingFrontierOrbitIter_reflect k g i n
  have hcycleInv : g⁻¹.SameCycle i b := by
    obtain ⟨r, hr, hrb⟩ := hmem
    refine ⟨(r : ℤ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    change (g.symm^[r]) i = b
    exact hrb.symm
  have hcycle : g.SameCycle i b := (Equiv.Perm.sameCycle_inv).mp hcycleInv
  have hbmem : b.val ∈ (boundedOrbitCarrier g i).image (fun x => x.val) :=
    Finset.mem_image.mpr ⟨b,
      (mem_boundedOrbitCarrier_iff_sameCycle g i b).2 hcycle, rfl⟩
  have hminCarrier : ∀ c ∈ (boundedOrbitCarrier g i).image (fun x => x.val),
      b.val ≤ c := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hcycleX : g.SameCycle i x :=
      (mem_boundedOrbitCarrier_iff_sameCycle g i x).1 hx
    have hcycleXInv : g⁻¹.SameCycle i x :=
      (Equiv.Perm.sameCycle_inv).mpr hcycleX
    have hxInv : x ∈ boundedOrbitCarrier g.symm i :=
      (mem_boundedOrbitCarrier_iff_sameCycle g⁻¹ i x).2 hcycleXInv
    simp only [boundedOrbitCarrier, List.mem_toFinset, List.mem_map,
      List.mem_range] at hxInv
    obtain ⟨m, hm, hmx⟩ := hxInv
    have hmx' : (g.symm^[m]) i = x := by
      rw [Equiv.Perm.iterate_eq_pow]
      exact hmx
    have hm' : m ≤ n := by
      have hm'' : m < 2 ^ k := by simpa using hm
      omega
    have hbound := hmin m hm'
    rw [hmx'] at hbound
    exact hbound
  have hnonempty : (boundedOrbitCarrier g i).image (fun x => x.val) |>.Nonempty :=
    ⟨b.val, hbmem⟩
  refine ⟨b, ?_, ?_⟩
  · simp [routingFrontierOrbitMin, hstate]
  unfold boundedOrbitRank
  apply le_antisymm
  · exact Finset.le_min' _ hnonempty b.val hminCarrier
  · exact Finset.min'_le _ b.val hbmem

theorem routingFrontierColor_reflect (k : ℕ)
    (a g : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    routingFrontierColor (routingPermutationRows k a⁻¹) (routingPermutationRows k g)
        (routingAddressWord k i) =
      decide (boundedOrbitRank (fun x : Fin (2 ^ k) => x.val) g i <
        boundedOrbitRank (fun x : Fin (2 ^ k) => x.val) g (a i)) := by
  have hlen : (routingPermutationRows k g).length = 2 ^ k := by simp [routingPermutationRows]
  obtain ⟨b, hb, hrb⟩ := routingFrontierOrbitMin_rank k g i _ hlen.ge
  obtain ⟨c, hc, hrc⟩ := routingFrontierOrbitMin_rank k g (a i) _ hlen.ge
  have ha : routingFirstMatch (routingAddressWord k i) (routingPermutationRows k a⁻¹) =
      routingAddressWord k (a i) := by
    rw [routingFirstMatch_permutationRows]
    rfl
  simp only [routingFrontierColor, ha, hb, hc, wordLt_routingAddressWord, hrb, hrc]

theorem boundedOrbitRank_equiv
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (hcard : Fintype.card X = Fintype.card Y)
    (rankX : X → ℕ) (rankY : Y → ℕ)
    (hrank : ∀ x, rankX x = rankY (e x))
    (γ : Equiv.Perm X) (x : X) :
    boundedOrbitRank rankX γ x =
      boundedOrbitRank rankY (e.permCongr γ) (e x) := by
  have hpow : ∀ n x, ((e.permCongr γ) ^ n) (e x) = e ((γ ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply]
      have hsingle : (e.permCongr γ) (e x) = e (γ x) := by
        simp [Equiv.permCongr_apply]
      rw [hsingle, ih (γ x), pow_succ, Equiv.Perm.mul_apply]
  have hcarrier :
      (boundedOrbitCarrier γ x).image e =
        boundedOrbitCarrier (e.permCongr γ) (e x) := by
    ext y
    simp only [boundedOrbitCarrier, Finset.mem_image, List.mem_toFinset,
      List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ⟨n, hn, hna⟩, hay⟩
      refine ⟨n, ?_, ?_⟩
      · simpa [hcard] using hn
      · rw [hpow n x, hna, hay]
    · rintro ⟨n, hn, hny⟩
      refine ⟨(γ ^ n) x, ?_, ?_⟩
      · exact ⟨n, by simpa [hcard] using hn, rfl⟩
      · exact (hpow n x).symm.trans hny
  let SX := (boundedOrbitCarrier γ x).image rankX
  let SY := (boundedOrbitCarrier (e.permCongr γ) (e x)).image rankY
  have hset : SX = SY := by
    dsimp [SX, SY]
    rw [← hcarrier, Finset.image_image]
    congr 1
    funext a
    exact hrank a
  have hxX : x ∈ boundedOrbitCarrier γ x :=
    (mem_boundedOrbitCarrier_iff_sameCycle γ x x).2 Equiv.Perm.SameCycle.rfl
  have hxY : e x ∈ boundedOrbitCarrier (e.permCongr γ) (e x) :=
    (mem_boundedOrbitCarrier_iff_sameCycle (e.permCongr γ) (e x) (e x)).2
      Equiv.Perm.SameCycle.rfl
  have hneX : SX.Nonempty := ⟨rankX x, Finset.mem_image.mpr ⟨x, hxX, rfl⟩⟩
  have hneY : SY.Nonempty := ⟨rankY (e x), Finset.mem_image.mpr ⟨e x, hxY, rfl⟩⟩
  change SX.min' hneX = SY.min' hneY
  apply le_antisymm
  · have hmemY : SY.min' hneY ∈ SY := Finset.min'_mem SY hneY
    have hmemX : SY.min' hneY ∈ SX := by rw [hset]; exact hmemY
    exact Finset.min'_le SX (SY.min' hneY) hmemX
  · have hmemX : SX.min' hneX ∈ SX := Finset.min'_mem SX hneX
    have hmemY : SX.min' hneX ∈ SY := by rw [← hset]; exact hmemX
    exact Finset.min'_le SY (SX.min' hneX) hmemY

theorem commonColumn_eq_addressRank {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    commonColumn (routingCubePermutation g).bijective (routingCubePermutation h).bijective
      (wordOfNat k i.val) =
      decide (boundedOrbitRank (fun x : Fin (2 ^ k) => x.val)
        (routingAlphaPermutation g * routingBetaPermutation h) i <
        boundedOrbitRank (fun x : Fin (2 ^ k) => x.val)
          (routingAlphaPermutation g * routingBetaPermutation h) (routingAlphaPermutation g i)) := by
  let e := routingAddressEquiv k
  let alphaIdx := routingAlphaPermutation g
  let betaIdx := routingBetaPermutation h
  let gammaIdx := alphaIdx * betaIdx
  let alphaCube := windowMatching (lastBit : Fin k)
    (routingCubePermutation g).bijective
  let betaCube := windowMatching (firstBit : Fin k)
    (routingCubePermutation h).bijective
  let gammaCube := alphaCube * betaCube
  have hAlpha : alphaCube = routingCubePermutation alphaIdx := by
    exact routingWindowMatching_last g
  have hBeta : betaCube = routingCubePermutation betaIdx := by
    exact routingWindowMatching_first h
  have hGamma :
      windowMatching (lastBit : Fin k) (routingCubePermutation g).bijective *
        windowMatching (firstBit : Fin k) (routingCubePermutation h).bijective =
      routingCubePermutation (alphaIdx * betaIdx) := by
    rw [routingWindowMatching_last, routingWindowMatching_first,
      routingCubePermutation_mul]
  have hGammaAddress : e.permCongr gammaCube = gammaIdx := by
    change e.permCongr
        (windowMatching (lastBit : Fin k) (routingCubePermutation g).bijective *
          windowMatching (firstBit : Fin k) (routingCubePermutation h).bijective) =
      alphaIdx * betaIdx
    rw [hGamma, routingAddressEquiv_permCongr_cube]
  have hxAddress : e (wordOfNat k i.val) = i := by
    apply Fin.ext
    simp [e, routingAddressEquiv]
  have hAlphaAddress : e (alphaCube (wordOfNat k i.val)) = alphaIdx i := by
    rw [hAlpha, routingCubePermutation_address, hxAddress]
  have hcard : Fintype.card (Fin k → Bool) = Fintype.card (Fin (2 ^ k)) := by
    simp
  have hrankTransport (x : Fin k → Bool) :
      boundedOrbitRank (fun y : Fin k → Bool => wnum y) gammaCube x =
        boundedOrbitRank (fun y : Fin (2 ^ k) => y.val) gammaIdx (e x) := by
    have hrank := boundedOrbitRank_equiv e hcard
      (fun y : Fin k → Bool => wnum y) (fun y : Fin (2 ^ k) => y.val)
      (by intro y; rfl) gammaCube x
    rwa [hGammaAddress] at hrank
  have hrankX := hrankTransport (wordOfNat k i.val)
  rw [hxAddress] at hrankX
  have hrankAlpha := hrankTransport (alphaCube (wordOfNat k i.val))
  rw [hAlphaAddress] at hrankAlpha
  change decide (boundedOrbitRank (fun y : Fin k → Bool => wnum y)
    gammaCube (wordOfNat k i.val) <
    boundedOrbitRank (fun y : Fin k → Bool => wnum y)
      gammaCube (alphaCube (wordOfNat k i.val))) = _
  rw [hrankX, hrankAlpha]

theorem routingFrontierColumn_canonical {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) :
    routingFrontierColumn (routingPermutationRows k g) (routingPermutationRows k h) =
      List.ofFn fun i : Fin (2 ^ k) =>
        commonColumn (routingCubePermutation g).bijective
          (routingCubePermutation h).bijective (wordOfNat k i.val) := by
  simp only [routingFrontierColumn, routingFrontierPermutations_canonical]
  conv_lhs =>
    congr
    · skip
    · unfold routingPermutationRows
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let alphaIdx := routingAlphaPermutation g
  let gammaIdx := alphaIdx * routingBetaPermutation h
  have hAlphaInv : alphaIdx⁻¹ = alphaIdx := by
    apply Equiv.ext
    intro x
    apply alphaIdx.injective
    calc
      alphaIdx (alphaIdx⁻¹ x) = x := Equiv.apply_symm_apply alphaIdx x
      _ = alphaIdx (alphaIdx x) := by
        simpa only [alphaIdx] using (routingAlphaPermutation_involutive g x).symm
  change routingFrontierColor (routingPermutationRows k alphaIdx)
    (routingPermutationRows k gammaIdx) (routingAddressWord k i) = _
  rw [← hAlphaInv, routingFrontierColor_reflect]
  exact (commonColumn_eq_addressRank g h i).symm

theorem routingFrontierColumnRows_canonical {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) :
    routingFrontierColumnRows (routingPermutationRows k g) (routingPermutationRows k h) =
      List.ofFn fun i : Fin (2 ^ k) =>
        ([commonColumn (routingCubePermutation g).bijective
          (routingCubePermutation h).bijective (wordOfNat k i.val)], routingAddressWord k i) := by
  have hcol := routingFrontierColumn_canonical g h
  simp only [routingFrontierColumn, routingFrontierColumnRows, routingPermutationRows,
    List.map_ofFn, List.ofFn_inj, Function.comp_def] at hcol ⊢
  funext i
  rw [congrFun hcol i]

theorem routingFrontierStage_canonical {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) :
    routingFrontierStage (routingPermutationRows k g) (routingPermutationRows k h) =
      (routingPermutationRows k (routingStageForwardIndex g h),
        routingPermutationRows k (routingStageBackwardIndex g h),
        List.ofFn fun i : Fin (2 ^ k) =>
          commonColumn (routingCubePermutation g).bijective
            (routingCubePermutation h).bijective (wordOfNat k i.val)) := by
  exact routingFrontierStage_of_columnRows g h _ (fun _ => rfl)
    (routingFrontierColumnRows_canonical g h)

end PCP.BenSassonSudan
