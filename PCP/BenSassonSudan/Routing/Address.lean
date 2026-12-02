import PCP.BenSassonSudan.Routing.Tabulated
import PCP.BenSassonSudan.Routing.FrontierInverse

namespace PCP.BenSassonSudan

theorem binaryValue_ofFn_eq_wnum {k : ℕ} (v : Fin k → Bool) :
    Cslib.BitString.binaryValue (List.ofFn v) = wnum v := by
  have h (r : ℕ) (hr : r ≤ k) :
      Cslib.BitString.binaryValue ((List.ofFn v).take r) = wpre v r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have hlt : r < k := by omega
      rw [List.take_succ_eq_append_getElem (by simpa using hlt),
        Cslib.BitString.binaryValue_snoc, ih hlt.le, wpre_succ]
      simp [wbit, hlt, Bool.toNat]
  simpa [wnum, List.take_of_length_le (by simp : (List.ofFn v).length ≤ k)] using h k le_rfl

/-- The fixed-width raw address for an element of the routing cube. -/
def routingAddressWord (k : ℕ) (i : Fin (2 ^ k)) : List Bool :=
  List.ofFn (wordOfNat k i.val)

@[simp] theorem binaryValue_routingAddressWord (k : ℕ) (i : Fin (2 ^ k)) :
    Cslib.BitString.binaryValue (routingAddressWord k i) = i.val := by
  rw [routingAddressWord, binaryValue_ofFn_eq_wnum, wnum_wordOfNat i.isLt]

/-- Numeric addressing is the concrete equivalence from fixed-width cube words
to their big-endian integer addresses. -/
def routingAddressEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun x := ⟨wnum x, wnum_lt_two_pow x⟩
  invFun i := wordOfNat k i.val
  left_inv x := wordOfNat_wnum x
  right_inv i := Fin.ext (wnum_wordOfNat i.isLt)

/-- Read a permutation of addresses as the corresponding permutation of cube
words. -/
def routingCubePermutation {k : ℕ} (g : Equiv.Perm (Fin (2 ^ k))) :
    Equiv.Perm (Fin k → Bool) :=
  (routingAddressEquiv k).permCongr.symm g

theorem routingAddressWord_injective (k : ℕ) :
    Function.Injective (routingAddressWord k) := by
  intro i j hij
  have h : wordOfNat k i.val = wordOfNat k j.val := List.ofFn_inj.mp hij
  apply Fin.ext
  simpa only [wnum_wordOfNat i.isLt, wnum_wordOfNat j.isLt] using congrArg wnum h

/-- Numeric-order rows for a permutation of all `k`-bit routing addresses. -/
def routingPermutationRows (k : ℕ) (g : Equiv.Perm (Fin (2 ^ k))) :
    List (List Bool × List Bool) :=
  List.ofFn fun i : Fin (2 ^ k) => (routingAddressWord k i, routingAddressWord k (g i))

theorem routingPermutationRows_values_nodup (k : ℕ)
    (g : Equiv.Perm (Fin (2 ^ k))) :
    ((routingPermutationRows k g).map Prod.snd).Nodup := by
  rw [routingPermutationRows, List.map_ofFn]
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  apply g.injective
  apply routingAddressWord_injective k
  exact hij

theorem routingFirstMatch_eq_of_nodup_values (target : List Bool) :
    ∀ (rows : List (List Bool × List Bool)),
      (rows.map Prod.snd).Nodup →
      ∀ {key value}, (key, value) ∈ rows → value = target →
        routingFirstMatch target rows = key := by
  intro rows
  induction rows with
  | nil =>
    intro _ key value hmem _
    simp at hmem
  | cons row rows ih =>
    rcases row with ⟨headKey, headValue⟩
    intro hnd key value hmem hvalue
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists] at hnd
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      simp [routingFirstMatch, hvalue]
    · by_cases hhead : headValue = target
      · have hnot : headValue ∉ rows.map Prod.snd := by
          intro hm
          rcases List.mem_map.mp hm with ⟨⟨a, b⟩, hab, hbeq⟩
          exact hnd.1 ⟨a, b, hab, hbeq⟩
        have hv : headValue = value := hhead.trans hvalue.symm
        apply False.elim
        apply hnot
        rw [hv]
        exact List.mem_map.mpr ⟨(key, value), htail, rfl⟩
      · simp [routingFirstMatch, hhead]
        exact ih hnd.2 htail hvalue

/-- The updated forward window `x ↦ stepWord (g x) (c x)`, where `g` and `h` are read as cube
permutations and `c` is their common column; it is a bijection by Linial--Tarsi Lemma 3.1
(`commonColumn_spec`). -/
noncomputable def routingStageForwardCube {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin k → Bool) :=
  Equiv.ofBijective
    (fun x => stepWord (routingCubePermutation g x)
      (commonColumn (routingCubePermutation g).bijective
        (routingCubePermutation h).bijective x))
    (commonColumn_spec (routingCubePermutation g).bijective
      (routingCubePermutation h).bijective).1

/-- The updated backward window `x ↦ unstepWord (h x) (c x)`, with the same common column `c`;
it is a bijection by Linial--Tarsi Lemma 3.1 (`commonColumn_spec`). -/
noncomputable def routingStageBackwardCube {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin k → Bool) :=
  Equiv.ofBijective
    (fun x => unstepWord (routingCubePermutation h x)
      (commonColumn (routingCubePermutation g).bijective
        (routingCubePermutation h).bijective x))
    (commonColumn_spec (routingCubePermutation g).bijective
      (routingCubePermutation h).bijective).2

/-- The updated forward window as a permutation of addresses. -/
noncomputable def routingStageForwardIndex {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ k)) :=
  (routingAddressEquiv k).permCongr (routingStageForwardCube g h)

/-- The updated backward window as a permutation of addresses. -/
noncomputable def routingStageBackwardIndex {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ k)) :=
  (routingAddressEquiv k).permCongr (routingStageBackwardCube g h)

theorem routingCubePermutation_address {k : ℕ}
    (g : Equiv.Perm (Fin (2 ^ k))) (x : Fin k → Bool) :
    routingAddressEquiv k (routingCubePermutation g x) =
      g (routingAddressEquiv k x) := by
  simp [routingCubePermutation]

theorem routingCubePermutation_stageForward {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) :
    routingCubePermutation (routingStageForwardIndex g h) =
      routingStageForwardCube g h := by
  change ((routingAddressEquiv k).permCongr).symm
      ((routingAddressEquiv k).permCongr (routingStageForwardCube g h)) = _
  exact Equiv.symm_apply_apply _ _

theorem routingCubePermutation_stageBackward {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) :
    routingCubePermutation (routingStageBackwardIndex g h) =
      routingStageBackwardCube g h := by
  change ((routingAddressEquiv k).permCongr).symm
      ((routingAddressEquiv k).permCongr (routingStageBackwardCube g h)) = _
  exact Equiv.symm_apply_apply _ _

theorem routingAddressWord_stageForward {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    routingAddressWord k (routingStageForwardIndex g h i) =
      List.ofFn (stepWord (wordOfNat k (g i).val)
        (commonColumn (routingCubePermutation g).bijective
          (routingCubePermutation h).bijective (wordOfNat k i.val))) := by
  have hword : wordOfNat k (routingStageForwardIndex g h i).val =
      routingStageForwardCube g h (wordOfNat k i.val) := by
    apply (routingAddressEquiv k).injective
    rw [← routingCubePermutation_stageForward, routingCubePermutation_address]
    simp [routingAddressEquiv]
  rw [routingAddressWord, hword]
  simp [routingStageForwardCube, routingCubePermutation, routingAddressEquiv]

theorem routingAddressWord_stageBackward {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    routingAddressWord k (routingStageBackwardIndex g h i) =
      List.ofFn (unstepWord (wordOfNat k (h i).val)
        (commonColumn (routingCubePermutation g).bijective
          (routingCubePermutation h).bijective (wordOfNat k i.val))) := by
  have hword : wordOfNat k (routingStageBackwardIndex g h i).val =
      routingStageBackwardCube g h (wordOfNat k i.val) := by
    apply (routingAddressEquiv k).injective
    rw [← routingCubePermutation_stageBackward, routingCubePermutation_address]
    simp [routingAddressEquiv]
  rw [routingAddressWord, hword]
  simp [routingStageBackwardCube, routingCubePermutation, routingAddressEquiv]

theorem ofFn_stepWord {k : ℕ} [NeZero k] (w : Fin k → Bool) (b : Bool) :
    [b] ++ ((List.ofFn w).reverse.drop 1).reverse = List.ofFn (stepWord w b) := by
  cases k with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    rw [List.reverse_drop, List.length_reverse, List.reverse_reverse, ← List.dropLast_eq_take,
      List.ofFn_succ', List.concat_eq_append, List.dropLast_concat, List.ofFn_succ]
    simp [stepWord, firstBit, cyclicShift_succ]

theorem ofFn_unstepWord {k : ℕ} [NeZero k]
    (w : Fin k → Bool) (b : Bool) :
    (List.ofFn w).drop 1 ++ [b] =
      List.ofFn (unstepWord w b) := by
  cases k with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    rw [List.ofFn_succ, List.ofFn_succ']
    simp only [List.drop]
    rw [List.concat_eq_append]
    congr 1
    · apply congrArg List.ofFn
      funext i
      have hrot : rotIndex (n + 1) i.castSucc = i.succ := by
        apply Fin.ext
        simp only [rotIndex_val, Fin.val_castSucc, Fin.val_succ]
        exact Nat.mod_eq_of_lt (by omega)
      have hlast : i.castSucc ≠ (lastBit : Fin (n + 1)) := by
        intro he
        have hv := congrArg Fin.val he
        simp only [Fin.val_castSucc, lastBit] at hv
        omega
      rw [unstepWord_apply_of_ne hlast, hrot]
    · have hlast : (Fin.last n : Fin (n + 1)) = lastBit := by
        apply Fin.ext
        simp [lastBit]
      rw [hlast, unstepWord_lastBit]

theorem routingFrontierStage_of_columnRows {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k)))
    (bit : Fin (2 ^ k) → Bool)
    (hbit : ∀ i, bit i = commonColumn (routingCubePermutation g).bijective
      (routingCubePermutation h).bijective (wordOfNat k i.val))
    (hcol : routingFrontierColumnRows (routingPermutationRows k g) (routingPermutationRows k h) =
      List.ofFn fun i => ([bit i], routingAddressWord k i)) :
    routingFrontierStage (routingPermutationRows k g) (routingPermutationRows k h) =
      (routingPermutationRows k (routingStageForwardIndex g h),
        routingPermutationRows k (routingStageBackwardIndex g h), List.ofFn bit) := by
  let columns := List.ofFn fun i => ([bit i], routingAddressWord k i)
  have hlookup (i : Fin (2 ^ k)) : routingFirstMatch (routingAddressWord k i) columns = [bit i] := by
    apply routingFirstMatch_eq_of_nodup_values _ _ ?_ ?_ rfl
    · simp only [columns, List.map_ofFn, Function.comp_apply]
      exact List.nodup_ofFn_ofInjective (routingAddressWord_injective k)
    · dsimp only [columns]
      rw [List.mem_ofFn']
      exact Set.mem_range_self i
  unfold routingFrontierStage
  rw [hcol]
  change (routingFrontierUpdate true columns (routingPermutationRows k g),
    routingFrontierUpdate false columns (routingPermutationRows k h), (columns.map Prod.fst).flatten) = _
  congr 1
  · simp only [routingFrontierUpdate, routingPermutationRows, List.map_ofFn, List.ofFn_inj,
      Function.comp_def, hlookup, List.headD_cons, ite_true]
    funext i
    congr 1
    rw [routingAddressWord_stageForward, ← hbit i]
    exact ofFn_stepWord _ _
  · congr 1
    · simp only [routingFrontierUpdate, routingPermutationRows, List.map_ofFn, List.ofFn_inj,
        Function.comp_def, hlookup, List.headD_cons, ite_false]
      funext i
      congr 1
      rw [routingAddressWord_stageBackward, ← hbit i]
      exact ofFn_unstepWord _ _
    · simp only [columns, List.map_ofFn, Function.comp_def]
      change (List.ofFn ((fun b : Bool => [b]) ∘ bit)).flatten = List.ofFn bit
      rw [← List.map_ofFn]
      induction List.ofFn bit with
      | nil => rfl
      | cons b bs ih => simp [ih]

theorem routingFirstMatch_permutationRows (k : ℕ) (g : Equiv.Perm (Fin (2 ^ k)))
    (i : Fin (2 ^ k)) :
    routingFirstMatch (routingAddressWord k i) (routingPermutationRows k g) =
      routingAddressWord k (g.symm i) := by
  apply routingFirstMatch_eq_of_nodup_values _ _ (routingPermutationRows_values_nodup k g) ?_ rfl
  rw [routingPermutationRows, List.mem_ofFn']
  exact ⟨g.symm i, by simp⟩

theorem routingConjugate_permutationRows (k : ℕ) (toggle : List Bool → List Bool)
    (t g : Equiv.Perm (Fin (2 ^ k)))
    (ht : ∀ i, toggle (routingAddressWord k i) = routingAddressWord k (t i)) :
    routingConjugate toggle (routingPermutationRows k g) =
      routingPermutationRows k (g⁻¹ * t * g) := by
  simp only [routingConjugate, routingPermutationRows, List.map_ofFn, List.ofFn_inj]
  funext i
  change (routingAddressWord k i,
    routingFirstMatch (toggle (routingAddressWord k (g i))) (routingPermutationRows k g)) = _
  rw [ht, routingFirstMatch_permutationRows]
  rfl

theorem routingGamma_permutationRows (k : ℕ) (a b : Equiv.Perm (Fin (2 ^ k))) :
    routingGamma (routingPermutationRows k a) (routingPermutationRows k b) =
      routingPermutationRows k (a⁻¹ * b⁻¹) := by
  simp only [routingGamma, routingPermutationRows, List.map_ofFn, List.ofFn_inj]
  funext i
  change (routingAddressWord k i,
    routingFirstMatch (routingFirstMatch (routingAddressWord k i) (routingPermutationRows k b))
      (routingPermutationRows k a)) = _
  rw [routingFirstMatch_permutationRows, routingFirstMatch_permutationRows]
  rfl

/-- The address of the word obtained by flipping the last coordinate of the word at
address `i`. -/
def routingFlipLastIndex {k : ℕ} [NeZero k] (i : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨wnum (flipCoord (lastBit : Fin k) (wordOfNat k i.val)),
    wnum_lt_two_pow _⟩

theorem routingFlipLastIndex_involutive {k : ℕ} [NeZero k] :
    Function.Involutive (routingFlipLastIndex (k := k)) := by
  intro i
  apply Fin.ext
  simp only [routingFlipLastIndex, Fin.val_mk]
  rw [wordOfNat_wnum, flipCoord_involutive, wnum_wordOfNat i.isLt]

/-- `routingFlipLastIndex` as an involutive permutation of the addresses. -/
def routingFlipLastPerm {k : ℕ} [NeZero k] : Equiv.Perm (Fin (2 ^ k)) :=
  Function.Involutive.toPerm (routingFlipLastIndex (k := k))
    routingFlipLastIndex_involutive

theorem routingAddressWord_flipLastIndex {k : ℕ} [NeZero k] (i : Fin (2 ^ k)) :
    routingAddressWord k (routingFlipLastIndex i) =
      List.ofFn (flipCoord (lastBit : Fin k) (wordOfNat k i.val)) := by
  simp [routingAddressWord, routingFlipLastIndex, wordOfNat_wnum]

/-- The address of the word obtained by flipping the first coordinate of the word at
address `i`. -/
def routingFlipFirstIndex {k : ℕ} [NeZero k] (i : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨wnum (flipCoord (firstBit : Fin k) (wordOfNat k i.val)),
    wnum_lt_two_pow _⟩

theorem routingFlipFirstIndex_involutive {k : ℕ} [NeZero k] :
    Function.Involutive (routingFlipFirstIndex (k := k)) := by
  intro i
  apply Fin.ext
  simp only [routingFlipFirstIndex, Fin.val_mk]
  rw [wordOfNat_wnum, flipCoord_involutive, wnum_wordOfNat i.isLt]

/-- `routingFlipFirstIndex` as an involutive permutation of the addresses. -/
def routingFlipFirstPerm {k : ℕ} [NeZero k] : Equiv.Perm (Fin (2 ^ k)) :=
  Function.Involutive.toPerm (routingFlipFirstIndex (k := k))
    routingFlipFirstIndex_involutive

theorem routingAddressWord_flipFirstIndex {k : ℕ} [NeZero k] (i : Fin (2 ^ k)) :
    routingAddressWord k (routingFlipFirstIndex i) =
      List.ofFn (flipCoord (firstBit : Fin k) (wordOfNat k i.val)) := by
  simp [routingAddressWord, routingFlipFirstIndex, wordOfNat_wnum]

/-- The matching α of the forward window `g`: `i ↦ g⁻¹ (flipLast (g i))`, which pairs the two
addresses whose window values differ exactly in the last coordinate. -/
def routingAlphaPermutation {k : ℕ} [NeZero k]
    (g : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ k)) :=
  g⁻¹ * routingFlipLastPerm * g

/-- The matching β of the backward window `g`: `i ↦ g⁻¹ (flipFirst (g i))`, which pairs the
two addresses whose window values differ exactly in the first coordinate. -/
def routingBetaPermutation {k : ℕ} [NeZero k]
    (g : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ k)) :=
  g⁻¹ * routingFlipFirstPerm * g

theorem routingAlphaPermutation_involutive {k : ℕ} [NeZero k]
    (g : Equiv.Perm (Fin (2 ^ k))) :
    Function.Involutive (routingAlphaPermutation g) := by
  intro i
  simp only [routingAlphaPermutation, Equiv.Perm.mul_apply]
  change g.symm (routingFlipLastPerm (g (g.symm (routingFlipLastPerm (g i))))) = i
  rw [Equiv.apply_symm_apply]
  change g.symm (routingFlipLastIndex (routingFlipLastIndex (g i))) = i
  rw [routingFlipLastIndex_involutive, Equiv.symm_apply_apply]

theorem routingBetaPermutation_involutive {k : ℕ} [NeZero k]
    (g : Equiv.Perm (Fin (2 ^ k))) :
    Function.Involutive (routingBetaPermutation g) := by
  intro i
  simp only [routingBetaPermutation, Equiv.Perm.mul_apply]
  change g.symm (routingFlipFirstPerm (g (g.symm (routingFlipFirstPerm (g i))))) = i
  rw [Equiv.apply_symm_apply]
  change g.symm (routingFlipFirstIndex (routingFlipFirstIndex (g i))) = i
  rw [routingFlipFirstIndex_involutive, Equiv.symm_apply_apply]

theorem routingAddressEquiv_flipLast {k : ℕ} [NeZero k]
    (x : Fin k → Bool) :
    routingAddressEquiv k (flipCoord (lastBit : Fin k) x) =
      routingFlipLastPerm (routingAddressEquiv k x) := by
  apply Fin.ext
  change wnum (flipCoord (lastBit : Fin k) x) =
    wnum (flipCoord (lastBit : Fin k) (wordOfNat k (wnum x)))
  rw [wordOfNat_wnum]

theorem routingAddressEquiv_flipFirst {k : ℕ} [NeZero k]
    (x : Fin k → Bool) :
    routingAddressEquiv k (flipCoord (firstBit : Fin k) x) =
      routingFlipFirstPerm (routingAddressEquiv k x) := by
  apply Fin.ext
  change wnum (flipCoord (firstBit : Fin k) x) =
    wnum (flipCoord (firstBit : Fin k) (wordOfNat k (wnum x)))
  rw [wordOfNat_wnum]

theorem routingToggleFirst_ofFn {k : ℕ} [NeZero k] (w : Fin k → Bool) :
    routingToggleFirst (List.ofFn w) = List.ofFn (flipCoord (firstBit : Fin k) w) := by
  cases k with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    simp [routingToggleFirst, List.ofFn_succ, flipCoord, firstBit, Fin.succ_ne_zero]

theorem routingToggleLast_ofFn {k : ℕ} [NeZero k] (w : Fin k → Bool) :
    routingToggleLast (List.ofFn w) = List.ofFn (flipCoord (lastBit : Fin k) w) := by
  cases k with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    have hrev : (List.ofFn w).reverse =
        w (Fin.last n) :: (List.ofFn fun i : Fin n => w i.castSucc).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
      rfl
    rw [routingToggleLast, hrev, routingToggleFirst, List.headD_cons, List.drop_succ_cons,
      List.drop_zero, List.reverse_cons, List.reverse_reverse]
    rw [List.ofFn_succ', List.concat_eq_append]
    congr 1
    · apply congrArg List.ofFn
      funext i
      have hi : i.castSucc ≠ (lastBit : Fin (n + 1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp [lastBit] at hv
        omega
      simp [flipCoord, hi]
    · have hl : (lastBit : Fin (n + 1)) = Fin.last n := by apply Fin.ext; simp [lastBit]
      simp [flipCoord, hl]

theorem routingFrontierPermutations_canonical {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) :
    routingFrontierPermutations (routingPermutationRows k g) (routingPermutationRows k h) =
      (routingPermutationRows k (routingAlphaPermutation g),
        routingPermutationRows k (routingBetaPermutation h),
        routingPermutationRows k (routingAlphaPermutation g * routingBetaPermutation h)) := by
  have ha : routingConjugate routingToggleLast (routingPermutationRows k g) =
      routingPermutationRows k (routingAlphaPermutation g) :=
    routingConjugate_permutationRows k _ routingFlipLastPerm g fun i => by
      rw [show routingFlipLastPerm i = routingFlipLastIndex i from rfl,
        routingAddressWord_flipLastIndex]
      exact routingToggleLast_ofFn _
  have hb : routingConjugate routingToggleFirst (routingPermutationRows k h) =
      routingPermutationRows k (routingBetaPermutation h) :=
    routingConjugate_permutationRows k _ routingFlipFirstPerm h fun i => by
      rw [show routingFlipFirstPerm i = routingFlipFirstIndex i from rfl,
        routingAddressWord_flipFirstIndex]
      exact routingToggleFirst_ofFn _
  have inv_eq {a : Equiv.Perm (Fin (2 ^ k))} (hi : Function.Involutive a) : a⁻¹ = a :=
    Equiv.ext fun i => a.symm_apply_eq.mpr (hi i).symm
  simp only [routingFrontierPermutations, ha, hb, routingGamma_permutationRows,
    inv_eq (routingAlphaPermutation_involutive g), inv_eq (routingBetaPermutation_involutive h)]

theorem routingAddressEquiv_permCongr_cube {k : ℕ}
    (g : Equiv.Perm (Fin (2 ^ k))) :
    (routingAddressEquiv k).permCongr (routingCubePermutation g) = g := by
  ext i
  simp [routingCubePermutation]

theorem routingCubePermutation_mul {k : ℕ}
    (g h : Equiv.Perm (Fin (2 ^ k))) :
    routingCubePermutation (g * h) =
      routingCubePermutation g * routingCubePermutation h := by
  ext x
  simp [routingCubePermutation, Equiv.Perm.mul_apply]

theorem routingWindowMatching_last {k : ℕ} [NeZero k]
    (g : Equiv.Perm (Fin (2 ^ k))) :
    windowMatching (lastBit : Fin k) (routingCubePermutation g).bijective =
      routingCubePermutation (routingAlphaPermutation g) := by
  let e := routingAddressEquiv k
  have hP (y : Fin k → Bool) : e (routingCubePermutation g y) = g (e y) :=
    routingCubePermutation_address g y
  have hcoord (y : Fin k → Bool) :
      e (flipCoord (lastBit : Fin k) y) = routingFlipLastPerm (e y) :=
    routingAddressEquiv_flipLast y
  apply Equiv.ext
  intro x
  apply e.injective
  have hp := apply_windowMatching (lastBit : Fin k)
    (routingCubePermutation g).bijective x
  have heq := congrArg e hp
  rw [hP, hcoord, hP] at heq
  apply g.injective
  have hPA (y : Fin k → Bool) :
      e (routingCubePermutation (routingAlphaPermutation g) y) =
        (routingAlphaPermutation g) (e y) :=
    routingCubePermutation_address _ y
  have htarget :
      g (e (routingCubePermutation (routingAlphaPermutation g) x)) =
        routingFlipLastPerm (g (e x)) := by
    rw [hPA]
    simp [routingAlphaPermutation, Equiv.Perm.mul_apply]
  exact heq.trans htarget.symm

theorem routingWindowMatching_first {k : ℕ} [NeZero k]
    (g : Equiv.Perm (Fin (2 ^ k))) :
    windowMatching (firstBit : Fin k) (routingCubePermutation g).bijective =
      routingCubePermutation (routingBetaPermutation g) := by
  let e := routingAddressEquiv k
  have hP (y : Fin k → Bool) : e (routingCubePermutation g y) = g (e y) :=
    routingCubePermutation_address g y
  have hcoord (y : Fin k → Bool) :
      e (flipCoord (firstBit : Fin k) y) = routingFlipFirstPerm (e y) :=
    routingAddressEquiv_flipFirst y
  apply Equiv.ext
  intro x
  apply e.injective
  have hp := apply_windowMatching (firstBit : Fin k)
    (routingCubePermutation g).bijective x
  have heq := congrArg e hp
  rw [hP, hcoord, hP] at heq
  apply g.injective
  have hPB (y : Fin k → Bool) :
      e (routingCubePermutation (routingBetaPermutation g) y) =
        (routingBetaPermutation g) (e y) :=
    routingCubePermutation_address _ y
  have htarget :
      g (e (routingCubePermutation (routingBetaPermutation g) x)) =
        routingFlipFirstPerm (g (e x)) := by
    rw [hPB]
    simp [routingBetaPermutation, Equiv.Perm.mul_apply]
  exact heq.trans htarget.symm

/-- Canonical permutation windows and their stored columns as a `tableStep`
input. -/
def routingPermutationState {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) (history : List (List Bool)) :
    TabulatedLTState (k := k) where
  fwd := tableWindow (routingCubePermutation g)
  fwd_length := tableWindow_length _
  bwd := tableWindow (routingCubePermutation h)
  bwd_length := tableWindow_length _
  columns := history
  hfwd := by
    have heq : tableWordAt (tableWindow (routingCubePermutation g))
        (tableWindow_length _) = routingCubePermutation g := by
      funext x
      exact tableWindow_at _ x
    rw [heq]
    exact (routingCubePermutation g).bijective
  hbwd := by
    have heq : tableWordAt (tableWindow (routingCubePermutation h))
        (tableWindow_length _) = routingCubePermutation h := by
      funext x
      exact tableWindow_at _ x
    rw [heq]
    exact (routingCubePermutation h).bijective

theorem routingCommonColumn_ext {k : ℕ} [NeZero k]
    {P P' Q Q' : (Fin k → Bool) → (Fin k → Bool)}
    (hPfun : P = P') (hQfun : Q = Q')
    (hP : Function.Bijective P) (hQ : Function.Bijective Q)
    (hP' : Function.Bijective P') (hQ' : Function.Bijective Q') :
    commonColumn hP hQ = commonColumn hP' hQ' := by
  cases hPfun
  cases hQfun
  rfl

theorem routingPermutationState_tableStep_fwd {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) (history : List (List Bool)) :
    tableStepForward (routingPermutationState g h history) =
      tableWindow (routingStageForwardCube g h) := by
  let s := routingPermutationState g h history
  have hlookup : tableWordAt s.fwd s.fwd_length = routingCubePermutation g := by
    funext x
    exact tableWindow_at _ x
  have hcolumn : tableStepColumn s = commonColumn
      (routingCubePermutation g).bijective (routingCubePermutation h).bijective := by
    have hlookup' : tableWordAt s.bwd s.bwd_length = routingCubePermutation h := by
      funext x
      exact tableWindow_at _ x
    exact routingCommonColumn_ext hlookup hlookup' s.hfwd s.hbwd
      (routingCubePermutation g).bijective (routingCubePermutation h).bijective
  apply congrArg tableWindow
  funext x
  change stepWord (tableWordAt s.fwd s.fwd_length x) (tableStepColumn s x) =
    stepWord (routingCubePermutation g x)
      (commonColumn (routingCubePermutation g).bijective
        (routingCubePermutation h).bijective x)
  rw [hlookup, hcolumn]

theorem routingPermutationState_tableStep_bwd {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) (history : List (List Bool)) :
    tableStepBackward (routingPermutationState g h history) =
      tableWindow (routingStageBackwardCube g h) := by
  let s := routingPermutationState g h history
  have hlookup : tableWordAt s.bwd s.bwd_length = routingCubePermutation h := by
    funext x
    exact tableWindow_at _ x
  have hcolumn : tableStepColumn s = commonColumn
      (routingCubePermutation g).bijective (routingCubePermutation h).bijective := by
    have hlookup' : tableWordAt s.fwd s.fwd_length = routingCubePermutation g := by
      funext x
      exact tableWindow_at _ x
    exact routingCommonColumn_ext hlookup' hlookup s.hfwd s.hbwd
      (routingCubePermutation g).bijective (routingCubePermutation h).bijective
  apply congrArg tableWindow
  funext x
  change unstepWord (tableWordAt s.bwd s.bwd_length x) (tableStepColumn s x) =
    unstepWord (routingCubePermutation h x)
      (commonColumn (routingCubePermutation g).bijective
        (routingCubePermutation h).bijective x)
  rw [hlookup, hcolumn]

theorem routingPermutationState_tableStep_columns {k : ℕ} [NeZero k]
    (g h : Equiv.Perm (Fin (2 ^ k))) (history : List (List Bool)) :
    tableStepColumns (routingPermutationState g h history) =
      history ++ [tableBoolWindow (commonColumn
        (routingCubePermutation g).bijective (routingCubePermutation h).bijective)] := by
  let s := routingPermutationState g h history
  change s.columns ++ [tableBoolWindow (tableStepColumn s)] = _
  rw [show s.columns = history from rfl]
  have hlookupF : tableWordAt s.fwd s.fwd_length = routingCubePermutation g := by
    funext y
    exact tableWindow_at _ y
  have hlookupB : tableWordAt s.bwd s.bwd_length = routingCubePermutation h := by
    funext y
    exact tableWindow_at _ y
  apply congrArg (fun xs : List Bool => history ++ [xs])
  apply congrArg tableBoolWindow
  exact routingCommonColumn_ext hlookupF hlookupB s.hfwd s.hbwd
    (routingCubePermutation g).bijective (routingCubePermutation h).bijective

end PCP.BenSassonSudan
