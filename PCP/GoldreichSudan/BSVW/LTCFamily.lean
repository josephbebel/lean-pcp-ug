import PCP.GoldreichSudan.BSVW.FamilyAssembly

/-!
# The BSVW locally testable code family

This module turns the finite constructions of Lemma 5.1 of Ben-Sasson, Sudan, Vadhan and
Wigderson (BSVW) into an `LTCFamily` indexed by the infinite set of binary message lengths the
constructions achieve beyond a threshold index. Outside that index set the structure fields use
the first construction past the threshold; every property is stated only on the index set.

The block-length and alphabet bounds use the degree schedule `a^(2a)` that replaces the paper's
`d = m^m` (`PCP/BSVW03/ERRATA.md` E48).
-/

namespace PCP.GoldreichSudan
section

open PCP.BSVW03

noncomputable section

/-- Eventually the finite construction exists and its block-length and alphabet estimates hold
simultaneously at the shifted ambient index `n + 1`. -/
theorem eventually_bsvwFamilyReady (C : ℕ) (hC : 6 ≤ C) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Nonempty (BSVWConstruction C n) ∧
        1 ≤ n ∧
        (bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n ≤
          2 ^ ((27 + 2 * C) * (n + 1)) ∧
        (((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1) : ℕ) : ℝ) ≤
          Real.rpow 2
            ((4 / Real.log 2) * PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1)) *
              Real.log (PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1)) + 2)) := by
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    (eventually_bsvw_overhead_le_two_pow_linear C)
  have hoverhead : ∀ᶠ n : ℕ in Filter.atTop,
      (bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n ≤
        2 ^ ((27 + 2 * C) * (n + 1)) := by
    rw [Filter.eventually_atTop]
    exact ⟨A, fun n hn => hA (n + 1) (hn.trans (Nat.le_succ n))⟩
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (eventually_bsvw_alphabetBits C hC)
  have halphabet : ∀ᶠ n : ℕ in Filter.atTop,
      (((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1) : ℕ) : ℝ) ≤
        Real.rpow 2
          ((4 / Real.log 2) * PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1)) *
            Real.log (PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1)) + 2)) := by
    rw [Filter.eventually_atTop]
    exact ⟨B, fun n hn => hB (n + 1) (hn.trans (Nat.le_succ n))⟩
  filter_upwards [eventually_nonempty_bsvwConstruction C hC,
    Filter.eventually_ge_atTop 1, hoverhead, halphabet] with n hconstruction hn hoverhead halphabet
  exact ⟨hconstruction, hn, hoverhead, halphabet⟩

/-- A threshold beyond which the construction exists and both the block-length and alphabet
estimates hold. -/
def bsvwConstructionThreshold (C : ℕ) (hC : 6 ≤ C) : ℕ :=
  Classical.choose (Filter.eventually_atTop.mp (eventually_bsvwFamilyReady C hC))

theorem bsvwConstructionThreshold_spec (C : ℕ) (hC : 6 ≤ C)
    {n : ℕ} (hn : bsvwConstructionThreshold C hC ≤ n) :
    Nonempty (BSVWConstruction C n) :=
  (Classical.choose_spec
    (Filter.eventually_atTop.mp (eventually_bsvwFamilyReady C hC))) n hn |>.1

theorem bsvwConstructionThreshold_one_le (C : ℕ) (hC : 6 ≤ C) :
    1 ≤ bsvwConstructionThreshold C hC :=
  (Classical.choose_spec
    (Filter.eventually_atTop.mp (eventually_bsvwFamilyReady C hC)))
      (bsvwConstructionThreshold C hC) le_rfl |>.2.1

theorem bsvwConstructionThreshold_overhead {C n : ℕ} (hC : 6 ≤ C)
    (hn : bsvwConstructionThreshold C hC ≤ n) :
    (bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n ≤
      2 ^ ((27 + 2 * C) * (n + 1)) :=
  (Classical.choose_spec
    (Filter.eventually_atTop.mp (eventually_bsvwFamilyReady C hC))) n hn |>.2.2.1

theorem bsvwConstructionThreshold_alphabet {C n : ℕ} (hC : 6 ≤ C)
    (hn : bsvwConstructionThreshold C hC ≤ n) :
    (((bsvwDegree (n + 1) + 1) * bsvwFieldExponent C (n + 1) : ℕ) : ℝ) ≤
      Real.rpow 2
        ((4 / Real.log 2) * PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1)) *
          Real.log (PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1)) + 2)) :=
  (Classical.choose_spec
    (Filter.eventually_atTop.mp (eventually_bsvwFamilyReady C hC))) n hn |>.2.2.2

/-- The message length of the `t`-th construction past the threshold. -/
def bsvwTailMessage (C : ℕ) (hC : 6 ≤ C) (t : ℕ) : ℕ :=
  bsvwMessageBits C (bsvwConstructionThreshold C hC + t + 1)

/-- The tail message lengths still tend to infinity. -/
theorem tendsto_bsvwTailMessage (C : ℕ) (hC : 6 ≤ C) :
    Filter.Tendsto (bsvwTailMessage C hC) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [Filter.eventually_ge_atTop (max 2 B)] with t ht
  have ht2 : 2 ≤ bsvwConstructionThreshold C hC + t + 1 := by omega
  have hBt : B ≤ bsvwConstructionThreshold C hC + t + 1 := by omega
  exact hBt.trans (bsvwMessageBits_ge hC ht2)

/-- The message lengths used by the family form an infinite set. -/
theorem bsvwTailMessage_range_infinite (C : ℕ) (hC : 6 ≤ C) :
    (Set.range (bsvwTailMessage C hC)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  exact Filter.not_bddAbove_of_tendsto_atTop (tendsto_bsvwTailMessage C hC)

/-- For an achieved message length `k`, an index `t` with `bsvwTailMessage C hC t = k`;
`0` otherwise. -/
def bsvwTailIndex (C : ℕ) (hC : 6 ≤ C) (k : ℕ) : ℕ :=
  by
    classical
    exact if hk : k ∈ Set.range (bsvwTailMessage C hC) then Classical.choose hk else 0

theorem bsvwTailIndex_spec {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC)) :
    bsvwTailMessage C hC (bsvwTailIndex C hC k) = k := by
  classical
  unfold bsvwTailIndex
  rw [dite_eq_left hk]
  exact Classical.choose_spec hk

/-- Construction index selected for each ambient message length. -/
def bsvwSelectedIndex (C : ℕ) (hC : 6 ≤ C) (k : ℕ) : ℕ :=
  bsvwConstructionThreshold C hC + bsvwTailIndex C hC k

/-- The shared finite construction selected at a message length. -/
def bsvwSelectedConstruction (C : ℕ) (hC : 6 ≤ C) (k : ℕ) :
    BSVWConstruction C (bsvwSelectedIndex C hC k) :=
  Classical.choice (bsvwConstructionThreshold_spec C hC
    (Nat.le_add_right (bsvwConstructionThreshold C hC) (bsvwTailIndex C hC k)))

/-- Block length of the selected augmented carrier. -/
def bsvwFamilyBlockLength (C : ℕ) (hC : 6 ≤ C) (k : ℕ) : ℕ := by
  let n := bsvwSelectedIndex C hC k
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  exact Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot)

/-- Binary width of one selected augmented symbol. -/
def bsvwFamilyAlphabetBits (C : ℕ) (hC : 6 ≤ C) (k : ℕ) : ℕ :=
  (bsvwDegree (bsvwSelectedIndex C hC k + 1) + 1) *
    bsvwFieldExponent C (bsvwSelectedIndex C hC k + 1)

/-- Randomness type of the augmented tester of the selected construction. -/
abbrev BSVWFamilyRand (C : ℕ) (hC : 6 ≤ C) (k : ℕ) :=
  let n := bsvwSelectedIndex C hC k
  let D := bsvwSelectedConstruction C hC k
  BSVWAugmentedRand D.ExtField D.Y n

/-- Number of random tapes of the selected tester. -/
def bsvwFamilyNumCoins (C : ℕ) (hC : 6 ≤ C) (k : ℕ) : ℕ := by
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  exact Fintype.card (BSVWFamilyRand C hC k)

/-- Reindex a function module along an equality of finite dimensions. -/
def finCastLinearMap {R : Type*} [Semiring R] {m n : ℕ} (h : m = n) :
    (Fin n → R) →ₗ[R] (Fin m → R) where
  toFun x i := x (Fin.cast h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finCastLinearMap_injective {R : Type*} [Semiring R] {m n : ℕ} (h : m = n) :
    Function.Injective (finCastLinearMap (R := R) h) := by
  intro x y hxy
  subst n
  simpa [finCastLinearMap] using hxy

theorem finCastLinearMap_surjective {R : Type*} [Semiring R] {m n : ℕ} (h : m = n) :
    Function.Surjective (finCastLinearMap (R := R) h) := by
  subst n
  intro x
  exact ⟨x, by rfl⟩

/-- The selected binary encoder, transported to the requested achieved message length. -/
def bsvwFamilyEncode (C : ℕ) (hC : 6 ≤ C) (k : ℕ) :
    (Fin k → ZMod 2) →ₗ[ZMod 2]
      (Fin (bsvwFamilyBlockLength C hC k) →
        (Fin (bsvwFamilyAlphabetBits C hC k) → ZMod 2)) := by
  classical
  let D := bsvwSelectedConstruction C hC k
  by_cases hk : k ∈ Set.range (bsvwTailMessage C hC)
  · have heq := bsvwTailIndex_spec hC hk
    unfold bsvwTailMessage at heq
    change bsvwMessageBits C (bsvwSelectedIndex C hC k + 1) = k at heq
    exact (D.encode hC).comp (finCastLinearMap heq)
  · exact 0

/-- The query map of the selected binary tester, with its random tapes enumerated by `Fin`. -/
def bsvwFamilyQuery (C : ℕ) (hC : 6 ≤ C) (k : ℕ) :
    Fin (bsvwFamilyNumCoins C hC k) → Fin 2 →
      Fin (bsvwFamilyBlockLength C hC k) := by
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  exact finQuery (D.binaryTester hC) (Fintype.equivFin (BSVWFamilyRand C hC k))

/-- The acceptance predicate of the selected binary tester on each enumerated random tape. -/
def bsvwFamilyAccept (C : ℕ) (hC : 6 ≤ C) (k : ℕ) :
    Fin (bsvwFamilyNumCoins C hC k) →
      Set (PCP.RobustLTC.Word (Fin 2)
        (Fin (bsvwFamilyAlphabetBits C hC k) → ZMod 2)) := by
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  exact finAccept (D.binaryTester hC) (Fintype.equivFin (BSVWFamilyRand C hC k))

/-- On an achieved message length, the family encoder has exactly the selected codeword range. -/
theorem bsvwFamilyEncode_range_eq {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC)) :
    Set.range (bsvwFamilyEncode C hC k) =
      ((bsvwSelectedConstruction C hC k).binaryCode hC).codewords := by
  classical
  let D := bsvwSelectedConstruction C hC k
  have heq := bsvwTailIndex_spec hC hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits C (bsvwSelectedIndex C hC k + 1) = k at heq
  have hencode : bsvwFamilyEncode C hC k =
      (D.encode hC).comp (finCastLinearMap heq) := by
    simp only [bsvwFamilyEncode, hk, dite_true]
    congr 1
  rw [hencode]
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨finCastLinearMap heq x, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := finCastLinearMap_surjective heq z
    exact ⟨x, rfl⟩

/-- The selected family encoder is injective at every declared index. -/
theorem bsvwFamilyEncode_injective {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC)) :
    Function.Injective (bsvwFamilyEncode C hC k) := by
  classical
  let D := bsvwSelectedConstruction C hC k
  have heq := bsvwTailIndex_spec hC hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits C (bsvwSelectedIndex C hC k + 1) = k at heq
  have hencode : bsvwFamilyEncode C hC k =
      (D.encode hC).comp (finCastLinearMap heq) := by
    simp only [bsvwFamilyEncode, hk, dite_true]
    congr 1
  rw [hencode]
  exact D.encode_injective hC |>.comp (finCastLinearMap_injective heq)

/-- The selected finite randomness space is nonempty. -/
theorem bsvwFamilyNumCoins_pos {C k : ℕ} (hC : 6 ≤ C) :
    0 < bsvwFamilyNumCoins C hC k := by
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  unfold bsvwFamilyNumCoins
  exact Fintype.card_pos

/-- Perfect completeness: every codeword is accepted on every random tape. -/
theorem bsvwFamily_completeness {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC))
    (x : Fin k → ZMod 2) (Rd : Fin (bsvwFamilyNumCoins C hC k)) :
    localView (bsvwFamilyQuery C hC k Rd) (bsvwFamilyEncode C hC k x) ∈
      bsvwFamilyAccept C hC k Rd := by
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  let e := Fintype.equivFin (BSVWFamilyRand C hC k)
  change localView (finQuery (D.binaryTester hC) e Rd)
      (bsvwFamilyEncode C hC k x) ∈ finAccept (D.binaryTester hC) e Rd
  apply (finAccept_localView_mem_iff (D.binaryTester hC) e Rd _).2
  apply D.binaryTester_perfectCompleteness hC
  rw [← bsvwFamilyEncode_range_eq hC hk]
  exact ⟨x, rfl⟩

/-- Soundness: the rejection probability is at least `2^(-45)` times the distance of the word
to the code. -/
theorem bsvwFamily_soundness {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC))
    (w : Fin (bsvwFamilyBlockLength C hC k) →
      (Fin (bsvwFamilyAlphabetBits C hC k) → ZMod 2)) :
    (1 / 2 ^ 45 : ℝ) *
        PCP.RobustLTC.distanceToCode (Set.range (bsvwFamilyEncode C hC k)) w ≤
      rejectionProb (bsvwFamilyQuery C hC k) (bsvwFamilyAccept C hC k) w := by
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  let e := Fintype.equivFin (BSVWFamilyRand C hC k)
  change Fin (Fintype.card
      (BSVWAugmentedCarrier D.ExtField D.Y (bsvwSelectedIndex C hC k) D.pivot)) →
    Sym (ZMod 2) ((bsvwDegree (bsvwSelectedIndex C hC k + 1) + 1) *
      bsvwFieldExponent C (bsvwSelectedIndex C hC k + 1)) at w
  have hfar := D.binaryTester_rejectsFar hC w
  simp only [sub_zero] at hfar
  rw [← bsvwFamilyEncode_range_eq hC hk] at hfar
  change (1 / 2 ^ 45 : ℝ) *
      PCP.RobustLTC.distanceToCode (Set.range (bsvwFamilyEncode C hC k)) w ≤
    rejectionProb (finQuery (D.binaryTester hC) e) (finAccept (D.binaryTester hC) e) w
  rw [finRejectionProb_eq_tester_rejProb]
  exact hfar

/-- Encodings of distinct messages are at Hamming distance at least half the block length. -/
theorem bsvwFamily_distance_ge {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC))
    (x y : Fin k → ZMod 2) (hxy : x ≠ y) :
    (1 / 2 : ℝ) * (bsvwFamilyBlockLength C hC k : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        (bsvwFamilyEncode C hC k x) (bsvwFamilyEncode C hC k y) : ℝ) := by
  classical
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  have heq := bsvwTailIndex_spec hC hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits C (bsvwSelectedIndex C hC k + 1) = k at heq
  let castMessage := finCastLinearMap (R := ZMod 2) heq
  have hxy' : castMessage x ≠ castMessage y :=
    fun h => hxy (finCastLinearMap_injective heq h)
  have hdist := D.binaryCode_distance_ge hC (castMessage x) (castMessage y) hxy'
  have hencode : bsvwFamilyEncode C hC k =
      (D.encode hC).comp castMessage := by
    simp only [bsvwFamilyEncode, hk, dite_true]
    congr 1
  have hlength : bsvwFamilyBlockLength C hC k =
      Nat.card (BSVWAugmentedCarrier D.ExtField D.Y
        (bsvwSelectedIndex C hC k) D.pivot) := by
    simp [bsvwFamilyBlockLength, D, Nat.card_eq_fintype_card]
  have hdist' : (1 / 2 : ℝ) * (bsvwFamilyBlockLength C hC k : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        (D.encode hC (castMessage x)) (D.encode hC (castMessage y)) : ℝ) := by
    rw [hlength]
    exact hdist
  rw [congrArg (fun f => f x) hencode, congrArg (fun f => f y) hencode]
  change (1 / 2 : ℝ) * (bsvwFamilyBlockLength C hC k : ℝ) ≤
    (PCP.RobustLTC.hammingDistance
      (D.encode hC (castMessage x)) (D.encode hC (castMessage y)) : ℝ)
  exact hdist'

/-- The block length is at most `k · 2^((27 + 2C) · sqrtLog k)`, the `k · 2^(O(√(log k)))`
bound of Lemma 5.1 under the degree schedule of `PCP/BSVW03/ERRATA.md` E48. -/
theorem bsvwFamily_blockLength_le {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC)) :
    (bsvwFamilyBlockLength C hC k : ℝ) ≤
      (k : ℝ) * Real.rpow 2
        (((27 + 2 * C : ℕ) : ℝ) * PCP.BSVW03.sqrtLog k) := by
  let n := bsvwSelectedIndex C hC k
  let D := bsvwSelectedConstruction C hC k
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  have hthreshold : bsvwConstructionThreshold C hC ≤ n := by
    exact Nat.le_add_right (bsvwConstructionThreshold C hC)
      (bsvwTailIndex C hC k)
  have hn : 1 ≤ n := (bsvwConstructionThreshold_one_le C hC).trans hthreshold
  have hoverhead := bsvwConstructionThreshold_overhead hC hthreshold
  have hbound := bsvw_augmentedCarrier_blockLength_le
    hC hn D.pivot D.seed_card_le hoverhead
  have hlength : bsvwFamilyBlockLength C hC k =
      Nat.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot) := by
    simp [bsvwFamilyBlockLength, D, n, Nat.card_eq_fintype_card]
  have heq := bsvwTailIndex_spec hC hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits C (n + 1) = k at heq
  rw [hlength]
  simpa [heq] using hbound

/-- The symbol width in bits is at most `2^((4 / log 2) · s · log (s + 2))` with
`s = sqrtLog k`, that is `2^(O(√(log k) · log log k))`. -/
theorem bsvwFamily_alphabetBits_le {C k : ℕ} (hC : 6 ≤ C)
    (hk : k ∈ Set.range (bsvwTailMessage C hC)) :
    (bsvwFamilyAlphabetBits C hC k : ℝ) ≤
      Real.rpow 2
        ((4 / Real.log 2) * PCP.BSVW03.sqrtLog k *
          (Real.log (PCP.BSVW03.sqrtLog k + 2)) ^ (1 : ℕ)) := by
  let n := bsvwSelectedIndex C hC k
  have hthreshold : bsvwConstructionThreshold C hC ≤ n := by
    exact Nat.le_add_right (bsvwConstructionThreshold C hC)
      (bsvwTailIndex C hC k)
  have hbound := bsvwConstructionThreshold_alphabet hC hthreshold
  have heq := bsvwTailIndex_spec hC hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits C (n + 1) = k at heq
  simpa [bsvwFamilyAlphabetBits, n, heq] using hbound

/-- The two-query locally testable code family of Lemma 5.1 of BSVW, over symbols of
`bsvwFamilyAlphabetBits C hC k` bits, with the degree schedule of `PCP/BSVW03/ERRATA.md` E48:
soundness constant `2^(-45)` and relative distance `1/2`. -/
def bsvwLTCFamily (C : ℕ) (hC : 6 ≤ C) : LTCFamily (ZMod 2) 2 where
  Idx := Set.range (bsvwTailMessage C hC)
  Idx_infinite := bsvwTailMessage_range_infinite C hC
  blockLength := bsvwFamilyBlockLength C hC
  alphabetBits := bsvwFamilyAlphabetBits C hC
  encode := bsvwFamilyEncode C hC
  encode_injective _k hk := bsvwFamilyEncode_injective hC hk
  numCoins := bsvwFamilyNumCoins C hC
  numCoins_pos _k _hk := bsvwFamilyNumCoins_pos hC
  query := bsvwFamilyQuery C hC
  accept := bsvwFamilyAccept C hC
  completeness _k hk x Rd := bsvwFamily_completeness hC hk x Rd
  soundnessConst := 1 / 2 ^ 45
  soundnessConst_pos := by positivity
  soundness _k hk w := bsvwFamily_soundness hC hk w
  distanceConst := 1 / 2
  distanceConst_pos := by positivity
  distance_ge _k hk x y hxy := bsvwFamily_distance_ge hC hk x y hxy

end
end
end PCP.GoldreichSudan
