import PCP.GoldreichSudan.Theorem57.StageTwoRate

/-!
# The binary family of Theorem 5.2 of BSVW

Theorem 5.2 of Ben-Sasson, Sudan, Vadhan and Wigderson (BSVW) gives binary locally testable codes
of block length `k · 2^(Õ(√(log k)))`. This module builds the finite family by composing the
augmented outer tester of the BSVW Lemma 5.1 code with the binary Stage-2 inner verifier of the
proof of Theorem 5.7 of Goldreich–Sudan, using Proposition 5.3 of Goldreich–Sudan and the
balancing by data replicas of its footnote 13. The soundness of the resulting 25-query tester
has no additive error term; the rate estimate is in `PCP.GoldreichSudan.BSVW.Theorem52Rate`.
-/

namespace PCP.GoldreichSudan
section

open PCP.BSVW03

noncomputable section

/-- Uniform Stage-2 resources: fixed constants `δ, γ > 0`, `γ ≤ 1`, and an exponent `A` such
that for every width `ell ≥ 2` some 25-query linear inner verifier with these constants has
encoding length, proof length and randomness at most `ell ^ A`. -/
private abbrev stageTwoUniformStatement :=
  ∃ δ γ : ℝ, ∃ A : ℕ, 0 < δ ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∀ ell : ℕ, 2 ≤ ell →
      ∃ ell₁ : ℕ, ∃ V : LinearInnerVerifier (ZMod 2) 2 ell 25 1 δ γ,
        2 ≤ ell₁ ∧ V.n ≤ ell ^ A ∧ V.N ≤ ell ^ A ∧
          Fintype.card V.Rand ≤ ell ^ A

private theorem stageTwoUniformExists : stageTwoUniformStatement :=
  stageTwo_uniform_polynomial_resources

/-- The fixed Stage-2 distance `δ` used throughout the binary family. -/
def bsvwBinaryDelta : ℝ := Classical.choose stageTwoUniformExists

/-- The fixed Stage-2 soundness `γ` used throughout the binary family. -/
def bsvwBinaryGamma : ℝ :=
  Classical.choose (Classical.choose_spec stageTwoUniformExists)

/-- One uniform polynomial exponent for all selected Stage-2 resources. -/
def bsvwBinaryResourceExponent : ℕ :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec stageTwoUniformExists))

theorem bsvwBinaryParameters_spec :
    0 < bsvwBinaryDelta ∧ 0 < bsvwBinaryGamma ∧ bsvwBinaryGamma ≤ 1 ∧
      ∀ ell : ℕ, 2 ≤ ell →
        ∃ ell₁ : ℕ,
          ∃ V : LinearInnerVerifier (ZMod 2) 2 ell 25 1
              bsvwBinaryDelta bsvwBinaryGamma,
            2 ≤ ell₁ ∧ V.n ≤ ell ^ bsvwBinaryResourceExponent ∧
              V.N ≤ ell ^ bsvwBinaryResourceExponent ∧
                Fintype.card V.Rand ≤ ell ^ bsvwBinaryResourceExponent := by
  exact Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec stageTwoUniformExists))

private theorem hSix : 6 ≤ (6 : ℕ) := le_rfl

/-- The number of bits in one symbol of the selected outer code. -/
abbrev bsvwBinaryAlphabetBits (k : ℕ) : ℕ :=
  (bsvwDegree (bsvwSelectedIndex 6 hSix k + 1) + 1) *
    bsvwFieldExponent 6 (bsvwSelectedIndex 6 hSix k + 1)

/-- Every selected BSVW outer symbol has at least two binary coordinates, so Stage 2 applies. -/
theorem bsvwFamilyAlphabetBits_two_le (k : ℕ) :
    2 ≤ bsvwBinaryAlphabetBits k := by
  let n := bsvwSelectedIndex 6 hSix k
  have hn : 1 ≤ n := (bsvwConstructionThreshold_one_le 6 hSix).trans
    (Nat.le_add_right (bsvwConstructionThreshold 6 hSix) (bsvwTailIndex 6 hSix k))
  have ha : 1 ≤ n + 1 := by omega
  have hr : 1 ≤ bsvwFieldExponent 6 (n + 1) :=
    Nat.one_le_iff_ne_zero.mpr (bsvw_fieldExponent_ne_zero hSix ha)
  have hd : 1 ≤ bsvwDegree (n + 1) := by
    dsimp [bsvwDegree]
    exact Nat.one_le_pow _ _ (by omega)
  change 2 ≤ (bsvwDegree (n + 1) + 1) * bsvwFieldExponent 6 (n + 1)
  calc
    2 ≤ bsvwDegree (n + 1) + 1 := by omega
    _ = (bsvwDegree (n + 1) + 1) * 1 := by simp
    _ ≤ (bsvwDegree (n + 1) + 1) * bsvwFieldExponent 6 (n + 1) :=
      Nat.mul_le_mul_left _ hr

/-- The Stage-2 intermediate width selected at an outer message length. -/
def bsvwBinaryInnerWidth (k : ℕ) : ℕ :=
  Classical.choose (bsvwBinaryParameters_spec.2.2.2
    (bsvwBinaryAlphabetBits k) (bsvwFamilyAlphabetBits_two_le k))

/-- The Stage-2 verifier selected at an outer message length. -/
def bsvwBinaryInnerVerifier (k : ℕ) :
    LinearInnerVerifier (ZMod 2) 2 (bsvwBinaryAlphabetBits k) 25 1
      bsvwBinaryDelta bsvwBinaryGamma :=
  Classical.choose (Classical.choose_spec (bsvwBinaryParameters_spec.2.2.2
    (bsvwBinaryAlphabetBits k) (bsvwFamilyAlphabetBits_two_le k)))

theorem bsvwBinaryInnerVerifier_spec (k : ℕ) :
    2 ≤ bsvwBinaryInnerWidth k ∧
      (bsvwBinaryInnerVerifier k).n ≤
        (bsvwBinaryAlphabetBits k) ^ bsvwBinaryResourceExponent ∧
      (bsvwBinaryInnerVerifier k).N ≤
        (bsvwBinaryAlphabetBits k) ^ bsvwBinaryResourceExponent ∧
      Fintype.card (bsvwBinaryInnerVerifier k).Rand ≤
        (bsvwBinaryAlphabetBits k) ^ bsvwBinaryResourceExponent := by
  exact Classical.choose_spec (Classical.choose_spec (bsvwBinaryParameters_spec.2.2.2
    (bsvwBinaryAlphabetBits k) (bsvwFamilyAlphabetBits_two_le k)))

/-- The BSVW Lemma 5.1 construction selected at message length `k` (with `C = 6`). -/
abbrev BSVWBinaryConstruction (k : ℕ) := bsvwSelectedConstruction 6 hSix k

local instance selectedExtFieldFintype (k : ℕ) :
    Fintype (BSVWBinaryConstruction k).ExtField := Fintype.ofFinite _

local instance selectedExtFieldDecidableEq (k : ℕ) :
    DecidableEq (BSVWBinaryConstruction k).ExtField := Classical.decEq _

local instance selectedOuterCarrierNonempty (k : ℕ) : Nonempty
    (BSVWAugmentedCarrier (BSVWBinaryConstruction k).ExtField
      (BSVWBinaryConstruction k).Y (bsvwSelectedIndex 6 hSix k)
      (BSVWBinaryConstruction k).pivot) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (BSVWBinaryConstruction k).Y)
  exact ⟨Sum.inl ⟨y, ⟨0, by simp⟩⟩⟩

/-- The block length of the selected outer code (the size of its augmented line carrier). -/
abbrev bsvwBinaryOuterLength (k : ℕ) :=
  Fintype.card (BSVWAugmentedCarrier (BSVWBinaryConstruction k).ExtField
    (BSVWBinaryConstruction k).Y (bsvwSelectedIndex 6 hSix k)
    (BSVWBinaryConstruction k).pivot)

local instance selectedOuterIndexNonempty (k : ℕ) :
    Nonempty (Fin (bsvwBinaryOuterLength k)) :=
  ⟨⟨0, Fintype.card_pos⟩⟩

/-- The randomness type of the selected augmented outer tester. -/
abbrev BSVWBinaryOuterRand (k : ℕ) :=
  BSVWAugmentedRand (BSVWBinaryConstruction k).ExtField
    (BSVWBinaryConstruction k).Y (bsvwSelectedIndex 6 hSix k)

/-- Footnote 13's number of complete data replicas. -/
def bsvwBinaryReplicas (k : ℕ) : ℕ :=
  let V := bsvwBinaryInnerVerifier k
  Prop53.balanceReplicas (bsvwBinaryOuterLength k * V.n)
    (Fintype.card (BSVWBinaryOuterRand k) * V.N)

local instance selectedReplicaNonempty (k : ℕ) :
    Nonempty (Fin (bsvwBinaryReplicas k)) :=
  ⟨⟨0, Prop53.balanceReplicas_pos _ _⟩⟩

/-- The block length of the balanced composed code: replicated encoded data followed by the
inner proofs. -/
abbrev bsvwBinaryBlockLength (k : ℕ) : ℕ :=
  let V := bsvwBinaryInnerVerifier k
  bsvwBinaryReplicas k * (bsvwBinaryOuterLength k * V.n) +
    Fintype.card (BSVWBinaryOuterRand k) * V.N

/-- The balanced Proposition 5.3 block code at message length `k`: the outer code composed with
the selected inner verifier, with `bsvwBinaryReplicas k` copies of the encoded data. -/
def bsvwBinaryBalancedCode (k : ℕ) :=
  let D := BSVWBinaryConstruction k
  let V := bsvwBinaryInnerVerifier k
  Prop53.balancedComposedBlockCode (D.binaryCode hSix) (D.binaryTester hSix) V
    (bsvwBinaryReplicas k)

private theorem bsvwBinaryOuterCode_linear (k : ℕ) :
    BlockCode.IsBlockLinearCode ((BSVWBinaryConstruction k).binaryCode hSix) := by
  exact binaryBlockCode_isBlockLinearCode ((BSVWBinaryConstruction k).basis hSix)
    (BSVWBinaryConstruction k).fieldCode
    (bsvwAugmentedBlockCode_isBlockLinearCode
      (BSVWBinaryConstruction k).direction (BSVWBinaryConstruction k).pivot)

theorem bsvwBinaryBalancedCode_linear (k : ℕ) :
    BlockCode.IsBlockLinearCode (bsvwBinaryBalancedCode k) := by
  exact Prop53.balancedComposedBlockCode_isBlockLinearCode
    ((BSVWBinaryConstruction k).binaryCode hSix)
    ((BSVWBinaryConstruction k).binaryTester hSix)
    (bsvwBinaryInnerVerifier k) (bsvwBinaryReplicas k)
    (bsvwBinaryOuterCode_linear k)
    ((BSVWBinaryConstruction k).binaryTester_perfectCompleteness hSix)

/-- The selected balanced encoder, transported to the requested achieved message length. -/
def bsvwBinaryEncode (k : ℕ) :
    (Fin k → ZMod 2) →ₗ[ZMod 2]
      (Fin (bsvwBinaryBlockLength k) → (Fin 1 → ZMod 2)) := by
  classical
  by_cases hk : k ∈ Set.range (bsvwTailMessage 6 hSix)
  · have heq := bsvwTailIndex_spec hSix hk
    unfold bsvwTailMessage at heq
    change bsvwMessageBits 6 (bsvwSelectedIndex 6 hSix k + 1) = k at heq
    exact (BSVWConstruction.linearMapOfBlockCode (bsvwBinaryBalancedCode k)
      (bsvwBinaryBalancedCode_linear k)).comp (finCastLinearMap heq)
  · exact 0

theorem bsvwBinaryEncode_range_eq {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 hSix)) :
    Set.range (bsvwBinaryEncode k) = (bsvwBinaryBalancedCode k).codewords := by
  classical
  have heq := bsvwTailIndex_spec hSix hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits 6 (bsvwSelectedIndex 6 hSix k + 1) = k at heq
  have hencode : bsvwBinaryEncode k =
      (BSVWConstruction.linearMapOfBlockCode (bsvwBinaryBalancedCode k)
        (bsvwBinaryBalancedCode_linear k)).comp (finCastLinearMap heq) := by
    simp only [bsvwBinaryEncode, hk, dite_true]
    congr 1
  rw [hencode]
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨finCastLinearMap heq x, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := finCastLinearMap_surjective heq z
    exact ⟨x, rfl⟩

private theorem bsvwBinaryDataLength_pos (k : ℕ) :
    0 < bsvwBinaryOuterLength k * (bsvwBinaryInnerVerifier k).n := by
  apply Nat.mul_pos
  · exact Fintype.card_pos
  · exact (bsvwBinaryInnerVerifier k).n_pos

private theorem bsvwBinaryBalance (k : ℕ) :
    Fintype.card (BSVWBinaryOuterRand k) * (bsvwBinaryInnerVerifier k).N ≤
      bsvwBinaryReplicas k *
        (bsvwBinaryOuterLength k * (bsvwBinaryInnerVerifier k).n) := by
  exact Prop53.proofLength_le_balanceReplicas_mul (bsvwBinaryDataLength_pos k) _

private theorem bsvwBinaryRelativeDistance {k : ℕ}
    {x y : Fin (bsvwMessageBits 6 (bsvwSelectedIndex 6 hSix k + 1)) → ZMod 2}
    (hxy : x ≠ y) :
    bsvwBinaryDelta / 4 ≤ PCP.RobustLTC.relativeDistance
      ((bsvwBinaryBalancedCode k).encode x) ((bsvwBinaryBalancedCode k).encode y) := by
  have houter := (BSVWBinaryConstruction k).binaryCode_relativeDistance_ge hSix x y hxy
  have hbalanced := Prop53.balancedEncode_relativeDistance_ge
    ((BSVWBinaryConstruction k).binaryCode hSix)
    ((BSVWBinaryConstruction k).binaryTester hSix)
    (bsvwBinaryInnerVerifier k) (bsvwBinaryReplicas k)
    (Prop53.balanceReplicas_pos _ _)
    (Fintype.card_pos)
    (bsvwBinaryBalance k) (by norm_num : (0 : ℝ) ≤ 1 / 2) houter
  change bsvwBinaryDelta / 4 ≤ PCP.RobustLTC.relativeDistance
    (Prop53.balancedEncode ((BSVWBinaryConstruction k).binaryCode hSix)
      ((BSVWBinaryConstruction k).binaryTester hSix) (bsvwBinaryInnerVerifier k)
      (bsvwBinaryReplicas k) x)
    (Prop53.balancedEncode ((BSVWBinaryConstruction k).binaryCode hSix)
      ((BSVWBinaryConstruction k).binaryTester hSix) (bsvwBinaryInnerVerifier k)
      (bsvwBinaryReplicas k) y)
  convert hbalanced using 1 <;> ring

theorem bsvwBinaryEncode_injective {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 hSix)) :
    Function.Injective (bsvwBinaryEncode k) := by
  classical
  have heq := bsvwTailIndex_spec hSix hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits 6 (bsvwSelectedIndex 6 hSix k + 1) = k at heq
  have hencode : bsvwBinaryEncode k =
      (BSVWConstruction.linearMapOfBlockCode (bsvwBinaryBalancedCode k)
        (bsvwBinaryBalancedCode_linear k)).comp (finCastLinearMap heq) := by
    simp only [bsvwBinaryEncode, hk, dite_true]
    congr 1
  rw [hencode]
  intro x y hxy
  apply finCastLinearMap_injective heq
  by_contra hne
  have hdist := bsvwBinaryRelativeDistance (k := k) hne
  have hcodeEq := hxy
  change (bsvwBinaryBalancedCode k).encode (finCastLinearMap heq x) =
    (bsvwBinaryBalancedCode k).encode (finCastLinearMap heq y) at hcodeEq
  rw [hcodeEq] at hdist
  simp [PCP.RobustLTC.relativeDistance] at hdist
  linarith [bsvwBinaryParameters_spec.1]

/-- The randomness type of the balanced composed tester. -/
abbrev BSVWBinaryRand (k : ℕ) :=
  Prop53.BalancedRand (bsvwBinaryInnerVerifier k) (bsvwBinaryReplicas k)
    (bsvwBinaryOuterLength k) (BSVWBinaryOuterRand k)

local instance selectedBalancedRandNonempty (k : ℕ) : Nonempty (BSVWBinaryRand k) := by
  let V := bsvwBinaryInnerVerifier k
  let j : Fin (bsvwBinaryReplicas k) := ⟨0, Prop53.balanceReplicas_pos _ _⟩
  let z : Fin (bsvwBinaryOuterLength k) × Fin V.n :=
    (⟨0, Fintype.card_pos⟩, ⟨0, V.n_pos⟩)
  obtain ⟨omega⟩ := (inferInstance : Nonempty (BSVWBinaryOuterRand k))
  obtain ⟨R⟩ := (inferInstance : Nonempty V.Rand)
  exact ⟨(false, (z, j, j), (j, omega, R))⟩

/-- The balanced composed tester at message length `k`. -/
def bsvwBinaryTester (k : ℕ) :=
  let t₁ : Fin 25 := ⟨0, by omega⟩
  let t₂ : Fin 25 := ⟨1, by omega⟩
  Prop53.balancedTester ((BSVWBinaryConstruction k).binaryTester hSix)
    (bsvwBinaryInnerVerifier k) (bsvwBinaryReplicas k) t₁ t₂

/-- Number of random tapes of the balanced tester. -/
abbrev bsvwBinaryNumCoins (k : ℕ) : ℕ := Fintype.card (BSVWBinaryRand k)

/-- The query map of the balanced tester, with its random tapes enumerated by `Fin`. -/
def bsvwBinaryQuery (k : ℕ) :
    Fin (bsvwBinaryNumCoins k) → Fin 25 → Fin (bsvwBinaryBlockLength k) :=
  finQuery (bsvwBinaryTester k) (Fintype.equivFin (BSVWBinaryRand k))

/-- The acceptance predicate of the balanced tester on each enumerated random tape. -/
def bsvwBinaryAccept (k : ℕ) :
    Fin (bsvwBinaryNumCoins k) →
      Set (PCP.RobustLTC.Word (Fin 25) (Fin 1 → ZMod 2)) :=
  finAccept (bsvwBinaryTester k) (Fintype.equivFin (BSVWBinaryRand k))

theorem bsvwBinaryNumCoins_pos (k : ℕ) : 0 < bsvwBinaryNumCoins k := by
  unfold bsvwBinaryNumCoins
  exact Fintype.card_pos

set_option maxHeartbeats 2000000 in
/-- Perfect completeness: every codeword is accepted on every random tape. -/
theorem bsvwBinary_completeness {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 hSix))
    (x : Fin k → ZMod 2) (Rd : Fin (bsvwBinaryNumCoins k)) :
    localView (bsvwBinaryQuery k Rd) (bsvwBinaryEncode k x) ∈
      bsvwBinaryAccept k Rd := by
  let e := Fintype.equivFin (BSVWBinaryRand k)
  apply (finAccept_localView_mem_iff (bsvwBinaryTester k) e Rd _).2
  have hmem : bsvwBinaryEncode k x ∈ (bsvwBinaryBalancedCode k).codewords := by
    rw [← bsvwBinaryEncode_range_eq hk]
    exact ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hmem
  rw [← hz]
  have houter : ∀ omega,
      ((BSVWBinaryConstruction k).binaryTester hSix).accepts
        (((BSVWBinaryConstruction k).binaryCode hSix).encode z) omega := by
    intro omega
    exact (BSVWBinaryConstruction k).binaryTester_perfectCompleteness hSix
      (((BSVWBinaryConstruction k).binaryCode hSix).encode z) ⟨z, rfl⟩ omega
  change (Prop53.balancedTester ((BSVWBinaryConstruction k).binaryTester hSix)
      (bsvwBinaryInnerVerifier k) (bsvwBinaryReplicas k)
      (⟨0, by omega⟩ : Fin 25) (⟨1, by omega⟩ : Fin 25)).accepts
    (Prop53.balancedEncode ((BSVWBinaryConstruction k).binaryCode hSix)
      ((BSVWBinaryConstruction k).binaryTester hSix) (bsvwBinaryInnerVerifier k)
      (bsvwBinaryReplicas k) z) (e.symm Rd)
  exact Prop53.balancedTester_completeness
    ((BSVWBinaryConstruction k).binaryCode hSix)
    ((BSVWBinaryConstruction k).binaryTester hSix)
    (bsvwBinaryInnerVerifier k) (bsvwBinaryReplicas k)
    (⟨0, by omega⟩ : Fin 25) (⟨1, by omega⟩ : Fin 25) z houter (e.symm Rd)

/-- The soundness constant `γ / (4γ + 36 + 72/δ + 80 · 2^44/δ)` of the balanced binary family. -/
def bsvwBinarySoundness : ℝ :=
  bsvwBinaryGamma /
    (4 * bsvwBinaryGamma + 36 + 72 / bsvwBinaryDelta +
      80 * (2 ^ 44 : ℝ) / bsvwBinaryDelta)

theorem bsvwBinarySoundness_pos : 0 < bsvwBinarySoundness := by
  have hδ := bsvwBinaryParameters_spec.1
  have hγ := bsvwBinaryParameters_spec.2.1
  unfold bsvwBinarySoundness
  positivity

/-- Soundness: the rejection probability is at least `bsvwBinarySoundness` times the distance
of the word to the code. -/
theorem bsvwBinary_soundness {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 hSix))
    (w : Fin (bsvwBinaryBlockLength k) → (Fin 1 → ZMod 2)) :
    bsvwBinarySoundness *
        PCP.RobustLTC.distanceToCode (Set.range (bsvwBinaryEncode k)) w ≤
      rejectionProb (bsvwBinaryQuery k) (bsvwBinaryAccept k) w := by
  let e := Fintype.equivFin (BSVWBinaryRand k)
  have hfar := BSVWConstruction.balancedTester_rejectsFar hSix
    (BSVWBinaryConstruction k) (bsvwBinaryInnerVerifier k) (bsvwBinaryReplicas k)
    (Prop53.balanceReplicas_pos _ _) (⟨0, by omega⟩ : Fin 25)
    (⟨1, by omega⟩ : Fin 25) (by norm_num)
  simp only [sub_zero] at hfar
  have hrange := bsvwBinaryEncode_range_eq hk
  change Set.range (bsvwBinaryEncode k) = Set.range
    (Prop53.balancedEncode ((BSVWBinaryConstruction k).binaryCode hSix)
      ((BSVWBinaryConstruction k).binaryTester hSix) (bsvwBinaryInnerVerifier k)
      (bsvwBinaryReplicas k)) at hrange
  rw [← hrange] at hfar
  change bsvwBinarySoundness *
      PCP.RobustLTC.distanceToCode (Set.range (bsvwBinaryEncode k)) w ≤
    rejectionProb (finQuery (bsvwBinaryTester k) e)
      (finAccept (bsvwBinaryTester k) e) w
  rw [finRejectionProb_eq_tester_rejProb]
  simpa [bsvwBinarySoundness, bsvwBinaryTester] using hfar w

/-- Encodings of distinct messages are at Hamming distance at least `δ/4` times the block
length. -/
theorem bsvwBinary_distance_ge {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 hSix))
    (x y : Fin k → ZMod 2) (hxy : x ≠ y) :
    (bsvwBinaryDelta / 4) * (bsvwBinaryBlockLength k : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        (bsvwBinaryEncode k x) (bsvwBinaryEncode k y) : ℝ) := by
  classical
  have heq := bsvwTailIndex_spec hSix hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits 6 (bsvwSelectedIndex 6 hSix k + 1) = k at heq
  let castMessage := finCastLinearMap (R := ZMod 2) heq
  have hxy' : castMessage x ≠ castMessage y :=
    fun h => hxy (finCastLinearMap_injective heq h)
  have hrel := bsvwBinaryRelativeDistance (k := k) hxy'
  have hencode : bsvwBinaryEncode k =
      (BSVWConstruction.linearMapOfBlockCode (bsvwBinaryBalancedCode k)
        (bsvwBinaryBalancedCode_linear k)).comp castMessage := by
    simp only [bsvwBinaryEncode, hk, dite_true]
    congr 1
  have hlength : 0 < bsvwBinaryBlockLength k := by
    unfold bsvwBinaryBlockLength
    have hrep := Prop53.balanceReplicas_pos
      (bsvwBinaryOuterLength k * (bsvwBinaryInnerVerifier k).n)
      (Fintype.card (BSVWBinaryOuterRand k) * (bsvwBinaryInnerVerifier k).N)
    have hdata := bsvwBinaryDataLength_pos k
    exact Nat.add_pos_left (Nat.mul_pos hrep hdata) _
  unfold PCP.RobustLTC.relativeDistance at hrel
  rw [Fintype.card_fin] at hrel
  change bsvwBinaryDelta / 4 ≤
    (PCP.RobustLTC.hammingDistance
      ((bsvwBinaryBalancedCode k).encode (castMessage x))
      ((bsvwBinaryBalancedCode k).encode (castMessage y)) : ℝ) /
        (bsvwBinaryBlockLength k : ℝ) at hrel
  have hrelMul := (le_div_iff₀ (by exact_mod_cast hlength :
    (0 : ℝ) < bsvwBinaryBlockLength k)).mp hrel
  rw [congrArg (fun f => f x) hencode, congrArg (fun f => f y) hencode]
  change bsvwBinaryDelta / 4 * (bsvwBinaryBlockLength k : ℝ) ≤
    (PCP.RobustLTC.hammingDistance
      ((bsvwBinaryBalancedCode k).encode (castMessage x))
      ((bsvwBinaryBalancedCode k).encode (castMessage y)) : ℝ)
  exact hrelMul

/-- The binary 25-query locally testable code family of Theorem 5.2 of BSVW, with soundness
constant `bsvwBinarySoundness` and relative distance `δ/4`; its block-length bound is proved in
`PCP.GoldreichSudan.BSVW.Theorem52Rate`. -/
def bsvwBinaryLTCFamily : LTCFamily (ZMod 2) 25 where
  Idx := Set.range (bsvwTailMessage 6 hSix)
  Idx_infinite := bsvwTailMessage_range_infinite 6 hSix
  blockLength := bsvwBinaryBlockLength
  alphabetBits := fun _ => 1
  encode := fun k => bsvwBinaryEncode k
  encode_injective _ hk := bsvwBinaryEncode_injective hk
  numCoins := bsvwBinaryNumCoins
  numCoins_pos k _ := bsvwBinaryNumCoins_pos k
  query := bsvwBinaryQuery
  accept := bsvwBinaryAccept
  completeness _ hk x Rd := bsvwBinary_completeness hk x Rd
  soundnessConst := bsvwBinarySoundness
  soundnessConst_pos := bsvwBinarySoundness_pos
  soundness _ hk w := bsvwBinary_soundness hk w
  distanceConst := bsvwBinaryDelta / 4
  distanceConst_pos := div_pos bsvwBinaryParameters_spec.1 (by norm_num)
  distance_ge _ hk x y hxy := bsvwBinary_distance_ge hk x y hxy

end

end
end PCP.GoldreichSudan
