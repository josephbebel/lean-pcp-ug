import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.GoldreichSudan.InnerVerifier.Linear

/-!
# Binary expansion of block codes and linear testers

The last paragraph of the proof of Goldreich–Sudan Theorem 5.7 turns a code over `F = F₂^k` into a
binary code by writing every field element in a fixed `F₂`-basis of `F`. This file formalizes that
step for block codes `F^K → (F^ell)^N`: the message becomes a vector in `F₂^(K k)` and each output
block a vector in `F₂^(ell k)`, so message and blocks are expanded separately.

It proves that the expansion preserves linearity (`binaryBlockCode_isBlockLinearCode`), block
Hamming distance and distance to the code (`distanceToCode_binaryBlockCode`), and that a linear
codeword tester for the original code yields one for the binary code with the same randomness,
queries and rejection probability (`binaryLinearCodewordTester`,
`binaryLinearCodewordTester_rejectsFar`).
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]
variable {k ell K N : ℕ}

/-- Decode a flat binary vector into `n` extension-field symbols using the supplied basis. -/
def basisDecodeVector (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x : Fin (n * k) → ZMod 2) : Fin n → F :=
  fun i => b.equivFun.symm fun j => x (finProdFinEquiv (i, j))

/-- Expand `n` extension-field symbols into one flat binary coordinate vector. -/
def basisEncodeVector (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x : Fin n → F) : Fin (n * k) → ZMod 2 :=
  fun z =>
    let ij := finProdFinEquiv.symm z
    bits b (x ij.1) ij.2

@[simp]
theorem basisDecodeVector_encode (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x : Fin n → F) :
    basisDecodeVector b (basisEncodeVector b x) = x := by
  funext i
  apply b.equivFun.injective
  funext j
  simp [basisDecodeVector, basisEncodeVector, bits]

@[simp]
theorem basisEncodeVector_decode (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x : Fin (n * k) → ZMod 2) :
    basisEncodeVector b (basisDecodeVector b x) = x := by
  funext z
  let ij := finProdFinEquiv.symm z
  have hz : finProdFinEquiv (ij.1, ij.2) = z := finProdFinEquiv.apply_symm_apply z
  change b.equivFun (b.equivFun.symm
      (fun j => x (finProdFinEquiv (ij.1, j)))) ij.2 = x z
  rw [b.equivFun.apply_symm_apply]
  exact congrArg x hz

@[simp]
theorem bits_basisDecodeVector (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x : Fin (n * k) → ZMod 2) (i : Fin n) (j : Fin k) :
    bits b (basisDecodeVector b x i) j = x (finProdFinEquiv (i, j)) := by
  have h := congrFun (basisEncodeVector_decode b x) (finProdFinEquiv (i, j))
  simpa [basisEncodeVector] using h

/-- Binary coordinate expansion is injective. -/
theorem basisEncodeVector_injective (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ} :
    Function.Injective (basisEncodeVector b : (Fin n → F) → Fin (n * k) → ZMod 2) := by
  intro x y h
  rw [← basisDecodeVector_encode b x, ← basisDecodeVector_encode b y, h]

/-- Binary coordinate decoding is injective. -/
theorem basisDecodeVector_injective (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ} :
    Function.Injective (basisDecodeVector b :
      (Fin (n * k) → ZMod 2) → Fin n → F) := by
  intro x y h
  rw [← basisEncodeVector_decode b x, ← basisEncodeVector_decode b y, h]

@[simp]
theorem basisEncodeVector_zero (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ} :
    basisEncodeVector b (0 : Fin n → F) = 0 := by
  funext z
  simp [basisEncodeVector, bits]

@[simp]
theorem basisDecodeVector_zero (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ} :
    basisDecodeVector b (0 : Fin (n * k) → ZMod 2) = 0 := by
  apply basisEncodeVector_injective b
  rw [basisEncodeVector_decode, basisEncodeVector_zero]

theorem basisDecodeVector_add (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x y : Fin (n * k) → ZMod 2) :
    basisDecodeVector b (x + y) = basisDecodeVector b x + basisDecodeVector b y := by
  funext i
  change b.equivFun.symm (fun j => x (finProdFinEquiv (i, j)) +
      y (finProdFinEquiv (i, j))) =
    b.equivFun.symm (fun j => x (finProdFinEquiv (i, j))) +
      b.equivFun.symm (fun j => y (finProdFinEquiv (i, j)))
  exact map_add b.equivFun.symm _ _

theorem basisDecodeVector_smul (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (a : ZMod 2) (x : Fin (n * k) → ZMod 2) :
    basisDecodeVector b (a • x) = a • basisDecodeVector b x := by
  funext i
  change b.equivFun.symm (fun j => a * x (finProdFinEquiv (i, j))) =
    a • b.equivFun.symm (fun j => x (finProdFinEquiv (i, j)))
  exact map_smul b.equivFun.symm a _

theorem basisEncodeVector_add (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x y : Fin n → F) :
    basisEncodeVector b (x + y) = basisEncodeVector b x + basisEncodeVector b y := by
  funext z
  simp [basisEncodeVector, bits]

theorem basisEncodeVector_smul (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (a : ZMod 2) (x : Fin n → F) :
    basisEncodeVector b (a • x) = a • basisEncodeVector b x := by
  funext z
  simp [basisEncodeVector, bits]

/-- The binary expansion of a block code `F^K → (F^ell)^N` in the basis `b`: a code
`F₂^(K k) → (F₂^(ell k))^N` that decodes the message, encodes it with `C`, and expands each output
block (Goldreich–Sudan, proof of Theorem 5.7). -/
def binaryBlockCode (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N) :
    BlockCode (ZMod 2) (ell * k) (K * k) N where
  encode x i := basisEncodeVector b (C.encode (basisDecodeVector b x) i)

@[simp]
theorem binaryBlockCode_encode_basisEncodeVector
    (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N)
    (x : Fin K → F) :
    (binaryBlockCode b C).encode (basisEncodeVector b x) =
      fun i => basisEncodeVector b (C.encode x i) := by
  funext i
  simp [binaryBlockCode]

/-- If `C` is `F`-linear, its binary expansion is `F₂`-linear. -/
theorem binaryBlockCode_isBlockLinearCode
    (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N)
    (hC : BlockCode.IsBlockLinearCode C) :
    BlockCode.IsBlockLinearCode (binaryBlockCode b C) := by
  intro a c x y
  have hdecode :
      basisDecodeVector b (a • x + c • y) =
        (algebraMap (ZMod 2) F a) • basisDecodeVector b x +
          (algebraMap (ZMod 2) F c) • basisDecodeVector b y := by
    rw [basisDecodeVector_add, basisDecodeVector_smul, basisDecodeVector_smul]
    funext i
    simp [Algebra.smul_def]
  change (fun i => basisEncodeVector b
      (C.encode (basisDecodeVector b (a • x + c • y)) i)) = _
  rw [hdecode, hC (algebraMap (ZMod 2) F a) (algebraMap (ZMod 2) F c)]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, binaryBlockCode]
  rw [basisEncodeVector_add]
  have hsmul (r : ZMod 2) (v : Fin ell → F) :
      basisEncodeVector b ((algebraMap (ZMod 2) F r) • v) =
        r • basisEncodeVector b v := by
    rw [show ((algebraMap (ZMod 2) F r) • v : Fin ell → F) = r • v by
      funext j
      simp [Algebra.smul_def]]
    exact basisEncodeVector_smul b r v
  rw [hsmul, hsmul]

/-- Expanding every block in the basis `b` does not change the block Hamming distance. -/
theorem hammingDistance_binaryBlockWord
    [DecidableEq F] (b : Module.Basis (Fin k) (ZMod 2) F) (x y : Fin N → Sym F ell) :
    PCP.RobustLTC.hammingDistance
        (fun i => basisEncodeVector b (x i))
        (fun i => basisEncodeVector b (y i)) =
      PCP.RobustLTC.hammingDistance x y := by
  unfold PCP.RobustLTC.hammingDistance
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (basisEncodeVector_injective b).eq_iff

/-! ### Binary expansion of homogeneous linear conditions -/

/-- The binary expansion of a homogeneous linear system over `F`: each row is replaced by the `k`
binary rows giving the basis coordinates of its value. The row index is `(original row, output
bit)` and the column index is `(original column, input bit)`. -/
def binaryLinearConditions (b : Module.Basis (Fin k) (ZMod 2) F) {m : ℕ}
    (L : LinearConditions F m) : LinearConditions (ZMod 2) (m * k) where
  matrix r c :=
    let ri := finProdFinEquiv.symm r
    let ci := finProdFinEquiv.symm c
    hadQuery b (b ri.2) (L.matrix ri.1 ci.1) ci.2

/-- One binary row evaluates to the selected basis coordinate of the corresponding row of `L`
applied to the decoded vector (GS §3.4, Facts 1 and 2). -/
theorem binaryLinearConditions_mulVec_apply
    (b : Module.Basis (Fin k) (ZMod 2) F) {m : ℕ}
    (L : LinearConditions F m) (x : Fin (m * k) → ZMod 2)
    (i : Fin m) (j : Fin k) :
    (binaryLinearConditions b L).matrix.mulVec x (finProdFinEquiv (i, j)) =
      bits b (L.matrix.mulVec (basisDecodeVector b x) i) j := by
  rw [← bitPairing_basis_left b j]
  simp only [Matrix.mulVec, dotProduct]
  rw [fact1]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := k))
    (fun z => (binaryLinearConditions b L).matrix (finProdFinEquiv (i, j)) z * x z)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [fact2 b (b j) (L.matrix i c) (basisDecodeVector b x c)]
  simp only [binaryLinearConditions, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro s _
  simp

/-- The binary coordinate system accepts exactly the binary vectors whose decoded
extension-field vector satisfies the original homogeneous system. -/
theorem binaryLinearConditions_sat_iff
    (b : Module.Basis (Fin k) (ZMod 2) F) {m : ℕ}
    (L : LinearConditions F m) (x : Fin (m * k) → ZMod 2) :
    (binaryLinearConditions b L).Sat x ↔ L.Sat (basisDecodeVector b x) := by
  rw [LinearConditions.Sat, LinearConditions.Sat]
  constructor
  · intro h
    funext i
    apply b.equivFun.injective
    funext j
    have hij := congrFun h (finProdFinEquiv (i, j))
    rw [binaryLinearConditions_mulVec_apply] at hij
    simpa [bits] using hij
  · intro h
    funext z
    let ij := finProdFinEquiv.symm z
    have hz : finProdFinEquiv (ij.1, ij.2) = z := finProdFinEquiv.apply_symm_apply z
    rw [← hz, binaryLinearConditions_mulVec_apply]
    have hi := congrFun h ij.1
    rw [hi]
    simp [bits]

/-! ### Block-query reassociation -/

/-- The reindexing `Fin (q * (ell * k)) ≃ Fin ((q * ell) * k)` from the tester's
`(query, (symbol, bit))` order to the `((query, symbol), bit)` order of
`binaryLinearConditions`. -/
def blockBitReassoc (q ell k : ℕ) : Fin (q * (ell * k)) ≃ Fin ((q * ell) * k) where
  toFun z :=
    let qe := finProdFinEquiv.symm z
    let eb := finProdFinEquiv.symm qe.2
    finProdFinEquiv (finProdFinEquiv (qe.1, eb.1), eb.2)
  invFun z :=
    let qb := finProdFinEquiv.symm z
    let qe := finProdFinEquiv.symm qb.1
    finProdFinEquiv (qe.1, finProdFinEquiv (qe.2, qb.2))
  left_inv z := by
    apply (finProdFinEquiv (m := q) (n := ell * k)).symm.injective
    simp
    exact finProdFinEquiv.apply_symm_apply z.modNat
  right_inv z := by
    apply (finProdFinEquiv (m := q * ell) (n := k)).symm.injective
    simp
    exact finProdFinEquiv.apply_symm_apply z.divNat

@[simp]
theorem blockBitReassoc_apply (q ell k : ℕ) (i : Fin q) (t : Fin ell) (j : Fin k) :
    blockBitReassoc q ell k (finProdFinEquiv (i, finProdFinEquiv (t, j))) =
      finProdFinEquiv (finProdFinEquiv (i, t), j) := by
  change
    (let qe := finProdFinEquiv.symm (finProdFinEquiv (i, finProdFinEquiv (t, j)))
     let eb := finProdFinEquiv.symm qe.2
     finProdFinEquiv (finProdFinEquiv (qe.1, eb.1), eb.2)) = _
  simp only [finProdFinEquiv.symm_apply_apply]

@[simp]
theorem blockBitReassoc_symm_apply (q ell k : ℕ) (i : Fin q) (t : Fin ell) (j : Fin k) :
    (blockBitReassoc q ell k).symm (finProdFinEquiv (finProdFinEquiv (i, t), j)) =
      finProdFinEquiv (i, finProdFinEquiv (t, j)) := by
  apply (blockBitReassoc q ell k).injective
  rw [(blockBitReassoc q ell k).apply_symm_apply]
  exact (blockBitReassoc_apply q ell k i t j).symm

/-- Reassociate a binary tester view into the flat coordinate order used by
`binaryLinearConditions`. -/
def reassocBlockBits {q ell k : ℕ} (x : Fin (q * (ell * k)) → ZMod 2) :
    Fin ((q * ell) * k) → ZMod 2 :=
  fun z => x ((blockBitReassoc q ell k).symm z)

/-- `binaryLinearConditions` reindexed to the coordinate order of a `q`-query tester whose blocks
have `ell * k` bits. -/
def binaryBlockLinearConditions
    (b : Module.Basis (Fin k) (ZMod 2) F) {q ell : ℕ}
    (L : LinearConditions F (q * ell)) : LinearConditions (ZMod 2) (q * (ell * k)) where
  matrix r c :=
    (binaryLinearConditions b L).matrix
      (blockBitReassoc q ell k r) (blockBitReassoc q ell k c)

/-- Each row of `binaryBlockLinearConditions` evaluates as the corresponding row of
`binaryLinearConditions` on the reindexed vector. -/
theorem binaryBlockLinearConditions_mulVec_apply
    (b : Module.Basis (Fin k) (ZMod 2) F) {q ell : ℕ}
    (L : LinearConditions F (q * ell)) (x : Fin (q * (ell * k)) → ZMod 2)
    (r : Fin (q * (ell * k))) :
    (binaryBlockLinearConditions b L).matrix.mulVec x r =
      (binaryLinearConditions b L).matrix.mulVec (reassocBlockBits x)
        (blockBitReassoc q ell k r) := by
  simp only [binaryBlockLinearConditions, Matrix.mulVec, dotProduct, reassocBlockBits]
  simpa using Equiv.sum_comp (blockBitReassoc q ell k)
      (fun z => (binaryLinearConditions b L).matrix (blockBitReassoc q ell k r) z *
        x ((blockBitReassoc q ell k).symm z))

/-- A binary vector satisfies `binaryBlockLinearConditions b L` iff its reindexed decoding
satisfies `L`. -/
theorem binaryBlockLinearConditions_sat_iff
    (b : Module.Basis (Fin k) (ZMod 2) F) {q ell : ℕ}
    (L : LinearConditions F (q * ell)) (x : Fin (q * (ell * k)) → ZMod 2) :
    (binaryBlockLinearConditions b L).Sat x ↔
      L.Sat (basisDecodeVector b (reassocBlockBits x)) := by
  rw [LinearConditions.Sat, LinearConditions.Sat]
  have hreindex :
      (binaryBlockLinearConditions b L).matrix.mulVec x = 0 ↔
        (binaryLinearConditions b L).matrix.mulVec (reassocBlockBits x) = 0 := by
    constructor
    · intro h
      funext z
      let r := (blockBitReassoc q ell k).symm z
      have hz : blockBitReassoc q ell k r = z :=
        (blockBitReassoc q ell k).apply_symm_apply z
      have hr := congrFun h r
      rw [binaryBlockLinearConditions_mulVec_apply, hz] at hr
      exact hr
    · intro h
      funext r
      rw [binaryBlockLinearConditions_mulVec_apply]
      exact congrFun h (blockBitReassoc q ell k r)
  rw [hreindex]
  exact binaryLinearConditions_sat_iff b L (reassocBlockBits x)

/-! ### Binary expansion of words and testers -/

variable {q : ℕ} {Rand : Type*} [Fintype Rand]

/-- Decode every binary word block independently in the chosen basis. -/
def basisDecodeBlockWord (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (w : Fin n → Sym (ZMod 2) (ell * k)) : Fin n → Sym F ell :=
  fun i => basisDecodeVector b (w i)

/-- Expand every block of an extension-field word independently in the chosen basis. -/
def basisEncodeBlockWord (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (w : Fin n → Sym F ell) : Fin n → Sym (ZMod 2) (ell * k) :=
  fun i => basisEncodeVector b (w i)

@[simp]
theorem basisDecodeBlockWord_encode
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (w : Fin n → Sym F ell) :
    basisDecodeBlockWord b (basisEncodeBlockWord b w) = w := by
  funext i
  simp [basisDecodeBlockWord, basisEncodeBlockWord]

@[simp]
theorem basisEncodeBlockWord_decode
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (w : Fin n → Sym (ZMod 2) (ell * k)) :
    basisEncodeBlockWord b (basisDecodeBlockWord b w) = w := by
  funext i
  simp [basisDecodeBlockWord, basisEncodeBlockWord]

/-- Blockwise decoding of words is injective. -/
theorem basisDecodeBlockWord_injective
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ} :
    Function.Injective (basisDecodeBlockWord b :
      (Fin n → Sym (ZMod 2) (ell * k)) → Fin n → Sym F ell) := by
  intro x y h
  rw [← basisEncodeBlockWord_decode b x, ← basisEncodeBlockWord_decode b y, h]

/-- Decoding every block in the basis `b` does not change the block Hamming distance. -/
theorem hammingDistance_basisDecodeBlockWord
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x y : Fin n → Sym (ZMod 2) (ell * k)) :
    PCP.RobustLTC.hammingDistance (basisDecodeBlockWord b x)
        (basisDecodeBlockWord b y) =
      PCP.RobustLTC.hammingDistance x y := by
  unfold PCP.RobustLTC.hammingDistance
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (basisDecodeVector_injective b).eq_iff

/-- Decoding every block in the basis `b` does not change the relative distance. -/
theorem relativeDistance_basisDecodeBlockWord
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (x y : Fin n → Sym (ZMod 2) (ell * k)) :
    PCP.RobustLTC.relativeDistance (basisDecodeBlockWord b x)
        (basisDecodeBlockWord b y) =
      PCP.RobustLTC.relativeDistance x y := by
  unfold PCP.RobustLTC.relativeDistance
  rw [hammingDistance_basisDecodeBlockWord]

/-- A binary word is a codeword of the binary expansion of `C` iff its blockwise decoding is a
codeword of `C`. -/
theorem basisDecodeBlockWord_mem_binaryBlockCode_iff
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N)
    (w : Fin N → Sym (ZMod 2) (ell * k)) :
    basisDecodeBlockWord b w ∈ C.codewords ↔
      w ∈ (binaryBlockCode b C).codewords := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨basisEncodeVector b x, ?_⟩
    apply basisDecodeBlockWord_injective b
    rw [binaryBlockCode_encode_basisEncodeVector]
    change basisDecodeBlockWord b (basisEncodeBlockWord b (C.encode x)) = _
    rw [basisDecodeBlockWord_encode]
    exact hx
  · rintro ⟨x, rfl⟩
    refine ⟨basisDecodeVector b x, ?_⟩
    funext i
    simp [binaryBlockCode, basisDecodeBlockWord]

/-- The distance of a binary word to the binary expansion of `C` equals the distance of its
blockwise decoding to `C`. -/
theorem distanceToCode_binaryBlockCode
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N)
    (w : Fin N → Sym (ZMod 2) (ell * k)) :
    PCP.RobustLTC.distanceToCode (binaryBlockCode b C).codewords w =
      PCP.RobustLTC.distanceToCode C.codewords (basisDecodeBlockWord b w) := by
  let decode : (Fin N → Sym (ZMod 2) (ell * k)) → Fin N → Sym F ell :=
    basisDecodeBlockWord b
  let encode : (Fin N → Sym F ell) → Fin N → Sym (ZMod 2) (ell * k) :=
    basisEncodeBlockWord b
  have hC : C.codewords.Nonempty := ⟨C.encode 0, ⟨0, rfl⟩⟩
  have hCb : (binaryBlockCode b C).codewords.Nonempty :=
    ⟨(binaryBlockCode b C).encode 0, ⟨0, rfl⟩⟩
  apply le_antisymm
  · obtain ⟨c, hc, hcmin⟩ :=
      Aux.exists_relativeDistance_eq_distanceToCode (decode w) hC
    have hencode : decode (encode c) = c := basisDecodeBlockWord_encode b c
    have hmem : encode c ∈ (binaryBlockCode b C).codewords := by
      rw [← basisDecodeBlockWord_mem_binaryBlockCode_iff b C]
      simpa [decode, hencode] using hc
    calc
      PCP.RobustLTC.distanceToCode (binaryBlockCode b C).codewords w ≤
          PCP.RobustLTC.relativeDistance w (encode c) :=
        PCP.RobustLTC.distanceToCode_le hmem
      _ = PCP.RobustLTC.relativeDistance (decode w) c := by
        rw [← relativeDistance_basisDecodeBlockWord b w (encode c)]
        change PCP.RobustLTC.relativeDistance (decode w) (decode (encode c)) = _
        rw [hencode]
      _ = PCP.RobustLTC.distanceToCode C.codewords (decode w) := hcmin
  · obtain ⟨c, hc, hcmin⟩ :=
      Aux.exists_relativeDistance_eq_distanceToCode w hCb
    have hmem : decode c ∈ C.codewords :=
      (basisDecodeBlockWord_mem_binaryBlockCode_iff b C c).2 hc
    calc
      PCP.RobustLTC.distanceToCode C.codewords (decode w) ≤
          PCP.RobustLTC.relativeDistance (decode w) (decode c) :=
        PCP.RobustLTC.distanceToCode_le hmem
      _ = PCP.RobustLTC.relativeDistance w c :=
        relativeDistance_basisDecodeBlockWord b w c
      _ = PCP.RobustLTC.distanceToCode (binaryBlockCode b C).codewords w := hcmin

/-- The binary expansion of a linear codeword tester: the same randomness and queries, with each
condition system replaced by its binary expansion `binaryBlockLinearConditions`. -/
def binaryLinearCodewordTester
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (T : LinearCodewordTester F n ell q Rand) :
    LinearCodewordTester (ZMod 2) n (ell * k) q Rand where
  query := T.query
  cond R := binaryBlockLinearConditions b (T.cond R)

/-- Decoding the view of the binary tester gives the view of the original tester on the
blockwise-decoded word. -/
theorem binaryLinearCodewordTester_decode_view
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (T : LinearCodewordTester F n ell q Rand)
    (w : Fin n → Sym (ZMod 2) (ell * k)) (R : Rand) :
    basisDecodeVector b
        (reassocBlockBits ((binaryLinearCodewordTester b T).view w R)) =
      T.view (basisDecodeBlockWord b w) R := by
  funext z
  let qt := finProdFinEquiv.symm z
  have hz : finProdFinEquiv (qt.1, qt.2) = z := finProdFinEquiv.apply_symm_apply z
  rcases qt with ⟨qi, ti⟩
  rw [← hz]
  apply b.equivFun.injective
  funext j
  simp only [LinearCodewordTester.view, basisDecodeBlockWord, Equiv.symm_apply_apply]
  change bits b
      (basisDecodeVector b
        (reassocBlockBits ((binaryLinearCodewordTester b T).view w R))
        (finProdFinEquiv (qi, ti))) j =
    bits b (basisDecodeVector b (w (T.query R qi)) ti) j
  rw [bits_basisDecodeVector, bits_basisDecodeVector]
  simp [LinearCodewordTester.view, binaryLinearCodewordTester, reassocBlockBits,
    blockBitReassoc_symm_apply]

/-- The binary tester accepts a binary word exactly when the original tester accepts its
blockwise basis decoding. -/
theorem binaryLinearCodewordTester_accepts_iff
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (T : LinearCodewordTester F n ell q Rand)
    (w : Fin n → Sym (ZMod 2) (ell * k)) (R : Rand) :
    (binaryLinearCodewordTester b T).accepts w R ↔
      T.accepts (basisDecodeBlockWord b w) R := by
  unfold LinearCodewordTester.accepts
  change (binaryBlockLinearConditions b (T.cond R)).Sat
      ((binaryLinearCodewordTester b T).view w R) ↔ _
  rw [binaryBlockLinearConditions_sat_iff, binaryLinearCodewordTester_decode_view]

/-- The binary tester rejects a binary word with the same probability as the original tester
rejects its blockwise decoding. -/
theorem binaryLinearCodewordTester_rejProb
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) {n : ℕ}
    (T : LinearCodewordTester F n ell q Rand)
    (w : Fin n → Sym (ZMod 2) (ell * k)) :
    (binaryLinearCodewordTester b T).rejProb w =
      T.rejProb (basisDecodeBlockWord b w) := by
  unfold LinearCodewordTester.rejProb
  apply congrArg Probability.eventProb
  funext R
  exact propext (not_congr (binaryLinearCodewordTester_accepts_iff b T w R))

/-- If `T` has perfect completeness for `C`, its binary expansion has perfect completeness for the
binary expansion of `C`. -/
theorem binaryLinearCodewordTester_perfectCompleteness
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N)
    (T : LinearCodewordTester F N ell q Rand)
    (hcomplete : T.PerfectCompleteness C.codewords) :
    (binaryLinearCodewordTester b T).PerfectCompleteness
      (binaryBlockCode b C).codewords := by
  intro w hw R
  apply (binaryLinearCodewordTester_accepts_iff b T w R).2
  exact hcomplete _ ((basisDecodeBlockWord_mem_binaryBlockCode_iff b C w).2 hw) R

/-- If `T` satisfies `RejectsFar` for `C` with constants `c` and `o`, its binary expansion satisfies
`RejectsFar` for the binary expansion of `C` with the same constants. -/
theorem binaryLinearCodewordTester_rejectsFar
    [Fintype F] [DecidableEq F]
    (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N)
    (T : LinearCodewordTester F N ell q Rand) (c o : ℝ)
    (hfar : T.RejectsFar C.codewords c o) :
    (binaryLinearCodewordTester b T).RejectsFar
      (binaryBlockCode b C).codewords c o := by
  intro w
  rw [binaryLinearCodewordTester_rejProb, distanceToCode_binaryBlockCode]
  exact hfar (basisDecodeBlockWord b w)

end

end
end PCP.GoldreichSudan
