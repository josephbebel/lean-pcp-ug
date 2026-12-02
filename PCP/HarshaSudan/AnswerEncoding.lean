import PCP.HarshaSudan.MIPClass

namespace PCP.HarshaSudan

noncomputable section

/-- Canonical enumeration of an `f`-bit string. -/
def algBitAnswerFinEquiv (f : ℕ) : Answer f ≃ Fin (2 ^ f) :=
  Fintype.equivFinOfCardEq (by simp [Answer])

/-- Decode an `f`-bit string as a field element using a fixed enumeration. -/
def algBitDecodeField (K : Type*) [Fintype K] [Zero K] (f : ℕ) : Answer f → K :=
  fun bits =>
    let z := algBitAnswerFinEquiv f bits
    if hz : z.val < Fintype.card K then
      (Fintype.equivFin K).symm ⟨z.val, hz⟩
    else 0

/-- Encode a field element in `f` bits, assuming the field cardinality fits. -/
def algBitEncodeField {K : Type*} [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) : K → Answer f :=
  fun x =>
    (algBitAnswerFinEquiv f).symm
      (Fin.castLE hK (Fintype.equivFin K x))

@[simp] theorem algBitDecodeField_encode {K : Type*} [Fintype K] [Zero K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (x : K) :
    algBitDecodeField K f (algBitEncodeField hK x) = x := by
  simp [algBitDecodeField, algBitEncodeField, algBitAnswerFinEquiv]

theorem algBitEncodeField_decode_of_card_eq {K : Type*} [Fintype K] [Zero K] {f : ℕ}
    (hK : Fintype.card K = 2 ^ f) (bits : Answer f) :
    algBitEncodeField hK.le (algBitDecodeField K f bits) = bits := by
  have hlt : (algBitAnswerFinEquiv f bits).val < Fintype.card K := by
    rw [hK]
    exact (algBitAnswerFinEquiv f bits).isLt
  apply (algBitAnswerFinEquiv f).injective
  simp only [algBitEncodeField, Equiv.apply_symm_apply, algBitDecodeField, dite_eq_left hlt]
  apply Fin.ext
  simp

/-- Read a shorter answer from the initial wires of a padded answer tape. -/
def answerPrefix {n a : ℕ} (h : n ≤ a) (bits : Answer a) : Answer n :=
  fun i => bits (Fin.castLE h i)

/-- Pad an answer with false bits. -/
def answerPad {n a : ℕ} (bits : Answer n) : Answer a :=
  fun i => if hi : i.val < n then bits ⟨i.val, hi⟩ else false

@[simp] theorem answerPrefix_pad {n a : ℕ} (h : n ≤ a) (bits : Answer n) :
    answerPrefix h (answerPad bits) = bits := by
  funext i
  have hcast : Fin.castLE h i =
      (⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ : Fin a) := rfl
  simp only [answerPrefix]
  rw [hcast]
  simp [answerPad]

/-- The `p` answers of `a` bits each, flattened into one `p·a`-bit string.

Uncurry the answers, then reindex along `Fin p × Fin a ≃ Fin (p * a)`. -/
def answerFlatten (p a : ℕ) : (Fin p → Answer a) ≃ Answer (p * a) :=
  (Equiv.curry (Fin p) (Fin a) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

@[simp] theorem answerFlatten_apply (p a : ℕ) (answers : Fin p → Answer a)
    (i : Fin p) (j : Fin a) :
    answerFlatten p a answers (finProdFinEquiv (i, j)) = answers i j := by
  simp [answerFlatten]

@[simp] theorem answerFlatten_symm_apply (p a : ℕ) (x : Answer (p * a))
    (i : Fin p) (j : Fin a) :
    (answerFlatten p a).symm x i j = x (finProdFinEquiv (i, j)) := rfl

/-- Splitting a word of length `p * a` into `p` blocks of width `a` (`answerFlatten`) and
concatenating the blocks returns the word. -/
theorem answerFlatten_ofFn (p a : ℕ) (x : Answer (p*a)) :
    (List.ofFn (fun i => List.ofFn ((answerFlatten p a).symm x i))).flatten=List.ofFn x := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  rw [answerFlatten_symm_apply]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

end

/-- The verifier's decision function on a fixed statement and random string, as a Boolean
function of the flattened answer string.  This is Definition 3's circuit `C`
(§2.1), presented by value. -/
def MIPVerifier.decisionFunction {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r a : ℕ}
    (V : MIPVerifier p Stmt Question r a) (φ : Stmt) (R : RandTape r) :
    Answer (p * a) → Bool :=
  fun x => V.accept φ R ((answerFlatten p a).symm x)

theorem MIPVerifier.decisionFunction_apply {p : ℕ} {Stmt Question : Type*} [Fintype Question]
    {r a : ℕ} (V : MIPVerifier p Stmt Question r a) (φ : Stmt) (R : RandTape r)
    (answers : Fin p → Answer a) :
    V.decisionFunction φ R (answerFlatten p a answers) = V.accept φ R answers := by
  simp [MIPVerifier.decisionFunction]

end PCP.HarshaSudan
