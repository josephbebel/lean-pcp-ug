import PCP.HarshaSudan.FrontierTableCircuit
import PCP.HarshaSudan.AnswerEncoding
import PCP.HarshaSudan.FixedPointCircuit

namespace PCP.HarshaSudan

open Cslib.Circuits Cslib.Circuits.Boolean
open PCP.BGHSV05 (AlgCircuit)

noncomputable section

/-- Apply a field operation to two consecutive bit-encoded operands. -/
def frontierFieldBinary {K : Type*} [Fintype K] [Zero K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (op : K → K → K) :
    Circuit signature (f + f) f :=
  frontierTableCircuit fun bits =>
    algBitEncodeField hK (op
      (algBitDecodeField K f (fun i => bits (Fin.castAdd f i)))
      (algBitDecodeField K f (fun i => bits (Fin.natAdd f i))))

/-- Compile an algebraic circuit over a finite field, keeping each let-bound value shared. -/
def frontierAlgCircuit {K : Type*} [CommRing K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) :
    {n : ℕ} → AlgCircuit K n → Circuit signature (n * f) f
  | _, .var i => Circuit.wiring signature (fun j => finProdFinEquiv (i, j))
  | _, .const c => Circuit.pi fun i => (Formula.const (algBitEncodeField hK c i)).toCircuit
  | _, .add a b => (frontierFieldBinary hK (· + ·)).comp
      ((frontierAlgCircuit hK a).append (frontierAlgCircuit hK b))
  | _, .mul a b => (frontierFieldBinary hK (· * ·)).comp
      ((frontierAlgCircuit hK a).append (frontierAlgCircuit hK b))
  | n, .letIn a b => (frontierAlgCircuit hK b).comp
      ((Circuit.wiring signature (Fin.cast (Nat.succ_mul n f))).comp
        ((Circuit.wiring signature id).append (frontierAlgCircuit hK a)))

theorem eval_frontierFieldBinary {K : Type*} [Fintype K] [Zero K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (op : K → K → K) (a b : K) :
    (frontierFieldBinary hK op).eval interpretation
      (Fin.append (algBitEncodeField hK a) (algBitEncodeField hK b)) =
      algBitEncodeField hK (op a b) := by
  simp only [frontierFieldBinary, eval_frontierTableCircuit, Fin.append_left,
    Fin.append_right, algBitDecodeField_encode]

theorem answerFlatten_snoc {n f : ℕ} (bits : Fin n → Answer f) (last : Answer f) :
    (fun i => Fin.append (answerFlatten n f bits) last (Fin.cast (Nat.succ_mul n f) i)) =
      answerFlatten (n + 1) f (Fin.snoc bits last) := by
  funext i
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [answerFlatten_apply]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have hindex : Fin.cast (Nat.succ_mul n f) (finProdFinEquiv (Fin.last n, k)) =
        Fin.natAdd (n * f) k := by
      apply Fin.ext
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    simp [hindex]
  · have hindex : Fin.cast (Nat.succ_mul n f) (finProdFinEquiv (j.castSucc, k)) =
        Fin.castAdd f (finProdFinEquiv (j, k)) := by
      apply Fin.ext
      rfl
    simp [hindex]

theorem eval_frontierAlgCircuit {K : Type*} [CommRing K] [Fintype K] {n f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (c : AlgCircuit K n) (values : Fin n → K) :
    (frontierAlgCircuit hK c).eval interpretation
      (answerFlatten n f (fun i => algBitEncodeField hK (values i))) =
        algBitEncodeField hK (c.eval values) := by
  induction c with
  | var i =>
    funext j
    simp [frontierAlgCircuit, circuit_simps, AlgCircuit.eval]
  | const c =>
    funext j
    simp [frontierAlgCircuit, circuit_simps, AlgCircuit.eval]
  | add a b ha hb =>
    simpa only [frontierAlgCircuit, circuit_simps, ha, hb, AlgCircuit.eval] using
      eval_frontierFieldBinary hK (· + ·) (a.eval values) (b.eval values)
  | mul a b ha hb =>
    simpa only [frontierAlgCircuit, circuit_simps, ha, hb, AlgCircuit.eval] using
      eval_frontierFieldBinary hK (· * ·) (a.eval values) (b.eval values)
  | letIn a b ha hb =>
    simp only [frontierAlgCircuit, circuit_simps, ha, AlgCircuit.eval, Function.comp_id]
    have hb' := hb (Fin.snoc values (a.eval values))
    have hencode : (fun i : Fin (_ + 1) =>
        algBitEncodeField hK ((Fin.snoc values (a.eval values) : Fin (_ + 1) → K) i)) =
        Fin.snoc (fun i => algBitEncodeField hK (values i))
          (algBitEncodeField hK (a.eval values)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [hencode] at hb'
    rw [← hb']
    congr 1
    exact answerFlatten_snoc _ _

/-- The bit compiler uses at most one finite table per algebraic gate. -/
theorem size_frontierAlgCircuit_le {K : Type*} [CommRing K] [Fintype K] {n f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (c : AlgCircuit K n) :
    (frontierAlgCircuit hK c).size ≤ c.size * ((f + 4) * 2 ^ (f + f)) := by
  have hbinary (op : K → K → K) :
      (frontierFieldBinary hK op).size ≤ (f + 4) * 2 ^ (f + f) :=
    size_frontierTableCircuit_le _
  have hconst : f ≤ (f + 4) * 2 ^ (f + f) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  induction c <;> circuit_bound [frontierAlgCircuit, AlgCircuit.size, Nat.add_mul]

/-- Evaluate a coefficient box at a fixed point with a Frontier Boolean circuit. -/
theorem exists_frontierFixedPointEvalCircuit
    {K : Type*} [Field K] [Fintype K] {n dd count f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f)
    (slot : HSCoefficientBox n dd → Fin count) (coords : Fin n → K) :
    ∃ c : Circuit signature (count * f) f,
      (∀ values : Fin count → K,
        c.eval interpretation (answerFlatten count f (fun i => algBitEncodeField hK (values i))) =
          algBitEncodeField hK
            (MvPolynomial.eval coords (decodeHSCoefficientBox fun e => values (slot e)))) ∧
      c.size ≤ (4 * (dd + 1) ^ n + 1) * ((f + 4) * 2 ^ (f + f)) := by
  let a := hsFixedPointEvalAlgCircuit slot coords
  refine ⟨frontierAlgCircuit hK a, ?_, ?_⟩
  · intro values
    rw [eval_frontierAlgCircuit, hsFixedPointEvalAlgCircuit_eval]
  · exact (size_frontierAlgCircuit_le hK a).trans
      (Nat.mul_le_mul_right _ (hsFixedPointEvalAlgCircuit_size_le slot coords))

end
end PCP.HarshaSudan
