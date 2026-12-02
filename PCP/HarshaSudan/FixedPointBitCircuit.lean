import PCP.HarshaSudan.FixedPointCircuit

namespace PCP.HarshaSudan

open scoped BigOperators

noncomputable section

/-- The size bound for the DNF circuit of one table with `f` input and `f` output bits. -/
def algBitUnaryTableBound (f : ℕ) : ℕ :=
  (f * 2 ^ f) * f + 2 * (f * 2 ^ f) + 2 * f

/-- The size bound for the DNF circuit of one binary field-operation table (`2f` input and `f`
output bits). -/
def algBitBinaryTableBound (f : ℕ) : ℕ :=
  (f * 2 ^ (f + f)) * (f + f) + 2 * (f * 2 ^ (f + f)) + 2 * f

/-- Explicit size bound for the bit compilation, by recursion on the algebraic circuit. The
`n*f` terms are the copies of the current `n` input field values needed to keep them alongside
two operands or one `letIn` value; the field-operation tables act only on the bits of their
operands. -/
def algCircuitBitBound {K : Type*} (f : ℕ) :
    {n : ℕ} → PCP.BGHSV05.AlgCircuit K n → ℕ
  | _, .var _ => f
  | _, .const _ => f + algBitUnaryTableBound f
  | n, .add a b => algCircuitBitBound f a + algCircuitBitBound f b +
      algBitBinaryTableBound f + 2 * (n * f) + 3 * f
  | n, .mul a b => algCircuitBitBound f a + algCircuitBitBound f b +
      algBitBinaryTableBound f + 2 * (n * f) + 3 * f
  | n, .letIn e b => algCircuitBitBound f e + algCircuitBitBound f b +
      2 * (n * f) + f

/-- A uniform compiler cost per algebraic syntax node when at most `N` variables are in scope. -/
def algCircuitBitCost (f N : ℕ) : ℕ :=
  f + algBitUnaryTableBound f + algBitBinaryTableBound f +
    2 * (N * f) + 3 * f

theorem algCircuit_size_pos {K : Type*} {n : ℕ}
    (C : PCP.BGHSV05.AlgCircuit K n) : 0 < C.size := by
  induction C with
  | var i => simp [PCP.BGHSV05.AlgCircuit.size]
  | const c => simp [PCP.BGHSV05.AlgCircuit.size]
  | add a b iha ihb => simp [PCP.BGHSV05.AlgCircuit.size]
  | mul a b iha ihb => simp [PCP.BGHSV05.AlgCircuit.size]
  | letIn e b ihe ihb =>
      simp only [PCP.BGHSV05.AlgCircuit.size]
      omega

/-- If `n + C.size ≤ N`, then `algCircuitBitBound f C ≤ (2·C.size − 1)·algCircuitBitCost f N`:
the compiled size is linear in the algebraic size once the number of variables in scope is
bounded. The factor `2·C.size − 1` counts arithmetic and leaf nodes and `letIn` binders. -/
theorem algCircuitBitBound_le_size_mul_cost
    {K : Type*} {n : ℕ} (f N : ℕ) (C : PCP.BGHSV05.AlgCircuit K n)
    (hN : n + C.size ≤ N) :
    algCircuitBitBound f C ≤ (2 * C.size - 1) * algCircuitBitCost f N := by
  induction C generalizing N with
  | @var nC i =>
      simp only [algCircuitBitBound, PCP.BGHSV05.AlgCircuit.size, Nat.mul_one,
        Nat.reduceSubDiff, one_mul]
      dsimp only [algCircuitBitCost]
      omega
  | @const nC c =>
      simp only [algCircuitBitBound, PCP.BGHSV05.AlgCircuit.size, Nat.mul_one,
        Nat.reduceSubDiff, one_mul]
      dsimp only [algCircuitBitCost]
      omega
  | @add nC a b iha ihb =>
      have haPos := algCircuit_size_pos a
      have hbPos := algCircuit_size_pos b
      have haN : nC + a.size ≤ N := by
        simp only [PCP.BGHSV05.AlgCircuit.size] at hN
        omega
      have hbN : nC + b.size ≤ N := by
        simp only [PCP.BGHSV05.AlgCircuit.size] at hN
        omega
      have ha := iha N haN
      have hb := ihb N hbN
      have hnN : nC ≤ N := by omega
      have hmul : nC * f ≤ N * f := Nat.mul_le_mul_right f hnN
      have hop : algBitBinaryTableBound f + 2 * (nC * f) + 3 * f ≤
          algCircuitBitCost f N := by
        dsimp only [algCircuitBitCost]
        omega
      have hcoeff :
          (2 * a.size - 1) + (2 * b.size - 1) + 1 ≤
            2 * (a.size + b.size + 1) - 1 := by omega
      simp only [algCircuitBitBound, PCP.BGHSV05.AlgCircuit.size]
      calc
        algCircuitBitBound f a + algCircuitBitBound f b +
              algBitBinaryTableBound f + 2 * (nC * f) + 3 * f ≤
            (2 * a.size - 1) * algCircuitBitCost f N +
              (2 * b.size - 1) * algCircuitBitCost f N +
                algCircuitBitCost f N := by omega
        _ = ((2 * a.size - 1) + (2 * b.size - 1) + 1) *
              algCircuitBitCost f N := by ring
        _ ≤ (2 * (a.size + b.size + 1) - 1) * algCircuitBitCost f N :=
          Nat.mul_le_mul_right (algCircuitBitCost f N) hcoeff
  | @mul nC a b iha ihb =>
      have haPos := algCircuit_size_pos a
      have hbPos := algCircuit_size_pos b
      have haN : nC + a.size ≤ N := by
        simp only [PCP.BGHSV05.AlgCircuit.size] at hN
        omega
      have hbN : nC + b.size ≤ N := by
        simp only [PCP.BGHSV05.AlgCircuit.size] at hN
        omega
      have ha := iha N haN
      have hb := ihb N hbN
      have hnN : nC ≤ N := by omega
      have hmul : nC * f ≤ N * f := Nat.mul_le_mul_right f hnN
      have hop : algBitBinaryTableBound f + 2 * (nC * f) + 3 * f ≤
          algCircuitBitCost f N := by
        dsimp only [algCircuitBitCost]
        omega
      have hcoeff :
          (2 * a.size - 1) + (2 * b.size - 1) + 1 ≤
            2 * (a.size + b.size + 1) - 1 := by omega
      simp only [algCircuitBitBound, PCP.BGHSV05.AlgCircuit.size]
      calc
        algCircuitBitBound f a + algCircuitBitBound f b +
              algBitBinaryTableBound f + 2 * (nC * f) + 3 * f ≤
            (2 * a.size - 1) * algCircuitBitCost f N +
              (2 * b.size - 1) * algCircuitBitCost f N +
                algCircuitBitCost f N := by omega
        _ = ((2 * a.size - 1) + (2 * b.size - 1) + 1) *
              algCircuitBitCost f N := by ring
        _ ≤ (2 * (a.size + b.size + 1) - 1) * algCircuitBitCost f N :=
          Nat.mul_le_mul_right (algCircuitBitCost f N) hcoeff
  | @letIn nC e b ihe ihb =>
      have hePos := algCircuit_size_pos e
      have hbPos := algCircuit_size_pos b
      have heN : nC + e.size ≤ N := by
        simp only [PCP.BGHSV05.AlgCircuit.size] at hN
        omega
      have hbN : nC + 1 + b.size ≤ N := by
        simp only [PCP.BGHSV05.AlgCircuit.size] at hN
        omega
      have he := ihe N heN
      have hb := ihb N hbN
      have hnN : nC ≤ N := by omega
      have hmul : nC * f ≤ N * f := Nat.mul_le_mul_right f hnN
      have hop : 2 * (nC * f) + f ≤ algCircuitBitCost f N := by
        dsimp only [algCircuitBitCost]
        omega
      have hcoeff :
          (2 * e.size - 1) + (2 * b.size - 1) + 1 ≤
            2 * (e.size + b.size) - 1 := by omega
      simp only [algCircuitBitBound, PCP.BGHSV05.AlgCircuit.size]
      calc
        algCircuitBitBound f e + algCircuitBitBound f b + 2 * (nC * f) + f ≤
            (2 * e.size - 1) * algCircuitBitCost f N +
              (2 * b.size - 1) * algCircuitBitCost f N +
                algCircuitBitCost f N := by omega
        _ = ((2 * e.size - 1) + (2 * b.size - 1) + 1) *
              algCircuitBitCost f N := by ring
        _ ≤ (2 * (e.size + b.size) - 1) * algCircuitBitCost f N :=
          Nat.mul_le_mul_right (algCircuitBitCost f N) hcoeff

/-- Explicit Boolean-circuit bound for fixed-point evaluation after gate compilation. -/
def hsFixedPointEvalBitBound (count f n dd : ℕ) : ℕ :=
  (dd + 1) ^ n *
      (f + (f + algBitUnaryTableBound f) +
        2 * (algBitBinaryTableBound f + 2 * (count * f) + 3 * f)) +
    (f + algBitUnaryTableBound f)

/-- The structural bit-compiler bound for fixed-point evaluation is polynomial in the box size,
field-bit width, and coefficient-array width. -/
theorem hsFixedPointEvalAlgCircuit_bitBound_le
    {K : Type*} [Field K] [Fintype K] {n dd count f : ℕ}
    (slot : HSCoefficientBox n dd → Fin count) (coords : Fin n → K) :
    algCircuitBitBound f (hsFixedPointEvalAlgCircuit slot coords) ≤
      hsFixedPointEvalBitBound count f n dd := by
  let B := algBitBinaryTableBound f + 2 * (count * f) + 3 * f
  let U := f + algBitUnaryTableBound f
  let circuits : List (PCP.BGHSV05.AlgCircuit K count) :=
    (Finset.univ : Finset (HSCoefficientBox n dd)).toList.map fun e =>
      if (∑ i, (e i : ℕ)) ≤ dd then
        .mul (.var (slot e))
          (.const ((hsCoefficientMonomial e).prod fun i k => coords i ^ k))
      else .const 0
  have hcircuit : ∀ c ∈ circuits,
      algCircuitBitBound f c ≤ f + U + B := by
    intro c hc
    simp only [circuits, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    by_cases hsimplex : (∑ i, (e i : ℕ)) ≤ dd
    · simp only [hsimplex, ite_true, algCircuitBitBound]
      dsimp only [B, U]
      omega
    · simp only [hsimplex, ite_false, algCircuitBitBound]
      dsimp only [B, U]
      omega
  have hsum : ∀ l : List (PCP.BGHSV05.AlgCircuit K count),
      (∀ c ∈ l, algCircuitBitBound f c ≤ f + U + B) →
      algCircuitBitBound f (PCP.BGHSV05.PolynomialCircuit.listSum l) ≤
        l.length * (f + U + 2 * B) + U := by
    intro l hl
    induction l with
    | nil =>
        simp [PCP.BGHSV05.PolynomialCircuit.listSum, algCircuitBitBound, U]
    | cons c cs ih =>
        have hc := hl c (by simp)
        have hcs : ∀ z ∈ cs, algCircuitBitBound f z ≤ f + U + B := by
          intro z hz
          exact hl z (by simp [hz])
        have hrec := ih hcs
        simp only [PCP.BGHSV05.PolynomialCircuit.listSum,
          algCircuitBitBound, List.length_cons]
        calc
          algCircuitBitBound f c +
                algCircuitBitBound f (PCP.BGHSV05.PolynomialCircuit.listSum cs) +
              algBitBinaryTableBound f + 2 * (count * f) + 3 * f =
              algCircuitBitBound f c +
                algCircuitBitBound f (PCP.BGHSV05.PolynomialCircuit.listSum cs) + B := by
            dsimp only [B]
            omega
          _ ≤ (cs.length + 1) * (f + U + 2 * B) + U := by
            rw [show (cs.length + 1) * (f + U + 2 * B) + U =
              cs.length * (f + U + 2 * B) + U + (f + U + B) + B by ring]
            omega
  change algCircuitBitBound f
    (PCP.BGHSV05.PolynomialCircuit.listSum circuits) ≤ _
  calc
    algCircuitBitBound f
        (PCP.BGHSV05.PolynomialCircuit.listSum circuits) ≤
        circuits.length * (f + U + 2 * B) + U :=
      hsum circuits hcircuit
    _ = hsFixedPointEvalBitBound count f n dd := by
      simp [circuits, HSCoefficientBox, hsFixedPointEvalBitBound, B, U]

end
end PCP.HarshaSudan
