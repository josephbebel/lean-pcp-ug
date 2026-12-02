import PCP.BSVW03.ThreeProver.ThreeSATCircuit
import PCP.BGHSV04.Fanout.BlockPadding

/-!
# A circuit of uniform size for BSVW03 Theorem 6.1

The question type of the structured verifier of Theorem 6.1 (Ben-Sasson–Sudan–Vadhan–Wigderson)
may depend on the input length but not on the particular formula. We therefore pad the linear
3SAT straight-line program to exactly `3 + 13*n` gates. Its circuit has `phi.numVars + (3 + 13*n)`
variables, so it is an element of `CircuitValueInput (3 + 13*n)`, and the block padding of the
routed circuit has one common dimension for all formulas of size `n`.
-/

namespace PCP.BSVW03
section

open PCP.BGHSV04

noncomputable section

/-- The common number of straight-line gates for a size-`n` 3SAT formula, `3 + 13 n`. -/
def theorem61ThreeSATGateCount (n : ℕ) : ℕ := 3 + 13 * n

theorem threeSATRawProgram_numGates_le_theorem61GateCount
    {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    (threeSATRawProgram phi.1).numGates ≤ theorem61ThreeSATGateCount n := by
  have hsize := phi.2
  simp only [PCP.threeSATSize] at hsize
  simp only [threeSATRawProgram, theorem61ThreeSATGateCount]
  omega

/-- The linear 3SAT circuit padded to a gate count depending only on the input length. -/
def theorem61ThreeSATCircuit {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    PCP.Circuit phi.1.numVars :=
  ((threeSATRawProgram phi.1).pad (threeSAT_numVars_pos phi.1)
    (theorem61ThreeSATGateCount n)
    (threeSATRawProgram_numGates_le_theorem61GateCount phi)).toCircuit

@[simp] theorem theorem61ThreeSATCircuit_numVars
    {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    (theorem61ThreeSATCircuit phi).numVars =
      phi.1.numVars + theorem61ThreeSATGateCount n := by
  rfl

/-- Padding preserves the truth value of the 3SAT program on every assignment. -/
theorem theorem61ThreeSATCircuit_satByInput_iff
    {n : ℕ} (phi : PCP.SizedThreeSAT n) (a : Fin phi.1.numVars → Bool) :
    (theorem61ThreeSATCircuit phi).satByInput a ↔ Games.ThreeSAT.satisfies phi.1 a := by
  let p := threeSATRawProgram phi.1
  let N := theorem61ThreeSATGateCount n
  let hN : p.numGates ≤ N := threeSATRawProgram_numGates_le_theorem61GateCount phi
  have hpad : (p.pad (threeSAT_numVars_pos phi.1) N hN).val a p.out = p.val a p.out :=
    p.pad_val (threeSAT_numVars_pos phi.1) N hN a p.out p.out_lt
  calc
    (theorem61ThreeSATCircuit phi).satByInput a ↔
        (p.pad (threeSAT_numVars_pos phi.1) N hN).val a p.out = true := by
          exact (p.pad (threeSAT_numVars_pos phi.1) N hN).satByInput_toCircuit a
    _ ↔ p.val a p.out = true := by rw [hpad]
    _ ↔ (threeSATCircuit phi.1).satByInput a := (p.satByInput_toCircuit a).symm
    _ ↔ Games.ThreeSAT.satisfies phi.1 a := threeSATCircuit_satByInput_iff phi.1 a

theorem theorem61ThreeSATCircuit_satisfiable_iff
    {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    (theorem61ThreeSATCircuit phi).Satisfiable ↔
      PCP.sizedThreeSATSatisfiable phi := by
  unfold PCP.Circuit.Satisfiable PCP.sizedThreeSATSatisfiable Games.ThreeSAT.IsSatisfiable
  exact exists_congr (theorem61ThreeSATCircuit_satByInput_iff phi)

/-- The padded 3SAT circuit of a size-`n` formula, as an element of
`CircuitValueInput (theorem61ThreeSATGateCount n)`. -/
def theorem61CircuitValueInput {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    CircuitValueInput (theorem61ThreeSATGateCount n) :=
  ⟨⟨phi.1.numVars, by
      have hsize := phi.2
      simp only [PCP.threeSATSize] at hsize
      simp only [theorem61ThreeSATGateCount]
      omega⟩,
    ⟨theorem61ThreeSATCircuit phi, theorem61ThreeSATCircuit_numVars phi⟩⟩

theorem theorem61CircuitValueInput_satisfiable_iff
    {n : ℕ} (phi : PCP.SizedThreeSAT n) :
    (theorem61CircuitValueInput phi).2.1.Satisfiable ↔
      PCP.sizedThreeSATSatisfiable phi :=
  theorem61ThreeSATCircuit_satisfiable_iff phi

end

end
end PCP.BSVW03
