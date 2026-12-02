import Codes.Spielman.Circuit.BooleanGates

/-! Shared Boolean gates used by the verifier circuits. -/

namespace PCP.BGHSV05

export Codes.Spielman (notGateSharedCircuit andGateSharedCircuit notGateSharedCircuit_eval
  andGateSharedCircuit_eval notGateSharedCircuit_size andGateSharedCircuit_size constTrueSharedCircuit
  constTrueSharedCircuit_eval constTrueSharedCircuit_size allFalseMaskValue allFalseMaskSharedCircuit
  allFalseMaskSharedCircuit_eval allFalseMaskValue_eq_true_iff allFalseMaskSharedCircuit_size_le)

end PCP.BGHSV05
