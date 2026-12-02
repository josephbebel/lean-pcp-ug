import PCP.BGHSV05.EccStar.Program.FrontierRecursiveArgs

/-! Recover recursive output addresses from one layer's node counts and its final check. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

abbrev RecursiveOutputLayout := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev recursiveOutputLayoutEncoding : RecursiveOutputLayout ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))
abbrev recursiveOutputInputEncoding := encPair recursiveOutputLayoutEncoding encNat

/-- The five layout fields are the child input width, parent input width, child output width,
first check's node count, and child's node count. The final check callback is indexed within
that check's output block. -/
def recursiveOutputAddress (lastOutput : RecursiveOutputLayout × ℕ → ℕ)
    (p : RecursiveOutputLayout × ℕ) : ℕ :=
  let (m, m', block, aNodes, lNodes) := p.1
  let shift := m' + aNodes + 2 * (m' + m) + lNodes
  let finalInputs := m' + block
  if p.2 < finalInputs then shift + p.2
  else if p.2 < finalInputs + m' then
    shift + 2 * finalInputs + lastOutput (p.1, p.2 - finalInputs)
  else 0

theorem computableInPolyTime_recursiveOutputAddress
    {lastOutput : RecursiveOutputLayout × ℕ → ℕ}
    (hout : ComputableInPolyTime lastOutput recursiveOutputInputEncoding encNat) :
    ComputableInPolyTime (recursiveOutputAddress lastOutput) recursiveOutputInputEncoding encNat := by
  open ComputableInPolyTime in
  have h := fst recursiveOutputLayoutEncoding encNat
  have hi := ComputableInPolyTime.snd recursiveOutputLayoutEncoding encNat
  have hm := h.fst'
  have hm' := h.snd'.fst'
  have hb := h.snd'.snd'.fst'
  have ha := h.snd'.snd'.snd'.fst'
  have hl := h.snd'.snd'.snd'.snd'
  open ComputableInPolyTime in
  have hf := binary_add' hm' hb
  have hs := binary_add' (binary_add' (binary_add' hm' ha)
    (binary_mul.comp ((const 2).prod (binary_add' hm' hm)))) hl
  have hov := hout.comp (h.prod (ComputableInPolyTime.binary_sub' hi hf))
  open ComputableInPolyTime in
  have hright := binary_add' (binary_add' hs (binary_mul.comp ((const 2).prod hf))) hov
  open ComputableInPolyTime in
  have hc := (binary_lt' hi hf).ite (binary_add' hs hi)
    ((binary_lt' hi (binary_add' hf hm')).ite hright (const 0))
  exact hc.of_enc_eq (g := recursiveOutputAddress lastOutput) fun p => by
    rcases p with ⟨⟨m, m', block, aNodes, lNodes⟩, i⟩
    simp [recursiveOutputAddress, Function.comp_apply]

theorem recursiveStep_nNodes_arithmetic {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') :
    (recursiveStep A L C).nNodes = 5 * m' + 2 * m + 2 * block + A.nNodes + L.nNodes + C.nNodes := by
  simp [recursiveStep, compose_nNodes, parallel_nNodes, wireCircuit_nNodes]
  omega

theorem recursiveStep_outputAddress_exact {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m')
    (i : Fin ((m' + block) + m')) :
    recursiveOutputAddress (fun p => if h : p.2 < m' then (C.outputs ⟨p.2, h⟩).val else 0)
      ((m, m', block, A.nNodes, L.nNodes), i.val) = ((recursiveStep A L C).outputs i).val := by
  let xA : SharedBinaryEncoderCircuit m' (m' + m) :=
    parallel (wireCircuit (fun j : Fin m' => j)) A
  let lower : SharedBinaryEncoderCircuit (m' + m) block :=
    compose (wireCircuit (Fin.natAdd m')) L
  let xLower : SharedBinaryEncoderCircuit (m' + m) (m' + block) :=
    parallel (wireCircuit (Fin.castAdd m)) lower
  let final : SharedBinaryEncoderCircuit (m' + block) m' :=
    compose (wireCircuit (Fin.natAdd m')) C
  let out := Fin.append
    (fun j : Fin (m' + block) => leftNode (right := final.nNodes) j)
    (fun j : Fin m' => rightNode (left := m' + block) (final.outputs j))
  have hval : ((recursiveStep A L C).outputs i).val = xA.nNodes + (xLower.nNodes + (out i).val) := rfl
  rw [hval]
  have hA : xA.nNodes = m' + A.nNodes := rfl
  have hL : xLower.nNodes = (m' + m) + ((m' + m) + L.nNodes) := rfl
  rw [hA, hL]
  induction i using Fin.addCases with
  | left j =>
    simp only [out, Fin.append_left, leftNode_val]
    simp [recursiveOutputAddress]
    omega
  | right j =>
    simp only [out, Fin.append_right, rightNode_val]
    have hfinal : (final.outputs j).val = (m' + block) + (C.outputs j).val := rfl
    rw [hfinal]
    have hlt : m' + block + j.val < m' + block + m' := by have := j.isLt; omega
    simp only [recursiveOutputAddress, Fin.val_natAdd, show ¬ m' + block + j.val < m' + block by omega,
      ite_false, ite_eq_left hlt, Nat.add_sub_cancel_left, dite_eq_left j.isLt, Fin.eta]
    omega

end PCP.BGHSV05
