import PCP.DHK.Machine.Circuit.FrontierConstant

/-! Frontier evaluation of variable references in a circuit environment. -/

namespace PCP.DHK.Encoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open PCP.HPS.QuadEq (readUnary readUnary_computableInPolyTime)

def evalCircuitVariable (p : ℕ) (env : List ℕ) (bits : List Bool) : Option (ℕ × List Bool) :=
  (readUnary bits).bind fun (index, tail) =>
    if index < env.length then some (env.getD index 0 % p, tail) else none

theorem evalAlgCircuitAux_variable {fuel p width : ℕ} {env : List ℕ}
    {bits rest : List Bool} (h : readUnary bits = some (0, rest)) :
    evalAlgCircuitAux (fuel + 1) p width env.length (fun i => env[i.val]) bits =
      evalCircuitVariable p env rest := by
  simp only [evalAlgCircuitAux, evalCircuitVariable, h, bind, Option.bind_some]
  cases hi : readUnary rest with
  | none => rfl
  | some value =>
    obtain ⟨i, tail⟩ := value
    by_cases hb : i < env.length
    · simp [Option.bind, hb]
    · simp [Option.bind, hb]

theorem evalCircuitVariable_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × List ℕ × List Bool => evalCircuitVariable x.1 x.2.1 x.2.2)
      (encPair encNat (encPair (encList encNat) encBits)) (encOption (encPair encNat encBits)) := by
  let input := encPair encNat (encPair (encList encNat) encBits)
  let parsed := encPair encUnary encBits
  let out := encOption (encPair encNat encBits)
  have hsrc := snd encNat (encPair (encList encNat) encBits)
  have hdecode := readUnary_computableInPolyTime.comp hsrc.snd'
  have hgiven := fst input parsed
  have hread := snd input parsed
  have henv := hsrc.fst'.comp hgiven
  have hp := (fst encNat (encPair (encList encNat) encBits)).comp hgiven
  have hval := binary_mod' (listGetDWithInput henv hread.fst' 0) hp
  have hbound := unary_lt' hread.fst' ((length encNat).comp henv)
  have hbranch : ComputableInPolyTime
      (fun x : (ℕ × List ℕ × List Bool) × (ℕ × List Bool) =>
        if x.2.1 < x.1.2.1.length then some (x.1.2.1.getD x.2.1 0 % x.1.1, x.2.2)
        else none) (encPair input parsed) out := by
    apply (ite' hbound ((optionSome _).comp (hval.prod hread.snd')) (const none)).of_enc_eq
    intro x
    simp [out, Function.comp_apply]
  apply (hdecode.optionElimWithInput (body := fun x q =>
    if q.1 < x.2.1.length then some (x.2.1.getD q.1 0 % x.1, q.2) else none)
    (const none) hbranch).of_enc_eq
  intro x
  cases hd : readUnary x.2.2 <;> simp [evalCircuitVariable, hd, out, Function.comp_apply]

end PCP.DHK.Encoding
