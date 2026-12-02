import PCP.BGHSV05.Spec.QueryTransport

/-!
# Verifier transport through the encoded input (Lemma 7.5)

Lemma 7.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in
Polylogarithmic Time*, turns a verifier specification for the machine `\hat M` (which reads an
error-correcting encoding of the explicit input `(x,T,K)` followed by a padded repetition of the
implicit input) into a verifier specification for `M` itself. The semantic verifier
specifications of `PCP.BGHSV05.Core` are alphabet-generic; the query-routing circuit
`bghsv2TransportCircuit` of `PCP.BGHSV05.Spec.QueryTransport` is binary. This file introduces
verifier specifications whose query circuits are binary, builds the transported output
`bghsv2TransportOutput`, and proves that it inherits completeness
(`bghsv2Transport_completeness_fixed`) and robust soundness (`bghsv2Transport_soundness_fixed`).

The theorems are stated at one invocation `(x,T,K,t,T_U)` with `T_U = 400t`. Choosing `t`, the
universal-machine time `T_U` and the width function uniformly for a whole family of inputs is a
separate asymptotic step, not carried out here.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength

noncomputable section

/-! ### Binary verifier outputs and specifications -/

/-- An output quadruple `(x', T', k, Q)` of a verifier specification whose query map `Q` is a
binary circuit (`BinaryQueryCircuit`) of wire width `w`, with query targets in an oracle of length
`N`. -/
structure BinaryMachineSpecOutput (Alphabet : Type*) [Fintype Alphabet]
    (N w : ℕ) where
  x' : List Alphabet
  T' : ℕ
  Q : Sigma (fun k : ℕ => BinaryQueryCircuit Alphabet N k w)

namespace BinaryMachineSpecOutput

/-- Forget the binary circuit, keeping its semantic query map: the underlying
`MachineSpecOutput`. -/
def toMachine {Alphabet : Type*} [Fintype Alphabet] {N w : ℕ}
    (out : BinaryMachineSpecOutput Alphabet N w) : MachineSpecOutput Alphabet N where
  x' := out.x'
  T' := out.T'
  k := out.Q.1
  Q := out.Q.2.toMachine

end BinaryMachineSpecOutput

/-- A verifier specification in the sense of Definition 7.1 whose query maps are binary circuits:
for every admissible `(x,T,K)` and every random string `R` of `r(T)` bits, `run` returns a
`BinaryMachineSpecOutput` over the oracle of length `K + ℓ(T)` with wire width `width T`. -/
structure BinaryMachineVerifierSpecification
    (Alphabet : Type*) [Fintype Alphabet]
    (M M' : MachineSpecMachine Alphabet) (r ℓ width : ℕ → ℕ) where
  run : ∀ (x : List Alphabet) (T K : ℕ), T ≥ x.length + K →
    Fin (2 ^ r T) → BinaryMachineSpecOutput Alphabet (K + ℓ T) (width T)

namespace BinaryMachineVerifierSpecification

/-- The underlying semantic verifier specification (`MachineVerifierSpecification`), obtained by
forgetting the circuits. -/
def toSemantic {Alphabet : Type*} [Fintype Alphabet]
    {M M' : MachineSpecMachine Alphabet} {r ℓ width : ℕ → ℕ}
    (V : BinaryMachineVerifierSpecification Alphabet M M' r ℓ width) :
    MachineVerifierSpecification Alphabet M M' r ℓ :=
  { run := fun x T K hT R => (V.run x T K hT R).toMachine }

end BinaryMachineVerifierSpecification

/-! ### One concrete Lemma 7.5 output -/

/-- The output of the transported verifier on `(x,T,K)` and random string `R`, for Lemma 7.5.

It runs the verifier `Vhat` for `\hat M` on empty explicit input with time `400t` and implicit
input length `4t`, keeps its `x'` and `T'`, and replaces its query circuit by
`bghsv2TransportCircuit`, which sends each query to the implicit input `y` of `M`, to the proof,
or to a constant bit of the encoding of `(x,T,K)`. -/
def bghsv2TransportOutput
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (Vhat : BinaryMachineVerifierSpecification Bool (bghsv2HatMachine M) M' r ℓ width)
    (x : List Bool) (T K t : ℕ)
    (hKU : 400 * t ≥ ([] : List Bool).length + 4 * t)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hWidth : 4 * t + ℓ (400 * t) < 2 ^ width (400 * t))
    (E : TaggedQueryTargetEncoding Bool (K + ℓ (400 * t)) (width (400 * t)))
    (R : Fin (2 ^ r (400 * t))) :
    BinaryMachineSpecOutput Bool (K + ℓ (400 * t)) (width (400 * t)) :=
  let source := Vhat.run [] (400 * t) (4 * t) hKU R
  { x' := source.x'
    T' := source.T'
    Q := ⟨source.Q.1,
      bghsv2TransportCircuit hL hK hKt hWidth source.Q.2 E⟩ }

/-- The transported query circuit, evaluated on `(y, π)`, gives the same answers as `Vhat`'s query
circuit evaluated on `(\hat y, π)`, where `\hat y = bghsv2HatInput x T K t … y` is the encoded
implicit input of `\hat M`. -/
theorem bghsv2TransportOutput_queryAnswers
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (Vhat : BinaryMachineVerifierSpecification Bool (bghsv2HatMachine M) M' r ℓ width)
    (x : List Bool) (T K t : ℕ)
    (hKU : 400 * t ≥ ([] : List Bool).length + 4 * t)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hWidth : 4 * t + ℓ (400 * t) < 2 ^ width (400 * t))
    (E : TaggedQueryTargetEncoding Bool (K + ℓ (400 * t)) (width (400 * t)))
    (R : Fin (2 ^ r (400 * t)))
    (y : Fin K → Bool) (π : Fin (ℓ (400 * t)) → Bool)
    (i : Fin (Vhat.run [] (400 * t) (4 * t) hKU R).Q.1) :
    machineSpecQueryAnswers (Fin.append y π)
        (bghsv2TransportOutput Vhat x T K t hKU hL hK hKt hWidth E R).toMachine.Q i =
      machineSpecQueryAnswers
        (Fin.append (bghsv2HatInput x T K t hL hK hKt y) π)
        (Vhat.run [] (400 * t) (4 * t) hKU R).Q.2.toMachine i := by
  change machineSpecQueryAnswers (Fin.append y π)
      (bghsv2TransportCircuit hL hK hKt hWidth
        (Vhat.run [] (400 * t) (4 * t) hKU R).Q.2 E).toMachine i = _
  exact bghsv2TransportCircuit_queryAnswers hL hK hKt hWidth
    (Vhat.run [] (400 * t) (4 * t) hKU R).Q.2 E y π i

/-! ### Completeness transport at the paper's fixed invocation -/

/-- Completeness half of Lemma 7.5 at one invocation: if `Vhat` is complete for `\hat M` and
`M x T K y` holds, then a single proof `π` makes the target machine `M'` accept the answers of the
transported output for every random string. -/
theorem bghsv2Transport_completeness_fixed
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (Vhat : BinaryMachineVerifierSpecification Bool (bghsv2HatMachine M) M' r ℓ width)
    (hcomplete : MachineVerifierSpecification.Complete Vhat.toSemantic)
    (x : List Bool) (T K t : ℕ)
    (hKU : 400 * t ≥ ([] : List Bool).length + 4 * t)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hWidth : 4 * t + ℓ (400 * t) < 2 ^ width (400 * t))
    (E : TaggedQueryTargetEncoding Bool (K + ℓ (400 * t)) (width (400 * t)))
    (y : Fin K → Bool) (hM : M x T K y) :
    ∃ π : Fin (ℓ (400 * t)) → Bool, ∀ R,
      let out := bghsv2TransportOutput Vhat x T K t hKU hL hK hKt hWidth E R
      M' out.x' out.T' out.Q.1
        (machineSpecQueryAnswers (Fin.append y π) out.Q.2.toMachine) := by
  let yHat := bghsv2HatInput x T K t hL hK hKt y
  have hHat : bghsv2HatMachine M [] (400 * t) (4 * t) yHat := by
    exact bghsv2HatMachine_accepts_of_base M x T K t hL hK hKt y hM
  obtain ⟨π, hπ⟩ := hcomplete [] (400 * t) (4 * t) hKU yHat hHat
  refine ⟨π, ?_⟩
  intro R
  let source := Vhat.run [] (400 * t) (4 * t) hKU R
  let out := bghsv2TransportOutput Vhat x T K t hKU hL hK hKt hWidth E R
  have hsource := hπ R
  change M' out.x' out.T' out.Q.1
      (machineSpecQueryAnswers (Fin.append y π) out.Q.2.toMachine)
  have hq : machineSpecQueryAnswers (Fin.append y π) out.Q.2.toMachine =
      machineSpecQueryAnswers (Fin.append yHat π) source.Q.2.toMachine := by
    funext i
    exact bghsv2TransportOutput_queryAnswers Vhat x T K t hKU hL hK hKt
      hWidth E R y π i
  rw [hq]
  dsimp [out, bghsv2TransportOutput, source, BinaryMachineSpecOutput.toMachine]
  simpa [BinaryMachineVerifierSpecification.toSemantic, BinaryMachineSpecOutput.toMachine,
    machineSpecAppendOracle] using hsource

/-! ### Soundness transport at the paper's fixed invocation -/

/-- Soundness half of Lemma 7.5 at one invocation: if `Vhat` is `(δhat, shat, ρhat)`-robustly
sound for `\hat M`, `2 δhat(400t)` is below the relative distance constant of the padded code,
and `y` is `4 δhat(400t)`-far from every `y'` accepted by `M x T K`, then for every proof `π`,
with probability at least `1 - shat(400t)` over `R`, the answers of the transported output are
`ρhat(400t)`-far from every answer string accepted by `M'`. -/
theorem bghsv2Transport_soundness_fixed
    {M M' : MachineSpecMachine Bool} {r ℓ width : ℕ → ℕ}
    (Vhat : BinaryMachineVerifierSpecification Bool (bghsv2HatMachine M) M' r ℓ width)
    (δhat shat ρhat : ℕ → ℝ)
    (hrobust : MachineVerifierSpecification.RobustSoundness Vhat.toSemantic δhat shat ρhat)
    (x : List Bool) (T K t : ℕ)
    (hKU : 400 * t ≥ ([] : List Bool).length + 4 * t)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage x T K).length ≤ t)
    (hK : 0 < K) (hKt : K ≤ t)
    (hWidth : 4 * t + ℓ (400 * t) < 2 ^ width (400 * t))
    (E : TaggedQueryTargetEncoding Bool (K + ℓ (400 * t)) (width (400 * t)))
    (hδη : 2 * δhat (400 * t) < bghsv2EccPaddedDistanceConstant)
    (y : Fin K → Bool)
    (hfar : MachineVerifierSpecification.IsFarFromMachine M x T K y
      (4 * δhat (400 * t)))
    (π : Fin (ℓ (400 * t)) → Bool) :
    1 - shat (400 * t) ≤ Probability.eventProb (fun R =>
      let out := bghsv2TransportOutput Vhat x T K t hKU hL hK hKt hWidth E R
      MachineVerifierSpecification.IsFarFromAcceptedAnswers M' out.x' out.T' out.Q.1
        (machineSpecQueryAnswers (Fin.append y π) out.Q.2.toMachine)
        (ρhat (400 * t))) := by
  have hfarHat := bghsv2HatMachine_isFar_of_isFar hL hK hKt
    (δhat (400 * t)) hδη y hfar
  have hsource := hrobust [] (400 * t) (4 * t) hKU
    (bghsv2HatInput x T K t hL hK hKt y) hfarHat π
  have hevent :
      (fun R =>
        let out := bghsv2TransportOutput Vhat x T K t hKU hL hK hKt hWidth E R
        MachineVerifierSpecification.IsFarFromAcceptedAnswers M' out.x' out.T' out.Q.1
          (machineSpecQueryAnswers (Fin.append y π) out.Q.2.toMachine)
          (ρhat (400 * t))) =
      (fun R =>
        let source := Vhat.run [] (400 * t) (4 * t) hKU R
        MachineVerifierSpecification.IsFarFromAcceptedAnswers M' source.x' source.T'
          source.Q.1
          (machineSpecQueryAnswers
            (Fin.append (bghsv2HatInput x T K t hL hK hKt y) π)
            source.Q.2.toMachine)
          (ρhat (400 * t))) := by
    funext R
    let source := Vhat.run [] (400 * t) (4 * t) hKU R
    let out := bghsv2TransportOutput Vhat x T K t hKU hL hK hKt hWidth E R
    have hq : machineSpecQueryAnswers (Fin.append y π)
          (bghsv2TransportCircuit hL hK hKt hWidth source.Q.2 E).toMachine =
        machineSpecQueryAnswers
          (Fin.append (bghsv2HatInput x T K t hL hK hKt y) π)
          source.Q.2.toMachine := by
      funext i
      exact bghsv2TransportCircuit_queryAnswers hL hK hKt hWidth source.Q.2 E y π i
    dsimp [out, bghsv2TransportOutput, source]
    rw [hq]
  rw [hevent]
  exact hsource

end
end
end PCP.BGHSV05
