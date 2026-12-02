import Codes.Spielman.Systematic

/-!
# Shared fan-in-two circuits for local linear forms

`Codes.Spielman.LocalCircuit` computes each check bit of a systematic local code by an XOR
formula.  The recursive Spielman encoder needs the same check map as a shared-DAG circuit
(`SharedBinaryEncoderCircuit`).  This file builds it from wire circuits, parallel composition, and
one two-input XOR gate per input coordinate of each check, so a local code with `degree` message
bits and `checkLength` check bits costs at most `checkLength * degree` gates
(`systematicLocalCodeSharedCircuit_size_le`).  The main result,
`exists_strongSystematicSharedLocalCircuit`, provides such a circuit for the local code used with
the strong expanders.
-/

namespace Codes.Spielman

noncomputable section

open SharedBinaryEncoderCircuit
open PCP.DinurReingold

theorem no_transgen_self_of_edge_lt {inputs nodes : ℕ}
    (node : Fin nodes → SharedNode inputs nodes)
    (hlt : ∀ u v, SharedNode.edgeTo node u v → (u : ℕ) < v) :
    ∀ g, ¬ Relation.TransGen (SharedNode.edgeTo node) g g := by
  intro g hcycle
  have hpath : ∀ (u v : Fin nodes),
      Relation.TransGen (SharedNode.edgeTo node) u v → (u : ℕ) < v := by
    intro u v h
    induction h with
    | single h => exact hlt _ _ h
    | tail h hnext ih => exact Nat.lt_trans ih (hlt _ _ hnext)
  exact (Nat.lt_irrefl _ (hpath g g hcycle))

/-- The gate-free circuit with one output that is constantly `false`. -/
def constFalseSharedCircuit (inputs : ℕ) : SharedBinaryEncoderCircuit inputs 1 where
  nNodes := inputs + 1
  node := Fin.lastCases (SharedNode.const false) (fun i => SharedNode.var i)
  gates := ∅
  outputs := fun _ => Fin.last inputs
  gates_are_gates := by simp [SharedNode.isGate]
  gates_complete := by
    intro g
    refine Fin.lastCases ?_ ?_ g
    · intro hg
      have hfalse : False := by
        simp [Fin.lastCases_last, SharedNode.isGate] at hg
      exact hfalse.elim
    · intro i hg
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.isGate] at hg
      exact hfalse.elim
  acyclic := by
    apply no_transgen_self_of_edge_lt
    intro u v
    refine Fin.lastCases ?_ ?_ v
    · intro hv
      have hfalse : False := by
        simp [Fin.lastCases_last, SharedNode.edgeTo] at hv
      exact hfalse.elim
    · intro i hv
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.edgeTo] at hv
      exact hfalse.elim

/-- The circuit with two inputs, one XOR gate, and output `x 0 ^^ x 1`. -/
def xorGateSharedCircuit : SharedBinaryEncoderCircuit 2 1 where
  nNodes := 3
  node := Fin.lastCases (SharedNode.xor ⟨0, by omega⟩ ⟨1, by omega⟩)
    (fun i => SharedNode.var i)
  gates := {Fin.last 2}
  outputs := fun _ => Fin.last 2
  gates_are_gates := by
    intro g hg
    simp only [Finset.mem_singleton] at hg
    subst g
    norm_num [Fin.lastCases, SharedNode.isGate]
  gates_complete := by
    intro g
    refine Fin.lastCases ?_ ?_ g
    · intro hg
      simp
    · intro i hg
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.isGate] at hg
      exact hfalse.elim
  acyclic := by
    apply no_transgen_self_of_edge_lt
    intro u v
    refine Fin.lastCases ?_ ?_ v
    · intro hv
      fin_cases u
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo] at hv
    · intro i hv
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.edgeTo] at hv
      exact hfalse.elim

theorem constFalseSharedCircuit_eval (inputs : ℕ) (x : Fin inputs → Bool) :
    (constFalseSharedCircuit inputs).evalOutputs x = fun _ => false := by
  funext j
  rw [evalOutputs_apply, eval_eq]
  simp [constFalseSharedCircuit]

@[simp] theorem xorGateSharedCircuit_nNodes : xorGateSharedCircuit.nNodes = 3 := rfl

theorem xorGateSharedCircuit_eval (x : Fin 2 → Bool) :
    (xorGateSharedCircuit).evalOutputs x = fun _ => x 0 ^^ x 1 := by
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp only [SharedBinaryEncoderCircuit.evalOutputs]
  change xorGateSharedCircuit.eval x (xorGateSharedCircuit.outputs 0) = (x 0 ^^ x 1)
  have hout : xorGateSharedCircuit.outputs 0 =
      Fin.cast (by rfl) (Fin.last 2) := by
    rfl
  rw [hout]
  rw [eval_eq]
  have hnode : xorGateSharedCircuit.node
      (Fin.cast (by rfl) (Fin.last 2)) =
      SharedNode.xor
        (Fin.cast (by rfl)
          (Fin.castSucc (⟨0, by omega⟩ : Fin 2)))
        (Fin.cast (by rfl)
          (Fin.castSucc (⟨1, by omega⟩ : Fin 2))) := by
    dsimp [xorGateSharedCircuit]
    have hlast : (2 : Fin 3) = Fin.last 2 := by
      ext
      rfl
    rw [hlast]
    rw [Fin.lastCases_last]
  rw [hnode]
  have h0 : xorGateSharedCircuit.eval x
      (Fin.cast (by rfl)
        (Fin.castSucc (⟨0, by omega⟩ : Fin 2))) = x 0 := by
    rw [eval_eq]
    dsimp [xorGateSharedCircuit]
    have hzero : (0 : Fin 3) = Fin.castSucc (0 : Fin 2) := by
      ext
      rfl
    simp only [hzero, Fin.lastCases_castSucc]
  have h1 : xorGateSharedCircuit.eval x
      (Fin.cast (by rfl)
        (Fin.castSucc (⟨1, by omega⟩ : Fin 2))) = x 1 := by
    rw [eval_eq]
    dsimp [xorGateSharedCircuit]
    have hone : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := by
      ext
      rfl
    simp only [hone, Fin.lastCases_castSucc]
  simp only [h0, h1]

theorem constFalseSharedCircuit_size (inputs : ℕ) :
    (constFalseSharedCircuit inputs).size = 0 := by
  rfl

theorem xorGateSharedCircuit_size : xorGateSharedCircuit.size = 1 := by
  rfl

/-- A circuit computing the binary linear form `xorLinearValue c`, i.e. the XOR of the input bits
selected by `c`, using one XOR gate per input coordinate. -/
def xorLinearSharedCircuit : {n : ℕ} → (Fin n → Bool) →
    SharedBinaryEncoderCircuit n 1
  | 0, _ => constFalseSharedCircuit 0
  | n + 1, c =>
      let head : SharedBinaryEncoderCircuit (n + 1) 1 :=
        if c 0 then wireCircuit (fun _ => 0) else constFalseSharedCircuit (n + 1)
      let tail : SharedBinaryEncoderCircuit (n + 1) 1 :=
        compose (wireCircuit (fun i : Fin n => i.succ))
          (xorLinearSharedCircuit (fun i => c i.succ))
      compose (parallel head tail) xorGateSharedCircuit

theorem xorLinearSharedCircuit_eval {n : ℕ} (c : Fin n → Bool) (x : Fin n → Bool) :
    (xorLinearSharedCircuit c).evalOutputs x = fun _ => xorLinearValue c x := by
  induction n with
  | zero =>
      funext j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      rw [xorLinearSharedCircuit, evalOutputs_apply, eval_eq]
      rfl
  | succ n ih =>
      funext j
      simp only [xorLinearSharedCircuit]
      rw [compose_evalOutputs, xorGateSharedCircuit_eval]
      simp only [   Fin.isValue]
      by_cases h : c 0
      · simp only [h, ite_true, wireCircuit_evalOutputs, parallel_evalOutputs,
          compose_evalOutputs,  ]
        rw [ih]
        simp [Fin.append, Fin.addCases, xorLinearValue, h]
      · simp only [h,   parallel_evalOutputs,
          compose_evalOutputs,  ]
        rw [wireCircuit_evalOutputs]
        rw [ih]
        simp [Fin.append, Fin.addCases, xorLinearValue, h,
          constFalseSharedCircuit, eval_eq]

theorem xorLinearSharedCircuit_size_le {n : ℕ} (c : Fin n → Bool) :
    (xorLinearSharedCircuit c).size ≤ n := by
  induction n with
  | zero => simp [xorLinearSharedCircuit, constFalseSharedCircuit_size]
  | succ n ih =>
      have htail := ih (fun i => c i.succ)
      simp only [xorLinearSharedCircuit, compose_size, parallel_size,
        wireCircuit_size, xorGateSharedCircuit_size]
      split
      · simp only [wireCircuit_size]
        omega
      · simp only [constFalseSharedCircuit_size]
        omega

/-- The parallel composition of the circuits `xorLinearSharedCircuit (c j)`, one per output `j`:
it computes the `𝔽₂`-linear map with coefficient rows `c`. -/
def parallelXorLinearSharedCircuit {inputs : ℕ} : {outputs : ℕ} →
    (Fin outputs → Fin inputs → Bool) → SharedBinaryEncoderCircuit inputs outputs
  | 0, _ => wireCircuit (fun i : Fin 0 => Fin.elim0 i)
  | outputs + 1, c =>
      parallel (parallelXorLinearSharedCircuit (fun j => c j.castSucc))
        (xorLinearSharedCircuit (fun i => c (Fin.last outputs) i))

theorem parallelXorLinearSharedCircuit_eval {inputs outputs : ℕ}
    (c : Fin outputs → Fin inputs → Bool) (x : Fin inputs → Bool) :
    (parallelXorLinearSharedCircuit c).evalOutputs x =
      fun j => xorLinearValue (c j) x := by
  induction outputs with
  | zero =>
      funext j
      exact Fin.elim0 j
  | succ outputs ih =>
      funext j
      induction j using Fin.addCases with
      | left j =>
          change (parallel (parallelXorLinearSharedCircuit (fun j => c j.castSucc))
            (xorLinearSharedCircuit (fun i => c (Fin.last outputs) i))).evalOutputs x
              (Fin.castAdd 1 j) = _
          rw [parallel_evalOutputs]
          simpa [Fin.append_left, Fin.castAdd, Fin.castSucc] using
            congrFun (ih (fun j => c j.castSucc)) j
      | right j =>
          have hj : j = 0 := Fin.eq_zero j
          subst j
          change (parallel (parallelXorLinearSharedCircuit (fun j => c j.castSucc))
            (xorLinearSharedCircuit (fun i => c (Fin.last outputs) i))).evalOutputs x
              (Fin.natAdd outputs 0) = xorLinearValue (c (Fin.last outputs)) x
          rw [parallel_evalOutputs]
          simpa [Fin.append_right] using
            congrFun (xorLinearSharedCircuit_eval
              (fun i => c (Fin.last outputs) i) x) 0

theorem parallelXorLinearSharedCircuit_size_le {inputs outputs : ℕ}
    (c : Fin outputs → Fin inputs → Bool) :
    (parallelXorLinearSharedCircuit c).size ≤ outputs * inputs := by
  induction outputs with
  | zero => simp [parallelXorLinearSharedCircuit, wireCircuit_size]
  | succ outputs ih =>
      have htail := ih (fun j => c j.castSucc)
      have hhead := xorLinearSharedCircuit_size_le (fun i => c (Fin.last outputs) i)
      simp only [parallelXorLinearSharedCircuit, parallel_size]
      simpa [Nat.add_mul] using Nat.add_le_add htail hhead

/-- The shared circuit computing the check bits of `systematicLocalCode S I ...`: output `j` is the
linear form given by the `j`-th check coordinate of the systematic encoder. -/
noncomputable def systematicLocalCodeSharedCircuit
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength) :
    SharedBinaryEncoderCircuit degree checkLength :=
  parallelXorLinearSharedCircuit (fun j i =>
    boolOfBit (systematicCheckLinear S I hdim hIcard hsep hJcard j
      (Pi.single i 1)))

theorem systematicLocalCodeSharedCircuit_eval
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength)
    (x : Fin degree → Bool) :
    (systematicLocalCodeSharedCircuit S I hdim hIcard hsep hJcard).evalOutputs x =
      (systematicLocalCode S I hdim hIcard hsep hJcard).check x := by
  rw [systematicLocalCodeSharedCircuit, parallelXorLinearSharedCircuit_eval]
  funext j
  have hj := congrFun (systematicCheckCircuit_eval S I hdim hIcard hsep hJcard x) j
  change (xorLinearCircuit (fun i =>
    boolOfBit (systematicCheckLinear S I hdim hIcard hsep hJcard j (Pi.single i 1)))).eval x = _ at hj
  rw [xorLinearCircuit_eval] at hj
  simpa [systematicLocalCode] using hj

theorem systematicLocalCodeSharedCircuit_size_le
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength) :
    (systematicLocalCodeSharedCircuit S I hdim hIcard hsep hJcard).size ≤
      checkLength * degree := by
  exact parallelXorLinearSharedCircuit_size_le _

/-- For some `n ≥ 1` with `strongFiberDegree = 1024 * n`, there is a systematic local code with
`strongFiberDegree` message bits and `256 * n - 1` check bits, together with a shared circuit of
size at most `(256 * n - 1) * strongFiberDegree` computing its check bits. -/
theorem exists_strongSystematicSharedLocalCircuit :
    ∃ (n : ℕ)
      (S : Submodule (ZMod 2)
        (Fin (strongFiberDegree + (256 * n - 1)) → ZMod 2))
      (I : Finset (Fin (strongFiberDegree + (256 * n - 1))))
      (hdim : Module.finrank (ZMod 2) S = strongFiberDegree)
      (hIcard : I.card = strongFiberDegree)
      (hsep : SeparatesOn S I)
      (hJcard : Iᶜ.card = 256 * n - 1)
      (C : SharedBinaryEncoderCircuit strongFiberDegree (256 * n - 1)),
      strongFiberDegree = 1024 * n ∧
      1 ≤ n ∧
      C.evalOutputs = (systematicLocalCode S I hdim hIcard hsep hJcard).check ∧
      C.size ≤ (256 * n - 1) * strongFiberDegree := by
  obtain ⟨n, S, I, hn, hn1, hdim, hIcard, hJcard, hsep, -⟩ :=
    exists_strongSystematicLocalCode
  let C := systematicLocalCodeSharedCircuit S I hdim hIcard hsep hJcard
  refine ⟨n, S, I, hdim, hIcard, hsep, hJcard, C, hn, hn1, ?_, ?_⟩
  · funext x
    exact systematicLocalCodeSharedCircuit_eval S I hdim hIcard hsep hJcard x
  · exact systematicLocalCodeSharedCircuit_size_le S I hdim hIcard hsep hJcard

end
end Codes.Spielman
