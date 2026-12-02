import PCP.BGHSV05.Machine.EccStage.Words
import PCP.BGHSV05.Machine.Transducer.LiveLayering

/-! The layered-program specifications for the Spielman ECC encoder. -/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.VariableLength

noncomputable section

/-! ### 1. The adapter layer

`eccStar D m u` interleaves the level tag with the encoder output, and `eccStarPadded` repeats the
result periodically and pads with `false`.  Both are *positional*: at fixed `(t, m)` every output
bit is either a fixed constant or a copy of a fixed encoder output bit.  That is exactly a layer of
`LayerGate`s. -/

/-- The gate serving position `j` of one `eccStar` block: odd positions copy the encoder output,
even positions are the (level-determined) tag constants. -/
def eccStarBlockGate (D : StrongRecursiveData) (m j : ℕ) : LayerGate :=
  if h : j / 2 < spielmanSystematicBlockLength D (dyadicScale m) then
    if j % 2 = 1 then LayerGate.copy (j / 2)
    else LayerGate.const (eccStarTag D m ⟨j / 2, h⟩)
  else LayerGate.const false

/-- The gate serving position `i` of the padded codeword: the block gate at `i % L` inside the
repeated region, and a constant `false` in the zero-padded tail. -/
def eccStarAdapterGate (D : StrongRecursiveData) (t m i : ℕ) : LayerGate :=
  if i < repeatCount t (eccStarLength D m) * eccStarLength D m then
    eccStarBlockGate D m (i % eccStarLength D m)
  else LayerGate.const false

/-- The adapter layer: the tag interleaving and the repeat padding of `eccStarPadded`, as one
layer of `2 * t` gates (gate `i` is `eccStarAdapterGate D t m i`). -/
def eccStarAdapterLayer (D : StrongRecursiveData) (t m : ℕ) : List LayerGate :=
  List.ofFn fun i : Fin (2 * t) => eccStarAdapterGate D t m i

theorem eval_eccStarBlockGate (D : StrongRecursiveData) {m : ℕ} (u : Fin m → Bool)
    {j : ℕ} (hj : j < eccStarLength D m) :
    LayerGate.eval (List.ofFn (eccStarData D m u)) (eccStarBlockGate D m j) =
      eccStar D m u ⟨j, hj⟩ := by
  have hjK : j / 2 < spielmanSystematicBlockLength D (dyadicScale m) := by
    have : j < spielmanSystematicBlockLength D (dyadicScale m) +
        spielmanSystematicBlockLength D (dyadicScale m) := hj
    omega
  have hstar : eccStar D m u ⟨j, hj⟩ =
      interleaveWord (eccStarTag D m) (eccStarData D m u)
        ⟨j, by
          have : j < spielmanSystematicBlockLength D (dyadicScale m) +
              spielmanSystematicBlockLength D (dyadicScale m) := hj
          omega⟩ := rfl
  rw [hstar, eccStarBlockGate, dite_eq_left hjK]
  by_cases hpar : j % 2 = 1
  · rw [ite_eq_left hpar]
    have hne : ¬ (j % 2 = 0) := by omega
    simp only [LayerGate.eval, interleaveWord, dite_eq_right hne]
    exact getD_ofFn (eccStarData D m u) ⟨j / 2, hjK⟩
  · rw [ite_eq_right hpar]
    have heq : j % 2 = 0 := by omega
    simp [LayerGate.eval, interleaveWord, heq]

theorem eval_eccStarAdapterGate (D : StrongRecursiveData) {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) (i : Fin (2 * t)) :
    LayerGate.eval (List.ofFn (eccStarData D m u)) (eccStarAdapterGate D t m i) =
      eccStarPadded D t m hL u i := by
  set L := eccStarLength D m with hLdef
  set q := repeatCount t L with hqdef
  have hLpos : 0 < L := eccStarLength_pos D m
  have hq : q * L ≤ 2 * t := repeatCount_mul_le hLpos hL
  have hpad : eccStarPadded D t m hL u i =
      (Fin.append (periodicWord (k := q) hLpos (eccStar D m u))
        (fun _ : Fin (2 * t - q * L) => false)) (Fin.cast (Nat.add_sub_of_le hq).symm i) := rfl
  rw [hpad, eccStarAdapterGate]
  by_cases hlt : (i : ℕ) < q * L
  · rw [ite_eq_left hlt]
    have hcast : (Fin.cast (Nat.add_sub_of_le hq).symm i) =
        Fin.castAdd (2 * t - q * L) (⟨(i : ℕ), hlt⟩ : Fin (q * L)) := by
      apply Fin.ext; rfl
    rw [hcast, Fin.append_left]
    exact eval_eccStarBlockGate D u (Nat.mod_lt _ hLpos)
  · rw [ite_eq_right hlt]
    have hcast : (Fin.cast (Nat.add_sub_of_le hq).symm i) =
        Fin.natAdd (q * L) (⟨(i : ℕ) - q * L, by omega⟩ : Fin (2 * t - q * L)) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    rw [hcast, Fin.append_right]
    rfl

/-! ### 2. The whole encoder as one layered program

Two layerings of the same circuit, differing only in which nodes each layer contains. The
node-indexed one is `eccStarProgramOfNodes`; it is quadratic and appears only for its lower bound.
The request word uses `eccStarProgram`, built on `circuitLiveProgram`. -/

/-- The layered program computing `eccStarPadded D t m` from the self-delimiting payload: the
Spielman systematic circuit, layered **by its live nodes**, with the adapter layer on top. -/
def eccStarProgram (D : StrongRecursiveData) (t m : ℕ) : LayeredProgram :=
  circuitLiveProgram (spielmanSystematicCircuit D (dyadicScale m)) ++
    [eccStarAdapterLayer D t m]

theorem eccStarProgram_eval (D : StrongRecursiveData) {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) :
    (eccStarProgram D t m).eval
        (List.ofFn (selfDelimitingPayload (N := dyadicScale m) u)) =
      List.ofFn (eccStarPadded D t m hL u) := by
  have hcirc :
      (circuitLiveProgram (spielmanSystematicCircuit D (dyadicScale m))).eval
          (List.ofFn (selfDelimitingPayload (N := dyadicScale m) u)) =
        List.ofFn (eccStarData D m u) := by
    rw [circuitLiveProgram_eval]
    rw [spielmanSystematicCircuit_eval]
    rfl
  rw [eccStarProgram, LayeredProgram.eval_append, hcirc]
  change (eccStarAdapterLayer D t m).map (LayerGate.eval (List.ofFn (eccStarData D m u))) = _
  rw [eccStarAdapterLayer, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => eval_eccStarAdapterGate D hL u i)

/-- The node-indexed layering, used for the lower bound `length_eccStarRequestOfNodes_ge`. -/
def eccStarProgramOfNodes (D : StrongRecursiveData) (t m : ℕ) : LayeredProgram :=
  circuitLayeredProgram (spielmanSystematicCircuit D (dyadicScale m)) ++
    [eccStarAdapterLayer D t m]

theorem eccStarProgramOfNodes_eval (D : StrongRecursiveData) {t m : ℕ}
    (hL : eccStarLength D m ≤ t) (u : Fin m → Bool) :
    (eccStarProgramOfNodes D t m).eval
        (List.ofFn (selfDelimitingPayload (N := dyadicScale m) u)) =
      List.ofFn (eccStarPadded D t m hL u) := by
  have hcirc :
      (circuitLayeredProgram (spielmanSystematicCircuit D (dyadicScale m))).eval
          (List.ofFn (selfDelimitingPayload (N := dyadicScale m) u)) =
        List.ofFn (eccStarData D m u) := by
    rw [circuitLayeredProgram_eval]
    rw [spielmanSystematicCircuit_eval]
    rfl
  rw [eccStarProgramOfNodes, LayeredProgram.eval_append, hcirc]
  change (eccStarAdapterLayer D t m).map (LayerGate.eval (List.ofFn (eccStarData D m u))) = _
  rw [eccStarAdapterLayer, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => eval_eccStarAdapterGate D hL u i)

/-! ### 3. The request word

The generator machine `exists_eccStarRequestTM` (`PCP.BGHSV05.EccStar.Generator`) writes exactly
`eccStarRequest`. -/

/-- The layered-evaluator request that computes `eccStarEncodeList D` on the input word `bits`:
on `bits = 1^t 0 u` with `eccStarLength D |u| ≤ t`, the encoded program `eccStarProgram D t |u|`
followed by the self-delimiting payload of `u`; otherwise the empty request. -/
def eccStarRequest (D : StrongRecursiveData) (bits : List Bool) : List Bool :=
  match bghsv2DecodeUnary bits with
  | none => encodeRequest [] []
  | some (t, u) =>
      if eccStarLength D u.length ≤ t then
        encodeRequest (eccStarProgram D t u.length)
          (List.ofFn (selfDelimitingPayload (N := dyadicScale u.length) u.get))
      else encodeRequest [] []

/-- **The reduction.**  Evaluating the request word gives the padded `eccStar` encoder. -/
theorem layeredEvalList_eccStarRequest (D : StrongRecursiveData) (bits : List Bool) :
    layeredEvalList (eccStarRequest D bits) = eccStarEncodeList D bits := by
  cases hdec : bghsv2DecodeUnary bits with
  | none =>
      simp only [eccStarRequest, eccStarEncodeList, hdec, layeredEvalList_encodeRequest]
      rfl
  | some p =>
      obtain ⟨t, u⟩ := p
      by_cases hL : eccStarLength D u.length ≤ t
      · simp only [eccStarRequest, eccStarEncodeList, hdec, hL, ↓reduceIte, ↓reduceDIte,
          layeredEvalList_encodeRequest]
        exact eccStarProgram_eval D hL u.get
      · simp only [eccStarRequest, eccStarEncodeList, hdec, hL, ↓reduceIte, ↓reduceDIte,
          layeredEvalList_encodeRequest]
        rfl

theorem eccStarEncodeList_eq (D : StrongRecursiveData) :
    eccStarEncodeList D = layeredEvalList ∘ eccStarRequest D :=
  funext fun bits => (layeredEvalList_eccStarRequest D bits).symm

/-- The node-indexed request, used for the lower bound `length_eccStarRequestOfNodes_ge`. -/
def eccStarRequestOfNodes (D : StrongRecursiveData) (bits : List Bool) : List Bool :=
  match bghsv2DecodeUnary bits with
  | none => encodeRequest [] []
  | some (t, u) =>
      if eccStarLength D u.length ≤ t then
        encodeRequest (eccStarProgramOfNodes D t u.length)
          (List.ofFn (selfDelimitingPayload (N := dyadicScale u.length) u.get))
      else encodeRequest [] []

/-- **The reduction, node-indexed.**  Evaluating the node-indexed request is also the padded
`eccStar` encoder. -/
theorem layeredEvalList_eccStarRequestOfNodes (D : StrongRecursiveData) (bits : List Bool) :
    layeredEvalList (eccStarRequestOfNodes D bits) = eccStarEncodeList D bits := by
  cases hdec : bghsv2DecodeUnary bits with
  | none =>
      simp only [eccStarRequestOfNodes, eccStarEncodeList, hdec, layeredEvalList_encodeRequest]
      rfl
  | some p =>
      obtain ⟨t, u⟩ := p
      by_cases hL : eccStarLength D u.length ≤ t
      · simp only [eccStarRequestOfNodes, eccStarEncodeList, hdec, hL, ↓reduceIte, ↓reduceDIte,
          layeredEvalList_encodeRequest]
        exact eccStarProgramOfNodes_eval D hL u.get
      · simp only [eccStarRequestOfNodes, eccStarEncodeList, hdec, hL, ↓reduceIte, ↓reduceDIte,
          layeredEvalList_encodeRequest]
        rfl

theorem eccStarEncodeList_eq_ofNodes (D : StrongRecursiveData) :
    eccStarEncodeList D = layeredEvalList ∘ eccStarRequestOfNodes D :=
  funext fun bits => (layeredEvalList_eccStarRequestOfNodes D bits).symm

end

end PCP.BGHSV05
