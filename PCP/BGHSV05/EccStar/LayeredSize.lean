import PCP.BGHSV05.EccStar.LayeredProgram
import PCP.BGHSV05.Machine.Transducer.NodeCount

/-! Size bounds for the requests accepted by the layered ECC evaluator. -/

namespace PCP.BGHSV05

open Codes.Spielman Codes.Spielman.VariableLength

noncomputable section

/-! ### 4. How long the request word is

A transducer running in time `T` can only produce outputs of length `≤ T`, because
`Tape.HasOutput` forces every output cell to be written and a head advances one cell per step. So
the length of the word has to be measured. For the node-indexed layering it is too long.

`circuitLayeredProgram` is indexed by `nNodes`: **every layer has one gate per node**, alias
nodes included, since a node already computed has to be passed on by a `copy` gate.  And
`nNodes` is *quadratic*: `PCP.BGHSV05.spielmanSystematicCircuit_nNodes_ge_sq` proves

  `2 * N * N ≤ strongFiberDegree * (spielmanSystematicCircuit D N).nNodes`

for every `StrongRecursiveData` and `N ≠ 0`, because `tannerNeighborhoodCircuit G C v =
compose (wireCircuit (G.neighborhood v)) C` allocates one `SharedNode.var` alias per
`(vertex, message position)` pair, and the expander's vertex count is itself `Θ(M)`.
`spielmanSystematicCircuit_size_le` does not see this: it counts only `gates`, and the aliases
have none. -/

/-- **The node-indexed request word is quadratic (per unit of circuit depth).**  Combining
`length_encodeRequest_ge`, `circuitLayeredProgram_size_ge` and the quadratic node count. -/
theorem length_eccStarRequestOfNodes_ge (D : StrongRecursiveData) {bits : List Bool} {t : ℕ}
    {u : List Bool} (hdec : bghsv2DecodeUnary bits = some (t, u))
    (hL : eccStarLength D u.length ≤ t) :
    4 * dyadicScale u.length * dyadicScale u.length *
        circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length)) ≤
      strongFiberDegree * (eccStarRequestOfNodes D bits).length := by
  have hNpos : dyadicScale u.length ≠ 0 := (dyadicScale_pos u.length).ne'
  have hreq : eccStarRequestOfNodes D bits =
      encodeRequest (eccStarProgramOfNodes D t u.length)
        (List.ofFn (selfDelimitingPayload (N := dyadicScale u.length) u.get)) := by
    simp only [eccStarRequestOfNodes, hdec, hL, ↓reduceIte]
  have hsize : circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length)) *
      (spielmanSystematicCircuit D (dyadicScale u.length)).nNodes ≤
      (eccStarProgramOfNodes D t u.length).size := by
    have h := circuitLayeredProgram_size_ge (spielmanSystematicCircuit D (dyadicScale u.length))
    simp only [eccStarProgramOfNodes, LayeredProgram.size, List.map_append, List.sum_append] at h ⊢
    omega
  have hbits : 2 * (eccStarProgramOfNodes D t u.length).size ≤ (eccStarRequestOfNodes D bits).length := by
    rw [hreq]; exact length_encodeRequest_ge _ _
  have hnodes : 2 * dyadicScale u.length * dyadicScale u.length ≤
      strongFiberDegree * (spielmanSystematicCircuit D (dyadicScale u.length)).nNodes :=
    spielmanSystematicCircuit_nNodes_ge_sq D hNpos
  calc 4 * dyadicScale u.length * dyadicScale u.length *
        circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length))
      = (2 * dyadicScale u.length * dyadicScale u.length) *
          (2 * circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length))) := by ring
    _ ≤ (strongFiberDegree * (spielmanSystematicCircuit D (dyadicScale u.length)).nNodes) *
          (2 * circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length))) :=
        Nat.mul_le_mul_right _ hnodes
    _ = strongFiberDegree * (2 * (circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length)) *
          (spielmanSystematicCircuit D (dyadicScale u.length)).nNodes)) := by ring
    _ ≤ strongFiberDegree * (2 * (eccStarProgramOfNodes D t u.length).size) :=
        Nat.mul_le_mul_left _ (by omega)
    _ ≤ strongFiberDegree * (eccStarRequestOfNodes D bits).length :=
        Nat.mul_le_mul_left _ hbits

/-! ### 4b. The upper bound for the live-node layering

The same measurement for `eccStarRequest`, which is built on `circuitLiveProgram`.  Nothing here
is quadratic: the program has `circuitDepth C * liveCount C + outputs + 2 * t` gates and
`circuitDepth C + 2` layers, and `length_encodeRequest_le` charges `natFieldWidth M = Θ(log M)`
bits per field. -/

theorem gateBounded_eccStarBlockGate (D : StrongRecursiveData) {m M : ℕ}
    (hM : spielmanSystematicBlockLength D (dyadicScale m) ≤ M) (j : ℕ) :
    GateBounded M (eccStarBlockGate D m j) := by
  unfold eccStarBlockGate
  by_cases h : j / 2 < spielmanSystematicBlockLength D (dyadicScale m)
  · rw [dite_eq_left h]
    by_cases hp : j % 2 = 1
    · exact ⟨by rw [ite_eq_left hp]; simp only [LayerGate.args]; omega,
        by rw [ite_eq_left hp]; simp [LayerGate.args]⟩
    · exact ⟨by rw [ite_eq_right hp]; simp [LayerGate.args],
        by rw [ite_eq_right hp]; simp [LayerGate.args]⟩
  · rw [dite_eq_right h]
    exact ⟨by simp [LayerGate.args], by simp [LayerGate.args]⟩

theorem gateBounded_eccStarAdapterGate (D : StrongRecursiveData) {t m M : ℕ}
    (hM : spielmanSystematicBlockLength D (dyadicScale m) ≤ M) (i : ℕ) :
    GateBounded M (eccStarAdapterGate D t m i) := by
  unfold eccStarAdapterGate
  split
  · exact gateBounded_eccStarBlockGate D hM _
  · exact ⟨by simp [LayerGate.args], by simp [LayerGate.args]⟩

@[simp] theorem length_eccStarAdapterLayer (D : StrongRecursiveData) (t m : ℕ) :
    (eccStarAdapterLayer D t m).length = 2 * t := by
  simp [eccStarAdapterLayer]

theorem eccStarProgram_depth (D : StrongRecursiveData) (t m : ℕ) :
    (eccStarProgram D t m).depth =
      circuitDepth (spielmanSystematicCircuit D (dyadicScale m)) + 2 := by
  have h := circuitLiveProgram_depth (spielmanSystematicCircuit D (dyadicScale m))
  simp only [eccStarProgram, LayeredProgram.depth, List.length_append,
    List.length_singleton] at h ⊢
  omega

theorem eccStarProgram_size (D : StrongRecursiveData) (t m : ℕ) :
    (eccStarProgram D t m).size =
      circuitDepth (spielmanSystematicCircuit D (dyadicScale m)) *
          liveCount (spielmanSystematicCircuit D (dyadicScale m)) +
        spielmanSystematicBlockLength D (dyadicScale m) + 2 * t := by
  have h := circuitLiveProgram_size (spielmanSystematicCircuit D (dyadicScale m))
  simp only [eccStarProgram, LayeredProgram.size, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, length_eccStarAdapterLayer] at h ⊢
  omega

theorem length_of_mem_eccStarProgram (D : StrongRecursiveData) {t m M : ℕ}
    (hlive : liveCount (spielmanSystematicCircuit D (dyadicScale m)) ≤ M)
    (hout : spielmanSystematicBlockLength D (dyadicScale m) ≤ M) (hadapt : 2 * t ≤ M)
    {l : List LayerGate} (hl : l ∈ eccStarProgram D t m) :
    l.length ≤ M := by
  rcases List.mem_append.mp hl with h | h
  · exact length_of_mem_circuitLiveProgram _ hlive hout h
  · rw [List.mem_singleton] at h
    subst h
    simpa using hadapt

theorem gateBounded_of_mem_eccStarProgram (D : StrongRecursiveData) {t m M : ℕ}
    (hlive : liveCount (spielmanSystematicCircuit D (dyadicScale m)) ≤ M)
    (hin : dyadicScale m ≤ M)
    (hout : spielmanSystematicBlockLength D (dyadicScale m) ≤ M)
    {l : List LayerGate} (hl : l ∈ eccStarProgram D t m) {g : LayerGate} (hg : g ∈ l) :
    GateBounded M g := by
  rcases List.mem_append.mp hl with h | h
  · exact gateBounded_of_mem_circuitLiveProgram _ hlive hin h hg
  · rw [List.mem_singleton] at h
    subst h
    rw [eccStarAdapterLayer, List.mem_ofFn] at hg
    obtain ⟨i, rfl⟩ := hg
    exact gateBounded_eccStarAdapterGate D hout _

/-- **The request word, measured.**  With `M` bounding the live node count, the payload
width, the codeword length, the padded output length and the layer count, the request is

  `natFieldWidth M * (1 + (depth + 2) + 3 * (depth * liveCount + blockLength + 2t)) + N`

bits.  For `bghsv2EccData` at `t = Θ(l)`, `N = Θ(l)`, `depth = O(log l)` and `liveCount = O(N)`
this is `O(l · log² l)`, in contrast with the `Ω(N²)` lower bound
`length_eccStarRequestOfNodes_ge` for the node-indexed layering. -/
theorem length_eccStarRequest_le (D : StrongRecursiveData) {bits : List Bool} {t : ℕ}
    {u : List Bool} (hdec : bghsv2DecodeUnary bits = some (t, u))
    (hL : eccStarLength D u.length ≤ t) {M : ℕ} (hM : 4 ≤ M)
    (hlive : liveCount (spielmanSystematicCircuit D (dyadicScale u.length)) ≤ M)
    (hin : dyadicScale u.length ≤ M)
    (hout : spielmanSystematicBlockLength D (dyadicScale u.length) ≤ M)
    (hadapt : 2 * t ≤ M) :
    (eccStarRequest D bits).length ≤
      natFieldWidth M *
          (1 + (circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length)) + 2) +
            3 * (circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length)) *
                  liveCount (spielmanSystematicCircuit D (dyadicScale u.length)) +
                spielmanSystematicBlockLength D (dyadicScale u.length) + 2 * t)) +
        dyadicScale u.length := by
  have hreq : eccStarRequest D bits =
      encodeRequest (eccStarProgram D t u.length)
        (List.ofFn (selfDelimitingPayload (N := dyadicScale u.length) u.get)) := by
    simp only [eccStarRequest, hdec, hL, ↓reduceIte]
  have h := length_encodeRequest_le hM (eccStarProgram D t u.length)
    (List.ofFn (selfDelimitingPayload (N := dyadicScale u.length) u.get))
    (fun l hl => length_of_mem_eccStarProgram D hlive hout hadapt hl)
    (fun l hl g hg => gateBounded_of_mem_eccStarProgram D hlive hin hout hl hg)
  rw [eccStarProgram_depth, eccStarProgram_size] at h
  rw [hreq]
  simpa using h

/-! ### 7. The request word is quasi-linear

`length_eccStarRequest_le` is the measurement; this section bounds it in the form a transducer's
time bound has, `a * (l + 1) * (log₂(l + 1) + 1) ^ 2`.  It is the counterpart of
`length_eccStarRequestOfNodes_ge`: the live-node layering fits within the time bound.

Everything is linear or logarithmic in `l = |bits|`: the payload scale `N = dyadicScale m` and the
codeword length are `O(l)`, the layer count is `O(log l)`, the live node count is `O(l)`
(`exists_spielmanSystematicCircuit_liveCount_le`), and each encoded field is `O(log l)` bits. -/

/-- The systematic codeword is linear in the scale. -/
theorem spielmanSystematicBlockLength_le (D : StrongRecursiveData) (N : ℕ) :
    spielmanSystematicBlockLength D N ≤ (8 * D.n₀ + 1) * N := by
  have h := spielmanBlockLength_upper D N
  calc spielmanSystematicBlockLength D N = N + spielmanBlockLength D N := rfl
    _ ≤ N + 8 * D.n₀ * N := Nat.add_le_add_left h N
    _ = (8 * D.n₀ + 1) * N := by ring

/-- The unary tag makes the request length dominate both `t` and `|u|`. -/
theorem length_of_bghsv2DecodeUnary {bits u : List Bool} {t : ℕ}
    (hdec : bghsv2DecodeUnary bits = some (t, u)) :
    bits.length = t + 1 + u.length := by
  rw [bghsv2DecodeUnary_eq_some_iff.mp hdec]
  simp [bghsv2UnaryNat]
  omega

/-- One framed field of a numeral bounded by `K * (l + 1)` is `O(log l)` bits. -/
theorem natFieldWidth_le_of_linear {M K l : ℕ} (hM : M ≤ K * (l + 1)) :
    natFieldWidth M ≤ (2 * Nat.log 2 (K + 1) + 7) * (Nat.log 2 (l + 1) + 1) := by
  have hMle : M + 1 ≤ (K + 1) * (l + 1) := by
    have : (K + 1) * (l + 1) = K * (l + 1) + (l + 1) := by ring
    omega
  have hlog : Nat.log 2 (M + 1) ≤ Nat.log 2 (K + 1) + Nat.log 2 (l + 1) + 1 :=
    le_trans (Nat.log_mono_right hMle) (log_mul_le (by omega) (by omega))
  have key : 2 * (Nat.log 2 (K + 1) + Nat.log 2 (l + 1) + 1) + 2 + 1 ≤
      (2 * Nat.log 2 (K + 1) + 7) * (Nat.log 2 (l + 1) + 1) := by
    have hexp : (2 * Nat.log 2 (K + 1) + 7) * (Nat.log 2 (l + 1) + 1) =
        2 * Nat.log 2 (K + 1) * Nat.log 2 (l + 1) + 2 * Nat.log 2 (K + 1) +
          7 * Nat.log 2 (l + 1) + 7 := by ring
    omega
  simp only [natFieldWidth]
  omega

/-- The bracket `length_encodeRequest_le` multiplies `natFieldWidth` by, bounded by
`O(l · log l)`. -/
theorem eccStarRequestBracket_le {depth live block t l Lg B C₁ C₂ : ℕ}
    (hd : depth ≤ B * (Lg + 1)) (hlive : live ≤ C₁ * (l + 1))
    (hblock : block ≤ C₂ * (l + 1)) (ht : t ≤ l + 1) :
    1 + (depth + 2) + 3 * (depth * live + block + 2 * t) ≤
      (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) * ((l + 1) * (Lg + 1)) := by
  have hP : 1 ≤ (l + 1) * (Lg + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h3 : (3 : ℕ) ≤ 3 * ((l + 1) * (Lg + 1)) := by omega
  have hdl : depth ≤ B * ((l + 1) * (Lg + 1)) := by
    refine le_trans hd ?_
    have : B * (Lg + 1) ≤ B * ((l + 1) * (Lg + 1)) :=
      Nat.mul_le_mul_left B (Nat.le_mul_of_pos_left _ (by omega))
    exact this
  have hprod : depth * live ≤ (B * C₁) * ((l + 1) * (Lg + 1)) := by
    calc depth * live ≤ (B * (Lg + 1)) * (C₁ * (l + 1)) := Nat.mul_le_mul hd hlive
      _ = (B * C₁) * ((l + 1) * (Lg + 1)) := by ring
  have hb : block ≤ C₂ * ((l + 1) * (Lg + 1)) := by
    refine le_trans hblock (Nat.mul_le_mul_left C₂ ?_)
    exact Nat.le_mul_of_pos_right _ (by omega)
  have htt : t ≤ (l + 1) * (Lg + 1) := le_trans ht (Nat.le_mul_of_pos_right _ (by omega))
  calc 1 + (depth + 2) + 3 * (depth * live + block + 2 * t)
      = 3 + depth + 3 * (depth * live) + 3 * block + 6 * t := by ring
    _ ≤ 3 * ((l + 1) * (Lg + 1)) + B * ((l + 1) * (Lg + 1)) +
          3 * ((B * C₁) * ((l + 1) * (Lg + 1))) + 3 * (C₂ * ((l + 1) * (Lg + 1))) +
          6 * ((l + 1) * (Lg + 1)) := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h3 hdl)
          (Nat.mul_le_mul_left 3 hprod)) (Nat.mul_le_mul_left 3 hb))
          (Nat.mul_le_mul_left 6 htt)
    _ = (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) * ((l + 1) * (Lg + 1)) := by ring

/-- The whole measurement, once every ingredient has been bounded. -/
theorem eccStarRequestLength_arith {W depth live block t N l Lg A B C₁ C₂ : ℕ}
    (hW : W ≤ A * (Lg + 1)) (hd : depth ≤ B * (Lg + 1)) (hlive : live ≤ C₁ * (l + 1))
    (hblock : block ≤ C₂ * (l + 1)) (ht : t ≤ l + 1) (hN : N ≤ 4 * (l + 1)) :
    W * (1 + (depth + 2) + 3 * (depth * live + block + 2 * t)) + N ≤
      (A * (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) + 4) * (l + 1) * (Lg + 1) ^ 2 := by
  set E := 3 + B + 3 * (B * C₁) + 3 * C₂ + 6 with hE
  have hbr := eccStarRequestBracket_le (B := B) (C₁ := C₁) (C₂ := C₂) hd hlive hblock ht
  have h1 : W * (1 + (depth + 2) + 3 * (depth * live + block + 2 * t)) ≤
      (A * E) * ((l + 1) * (Lg + 1) ^ 2) := by
    calc W * (1 + (depth + 2) + 3 * (depth * live + block + 2 * t))
        ≤ (A * (Lg + 1)) * (E * ((l + 1) * (Lg + 1))) := Nat.mul_le_mul hW hbr
      _ = (A * E) * ((l + 1) * (Lg + 1) ^ 2) := by ring
  have h2 : N ≤ 4 * ((l + 1) * (Lg + 1) ^ 2) := by
    refine le_trans hN (Nat.mul_le_mul_left 4 ?_)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hsum : (A * E) * ((l + 1) * (Lg + 1) ^ 2) + 4 * ((l + 1) * (Lg + 1) ^ 2) =
      (A * E + 4) * (l + 1) * (Lg + 1) ^ 2 := by ring
  omega

/-- The Spielman layer count of a scale bounded by `4 * (l + 1)` is `O(log l)`. -/
theorem circuitDepth_le_log_of_scale_le (D : StrongRecursiveData) {N l : ℕ}
    (hN : N ≤ 4 * (l + 1)) :
    circuitDepth (spielmanSystematicCircuit D N) ≤
      (circuitDepth D.base + 1 + 4 * spielmanLevelDepth D) * (Nat.log 2 (l + 1) + 1) := by
  have hbase := spielmanSystematicCircuit_depth_le_log D N
  have hfour : Nat.log 2 4 = 2 := by norm_num
  have hlogN : Nat.log 2 N ≤ Nat.log 2 (l + 1) + 3 := by
    have h1 : Nat.log 2 N ≤ Nat.log 2 (4 * (l + 1)) := Nat.log_mono_right hN
    have h2 : Nat.log 2 (4 * (l + 1)) ≤ Nat.log 2 4 + Nat.log 2 (l + 1) + 1 :=
      log_mul_le (by omega) (by omega)
    omega
  have h1 : (Nat.log 2 N + 1) * spielmanLevelDepth D ≤
      (4 * (Nat.log 2 (l + 1) + 1)) * spielmanLevelDepth D :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : circuitDepth D.base + 1 ≤
      (circuitDepth D.base + 1) * (Nat.log 2 (l + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hexp : (circuitDepth D.base + 1 + 4 * spielmanLevelDepth D) * (Nat.log 2 (l + 1) + 1) =
      (circuitDepth D.base + 1) * (Nat.log 2 (l + 1) + 1) +
        (4 * (Nat.log 2 (l + 1) + 1)) * spielmanLevelDepth D := by ring
  omega

/-- The well-formed case of `exists_eccStarRequest_length_le`: `length_eccStarRequest_le` with
every quantity in it bounded, combined by `eccStarRequestLength_arith`. -/
theorem eccStarRequest_length_le_aux (D : StrongRecursiveData) {c A B C₁ C₂ K : ℕ}
    (hc : ∀ N : ℕ, liveCount (spielmanSystematicCircuit D N) ≤ c * (N + 1))
    (hBle : circuitDepth D.base + 1 + 4 * spielmanLevelDepth D ≤ B)
    (hC₁le : 4 * c ≤ C₁) (hC₂le : 4 * (8 * D.n₀ + 1) ≤ C₂)
    (hKle : 4 * c + 4 * (8 * D.n₀ + 1) + circuitDepth D.base + 5 * spielmanLevelDepth D + 7 ≤ K)
    (hAle : 2 * Nat.log 2 (K + 1) + 7 ≤ A)
    {bits u : List Bool} {t : ℕ}
    (hdec : bghsv2DecodeUnary bits = some (t, u))
    (hL : eccStarLength D u.length ≤ t) :
    (eccStarRequest D bits).length ≤
      (A * (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) + 4) * (bits.length + 1) *
        (Nat.log 2 (bits.length + 1) + 1) ^ 2 := by
  have hlen : bits.length = t + 1 + u.length := length_of_bghsv2DecodeUnary hdec
  have hLgle : Nat.log 2 (bits.length + 1) + 1 ≤ bits.length + 1 := log_succ_le _
  -- the payload scale, the codeword length, the live count and the layer count
  have hNtight : dyadicScale u.length ≤ 4 * bits.length + 2 := by
    have := dyadicScale_upper u.length; omega
  have hN4 : dyadicScale u.length ≤ 4 * (bits.length + 1) := by omega
  have hblockRaw : spielmanSystematicBlockLength D (dyadicScale u.length) ≤
      (4 * (8 * D.n₀ + 1)) * (bits.length + 1) := by
    have h := spielmanSystematicBlockLength_le D (dyadicScale u.length)
    have h2 : (8 * D.n₀ + 1) * dyadicScale u.length ≤
        (8 * D.n₀ + 1) * (4 * (bits.length + 1)) := Nat.mul_le_mul_left _ hN4
    have h3 : (8 * D.n₀ + 1) * (4 * (bits.length + 1)) =
        (4 * (8 * D.n₀ + 1)) * (bits.length + 1) := by ring
    omega
  have hliveRaw : liveCount (spielmanSystematicCircuit D (dyadicScale u.length)) ≤
      (4 * c) * (bits.length + 1) := by
    have h := hc (dyadicScale u.length)
    have h2 : c * (dyadicScale u.length + 1) ≤ c * (4 * (bits.length + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : c * (4 * (bits.length + 1)) = (4 * c) * (bits.length + 1) := by ring
    omega
  have hdepthRaw : circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length)) ≤
      (circuitDepth D.base + 1 + 4 * spielmanLevelDepth D) *
        (Nat.log 2 (bits.length + 1) + 1) := circuitDepth_le_log_of_scale_le D hN4
  have hdepthLin : circuitDepth (spielmanSystematicCircuit D (dyadicScale u.length)) ≤
      (circuitDepth D.base + 1 + 4 * spielmanLevelDepth D) * (bits.length + 1) :=
    le_trans hdepthRaw (Nat.mul_le_mul_left _ hLgle)
  -- the numeral scale `M`
  have hMle : K * (bits.length + 1) ≤ K * (bits.length + 1) := le_refl _
  have hKpos : 7 ≤ K := by omega
  have hone : 1 ≤ bits.length + 1 := by omega
  have hscale : ∀ j : ℕ, j ≤ K → j * (bits.length + 1) ≤ K * (bits.length + 1) :=
    fun j hj => Nat.mul_le_mul_right _ hj
  have hM4 : 4 ≤ K * (bits.length + 1) := by
    have := Nat.le_mul_of_pos_right K (show 0 < bits.length + 1 by omega)
    omega
  have hMlive : liveCount (spielmanSystematicCircuit D (dyadicScale u.length)) ≤
      K * (bits.length + 1) := le_trans hliveRaw (hscale _ (by omega))
  have hMin : dyadicScale u.length ≤ K * (bits.length + 1) :=
    le_trans hN4 (hscale 4 (by omega))
  have hMout : spielmanSystematicBlockLength D (dyadicScale u.length) ≤
      K * (bits.length + 1) := le_trans hblockRaw (hscale _ (by omega))
  have hMadapt : 2 * t ≤ K * (bits.length + 1) := by
    have h2 : 2 * t ≤ 2 * (bits.length + 1) := by omega
    exact le_trans h2 (hscale 2 (by omega))
  have hW : natFieldWidth (K * (bits.length + 1)) ≤ A * (Nat.log 2 (bits.length + 1) + 1) :=
    le_trans (natFieldWidth_le_of_linear hMle) (Nat.mul_le_mul_right _ hAle)
  -- the measurement, then the arithmetic
  have hmeasure := length_eccStarRequest_le D hdec hL hM4 hMlive hMin hMout hMadapt
  refine le_trans hmeasure ?_
  exact eccStarRequestLength_arith (A := A) (B := B) (C₁ := C₁) (C₂ := C₂) hW
    (le_trans hdepthRaw (Nat.mul_le_mul_right _ hBle))
    (le_trans hliveRaw (Nat.mul_le_mul_right _ hC₁le))
    (le_trans hblockRaw (Nat.mul_le_mul_right _ hC₂le))
    (by omega) hN4

/-- **The request word is quasi-linear.**  Using the linear live-node count
(`exists_spielmanSystematicCircuit_liveCount_le`), `eccStarRequest D bits` is `O(l · log² l)` bits,
the shape of a quasi-linear transducer's time bound, and in particular **not** `Ω(l²)`.  This is the
positive counterpart of the lower bound `length_eccStarRequestOfNodes_ge` for the node-indexed
layering. -/
theorem exists_eccStarRequest_length_le (D : StrongRecursiveData) :
    ∃ a : ℕ, ∀ bits : List Bool,
      (eccStarRequest D bits).length ≤
        a * (bits.length + 1) * (Nat.log 2 (bits.length + 1) + 1) ^ 2 := by
  obtain ⟨c, hc⟩ := exists_spielmanSystematicCircuit_liveCount_le D
  set B := circuitDepth D.base + 1 + 4 * spielmanLevelDepth D with hB
  set C₁ := 4 * c with hC₁
  set C₂ := 4 * (8 * D.n₀ + 1) with hC₂
  set K := 4 * c + 4 * (8 * D.n₀ + 1) + circuitDepth D.base + 5 * spielmanLevelDepth D + 7 with hK
  set A := 2 * Nat.log 2 (K + 1) + 7 with hA
  refine ⟨A * (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) + 4 +
    (encodeRequest ([] : LayeredProgram) ([] : List Bool)).length, fun bits => ?_⟩
  set l := bits.length with hl
  set Lg := Nat.log 2 (l + 1) with hLg
  have hone : 1 ≤ (l + 1) * (Lg + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have htrivial : (encodeRequest ([] : LayeredProgram) ([] : List Bool)).length ≤
      (A * (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) + 4 +
        (encodeRequest ([] : LayeredProgram) ([] : List Bool)).length) * (l + 1) * (Lg + 1) ^ 2 := by
    have := Nat.le_mul_of_pos_right
      (A * (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) + 4 +
        (encodeRequest ([] : LayeredProgram) ([] : List Bool)).length)
      (show 0 < (l + 1) * (Lg + 1) ^ 2 by positivity)
    have hassoc : (A * (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) + 4 +
        (encodeRequest ([] : LayeredProgram) ([] : List Bool)).length) *
          ((l + 1) * (Lg + 1) ^ 2) =
        (A * (3 + B + 3 * (B * C₁) + 3 * C₂ + 6) + 4 +
          (encodeRequest ([] : LayeredProgram) ([] : List Bool)).length) * (l + 1) *
            (Lg + 1) ^ 2 := by ring
    omega
  cases hdec : bghsv2DecodeUnary bits with
  | none => simpa only [eccStarRequest, hdec] using htrivial
  | some p =>
      obtain ⟨t, u⟩ := p
      by_cases hL : eccStarLength D u.length ≤ t
      · refine le_trans (eccStarRequest_length_le_aux D (A := A) (B := B) (C₁ := C₁)
          (C₂ := C₂) (K := K) hc (by omega) (by omega) (by omega) (by omega) (by omega)
          hdec hL) ?_
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      · simpa only [eccStarRequest, hdec, hL, ↓reduceIte] using htrivial

end

end PCP.BGHSV05
