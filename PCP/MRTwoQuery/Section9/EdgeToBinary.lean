import PCP.MRTwoQuery.LDRC

/-!
# Corollary 17: from edge-reading LDRCs to binary bipartite LDRCs

The construction-level form of Corollary 17 of Moshkovitz–Raz: an edge-reading construction
algorithm over a domain associated with `{0,1}^n` (`BinaryAssociatedDomain`) yields a binary
bipartite LDRC for every hard-wired tuple collection, with the quality, size and regular degrees
of the edge-reading construction.  The file also raises the advertised threshold `δ_min` to a
requested `ε` (`BinaryBipartiteLDRC.withDeltaMin`) and transports the polynomial list-size bound
`l_max(δ) ≤ δ^{-O(1)}`, the two normalizations used in Theorem 14
(`edgeReadingConstruction_to_binary_with_deltaMin_and_polynomialListMax`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section
open Classical

namespace BinaryBipartiteLDRC

variable {n k N : ℕ} {tuple : Fin N → Fin k → Fin n}

/--
Raise the advertised lower-error threshold of a binary bipartite LDRC.

This is the paper's step from a construction with `δ_min ≤ ε` to one advertised as an
`(ε, l_max)`-LDRC: the verifier, graph, alphabets, list-size function, completeness, and
soundness proof are unchanged; soundness at thresholds `δ ≥ ε` follows from the original
soundness because `δ_min ≤ ε ≤ δ`.
-/
def withDeltaMin (C : BinaryBipartiteLDRC n k N tuple)
    {ε : ℝ} (hmin : C.quality.deltaMin ≤ ε) (hε_pos : 0 < ε) (hε_lt_one : ε < 1) :
    BinaryBipartiteLDRC n k N tuple where
  A := C.A
  B := C.B
  Edge := C.Edge
  SigmaA := C.SigmaA
  SigmaB := C.SigmaB
  fintypeA := C.fintypeA
  fintypeB := C.fintypeB
  fintypeEdge := C.fintypeEdge
  fintypeSigmaA := C.fintypeSigmaA
  fintypeSigmaB := C.fintypeSigmaB
  decEqA := C.decEqA
  decEqB := C.decEqB
  left := C.left
  right := C.right
  project := C.project
  tupleIndex := C.tupleIndex
  eval := C.eval
  quality :=
    { deltaMin := ε
      listMax := C.quality.listMax
      deltaMin_pos := hε_pos
      deltaMin_lt_one := hε_lt_one }
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  leftDegree := C.leftDegree
  rightDegree := C.rightDegree
  tupleMultiplicity := C.tupleMultiplicity
  tupleMultiplicity_pos := C.tupleMultiplicity_pos
  tupleIndex_regular := C.tupleIndex_regular
  leftDegree_eq := C.leftDegree_eq
  rightDegree_eq := C.rightDegree_eq
  completeness := C.completeness
  soundness := by
    intro CB δ hδ hδ_lt
    exact C.soundness CB (le_trans hmin hδ) hδ_lt

/--
Raising `δ_min` preserves all finite parameters used in Theorem 14, while making
the advertised threshold exactly `ε`.
-/
theorem withDeltaMin_parameter_eqs
    (C : BinaryBipartiteLDRC n k N tuple)
    {ε : ℝ} (hmin : C.quality.deltaMin ≤ ε) (hε_pos : 0 < ε) (hε_lt_one : ε < 1) :
    (C.withDeltaMin hmin hε_pos hε_lt_one).quality.deltaMin = ε ∧
      (∀ δ : ℝ,
        (C.withDeltaMin hmin hε_pos hε_lt_one).quality.listMax.bound δ =
          C.quality.listMax.bound δ) ∧
      BinaryBipartiteLDRC.graphSize (C.withDeltaMin hmin hε_pos hε_lt_one) =
        BinaryBipartiteLDRC.graphSize C ∧
      (C.withDeltaMin hmin hε_pos hε_lt_one).leftDegree = C.leftDegree ∧
      (C.withDeltaMin hmin hε_pos hε_lt_one).rightDegree = C.rightDegree ∧
      @Fintype.card (C.withDeltaMin hmin hε_pos hε_lt_one).SigmaA
          (C.withDeltaMin hmin hε_pos hε_lt_one).fintypeSigmaA =
        @Fintype.card C.SigmaA C.fintypeSigmaA ∧
      @Fintype.card (C.withDeltaMin hmin hε_pos hε_lt_one).SigmaB
          (C.withDeltaMin hmin hε_pos hε_lt_one).fintypeSigmaB =
        @Fintype.card C.SigmaB C.fintypeSigmaB := by
  constructor
  · rfl
  constructor
  · intro δ
    rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  · rfl

end BinaryBipartiteLDRC

variable {D : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

namespace EdgeReadingLDRC

/-- The Boolean word `i ↦ binVal (f(embed i))` read off a decoded domain message `f` at the
embedded coordinates. -/
def binPt {n : ℕ} (embed : Fin n → D.Point) (binVal : D.Value → Bool)
    (f : D.Decoded) : Fin n → Bool :=
  fun i => binVal (f.1 (embed i))

/-- The binary projection of an edge: `some (proj (left e) σA (label e))` when the left
assignment `σA` satisfies the left vertex's constraint, and `none` otherwise. -/
def binProject (C : EdgeReadingLDRC D k N tuple)
    (e : C.graph.Edge) (σA : C.SigmaA.Decoded) : Option C.SigmaB.Decoded :=
  if _h : C.graph.sat (C.graph.left e) σA then
    some (C.graph.proj (C.graph.left e) σA (C.graph.label e))
  else none

/-- `binProject` agrees with `some (CB (right e))` whenever the underlying
edge is satisfied under the decoded endpoints. -/
theorem binProject_of_satisfiesEdgeUnder
    (C : EdgeReadingLDRC D k N tuple)
    (CA : C.graph.A → C.SigmaA.Decoded) (CB : C.graph.B → C.SigmaB.Decoded)
    (e : C.graph.Edge)
    (h : C.graph.SatisfiesEdgeUnder CA CB e) :
    C.binProject e (CA (C.graph.left e)) = some (CB (C.graph.right e)) := by
  obtain ⟨hsat, hproj⟩ := h
  unfold binProject
  rw [dite_eq_left hsat, hproj]

theorem binSoundEvent_subset
    (C : EdgeReadingLDRC D k N tuple)
    {n : ℕ} (embed : Fin n → D.Point) (binVal : D.Value → Bool)
    (tupleBin : Fin N → Fin k → Fin n)
    (hcompat : ∀ i j, embed (tupleBin i j) = tuple i j)
    (CA : C.graph.A → C.SigmaA.Decoded) (CB : C.graph.B → C.SigmaB.Decoded)
    (messages : List D.Decoded)
    (e : C.graph.Edge)
    (hbin :
      C.binProject e (CA (C.graph.left e)) = some (CB (C.graph.right e)) ∧
        ∀ x, x ∈ messages.map (binPt embed binVal) →
          ∃ j : Fin k,
            binVal (C.eval e (CA (C.graph.left e)) j) ≠ x (tupleBin (C.tupleIndex e) j)) :
    C.graph.SatisfiesEdgeUnder CA CB e ∧
      ∀ f, f ∈ messages →
        ¬ ∀ j : Fin k,
          C.eval e (CA (C.graph.left e)) j = f.1 (tuple (C.tupleIndex e) j) := by
  obtain ⟨hproj, hread⟩ := hbin
  constructor
  · unfold binProject at hproj
    by_cases hsat : C.graph.sat (C.graph.left e) (CA (C.graph.left e))
    · rw [dite_eq_left hsat] at hproj
      exact ⟨hsat, by simpa using Option.some.inj hproj⟩
    · rw [dite_eq_right hsat] at hproj
      exact absurd hproj (by simp)
  · intro f hf
    have hfmap : binPt embed binVal f ∈ messages.map (binPt embed binVal) :=
      List.mem_map_of_mem hf
    obtain ⟨j, hj⟩ := hread (binPt embed binVal f) hfmap
    intro hall
    apply hj
    have := hall j
    unfold binPt
    rw [this, hcompat]

/-- The binary bipartite LDRC obtained from an edge-reading LDRC (the per-instance step of
Corollary 17): same graph and alphabets, projection `binProject`, and evaluations read through
`binVal`.  Completeness uses the encoding `binEncode` of Boolean words, and the soundness list
is the original list mapped through `binPt`; the left and right degrees `leftDeg`, `rightDeg`
are supplied as hypotheses on the graph. -/
def edgeReadingToBinary
    (C : EdgeReadingLDRC D k N tuple)
    {n : ℕ} (embed : Fin n → D.Point) (binVal : D.Value → Bool)
    (tupleBin : Fin N → Fin k → Fin n)
    (hcompat : ∀ i j, embed (tupleBin i j) = tuple i j)
    (binEncode : (Fin n → Bool) → D.Encoded)
    (binEncode_spec : ∀ (x : Fin n → Bool) (i : Fin n),
      binVal ((binEncode x).1 (embed i)) = x i)
    (leftDeg rightDeg : ℕ)
    (hleft : ∀ a : C.graph.A, Fintype.card {e : C.graph.Edge // C.graph.left e = a} = leftDeg)
    (hright : ∀ b : C.graph.B, Fintype.card {e : C.graph.Edge // C.graph.right e = b} = rightDeg) :
    BinaryBipartiteLDRC n k N tupleBin where
  A := C.graph.A
  B := C.graph.B
  Edge := C.graph.Edge
  SigmaA := C.SigmaA.Decoded
  SigmaB := C.SigmaB.Decoded
  fintypeA := C.graph.fintypeA
  fintypeB := C.graph.fintypeB
  fintypeEdge := C.graph.fintypeEdge
  fintypeSigmaA := inferInstance
  fintypeSigmaB := inferInstance
  decEqA := C.graph.decEqA
  decEqB := C.graph.decEqB
  left := C.graph.left
  right := C.graph.right
  project := C.binProject
  tupleIndex := C.tupleIndex
  eval := fun e σA j => binVal (C.eval e σA j)
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  leftDegree := leftDeg
  rightDegree := rightDeg
  tupleMultiplicity := C.tupleMultiplicity
  tupleMultiplicity_pos := C.tupleMultiplicity_pos
  tupleIndex_regular := C.tupleIndex_regular
  leftDegree_eq := hleft
  rightDegree_eq := hright
  completeness := by
    intro x
    obtain ⟨CA, CB, h⟩ := C.completeness (binEncode x)
    refine ⟨fun a => FunctionDomain.encodedToDecoded C.SigmaA (CA a),
            fun b => FunctionDomain.encodedToDecoded C.SigmaB (CB b), ?_⟩
    intro e
    obtain ⟨hsat, hread⟩ := h e
    refine ⟨C.binProject_of_satisfiesEdgeUnder _ _ e hsat, ?_⟩
    intro j
    show binVal (C.eval e _ j) = x (tupleBin (C.tupleIndex e) j)
    rw [hread j]
    show binVal ((binEncode x).1 (tuple (C.tupleIndex e) j)) = _
    rw [← hcompat (C.tupleIndex e) j, binEncode_spec]
  soundness := by
    intro CB δ hδ hδ_lt
    obtain ⟨messages, hlen, hsound⟩ := C.soundness CB hδ hδ_lt
    refine ⟨messages.map (binPt embed binVal), ?_, ?_⟩
    · rw [List.length_map]; exact hlen
    · intro CA
      refine le_trans (Probability.eventProb_mono ?_) (hsound CA)
      intro e he
      exact C.binSoundEvent_subset embed binVal tupleBin hcompat CA CB messages e he

end EdgeReadingLDRC

/-! ## Corollary 17 at the level of construction algorithms -/

/--
Representation data for Corollary 17's phrase "the domain associated with the set of binary
strings `{0,1}^n`".

The edge-reading construction works over an abstract `FunctionDomain`; this datum says how
to read a Boolean word from decoded domain messages at the embedded coordinates, and how
to encode every Boolean word as an encoded domain message with the expected coordinate
values.  It is representation data, not a soundness hypothesis.
-/
structure BinaryAssociatedDomain (D : FunctionDomain) (n : ℕ) where
  embed : Fin n → D.Point
  binVal : D.Value → Bool
  binEncode : (Fin n → Bool) → D.Encoded
  binEncode_spec :
    ∀ (x : Fin n → Bool) (i : Fin n), binVal ((binEncode x).1 (embed i)) = x i

namespace BinaryAssociatedDomain

variable {D : FunctionDomain} {n k N : ℕ}

/-- The abstract domain tuple induced by a binary tuple collection. -/
def tupleD (assoc : BinaryAssociatedDomain D n)
    (tupleBin : Fin N → Fin k → Fin n) : Fin N → Fin k → D.Point :=
  fun i j => assoc.embed (tupleBin i j)

end BinaryAssociatedDomain

/--
Construction-level output of Corollary 17: applying an
edge-reading construction algorithm to a binary-associated domain yields a binary
bipartite LDRC for every hard-wired tuple collection, with the quality, size, and
regular degrees inherited from the edge-reading construction.
-/
structure EdgeReadingToBinaryConstructionOutput
    (A : EdgeReadingLDRCConstructionAlgorithm) (n : ℕ)
    (assoc : BinaryAssociatedDomain A.sourceDomain n)
    (tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n) where
  binary : BinaryBipartiteLDRC n A.tupleArity A.tupleCount tupleBin
  quality_eq : binary.quality = A.quality
  graphSize_le : BinaryBipartiteLDRC.graphSize binary ≤ A.params.size
  leftDegree_eq : binary.leftDegree = A.params.degLeft
  rightDegree_eq : binary.rightDegree = A.params.degRight
  deltaMin_eq : binary.quality.deltaMin = A.quality.deltaMin
  listMax_eq : ∀ δ : ℝ, binary.quality.listMax.bound δ = A.quality.listMax.bound δ
  soundnessConstant_eq :
    binary.soundnessConstant = (A.instanceOf (assoc.tupleD tupleBin)).soundnessConstant
  soundnessConstant_le : binary.soundnessConstant ≤ A.soundnessConstant
  leftAlphabet_card_eq :
    @Fintype.card binary.SigmaA binary.fintypeSigmaA =
      @Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaA.Decoded inferInstance
  rightAlphabet_card_eq :
    @Fintype.card binary.SigmaB binary.fintypeSigmaB =
      @Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaB.Decoded inferInstance

namespace EdgeReadingToBinaryConstructionOutput

variable {A : EdgeReadingLDRCConstructionAlgorithm} {n : ℕ}
variable {assoc : BinaryAssociatedDomain A.sourceDomain n}
variable {tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n}

/--
Corollary 17 preserves the paper shorthand `l_max(δ) ≤ δ^{-O(1)}`.

The binary construction does not change the quality profile; this transports the exact
polynomial list-bound witness from the edge-reading construction to the binary output.
-/
def listMax_polynomial (out : EdgeReadingToBinaryConstructionOutput A n assoc tupleBin)
    (hpoly : PolynomialListBoundWitness A.quality.listMax.bound) :
    PolynomialListBoundWitness out.binary.quality.listMax.bound where
  constant := hpoly.constant
  exponent := hpoly.exponent
  constant_pos := hpoly.constant_pos
  exponent_nonneg := hpoly.exponent_nonneg
  bound := by
    intro δ hδ hδ_lt
    rw [out.listMax_eq δ]
    exact hpoly.bound δ hδ hδ_lt

/--
Corollary 17 preserves the soundness constant of the edge-reading instance exactly.
This is the concrete `O(δ)` factor later bounded uniformly in Theorem 14.
-/
theorem soundnessConstant_eq_instance
    (out : EdgeReadingToBinaryConstructionOutput A n assoc tupleBin) :
    out.binary.soundnessConstant =
      (A.instanceOf (assoc.tupleD tupleBin)).soundnessConstant :=
  out.soundnessConstant_eq

/-- Corollary 17 preserves the construction-level soundness bound. -/
theorem soundnessConstant_le_algorithm
    (out : EdgeReadingToBinaryConstructionOutput A n assoc tupleBin) :
    out.binary.soundnessConstant ≤ A.soundnessConstant :=
  out.soundnessConstant_le

/-- Corollary 17 preserves the left alphabet cardinality exactly. -/
theorem leftAlphabet_logNatSize_eq
    (out : EdgeReadingToBinaryConstructionOutput A n assoc tupleBin) :
    PCP.logNatSize (@Fintype.card out.binary.SigmaA out.binary.fintypeSigmaA) =
      PCP.logNatSize
        (@Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaA.Decoded inferInstance) := by
  rw [out.leftAlphabet_card_eq]

/-- Corollary 17 preserves the right alphabet cardinality exactly. -/
theorem rightAlphabet_logNatSize_eq
    (out : EdgeReadingToBinaryConstructionOutput A n assoc tupleBin) :
    PCP.logNatSize (@Fintype.card out.binary.SigmaB out.binary.fintypeSigmaB) =
      PCP.logNatSize
        (@Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaB.Decoded inferInstance) := by
  rw [out.rightAlphabet_card_eq]

end EdgeReadingToBinaryConstructionOutput

/--
Corollary 17 after the normalization `δ_min = ε`.

The binary reader is the Corollary 17 reader with its advertised lower-error
threshold raised from the construction's `δ_min` to the requested `ε`.  All
finite parameters and the soundness constant are preserved; only the named
threshold changes.
-/
structure EdgeReadingToBinaryRaisedOutput
    (A : EdgeReadingLDRCConstructionAlgorithm) (n : ℕ)
    (assoc : BinaryAssociatedDomain A.sourceDomain n)
    (tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n) (ε : ℝ) where
  binary : BinaryBipartiteLDRC n A.tupleArity A.tupleCount tupleBin
  deltaMin_eq : binary.quality.deltaMin = ε
  listMax_eq : ∀ δ : ℝ, binary.quality.listMax.bound δ = A.quality.listMax.bound δ
  graphSize_le : BinaryBipartiteLDRC.graphSize binary ≤ A.params.size
  leftDegree_eq : binary.leftDegree = A.params.degLeft
  rightDegree_eq : binary.rightDegree = A.params.degRight
  soundnessConstant_eq :
    binary.soundnessConstant = (A.instanceOf (assoc.tupleD tupleBin)).soundnessConstant
  soundnessConstant_le : binary.soundnessConstant ≤ A.soundnessConstant
  leftAlphabet_card_eq :
    @Fintype.card binary.SigmaA binary.fintypeSigmaA =
      @Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaA.Decoded inferInstance
  rightAlphabet_card_eq :
    @Fintype.card binary.SigmaB binary.fintypeSigmaB =
      @Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaB.Decoded inferInstance

namespace EdgeReadingToBinaryRaisedOutput

variable {A : EdgeReadingLDRCConstructionAlgorithm} {n : ℕ}
variable {assoc : BinaryAssociatedDomain A.sourceDomain n}
variable {tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n} {ε : ℝ}

/-- The raised Corollary 17 output preserves the polynomial list-size bound. -/
def listMax_polynomial
    (out : EdgeReadingToBinaryRaisedOutput A n assoc tupleBin ε)
    (hpoly : PolynomialListBoundWitness A.quality.listMax.bound) :
    PolynomialListBoundWitness out.binary.quality.listMax.bound where
  constant := hpoly.constant
  exponent := hpoly.exponent
  constant_pos := hpoly.constant_pos
  exponent_nonneg := hpoly.exponent_nonneg
  bound := by
    intro δ hδ hδ_lt
    rw [out.listMax_eq δ]
    exact hpoly.bound δ hδ hδ_lt

end EdgeReadingToBinaryRaisedOutput

/--
Corollary 17, construction-level form.

This lifts the per-instance construction `EdgeReadingLDRC.edgeReadingToBinary`
from one edge-reading LDRC to an entire edge-reading construction algorithm.  No new
soundness or completeness assumption is introduced: completeness and soundness come from
`edgeReadingToBinary`, and the size/degree/quality fields are exactly the
construction algorithm's output guarantees.
-/
theorem edgeReadingConstruction_to_binary
    (A : EdgeReadingLDRCConstructionAlgorithm) {n : ℕ}
    (assoc : BinaryAssociatedDomain A.sourceDomain n)
    (tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n) :
    Nonempty (EdgeReadingToBinaryConstructionOutput A n assoc tupleBin) := by
  classical
  let tupleD := assoc.tupleD tupleBin
  let C := A.instanceOf tupleD
  let binary : BinaryBipartiteLDRC n A.tupleArity A.tupleCount tupleBin :=
    EdgeReadingLDRC.edgeReadingToBinary C assoc.embed assoc.binVal tupleBin
      (by intro i j; rfl)
      assoc.binEncode assoc.binEncode_spec
      A.params.degLeft A.params.degRight
      (by
        intro a
        exact A.output_leftDegree_eq tupleD a)
      (by
        intro b
        exact A.output_rightDegree_eq tupleD b)
  refine
    ⟨{ binary := binary,
       quality_eq := ?_,
       graphSize_le := ?_,
       leftDegree_eq := ?_,
       rightDegree_eq := ?_,
       deltaMin_eq := ?_,
       listMax_eq := ?_,
       soundnessConstant_eq := ?_,
       soundnessConstant_le := ?_,
       leftAlphabet_card_eq := ?_,
       rightAlphabet_card_eq := ?_ }⟩
  · change C.quality = A.quality
    exact A.output_quality_eq tupleD
  · change EdgeReadingLDRC.graphSize C ≤ A.params.size
    exact A.output_size_le tupleD
  · rfl
  · rfl
  · change C.quality.deltaMin = A.quality.deltaMin
    rw [A.output_quality_eq tupleD]
  · intro δ
    change C.quality.listMax.bound δ = A.quality.listMax.bound δ
    rw [A.output_quality_eq tupleD]
  · rfl
  · exact A.output_soundnessConstant_le tupleD
  · rfl
  · rfl

/--
Corollary 17, list-size preservation form.

If the edge-reading construction has the paper's polynomial list-size bound
`l_max(δ) ≤ δ^{-O(1)}`, then the binary bipartite LDRC produced by Corollary 17 has
the same kind of polynomial list-size bound.  This is the field needed by the
Theorem 14 assembly after the Section 18 edge-reading construction has been chosen.
-/
theorem edgeReadingConstruction_to_binary_with_polynomialListMax
    (A : EdgeReadingLDRCConstructionAlgorithm) {n : ℕ}
    (assoc : BinaryAssociatedDomain A.sourceDomain n)
    (tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n)
    (hpoly : PolynomialListBoundWitness A.quality.listMax.bound) :
    Nonempty
      (Σ out : EdgeReadingToBinaryConstructionOutput A n assoc tupleBin,
        PolynomialListBoundWitness out.binary.quality.listMax.bound) := by
  obtain ⟨out⟩ := edgeReadingConstruction_to_binary A assoc tupleBin
  exact ⟨⟨out, out.listMax_polynomial hpoly⟩⟩

/--
Corollary 17 with the final `δ_min = ε` normalization used
in Theorem 14.

The only numerical input is the inequality that the edge-reading
construction's threshold is at most the desired `ε`; raising the advertised
threshold preserves the verifier and all finite parameters.
-/
theorem edgeReadingConstruction_to_binary_with_deltaMin
    (A : EdgeReadingLDRCConstructionAlgorithm) {n : ℕ}
    (assoc : BinaryAssociatedDomain A.sourceDomain n)
    (tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n) {ε : ℝ}
    (hmin : A.quality.deltaMin ≤ ε) (hε_pos : 0 < ε) (hε_lt_one : ε < 1) :
    Nonempty (EdgeReadingToBinaryRaisedOutput A n assoc tupleBin ε) := by
  obtain ⟨out⟩ := edgeReadingConstruction_to_binary A assoc tupleBin
  have hminBin : out.binary.quality.deltaMin ≤ ε := by
    rw [out.deltaMin_eq]
    exact hmin
  let binary := out.binary.withDeltaMin hminBin hε_pos hε_lt_one
  refine
    ⟨{ binary := binary,
       deltaMin_eq := ?_,
       listMax_eq := ?_,
       graphSize_le := ?_,
       leftDegree_eq := ?_,
       rightDegree_eq := ?_,
       soundnessConstant_eq := ?_,
       soundnessConstant_le := ?_,
       leftAlphabet_card_eq := ?_,
       rightAlphabet_card_eq := ?_ }⟩
  · rfl
  · intro δ
    change out.binary.quality.listMax.bound δ = A.quality.listMax.bound δ
    exact out.listMax_eq δ
  · change BinaryBipartiteLDRC.graphSize out.binary ≤ A.params.size
    exact out.graphSize_le
  · change out.binary.leftDegree = A.params.degLeft
    exact out.leftDegree_eq
  · change out.binary.rightDegree = A.params.degRight
    exact out.rightDegree_eq
  · change out.binary.soundnessConstant =
      (A.instanceOf (assoc.tupleD tupleBin)).soundnessConstant
    exact out.soundnessConstant_eq
  · change out.binary.soundnessConstant ≤ A.soundnessConstant
    exact out.soundnessConstant_le
  · change
      @Fintype.card out.binary.SigmaA out.binary.fintypeSigmaA =
        @Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaA.Decoded inferInstance
    exact out.leftAlphabet_card_eq
  · change
      @Fintype.card out.binary.SigmaB out.binary.fintypeSigmaB =
        @Fintype.card (A.instanceOf (assoc.tupleD tupleBin)).SigmaB.Decoded inferInstance
    exact out.rightAlphabet_card_eq

/--
Corollary 17 with both final normalizations needed by Theorem 14:
`δ_min = ε` and `l_max(δ) ≤ δ^{-O(1)}`.
-/
theorem edgeReadingConstruction_to_binary_with_deltaMin_and_polynomialListMax
    (A : EdgeReadingLDRCConstructionAlgorithm) {n : ℕ}
    (assoc : BinaryAssociatedDomain A.sourceDomain n)
    (tupleBin : Fin A.tupleCount → Fin A.tupleArity → Fin n) {ε : ℝ}
    (hmin : A.quality.deltaMin ≤ ε) (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (hpoly : PolynomialListBoundWitness A.quality.listMax.bound) :
    Nonempty
      (Σ out : EdgeReadingToBinaryRaisedOutput A n assoc tupleBin ε,
        PolynomialListBoundWitness out.binary.quality.listMax.bound) := by
  obtain ⟨out⟩ :=
    edgeReadingConstruction_to_binary_with_deltaMin A assoc tupleBin hmin hε_pos hε_lt_one
  exact ⟨⟨out, out.listMax_polynomial hpoly⟩⟩

end

end
end PCP.MRTwoQuery

