import PCP.MRTwoQuery.Statements.Lemma93Materialization

/-!
# Lemma 9.5: the §18 composition data and the R1/R2 data

The final RM ⋄ Had-LR algorithm (Reed–Muller ⋄ Hadamard left reader) of §9.5 of Moshkovitz–Raz,
"Two Query PCP with Sub-Constant Error", as the §18 composition of the §9.3 outer RM-RR
(Reed–Muller right reader) with the §9.4 inner RM ⋄ Had-LR. The file contains the source
realization of a §9.5 input, the composition data `Lemma95CompositionBridge` and its translation
into the §9.5 output (`lemma95_of_bridge`), the numeric product bounds of the composition, the
composition geometry `Lemma95R2Data` ("R2") and the numeric matching data `Lemma95R1Data` ("R1"),
the faithful §9.4 inner construction over the RM-Hadamard code domain, realized §9.5 inputs
(`lemma95FinalRMHadInput_realized_inhabited`, `lemma95R2Input_of_selected`), and the domain
realization `Lemma95R2RMHadCodeDomainRealization` used by the R2 geometry. This file is one of the
modules re-exported by `PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### §9.5 final RM ⋄ Had edge-reading assembly via the §18 composition

The §9.5 final RM ⋄ Had-LR algorithm is the §18 composition (Lemma 8.9 / Lemma 18.1) of the §9.3
final outer RM-RR with the §9.4 inner right-regular RM ⋄ Had-LR. As for §9.3, the §9.5 output is
obtained from the §18 composition output by `lemma95_of_bridge`; the composition data consist of
the §18 geometric realization (`Section18Geometry` and the per-tuple `Section18Section9`) over
the §9.3/§9.4 graphs. -/

/--
The source realization for Lemma 9.5 of Moshkovitz–Raz, as in the paper.
The lemma starts from an `RM ⋄ Had` domain over a finite field `F`, a prime subfield `L`, and a
subfield `K ⊆ F`. The source `FunctionDomain` is the `F^m × L^τ` RM-Hadamard code domain, with
decoded messages restricted to RM-Hadamard codewords of degree `≤ d'`; the value-level domain
with `decoded = univ` does not have the BAD₂ distance property needed in §18.
-/
structure Lemma95FinalRMHadLRConstructionInputRealization
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q) where
  L : Type
  K : Type
  F : Type
  [fieldL : Field L]
  [fieldK : Field K]
  [fieldF : Field F]
  [algebraLF : Algebra L F]
  [algebraKF : Algebra K F]
  [fintypeL : Fintype L]
  [fintypeK : Fintype K]
  [fintypeF : Fintype F]
  [decEqL : DecidableEq L]
  [decEqF : DecidableEq F]
  subfieldL_card_eq : Fintype.card L = input.source.subfieldCard
  subfieldK_card_eq : Fintype.card K = input.subfieldKCard
  fieldCard_eq : Fintype.card F = input.source.rm.fieldCard
  /-- The paper's fixed linear identification `𝔽 ↪ 𝕃^τ` used in §15. -/
  vecOf : F → (Fin input.source.extensionDegree → L)
  vecOf_injective : Function.Injective vecOf
  /-- **§15 field-tower setup.** The paper: "Denote the extension degree of `𝔽` over `𝕃` by
  `τ = [𝔽 : 𝕃]`. Let `φ` be a linear bijection from `𝔽` … to … `𝕃^τ → 𝕃`". The paper's
  RM ⋄ Had domain is defined by a finite field `𝔽`, a subfield `𝕃`, and the extension degree
  `τ = [𝔽 : 𝕃]`; so `τ` is the field-extension degree, and `φ` (here `vecOf`) is the coordinate
  map of an explicit `𝕃`-basis of `𝔽`. The basis forces `extensionDegree = finrank 𝕃 𝔽`, hence
  `|𝔽| = |𝕃|^τ` (`rmHadFieldCard_eq_subfieldCard_pow`). An injective `vecOf` alone would give
  only `|𝔽| ≤ |𝕃|^τ` and leave `τ` free, which is weaker than the paper's definition. -/
  basis : Module.Basis (Fin input.source.extensionDegree) L F
  /-- `vecOf` is the coordinate map of the chosen `𝕃`-basis (the paper's `φ`). -/
  vecOf_eq_basis : vecOf = RMHadTransportAlgebra.basisVec basis
  /-- The §9.5 source domain is the two-degree RM-Hadamard code domain: encoded `{deg ≤ d}` ⊊
  decoded `{deg ≤ d'}` (`d = encodingDegree`, `d' = decodingDegree`), as for
  `Lemma94InputProfiledFaithfulRMHadRealization.sourceDomain_eq`. The paper's RM ⋄ Had domain has
  `0 < d ≤ d' < |𝔽|` with `𝒟_enc = {deg ≤ d}` ⊊ `𝒟_dec = {deg ≤ d'}`, and the §9.5 source has
  `encDeg ≠ decDeg` in general (`decoding_condition` allows `encDeg·q ≤ decDeg`), so encoded
  codewords have degree `≤ d` while the distance set is `{deg ≤ d'}`. This agrees with
  `Lemma95R2RMHadCodeDomainRealization.composedDomain_eq_code`, which (via
  `composedDomain_eq_input`) forces `input.sourceDomain = codeInnerDomWithDegree2 encDeg decDeg`;
  a single-degree domain `codeInnerDomWithDegree decodingDegree` would be consistent with it only
  when `encDeg = decDeg`. The decoded sets coincide (`codeInnerDomWithDegree2_decoded_eq`, both
  `{deg ≤ d'}`). -/
  sourceDomain_eq :
    input.sourceDomain =
      ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := F) (L := L) (τ := input.source.extensionDegree)
        input.source.rm.encodingDegree input.source.rm.decodingDegree
        input.source.rm.dimension input.source.rm.encodingDegree_le_decodingDegree vecOf

/-- Lemma 9.5 input with its finite-field RM-Hadamard realization. -/
structure Lemma95FinalRMHadLRConstructionInputRealized
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ) where
  input : Lemma95FinalRMHadLRConstructionInput profile q
  realization : Lemma95FinalRMHadLRConstructionInputRealization input

/--
**§9.5 composition data.**

For a §9.5 input, this records the complete §18 (Lemma 8.9 / Lemma 18.1) composition over the
§9.3 outer RM-RR and §9.4 inner right-regular RM ⋄ Had-LR graphs: the `Section18CompositionInput`
(with the Def-7.5 tree data `RMRRTreeReaderData` of the outer reader, the inner RM ⋄ Had-LR, and
the matching identities), the §18 composition output (Lemma 18.1,
`lemma181_rmRight_hadamardLeft_composition_of_section9`, applied to a `Section18Geometry` and a
per-tuple `Section18Section9`), and the parameter and numeric matching data that turn the
resulting `Section18CompositionOutput` into the §9.5 output.

This is the §9.5 analogue of `Lemma93CompositionBridge` (and of `Section18Realization`): the
numeric §9.3/§9.4 outputs do not expose the RM ⋄ Had codeword geometry, so the geometry and the
`Section18Section9` data are recorded inside `composed` as explicit data. `lemma95_of_bridge`
derives the §9.5 output from it with no further assumptions. Constructing it requires the
`Section18Geometry` codeword data and the `Section18Section9` reading and outer-target
satisfaction over the reshaped graphs; see `lemma95_compositionBridge`.
-/
structure Lemma95CompositionBridge
    (profile : RightDegreeReductionProfile) (q : ℕ → ℕ → ℕ → ℕ)
    (input : Lemma95FinalRMHadLRConstructionInput profile q) where
  /-- The §18 composition input over the §9.3/§9.4 graphs. -/
  composition : Section18CompositionInput
  /-- The conservative §18 exponent for which the composition output is stated. -/
  exponent : ℝ
  /-- The §18 composition output for this input, i.e. Lemma 18.1 applied to a `Section18Geometry`
  and a `Section18Section9` for `composition`. Recording the output itself keeps the geometry
  inside the data while exposing only the composed algorithm and its numeric bounds. -/
  composed : Section18CompositionOutput composition exponent
  /-- The composed algorithm's source function domain is the §9.5 input domain. In §18 this is
  `geom.composedDomain` (the `F^m × L^τ` view); the §9 realization makes it equal to
  `input.sourceDomain`. It is recorded here because the bare `Section18CompositionOutput` record
  hides the geometry that determines `algorithm.sourceDomain`. -/
  algorithm_sourceDomain_eq : composed.algorithm.sourceDomain = input.sourceDomain
  /-- The composed RM ⋄ Had domain profile is the §9.5 source profile. -/
  source_eq : composition.outerDiamond = input.source
  /-- Arity match (the §18 output is stated against `composition.outer.tupleArity`). -/
  tupleArity_eq : composition.outer.tupleArity = input.tupleArity
  /-- The outer tuple count is the §9.5 input's tuple count. -/
  tupleCount_eq : composition.outer.tupleCount = input.tupleCount
  /-- The §18 composed right alphabet is the inner §9.4 right alphabet, hence the paper's
  `L` alphabet. -/
  rightAlphabet_card_eq :
    @Fintype.card composition.inner.uniformStructure.SigmaB.Decoded inferInstance =
      input.source.subfieldCard
  /-- The §9.5 displayed size bound, absorbing the §18 `size ≤ outer.size·inner.size`. -/
  size_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.tupleCount +
            input.source.rm.fieldCard ^ input.source.rm.dimension : ℕ) : ℝ)) *
          Real.rpow (input.source.rm.fieldCard : ℝ)
            (c * ((input.source.rm.dimension + input.tupleArity + input.Delta +
              Nat.clog 2 (input.source.rm.encodingDegree + 2) : ℕ) : ℝ)) *
          Real.rpow (input.subfieldKCard : ℝ)
            (2 * (input.source.rm.dimension : ℝ))
  /-- The §9.5 displayed block bound, absorbing the §18 `block ≤ outer.degLeft·inner.block`. -/
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degLeft * composition.inner.params.block : ℕ) : ℝ) ≤
        C * Real.rpow (input.Delta : ℝ) c * (input.tupleArity : ℝ) *
          PCP.logNatSize input.source.subfieldCard
  /-- The §9.5 displayed left-degree bound, absorbing
  the §18 `degLeft ≤ outer.degLeft·inner.degLeft`. -/
  degLeft_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degLeft * composition.inner.params.degLeft : ℕ) : ℝ) ≤
        Real.rpow (input.source.subfieldCard : ℝ)
          (C * (input.tupleArity : ℝ) * Real.rpow (input.Delta : ℝ) c)
  /-- The §9.5 displayed right-degree bound, absorbing
  the §18 `degRight ≤ outer.degRight·inner.degRight`. -/
  degRight_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      ((composition.outer.params.degRight * composition.inner.params.degRight : ℕ) : ℝ) ≤
        C * Real.rpow (input.Delta : ℝ) c
  /-- The §9.5 final four-term `δ_min` witness, absorbing the §18
  `lemma181CompositionDeltaMin`. -/
  deltaMin_bound :
    FinalRMHadDeltaBoundWitness
      (lemma181CompositionDeltaMin composition.toLemma181Input exponent)
      input.source.subfieldCard input.source.rm.decodingDegree input.tupleArity
      input.Delta input.source.rm.fieldCard input.subfieldKCard input.source.rm.dimension

/--
**The §9.5 output from the composition data.**

Given the §18 composition data over the §9.3/§9.4 graphs, turn the recorded
`Section18CompositionOutput` (from Lemma 18.1,
`lemma181_rmRight_hadamardLeft_composition_of_section9`) into the §9.5 output: the recorded
size/block/degree/`δ_min` witnesses and the polynomial `l_max`. No soundness statement is
assumed; only the §18 output is translated. -/
noncomputable def lemma95_of_bridge
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    {input : Lemma95FinalRMHadLRConstructionInput profile q}
    (bridge : Lemma95CompositionBridge profile q input) :
    Lemma95FinalRMHadLRConstructionOutput profile q input := by
  let out := bridge.composed
  refine {
    algorithm := out.algorithm
    sourceDomain_eq := ?_
    source_eq := ?_
    tupleArity_eq := ?_
    tupleCount_eq := ?_
    rightAlphabet_card_eq := ?_
    size_bound := ?_
    block_bound := ?_
    degLeft_bound := ?_
    degRight_bound := ?_
    deltaMin_bound := ?_
    listMax_polynomial := ?_ }
  · exact bridge.algorithm_sourceDomain_eq
  · rw [out.source_eq]; exact bridge.source_eq
  · rw [out.tupleArity_eq]; exact bridge.tupleArity_eq
  · rw [out.tupleCount_eq]; exact bridge.tupleCount_eq
  · intro tuple
    exact (out.rightAlphabet_card_eq tuple).trans bridge.rightAlphabet_card_eq
  · obtain ⟨C, c, hC, hc, hle⟩ := bridge.size_bound
    refine ⟨C, c, hC, hc, ?_⟩
    refine le_trans ?_ hle
    have hsize : out.algorithm.params.size ≤
        bridge.composition.outer.params.size * bridge.composition.inner.params.size :=
      out.size_le
    exact_mod_cast Nat.cast_le.2 hsize
  · obtain ⟨C, c, hC, hc, hle⟩ := bridge.block_bound
    refine ⟨C, c, hC, hc, ?_⟩
    refine le_trans ?_ hle
    have hblock : out.algorithm.params.block ≤
        bridge.composition.outer.params.degLeft * bridge.composition.inner.params.block :=
      out.block_le
    exact_mod_cast Nat.cast_le.2 hblock
  · obtain ⟨C, c, hC, hc, hle⟩ := bridge.degLeft_bound
    refine ⟨C, c, hC, hc, ?_⟩
    refine le_trans ?_ hle
    have hdl : out.algorithm.params.degLeft ≤
        bridge.composition.outer.params.degLeft * bridge.composition.inner.params.degLeft :=
      out.degLeft_le
    exact_mod_cast Nat.cast_le.2 hdl
  · obtain ⟨C, c, hC, hc, hle⟩ := bridge.degRight_bound
    refine ⟨C, c, hC, hc, ?_⟩
    refine le_trans ?_ hle
    have hdr : out.algorithm.params.degRight ≤
        bridge.composition.outer.params.degRight * bridge.composition.inner.params.degRight :=
      out.degRight_le
    exact_mod_cast Nat.cast_le.2 hdr
  · refine
      { constant := bridge.deltaMin_bound.constant
        subfieldLExponent := bridge.deltaMin_bound.subfieldLExponent
        fieldExponent := bridge.deltaMin_bound.fieldExponent
        subfieldKExponent := bridge.deltaMin_bound.subfieldKExponent
        deltaExponent := bridge.deltaMin_bound.deltaExponent
        dimensionExponentF := bridge.deltaMin_bound.dimensionExponentF
        dimensionExponentK := bridge.deltaMin_bound.dimensionExponentK
        constant_pos := bridge.deltaMin_bound.constant_pos
        subfieldLExponent_pos := bridge.deltaMin_bound.subfieldLExponent_pos
        fieldExponent_pos := bridge.deltaMin_bound.fieldExponent_pos
        subfieldKExponent_pos := bridge.deltaMin_bound.subfieldKExponent_pos
        deltaExponent_pos := bridge.deltaMin_bound.deltaExponent_pos
        dimensionExponentF_nonneg := bridge.deltaMin_bound.dimensionExponentF_nonneg
        dimensionExponentK_nonneg := bridge.deltaMin_bound.dimensionExponentK_nonneg
        bound := ?_ }
    rw [out.deltaMin_eq]; exact bridge.deltaMin_bound.bound
  · exact out.listMax_polynomial

/-- The size of the §18 composition, `outer.size·inner.size`, is at most
`C·(N + |F|^m)·|F|^{c·(m + k + Δ + ⌈log₂(d+2)⌉)}·|K|^{2m}` for some `C > 0`, `c ≥ 0`: the §9.5 size
bound before the final §18 step `size ≤ outer.size·inner.size`. -/
def lemma95SizeProductBound
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q)
    (composition : Section18CompositionInput) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
      C *
        (((input.tupleCount +
          input.source.rm.fieldCard ^ input.source.rm.dimension : ℕ) : ℝ)) *
        Real.rpow (input.source.rm.fieldCard : ℝ)
          (c * ((input.source.rm.dimension + input.tupleArity + input.Delta +
            Nat.clog 2 (input.source.rm.encodingDegree + 2) : ℕ) : ℝ)) *
        Real.rpow (input.subfieldKCard : ℝ)
          (2 * (input.source.rm.dimension : ℝ))

/--
The raw bound on the §9.5 size product `outer.size·inner.size`, before the Theorem 14 /
Corollary 17 parameter choices are used. It keeps the inner tuple count, the inner monomial count
and the inner `Delta` visible; these are the quantities absorbed later into the displayed Lemma 9.5
size bound (`lemma95SizeProductBound`).
-/
def lemma95SizeProductRawBound
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q)
    (composition : Section18CompositionInput) (innerDelta : ℕ) : Prop :=
  ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
    ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
      C *
        (((input.tupleCount +
          input.source.rm.fieldCard ^ input.source.rm.dimension : ℕ) : ℝ)) *
        Real.rpow (input.source.rm.fieldCard : ℝ) cOuter *
        Real.rpow (input.subfieldKCard : ℝ)
          (2 * (input.source.rm.dimension : ℝ)) *
        (input.Delta : ℝ) ^ (4 : ℕ) *
        (composition.inner.tupleCount : ℝ) *
        Real.rpow (input.source.rm.fieldCard : ℝ)
          (cInner * (rmHadMonomialCount composition.inner.source : ℝ)) *
        (innerDelta : ℝ)

/--
The same raw §9.5 size multiplication with the paper's §18 inner parameters expanded:
`N_in = |F|^(w+1)` and `M = binom(w+d₁,w)`.
-/
def lemma95SizeProductPaperRawBound
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q)
    (composition : Section18CompositionInput) (innerDelta : ℕ) : Prop :=
  ∃ C cOuter cInner : ℝ, 0 < C ∧ 0 ≤ cOuter ∧ 0 ≤ cInner ∧
    ((composition.outer.params.size * composition.inner.params.size : ℕ) : ℝ) ≤
      C *
        (((input.tupleCount +
          input.source.rm.fieldCard ^ input.source.rm.dimension : ℕ) : ℝ)) *
        Real.rpow (input.source.rm.fieldCard : ℝ) cOuter *
        Real.rpow (input.subfieldKCard : ℝ)
          (2 * (input.source.rm.dimension : ℝ)) *
        (input.Delta : ℝ) ^ (4 : ℕ) *
        (input.source.rm.fieldCard : ℝ) ^ (composition.outer.target.dimension + 1) *
        Real.rpow (input.source.rm.fieldCard : ℝ)
          (cInner *
            (Nat.choose
              (composition.outer.target.dimension + composition.outer.target.encodingDegree)
              composition.outer.target.dimension : ℝ)) *
        (innerDelta : ℝ)

/-- The product `outer.degLeft·inner.block` is at most `C·Δ^c·k·log|L|` for some `C > 0`, `c ≥ 0`:
the §9.5 block bound before the final §18 step `block ≤ outer.degLeft·inner.block`. -/
def lemma95BlockProductBound
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q)
    (composition : Section18CompositionInput) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((composition.outer.params.degLeft * composition.inner.params.block : ℕ) : ℝ) ≤
      C * Real.rpow (input.Delta : ℝ) c * (input.tupleArity : ℝ) *
        PCP.logNatSize input.source.subfieldCard

/-- The product `outer.degLeft·inner.degLeft` is at most `|L|^{C·k·Δ^c}` for some `C > 0`, `c ≥ 0`:
the §9.5 left-degree bound before the final §18 step `degLeft ≤ outer.degLeft·inner.degLeft`. -/
def lemma95DegLeftProductBound
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q)
    (composition : Section18CompositionInput) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((composition.outer.params.degLeft * composition.inner.params.degLeft : ℕ) : ℝ) ≤
      Real.rpow (input.source.subfieldCard : ℝ)
        (C * (input.tupleArity : ℝ) * Real.rpow (input.Delta : ℝ) c)

/-- The product `outer.degRight·inner.degRight` is at most `C·Δ^c` for some `C > 0`, `c ≥ 0`: the
§9.5 right-degree bound before the final §18 step `degRight ≤ outer.degRight·inner.degRight`. -/
def lemma95DegRightProductBound
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q)
    (composition : Section18CompositionInput) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ((composition.outer.params.degRight * composition.inner.params.degRight : ℕ) : ℝ) ≤
      C * Real.rpow (input.Delta : ℝ) c

/-- The §9.5 four-term `δ_min` bound (`FinalRMHadDeltaBoundWitness`) for the composed `δ_min` of
Lemma 18.1 at the explicit exponent `lemma181ExplicitExponent`. -/
def lemma95DeltaMinBound
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma95FinalRMHadLRConstructionInput profile q)
    (composition : Section18CompositionInput) : Type :=
  FinalRMHadDeltaBoundWitness
    (lemma181CompositionDeltaMin composition.toLemma181Input
      (lemma181ExplicitExponent composition.toLemma181Input))
    input.source.subfieldCard input.source.rm.decodingDegree input.tupleArity
    input.Delta input.source.rm.fieldCard input.subfieldKCard input.source.rm.dimension

/--
R2 data for §9.5: the §18 composition geometry over the §9.3/§9.4 graphs.
This is the codeword and reader geometry: the `Section18CompositionInput`, its RM ⋄ Had
`Section18Geometry`, and the per-tuple `Section18Section9` data.
-/
structure Lemma95R2Data where
  composition : Section18CompositionInput
  geometry : Section18Geometry composition
  section9 : ∀ tupleD, Section18Section9 composition geometry tupleD

namespace Lemma95R2Data

/-- The §18 composition output obtained from the R2 geometry data. -/
noncomputable def composed (data : Lemma95R2Data) :
    Section18CompositionOutput data.composition
      (lemma181ExplicitExponent data.composition.toLemma181Input) :=
  section18CompositionOutputOfSection9 data.composition data.geometry data.section9

end Lemma95R2Data

/--
R1 data for §9.5: the realization and numeric matching for a fixed R2 composition, as needed by
Theorem 14.
The fields are the source/domain/arity/count identifications and the five product-level numeric
absorptions used by `lemma95_of_bridge`.
-/
structure Lemma95R1Data
    (family : BipartiteExpanderFamily)
    (input : Lemma95FinalRMHadLRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (r2 : Lemma95R2Data) where
  algorithm_sourceDomain_eq : r2.composed.algorithm.sourceDomain = input.sourceDomain
  source_eq : r2.composition.outerDiamond = input.source
  tupleArity_eq : r2.composition.outer.tupleArity = input.tupleArity
  tupleCount_eq : r2.composition.outer.tupleCount = input.tupleCount
  rightAlphabet_card_eq :
    @Fintype.card r2.composition.inner.uniformStructure.SigmaB.Decoded inferInstance =
      input.source.subfieldCard
  size_bound : lemma95SizeProductBound input r2.composition
  block_bound : lemma95BlockProductBound input r2.composition
  degLeft_bound : lemma95DegLeftProductBound input r2.composition
  degRight_bound : lemma95DegRightProductBound input r2.composition
  deltaMin_bound : lemma95DeltaMinBound input r2.composition

/--
The non-geometric §18 input data for the §9.5 composition.
This is the part of R2 that is not the RM-Hadamard codeword geometry: the outer Def-7.5 tree
reader and the three smallness conditions required by `Section18CompositionInput`. The outer and
inner algorithms are the §9.3 and §9.4 construction outputs.
-/
structure Lemma95R2CompositionCoreData
    {profile : RightDegreeReductionProfile}
    {outerInput : Lemma93FinalRMRRConstructionInputRealized profile lemma93PolyQ}
    (outerOutput : Lemma93FinalRMRRConstructionOutput profile lemma93PolyQ outerInput.input)
    {innerInput : Lemma94InputProfiled profile}
    (innerOutput : Lemma94OutputProfiled profile innerInput) where
  outerTree : RMRRTreeReaderData outerOutput.algorithm
  outerTree_graphLabelEval :
    RMRRTreeReaderGraphLabelEvalLaw outerOutput.algorithm outerTree
  outerTree_reconstruct :
    RMRRTreeReaderReconstructLaw outerOutput.algorithm outerTree
  outerTree_leafProjSurj :
    RMRRTreeReaderLeafProjSurjective outerOutput.algorithm outerTree
  outerTree_omegaToLeafSurj :
    RMRRTreeReaderOmegaToLeafSurj outerOutput.algorithm outerTree
  outer_depth_lt_decoding :
    outerOutput.algorithm.params.depth < outerOutput.algorithm.target.decodingDegree
  inner_deltaMin_small :
    innerOutput.algorithm.quality.deltaMin * (innerOutput.listMax_polynomial.constant + 2) < 1
  inner_code_small :
    ((innerOutput.algorithm.source.rm.decodingDegree : ℝ) /
          (innerOutput.algorithm.source.rm.fieldCard : ℝ)
        + 1 / (innerOutput.algorithm.source.subfieldCard : ℝ)) *
      ((innerOutput.listMax_polynomial.constant + 2) *
        (innerOutput.listMax_polynomial.constant *
          Real.rpow (innerOutput.listMax_polynomial.constant + 2)
            innerOutput.listMax_polynomial.exponent)) < 1

namespace Lemma95R2CompositionCoreData

/--
Build the §18 composition input from the §9.3 outer output and the §9.4 inner output.
The remaining arguments are the paper's domain/profile equalities between these outputs and the
ambient Lemma 9.5 input.
-/
def toComposition
    {profile : RightDegreeReductionProfile}
    {input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ}
    {outerInput : Lemma93FinalRMRRConstructionInputRealized profile lemma93PolyQ}
    {outerOutput : Lemma93FinalRMRRConstructionOutput profile lemma93PolyQ outerInput.input}
    {innerInput : Lemma94InputProfiled profile}
    {innerOutput : Lemma94OutputProfiled profile innerInput}
    (data : Lemma95R2CompositionCoreData outerOutput innerOutput)
    (outer_source_eq : outerInput.input.source = input.input.source.rm)
    (inner_source_rm_eq : innerInput.source.rm = outerOutput.algorithm.target)
    (inner_subfield_eq : innerInput.source.subfieldCard = input.input.source.subfieldCard)
    (inner_extensionDegree_eq :
      innerInput.source.extensionDegree = input.input.source.extensionDegree)
    (inner_tupleArity_eq :
      innerInput.tupleArity =
        outerOutput.algorithm.params.degLeft * outerOutput.algorithm.tupleArity +
          outerOutput.algorithm.params.depth + 1)
    (inner_tupleCount_eq :
      innerInput.tupleCount =
        outerOutput.algorithm.target.fieldCard ^ (outerOutput.algorithm.target.dimension + 1)) :
    Section18CompositionInput where
  outerDiamond := input.input.source
  outer := outerOutput.algorithm
  inner := innerOutput.algorithm
  outerTree := data.outerTree
  outerTree_graphLabelEval := data.outerTree_graphLabelEval
  outerTree_reconstruct := data.outerTree_reconstruct
  outerTree_leafProjSurj := data.outerTree_leafProjSurj
  outerTree_omegaToLeafSurj := data.outerTree_omegaToLeafSurj
  outerDiamond_rm_eq := by
    rw [outerOutput.source_eq, outer_source_eq]
  inner_source_rm_eq := by
    rw [innerOutput.source_eq]
    exact inner_source_rm_eq
  inner_subfield_eq := by
    rw [innerOutput.source_eq]
    exact inner_subfield_eq
  inner_extensionDegree_eq := by
    rw [innerOutput.source_eq]
    exact inner_extensionDegree_eq
  outer_same_field := by
    rw [outerOutput.source_eq, outerOutput.target_fieldCard_eq]
  inner_tupleArity_eq := by
    rw [innerOutput.tupleArity_eq]
    exact inner_tupleArity_eq
  inner_tupleCount_eq := by
    rw [innerOutput.tupleCount_eq]
    exact inner_tupleCount_eq
  outer_depth_lt_decoding := data.outer_depth_lt_decoding
  outer_list_polynomial := outerOutput.listMax_polynomial
  inner_list_polynomial := innerOutput.listMax_polynomial
  inner_deltaMin_small := data.inner_deltaMin_small
  inner_code_small := data.inner_code_small

end Lemma95R2CompositionCoreData

/--
**§9.6 Corollary 17 field-size conditions for the smallness side conditions of the §18
composition.**

The §18 composition (`Section18CompositionInput`) requires numeric side conditions over the
§9.3 outer output and the §9.4 inner output: the `Lemma161DeltaMin`-style smallness
inequalities (from the `δ_min` expression of Lemma 9.5) and the depth-versus-decoding-degree
inequality `depth_out = 2 < d'` (the paper's `d' ≫ depth_out`). None of them follows from the
construction outputs: `Lemma93FinalRMRRConstructionOutput` only carries
`target.decodingDegree ≤ input.source.decodingDegree` (an upper bound), and the `deltaMin`/
`listMax` products are fixed by the Corollary 17 choice of field sizes. They are therefore
hypotheses, of the same kind as the §9.3 field-size fields `composed_*_budget` and the §9.4
fields `inner_*_lt_one` in `Lemma95Section96Externals`.

The structure is stated over the §9.3 outer output `outerOutput` and the §9.4 inner output
`innerOutput`; since it refers to the inner output, it is separate from
`Lemma95Section96Externals`. -/
structure Lemma95CompositionCoreExternals
    {profile : RightDegreeReductionProfile}
    {outerInput : Lemma93FinalRMRRConstructionInputRealized profile lemma93PolyQ}
    (outerOutput : Lemma93FinalRMRRConstructionOutput profile lemma93PolyQ outerInput.input)
    {innerInput : Lemma94InputProfiled profile}
    (innerOutput : Lemma94OutputProfiled profile innerInput) where
  /-- **§9.6 field-size condition `d' ≫ depth_out = 2`.** The composed depth `depth_out = 2` is
  the constant §9.3 RM-RR depth; the target decoding degree `d'` is chosen large in §9.6
  (`d' ≥ d·q(k, log d, Δ)`). The construction output only carries
  `decodingDegree ≤ input.source.decodingDegree` (an upper bound), so the lower bound `2 < d'`
  does not follow from it. -/
  outer_depth_lt_decoding :
    outerOutput.algorithm.params.depth < outerOutput.algorithm.target.decodingDegree
  /-- **§9.6 Corollary 17 inner-`δ_min` smallness.** -/
  inner_deltaMin_small :
    innerOutput.algorithm.quality.deltaMin * (innerOutput.listMax_polynomial.constant + 2) < 1
  /-- **§9.6 Corollary 17 inner-code-distance smallness.** -/
  inner_code_small :
    ((innerOutput.algorithm.source.rm.decodingDegree : ℝ) /
          (innerOutput.algorithm.source.rm.fieldCard : ℝ)
        + 1 / (innerOutput.algorithm.source.subfieldCard : ℝ)) *
      ((innerOutput.listMax_polynomial.constant + 2) *
        (innerOutput.listMax_polynomial.constant *
          Real.rpow (innerOutput.listMax_polynomial.constant + 2)
            innerOutput.listMax_polynomial.exponent)) < 1

/--
The source-domain data of the §9.4 RM ⋄ Had-LR input.
`Lemma94InputProfiledDomainRealization` is the Hadamard-side realization used by the Lemma
8.3/8.7 chain. The §18 composition needs the RM-Hadamard domain after Lemma 8.7: points
`F^w × L^τ`, values in `L`, and decoded messages restricted to RM-Hadamard codewords of degree
`≤ d'`. This realization is obtained from the §15 Lemma 8.7 domain transport.
-/
structure Lemma94InputProfiledFaithfulRMHadRealization
    {profile : RightDegreeReductionProfile}
    (input : Lemma94InputProfiled profile) where
  F : Type
  L : Type
  [fieldF : Field F]
  [fieldL : Field L]
  [fintypeF : Fintype F]
  [fintypeL : Fintype L]
  [decEqF : DecidableEq F]
  [decEqL : DecidableEq L]
  [algebraLF : Algebra L F]
  fieldCard_eq : Fintype.card F = input.source.rm.fieldCard
  subfieldCard_eq : Fintype.card L = input.source.subfieldCard
  /-- The paper's fixed linear identification `𝔽 ↪ 𝕃^τ` used in §15. -/
  vecOf : F → (Fin input.source.extensionDegree → L)
  /-- The chosen `𝕃`-basis of `𝔽` whose coordinate map is `vecOf`. -/
  basis : Module.Basis (Fin input.source.extensionDegree) L F
  /-- The source-domain embedding is the coordinate map of the chosen basis. -/
  vecOf_eq_basis : vecOf = RMHadTransportAlgebra.basisVec basis
  /-- The paper's fixed coefficient-block coordinate system for the associated Hadamard domain, at
  the encoding degree `d` (`M = binom(m+d,m)` with `d` the encoding degree; the associated
  Hadamard dimension `rmHadAssociatedHadamardDimension = M·τ` is defined via `encodingDegree`).
  It coordinatizes only the encoded codewords `{deg ≤ d} = 𝒟_enc` (the list-decoded
  `f₁..fₗ ∈ 𝒟_enc` of the paper), and is supplied by
  `ConcreteInnerRMHad.coefficientCoordEncEquiv`. At `d ≠ d'` a coordinate system at the decoding
  degree could not exist (the cardinalities `binom(m+d',m)·τ` and `M·τ` differ). -/
  coefficientCoord :
    (Fin (rmHadAssociatedHadamardDimension input.source) → L) ≃ₗ[L]
      (RMHadTransportAlgebra.boundedMonomialIndex
          input.source.rm.dimension input.source.rm.encodingDegree ×
        Fin input.source.extensionDegree → L)
  vecOf_injective : Function.Injective vecOf
  /-- The §9.4 source domain is the two-degree RM-Hadamard code domain: encoded `{deg ≤ d}` ⊊
  decoded `{deg ≤ d'}` (`d = encodingDegree`, `d' = decodingDegree`). The §9.3-output target has
  `encDeg ≠ decDeg` in general (`powerReductionTarget`), so encoded codewords have degree `≤ d`
  while the distance set is `{deg ≤ d'}`. -/
  sourceDomain_eq :
    input.sourceDomain =
      ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := F) (L := L) (τ := input.source.extensionDegree)
        input.source.rm.encodingDegree input.source.rm.decodingDegree
        input.source.rm.dimension input.source.rm.encodingDegree_le_decodingDegree vecOf

/-- The coordinate map `𝔽 → 𝕃^1`, `x ↦ (fun _ => x)`, for `𝔽 = 𝕃 = ZMod 67`, used in the witness
of `lemma94Input_faithful_realized_inhabited`. -/
def lemma94FaithfulWitnessVec : ZMod 67 → (Fin 1 → ZMod 67) :=
  fun x _ => x

/-- `lemma94FaithfulWitnessVec` is injective. -/
theorem lemma94FaithfulWitnessVec_injective :
    Function.Injective lemma94FaithfulWitnessVec := by
  intro x y hxy
  have h0 := congrFun hxy 0
  exact h0

/-- The univariate degree-`≤ 3` bounded-monomial index is the four powers `0,1,2,3`. -/
def lemma94BoundedMonomialFin1Degree3Equiv :
    RMHadTransportAlgebra.boundedMonomialIndex 1 3 ≃ Fin 4 where
  toFun m :=
    ⟨m.1 0, by
      have hdeg : m.1.degree ≤ 3 := m.2
      rw [Finsupp.degree_eq_sum] at hdeg
      exact Nat.lt_succ_of_le (by simpa using hdeg)⟩
  invFun n :=
    ⟨Finsupp.single (0 : Fin 1) n.1, by
      rw [Finsupp.degree_single]
      exact Nat.le_of_lt_succ n.2⟩
  left_inv m := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    fin_cases i
    simp
  right_inv n := by
    apply Fin.ext
    simp

/-- Adding the singleton Hadamard-coordinate factor does not change the four coefficient slots. -/
def lemma94CoeffIndexEquiv :
    (RMHadTransportAlgebra.boundedMonomialIndex 1 3 × Fin 1) ≃ Fin 4 where
  toFun mi := lemma94BoundedMonomialFin1Degree3Equiv mi.1
  invFun n := (lemma94BoundedMonomialFin1Degree3Equiv.symm n, 0)
  left_inv mi := by
    apply Prod.ext
    · simp
    · exact Subsingleton.elim _ _
  right_inv n := by
    simp

/--
The faithful §9.4 source-domain realization is inhabited.
The numerical witness is that of `lemma94Input_realized_inhabited`, with the source domain the
RM-Hadamard code domain after Lemma 8.7 instead of the associated Hadamard coefficient domain.
-/
theorem lemma94Input_faithful_realized_inhabited :
    Nonempty (Σ input : Lemma94InputProfiled rightDegreeReductionProfile,
      Lemma94InputProfiledFaithfulRMHadRealization input) := by
  classical
  let vecOf : ZMod 67 → (Fin 1 → ZMod 67) := lemma94FaithfulWitnessVec
  let basis : Module.Basis (Fin 1) (ZMod 67) (ZMod 67) :=
    Module.Basis.singleton (Fin 1) (ZMod 67)
  have hvec_basis : vecOf = RMHadTransportAlgebra.basisVec basis := by
    funext x i
    simp [vecOf, lemma94FaithfulWitnessVec, RMHadTransportAlgebra.basisVec, basis]
  refine ⟨⟨{
    sourceDomain :=
      ConcreteInnerRMHad.codeInnerDomWithDegree
        (F := ZMod 67) (L := ZMod 67) (τ := 1) 3 1 vecOf
    source :=
      { rm :=
          { fieldCard := 67
            dimension := 1
            encodingDegree := 3
            decodingDegree := 3
            one_lt_fieldCard := by norm_num
            encodingDegree_pos := by norm_num
            encodingDegree_le_decodingDegree := by norm_num
            decodingDegree_lt_fieldCard := by norm_num }
        subfieldCard := 67
        extensionDegree := 1
        one_lt_subfieldCard := by norm_num
        extensionDegree_pos := by norm_num }
    tupleArity := 1
    tupleCount := 1
    Delta := 1
    one_le_tupleArity := le_refl 1
    tupleArity_add_two_le_hadamardDimension := ?hdim
    four_le_hadamardDimension := ?hfour
    tupleCount_pos := by norm_num
    Delta_pos := by norm_num
    subfieldCard_prime := ?hprime
    fieldCard_eq_subfield_pow := ?hfpow
    hadLRDeltaMin_lt_one := ?hhad
    reduced_deltaMin_lt_one := ?hred }, ?realization⟩⟩
  case hprime => norm_num
  case hfpow => norm_num
  case hdim =>
    show 1 + 2 ≤ rmHadAssociatedHadamardDimension _
    unfold rmHadAssociatedHadamardDimension rmHadMonomialCount
    decide
  case hfour =>
    show 4 ≤ rmHadAssociatedHadamardDimension _
    unfold rmHadAssociatedHadamardDimension rmHadMonomialCount
    decide
  case hhad =>
    exact hadLRDeltaMin_lt_one_of_64_lt _ (by norm_num)
  case hred =>
    show rightDegreeReductionDeltaMin rightDegreeReductionProfile 1 (hadLRDeltaMin _) < 1
    unfold rightDegreeReductionDeltaMin
    apply max_lt
    · exact sqrt_hadLRDeltaMin_lt_one_of_64_lt _ (by norm_num)
    · have hα : rightDegreeReductionProfile.alpha = 1/2 := rfl
      have hT : rightDegreeReductionProfile.T 1 = 2 := rfl
      rw [hT, hα]
      have hbase : ((2:ℕ):ℝ) = (2:ℝ) := by norm_num
      rw [hbase]
      have hpow_pos : (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hpow_gt : (1:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) := by
        have : Real.rpow (2:ℝ) (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) :=
          Real.rpow_lt_rpow_left_iff (by norm_num) |>.mpr (by norm_num)
        simpa using this
      rw [div_lt_one hpow_pos]
      exact hpow_gt
  case realization =>
    refine
      { F := ZMod 67
        L := ZMod 67
        fieldF := inferInstance
        fieldL := inferInstance
        fintypeF := inferInstance
        fintypeL := inferInstance
        decEqF := inferInstance
        decEqL := inferInstance
        algebraLF := inferInstance
        fieldCard_eq := by norm_num
        subfieldCard_eq := by norm_num
        vecOf := vecOf
        basis := basis
        vecOf_eq_basis := hvec_basis
        coefficientCoord := by
          change
            (Fin 4 → ZMod 67) ≃ₗ[ZMod 67]
              (RMHadTransportAlgebra.boundedMonomialIndex 1 3 × Fin 1 → ZMod 67)
          let e : (RMHadTransportAlgebra.boundedMonomialIndex 1 3 × Fin 1) ≃ Fin 4 :=
            lemma94CoeffIndexEquiv
          exact (LinearEquiv.piCongrLeft
            (R := ZMod 67) (φ := fun _ : Fin 4 => ZMod 67) e).symm
        vecOf_injective := lemma94FaithfulWitnessVec_injective
        sourceDomain_eq := rfl }

/--
The faithful §9.4 construction over the RM-Hadamard code domain after Lemma 8.7.
The proof has the same three steps as `lemma94_profiled_for`, with the source domain as in §15:
Lemma 8.3 is run on the associated Hadamard coefficient domain `𝕃^(Mτ)`, the faithful Lemma 8.7
transport takes it to the RM-Hadamard code domain `𝔽^w × 𝕃^τ`, and Lemma 8.5(2) performs the
right-degree reduction. All displayed §9.4 bounds are derived from the chained §8 outputs.
-/
noncomputable def lemma94_profiled_faithful_for (family : BipartiteExpanderFamily)
    (input : Lemma94InputProfiled family.toRightDegreeReductionProfile)
    (realization : Lemma94InputProfiledFaithfulRMHadRealization input) :
    Lemma94OutputProfiled family.toRightDegreeReductionProfile input := by
  classical
  letI := realization.fieldF
  letI := realization.fieldL
  letI := realization.algebraLF
  letI := realization.fintypeF
  letI := realization.fintypeL
  letI := realization.decEqF
  letI := realization.decEqL
  letI := realization.algebraLF
  let profile := family.toRightDegreeReductionProfile
  set H : HadamardDomainProfile :=
    { fieldCard := input.source.subfieldCard
      dimension := rmHadAssociatedHadamardDimension input.source
      one_lt_fieldCard := input.source.one_lt_subfieldCard
      fieldCard_prime := input.subfieldCard_prime } with hH
  let hadSourceDomain : FunctionDomain :=
    hadamardFunctionDomain realization.L (rmHadAssociatedHadamardDimension input.source)
  let hadInput : Lemma83HadLRConstructionInput :=
    { sourceDomain := hadSourceDomain, source := H
      tupleArity := input.tupleArity, tupleCount := input.tupleCount
      tupleArity_add_two_le_dimension := input.tupleArity_add_two_le_hadamardDimension
      four_le_dimension := input.four_le_hadamardDimension
      tupleCount_pos := input.tupleCount_pos
      deltaMin_lt_one := input.hadLRDeltaMin_lt_one }
  let out83 := (lemma83_hadLeftReader_construction hadInput
    { F := realization.L
      fieldF := realization.fieldL
      fintypeF := realization.fintypeL
      decEqF := realization.decEqL
      fieldCard_eq := by
        simpa [hadInput, hH] using realization.subfieldCard_eq
      sourceDomain_eq := by
        simp [hadInput, hadSourceDomain, hH] }).some
  let input87 : Lemma87FaithfulHadToRMHadInput :=
    { F := realization.F
      L := realization.L
      fieldF := realization.fieldF
      fieldL := realization.fieldL
      fintypeF := realization.fintypeF
      fintypeL := realization.fintypeL
      decEqF := realization.decEqF
      decEqL := realization.decEqL
      sourceDomain := input.sourceDomain
      source := input.source
      hadAlgorithm := out83.algorithm
      vecOf := realization.vecOf
      vecOf_injective := realization.vecOf_injective
      fieldCard_eq := realization.fieldCard_eq
      subfieldCard_eq := realization.subfieldCard_eq
      had_fieldCard_eq := by rw [out83.source_eq]
      had_dimension_eq := by rw [out83.source_eq]
      had_sourceDomain_eq := by
        rw [out83.sourceDomain_eq]
      sourceDomain_eq_code := realization.sourceDomain_eq }
  let realization87 : Lemma87FaithfulSection15Realization input87 :=
    { algebraLF := realization.algebraLF
      basis := realization.basis
      vecOf_eq_basis := by
        change input87.vecOf = RMHadTransportAlgebra.basisVec realization.basis
        exact realization.vecOf_eq_basis
      coefficientCoord := by
        change
          (Fin (rmHadAssociatedHadamardDimension input.source) → realization.L) ≃ₗ[realization.L]
            (RMHadTransportAlgebra.boundedMonomialIndex
                input.source.rm.dimension input.source.rm.encodingDegree ×
              Fin input.source.extensionDegree → realization.L)
        exact realization.coefficientCoord }
  let out87 :=
    (lemma87_hadLeftReader_to_faithful_rmHadLeftReader_of_realization input87 realization87).some
  have hq87 : out87.algorithm.quality = out83.algorithm.quality := out87.quality_eq
  have hp87 : out87.algorithm.params = out83.algorithm.params := out87.params_eq
  have hdm87 : out87.algorithm.quality.deltaMin
      = 2 * Real.rpow ((1:ℝ)/(input.source.subfieldCard:ℝ)) (1/6) := by
    rw [hq87, out83.deltaMin_eq]; rfl
  have hredlt : rightDegreeReductionDeltaMin profile input.Delta
      out87.algorithm.quality.deltaMin < 1 := by
    rw [hdm87]; exact input.reduced_deltaMin_lt_one
  let out85 := (lemma85_rmHadRightDegreeReduction family
    { profile := profile, Delta := input.Delta, algorithm := out87.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hredlt } rfl).some
  have hLlt : 1 < input.source.subfieldCard := input.source.one_lt_subfieldCard
  have hDeltaPos : 1 ≤ input.Delta := input.Delta_pos
  -- Size data with the exponent explicit, collected in one `∃` (a Prop) so that the
  -- record fields can read it off via `.choose`/`.choose_spec` in this `def` body.
  have hsize94 : ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧ η ≤ 2 ∧
      ((out85.algorithm.params.size : ℕ) : ℝ) ≤
        C * (input.tupleCount : ℝ) *
          Real.rpow (input.source.rm.fieldCard : ℝ) (η * (rmHadMonomialCount input.source : ℝ)) *
          (input.Delta : ℝ) ∧
      C ≤ (4 * rightDegreeReductionSizeConst profile) *
        (input.source.rm.fieldCard : ℝ) ^ (input.tupleArity + 2) := by
    obtain ⟨C5, hC5, h85size, hC5bound⟩ := out85.size_bound
    obtain ⟨C3, c3, hC3, hc3, hc3cap, hc3field, h83size⟩ := out83.size_bound_cap
    have hp87size : out87.algorithm.params.size = out83.algorithm.params.size := by rw [hp87]
    obtain ⟨hpos, hnn, hbd⟩ :=
      size_bridge_data out85.algorithm.params.size out83.algorithm.params.size
        input.tupleCount input.source.subfieldCard input.source.rm.fieldCard
        (rmHadMonomialCount input.source) input.source.extensionDegree
        C5 c3 C3 hC5 hC3 hc3 hLlt input.Delta input.fieldCard_eq_subfield_pow
        (by rw [hp87size] at h85size; exact h85size)
        (by simpa [hadInput, hH, rmHadAssociatedHadamardDimension, Nat.cast_mul, mul_assoc]
          using h83size)
    have hc3field' : C3 ≤ 4 * (input.source.subfieldCard : ℝ) ^ (input.tupleArity + 2) :=
      hc3field
    have hsizeCfp : C5 * C3 ≤ (4 * rightDegreeReductionSizeConst profile) *
        (input.source.rm.fieldCard : ℝ) ^ (input.tupleArity + 2) :=
      section94_sizeC_uniformBound hC3 hC5bound
        (rightDegreeReductionSizeConst_pos profile) hc3field' (by positivity)
        (rmHad_subfieldCard_le_rmFieldCard input)
    exact ⟨C5 * C3, c3, hpos, hnn, hc3cap, hbd, hsizeCfp⟩
  refine ({ algorithm := out85.algorithm
            sourceDomain_eq := by rw [out85.sourceDomain_eq, out87.sourceDomain_eq]
            source_eq := by rw [out85.source_eq, out87.source_eq]
            tupleArity_eq := by rw [out85.tupleArity_eq, out87.tupleArity_eq, out83.tupleArity_eq]
            tupleCount_eq := by rw [out85.tupleCount_eq, out87.tupleCount_eq, out83.tupleCount_eq]
            rightAlphabet_card_eq := ?rightAlphabet
            leftAlphabet_logNatSize_le := ?leftAlphabet
            size_C := hsize94.choose
            size_exponent := hsize94.choose_spec.choose
            size_C_pos := hsize94.choose_spec.choose_spec.1
            size_uniformC := 4 * rightDegreeReductionSizeConst profile
            size_uniformC_pos := by
              have hp := rightDegreeReductionSizeConst_pos profile; linarith
            size_C_le_fieldpow := hsize94.choose_spec.choose_spec.2.2.2.2
            size_exponent_nonneg := hsize94.choose_spec.choose_spec.2.1
            size_exponent_le_two := hsize94.choose_spec.choose_spec.2.2.1
            size_bound_canonical := hsize94.choose_spec.choose_spec.2.2.2.1
            block_bound := ?block
            block_le_two_tupleArity := ?blockSmall
            degLeft_bound := ?degLeft
            degLeft_le_T_mul_subfield_pow_add_two := ?degLeftExact
            degRight_bound := ?degRight
            degRight_eq_T := ?degRight_eq_T
            deltaMin_bound := ?deltaMin
            listMax_polynomial := ?listMax } :
          Lemma94OutputProfiled family.toRightDegreeReductionProfile input)
  case deltaMin =>
    exact rmHadInnerDeltaWitness profile input.source.subfieldCard input.Delta hLlt hDeltaPos
      out85.algorithm.quality.deltaMin (by rw [out85.deltaMin_eq, hdm87])
  case listMax =>
    have hlm87 : ∀ δ : ℝ, out87.algorithm.quality.listMax.bound δ = twoOverDeltaCubedListMax δ := by
      intro δ; rw [hq87]; exact out83.listMax_eq δ
    refine listMax_helper out85.algorithm.quality.listMax.bound (fun δ => ?_)
    rw [out85.listMax_eq δ, rightDegreeReductionListMax, rightDegreeReductionListMax, hlm87]
  case rightAlphabet =>
    calc
      @Fintype.card out85.algorithm.uniformStructure.SigmaB.Decoded inferInstance =
          @Fintype.card out87.algorithm.uniformStructure.SigmaB.Decoded inferInstance :=
        out85.rightAlphabet_card_eq
      _ = @Fintype.card out83.algorithm.uniformStructure.SigmaB.Decoded inferInstance :=
        out87.rightAlphabet_card_eq
      _ = input.source.subfieldCard := by
        simpa [hadInput, hH] using out83.rightAlphabet_card_eq
  case leftAlphabet =>
    have hb85 : out85.algorithm.params.block = out83.algorithm.params.block := by
      rw [out85.block_eq, hp87]
    calc
      PCP.logNatSize
          (@Fintype.card out85.algorithm.uniformStructure.SigmaA.Decoded inferInstance)
          =
        PCP.logNatSize
          (@Fintype.card out83.algorithm.uniformStructure.SigmaA.Decoded inferInstance) := by
            rw [out85.uniformSigmaA_eq, out87.uniformSigmaA_eq]
      _ ≤ (out83.algorithm.params.block : ℝ) *
            (2 * PCP.logNatSize input.source.subfieldCard) := by
          simpa [hadInput, hH] using out83.leftAlphabet_logNatSize_le
      _ = (out85.algorithm.params.block : ℝ) *
            (2 * PCP.logNatSize input.source.subfieldCard) := by
          rw [hb85]
  case block =>
    obtain ⟨C3, hC3, h83block⟩ := out83.block_bound
    have hb85 : out85.algorithm.params.block = out83.algorithm.params.block := by
      rw [out85.block_eq, hp87]
    have h85block : ((out85.algorithm.params.block : ℕ) : ℝ)
        ≤ C3 * ((input.tupleArity + 1 : ℕ) : ℝ) * PCP.logNatSize input.source.subfieldCard := by
      rw [hb85]; simpa [hH] using h83block
    exact block_helper out85.algorithm.params.block input.tupleArity input.source.subfieldCard
      C3 hC3 input.one_le_tupleArity h85block
  case blockSmall =>
    have hb85 : out85.algorithm.params.block = out83.algorithm.params.block := by
      rw [out85.block_eq, hp87]
    calc
      out85.algorithm.params.block = out83.algorithm.params.block := hb85
      _ = input.tupleArity + 1 := by
          rw [out83.block_eq]
      _ ≤ 2 * input.tupleArity := by
          have hk : 1 ≤ input.tupleArity := input.one_le_tupleArity
          omega
  case degLeft =>
    obtain ⟨C3, c3, hC3, hc3, h83dl⟩ := out83.degLeft_bound
    obtain ⟨CT, hCT, hTle⟩ := degRight_helper profile input.Delta (by omega)
    have hdl85 : ((out85.algorithm.params.degLeft : ℕ) : ℝ)
        = ((profile.T input.Delta : ℕ) : ℝ) * ((out83.algorithm.params.degLeft : ℕ) : ℝ) := by
      rw [out85.degLeft_eq, hp87]; push_cast; ring
    have h83dl' : ((out83.algorithm.params.degLeft : ℕ) : ℝ)
        ≤ C3 * Real.rpow (input.source.subfieldCard : ℝ) (c3 * (input.tupleArity : ℝ)) := by
      simpa [hH] using h83dl
    exact degLeft_bridge out85.algorithm.params.degLeft out83.algorithm.params.degLeft
      input.source.subfieldCard (profile.T input.Delta) input.tupleArity input.Delta
      CT C3 c3 hCT hC3 hc3 hLlt hdl85 hTle h83dl'
  case degLeftExact =>
    have hdl85 : ((out85.algorithm.params.degLeft : ℕ) : ℝ)
        = ((profile.T input.Delta : ℕ) : ℝ) * ((out83.algorithm.params.degLeft : ℕ) : ℝ) := by
      rw [out85.degLeft_eq, hp87]
      push_cast
      ring
    have h83 :
        ((out83.algorithm.params.degLeft : ℕ) : ℝ) ≤
          Real.rpow (input.source.subfieldCard : ℝ) ((input.tupleArity : ℝ) + 2) := by
      simpa [hadInput, hH] using out83.degLeft_le_field_pow_add_two
    calc
      ((out85.algorithm.params.degLeft : ℕ) : ℝ)
          = ((profile.T input.Delta : ℕ) : ℝ) *
              ((out83.algorithm.params.degLeft : ℕ) : ℝ) := hdl85
      _ ≤ ((profile.T input.Delta : ℕ) : ℝ) *
            Real.rpow (input.source.subfieldCard : ℝ) ((input.tupleArity : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left h83 (by positivity)
  case degRight =>
    obtain ⟨CT, hCT, hTle⟩ := degRight_helper profile input.Delta (by omega)
    exact ⟨CT, hCT, by rw [out85.degRight_eq]; exact hTle⟩
  case degRight_eq_T =>
    exact out85.degRight_eq

/-- The faithful §9.4 RM-Hadamard inner construction has soundness constant at most `12`:
Section 11 contributes `10`, Lemma 8.7 preserves it, and the final §13 right-degree reduction
adds `2`. -/
theorem lemma94_profiled_faithful_for_soundnessConstant_le_twelve
    (family : BipartiteExpanderFamily)
    (input : Lemma94InputProfiled family.toRightDegreeReductionProfile)
    (realization : Lemma94InputProfiledFaithfulRMHadRealization input) :
    (lemma94_profiled_faithful_for family input realization).algorithm.soundnessConstant ≤ 12 := by
  classical
  let := realization.fieldF
  let := realization.fieldL
  let := realization.algebraLF
  let := realization.fintypeF
  let := realization.fintypeL
  let := realization.decEqF
  let := realization.decEqL
  let := realization.algebraLF
  let profile := family.toRightDegreeReductionProfile
  set H : HadamardDomainProfile :=
    { fieldCard := input.source.subfieldCard
      dimension := rmHadAssociatedHadamardDimension input.source
      one_lt_fieldCard := input.source.one_lt_subfieldCard
      fieldCard_prime := input.subfieldCard_prime } with hH
  let hadSourceDomain : FunctionDomain :=
    hadamardFunctionDomain realization.L (rmHadAssociatedHadamardDimension input.source)
  let hadInput : Lemma83HadLRConstructionInput :=
    { sourceDomain := hadSourceDomain, source := H
      tupleArity := input.tupleArity, tupleCount := input.tupleCount
      tupleArity_add_two_le_dimension := input.tupleArity_add_two_le_hadamardDimension
      four_le_dimension := input.four_le_hadamardDimension
      tupleCount_pos := input.tupleCount_pos
      deltaMin_lt_one := input.hadLRDeltaMin_lt_one }
  let out83 := (lemma83_hadLeftReader_construction hadInput
    { F := realization.L
      fieldF := realization.fieldL
      fintypeF := realization.fintypeL
      decEqF := realization.decEqL
      fieldCard_eq := by
        simpa [hadInput, hH] using realization.subfieldCard_eq
      sourceDomain_eq := by
        simp [hadInput, hadSourceDomain, hH] }).some
  let input87 : Lemma87FaithfulHadToRMHadInput :=
    { F := realization.F
      L := realization.L
      fieldF := realization.fieldF
      fieldL := realization.fieldL
      fintypeF := realization.fintypeF
      fintypeL := realization.fintypeL
      decEqF := realization.decEqF
      decEqL := realization.decEqL
      sourceDomain := input.sourceDomain
      source := input.source
      hadAlgorithm := out83.algorithm
      vecOf := realization.vecOf
      vecOf_injective := realization.vecOf_injective
      fieldCard_eq := realization.fieldCard_eq
      subfieldCard_eq := realization.subfieldCard_eq
      had_fieldCard_eq := by rw [out83.source_eq]
      had_dimension_eq := by rw [out83.source_eq]
      had_sourceDomain_eq := by
        rw [out83.sourceDomain_eq]
      sourceDomain_eq_code := realization.sourceDomain_eq }
  let realization87 : Lemma87FaithfulSection15Realization input87 :=
    { algebraLF := realization.algebraLF
      basis := realization.basis
      vecOf_eq_basis := by
        change input87.vecOf = RMHadTransportAlgebra.basisVec realization.basis
        exact realization.vecOf_eq_basis
      coefficientCoord := by
        change
          (Fin (rmHadAssociatedHadamardDimension input.source) → realization.L) ≃ₗ[realization.L]
            (RMHadTransportAlgebra.boundedMonomialIndex
                input.source.rm.dimension input.source.rm.encodingDegree ×
              Fin input.source.extensionDegree → realization.L)
        exact realization.coefficientCoord }
  let out87 :=
    (lemma87_hadLeftReader_to_faithful_rmHadLeftReader_of_realization input87 realization87).some
  have hdm87 : out87.algorithm.quality.deltaMin
      = 2 * Real.rpow ((1:ℝ)/(input.source.subfieldCard:ℝ)) (1/6) := by
    rw [out87.quality_eq, out83.deltaMin_eq]
    rfl
  have hredlt : rightDegreeReductionDeltaMin profile input.Delta
      out87.algorithm.quality.deltaMin < 1 := by
    rw [hdm87]
    exact input.reduced_deltaMin_lt_one
  let out85 := (lemma85_rmHadRightDegreeReduction family
    { profile := profile, Delta := input.Delta, algorithm := out87.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hredlt } rfl).some
  change out85.algorithm.soundnessConstant ≤ 12
  calc
    out85.algorithm.soundnessConstant ≤ out87.algorithm.soundnessConstant + 2 :=
      out85.soundnessConstant_bound
    _ = out83.algorithm.soundnessConstant + 2 := by rw [out87.soundnessConstant_eq]
    _ = 10 + 2 := by rw [out83.soundnessConstant_eq]
    _ = 12 := by norm_num

/-- The `𝕃^τ` basis-coordinate map `vecOf = basisVec basis` is surjective (it is the `equivFun`
of an `𝕃`-basis of `𝔽`, hence a bijection). This is the `vecOf_surjective` field of the §9.5 R2
realization, obtained from the `basis`/`vecOf_eq_basis` data of the faithful §9.4 realization;
with `basisVec_injective` it gives the bijection `𝔽 ≃ 𝕃^τ` (`|𝔽| = |𝕃|^τ`) behind the §15
Hadamard value duality. -/
theorem rmHadBasisVec_surjective {F L : Type} [Field L] [Field F] [Algebra L F] {τ : ℕ}
    (basis : Module.Basis (Fin τ) L F) :
    Function.Surjective (RMHadTransportAlgebra.basisVec basis) :=
  basis.equivFun.surjective

/-- The `𝕃^τ` basis-coordinate map is bijective, giving the identification `𝔽 ≃ 𝕃^τ`. -/
theorem rmHadBasisVec_bijective {F L : Type} [Field L] [Field F] [Algebra L F] {τ : ℕ}
    (basis : Module.Basis (Fin τ) L F) :
    Function.Bijective (RMHadTransportAlgebra.basisVec basis) :=
  basis.equivFun.bijective

/-- **§15 field-tower cardinality.** The paper: "there are `|𝕃^τ| = |𝔽|` linear functions
`𝕃^τ → 𝕃`". An `𝕃`-basis of `𝔽` indexed by `Fin τ` gives `[𝔽 : 𝕃] = τ`, hence `|𝔽| = |𝕃|^τ`
(`Module.card_eq_pow_finrank`). -/
theorem rmHadFieldCard_eq_subfieldCard_pow {F L : Type} [Field L] [Field F] [Algebra L F]
    [Fintype F] [Fintype L] {τ : ℕ} (basis : Module.Basis (Fin τ) L F) :
    Fintype.card F = Fintype.card L ^ τ := by
  have hfr : Module.finrank L F = τ := by
    rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]
  rw [Module.card_eq_pow_finrank (K := L) (V := F), hfr]

/-- **τ-transport for the two-degree RM ⋄ Had code domain.** Transporting the Hadamard extension
degree `τ` along `h : τ₁ = τ₂` and precomposing the coordinate map `g : 𝔽 → (Fin τ₂ → 𝕃)` with
`Fin.cast h` gives the same `FunctionDomain`. The §9.5 R2 realization uses this §15 reindexing to
match the `vecOf` indexed by `composition.inner.source.extensionDegree` (transported from the
`vecOf` of the faithful §9.4 realization, indexed by `input.input.source.extensionDegree`) with
its own `sourceDomain_eq`. Proved by `subst` (then `Fin.cast rfl = id`). -/
theorem codeInnerDomWithDegree2_cast_tau
    {F L : Type} [Field F] [Fintype F] [DecidableEq F] [Field L] [Fintype L] [DecidableEq L]
    {τ₁ τ₂ : ℕ} (h : τ₁ = τ₂) (d d' w : ℕ) (hdd' : d ≤ d') (g : F → (Fin τ₂ → L)) :
    ConcreteInnerRMHad.codeInnerDomWithDegree2 (F := F) (L := L) (τ := τ₂) d d' w hdd' g =
      ConcreteInnerRMHad.codeInnerDomWithDegree2 (F := F) (L := L) (τ := τ₁) d d' w hdd'
        (fun x i => g x (Fin.cast h i)) := by
  subst h
  rfl

/-- `Real.log x ≤ Real.sqrt x` for `x > 0`. Used to build the §9.5 `SubpowerLogProductWitness`
(`log(k·d) ≤ m^{1/2}`). -/
theorem rmHadLog_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  -- Write `t = x^{1/4}`.  Then `log x = 4 log t ≤ 4(t − 1) ≤ t² = √x`, the last step being
  -- `(t − 2)² ≥ 0`.
  set t : ℝ := x ^ (1/4 : ℝ) with ht
  have htpos : 0 < t := Real.rpow_pos_of_pos hx _
  have hlog4 : Real.log x = 4 * Real.log t := by
    rw [ht, Real.log_rpow hx]; ring
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  have ht2 : t ^ 2 = Real.sqrt x := by
    rw [ht, ← Real.rpow_natCast (x ^ (1/4 : ℝ)) 2, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]
    norm_num
  calc Real.log x = 4 * Real.log t := hlog4
    _ ≤ 4 * (t - 1) := by linarith
    _ ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 2)]
    _ = Real.sqrt x := ht2

/-- A `SubpowerLogProductWitness` with exponent `1/2`: when `max 2 (k·d) ≤ max 2 m`, the bound
`log(k·d) ≤ m^{1/2}` holds (by `rmHadLog_le_sqrt`). This provides the `log_kd_subpower` field of
`Lemma95FinalRMHadLRConstructionInput` when the RM dimension `m` is chosen large. -/
def rmHadSubpowerWitness_of (m k d : ℕ) (hkd : Nat.max 2 (k * d) ≤ Nat.max 2 m) :
    SubpowerLogProductWitness m k d where
  exponent := 1/2
  exponent_pos := by norm_num
  exponent_lt_one := by norm_num
  bound := by
    have hkdR : ((Nat.max 2 (k * d) : ℕ) : ℝ) ≤ ((Nat.max 2 m : ℕ) : ℝ) := by exact_mod_cast hkd
    have hmpos : (0 : ℝ) < ((Nat.max 2 m : ℕ) : ℝ) := by
      have : (2 : ℕ) ≤ Nat.max 2 m := le_max_left _ _
      have : (2 : ℝ) ≤ ((Nat.max 2 m : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hkdpos : (0 : ℝ) < ((Nat.max 2 (k * d) : ℕ) : ℝ) := by
      have : (2 : ℕ) ≤ Nat.max 2 (k * d) := le_max_left _ _
      have : (2 : ℝ) ≤ ((Nat.max 2 (k * d) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    -- `logNatSize (max 2 (k*d)) = log (max 2 (k*d))` (the inner max is already ≥ 2).
    have hmax_idem : Nat.max (Nat.max 2 (k * d)) 2 = Nat.max 2 (k * d) :=
      max_eq_left (le_max_left _ _)
    have hlog_eq : PCP.logNatSize (Nat.max 2 (k * d))
        = Real.log ((Nat.max 2 (k * d) : ℕ) : ℝ) := by
      unfold PCP.logNatSize
      rw [hmax_idem]
    rw [hlog_eq]
    have hrpow : Real.rpow ((Nat.max 2 m : ℕ) : ℝ) (1/2) = Real.sqrt ((Nat.max 2 m : ℕ) : ℝ) :=
      (Real.sqrt_eq_rpow _).symm
    rw [hrpow]
    calc Real.log ((Nat.max 2 (k * d) : ℕ) : ℝ)
        ≤ Real.sqrt ((Nat.max 2 (k * d) : ℕ) : ℝ) := rmHadLog_le_sqrt hkdpos
      _ ≤ Real.sqrt ((Nat.max 2 m : ℕ) : ℝ) := Real.sqrt_le_sqrt hkdR

/-- The §9.5 RM ⋄ Had decoding degree used by `lemma95FinalRMHadInput_realized_inhabited`:
`d' = encDeg · q(k, ⌈log₂(encDeg+2)⌉, Δ)` at `encDeg = 5`, `k = Δ = 1`, exactly the left-hand side
of `decoding_condition`, so that condition holds by `le_refl`. (Numerically `Nat.clog 2 7 = 3`,
`lemma93PolyQ 1 3 1 = 6^4 = 1296`, so `d' = 6480`.) -/
def lemma95L1DecodingDegree : ℕ :=
  5 * lemma93PolyQ 1 (Nat.clog 2 (5 + 2)) 1

theorem lemma95L1_five_le_decodingDegree : 5 ≤ lemma95L1DecodingDegree := by
  have hpos : 1 ≤ lemma93PolyQ 1 (Nat.clog 2 (5 + 2)) 1 := by
    unfold lemma93PolyQ; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold lemma95L1DecodingDegree
  omega

/-- The family-dependent field exponent for `lemma95FinalRMHadInput_realized_inhabited`: `2^b`
must exceed `2·(k + T(Δ))` (the half-field-size slack) and the decoding degree `d'`. Taking
`b = max 2 (max (2·(1 + T 1)) (d' + 1))` and using `n < 2^n ≤ 2^b` gives both. -/
def lemma95L1FieldExp (family : BipartiteExpanderFamily) : ℕ :=
  Nat.max 2 (Nat.max (2 * (1 + family.T 1)) (lemma95L1DecodingDegree + 1))

theorem lemma95L1FieldExp_ge_two (family : BipartiteExpanderFamily) :
    2 ≤ lemma95L1FieldExp family :=
  le_max_left _ _

/-- `d' < 2^b` for this field exponent (the `decodingDegree_lt_fieldCard` side). -/
theorem lemma95L1_decoding_lt_pow (family : BipartiteExpanderFamily) :
    lemma95L1DecodingDegree < 2 ^ lemma95L1FieldExp family := by
  have h1 : lemma95L1DecodingDegree + 1 ≤ lemma95L1FieldExp family :=
    le_max_of_le_right (le_max_right _ _)
  have h2 : lemma95L1FieldExp family < 2 ^ lemma95L1FieldExp family := Nat.lt_two_pow_self
  omega

/-- `2·(1 + T 1) ≤ 2^b` for this field exponent (the half-field-size slack). -/
theorem lemma95L1_slack_le_pow (family : BipartiteExpanderFamily) :
    2 * (1 + family.T 1) ≤ 2 ^ lemma95L1FieldExp family := by
  have h1 : 2 * (1 + family.T 1) ≤ lemma95L1FieldExp family :=
    le_max_of_le_right (le_max_left _ _)
  have h2 : lemma95L1FieldExp family < 2 ^ lemma95L1FieldExp family := Nat.lt_two_pow_self
  omega

/--
**A realized §9.5 RM ⋄ Had input exists.**

For every bipartite-expander family this gives a value of
`Lemma95FinalRMHadLRConstructionInputRealized family.toRightDegreeReductionProfile lemma93PolyQ`,
the input of `lemma95_r2ProducerData_balanced`. It follows the §9.4 version
`lemma94Input_faithful_realized_inhabited`, with two generalizations:
1. a three-field tower `𝕃 = ZMod 2 ⊆ 𝕂 = GF(2) ⊆ 𝔽 = GF(2^b)` from `nonempty_finiteFieldTower`
   (`a = 1 ∣ b`, `1 < b`), with the `[Algebra 𝕃 𝔽]` and `[Algebra 𝕂 𝔽]` instances, the sizes
   `|𝕃| = 2`, `|𝕂| = 2`, `|𝔽| = 2^b`, and the §15 `𝕃`-basis `Module.Basis (Fin b) 𝕃 𝔽`;
2. the two-degree code domain `codeInnerDomWithDegree2 encDeg decDeg` (with
   `encDeg = 5 < decDeg = 5·q(…)`), not the single-degree §9.4 form.

The only side condition of the input that depends on the profile
(`tupleArity + profile.T Delta ≤ fieldCard / 2`, here `1 + family.T 1 ≤ 2^b / 2`) holds for every
family because the field exponent `b = lemma95L1FieldExp family` grows with `family.T 1` (and
with the decoding degree).
-/
theorem lemma95FinalRMHadInput_realized_inhabited (family : BipartiteExpanderFamily) :
    Nonempty (Lemma95FinalRMHadLRConstructionInputRealized
      family.toRightDegreeReductionProfile lemma93PolyQ) := by
  classical
  set b : ℕ := lemma95L1FieldExp family with hb
  have hb2 : 2 ≤ b := lemma95L1FieldExp_ge_two family
  -- The three-field tower `ZMod 2 ⊆ GF(2) ⊆ GF(2^b)`.
  obtain ⟨tower⟩ := nonempty_finiteFieldTower 2 1 b (by norm_num) (by omega) (one_dvd b)
  let : Field tower.F := tower.fieldF
  let : Field tower.K := tower.fieldK
  let : Fintype tower.F := tower.fintypeF
  let : Fintype tower.K := tower.fintypeK
  let : DecidableEq tower.F := tower.decEqF
  let : DecidableEq tower.K := tower.decEqK
  let : Algebra (ZMod 2) tower.F := tower.algebraZModpF
  set d' : ℕ := lemma95L1DecodingDegree with hd'
  have hd'_lt : d' < 2 ^ b := lemma95L1_decoding_lt_pow family
  have hslack : 2 * (1 + family.T 1) ≤ 2 ^ b := lemma95L1_slack_le_pow family
  have hcardF : Fintype.card tower.F = 2 ^ b := tower.cardF
  have hcardK : Fintype.card tower.K = 2 := by simpa using tower.cardK
  have hcardL : Fintype.card (ZMod 2) = 2 := by simp
  -- `vecOf` from the §15 basis.
  let vecOf : tower.F → (Fin b → ZMod 2) := RMHadTransportAlgebra.basisVec tower.basis
  have hvec_inj : Function.Injective vecOf := RMHadTransportAlgebra.basisVec_injective tower.basis
  refine ⟨{
    input :=
      { sourceDomain :=
          ConcreteInnerRMHad.codeInnerDomWithDegree2
            (F := tower.F) (L := ZMod 2) (τ := b) 5 d' 5
              (by rw [hd']; exact lemma95L1_five_le_decodingDegree) vecOf
        source :=
          { rm :=
              { fieldCard := 2 ^ b
                dimension := 5
                encodingDegree := 5
                decodingDegree := d'
                one_lt_fieldCard := by
                  have : (2 : ℕ) ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
                  omega
                encodingDegree_pos := by norm_num
                encodingDegree_le_decodingDegree := by
                  rw [hd']; exact lemma95L1_five_le_decodingDegree
                decodingDegree_lt_fieldCard := hd'_lt }
            subfieldCard := 2
            extensionDegree := b
            one_lt_subfieldCard := by norm_num
            extensionDegree_pos := by omega }
        subfieldKCard := 2
        tupleArity := 1
        tupleCount := 1
        Delta := 1
        subfieldL_prime := by norm_num
        one_lt_subfieldKCard := by norm_num
        subfieldK_le_fieldCard := by
          have : (2 : ℕ) ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
          exact this
        dimension_gt_four := by norm_num
        one_le_tupleArity := le_refl 1
        Delta_pos := by norm_num
        tupleArity_add_T_le_half_fieldCard := by
          show 1 + family.toRightDegreeReductionProfile.T 1 ≤ (2 ^ b) / 2
          rw [BipartiteExpanderFamily.toRightDegreeReductionProfile_T]
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          omega
        decoding_condition := by
          show 5 * lemma93PolyQ 1 (Nat.clog 2 (5 + 2)) 1 ≤ d'
          rw [hd', lemma95L1DecodingDegree]
        log_kd_subpower := by
          refine rmHadSubpowerWitness_of 5 1 5 ?_
          norm_num }
    realization :=
      { L := ZMod 2
        K := tower.K
        F := tower.F
        fieldL := inferInstance
        fieldK := tower.fieldK
        fieldF := tower.fieldF
        algebraLF := tower.algebraZModpF
        algebraKF := tower.algebraKF
        fintypeL := inferInstance
        fintypeK := tower.fintypeK
        fintypeF := tower.fintypeF
        decEqL := inferInstance
        decEqF := tower.decEqF
        subfieldL_card_eq := by simp [hcardL]
        subfieldK_card_eq := by simp [hcardK]
        fieldCard_eq := by simp [hcardF]
        vecOf := vecOf
        vecOf_injective := hvec_inj
        basis := tower.basis
        vecOf_eq_basis := rfl
        sourceDomain_eq := rfl } }⟩

/--
**A realized §9.5 input over the field of the large-prime selector.**

Like `lemma95FinalRMHadInput_realized_inhabited`, but the §9.5 RM ⋄ Had realized input is built
over the field of the §9.6 selector, `𝔽 = GaloisField p τ` (`p = sel.selected.fieldPrime`,
`τ = sel.selected.fieldDegree`), with prime subfield `𝕃 = ZMod p`, so that the §9.3 outer input
derived from it by `lemma95_outerInput` has `source = sel.selected.source` and
`F = GaloisField p τ` definitionally; this makes `selected_source_eq`/`selected_sourceDomain_eq`
hold by `rfl`.
* `realization.F := GaloisField p τ` (the selector's `toInnerRealization.snd.F`), with the
  selector's `Fintype.ofFinite`/`Classical.decEq` instances, so the derived §9.3
  `reedMullerFunctionDomain` is that of the outer construction.
* `realization.L := ZMod p` (the prime subfield; `|𝕃| = p` is a large prime, which gives
  `subfieldL_prime` and the condition `hDeltaMin` later).
* `realization.K := tower.K` (the §9.6 subfield tower `𝕂 = GF(p^{g₁}) ⊊ 𝔽 = GF(p^τ)`, the same
  instance used by `sel.selected.toOuterRealization`, so `algebraKF` and the §15 basis are the
  same embedding; `K ⊊ F` since `g₁ < τ`).
* `input.source.rm := sel.selected.source`, `extensionDegree := τ`, `subfieldCard := p`.

The §9.5 `decoding_condition` (`encDeg · q(k, ⌈log₂(encDeg+2)⌉, Δ) ≤ d'`) and the
`log_kd_subpower` witness (`log(k·encDeg) ≤ m^{exponent}`) are the hypotheses `hdec`/`hsub`:
they are numeric conditions on the `d'`/`m` chosen by the §9.6 selection, which the grid
selection proves from `section96GridDecodingDegree` and `gridSubpowerWitness`. They fail for the
generic selector with dimension `5` and `encDeg = 1` at large `k`, so they cannot be proved here
for every selector. -/
noncomputable def lemma95R2Input_of_selected
    (family : BipartiteExpanderFamily) {α ε : ℝ} {n k N : ℕ}
    (sel : Section96SelectedParametersFor family.toRightDegreeReductionProfile α n k N ε)
    (hdec : sel.selected.source.encodingDegree *
        lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
          sel.selected.Delta ≤ sel.selected.source.decodingDegree)
    (hsub : SubpowerLogProductWitness
        sel.selected.source.dimension k sel.selected.source.encodingDegree) :
    Lemma95FinalRMHadLRConstructionInputRealized
      family.toRightDegreeReductionProfile lemma93PolyQ :=
  let p : ℕ := sel.selected.fieldPrime
  let τ : ℕ := sel.selected.fieldDegree
  let g₁ : ℕ := sel.selected.subfieldDegree
  have hpf : Fact (Nat.Prime p) := ⟨sel.selected.fieldPrime_prime⟩
  have hτ : NeZero τ := ⟨sel.selected.degree_ne_zero⟩
  -- The §9.6 subfield tower `ZMod p ⊆ 𝕂 = GF(p^{g₁}) ⊊ 𝔽 = GF(p^τ)`, the same instance
  -- `sel.toOuterRealization` uses (`sel.selected.toFieldTower`), so `algebraKF`/the §15 basis are
  -- the same embedding.
  let tower : FiniteFieldTower p g₁ τ := sel.selected.toFieldTower
  let F : Type := tower.F
  let : Fintype F := tower.fintypeF
  let : DecidableEq F := tower.decEqF
  let : Fintype (ZMod p) := inferInstance
  let : DecidableEq (ZMod p) := inferInstance
  let basis : Module.Basis (Fin τ) (ZMod p) F := tower.basis
  let vecOf : F → (Fin τ → ZMod p) := RMHadTransportAlgebra.basisVec basis
  have hvec_inj : Function.Injective vecOf := RMHadTransportAlgebra.basisVec_injective basis
  have hFcard : Fintype.card F = sel.selected.source.fieldCard := by
    rw [tower.cardF, sel.selected.fieldCard_eq]
  have hLcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp_one_lt : 1 < p := sel.selected.fieldPrime_prime.one_lt
  -- `|𝕂| = p^{g₁}` (from the tower), `1 < |𝕂|`, and `|𝕂| ≤ |𝔽| = source.fieldCard`.
  have hKcard : Fintype.card tower.K = p ^ g₁ := tower.cardK
  have hg₁_pos : 0 < g₁ := sel.selected.subfieldDegree_pos
  have hg₁_le_τ : g₁ ≤ τ :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero sel.selected.degree_ne_zero) sel.selected.subfieldDegree_dvd
  have hKcard_one_lt : 1 < p ^ g₁ := by
    calc 1 < p := hp_one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ g₁ := Nat.pow_le_pow_right (le_of_lt hp_one_lt) hg₁_pos
  have hKcard_le_field : p ^ g₁ ≤ sel.selected.source.fieldCard := by
    rw [sel.selected.fieldCard_eq]
    exact Nat.pow_le_pow_right (le_of_lt hp_one_lt) hg₁_le_τ
  have hp_le_field : p ≤ sel.selected.source.fieldCard := by
    rw [sel.selected.fieldCard_eq]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ τ := Nat.pow_le_pow_right (le_of_lt hp_one_lt)
            (Nat.one_le_iff_ne_zero.mpr sel.selected.degree_ne_zero)
  { input :=
      { sourceDomain :=
          ConcreteInnerRMHad.codeInnerDomWithDegree2
            (F := F) (L := ZMod p) (τ := τ)
            sel.selected.source.encodingDegree sel.selected.source.decodingDegree
            sel.selected.source.dimension
            sel.selected.source.encodingDegree_le_decodingDegree vecOf
        source :=
          { rm := sel.selected.source
            subfieldCard := p
            extensionDegree := τ
            one_lt_subfieldCard := hp_one_lt
            extensionDegree_pos := Nat.pos_of_ne_zero sel.selected.degree_ne_zero }
        subfieldKCard := p ^ g₁
        tupleArity := k
        tupleCount := N
        Delta := sel.selected.Delta
        subfieldL_prime := sel.selected.fieldPrime_prime
        one_lt_subfieldKCard := hKcard_one_lt
        subfieldK_le_fieldCard := hKcard_le_field
        dimension_gt_four := sel.selected.dimension_gt_four
        one_le_tupleArity := sel.tupleArity_eq ▸ sel.selected.one_le_tupleArity
        Delta_pos := sel.selected.Delta_pos
        tupleArity_add_T_le_half_fieldCard := by
          have h := sel.selected.innerTupleArity_le_half_fieldCard
          rw [sel.tupleArity_eq] at h
          exact h
        decoding_condition := by
          -- The §9.5 `lemma93PolyQ` product bound `encDeg · (1+k+⌈log₂(encDeg+2)⌉+Δ)^4 ≤ d'`
          -- is the hypothesis `hdec`; the grid selection proves it from
          -- `section96GridDecodingDegree`, which dominates this term.
          show sel.selected.source.encodingDegree *
              lemma93PolyQ k (Nat.clog 2 (sel.selected.source.encodingDegree + 2))
                sel.selected.Delta ≤ sel.selected.source.decodingDegree
          exact hdec
        log_kd_subpower := hsub }
    realization :=
      { L := ZMod p
        K := tower.K
        F := F
        fieldL := inferInstance
        fieldK := tower.fieldK
        fieldF := tower.fieldF
        algebraLF := inferInstance
        algebraKF := tower.algebraKF
        fintypeL := inferInstance
        fintypeK := tower.fintypeK
        fintypeF := tower.fintypeF
        decEqL := inferInstance
        decEqF := tower.decEqF
        subfieldL_card_eq := hLcard
        subfieldK_card_eq := hKcard
        fieldCard_eq := hFcard
        vecOf := vecOf
        vecOf_injective := hvec_inj
        basis := basis
        vecOf_eq_basis := rfl
        sourceDomain_eq := rfl } }

/--
Domain realization for the §9.5 R2 geometry.
The composed §9.5 source is the `F^m × L^τ` RM-Hadamard code domain, with decoded messages
restricted to codewords of degree `≤ d'`. The inner §9.4 source is the RM-Hadamard code domain
`F^w × L^τ` after Lemma 8.7, not the full Hadamard domain used inside Lemma 8.3. These
equalities are the §15 domain-transport facts needed by the R2 geometry.
-/
structure Lemma95R2RMHadCodeDomainRealization
    {profile : RightDegreeReductionProfile}
    (input : Lemma95FinalRMHadLRConstructionInputRealized profile lemma93PolyQ)
    (composition : Section18CompositionInput) where
  F : Type
  L : Type
  [fieldF : Field F]
  [fieldL : Field L]
  [fintypeF : Fintype F]
  [fintypeL : Fintype L]
  [decEqF : DecidableEq F]
  [decEqL : DecidableEq L]
  /-- The paper's fixed linear identification `𝔽 ↪ 𝕃^τ` used by the Hadamard suffix. -/
  vecOf : F → (Fin composition.inner.source.extensionDegree → L)
  vecOf_injective : Function.Injective vecOf
  /-- The Hadamard identification `𝔽 ↪ 𝕃^τ` is onto: `vecOf` is the `𝕃`-basis coordinate map
  of the degree-`τ` extension `𝔽`, hence a bijection (`|𝔽| = |𝕃|^τ`).  Used to build the
  §15 Hadamard value duality `𝔽 ≃ (𝕃^τ →ₗ 𝕃)`. -/
  vecOf_surjective : Function.Surjective vecOf
  fieldCard_eq : Fintype.card F = input.input.source.rm.fieldCard
  subfieldCard_eq : Fintype.card L = input.input.source.subfieldCard
  inner_fieldCard_eq : Fintype.card F = composition.inner.source.rm.fieldCard
  inner_subfieldCard_eq : Fintype.card L = composition.inner.source.subfieldCard
  /-- The §9.3 outer source domain is the two-degree Reed-Muller code domain
  `⟨F^m, F, RM_{≤d}, RM_{≤d'}⟩` over the original `F^m` source, with `d = encodingDegree`,
  `d' = decodingDegree`, as for the §9.1 construction
  (`lemma91_outerRMRR_sourceDomain_eq_rmCode`): encoded `{deg ≤ d}` ⊊ decoded `{deg ≤ d'}` when
  `d ≠ d'`. A single-degree domain `rmCodeDomWithDegree` would contradict the construction when
  `d ≠ d'`. -/
  outerSourceDomain_eq_rmCode :
    composition.outer.sourceDomain =
      reedMullerFunctionDomain F composition.outer.source.dimension
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        input.input.source.rm.encodingDegree_le_decodingDegree
  /-- The §9.3 outer target domain is the two-degree Reed-Muller code domain over the target
  space `F^w`, with `d = encodingDegree`, `d' = decodingDegree`. This is the target side of §15
  `innerMsgToOuterTarget`, of the same two-degree shape as
  `lemma91_outerRMRR_targetDomain_eq_rmCode`. -/
  outerTargetDomain_eq_rmCode :
    composition.outer.targetDomain =
      reedMullerFunctionDomain F composition.outer.target.dimension
        composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
        composition.inner.source.rm.encodingDegree_le_decodingDegree
  /-- The source domain of the §9.4 inner reader after Lemma 8.7 is the two-degree RM-Hadamard code
  domain over the §9.3 outer target dimension. Encoded messages have degree at most
  `encodingDegree`, decoded messages degree at most `decodingDegree`. The faithful §9.4
  construction uses this domain; the field records the corresponding equality for the
  composition. -/
  innerSourceDomain_eq_code :
    composition.inner.sourceDomain =
      ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := F) (L := L) (τ := composition.inner.source.extensionDegree)
        composition.inner.source.rm.encodingDegree composition.inner.source.rm.decodingDegree
        composition.outer.target.dimension
        composition.inner.source.rm.encodingDegree_le_decodingDegree vecOf
  /-- The §9.5 composed source domain is the two-degree RM-Hadamard code domain over the original
  outer RM dimension: encoded `{deg ≤ d}` ⊊ decoded `{deg ≤ d'}`
  (`d = input.source.rm.encodingDegree`, `d' = decodingDegree`). The composed RM ⋄ Had encodes the
  messages of the outer source, whose encoded codewords have the encoding degree `d` (as in
  `outerSourceDomain_eq_rmCode`); a single-degree form with encoded set `{deg ≤ d'}` would be
  false. -/
  composedDomain :
    FunctionDomain
  composedDomain_eq_input : composedDomain = input.input.sourceDomain
  composedDomain_eq_code :
    composedDomain =
      ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := F) (L := L) (τ := composition.inner.source.extensionDegree)
        input.input.source.rm.encodingDegree input.input.source.rm.decodingDegree
        composition.outer.source.dimension
        input.input.source.rm.encodingDegree_le_decodingDegree vecOf
  /-- The inner point space decomposes as `F^w × L^τ`, with the `F^w` side identified
  with the outer target point space. -/
  innerPointEquiv :
    composition.inner.sourceDomain.Point ≃
      composition.outer.targetDomain.Point × (Fin composition.inner.source.extensionDegree → L)
  /-- The composed point space decomposes as `F^m × L^τ`, with the `F^m` side identified
  with the outer source point space. -/
  composedPointEquiv :
    composedDomain.Point ≃
      composition.outer.sourceDomain.Point × (Fin composition.inner.source.extensionDegree → L)
  /-- The inner and composed RM-Hadamard value alphabets are the same subfield `L`. -/
  composedValueEquiv :
    composition.inner.sourceDomain.Value ≃ composedDomain.Value
  /-- The outer reader's value transport is exactly the faithful `F` transport between the
  target RM domain and the source RM domain.  This is needed to convert the Def. 7.5
  right-reader value equality into equality of the selected RM polynomial evaluations. -/
  outerValueEquiv_code :
    ∀ z : F,
      composition.outerTree.valueEquiv
          ((FunctionDomain.valueEquivOfEq outerTargetDomain_eq_rmCode).symm z) =
        (FunctionDomain.valueEquivOfEq outerSourceDomain_eq_rmCode).symm z
  /-- The composed point decomposition is exactly the faithful `F^m × L^τ` point
  decomposition, with the `F^m` coordinate transported through the outer source RM domain. -/
  composedPointEquiv_code :
    ∀ xy : composedDomain.Point,
      (FunctionDomain.pointEquivOfEq outerSourceDomain_eq_rmCode (composedPointEquiv xy).1,
          (composedPointEquiv xy).2) =
        FunctionDomain.pointEquivOfEq composedDomain_eq_code xy
  /-- The inner point decomposition is exactly the faithful `F^w × L^τ` point
  decomposition, with the `F^w` coordinate transported through the outer target RM domain. -/
  innerPointEquiv_code :
    ∀ xy : composition.inner.sourceDomain.Point,
      (FunctionDomain.pointEquivOfEq outerTargetDomain_eq_rmCode (innerPointEquiv xy).1,
          (innerPointEquiv xy).2) =
        FunctionDomain.pointEquivOfEq innerSourceDomain_eq_code xy
  /-- The value equivalence from the inner RM-Hadamard source to the composed source is the
  faithful `L` transport between the two RM-Hadamard code domains. -/
  composedValueEquiv_code :
    ∀ z : L,
      composedValueEquiv ((FunctionDomain.valueEquivOfEq innerSourceDomain_eq_code).symm z) =
        (FunctionDomain.valueEquivOfEq composedDomain_eq_code).symm z
  /-- **The parameter setting of Prop 18.4** (`δ_min` is set so that
  `δ_T ≥ 2·(1/|𝕃|)^(1/2^depth_out)`): the constant `2·(1/|L|)^(1/2^depth_out)` of the Hadamard
  tree-path game is below the §17 inner threshold `δ_in' = δ/(l'_in(δ)+1)` at the composed
  `δ_min` itself. This is the paper's choice of `|𝕃|` large (with `|𝕃| = GF(p)` large as in
  Corollary 17). The bound is stated only at `δ = δ_min`: for all `0 < δ < 1` it would be false,
  since the left side is a positive constant independent of `δ` while the right side tends to `0`
  as `δ → 0`. The case `δ_min ≤ δ < 1` follows by `section18InnerThreshold'_mono`.

  This is a parameter choice (`|𝕃|` large relative to `depth_out`, `l'_in(δ_min)` and the composed
  `δ_min`); it does not follow from the smallness fields of `Section18CompositionInput`
  (`inner_deltaMin_small`, `outer_deltaMin_small`, `inner_code_small`,
  `outer_target_deltaMin_small`, which bound `inner`/`outer.quality.deltaMin` or the §18
  inner-code distance, not the Hadamard `δ_min`), and it is false for small `|𝕃|`. It is used to
  prove `concreteR2_hadamardTreePath_deltaMin_le_innerThreshold`. -/
  hadamard_treePath_deltaMin_small :
    2 * Real.rpow (1 / (Fintype.card L : ℝ))
        (1 / ((2 ^ composition.outer.params.depth : ℕ) : ℝ))
      ≤ section18InnerThreshold' composition (section18ComposedQuality composition).deltaMin
  /-- **Prop 18.4(a): the σ-reconstruction controlling the projection.**
  The law `composition.outerTree_reconstruct` only says that the reconstructed `σ` re-reads the
  node table `na` along ancestor paths (`leafEvalOf`); it says nothing about the Def-7.5(3) leaf
  projection of the reconstruction. Since `outer.params.depth < outer.target.decodingDegree`
  (`outer_depth_lt_decoding`), the `depth` ancestor points of one leaf do not determine an
  outer-target RM codeword of degree `d`, so the projection of an arbitrary witness realizing
  `na` is not determined: no law about `(outerTree_reconstruct … na).choose` (a function of `na`
  alone) can fix it.

  The paper's reconstruction (Prop 18.4(a), the greedy completion
  `Lemma161CompositionGeometry.outerPartialCompletion` of §16) builds `σ` from the selected
  outer-target messages of each label, controlling both satisfaction and projection. This field
  states that reconstruction: given a functional per-label selection `Selected` whose codewords
  agree with `na` along every selected leaf, there is a `σ` that (i) re-reads `na` (which implies
  `outerTree_reconstruct`) and (ii) projects each selected label to its selected message. The
  form depending only on `na` would be false for the degenerate geometry, which has too few leaf
  points. For the composition of §9.5, `lemma95_r2Realization` proves this field from the four
  outer tree-reader laws by `rmrrTreeReader_reconstructProj_of_laws`. -/
  outerTree_reconstructProj :
    ∀ (tuple : Fin composition.outer.tupleCount → Fin composition.outer.tupleArity →
        composition.outer.sourceDomain.Point)
      (a : (composition.outer.instanceOf tuple).evalGraph.graph.A)
      (Selected : composition.outerTree.Omega → composition.outer.targetDomain.Decoded → Prop)
      (na : (composition.outerTree.treeShape tuple a).Node → composition.outer.targetDomain.Value),
      (∀ xi f g, Selected xi f → Selected xi g → f = g) →
      (∀ xi f, Selected xi f → ∀ h : Fin composition.outer.params.depth,
        f.1 (composition.outerTree.pointSpec tuple a
              (composition.outerTree.omegaToLeaf tuple a xi) h)
          = na ((composition.outerTree.treeShape tuple a).nodeAt
              (composition.outerTree.omegaToLeaf tuple a xi)
              ⟨h.1, by
                rw [composition.outerTree.treeShape_depth_eq tuple a]
                exact Nat.lt_succ_of_lt h.2⟩)) →
      ∃ σ : (composition.outer.instanceOf tuple).SigmaA.Decoded,
        (∀ (ξ : (composition.outerTree.treeShape tuple a).Leaf)
            (h : Fin (composition.outerTree.treeShape tuple a).depth),
          composition.outerTree.leafEvalOf tuple a σ ξ h =
            na ((composition.outerTree.treeShape tuple a).nodeAt ξ
              ⟨h.1, Nat.lt_succ_of_lt h.2⟩)) ∧
        (∀ (ξ : (composition.outer.instanceOf tuple).evalGraph.graph.Omega)
            (f : composition.outer.targetDomain.Decoded),
          Selected (composition.outerTree.readerOmega tuple ξ) f →
            composition.outerTree.leafProj tuple a σ ξ = f)


end

end
end PCP.MRTwoQuery
