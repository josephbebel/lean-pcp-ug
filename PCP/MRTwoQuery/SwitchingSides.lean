import PCP.MRTwoQuery.PointListDecoding

/-!
# Switching sides (Lemma 8.6)

Lemma 8.6 / §14 (Lemma 14.2) of Moshkovitz–Raz, *Two-query PCP with subconstant error*, turns a
left reader (RM-LR / RM-LPR, Reed–Muller left reader / left+point reader) into a right-regular
right reader (RM-RR / RM-RPR) by switching the evaluating side. The list-decoding step follows
from Proposition 6.11 (`GenericLDRC.proposition611_listDecoding_for_A_assignment`): it produces
the A-side list decoder with exactly the displayed RR quality (threshold `√δ_min`, size
`(1/δ)·l_max(δ²)`, soundness `O(δ)`). This is `switchingSides_listDecode_reshape` below.

The concrete outputs `lemma86Output` and `lemma86OutputLPR` assemble the
switched readers; `lemma86_switchingSides` and `lemma86_switchingSides_lpr`
in `PCP.MRTwoQuery.Statements.Lemma87` return these outputs.

The output RR's per-tuple `RightReaderLDRC` is built from the input left reader
`input.algorithm.instanceOf tuple`: its `listDecoding` is `switchingSides_listDecode_reshape`
applied to that reader's `.toGeneric` view (the §14 list-decoding step), and the
right-reader bad event matches the reshape's event up to the Proposition 14.1 event-predicate
symmetry `SatisfiesEdgeUnder CA CB ↔ SatisfiesEdgeUnder CB CA` (at the level of the unit graph,
`sat` and the read relation are symmetric under the `Ā:=B, B̄:=A` side swap).

The §14 correspondence between the LR's `SigmaA` evaluation and the RR's target evaluation is
given by the fields `leftEvalPoints`, `leftEvalValueEquiv` and `eval_leftEvalPoints` of the input
algorithm. The inputs carry the switched-threshold and target-domain cardinality conditions; they
do not assume a swapped reader or its output bounds.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open Probability

/-- §14 list-decoding reshape for the switching-sides RR (Lemma 8.6 / Lemma 14.2).  From an
input RM-LR's generic view `C`, Proposition 6.11 produces the A-side list decoder with exactly
the displayed RR quality:
* threshold `√δ_min ≤ δ` (= `switchingSidesDeltaMin`),
* size `(1/δ)·l_max(δ²)` (= `rightDegreeReductionListMax`, definitional),
* soundness `(soundnessConstant + 1)·δ = O(δ)`.

The proof applies `proposition611_listDecoding_for_A_assignment`. -/
theorem switchingSides_listDecode_reshape
    {D : FunctionDomain} (C : GenericLDRC D)
    (CA : C.evalGraph.graph.A → C.SigmaA.Decoded) {δ : ℝ}
    (hδ : switchingSidesDeltaMin C.quality.deltaMin ≤ δ) (hδ1 : δ < 1) :
    ∃ messages : List D.Decoded,
      (messages.length : ℝ) ≤
        rightDegreeReductionListMax C.quality.listMax.bound δ ∧
        ∀ CB : C.evalGraph.graph.B → C.SigmaB.Decoded,
          @eventProb C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
            (fun e : C.evalGraph.graph.Edge =>
              C.evalGraph.SatisfiesEdgeUnder CA CB e ∧
                ∀ f, f ∈ messages → ¬ C.evalGraph.ReadsUnder CA CB e f)
            ≤ (C.soundnessConstant + 1) * δ := by
  have h := C.proposition611_listDecoding_for_A_assignment CA hδ hδ1
  simpa [rightDegreeReductionListMax] using h

/-- The reshaped §14 list-bound profile (Lemma 14.2): `l_max*(δ) = (1/δ)·l_max(δ²)`
(= `rightDegreeReductionListMax q.listMax.bound`), with positivity and monotone decrease
proved from the base profile.  This is the `listMax` half of the switched RR quality. -/
def switchingSidesListMax (q : LDRCQuality) : ListBoundProfile where
  bound := fun δ => rightDegreeReductionListMax q.listMax.bound δ
  positive := by
    intro δ hδ0 hδ1
    rw [rightDegreeReductionListMax]
    have hsq0 : (0 : ℝ) < δ ^ (2 : ℕ) := by positivity
    have hsq1 : δ ^ (2 : ℕ) < 1 := by nlinarith
    have hb := q.listMax.positive (δ ^ (2 : ℕ)) hsq0 hsq1
    exact mul_pos (by positivity) hb
  decreasing := by
    intro δ₁ δ₂ h1 h12 h2
    rw [rightDegreeReductionListMax, rightDegreeReductionListMax]
    have hδ₁0 : (0 : ℝ) < δ₁ := h1
    have hδ₂0 : (0 : ℝ) < δ₂ := lt_of_lt_of_le hδ₁0 h12
    have hsq12 : δ₁ ^ (2 : ℕ) ≤ δ₂ ^ (2 : ℕ) := by nlinarith
    have hsq₁0 : (0 : ℝ) < δ₁ ^ (2 : ℕ) := by positivity
    have hsq₂1 : δ₂ ^ (2 : ℕ) < 1 := by nlinarith
    have hlmono := q.listMax.decreasing hsq₁0 hsq12 hsq₂1
    have hlpos := q.listMax.positive (δ₂ ^ (2 : ℕ)) (by positivity) hsq₂1
    have hinv : (1 : ℝ) / δ₂ ≤ 1 / δ₁ := div_le_div_of_nonneg_left (by norm_num) hδ₁0 h12
    calc (1 / δ₂) * q.listMax.bound (δ₂ ^ (2 : ℕ))
        ≤ (1 / δ₁) * q.listMax.bound (δ₂ ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hinv (le_of_lt hlpos)
      _ ≤ (1 / δ₁) * q.listMax.bound (δ₁ ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_left hlmono (by positivity)

/-- The reshaped §14 RR quality (Lemma 14.2): `(δ_min* = √δ_min, l_max* = (1/δ)·l_max(δ²))`.
Needs `√δ_min < 1` (carried by `Lemma86SwitchingSidesInput.switched_deltaMin_lt_one`).  This is
the `quality` of the Lemma 8.6 output. -/
def switchingSidesQuality (q : LDRCQuality) (hlt : switchingSidesDeltaMin q.deltaMin < 1) :
    LDRCQuality where
  deltaMin := switchingSidesDeltaMin q.deltaMin
  listMax := switchingSidesListMax q
  deltaMin_pos := by rw [switchingSidesDeltaMin]; exact Real.sqrt_pos.mpr q.deltaMin_pos
  deltaMin_lt_one := hlt

/-! ## The §14 swapped right reader and the Lemma 8.6(1) algorithm assembly.

The structural defs (`swapGraph`, `swapEvalGraph`, `swapSatPred`, `swap_sat_corr`,
`SwitchingSidesData`, `switchedParams`) live in `PCP.MRTwoQuery.LDRC`; here we assemble the
`RightReaderLDRC` (its quality comes from the reshape `switchingSides_listDecode_reshape`,
its encoding/satisfaction-correspondence from `swap_sat_corr`), and the top-level §14
RM-RR construction algorithm. -/

section SwitchingSidesAssembly

variable {D Target SigmaA : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- The swapped right reader Ḡ, built from the input left reader `C`. -/
def swapReader
    (C : LeftTargetReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph)
    (sat_trivial : ∀ a σ, C.evalGraph.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1) :
    RightReaderLDRC D C.SigmaA k N tuple where
  SigmaA := swapSigmaA C.evalGraph enum
  evalGraph := swapEvalGraph C.evalGraph enum
  quality := switchingSidesQuality C.quality hlt
  soundnessConstant := C.soundnessConstant + 1
  soundnessConstant_pos := by linarith [C.soundnessConstant_pos]
  encoding := by
    intro f
    -- input encoding: CA : G.A → SigmaA.Encoded, CB : G.B → Target.Encoded
    obtain ⟨CA, CB, hCE⟩ := C.encoding f
    -- C̄_B̄ := CA (paper: C̄_B̄ ≡ C_A). C̄_Ā(b)(i) := CA(left(incomingEdge b i)).
    refine ⟨fun b =>
        (⟨fun pr => (CA (C.evalGraph.graph.left (enum.incomingEdge b pr.1))).1 pr.2,
          fun w => (CA (C.evalGraph.graph.left (enum.incomingEdge b w))).2⟩ :
            (swapSigmaA C.evalGraph enum).Encoded),
      fun a => CA a, ?_⟩
    intro e
    -- decode CAbar / CBbar
    set CAbar : C.evalGraph.graph.B → (swapSigmaA C.evalGraph enum).Decoded :=
      fun b => FunctionDomain.encodedToDecoded _
        ⟨fun pr => (CA (C.evalGraph.graph.left (enum.incomingEdge b pr.1))).1 pr.2,
          fun w => (CA (C.evalGraph.graph.left (enum.incomingEdge b w))).2⟩ with hCAbar
    set CBbar : C.evalGraph.graph.A → C.SigmaA.Decoded :=
      fun a => FunctionDomain.encodedToDecoded C.SigmaA (CA a) with hCBbar
    -- the swapped edge is e; swapGraph.right e = left e, swapGraph.left e = right e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- swapSatPred (right e) (CAbar (right e)): root value CB(right e) works for all leaves.
      show swapSatPred C.evalGraph enum (C.evalGraph.graph.right e)
          (CAbar (C.evalGraph.graph.right e))
      refine ⟨FunctionDomain.encodedToDecoded Target (CB (C.evalGraph.graph.right e)), ?_⟩
      intro i
      -- input edge satisfaction at e' := incomingEdge (right e) i
      have hsat := (hCE (enum.incomingEdge (C.evalGraph.graph.right e) i)).1.2
      -- hsat : proj (left e') (CBbar (left e')) (label e') = CB(right e')
      -- and right e' = right e by right_incomingEdge;
      -- fnRestrict (CAbar (right e)) i = CBbar(left e') (defeq)
      have hre := enum.right_incomingEdge (C.evalGraph.graph.right e) i
      rw [hre] at hsat
      exact hsat
    · -- swapProj (right e) (CAbar(right e)) (labelBar e) = CBbar(left e)
      show CBbar (C.evalGraph.graph.left (enum.incomingEdge (C.evalGraph.graph.right e)
          (enum.labelBar e))) = CBbar (C.evalGraph.graph.left e)
      rw [enum.enum_roundtrip e]
    · -- reads: Ḡ reads f ⟺ G reads f (defeq), via input encoding reading.
      exact (hCE e).2
  listDecoding := by
    intro CBbar δ hδ hδ1
    have hgen := switchingSides_listDecode_reshape (C := C.toGeneric) CBbar (δ := δ) hδ hδ1
    obtain ⟨messages, hlen, hsound⟩ := hgen
    have hquality : C.toGeneric.quality = C.quality := rfl
    refine ⟨messages, by simpa [switchingSidesQuality, switchingSidesListMax,
      hquality] using hlen, ?_⟩
    intro CAbar
    have h := hsound (projectAssign C.evalGraph enum CAbar)
    refine le_trans ?_ h
    apply Probability.eventProb_mono
    rintro e ⟨hsat, hread⟩
    exact ⟨swap_sat_corr C.evalGraph enum sat_trivial CAbar CBbar e hsat, fun f hf => hread f hf⟩

/-- Swapped reader left-degree = input right-degree. -/
theorem swapReader_leftDegree
    (C : LeftTargetReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph)
    (sat_trivial : ∀ a σ, C.evalGraph.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1)
    (a : (swapReader C enum sat_trivial hlt).evalGraph.graph.A) :
    (swapReader C enum sat_trivial hlt).evalGraph.graph.leftDegreeAt a
      = C.evalGraph.graph.rightDegreeAt a := rfl

/-- Swapped reader right-degree = input left-degree. -/
theorem swapReader_rightDegree
    (C : LeftTargetReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph)
    (sat_trivial : ∀ a σ, C.evalGraph.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1)
    (b : (swapReader C enum sat_trivial hlt).evalGraph.graph.B) :
    (swapReader C enum sat_trivial hlt).evalGraph.graph.rightDegreeAt b
      = C.evalGraph.graph.leftDegreeAt b := rfl

/-- Swapped reader graphSize = input graphSize. -/
theorem swapReader_size
    (C : LeftTargetReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph)
    (sat_trivial : ∀ a σ, C.evalGraph.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1) :
    RightReaderLDRC.graphSize (swapReader C enum sat_trivial hlt)
      = LeftTargetReaderLDRC.graphSize C := by
  show @Fintype.card C.evalGraph.graph.B C.evalGraph.graph.fintypeB
        + @Fintype.card C.evalGraph.graph.A C.evalGraph.graph.fintypeA
        + @Fintype.card C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
      = @Fintype.card C.evalGraph.graph.A C.evalGraph.graph.fintypeA
        + @Fintype.card C.evalGraph.graph.B C.evalGraph.graph.fintypeB
        + @Fintype.card C.evalGraph.graph.Edge C.evalGraph.graph.fintypeEdge
  ring

/-- Swapped reader per-label fiber is the `enum_roundtrip` singleton: for a fixed left vertex
`a` (= an input right vertex) and reader label `ξ : Ω̄`, exactly one swapped edge `e` has
`swapLeft e = a` and `swapLabel e = ξ`, namely `enum.incomingEdge a ξ`.  (Non-point mirror of
`swapPointReader_labelFiberCard`.) -/
theorem swapReader_labelFiberCard
    (C : LeftTargetReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph)
    (sat_trivial : ∀ a σ, C.evalGraph.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1)
    (a : (swapReader C enum sat_trivial hlt).evalGraph.graph.A)
    (ξ : (swapReader C enum sat_trivial hlt).evalGraph.graph.Omega) :
    @Fintype.card {e : (swapReader C enum sat_trivial hlt).evalGraph.graph.Edge //
        (swapReader C enum sat_trivial hlt).evalGraph.graph.left e = a ∧
        (swapReader C enum sat_trivial hlt).evalGraph.graph.label e = ξ}
        (Fintype.ofFinite _) = 1 := by
  classical
  -- `swapGraph`: `.left e = right e`, `.label e = labelBar e`, `.Omega = OmegaBar`.
  change @Fintype.card {e : C.evalGraph.graph.Edge //
      C.evalGraph.graph.right e = a ∧ enum.labelBar e = ξ} (Fintype.ofFinite _) = 1
  rw [Subsingleton.elim (Fintype.ofFinite _)
        (id (Subtype.fintype _) :
          Fintype {e : C.evalGraph.graph.Edge //
            C.evalGraph.graph.right e = a ∧ enum.labelBar e = ξ})]
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨enum.incomingEdge a ξ, ⟨enum.right_incomingEdge a ξ, enum.label_incomingEdge a ξ⟩⟩, ?_⟩
  rintro ⟨e, hright, hlabel⟩
  apply Subtype.ext
  have := enum.enum_roundtrip e
  rw [hright, hlabel] at this
  exact this.symm

end SwitchingSidesAssembly

/-- `switchingSidesQuality` is congruent in its quality argument (proof irrelevance in `hlt`). -/
theorem switchingSidesQuality_congr {q1 q2 : LDRCQuality}
    (h1 : switchingSidesDeltaMin q1.deltaMin < 1) (h2 : switchingSidesDeltaMin q2.deltaMin < 1)
    (hq : q1 = q2) : switchingSidesQuality q1 h1 = switchingSidesQuality q2 h2 := by
  subst hq; rfl

/-! ### Transport of the swapped reader's facts along the 𝒟̃-uniformity equation. -/

section SwitchingSidesTransport

variable {D : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- Transport along `T1 = T2` preserves a constant left degree. -/
theorem transport_leftDeg {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (deg : ℕ) (hdeg : ∀ a, R.evalGraph.graph.leftDegreeAt a = deg)
    (a : (h ▸ R).evalGraph.graph.A) :
    (h ▸ R).evalGraph.graph.leftDegreeAt a = deg := by subst h; exact hdeg a

/-- Transport along `T1 = T2` preserves a constant right degree. -/
theorem transport_rightDeg {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (deg : ℕ) (hdeg : ∀ b, R.evalGraph.graph.rightDegreeAt b = deg)
    (b : (h ▸ R).evalGraph.graph.B) :
    (h ▸ R).evalGraph.graph.rightDegreeAt b = deg := by subst h; exact hdeg b

/-- Transport along `T1 = T2` preserves an upper bound on the graph size. -/
theorem transport_size {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (s : ℕ) (hs : RightReaderLDRC.graphSize R ≤ s) :
    RightReaderLDRC.graphSize (h ▸ R) ≤ s := by subst h; exact hs

/-- Transport along `T1 = T2` leaves the quality unchanged. -/
theorem transport_quality {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (q : LDRCQuality) (hq : R.quality = q) :
    (h ▸ R).quality = q := by subst h; exact hq

/-- Transport along `T1 = T2` preserves an upper bound on the soundness constant. -/
theorem transport_soundnessConstant_le {T1 T2 : FunctionDomain}
    (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (K : ℝ) (hK : R.soundnessConstant ≤ K) :
    (h ▸ R).soundnessConstant ≤ K := by
  subst h
  exact hK

/-- The Target-transport leaves the swapped graph's left/query carrier `A` unchanged
(it is `Target`-independent), so the input identification transports `rfl`-style. -/
def transportGraphAEquiv {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) : (h ▸ R).evalGraph.graph.A ≃ R.evalGraph.graph.A := by
  subst h; exact Equiv.refl _

/-- The Target-transport leaves the swapped graph's right/evaluating carrier `B`
unchanged. -/
def transportGraphBEquiv {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) : (h ▸ R).evalGraph.graph.B ≃ R.evalGraph.graph.B := by
  subst h; exact Equiv.refl _

/-- The Target-transport leaves the swapped graph's reader-label carrier `Ω` unchanged. -/
def transportGraphOmegaEquiv {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) : (h ▸ R).evalGraph.graph.Omega ≃ R.evalGraph.graph.Omega := by
  subst h; exact Equiv.refl _

/-- The Target-transport leaves the swapped reader's left alphabet `SigmaA` unchanged. -/
def transportSigmaAEquiv {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) : (h ▸ R).SigmaA.Decoded ≃ R.SigmaA.Decoded := by
  subst h; exact Equiv.refl _

/-- The Target-transport of the graph projection: the transported reader's `proj` is the
input `proj` (carriers transported `rfl`-style) post-composed with the decoded-message
transport `h`.  The swapped projection codomain is the input alphabet `T1`, which the
`▸` transports to `T2`. -/
theorem transport_graph_proj {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (a : (h ▸ R).evalGraph.graph.A)
    (σ : (h ▸ R).SigmaA.Decoded) (ξ : (h ▸ R).evalGraph.graph.Omega) :
    (h ▸ R).evalGraph.graph.proj a σ ξ =
      FunctionDomain.decodedEquivOfEq h
        (R.evalGraph.graph.proj (transportGraphAEquiv R h a)
          (transportSigmaAEquiv R h σ) (transportGraphOmegaEquiv R h ξ)) := by
  subst h; rfl

/-- The Target-transport of the right tuple-evaluator: the transported reader reads the input
reader's `eval` at the `B`-transported vertex and the `Target`-transported message, with the
resulting `D.Value` unchanged (the value carrier `D.Value` is `Target`-independent).  This is
the eval analogue of `transport_graph_proj`. -/
theorem transport_graph_eval {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (b : (h ▸ R).evalGraph.graph.B)
    (σ : T2.Decoded) (j : Fin k) :
    (h ▸ R).evalGraph.eval b σ j =
      R.evalGraph.eval (transportGraphBEquiv R h b)
        (FunctionDomain.decodedEquivOfEq h.symm σ) j := by
  subst h; rfl

/-- The Target-transport of the graph satisfaction predicate: the `▸` leaves the left vertex
set `A` and the left alphabet `SigmaA` fixed, so the transported reader's `sat` is the input
reader's `sat` at the `A`/`SigmaA`-transported arguments.  This is the `sat` analogue of
`transport_graph_proj`/`transport_graph_eval`, used to strip the §8.6 swap cast when relating
the switched RM-RR's depth-1 tree-satisfaction back to `swapSatPred`. -/
theorem transport_graph_sat {T1 T2 : FunctionDomain} (R : RightReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (a : (h ▸ R).evalGraph.graph.A) (σ : (h ▸ R).SigmaA.Decoded) :
    (h ▸ R).evalGraph.graph.sat a σ ↔
      R.evalGraph.graph.sat (transportGraphAEquiv R h a) (transportSigmaAEquiv R h σ) := by
  subst h; exact Iff.rfl

/-- The per-label edge-fiber multiplicity is unchanged by target-domain transport (non-point
counterpart of `transportP_labelFiberCard`).  The proof uses the explicit `@Subtype.fintype _ _
(Classical.decPred _) …fintypeEdge` instance; `Fintype.ofFinite` there raises a universe-constraint
error. -/
theorem transport_labelFiberCard {T1 T2 : FunctionDomain}
    (R : RightReaderLDRC D T1 k N tuple) (h : T1 = T2) (m : ℕ)
    (hreg : ∀ (a : R.evalGraph.graph.A) (ξ : R.evalGraph.graph.Omega),
      @Fintype.card {e : R.evalGraph.graph.Edge //
        R.evalGraph.graph.left e = a ∧ R.evalGraph.graph.label e = ξ}
        (@Subtype.fintype _ _ (Classical.decPred _) R.evalGraph.graph.fintypeEdge) = m)
    (a : (h ▸ R).evalGraph.graph.A) (ξ : (h ▸ R).evalGraph.graph.Omega) :
    @Fintype.card {e : (h ▸ R).evalGraph.graph.Edge //
      (h ▸ R).evalGraph.graph.left e = a ∧ (h ▸ R).evalGraph.graph.label e = ξ}
      (@Subtype.fintype _ _ (Classical.decPred _) (h ▸ R).evalGraph.graph.fintypeEdge) = m := by
  subst h; exact hreg a ξ

end SwitchingSidesTransport

/--
The tuple-uniform outer geometry of the switched RM-RR algorithm (§8.6 switching sides).

It is built from the input RM-LR's own `leftUniform` geometry via `swapEvalGraph`/`swapReader`:
the swap exchanges left/right carriers (`A := leftUniform.B`, `B := leftUniform.A`) and replaces
`Omega` with the fixed incoming-edge enumeration `dat.omegaBar` (`= [degright]`).  The
carrier/label identifications transport through the Target-`▸` via
`transportGraphAEquiv`/`transportGraphBEquiv`/`transportGraphOmegaEquiv`, and the projection
(`swapProj = fnRestrict`) goes through `transport_graph_proj` with the label-fiber index
recovered by `omegaBarEquiv.symm ∘ omegaBarEquiv = id`.  The per-label fiber multiplicity (the
singleton given by `SwapEdgeEnum.enum_roundtrip`) is not part of this LDRC-level structure;
§9.1 reconstructs it.  The structure contains LDRC-level structural data only, no soundness or
Definition 7.5 law. -/
noncomputable def switchingSidesOuterUniform_residual
    (A : RMLeftReaderConstructionAlgorithm) (dat : SwitchingSidesData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1) :
    RMRROuterUniformStructure A.sourceDomain dat.sigmaAFixed A.tupleArity A.tupleCount
      (fun tuple =>
        (dat.sigmaA_uniform tuple) ▸
          swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
            rw [A.output_quality_eq tuple]; exact hlt)) where
  A := A.leftUniform.B
  B := A.leftUniform.A
  Omega := dat.omegaBar
  fintypeA := A.leftUniform.fintypeB
  fintypeB := A.leftUniform.fintypeA
  fintypeOmega := dat.omegaBarFintype
  decEqA := A.leftUniform.decEqB
  decEqB := A.leftUniform.decEqA
  decEqOmega := dat.omegaBarDecEq
  aEquiv := fun tuple =>
    (transportGraphAEquiv _ (dat.sigmaA_uniform tuple)).trans (A.leftUniform.bEquiv tuple)
  bEquiv := fun tuple =>
    (transportGraphBEquiv _ (dat.sigmaA_uniform tuple)).trans (A.leftUniform.aEquiv tuple)
  labelEquiv := fun tuple =>
    (transportGraphOmegaEquiv _ (dat.sigmaA_uniform tuple)).trans (dat.omegaBarEquiv tuple)
  proj := fun tuple _b σ ξ =>
    FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple)
      (fnRestrict
        (transportSigmaAEquiv
          (swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
            rw [A.output_quality_eq tuple]; exact hlt)) (dat.sigmaA_uniform tuple) σ)
        ((dat.omegaBarEquiv tuple).symm ξ))
  proj_uniform := by
    intro tuple a σ ξ
    rw [transport_graph_proj
      (swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
        rw [A.output_quality_eq tuple]; exact hlt)) (dat.sigmaA_uniform tuple) a σ ξ]
    -- both sides are `decodedEquivOfEq h (fnRestrict (transportSigmaA σ) <label>)`;
    -- the swapped graph proj is `swapProj`, which ignores the vertex and reads off the
    -- label fiber; the two labels agree by `omegaBarEquiv.symm (omegaBarEquiv •) = •`.
    refine congrArg (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple)) ?_
    show fnRestrict _ _ = fnRestrict _ _
    refine congrArg (fnRestrict _) ?_
    -- the two labels agree: `omegaBarEquiv.symm (omegaBarEquiv x) = x`.
    -- (`Equiv.trans_apply` holds definitionally, so `exact` bridges it without `rw`.)
    exact (Equiv.symm_apply_apply (dat.omegaBarEquiv tuple) _).symm
  -- Definition 7.5(4).  The §8.6 swapped right evaluator reads the
  -- underlying left graph's eval (`swapEvalGraph.eval := G.eval`, the swap copies eval
  -- definitionally), so the Definition 7.5(4) tuple-evaluation law is `eval_leftEvalPoints`
  -- (the §10 base `section10Eval = σ.1 (section10TupleNodePoint scalars j)` carried through
  -- §8.4(1)/§8.5(1)/§13-LR by inheritance), transported across the `dat.sigmaA_uniform` cast that
  -- identifies the swapped target alphabet `dat.sigmaAFixed` with `(A.instanceOf tuple).SigmaA`.
  -- The left-eval datum is carried on `RMLeftReaderConstructionAlgorithm` (`leftEvalPoints`/
  -- `eval_leftEvalPoints`) and passed from the §10 base through `toLeftReader`/§13-LR, so it is
  -- read off `A` here.
  targetEvalValueEquiv := fun tuple =>
    (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple)).symm.trans
      (A.leftEvalValueEquiv tuple)
  targetEvalPoints := fun tuple b j =>
    FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple)
      (A.leftEvalPoints tuple
        (transportGraphBEquiv
          (swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
            rw [A.output_quality_eq tuple]; exact hlt)) (dat.sigmaA_uniform tuple) b) j)
  eval_targetEvalPoints := by
    intro tuple b σ j
    -- The §8.6 swapped right evaluator reads the underlying left graph's eval (the swap copies
    -- eval definitionally).  Strip the SigmaA-uniform `▸` cast with `transport_graph_eval`, apply
    -- the left side's `A.eval_leftEvalPoints`, then reconcile the point/value transports along the
    -- cast.
    rw [transport_graph_eval
      (swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
        rw [A.output_quality_eq tuple]; exact hlt)) (dat.sigmaA_uniform tuple) b σ j]
    show (A.instanceOf tuple).evalGraph.eval _ _ j = _
    rw [A.eval_leftEvalPoints tuple
      (transportGraphBEquiv
        (swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
          rw [A.output_quality_eq tuple]; exact hlt)) (dat.sigmaA_uniform tuple) b)
      (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm σ) j]
    rw [FunctionDomain.decodedEquivOfEq_apply, Equiv.trans_apply,
      FunctionDomain.valueEquivOfEq_symm, FunctionDomain.pointEquivOfEq_symm_symm]

/-- The §14 RM-RR construction algorithm obtained from an RM-LR algorithm `A` and the
switching-sides data `dat`: each instance is `swapReader (A.instanceOf tuple)`, transported to the
fixed target alphabet `dat.sigmaAFixed`, with quality `switchingSidesQuality A.quality`. -/
def switchingSidesAlgorithm
    (A : RMLeftReaderConstructionAlgorithm) (dat : SwitchingSidesData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1) :
    RMRRConstructionAlgorithm where
  sourceDomain := A.sourceDomain
  targetDomain := dat.sigmaAFixed
  source := A.source
  target := A.target
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := switchedParams A.params
  quality := switchingSidesQuality A.quality hlt
  soundnessConstant := A.soundnessConstant + 1
  soundnessConstant_pos := by linarith [A.soundnessConstant_pos]
  instanceOf := fun tuple =>
    (dat.sigmaA_uniform tuple) ▸
      swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
        rw [A.output_quality_eq tuple]; exact hlt)
  outerUniform := switchingSidesOuterUniform_residual A dat hlt
  -- Definition 7.5 B-vertex coherence.  `targetDomain := dat.sigmaAFixed`
  -- and `target := A.target`; the §14 switch data carries the structural coherence
  -- `card dat.sigmaAFixed.Point = A.target.fieldCard ^ A.target.dimension` (true by construction
  -- in the §9.1 construction, where the lift `substSigmaA_rmLeftReader` produces
  -- `sigmaAFixed = RM(F, 4b, 4b, ⌊d'/((k+1)d)⌋)` matching `A.target`, dim-4b).
  targetDomain_card_coherent := dat.targetDomain_card_coherent
  output_quality_eq := by
    intro tuple
    refine transport_quality (swapReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_
    show switchingSidesQuality (A.instanceOf tuple).quality _ = switchingSidesQuality A.quality hlt
    exact switchingSidesQuality_congr _ _ (A.output_quality_eq tuple)
  output_size_le := by
    intro tuple
    refine transport_size (swapReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_
    rw [swapReader_size]
    exact A.output_size_le tuple
  output_leftDegree_eq := by
    intro tuple a
    refine transport_leftDeg (swapReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_ a
    intro a'
    rw [swapReader_leftDegree]
    exact A.output_rightDegree_eq tuple a'
  output_rightDegree_eq := by
    intro tuple b
    refine transport_rightDeg (swapReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_ b
    intro b'
    rw [swapReader_rightDegree]
    exact A.output_leftDegree_eq tuple b'
  output_soundnessConstant_le := by
    intro tuple
    refine transport_soundnessConstant_le (swapReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) (A.soundnessConstant + 1) ?_
    change (A.instanceOf tuple).soundnessConstant + 1 ≤ A.soundnessConstant + 1
    linarith [A.output_soundnessConstant_le tuple]

/-! ### The Lemma 8.6 output produced from the §14 algorithm. -/

/-- Canonical incoming-edge labels for a right-regular left-reader graph.  This is the
finite enumeration used by the paper's switching-sides construction; it is local to
Lemma 8.6 so the switching module does not depend on Section 13. -/
noncomputable def switchingSidesIncomingIndex {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (b : G.B) :
    {e : G.Edge // G.right e = b} ≃ Fin (G.rightDegreeAt b) :=
  Fintype.equivFinOfCardEq rfl

/-- Canonical incoming-edge labels for a right-regular left-reader graph. -/
noncomputable def switchingSidesRightRegularIncomingEquiv
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) :
    {e : G.graph.Edge // G.graph.right e = b} ≃ Fin d :=
  (switchingSidesIncomingIndex G.graph b).trans (finCongr (hdegree b))

/-- Label of an incoming edge in the canonical right-regular enumeration. -/
noncomputable def switchingSidesRightRegularLabelBar
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (e : G.graph.Edge) : Fin d :=
  switchingSidesRightRegularIncomingEquiv G d hdegree (G.graph.right e) ⟨e, rfl⟩

/-- Incoming edge selected by a canonical right-regular label. -/
noncomputable def switchingSidesRightRegularIncomingEdge
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) (i : Fin d) : G.graph.Edge :=
  ((switchingSidesRightRegularIncomingEquiv G d hdegree b).symm i).1

@[simp]
theorem switchingSidesRightRegularIncomingEdge_right
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) (i : Fin d) :
    G.graph.right (switchingSidesRightRegularIncomingEdge G d hdegree b i) = b :=
  ((switchingSidesRightRegularIncomingEquiv G d hdegree b).symm i).2

/-- The canonical label of an edge `e` with `right e = b` is the index of `e` in the canonical
enumeration of the edges entering `b`. -/
theorem switchingSidesRightRegularLabelBar_eq_of_right
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (e : G.graph.Edge) (b : G.graph.B) (h : G.graph.right e = b) :
    switchingSidesRightRegularLabelBar G d hdegree e =
      switchingSidesRightRegularIncomingEquiv G d hdegree b ⟨e, h⟩ := by
  cases h
  rfl

@[simp]
theorem switchingSidesRightRegularLabelBar_incomingEdge
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) (i : Fin d) :
    switchingSidesRightRegularLabelBar G d hdegree
        (switchingSidesRightRegularIncomingEdge G d hdegree b i) = i := by
  rw [switchingSidesRightRegularLabelBar_eq_of_right G d hdegree
    (switchingSidesRightRegularIncomingEdge G d hdegree b i) b
    (switchingSidesRightRegularIncomingEdge_right G d hdegree b i)]
  exact Equiv.apply_symm_apply (switchingSidesRightRegularIncomingEquiv G d hdegree b) i

@[simp]
theorem switchingSidesRightRegularIncomingEdge_labelBar
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (e : G.graph.Edge) :
    switchingSidesRightRegularIncomingEdge G d hdegree (G.graph.right e)
        (switchingSidesRightRegularLabelBar G d hdegree e) = e :=
  congrArg Subtype.val (Equiv.symm_apply_apply
    (switchingSidesRightRegularIncomingEquiv G d hdegree (G.graph.right e)) ⟨e, rfl⟩)

/-- The incoming-edge enumeration carried by any right-regular left evaluation graph. -/
noncomputable def switchingSidesRightRegularSwapEdgeEnum
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (hpos : 0 < d) :
    SwapEdgeEnum G where
  OmegaBar := Fin d
  omegaFintype := inferInstance
  omegaDecEq := inferInstance
  omegaNonempty := ⟨⟨0, hpos⟩⟩
  labelBar := switchingSidesRightRegularLabelBar G d hdegree
  incomingEdge := switchingSidesRightRegularIncomingEdge G d hdegree
  right_incomingEdge := switchingSidesRightRegularIncomingEdge_right G d hdegree
  label_incomingEdge := switchingSidesRightRegularLabelBar_incomingEdge G d hdegree
  enum_roundtrip := switchingSidesRightRegularIncomingEdge_labelBar G d hdegree

/-- The §14 switching-sides data used to build the Lemma 8.6(1) output: the fixed swapped
target alphabet, the per-tuple right-regular edge enumeration (`Ω̄ = [degright]`), and the
input RM-LR's trivial-satisfaction witness.  It is a named def so that the §9.1 outer
construction can recover the swap graph's depth-1 tree/sat geometry (the enum carries
`incomingEdge`/`labelBar`, the leaves of the depth-1 satisfiability tree). -/
def lemma86SwitchData (input : Lemma86SwitchingSidesInput) :
    SwitchingSidesData input.algorithm :=
  { sigmaAFixed := input.algorithm.sigmaAFixed
    sigmaA_uniform := input.algorithm.output_sigmaA_eq
    enum := fun tuple =>
      switchingSidesRightRegularSwapEdgeEnum (input.algorithm.instanceOf tuple).evalGraph
        input.algorithm.params.degRight
        (input.algorithm.output_rightDegree_eq tuple)
        input.algorithm.params.degRight_pos
    omegaBar := Fin input.algorithm.params.degRight
    omegaBarFintype := inferInstance
    omegaBarDecEq := inferInstance
    omegaBar_card_eq := by simp
    omegaBarEquiv := fun _ => Equiv.refl (Fin input.algorithm.params.degRight)
    sat_trivial := input.algorithm.output_sat_trivial
    targetDomain_card_coherent := input.targetDomain_card_coherent }

/-- The Lemma 8.6(1) output, built from the §14 algorithm with every structural law proved:
the output `instanceOf` is the `swapReader` construction. -/
def lemma86Output (input : Lemma86SwitchingSidesInput) :
    Lemma86SwitchingSidesOutput input := by
  let dat : SwitchingSidesData input.algorithm := lemma86SwitchData input
  refine
    { algorithm := switchingSidesAlgorithm input.algorithm dat input.switched_deltaMin_lt_one
      sourceDomain_eq := rfl
      source_eq := rfl
      target_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      size_eq := rfl
      block_eq := rfl
      degLeft_eq := rfl
      degRight_eq := rfl
      depth_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := ?_ }
  intro δ
  rfl

/-- The §8.6 switch output together with its switching-sides data and the definitional
identity `algorithm = switchingSidesAlgorithm … switchData …`.  It exposes the §14 edge
enumeration (`switchData.enum`, carrying `incomingEdge`/`labelBar`, the leaves of the swap
graph's depth-1 satisfiability tree `swapTreeShape`/`swapSatPred`) so the §9.1 outer construction
can build the outer `RMRROuterUniformData` tree/sat geometry, where both `switchingSidesAlgorithm`
and `RMRROuterUniformData` are visible. -/
structure Lemma86SwitchingSidesOutputWithData (input : Lemma86SwitchingSidesInput) where
  /-- The plain Lemma 8.6(1) output. -/
  base : Lemma86SwitchingSidesOutput input
  /-- The §14 switching-sides data used to build `base.algorithm`. -/
  switchData : SwitchingSidesData input.algorithm
  /-- `base.algorithm` is the switching-sides construction from `switchData`. -/
  algorithm_eq :
    base.algorithm =
      switchingSidesAlgorithm input.algorithm switchData input.switched_deltaMin_lt_one

/-- `lemma86Output` packaged with its switching-sides data (`lemma86SwitchData`).  The
`algorithm_eq` link is `rfl`: both `lemma86Output` and this record use the same
`lemma86SwitchData input` for the swap construction. -/
def lemma86Output_withData (input : Lemma86SwitchingSidesInput) :
    Lemma86SwitchingSidesOutputWithData input where
  base := lemma86Output input
  switchData := lemma86SwitchData input
  algorithm_eq := rfl

/-! ## The §14.2 point variant: the swapped RM-RPR reader and the Lemma 8.6(2) assembly.

The point-structural defs (`swapPointEvalGraph`, `swapEvalPoint`, `swapEvalPoint_eq_projectAssign`,
`SwitchingSidesLPRData`) live in `PCP.MRTwoQuery.LDRC`; here we assemble the `RightPointReaderLDRC`
(its quality from the reshape on the LPR's `toGeneric` point-variant view, its encoding /
list-decoding from `swap_sat_corr` + the Definition 7.6 point-read correspondence), and the
§14.2 RM-RPR construction algorithm. -/

section SwitchingSidesLPRAssembly

variable {D Target SigmaA : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- The swapped right+point reader Ḡ, built from the input left+point reader `C` (§14.2). -/
def swapPointReader
    (C : LeftPointReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph.base)
    (sat_trivial : ∀ a σ, C.evalGraph.base.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1) :
    RightPointReaderLDRC D C.SigmaA k N tuple where
  SigmaA := swapSigmaA C.evalGraph.base enum
  evalGraph := swapPointEvalGraph C.evalGraph enum
  quality := switchingSidesQuality C.quality hlt
  soundnessConstant := C.soundnessConstant + 1
  soundnessConstant_pos := by linarith [C.soundnessConstant_pos]
  encoding := by
    intro f
    obtain ⟨CA, CB, hCE⟩ := C.encoding f
    refine ⟨fun b =>
        (⟨fun pr => (CA (C.evalGraph.base.graph.left (enum.incomingEdge b pr.1))).1 pr.2,
          fun w => (CA (C.evalGraph.base.graph.left (enum.incomingEdge b w))).2⟩ :
            (swapSigmaA C.evalGraph.base enum).Encoded),
      fun a => CA a, ?_⟩
    intro e
    set CAbar : C.evalGraph.base.graph.B → (swapSigmaA C.evalGraph.base enum).Decoded :=
      fun b => FunctionDomain.encodedToDecoded _
        ⟨fun pr => (CA (C.evalGraph.base.graph.left (enum.incomingEdge b pr.1))).1 pr.2,
          fun w => (CA (C.evalGraph.base.graph.left (enum.incomingEdge b w))).2⟩ with hCAbar
    set CBbar : C.evalGraph.base.graph.A → C.SigmaA.Decoded :=
      fun a => FunctionDomain.encodedToDecoded C.SigmaA (CA a) with hCBbar
    -- The common leaf-projection root at the swapped point vertex `right e`.
    have hroot : ∀ i : enum.OmegaBar,
        C.evalGraph.base.graph.proj
            (C.evalGraph.base.graph.left (enum.incomingEdge (C.evalGraph.base.graph.right e) i))
            (fnRestrict (CAbar (C.evalGraph.base.graph.right e)) i)
            (C.evalGraph.base.graph.label (enum.incomingEdge (C.evalGraph.base.graph.right e) i))
          = FunctionDomain.encodedToDecoded Target (CB (C.evalGraph.base.graph.right e)) := by
      intro i
      have hsat := (hCE (enum.incomingEdge (C.evalGraph.base.graph.right e) i)).1.2
      have hre := enum.right_incomingEdge (C.evalGraph.base.graph.right e) i
      rw [hre] at hsat
      exact hsat
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · -- swapSatPred at the swapped point vertex `right e`.
      show swapSatPred C.evalGraph.base enum (C.evalGraph.base.graph.right e)
          (CAbar (C.evalGraph.base.graph.right e))
      exact ⟨FunctionDomain.encodedToDecoded Target (CB (C.evalGraph.base.graph.right e)), hroot⟩
    · -- swapProj projects to CBbar(left e).
      show CBbar (C.evalGraph.base.graph.left (enum.incomingEdge (C.evalGraph.base.graph.right e)
          (enum.labelBar e))) = CBbar (C.evalGraph.base.graph.left e)
      rw [enum.enum_roundtrip e]
    · -- base read: Ḡ base-reads f ⟺ G base-reads f (defeq, eval inherited).
      exact (hCE e).2.1
    · -- point read: Def. 7.6 evaluator = input point evaluator at the root, then `hCE e`.
      show swapEvalPoint C.evalGraph enum (C.evalGraph.base.graph.right e)
          (CAbar (C.evalGraph.base.graph.right e)) = _
      rw [swapEvalPoint_of_sat C.evalGraph enum (C.evalGraph.base.graph.right e)
        (CAbar (C.evalGraph.base.graph.right e))
        (FunctionDomain.encodedToDecoded Target (CB (C.evalGraph.base.graph.right e))) hroot]
      exact (hCE e).2.2
  listDecoding := by
    intro CBbar δ hδ hδ1
    have hgen := switchingSides_listDecode_reshape (C := C.toGeneric) CBbar (δ := δ) hδ hδ1
    obtain ⟨messages, hlen, hsound⟩ := hgen
    have hquality : C.toGeneric.quality = C.quality := rfl
    refine ⟨messages, by simpa [switchingSidesQuality, switchingSidesListMax,
      hquality] using hlen, ?_⟩
    intro CAbar
    have h := hsound (projectAssign C.evalGraph.base enum CAbar)
    refine le_trans ?_ h
    apply Probability.eventProb_mono
    rintro e ⟨hsat, hread⟩
    have hsplit : swapSatPred C.evalGraph.base enum (C.evalGraph.base.graph.right e)
        (CAbar (C.evalGraph.base.graph.right e)) := hsat.1
    refine ⟨swap_sat_corr C.evalGraph.base enum sat_trivial CAbar CBbar e hsat, ?_⟩
    -- `¬(base ∧ point_B)` from the reshape; show `¬(swapBase ∧ swapPoint)`.
    intro f hf ⟨hbase, hpoint⟩
    refine hread f hf ⟨hbase, ?_⟩
    -- transport the swapped point read to the input point read at `right e`.
    show swapEvalPoint C.evalGraph enum (C.evalGraph.base.graph.right e)
        (CAbar (C.evalGraph.base.graph.right e)) = f.1 (C.evalGraph.point (C.evalGraph.base.graph.right e))
    rw [swapEvalPoint_eq_projectAssign C.evalGraph enum (C.evalGraph.base.graph.right e)
      CAbar hsplit]
    exact hpoint

/-- Swapped point reader left-degree = input right-degree. -/
theorem swapPointReader_leftDegree
    (C : LeftPointReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph.base)
    (sat_trivial : ∀ a σ, C.evalGraph.base.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1)
    (a : (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.A) :
    (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.leftDegreeAt a
      = C.evalGraph.base.graph.rightDegreeAt a := rfl

/-- Swapped point reader right-degree = input left-degree. -/
theorem swapPointReader_rightDegree
    (C : LeftPointReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph.base)
    (sat_trivial : ∀ a σ, C.evalGraph.base.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1)
    (b : (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.B) :
    (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.rightDegreeAt b
      = C.evalGraph.base.graph.leftDegreeAt b := rfl

/-- Swapped point reader graphSize = input graphSize. -/
theorem swapPointReader_size
    (C : LeftPointReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph.base)
    (sat_trivial : ∀ a σ, C.evalGraph.base.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1) :
    RightPointReaderLDRC.graphSize (swapPointReader C enum sat_trivial hlt)
      = LeftPointReaderLDRC.graphSize C := by
  show @Fintype.card C.evalGraph.base.graph.B C.evalGraph.base.graph.fintypeB
        + @Fintype.card C.evalGraph.base.graph.A C.evalGraph.base.graph.fintypeA
        + @Fintype.card C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge
      = @Fintype.card C.evalGraph.base.graph.A C.evalGraph.base.graph.fintypeA
        + @Fintype.card C.evalGraph.base.graph.B C.evalGraph.base.graph.fintypeB
        + @Fintype.card C.evalGraph.base.graph.Edge C.evalGraph.base.graph.fintypeEdge
  ring

/-- Swapped point reader point-association multiplicity (over `Ā = B`) = input's (over `B`). -/
theorem swapPointReader_pointReg
    (C : LeftPointReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph.base)
    (sat_trivial : ∀ a σ, C.evalGraph.base.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1)
    (p : D.Point) :
    Fintype.card {a : (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.A //
        (swapPointReader C enum sat_trivial hlt).evalGraph.point a = p}
      = Fintype.card {b : C.evalGraph.base.graph.B // C.evalGraph.point b = p} := rfl

/-- Swapped point reader per-label fiber is the `enum_roundtrip` singleton: for a fixed
left vertex `a` (= an input right vertex) and reader label `ξ : Ω̄`, exactly one swapped
edge `e` has `swapLeft e = a` and `swapLabel e = ξ`, namely `enum.incomingEdge a ξ`. -/
theorem swapPointReader_labelFiberCard
    (C : LeftPointReaderLDRC D Target k N tuple) (enum : SwapEdgeEnum C.evalGraph.base)
    (sat_trivial : ∀ a σ, C.evalGraph.base.graph.sat a σ)
    (hlt : switchingSidesDeltaMin C.quality.deltaMin < 1)
    (a : (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.A)
    (ξ : (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.Omega) :
    @Fintype.card {e : (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.Edge //
        (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.left e = a ∧
        (swapPointReader C enum sat_trivial hlt).evalGraph.base.graph.label e = ξ}
        (Fintype.ofFinite _) = 1 := by
  classical
  -- `swapGraph`: `.left e = right e`, `.label e = labelBar e`, `.Omega = OmegaBar`.
  change @Fintype.card {e : C.evalGraph.base.graph.Edge //
      C.evalGraph.base.graph.right e = a ∧ enum.labelBar e = ξ} (Fintype.ofFinite _) = 1
  rw [Subsingleton.elim (Fintype.ofFinite _)
        (id (Subtype.fintype _) :
          Fintype {e : C.evalGraph.base.graph.Edge //
            C.evalGraph.base.graph.right e = a ∧ enum.labelBar e = ξ})]
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨enum.incomingEdge a ξ, ⟨enum.right_incomingEdge a ξ, enum.label_incomingEdge a ξ⟩⟩, ?_⟩
  rintro ⟨e, hright, hlabel⟩
  apply Subtype.ext
  have := enum.enum_roundtrip e
  rw [hright, hlabel] at this
  exact this.symm

end SwitchingSidesLPRAssembly

/-! ### Transport of the swapped point reader's facts along the 𝒟̃-uniformity equation. -/

section SwitchingSidesLPRTransport

variable {D : FunctionDomain} {k N : ℕ} {tuple : Fin N → Fin k → D.Point}

/-- Transport along `T1 = T2` preserves a constant left degree. -/
theorem transportP_leftDeg {T1 T2 : FunctionDomain} (R : RightPointReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (deg : ℕ) (hdeg : ∀ a, R.evalGraph.base.graph.leftDegreeAt a = deg)
    (a : (h ▸ R).evalGraph.base.graph.A) :
    (h ▸ R).evalGraph.base.graph.leftDegreeAt a = deg := by subst h; exact hdeg a

/-- Transport along `T1 = T2` preserves a constant right degree. -/
theorem transportP_rightDeg {T1 T2 : FunctionDomain} (R : RightPointReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (deg : ℕ) (hdeg : ∀ b, R.evalGraph.base.graph.rightDegreeAt b = deg)
    (b : (h ▸ R).evalGraph.base.graph.B) :
    (h ▸ R).evalGraph.base.graph.rightDegreeAt b = deg := by subst h; exact hdeg b

/-- Transport along `T1 = T2` preserves an upper bound on the graph size. -/
theorem transportP_size {T1 T2 : FunctionDomain} (R : RightPointReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (s : ℕ) (hs : RightPointReaderLDRC.graphSize R ≤ s) :
    RightPointReaderLDRC.graphSize (h ▸ R) ≤ s := by subst h; exact hs

/-- Transport along `T1 = T2` leaves the quality unchanged. -/
theorem transportP_quality {T1 T2 : FunctionDomain} (R : RightPointReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (q : LDRCQuality) (hq : R.quality = q) :
    (h ▸ R).quality = q := by subst h; exact hq

/-- Soundness constants are unchanged by target-domain transport. -/
theorem transportP_soundness_le {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (c : ℝ) (hc : R.soundnessConstant ≤ c) :
    (h ▸ R).soundnessConstant ≤ c := by
  subst h
  exact hc

/-- Transport along `T1 = T2` preserves the number of left vertices associated with each
point. -/
theorem transportP_pointReg {T1 T2 : FunctionDomain} (R : RightPointReaderLDRC D T1 k N tuple)
    (h : T1 = T2) (m : ℕ)
    (hreg : ∀ p, @Fintype.card {a : R.evalGraph.base.graph.A // R.evalGraph.point a = p}
      (Subtype.fintype _) = m)
    (p : D.Point) :
    @Fintype.card {a : (h ▸ R).evalGraph.base.graph.A // (h ▸ R).evalGraph.point a = p}
      (Subtype.fintype _) = m := by
  subst h; exact hreg p

/-- The per-label edge-fiber multiplicity is unchanged by target-domain transport. -/
theorem transportP_labelFiberCard {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2) (m : ℕ)
    (hreg : ∀ (a : R.evalGraph.base.graph.A) (ξ : R.evalGraph.base.graph.Omega),
      @Fintype.card {e : R.evalGraph.base.graph.Edge //
        R.evalGraph.base.graph.left e = a ∧ R.evalGraph.base.graph.label e = ξ}
        (@Subtype.fintype _ _ (Classical.decPred _) R.evalGraph.base.graph.fintypeEdge) = m)
    (a : (h ▸ R).evalGraph.base.graph.A) (ξ : (h ▸ R).evalGraph.base.graph.Omega) :
    @Fintype.card {e : (h ▸ R).evalGraph.base.graph.Edge //
      (h ▸ R).evalGraph.base.graph.left e = a ∧ (h ▸ R).evalGraph.base.graph.label e = ξ}
      (@Subtype.fintype _ _ (Classical.decPred _) (h ▸ R).evalGraph.base.graph.fintypeEdge) = m := by
  subst h; exact hreg a ξ

/-- Transport equivalence for the A-side of a target-domain-cast right point reader. -/
def transportP_AEquiv {T1 T2 : FunctionDomain} (R : RightPointReaderLDRC D T1 k N tuple)
    (h : T1 = T2) :
    (h ▸ R).evalGraph.base.graph.A ≃ R.evalGraph.base.graph.A := by
  subst h
  exact Equiv.refl _

/-- Transport equivalence for the B-side of a target-domain-cast right point reader. -/
def transportP_BEquiv {T1 T2 : FunctionDomain} (R : RightPointReaderLDRC D T1 k N tuple)
    (h : T1 = T2) :
    (h ▸ R).evalGraph.base.graph.B ≃ R.evalGraph.base.graph.B := by
  subst h
  exact Equiv.refl _

/-- Transport equivalence for the label side of a target-domain-cast right point reader. -/
def transportP_OmegaEquiv {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2) :
    (h ▸ R).evalGraph.base.graph.Omega ≃ R.evalGraph.base.graph.Omega := by
  subst h
  exact Equiv.refl _

/-- Transport equivalence for edges of a target-domain-cast right point reader. -/
def transportP_EdgeEquiv {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2) :
    (h ▸ R).evalGraph.base.graph.Edge ≃ R.evalGraph.base.graph.Edge := by
  subst h
  exact Equiv.refl _

/-- Left endpoints are unchanged by target-domain edge transport. -/
theorem transportP_left_symm {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (e : R.evalGraph.base.graph.Edge) :
    transportP_AEquiv R h
        ((h ▸ R).evalGraph.base.graph.left ((transportP_EdgeEquiv R h).symm e)) =
      R.evalGraph.base.graph.left e := by
  subst h
  rfl

/-- Edge labels are unchanged by target-domain edge transport. -/
theorem transportP_label_symm {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (e : R.evalGraph.base.graph.Edge) :
    transportP_OmegaEquiv R h
        ((h ▸ R).evalGraph.base.graph.label ((transportP_EdgeEquiv R h).symm e)) =
      R.evalGraph.base.graph.label e := by
  subst h
  rfl

/-- Transport equivalence for the left alphabet of a target-domain-cast right point reader. -/
def transportP_SigmaAEquiv {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2) :
    (h ▸ R).SigmaA.Decoded ≃ R.SigmaA.Decoded := by
  subst h
  exact Equiv.refl _

/-- Transport equivalence for the encoded left alphabet of a target-domain-cast
right point reader. -/
def transportP_SigmaAEncodedEquiv {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2) :
    (h ▸ R).SigmaA.Encoded ≃ R.SigmaA.Encoded := by
  subst h
  exact Equiv.refl _

/-- Encoded left-alphabet target-domain transport commutes with decoding. -/
theorem transportP_SigmaAEncodedEquiv_decoded {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (σ : (h ▸ R).SigmaA.Encoded) :
    FunctionDomain.encodedToDecoded R.SigmaA (transportP_SigmaAEncodedEquiv R h σ) =
      transportP_SigmaAEquiv R h
        (FunctionDomain.encodedToDecoded (h ▸ R).SigmaA σ) := by
  subst h
  rfl

/-- The point map is unchanged by target-domain transport, up to `transportP_AEquiv`. -/
theorem transportP_point {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (a : (h ▸ R).evalGraph.base.graph.A) :
    (h ▸ R).evalGraph.point a = R.evalGraph.point (transportP_AEquiv R h a) := by
  subst h
  rfl

/-- The point evaluator is unchanged by target-domain transport, up to the transported
left assignment. -/
theorem transportP_evalPoint {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (a : (h ▸ R).evalGraph.base.graph.A) (σ : (h ▸ R).SigmaA.Decoded) :
    (h ▸ R).evalGraph.evalPoint a σ =
      R.evalGraph.evalPoint (transportP_AEquiv R h a) (transportP_SigmaAEquiv R h σ) := by
  subst h
  rfl

/-- The projection map is unchanged by target-domain transport, up to the transport
equivalences on its arguments. -/
theorem transportP_proj {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (a : (h ▸ R).evalGraph.base.graph.A) (σ : (h ▸ R).SigmaA.Decoded)
    (ξ : (h ▸ R).evalGraph.base.graph.Omega) :
    (h ▸ R).evalGraph.base.graph.proj a σ ξ =
      FunctionDomain.decodedEquivOfEq h
        (R.evalGraph.base.graph.proj (transportP_AEquiv R h a)
          (transportP_SigmaAEquiv R h σ) (transportP_OmegaEquiv R h ξ)) := by
  subst h
  rfl

/-- The satisfaction predicate is unchanged by target-domain transport. -/
theorem transportP_sat {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (a : (h ▸ R).evalGraph.base.graph.A) (σ : (h ▸ R).SigmaA.Decoded) :
    ((h ▸ R).evalGraph.base.graph.sat a σ ↔
      R.evalGraph.base.graph.sat (transportP_AEquiv R h a) (transportP_SigmaAEquiv R h σ)) := by
  subst h
  exact Iff.rfl

/-- Transport of the Definition 7.5(4) tuple-evaluation law along the target-domain
cast.  Given the eval-at-points law for `R` (points `pt`, value equiv `ve`), the
target-cast reader `h ▸ R` satisfies the same law, with the points transported to
`T2.Point` across `h` and the value equiv transported to `T2.Value ≃ D.Value`.  The
message `σ : T2.Decoded` is read directly at the transported point. -/
theorem transportP_eval_targetEvalPoints {T1 T2 : FunctionDomain}
    (R : RightPointReaderLDRC D T1 k N tuple) (h : T1 = T2)
    (pt : R.evalGraph.base.graph.B → Fin k → T1.Point)
    (ve : T1.Value ≃ D.Value)
    (hlaw : ∀ (b : R.evalGraph.base.graph.B) (σ : T1.Decoded) (j : Fin k),
      R.evalGraph.base.eval b σ j = ve (σ.1 (pt b j)))
    (b : (h ▸ R).evalGraph.base.graph.B) (σ : T2.Decoded) (j : Fin k) :
    (h ▸ R).evalGraph.base.eval b σ j =
      ((FunctionDomain.valueEquivOfEq h).symm.trans ve)
        (σ.1 (FunctionDomain.pointEquivOfEq h (pt (transportP_BEquiv R h b) j))) := by
  subst h
  exact hlaw b σ j

end SwitchingSidesLPRTransport

/-- The raw switched RM-RPR instance before transporting its target domain to the fixed
`sigmaAFixed`. -/
def switchingSidesLPRRaw
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    RightPointReaderLDRC A.sourceDomain (A.instanceOf tuple).SigmaA
      A.tupleArity A.tupleCount tuple :=
  swapPointReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple) (by
    rw [A.output_quality_eq tuple]; exact hlt)

/-- The raw switched RM-RPR target query points: a swapped right vertex `b` is an
old LPR left/query vertex, and the swapped evaluator reads the original LPR left
tuple evaluator (`swapEvalGraph.eval := G.eval`).  So the raw target query points
are exactly the LPR left-eval points `A.leftEvalPoints`. -/
def switchingSidesLPRRawTargetEvalPoints
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
    (b : (switchingSidesLPRRaw A dat hlt tuple).evalGraph.base.graph.B)
    (j : Fin A.tupleArity) : (A.instanceOf tuple).SigmaA.Point :=
  A.leftEvalPoints tuple b j

/-- Raw §8.6 Definition 7.5(4) law.  The swapped RM-RPR's base evaluator equals the
LPR left tuple evaluator (`swapEvalGraph.eval := G.eval`), so the LPR
`eval_leftEvalPoints` law transfers unchanged. -/
theorem switchingSidesLPRRaw_eval_leftEvalPoints
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
    (b : (switchingSidesLPRRaw A dat hlt tuple).evalGraph.base.graph.B)
    (σ : (A.instanceOf tuple).SigmaA.Decoded) (j : Fin A.tupleArity) :
    (switchingSidesLPRRaw A dat hlt tuple).evalGraph.base.eval b σ j =
      A.leftEvalValueEquiv tuple
        (σ.1 (switchingSidesLPRRawTargetEvalPoints A dat hlt tuple b j)) :=
  A.eval_leftEvalPoints tuple b σ j

/-- The concrete switched RM-RPR instance at one tuple. -/
def switchingSidesLPRInstance
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    RightPointReaderLDRC A.sourceDomain dat.sigmaAFixed A.tupleArity A.tupleCount tuple :=
  (dat.sigmaA_uniform tuple) ▸
    switchingSidesLPRRaw A dat hlt tuple

/-- The fixed switched left alphabet `Ω̄ → Σ_A` for §14.2 RM-LPR switching. -/
def switchingSidesLPRSigmaA
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A) :
    FunctionDomain :=
  @FunctionDomain.functionSpace dat.omegaBar dat.omegaBarFintype dat.omegaBarDecEq
    dat.sigmaAFixed

/-- The fixed switched projection: read the function-space leaf indexed by `i`. -/
def switchingSidesLPRUniformProj
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (_b : A.uniform.B) (σ : (switchingSidesLPRSigmaA A dat).Decoded)
    (i : dat.omegaBar) : dat.sigmaAFixed.Decoded := by
  letI := dat.omegaBarFintype
  letI := dat.omegaBarDecEq
  exact fnRestrict σ i

/-- The decoded-left-alphabet equivalence for the switched RM-RPR. -/
def switchingSidesLPRSigmaAEquiv
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    (switchingSidesLPRInstance A dat hlt tuple).SigmaA.Decoded ≃
      (switchingSidesLPRSigmaA A dat).Decoded := by
  classical
  exact
    (transportP_SigmaAEquiv (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple)).trans
      (@FunctionDomain.functionSpaceDecodedEquiv (dat.enum tuple).OmegaBar dat.omegaBar
        (dat.enum tuple).omegaFintype (dat.enum tuple).omegaDecEq
        dat.omegaBarFintype dat.omegaBarDecEq (A.instanceOf tuple).SigmaA dat.sigmaAFixed
        (dat.enumOmegaEquiv tuple) (dat.sigmaA_uniform tuple))

/-- The encoded-left-alphabet equivalence for the switched RM-RPR. -/
def switchingSidesLPRSigmaAEncodedEquiv
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    (switchingSidesLPRInstance A dat hlt tuple).SigmaA.Encoded ≃
      (switchingSidesLPRSigmaA A dat).Encoded := by
  classical
  exact
    (transportP_SigmaAEncodedEquiv (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple)).trans
      (@FunctionDomain.functionSpaceEncodedEquiv (dat.enum tuple).OmegaBar dat.omegaBar
        (dat.enum tuple).omegaFintype (dat.enum tuple).omegaDecEq
        dat.omegaBarFintype dat.omegaBarDecEq (A.instanceOf tuple).SigmaA dat.sigmaAFixed
        (dat.enumOmegaEquiv tuple) (dat.sigmaA_uniform tuple))

/-- The switched encoded-left-alphabet equivalence commutes with decoding. -/
theorem switchingSidesLPRSigmaAEncodedEquiv_decoded
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
    (σ : (switchingSidesLPRInstance A dat hlt tuple).SigmaA.Encoded) :
    FunctionDomain.encodedToDecoded (switchingSidesLPRSigmaA A dat)
        (switchingSidesLPRSigmaAEncodedEquiv A dat hlt tuple σ) =
      switchingSidesLPRSigmaAEquiv A dat hlt tuple
        (FunctionDomain.encodedToDecoded (switchingSidesLPRInstance A dat hlt tuple).SigmaA σ) := by
  classical
  let := dat.omegaBarFintype
  let := dat.omegaBarDecEq
  let R := switchingSidesLPRRaw A dat hlt tuple
  let h := dat.sigmaA_uniform tuple
  let eEnc₁ := transportP_SigmaAEncodedEquiv R h
  let eDec₁ := transportP_SigmaAEquiv R h
  let eEnc₂ :=
    @FunctionDomain.functionSpaceEncodedEquiv (dat.enum tuple).OmegaBar dat.omegaBar
      (dat.enum tuple).omegaFintype (dat.enum tuple).omegaDecEq
      dat.omegaBarFintype dat.omegaBarDecEq (A.instanceOf tuple).SigmaA dat.sigmaAFixed
      (dat.enumOmegaEquiv tuple) (dat.sigmaA_uniform tuple)
  let eDec₂ :=
    @FunctionDomain.functionSpaceDecodedEquiv (dat.enum tuple).OmegaBar dat.omegaBar
      (dat.enum tuple).omegaFintype (dat.enum tuple).omegaDecEq
      dat.omegaBarFintype dat.omegaBarDecEq (A.instanceOf tuple).SigmaA dat.sigmaAFixed
      (dat.enumOmegaEquiv tuple) (dat.sigmaA_uniform tuple)
  change FunctionDomain.encodedToDecoded (switchingSidesLPRSigmaA A dat)
        (eEnc₂ (eEnc₁ σ)) =
      eDec₂ (eDec₁
        (FunctionDomain.encodedToDecoded (h ▸ R).SigmaA σ))
  -- The two steps' middle terms are only defeq at default transparency, which `Trans`-instance
  -- synthesis for `calc` does not see, so the steps are chained by hand.
  have h1 : FunctionDomain.encodedToDecoded (switchingSidesLPRSigmaA A dat) (eEnc₂ (eEnc₁ σ))
      = eDec₂ (FunctionDomain.encodedToDecoded R.SigmaA (eEnc₁ σ)) :=
    FunctionDomain.functionSpaceEncodedEquiv_decoded
      (dat.enumOmegaEquiv tuple) (dat.sigmaA_uniform tuple) (eEnc₁ σ)
  have h2 : eDec₂ (FunctionDomain.encodedToDecoded R.SigmaA (eEnc₁ σ))
      = eDec₂ (eDec₁ (FunctionDomain.encodedToDecoded (h ▸ R).SigmaA σ)) :=
    congrArg (fun x => eDec₂ x) (transportP_SigmaAEncodedEquiv_decoded R h σ)
  exact h1.trans h2

/-- The full uniform structure of the switched RM-RPR produced by §14.2. -/
def switchingSidesLPRUniform
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1) :
    RMRPRUniformStructure A.sourceDomain dat.sigmaAFixed A.tupleArity A.tupleCount
      (switchingSidesLPRInstance A dat hlt) where
  sigmaA := switchingSidesLPRSigmaA A dat
  A := A.uniform.B
  B := A.uniform.A
  Omega := dat.omegaBar
  fintypeA := A.uniform.fintypeB
  fintypeB := A.uniform.fintypeA
  fintypeOmega := dat.omegaBarFintype
  decEqA := A.uniform.decEqB
  decEqB := A.uniform.decEqA
  decEqOmega := dat.omegaBarDecEq
  aEquiv := fun tuple =>
    (transportP_AEquiv (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple)).trans (A.uniform.bEquiv tuple)
  bEquiv := fun tuple =>
    (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple)).trans (A.uniform.aEquiv tuple)
  sigmaAEquiv := switchingSidesLPRSigmaAEquiv A dat hlt
  sigmaAEncodedEquiv := switchingSidesLPRSigmaAEncodedEquiv A dat hlt
  sigmaAEncodedEquiv_decoded := switchingSidesLPRSigmaAEncodedEquiv_decoded A dat hlt
  labelEquiv := fun tuple =>
    (transportP_OmegaEquiv (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple)).trans (dat.enumOmegaEquiv tuple)
  outEdgeOfLabel := by
    intro tuple a i
    let R := switchingSidesLPRRaw A dat hlt tuple
    let h := dat.sigmaA_uniform tuple
    exact (transportP_EdgeEquiv R h).symm
      ((dat.enum tuple).incomingEdge (transportP_AEquiv R h a)
        ((dat.enumOmegaEquiv tuple).symm i))
  outEdgeOfLabel_left := by
    intro tuple a i
    let R := switchingSidesLPRRaw A dat hlt tuple
    let h := dat.sigmaA_uniform tuple
    let raw :=
      (dat.enum tuple).incomingEdge (transportP_AEquiv R h a)
        ((dat.enumOmegaEquiv tuple).symm i)
    apply (transportP_AEquiv R h).injective
    change (transportP_AEquiv R h)
        ((h ▸ R).evalGraph.base.graph.left ((transportP_EdgeEquiv R h).symm raw)) =
      (transportP_AEquiv R h) a
    refine (transportP_left_symm R h raw).trans ?_
    exact (dat.enum tuple).right_incomingEdge (transportP_AEquiv R h a)
      ((dat.enumOmegaEquiv tuple).symm i)
  outEdgeOfLabel_label := by
    intro tuple a i
    let R := switchingSidesLPRRaw A dat hlt tuple
    let h := dat.sigmaA_uniform tuple
    let raw :=
      (dat.enum tuple).incomingEdge (transportP_AEquiv R h a)
        ((dat.enumOmegaEquiv tuple).symm i)
    calc
      ((transportP_OmegaEquiv R h).trans (dat.enumOmegaEquiv tuple))
          ((switchingSidesLPRInstance A dat hlt tuple).evalGraph.base.graph.label
            ((transportP_EdgeEquiv R h).symm raw))
          = dat.enumOmegaEquiv tuple
              (transportP_OmegaEquiv R h
                ((switchingSidesLPRInstance A dat hlt tuple).evalGraph.base.graph.label
                  ((transportP_EdgeEquiv R h).symm raw))) := rfl
      _ = dat.enumOmegaEquiv tuple (R.evalGraph.base.graph.label raw) := by
            change dat.enumOmegaEquiv tuple
                (transportP_OmegaEquiv R h
                  ((h ▸ R).evalGraph.base.graph.label
                    ((transportP_EdgeEquiv R h).symm raw))) =
              dat.enumOmegaEquiv tuple (R.evalGraph.base.graph.label raw)
            exact congrArg (dat.enumOmegaEquiv tuple) (transportP_label_symm R h raw)
      _ = dat.enumOmegaEquiv tuple ((dat.enum tuple).labelBar raw) := rfl
      _ = dat.enumOmegaEquiv tuple ((dat.enumOmegaEquiv tuple).symm i) := by
            exact congrArg (dat.enumOmegaEquiv tuple)
              ((dat.enum tuple).label_incomingEdge (transportP_AEquiv R h a)
                ((dat.enumOmegaEquiv tuple).symm i))
      _ = i := by
            simp
  pointAssoc := A.uniform.pointAssoc
  pointAssoc_uniform := fun tuple a => by
    change
      ((dat.sigmaA_uniform tuple ▸ switchingSidesLPRRaw A dat hlt tuple).evalGraph.point a) =
        A.uniform.pointAssoc
          (((transportP_AEquiv (switchingSidesLPRRaw A dat hlt tuple)
            (dat.sigmaA_uniform tuple)).trans (A.uniform.bEquiv tuple)) a)
    rw [transportP_point (switchingSidesLPRRaw A dat hlt tuple) (dat.sigmaA_uniform tuple) a]
    exact A.uniform.pointAssoc_uniform tuple
      (transportP_AEquiv (switchingSidesLPRRaw A dat hlt tuple) (dat.sigmaA_uniform tuple) a)
  proj := switchingSidesLPRUniformProj A dat
  proj_uniform := by
    intro tuple a σ ξ
    change
      ((dat.sigmaA_uniform tuple ▸ switchingSidesLPRRaw A dat hlt tuple).evalGraph.base.graph.proj
        a σ ξ) =
        switchingSidesLPRUniformProj A dat
          (((transportP_AEquiv (switchingSidesLPRRaw A dat hlt tuple)
            (dat.sigmaA_uniform tuple)).trans (A.uniform.bEquiv tuple)) a)
          (switchingSidesLPRSigmaAEquiv A dat hlt tuple σ)
          (((transportP_OmegaEquiv (switchingSidesLPRRaw A dat hlt tuple)
            (dat.sigmaA_uniform tuple)).trans (dat.enumOmegaEquiv tuple)) ξ)
    refine (transportP_proj (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple) a σ ξ).trans ?_
    let := dat.omegaBarFintype
    let := dat.omegaBarDecEq
    exact (fnRestrict_functionSpaceDecodedEquiv (dat.enumOmegaEquiv tuple)
      (dat.sigmaA_uniform tuple)
      (transportP_SigmaAEquiv (switchingSidesLPRRaw A dat hlt tuple)
        (dat.sigmaA_uniform tuple) σ)
      (transportP_OmegaEquiv (switchingSidesLPRRaw A dat hlt tuple)
        (dat.sigmaA_uniform tuple) ξ)).symm

/-- The §14.2 RM-RPR construction algorithm obtained from an RM-LPR algorithm `A` and the
switching-sides data `dat`, with each instance built by `swapPointReader`. -/
def switchingSidesLPRAlgorithm
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1) :
    RMRPRConstructionAlgorithm where
  sourceDomain := A.sourceDomain
  targetDomain := dat.sigmaAFixed
  source := A.source
  target := A.target
  tupleArity := A.tupleArity
  tupleCount := A.tupleCount
  params := switchedParams A.params
  depth_eq_one := rfl
  quality := switchingSidesQuality A.quality hlt
  instanceOf := switchingSidesLPRInstance A dat hlt
  uniform := switchingSidesLPRUniform A dat hlt
  -- Definition 7.5 B-vertex coherence (the §9.2 inner counterpart of the RM-RR case).
  -- `targetDomain := dat.sigmaAFixed` and `target := A.target`; the §14.2 switch data carries
  -- `card dat.sigmaAFixed.Point = A.target.fieldCard ^ A.target.dimension` (true in the §9.2
  -- construction, where the lift `substSigmaA_rmLeftPointReader` produces
  -- `sigmaAFixed = uniform.sigmaA = RM(F, m̃, m̃, ⌊d'/((k+1)d)⌋)` matching `A.target`, dim-m̃).
  targetDomain_card_coherent := dat.targetDomain_card_coherent
  soundnessConstant := A.soundnessConstant + 1
  soundnessConstant_nonneg := by nlinarith [A.soundnessConstant_nonneg]
  output_soundnessConstant_le := by
    intro tuple
    refine transportP_soundness_le (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple) (A.soundnessConstant + 1) ?_
    change (A.instanceOf tuple).soundnessConstant + 1 ≤ A.soundnessConstant + 1
    nlinarith [A.output_soundnessConstant_le tuple]
  sourcePointNonempty := A.sourcePointNonempty
  sourceDecodedNonempty := A.sourceDecodedNonempty
  uniformBNonempty := A.uniformANonempty
  sourceCodeRelativeDistance := A.sourceCodeRelativeDistance
  sourceCodeRelativeDistance_nonneg := A.sourceCodeRelativeDistance_nonneg
  sourceCodeRelativeDistance_le := A.sourceCodeRelativeDistance_le
  source_code_relative_distance := A.source_code_relative_distance
  pointAssociationMultiplicity := A.pointAssociationMultiplicity
  pointAssociationMultiplicity_pos := A.pointAssociationMultiplicity_pos
  output_pointAssociation_regular := by
    intro tuple p
    refine transportP_pointReg (swapPointReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_ p
    intro p'
    rw [swapPointReader_pointReg]
    exact A.output_pointAssociation_regular tuple p'
  output_quality_eq := by
    intro tuple
    refine transportP_quality (swapPointReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_
    show switchingSidesQuality (A.instanceOf tuple).quality _ = switchingSidesQuality A.quality hlt
    exact switchingSidesQuality_congr _ _ (A.output_quality_eq tuple)
  output_size_le := by
    intro tuple
    refine transportP_size (swapPointReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_
    rw [swapPointReader_size]
    exact A.output_size_le tuple
  output_leftDegree_eq := by
    intro tuple a
    refine transportP_leftDeg (swapPointReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_ a
    intro a'
    rw [swapPointReader_leftDegree]
    exact A.output_rightDegree_eq tuple a'
  output_rightDegree_eq := by
    intro tuple b
    refine transportP_rightDeg (swapPointReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) _) (dat.sigmaA_uniform tuple) _ ?_ b
    intro b'
    rw [swapPointReader_rightDegree]
    exact A.output_leftDegree_eq tuple b'
  -- §8.6 base: the swap per-label fiber is the `enum_roundtrip` singleton, so the
  -- RM-RPR label-fiber multiplicity is `1` (the expander reduction in §8.5(5) scales it).
  labelFiberMultiplicity := 1
  labelFiberMultiplicity_pos := Nat.one_pos
  output_labelFiberCard_regular := by
    intro tuple a ξ
    let hlt_tuple : switchingSidesDeltaMin (A.instanceOf tuple).quality.deltaMin < 1 := by
      rw [A.output_quality_eq tuple]
      exact hlt
    let R := swapPointReader (A.instanceOf tuple) (dat.enum tuple)
      (dat.sat_trivial tuple) hlt_tuple
    have htrans := transportP_labelFiberCard R (dat.sigmaA_uniform tuple) 1 (fun a' ξ' => by
        have := swapPointReader_labelFiberCard (A.instanceOf tuple) (dat.enum tuple)
          (dat.sat_trivial tuple) hlt_tuple a' ξ'
        convert this using 2) a ξ
    convert htrans using 2
    simp [switchingSidesLPRInstance, switchingSidesLPRRaw, R]
  -- §8.6 Definition 7.5(4): the swapped RM-RPR's right evaluator is the LPR left tuple
  -- evaluator (`swapEvalGraph.eval := G.eval`), so its target query points are the
  -- LPR `leftEvalPoints`, transported across the 𝒟̃-uniformity cast
  -- `dat.sigmaA_uniform` from `(A.instanceOf tuple).SigmaA` to `dat.sigmaAFixed`.
  targetEvalValueEquiv := fun tuple =>
    (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple)).symm.trans
      (A.leftEvalValueEquiv tuple)
  targetEvalPoints := fun tuple b j =>
    FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple)
      (switchingSidesLPRRawTargetEvalPoints A dat hlt tuple
        (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple)
          (dat.sigmaA_uniform tuple) b) j)
  eval_targetEvalPoints := fun tuple b σ j =>
    transportP_eval_targetEvalPoints (switchingSidesLPRRaw A dat hlt tuple)
      (dat.sigmaA_uniform tuple)
      (switchingSidesLPRRawTargetEvalPoints A dat hlt tuple)
      (A.leftEvalValueEquiv tuple)
      (switchingSidesLPRRaw_eval_leftEvalPoints A dat hlt tuple) b σ j
  -- Independence of `b`.  `targetEvalPoints tuple b j` wraps
  -- `switchingSidesLPRRawTargetEvalPoints A dat hlt tuple (transportP_BEquiv … b) j`, which is
  -- definitionally `A.leftEvalPoints tuple (transportP_BEquiv … b) j` (the swapped evaluator reads
  -- the original LPR left tuple evaluator).  The §10-base `leftEvalPoints` ignores the vertex, so
  -- `A.leftEvalPoints_aIndep` gives the b-independence directly.
  targetEvalPoints_bIndep := fun tuple b b' j => by
    show FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple)
        (A.leftEvalPoints tuple (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple)
          (dat.sigmaA_uniform tuple) b) j) =
      FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple)
        (A.leftEvalPoints tuple (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple)
          (dat.sigmaA_uniform tuple) b') j)
    rw [A.leftEvalPoints_aIndep tuple
      (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple) (dat.sigmaA_uniform tuple) b)
      (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple) (dat.sigmaA_uniform tuple) b') j]
  -- Independence of the tuple. `targetEvalValueEquiv tuple =
  -- (valueEquivOfEq (dat.sigmaA_uniform tuple)).symm.trans (A.leftEvalValueEquiv tuple)`. By
  -- proof irrelevance `dat.sigmaA_uniform tuple = (A.output_sigmaA_eq tuple).trans
  -- dat.sigmaAFixed_eq_uniform.symm`, so `FunctionDomain.valueEquivOfEq_symm_trans_factor` and
  -- `A`'s own uniform value-transport law (`leftEvalValueEquiv_uniform_eq`) collapse it to the
  -- tuple-independent equivalence
  -- `(valueEquivOfEq dat.sigmaAFixed_eq_uniform.symm).symm.trans A.leftEvalValueEquiv_uniform`.
  -- This is the inner counterpart of the outer `lemma91_step3_targetEvalValueEquiv_eq`.
  targetEvalValueEquiv_tupleIndep := fun tuple tuple' => by
    have key : ∀ t : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point,
        (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform t)).symm.trans
            (A.leftEvalValueEquiv t) =
          (FunctionDomain.valueEquivOfEq dat.sigmaAFixed_eq_uniform.symm).symm.trans
            A.leftEvalValueEquiv_uniform := by
      intro t
      rw [show (dat.sigmaA_uniform t) =
            (A.output_sigmaA_eq t).trans dat.sigmaAFixed_eq_uniform.symm from
          Subsingleton.elim _ _,
        FunctionDomain.valueEquivOfEq_symm_trans_factor (A.output_sigmaA_eq t)
          dat.sigmaAFixed_eq_uniform.symm (A.leftEvalValueEquiv t),
        A.leftEvalValueEquiv_uniform_eq t]
    show (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple)).symm.trans
        (A.leftEvalValueEquiv tuple) =
      (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple')).symm.trans
        (A.leftEvalValueEquiv tuple')
    rw [key tuple, key tuple']

/-- The §14.2 switching-sides LPR data used to build the §8.6(2) output (the counterpart of
`lemma86SwitchData`).  It is a separate `def` so that `lemma86OutputLPR` and
`lemma86OutputLPR_withData` share it, exposing the §14 edge enumeration `dat.enum` for the §9.2
inner geometry bundle. -/
def lemma86SwitchDataLPR (input : Lemma86SwitchingSidesLPRInput) :
    SwitchingSidesLPRData input.algorithm :=
  { sigmaAFixed := input.algorithm.uniform.sigmaA
    sigmaA_uniform := by
      intro tuple
      exact input.algorithm.output_sigmaA_eq tuple
    sigmaAFixed_eq_uniform := rfl
    sigmaA_transport_uniform := by
      intro tuple σ
      exact input.algorithm.output_sigmaA_transport_uniform tuple σ
    omegaBar := Fin input.algorithm.params.degRight
    omegaBarFintype := inferInstance
    omegaBarDecEq := inferInstance
    omegaBarNonempty := ⟨⟨0, input.algorithm.params.degRight_pos⟩⟩
    enum := fun tuple =>
      switchingSidesRightRegularSwapEdgeEnum (input.algorithm.instanceOf tuple).evalGraph.base
        input.algorithm.params.degRight
        (input.algorithm.output_rightDegree_eq tuple)
        input.algorithm.params.degRight_pos
    enumOmegaEquiv := fun _ => Equiv.refl _
    sat_trivial := input.algorithm.output_sat_trivial
    targetDomain_card_coherent := input.targetDomain_card_coherent }

/-- The Lemma 8.6(2) output, built from the §14.2 algorithm with every structural law proved:
the output `instanceOf` is the `swapPointReader` construction. -/
def lemma86OutputLPR (input : Lemma86SwitchingSidesLPRInput) :
    Lemma86SwitchingSidesLPROutput input := by
  refine
    { algorithm :=
        switchingSidesLPRAlgorithm input.algorithm (lemma86SwitchDataLPR input)
          input.switched_deltaMin_lt_one
      sourceDomain_eq := rfl
      source_eq := rfl
      target_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      size_eq := rfl
      block_eq := rfl
      degLeft_eq := rfl
      degRight_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := ?_ }
  intro δ
  rfl

/-- The §8.6(2) LPR output together with its switching-sides data and the definitional identity
`algorithm = switchingSidesLPRAlgorithm … switchData …`.  Counterpart of
`Lemma86SwitchingSidesOutputWithData`: exposes `switchData.enum` (the depth-1 swap tree leaves)
so the §9.2 inner construction can build the inner `RMRPRInnerUniformData` tree/sat geometry. -/
structure Lemma86SwitchingSidesLPROutputWithData (input : Lemma86SwitchingSidesLPRInput) where
  /-- The plain Lemma 8.6(2) output. -/
  base : Lemma86SwitchingSidesLPROutput input
  /-- The §14.2 switching-sides LPR data used to build `base.algorithm`. -/
  switchData : SwitchingSidesLPRData input.algorithm
  /-- `base.algorithm` is the switching-sides LPR construction from `switchData`. -/
  algorithm_eq :
    base.algorithm =
      switchingSidesLPRAlgorithm input.algorithm switchData input.switched_deltaMin_lt_one

/-- `lemma86OutputLPR` packaged with its switching-sides data (`lemma86SwitchDataLPR`).  The
`algorithm_eq` link is `rfl`: both use the same `lemma86SwitchDataLPR input`. -/
def lemma86OutputLPR_withData (input : Lemma86SwitchingSidesLPRInput) :
    Lemma86SwitchingSidesLPROutputWithData input where
  base := lemma86OutputLPR input
  switchData := lemma86SwitchDataLPR input
  algorithm_eq := rfl

end

end
end PCP.MRTwoQuery
