import PCP.MRTwoQuery.Theorem5.ReaderParameters
import PCP.MRTwoQuery.Encoded.Grid
import PCP.MRTwoQuery.Theorem10.LabelCoverHelpers
import PCP.MRTwoQuery.Theorem10.Statement

/-!
# A polynomial-size binary manifold reader for Theorem 5

`theorem5Polynomial_binaryReader` builds, for every tuple table `tupleBin : Fin N → Fin k → Fin L`,
a binary bipartite LDRC (locally decode/reject code) in the sense of Moshkovitz–Raz (MR),
*Two Query PCP with Sub-Constant Error*: the manifold construction of Section 3.3
(Construction 1) with the binary reading of Corollary 17. The characteristic-two field, the
encoding of source bit strings and the soundness of the reader come from
`theorem5Polynomial_readerSchedule`. The fibres of the tuple index on constrained edges are
counted exactly, and completeness is proved by restricting the encoding polynomial to the
manifolds.

`theorem5Polynomial_filteredInstance` composes this reader with a given query PCP for 3SAT (the
formula-filtered reduction of Theorem 15), giving a SAT projection label-cover instance with
explicit graph and alphabet bounds and soundness `section10ExactSoundnessConstant · δ +
(2/δ) · εbase`. The source PCP is constructed in `PCP.MRTwoQuery.Theorem5.Source`, the uniform
resource bounds are in `PCP.MRTwoQuery.Theorem5.Resources`, and sampling with fair bits is in
`PCP.MRTwoQuery.Theorem5.Sampling`.
-/

namespace PCP.MRTwoQuery
section

/-- The binary manifold reader for a tuple table `tupleBin : Fin N → Fin k → Fin L`, for
`b ≥ 5` with `clog₂ L ≤ b` and `k + 1 ≤ b`: a `BinaryBipartiteLDRC` with graph size at most
`4·N·b^2432·L^384`, left alphabet of size at most `2^(64·b^513)`, right alphabet of size at most
`b^128`, threshold `δ_min = 1/b`, list bound `2/δ`, and soundness constant
`section10ExactSoundnessConstant`. Completeness, list soundness and the regularity of the tuple
index are fields of the constructed object. -/
theorem theorem5Polynomial_binaryReader (b L k N : ℕ) (hb : 5 ≤ b)
    (hL : 1 ≤ L) (hlog : Nat.clog 2 L ≤ b) (hk : k + 1 ≤ b) (hN : 0 < N)
    (tupleBin : Fin N → Fin k → Fin L) :
    ∃ C : BinaryBipartiteLDRC.{0, 0, 0, 0, 0} L k N tupleBin,
      C.graphSize ≤ 4 * N * b ^ 2432 * L ^ 384 ∧
      @Fintype.card C.SigmaA C.fintypeSigmaA ≤ 2 ^ (64 * b ^ 513) ∧
      @Fintype.card C.SigmaB C.fintypeSigmaB ≤ b ^ 128 ∧
      C.quality.deltaMin = 1 / (b : ℝ) ∧
      (∀ δ : ℝ, C.quality.listMax.bound δ = 2 / δ) ∧
      C.soundnessConstant = section10ExactSoundnessConstant := by
  classical
  obtain ⟨source, hq, _, henc, _, hcapacity, _, _, _, _, _, _, _, _, hfields⟩ :=
      theorem5Polynomial_readerSchedule b L k hb hL hlog hk
  let F := ReaderField b
  let : Fintype F := readerField_fintype b
  let : DecidableEq F := Classical.decEq F
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hcard : Fintype.card F = source.fieldCard := by
    change Fintype.card (ReaderField b)=source.fieldCard
    rw [readerField_card,hq,readerFieldDegree,max_eq_left (by omega : 2 ≤ b)]
  obtain ⟨_, _, hleftAlphabet, hrightAlphabet, hinstances⟩ :=
    hfields F hcard
  let H := readerGridAlphabet b
  have hH : H.card=b := readerGridAlphabet_card b
  let points := readerGridPoint b source.dimension L hcapacity
  let data := ConcreteInnerRMHad.rmInterpolationDataOfGrid H source.dimension points
    (readerGridPoint_mem b source.dimension L hcapacity)
    (readerGridPoint_injective b source.dimension L hcapacity)
  have hdegree : ∀ g, (data.interp g).totalDegree ≤ source.encodingDegree := by
    intro g
    apply (data.interp_deg g).trans
    rw [hH,← henc]
  let assoc : BinaryAssociatedDomain
      (section10SourceDomain (F := F) source.dimension source.encodingDegree
        ((k+1)*source.encodingDegree)
        (Nat.le_mul_of_pos_left source.encodingDegree (Nat.succ_pos k))) L := {
    embed := points
    binVal := fun v : F => decide (v=1)
    binEncode := fun x =>
      ⟨fun p => MvPolynomial.eval p (data.interp (fun i => if x i then (1 : F) else 0)),
        ⟨data.interp (fun i => if x i then (1 : F) else 0),hdegree _,rfl⟩⟩
    binEncode_spec := by
      intro x i
      change decide (MvPolynomial.eval (data.points i)
        (data.interp (fun j => if x j then (1 : F) else 0))=1)=x i
      rw [data.interp_eval]
      cases x i <;> simp }
  have hscalarCap : k+1 ≤ 2^(readerFieldDegree b) := hk.trans (readerGridScale_le_card b)
  let scalars : Fin (k+1) → F := fun j =>
    readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) j.val)
  have hscalars : Function.Injective scalars := readerFieldDecode_lowBits_injective b (k+1) hscalarCap
  obtain ⟨hsize, hsound⟩ := hinstances N hN scalars
  let tuple : Fin N → Fin k → (Fin source.dimension → F) := assoc.tupleD tupleBin
  let d := source.encodingDegree
  let d' := (k + 1) * d
  have hminpos : 0 < 1 / (b : ℝ) := by positivity
  have hminlt : 1 / (b : ℝ) < 1 := by
    have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    exact (div_lt_one (by positivity)).mpr hbR
  have hfiber : ∀ i : Fin N,
      Fintype.card {e : section10ConstrainedEdge (m := source.dimension) (N := N) scalars //
        (section10ConstrainedEdgeLeft scalars e).1 = i} =
        Fintype.card F ^ (3 * source.dimension) *
          Fintype.card (section10ConstrainedLabel scalars) := by
    intro i
    let equiv :
        {e : section10ConstrainedEdge (m := source.dimension) (N := N) scalars //
          (section10ConstrainedEdgeLeft scalars e).1 = i} ≃
        ((Fin source.dimension → F) × (Fin source.dimension → F) ×
          (Fin source.dimension → F)) × section10ConstrainedLabel scalars := {
      toFun := fun e => (e.1.1.1.2, ⟨e.1.1.2, e.1.2⟩)
      invFun := fun p => ⟨⟨((i, p.1), p.2.1), p.2.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨⟨i', xyz⟩, label⟩, hlabel⟩, hi⟩
        change i' = i at hi
        subst i'
        rfl
      right_inv := by intro p; rfl }
    rw [Fintype.card_congr equiv]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show 3 * source.dimension =
      source.dimension + source.dimension + source.dimension by omega, pow_add, pow_add]
    ring
  let E : EdgeReadingLDRC
      (section10SourceDomain (F := F) source.dimension d d'
        (Nat.le_mul_of_pos_left d (Nat.succ_pos k))) k N tuple := {
    SigmaA := section10SigmaA (F := F) k d d' le_rfl
    SigmaB := section10Target (F := F)
    graph := section10ComposableGraph d d' le_rfl scalars tuple
    tupleIndex := fun e => (section10ConstrainedEdgeLeft scalars e).1
    tupleMultiplicity := Fintype.card F ^ (3 * source.dimension) *
      Fintype.card (section10ConstrainedLabel scalars)
    tupleMultiplicity_pos := Nat.mul_pos (pow_pos Fintype.card_pos _)
      (section10RMLPRParams F source.dimension d (N := N) scalars hscalars).degLeft_pos
    tupleIndex_regular := hfiber
    eval := fun _ σ j => section10Eval (F := F) scalars σ.1 j
    quality := {
      deltaMin := 1 / (b : ℝ)
      listMax := section10TwoOverDeltaListBoundProfile
      deltaMin_pos := hminpos
      deltaMin_lt_one := hminlt }
    soundnessConstant := section10ExactSoundnessConstant
    soundnessConstant_pos := section10ExactSoundnessConstant_pos
    completeness := by
      intro f
      obtain ⟨P, hPdeg, hPeq⟩ := f.2
      refine ⟨fun a =>
        ⟨fun x : Fin 4 → F =>
          MvPolynomial.eval x (section10ManifoldRestrictionPoly scalars tuple a P),
          ⟨section10ManifoldRestrictionPoly scalars tuple a P,
            (section10ManifoldRestrictionPoly_totalDegree_le scalars hscalars tuple a P).trans
              (by
                calc P.totalDegree * (k + 1) ≤ d * (k + 1) :=
                      Nat.mul_le_mul_right _ hPdeg
                     _ = (k + 1) * d := by ring),
            rfl⟩⟩,
        fun b => fieldValueDecoded (f.1 b), ?_⟩
      intro e
      change section10ConstrainedEdge (m := source.dimension) (N := N) scalars at e
      refine ⟨⟨trivial, ?_⟩, ?_⟩
      · simp only [section10ComposableGraph, section10Proj,
          section10ConstrainedEdgeLabel, section10ConstrainedEdgeLeft,
          section10ConstrainedEdgeRight, section10EdgeLabel,
          section10EdgeLeft, section10EdgeRight,
          FunctionDomain.encodedToDecoded, fieldValueDecoded]
        apply Subtype.ext
        funext x
        change MvPolynomial.eval (section10LabelPoint e.1.2)
          (section10ManifoldRestrictionPoly scalars tuple e.1.1 P) =
            f.1 (section10Manifold scalars tuple e.1.1 e.1.2)
        exact (section10ManifoldRestrictionPoly_eval_labelPoint scalars tuple e.1.1 P e.1.2).trans
          (congrFun hPeq (section10Manifold scalars tuple e.1.1 e.1.2)).symm
      · intro j
        simp only [section10ComposableGraph, section10Eval,
          section10ConstrainedEdgeLeft, section10EdgeLeft,
          FunctionDomain.encodedToDecoded]
        exact (section10ManifoldRestrictionPoly_eval_tupleNode scalars hscalars tuple e.1.1 P j).trans
          (congrFun hPeq (tuple e.1.1.1 j)).symm
    soundness := by
      intro CB δ hδ hδlt
      obtain ⟨messages, hlen, hall⟩ := hsound hscalars tuple CB δ hδ hδlt
      refine ⟨messages, hlen, ?_⟩
      intro CA
      apply le_trans (Probability.eventProb_mono ?_) (hall CA)
      intro e he
      refine ⟨he.1, ?_⟩
      intro f hf hreads
      exact he.2 f hf hreads.1 }
  let C := E.edgeReadingToBinary assoc.embed assoc.binVal tupleBin
    (fun _ _ => rfl) assoc.binEncode assoc.binEncode_spec
    (Fintype.card (section10ConstrainedLabel scalars))
    (section10RightDegree (F := F) source.dimension N scalars)
    (section10_constrainedLeftDegree_card scalars)
    (section10_constrainedRightDegree_eq scalars hscalars tuple)
  exact ⟨C, hsize, hleftAlphabet, hrightAlphabet, rfl, fun _ => rfl, rfl⟩

/-- The formula-filtered reduction of Theorem 15 with the reader
`theorem5Polynomial_binaryReader`. Given a query PCP verifier `V` for sized 3SAT with perfect
completeness and soundness error `εbase`, and `b` large enough for its proof size, answer bits and
query count, every formula `φ` gets a projection label-cover instance with soundness error
`section10ExactSoundnessConstant · δ + (2/δ) · εbase` (for `1/b ≤ δ < 1`), at most
`4·|Rand|·b^2432·(proofSize·answerBits)^384` vertices and edges, left alphabet of size at most
`2^(64·b^513)` and right alphabet of size at most `b^128`. The tuple table and its alignment with
the verifier's queries are constructed from `V`. -/
theorem theorem5Polynomial_filteredInstance
    {n proofSize answerBits queryCount : ℕ} {Rand : Type}
    [Fintype Rand] [DecidableEq Rand]
    (V : PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
      proofSize answerBits queryCount Rand)
    (hvalid : ∀ φ, V.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ)
    (hcomp : V.CompletenessOne) {εbase : ℝ} (hεbase : 0 ≤ εbase)
    (hsound : V.Soundness εbase)
    (b : ℕ) (hb : 5 ≤ b) (hL : 1 ≤ proofSize * answerBits)
    (hlog : Nat.clog 2 (proofSize * answerBits) ≤ b)
    (hk : queryCount * answerBits + 1 ≤ b) (hN : 0 < Fintype.card Rand)
    {δ : ℝ} (hδ : 1 / (b : ℝ) ≤ δ) (hδlt : δ < 1)
    (φ : PCP.SizedThreeSAT n) :
    ∃ I : Theorem10LabelCoverInstanceData.{0} φ
        (section10ExactSoundnessConstant * δ + (2 / δ) * εbase),
      @Fintype.card I.A I.fintypeA + @Fintype.card I.B I.fintypeB +
          @Fintype.card I.Edge I.fintypeEdge ≤
        4 * Fintype.card Rand * b ^ 2432 * (proofSize * answerBits) ^ 384 ∧
      @Fintype.card I.SigmaA I.fintypeSigmaA ≤ 2 ^ (64 * b ^ 513) ∧
      @Fintype.card I.SigmaB I.fintypeSigmaB ≤ b ^ 128 := by
  classical
  let tupleRand : Fin (Fintype.card Rand) ≃ Rand := (Fintype.equivFin Rand).symm
  let groupEquiv : Fin (queryCount * answerBits) ≃ Fin queryCount × Fin answerBits :=
    finProdFinEquiv.symm
  let posEquiv : Fin proofSize × Fin answerBits ≃ Fin (proofSize * answerBits) :=
    finProdFinEquiv
  let tupleBin : Fin (Fintype.card Rand) → Fin (queryCount * answerBits) →
      Fin (proofSize * answerBits) :=
    fun i j => posEquiv (V.query φ (tupleRand i) (groupEquiv j).1, (groupEquiv j).2)
  obtain ⟨C, hsize, hleft, hright, hmin, hlist, hconstant⟩ :=
    theorem5Polynomial_binaryReader b (proofSize * answerBits)
      (queryCount * answerBits) (Fintype.card Rand) hb hL hlog hk hN tupleBin
  let align : Section15QueryAlignment V φ C := {
    tupleRand := tupleRand
    groupEquiv := groupEquiv
    posEquiv := posEquiv
    tuple_eq := by
      intro i q β
      change posEquiv
        (V.query φ (tupleRand i) (groupEquiv (groupEquiv.symm (q, β))).1,
          (groupEquiv (groupEquiv.symm (q, β))).2) = _
      simp }
  let I : Theorem10LabelCoverInstanceData.{0} φ
      (section10ExactSoundnessConstant * δ + (2 / δ) * εbase) := {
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
    decEqSigmaB := Classical.typeDecidableEq _
    leftDegree := C.leftDegree
    rightDegree := C.rightDegree
    leftDegree_pos := binaryBipartiteLDRC_leftDegree_pos C hN
    rightDegree_pos := binaryBipartiteLDRC_rightDegree_pos C hN
    graph := filteredMultigraph align hN
    left_regular := filteredMultigraph_leftRegular align hN
    right_regular := filteredMultigraph_rightRegular align hN
    completeness := fun hsat =>
      filteredMultigraph_completelySatisfiable align hN
        (hcomp φ ((hvalid φ).mpr hsat))
    soundness := by
      intro hunsat
      have hδC : C.quality.deltaMin ≤ δ := hmin.trans_le hδ
      have hbound := filteredMultigraph_valueAtMost align hN
        (fun hv => hunsat ((hvalid φ).mp hv)) hεbase hsound hδC hδlt
      rw [hconstant, hlist] at hbound
      exact hbound }
  exact ⟨I, hsize, hleft, hright⟩

end
end PCP.MRTwoQuery
