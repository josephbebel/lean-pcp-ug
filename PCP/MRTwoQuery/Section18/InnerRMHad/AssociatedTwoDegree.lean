import PCP.MRTwoQuery.Section18.InnerRMHad.Associated

/-!
# RM ◇ Had inner domain: two-degree associated Hadamard transport

Two-degree (`encDeg ≤ decDeg`) variants of the associated Hadamard transport of
`InnerRMHad.Associated`, for the Reed-Muller ◇ Hadamard domain of §15 of Moshkovitz–Raz,
"Two Query PCP with Sub-Constant Error".  The main definition,
`rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2`, turns a Hadamard left-reader
construction algorithm into an RM ◇ Had one whose encoded codewords have degree `≤ encDeg` and
whose decoded messages have degree `≤ decDeg`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK RMHadEncoder ReadingSoundnessConcrete EncodeMapsM2

namespace ConcreteInnerRMHad

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {τ w : ℕ}

variable [Algebra L F]

/-! ### Two-degree §15 transport: monomial index at the encoding degree, code domain at the
decoding degree (`d ≤ d'`)

The single-degree construction `rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree`
uses one `degree` both for the coefficient packet `boundedMonomialIndex w degree` and for the
code domain `codeInnerDomWithDegree degree w`.  The paper's RM ◇ Had domain has two degrees:
the coefficient bijection (`M = binom(m+d,m)`) is at the encoding degree `d`, and the
codewords read and list-decoded are `f₁..fₗ ∈ 𝒟_enc = {deg ≤ d}`, while the ambient decoded
set `𝒟_dec = {deg ≤ d'}` is larger.

The `*2` variants put the monomial index at `encDeg`, reusing the single-degree `encDeg`
encoded transport unchanged (`(codeInnerDomWithDegree2 encDeg decDeg).Encoded` is defeq to
`(codeInnerDomWithDegree encDeg).Encoded`), and take the source domain to be
`codeInnerDomWithDegree2 encDeg decDeg`.  The list-decoder output (codewords of degree
`≤ encDeg`) is placed in the larger decoded set `{deg ≤ decDeg}` by
`codeInnerDomWithDegree2_decodedInclusion`. -/

section AssociatedHadamard2

/-- The two-degree RM-Hadamard uniform reader structure: identical to the `encDeg`
single-degree one (the structure body is independent of the code domain), retargeted to the
two-degree code domain. -/
def rmHadUniformStructureOfAssociatedHadamardWithDegree2 {M tupleArity tupleCount : ℕ}
    (encDeg decDeg w : ℕ) (hdd' : encDeg ≤ decDeg) (vecOf : F → (Fin τ → L))
    (U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount) :
    PCP.MRTwoQuery.UniformLeftReaderStructure
      (codeInnerDomWithDegree2 (F := F) (L := L) encDeg decDeg w hdd' vecOf)
      tupleArity tupleCount where
  SigmaA := U.SigmaA
  SigmaB := U.SigmaB
  A := U.A
  B := U.B
  Omega := U.Omega
  fintypeA := U.fintypeA
  fintypeB := U.fintypeB
  fintypeOmega := U.fintypeOmega
  decEqA := U.decEqA
  decEqB := U.decEqB
  tupleIndex := U.tupleIndex
  tupleMultiplicity := U.tupleMultiplicity
  tupleMultiplicity_pos := U.tupleMultiplicity_pos
  tupleIndex_regular := U.tupleIndex_regular

/-- The two-degree transported uniform maps.  The encoders reuse the `encDeg` encoded
transport (the two-degree `.Encoded` is defeq to the single-degree `encDeg` one); the list
decoder pulls the Hadamard candidate list back to RM ◇ Had codewords of degree `≤ encDeg`,
then includes them into the larger decoded set `{deg ≤ decDeg}`. -/
noncomputable def rmHadUniformMapsOfAssociatedHadamardWithDegree2
    {M tupleArity tupleCount : ℕ} (encDeg decDeg : ℕ) {w : ℕ} (hdd' : encDeg ≤ decDeg)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w encDeg ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount)
    (maps : PCP.MRTwoQuery.UniformLeftReaderMaps
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U) :
    PCP.MRTwoQuery.UniformLeftReaderMaps
      (codeInnerDomWithDegree2 (F := F) (L := L) encDeg decDeg w hdd' vecOf)
      tupleArity tupleCount
      (rmHadUniformStructureOfAssociatedHadamardWithDegree2 encDeg decDeg w hdd' vecOf U) where
  rightEncoder := fun f b =>
    maps.rightEncoder
      (associatedHadamardEncodedOfCodeWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        encDeg basis coord vecOf hvec f) b
  leftEncoder := fun tuple f a =>
    maps.leftEncoder
      (fun i j => associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j))
      (associatedHadamardEncodedOfCodeWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        encDeg basis coord vecOf hvec f) a
  listDecoder := fun CB δ =>
    (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
      (F := F) (L := L) (τ := τ) (w := w)
      encDeg basis coord vecOf hvec (maps.listDecoder CB δ)).map
        (codeInnerDomWithDegree2_decodedInclusion
          (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf)

/-- The two-degree RM ◇ Had uniform left reader, the analogue of
`rmHadUniformLeftReaderOfAssociatedHadamardWithDegree` with monomial degree `encDeg` over the
two-degree code domain.  `encoding` reuses the `encDeg` encoded query (the two-degree
`.Encoded` is defeq to the `encDeg` one).  `listDecoding` produces the inclusion-mapped
`encDeg` candidate list; the bad event for the mapped list implies the `encDeg` bad event
(`decodedInclusion` preserves `.1`), so the `encDeg` soundness bound transfers. -/
noncomputable def rmHadUniformLeftReaderOfAssociatedHadamardWithDegree2
    {M tupleArity tupleCount : ℕ} (encDeg decDeg : ℕ) {w : ℕ} (hdd' : encDeg ≤ decDeg)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w encDeg ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (tuple :
      Fin tupleCount → Fin tupleArity →
        (codeInnerDomWithDegree2 (F := F) (L := L) encDeg decDeg w hdd' vecOf).Point)
    (U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount)
    (C : PCP.MRTwoQuery.UniformLeftReaderLDRC
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U
        (fun i j => associatedHadamardPointOfCodePointWithDegree encDeg basis coord
          (tuple i j))) :
    PCP.MRTwoQuery.UniformLeftReaderLDRC
      (codeInnerDomWithDegree2 (F := F) (L := L) encDeg decDeg w hdd' vecOf)
      tupleArity tupleCount
      (rmHadUniformStructureOfAssociatedHadamardWithDegree2 encDeg decDeg w hdd' vecOf U)
      tuple where
  Edge := C.Edge
  fintypeEdge := C.fintypeEdge
  left := C.left
  right := C.right
  sat := C.sat
  label := C.label
  proj := C.proj
  eval := C.eval
  evaluatorDegree := C.evaluatorDegree
  evaluatorDegree_eq := C.evaluatorDegree_eq
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    let hadF :
        (PCP.MRTwoQuery.hadamardFunctionDomain L M).Encoded :=
      associatedHadamardEncodedOfCodeWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        encDeg basis coord vecOf hvec f
    rcases C.encoding hadF with ⟨CA, CB, henc⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    rcases henc e with ⟨hsatProj, hread⟩
    refine ⟨hsatProj, ?_⟩
    intro j
    exact
      (hread j).trans
        (associatedHadamardEncodedOfCodeWithDegreeOfVec_query
          (F := F) (L := L) (τ := τ) (w := w)
          encDeg basis coord vecOf hvec f
          (tuple (U.tupleIndex (C.left e)) j))
  listDecoding := by
    intro CB δ hδ_min hδ_lt
    rcases
      associatedHadamardUniformListDecodingClause_to_rmHadWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        encDeg basis coord vecOf hvec tuple C CB (δ := δ) hδ_min hδ_lt with
      ⟨messages, hlen, hsound⟩
    refine ⟨messages.map
        (codeInnerDomWithDegree2_decodedInclusion
          (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf), ?_, ?_⟩
    · rw [List.length_map]; exact hlen
    · intro CA
      have hmono :
          @Probability.eventProb C.Edge C.fintypeEdge
              (fun e : C.Edge =>
                (C.sat (C.left e) (CA (C.left e)) ∧
                  C.proj (C.left e) (CA (C.left e)) (C.label e) = CB (C.right e)) ∧
                  ∀ code,
                    code ∈ messages.map
                      (codeInnerDomWithDegree2_decodedInclusion
                        (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf) →
                      ¬ ∀ j : Fin tupleArity,
                        C.eval (C.left e) (CA (C.left e)) j =
                          code.1 (tuple (U.tupleIndex (C.left e)) j))
            ≤
          @Probability.eventProb C.Edge C.fintypeEdge
              (fun e : C.Edge =>
                rmHadAssociatedUniformBadWithDegree
                  (F := F) (L := L) (τ := τ) (M := M)
                  encDeg w vecOf tuple C CB messages CA e) := by
        let : Fintype C.Edge := C.fintypeEdge
        refine Probability.eventProb_mono (fun e hbad => ?_)
        rcases hbad with ⟨hsatProj, hmiss⟩
        refine ⟨hsatProj, ?_⟩
        intro code hcode hread
        refine hmiss
          (codeInnerDomWithDegree2_decodedInclusion
            (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf code)
          (List.mem_map.mpr ⟨code, hcode, rfl⟩) ?_
        intro j
        exact hread j
      exact le_trans hmono (hsound CA)

/-- Two-degree Lemma 8.7 construction algorithm: from a Hadamard left-reader construction
algorithm `A`, the RM ◇ Had construction algorithm with the monomial coefficient packet at the
encoding degree `encDeg` and the source code domain `codeInnerDomWithDegree2 encDeg decDeg`
(encoded `{deg ≤ encDeg}` ⊆ decoded `{deg ≤ decDeg}`).  It is the two-degree analogue of
`rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree`: the encoders, `encoding` and
`instanceOf` reuse the `encDeg` encoded transport, and the list decoder includes the `encDeg`
candidate list into the larger decoded set. -/
noncomputable def rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2
    {M : ℕ} (encDeg decDeg : ℕ) {w : ℕ} (hdd' : encDeg ≤ decDeg)
    (source : PCP.MRTwoQuery.RMHadamardDomainProfile)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w encDeg ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (A : PCP.MRTwoQuery.HadLRConstructionAlgorithmOn
      (PCP.MRTwoQuery.hadamardFunctionDomain L M)) :
    PCP.MRTwoQuery.RMHadLRConstructionAlgorithm := by
  let codeDom : FunctionDomain :=
    codeInnerDomWithDegree2 (F := F) (L := L) encDeg decDeg w hdd' vecOf
  let rmUniform :
      PCP.MRTwoQuery.UniformLeftReaderStructure
        codeDom A.tupleArity A.tupleCount :=
    rmHadUniformStructureOfAssociatedHadamardWithDegree2 encDeg decDeg w hdd' vecOf
      A.uniformStructure
  let rmMaps :
      PCP.MRTwoQuery.UniformLeftReaderMaps
        codeDom A.tupleArity A.tupleCount rmUniform :=
    rmHadUniformMapsOfAssociatedHadamardWithDegree2
      (F := F) (L := L) (τ := τ) (w := w)
      encDeg decDeg hdd' basis coord vecOf hvec A.uniformStructure A.uniformMaps
  exact
    { sourceDomain := codeDom
      source := source
      tupleArity := A.tupleArity
      tupleCount := A.tupleCount
      params := A.params
      quality := A.quality
      soundnessConstant := A.soundnessConstant
      soundnessConstant_pos := A.soundnessConstant_pos
      uniformStructure := rmUniform
      uniformMaps := rmMaps
      instanceOf := fun tuple =>
        rmHadUniformLeftReaderOfAssociatedHadamardWithDegree2
          (F := F) (L := L) (τ := τ) (w := w)
          encDeg decDeg hdd' basis coord vecOf hvec tuple A.uniformStructure
          (A.instanceOf
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j)))
      output_sat_trivial := by
        intro tuple a sigmaA
        exact
          A.output_sat_trivial
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j))
            a sigmaA
      output_uniformEncoding := by
        intro tuple f e
        let hadTuple :
            Fin A.tupleCount → Fin A.tupleArity →
              (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point :=
          fun i j =>
            associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j)
        let hadF : (PCP.MRTwoQuery.hadamardFunctionDomain L M).Encoded :=
          associatedHadamardEncodedOfCodeWithDegreeOfVec
            (F := F) (L := L) (τ := τ) (w := w)
            encDeg basis coord vecOf hvec f
        have henc := A.output_uniformEncoding hadTuple hadF e
        rcases henc with ⟨hsatProj, hread⟩
        refine ⟨hsatProj, ?_⟩
        intro j
        exact
          (hread j).trans
            (associatedHadamardEncodedOfCodeWithDegreeOfVec_query
              (F := F) (L := L) (τ := τ) (w := w)
              encDeg basis coord vecOf hvec f
              (tuple (A.uniformStructure.tupleIndex ((A.instanceOf hadTuple).left e)) j))
      output_uniformListDecoding := by
        intro tuple CB δ hδ_min hδ_lt
        let hadTuple :
            Fin A.tupleCount → Fin A.tupleArity →
              (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point :=
          fun i j =>
            associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j)
        have hHad := A.output_uniformListDecoding hadTuple CB hδ_min hδ_lt
        refine ⟨?_, ?_⟩
        · change
            (((codeCandidateListOfAssociatedHadamardWithDegreeOfVec
                (F := F) (L := L) (τ := τ) (w := w)
                encDeg basis coord vecOf hvec (A.uniformMaps.listDecoder CB δ)).map
                  (codeInnerDomWithDegree2_decodedInclusion
                    (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf)).length : ℝ) ≤
              A.quality.listMax.bound δ
          rw [List.length_map, codeCandidateListOfAssociatedHadamardWithDegreeOfVec_length]
          exact hHad.1
        · intro CA
          have hmono :
              @Probability.eventProb (A.instanceOf hadTuple).Edge (A.instanceOf hadTuple).fintypeEdge
                  (fun e : (A.instanceOf hadTuple).Edge =>
                    ((A.instanceOf hadTuple).sat ((A.instanceOf hadTuple).left e)
                        (CA ((A.instanceOf hadTuple).left e)) ∧
                      (A.instanceOf hadTuple).proj ((A.instanceOf hadTuple).left e)
                          (CA ((A.instanceOf hadTuple).left e))
                          ((A.instanceOf hadTuple).label e) =
                        CB ((A.instanceOf hadTuple).right e)) ∧
                      ∀ code, code ∈
                        (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
                          (F := F) (L := L) (τ := τ) (w := w)
                          encDeg basis coord vecOf hvec (A.uniformMaps.listDecoder CB δ)).map
                            (codeInnerDomWithDegree2_decodedInclusion
                              (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf) →
                        ¬ ∀ j : Fin A.tupleArity,
                          (A.instanceOf hadTuple).eval ((A.instanceOf hadTuple).left e)
                              (CA ((A.instanceOf hadTuple).left e)) j =
                            code.1
                              (tuple
                                (A.uniformStructure.tupleIndex
                                  ((A.instanceOf hadTuple).left e)) j))
                ≤
              @Probability.eventProb (A.instanceOf hadTuple).Edge (A.instanceOf hadTuple).fintypeEdge
                  (fun e : (A.instanceOf hadTuple).Edge =>
                    associatedHadamardUniformBad
                      (M := M) (tupleArity := A.tupleArity) (tupleCount := A.tupleCount)
                      (A.instanceOf hadTuple) CB (A.uniformMaps.listDecoder CB δ) CA e) := by
            let : Fintype (A.instanceOf hadTuple).Edge := (A.instanceOf hadTuple).fintypeEdge
            refine Probability.eventProb_mono (fun e hbad => ?_)
            rcases hbad with ⟨hsatProj, hmiss⟩
            refine ⟨hsatProj, ?_⟩
            intro had hhad_mem hhad_read
            have hcode_mem :
                codeInnerDomWithDegree2_decodedInclusion
                    (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf
                    (codeDecodedOfAssociatedHadamardWithDegreeOfVec
                      (F := F) (L := L) (τ := τ) (w := w)
                      encDeg basis coord vecOf hvec had) ∈
                  (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
                    (F := F) (L := L) (τ := τ) (w := w)
                    encDeg basis coord vecOf hvec (A.uniformMaps.listDecoder CB δ)).map
                      (codeInnerDomWithDegree2_decodedInclusion
                        (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf) := by
              rw [List.mem_map]
              refine ⟨codeDecodedOfAssociatedHadamardWithDegreeOfVec
                (F := F) (L := L) (τ := τ) (w := w)
                encDeg basis coord vecOf hvec had, ?_, rfl⟩
              rw [codeCandidateListOfAssociatedHadamardWithDegreeOfVec]
              exact List.mem_map.mpr ⟨had, hhad_mem, rfl⟩
            exact hmiss _ hcode_mem (by
              intro j
              rw [hhad_read j,
                codeInnerDomWithDegree2_decodedInclusion_apply
                  (F := F) (L := L) (τ := τ) encDeg decDeg w hdd' vecOf]
              exact
                (codeDecodedOfAssociatedHadamardWithDegreeOfVec_query
                  (F := F) (L := L) (τ := τ) (w := w)
                  encDeg basis coord vecOf hvec had
                  (tuple (A.uniformStructure.tupleIndex ((A.instanceOf hadTuple).left e)) j)).symm)
          exact le_trans hmono (by
            change _ ≤ (A.instanceOf hadTuple).soundnessConstant * δ
            simpa [associatedHadamardUniformBad] using hHad.2 CA)
      output_soundnessConstant_le := by
        intro tuple
        exact
          A.output_soundnessConstant_le
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j))
      rightDegreeProfile := A.rightDegreeProfile
      rightDegreeProfile_le := A.rightDegreeProfile_le
      output_quality_eq := by
        intro tuple
        exact
          A.output_quality_eq
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j))
      output_size_le := by
        intro tuple
        exact
          A.output_size_le
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j))
      output_leftDegree_eq := by
        intro tuple a
        exact
          A.output_leftDegree_eq
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j))
            a
      output_rightDegree_profile := by
        intro tuple b
        exact
          A.output_rightDegree_profile
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree encDeg basis coord (tuple i j))
            b }

end AssociatedHadamard2

end ConcreteInnerRMHad

end

end
end PCP.MRTwoQuery
