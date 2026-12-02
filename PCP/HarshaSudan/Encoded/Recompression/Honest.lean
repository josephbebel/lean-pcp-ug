import PCP.HarshaSudan.Encoded.Recompression.Global
import PCP.HarshaSudan.Encoded.Cube.Honest
import PCP.HarshaSudan.Encoded.Proof.Honest

/-!
# Completeness of the second compression

If the composed decision program accepts six answers, the arithmetized circuit
`sourceRecompressedCircuit` of the second compression has an honest proof: a polynomial `P` of total
degree at most `6·(4(v+1)(k-1))+1` that is a valid proof for the circuit and whose restriction to
the `i`-th tagged block is the block polynomial `cubeBlockPolynomial` of the `i`-th answer
(`sourceRecompressedCircuit_honest`).
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

attribute [local irreducible] sourceComposedAnswerWidthValue
  cubeCircuit primeCubeGridEquiv

open Cslib.Circuits.Boolean in
/-- A universally accepting six-answer Frontier strategy induces nine provers that accept
on every composed sample. -/
theorem frontierNativeRecompressedCircuit_honest
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (hf : ∀ w : List Bool, (decisionCircuits w.length).eval interpretation (fun i => w[i]) 0 =
      frontierComposedContextDecision w)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source tape : List Bool)
    [NeZero (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)]
    {q k v : ℕ} [Fact q.Prime] (hcap : k ≤ q) (hH : (primeCubeGrid q k hcap).Nonempty)
    (hp : 6 < k) (haa : frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source ≤ k ^ v)
    (hW : 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source +
      (frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t
        ρ source tape).code.1.length ≤ k ^ v)
    (hfield : (v + 1) * ((primeCubeGrid q k hcap).card - 1) < Fintype.card (ZMod q))
    (answers : Fin 6 → Answer (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)) :
    let a := frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source
    let c := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t
      ρ source tape
    let context := frontierComposedContextWithCube
      (frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ)
      C scale u z floor c₀ c₁ t ρ (UniqueGames.DKKMS.wirePair source tape)
    let grid := primeCubeGrid q k hcap
    let e := primeCubeGridEquiv q k hcap
    let tag : Fin 6 → grid := fun i => e ⟨i.val, i.isLt.trans hp⟩
    let clause (addr : Cube.Addr grid (v + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (v + 1) addr).val
    let lit := fun j addr => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause addr))
    let pol := fun j addr => polVal ((frontierCircuitThreeCNF c).pol j (clause addr))
    frontierComposedContextDecision (UniqueGames.DKKMS.wirePair context
      (List.ofFn (answerFlatten 6 a answers))) = true →
    ∃ P : MvPolynomial (Fin (4 * (v + 1) + 4 * (v + 1) + 1)) (ZMod q),
      P.totalDegree ≤ 6 * (4 * (v + 1) * (k - 1)) + 1 ∧
      (cubeCircuit grid hH (v + 1) lit pol).ValidProof P ∧
      ∀ i, (cubeBlockProjection tag).pullback i P =
        cubeBlockPolynomial grid (cubeTailCode e haa) (answers i) := by
  dsimp only
  intro haccept
  have he := frontierNativeComposedCircuitAtTape_eval sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ source tape frontierComposedContextDecision hf
    (answerFlatten 6 _ answers)
  obtain ⟨P, hdeg, hvalid, hpull⟩ := frontierNativeCubeCircuit_honest hH
    (primeCubeGridEquiv q k hcap) hp haa _ hW hfield answers (he.trans haccept)
  exact ⟨P, by simpa only [primeCubeGrid_card] using hdeg, hvalid, hpull⟩

open Cslib.Circuits.Boolean UniqueGames.DKKMS in
theorem frontierNativeRecompressedCircuit_strategy
    (sourceCircuits decisionCircuits : (n : ℕ) → Cslib.Circuits.Circuit signature n 1)
    (hf : ∀ w : List Bool, (decisionCircuits w.length).eval interpretation (fun i => w[i]) 0 =
      frontierComposedContextDecision w)
    (C scale u z floor c₀ c₁ t : ℕ) (ρ : ℝ) (source qword : List Bool)
    [NeZero (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source)]
    {k v r : ℕ} (t₂ : ℕ) [Fact qword.length.Prime] (hcap : k ≤ qword.length)
    (hH : (primeCubeGrid qword.length k hcap).Nonempty)
    (hp : 6 < k) (haa : frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source ≤ k ^ v)
    (hfield : (v+1)*((primeCubeGrid qword.length k hcap).card-1) <
      Fintype.card (ZMod qword.length))
    (hforced : Function.Injective (forcedCoord (ZMod qword.length) (5+6)))
    (question : RandTape r → Fin 6 → List Bool) (strategy : Fin 6 → List Bool → Answer (frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source))
    (hW : ∀ R : RandTape r, 6 * frontierComposedAnswerWidth C scale u z floor c₀ c₁ ρ source +
      (frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits C scale u z floor c₀ c₁ t
        ρ source (List.ofFn R)).code.1.length ≤ k ^ v)
    (haccept : ∀ R : RandTape r,
      frontierComposedContextDecision (wirePair
        (frontierComposedContextWithCube (frontierHSAnswerCubeContext sourceCircuits C scale u z floor c₀ c₁ ρ)
          C scale u z floor c₀ c₁ t ρ (wirePair source (List.ofFn R)))
        (List.ofFn (answerFlatten 6 _ (fun i => strategy i (question R i))))) = true) :
    let e := primeCubeGridEquiv qword.length k hcap
    let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun i => e ⟨i.val,i.isLt.trans hp⟩
    let m := 4*(v+1)+4*(v+1)+1
    let d := 6*(4*(v+1)*(k-1))+1
    let V := tapeCircuitVerifier (m := m) (h := 4*(v+1)*((primeCubeGrid qword.length k hcap).card-1))
      (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length (4*(v+1)) t₂)
    let c (outer : RandTape r) := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
      C scale u z floor c₀ c₁ t ρ source (List.ofFn outer)
    let clause (outer : RandTape r) (addr : Cube.Addr (primeCubeGrid qword.length k hcap) (v + 1)) :=
      frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv e (v + 1) addr).val
    let family (outer : RandTape r) := cubeCircuit (primeCubeGrid qword.length k hcap) hH (v + 1)
      (fun j addr => cubeWireLocation e hp haa (hW outer)
        ((frontierCircuitThreeCNF (c outer)).lit j (clause outer addr)))
      (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j (clause outer addr)))
    ∃ answer : Fin 9 → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d (11*d)),
      ∀ s : ComposedSample (ZMod qword.length) m r (Nat.clog 2 (qword.length^(4*(v+1)))+t₂) 6 5,
        composedAccept V (cubeBlockProjection tag) question family
          (primeWordComposedProvers qword d (11*d) answer) s := by
  let e := primeCubeGridEquiv qword.length k hcap
  let tag : Fin 6 → primeCubeGrid qword.length k hcap := fun i => e ⟨i.val,i.isLt.trans hp⟩
  let m := 4*(v+1)+4*(v+1)+1
  let d := 6*(4*(v+1)*(k-1))+1
  let c (outer : RandTape r) := frontierNativeComposedCircuitAtTape sourceCircuits decisionCircuits
    C scale u z floor c₀ c₁ t ρ source (List.ofFn outer)
  let clause (outer : RandTape r) (addr : Cube.Addr (primeCubeGrid qword.length k hcap) (v + 1)) :=
    frontierCircuitCNFClauseAtRank (c outer) (cubeRankEquiv e (v + 1) addr).val
  let family (outer : RandTape r) := cubeCircuit (primeCubeGrid qword.length k hcap) hH (v + 1)
    (fun j addr => cubeWireLocation e hp haa (hW outer)
      ((frontierCircuitThreeCNF (c outer)).lit j (clause outer addr)))
    (fun j addr => polVal ((frontierCircuitThreeCNF (c outer)).pol j (clause outer addr)))
  let blockPoly : Fin 6 → List Bool → MvPolynomial (Fin m) (ZMod qword.length) := fun i word =>
    cubeBlockPolynomial (primeCubeGrid qword.length k hcap) (cubeTailCode e haa) (strategy i word)
  have hhonest (R : RandTape r) : ∃ P : MvPolynomial (Fin m) (ZMod qword.length),
      P.totalDegree ≤ d ∧ (family R).ValidProof P ∧
        ∀ i, (cubeBlockProjection tag).pullback i P = blockPoly i (question R i) := by
    exact frontierNativeRecompressedCircuit_honest sourceCircuits decisionCircuits hf
      C scale u z floor c₀ c₁ t ρ source (List.ofFn R) hcap hH hp haa (hW R) hfield
      (fun i => strategy i (question R i)) (haccept R)
  choose f hfdeg hfvalid hfpull using hhonest
  let V := tapeCircuitVerifier (m := m) (h := 4*(v+1)*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length (4*(v+1)) t₂)
  have hV := tapeCircuitVerifier_completeness (m := m)
    (h := 4*(v+1)*((primeCubeGrid qword.length k hcap).card-1))
    (k := (primeCubeGrid qword.length k hcap).card) (primePointSampler qword.length (4*(v+1)) t₂)
  exact primeWordStrategy_honest qword d V hV (cubeBlockProjection tag) question family
    blockPoly f hfdeg (fun R i => (hfpull R i).symm) hfvalid hforced

end PCP.HarshaSudan.BinaryPolynomial
