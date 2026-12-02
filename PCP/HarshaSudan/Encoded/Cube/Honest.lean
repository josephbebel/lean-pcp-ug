import PCP.HarshaSudan.Encoded.Cube.Context

/-!
# Honest proofs for the placed cube circuit

Completeness of the cube arithmetization for the explicit placement of a circuit's Tseitin
formula on the grid. Given answers accepted by the circuit, the Tseitin assignment of its wires
is extended by `false` off the wire locations, interpolated on the grid, and glued to a
certificate polynomial (`ArithCircuit.exists_certificate`). The result is a valid proof of degree
at most `6 · 4(u+1)(|H|-1) + 1` whose restriction to each prover's tagged block is that prover's
answer polynomial (`placedCubeCircuit_honest`).
-/

namespace PCP.HarshaSudan
open AroraSafra DHK.ReedMuller.LDE

/-- Construct the honest cube proof from a satisfying assignment consistent with the blocks. -/
theorem cubeCircuit_honest_of_assignment {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {H : Finset F} {k u p aa W : ℕ}
    (hH : H.Nonempty) (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k ^ u)
    (hW : W ≤ k ^ u) (hfield : (u + 1) * (H.card - 1) < Fintype.card F)
    (lit : Fin 3 → Cube.Addr H (u + 1) → Cube.Addr H (u + 1))
    (polB : Fin 3 → Cube.Addr H (u + 1) → Bool)
    (answers : Fin p → Answer aa) (alpha : Cube.Addr H (u + 1) → Bool)
    (halphaInput : ∀ i b, alpha (blockInputAddr
      (fun i : Fin p => e ⟨i.val, i.isLt.trans hp⟩) (cubeTailCode e haa) i b) = answers i b)
    (halphaZero : ∀ x, (¬ ∃ w, cubeWireLocation e hp haa hW w = x) → alpha x = false)
    (halphaSat : (Cube.cubeCNF H (u + 1) lit polB).Sat alpha) :
    let tag : Fin p → H := fun i => e ⟨i.val, i.isLt.trans hp⟩
    ∃ P : MvPolynomial (Fin (4*(u+1)+4*(u+1)+1)) F,
      P.totalDegree ≤ 6*(4*(u+1)*(H.card-1))+1 ∧
      (cubeCircuit H hH (u+1) lit (fun j x => polVal (polB j x))).ValidProof P ∧
      ∀ i, (cubeBlockProjection tag).pullback i P =
        cubeBlockPolynomial H (cubeTailCode e haa) (answers i) := by
  classical
  dsimp only
  let tag : Fin p → H := fun i => e ⟨i.val, i.isLt.trans hp⟩
  let code := cubeTailCode e haa
  let loc := cubeWireLocation e hp haa hW
  let alphaF : Cube.Addr H (u+1) → F := fun z => polVal (alpha z)
  have hslice : ∀ (i : Fin p) (z : Cube.Addr H u),
      alphaF (Fin.cons (tag i) z) = blockTailWord code (answers i) z := by
    intro i z
    by_cases hz : ∃ b, code b = z
    · obtain ⟨b, rfl⟩ := hz
      calc
        alphaF (Fin.cons (tag i) (code b)) = polVal (alpha (blockInputAddr tag code i b)) := rfl
        _ = polVal (answers i b) := congrArg polVal (halphaInput i b)
        _ = blockTailWord code (answers i) (code b) :=
          (code.injective.extend_apply (fun b => polVal (answers i b)) (fun _ => 0) b).symm
    · have hnotLoc : ¬ ∃ v, loc v = Fin.cons (tag i) z := by
        rintro ⟨v,hv⟩
        by_cases hin : v.val < p*aa
        · have htail := fun j : Fin u => congrFun hv j.succ
          have heq : code (finProdFinEquiv.symm (⟨v.val,hin⟩ : Fin (p*aa))).2 = z := by
            funext j
            simpa only [loc, cubeWireLocation, hin, ↓reduceDIte, Fin.cases_succ,
              Fin.cons_succ, code] using htail j
          exact hz ⟨_,heq⟩
        · have hhead := congrFun hv 0
          have heq : e ⟨p,hp⟩ = e ⟨i.val,i.isLt.trans hp⟩ := by
            simpa only [loc, cubeWireLocation, hin, ↓reduceDIte, Fin.cases_zero,
              Fin.cons_zero, tag] using hhead
          have hbad := congrArg (fun t : Fin k => t.val) (e.injective heq)
          have hi := i.isLt
          change p = i.val at hbad
          omega
      rw [show alphaF (Fin.cons (tag i) z) = 0 by
        simp [alphaF, polVal, halphaZero _ hnotLoc]]
      exact (Function.extend_apply' (fun b => polVal (answers i b)) (fun _ => 0) z hz).symm
  let emb : Fin (u+1) → Fin (4*(u+1)+4*(u+1)+1) := fun j => ⟨j, by omega⟩
  let P₀ : MvPolynomial (Fin (4*(u+1)+4*(u+1)+1)) F :=
    MvPolynomial.rename emb (gridInterpolation H alphaF)
  have hP₀deg : P₀.totalDegree ≤ (u+1)*(H.card-1) :=
    (MvPolynomial.totalDegree_rename_le emb _).trans (totalDegree_gridInterpolation_le H alphaF)
  have heval : ∀ w : Cube.Addr H (u+1),
      MvPolynomial.eval (padVarLoc (u+1) w) P₀ = alphaF w := by
    intro w
    simp only [P₀, MvPolynomial.eval_rename]
    have hcomp : padVarLoc (u+1) w ∘ emb = GridPoint.val w := by
      funext j
      have hj : j.val < u+1 := j.isLt
      simp [padVarLoc, emb, GridPoint.val, hj]
    rw [hcomp, eval_gridInterpolation]
  have hpull : ∀ i, (cubeBlockProjection tag).pullback i P₀ =
      cubeBlockPolynomial H code (answers i) := by
    intro i
    simpa only [P₀, emb, cubeBlockPolynomial] using
      cubeBlockProjection_pullback_gridInterpolation H tag i alphaF
        (blockTailWord code (answers i)) (hslice i) hfield
  have hsat : ∀ x : Cube.Addr H (u+1), ∃ j : Fin 3,
      MvPolynomial.eval (padVarLoc (u+1) (lit j x)) P₀ = polVal (polB j x) := by
    intro x
    obtain ⟨j,hj⟩ := halphaSat x
    refine ⟨j, ?_⟩
    rw [heval]
    exact congrArg polVal hj
  let C := cubeCircuit H hH (u+1) lit (fun j x => polVal (polB j x))
  let S := cubeCircuit.split H hH (u+1) lit (fun j x => polVal (polB j x))
  obtain ⟨M, hMdeg, horigin, hgraph⟩ := C.exists_certificate P₀ hP₀deg
    (fun a ha => Cube.exists_cubePoint a ha) hsat
  rw [max_eq_left (by nlinarith : (u+1)*(H.card-1) ≤ 4*(u+1)*(H.card-1))] at hMdeg
  let P := S.glue P₀ M
  have hPdeg : P.totalDegree ≤ 6*(4*(u+1)*(H.card-1))+1 := by
    apply S.totalDegree_glue_le P₀ M
    · exact hP₀deg.trans (by nlinarith)
    · exact hMdeg
  have hP : C.ValidProof P := by
    constructor
    · intro a
      rw [ArithCircuit.originPoly, PCP.ABSSW.zeroGridOriginSubstitute_eval,
        show C.certPoly P = M by exact S.certPoly_glue P₀ M]
      exact horigin a
    · intro a
      have hgPoly : C.gPoly P = C.gPoly P₀ := by
        unfold ArithCircuit.gPoly
        congr 1
        funext j
        exact S.assignPoly_glue P₀ M j
      rw [ArithCircuit.graphPoly, PCP.ABSSW.zeroGridGraphDifference_eval,
        show C.certPoly P = M by exact S.certPoly_glue P₀ M, hgPoly, sub_eq_zero]
      exact hgraph a
  refine ⟨P, hPdeg, hP, ?_⟩
  intro i
  rw [show P = (cubeCircuit.split H hH (u+1) lit
    (fun j x => polVal (polB j x))).glue P₀ M by rfl,
    cubeBlockProjection_pullback_glue, hpull]

open Cslib.Circuits.Boolean in
/-- If the circuit `c` accepts the flattened answers, then the placed cube circuit has a valid
proof `P` of total degree at most `6 · 4(u+1)(|H|-1) + 1` whose pullback along the `i`-th block
projection is `cubeBlockPolynomial` of `answers i`, for every prover `i`. This is the completeness
hypothesis on block polynomials used by `lemma5_cs`. -/
theorem frontierNativeCubeCircuit_honest {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {H : Finset F} {k u p aa : ℕ} [NeZero (p * aa)]
    (hH : H.Nonempty) (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (hfield : (u + 1) * (H.card - 1) < Fintype.card F)
    (answers : Fin p → Answer aa) (haccept : c.eval interpretation (answerFlatten p aa answers) 0 = true) :
    let formula := frontierCircuitThreeCNF c
    let clause (y : Cube.Addr H (u + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val
    let lit := fun j y => cubeWireLocation e hp haa hW (formula.lit j (clause y))
    let pol := fun j y => polVal (formula.pol j (clause y))
    let tag : Fin p → H := fun i => e ⟨i.val, i.isLt.trans hp⟩
    ∃ P : MvPolynomial (Fin (4*(u+1)+4*(u+1)+1)) F,
      P.totalDegree ≤ 6*(4*(u+1)*(H.card-1))+1 ∧
      (cubeCircuit H hH (u+1) lit pol).ValidProof P ∧
      ∀ i, (cubeBlockProjection tag).pullback i P =
        cubeBlockPolynomial H (cubeTailCode e haa) (answers i) := by
  obtain ⟨a, hinput, hzero, hsat⟩ := frontierNativeCubeCNF_complete e hp haa c hW answers haccept
  exact cubeCircuit_honest_of_assignment hH e hp haa hW hfield _ _ answers a hinput hzero hsat

end PCP.HarshaSudan
