import PCP.HarshaSudan.AroraSafra.Arithmetization
import PCP.HarshaSudan.AroraSafra.FrontierTseitinCNF

namespace PCP.HarshaSudan.AroraSafra

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL


open DHK.ReedMuller.LDE in
/-- The honest cube proof for a Frontier circuit uses the native Tseitin clauses. -/
theorem exists_cubeCircuit_block_harith_honest_frontier
    {F : Type} [Field F] [Fintype F] [DecidableEq F] {u p aa : ℕ} [NeZero (p * aa)]
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (s : ℕ) (hs : c.size ≤ s)
    (H : Finset F) (hH : H.Nonempty) (tagAll : Fin (p + 1) ↪ H)
    (code : Fin aa ↪ Cube.Addr H u)
    (hgrid : tseitinBound (p * aa) s ≤ H.card ^ u)
    (hfield : (u + 1) * (H.card - 1) < Fintype.card F) :
    let tag : Fin p → H := fun i => tagAll i.castSucc
    ∃ (lit : Fin 3 → Cube.Addr H (u + 1) → Cube.Addr H (u + 1))
      (polB : Fin 3 → Cube.Addr H (u + 1) → Bool),
      (∀ P : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F,
        (cubeCircuit H hH (u + 1) lit (fun j c => polVal (polB j c))).ValidProof P →
        c.eval interpretation (answerFlatten p aa fun i b =>
          boolOf (MvPolynomial.eval (blockBitLoc code b)
            ((cubeBlockProjection tag).pullback i P))) 0 = true) ∧
      ∀ answers : Fin p → Answer aa,
        c.eval interpretation (answerFlatten p aa answers) 0 = true →
        ∃ P : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F,
          P.totalDegree ≤ 6 * (4 * (u + 1) * (H.card - 1)) + 1 ∧
          (cubeCircuit H hH (u + 1) lit
            (fun j c => polVal (polB j c))).ValidProof P ∧
          ∀ i, (cubeBlockProjection tag).pullback i P =
            cubeBlockPolynomial H code (answers i) := by
  obtain ⟨W, Φ, hne, inp, hW, hκ, hinp, hsound, hcomplete⟩ :=
    exists_threeCNF_of_frontierCircuit c s hs
  exact exists_cubeCircuit_block_harith_honest_of_threeCNF
    (fun x => c.eval interpretation x 0) Φ inp hinp hsound hcomplete H hH tagAll code
    (hW.trans hgrid) (hκ.trans hgrid) hfield

end PCP.HarshaSudan.AroraSafra
