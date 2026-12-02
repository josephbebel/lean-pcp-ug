import PCP.HarshaSudan.AroraSudan.CubeSchedule
import PCP.HarshaSudan.AroraSafra.FrontierTseitin

namespace PCP.HarshaSudan.AroraSudan

open AroraSafra DHK.ReedMuller.LDE
open Cslib.Circuits.Boolean

/-- The cube schedule realizes the native Frontier gate bound using CSLib's Tseitin clauses. -/
theorem exists_cubeCircuit_block_harith_honest_frontier_of_schedule
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p aa z M c s : ℕ} [NeZero (p * aa)]
    (hMdef : Nat.clog 2 (aa + 2) = M)
    (hcdef : Nat.clog 2 M = c)
    (hM4 : 4 ≤ M) (hsq : c ^ 2 ≤ M) (hpM : p ≤ M)
    (hkF : 2 ^ (c + 1) ≤ Fintype.card F)
    (hseedField : (((z + 6) * (M / c) + 1) * (2 ^ (c + 1) - 1)) <
      Fintype.card F)
    (circuit : Cslib.Circuits.Circuit signature (p * aa) 1)
    (hs : circuit.size ≤ s)
    (hsPoly : s ≤ (aa + 2) ^ z) :
    let u := (z + 6) * (M / c)
    let mv := u + 1
    ∃ (H : Finset F) (hH : H.Nonempty)
      (tag : Fin p ↪ H) (code : Fin aa ↪ Cube.Addr H u)
      (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
      (polB : Fin 3 → Cube.Addr H mv → Bool),
      H.card = 2 ^ (c + 1) ∧
      (∀ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F,
        (cubeCircuit H hH mv lit (fun j x => polVal (polB j x))).ValidProof P →
        circuit.eval interpretation (answerFlatten p aa fun i b =>
          boolOf (MvPolynomial.eval (blockBitLoc code b)
            ((cubeBlockProjection tag).pullback i P))) 0 = true) ∧
      ∀ answers : Fin p → Answer aa,
        circuit.eval interpretation (answerFlatten p aa answers) 0 = true →
        ∃ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) F,
          P.totalDegree ≤ 6 * (4 * mv * (H.card - 1)) + 1 ∧
          (cubeCircuit H hH mv lit
            (fun j x => polVal (polB j x))).ValidProof P ∧
          ∀ i, (cubeBlockProjection tag).pullback i P =
            cubeBlockPolynomial H code (answers i) := by
  dsimp only
  let k := 2 ^ (c + 1)
  let u := (z + 6) * (M / c)
  obtain ⟨htag, hcode, hgridPoly⟩ :=
    cubeCapacity_schedule p aa z M c (by
      rw [← hMdef]
      exact Nat.le_pow_clog (b := 2) (by norm_num) _) hcdef hM4 hsq hpM
  obtain ⟨H, hH, hHcard, ⟨tagAll⟩, ⟨code⟩⟩ :=
    exists_cubeCarrier (F := F) k u (p + 1) aa
      (by positivity) (by simpa only [k] using hkF) htag hcode
  let tag : Fin p ↪ H :=
    { toFun := fun i => tagAll i.castSucc
      inj' := by
        intro i j hij
        exact Fin.castSucc_injective p (tagAll.injective hij) }
  have htagFun : (tag : Fin p → H) = fun i => tagAll i.castSucc := rfl
  have hgrid : tseitinBound (p * aa) s ≤ H.card ^ u := by
    calc
      tseitinBound (p * aa) s ≤ tseitinBound (p * aa) ((aa + 2) ^ z) := by
        unfold tseitinBound
        omega
      _ ≤ k ^ u := hgridPoly
      _ = H.card ^ u := by rw [hHcard]
  have hfield : (u + 1) * (H.card - 1) < Fintype.card F := by
    simpa only [u, k, hHcard] using hseedField
  obtain ⟨lit, polB, harith, honest⟩ :=
    exists_cubeCircuit_block_harith_honest_frontier circuit s hs H hH tagAll code hgrid hfield
  exact ⟨H, hH, tag, code, lit, polB, hHcard, by
    simpa only [u, htagFun] using harith, by
    simpa only [u, htagFun] using honest⟩

end PCP.HarshaSudan.AroraSudan
