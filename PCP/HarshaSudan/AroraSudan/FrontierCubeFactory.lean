import PCP.HarshaSudan.AroraSudan.CubeFeasibility
import PCP.HarshaSudan.AroraSudan.CubeDecisionCertificate

namespace PCP.HarshaSudan.AroraSudan

open AroraSafra DHK.ReedMuller.LDE
open Cslib.Circuits.Boolean

/-- A common prime field and grid suffice for every bounded Frontier circuit at this scale. -/
theorem exists_primeField_frontier_cube_factory_with_resources
    {p aa z M c c₀ c₁ : ℕ} [NeZero (p * aa)]
    (hAaM : aa + 2 ≤ 2 ^ M)
    (hcdef : Nat.clog 2 M = c)
    (hM4 : 4 ≤ M) (hsq : c ^ 2 ≤ M) (hpM : p ≤ M)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ)
    (ht : (1 : ℝ) / 2 ^ t ≤
      (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2 / 2) :
    let u := (z + 6) * (M / c)
    let mv := u + 1
    let k := 2 ^ (c + 1)
    let d := 6 * (4 * mv * (k - 1)) + 1
    let E := errorDegree (4 * mv * (k - 1)) d k
    let Ceps := 1 + Nat.clog 2
      (⌈(42 + 16 * Real.exp 2) /
        (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ (c₁ + 4)⌉₊ + 1)
    let Cbase := Nat.clog 2 (p + c₀ + 3000 * (z + 8) + 10)
    let A := Ceps + (c₁ + 2) * (Cbase + 3)
    let B := 3 * (c₁ + 2)
    ∃ (q : ℕ) (hq : q.Prime),
      haveI := Fact.mk hq
      Fintype.card (ZMod q) = q ∧
      Nat.clog 2 q ≤ A + B * c ∧
      (8 * mv + 1) * Nat.clog 2 q ≤
        (8 * (z + 6) + 9) * (A + B) * M ∧
      d * Nat.clog 2 q ≤ 100 * (z + 7) * (A + B) * M ^ 3 ∧
      SideConditions (ZMod q) p (3 + 2) (4 * mv + 4 * mv + 1)
        d c₀ c₁ E t (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ∧
      ∃ (H : Finset (ZMod q)) (hH : H.Nonempty)
        (tagAll : Fin (p + 1) ↪ H) (code : Fin aa ↪ Cube.Addr H u),
        H.card = k ∧
        ∀ (g : Answer (p * aa) → Bool) (s : ℕ),
          (∃ circuit : Cslib.Circuits.Circuit signature (p * aa) 1,
            circuit.size ≤ s ∧ ∀ x, circuit.eval interpretation x 0 = g x) →
          s ≤ (aa + 2) ^ z →
          let tag : Fin p → H := fun i => tagAll i.castSucc
          ∃ (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
            (polB : Fin 3 → Cube.Addr H mv → Bool),
            (∀ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) (ZMod q),
                (cubeCircuit H hH mv lit (fun j x => polVal (polB j x))).ValidProof P →
                g (answerFlatten p aa fun i b =>
                  boolOf (MvPolynomial.eval (blockBitLoc code b)
                    ((cubeBlockProjection tag).pullback i P))) = true) ∧
            ∀ answers : Fin p → Answer aa,
              g (answerFlatten p aa answers) = true →
              ∃ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) (ZMod q),
                P.totalDegree ≤ d ∧
                (cubeCircuit H hH mv lit
                  (fun j x => polVal (polB j x))).ValidProof P ∧
                ∀ i, (cubeBlockProjection tag).pullback i P =
                  cubeBlockPolynomial H code (answers i) := by
  apply exists_primeField_cube_factory_of_certificate _ _ hAaM hcdef hM4 hsq hpM ε hε hε1 t ht
  intro g s
  rintro ⟨circuit, hsize, heval⟩
  rw [← funext heval]
  exact exists_threeCNF_of_frontierCircuit circuit s hsize

end PCP.HarshaSudan.AroraSudan
