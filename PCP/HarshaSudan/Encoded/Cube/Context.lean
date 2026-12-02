import PCP.HarshaSudan.Encoded.Cube.Coefficients
import PCP.HarshaSudan.Encoded.Cube.Schedule
import PCP.HarshaSudan.Encoded.Cube.FrontierDecision

/-!
# The cube decision from a precomputed context

The five-query cube verifier (the verifier `V₂` of Arora–Safra's Theorem 3.5) accepts when the
origin answer (slot `3`) is `0` and the graph answer (slot `4`) equals
`∏_{j<3} χ̂_j · (ŝ_j - a_j)`, where `a_0, a_1, a_2` are the three assignment answers and `χ̂_j`,
`ŝ_j` are values of the two arithmetization extensions. `cubeDecisionContextProgram` computes the
six extension values from the query packet before any answer is read, and
`primeCubeDecisionProgram` evaluates the decision from that context and the answers.
`cubeDecisionContextProgram_factor` shows that the two together compute `cubeDecisionProgram`, on
all inputs, including malformed modulus and answer words.
-/

namespace PCP.HarshaSudan
open AroraSafra
open UniqueGames.DKKMS

/-- The context of the cube decision: the field ruler of the packet, paired with the three values
`χ̂_j` and the three values `ŝ_j` computed by `cubeExtensionProgram`. -/
noncomputable def cubeDecisionContextProgram (packet : List Bool) : List Bool :=
  wirePair (wirePairPrefix (wirePairSuffix packet))
    (wirePair (List.ofFn (fun j : Fin 3 => cubeExtensionProgram true j packet)).flatten
      (List.ofFn (fun j : Fin 3 => cubeExtensionProgram false j packet)).flatten)

attribute [local irreducible] cubeExtensionProgram

open Cslib.Circuits Cslib.Circuits.Boolean AroraSafra in
theorem frontierNativeCubeCNF_sat_iff {F : Type} {H : Finset F} {k u p aa : ℕ}
    [NeZero (p * aa)] (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (hcl : (frontierCircuitCNF c).length ≤ k ^ (u + 1))
    (a : Cube.Addr H (u + 1) → Bool) :
    let formula := frontierCircuitThreeCNF c
    let clause (y : Cube.Addr H (u + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val
    let loc := cubeWireLocation e hp haa hW
    (Cube.cubeCNF H (u + 1) (fun j y => loc (formula.lit j (clause y)))
      (fun j y => formula.pol j (clause y))).Sat a ↔
      formula.Sat (fun w => a (loc w)) := by
  dsimp only
  constructor
  · intro h cl
    change Fin (frontierCircuitCNF c).length at cl
    let r : Fin (k ^ (u + 1)) := ⟨cl.val, cl.isLt.trans_le hcl⟩
    let y := (cubeRankEquiv e (u + 1)).symm r
    have hy : frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val = cl := by
      simp only [y, Equiv.apply_symm_apply]
      exact Fin.ext (Nat.mod_eq_of_lt cl.isLt)
    simpa only [Cube.cubeCNF, hy] using h y
  · intro h y
    exact h (frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val)

open Cslib.Circuits.Boolean in
theorem frontierNativeCubeCNF_complete {F : Type} {H : Finset F} {k u p aa : ℕ}
    [NeZero (p * aa)] (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (answers : Fin p → Answer aa) (haccept : c.eval interpretation (answerFlatten p aa answers) 0 = true) :
    let formula := frontierCircuitThreeCNF c
    let clause (y : Cube.Addr H (u + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val
    let loc := cubeWireLocation e hp haa hW
    let tag : Fin p → H := fun i => e ⟨i.val, i.isLt.trans hp⟩
    ∃ a : Cube.Addr H (u + 1) → Bool,
      (∀ i b, a (blockInputAddr tag (cubeTailCode e haa) i b) = answers i b) ∧
      (∀ x, (¬ ∃ w, loc w = x) → a x = false) ∧
      (Cube.cubeCNF H (u + 1) (fun j y => loc (formula.lit j (clause y)))
        (fun j y => formula.pol j (clause y))).Sat a := by
  classical
  dsimp only
  obtain ⟨beta, hinput, hsat⟩ := (frontierCircuitThreeCNF_correct c).2 _ haccept
  let loc := cubeWireLocation e hp haa hW
  let a := Function.extend loc beta (fun _ => false)
  have ha := (cubeWireLocation_injective e hp haa hW).extend_apply beta (fun _ => false)
  refine ⟨a, ?_, fun x hx => Function.extend_apply' beta (fun _ => false) x hx, ?_⟩
  · intro i b
    have hl := cubeWireLocation_input e hp haa hW (Nat.le_add_right _ _) i b
    rw [← hl]
    exact (ha _).trans ((hinput _).trans (answerFlatten_apply p aa answers i b))
  · intro y
    obtain ⟨j, hj⟩ := hsat (frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val)
    refine ⟨j, ?_⟩
    exact (ha _).trans hj

open Cslib.Circuits.Boolean in
theorem frontierNativeCubeCircuit_accepts {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {H : Finset F} {k u p aa : ℕ} [NeZero (p * aa)]
    (hH : H.Nonempty) (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (hcl : (frontierCircuitCNF c).length ≤ k ^ (u + 1))
    (P : MvPolynomial (Fin (4 * (u + 1) + 4 * (u + 1) + 1)) F) :
    let formula := frontierCircuitThreeCNF c
    let clause (y : Cube.Addr H (u + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val
    let lit := fun j y => cubeWireLocation e hp haa hW (formula.lit j (clause y))
    let pol := fun j y => formula.pol j (clause y)
    let tag : Fin p → H := fun i => e ⟨i.val, i.isLt.trans hp⟩
    (cubeCircuit H hH (u + 1) lit (fun j y => polVal (pol j y))).ValidProof P →
      c.eval interpretation (answerFlatten p aa (fun i b => boolOf
        (MvPolynomial.eval (blockBitLoc (cubeTailCode e haa) b)
          ((cubeBlockProjection tag).pullback i P)))) 0 = true := by
  classical
  dsimp only
  intro hP
  let a : Cube.Addr H (u + 1) → Bool := fun w => boolOf (MvPolynomial.eval (padVarLoc (u + 1) w) P)
  have hsat := (frontierNativeCubeCNF_sat_iff e hp haa c hW hcl a).mp (by
    intro y
    obtain ⟨j, hj⟩ := (cubeCircuit H hH (u + 1) _ _).satisfies_of_validProof P hP y
    refine ⟨j, ?_⟩
    simpa [cubeCircuit, Cube.cubeCNF, a] using congrArg boolOf hj)
  have hs := (frontierCircuitThreeCNF_correct c).1 _ hsat
  convert hs using 2
  funext z
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [answerFlatten_apply, (cubeBlockProjection _).eval_pullback, ← cubeBlockProjection_bitLoc]
  have hl := cubeWireLocation_input e hp haa hW (Nat.le_add_right _ _) i b
  exact congrArg a hl.symm

open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierNativeCubeContext_primeCube {q k u p aa : ℕ} [Fact q.Prime]
    [NeZero (p * aa)] (hcap : k ≤ q) (qword : List Bool) (hq : qword.length = q)
    (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (cap : List Bool) (hsize : k ^ (4 * (u + 1)) ≤ cap.length)
    (x : Fin (4 * (u + 1)) → ZMod q) :
    let grid := primeCubeGrid q k hcap
    let e := primeCubeGridEquiv q k hcap
    let clause (y : Cube.Addr grid (u + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val
    let lit := fun j y => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause y))
    let pol := fun j y => polVal ((frontierCircuitThreeCNF c).pol j (clause y))
    frontierCubeContext (wirePair (wirePair (List.replicate p false) (List.replicate aa false))
      (wirePair qword (wirePair (List.replicate k false)
        (wirePair (List.replicate (u + 1) false)
          (wirePair cap (wirePair (frontierCircuitBits (p * aa, c.code)) (primeVectorBits x)))))))
      frontierNativeCubeLiteral =
      wirePair qword (wirePair
        (primeVectorBits (fun j : Fin 3 => MvPolynomial.eval x (Cube.chiHat grid (u + 1) lit j)))
        (primeVectorBits (fun j : Fin 3 => MvPolynomial.eval x (Cube.sHat grid (u + 1) pol j)))) := by
  simp only [frontierCubeContext, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierNativeCubeExtension_primeCube hcap qword hq hp haa c hW cap hsize,
    ite_true, Bool.false_eq_true, ite_false]
  simp only [primeVectorBits, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rfl

open UniqueGames.DKKMS in
theorem frontierCubeContext_eq_program (packet : List Bool) :
    frontierCubeContext packet = cubeDecisionContextProgram packet := by
  simp only [frontierCubeContext, cubeDecisionContextProgram, frontierCubeExtension_eq_program,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

open scoped BigOperators in
theorem frontierPrimeCubeDecision_vectors {q : ℕ} [Fact q.Prime]
    (qword : List Bool) (hq : qword.length = q) (chi pol : Fin 3 → ZMod q)
    (answers : Fin 5 → ZMod q) :
    frontierPrimeCubeDecision (wirePair
      (wirePair qword (wirePair (primeVectorBits chi) (primeVectorBits pol)))
      (primeVectorBits answers)) = true ↔
      answers 3 = 0 ∧ answers 4 = ∏ j, chi j * (pol j - answers (Fin.castAdd 2 j)) := by
  let context := wirePair qword (wirePair (primeVectorBits chi) (primeVectorBits pol))
  let factor (j : Fin 3) := chi j * (pol j - answers (Fin.castAdd 2 j))
  have hf (j : Fin 3) :
      frontierPrimeCubeDecisionFactorValue j context (primeVectorBits answers) = (factor j).val := by
    simp only [frontierPrimeCubeDecisionFactorValue, context, wirePairPrefix_wirePair,
      wirePairSuffix_wirePair, hq, frontierPrimeCoordinateValue_eq]
    have ha := primeCoordinateValue_encode answers (Fin.castAdd 2 j)
    change primeCoordinateValue q (primeVectorBits answers) j.val = _ at ha
    rw [ha, primeCoordinateValue_encode, primeCoordinateValue_encode,
      primeRingValue_zmod .sub, primeRingValue_zmod .mul]
    rfl
  have hp : (frontierPrimeCubeDecisionFactorValue 0 context (primeVectorBits answers) *
      frontierPrimeCubeDecisionFactorValue 1 context (primeVectorBits answers) *
      frontierPrimeCubeDecisionFactorValue 2 context (primeVectorBits answers)) % max 2 q =
      (∏ j, factor j).val := by
    rw [Fin.prod_univ_three, hf, hf, hf, max_eq_right (Fact.out : q.Prime).two_le]
    simp only [ZMod.val_mul, Nat.mul_mod, Nat.mod_mod]
  change frontierPrimeCubeDecision (wirePair context (primeVectorBits answers)) = true ↔ _
  have hcontext : (wirePairPrefix context).length = q := by
    simp only [context, wirePairPrefix_wirePair, hq]
  simp only [frontierPrimeCubeDecision, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hcontext, hp,
    frontierPrimeCoordinateValue_eq, decide_eq_true_eq]
  have h3 : primeCoordinateValue q (primeVectorBits answers) 3 = (answers 3).val :=
    primeCoordinateValue_encode answers 3
  have h4 : primeCoordinateValue q (primeVectorBits answers) 4 = (answers 4).val :=
    primeCoordinateValue_encode answers 4
  rw [h3, h4, ZMod.val_eq_zero, (ZMod.val_injective q).eq_iff]

open BinaryPolynomial Cslib.Circuits Cslib.Circuits.Boolean in
theorem frontierNativeCubeDecision_primeCube {q k u p aa : ℕ} [Fact q.Prime]
    [NeZero (p * aa)] (hcap : k ≤ q) (qword : List Bool) (hq : qword.length = q)
    (hp : p < k) (haa : aa ≤ k ^ u)
    (c : Cslib.Circuits.Circuit signature (p * aa) 1) (hW : p * aa + c.code.1.length ≤ k ^ u)
    (cap : List Bool) (hsize : k ^ (4 * (u + 1)) ≤ cap.length)
    (hgrid : (primeCubeGrid q k hcap).Nonempty)
    (x : Fin (4 * (u + 1)) → ZMod q) (answers : Fin 5 → ZMod q) :
    let grid := primeCubeGrid q k hcap
    let e := primeCubeGridEquiv q k hcap
    let clause (y : Cube.Addr grid (u + 1)) :=
      frontierCircuitCNFClauseAtRank c (cubeRankEquiv e (u + 1) y).val
    let lit := fun j y => cubeWireLocation e hp haa hW ((frontierCircuitThreeCNF c).lit j (clause y))
    let pol := fun j y => polVal ((frontierCircuitThreeCNF c).pol j (clause y))
    let packet := wirePair (wirePair (List.replicate p false) (List.replicate aa false))
      (wirePair qword (wirePair (List.replicate k false)
        (wirePair (List.replicate (u + 1) false)
          (wirePair cap (wirePair (frontierCircuitBits (p * aa, c.code)) (primeVectorBits x))))))
    frontierPrimeCubeDecision (wirePair (frontierCubeContext packet frontierNativeCubeLiteral)
      (primeVectorBits answers)) = true ↔
      (cubeCircuit grid hgrid (u + 1) lit pol).acceptTuple x answers := by
  dsimp only
  rw [frontierNativeCubeContext_primeCube hcap qword hq hp haa c hW cap hsize x,
    frontierPrimeCubeDecision_vectors qword hq]
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem cubeDecisionContextProgram_computableInPolyTime :
    ComputableInPolyTime cubeDecisionContextProgram encBits encBits :=
  frontierCubeContext_computableInPolyTime.of_enc_eq fun packet =>
    congrArg encBits (frontierCubeContext_eq_program packet).symm


theorem cubeDecisionContextProgram_length (packet : List Bool) :
    (cubeDecisionContextProgram packet).length =
      2*(wirePairPrefix (wirePairSuffix packet)).length+9*Nat.clog 2 (max 2 (wirePairPrefix (wirePairSuffix packet)).length)+4 := by
  simp [cubeDecisionContextProgram, wirePair_length, cubeExtensionProgram_length]
  omega

theorem cubeDecisionContextProgram_coordinate (packet : List Bool) (chi : Bool) (j : Fin 3) :
    primeCoordinateValue (wirePairPrefix (wirePairSuffix packet)).length
      (if chi then wirePairPrefix (wirePairSuffix (cubeDecisionContextProgram packet))
        else wirePairSuffix (wirePairSuffix (cubeDecisionContextProgram packet))) j.val =
      primeDecodeValue (wirePairPrefix (wirePairSuffix packet)).length (cubeExtensionProgram chi j packet) := by
  have hblock := BinaryPolynomial.take_drop_flatten_of_length
    (Nat.clog 2 (max 2 (wirePairPrefix (wirePairSuffix packet)).length))
    (List.ofFn (fun i : Fin 3 => cubeExtensionProgram chi i packet))
    (by intro b hb; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
        simp only [cubeExtensionProgram_length]) j.val
    (by simpa only [List.length_ofFn] using j.isLt)
  simp only [List.getElem_ofFn] at hblock
  cases chi <;> simp only [cubeDecisionContextProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    Bool.false_eq_true,↓reduceIte,primeCoordinateValue,hblock]

/-- The factor `χ̂_j · (ŝ_j - a_j)` in `ZMod q`, read from the context and the `j`-th answer. -/
def primeCubeDecisionFactorValue (j : Fin 3) (context answers : List Bool) : ℕ :=
  let q := (wirePairPrefix context).length
  let chi := primeCoordinateValue q (wirePairPrefix (wirePairSuffix context)) j.val
  let pol := primeCoordinateValue q (wirePairSuffix (wirePairSuffix context)) j.val
  primeRingValue .mul q chi (primeRingValue .sub q pol (primeCoordinateValue q answers j.val))


/-- The cube decision on `wirePair context answers`: `[true]` when answer `3` is `0` and answer `4`
equals the product of the three factors `primeCubeDecisionFactorValue`, and `[false]` otherwise. -/
def primeCubeDecisionProgram (bits : List Bool) : List Bool :=
  let context := wirePairPrefix bits
  let answers := wirePairSuffix bits
  let q := (wirePairPrefix context).length
  let prod := (primeCubeDecisionFactorValue 0 context answers * primeCubeDecisionFactorValue 1 context answers *
    primeCubeDecisionFactorValue 2 context answers)%(max 2 q)
  if primeCoordinateValue q answers 3=0 ∧ primeCoordinateValue q answers 4=prod then [true] else [false]

open UniqueGames.DKKMS in
theorem frontierPrimeCubeDecision_eq_program (a : List Bool) :
    (if frontierPrimeCubeDecision a then [true] else [false]) = primeCubeDecisionProgram a := by
  simp only [frontierPrimeCubeDecision, primeCubeDecisionProgram, frontierPrimeCubeDecisionFactorValue,
      primeCubeDecisionFactorValue,
      frontierPrimeCoordinateValue_eq, decide_eq_true_eq] <;> rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primeCubeDecisionProgram_computableInPolyTime :
    ComputableInPolyTime primeCubeDecisionProgram encBits encBits := by
  have h := ComputableInPolyTime.ite' (frontierPrimeCubeDecision_computableInPolyTime)
    (const (encOut := encBits) [true]) (const [false])
  exact h.of_enc_eq fun a => congrArg encBits (frontierPrimeCubeDecision_eq_program a).symm


end PCP.HarshaSudan
