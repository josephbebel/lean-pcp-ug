import ForMathlib.Complexity.FiniteEnumeration
import Hardness.ThreeLin.FoldedEnumeration.SlotTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin

/-!
# Frontier writer for the folded Håstad equation list

For a fixed repetition count and noise denominator, the gadget tables
are finite. The writer reads selected-alphabet constraint graphs,
enumerates the slot tuples in order, and emits the raw 3LIN encoding.
-/

namespace Hardness.ThreeLin.FoldedEnumeration

open Cslib.PCP Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

noncomputable section

local notation "𝔸" => SelectedAlphabet

def encEquation : RawEq ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encBool))

/-- Projection decoding reads only the lowest `n` radix digits. -/
theorem decodeP_mod (n a : ℕ) : decodeP n (a % Cp ^ n) = decodeP n a := by
  funext i
  unfold decodeP
  congr 1
  apply Fin.ext
  let j := n - 1 - i.val
  change (a % Cp ^ n) / Cp ^ j % Cp = a / Cp ^ j % Cp
  have hdiv : Cp ^ j * Cp ∣ Cp ^ n := by
    rw [← pow_succ]
    exact pow_dvd_pow _ (by dsimp [j]; omega)
  rw [← Nat.mod_mul_right_div_self (a % Cp ^ n) (Cp ^ j) Cp,
    Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mul_right_div_self]

/-- Precompute the local variables and signs for a bounded projection index. -/
def templateBlock (n R : ℕ) (code : Fin (Cp ^ n)) : List RawEq :=
  leafEquations n R (0, 0, code.val)

/-- Number a local equation at the two accumulated question indices. -/
def offsetEquation (n : ℕ) (st : St) (e : RawEq) : RawEq :=
  (st.2.1 * (2 * CB n) + e.1, st.1 * (2 * CA n) + e.2.1,
    st.2.1 * (2 * CB n) + e.2.2.1, e.2.2.2)

theorem offsetEquation_computableInPolyTime (n : ℕ) :
    ComputableInPolyTime (fun p : St × RawEq => offsetEquation n p.1 p.2)
      (encPair encState encEquation) encEquation := by
  have hstate := fst encState encEquation
  have hst := (snd encUnary (encPair encUnary encUnary)).comp hstate
  have hL := unary_mul' ((fst encUnary (encPair encUnary encUnary)).comp hstate) (const (2 * CA n))
  have hR := unary_mul' ((fst encUnary encUnary).comp hst) (const (2 * CB n))
  have hEq := snd encState encEquation
  have hEq2 := (snd encUnary (encPair encUnary (encPair encUnary encBool))).comp hEq
  have hEq3 := (snd encUnary (encPair encUnary encBool)).comp hEq2
  exact (unary_add' hR ((fst encUnary (encPair encUnary (encPair encUnary encBool))).comp hEq)).prod
    ((unary_add' hL ((fst encUnary (encPair encUnary encBool)).comp hEq2)).prod
      ((unary_add' hR ((fst encUnary encBool).comp hEq3)).prod ((snd encUnary encBool).comp hEq3)))

theorem offsetEquation_eq (n R : ℕ) (st : St) (g : Gad n R) :
    offsetEquation n st (eqSem n R (0, 0, st.2.2 % Cp ^ n) g) = eqSem n R st g := by
  simp only [offsetEquation, eqSem, iR, iL, decodeP_mod, Nat.zero_mul, Nat.zero_add,
    Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]

/-- Emit the equations at one leaf of the slot enumeration. -/
def writeLeaf (n R : ℕ) (st : St) : List Bool :=
  RawThreeLin.encode ((templateBlock n R ⟨st.2.2 % Cp ^ n, Nat.mod_lt _ (pow_pos Cp_pos _)⟩).map
    (offsetEquation n st))

theorem writeLeaf_eq (n R : ℕ) (st : St) :
    writeLeaf n R st = (leafEquations n R st).encode := by
  simp only [writeLeaf, templateBlock, leafEquations, List.map_ofFn]
  congr 2
  funext i
  exact offsetEquation_eq n R st _

theorem writeLeaf_computableInPolyTime (n R : ℕ) :
    ComputableInPolyTime (writeLeaf n R) encState encBits := by
  let encCode := encFinite (Fin (Cp ^ n))
  have hcode := (snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))
  have hbounded := (unary_finMod (pow_pos Cp_pos n) encCode).comp hcode
  have htemplates := (of_finite (templateBlock n R) (encIn := encCode)
    (encOut := encList encEquation)).comp hbounded
  have h := RawThreeLin.encode_computableInPolyTime.comp
    (mapWithInput (f := offsetEquation n) htemplates (offsetEquation_computableInPolyTime n))
  refine h.of_enc_eq fun st => ?_
  simp only [writeLeaf, Function.comp_def]

/-- The raw equation bit string computed from the constraint graph table. -/
def writeGraphTable (n R : ℕ) (T : GraphTable) : List Bool :=
  ForMathlib.enumerateAfterSteps (List.range (2 * T.2.length + 1))
    (tableStep T) (writeLeaf n R) n (0, 0, 0)

attribute [local irreducible] writeLeaf tableStep loopSem leafEquations RawThreeLin.encode

theorem writeGraphTable_computableInPolyTime (n R : ℕ) :
    ComputableInPolyTime (writeGraphTable n R) encGraphTable encBits := by
  have hcount := (length_list encEdgeRow).comp (snd encUnary (encList encEdgeRow))
  have hslots : ComputableInPolyTime (fun T : GraphTable => List.range (2 * T.2.length + 1))
      encGraphTable (encList encUnary) :=
    range.comp (unary_add' (unary_mul' (const 2) hcount) (const 1))
  have hstart : ComputableInPolyTime (fun T => (T, (0, 0, 0)))
      encGraphTable (encPair encGraphTable encState) := id'.prod (const (0, 0, 0))
  rw [show writeGraphTable n R = fun T => ForMathlib.enumerateAfterSteps
    (List.range (2 * T.2.length + 1)) (tableStep T) (writeLeaf n R) n (0, 0, 0) from rfl]
  exact (ForMathlib.enumerateAfterSteps_computableInPolyTime
    (step := tableStep) (emit := fun _ => writeLeaf n R) hslots
    tableStep_computableInPolyTime ((writeLeaf_computableInPolyTime n R).comp
      (snd encGraphTable encState)) n).comp hstart

/-- The certified writer emits the existing exact equation list in the same order. -/
theorem writeGraphTable_eq_rawJ {vertices edges : ℕ}
    (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) (n R : ℕ) :
    writeGraphTable n R (graphTable G) = (rawJ G n R).encode := by
  suffices h : ∀ k st,
    ForMathlib.enumerateAfterSteps (List.range (2 * edges + 1))
      (tableStep (graphTable G)) (writeLeaf n R) k st = (loopSem G n R k st).encode by
    simpa only [writeGraphTable, rawJ, graphTable, List.length_ofFn] using h n (0, 0, 0)
  intro k st
  induction k generalizing st with
  | zero =>
    simp only [ForMathlib.enumerateAfterSteps, loopSem]
    exact writeLeaf_eq n R st
  | succ k ih =>
    rw [ForMathlib.enumerateAfterSteps, loopSem_succ]
    simp only [RawThreeLin.encode, RawThreeLin.toNats, RawThreeLin.encNats, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i hi
    rw [tableStep_graphTable G st i (List.mem_range.mp hi)]
    simpa only [RawThreeLin.encode, RawThreeLin.toNats, RawThreeLin.encNats, List.flatMap_assoc]
      using ih (stepSl G st (slotOfNat G i))

end

end Hardness.ThreeLin.FoldedEnumeration
