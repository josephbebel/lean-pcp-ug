import PCP.BGHSV04.Fanout.StructuredFull
import PCP.BGHSV04.Verifier.ProximityView
import PCP.BGHSV04.Verifier.LinePolynomial

/-!
# Reading the circuit input back from the layer-zero assignment

Remark 6.7 of the paper extracts the satisfying assignment of the original circuit from the third
bit (the first outgoing bit) of the layer-zero assignment `A₀` at the input nodes. For the full
construction (route dimension at least `5`), `fullAssignmentTable_zero_outgoing` gives the
outgoing packet value at coordinate `2` of every layer-zero vertex; this file specializes it to the
unique input node of each variable (`OneInputNodePerVar`) and transports it to the `m = 1` block
carrier and to the low-degree extension of `A₀` (Remark 6.12). The main result,
`twoIndexInput_proximityInputAgreement`, is the input-agreement clause of
`structuredProximityAccepts` for the honest proof.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical

open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- At the input node of variable `i`, coordinate `2` of the layer-zero assignment table of the
full construction is the value `σ i`. -/
lemma fullAssignmentTableBlock_var_outgoing
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (i : Fin nVars) :
    fullAssignmentTableBlock C σ hN edge ⟨0, by omega⟩
        (fullWordToBlock C
          (boolWordToZMod2
            (powerNodeWordEquiv C
              (Sum.inl (expandedEquiv C
                (Sum.inl (OneInputNodePerVar.varNode hNF i))))))) 2 =
      boolToZMod2 (σ i) := by
  rw [fullAssignmentTableBlock, fullBlockToWord_fullWordToBlock C]
  have hread := fullAssignmentTable_zero_outgoing C σ hN edge hdisj hsource hzeroSource
    (powerNodeWordEquiv C
      (Sum.inl (expandedEquiv C
        (Sum.inl (OneInputNodePerVar.varNode hNF i))))) false
  have hpacket :
      fullPacketValue C σ
          (powerNodeWordEquiv C
            (Sum.inl (expandedEquiv C
              (Sum.inl (OneInputNodePerVar.varNode hNF i))))) =
        σ i := by
    rw [fullPacketValue]
    simp only [Equiv.symm_apply_apply]
    rw [fanoutCircuit_eval_node C σ
      (expandedEquiv C (Sum.inl (OneInputNodePerVar.varNode hNF i)))]
    simp only [Equiv.symm_apply_apply]
    exact Circuit.eval_var_general (C := C)
      (OneInputNodePerVar.varNode_spec hNF i)
  rw [hpacket] at hread
  simpa only [Bool.false_eq_true, ↓reduceIte] using hread

/-- The vertex of variable `i`: its unique input node, transported through the expanded-node and
power-word carriers. -/
def twoIndexInputNode
    (hNF : OneInputNodePerVar C) (i : Fin nVars) : PowerNode C :=
  Sum.inl (expandedEquiv C (Sum.inl (OneInputNodePerVar.varNode hNF i)))

/-- The layer-zero vertex of variable `i` as an `m = 1` block of `RouteDimension C` bits. -/
def twoIndexInputBlock
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    Fin (1 * RouteDimension C) → ZMod 2 :=
  fullWordToBlock C
    (boolWordToZMod2
      (powerNodeWordEquiv C (twoIndexInputNode C hNF i)))

/-- The point of `F¹` (in the subspace `H` spanned by the first `RouteDimension C` basis vectors)
at which the PCPP verifier reads variable `i`: the image of `twoIndexInputBlock` under
`structuredBinaryBlockEmbedding`. -/
def twoIndexInputLocation
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) : Fin 1 → F :=
  structuredBinaryBlockEmbedding basis hh (twoIndexInputBlock C hNF i)

lemma twoIndexInputLocation_injective
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C) :
    Function.Injective (twoIndexInputLocation C basis hh hNF) := by
  intro i j hij
  have hblock : twoIndexInputBlock C hNF i = twoIndexInputBlock C hNF j := by
    apply (structuredBinaryBlockEmbedding_injective basis hh (m := 1))
    simpa [twoIndexInputLocation] using hij
  have hwords := congrArg (fullBlockToWord C) hblock
  have hword :
      boolWordToZMod2 (powerNodeWordEquiv C (twoIndexInputNode C hNF i)) =
        boolWordToZMod2 (powerNodeWordEquiv C (twoIndexInputNode C hNF j)) := by
    simpa [twoIndexInputBlock, fullBlockToWord_fullWordToBlock] using hwords
  have hpower :
      powerNodeWordEquiv C (twoIndexInputNode C hNF i) =
        powerNodeWordEquiv C (twoIndexInputNode C hNF j) :=
    boolWordToZMod2_injective hword
  have hpowerNode : twoIndexInputNode C hNF i = twoIndexInputNode C hNF j :=
    (powerNodeWordEquiv C).injective hpower
  have hexp :
      expandedEquiv C (Sum.inl (OneInputNodePerVar.varNode hNF i)) =
        expandedEquiv C (Sum.inl (OneInputNodePerVar.varNode hNF j)) := by
    exact Sum.inl.inj hpowerNode
  have hvarSum :
      Sum.inl (OneInputNodePerVar.varNode hNF i) =
        Sum.inl (OneInputNodePerVar.varNode hNF j) :=
    (expandedEquiv C).injective hexp
  exact OneInputNodePerVar.varNode_injective hNF (Sum.inl.inj hvarSum)

/-- `twoIndexInputBlock` as a grid `Fin 1 → Fin (RouteDimension C) → ZMod 2`, the shape taken by
`structuredAssignmentInterpolants_coordinate_two_eval`. -/
def twoIndexInputGrid
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    Fin 1 → Fin (RouteDimension C) → ZMod 2 :=
  fun _ q => boolWordToZMod2 (powerNodeWordEquiv C
    (twoIndexInputNode C hNF i)) q

lemma twoIndexInputGrid_flatten
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    structuredBlockFlatten (twoIndexInputGrid C hNF i) =
      twoIndexInputBlock C hNF i := by
  funext k
  simp [structuredBlockFlatten, twoIndexInputGrid, twoIndexInputBlock]
  congr 1
  apply Fin.ext
  have hklt : k.val < RouteDimension C := by
    simpa using k.isLt
  exact Nat.mod_eq_of_lt hklt

lemma twoIndexInputLocation_gridPoint
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C) (i : Fin nVars) :
    twoIndexInputLocation C basis hh hNF i =
      fun q => structuredBinaryBlockNode basis hh
        (twoIndexInputGrid C hNF i q) := by
  funext q
  rw [twoIndexInputLocation, ← twoIndexInputGrid_flatten]
  exact congrFun
    (structuredBinaryBlockEmbedding_blocked basis hh
      (twoIndexInputGrid C hNF i)) q

lemma structuredAssignmentInterpolants_twoIndexInput_coordinate_two
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (i : Fin nVars) :
    algebraMap (ZMod 2) F
        (basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hh
              (twoIndexInputGrid C hNF i q))
            (structuredAssignmentInterpolants basis hh4 hh
              (fullAssignmentTableBlock C σ hN edge) ⟨0, by omega⟩))
          ⟨2, by omega⟩) =
      algebraMap (ZMod 2) F (boolToZMod2 (σ i)) := by
  rw [structuredAssignmentInterpolants_coordinate_two_eval basis hh4 hh
    (fullAssignmentTableBlock C σ hN edge) ⟨0, by omega⟩
    (twoIndexInputGrid C hNF i)]
  rw [twoIndexInputGrid_flatten]
  exact congrArg (algebraMap (ZMod 2) F)
    (fullAssignmentTableBlock_var_outgoing C hNF σ hN edge hdisj hsource hzeroSource i)

lemma twoIndexInputLocation_coordinate_two_on_canonical_line
    {F Y : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (i : Fin nVars)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (t : F)
    (hpoint : twoIndexInputLocation C basis hh hNF i =
      canonicalLinePoint direction pivot line t) :
    structuredBasisCoordinateValue basis ⟨2, by omega⟩
        ((canonicalLineRestriction line.2.1 (direction line.1)
          (structuredAssignmentInterpolants basis hh4 hh
            (fullAssignmentTableBlock C σ hN edge) ⟨0, by omega⟩)).eval t) =
      algebraMap (ZMod 2) F (boolToZMod2 (σ i)) := by
  rw [canonicalLineRestriction_canonicalLinePoint_eval]
  rw [← hpoint]
  rw [twoIndexInputLocation_gridPoint]
  exact structuredAssignmentInterpolants_twoIndexInput_coordinate_two C basis hh4 hh hNF σ
    hN edge hdisj hsource hzeroSource i

set_option maxHeartbeats 600000 in
/-- Input agreement for the honest proof (Remarks 6.7 and 6.12): if the input location of variable
`i` lies on the queried canonical line at parameter `t`, then there is a bit `b` such that
coordinate `2` of the line restriction of the layer-zero assignment polynomial at `t` is the field
value of `b` and the view answers the input slot with the encoding of `b`. The proof takes
`b = σ i`. -/
lemma twoIndexInput_proximityInputAgreement
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (σ : Fin nVars → Bool)
    (hN : 5 ≤ RouteDimension C)
    (edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C))
    (hdisj : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)),
      (edge a b s).1.1 = s)
    (hzeroSource : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a)
    (hbits : 2 ≤ 2 ^ answerBits)
    (input : Fin nVars → Fin (2 ^ answerBits))
    (hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (view : proximityQuerySlot direction pivot line
      (twoIndexInputLocation C basis hh hNF) → Fin (2 ^ answerBits))
    (hview : ∀ (i : proximityInputSlot (F := F) (Y := Y) direction pivot line
      (twoIndexInputLocation C basis hh hNF)),
      view (show proximityQuerySlot direction pivot line
        (twoIndexInputLocation C basis hh hNF) from
        @Sum.inr F (proximityInputSlot (F := F) (Y := Y) direction pivot line
          (twoIndexInputLocation C basis hh hNF)) i) =
        input i.1)
    (i : proximityInputSlot (F := F) (Y := Y) direction pivot line
      (twoIndexInputLocation C basis hh hNF))
    (t : F)
    (hpoint : twoIndexInputLocation C basis hh hNF i.1 =
      canonicalLinePoint direction pivot line t) :
    ∃ b : Fin 2,
      structuredBasisCoordinateValue basis ⟨2, by omega⟩
          ((canonicalLineRestriction line.2.1 (direction line.1)
            (structuredAssignmentInterpolants basis hh4 hh
              (fullAssignmentTableBlock C σ hN edge) ⟨0, by omega⟩)).eval t) =
        binaryFieldValue b ∧
      view (show proximityQuerySlot direction pivot line
        (twoIndexInputLocation C basis hh hNF) from
        @Sum.inr F (proximityInputSlot (F := F) (Y := Y) direction pivot line
          (twoIndexInputLocation C basis hh hNF)) i) =
        binarySymbolEncode hbits b := by
  let b : Fin 2 := if σ i.1 then 1 else 0
  refine ⟨b, ?_, ?_⟩
  · have hcoord := twoIndexInputLocation_coordinate_two_on_canonical_line C basis hh4 hh hNF
      σ hN edge hdisj hsource hzeroSource i.1 direction pivot line t hpoint
    have hb : binaryFieldValue b =
        algebraMap (ZMod 2) F (boolToZMod2 (σ i.1)) := by
      cases hσ : σ i.1 <;> simp [b, binaryFieldValue, boolToZMod2, hσ]
    rw [hb]
    exact hcoord
  · rw [hview i, hinput i.1]

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
