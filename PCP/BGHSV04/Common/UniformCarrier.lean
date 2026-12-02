import PCP.BGHSV04.Fanout.PaddedCompleteness
import PCP.BGHSV04.Fanout.GateTable

/-!
# The common two-index verifier on one random carrier

The two-index verifier for a circuit `C` uses `l = 5 * RouteDimension C` layers. The common
verifier for Circuit Value instances of size `n` uses one random carrier with `5 * B` layers and
`2 ^ B` nodes, where `B ≥ ⌈log₂ (5 (3n + 19))⌉` bounds the route dimension of every instance. A
common random string is projected to an instance by reducing its zero-propagation layer
coordinate modulo the instance's layer count (`projectAlgebraicTestRandom`); the other three
random components already range over instance-independent sets in the one-dimensional (`m = 1`)
construction.

The file then fixes canonical choices for each instance: the routing edges and gate table of the
padded circuit (`canonicalFullEdge`, `canonicalFullGateTable`), field nodes for gate types, the
gate-rule polynomial and gate interpolants, and the input points. With these it defines the
common query verifier `commonTwoIndexQueryVerifier`, which repeats each instance's local query
view so that every instance makes `factorialQueryCount M` queries, and proves its perfect
completeness (`commonTwoIndexQueryVerifier_completeness`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- Reduction of a layer index of `Fin L` modulo `l`. -/
def commonLayerMod {L l : ℕ} (hl : 0 < l) (i : Fin L) : Fin l :=
  ⟨i.1 % l, Nat.mod_lt _ hl⟩

/-- The layer projection is a graph morphism of the wrapped de Bruijn layer cycles whenever the
smaller cycle length divides the larger one. -/

theorem commonLayerMod_successor_of_dvd
    {L l : ℕ} (hl : 0 < l) (hL : 0 < L) (hdiv : l ∣ L) (i : Fin L) :
    commonLayerMod hl (wrappedDeBruijnLayerSuccessor hL i) =
      wrappedDeBruijnLayerSuccessor hl (commonLayerMod hl i) := by
  apply Fin.ext
  simp only [commonLayerMod, wrappedDeBruijnLayerSuccessor]
  rw [Nat.mod_mod_of_dvd _ hdiv]
  exact Nat.add_mod_eq_add_mod_right 1 (Nat.mod_mod _ _).symm

theorem commonLayerMod_lt {L l : ℕ} (hl : 0 < l) (i : Fin L) :
    (commonLayerMod hl i : ℕ) < l := by
  exact (commonLayerMod hl i).isLt

theorem algebraicQueryCount_mono
    {F : Type*} [Fintype F] {l L h H : ℕ} (hl : l ≤ L) (hh : h ≤ H) :
    Fintype.card (algebraicQuerySlot F l 0 h) + 2 * Fintype.card F ≤
      Fintype.card (algebraicQuerySlot F L 0 H) + 2 * Fintype.card F := by
  rw [algebraicQuerySlot_card, algebraicQuerySlot_card]
  have hmul : l * Fintype.card F ≤ L * Fintype.card F :=
    Nat.mul_le_mul_right _ hl
  ring_nf at hmul ⊢
  omega

theorem twoIndex_algebraicQueryCount_le_common
    {F : Type*} [Fintype F] {h B : ℕ} (hh : h ≤ B) :
    Fintype.card (algebraicQuerySlot F (5 * h) 0
        (Fintype.card (Fin h → ZMod 2))) + 2 * Fintype.card F ≤
      Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F := by
  apply algebraicQueryCount_mono
  · exact Nat.mul_le_mul_left 5 hh
  · simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hh

theorem twoIndex_factorialQueryCount_dvd_common
    {F : Type*} [Fintype F] [Nonempty F] {h B : ℕ} (hh : h ≤ B) :
    factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * h) 0
          (Fintype.card (Fin h → ZMod 2))) + 2 * Fintype.card F) ∣
      factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F) := by
  simpa only [factorialQueryCount] using
    Nat.factorial_dvd_factorial (twoIndex_algebraicQueryCount_le_common hh)

theorem proofOracleLength_one_mono
    {F : Type*} [Fintype F] {l L : ℕ} (hl : l ≤ L) :
    proofOracleLength F l 1 ≤ proofOracleLength F L 1 := by
  rw [proofOracleLength_eq, proofOracleLength_eq]
  have hmul : l * Fintype.card F ≤ L * Fintype.card F :=
    Nat.mul_le_mul_right _ hl
  ring_nf at hmul ⊢
  omega

/-- The repetition of a local view: position `q` of `Fin Q ≅ Fin N × Fin t` reads the local view
at its first coordinate. -/
def commonRepeatedView {A : Type*} {N Q t : ℕ} (hRepeat : N * t = Q)
    (localView : Fin N → A) (q : Fin Q) : A :=
  localView ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)

theorem finProdFinEquiv_cast_fst {N t Q : ℕ} (h h' : N * t = Q)
    (i : Fin N) (j : Fin t) :
    (finProdFinEquiv.symm
      (Fin.cast h.symm (Fin.cast h' (finProdFinEquiv (i, j))))).1 = i := by
  simp

/-- A word of length `Q` is accepted by the repeated code if it is the repetition of some local
view accepted by `acceptLocal`. -/
def commonRepeatedAccepts {A : Type*} {N Q t : ℕ} (hRepeat : N * t = Q)
    (acceptLocal : (Fin N → A) → Prop) (view : Fin Q → A) : Prop :=
  ∃ localView, acceptLocal localView ∧
    ∀ q, view q = commonRepeatedView hRepeat localView q

theorem shortQuerySlotOfRandom_equivFin_proof_irrel
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj₁ hinj₂ : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    shortQuerySlotOfRandom_equivFin assignmentPoint hinj₁ direction pivot r =
      shortQuerySlotOfRandom_equivFin assignmentPoint hinj₂ direction pivot r := by
  have hinj : hinj₁ = hinj₂ := Subsingleton.elim _ _
  cases hinj
  rfl

/-- Projection of a random string of the common carrier to an instance with `l` layers: the
zero-propagation layer coordinate is reduced modulo `l` and the other components are kept. -/
def projectAlgebraicTestRandom
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {L l H h : ℕ} (pivot : Y → Fin 1) (hl : 0 < l)
    (r : AlgebraicTestRandom F Y L 0 H pivot) :
    AlgebraicTestRandom F Y l 0 h pivot :=
  { lowLine := r.lowLine
    edgeFiber := r.edgeFiber
    zeroLine :=
      ⟨r.zeroLine.1,
        (commonLayerMod hl r.zeroLine.2.1, r.zeroLine.2.2.1, r.zeroLine.2.2.2)⟩
    identityFiber := r.identityFiber }

theorem projectAlgebraicTestRandom_proof_irrel
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {L l H h : ℕ} (pivot : Y → Fin 1)
    (hl₁ hl₂ : 0 < l)
    (r : AlgebraicTestRandom F Y L 0 H pivot) :
    projectAlgebraicTestRandom (h := h) pivot hl₁ r =
      projectAlgebraicTestRandom (h := h) pivot hl₂ r := by
  have h : hl₁ = hl₂ := Subsingleton.elim _ _
  cases h
  rfl

theorem shortQuerySlotOfRandom_project_equivFin_proof_irrel
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {h H K l L : ℕ}
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj₁ hinj₂ : Function.Injective assignmentPoint)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hl₁ hl₂ : 0 < l)
    (r : AlgebraicTestRandom F Y L 0 H pivot) :
    shortQuerySlotOfRandom_equivFin assignmentPoint hinj₁ direction pivot
        (projectAlgebraicTestRandom (h := h) pivot hl₁ r) =
      shortQuerySlotOfRandom_equivFin assignmentPoint hinj₂ direction pivot
        (projectAlgebraicTestRandom (h := h) pivot hl₂ r) := by
  have hinj : hinj₁ = hinj₂ := Subsingleton.elim _ _
  have hl : hl₁ = hl₂ := Subsingleton.elim _ _
  cases hinj
  cases hl
  rfl

end

end
end PCP.BGHSV04

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical
open PCP.MRLowDegree
open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

set_option maxHeartbeats 1200000 in
theorem exists_fullRoute_gateTable_forward
    (hN : 5 ≤ RouteDimension C) :
    ∃ edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
        WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C),
      ∃ gateTable : Fin (5 * RouteDimension C) →
          (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C,
        Function.Injective (fun z :
            ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
          edge z.1.1 z.1.2 z.2) ∧
        (∀ a b s, (edge a b s).1.1 = s) ∧
        (∀ a b, (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a) ∧
        (∀ σ, (fanoutCircuit C).eval σ (fanoutCircuit C).output = true →
          structuredCktSatLegal (m := 1) (h := RouteDimension C)
            (l := 5 * RouteDimension C)
            (by omega) (by omega) (by omega)
            (paddedFourGateRule (F := ZMod 2))
            gateTable (fullAssignmentTableBlock C σ hN edge)) ∧
        ∃ hdisj' : Function.Injective (fun z :
            ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
          edge z.1.1 z.1.2 z.2),
          ∃ p q : PowerWord C ≃ PowerWord C,
            ∃ slot : PowerWord C → Fin 2 → PowerIncidence C,
              (∀ a j, powerSource C (slot a j) =
                (powerNodeWordEquiv C).symm a) ∧
              Function.Injective (fun z : PowerWord C × Fin 2 =>
                slot z.1 z.2) ∧
              ∃ branch : PowerWord C → Fin 2,
                (∀ a, powerTarget C (slot a (branch a)) =
                  (powerNodeWordEquiv C).symm (p a)) ∧
                (∀ a, powerTarget C
                    (slot a (routingDemandOtherBranch (branch a))) =
                  (powerNodeWordEquiv C).symm (q a)) ∧
                ∃ route : (Fin (RouteDimension C + 1) → Bool) →
                    (Fin (2 * (RouteDimension C + 1) - 1) → Bool),
                  ∃ switch : Fin (5 * RouteDimension C) →
                      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool,
                    gateTable = fullGateTableBlock C (by omega)
                      (fullNodeOrientation C hN edge hdisj' slot branch) switch ∧
                    (∀ x b s (hs : s.1 + 1 < 5 * RouteDimension C),
                      wrappedDeBruijnEdgeTarget (by omega) (by omega)
                          (edge x b s) =
                        (edge x b ⟨s.1 + 1, by omega⟩).1) ∧
                    (∀ x b,
                      wrappedDeBruijnEdgeTarget (by omega) (by omega)
                          (edge x b ⟨5 * RouteDimension C - 1, by omega⟩) =
                        (⟨0, by omega⟩,
                          boolWordToZMod2 (if b then q x else p x))) ∧
                    (∀ x b i (hi : 0 < i.1),
                      switch i (edge x b i).1.2
                          (edge x b ⟨i.1 - 1, by omega⟩).2 =
                        (edge x b i).2) := by
  rcases exists_powerTwoFanoutSwitch_full C hN with ⟨p, hdata⟩
  rcases hdata with ⟨q, hdata⟩
  rcases hdata with ⟨slot, hdata⟩
  rcases hdata with ⟨hslot, hdata⟩
  rcases hdata with ⟨hslot_inj, hdata⟩
  rcases hdata with ⟨branch, hdata⟩
  rcases hdata with ⟨hpbranch, hdata⟩
  rcases hdata with ⟨hqbranch, hdata⟩
  rcases hdata with ⟨route, hdata⟩
  rcases hdata with ⟨switch, hdata⟩
  rcases hdata with ⟨_hroute, hdata⟩
  rcases hdata with ⟨hdisj, hdata⟩
  rcases hdata with ⟨hstep, hdata⟩
  rcases hdata with ⟨hfinal, hdata⟩
  rcases hdata with ⟨_hswitch_bij, htransition⟩
  let edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    fun a b s => powerTwoFanoutFullEdge C hN route p q a b s
  have hdisjE : Function.Injective (fun z :
      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      edge z.1.1 z.1.2 z.2) := by
    simpa [edge, powerTwoFanoutFullEdge] using hdisj
  have hsourceE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)), (edge a b s).1.1 = s := by
    intro a b s
    simpa [edge] using powerTwoFanoutFullEdge_source_layer C hN route p q a b s
  have hzeroSourceE : ∀ (a : PowerWord C) (b : Bool),
      (edge a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a := by
    intro a b
    simpa [edge] using fullEdge_zero_source_word C (by omega) hN route p q a b
  have hstepE : ∀ (a : PowerWord C) (b : Bool)
      (s : Fin (5 * RouteDimension C)) (hs : s.1 + 1 < 5 * RouteDimension C),
      wrappedDeBruijnEdgeTarget (by omega) (by omega) (edge a b s) =
        (edge a b ⟨s.1 + 1, by omega⟩).1 := by
    intro a b s hs
    simpa [edge, powerTwoFanoutFullEdge] using hstep a b s hs
  have hfinalE : ∀ (a : PowerWord C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
        (⟨0, by omega⟩,
          boolWordToZMod2 (if b then q a else p a)) := by
    intro a b
    simpa [edge, powerTwoFanoutFullEdge] using hfinal a b
  have htransitionE : ∀ (a : PowerWord C) (b : Bool)
      (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
      switch i (edge a b i).1.2
          (edge a b ⟨i.1 - 1, by omega⟩).2 = (edge a b i).2 := by
    intro a b i hi
    simpa [edge, powerTwoFanoutFullEdge] using htransition a b i hi
  let orientation : Fin (Fintype.card (ExpandedNode C)) → Bool :=
    fullNodeOrientation C hN edge hdisjE slot branch
  let gateTable : Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C :=
    fullGateTableBlock C (by omega) orientation switch
  refine ⟨edge, gateTable, hdisjE, hsourceE, hzeroSourceE, ?_, ?_⟩
  · intro σ houtput
    exact fullStructuredCktSat_forward C hN (by omega) p q slot hslot hslot_inj branch
      hpbranch hqbranch edge hdisjE hsourceE hzeroSourceE hstepE hfinalE switch
      htransitionE σ houtput
  · refine ⟨hdisjE, p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch,
      route, switch, ?_, hstepE, hfinalE, htransitionE⟩
    rfl

/-- A fixed choice of routing edges for the padded circuit `C`, as provided by
`exists_fullRoute_gateTable_forward`. -/
noncomputable def canonicalFullEdge (hN : 5 ≤ RouteDimension C) :
    PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
  Classical.choose (exists_fullRoute_gateTable_forward C hN)

/-- A fixed choice of gate table for the padded circuit `C`, matching `canonicalFullEdge`. -/
noncomputable def canonicalFullGateTable (hN : 5 ≤ RouteDimension C) :
    Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → PaddedGateOf C :=
  Classical.choose (Classical.choose_spec (exists_fullRoute_gateTable_forward C hN))

set_option maxHeartbeats 1200000 in
/-- The canonical routing edges are injective, start in the right layers and at the input words,
and for every satisfying assignment of the fanout circuit the canonical gate table is legal. -/
theorem canonicalFullRoute_spec (hN : 5 ≤ RouteDimension C) :
    Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      canonicalFullEdge C hN z.1.1 z.1.2 z.2) ∧
    (∀ a b s, (canonicalFullEdge C hN a b s).1.1 = s) ∧
    (∀ a b, (canonicalFullEdge C hN a b ⟨0, by omega⟩).1.2 = boolWordToZMod2 a) ∧
    (∀ σ, (fanoutCircuit C).eval σ (fanoutCircuit C).output = true →
      structuredCktSatLegal (m := 1) (h := RouteDimension C)
        (l := 5 * RouteDimension C)
        (by omega) (by omega) (by omega)
        (paddedFourGateRule (F := ZMod 2))
        (canonicalFullGateTable C hN)
        (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN))) := by
  rcases Classical.choose_spec
      (Classical.choose_spec (exists_fullRoute_gateTable_forward C hN)) with
    ⟨hdisj, hsource, hzeroSource, hlegal, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [canonicalFullEdge] using hdisj
  · simpa [canonicalFullEdge] using hsource
  · simpa [canonicalFullEdge] using hzeroSource
  · simpa [canonicalFullEdge, canonicalFullGateTable] using hlegal

set_option maxHeartbeats 1200000 in
theorem canonicalFullGateTable_route_packet
    (hN : 5 ≤ RouteDimension C) :
    ∃ hdisj : Function.Injective (fun z :
        ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
      canonicalFullEdge C hN z.1.1 z.1.2 z.2),
      ∃ p q : PowerWord C ≃ PowerWord C,
        ∃ slot : PowerWord C → Fin 2 → PowerIncidence C,
          (∀ a j, powerSource C (slot a j) =
            (powerNodeWordEquiv C).symm a) ∧
          Function.Injective (fun z : PowerWord C × Fin 2 =>
            slot z.1 z.2) ∧
          ∃ branch : PowerWord C → Fin 2,
            (∀ a, powerTarget C (slot a (branch a)) =
              (powerNodeWordEquiv C).symm (p a)) ∧
            (∀ a, powerTarget C
                (slot a (routingDemandOtherBranch (branch a))) =
              (powerNodeWordEquiv C).symm (q a)) ∧
            ∃ route : (Fin (RouteDimension C + 1) → Bool) →
                (Fin (2 * (RouteDimension C + 1) - 1) → Bool),
              ∃ switch : Fin (5 * RouteDimension C) →
                  (Fin (RouteDimension C) → ZMod 2) → Bool → Bool,
                canonicalFullGateTable C hN = fullGateTableBlock C (by omega)
                  (fullNodeOrientation C hN (canonicalFullEdge C hN) hdisj slot branch) switch ∧
                (∀ x b s (hs : s.1 + 1 < 5 * RouteDimension C),
                  wrappedDeBruijnEdgeTarget (by omega) (by omega)
                      (canonicalFullEdge C hN x b s) =
                    (canonicalFullEdge C hN x b ⟨s.1 + 1, by omega⟩).1) ∧
                (∀ x b,
                  wrappedDeBruijnEdgeTarget (by omega) (by omega)
                      (canonicalFullEdge C hN x b
                        ⟨5 * RouteDimension C - 1, by omega⟩) =
                    (⟨0, by omega⟩,
                      boolWordToZMod2 (if b then q x else p x))) ∧
                (∀ x b i (hi : 0 < i.1),
                  switch i (canonicalFullEdge C hN x b i).1.2
                      (canonicalFullEdge C hN x b
                        ⟨i.1 - 1, by omega⟩).2 =
                    (canonicalFullEdge C hN x b i).2) := by
  rcases Classical.choose_spec
      (Classical.choose_spec (exists_fullRoute_gateTable_forward C hN)) with
    ⟨_, _, _, _, hpacket⟩
  exact hpacket

set_option maxHeartbeats 1200000 in
/-- Soundness of the canonical gate table: every legal assignment table comes from a satisfying
assignment of `C`, read off layer `0` at the input nodes. -/
theorem canonicalFullGateTable_reverse_witness
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C) :
    ∀ assignmentTable : Fin (5 * RouteDimension C) →
        (Fin (1 * RouteDimension C) → ZMod 2) → (Fin 4 → ZMod 2),
      structuredCktSatLegal (m := 1) (h := RouteDimension C)
        (l := 5 * RouteDimension C)
        (by omega) (by omega) (by omega)
      (paddedFourGateRule (F := ZMod 2))
        (canonicalFullGateTable C hN) assignmentTable →
      ∃ σ : Fin nVars → Bool, C.eval σ C.output = true ∧
        ∀ i : Fin nVars,
          σ i = zmodTwoToBool
            (assignmentTable ⟨0, by omega⟩
              (fullWordToBlock C
                (boolWordToZMod2
                  (powerNodeWordEquiv C
                    (Sum.inl (expandedEquiv C
                      (Sum.inl (OneInputNodePerVar.varNode hNF i))))))) 2) := by
  rcases canonicalFullGateTable_route_packet C hN with
    ⟨hdisj, p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch,
      route, switch, htable, hstep, hfinal, htransition⟩
  intro assignmentTable hlegal
  rw [htable] at hlegal
  exact fullStructuredCktSat_reverse C hNF hN (by omega) p q slot hslot hslot_inj
    branch hpbranch hqbranch (canonicalFullEdge C hN) hdisj
    (by
      rcases canonicalFullRoute_spec C hN with ⟨_, hsource, _, _⟩
      exact hsource)
    (by
      rcases canonicalFullRoute_spec C hN with ⟨_, _, hzeroSource, _⟩
      exact hzeroSource)
    hstep hfinal switch htransition assignmentTable hlegal

set_option maxHeartbeats 1200000 in
theorem canonicalFullGateTable_legal
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true) :
    structuredCktSatLegal (m := 1) (by decide) (by omega) (by omega)
      (paddedFourGateRule (F := F)) (canonicalFullGateTable C hN)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) := by
  rcases canonicalFullRoute_spec C hN with ⟨_, _, _, hlegal⟩
  intro i v
  have hzero' := hlegal σ houtput i v
  by_cases hgood : paddedFourGateLegal (canonicalFullGateTable C hN i v)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN) i v)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
        (wrappedDeBruijnLayerSuccessor (by omega) i) v)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
        (wrappedDeBruijnLayerSuccessor (by omega) i)
        (wrappedDeBruijnNeighborOne (by omega) i.1 v))
  · simp [paddedFourGateRule, hgood]
  · exfalso
    have hbad : (1 : ZMod 2) = 0 := by
      simp [paddedFourGateRule, hgood] at hzero'
    exact one_ne_zero hbad

/-- The canonical gate table with each padded gate replaced by its constant gate type. -/
def canonicalConstantGateTable
    {nNodes nVars : ℕ} (C : Circuit nNodes nVars)
    (hN : 5 ≤ RouteDimension C) :
    Fin (5 * RouteDimension C) →
      (Fin (1 * RouteDimension C) → ZMod 2) → ConstantGateType :=
  fun i v => paddedGateToConstantType C (canonicalFullGateTable C hN i v)

set_option maxHeartbeats 1200000 in
theorem canonicalFullGateTable_constantGateLegal
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true) :
    structuredCktSatLegal (m := 1) (by decide) (by omega) (by omega)
      (constantGateRule (F := F))
      (canonicalConstantGateTable C hN)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) := by
  intro i v
  have hlegal := canonicalFullGateTable_legal (F := F) C hN σ houtput i v
  have hold := (paddedFourGateRule_eq_zero_iff (F := F)
    (canonicalFullGateTable C hN i v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN) i v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
      (wrappedDeBruijnLayerSuccessor (by omega) i) v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
      (wrappedDeBruijnLayerSuccessor (by omega) i)
      (wrappedDeBruijnNeighborOne (by omega) i.1 v))).mp hlegal
  apply (constantGateRule_eq_zero_iff (F := F)
    (paddedGateToConstantType C (canonicalFullGateTable C hN i v))
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN) i v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
      (wrappedDeBruijnLayerSuccessor (by omega) i) v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
      (wrappedDeBruijnLayerSuccessor (by omega) i)
      (wrappedDeBruijnNeighborOne (by omega) i.1 v))).mpr
  exact (constantGateLegal_paddedGateToConstantType_iff C
    (canonicalFullGateTable C hN i v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN) i v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
      (wrappedDeBruijnLayerSuccessor (by omega) i) v)
    (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)
      (wrappedDeBruijnLayerSuccessor (by omega) i)
      (wrappedDeBruijnNeighborOne (by omega) i.1 v))).mpr hold

/-- An injection of the padded gates of `C` into the field `F`, through fixed enumerations of both
finite types. -/
noncomputable def canonicalGateNodesOf
    {nNodes nVars : ℕ} (C : Circuit nNodes nVars)
    {F : Type} [Fintype F]
    (hGateCard : Fintype.card (PaddedGateOf C) ≤ Fintype.card F) :
    PaddedGateOf C → F :=
  fun t =>
    (Fintype.equivFin F).symm
      (Fin.castLE hGateCard ((Fintype.equivFin (PaddedGateOf C)) t))

theorem twoIndexInputLocation_proof_irrel
    {nNodes nVars f : ℕ} (C : Circuit nNodes nVars)
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {hh₁ hh₂ : RouteDimension C ≤ f}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hNF₁ hNF₂ : OneInputNodePerVar C) :
    twoIndexInputLocation C basis hh₁ hNF₁ =
      twoIndexInputLocation C basis hh₂ hNF₂ := by
  have hhh : hh₁ = hh₂ := Subsingleton.elim _ _
  have hNF : hNF₁ = hNF₂ := Subsingleton.elim _ _
  cases hhh
  cases hNF
  rfl

/-- `canonicalGateNodesOf` for the padded circuit of the Circuit Value instance `X`. -/
noncomputable def canonicalGateNodes
    {n : ℕ} (X : CircuitValueInput n)
    {F : Type} [Fintype F]
    (hGateCard : Fintype.card (PaddedGateOf
      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) ≤ Fintype.card F) :
    PaddedGateOf (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) → F :=
  canonicalGateNodesOf (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)
    hGateCard

theorem canonicalGateNodes_injective
    {n : ℕ} (X : CircuitValueInput n)
    {F : Type} [Fintype F]
    (hGateCard : Fintype.card (PaddedGateOf
      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) ≤ Fintype.card F) :
    Set.InjOn (canonicalGateNodes X hGateCard)
      (Set.univ : Set (PaddedGateOf
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2))) := by
  intro x hx y hy hxy
  apply (Fintype.equivFin (PaddedGateOf
    (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2))).injective
  apply Fin.castLE_injective hGateCard
  have hxy' := congrArg (Fintype.equivFin F) hxy
  simpa [canonicalGateNodes, canonicalGateNodesOf] using hxy'

theorem constantGateType_card_eq : Fintype.card ConstantGateType = 72 := by
  decide

theorem constantGateType_card_le_common {n : ℕ} :
    Fintype.card ConstantGateType ≤ 10 * (3 * n + 19) + 5 := by
  rw [constantGateType_card_eq]
  omega

/-- An injection of the constant gate types into the field `F`, through fixed enumerations. -/
noncomputable def canonicalConstantGateNodesOf
    {F : Type} [Fintype F]
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F) :
    ConstantGateType → F :=
  fun t =>
    (Fintype.equivFin F).symm
      (Fin.castLE hGateCard ((Fintype.equivFin ConstantGateType) t))

theorem canonicalConstantGateNodesOf_injective
    {F : Type} [Fintype F]
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F) :
    Set.InjOn (canonicalConstantGateNodesOf hGateCard)
      (Set.univ : Set ConstantGateType) := by
  intro x hx y hy hxy
  apply (Fintype.equivFin ConstantGateType).injective
  apply Fin.castLE_injective hGateCard
  have hxy' := congrArg (Fintype.equivFin F) hxy
  simpa [canonicalConstantGateNodesOf] using hxy'

set_option maxHeartbeats 1200000 in
/-- Completeness of the two-index short-query verifier with the canonical tables: for a satisfying
assignment `σ` of the fanout circuit there is a proof whose input part encodes `σ` and which is
accepted on every random string. -/
theorem canonicalTwoIndex_shortQueryTestVerifier_completeness
    {nVars nNodes : ℕ} (C : Circuit nNodes nVars)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [Fintype Y]
    {f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hh : RouteDimension C ≤ f)
    (hNF : OneInputNodePerVar C)
    (hN : 5 ≤ RouteDimension C)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true)
    (hGateCard : Fintype.card ConstantGateType ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ assignmentDegree)
    (hdegree : 1 * Fintype.card (Fin (RouteDimension C) → ZMod 2) ≤ degreeBound)
    (hconstraint : ∀ (_i : Fin (5 * RouteDimension C)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (RouteDimension C) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (RouteDimension C) → ZMod 2) - 1) ≤ constraintDegree) :
    ∃ proof : Fin (nVars + proofOracleLength F (5 * RouteDimension C) 1) →
        Fin (2 ^ answerBits),
      (∀ i, proof (Fin.castAdd (proofOracleLength F (5 * RouteDimension C) 1) i) =
        binarySymbolEncode hbits (if σ i then 1 else 0)) ∧
      ∀ r, (shortQueryTestVerifier (by omega) basis hh4
        (twoIndexInputLocation C basis hh hNF)
        (twoIndexInputLocation_injective C basis hh hNF) hbits assignmentDegree
        constraintDegree degreeBound direction pivot (structuredHNodes basis hh)
        (fun j => wrappedDeBruijnLayerSuccessor (by omega) j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hh (Nat.succ_pos 0) (by omega) j.1 x)
        (structuredEdgeRule₀ basis hh4)
        (structuredEdgeRule₁
          (gateRuleInterpolate (canonicalConstantGateNodesOf hGateCard)
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0)
            (constantGateRule (F := F)))
          (structuredGateInterpolants basis hh
            (canonicalConstantGateNodesOf hGateCard)
            (canonicalConstantGateTable C hN)))).accepts () proof r := by
  let gateNodes : ConstantGateType → F := canonicalConstantGateNodesOf hGateCard
  have hgate : Set.InjOn gateNodes (Set.univ : Set ConstantGateType) := by
    intro x hx y hy hxy
    apply (Fintype.equivFin ConstantGateType).injective
    apply Fin.castLE_injective hGateCard
    have hxy' := congrArg (Fintype.equivFin F) hxy
    simpa [gateNodes, canonicalConstantGateNodesOf] using hxy'
  have hlegal := canonicalFullGateTable_constantGateLegal (F := F) C hN σ houtput
  rcases canonicalFullRoute_spec C hN with ⟨hdisj, hsource, hzero, _⟩
  let input : Fin nVars → Fin (2 ^ answerBits) := fun i =>
    binarySymbolEncode hbits (if σ i then 1 else 0)
  have hinput : ∀ i, input i = binarySymbolEncode hbits (if σ i then 1 else 0) := by
    intro i
    rfl
  refine ⟨twoIndexShortProof C basis hh4 hh (by omega) (by omega) gateNodes
      (constantGateRule (F := F)) (canonicalConstantGateTable C hN)
      (fullAssignmentTableBlock C σ hN (canonicalFullEdge C hN)) hcard input, ?_, ?_⟩
  · intro i
    simp [input, twoIndexShortProof, combineProof]
  · intro r
    exact twoIndex_shortQueryTestVerifier_accepts C basis hh4 hh (by omega) (by omega)
      gateNodes hgate (constantGateRule (F := F))
      (canonicalConstantGateTable C hN) direction pivot r hcard hassignment hdegree hconstraint
      hNF σ hN (canonicalFullEdge C hN) hlegal hdisj hsource hzero hbits input hinput

theorem inputPadded_proofOracleLength_le_common
    {n B : ℕ} {F : Type*} [Fintype F]
    (X : CircuitValueInput n)
    (hB : RouteDimension
      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ B) :
    n + proofOracleLength F
        (5 * RouteDimension
          (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) 1 ≤
      n + proofOracleLength F (5 * B) 1 := by
  exact Nat.add_le_add_left
    (proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hB)) n

theorem shortQuerySlot_repeat_to_common
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {B K : ℕ}
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y (5 * B) 0
      (Fintype.card (Fin B → ZMod 2)) pivot) :
    Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) *
        factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r)) =
      factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F) := by
  apply factorialQueryRepeat_spec
  · exact shortQuerySlotOfRandom_card_pos assignmentPoint hinj direction pivot r
  · have hfreq : Fintype.card (Fin B → ZMod 2) = 2 ^ B := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    simpa [hfreq] using
      (shortQuerySlotOfRandom_card_le assignmentPoint hinj direction pivot r)

theorem shortQuerySlot_instance_repeat_to_common
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {B h K : ℕ}
    (hhX : h ≤ B)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y (5 * h) 0
      (Fintype.card (Fin h → ZMod 2)) pivot) :
    Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) *
        factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
            2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r)) =
      factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F) := by
  apply factorialQueryRepeat_spec
  · exact shortQuerySlotOfRandom_card_pos assignmentPoint hinj direction pivot r
  · exact (shortQuerySlotOfRandom_card_le assignmentPoint hinj direction pivot r).trans
      (twoIndex_algebraicQueryCount_le_common hhX)

theorem commonTwoIndexOneInputNodePerVar
    {n : ℕ} (X : CircuitValueInput n) :
    OneInputNodePerVar
      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) :=
  StraightLineBridge.inputPaddedTranslatedCircuit_oneInputNodePerVar
    X.2.1 X.1.2

theorem commonTwoIndexLayerPos
    {n : ℕ} (X : CircuitValueInput n) :
    0 < 5 * RouteDimension
      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) := by
  exact Nat.mul_pos (by decide)
    (StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_pos
      X.2.1 X.1.2)

theorem commonTwoIndexRouteDimension_le
    {n B : ℕ} (X : CircuitValueInput n)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B) :
    RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ B :=
  (StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_le X).trans hB

theorem commonTwoIndexRouteDimension_ge_five
    {n : ℕ} (X : CircuitValueInput n) :
    5 ≤ RouteDimension
      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) := by
  simpa using
    (StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_ge_five
      X.2.1 X.1.2)

/-- The gate-rule polynomial of the common verifier: the interpolation of the constant gate rule
over the canonical constant-gate nodes and the binary block embedding of assignments. -/
noncomputable def commonTwoIndexGateRulePolynomial
    {n f : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F) :
    MvPolynomial (Fin 4) F :=
  let hGateTypeCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  let gateNodes : ConstantGateType → F :=
    canonicalConstantGateNodesOf hGateTypeCard
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding basis hh4 (m := 1) v 0
  gateRuleInterpolate gateNodes assignmentNodes (constantGateRule (F := F))

/-- The gate interpolants of the instance `X`: for each layer, the polynomial interpolating the
canonical constant gate table at the canonical constant-gate nodes. -/
noncomputable def commonTwoIndexGateInterpolants
    {n f : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (X : CircuitValueInput n)
    (hXf : RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F) :
    Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) →
      MvPolynomial (Fin 1) F :=
  let D := PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hGateTypeCard : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  let gateNodes : ConstantGateType → F :=
    canonicalConstantGateNodesOf hGateTypeCard
  let gateTable : Fin (5 * RouteDimension D) →
      (Fin (1 * RouteDimension D) → ZMod 2) → ConstantGateType :=
    canonicalConstantGateTable D (commonTwoIndexRouteDimension_ge_five X)
  structuredGateInterpolants basis hXf gateNodes gateTable

/-- The second edge rule of the common verifier on the instance `X`, built from the gate-rule
polynomial and the gate interpolants. -/
noncomputable def commonTwoIndexEdgeRule₁
    {n f : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (X : CircuitValueInput n)
    (hXf : RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F) :
    (Fin (5 * RouteDimension
      (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) ×
        (Fin (0 + 1) → F)) → F → F → F → F :=
  structuredEdgeRule₁
    (commonTwoIndexGateRulePolynomial basis hh4 hGateCardCommon)
    (commonTwoIndexGateInterpolants basis X hXf hGateCardCommon)

/-- The field points at which the common verifier reads the `n` input bits of the instance `X`. -/
noncomputable def commonTwoIndexInputPoint
    {n B f : ℕ}
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) :
    Fin n → (Fin 1 → F) :=
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B :=
    commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  twoIndexInputLocation D basis hXf (commonTwoIndexOneInputNodePerVar X)

theorem commonTwoIndexInputPoint_injective
    {n B f : ℕ}
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) :
    Function.Injective (commonTwoIndexInputPoint (F := F) basis hBf hB X) := by
  dsimp [commonTwoIndexInputPoint]
  exact twoIndexInputLocation_injective _ (F := F) basis _ _

/-- The enumeration of the instance's short query slots on the projected random string. -/
noncomputable def commonTwoIndexSlotEquiv
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot (commonTwoIndexLayerPos X) R
  exact shortQuerySlotOfRandom_equivFin (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X)
    direction pivot rX

/-- The instance's short query slot read by query `q` of the common verifier: the first coordinate
of `q` under `Fin (N * t) ≃ Fin N × Fin t`, through the slot enumeration. -/
noncomputable def commonTwoIndexQuerySlot
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))) :
    shortQuerySlotOfRandom
      (H := Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      (l := 5 * RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2))
      (n := 0)
      (commonTwoIndexInputPoint basis hBf hB X) direction pivot
      (projectAlgebraicTestRandom (h := Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)) pivot
        (commonTwoIndexLayerPos X) R) := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  let hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  let hXf : hX ≤ f := hXle.trans hBf
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot (commonTwoIndexLayerPos X) R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  let hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint hinj direction pivot rX
  exact (shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)

/-- The proof position read by query `q` of the common verifier: the instance's local position of
the query slot, embedded into the common proof length. -/
noncomputable def commonTwoIndexQueryPosition
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (_q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))) :
    Fin (n + proofOracleLength F (5 * B) 1) := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let hinj : Function.Injective inputPoint :=
    commonTwoIndexInputPoint_injective basis hBf hB X
  let qLocal : shortQuerySlotOfRandom inputPoint direction pivot rX :=
    commonTwoIndexQuerySlot basis hBf hB direction pivot X R _q
  let localPosition : Fin (n + proofOracleLength F (5 * hX) 1) :=
    shortQueryPositionOfRandom hlX inputPoint direction pivot
      (structuredHNodes basis hXf)
      (fun j => wrappedDeBruijnLayerSuccessor hlX j)
      (fun _ x => x)
      (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
        (StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_pos X.2.1 X.1.2)
        j.1 x)
      rX qLocal
  exact Fin.castLE
    (inputPadded_proofOracleLength_le_common X
      (commonTwoIndexRouteDimension_le X hB))
    localPosition

/-- The degree condition on `constraintDegree` for the instance `X`: with `H = 2 ^ RouteDimension`,
for every constraint table `(j, b)` the bound `16 H` (for `b = 0`) or
`(|ConstantGateType| - 1 + 3 · 15) H` (for `b = 1`), plus `j (H - 1)`, is at most
`constraintDegree`. -/
def commonTwoIndexConstraintBound
    {n constraintDegree : ℕ} (X : CircuitValueInput n) : Prop :=
  ∀ (_i : Fin (5 * RouteDimension
      (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)))
    (j : Fin 2) (b : Fin 2),
    (if b = 0 then
        Fintype.card (Fin 4 → ZMod 2) *
          (1 * Fintype.card (Fin (RouteDimension
            (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
      else
        ((Fintype.card ConstantGateType - 1) +
          3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
          (1 * Fintype.card (Fin (RouteDimension
            (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))) +
      (j : ℕ) * (Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) - 1) ≤
      constraintDegree

theorem commonTwoIndexConstraintBound_of_uniform_degree
    {n constraintDegree : ℕ}
    (hdegree :
      117 * (10 * (3 * n + 19)) ≤ constraintDegree) :
    ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X := by
  intro X i j b
  let H : ℕ := 10 * (3 * n + 19)
  let Q : ℕ :=
    Fintype.card
      (Fin (RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)
  let P : ℕ := Fintype.card ConstantGateType
  have hQ : Q ≤ H := by
    dsimp [Q, H]
    have hroute :=
      StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_le X
    have hpow :
        2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
          2 ^ Nat.clog 2 (5 * (3 * n + 19)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hroute
    have hclog :
        2 ^ Nat.clog 2 (5 * (3 * n + 19)) ≤
          2 * (5 * (3 * n + 19)) :=
      CircuitPadding.pow_two_clog_le_two_mul (by omega)
    have hbound :
        2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
          10 * (3 * n + 19) := by
      calc
        2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
            2 ^ Nat.clog 2 (5 * (3 * n + 19)) := hpow
        _ ≤ 2 * (5 * (3 * n + 19)) := hclog
        _ = 10 * (3 * n + 19) := by ring
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hbound
  have hcoef : (P - 1) + 3 * (16 - 1) = 116 := by
    dsimp [P]
    rw [constantGateType_card_eq]
  have hj : (j : ℕ) ≤ 1 := by omega
  have hjs : (j : ℕ) * (Q - 1) ≤ Q := by
    calc
      (j : ℕ) * (Q - 1) ≤ 1 * (Q - 1) :=
        Nat.mul_le_mul_right (Q - 1) hj
      _ = Q - 1 := by simp
      _ ≤ Q := Nat.sub_le _ _
  have hdegree' : 117 * H ≤ constraintDegree := by
    simpa [H] using hdegree
  change
    (if b = 0 then
        Fintype.card (Fin 4 → ZMod 2) * (1 * Q)
      else
        ((P - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
          (1 * Q)) +
      (j : ℕ) * (Q - 1) ≤ constraintDegree
  have hcard4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by
    simp
  rw [hcard4]
  simp only [Nat.one_mul]
  by_cases hb : b = 0
  · have hbase : 16 * Q + (j : ℕ) * (Q - 1) ≤ 17 * H := by
      calc
        16 * Q + (j : ℕ) * (Q - 1) ≤ 16 * Q + Q :=
          Nat.add_le_add_left hjs _
        _ ≤ 16 * H + H := by
          exact Nat.add_le_add (Nat.mul_le_mul_left 16 hQ) hQ
        _ = 17 * H := by ring
    have h17 : 17 * H ≤ 117 * H := by
      exact Nat.mul_le_mul_right H (by omega)
    have hfinal : 16 * Q + (j : ℕ) * (Q - 1) ≤ constraintDegree :=
      hbase.trans (h17.trans hdegree')
    simpa [hb] using hfinal
  · have hbase :
        ((P - 1) + 3 * (16 - 1)) * Q + (j : ℕ) * (Q - 1) ≤
          117 * H := by
      have hmul : ((P - 1) + 3 * (16 - 1)) * Q ≤ 116 * H := by
        rw [hcoef]
        exact Nat.mul_le_mul_left 116 hQ
      have hadd : 116 * H + Q ≤ 117 * H := by
        calc
          116 * H + Q ≤ 116 * H + H :=
            Nat.add_le_add_left hQ _
          _ = 117 * H := by ring
      exact (Nat.add_le_add hmul hjs).trans hadd
    have hfinal := hbase.trans hdegree'
    simpa [hb] using hfinal

theorem commonTwoIndex_residualDegreeBound_of_uniform
    {n : ℕ} (X : CircuitValueInput n) :
    max (117 * (10 * (3 * n + 19)))
      ((Fintype.card ConstantGateType - 1 +
        3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
          max (Fintype.card
            (Fin (RouteDimension
              (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
            (max (10 * (3 * n + 19))
              (max (10 * (3 * n + 19)) (10 * (3 * n + 19))))) ≤
      117 * (10 * (3 * n + 19)) := by
  let H : ℕ := 10 * (3 * n + 19)
  let K : ℕ := 117 * H
  let Q : ℕ :=
    Fintype.card
      (Fin (RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)
  let P : ℕ :=
    Fintype.card
      ConstantGateType
  have hQ : Q ≤ H := by
    dsimp [Q, H]
    have hroute :=
      StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_le X
    have hpow :
        2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
          2 ^ Nat.clog 2 (5 * (3 * n + 19)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hroute
    have hclog :
        2 ^ Nat.clog 2 (5 * (3 * n + 19)) ≤
          2 * (5 * (3 * n + 19)) :=
      CircuitPadding.pow_two_clog_le_two_mul (by omega)
    have hbound :
        2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
          10 * (3 * n + 19) := by
      calc
        2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
            2 ^ Nat.clog 2 (5 * (3 * n + 19)) := hpow
        _ ≤ 2 * (5 * (3 * n + 19)) := hclog
        _ = 10 * (3 * n + 19) := by ring
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hbound
  have hcoef : (P - 1) + 3 * (16 - 1) = 116 := by
    dsimp [P]
    rw [constantGateType_card_eq]
  have hmulH : ((P - 1) + 3 * (16 - 1)) * H ≤ K := by
    dsimp [K]
    rw [hcoef]
    exact Nat.mul_le_mul_right H (by omega)
  have hres1 :
      max K (((P - 1) + 3 * (16 - 1)) * max Q (max H (max H H))) ≤ K := by
    apply max_le
    · exact le_rfl
    · simp only [max_self, max_eq_right hQ]
      exact hmulH
  change max K
      (((P - 1) + 3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
        max Q (max H (max H H))) ≤ K
  have hcard4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by
    simp
  rw [hcard4]
  simpa using hres1

theorem commonTwoIndex_routeWordCard_le_uniform
    {n : ℕ} (X : CircuitValueInput n) :
    Fintype.card
        (Fin (RouteDimension
          (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
      10 * (3 * n + 19) := by
  have hroute :=
    StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_le X
  have hpow :
      2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
        2 ^ Nat.clog 2 (5 * (3 * n + 19)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hroute
  have hclog :
      2 ^ Nat.clog 2 (5 * (3 * n + 19)) ≤
        2 * (5 * (3 * n + 19)) :=
    CircuitPadding.pow_two_clog_le_two_mul (by omega)
  have hbound :
      2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
        10 * (3 * n + 19) := by
    calc
      2 ^ RouteDimension (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤
          2 ^ Nat.clog 2 (5 * (3 * n + 19)) := hpow
      _ ≤ 2 * (5 * (3 * n + 19)) := hclog
      _ = 10 * (3 * n + 19) := by ring
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hbound

set_option maxHeartbeats 5000000 in
theorem commonTwoIndexQueryPosition_eq_local
    {n B f : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F))) :
    let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
    let hX := RouteDimension D
    let hXle : hX ≤ B :=
      commonTwoIndexRouteDimension_le X hB
    let hXf : hX ≤ f := hXle.trans hBf
    let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
    let rX : AlgebraicTestRandom F Y (5 * hX) 0
        (Fintype.card (Fin hX → ZMod 2)) pivot :=
      projectAlgebraicTestRandom pivot hlX R
    let inputPoint : Fin n → (Fin 1 → F) :=
      commonTwoIndexInputPoint basis hBf hB X
    let qLocal : shortQuerySlotOfRandom inputPoint direction pivot rX :=
      commonTwoIndexQuerySlot basis hBf hB direction pivot X R q
    let localPosition : Fin (n + proofOracleLength F (5 * hX) 1) :=
      shortQueryPositionOfRandom hlX inputPoint direction pivot
        (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hlX j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0)
          (by exact (StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_pos
            X.2.1 X.1.2)) j.1 x)
        rX qLocal
    commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
      Fin.castLE (inputPadded_proofOracleLength_le_common X hXle) localPosition := by
  rfl


/-- Acceptance by the common verifier given its ingredients: the view is the repetition of a
local view that the instance's short-query test accepts. -/
noncomputable def commonTwoIndexAcceptsCore
    {n f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    {hX : ℕ}
    (hXf : hX ≤ f)
    (hbits : 2 ≤ 2 ^ answerBits)
    (inputPoint : Fin n → (Fin 1 → F))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (edgeRule₀ edgeRule₁ :
      (Fin (5 * hX) × (Fin (0 + 1) → F)) → F → F → F → F)
    (rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot)
    (N M : ℕ)
    (hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M)
    (slotEquiv : shortQuerySlotOfRandom inputPoint direction pivot rX ≃ Fin N)
    (view : Fin (factorialQueryCount M) → Fin (2 ^ answerBits)) : Prop :=
  commonRepeatedAccepts hRepeat
    (fun localView =>
      shortQueryAccepts basis hh4 inputPoint hbits assignmentDegree
        constraintDegree degreeBound (structuredHNodes basis hXf) direction pivot edgeRule₀ edgeRule₁ rX
        (fun s => localView (slotEquiv s)))
    view

/-- Acceptance by the common verifier on the instance `X` and common random string `R`. -/
noncomputable def commonTwoIndexAccepts
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (view : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) + 2 * Fintype.card F)) →
      Fin (2 ^ answerBits)) : Prop := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  have hN : 5 ≤ hX := by
    exact commonTwoIndexRouteDimension_ge_five X
  let hlX : 0 < 5 * hX := commonTwoIndexLayerPos X
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot :=
    projectAlgebraicTestRandom pivot hlX R
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let M := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeat : N * factorialQueryRepeat M N = factorialQueryCount M := by
    dsimp [N, M, inputPoint, rX]
    exact shortQuerySlot_instance_repeat_to_common hXle
      inputPoint (commonTwoIndexInputPoint_injective basis hBf hB X) direction pivot rX
  let slotEquiv := commonTwoIndexSlotEquiv basis hBf hB direction pivot X R
  exact commonTwoIndexAcceptsCore
    (assignmentDegree := assignmentDegree)
    (constraintDegree := constraintDegree) (degreeBound := degreeBound)
    basis hh4 hXf hbits inputPoint direction pivot
    (structuredEdgeRule₀ basis hh4)
    (commonTwoIndexEdgeRule₁ basis hh4 X hXf hGateCardCommon) rX N M hRepeat
    slotEquiv view

/-- The common two-index query verifier for Circuit Value instances of size `n`: on random string
`R` it reads the positions `commonTwoIndexQueryPosition` and accepts by `commonTwoIndexAccepts`.
Every proof is valid. -/
noncomputable def commonTwoIndexQueryVerifier
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1) :
    PCP.QueryPCPVerifier (CircuitValueInput n)
      (n + proofOracleLength F (5 * B) 1) answerBits
      (factorialQueryCount
        (Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
          2 * Fintype.card F))
      (AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot) where
  query := fun X R q =>
    commonTwoIndexQueryPosition basis hBf hB direction pivot X R q
  acceptLocal := fun X R view =>
    commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB X
      hGateCardCommon
      hbits direction pivot R view
  validProof := fun _ _ => True

/-- Embedding of the proof part of an instance proof of length `n + L` into a proof part of
length `M`, padding with zeros. -/
noncomputable def embedTwoIndexProofPayload
    {n L M answerBits : ℕ}
    (proof : Fin (n + L) → Fin (2 ^ answerBits)) :
    Fin M → Fin (2 ^ answerBits) :=
  fun j => if hj : j.1 < L then
    proof (Fin.natAdd n ⟨j.1, hj⟩)
  else 0

theorem commonTwoIndexQueryVerifier_accepts_iff
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (X : CircuitValueInput n)
    (R : AlgebraicTestRandom F Y (5 * B) 0 (2 ^ B) pivot)
    (proof : Fin (n + proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits)) :
    (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
      (constraintDegree := constraintDegree) (degreeBound := degreeBound)
      basis hh4 hBf hB hGateCardCommon hbits direction pivot).accepts X proof R ↔
      commonTwoIndexAccepts (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB X hGateCardCommon hbits direction pivot R
        (fun q => proof (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q)) := by
  rfl

theorem combineProof_embedTwoIndexProofPayload
    {n L M answerBits : ℕ} (hLM : L ≤ M)
    (input : ImplicitInput n answerBits)
    (proof : Fin (n + L) → Fin (2 ^ answerBits))
    (hinput : ∀ i : Fin n,
      proof (Fin.castAdd L i) = input i)
    (p : Fin (n + L)) :
    combineProof input (embedTwoIndexProofPayload proof)
        (Fin.castLE (Nat.add_le_add_left hLM n) p) = proof p := by
  induction p using Fin.addCases with
  | left i =>
      have hidx :
          Fin.castLE (Nat.add_le_add_left hLM n) (Fin.castAdd L i) =
            Fin.castAdd M i := by
        ext
        rfl
      rw [hidx]
      simpa [combineProof] using (hinput i).symm
  | right j =>
      have hidx :
          Fin.castLE (Nat.add_le_add_left hLM n) (Fin.natAdd n j) =
            Fin.natAdd n (Fin.castLE hLM j) := by
        ext
        rfl
      rw [hidx]
      simp [combineProof, embedTwoIndexProofPayload, j.isLt]

/-- Perfect completeness of the common verifier: for every instance `X` and input `y` in the
Circuit Value language there is a proof that, together with the encoding of `y`, is accepted on
every random string, provided the degree parameters satisfy the bounds for every instance. -/
theorem commonTwoIndexQueryVerifier_completeness
    {n B f answerBits assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (X : CircuitValueInput n)
    (y : ImplicitInput n 1)
    (hy : circuitValueLanguage n X y)
    (input : ImplicitInput n answerBits)
    (hinput : ∀ i, input i = Fin.castLE hbits (y i)) :
    ∃ proof : Fin (proofOracleLength F (5 * B) 1) → Fin (2 ^ answerBits),
      ∀ R, (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
        (constraintDegree := constraintDegree) (degreeBound := degreeBound)
        basis hh4 hBf hB hGateCardCommon hbits
        direction pivot).accepts X (combineProof input proof) R := by
  let D := StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2
  let hX := RouteDimension D
  have hXle : hX ≤ B := commonTwoIndexRouteDimension_le X hB
  have hXf : hX ≤ f := hXle.trans hBf
  let hNF := commonTwoIndexOneInputNodePerVar X
  let hLpos : 0 < 5 * hX := commonTwoIndexLayerPos X
  let inputPoint : Fin n → (Fin 1 → F) :=
    commonTwoIndexInputPoint basis hBf hB X
  have hinj : Function.Injective inputPoint := by
    exact commonTwoIndexInputPoint_injective basis hBf hB X
  have hGateCardX : Fintype.card ConstantGateType ≤ Fintype.card F :=
    (constantGateType_card_le_common (n := n)).trans hGateCardCommon
  let σ : Fin n → Bool := fun i => decide (y i = 1)
  change X.2.1.satByInput
    (fun i => decide (y (Fin.castLE X.1.2 i) = 1)) at hy
  have hD : D.eval σ D.output = true := by
    calc
      D.eval σ D.output = X.2.1.value
          (fun i => σ (Fin.castLE X.1.2 i)) X.2.1.output := by
        simpa [D] using
          (StraightLineBridge.inputPaddedTranslatedCircuit_eval_of_input
            X.2.1 X.1.2 σ)
      _ = true := by
        simpa [σ, PCP.Circuit.satByInput] using hy
  have houtput : (fanoutCircuit D).eval σ (fanoutCircuit D).output = true := by
    rw [fanoutCircuit_preserves_function]
    exact hD
  rcases canonicalTwoIndex_shortQueryTestVerifier_completeness
      (C := D) basis hh4 hXf hNF (commonTwoIndexRouteDimension_ge_five X)
      σ houtput hGateCardX hbits direction pivot hcard
      (hassignment X) (hdegree X)
      (by simpa [commonTwoIndexConstraintBound] using hconstraint X) with
    ⟨proofX, hinputX, hacceptX⟩
  have hLength : proofOracleLength F (5 * hX) 1 ≤ proofOracleLength F (5 * B) 1 := by
    exact proofOracleLength_one_mono (Nat.mul_le_mul_left 5 hXle)
  let localLength := proofOracleLength F (5 * hX) 1
  have hinputProof : ∀ i : Fin n,
      proofX (Fin.castAdd localLength i) = input i := by
    intro i
    calc
      proofX (Fin.castAdd localLength i) =
          binarySymbolEncode hbits (if σ i = true then 1 else 0) := hinputX i
      _ = Fin.castLE hbits (y i) := by
        have hyval : (y i).val = 0 ∨ (y i).val = 1 := by omega
        rcases hyval with hzero | hone
        · have hzero' : y i = 0 := Fin.ext hzero
          simp [binarySymbolEncode, σ, hzero']
        · have hone' : y i = 1 := Fin.ext hone
          simp [binarySymbolEncode, σ, hone']
      _ = input i := (hinput i).symm
  refine ⟨embedTwoIndexProofPayload proofX, ?_⟩
  intro R
  let rX : AlgebraicTestRandom F Y (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2)) pivot := by
    exact projectAlgebraicTestRandom pivot hLpos R
  let hRepeatX := shortQuerySlotOfRandom_repeat_spec inputPoint hinj
    direction pivot rX
  have haccX := hacceptX rX
  rw [shortQueryTestVerifier_accepts_iff] at haccX
  rcases haccX with ⟨localView, hlocalAccept, hlocalRead⟩
  let slotEquiv := commonTwoIndexSlotEquiv basis hBf hB direction pivot X R
  let N := Nat.card (shortQuerySlotOfRandom inputPoint direction pivot rX)
  let localM := Fintype.card (algebraicQuerySlot F (5 * hX) 0
      (Fintype.card (Fin hX → ZMod 2))) + 2 * Fintype.card F
  let commonM := Fintype.card (algebraicQuerySlot F (5 * B) 0 (2 ^ B)) +
    2 * Fintype.card F
  have hRepeatCommon : N * factorialQueryRepeat commonM N = factorialQueryCount commonM := by
    dsimp [N, commonM]
    exact shortQuerySlot_instance_repeat_to_common hXle inputPoint hinj
      direction pivot rX
  have hRepeatX' : N * factorialQueryRepeat localM N = factorialQueryCount localM := by
    simpa [N, localM] using hRepeatX
  let commonView : Fin N → Fin (2 ^ answerBits) :=
    fun s => localView (slotEquiv.symm s)
  have hpoint : commonTwoIndexInputPoint basis hBf hB X =
      twoIndexInputLocation D basis hXf hNF := by
    dsimp [commonTwoIndexInputPoint, D]
  rw [commonTwoIndexQueryVerifier_accepts_iff basis hh4 hBf hB hGateCardCommon hbits
    direction pivot X R (combineProof input (embedTwoIndexProofPayload proofX))]
  unfold commonTwoIndexAccepts
  refine ⟨commonView, ?_, ?_⟩
  · cases hpoint
    convert hlocalAccept using 1 <;> try rfl
    apply heq_of_eq
    funext s
    dsimp [commonView, slotEquiv, commonTwoIndexSlotEquiv]
    exact congrArg localView
      ((shortQuerySlotOfRandom_equivFin _ _ direction pivot _).symm_apply_apply s)
  · intro q
    let qPair := finProdFinEquiv.symm
      (Fin.cast hRepeatCommon.symm q)
    let qIndex := qPair.1
    let qLocal :=
      (shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX).symm
        qIndex
    have hNpos : 0 < N := by
      dsimp [N]
      exact shortQuerySlotOfRandom_card_pos inputPoint hinj direction pivot rX
    have hNleM : N ≤ localM := by
      dsimp [N, localM]
      exact shortQuerySlotOfRandom_card_le inputPoint hinj direction pivot rX
    have htpos : 0 < factorialQueryRepeat localM N := by
      rw [factorialQueryRepeat, factorialQueryCount]
      apply Nat.div_pos
      · exact Nat.le_of_dvd (Nat.factorial_pos localM)
          (Nat.dvd_factorial hNpos hNleM)
      · exact hNpos
    let qInner : Fin (factorialQueryCount localM) :=
      Fin.cast hRepeatX'
        (finProdFinEquiv (qIndex, ⟨0, htpos⟩))
    have hXpos : 0 < hX := by
      simpa [D] using
        (StraightLineBridge.inputPaddedTranslatedCircuit_routeDimension_pos
          X.2.1 X.1.2)
    let localPosition : Fin (n + localLength) :=
      shortQueryPositionOfRandom hLpos inputPoint direction pivot
        (structuredHNodes basis hXf)
        (fun j => wrappedDeBruijnLayerSuccessor hLpos j)
        (fun _ x => x)
        (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
        rX qLocal
    have hproofAt :
        (combineProof input (embedTwoIndexProofPayload proofX))
            (Fin.castLE (Nat.add_le_add_left hLength n) localPosition) =
          proofX localPosition := by
      exact combineProof_embedTwoIndexProofPayload hLength input proofX
        hinputProof localPosition
    have hquery :
        commonTwoIndexQueryPosition basis hBf hB direction pivot X R q =
          Fin.castLE (Nat.add_le_add_left hLength n) localPosition := by
      have hquery' :=
        commonTwoIndexQueryPosition_eq_local basis hBf hB direction pivot X R q
      dsimp only [commonTwoIndexQueryPosition] at hquery'
      exact hquery'
    have hread : proofX localPosition = localView qLocal := by
      have hqslot :
          (shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX).symm
              ((finProdFinEquiv.symm (Fin.cast hRepeatX.symm qInner)).1) = qLocal := by
        dsimp [qLocal]
        apply congrArg
          ((shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX).symm)
        change
          (finProdFinEquiv.symm
              (Fin.cast hRepeatX.symm
                (Fin.cast hRepeatX'
                  (finProdFinEquiv (qIndex, ⟨0, htpos⟩))))).1 = qIndex
        exact finProdFinEquiv_cast_fst hRepeatX hRepeatX' qIndex ⟨0, htpos⟩
      change proofX
          (shortQueryPositionOfRandom hLpos inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hLpos j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
            rX qLocal) = localView qLocal
      rw [← hqslot]
      have hread' := hlocalRead qInner
      change proofX
          (shortQueryPositionOfRandom hLpos inputPoint direction pivot
            (structuredHNodes basis hXf)
            (fun j => wrappedDeBruijnLayerSuccessor hLpos j)
            (fun _ x => x)
            (fun j x => structuredNeighborOneAt basis hXf (Nat.succ_pos 0) hXpos j.1 x)
            rX
            ((shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX).symm
              ((finProdFinEquiv.symm (Fin.cast hRepeatX.symm qInner)).1))) =
        localView
          ((shortQuerySlotOfRandom_equivFin inputPoint hinj direction pivot rX).symm
            ((finProdFinEquiv.symm (Fin.cast hRepeatX.symm qInner)).1)) at hread'
      exact hread'
    calc
      (combineProof input (embedTwoIndexProofPayload proofX))
          (commonTwoIndexQueryPosition basis hBf hB direction pivot X R q) =
          proofX localPosition := by rw [hquery, hproofAt]
      _ = localView qLocal := hread
      _ = commonRepeatedView hRepeatCommon commonView q := by
        rfl

end

end FanoutCircuit
end PCP.BGHSV04.TwoIndex
