import PCP.BGHSV04.Fanout.Circuit
import PCP.BGHSV04.Routing.Demand

/-!
# Balanced incidence padding for the fan-out circuit

The routing step of §6.1 of the paper needs every vertex of layer `0` to send and receive exactly
two packets. In the fan-out circuit `fanoutCircuit C` every node has at most two labeled outgoing
wire occurrences, and every gate has exactly two incoming ones. This file adds dummy incidences:
each non-gate node receives two dummy incoming slots, and these are matched (by a cardinality
argument) with the unused outgoing slots, so that in the padded incidence type `Padded C` every
node is the source of exactly two and the target of exactly two incidences. The node set is then
extended to a power of two (`PowerNode C`, each extra node carrying two self-loop incidences) and
identified with the bit words `PowerWord C` of length `⌈log₂ |ExpandedNode C|⌉`.

The main results express the padded incidences as a two-permutation routing demand: a pair of
permutations `p, q` and, at each node, a choice of which of its two outgoing slots goes to `p a`
and which to `q a` (`exists_padded_twoPermutationRoutingDemand` and its power-of-two and word
versions).
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutPadding

noncomputable section

open Classical

open FanoutCircuit

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The fan-out circuit of `C`, whose nodes are routed. -/
abbrev D (C : Circuit nNodes nVars) := fanoutCircuit C
/-- The nodes of the fan-out circuit, `Fin |ExpandedNode C|`. -/
abbrev Node (C : Circuit nNodes nVars) := Fin (Fintype.card (ExpandedNode C))
/-- The actual incidences of the fan-out circuit: one for each input slot of each gate. -/
abbrev Actual (C : Circuit nNodes nVars) := CircuitInputIncidence (D C)

/-- The dummy incoming slots: two at each node that is not a gate. -/
abbrev DummyTarget (C : Circuit nNodes nVars) := {v : Node C // v ∉ (D C).gates} × Fin 2

/-- The unused outgoing slots: `2 - wireOutDegree v` of them at each node `v`. -/
abbrev Deficit (C : Circuit nNodes nVars) :=
  Σ v : Node C, Fin (2 - wireOutDegree (D C) v)

lemma expanded_wireOutDegree_le_two (v : Node C) :
    wireOutDegree (D C) v ≤ 2 := by
  exact fanoutCircuit_wireOutDegree_le_two C v

lemma actual_card : Fintype.card (Actual C) = 2 * (D C).gates.card := by
  simp [Actual, CircuitInputIncidence, Nat.mul_comm]

lemma dummyTarget_card : Fintype.card (DummyTarget C) =
    (Fintype.card (Node C) - (D C).gates.card) * 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.card_subtype_compl
    (p := fun v : Node C => v ∈ (D C).gates)]
  rw [Fintype.card_subtype]
  simp []

lemma deficit_card : Fintype.card (Deficit C) =
    (Fintype.card (Node C) - (D C).gates.card) * 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hdegree : ∀ v : Node C, wireOutDegree (D C) v ≤ 2 :=
    expanded_wireOutDegree_le_two C
  have hsum : ∑ v : Node C, wireOutDegree (D C) v = 2 * (D C).gates.card :=
    sum_wireOutDegree (D C)
  have hle : (∑ v : Node C, wireOutDegree (D C) v) ≤ ∑ _v : Node C, 2 := by
    exact Finset.sum_le_sum (fun v _ => hdegree v)
  have hsum_sub : ∑ v : Node C, (2 - wireOutDegree (D C) v) =
      (∑ _v : Node C, 2) - ∑ v : Node C, wireOutDegree (D C) v := by
    have hsum_add :
        (∑ v : Node C, wireOutDegree (D C) v) +
            ∑ v : Node C, (2 - wireOutDegree (D C) v) =
          ∑ _v : Node C, 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => by
        have hv := hdegree v
        omega)
    omega
  rw [hsum_sub, hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  simpa [Nat.mul_comm] using
    (Nat.mul_sub_right_distrib (Fintype.card (ExpandedNode C)) (D C).gates.card 2).symm

/-- A bijection between unused outgoing slots and dummy incoming slots; both types have
`2 · (#nodes - #gates)` elements. The bijection is not specified further. -/
noncomputable def deficit_dummy_equiv : Deficit C ≃ DummyTarget C := by
  apply Fintype.equivOfCardEq
  rw [deficit_card, dummyTarget_card]

/-- The padded incidences: actual incidences together with dummy incidences, each dummy incoming
slot being joined to the unused outgoing slot matched to it by `deficit_dummy_equiv`. -/
abbrev Padded := Actual C ⊕ DummyTarget C

/-- The extra nodes that bring the node count up to `2 ^ ⌈log₂ |ExpandedNode C|⌉`. -/
abbrev PowerComplement :=
  Fin (2 ^ Nat.clog 2 (Fintype.card (ExpandedNode C)) -
    Fintype.card (ExpandedNode C))

/-- The nodes of the fan-out circuit together with the extra nodes of `PowerComplement C`. -/
abbrev PowerNode := Node C ⊕ PowerComplement C

/-- The incidences on `PowerNode C`: the padded incidences, and two self-loops at each extra
node. -/
abbrev PowerIncidence := Padded C ⊕ (PowerComplement C × Fin 2)

/-- Bit words of length `⌈log₂ |ExpandedNode C|⌉`, the vertices of one layer of the wrapped de
Bruijn graph. -/
abbrev PowerWord := Fin (Nat.clog 2 (Fintype.card (ExpandedNode C))) → Bool

/-- The source node of a padded incidence; for a dummy incidence, the node of its matched unused
outgoing slot. -/
def paddedSource : Padded C → Node C
  | Sum.inl e => incidenceSource (D C) e
  | Sum.inr d => (deficit_dummy_equiv C).symm d |>.1

/-- The target node of a padded incidence; for a dummy incidence, the non-gate node of its dummy
incoming slot. -/
def paddedTarget : Padded C → Node C
  | Sum.inl e => incidenceTarget (D C) e
  | Sum.inr d => d.1.1

/-- The source of an incidence on `PowerNode C`. -/
def powerSource : PowerIncidence C → PowerNode C
  | Sum.inl e => Sum.inl (paddedSource C e)
  | Sum.inr e => Sum.inr e.1

/-- The target of an incidence on `PowerNode C`. -/
def powerTarget : PowerIncidence C → PowerNode C
  | Sum.inl e => Sum.inl (paddedTarget C e)
  | Sum.inr e => Sum.inr e.1

/-- An identification of `PowerNode C` with the bit words `PowerWord C`; both have
`2 ^ ⌈log₂ |ExpandedNode C|⌉` elements. The bijection is not specified further. -/
noncomputable def powerNodeWordEquiv : PowerNode C ≃ PowerWord C := by
  apply Fintype.equivOfCardEq
  have hnode : Fintype.card (PowerNode C) =
      Fintype.card (ExpandedNode C) +
        (2 ^ Nat.clog 2 (Fintype.card (ExpandedNode C)) -
          Fintype.card (ExpandedNode C)) := by
    simp only [PowerNode, PowerComplement, Fintype.card_sum, Fintype.card_fin]
  have hword : Fintype.card (PowerWord C) =
      2 ^ Nat.clog 2 (Fintype.card (ExpandedNode C)) := by
    simp only [PowerWord, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hnode, hword]
  have hle : Fintype.card (ExpandedNode C) ≤
      2 ^ Nat.clog 2 (Fintype.card (ExpandedNode C)) :=
    Nat.le_pow_clog (by omega) _
  exact Nat.add_sub_of_le hle

/-- The actual incidences with source `v`. -/
abbrev ActualSourceFiber (v : Node C) :=
  {e : Actual C // incidenceSource (D C) e = v}

/-- The dummy incidences with source `v`. -/
abbrev DummySourceFiber (v : Node C) :=
  {d : DummyTarget C // ((deficit_dummy_equiv C).symm d).1 = v}

/-- The padded incidences with source `v`. -/
abbrev PaddedSourceFiber (v : Node C) :=
  {e : Padded C // paddedSource C e = v}

/-- The actual incidences with target `v`. -/
abbrev ActualTargetFiber (v : Node C) :=
  {e : Actual C // incidenceTarget (D C) e = v}

/-- The dummy incidences with target `v`. -/
abbrev DummyTargetFiber (v : Node C) :=
  {d : DummyTarget C // d.1.1 = v}

/-- The padded incidences with target `v`. -/
abbrev PaddedTargetFiber (v : Node C) :=
  {e : Padded C // paddedTarget C e = v}

lemma finCast_eq_ndrec {n m : ℕ} (h : n = m) (i : Fin n) :
    Fin.cast h i = Eq.ndrec i h := by
  cases h
  rfl

set_option maxHeartbeats 1000000 in
/-- The dummy incidences with source `v` correspond to the `2 - wireOutDegree v` unused outgoing
slots at `v`. -/
noncomputable def deficitFiberEquiv (v : Node C) :
    Fin (2 - wireOutDegree (D C) v) ≃ DummySourceFiber C v where
  toFun k := ⟨(deficit_dummy_equiv C) ⟨v, k⟩, by
    rw [(deficit_dummy_equiv C).symm_apply_apply]⟩
  invFun d := Fin.cast
      (congrArg (fun x : Node C => 2 - wireOutDegree (D C) x) d.2)
      ((deficit_dummy_equiv C).symm d.1).2
  left_inv k := by
    apply Fin.ext
    have h := (deficit_dummy_equiv C).symm_apply_apply
      (⟨v, k⟩ : Deficit C)
    simpa [Fin.cast] using
      congrArg (fun z : Deficit C => z.2.val) h
  right_inv d := by
    let w := (deficit_dummy_equiv C).symm d.1
    let h := congrArg (fun x : Node C => 2 - wireOutDegree (D C) x) d.2
    have hw : w = ⟨v, Fin.cast h w.2⟩ := by
      apply Sigma.ext d.2
      change w.2 ≍ Fin.cast h w.2
      have hcast := finCast_eq_ndrec h w.2
      rw [hcast]
      exact (eqRec_heq
        (φ := fun m : ℕ => Fin m) h w.2).symm
    apply Subtype.ext
    apply (deficit_dummy_equiv C).symm.injective
    rw [(deficit_dummy_equiv C).symm_apply_apply]
    exact hw.symm

/-- The padded source fiber of `v` splits into its actual and dummy parts. -/
noncomputable def paddedSourceFiberEquiv (v : Node C) :
    ActualSourceFiber C v ⊕ DummySourceFiber C v ≃ PaddedSourceFiber C v where
  toFun e := match e with
    | Sum.inl a => ⟨Sum.inl a.1, by simpa [paddedSource] using a.2⟩
    | Sum.inr d => ⟨Sum.inr d.1, by simpa [paddedSource] using d.2⟩
  invFun e := by
    cases e with
    | mk e he =>
      cases e with
      | inl a => exact Sum.inl ⟨a, he⟩
      | inr d => exact Sum.inr ⟨d, he⟩
  left_inv e := by
    cases e with
    | inl a => rfl
    | inr d => rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    cases e with
    | inl a => rfl
    | inr d => rfl

lemma actualSourceFiber_card (v : Node C) :
    Fintype.card (ActualSourceFiber C v) = wireOutDegree (D C) v := by
  rw [Fintype.card_subtype]
  rfl

lemma dummySourceFiber_card (v : Node C) :
    Fintype.card (DummySourceFiber C v) = 2 - wireOutDegree (D C) v := by
  rw [← Fintype.card_congr (deficitFiberEquiv C v)]
  simp

lemma paddedSourceFiber_card (v : Node C) :
    Fintype.card (PaddedSourceFiber C v) = 2 := by
  rw [← Fintype.card_congr (paddedSourceFiberEquiv C v), Fintype.card_sum,
    actualSourceFiber_card, dummySourceFiber_card]
  have hv := expanded_wireOutDegree_le_two C v
  omega

/-- The padded target fiber of `v` splits into its actual and dummy parts. -/
noncomputable def paddedTargetFiberEquiv (v : Node C) :
    ActualTargetFiber C v ⊕ DummyTargetFiber C v ≃ PaddedTargetFiber C v where
  toFun e := match e with
    | Sum.inl a => ⟨Sum.inl a.1, by simpa [paddedTarget] using a.2⟩
    | Sum.inr d => ⟨Sum.inr d.1, by simpa [paddedTarget] using d.2⟩
  invFun e := by
    cases e with
    | mk e he =>
      cases e with
      | inl a => exact Sum.inl ⟨a, he⟩
      | inr d => exact Sum.inr ⟨d, he⟩
  left_inv e := by
    cases e with
    | inl a => rfl
    | inr d => rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    cases e with
    | inl a => rfl
    | inr d => rfl

lemma actualTargetFiber_card (v : Node C) :
    Fintype.card (ActualTargetFiber C v) = wireInDegree (D C) v := by
  rw [Fintype.card_subtype]
  rfl

/-- A non-gate node `v` has exactly the two dummy incoming slots `(v, 0)` and `(v, 1)`. -/
noncomputable def dummyTargetFiberEquiv {v : Node C}
    (hv : v ∉ (D C).gates) : Fin 2 ≃ DummyTargetFiber C v where
  toFun j := ⟨⟨⟨v, hv⟩, j⟩, rfl⟩
  invFun d := d.1.2
  left_inv j := rfl
  right_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact d.2.symm
    · rfl

lemma dummyTargetFiber_card (v : Node C) :
    Fintype.card (DummyTargetFiber C v) = if v ∈ (D C).gates then 0 else 2 := by
  by_cases hv : v ∈ (D C).gates
  · have hempty : IsEmpty (DummyTargetFiber C v) := ⟨fun d => by
      apply d.1.1.2
      simpa [d.2] using hv⟩
    simp [hv]
  · simp only [ite_eq_right hv]
    rw [← Fintype.card_congr (dummyTargetFiberEquiv C hv)]
    simp

lemma paddedTargetFiber_card (v : Node C) :
    Fintype.card (PaddedTargetFiber C v) = 2 := by
  rw [← Fintype.card_congr (paddedTargetFiberEquiv C v), Fintype.card_sum,
    actualTargetFiber_card, dummyTargetFiber_card]
  rw [wireInDegree_eq_two_or_zero]
  by_cases hv : v ∈ (D C).gates <;> simp [hv]

/-- The padded incidences form a two-permutation routing demand: there are permutations `p, q`
of the nodes and an injective labeling `slot a j` of the two outgoing incidences of each node `a`
such that the incidence `slot a (branch a)` ends at `p a` and the other one ends at `q a`. -/
theorem exists_padded_twoPermutationRoutingDemand :
    ∃ p q : Node C → Node C,
      Function.Bijective p ∧ Function.Bijective q ∧
        ∃ slot : Node C → Fin 2 → Padded C,
          (∀ a j, paddedSource C (slot a j) = a) ∧
            Function.Injective (fun z : Node C × Fin 2 => slot z.1 z.2) ∧
            ∃ branch : Node C → Fin 2,
              (∀ a, paddedTarget C (slot a (branch a)) = p a) ∧
                (∀ a, paddedTarget C
                    (slot a (routingDemandOtherBranch (branch a))) = q a) := by
  have hsource : ∀ a : Node C,
      (Finset.univ.filter (fun e : Padded C => paddedSource C e = a)).card = 2 := by
    intro a
    simpa only [Fintype.card_subtype] using paddedSourceFiber_card C a
  have htarget : ∀ b : Node C,
      (Finset.univ.filter (fun e : Padded C => paddedTarget C e = b)).card ≤ 2 := by
    intro b
    have hcard := paddedTargetFiber_card C b
    rw [Fintype.card_subtype] at hcard
    omega
  exact exists_twoPermutationRoutingDemand_of_incidence
    (paddedSource C) (paddedTarget C) (Equiv.refl (Node C)) (Equiv.refl (Node C))
    hsource htarget

/-- `exists_padded_twoPermutationRoutingDemand` on `PowerNode C`. In the proof, `p` and `q` fix
the extra nodes, whose two outgoing incidences are their self-loops. -/
theorem exists_powerTwo_twoPermutationRoutingDemand :
    ∃ p q : PowerNode C → PowerNode C,
      Function.Bijective p ∧ Function.Bijective q ∧
        ∃ slot : PowerNode C → Fin 2 → PowerIncidence C,
          (∀ a j, powerSource C (slot a j) = a) ∧
            Function.Injective (fun z : PowerNode C × Fin 2 => slot z.1 z.2) ∧
            ∃ branch : PowerNode C → Fin 2,
              (∀ a, powerTarget C (slot a (branch a)) = p a) ∧
                (∀ a, powerTarget C
                    (slot a (routingDemandOtherBranch (branch a))) = q a) := by
  obtain ⟨p, q, hp, hq, slot, hslot, hslot_inj, branch, hpbranch, hqbranch⟩ :=
    exists_padded_twoPermutationRoutingDemand C
  let p' : PowerNode C → PowerNode C :=
    Sum.map p (id : PowerComplement C → PowerComplement C)
  let q' : PowerNode C → PowerNode C :=
    Sum.map q (id : PowerComplement C → PowerComplement C)
  let slot' : PowerNode C → Fin 2 → PowerIncidence C := fun a j =>
    match a with
    | Sum.inl v => Sum.inl (slot v j)
    | Sum.inr c => Sum.inr (c, j)
  let branch' : PowerNode C → Fin 2 := fun a =>
    match a with
    | Sum.inl v => branch v
    | Sum.inr _ => 0
  have hp' : Function.Bijective p' := by
    change Function.Bijective (Sum.map p (id : PowerComplement C → PowerComplement C))
    exact Function.Bijective.sumMap hp Function.bijective_id
  have hq' : Function.Bijective q' := by
    change Function.Bijective (Sum.map q (id : PowerComplement C → PowerComplement C))
    exact Function.Bijective.sumMap hq Function.bijective_id
  have hslot'_inj : Function.Injective (fun z : PowerNode C × Fin 2 =>
      slot' z.1 z.2) := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ h
    rcases a with v | c
    · rcases a' with v' | c'
      · have h' : slot v j = slot v' j' := by
          exact Sum.inl.inj h
        have hz := hslot_inj
          (show (fun z : Node C × Fin 2 => slot z.1 z.2) (v, j) =
            (fun z : Node C × Fin 2 => slot z.1 z.2) (v', j') from h')
        exact congrArg (fun z : Node C × Fin 2 =>
          ((Sum.inl z.1 : PowerNode C), z.2)) hz
      · cases h
    · rcases a' with v' | c'
      · cases h
      · have h' : (c, j) = (c', j') := by
          exact Sum.inr.inj h
        exact congrArg (fun z : PowerComplement C × Fin 2 =>
          ((Sum.inr z.1 : PowerNode C), z.2)) h'
  refine ⟨p', q', hp', hq', slot', ?_, hslot'_inj, branch', ?_, ?_⟩
  · intro a j
    cases a with
    | inl v =>
        simpa [slot', powerSource] using
          congrArg (fun x : Node C => (Sum.inl x : PowerNode C)) (hslot v j)
    | inr c => rfl
  · intro a
    cases a with
    | inl v =>
        simpa [slot', branch', powerTarget, p'] using
          congrArg (fun x : Node C => (Sum.inl x : PowerNode C)) (hpbranch v)
    | inr c => rfl
  · intro a
    cases a with
    | inl v =>
        simpa [slot', branch', powerTarget, q'] using
          congrArg (fun x : Node C => (Sum.inl x : PowerNode C)) (hqbranch v)
    | inr c => rfl

/-- The two-permutation routing demand transported to bit words through `powerNodeWordEquiv`;
this is the demand routed on the wrapped de Bruijn graph. -/
theorem exists_powerTwoWord_twoPermutationRoutingDemand :
    ∃ p q : PowerWord C ≃ PowerWord C,
        ∃ slot : PowerWord C → Fin 2 → PowerIncidence C,
          (∀ a j, powerSource C (slot a j) =
            (powerNodeWordEquiv C).symm a) ∧
          Function.Injective (fun z : PowerWord C × Fin 2 => slot z.1 z.2) ∧
          ∃ branch : PowerWord C → Fin 2,
            (∀ a, powerTarget C (slot a (branch a)) =
                (powerNodeWordEquiv C).symm (p a)) ∧
              (∀ a, powerTarget C
                  (slot a (routingDemandOtherBranch (branch a))) =
                (powerNodeWordEquiv C).symm (q a)) := by
  obtain ⟨p, q, hp, hq, slot, hslot, hslot_inj, branch, hpbranch, hqbranch⟩ :=
    exists_powerTwo_twoPermutationRoutingDemand C
  let e := powerNodeWordEquiv C
  let pWord : PowerWord C → PowerWord C := fun a => e (p (e.symm a))
  let qWord : PowerWord C → PowerWord C := fun a => e (q (e.symm a))
  let slotWord : PowerWord C → Fin 2 → PowerIncidence C := fun a j =>
    slot (e.symm a) j
  let branchWord : PowerWord C → Fin 2 := fun a => branch (e.symm a)
  have hpWord : Function.Bijective pWord := by
    simpa [pWord] using e.bijective.comp (hp.comp e.symm.bijective)
  have hqWord : Function.Bijective qWord := by
    simpa [qWord] using e.bijective.comp (hq.comp e.symm.bijective)
  have hslotWord_inj : Function.Injective (fun z : PowerWord C × Fin 2 =>
      slotWord z.1 z.2) := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ h
    have h' : (e.symm a, j) = (e.symm a', j') := by
      apply hslot_inj
      simpa [slotWord] using h
    have ha : a = a' := e.symm.injective (congrArg Prod.fst h')
    have hj : j = j' := congrArg Prod.snd h'
    exact Prod.ext ha hj
  refine ⟨Equiv.ofBijective pWord hpWord, Equiv.ofBijective qWord hqWord,
    slotWord, ?_, hslotWord_inj, branchWord, ?_, ?_⟩
  · intro a j
    simpa [slotWord, e] using hslot (e.symm a) j
  · intro a
    simpa [slotWord, branchWord, e, pWord] using hpbranch (e.symm a)
  · intro a
    simpa [slotWord, branchWord, e, qWord] using hqbranch (e.symm a)

end

end FanoutPadding
end PCP.BGHSV04.TwoIndex
