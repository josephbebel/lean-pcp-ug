import PCP.BGHSV04.Routing.EdgePath
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole

/-!
# §6.1: splitting a two-regular wire demand into two permutations

The packet-routing theorem of §6.1 routes two permutations of the layer-0 vertices.  A wire demand
in which every source has two outgoing slots and every target receives at most two wires is a
bipartite multigraph: the two outgoing slots of a source remain distinct even when they have the
same target.  This file proves that such a demand is the union of two permutations
(`exists_twoPermutationRoutingDemand`), by Hall's theorem applied to the demand, which is exactly
two-regular because the source slots number `2n`.

The decomposition is also stated for separate finite source and target types
(`exists_twoPermutationRoutingDemand_of_equiv`) and for a finite type of wires with source and
target maps (`exists_twoPermutationRoutingDemand_of_incidence`).  Converting a circuit into such a
wire demand is not part of this file.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The two target choices attached to a source vertex. -/
def routingDemandNeighbor {n : ℕ} (d : Fin n → Fin 2 → Fin n) (a : Fin n) :
    Finset (Fin n) :=
  Finset.univ.image (d a)

/-- The labeled source slots `(a, j)` whose target `d a j` is `b`: the incidences of the demand
multigraph at `b`. -/
def routingDemandIncidence {n : ℕ} (d : Fin n → Fin 2 → Fin n) (b : Fin n) :
    Finset (Fin n × Fin 2) :=
  Finset.univ.filter (fun x => d x.1 x.2 = b)

/-- The other one of the two slots of a source. -/
def routingDemandOtherBranch (j : Fin 2) : Fin 2 :=
  if j = 0 then 1 else 0

lemma routingDemandOtherBranch_ne (j : Fin 2) :
    routingDemandOtherBranch j ≠ j := by
  fin_cases j <;> decide

/-- An incoming bound of two is exact: if every target receives at most two of the `2n` labeled
source slots, it receives exactly two, since the slots account for all `2n` incidences. -/
theorem routingDemand_exact_of_atMostTwo {n : ℕ}
    (d : Fin n → Fin 2 → Fin n)
    (hbound : ∀ b, (routingDemandIncidence d b).card ≤ 2) :
    ∀ b, (routingDemandIncidence d b).card = 2 := by
  let fiber : Fin n → ℕ := fun b => (routingDemandIncidence d b).card
  have hcard :
      (Finset.univ : Finset (Fin n × Fin 2)).card =
        ∑ b ∈ (Finset.univ : Finset (Fin n)), fiber b := by
    apply Finset.card_eq_sum_card_fiberwise
    intro z hz
    simp
  have hsum : (∑ b : Fin n, fiber b) = 2 * n := by
    have hcard' := hcard
    simp only [ Finset.card_univ] at hcard'
    simpa [fiber, Nat.mul_comm] using hcard'.symm
  have hsum_const : (∑ b : Fin n, 2) = 2 * n := by
    simp
    omega
  have hle : ∀ b ∈ (Finset.univ : Finset (Fin n)), fiber b ≤ 2 := by
    intro b hb
    exact hbound b
  have hsum_eq : (∑ b : Fin n, fiber b) = ∑ b : Fin n, 2 := by
    omega
  intro b
  by_contra hne
  have hlt : fiber b < 2 := by
    have hle' := hle b (Finset.mem_univ b)
    have hne' : fiber b ≠ 2 := by simpa [fiber] using hne
    omega
  have hstrict :
      (∑ b : Fin n, fiber b) < ∑ b : Fin n, 2 := by
    exact Finset.sum_lt_sum hle ⟨b, Finset.mem_univ _, hlt⟩
  omega

/-- Exact two-regularity implies Hall's condition: every set `s` of sources has at least `|s|`
targets. -/
lemma routingDemand_hall {n : ℕ} (d : Fin n → Fin 2 → Fin n)
    (hdeg : ∀ b, (routingDemandIncidence d b).card = 2) :
    ∀ s : Finset (Fin n),
      s.card ≤ (s.biUnion (routingDemandNeighbor d)).card := by
  intro s
  let slots : Finset (Fin n × Fin 2) := s ×ˢ (Finset.univ : Finset (Fin 2))
  let target : Fin n × Fin 2 → Fin n := fun x => d x.1 x.2
  have hfiber : ∀ b ∈ Finset.image target slots,
      (slots.filter (fun x => target x = b)).card ≤ 2 := by
    intro b hb
    have hsub : slots.filter (fun x => target x = b) ⊆
        routingDemandIncidence d b := by
      intro x hx
      have hxfilter : x ∈ slots ∧ target x = b := Finset.mem_filter.mp hx
      simp only [routingDemandIncidence, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxfilter.2
    calc
      (slots.filter (fun x => target x = b)).card ≤
          (routingDemandIncidence d b).card := Finset.card_le_card hsub
      _ = 2 := hdeg b
  have hcount :=
    Finset.card_le_mul_card_image slots 2 hfiber
  have himage :
      Finset.image target slots = s.biUnion (routingDemandNeighbor d) := by
    ext b
    simp [slots, target, routingDemandNeighbor]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcount
  rw [himage] at hcount
  omega

/-- For a choice `p a` of one target of each source, a slot of `a` whose target is `p a`. -/
def routingDemandSelectedBranch {n : ℕ} (d : Fin n → Fin 2 → Fin n)
    (p : Fin n → Fin n)
    (hp : ∀ a, p a ∈ routingDemandNeighbor d a) (a : Fin n) : Fin 2 :=
  Classical.choose (Finset.mem_image.mp (hp a))

lemma routingDemandSelectedBranch_spec {n : ℕ} (d : Fin n → Fin 2 → Fin n)
    (p : Fin n → Fin n)
    (hp : ∀ a, p a ∈ routingDemandNeighbor d a) (a : Fin n) :
    d a (routingDemandSelectedBranch d p hp a) = p a :=
  (Classical.choose_spec (Finset.mem_image.mp (hp a))).2

/-- The target of the slot of `a` other than `routingDemandSelectedBranch d p hp a`. -/
def routingDemandOtherTarget {n : ℕ} (d : Fin n → Fin 2 → Fin n)
    (p : Fin n → Fin n)
    (hp : ∀ a, p a ∈ routingDemandNeighbor d a) (a : Fin n) : Fin n :=
  d a (routingDemandOtherBranch (routingDemandSelectedBranch d p hp a))

lemma routingDemandOtherTarget_mem {n : ℕ} (d : Fin n → Fin 2 → Fin n)
    (p : Fin n → Fin n)
    (hp : ∀ a, p a ∈ routingDemandNeighbor d a) (a : Fin n) :
    routingDemandOtherTarget d p hp a = d a 0 ∨
      routingDemandOtherTarget d p hp a = d a 1 := by
  have h : routingDemandSelectedBranch d p hp a = 0 ∨
      routingDemandSelectedBranch d p hp a = 1 := by
    omega
  rcases h with h | h
  · right
    simp [routingDemandOtherTarget, routingDemandOtherBranch, h]
  · left
    simp [routingDemandOtherTarget, routingDemandOtherBranch, h]

lemma routingDemandOtherTarget_injective {n : ℕ} (d : Fin n → Fin 2 → Fin n)
    (hdeg : ∀ b, (routingDemandIncidence d b).card = 2)
    (p : Fin n → Fin n) (hp_inj : Function.Injective p)
    (hp : ∀ a, p a ∈ routingDemandNeighbor d a) :
    Function.Injective (routingDemandOtherTarget d p hp) := by
  have hp_surj : Function.Surjective p := Finite.surjective_of_injective hp_inj
  intro a a' haa'
  by_contra hne
  obtain ⟨c, hcp⟩ := hp_surj (routingDemandOtherTarget d p hp a)
  let x : Fin n × Fin 2 :=
    (a, routingDemandOtherBranch (routingDemandSelectedBranch d p hp a))
  let x' : Fin n × Fin 2 :=
    (a', routingDemandOtherBranch (routingDemandSelectedBranch d p hp a'))
  let y : Fin n × Fin 2 :=
    (c, routingDemandSelectedBranch d p hp c)
  have hx : x ∈ routingDemandIncidence d (routingDemandOtherTarget d p hp a) := by
    simp only [x, routingDemandIncidence, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hx' : x' ∈ routingDemandIncidence d (routingDemandOtherTarget d p hp a) := by
    simp only [x', routingDemandIncidence, Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      d a' (routingDemandOtherBranch (routingDemandSelectedBranch d p hp a')) =
          routingDemandOtherTarget d p hp a' := rfl
      _ = routingDemandOtherTarget d p hp a := haa'.symm
  have hy : y ∈ routingDemandIncidence d (routingDemandOtherTarget d p hp a) := by
    simp only [y, routingDemandIncidence, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [routingDemandSelectedBranch_spec d p hp c, hcp]
  have hxx' : x ≠ x' := by
    intro h
    exact hne (congrArg Prod.fst h)
  have hxy : x ≠ y := by
    intro h
    have hac : a = c := congrArg Prod.fst h
    have hbranch := congrArg Prod.snd h
    subst c
    exact routingDemandOtherBranch_ne _ hbranch
  have hx'y : x' ≠ y := by
    intro h
    have ha'c : a' = c := congrArg Prod.fst h
    have hbranch := congrArg Prod.snd h
    subst c
    exact routingDemandOtherBranch_ne _ hbranch
  have hthree : ({x, x', y} : Finset (Fin n × Fin 2)).card = 3 := by
    simp [hxx', hxy, hx'y]
  have hsub : ({x, x', y} : Finset (Fin n × Fin 2)) ⊆
      routingDemandIncidence d (routingDemandOtherTarget d p hp a) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hx'
    · exact hy
  have hle := Finset.card_le_card hsub
  rw [hthree, hdeg] at hle
  omega

/-- A labeled wire demand `d : Fin n → Fin 2 → Fin n` in which every target receives at most two
slots is the union of two permutation demands: there are bijections `p, q` and a choice of slot
`slot a` with `d a (slot a) = p a` and `d a (other slot) = q a`. -/
theorem exists_twoPermutationRoutingDemand {n : ℕ}
    (d : Fin n → Fin 2 → Fin n)
    (hbound : ∀ b, (routingDemandIncidence d b).card ≤ 2) :
    ∃ p q : Fin n → Fin n,
      Function.Bijective p ∧ Function.Bijective q ∧
        ∃ slot : Fin n → Fin 2,
          (∀ a, d a (slot a) = p a) ∧
          (∀ a, d a (routingDemandOtherBranch (slot a)) = q a) := by
  have hdeg := routingDemand_exact_of_atMostTwo d hbound
  have hall := routingDemand_hall d hdeg
  obtain ⟨p, hp_inj, hp_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (routingDemandNeighbor d)).mp hall
  let q : Fin n → Fin n := routingDemandOtherTarget d p hp_mem
  have hp_surj : Function.Surjective p := Finite.surjective_of_injective hp_inj
  have hq_inj := routingDemandOtherTarget_injective d hdeg p hp_inj hp_mem
  have hq_surj : Function.Surjective q := Finite.surjective_of_injective hq_inj
  refine ⟨p, q, ⟨hp_inj, hp_surj⟩, ⟨hq_inj, hq_surj⟩,
    routingDemandSelectedBranch d p hp_mem, ?_, ?_⟩
  · intro a
    exact routingDemandSelectedBranch_spec d p hp_mem a
  · intro a
    rfl

/-- `exists_twoPermutationRoutingDemand` for separate finite source and target types `α` and `β`,
each in bijection with `Fin n`.

The wire relation of a circuit is bipartite: a source gate emits the wire and a target gate
consumes it.  Separate types for the two sides avoid forcing variable nodes or other non-gates
into the set of layer-0 gates. -/
theorem exists_twoPermutationRoutingDemand_of_equiv
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {n : ℕ}
    (sourceEquiv : α ≃ Fin n) (targetEquiv : β ≃ Fin n) (d : α → Fin 2 → β)
    (hdeg : ∀ b, (Finset.univ.filter (fun z : α × Fin 2 =>
      d z.1 z.2 = b)).card ≤ 2) :
    ∃ p q : α → β,
      Function.Bijective p ∧ Function.Bijective q ∧
        ∃ slot : α → Fin 2,
          (∀ a, d a (slot a) = p a) ∧
          (∀ a, d a (routingDemandOtherBranch (slot a)) = q a) := by
  let d' : Fin n → Fin 2 → Fin n := fun a j => targetEquiv (d (sourceEquiv.symm a) j)
  have hdeg' : ∀ b, (routingDemandIncidence d' b).card ≤ 2 := by
    intro b
    have hcard :
        (Finset.univ.filter (fun z : α × Fin 2 =>
          d z.1 z.2 = targetEquiv.symm b)).card =
        (routingDemandIncidence d' b).card := by
      apply Finset.card_bij
        (s := Finset.univ.filter (fun z : α × Fin 2 =>
          d z.1 z.2 = targetEquiv.symm b))
        (t := routingDemandIncidence d' b)
        (fun z _ => (sourceEquiv z.1, z.2))
      · intro z hz
        simp only [routingDemandIncidence, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hz' := (Finset.mem_filter.mp hz).2
        simpa [d'] using congrArg targetEquiv hz'
      · intro z₁ hz₁ z₂ hz₂ h
        apply Prod.ext
        · exact sourceEquiv.injective (congrArg (fun x : Fin n × Fin 2 => x.1) h)
        · exact congrArg (fun x : Fin n × Fin 2 => x.2) h
      · intro z hz
        have hz' := (Finset.mem_filter.mp hz).2
        have hz'' : d (sourceEquiv.symm z.1) z.2 = targetEquiv.symm b := by
          simpa [d'] using congrArg targetEquiv.symm hz'
        refine ⟨(sourceEquiv.symm z.1, z.2), ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hz''⟩
        · simp
    rw [← hcard]
    exact hdeg (targetEquiv.symm b)
  obtain ⟨p', q', hp', hq', slot', hpspec', hqspec'⟩ :=
    exists_twoPermutationRoutingDemand d' hdeg'
  let p : α → β := fun a => targetEquiv.symm (p' (sourceEquiv a))
  let q : α → β := fun a => targetEquiv.symm (q' (sourceEquiv a))
  let slot : α → Fin 2 := fun a => slot' (sourceEquiv a)
  refine ⟨p, q, ?_, ?_, slot, ?_, ?_⟩
  · simpa [p] using targetEquiv.symm.bijective.comp (hp'.comp sourceEquiv.bijective)
  · simpa [q] using targetEquiv.symm.bijective.comp (hq'.comp sourceEquiv.bijective)
  · intro a
    simpa [d', p, slot] using congrArg targetEquiv.symm (hpspec' (sourceEquiv a))
  · intro a
    simpa [d', q, slot] using congrArg targetEquiv.symm (hqspec' (sourceEquiv a))

/-- `exists_twoPermutationRoutingDemand_of_equiv` for a finite type `I` of wires with maps `source`
and `target`: if every source has exactly two wires and every target at most two, the wires can be
labeled `slot a j` (injectively, with `source (slot a j) = a`) so that one wire of each source
follows a bijection `p` and the other a bijection `q`. -/
theorem exists_twoPermutationRoutingDemand_of_incidence
    {I α β : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {n : ℕ}
    (source : I → α) (target : I → β)
    (sourceEquiv : α ≃ Fin n) (targetEquiv : β ≃ Fin n)
    (hsource : ∀ a, (Finset.univ.filter (fun e : I => source e = a)).card = 2)
    (htarget : ∀ b, (Finset.univ.filter (fun e : I => target e = b)).card ≤ 2) :
    ∃ p q : α → β,
      Function.Bijective p ∧ Function.Bijective q ∧
        ∃ slot : α → Fin 2 → I,
          (∀ a j, source (slot a j) = a) ∧
            Function.Injective (fun z : α × Fin 2 => slot z.1 z.2) ∧
            ∃ branch : α → Fin 2,
              (∀ a, target (slot a (branch a)) = p a) ∧
              (∀ a, target (slot a (routingDemandOtherBranch (branch a))) = q a) := by
  let fiber (a : α) := {e : I // source e = a}
  have hfiber : ∀ a, Fintype.card (fiber a) = 2 := by
    intro a
    simpa [fiber, Fintype.card_subtype] using hsource a
  let slotSub : ∀ a : α, Fin 2 → fiber a := fun a j =>
    (Fintype.equivFin (fiber a)).symm (Fin.cast (hfiber a).symm j)
  let slot : α → Fin 2 → I := fun a j => (slotSub a j).1
  have hslot_source : ∀ a j, source (slot a j) = a := by
    intro a j
    exact (slotSub a j).2
  have hslot_inj : Function.Injective (fun z : α × Fin 2 => slot z.1 z.2) := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ h
    have hsource_eq : source (slot a j) = source (slot a' j') := congrArg source h
    have ha : a = a' := by
      calc
        a = source (slot a j) := (hslot_source a j).symm
        _ = source (slot a' j') := hsource_eq
        _ = a' := hslot_source a' j'
    subst a'
    have hsub : slotSub a j = slotSub a j' := by
      apply Subtype.ext
      exact h
    have hfin : Fin.cast (hfiber a).symm j = Fin.cast (hfiber a).symm j' := by
      simpa [slotSub] using congrArg (Fintype.equivFin (fiber a)) hsub
    exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hfin))
  let d : α → Fin 2 → β := fun a j => target (slot a j)
  have hdeg : ∀ b, (Finset.univ.filter (fun z : α × Fin 2 =>
      d z.1 z.2 = b)).card ≤ 2 := by
    intro b
    let S : Finset (α × Fin 2) := Finset.univ.filter (fun z => d z.1 z.2 = b)
    let T : Finset I := Finset.univ.filter (fun e => target e = b)
    have hcard_image :
        (S.image (fun z => slot z.1 z.2)).card = S.card := by
      symm
      apply Finset.card_bij
        (s := S)
        (t := S.image (fun z => slot z.1 z.2))
        (fun z _ => slot z.1 z.2)
      · intro z hz
        exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
      · intro z₁ hz₁ z₂ hz₂ h
        exact hslot_inj h
      · intro e he
        rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    have hsub : S.image (fun z => slot z.1 z.2) ⊆ T := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨z, hz, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S, d] using
        (Finset.mem_filter.mp hz).2⟩
    have hcard_le : S.card ≤ T.card := by
      rw [← hcard_image]
      exact Finset.card_le_card hsub
    change S.card ≤ 2
    exact hcard_le.trans (htarget b)
  obtain ⟨p, q, hp, hq, branch, hpspec, hqspec⟩ :=
    exists_twoPermutationRoutingDemand_of_equiv sourceEquiv targetEquiv d hdeg
  refine ⟨p, q, hp, hq, slot, hslot_source, hslot_inj, branch, ?_, ?_⟩
  · intro a
    simpa [d] using hpspec a
  · intro a
    simpa [d] using hqspec a

end

end
end PCP.BGHSV04
