import PCP.DinurReingold.Basic
import Codes.Spielman.Basic

/-!
# Local correction data for Spielman's Lemma 18

This file fixes the local-coordinate conventions of Spielman, *Linear-time encodable and
decodable error-correcting codes*, for one parallel error-reduction round.
The received word consists of the message coordinates and one check cluster per right vertex.  A
cluster selects a local codeword when its received view is within distance `eps * d / 6` of one
(`localCandidate`), and it sends flip signals exactly at the message positions where that local
codeword disagrees with the received message (`flipSignal`).  The round flips every message
coordinate that receives at least one signal (`correctedWord`).

The main facts proved here are the local-error identity
`sum_localError_eq_two_mul_messageErrorSet_add_checkErrorSet` (each message coordinate lies in two
clusters), the threshold bounds for confused and unhelpful clusters, the inclusion
`correctedMessageErrorSet_subset_clean_union_residual`, and the fact that exact Tanner words are
fixed by a round (`correctedWord_exactTanner`).  The graph counting and the expander mixing
estimate of Lemma 18 are stated in terms of these definitions.
-/

namespace Codes.Spielman

open PCP.RobustLTC
open PCP.DinurReingold
open scoped BigOperators

noncomputable section

open scoped Classical

/-! ## Local words and the candidate selected by one round -/

/-- The local codeword of a local message `x`: the message bits followed by their check bits. -/
def localCodeword {d k : ℕ} (S : LocalBinaryCode d k) (x : Fin d → Bool) :
    Fin d ⊕ Fin k → Bool :=
  Sum.elim x (S.check x)

/-- The received view of cluster `v`: the received message bits on the ordered neighborhood of `v`
followed by the received check bits of the cluster. -/
def localReceived {M C : Type*} {d k : ℕ}
    (G : OrderedBipartiteGraph M C d) (r : M ⊕ (C × Fin k) → Bool) (v : C) :
    Fin d ⊕ Fin k → Bool :=
  Sum.elim
    (fun i => r (Sum.inl (G.neighborhood v i)))
    (fun q => r (Sum.inr (v, q)))

/-- The correct view of cluster `v` for the message `x`: the local codeword of the restriction of
`x` to the neighborhood of `v`. -/
def localTarget {M C : Type*} {d k : ℕ}
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (x : M → Bool) (v : C) : Fin d ⊕ Fin k → Bool :=
  localCodeword S (OrderedBipartiteGraph.view G x v)

/-- The local message chosen by cluster `v`: some `z` whose local codeword is within distance
`eps * d / 6` of the received view, or `none` if there is no such `z`. -/
def localCandidate {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (eps : ℝ) (v : C) :
    Option (Fin d → Bool) :=
  if h : ∃ z : Fin d → Bool,
      (PCP.DinurReingold.hammingDistance (localReceived G r v) (localCodeword S z) : ℝ) ≤ eps * d / 6 then
    some (Classical.choose h)
  else
    none

/-- Cluster `v` signals a flip at position `i`: it selected a local message `z`, and `z i`
disagrees with the received message bit at the `i`-th neighbor of `v`. -/
def flipSignal {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (eps : ℝ) (v : C) (i : Fin d) : Prop :=
  ∃ z, localCandidate G S r eps v = some z ∧
    z i ≠ r (Sum.inl (G.neighborhood v i))

/-- The received message bit at the `i`-th neighbor of `v` differs from the correct message `x`. -/
def messageCorrupt {M C : Type*} {d k : ℕ}
    (G : OrderedBipartiteGraph M C d) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) (v : C) (i : Fin d) : Prop :=
  r (Sum.inl (G.neighborhood v i)) ≠ x (G.neighborhood v i)

/-- Cluster `v` is confused: it signals a flip at some position whose received message bit is
correct. -/
def confusedCluster {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) (v : C) : Prop :=
  ∃ i, flipSignal G S r eps v i ∧ ¬messageCorrupt G r x v i

/-- Cluster `v` is unhelpful: some position of its neighborhood carries a corrupted message bit at
which it sends no flip signal. -/
def unhelpfulCluster {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) (v : C) : Prop :=
  ∃ i, messageCorrupt G r x v i ∧ ¬flipSignal G S r eps v i

/-- The positions of the neighborhood of `v` at which `v` signals a flip. -/
def flipSignalSet {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (eps : ℝ) (v : C) : Finset (Fin d) :=
  Finset.univ.filter (flipSignal G S r eps v)

/-! ## The two-incidence count used by the expander estimate -/

/-- A bipartite cluster graph in which every message coordinate occurs in exactly two
cluster views.  This is the incidence fact for the regular graph underlying Spielman's
construction; it is kept explicit here because the error count uses it before any spectral
estimate is applied. -/
structure TwoIncidenceGraph {M C : Type*} [Fintype M] [Fintype C] {d : ℕ}
    (G : OrderedBipartiteGraph M C d) where
  incidence : C × Fin d ≃ M × Fin 2
  incidence_message : ∀ p, G.neighborhood p.1 p.2 = (incidence p).1

/-- The message coordinates at which the received word differs from `x`. -/
def messageErrorSet {M C : Type*} {d k : ℕ} [Fintype M]
    (_G : OrderedBipartiteGraph M C d) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) : Finset M :=
  Finset.univ.filter (fun m => r (Sum.inl m) ≠ x m)

/-- The check coordinates `(v, q)` at which the received word differs from the check bits of the
correct word for `x`. -/
def checkErrorSet {M C : Type*} {d k : ℕ} [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) : Finset (C × Fin k) :=
  Finset.univ.filter (fun p =>
    r (Sum.inr p) ≠ S.check (OrderedBipartiteGraph.view G x p.1) p.2)

/-- The incidences `(v, i)` whose message coordinate `G.neighborhood v i` is corrupted. -/
def messageIncidenceErrorSet {M C : Type*} {d k : ℕ} [Fintype C]
    (G : OrderedBipartiteGraph M C d) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) : Finset (C × Fin d) :=
  Finset.univ.filter (fun p =>
    r (Sum.inl (G.neighborhood p.1 p.2)) ≠ x (G.neighborhood p.1 p.2))

/-- The local error of cluster `v`: the Hamming distance between its received view and its correct
view for the message `x`. -/
def localError {M C : Type*} {d k : ℕ}
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (v : C) : ℕ :=
  PCP.DinurReingold.hammingDistance (localReceived G r v) (localTarget G S x v)

/-- The Hamming distance between two words on `α ⊕ β` is the sum of the distances on the two
parts.  It splits the local error of a cluster into its message and check portions. -/

theorem hammingDistance_sum {α β : Type} [Fintype α] [Fintype β]
    (a c : α → Bool) (b e : β → Bool) :
    PCP.DinurReingold.hammingDistance (Sum.elim a b) (Sum.elim c e) =
      PCP.DinurReingold.hammingDistance a c + PCP.DinurReingold.hammingDistance b e := by
  let E :
      ({i : α // a i ≠ c i} ⊕ {j : β // b j ≠ e j}) ≃
        {s : α ⊕ β // Sum.elim a b s ≠ Sum.elim c e s} :=
    { toFun := fun s =>
        match s with
        | Sum.inl i => ⟨Sum.inl i.1, i.2⟩
        | Sum.inr j => ⟨Sum.inr j.1, j.2⟩
      invFun := fun s =>
        match s with
        | ⟨Sum.inl i, h⟩ => Sum.inl ⟨i, h⟩
        | ⟨Sum.inr j, h⟩ => Sum.inr ⟨j, h⟩
      left_inv := by
        intro s
        cases s with
        | inl i => rfl
        | inr j => rfl
      right_inv := by
        intro s
        cases s with
        | mk val h =>
          cases val with
          | inl i => rfl
          | inr j => rfl }
  have hcard :
      Fintype.card {s : α ⊕ β // Sum.elim a b s ≠ Sum.elim c e s} =
        Fintype.card ({i : α // a i ≠ c i} ⊕ {j : β // b j ≠ e j}) :=
    Fintype.card_congr E.symm
  rw [show PCP.DinurReingold.hammingDistance (Sum.elim a b) (Sum.elim c e) =
      Fintype.card {s : α ⊕ β // Sum.elim a b s ≠ Sum.elim c e s} by
        simpa [PCP.DinurReingold.hammingDistance] using
          (Fintype.card_subtype (fun s : α ⊕ β =>
            Sum.elim a b s ≠ Sum.elim c e s)).symm]
  rw [hcard]
  simp only [Fintype.card_sum]
  rw [show PCP.DinurReingold.hammingDistance a c =
      Fintype.card {i : α // a i ≠ c i} by
        simpa [PCP.DinurReingold.hammingDistance] using
          (Fintype.card_subtype (fun i : α => a i ≠ c i)).symm]
  rw [show PCP.DinurReingold.hammingDistance b e =
      Fintype.card {j : β // b j ≠ e j} by
        simpa [PCP.DinurReingold.hammingDistance] using
          (Fintype.card_subtype (fun j : β => b j ≠ e j)).symm]

/-- The message portion of the local error of cluster `v`. -/
def localMessageError {M C : Type*} {d k : ℕ}
    (G : OrderedBipartiteGraph M C d) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) (v : C) : ℕ :=
  PCP.DinurReingold.hammingDistance
    (fun i => r (Sum.inl (G.neighborhood v i)))
    (OrderedBipartiteGraph.view G x v)

/-- The check portion of the local error of cluster `v`. -/
def localCheckError {M C : Type*} {d k : ℕ}
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (v : C) : ℕ :=
  PCP.DinurReingold.hammingDistance
    (fun q => r (Sum.inr (v, q)))
    (S.check (OrderedBipartiteGraph.view G x v))

theorem messageIncidenceErrorSet_fiber_card {M C : Type*} {d k : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (v : C) :
    ((messageIncidenceErrorSet G r x).filter (fun p => p.1 = v)).card =
      localMessageError G r x v := by
  classical
  unfold messageIncidenceErrorSet localMessageError PCP.DinurReingold.hammingDistance
  refine Finset.card_bij'
    (fun p _ => p.2)
    (fun i _ => (v, i))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases p with ⟨c, i⟩
    have hc : c = v := hp.2
    subst c
    simpa [OrderedBipartiteGraph.view] using hp.1
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [OrderedBipartiteGraph.view] using hi'
  · intro p hp
    rcases p with ⟨c, i⟩
    have hc : c = v := (Finset.mem_filter.mp hp).2
    subst c
    rfl
  · intro i hi
    rfl

theorem sum_localMessageError_eq_messageIncidenceErrorSet_card
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) :
    (∑ v : C, localMessageError G r x v) =
      (messageIncidenceErrorSet G r x).card := by
  classical
  have hcard :
      (messageIncidenceErrorSet G r x).card =
        ∑ v ∈ (Finset.univ : Finset C),
          ((messageIncidenceErrorSet G r x).filter (fun p => p.1 = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)
  rw [hcard]
  simp_rw [messageIncidenceErrorSet_fiber_card]

theorem messageIncidenceErrorSet_card_eq_two_mul_messageErrorSet_card
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (H : TwoIncidenceGraph G)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) :
    (messageIncidenceErrorSet G r x).card =
      2 * (messageErrorSet G r x).card := by
  classical
  have hpred (p : C × Fin d) :
      p ∈ messageIncidenceErrorSet G r x ↔
        (H.incidence p).1 ∈ messageErrorSet G r x := by
    simp [messageIncidenceErrorSet, messageErrorSet, H.incidence_message p]
  let E :
      {p : C × Fin d // p ∈ messageIncidenceErrorSet G r x} ≃
        {q : M × Fin 2 // q.1 ∈ messageErrorSet G r x} :=
    { toFun := fun p => ⟨H.incidence p.1, (hpred p.1).mp p.2⟩
      invFun := fun q =>
        ⟨H.incidence.symm q.1, (hpred (H.incidence.symm q.1)).mpr (by
          simpa using q.2)⟩
      left_inv := by
        intro p
        apply Subtype.ext
        exact H.incidence.symm_apply_apply p.1
      right_inv := by
        intro q
        apply Subtype.ext
        exact H.incidence.apply_symm_apply q.1 }
  have hcard :
      (messageIncidenceErrorSet G r x).card =
        (Finset.univ.filter
          (fun q : M × Fin 2 => q.1 ∈ messageErrorSet G r x)).card := by
    calc
      (messageIncidenceErrorSet G r x).card =
          Fintype.card {p : C × Fin d // p ∈ messageIncidenceErrorSet G r x} := by
        simpa [messageIncidenceErrorSet] using
          (Fintype.card_subtype (fun p : C × Fin d =>
            p ∈ messageIncidenceErrorSet G r x)).symm
      _ = Fintype.card {q : M × Fin 2 // q.1 ∈ messageErrorSet G r x} :=
        Fintype.card_congr E
      _ = (Finset.univ.filter
          (fun q : M × Fin 2 => q.1 ∈ messageErrorSet G r x)).card := by
        exact Fintype.card_subtype (fun q : M × Fin 2 =>
          q.1 ∈ messageErrorSet G r x)
  have hprod :
      (Finset.univ.filter
          (fun q : M × Fin 2 => q.1 ∈ messageErrorSet G r x)).card =
        (messageErrorSet G r x).card * 2 := by
    have hfilter :
        Finset.univ.filter
            (fun q : M × Fin 2 => q.1 ∈ messageErrorSet G r x) =
          (messageErrorSet G r x).product (Finset.univ : Finset (Fin 2)) := by
      ext q
      simp
    rw [hfilter, Finset.product_eq_sprod, Finset.card_product,
      Finset.card_univ, Fintype.card_fin]
  rw [hcard, hprod]
  ring

theorem checkErrorSet_fiber_card {M C : Type*} {d k : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) (v : C) :
    ((checkErrorSet G S r x).filter (fun p => p.1 = v)).card =
      localCheckError G S r x v := by
  classical
  unfold checkErrorSet localCheckError PCP.DinurReingold.hammingDistance
  refine Finset.card_bij'
    (fun p _ => p.2)
    (fun q _ => (v, q))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases p with ⟨c, q⟩
    have hc : c = v := hp.2
    subst c
    simpa [OrderedBipartiteGraph.view] using hp.1
  · intro q hq
    apply Finset.mem_filter.mpr
    refine ⟨?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hq' := (Finset.mem_filter.mp hq).2
    simpa [OrderedBipartiteGraph.view] using hq'
  · intro p hp
    rcases p with ⟨c, q⟩
    have hc : c = v := (Finset.mem_filter.mp hp).2
    subst c
    rfl
  · intro q hq
    rfl

theorem sum_localCheckError_eq_checkErrorSet_card
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) :
    (∑ v : C, localCheckError G S r x v) =
      (checkErrorSet G S r x).card := by
  classical
  have hcard :
      (checkErrorSet G S r x).card =
        ∑ v ∈ (Finset.univ : Finset C),
          ((checkErrorSet G S r x).filter (fun p => p.1 = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)
  rw [hcard]
  simp_rw [checkErrorSet_fiber_card]

/-- When every message coordinate lies in exactly two clusters, the total local error is twice the
number of corrupted message coordinates plus the number of corrupted check coordinates. -/
theorem sum_localError_eq_two_mul_messageErrorSet_add_checkErrorSet
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (H : TwoIncidenceGraph G)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) :
    ∑ v : C, (localError G S r x v : ℝ) =
      2 * (messageErrorSet G r x).card + (checkErrorSet G S r x).card := by
  have hmsgNat := sum_localMessageError_eq_messageIncidenceErrorSet_card G r x
  have hincNat := messageIncidenceErrorSet_card_eq_two_mul_messageErrorSet_card G H r x
  have hcheckNat := sum_localCheckError_eq_checkErrorSet_card G S r x
  have hsplit :
      (∑ v : C, (localError G S r x v : ℝ)) =
        ∑ v : C, ((localMessageError G r x v : ℝ) +
          (localCheckError G S r x v : ℝ)) := by
    apply Finset.sum_congr rfl
    intro v _
    have hv := hammingDistance_sum
      (fun i => r (Sum.inl (G.neighborhood v i)))
      (OrderedBipartiteGraph.view G x v)
      (fun q => r (Sum.inr (v, q)))
      (S.check (OrderedBipartiteGraph.view G x v))
    unfold localError localMessageError localCheckError localReceived localTarget localCodeword
    exact_mod_cast hv
  rw [hsplit, Finset.sum_add_distrib]
  have hmsg :
      ∑ v : C, (localMessageError G r x v : ℝ) =
        2 * (messageErrorSet G r x).card := by
    exact_mod_cast hincNat ▸ hmsgNat
  have hcheck :
      ∑ v : C, (localCheckError G S r x v : ℝ) =
        (checkErrorSet G S r x).card := by
    exact_mod_cast hcheckNat
  rw [hmsg, hcheck]

theorem localError_eq_localMessageError_add_localCheckError
    {M C : Type*} {d k : ℕ} (G : OrderedBipartiteGraph M C d)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) (v : C) :
    localError G S r x v =
      localMessageError G r x v + localCheckError G S r x v := by
  unfold localError localMessageError localCheckError localReceived localTarget localCodeword
  exact hammingDistance_sum _ _ _ _

theorem flipSignalSet_card_le_of_candidate {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (eps : ℝ) (v : C)
    {z : Fin d → Bool} (hz : localCandidate G S r eps v = some z) :
    (flipSignalSet G S r eps v).card ≤
      PCP.DinurReingold.hammingDistance (localReceived G r v) (localCodeword S z) := by
  classical
  let signal := flipSignalSet G S r eps v
  let mismatch : Finset (Fin d ⊕ Fin k) :=
    Finset.univ.filter (fun j =>
      localReceived G r v j ≠ localCodeword S z j)
  have hsub : signal.image (Sum.inl : Fin d → Fin d ⊕ Fin k) ⊆ mismatch := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hsignal : flipSignal G S r eps v i :=
      (Finset.mem_filter.mp hi).2
    rcases hsignal with ⟨z', hz', hzi⟩
    have hz'eq : z' = z := Option.some.inj (hz'.symm.trans hz)
    subst z'
    simp only [mismatch, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [localReceived, localCodeword, ne_comm] using hzi
  have hcard :
      (signal.image (Sum.inl : Fin d → Fin d ⊕ Fin k)).card = signal.card := by
    exact Finset.card_image_of_injective signal Sum.inl_injective
  change signal.card ≤ PCP.DinurReingold.hammingDistance
    (localReceived G r v) (localCodeword S z)
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem flipSignalSet_card_cast_le_of_candidate {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (eps : ℝ) (v : C)
    {z : Fin d → Bool} (hz : localCandidate G S r eps v = some z) :
    ((flipSignalSet G S r eps v).card : ℝ) ≤ eps * d / 6 := by
  have hcard := flipSignalSet_card_le_of_candidate G S r eps v hz
  have hcard' : ((flipSignalSet G S r eps v).card : ℝ) ≤
      (PCP.DinurReingold.hammingDistance
        (localReceived G r v) (localCodeword S z) : ℝ) := by
    exact_mod_cast hcard
  have hclose :
      (PCP.DinurReingold.hammingDistance (localReceived G r v) (localCodeword S z) : ℝ) ≤
        eps * d / 6 := by
    classical
    unfold localCandidate at hz
    split at hz
    · rename_i h
      injection hz with h
      subst z
      exact Classical.choose_spec h
    · contradiction
  exact hcard'.trans hclose

theorem localCandidate_close {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (eps : ℝ) (v : C) {z : Fin d → Bool}
    (hz : localCandidate G S r eps v = some z) :
    (PCP.DinurReingold.hammingDistance (localReceived G r v) (localCodeword S z) : ℝ) ≤ eps * d / 6 := by
  classical
  unfold localCandidate at hz
  split at hz
  · rename_i h
    injection hz with h
    subst z
    exact Classical.choose_spec h
  · contradiction

theorem localCandidate_none {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) (v : C)
    (hz : localCandidate G S r eps v = none) :
    eps * d / 6 ≤ (localError G S r x v : ℝ) := by
  classical
  have hnot : ¬ ∃ z : Fin d → Bool,
      (PCP.DinurReingold.hammingDistance (localReceived G r v) (localCodeword S z) : ℝ) ≤ eps * d / 6 := by
    intro h
    have hsome : localCandidate G S r eps v =
        some (Classical.choose h) := by
      unfold localCandidate
      exact dite_eq_left h
    rw [hsome] at hz
    contradiction
  have htarget : ¬
      (PCP.DinurReingold.hammingDistance (localReceived G r v) (localTarget G S x v) : ℝ) ≤ eps * d / 6 := by
    intro h
    apply hnot
    exact ⟨OrderedBipartiteGraph.view G x v, h⟩
  exact le_of_lt (lt_of_not_ge htarget)

/-! ## The local-code distance step -/

theorem localError_ge_of_candidate_signal {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) (v : C) (i : Fin d)
    (hSdist : ∀ u z : Fin d → Bool, u ≠ z →
      eps * d ≤ (PCP.DinurReingold.hammingDistance (localCodeword S u) (localCodeword S z) : ℝ))
    {z : Fin d → Bool}
    (hz : localCandidate G S r eps v = some z)
    (hzi : z i ≠ x (G.neighborhood v i))
    : 5 * eps * d / 6 ≤ (localError G S r x v : ℝ) := by
  have hcode_ne : localCodeword S z ≠ localTarget G S x v := by
    intro h
    have hi := congrFun h (Sum.inl i)
    have hi' : z i = x (G.neighborhood v i) := by
      simpa [localTarget, localCodeword, OrderedBipartiteGraph.view] using hi
    exact hzi hi'
  have hdist_code := hSdist z (OrderedBipartiteGraph.view G x v) (by
    intro h
    apply hcode_ne
    simpa [localTarget] using congrArg (localCodeword S) h)
  have hclose := localCandidate_close G S r eps v hz
  have htri := PCP.DinurReingold.hammingDistance_triangle
    (localCodeword S z) (localReceived G r v) (localTarget G S x v)
  have htriR : (PCP.DinurReingold.hammingDistance
      (localCodeword S z) (localTarget G S x v) : ℝ) ≤
      (PCP.DinurReingold.hammingDistance (localCodeword S z) (localReceived G r v) : ℝ) +
        (PCP.DinurReingold.hammingDistance
          (localReceived G r v) (localTarget G S x v) : ℝ) := by
    exact_mod_cast htri
  have hclose' :
      (PCP.DinurReingold.hammingDistance
        (localCodeword S z) (localReceived G r v) : ℝ) ≤ eps * d / 6 := by
    simpa [PCP.DinurReingold.hammingDistance, ne_comm] using hclose
  have hdist_code' : eps * d ≤
      (PCP.DinurReingold.hammingDistance
        (localCodeword S z) (localTarget G S x v) : ℝ) := by
    simpa [localTarget] using hdist_code
  change 5 * eps * d / 6 ≤
    (PCP.DinurReingold.hammingDistance
      (localReceived G r v) (localTarget G S x v) : ℝ)
  linarith

theorem confusedCluster_localError_ge {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) (v : C)
    (hSdist : ∀ u z : Fin d → Bool, u ≠ z →
      eps * d ≤ (PCP.DinurReingold.hammingDistance (localCodeword S u) (localCodeword S z) : ℝ))
    (hv : confusedCluster G S r x eps v) :
    5 * eps * d / 6 ≤ (localError G S r x v : ℝ) := by
  obtain ⟨i, hi, hclean⟩ := hv
  obtain ⟨z, hz, hflip⟩ := hi
  apply localError_ge_of_candidate_signal G S r x eps v i hSdist hz
  intro hzi
  apply hflip
  have hrx : r (Sum.inl (G.neighborhood v i)) = x (G.neighborhood v i) := by
    exact Classical.not_not.mp (by simpa [messageCorrupt] using hclean)
  exact hzi.trans hrx.symm

theorem unhelpfulCluster_localError_ge {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) (v : C)
    (hSdist : ∀ u z : Fin d → Bool, u ≠ z →
      eps * d ≤ (PCP.DinurReingold.hammingDistance (localCodeword S u) (localCodeword S z) : ℝ))
    (hv : unhelpfulCluster G S r x eps v) :
    eps * d / 6 ≤ (localError G S r x v : ℝ) := by
  obtain ⟨i, hcorrupt, hnoflip⟩ := hv
  by_cases hz : ∃ z, localCandidate G S r eps v = some z
  · obtain ⟨z, hzc⟩ := hz
    have hzi : z i ≠ x (G.neighborhood v i) := by
      intro hzi
      have hzr : z i = r (Sum.inl (G.neighborhood v i)) := by
        exact Classical.not_not.mp (by
          intro hne
          exact hnoflip ⟨z, hzc, hne⟩)
      exact hcorrupt (hzr.symm.trans hzi)
    linarith [localError_ge_of_candidate_signal G S r x eps v i hSdist hzc hzi]
  · have hnone : localCandidate G S r eps v = none := by
      cases hcan : localCandidate G S r eps v with
      | none => rfl
      | some z => exact False.elim (hz ⟨z, hcan⟩)
    exact localCandidate_none G S r x eps v hnone

/-- The set of confused clusters. -/
def confusedClusterSet {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) : Finset C :=
  Finset.univ.filter (confusedCluster G S r x eps)

/-- The set of unhelpful clusters. -/
def unhelpfulClusterSet {M C : Type*} {d k : ℕ}
    [Fintype C] (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) : Finset C :=
  Finset.univ.filter (unhelpfulCluster G S r x eps)

theorem confusedClusterSet_threshold_le_localError_sum
    {M C : Type*} {d k : ℕ} [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ)
    (hSdist : ∀ u z : Fin d → Bool, u ≠ z →
      eps * d ≤ (PCP.DinurReingold.hammingDistance (localCodeword S u)
        (localCodeword S z) : ℝ)) :
    (5 * eps * d / 6) * (confusedClusterSet G S r x eps).card ≤
      ∑ v : C, (localError G S r x v : ℝ) := by
  let U := confusedClusterSet G S r x eps
  have hlocal : ∀ v ∈ U,
      5 * eps * d / 6 ≤ (localError G S r x v : ℝ) := by
    intro v hv
    exact confusedCluster_localError_ge G S r x eps v hSdist
      (Finset.mem_filter.mp hv).2
  calc
    (5 * eps * d / 6) * (U.card : ℝ) =
        ∑ v ∈ U, (5 * eps * d / 6) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ U, (localError G S r x v : ℝ) :=
      Finset.sum_le_sum hlocal
    _ ≤ ∑ v : C, (localError G S r x v : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      intro v _ _
      positivity

theorem unhelpfulClusterSet_threshold_le_localError_sum
    {M C : Type*} {d k : ℕ} [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ)
    (hSdist : ∀ u z : Fin d → Bool, u ≠ z →
      eps * d ≤ (PCP.DinurReingold.hammingDistance (localCodeword S u)
        (localCodeword S z) : ℝ)) :
    (eps * d / 6) * (unhelpfulClusterSet G S r x eps).card ≤
      ∑ v : C, (localError G S r x v : ℝ) := by
  let U := unhelpfulClusterSet G S r x eps
  have hlocal : ∀ v ∈ U,
      eps * d / 6 ≤ (localError G S r x v : ℝ) := by
    intro v hv
    exact unhelpfulCluster_localError_ge G S r x eps v hSdist
      (Finset.mem_filter.mp hv).2
  calc
    (eps * d / 6) * (U.card : ℝ) =
        ∑ v ∈ U, (eps * d / 6) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ U, (localError G S r x v : ℝ) :=
      Finset.sum_le_sum hlocal
    _ ≤ ∑ v : C, (localError G S r x v : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      intro v _ _
      positivity

/-- The message coordinates that receive a flip signal from at least one cluster. -/
def flipSet {M C : Type*} {d k : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (eps : ℝ) : Finset M :=
  Finset.univ.filter (fun m =>
    ∃ p : C × Fin d, G.neighborhood p.1 p.2 = m ∧
      flipSignal G S r eps p.1 p.2)

/-- The flipped message coordinates whose received bit was correct. -/
def cleanFlipSet {M C : Type*} {d k : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) (eps : ℝ) : Finset M :=
  flipSet G S r eps \ messageErrorSet G r x

/-- The message after one round: every coordinate in `flipSet` is flipped. -/
def correctedMessage {M C : Type*} {d k : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (eps : ℝ) (m : M) : Bool :=
  if m ∈ flipSet G S r eps then !(r (Sum.inl m)) else r (Sum.inl m)

/-- The word after one round: the corrected message with the received check bits unchanged. -/
def correctedWord {M C : Type*} {d k : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (eps : ℝ) : M ⊕ (C × Fin k) → Bool :=
  Sum.elim (correctedMessage G S r eps) (fun p => r (Sum.inr p))

theorem checkErrorSet_correctedWord_eq
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) :
      checkErrorSet G S (correctedWord G S r eps) x =
      checkErrorSet G S r x := by
  apply Finset.ext
  intro p
  simp only [checkErrorSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-! ## Exact Tanner codewords are fixed by a round -/

/-- The exact Tanner word generated by a message word.  This is the word on which the
parallel correction round is meant to act when its check block is uncorrupted. -/
def exactTannerWord {M C : Type*} {d k : ℕ}
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (y : M → Bool) : M ⊕ (C × Fin k) → Bool :=
  Sum.elim y (fun p => S.check (OrderedBipartiteGraph.view G y p.1) p.2)

theorem correctedMessage_exactTanner
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (y : M → Bool) (eps : ℝ) (heps : 0 < eps) (hd : 0 < d)
    (hSdist : ∀ u z : Fin d → Bool, u ≠ z →
      eps * d ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ)) :
    correctedMessage G S (exactTannerWord G S y) eps = y := by
  funext m
  by_cases hm : m ∈ flipSet G S (exactTannerWord G S y) eps
  · rcases (Finset.mem_filter.mp hm).2 with ⟨p, _, hsignal⟩
    rcases hsignal with ⟨z, hz, hzi⟩
    have hclose := localCandidate_close G S (exactTannerWord G S y) eps p.1 hz
    have hrecv :
        localReceived G (exactTannerWord G S y) p.1 =
          localCodeword S (OrderedBipartiteGraph.view G y p.1) := by
      funext j
      cases j <;> rfl
    have hclose' :
        (PCP.DinurReingold.hammingDistance
          (localCodeword S (OrderedBipartiteGraph.view G y p.1))
          (localCodeword S z) : ℝ) ≤ eps * d / 6 := by
      rw [← hrecv]
      exact hclose
    have hzy : z = OrderedBipartiteGraph.view G y p.1 := by
      by_contra hne
      have hdist := hSdist z (OrderedBipartiteGraph.view G y p.1) hne
      have hsymm :
          PCP.DinurReingold.hammingDistance
            (localCodeword S (OrderedBipartiteGraph.view G y p.1))
            (localCodeword S z) =
            PCP.DinurReingold.hammingDistance
              (localCodeword S z) (localCodeword S (G.view y p.1)) := by
        simp [PCP.DinurReingold.hammingDistance, ne_comm]
      rw [hsymm] at hclose'
      have hprod : 0 < eps * (d : ℝ) := by
        exact mul_pos heps (by exact_mod_cast hd)
      linarith
    exfalso
    apply hzi
    rw [hzy]
    rfl
  · simp only [correctedMessage, ite_eq_right hm]
    rfl

/-- A round fixes every exact Tanner word, provided `eps > 0`, `d > 0` and distinct local codewords
are at distance at least `eps * d`. -/
theorem correctedWord_exactTanner
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (y : M → Bool) (eps : ℝ) (heps : 0 < eps) (hd : 0 < d)
    (hSdist : ∀ u z : Fin d → Bool, u ≠ z →
      eps * d ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ)) :
    correctedWord G S (exactTannerWord G S y) eps = exactTannerWord G S y := by
  rw [correctedWord, correctedMessage_exactTanner G S y eps heps hd hSdist]
  rfl

/-- The incidences `(v, i)` at which `v` signals a flip although the received message bit is
correct. -/
def cleanSignalIncidenceSet {M C : Type*} {d k : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) (eps : ℝ) : Finset (C × Fin d) :=
  Finset.univ.filter (fun p =>
    flipSignal G S r eps p.1 p.2 ∧
      ¬messageCorrupt G r x p.1 p.2)

theorem flipSignalSet_card_cast_le_of_confused
    {M C : Type*} {d k : ℕ} [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) (v : C)
    (hv : confusedCluster G S r x eps v) :
    ((flipSignalSet G S r eps v).card : ℝ) ≤ eps * d / 6 := by
  obtain ⟨i, hi, _⟩ := hv
  obtain ⟨z, hz, _⟩ := hi
  exact flipSignalSet_card_cast_le_of_candidate G S r eps v hz

theorem cleanFlipSet_card_cast_le_confused
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) :
    (cleanFlipSet G S r x eps).card ≤
      (eps * d / 6) * (confusedClusterSet G S r x eps).card := by
  classical
  let U := confusedClusterSet G S r x eps
  let K := cleanSignalIncidenceSet G S r x eps
  have himage :
      cleanFlipSet G S r x eps ⊆
        K.image (fun p : C × Fin d => G.neighborhood p.1 p.2) := by
    intro m hm
    have hmflip : m ∈ flipSet G S r eps := (Finset.mem_sdiff.mp hm).1
    have hmclean : m ∉ messageErrorSet G r x := (Finset.mem_sdiff.mp hm).2
    rcases (Finset.mem_filter.mp hmflip).2 with ⟨p, hpm, hsignal⟩
    have hnotcorrupt : ¬messageCorrupt G r x p.1 p.2 := by
      intro hcorrupt
      apply hmclean
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [messageCorrupt, hpm] using hcorrupt
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, hpm⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨hsignal, hnotcorrupt⟩⟩
  have hcard_image :
      (cleanFlipSet G S r x eps).card ≤ K.card := by
    exact (Finset.card_le_card himage).trans Finset.card_image_le
  have hmapsto : (K : Set (C × Fin d)).MapsTo Prod.fst U := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    change p.1 ∈ confusedClusterSet G S r x eps
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨p.2, hp'.1, hp'.2⟩
  have hcard_fiber :
      K.card = ∑ v ∈ U, (K.filter (fun p => p.1 = v)).card :=
    Finset.card_eq_sum_card_fiberwise hmapsto
  have hfiber_card_le : ∀ v ∈ U,
      (K.filter (fun p => p.1 = v)).card ≤
        (flipSignalSet G S r eps v).card := by
    intro v hv
    let F := K.filter (fun p => p.1 = v)
    have himage : F.image Prod.snd ⊆ flipSignalSet G S r eps v := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      have hpK := (Finset.mem_filter.mp hp).1
      have hsignal := (Finset.mem_filter.mp hpK).2.1
      have hpv := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hpv] using hsignal⟩
    have hcard : (F.image Prod.snd).card = F.card := by
      exact Finset.card_image_of_injOn (s := F) (f := Prod.snd) (by
        intro p hp q hq heq
        apply Prod.ext
        · exact (Finset.mem_filter.mp hp).2.trans
            (Finset.mem_filter.mp hq).2.symm
        · exact heq)
    rw [← hcard]
    exact Finset.card_le_card himage
  have hcard_signal :
      K.card ≤ ∑ v ∈ U, (flipSignalSet G S r eps v).card := by
    rw [hcard_fiber]
    apply Finset.sum_le_sum
    intro v hv
    exact hfiber_card_le v hv
  calc
    ((cleanFlipSet G S r x eps).card : ℝ) ≤ (K.card : ℝ) := by
      exact_mod_cast hcard_image
    _ ≤ ∑ v ∈ U, (flipSignalSet G S r eps v).card := by
      exact_mod_cast hcard_signal
    _ ≤ ∑ v ∈ U, (eps * d / 6) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro v hv
      exact flipSignalSet_card_cast_le_of_confused G S r x eps v
        (Finset.mem_filter.mp hv).2
    _ = (eps * d / 6) * (U.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The `j`-th of the two clusters containing the message coordinate `m`. -/
def endpointCluster {M C : Type*} {d : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (H : TwoIncidenceGraph G) (m : M) (j : Fin 2) : C :=
  (H.incidence.symm (m, j)).1

/-- The position of `m` in the neighborhood of `endpointCluster G H m j`. -/
def endpointPosition {M C : Type*} {d : ℕ}
    [Fintype M] [Fintype C] (G : OrderedBipartiteGraph M C d)
    (H : TwoIncidenceGraph G) (m : M) (j : Fin 2) : Fin d :=
  (H.incidence.symm (m, j)).2

theorem residualMessageError_endpoint_unhelpful
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (H : TwoIncidenceGraph G)
    (S : LocalBinaryCode d k) (r : M ⊕ (C × Fin k) → Bool)
    (x : M → Bool) (eps : ℝ) {m : M}
    (hmerr : m ∈ messageErrorSet G r x)
    (hmnotflip : m ∉ flipSet G S r eps) (j : Fin 2) :
    unhelpfulCluster G S r x eps (endpointCluster G H m j) := by
  let p := H.incidence.symm (m, j)
  have hp : G.neighborhood p.1 p.2 = m := by
    rw [H.incidence_message p]
    exact congrArg Prod.fst (H.incidence.apply_symm_apply (m, j))
  have hcorrupt : messageCorrupt G r x p.1 p.2 := by
    have hmerr' := (Finset.mem_filter.mp hmerr).2
    simpa [messageCorrupt, hp, endpointCluster, p] using hmerr'
  have hnoflip : ¬flipSignal G S r eps p.1 p.2 := by
    intro hsignal
    apply hmnotflip
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨p, hp, hsignal⟩⟩
  exact ⟨p.2, hcorrupt, hnoflip⟩

/-- Every message coordinate that is wrong after a round was either correct and flipped
(`cleanFlipSet`), or wrong and not flipped. -/
theorem correctedMessageErrorSet_subset_clean_union_residual
    {M C : Type*} {d k : ℕ} [Fintype M] [Fintype C]
    (G : OrderedBipartiteGraph M C d) (S : LocalBinaryCode d k)
    (r : M ⊕ (C × Fin k) → Bool) (x : M → Bool) (eps : ℝ) :
    messageErrorSet G (correctedWord G S r eps) x ⊆
      cleanFlipSet G S r x eps ∪
        (messageErrorSet G r x \ flipSet G S r eps) := by
  intro m hm
  have hmout : correctedMessage G S r eps m ≠ x m := by
    exact (Finset.mem_filter.mp hm).2
  by_cases hmflip : m ∈ flipSet G S r eps
  · have hmclean : m ∉ messageErrorSet G r x := by
      intro hmerr
      have hmerr' := (Finset.mem_filter.mp hmerr).2
      apply hmout
      simp only [correctedMessage]
      cases hr : r (Sum.inl m) <;> cases hx : x m <;> simp_all
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmflip, hmclean⟩)
  · have hmerr : m ∈ messageErrorSet G r x := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [correctedMessage, hmflip] using hmout
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmerr, hmflip⟩)

end

end Codes.Spielman
