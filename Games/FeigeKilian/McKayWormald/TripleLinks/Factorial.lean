import Games.FeigeKilian.McKayWormald.TripleLinks.Families

/-!
# McKay–Wormald: the factorial multiplicity of triple-link witnesses

The union bound of `Games.FeigeKilian.McKayWormald.TripleLinks.Families` counts ordered families of
`r` triple links.  The truncation argument of McKay–Wormald ("Asymptotic enumeration by degree
sequence of graphs with degrees `o(n^(1/2))`", Lemma 3.2) counts sets of triple links, so every
pairing in the event has at least `r! · 12^r` ordered witnesses: the `r` blocks can be permuted,
and within each block the two sides can be swapped and the three links relabelled.  This file
proves that multiplicity bound and the resulting factorial-corrected probability bounds
(`tripleLinkFamilyPairingProbability_le_factorial_twelve_pow`).  It also shows that `r` distinct
cell pairs carrying exactly three links each yield such a family
(`rTripleCellPairs_implies_rTripleLinksInDistinctPorts`), and that for fixed even degree the event
has probability `o(1/(n*d))` once `r ≥ 3`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- Permute the blocks of a family index by `σ`, keeping side and link label. -/
def tripleLinkFamilyIndexPermute {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex r
  | Sum.inl ⟨a, i⟩ => Sum.inl ⟨σ a, i⟩
  | Sum.inr ⟨a, i⟩ => Sum.inr ⟨σ a, i⟩

lemma tripleLinkFamilyIndexPermute_injective {r : ℕ}
    (σ : Equiv.Perm (Fin r)) :
    Function.Injective (tripleLinkFamilyIndexPermute σ) := by
  intro i j h
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hp : (σ i.1, i.2) = (σ j.1, j.2) := Sum.inl.inj h
          have hfirst : i.1 = j.1 := by
            apply σ.injective
            exact congrArg Prod.fst hp
          have hsecond : i.2 = j.2 := by
            have hs := congrArg (fun p => p.2) hp
            exact hs
          exact congrArg Sum.inl (Prod.ext hfirst hsecond)
      | inr j =>
          cases h
  | inr i =>
      cases j with
      | inl j =>
          cases h
      | inr j =>
          have hp : (σ i.1, i.2) = (σ j.1, j.2) := Sum.inr.inj h
          have hfirst : i.1 = j.1 := by
            apply σ.injective
            exact congrArg Prod.fst hp
          have hsecond : i.2 = j.2 := by
            have hs := congrArg (fun p => p.2) hp
            exact hs
          exact congrArg Sum.inr (Prod.ext hfirst hsecond)

lemma tripleLinkFamilyPointsRaw_permute {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (z : TripleLinkFamilyData n d r)
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPointsRaw (fun a => z (σ a)) i =
      tripleLinkFamilyPointsRaw z (tripleLinkFamilyIndexPermute σ i) := by
  cases i <;> rfl

/-- Reorder the blocks of a family pattern by `σ`. -/
def tripleLinkFamilyPermute {n d r : ℕ} (σ : Equiv.Perm (Fin r))
    (P : TripleLinkFamilyPattern n d r) :
    TripleLinkFamilyPattern n d r :=
  ⟨fun a => P.1 (σ a), by
    constructor
    · intro a
      exact P.2.1 (σ a)
    · intro i j hij
      apply tripleLinkFamilyIndexPermute_injective σ
      apply P.2.2
      calc
        tripleLinkFamilyPointsRaw P.1
              (tripleLinkFamilyIndexPermute σ i) =
            tripleLinkFamilyPointsRaw (fun a => P.1 (σ a)) i :=
          (tripleLinkFamilyPointsRaw_permute σ P.1 i).symm
        _ = tripleLinkFamilyPointsRaw (fun a => P.1 (σ a)) j := hij
        _ = tripleLinkFamilyPointsRaw P.1
              (tripleLinkFamilyIndexPermute σ j) :=
          tripleLinkFamilyPointsRaw_permute σ P.1 j⟩

lemma tripleLinkFamilyData_injective {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    Function.Injective P.1 := by
  intro a b hab
  have hp :
      tripleLinkFamilyPointsRaw P.1 (Sum.inl (a, (0 : Fin 3))) =
        tripleLinkFamilyPointsRaw P.1 (Sum.inl (b, (0 : Fin 3))) := by
    exact congrArg (fun z : TripleLinkData n d =>
      (z.1.1, z.2.1 (0 : Fin 3))) hab
  exact congrArg Prod.fst (Sum.inl.inj (P.2.2 hp))

lemma tripleLinkFamilyPermute_injective {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    Function.Injective (fun σ : Equiv.Perm (Fin r) =>
      tripleLinkFamilyPermute σ P) := by
  intro σ τ h
  apply Equiv.ext
  intro a
  apply tripleLinkFamilyData_injective P
  exact congrFun (congrArg Subtype.val h) a

/-- The pairing `p` contains every link prescribed by the family pattern `P`. -/
def tripleLinkFamilySemanticExtension {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d))
    (P : TripleLinkFamilyPattern n d r) : Prop :=
  ∀ a : Fin r, ∀ i : Fin 3,
    p.val (tripleLinkFamilyPoints P (Sum.inl (a, i))) =
      tripleLinkFamilyPoints P (Sum.inr (a, i))

lemma tripleLinkFamilySemanticExtension_iff_pairingExtends
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    {P : TripleLinkFamilyPattern n d r} :
    tripleLinkFamilySemanticExtension p P ↔
      pairingExtends (tripleLinkFamilyPartialPairing P) p := by
  constructor
  · intro hP
    have hAll : ∀ i : TripleLinkFamilyIndex r,
        p.val (tripleLinkFamilyPoints P i) =
          tripleLinkFamilyPoints P (tripleLinkFamilyMateIndex i) := by
      intro i
      cases i with
      | inl x =>
          exact hP x.1 x.2
      | inr x =>
          have h := p.property.1
            (tripleLinkFamilyPoints P (Sum.inl x))
          rw [hP x.1 x.2] at h
          exact h
    intro x
    have hx := hAll (tripleLinkFamilyIndex P x)
    rw [← tripleLinkFamilyIndex_spec P x]
    simpa [tripleLinkFamilyPartialPairing, tripleLinkFamilyMateOnSupport] using hx
  · intro hP a i
    have h := tripleLinkFamilyExtension_at hP (Sum.inl (a, i))
    simpa [tripleLinkFamilyMateIndex] using h

lemma tripleLinkFamilyPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : TripleLinkFamilyPattern n d r}
    (hP : tripleLinkFamilySemanticExtension p P)
    (σ : Equiv.Perm (Fin r)) :
    tripleLinkFamilySemanticExtension p (tripleLinkFamilyPermute σ P) := by
  intro a i
  simpa [tripleLinkFamilyPermute, tripleLinkFamilyPoints,
    tripleLinkFamilyPointsRaw] using hP (σ a) i

/-- Relabel the three links inside each block `a` by the permutation `τ a`, on both sides. -/
def tripleLinkFamilyLocalIndex {r : ℕ} (τ : Fin r → Equiv.Perm (Fin 3)) :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex r
  | Sum.inl ⟨a, i⟩ => Sum.inl ⟨a, τ a i⟩
  | Sum.inr ⟨a, i⟩ => Sum.inr ⟨a, τ a i⟩

lemma tripleLinkFamilyLocalIndex_injective {r : ℕ}
    (τ : Fin r → Equiv.Perm (Fin 3)) :
    Function.Injective (tripleLinkFamilyLocalIndex τ) := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hp := Sum.inl.inj hij
          have hab := congrArg (fun z => z.1) hp
          have hport := congrArg (fun z => z.2) hp
          rw [hab] at hport
          have hij' : i.2 = j.2 := (τ j.1).injective hport
          exact congrArg (fun x : Fin r × Fin 3 =>
            (Sum.inl x : TripleLinkFamilyIndex r)) (Prod.ext hab hij')
      | inr j =>
          cases hij
  | inr i =>
      cases j with
      | inl j =>
          cases hij
      | inr j =>
          have hp := Sum.inr.inj hij
          have hab := congrArg (fun z => z.1) hp
          have hport := congrArg (fun z => z.2) hp
          rw [hab] at hport
          have hij' : i.2 = j.2 := (τ j.1).injective hport
          exact congrArg (fun x : Fin r × Fin 3 =>
            (Sum.inr x : TripleLinkFamilyIndex r)) (Prod.ext hab hij')

/-- Relabel the three links inside each block `a` of a family pattern by `τ a`. -/
def tripleLinkFamilyLocalPermute {n d r : ℕ}
    (τ : Fin r → Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r) : TripleLinkFamilyPattern n d r :=
  ⟨fun a =>
      ((P.1 a).1,
        (fun i => (P.1 a).2.1 (τ a i), fun i => (P.1 a).2.2 (τ a i))),
    by
      constructor
      · intro a
        exact P.2.1 a
      · intro i j hij
        apply tripleLinkFamilyLocalIndex_injective τ
        apply P.2.2
        cases i <;> cases j <;>
          simpa [tripleLinkFamilyLocalIndex, tripleLinkFamilyPointsRaw] using hij⟩

lemma tripleLinkFamilyLocalPermute_raw_eq {n d r : ℕ}
    (τ : Fin r → Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r)
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPointsRaw (tripleLinkFamilyLocalPermute τ P).1 i =
      tripleLinkFamilyPointsRaw P.1 (tripleLinkFamilyLocalIndex τ i) := by
  cases i <;> rfl

lemma tripleLinkFamilyLocalPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : TripleLinkFamilyPattern n d r}
    (hP : tripleLinkFamilySemanticExtension p P)
    (τ : Fin r → Equiv.Perm (Fin 3)) :
    tripleLinkFamilySemanticExtension p (tripleLinkFamilyLocalPermute τ P) := by
  intro a i
  simpa [tripleLinkFamilyLocalPermute, tripleLinkFamilyPoints,
    tripleLinkFamilyPointsRaw] using hP a (τ a i)

/-- Reindex each block `a` by `τ a = (b, π)`: swap its two sides when `b = true`, and relabel its
three links by `π`. -/
def tripleLinkFamilyOrientedIndex {r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3)) :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex r
  | Sum.inl ⟨a, i⟩ =>
      if (τ a).1 = true then
        Sum.inr ⟨a, (τ a).2 i⟩
      else
        Sum.inl ⟨a, (τ a).2 i⟩
  | Sum.inr ⟨a, i⟩ =>
      if (τ a).1 = true then
        Sum.inl ⟨a, (τ a).2 i⟩
      else
        Sum.inr ⟨a, (τ a).2 i⟩

/-- The inverse of `tripleLinkFamilyOrientedIndex τ`. -/
def tripleLinkFamilyOrientedIndexInv {r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3)) :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex r
  | Sum.inl ⟨a, i⟩ =>
      if (τ a).1 = true then
        Sum.inr ⟨a, (τ a).2.symm i⟩
      else
        Sum.inl ⟨a, (τ a).2.symm i⟩
  | Sum.inr ⟨a, i⟩ =>
      if (τ a).1 = true then
        Sum.inl ⟨a, (τ a).2.symm i⟩
      else
        Sum.inr ⟨a, (τ a).2.symm i⟩

lemma tripleLinkFamilyOrientedIndex_left_inv {r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3)) :
    Function.LeftInverse (tripleLinkFamilyOrientedIndexInv τ)
      (tripleLinkFamilyOrientedIndex τ) := by
  intro i
  cases i with
  | inl i =>
      by_cases h : (τ i.1).1 = true <;>
        simp [tripleLinkFamilyOrientedIndex,
          tripleLinkFamilyOrientedIndexInv, h] <;> rfl
  | inr i =>
      by_cases h : (τ i.1).1 = true <;>
        simp [tripleLinkFamilyOrientedIndex,
          tripleLinkFamilyOrientedIndexInv, h] <;> rfl

lemma tripleLinkFamilyOrientedIndex_injective {r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3)) :
    Function.Injective (tripleLinkFamilyOrientedIndex τ) :=
  (tripleLinkFamilyOrientedIndex_left_inv τ).injective

/-- Raw family data with block `a` side-swapped when `(τ a).1 = true` and its links relabelled by
`(τ a).2`. -/
def tripleLinkFamilyOrientedData {n d r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3))
    (z : TripleLinkFamilyData n d r) : TripleLinkFamilyData n d r :=
  fun a =>
    if (τ a).1 = true then
      (((z a).1.2, (z a).1.1),
        (fun i => (z a).2.2 ((τ a).2 i),
          fun i => (z a).2.1 ((τ a).2 i)))
    else
      ((z a).1,
        (fun i => (z a).2.1 ((τ a).2 i),
          fun i => (z a).2.2 ((τ a).2 i)))

lemma tripleLinkFamilyOrientedData_raw_eq {n d r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3))
    (z : TripleLinkFamilyData n d r)
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPointsRaw (tripleLinkFamilyOrientedData τ z) i =
      tripleLinkFamilyPointsRaw z (tripleLinkFamilyOrientedIndex τ i) := by
  cases i with
  | inl x =>
      by_cases h : (τ x.1).1 = true <;>
        simp [tripleLinkFamilyOrientedData,
          tripleLinkFamilyOrientedIndex, h, tripleLinkFamilyPointsRaw]
  | inr x =>
      by_cases h : (τ x.1).1 = true <;>
        simp [tripleLinkFamilyOrientedData,
          tripleLinkFamilyOrientedIndex, h, tripleLinkFamilyPointsRaw]

/-- The family pattern with each block reoriented and relabelled according to `τ`. -/
def tripleLinkFamilyOrientedPermute {n d r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r) : TripleLinkFamilyPattern n d r :=
  ⟨tripleLinkFamilyOrientedData τ P.1,
    by
      constructor
      · intro a
        by_cases h : (τ a).1 = true
        · simpa [tripleLinkFamilyOrientedData, h] using (P.2.1 a).symm
        · simpa [tripleLinkFamilyOrientedData, h] using P.2.1 a
      · intro i j hij
        apply tripleLinkFamilyOrientedIndex_injective τ
        apply P.2.2
        calc
          tripleLinkFamilyPointsRaw P.1
              (tripleLinkFamilyOrientedIndex τ i) =
              tripleLinkFamilyPointsRaw
                (tripleLinkFamilyOrientedData τ P.1) i :=
            (tripleLinkFamilyOrientedData_raw_eq τ P.1 i).symm
          _ = tripleLinkFamilyPointsRaw
                (tripleLinkFamilyOrientedData τ P.1) j := hij
          _ = tripleLinkFamilyPointsRaw P.1
                (tripleLinkFamilyOrientedIndex τ j) :=
            tripleLinkFamilyOrientedData_raw_eq τ P.1 j⟩

lemma tripleLinkFamilyOrientedPermute_raw_eq {n d r : ℕ}
    (τ : Fin r → Bool × Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r)
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPointsRaw
        (tripleLinkFamilyOrientedPermute τ P).1 i =
      tripleLinkFamilyPointsRaw P.1
        (tripleLinkFamilyOrientedIndex τ i) :=
  tripleLinkFamilyOrientedData_raw_eq τ P.1 i

lemma tripleLinkFamilyOrientedPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : TripleLinkFamilyPattern n d r}
    (hP : tripleLinkFamilySemanticExtension p P)
    (τ : Fin r → Bool × Equiv.Perm (Fin 3)) :
    tripleLinkFamilySemanticExtension p
      (tripleLinkFamilyOrientedPermute τ P) := by
  intro a i
  by_cases h : (τ a).1 = true
  · have hinv := p.property.1
      (tripleLinkFamilyPoints P
        (Sum.inl (a, (τ a).2 i)))
    rw [hP a ((τ a).2 i)] at hinv
    simpa [tripleLinkFamilyOrientedPermute,
      tripleLinkFamilyOrientedData, tripleLinkFamilyPoints,
      tripleLinkFamilyPointsRaw, h] using hinv
  · simpa [tripleLinkFamilyOrientedPermute,
      tripleLinkFamilyOrientedData, tripleLinkFamilyPoints,
      tripleLinkFamilyPointsRaw, h] using hP a ((τ a).2 i)

/-- The block `a` of a family index. -/
def tripleLinkFamilyBlockIndex {r : ℕ} :
    TripleLinkFamilyIndex r → Fin r
  | Sum.inl ⟨a, _⟩ => a
  | Sum.inr ⟨a, _⟩ => a

/-- The link label `i : Fin 3` of a family index. -/
def tripleLinkFamilyPortIndex {r : ℕ} :
    TripleLinkFamilyIndex r → Fin 3
  | Sum.inl ⟨_, i⟩ => i
  | Sum.inr ⟨_, i⟩ => i

/-- The index map of `tripleLinkFamilyTwelvePermute σ τ`: reorient and relabel each block by `τ`,
then permute blocks by `σ`. -/
def tripleLinkFamilyTwelveIndex {r : ℕ} (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Bool × Equiv.Perm (Fin 3)) :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex r :=
  fun i => tripleLinkFamilyIndexPermute σ
    (tripleLinkFamilyOrientedIndex τ i)

lemma tripleLinkFamilyTwelveIndex_block {r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Bool × Equiv.Perm (Fin 3))
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyBlockIndex (tripleLinkFamilyTwelveIndex σ τ i) =
      σ (tripleLinkFamilyBlockIndex i) := by
  cases i with
  | inl x =>
      by_cases h : (τ x.1).1 = true <;>
        simp [tripleLinkFamilyTwelveIndex,
          tripleLinkFamilyBlockIndex, tripleLinkFamilyOrientedIndex,
          tripleLinkFamilyIndexPermute, h]
  | inr x =>
      by_cases h : (τ x.1).1 = true <;>
        simp [tripleLinkFamilyTwelveIndex,
          tripleLinkFamilyBlockIndex, tripleLinkFamilyOrientedIndex,
          tripleLinkFamilyIndexPermute, h]

lemma tripleLinkFamilyOrientedIndex_param_injective {r : ℕ}
    (a : Fin r) {τ υ : Fin r → Bool × Equiv.Perm (Fin 3)}
    (h : ∀ i : Fin 3,
      tripleLinkFamilyOrientedIndex τ (Sum.inl (a, i)) =
        tripleLinkFamilyOrientedIndex υ (Sum.inl (a, i))) :
    τ a = υ a := by
  by_cases ht : (τ a).1 = true <;>
    by_cases hu : (υ a).1 = true
  · apply Prod.ext
    · simp [ht, hu]
    · apply Equiv.ext
      intro i
      have hport := congrArg tripleLinkFamilyPortIndex (h i)
      simpa [tripleLinkFamilyPortIndex,
        tripleLinkFamilyOrientedIndex, ht, hu] using hport
  · have h0 := h (0 : Fin 3)
    simp [tripleLinkFamilyOrientedIndex, ht, hu] at h0
  · have h0 := h (0 : Fin 3)
    simp [tripleLinkFamilyOrientedIndex, ht, hu] at h0
  · apply Prod.ext
    · simp [ht, hu]
    · apply Equiv.ext
      intro i
      have hport := congrArg tripleLinkFamilyPortIndex (h i)
      simpa [tripleLinkFamilyPortIndex,
        tripleLinkFamilyOrientedIndex, ht, hu] using hport

/-- The action of a block permutation `σ` together with a side swap and a link relabelling in each
block (`12 = 2 · 3!` choices per block). -/
def tripleLinkFamilyTwelvePermute {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Bool × Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r) :
    TripleLinkFamilyPattern n d r :=
  tripleLinkFamilyOrientedPermute τ (tripleLinkFamilyPermute σ P)

lemma tripleLinkFamilyTwelvePermute_raw_eq {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Bool × Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r)
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPointsRaw
        (tripleLinkFamilyTwelvePermute σ τ P).1 i =
      tripleLinkFamilyPointsRaw P.1
        (tripleLinkFamilyTwelveIndex σ τ i) := by
  calc
    tripleLinkFamilyPointsRaw
          (tripleLinkFamilyTwelvePermute σ τ P).1 i =
        tripleLinkFamilyPointsRaw
          (tripleLinkFamilyPermute σ P).1
            (tripleLinkFamilyOrientedIndex τ i) :=
      tripleLinkFamilyOrientedPermute_raw_eq τ
        (tripleLinkFamilyPermute σ P) i
    _ = tripleLinkFamilyPointsRaw
          (fun a => P.1 (σ a))
            (tripleLinkFamilyOrientedIndex τ i) := by rfl
    _ = tripleLinkFamilyPointsRaw P.1
          (tripleLinkFamilyIndexPermute σ
            (tripleLinkFamilyOrientedIndex τ i)) :=
      tripleLinkFamilyPointsRaw_permute σ P.1
        (tripleLinkFamilyOrientedIndex τ i)
    _ = tripleLinkFamilyPointsRaw P.1
          (tripleLinkFamilyTwelveIndex σ τ i) := by rfl

lemma tripleLinkFamilyTwelvePermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : TripleLinkFamilyPattern n d r}
    (hP : tripleLinkFamilySemanticExtension p P)
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Bool × Equiv.Perm (Fin 3)) :
    tripleLinkFamilySemanticExtension p
      (tripleLinkFamilyTwelvePermute σ τ P) := by
  apply tripleLinkFamilyOrientedPermute_preserves_event
  exact tripleLinkFamilyPermute_preserves_event hP σ

lemma tripleLinkFamilyTwelvePermute_injective {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    Function.Injective (fun x : Equiv.Perm (Fin r) ×
        (Fin r → Bool × Equiv.Perm (Fin 3)) =>
      tripleLinkFamilyTwelvePermute x.1 x.2 P) := by
  intro x y hxy
  have hindex :
      ∀ i : TripleLinkFamilyIndex r,
        tripleLinkFamilyTwelveIndex x.1 x.2 i =
          tripleLinkFamilyTwelveIndex y.1 y.2 i := by
    intro i
    apply P.2.2
    rw [← tripleLinkFamilyTwelvePermute_raw_eq x.1 x.2 P i,
      ← tripleLinkFamilyTwelvePermute_raw_eq y.1 y.2 P i]
    exact congrArg
      (fun Q : TripleLinkFamilyPattern n d r =>
        tripleLinkFamilyPointsRaw Q.1 i) hxy
  have hσ : x.1 = y.1 := by
    apply Equiv.ext
    intro a
    have h := congrArg tripleLinkFamilyBlockIndex
      (hindex (Sum.inl (a, (0 : Fin 3))))
    have hx := tripleLinkFamilyTwelveIndex_block x.1 x.2
      (Sum.inl (a, (0 : Fin 3)))
    have hy := tripleLinkFamilyTwelveIndex_block y.1 y.2
      (Sum.inl (a, (0 : Fin 3)))
    calc
      x.1 a = tripleLinkFamilyBlockIndex
          (tripleLinkFamilyTwelveIndex x.1 x.2
            (Sum.inl (a, (0 : Fin 3)))) := by
              simpa [tripleLinkFamilyBlockIndex] using hx.symm
      _ = tripleLinkFamilyBlockIndex
          (tripleLinkFamilyTwelveIndex y.1 y.2
            (Sum.inl (a, (0 : Fin 3)))) := h
      _ = y.1 a := by
              simpa [tripleLinkFamilyBlockIndex] using hy
  have hτ : x.2 = y.2 := by
    funext a
    apply tripleLinkFamilyOrientedIndex_param_injective a
    intro i
    have h := hindex (Sum.inl (a, i))
    have h' : tripleLinkFamilyOrientedIndex x.2 (Sum.inl (a, i)) =
        tripleLinkFamilyOrientedIndex y.2 (Sum.inl (a, i)) := by
      apply tripleLinkFamilyIndexPermute_injective y.1
      rw [hσ] at h
      exact h
    exact h'
  exact Prod.ext hσ hτ

/-- The index map of `tripleLinkFamilyCombinedPermute σ τ`. -/
def tripleLinkFamilyCombinedIndex {r : ℕ} (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 3)) :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex r
  | Sum.inl ⟨a, i⟩ => Sum.inl ⟨σ a, τ a i⟩
  | Sum.inr ⟨a, i⟩ => Sum.inr ⟨σ a, τ a i⟩

/-- The action of a block permutation `σ` together with a link relabelling in each block
(`3!` choices per block, no side swap). -/
def tripleLinkFamilyCombinedPermute {n d r : ℕ} (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r) : TripleLinkFamilyPattern n d r :=
  tripleLinkFamilyLocalPermute τ (tripleLinkFamilyPermute σ P)

lemma tripleLinkFamilyCombinedPermute_raw_eq {n d r : ℕ}
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 3))
    (P : TripleLinkFamilyPattern n d r)
    (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPointsRaw (tripleLinkFamilyCombinedPermute σ τ P).1 i =
      tripleLinkFamilyPointsRaw P.1 (tripleLinkFamilyCombinedIndex σ τ i) := by
  cases i <;> rfl

lemma tripleLinkFamilyCombinedPermute_preserves_event {n d r : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    {P : TripleLinkFamilyPattern n d r}
    (hP : tripleLinkFamilySemanticExtension p P)
    (σ : Equiv.Perm (Fin r))
    (τ : Fin r → Equiv.Perm (Fin 3)) :
    tripleLinkFamilySemanticExtension p
      (tripleLinkFamilyCombinedPermute σ τ P) := by
  apply tripleLinkFamilyLocalPermute_preserves_event
  exact tripleLinkFamilyPermute_preserves_event hP σ

lemma tripleLinkFamilyCombinedPermute_injective {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    Function.Injective (fun x : Equiv.Perm (Fin r) ×
        (Fin r → Equiv.Perm (Fin 3)) =>
      tripleLinkFamilyCombinedPermute x.1 x.2 P) := by
  intro x y hxy
  have hindex :
      ∀ i : TripleLinkFamilyIndex r,
        tripleLinkFamilyCombinedIndex x.1 x.2 i =
          tripleLinkFamilyCombinedIndex y.1 y.2 i := by
    intro i
    apply P.2.2
    rw [← tripleLinkFamilyCombinedPermute_raw_eq x.1 x.2 P i,
      ← tripleLinkFamilyCombinedPermute_raw_eq y.1 y.2 P i]
    exact congrArg
      (fun Q : TripleLinkFamilyPattern n d r =>
        tripleLinkFamilyPointsRaw Q.1 i) hxy
  have hσ : x.1 = y.1 := by
    apply Equiv.ext
    intro a
    have h := hindex (Sum.inl (a, (0 : Fin 3)))
    have hp := Sum.inl.inj h
    exact congrArg (fun z => z.1) hp
  have hτ : x.2 = y.2 := by
    funext a
    apply Equiv.ext
    intro i
    have h := hindex (Sum.inl (a, i))
    have hp := Sum.inl.inj h
    exact congrArg (fun z => z.2) hp
  exact Prod.ext hσ hτ

/-- The family patterns whose links are all present in `p`. -/
def tripleLinkFamilyWitnessFinset {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Finset (TripleLinkFamilyPattern n d r) := by
  classical
  exact (Finset.univ : Finset (TripleLinkFamilyPattern n d r)).filter
    (tripleLinkFamilySemanticExtension p)

/-- Pairings of `Fin n × Fin d` containing `r` triple links on pairwise distinct ports. -/
def tripleLinkFamilyEventType (n d r : ℕ) :=
  {p : FinitePairingOn (Fin n × Fin d) //
    rTripleLinksInDistinctPorts (r := r) p}

noncomputable instance tripleLinkFamilyEventTypeFintype
    (n d r : ℕ) : Fintype (tripleLinkFamilyEventType n d r) := by
  unfold tripleLinkFamilyEventType
  infer_instance

/-- The inclusion of `r`-family indices into `s`-family indices for `r ≤ s`, via the first `r`
blocks. -/
def tripleLinkFamilyIndexRestrict {r s : ℕ} (hr : r ≤ s) :
    TripleLinkFamilyIndex r → TripleLinkFamilyIndex s
  | Sum.inl ⟨a, i⟩ => Sum.inl ⟨Fin.castLE hr a, i⟩
  | Sum.inr ⟨a, i⟩ => Sum.inr ⟨Fin.castLE hr a, i⟩

lemma tripleLinkFamilyIndexRestrict_injective {r s : ℕ} (hr : r ≤ s) :
    Function.Injective (tripleLinkFamilyIndexRestrict hr) := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have hpair :
              (Fin.castLE hr i.1, i.2) = (Fin.castLE hr j.1, j.2) :=
            Sum.inl.inj hij
          exact congrArg Sum.inl
            (Prod.ext
              (Fin.castLE_injective hr
                (congrArg (fun z : Fin s × Fin 3 => z.1) hpair))
              (congrArg (fun z : Fin s × Fin 3 => z.2) hpair))
      | inr j =>
          cases hij
  | inr i =>
      cases j with
      | inl j =>
          cases hij
      | inr j =>
          have hpair :
              (Fin.castLE hr i.1, i.2) = (Fin.castLE hr j.1, j.2) :=
            Sum.inr.inj hij
          exact congrArg Sum.inr
            (Prod.ext
              (Fin.castLE_injective hr
                (congrArg (fun z : Fin s × Fin 3 => z.1) hpair))
              (congrArg (fun z : Fin s × Fin 3 => z.2) hpair))

/-- The first `r` blocks of `s`-family data. -/
def tripleLinkFamilyDataRestrict {n d r s : ℕ} (hr : r ≤ s)
    (z : TripleLinkFamilyData n d s) : TripleLinkFamilyData n d r :=
  fun a => z (Fin.castLE hr a)

lemma tripleLinkFamilyPointsRaw_restrict {n d r s : ℕ} (hr : r ≤ s)
    (z : TripleLinkFamilyData n d s) (i : TripleLinkFamilyIndex r) :
    tripleLinkFamilyPointsRaw (tripleLinkFamilyDataRestrict hr z) i =
      tripleLinkFamilyPointsRaw z (tripleLinkFamilyIndexRestrict hr i) := by
  cases i <;> rfl

/-- The first `r` blocks of an `s`-family pattern, for `r ≤ s`. -/
def tripleLinkFamilyPatternRestrict {n d r s : ℕ} (hr : r ≤ s)
    (P : TripleLinkFamilyPattern n d s) : TripleLinkFamilyPattern n d r where
  val := tripleLinkFamilyDataRestrict hr P.1
  property := by
    constructor
    · intro a
      exact P.2.1 (Fin.castLE hr a)
    · intro i j hij
      apply tripleLinkFamilyIndexRestrict_injective hr
      apply P.2.2
      calc
        tripleLinkFamilyPointsRaw P.1 (tripleLinkFamilyIndexRestrict hr i) =
            tripleLinkFamilyPointsRaw (tripleLinkFamilyDataRestrict hr P.1) i :=
          (tripleLinkFamilyPointsRaw_restrict hr P.1 i).symm
        _ = tripleLinkFamilyPointsRaw (tripleLinkFamilyDataRestrict hr P.1) j := hij
        _ = tripleLinkFamilyPointsRaw P.1 (tripleLinkFamilyIndexRestrict hr j) :=
          tripleLinkFamilyPointsRaw_restrict hr P.1 j

lemma rTripleLinksInDistinctPorts_mono {n d r s : ℕ} (hr : r ≤ s)
    {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : rTripleLinksInDistinctPorts (r := s) p) :
    rTripleLinksInDistinctPorts (r := r) p := by
  rcases hevent with ⟨P, hP⟩
  refine ⟨tripleLinkFamilyPatternRestrict hr P, ?_⟩
  intro a i
  simpa [tripleLinkFamilyPatternRestrict, tripleLinkFamilyDataRestrict,
    tripleLinkFamilyPoints, tripleLinkFamilyPointsRaw] using
    hP (Fin.castLE hr a) i

/-- An `s`-family event is an `r`-family event when `r ≤ s`. -/
def tripleLinkFamilyEventRestrict {n d r s : ℕ} (hr : r ≤ s) :
    tripleLinkFamilyEventType n d s → tripleLinkFamilyEventType n d r :=
  fun p => ⟨p.1, rTripleLinksInDistinctPorts_mono hr p.2⟩

lemma tripleLinkFamilyEventRestrict_injective {n d r s : ℕ} (hr : r ≤ s) :
    Function.Injective (tripleLinkFamilyEventRestrict (n := n) (d := d) hr) := by
  intro p q hpq
  apply Subtype.ext
  simpa [tripleLinkFamilyEventRestrict] using
    congrArg (fun z : tripleLinkFamilyEventType n d r => z.1) hpq

/-- The probability of `r` triple links on distinct ports is antitone in `r`. -/
theorem tripleLinkFamilyPairingProbability_mono {n d r s : ℕ} (hr : r ≤ s) :
    tripleLinkFamilyPairingProbability n d s ≤
      tripleLinkFamilyPairingProbability n d r := by
  have hcard :
      Fintype.card (tripleLinkFamilyEventType n d s) ≤
        Fintype.card (tripleLinkFamilyEventType n d r) :=
    Fintype.card_le_of_injective
      (tripleLinkFamilyEventRestrict (n := n) (d := d) hr)
      (tripleLinkFamilyEventRestrict_injective (n := n) (d := d) hr)
  have hcardR :
      (Fintype.card (tripleLinkFamilyEventType n d s) : ℝ) ≤
        (Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) := by
    exact_mod_cast hcard
  unfold tripleLinkFamilyPairingProbability
  simpa [tripleLinkFamilyEventType] using
    (div_le_div_of_nonneg_right hcardR
      (show (0 : ℝ) ≤ Fintype.card (FinitePairingOn (Fin n × Fin d)) by positivity))

/-! ## Cell pairs carrying exactly three links -/

/-- The ports `i` of cell `u` whose mate under `p` lies in cell `v`. -/
def pairingCellFiber {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (u v : Fin n) : Type :=
  {i : Fin d // (p.1 (u, i)).1 = v}

noncomputable instance pairingCellFiberFintype {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n) :
    Fintype (pairingCellFiber p u v) := by
  unfold pairingCellFiber
  infer_instance

/-- The number of links of `p` from cell `u` to cell `v`. -/
def pairingCellMultiplicity {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d))
    (u v : Fin n) : ℕ :=
  Fintype.card (pairingCellFiber p u v)

/-- There are `r` distinct cell pairs `u < v` joined by exactly three links of `p`. -/
def rTripleCellPairs {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Prop :=
  ∃ c : Fin r → Fin n × Fin n,
    Function.Injective c ∧
      ∀ a, (c a).1 < (c a).2 ∧
        pairingCellMultiplicity p (c a).1 (c a).2 = 3

/-- The cell pairs `u < v` joined by exactly three links of `p`. -/
def tripleCellPairFinset {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    uv.1 < uv.2 ∧ pairingCellMultiplicity p uv.1 uv.2 = 3

theorem rTripleCellPairs_iff_card_le {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    rTripleCellPairs (r := r) p ↔
      r ≤ (tripleCellPairFinset p).card := by
  constructor
  · rintro ⟨c, hc, htriple⟩
    let f : Fin r → {uv // uv ∈ tripleCellPairFinset p} := fun a =>
      ⟨c a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htriple a⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply hc
      exact congrArg Subtype.val hab
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hcard
    simpa [tripleCellPairFinset] using hcard
  · intro hcard
    let e : {uv // uv ∈ tripleCellPairFinset p} ≃
        Fin ((tripleCellPairFinset p).card) := by
      apply Fintype.equivOfCardEq
      simp
    let f : Fin r → {uv // uv ∈ tripleCellPairFinset p} := fun a =>
      e.symm (Fin.castLE hcard a)
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.castLE_injective hcard
      exact e.symm.injective (by simpa [f] using hab)
    refine ⟨fun a => (f a).1, ?_, ?_⟩
    · intro a b hab
      apply hf
      apply Subtype.ext
      exact hab
    · intro a
      exact Finset.mem_filter.mp (f a).2 |>.2

/-- The triple-link data of a cell pair `(u, v)` with exactly three links: an enumeration `f` of the
three ports of `u` linked to `v`, and the mates `g i` of `(u, f i)` in `v`. -/
noncomputable def tripleLinkCellPairData {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 3) : TripleLinkData n d :=
  let e : Fin 3 ≃ pairingCellFiber p u v := by
    apply Fintype.equivOfCardEq
    simpa [pairingCellMultiplicity] using hcard.symm
  let f : Fin 3 → Fin d := fun i => (e i).1
  let g : Fin 3 → Fin d := fun i => (p.1 (u, f i)).2
  ((u, v), (f, g))

lemma tripleLinkCellPairData_left_cell {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 3) :
    (tripleLinkCellPairData p u v hcard).1.1 = u := by
  simp [tripleLinkCellPairData]

lemma tripleLinkCellPairData_right_cell {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 3) :
    (tripleLinkCellPairData p u v hcard).1.2 = v := by
  simp [tripleLinkCellPairData]

lemma tripleLinkCellPairData_left_injective {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 3) :
    Function.Injective (tripleLinkCellPairData p u v hcard).2.1 := by
  intro i j hij
  unfold tripleLinkCellPairData at hij
  dsimp at hij
  apply (Fintype.equivOfCardEq (α := Fin 3)
    (β := pairingCellFiber p u v) (by
      simpa [pairingCellMultiplicity] using hcard.symm)).injective
  apply Subtype.ext
  exact hij

lemma pairingCellPortMap_right_injective {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (e : Fin 3 ≃ pairingCellFiber p u v) :
    Function.Injective (fun i : Fin 3 => (p.1 (u, (e i).1)).2) := by
  intro i j hij
  have hpoint : p.1 (u, (e i).1) = p.1 (u, (e j).1) := by
    apply Prod.ext
    · exact (e i).2.trans (e j).2.symm
    · exact hij
  have hsource := (Function.Involutive.injective p.property.1) hpoint
  have hports : (e i).1 = (e j).1 := congrArg Prod.snd hsource
  apply e.injective
  exact Subtype.ext hports

lemma tripleLinkCellPairData_right_injective {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 3) :
    Function.Injective (tripleLinkCellPairData p u v hcard).2.2 := by
  let e : Fin 3 ≃ pairingCellFiber p u v := by
    apply Fintype.equivOfCardEq
    simpa [pairingCellMultiplicity] using hcard.symm
  simpa [tripleLinkCellPairData, e] using
    pairingCellPortMap_right_injective p u v e

lemma tripleLinkCellPairData_pair_eval {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) (u v : Fin n)
    (hcard : pairingCellMultiplicity p u v = 3) (i : Fin 3) :
    p.1 (u, (tripleLinkCellPairData p u v hcard).2.1 i) =
      (v, (tripleLinkCellPairData p u v hcard).2.2 i) := by
  unfold tripleLinkCellPairData
  dsimp
  apply Prod.ext
  · exact (Fintype.equivOfCardEq (α := Fin 3)
      (β := pairingCellFiber p u v) (by
        simpa [pairingCellMultiplicity] using hcard.symm) i).2
  · rfl

/-- `r` cell pairs with exactly three links each give `r` triple links on pairwise distinct
ports. -/
theorem rTripleCellPairs_implies_rTripleLinksInDistinctPorts
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : rTripleCellPairs (r := r) p) :
    rTripleLinksInDistinctPorts (r := r) p := by
  rcases hevent with ⟨c, hc, htriple⟩
  let z : TripleLinkFamilyData n d r := fun a =>
    tripleLinkCellPairData p (c a).1 (c a).2 (htriple a).2
  have hz_cells : ∀ a, (z a).1.1 ≠ (z a).1.2 := by
    intro a
    simpa [z, tripleLinkCellPairData] using ne_of_lt (htriple a).1
  have heval : ∀ (a : Fin r) (i : Fin 3),
      p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (a, i))) =
        tripleLinkFamilyPointsRaw z (Sum.inr (a, i)) := by
    intro a i
    have hleft := tripleLinkCellPairData_left_cell
      p (c a).1 (c a).2 (htriple a).2
    have hright := tripleLinkCellPairData_right_cell
      p (c a).1 (c a).2 (htriple a).2
    change p.1 ((z a).1.1, (z a).2.1 i) =
      ((z a).1.2, (z a).2.2 i)
    rw [show (z a).1.1 = (c a).1 by simpa [z] using hleft,
      show (z a).1.2 = (c a).2 by simpa [z] using hright]
    exact tripleLinkCellPairData_pair_eval p
      (c a).1 (c a).2 (htriple a).2 i
  have hz_points : Function.Injective (tripleLinkFamilyPointsRaw z) := by
    intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            have hmate :
                tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2)) =
                  tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2)) := by
              calc
                tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2)) =
                    p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2))) :=
                  (heval i.1 i.2).symm
                _ = p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2))) :=
                  congrArg p.1 hij
                _ = tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2)) :=
                  heval j.1 j.2
            have hleftCell : (c i.1).1 = (c j.1).1 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hij
            have hrightCell : (c i.1).2 = (c j.1).2 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hmate
            have hcell : c i.1 = c j.1 := Prod.ext hleftCell hrightCell
            have hab : i.1 = j.1 := hc hcell
            have hport : (z i.1).2.1 i.2 = (z i.1).2.1 j.2 := by
              have hport0 : (z i.1).2.1 i.2 = (z j.1).2.1 j.2 := by
                simpa [tripleLinkFamilyPointsRaw] using
                  congrArg (fun x : Fin n × Fin d => x.2) hij
              simpa [hab] using hport0
            have hij' : i.2 = j.2 := by
              apply tripleLinkCellPairData_left_injective
                p (c i.1).1 (c i.1).2 (htriple i.1).2
              simpa [z] using hport
            exact congrArg (fun k : Fin r × Fin 3 =>
              (Sum.inl k : TripleLinkFamilyIndex r)) (Prod.ext hab hij')
        | inr j =>
            have hrev :
                tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) =
                  tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2)) := by
              have hright :
                  p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2))) =
                    tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) := by
                calc
                  p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2))) =
                      p.1 (p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)))) := by
                    rw [heval j.1 j.2]
                  _ = tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) :=
                    p.property.1 _
              calc
                tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) =
                    p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2))) :=
                  hright.symm
                _ = p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2))) :=
                  (congrArg p.1 hij).symm
                _ = tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2)) :=
                  heval i.1 i.2
            have hleftCell : (c i.1).1 = (c j.1).2 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hij
            have hrightCell : (c j.1).1 = (c i.1).2 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hrev
            exfalso
            have hltI := (htriple i.1).1
            have hltJ := (htriple j.1).1
            omega
    | inr i =>
        cases j with
        | inl j =>
            have hrev :
                tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) =
                  tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2)) := by
              have hright :
                  p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2))) =
                    tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) := by
                calc
                  p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2))) =
                      p.1 (p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)))) := by
                    rw [heval i.1 i.2]
                  _ = tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) :=
                    p.property.1 _
              calc
                tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) =
                    p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2))) :=
                  hright.symm
                _ = p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2))) :=
                  congrArg p.1 hij
                _ = tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2)) :=
                  heval j.1 j.2
            exfalso
            have hleftCell : (c j.1).1 = (c i.1).2 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hij.symm
            have hrightCell : (c i.1).1 = (c j.1).2 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hrev
            have hltI := (htriple i.1).1
            have hltJ := (htriple j.1).1
            omega
        | inr j =>
            have hmate :
                tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) =
                  tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) := by
              calc
                tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) =
                    p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2))) := by
                  have hright :
                      p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2))) =
                        tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) := by
                    calc
                      p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (i.1, i.2))) =
                          p.1 (p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)))) := by
                        rw [heval i.1 i.2]
                      _ = tripleLinkFamilyPointsRaw z (Sum.inl (i.1, i.2)) :=
                        p.property.1 _
                  exact hright.symm
                _ = p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2))) :=
                  congrArg p.1 hij
                _ = tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) := by
                  have hright :
                      p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2))) =
                        tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) := by
                    calc
                      p.1 (tripleLinkFamilyPointsRaw z (Sum.inr (j.1, j.2))) =
                          p.1 (p.1 (tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)))) := by
                        rw [heval j.1 j.2]
                      _ = tripleLinkFamilyPointsRaw z (Sum.inl (j.1, j.2)) :=
                        p.property.1 _
                  exact hright
            have hleftCell : (c i.1).2 = (c j.1).2 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hij
            have hrightCell : (c i.1).1 = (c j.1).1 := by
              simpa [z, tripleLinkFamilyPointsRaw, tripleLinkCellPairData] using
                congrArg (fun x : Fin n × Fin d => x.1) hmate
            have hcell : c i.1 = c j.1 := Prod.ext hrightCell hleftCell
            have hab : i.1 = j.1 := hc hcell
            have hport : (z i.1).2.2 i.2 = (z i.1).2.2 j.2 := by
              have hport0 : (z i.1).2.2 i.2 = (z j.1).2.2 j.2 := by
                simpa [tripleLinkFamilyPointsRaw] using
                  congrArg (fun x : Fin n × Fin d => x.2) hij
              simpa [hab] using hport0
            have hij' : i.2 = j.2 := by
              apply tripleLinkCellPairData_right_injective
                p (c i.1).1 (c i.1).2 (htriple i.1).2
              simpa [z] using hport
            exact congrArg (fun k : Fin r × Fin 3 =>
              (Sum.inr k : TripleLinkFamilyIndex r)) (Prod.ext hab hij')
  refine ⟨⟨z, ⟨hz_cells, hz_points⟩⟩, ?_⟩
  intro a i
  simpa [tripleLinkFamilyPoints, tripleLinkFamilyPointsRaw] using heval a i

/-- The family patterns witnessed by `p`, as a type. -/
def tripleLinkFamilyWitnessType {n d r : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  {P : TripleLinkFamilyPattern n d r //
    tripleLinkFamilySemanticExtension p P}

noncomputable instance tripleLinkFamilyWitnessTypeFintype
    (n d r : ℕ) (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (tripleLinkFamilyWitnessType (r := r) p) := by
  unfold tripleLinkFamilyWitnessType
  infer_instance

/-- The witness type of `p` is equivalent to the witness finset of `p`. -/
noncomputable def tripleLinkFamilyWitnessTypeEquiv
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    tripleLinkFamilyWitnessType (r := r) p ≃
      {P // P ∈ tripleLinkFamilyWitnessFinset (r := r) p} where
  toFun P :=
    ⟨P.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩⟩
  invFun P :=
    ⟨P.1, (Finset.mem_filter.mp P.2).2⟩
  left_inv P := by
    apply Subtype.ext
    rfl
  right_inv P := by
    apply Subtype.ext
    rfl

theorem tripleLinkFamilyWitnessType_card_eq_finset_card
    {n d r : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (tripleLinkFamilyWitnessType (r := r) p) =
      (tripleLinkFamilyWitnessFinset (r := r) p).card := by
  rw [Fintype.card_congr (tripleLinkFamilyWitnessTypeEquiv p)]
  simp

/-- Double counting of incidences: pairs (event pairing, witness pattern) are equivalent to pairs
(pattern, event pairing extending it). -/
noncomputable def tripleLinkFamilyWitnessIncidenceEquiv (n d r : ℕ) :
  (Σ p : tripleLinkFamilyEventType n d r,
      tripleLinkFamilyWitnessType (r := r) p.1) ≃
      (Σ P : TripleLinkFamilyPattern n d r,
        {p : tripleLinkFamilyEventType n d r //
          tripleLinkFamilySemanticExtension p.1 P}) where
  toFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  invFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x
    rfl

/-- Event pairings witnessed by a fixed pattern `P` are exactly the extensions of its partial
pairing. -/
noncomputable def tripleLinkFamilyExtensionFiberEquiv
    {n d r : ℕ} (P : TripleLinkFamilyPattern n d r) :
    {p : tripleLinkFamilyEventType n d r //
        tripleLinkFamilySemanticExtension p.1 P} ≃
      pairingExtensions (tripleLinkFamilyPartialPairing P) where
  toFun p :=
    ⟨p.1.1, (tripleLinkFamilySemanticExtension_iff_pairingExtends).mp p.2⟩
  invFun q :=
    ⟨⟨q.1, ⟨P, (tripleLinkFamilySemanticExtension_iff_pairingExtends).mpr q.2⟩⟩,
      (tripleLinkFamilySemanticExtension_iff_pairingExtends).mpr q.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    rfl

/-- A pairing in the `r`-family event has at least `r! · 6^r` witnesses (block permutations and
link relabellings). -/
theorem tripleLinkFamilyWitness_card_ge_factorial_mul_six_pow
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : rTripleLinksInDistinctPorts (r := r) p) :
    r.factorial * 6 ^ r ≤
      (tripleLinkFamilyWitnessFinset (r := r) p).card := by
  rcases hevent with ⟨P, hP⟩
  let f : (Equiv.Perm (Fin r) × (Fin r → Equiv.Perm (Fin 3))) →
      tripleLinkFamilyWitnessType (r := r) p := fun x =>
    ⟨tripleLinkFamilyCombinedPermute x.1 x.2 P,
      tripleLinkFamilyCombinedPermute_preserves_event hP x.1 x.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply tripleLinkFamilyCombinedPermute_injective P
    exact congrArg Subtype.val hxy
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card (Equiv.Perm (Fin r) ×
        (Fin r → Equiv.Perm (Fin 3))) : ℕ) ≤
        (Fintype.card (tripleLinkFamilyWitnessType (r := r) p) : ℕ) := hcard
  have hcardFinset :
      Fintype.card (tripleLinkFamilyWitnessType (r := r) p) =
        (tripleLinkFamilyWitnessFinset (r := r) p).card :=
    tripleLinkFamilyWitnessType_card_eq_finset_card p
  rw [hcardFinset] at hcardR
  simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_fin, Nat.factorial, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] using hcardR

/-- A pairing in the `r`-family event has at least `r! · 12^r` witnesses (block permutations, side
swaps and link relabellings). -/
theorem tripleLinkFamilyWitness_card_ge_factorial_mul_twelve_pow
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : rTripleLinksInDistinctPorts (r := r) p) :
    r.factorial * 12 ^ r ≤
      (tripleLinkFamilyWitnessFinset (r := r) p).card := by
  rcases hevent with ⟨P, hP⟩
  let f : (Equiv.Perm (Fin r) ×
      (Fin r → Bool × Equiv.Perm (Fin 3))) →
      tripleLinkFamilyWitnessType (r := r) p := fun x =>
    ⟨tripleLinkFamilyTwelvePermute x.1 x.2 P,
      tripleLinkFamilyTwelvePermute_preserves_event hP x.1 x.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply tripleLinkFamilyTwelvePermute_injective P
    exact congrArg Subtype.val hxy
  have hcard := Fintype.card_le_of_injective f hf
  have hcardR :
      (Fintype.card (Equiv.Perm (Fin r) ×
        (Fin r → Bool × Equiv.Perm (Fin 3))) : ℕ) ≤
        (Fintype.card (tripleLinkFamilyWitnessType (r := r) p) : ℕ) := hcard
  have hcardFinset :
      Fintype.card (tripleLinkFamilyWitnessType (r := r) p) =
        (tripleLinkFamilyWitnessFinset (r := r) p).card :=
    tripleLinkFamilyWitnessType_card_eq_finset_card p
  rw [hcardFinset] at hcardR
  simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Nat.factorial, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] using hcardR

theorem tripleLinkFamilyWitness_card_ge_factorial
    {n d r : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (hevent : rTripleLinksInDistinctPorts (r := r) p) :
    r.factorial ≤ (tripleLinkFamilyWitnessFinset (r := r) p).card := by
  rcases hevent with ⟨P, hP⟩
  let f : Equiv.Perm (Fin r) → tripleLinkFamilyWitnessFinset p := fun σ =>
    ⟨tripleLinkFamilyPermute σ P, by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, tripleLinkFamilyPermute_preserves_event hP σ⟩⟩
  have hf : Function.Injective f := by
    intro σ τ h
    apply tripleLinkFamilyPermute_injective P
    exact congrArg Subtype.val h
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_perm] using hcard

theorem tripleLinkFamilyPattern_card_le (n d r : ℕ) :
    Fintype.card (TripleLinkFamilyPattern n d r) ≤
      (n * n * d ^ 3 * d ^ 3) ^ r := by
  calc
    Fintype.card (TripleLinkFamilyPattern n d r) ≤
        Fintype.card (TripleLinkFamilyData n d r) :=
      Fintype.card_subtype_le _
    _ = (n * n * d ^ 3 * d ^ 3) ^ r := by
      change Fintype.card (Fin r → TripleLinkData n d) =
        (n * n * d ^ 3 * d ^ 3) ^ r
      rw [Fintype.card_fun]
      simp [TripleLinkData, Nat.mul_assoc,
        Nat.mul_left_comm, Nat.mul_comm]

/-! ## Port counts by falling factorials

Counting the three ports on each side by injections `Fin 3 ↪ Fin d` gives the factor `[d]₃`
that appears in the McKay–Wormald moment term `M₃ = n*[d]₃`. -/
/-- Injective choices of three ports in a cell of size `d`. -/
def tripleLinkFamilyPortInjection (d : ℕ) :=
  {f : Fin 3 → Fin d // Function.Injective f}

noncomputable instance tripleLinkFamilyPortInjectionFintype (d : ℕ) :
    Fintype (tripleLinkFamilyPortInjection d) := by
  unfold tripleLinkFamilyPortInjection
  infer_instance

/-- Injective maps `Fin 3 → Fin d` as embeddings `Fin 3 ↪ Fin d`. -/
noncomputable def tripleLinkFamilyPortInjectionEquiv (d : ℕ) :
    tripleLinkFamilyPortInjection d ≃ (Fin 3 ↪ Fin d) where
  toFun f := ⟨f.1, f.2⟩
  invFun f := ⟨f, f.injective⟩
  left_inv f := by rfl
  right_inv f := by rfl

lemma tripleLinkFamilyPortInjection_card (d : ℕ) :
    Fintype.card (tripleLinkFamilyPortInjection d) =
      d * (d - 1) * (d - 2) := by
  rw [Fintype.card_congr (tripleLinkFamilyPortInjectionEquiv d)]
  rw [Fintype.card_embedding_eq]
  simp [Nat.descFactorial, Nat.mul_assoc, Nat.mul_comm]

/-- One triple link with three distinct ports on each side: an ordered pair of cells and two
injections `Fin 3 → Fin d`. -/
def tripleLinkFamilyDistinctPortData (n d : ℕ) :=
  (Fin n × Fin n) ×
    (tripleLinkFamilyPortInjection d × tripleLinkFamilyPortInjection d)

noncomputable instance tripleLinkFamilyDistinctPortDataFintype (n d : ℕ) :
    Fintype (tripleLinkFamilyDistinctPortData n d) := by
  unfold tripleLinkFamilyDistinctPortData
  infer_instance

lemma tripleLinkFamilyDistinctPortData_card (n d : ℕ) :
    Fintype.card (tripleLinkFamilyDistinctPortData n d) =
      n * n * (d * (d - 1) * (d - 2)) ^ 2 := by
  simp only [tripleLinkFamilyDistinctPortData, Fintype.card_prod,
    Fintype.card_fin, tripleLinkFamilyPortInjection_card]
  ring

/-- A family pattern viewed as `r` triple links with injective port choices. -/
def tripleLinkFamilyPattern_distinctPortData {n d r : ℕ}
    (P : TripleLinkFamilyPattern n d r) :
    Fin r → tripleLinkFamilyDistinctPortData n d :=
  fun a =>
    ((P.1 a).1,
      (⟨(P.1 a).2.1, by
        intro i j hij
        have hpoints :
            tripleLinkFamilyPointsRaw P.1 (Sum.inl (a, i)) =
              tripleLinkFamilyPointsRaw P.1 (Sum.inl (a, j)) := by
          simp [tripleLinkFamilyPointsRaw, hij]
        have hindex := P.2.2 hpoints
        exact congrArg Prod.snd (Sum.inl.inj hindex)⟩,
        ⟨(P.1 a).2.2, by
          intro i j hij
          have hpoints :
              tripleLinkFamilyPointsRaw P.1 (Sum.inr (a, i)) =
                tripleLinkFamilyPointsRaw P.1 (Sum.inr (a, j)) := by
            simp [tripleLinkFamilyPointsRaw, hij]
          have hindex := P.2.2 hpoints
          exact congrArg Prod.snd (Sum.inr.inj hindex)⟩))

lemma tripleLinkFamilyPattern_distinctPortData_injective {n d r : ℕ} :
    Function.Injective
      (tripleLinkFamilyPattern_distinctPortData (n := n) (d := d) (r := r)) := by
  intro P Q hPQ
  apply Subtype.ext
  funext a
  have ha := congrFun hPQ a
  have hend :
      (P.1 a).1 = (Q.1 a).1 := by
    simpa [tripleLinkFamilyPattern_distinctPortData] using
      congrArg (fun z : tripleLinkFamilyDistinctPortData n d => z.1) ha
  have hf :
      (P.1 a).2.1 = (Q.1 a).2.1 := by
    simpa [tripleLinkFamilyPattern_distinctPortData] using
      congrArg (fun z : tripleLinkFamilyDistinctPortData n d => z.2.1.1) ha
  have hg :
      (P.1 a).2.2 = (Q.1 a).2.2 := by
    simpa [tripleLinkFamilyPattern_distinctPortData] using
      congrArg (fun z : tripleLinkFamilyDistinctPortData n d => z.2.2.1) ha
  exact Prod.ext hend (Prod.ext hf hg)

/-- The number of `r`-family patterns is at most `(n² [d]₃²)^r`. -/
theorem tripleLinkFamilyPattern_card_le_falling_factorial
    (n d r : ℕ) :
    Fintype.card (TripleLinkFamilyPattern n d r) ≤
      (n * n * (d * (d - 1) * (d - 2)) ^ 2) ^ r := by
  have hcard := Fintype.card_le_of_injective
    (tripleLinkFamilyPattern_distinctPortData (n := n) (d := d) (r := r))
    tripleLinkFamilyPattern_distinctPortData_injective
  calc
    Fintype.card (TripleLinkFamilyPattern n d r) ≤
        Fintype.card (Fin r → tripleLinkFamilyDistinctPortData n d) := hcard
    _ = (n * n * (d * (d - 1) * (d - 2)) ^ 2) ^ r := by
      rw [Fintype.card_fun, tripleLinkFamilyDistinctPortData_card]
      simp [Nat.mul_assoc]

theorem tripleLinkFamilyIncidence_card_ge_factorial
    (n d r : ℕ) :
    r.factorial * Fintype.card (tripleLinkFamilyEventType n d r) ≤
      Fintype.card (Σ p : tripleLinkFamilyEventType n d r,
        tripleLinkFamilyWitnessType (r := r) p.1) := by
  have hsum :
      ∑ p : tripleLinkFamilyEventType n d r, r.factorial ≤
        ∑ p : tripleLinkFamilyEventType n d r,
          Fintype.card (tripleLinkFamilyWitnessType (r := r) p.1) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := tripleLinkFamilyWitness_card_ge_factorial (p := p.1) p.2
    rw [tripleLinkFamilyWitnessType_card_eq_finset_card]
    exact h
  calc
    r.factorial * Fintype.card (tripleLinkFamilyEventType n d r) =
        ∑ p : tripleLinkFamilyEventType n d r, r.factorial := by
      simp [Nat.mul_comm]
    _ ≤ ∑ p : tripleLinkFamilyEventType n d r,
          Fintype.card (tripleLinkFamilyWitnessType (r := r) p.1) := hsum
    _ = Fintype.card (Σ p : tripleLinkFamilyEventType n d r,
        tripleLinkFamilyWitnessType (r := r) p.1) := by
      rw [Fintype.card_sigma]

theorem tripleLinkFamilyIncidence_card_eq_extension_sum
    (n d r : ℕ) :
    Fintype.card (Σ p : tripleLinkFamilyEventType n d r,
        tripleLinkFamilyWitnessType (r := r) p.1) =
      ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) := by
  calc
    Fintype.card (Σ p : tripleLinkFamilyEventType n d r,
        tripleLinkFamilyWitnessType (r := r) p.1) =
        Fintype.card (Σ P : TripleLinkFamilyPattern n d r,
          {p : tripleLinkFamilyEventType n d r //
            tripleLinkFamilySemanticExtension p.1 P}) :=
      Fintype.card_congr (tripleLinkFamilyWitnessIncidenceEquiv n d r)
    _ = ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card {p : tripleLinkFamilyEventType n d r //
          tripleLinkFamilySemanticExtension p.1 P} := by
      rw [Fintype.card_sigma]
    _ = ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) := by
      apply Finset.sum_congr rfl
      intro P hP
      exact Fintype.card_congr (tripleLinkFamilyExtensionFiberEquiv P)

theorem tripleLinkFamilyExtension_sum_card_ge_factorial_mul_six_pow
    (n d r : ℕ) :
    r.factorial * 6 ^ r * Fintype.card (tripleLinkFamilyEventType n d r) ≤
      ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) := by
  have hsum :
      ∑ p : tripleLinkFamilyEventType n d r, r.factorial * 6 ^ r ≤
        ∑ p : tripleLinkFamilyEventType n d r,
          Fintype.card (tripleLinkFamilyWitnessType (r := r) p.1) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := tripleLinkFamilyWitness_card_ge_factorial_mul_six_pow
      (p := p.1) p.2
    rw [tripleLinkFamilyWitnessType_card_eq_finset_card]
    exact h
  calc
    r.factorial * 6 ^ r * Fintype.card (tripleLinkFamilyEventType n d r) =
        ∑ p : tripleLinkFamilyEventType n d r, r.factorial * 6 ^ r := by
      simp [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ ∑ p : tripleLinkFamilyEventType n d r,
          Fintype.card (tripleLinkFamilyWitnessType (r := r) p.1) := hsum
    _ = Fintype.card (Σ p : tripleLinkFamilyEventType n d r,
        tripleLinkFamilyWitnessType (r := r) p.1) := by
      rw [Fintype.card_sigma]
    _ = ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) :=
      tripleLinkFamilyIncidence_card_eq_extension_sum n d r

theorem tripleLinkFamilyExtension_sum_card_ge_factorial_mul_twelve_pow
    (n d r : ℕ) :
    r.factorial * 12 ^ r * Fintype.card (tripleLinkFamilyEventType n d r) ≤
      ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) := by
  have hsum :
      ∑ p : tripleLinkFamilyEventType n d r, r.factorial * 12 ^ r ≤
        ∑ p : tripleLinkFamilyEventType n d r,
          Fintype.card (tripleLinkFamilyWitnessType (r := r) p.1) := by
    apply Finset.sum_le_sum
    intro p hp
    have h := tripleLinkFamilyWitness_card_ge_factorial_mul_twelve_pow
      (p := p.1) p.2
    rw [tripleLinkFamilyWitnessType_card_eq_finset_card]
    exact h
  calc
    r.factorial * 12 ^ r * Fintype.card (tripleLinkFamilyEventType n d r) =
        ∑ p : tripleLinkFamilyEventType n d r, r.factorial * 12 ^ r := by
      simp [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ ∑ p : tripleLinkFamilyEventType n d r,
          Fintype.card (tripleLinkFamilyWitnessType (r := r) p.1) := hsum
    _ = Fintype.card (Σ p : tripleLinkFamilyEventType n d r,
        tripleLinkFamilyWitnessType (r := r) p.1) := by
      rw [Fintype.card_sigma]
    _ = ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) :=
      tripleLinkFamilyIncidence_card_eq_extension_sum n d r

theorem tripleLinkFamilyExtension_sum_card_ge_factorial
    (n d r : ℕ) :
    r.factorial * Fintype.card (tripleLinkFamilyEventType n d r) ≤
      ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) := by
  calc
    r.factorial * Fintype.card (tripleLinkFamilyEventType n d r) ≤
        Fintype.card (Σ p : tripleLinkFamilyEventType n d r,
          tripleLinkFamilyWitnessType (r := r) p.1) :=
      tripleLinkFamilyIncidence_card_ge_factorial n d r
    _ = ∑ P : TripleLinkFamilyPattern n d r,
        Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) :=
      tripleLinkFamilyIncidence_card_eq_extension_sum n d r

/-- The union bound for the `r`-family event improved by the factor `r!`. -/
theorem tripleLinkFamilyPairingProbability_le_factorial
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 3 * r) :
    tripleLinkFamilyPairingProbability n d r ≤
      ((((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r) *
          (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r)) /
        (r.factorial : ℝ) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hinc := tripleLinkFamilyExtension_sum_card_ge_factorial n d r
  have hincR :
      ((r.factorial : ℕ) : ℝ) *
          (Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) ≤
        ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) := by
    exact_mod_cast hinc
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hdenR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hposM : 0 < M - 3 * r := by
    simpa [M] using hpos
  have hsumProb :
      ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    calc
      ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          ∑ _P : TripleLinkFamilyPattern n d r,
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
        apply Finset.sum_le_sum
        intro P hP
        have hsupport :
            (tripleLinkFamilyPartialPairing P).support.card = 2 * (3 * r) := by
          change (tripleLinkFamilySupport P).card = 2 * (3 * r)
          rw [tripleLinkFamilySupport_card P]
          ring
        have hbound := pairingExtensionProbabilityOn_le_pow_inv
          (tripleLinkFamilyPartialPairing P) hα hsupport hposM
        simpa [pairingExtensionProbabilityOn] using hbound
      _ = (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
        simp
  have hpattern :
      Fintype.card (TripleLinkFamilyPattern n d r) ≤
        (n * n * d ^ 3 * d ^ 3) ^ r :=
    tripleLinkFamilyPattern_card_le n d r
  have hpatternR :
      (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hpattern
  have hinvNonneg :
      0 ≤ (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    positivity
  have hsumProb' :
      ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    calc
      ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := hsumProb
      _ ≤ ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) :=
        mul_le_mul_of_nonneg_right hpatternR hinvNonneg
  have hnormalized :
      ((r.factorial : ℕ) : ℝ) *
          ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    have hleft :
        ((r.factorial : ℕ) : ℝ) *
            ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
          ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      calc
        ((r.factorial : ℕ) : ℝ) *
              ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
            (((r.factorial : ℕ) : ℝ) *
                (Fintype.card (tripleLinkFamilyEventType n d r) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          ring
        _ ≤
            (∑ P : TripleLinkFamilyPattern n d r,
              (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          exact div_le_div_of_nonneg_right hincR (le_of_lt hdenR)
        _ = ∑ P : TripleLinkFamilyPattern n d r,
              (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          rw [Finset.sum_div]
    exact hleft.trans hsumProb'
  have hnormalized' :
      ((r.factorial : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d r ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    simpa [tripleLinkFamilyPairingProbability, tripleLinkFamilyEventType] using
      hnormalized
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by
    positivity
  apply (le_div_iff₀ hfactorial).2
  simpa [M, mul_comm] using hnormalized'

/-- The union bound for the `r`-family event improved by the factor `6^r r!`. -/
theorem tripleLinkFamilyPairingProbability_le_factorial_six_pow
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 3 * r) :
    tripleLinkFamilyPairingProbability n d r ≤
      ((((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r) *
          (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r)) /
        (((6 ^ r * r.factorial : ℕ) : ℝ)) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hinc := tripleLinkFamilyExtension_sum_card_ge_factorial_mul_six_pow n d r
  have hincR0 :
      ((r.factorial * 6 ^ r * Fintype.card
        (tripleLinkFamilyEventType n d r) : ℕ) : ℝ) ≤
        ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) := by
    exact_mod_cast hinc
  have hincR :
      ((r.factorial : ℕ) : ℝ) * ((6 ^ r : ℕ) : ℝ) *
          (Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) ≤
        ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) := by
    simpa [Nat.cast_mul] using hincR0
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hdenR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hposM : 0 < M - 3 * r := by
    simpa [M] using hpos
  have hsumProb :
      ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    calc
      ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          ∑ _P : TripleLinkFamilyPattern n d r,
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
        apply Finset.sum_le_sum
        intro P hP
        have hsupport :
            (tripleLinkFamilyPartialPairing P).support.card = 2 * (3 * r) := by
          change (tripleLinkFamilySupport P).card = 2 * (3 * r)
          rw [tripleLinkFamilySupport_card P]
          ring
        have hbound := pairingExtensionProbabilityOn_le_pow_inv
          (tripleLinkFamilyPartialPairing P) hα hsupport hposM
        simpa [pairingExtensionProbabilityOn] using hbound
      _ = (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
        simp
  have hpattern :
      Fintype.card (TripleLinkFamilyPattern n d r) ≤
        (n * n * d ^ 3 * d ^ 3) ^ r :=
    tripleLinkFamilyPattern_card_le n d r
  have hpatternR :
      (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hpattern
  have hinvNonneg :
      0 ≤ (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    positivity
  have hsumProb' :
      ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    calc
      ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := hsumProb
      _ ≤ ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) :=
        mul_le_mul_of_nonneg_right hpatternR hinvNonneg
  have hnormalized :
      ((r.factorial : ℕ) : ℝ) * ((6 ^ r : ℕ) : ℝ) *
          ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    have hleft :
        ((r.factorial : ℕ) : ℝ) * ((6 ^ r : ℕ) : ℝ) *
            ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
          ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      calc
        ((r.factorial : ℕ) : ℝ) * ((6 ^ r : ℕ) : ℝ) *
              ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
            (((r.factorial : ℕ) : ℝ) * ((6 ^ r : ℕ) : ℝ) *
                (Fintype.card (tripleLinkFamilyEventType n d r) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          ring
        _ ≤
            (∑ P : TripleLinkFamilyPattern n d r,
              (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          exact div_le_div_of_nonneg_right hincR (le_of_lt hdenR)
        _ = ∑ P : TripleLinkFamilyPattern n d r,
              (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          rw [Finset.sum_div]
    exact hleft.trans hsumProb'
  have hnormalized' :
      ((r.factorial : ℕ) : ℝ) * ((6 ^ r : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n d r ≤
        ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    simpa [tripleLinkFamilyPairingProbability, tripleLinkFamilyEventType] using
      hnormalized
  have hfactorial : (0 : ℝ) < ((6 ^ r * r.factorial : ℕ) : ℝ) := by
    positivity
  apply (le_div_iff₀ hfactorial).2
  simpa [M, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hnormalized'

/-- The union bound for the `r`-family event with falling-factorial port counts, improved by the
factor `12^r r!`: at most `(n² [d]₃²)^r / (2(M - 3r))^(3r) / (12^r r!)` with `M = n*d/2`. -/
theorem tripleLinkFamilyPairingProbability_le_factorial_twelve_pow
    {n d r : ℕ} (hparity : 2 ∣ n * d)
    (hpos : 0 < n * d / 2 - 3 * r) :
    tripleLinkFamilyPairingProbability n d r ≤
      ((((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r) *
          (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r)) /
        (((12 ^ r * r.factorial : ℕ) : ℝ)) := by
  let M : ℕ := n * d / 2
  have hα : Fintype.card (Fin n × Fin d) = 2 * M := by
    have hhalf : 2 * (n * d / 2) = n * d := by omega
    simpa [M] using hhalf.symm
  have hinc := tripleLinkFamilyExtension_sum_card_ge_factorial_mul_twelve_pow n d r
  have hincR0 :
      ((r.factorial * 12 ^ r * Fintype.card
        (tripleLinkFamilyEventType n d r) : ℕ) : ℝ) ≤
        ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) := by
    exact_mod_cast hinc
  have hincR :
      ((r.factorial : ℕ) : ℝ) * ((12 ^ r : ℕ) : ℝ) *
          (Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) ≤
        ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) := by
    simpa [Nat.cast_mul] using hincR0
  have hden : 0 < Fintype.card (FinitePairingOn (Fin n × Fin d)) := by
    let e : Fin (2 * M) ≃ Fin n × Fin d := by
      apply Fintype.equivOfCardEq
      simpa using hα.symm
    rw [finitePairingOn_card_eq_doubleFactorial M e]
    positivity
  have hdenR :
      (0 : ℝ) < (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
    exact_mod_cast hden
  have hposM : 0 < M - 3 * r := by
    simpa [M] using hpos
  have hsumProb :
      ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    calc
      ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          ∑ _P : TripleLinkFamilyPattern n d r,
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
        apply Finset.sum_le_sum
        intro P hP
        have hsupport :
            (tripleLinkFamilyPartialPairing P).support.card = 2 * (3 * r) := by
          change (tripleLinkFamilySupport P).card = 2 * (3 * r)
          rw [tripleLinkFamilySupport_card P]
          ring
        have hbound := pairingExtensionProbabilityOn_le_pow_inv
          (tripleLinkFamilyPartialPairing P) hα hsupport hposM
        simpa [pairingExtensionProbabilityOn] using hbound
      _ = (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
        simp
  have hpattern :
      Fintype.card (TripleLinkFamilyPattern n d r) ≤
        (n * n * (d * (d - 1) * (d - 2)) ^ 2) ^ r :=
    tripleLinkFamilyPattern_card_le_falling_factorial n d r
  have hpatternR :
      (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) ≤
        ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r := by
    exact_mod_cast hpattern
  have hinvNonneg :
      0 ≤ (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    positivity
  have hsumProb' :
      ∑ P : TripleLinkFamilyPattern n d r,
          (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
        ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    calc
      ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) ≤
          (Fintype.card (TripleLinkFamilyPattern n d r) : ℝ) *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := hsumProb
      _ ≤ ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) :=
        mul_le_mul_of_nonneg_right hpatternR hinvNonneg
  have hnormalized :
      ((r.factorial : ℕ) : ℝ) * ((12 ^ r : ℕ) : ℝ) *
          ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
        ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    have hleft :
        ((r.factorial : ℕ) : ℝ) * ((12 ^ r : ℕ) : ℝ) *
            ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) ≤
          ∑ P : TripleLinkFamilyPattern n d r,
            (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      calc
        ((r.factorial : ℕ) : ℝ) * ((12 ^ r : ℕ) : ℝ) *
              ((Fintype.card (tripleLinkFamilyEventType n d r) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
            (((r.factorial : ℕ) : ℝ) * ((12 ^ r : ℕ) : ℝ) *
                (Fintype.card (tripleLinkFamilyEventType n d r) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          ring
        _ ≤
            (∑ P : TripleLinkFamilyPattern n d r,
              (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ)) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          exact div_le_div_of_nonneg_right hincR (le_of_lt hdenR)
        _ = ∑ P : TripleLinkFamilyPattern n d r,
              (Fintype.card (pairingExtensions (tripleLinkFamilyPartialPairing P)) : ℝ) /
                (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
          rw [Finset.sum_div]
    exact hleft.trans hsumProb'
  have hnormalized' :
      ((r.factorial : ℕ) : ℝ) * ((12 ^ r : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n d r ≤
        ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (M - 3 * r) : ℕ) : ℝ)) ^ (3 * r) := by
    simpa [tripleLinkFamilyPairingProbability, tripleLinkFamilyEventType] using
      hnormalized
  have hfactorial : (0 : ℝ) < ((12 ^ r * r.factorial : ℕ) : ℝ) := by
    positivity
  apply (le_div_iff₀ hfactorial).2
  simpa [M, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hnormalized'

/-- At the regular scale (`n*d` even, `n > 0`, `n*d ≥ 16`, `12 r ≤ n*d`), the `r`-family event has
probability at most `((M₃²/M³)/12)^r / r!`, with `M = n*d/2` and `M₃ = n*[d]₃`. -/
theorem tripleLinkFamilyPairingProbability_le_factorial_twelve_pow_regular_scale
    {n d r : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 12 * r ≤ n * d) :
    tripleLinkFamilyPairingProbability n d r ≤
      (((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
          ((n * d / 2 : ℕ) : ℝ) ^ 3) / 12) ^ r) /
        (r.factorial : ℝ) := by
  have hpos : 0 < n * d / 2 - 3 * r := by omega
  have hbase := tripleLinkFamilyPairingProbability_le_factorial_twelve_pow hparity hpos
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - 3 * r) := by omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (3 * r) := by
    have hMnat : 0 < n * d / 2 := by omega
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
      exact_mod_cast hMnat
    have hinv :
        1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv (3 * r)
  have hcard :
      ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r ≥ 0 := by
    positivity
  have hhalfNat : 2 * (n * d / 2) = n * d := by omega
  have hhalf :
      (2 : ℝ) * ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hhalfNat
  have hM_eq :
      ((n * d / 2 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) / 2 := by
    linarith [hhalf]
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hscale :
      ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) ≤
        ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
            ((n * d / 2 : ℕ) : ℝ) ^ 3) ^ r) := by
    calc
      ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) ≤
          ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (3 * r) := by
        exact mul_le_mul_of_nonneg_left hpow hcard
      _ = ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
          ((n * d / 2 : ℕ) : ℝ) ^ 3) ^ r) := by
        rw [pow_mul]
        rw [← mul_pow]
        norm_num [Nat.cast_mul, Nat.cast_pow]
        rw [hM_eq]
        field_simp [hnreal]
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by
    positivity
  have h12 : (0 : ℝ) < ((12 ^ r : ℕ) : ℝ) := by
    positivity
  have hscale' :
      ((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) /
          ((12 ^ r : ℕ) : ℝ) ≤
        ((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
            ((n * d / 2 : ℕ) : ℝ) ^ 3) ^ r) /
          ((12 ^ r : ℕ) : ℝ) := by
    exact div_le_div_of_nonneg_right hscale (le_of_lt h12)
  calc
    tripleLinkFamilyPairingProbability n d r ≤
        (((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r)) /
          (((12 ^ r * r.factorial : ℕ) : ℝ)) := hbase
    _ = ((((n * n * (d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r)) /
          ((12 ^ r : ℕ) : ℝ)) / (r.factorial : ℝ) := by
      norm_num [Nat.cast_mul]
      ring
    _ ≤ (((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
            ((n * d / 2 : ℕ) : ℝ) ^ 3) ^ r /
          ((12 ^ r : ℕ) : ℝ)) / (r.factorial : ℝ)) := by
      exact div_le_div_of_nonneg_right hscale' (le_of_lt hfactorial)
    _ = (((((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
          ((n * d / 2 : ℕ) : ℝ) ^ 3) / 12) ^ r) /
          (r.factorial : ℝ) := by
      have hcast : ((12 ^ r : ℕ) : ℝ) = (12 : ℝ) ^ r := by
        norm_num [Nat.cast_pow]
      rw [hcast, div_pow, div_pow, div_pow]

/-- At the regular scale the `r`-family event has probability at most `(8 d³/n)^r / r!`. -/
theorem tripleLinkFamilyPairingProbability_le_factorial_regular_scale
    {n d r : ℕ} (hparity : 2 ∣ n * d) (hn : 0 < n)
    (hlarge : 16 ≤ n * d) (hcount : 12 * r ≤ n * d) :
    tripleLinkFamilyPairingProbability n d r ≤
      (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ r / (r.factorial : ℝ) := by
  have hpos : 0 < n * d / 2 - 3 * r := by omega
  have hbase := tripleLinkFamilyPairingProbability_le_factorial hparity hpos
  have hdenNat : n * d / 2 ≤ 2 * (n * d / 2 - 3 * r) := by omega
  have hdenReal :
      ((n * d / 2 : ℕ) : ℝ) ≤
        ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hpow :
      (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) ≤
        (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (3 * r) := by
    have hMnat : 0 < n * d / 2 := by omega
    have hMreal : (0 : ℝ) < (n * d / 2 : ℕ) := by
      exact_mod_cast hMnat
    have hinv :
        1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ) ≤
          1 / ((n * d / 2 : ℕ) : ℝ) := by
      exact one_div_le_one_div_of_le hMreal hdenReal
    exact pow_le_pow_left₀ (by positivity) hinv (3 * r)
  have hcard :
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r ≥ 0 := by
    positivity
  have hhalfNat : 2 * (n * d / 2) = n * d := by omega
  have hhalf :
      (2 : ℝ) * ((n * d / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hhalfNat
  have hM_eq :
      ((n * d / 2 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) / 2 := by
    linarith [hhalf]
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hscale :
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
          (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) ≤
        (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ r := by
    calc
      ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r) ≤
          ((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
            (1 / ((n * d / 2 : ℕ) : ℝ)) ^ (3 * r) := by
        exact mul_le_mul_of_nonneg_left hpow hcard
      _ = (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ r := by
        rw [pow_mul]
        rw [← mul_pow]
        norm_num [Nat.cast_mul, Nat.cast_pow]
        rw [hM_eq]
        field_simp [hnreal]
        ring
  have hfactorial : (0 : ℝ) < (r.factorial : ℝ) := by
    positivity
  calc
    tripleLinkFamilyPairingProbability n d r ≤
        (((n * n * d ^ 3 * d ^ 3 : ℕ) : ℝ) ^ r *
            (1 / ((2 * (n * d / 2 - 3 * r) : ℕ) : ℝ)) ^ (3 * r)) /
          (r.factorial : ℝ) := hbase
    _ ≤ (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ r /
          (r.factorial : ℝ) :=
      div_le_div_of_nonneg_right hscale (le_of_lt hfactorial)

/-- For fixed even `d > 0`, three triple links on distinct ports occur with probability
`o(1/(n*d))`: the fixed-degree case of the `o(1/M)` triple-link truncation of Lemma 3.2. -/
theorem tripleLinkFamilyPairingProbability_three_blocks_mul_carrier_tendsto_zero
    (d : ℕ) (hd : 0 < d) (heven : 2 ∣ d) :
    Tendsto
      (fun n : ℕ =>
        ((n * d : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d 3)
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      tripleLinkFamilyPairingProbability n d 3 ≤
        (8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ 3 /
          ((Nat.factorial 3 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (36 : ℕ)] with n hn
    have hnpos : 0 < n := by omega
    have hdone : 1 ≤ d := by omega
    have hnd : n ≤ n * d := by
      calc
        n = n * 1 := by simp
        _ ≤ n * d := Nat.mul_le_mul_left n hdone
    have hlarge : 16 ≤ n * d := by
      exact (show 16 ≤ n by omega).trans hnd
    have hcount : 12 * 3 ≤ n * d := by
      exact (show 12 * 3 ≤ n by omega).trans hnd
    exact tripleLinkFamilyPairingProbability_le_factorial_regular_scale
      (n := n) (d := d) (r := 3) (dvd_mul_of_dvd_right heven n)
      hnpos hlarge hcount
  let C : ℝ :=
    (d : ℝ) * (8 * (d : ℝ) ^ 3) ^ 3 /
      ((Nat.factorial 3 : ℕ) : ℝ)
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d 3 ≤
        C / (n : ℝ) ^ 2 := by
    filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with n hP hn
    have hmul := mul_le_mul_of_nonneg_left hP
      (show (0 : ℝ) ≤ ((n * d : ℕ) : ℝ) by positivity)
    have hnreal : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    calc
      ((n * d : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d 3 ≤
          ((n * d : ℕ) : ℝ) *
            ((8 * ((d : ℝ) ^ 3 / (n : ℝ))) ^ 3 /
              ((Nat.factorial 3 : ℕ) : ℝ)) := hmul
      _ = C / (n : ℝ) ^ 2 := by
        dsimp [C]
        norm_num [Nat.cast_mul]
        field_simp [hnreal]
  have hupper_tendsto :
      Tendsto (fun n : ℕ => C / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinvSq : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) :=
      by simpa using hinv.pow 2
    have hscaled := hinvSq.const_mul C
    simpa [div_eq_mul_inv, inv_pow] using hscaled
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d 3 := by
    filter_upwards [] with n
    unfold tripleLinkFamilyPairingProbability
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hupper_tendsto hlower hupper

/-- For fixed even `d > 0` and `r(n) ≥ 3` eventually, `r(n)` triple links on distinct ports occur
with probability `o(1/(n*d))`. -/
theorem tripleLinkFamilyPairingProbability_eventual_mul_carrier_tendsto_zero
    (d : ℕ) (hd : 0 < d) (heven : 2 ∣ d) (r : ℕ → ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, 3 ≤ r n) :
    Tendsto
      (fun n : ℕ =>
        ((n * d : ℕ) : ℝ) * tripleLinkFamilyPairingProbability n d (r n))
      atTop (𝓝 0) := by
  have hmono : ∀ᶠ n : ℕ in atTop,
      tripleLinkFamilyPairingProbability n d (r n) ≤
        tripleLinkFamilyPairingProbability n d 3 := by
    filter_upwards [hr] with n hn
    exact tripleLinkFamilyPairingProbability_mono (n := n) (d := d) hn
  have hupper : ∀ᶠ n : ℕ in atTop,
      ((n * d : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n d (r n) ≤
        ((n * d : ℕ) : ℝ) *
          tripleLinkFamilyPairingProbability n d 3 := by
    filter_upwards [hmono] with n hn
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have hlower : ∀ᶠ n : ℕ in atTop,
      0 ≤ ((n * d : ℕ) : ℝ) *
        tripleLinkFamilyPairingProbability n d (r n) := by
    filter_upwards [] with n
    unfold tripleLinkFamilyPairingProbability
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    (tripleLinkFamilyPairingProbability_three_blocks_mul_carrier_tendsto_zero
      d hd heven) hlower hupper

end
end
end Games.FeigeKilian
