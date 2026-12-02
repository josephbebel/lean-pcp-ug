import PCP.BenSassonSudan.Recursive.HonestCompleteness

/-!
# The input and proof functions for the recursive RS verifier

This file formalizes the construction of the extended function `f̂` in Definition 6.7 of
Ben-Sasson–Sudan: on the transversal it is read from the input word, and on the complementary
partial domain it is supplied by the proof oracle. The file also builds the proof-index types and
their cardinality bounds, the translation of child queries to the parent oracle, and the base-case
`VRS` verifier; the one-step verifier is assembled in
`PCP.BenSassonSudan.Recursive.OneStepVerifier`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- A point of the transversal has its first coordinate in `L₀ ⊔ L₁`. -/
theorem structuredTransversalPoint_mem_sup
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0]
    (t : structuredTransversalDomain L0 L1) :
    t.1.1 ∈ L0 ⊔ L1 := by
  have ht := t.property
  change ∃ β : L1, t.1.1 ∈ additiveAffineCoset L0 (β : F) ∧
      t.1.2 = (additiveVanishingPolynomial L0).eval (β : F) at ht
  rcases ht with ⟨β, ⟨a, ha⟩, _⟩
  rw [← ha]
  exact (L0 ⊔ L1).add_mem
    (AddSubgroup.mem_sup_left a.property)
    (AddSubgroup.mem_sup_right β.property)

/-- The paper's `p̂(γ,q(γ)) = p(γ)` function on the transversal. -/
def structuredTransversalFunction
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0]
    (p : (↥(L0 ⊔ L1)) → F) :
    structuredTransversalDomain L0 L1 → F :=
  fun t => p ⟨t.1.1, structuredTransversalPoint_mem_sup L0 L1 t⟩

@[simp]
theorem structuredTransversalFunction_apply
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 : AddSubgroup F) [Fintype L0]
    (p : (↥(L0 ⊔ L1)) → F)
    (t : structuredTransversalDomain L0 L1) :
    structuredTransversalFunction L0 L1 p t =
      p ⟨t.1.1, structuredTransversalPoint_mem_sup L0 L1 t⟩ := rfl

/-- The partial and transversal domains are disjoint by construction. -/
theorem structuredPartialDomain_disjoint_transversal
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] :
    Disjoint (structuredPartialDomain L0 L1 L00 extra)
      (structuredTransversalDomain L0 L1) := by
  rw [Set.disjoint_left]
  intro p hp ht
  exact hp.2 ht

/-- The paper's `f̂`: use the partial proof oracle on `S` and the input-word
extension on `T`. -/
def structuredExtendedFunction
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) :
    structuredExtendedDomain L0 L1 L00 extra → F := by
  classical
  intro z
  by_cases hz : z.1 ∈ structuredPartialDomain L0 L1 L00 extra
  · exact f ⟨z.1, hz⟩
  · exact structuredTransversalFunction L0 L1 p
      ⟨z.1, z.property.resolve_left hz⟩

theorem structuredExtendedFunction_of_partial
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (z : structuredExtendedDomain L0 L1 L00 extra)
    (hz : z.1 ∈ structuredPartialDomain L0 L1 L00 extra) :
    structuredExtendedFunction L0 L1 L00 extra f p z =
      f ⟨z.1, hz⟩ := by
  classical
  simp [structuredExtendedFunction, hz]

theorem structuredExtendedFunction_of_transversal
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F)
    (z : structuredExtendedDomain L0 L1 L00 extra)
    (hz : z.1 ∈ structuredTransversalDomain L0 L1) :
    structuredExtendedFunction L0 L1 L00 extra f p z =
      structuredTransversalFunction L0 L1 p ⟨z.1, hz⟩ := by
  classical
  have hnot : ¬ z.1 ∈ structuredPartialDomain L0 L1 L00 extra := by
    intro hp
    exact hp.2 hz
  simp [structuredExtendedFunction, hnot]

/- The following maps are the row and column restrictions used by the
recursive verifier.  They first embed a row or column coordinate into the
extended domain, and then apply `f̂`; this keeps the recursive query domains
explicit. -/

/-- Embed a coordinate of `L_β` into the full structured domain. -/
def structuredRowPoint
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (β : L1)
    (x : structuredRowCoordinates L0 L1 L00 extra β) :
    structuredExtendedDomain L0 L1 L00 extra :=
  ⟨((x : F), (additiveVanishingPolynomial L0).eval (β : F)), by
    rw [structuredExtendedDomain_eq_rowUnion L0 L1 L00 extra hL0]
    have hx : (x : F) ∈ structuredRowSpace L00 extra β := by
      have hx' : (x : F) ∈
          (structuredRowCoordinates L0 L1 L00 extra β : Set F) := x.property
      rw [structuredRowCoordinates_coe] at hx'
      exact hx'
    exact ⟨β, hx, rfl⟩⟩

/-- Restrict `f̂` to one paper row `L_β`. -/
def structuredRowRestriction
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (β : L1) :
    structuredRowCoordinates L0 L1 L00 extra β → F :=
  fun x => structuredExtendedFunction L0 L1 L00 extra f p
    (structuredRowPoint L0 L1 L00 extra hL0 β x)

/-- Embed a coordinate of `q(L₁)` into the full structured domain. -/
def structuredColumnPoint
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (α : L00)
    (s : structuredColumnCoordinates L0 L1) :
    structuredExtendedDomain L0 L1 L00 extra := by
  classical
  have hs : (s : F) ∈ additiveVanishingPolynomialImage L0 L1 := by
    have hs' : (s : F) ∈
        (structuredColumnCoordinates L0 L1 : Set F) := s.property
    rw [structuredColumnCoordinates_coe] at hs'
    exact hs'
  have hrange := (mem_additiveVanishingPolynomialImage_iff L0 L1 (s : F)).mp hs
  let β : L1 := Classical.choose hrange
  have hβ : (additiveVanishingPolynomial L0).eval (β : F) = (s : F) :=
    Classical.choose_spec hrange
  refine ⟨((α : F), (s : F)), ?_⟩
  rw [structuredExtendedDomain_eq_rowUnion L0 L1 L00 extra hL0]
  change ∃ γ : L1, (α : F) ∈ structuredRowSpace L00 extra γ ∧
    (s : F) = (additiveVanishingPolynomial L0).eval (γ : F)
  refine ⟨β, ?_, hβ.symm⟩
  change (α : F) ∈ L00 ⊔
    AddSubgroup.closure ({if (β : F) ∈ L00 then extra else (β : F)} : Set F)
  exact AddSubgroup.mem_sup_left α.property

/-- Restrict `f̂` to one paper column indexed by `α ∈ L₀''`. -/
def structuredColumnRestriction
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (f : structuredPartialDomain L0 L1 L00 extra → F)
    (p : (↥(L0 ⊔ L1)) → F) (α : L00) :
    structuredColumnCoordinates L0 L1 → F :=
  fun s => structuredExtendedFunction L0 L1 L00 extra f p
    (structuredColumnPoint L0 L1 L00 extra hL0 α s)

/-- Definition 6.5's proof data: the partial bivariate oracle together with
one row and one column proof oracle for every recursive restriction. -/
structure StructuredProof
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*) where
  partialOracle : structuredPartialDomain L0 L1 L00 extra → F
  rowOracle : ∀ β, RowIndex β → F
  columnOracle : ∀ α, ColumnIndex α → F

/-- The three disjoint branches of the recursive proof oracle. -/
abbrev structuredProofIndex
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*) : Type _ :=
  (↥(structuredPartialDomain L0 L1 L00 extra)) ⊕
    (Sigma RowIndex ⊕ Sigma ColumnIndex)

/-- The finite partial proof domain used by the recursive proof oracle. -/
noncomputable instance structuredPartialDomainFintype
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] :
    Fintype (↥(structuredPartialDomain L0 L1 L00 extra)) :=
  Fintype.ofFinite _

/-- The finite carrier of one paper row. -/
noncomputable instance structuredRowSpaceFintype
    {F : Type*} [Field F] [Fintype F]
    (L00 : AddSubgroup F) (extra : F) {L1 : AddSubgroup F}
    (β : L1) : Fintype (structuredRowSpace L00 extra β) :=
  Fintype.ofFinite _

/-- The finite carrier of the full row union. -/
noncomputable instance structuredExtendedDomainFintype
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] :
    Fintype (↥(structuredExtendedDomain L0 L1 L00 extra)) :=
  Fintype.ofFinite _

/-- Exact one-step proof-index cardinality: the partial oracle and every
dependent row and column subproof occupy disjoint branches. -/
theorem structuredProofIndex_card
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    [Fintype L1] [Fintype L00]
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)] :
    Fintype.card (structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex) =
      Fintype.card (↥(structuredPartialDomain L0 L1 L00 extra)) +
        ∑ β : L1, Fintype.card (RowIndex β) +
          ∑ α : L00, Fintype.card (ColumnIndex α) := by
  classical
  simp [structuredProofIndex, Fintype.card_sum, Fintype.card_sigma, add_assoc]

/-- The full structured domain is the disjoint union of its `q(β)` rows.

The row index is recovered from the second coordinate by injectivity of the
vanishing polynomial on `L₁`; the first coordinate then recovers the point in
that row.  This is the exact domain-counting step used in Proposition 6.6. -/
theorem structuredExtendedDomain_card_eq_sum_rowSpace_card
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    [Fintype L1] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥) :
    Fintype.card (↥(structuredExtendedDomain L0 L1 L00 extra)) =
      ∑ β : L1, Fintype.card (structuredRowSpace L00 extra β) := by
  let f : (Sigma fun β : L1 => structuredRowSpace L00 extra β) →
      (↥(structuredExtendedDomain L0 L1 L00 extra)) := fun z =>
    ⟨((z.2 : F), (additiveVanishingPolynomial L0).eval (z.1 : F)), by
      rw [structuredExtendedDomain_eq_rowUnion L0 L1 L00 extra hL0]
      exact ⟨z.1, z.2.property, rfl⟩⟩
  have hf_injective : Function.Injective f := by
    intro a b hab
    have hp :
        ((a.2 : F), (additiveVanishingPolynomial L0).eval (a.1 : F)) =
          ((b.2 : F), (additiveVanishingPolynomial L0).eval (b.1 : F)) :=
      congrArg Subtype.val hab
    have hq : (additiveVanishingPolynomial L0).eval (a.1 : F) =
        (additiveVanishingPolynomial L0).eval (b.1 : F) :=
      congrArg Prod.snd hp
    have hβ : a.1 = b.1 :=
      additiveVanishingPolynomial_eval_injective_of_inf_eq_bot L0 L1 hdisj hq
    apply Sigma.ext hβ
    apply (Subtype.heq_iff_coe_eq (fun x => by simp [hβ])).2
    exact congrArg Prod.fst hp
  have hf_surjective : Function.Surjective f := by
    intro p
    have hp : p.1 ∈ structuredRowUnion L0 L1 L00 extra := by
      rw [← structuredExtendedDomain_eq_rowUnion L0 L1 L00 extra hL0]
      exact p.property
    rcases hp with ⟨β, hx, hq⟩
    refine ⟨⟨β, ⟨p.1.1, hx⟩⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl hq.symm
  let e := Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩
  calc
    Fintype.card (↥(structuredExtendedDomain L0 L1 L00 extra)) =
        Fintype.card (Sigma fun β : L1 => structuredRowSpace L00 extra β) :=
      (Fintype.card_congr e).symm
    _ = ∑ β : L1, Fintype.card (structuredRowSpace L00 extra β) :=
      Fintype.card_sigma

/-- One row has the paper's `8 |L₀|` coordinates once the two basis
directions defining `L₀''` are supplied explicitly. -/
theorem structuredRowSpace_card_eq_eight_mul_card_L0
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L00]
    (β : L1) (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00) :
    Fintype.card (structuredRowSpace L00 extra β) =
      8 * Fintype.card L0 := by
  have hcardL00 : Fintype.card L00 = 4 * Fintype.card L0 := by
    rw [Fintype.card_eq_nat_card, hL00]
    exact additiveSupTwoClosure_card_eq_four_mul L0 u v hu hv
  calc
    Fintype.card (structuredRowSpace L00 extra β) =
        Nat.card (structuredRowSpace L00 extra β) :=
      Fintype.card_eq_nat_card
    _ = 2 * Fintype.card L00 :=
      structuredRowSpace_card_eq_two_mul_card L0 L1 L00 extra β hextra
    _ = 2 * (4 * Fintype.card L0) := by rw [hcardL00]
    _ = 8 * Fintype.card L0 := by ring

/-- Removing the transversal cannot increase the exact row-union cardinality. -/
theorem structuredPartialDomain_card_le_sum_rowSpace_card
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    [Fintype L1] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥) :
    Fintype.card (↥(structuredPartialDomain L0 L1 L00 extra)) ≤
      ∑ β : L1, Fintype.card (structuredRowSpace L00 extra β) := by
  let f : (↥(structuredPartialDomain L0 L1 L00 extra)) →
      (↥(structuredExtendedDomain L0 L1 L00 extra)) := fun p =>
    ⟨p.1, by
      rw [structuredExtendedDomain_eq_rowUnion L0 L1 L00 extra hL0]
      exact p.property.1⟩
  have hf_injective : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun p => p.1) hab
  calc
    Fintype.card (↥(structuredPartialDomain L0 L1 L00 extra)) ≤
        Fintype.card (↥(structuredExtendedDomain L0 L1 L00 extra)) :=
      Fintype.card_le_of_injective f hf_injective
    _ = ∑ β : L1, Fintype.card (structuredRowSpace L00 extra β) :=
      structuredExtendedDomain_card_eq_sum_rowSpace_card
        L0 L1 L00 extra hL0 hdisj

/-- The one-step proof-size recurrence: the proof has at most
`8 |L₀| |L₁| + |L₁| · Brow + |L₀₀| · Bcol` coordinates when each row child proof has at most
`Brow` coordinates and each column child proof at most `Bcol`. The partial oracle is bounded by the
union of the rows. -/
theorem structuredProofIndex_card_le_eight_mul_card_L0_mul_card_L1
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    [Fintype L1] [Fintype L00]
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (Brow Bcol : ℕ)
    (hrow : ∀ β : L1, Fintype.card (RowIndex β) ≤ Brow)
    (hcol : ∀ α : L00, Fintype.card (ColumnIndex α) ≤ Bcol) :
    Fintype.card (structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex) ≤
      8 * Fintype.card L0 * Fintype.card L1 +
        Fintype.card L1 * Brow + Fintype.card L00 * Bcol := by
  rw [structuredProofIndex_card]
  have hrow_sum : (∑ β : L1, Fintype.card (RowIndex β)) ≤
      Fintype.card L1 * Brow := by
    calc
      (∑ β : L1, Fintype.card (RowIndex β)) ≤ ∑ _β : L1, Brow := by
        exact Finset.sum_le_sum (fun β _ => hrow β)
      _ = Fintype.card L1 * Brow := by simp
  have hcol_sum : (∑ α : L00, Fintype.card (ColumnIndex α)) ≤
      Fintype.card L00 * Bcol := by
    calc
      (∑ α : L00, Fintype.card (ColumnIndex α)) ≤ ∑ _α : L00, Bcol := by
        exact Finset.sum_le_sum (fun α _ => hcol α)
      _ = Fintype.card L00 * Bcol := by simp
  have hpartial := structuredPartialDomain_card_le_sum_rowSpace_card
    L0 L1 L00 extra hL0 hdisj
  have hrowcard : ∀ β : L1,
      Fintype.card (structuredRowSpace L00 extra β) = 8 * Fintype.card L0 := by
    intro β
    exact structuredRowSpace_card_eq_eight_mul_card_L0
      L0 L1 L00 extra β u v hL00 hu hv hextra
  have hpartial' : Fintype.card (↥(structuredPartialDomain L0 L1 L00 extra)) ≤
      8 * Fintype.card L0 * Fintype.card L1 := by
    calc
      Fintype.card (↥(structuredPartialDomain L0 L1 L00 extra)) ≤
          ∑ β : L1, Fintype.card (structuredRowSpace L00 extra β) := hpartial
      _ = ∑ _β : L1, (8 * Fintype.card L0) := by simp [hrowcard]
      _ = 8 * Fintype.card L0 * Fintype.card L1 := by
        simp only [Finset.sum_const, Finset.card_univ]
        ring
  omega

/-- The partial oracle occupies at most the ambient bivariate domain. -/
theorem structuredPartialDomain_card_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] :
    Fintype.card (↥(structuredPartialDomain L0 L1 L00 extra)) ≤
      Fintype.card F * Fintype.card F := by
  simpa [Fintype.card_prod] using
    (Fintype.card_subtype_le (fun p : F × F =>
      p ∈ structuredPartialDomain L0 L1 L00 extra))

/-- A cruder proof-size bound: if every child proof has at most `B` coordinates, the parent proof
has at most `|F|² + |L₁| · B + |L₀₀| · B` coordinates. -/
theorem structuredProofIndex_card_le
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    [Fintype L1] [Fintype L00]
    [∀ β : L1, Fintype (RowIndex β)]
    [∀ α : L00, Fintype (ColumnIndex α)]
    (B : ℕ)
    (hrow : ∀ β : L1, Fintype.card (RowIndex β) ≤ B)
    (hcol : ∀ α : L00, Fintype.card (ColumnIndex α) ≤ B) :
    Fintype.card (structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex) ≤
      Fintype.card F * Fintype.card F +
        Fintype.card L1 * B + Fintype.card L00 * B := by
  rw [structuredProofIndex_card]
  have hrow_sum : (∑ β : L1, Fintype.card (RowIndex β)) ≤
      Fintype.card L1 * B := by
    calc
      (∑ β : L1, Fintype.card (RowIndex β)) ≤ ∑ _β : L1, B := by
        exact Finset.sum_le_sum (fun β _ => hrow β)
      _ = Fintype.card L1 * B := by simp
  have hcol_sum : (∑ α : L00, Fintype.card (ColumnIndex α)) ≤
      Fintype.card L00 * B := by
    calc
      (∑ α : L00, Fintype.card (ColumnIndex α)) ≤ ∑ _α : L00, B := by
        exact Finset.sum_le_sum (fun α _ => hcol α)
      _ = Fintype.card L00 * B := by simp
  have hpartial := structuredPartialDomain_card_le L0 L1 L00 extra
  omega

/-- Decode Definition 6.5's partial, row, and column proof branches as one
oracle over the disjoint proof-index type. -/
def structuredProofValue
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex) :
    structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex → F :=
  fun z => match z with
  | Sum.inl s => π.partialOracle s
  | Sum.inr (Sum.inl ⟨β, i⟩) => π.rowOracle β i
  | Sum.inr (Sum.inr ⟨α, i⟩) => π.columnOracle α i

/-- The parent verifier's combined input/proof query index. -/
def structuredParentQueryIndex
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*) : Type _ :=
  (↥(L0 ⊔ L1)) ⊕ structuredProofIndex L0 L1 L00 extra RowIndex ColumnIndex

/-- Translate a row subverifier query to the parent input and proof oracle. -/
def structuredRowQuery
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*) (β : L1) :
    (structuredRowCoordinates L0 L1 L00 extra β ⊕ RowIndex β) →
      structuredParentQueryIndex L0 L1 L00 extra RowIndex ColumnIndex := by
  classical
  intro q
  cases q with
  | inl x =>
      let z := structuredRowPoint L0 L1 L00 extra hL0 β x
      by_cases hz : z.1 ∈ structuredTransversalDomain L0 L1
      · exact Sum.inl ⟨z.1.1,
          structuredTransversalPoint_mem_sup L0 L1 ⟨z.1, hz⟩⟩
      · have hpartial : z.1 ∈ structuredPartialDomain L0 L1 L00 extra :=
          z.property.resolve_right hz
        exact Sum.inr (Sum.inl ⟨z.1, hpartial⟩)
  | inr i =>
      exact Sum.inr (Sum.inr (Sum.inl ⟨β, i⟩))

/-- Translate a column subverifier query to the parent input and proof oracle. -/
def structuredColumnQuery
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*) (α : L00) :
    (structuredColumnCoordinates L0 L1 ⊕ ColumnIndex α) →
      structuredParentQueryIndex L0 L1 L00 extra RowIndex ColumnIndex := by
  classical
  intro q
  cases q with
  | inl s =>
      let z := structuredColumnPoint L0 L1 L00 extra hL0 α s
      by_cases hz : z.1 ∈ structuredTransversalDomain L0 L1
      · exact Sum.inl ⟨z.1.1,
          structuredTransversalPoint_mem_sup L0 L1 ⟨z.1, hz⟩⟩
      · have hpartial : z.1 ∈ structuredPartialDomain L0 L1 L00 extra :=
          z.property.resolve_right hz
        exact Sum.inr (Sum.inl ⟨z.1, hpartial⟩)
  | inr i =>
      exact Sum.inr (Sum.inr (Sum.inr ⟨α, i⟩))

/-- Evaluate the parent input/proof oracle at a combined query index. -/
def structuredParentOracle
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex) :
    structuredParentQueryIndex L0 L1 L00 extra RowIndex ColumnIndex → F :=
  Sum.elim p (structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π)

/-- The row and column child verifiers used by one recursive `VRS` step. -/
structure StructuredChildVerifiers
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α)) where
  row : ∀ β : L1,
    @PCPPVerifier (structuredRowCoordinates L0 L1 L00 extra β) (RowIndex β) F
      inferInstance inferInstance (rowFintype β) inferInstance inferInstance
      q Rand inferInstance
      (reedSolomonCode (structuredRowCoordinates L0 L1 L00 extra β)
        ((structuredRowCoordinates L0 L1 L00 extra β).card / 8)) s
  column : ∀ α : L00,
    @PCPPVerifier (structuredColumnCoordinates L0 L1) (ColumnIndex α) F
      inferInstance inferInstance (columnFintype α) inferInstance inferInstance
      q Rand inferInstance
      (reedSolomonCode (structuredColumnCoordinates L0 L1)
        ((structuredColumnCoordinates L0 L1).card / 8)) s

/-- One-step randomness contains an independent branch coin, row sample, and
column sample.  The unused sample is retained so the two branches have the
same outer probability space and each branch has probability one half. -/
abbrev structuredRecursiveRandom
    {F : Type*} [Field F] [CharP F 2]
    (L1 L00 : AddSubgroup F) (Rand : Type*) : Type _ :=
  Bool × (L1 × Rand) × (L00 × Rand)

/-- Exact finite size of the one-step random index used by the recursive
verifier. -/
theorem structuredRecursiveRandom_card
    {F : Type*} [Field F] [CharP F 2]
    (L1 L00 : AddSubgroup F) (Rand : Type*)
    [Fintype L1] [Fintype L00] [Fintype Rand] :
    Fintype.card (structuredRecursiveRandom L1 L00 Rand) =
      2 * Fintype.card L1 * Fintype.card Rand *
        Fintype.card L00 * Fintype.card Rand := by
  simp [structuredRecursiveRandom]
  ring

/-- Translate one recursive child query to the parent oracle. -/
def structuredRecursiveQuery
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype) :
    structuredRecursiveRandom L1 L00 Rand → Fin q →
      structuredParentQueryIndex L0 L1 L00 extra RowIndex ColumnIndex := by
  intro r i
  if r.1 then
    exact structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex r.2.1.1
      ((V.row r.2.1.1).query r.2.1.2 i)
  else
    exact structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex r.2.2.1
      ((V.column r.2.2.1).query r.2.2.2 i)

/-- Acceptance for one recursive step, before the child verifier's query
answers are translated through `structuredParentOracle`. -/
def structuredRecursiveAccept
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (r : structuredRecursiveRandom L1 L00 Rand)
    (answers : Fin q → F) : Prop :=
  if r.1 then
    (V.row r.2.1.1).accept r.2.1.2 answers
  else
    (V.column r.2.2.1).accept r.2.2.2 answers

/-- A row input query has the same answer after parent-index translation. -/
theorem structuredParentOracle_row_input
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (x : structuredRowCoordinates L0 L1 L00 extra β) :
    structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
          (Sum.inl x)) =
      structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p β x := by
  classical
  let z := structuredRowPoint L0 L1 L00 extra hL0 β x
  by_cases hz : z.1 ∈ structuredTransversalDomain L0 L1
  · have hnot : ¬ z.1 ∈ structuredPartialDomain L0 L1 L00 extra := by
      intro hp
      exact hp.2 hz
    have hz' : (structuredRowPoint L0 L1 L00 extra hL0 β x).1 ∈
        structuredTransversalDomain L0 L1 := by
      simpa [z] using hz
    simp [structuredRowQuery, structuredParentOracle,
      structuredRowRestriction, structuredExtendedFunction, z, hz, hnot]
  · have hpartial : z.1 ∈ structuredPartialDomain L0 L1 L00 extra :=
      z.property.resolve_right hz
    have hz' : (¬ (structuredRowPoint L0 L1 L00 extra hL0 β x).1 ∈
        structuredTransversalDomain L0 L1) := by
      simpa [z] using hz
    have hq : structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
        (Sum.inl x) =
        Sum.inr (Sum.inl ⟨z.1, hpartial⟩) := by
      by_cases h : (structuredRowPoint L0 L1 L00 extra hL0 β x).1 ∈
          structuredTransversalDomain L0 L1
      · exact (hz' h).elim
      · simp [structuredRowQuery, h, z]
        congr 2
    rw [hq]
    change π.partialOracle ⟨z.1, hpartial⟩ =
      structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p β x
    simp [structuredRowRestriction, structuredExtendedFunction, z, hpartial]

/-- A row proof query is routed to the selected row subproof oracle. -/
theorem structuredParentOracle_row_proof
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (i : RowIndex β) :
    structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
          (Sum.inr i)) = π.rowOracle β i := by
  rfl

/-- A column input query has the same answer after parent-index translation. -/
theorem structuredParentOracle_column_input
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (α : L00) (s : structuredColumnCoordinates L0 L1) :
    structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
          (Sum.inl s)) =
      structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α s := by
  classical
  let z := structuredColumnPoint L0 L1 L00 extra hL0 α s
  by_cases hz : z.1 ∈ structuredTransversalDomain L0 L1
  · have hnot : ¬ z.1 ∈ structuredPartialDomain L0 L1 L00 extra := by
      intro hp
      exact hp.2 hz
    have hz' : (structuredColumnPoint L0 L1 L00 extra hL0 α s).1 ∈
        structuredTransversalDomain L0 L1 := by
      simpa [z] using hz
    simp [structuredColumnQuery, structuredParentOracle,
      structuredColumnRestriction, structuredExtendedFunction, z, hz, hnot]
  · have hpartial : z.1 ∈ structuredPartialDomain L0 L1 L00 extra :=
      z.property.resolve_right hz
    have hz' : (¬ (structuredColumnPoint L0 L1 L00 extra hL0 α s).1 ∈
        structuredTransversalDomain L0 L1) := by
      simpa [z] using hz
    have hq : structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
        (Sum.inl s) =
        Sum.inr (Sum.inl ⟨z.1, hpartial⟩) := by
      by_cases h : (structuredColumnPoint L0 L1 L00 extra hL0 α s).1 ∈
          structuredTransversalDomain L0 L1
      · exact (hz' h).elim
      · simp [structuredColumnQuery, h, z]
        congr 2
    rw [hq]
    change π.partialOracle ⟨z.1, hpartial⟩ =
      structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α s
    simp [structuredColumnRestriction, structuredExtendedFunction, z, hpartial]

/-- A column proof query is routed to the selected column subproof oracle. -/
theorem structuredParentOracle_column_proof
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (α : L00) (i : ColumnIndex α) :
    structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
          (Sum.inr i)) = π.columnOracle α i := by
  rfl

/-- On the row branch, translated parent answers are exactly the selected
child verifier's local view. -/
theorem structuredRecursiveQuery_row_localView
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    (fun i =>
      structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand s rowFintype columnFintype V
          (true, (β, R), (α, R')) i)) =
      PCPPVerifier.localView (V.row β)
        (structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p β)
        (π.rowOracle β) R := by
  funext i
  cases hq : (V.row β).query R i with
  | inl x =>
      have hquery :
          structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand s rowFintype columnFintype V
            (true, (β, R), (α, R')) i =
            structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
              (Sum.inl x) := by
        simp [structuredRecursiveQuery, hq]
      rw [hquery, structuredParentOracle_row_input]
      simp [PCPPVerifier.localView, hq]
  | inr j =>
      have hquery :
          structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand s rowFintype columnFintype V
            (true, (β, R), (α, R')) i =
            structuredRowQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex β
              (Sum.inr j) := by
        simp [structuredRecursiveQuery, hq]
      rw [hquery, structuredParentOracle_row_proof]
      simp [PCPPVerifier.localView, hq]

/-- On the column branch, translated parent answers are exactly the selected
child verifier's local view. -/
theorem structuredRecursiveQuery_column_localView
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    (fun i =>
      structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand s rowFintype columnFintype V
          (false, (β, R), (α, R')) i)) =
      PCPPVerifier.localView (V.column α)
        (structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α)
        (π.columnOracle α) R' := by
  funext i
  cases hq : (V.column α).query R' i with
  | inl s0 =>
      have hquery :
          structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand s rowFintype columnFintype V
            (false, (β, R), (α, R')) i =
            structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
              (Sum.inl s0) := by
        simp [structuredRecursiveQuery, hq]
      rw [hquery, structuredParentOracle_column_input]
      simp [PCPPVerifier.localView, hq]
  | inr j =>
      have hquery :
          structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
            q Rand s rowFintype columnFintype V
            (false, (β, R), (α, R')) i =
            structuredColumnQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex α
              (Sum.inr j) := by
        simp [structuredRecursiveQuery, hq]
      rw [hquery, structuredParentOracle_column_proof]
      simp [PCPPVerifier.localView, hq]

/-- On the row branch, the one-step acceptance predicate is the selected row child verifier's
acceptance predicate. -/
theorem structuredRecursiveAccept_row
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype V (true, (β, R), (α, R'))
      (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand s rowFintype columnFintype V
          (true, (β, R), (α, R')) i)) =
      (V.row β).accept R
        (PCPPVerifier.localView (V.row β)
          (structuredRowRestriction L0 L1 L00 extra hL0 π.partialOracle p β)
          (π.rowOracle β) R) := by
  change (V.row β).accept R _ = _
  rw [structuredRecursiveQuery_row_localView]

/-- On the column branch, the one-step acceptance predicate is the selected column child
verifier's acceptance predicate. -/
theorem structuredRecursiveAccept_column
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (Rand : Type*) [Fintype Rand] (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype)
    (p : (↥(L0 ⊔ L1)) → F)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (R : Rand) (α : L00) (R' : Rand) :
    structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype V (false, (β, R), (α, R'))
      (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex p π
        (structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
          q Rand s rowFintype columnFintype V
          (false, (β, R), (α, R')) i)) =
      (V.column α).accept R'
        (PCPPVerifier.localView (V.column α)
          (structuredColumnRestriction L0 L1 L00 extra hL0 π.partialOracle p α)
          (π.columnOracle α) R') := by
  change (V.column α).accept R' _ = _
  rw [structuredRecursiveQuery_column_localView]

/-- Canonically enumerate a finite coordinate subtype by `Fin S.card`. -/
noncomputable def finsetEquivFin {F : Type*} (S : Finset F) :
    (↥S) ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

/-- Reconstruct a word from all answers read in the base RS verifier. -/
def rsBaseWord {F : Type*} [Field F] (S : Finset F)
    (answers : Fin S.card → F) : Word S F :=
  fun x => answers (finsetEquivFin S x)

/-- The base verifier reads the complete input word and has no proof queries. -/
def rsBaseQuery {F : Type*} [Field F] (S : Finset F)
    (_r i : Fin S.card) : S ⊕ PEmpty :=
  Sum.inl ((finsetEquivFin S).symm i)

/-- Acceptance in the base case is exact Reed--Solomon membership. -/
def rsBaseAccept {F : Type*} [Field F]
    (S : Finset F) (d : ℕ) (answers : Fin S.card → F) : Prop :=
  rsBaseWord S answers ∈ reedSolomonCode S d

/-- The finite base-case `VRS` verifier from Definition 6.7.  Its soundness
function is one for positive proximity parameters and zero otherwise. -/
def rsBaseVerifier {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (d : ℕ) (hS : S.Nonempty) :
    PCPPVerifier (Index := S) (ProofIndex := PEmpty)
      S.card (Fin S.card) (reedSolomonCode S d)
      (fun δ : ℝ => if 0 < δ then 1 else 0) := by
  classical
  refine
    { query := rsBaseQuery S
      accept := fun _ answers => rsBaseAccept S d answers
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    refine ⟨fun e => PEmpty.elim e, ?_⟩
    intro r
    change rsBaseWord S
        (fun i => Sum.elim x (fun e => PEmpty.elim e) (rsBaseQuery S r i)) ∈
      reedSolomonCode S d
    have hword : rsBaseWord S
        (fun i => Sum.elim x (fun e => PEmpty.elim e) (rsBaseQuery S r i)) = x := by
      funext a
      simp [rsBaseWord, rsBaseQuery]
    rw [hword]
    exact hx
  · intro δ x hfar π
    have hcard : 0 < S.card := Finset.card_pos.mpr hS
    let : Nonempty (Fin S.card) := ⟨⟨0, hcard⟩⟩
    by_cases hδ : 0 < δ
    · have hreject : ∀ r : Fin S.card,
          ¬ rsBaseAccept S d
            (fun i => Sum.elim x π (rsBaseQuery S r i)) := by
        intro r hacc
        have hword : rsBaseWord S
            (fun i => Sum.elim x π (rsBaseQuery S r i)) = x := by
          funext a
          simp [rsBaseWord, rsBaseQuery]
        have hxmem : x ∈ reedSolomonCode S d := by
          rw [← hword]
          exact hacc
        have hzero : distanceFromCode (reedSolomonCode S d) x ≤ 0 := by
          simpa [relativeDistance_self] using
            (distanceFromCode_le (C := reedSolomonCode S d) (x := x)
              (c := x) hxmem)
        linarith
      have hevent : (fun r : Fin S.card =>
          ¬ rsBaseAccept S d
            (fun i => Sum.elim x π (rsBaseQuery S r i))) =
          (fun _ => True) := by
        funext r
        apply propext
        constructor
        · intro h
          trivial
        · intro _ hacc
          exact hreject r hacc
      have heventProb : Probability.eventProb (fun r : Fin S.card =>
          ¬ rsBaseAccept S d
            (fun i => Sum.elim x π (rsBaseQuery S r i))) = 1 := by
        rw [hevent]
        simpa [Probability.propIndicator] using (Probability.eventProb_const (Ω := Fin S.card) True)
      have hone : (1 : ℝ) ≤ Probability.eventProb (fun r : Fin S.card =>
          ¬ rsBaseAccept S d
            (fun i => Sum.elim x π (rsBaseQuery S r i))) := by
        rw [heventProb]
      simpa [hδ] using hone
    · simp [hδ]
      exact Probability.eventProb_nonneg _

@[simp]
theorem structuredProofValue_partial
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (s : structuredPartialDomain L0 L1 L00 extra) :
    structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π
        (Sum.inl s) = π.partialOracle s := rfl

@[simp]
theorem structuredProofValue_row
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (β : L1) (i : RowIndex β) :
    structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π
        (Sum.inr (Sum.inl ⟨β, i⟩)) = π.rowOracle β i := rfl

@[simp]
theorem structuredProofValue_column
    {F : Type*} [Field F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex)
    (α : L00) (i : ColumnIndex α) :
    structuredProofValue L0 L1 L00 extra RowIndex ColumnIndex π
        (Sum.inr (Sum.inr ⟨α, i⟩)) = π.columnOracle α i := rfl

end
end
end PCP.BenSassonSudan
