import Hardness.FourToOne.Prelim.Ambient
import Hardness.FourToOne.AppendixA.HypergraphCore
import Probability.FDist.MapBind
import Probability.FDist.Uniform

/-!
# Tripled sets, thinning and the outer joint distribution (Section 4.1)

This file formalizes Definitions 4.1-4.5 and Remarks 4.3/4.6 of Fei, Minzer and Wang, *On the
Hardness of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179).

A *tripled set* (Definition 4.1) is a finite set together with a partition into triples.  By
Definition 4.2 the tripled sets we care about always arise as `E ∈ 𝓔(H,k)`: a choice of one
hyperedge from each of the `k` disjoint copies of a 3-uniform hypergraph `H`.  Remark 4.3 stresses
that the triples of such an `E` are *ordered* (the `i`-th triple is the one coming from the `i`-th
copy), and Definition 4.4 picks a uniformly random element inside a triple, so we encode a tripled
set by the (injective) list of its vertices

  `vert : Fin numTriples → Fin 3 → ι`,

i.e. the paper's `v_{i,j}`.  The underlying finite set `E` is the image `carrier`, and
`Triples(E)` is the image of `triple`.

Vectors live in the ambient `F2Vec ι` of `Hardness.FourToOne.Prelim.Ambient`, following
Remark 4.6.
-/

namespace Hardness.FourToOne.Outer

open scoped BigOperators
open Probability

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-! ## Definition 4.1: tripled sets -/

/-- Definition 4.1 of TR26-179: a *tripled set* is a finite set equipped with a partition into
subsets of size three.  Following Remark 4.3 we keep the triples ordered and also order the three
elements inside each triple, so the data is an injective family `vert i j = v_{i,j}`; the
underlying set is `carrier` and the partition is `{triple i}ᵢ`. -/
structure Tripled (ι : Type*) where
  /-- The number of triples, `k` in the paper. -/
  numTriples : ℕ
  /-- The paper's `v_{i,j}`, the `j`-th vertex of the `i`-th triple. -/
  vert : Fin numTriples → Fin 3 → ι
  /-- The triples are disjoint sets of size three: all `3 * numTriples` vertices are distinct. -/
  vert_injective : Function.Injective fun p : Fin numTriples × Fin 3 => vert p.1 p.2

namespace Tripled

variable (E : Tripled ι)

/-- The `i`-th triple of a tripled set (Remark 4.3 of TR26-179). -/
def triple (i : Fin E.numTriples) : Finset ι :=
  Finset.univ.image (E.vert i)

/-- The underlying finite set of a tripled set (Definition 4.1 of TR26-179). -/
def carrier : Finset ι :=
  Finset.univ.image fun p : Fin E.numTriples × Fin 3 => E.vert p.1 p.2

/-- `Triples(E)`, the partition of `E` into triples (Definition 4.1 of TR26-179). -/
def triples : Finset (Finset ι) :=
  Finset.univ.image E.triple

variable {E}

omit [DecidableEq ι] in
/-- The vertices of a single triple are distinct (Definition 4.1 of TR26-179). -/
theorem vert_injective_of_triple (i : Fin E.numTriples) : Function.Injective (E.vert i) := by
  intro j j' h
  have := E.vert_injective (a₁ := (i, j)) (a₂ := (i, j')) h
  exact (Prod.mk.injEq _ _ _ _ ▸ this).2

@[simp] theorem mem_triple (i : Fin E.numTriples) (j : Fin 3) : E.vert i j ∈ E.triple i := by
  simp [triple]

@[simp] theorem mem_carrier (i : Fin E.numTriples) (j : Fin 3) : E.vert i j ∈ E.carrier := by
  refine Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩

theorem mem_triple_iff {i : Fin E.numTriples} {v : ι} :
    v ∈ E.triple i ↔ ∃ j, E.vert i j = v := by
  simp [triple, eq_comm]

/-- Each triple of a tripled set has exactly three elements (Definition 4.1 of TR26-179). -/
@[simp] theorem card_triple (i : Fin E.numTriples) : (E.triple i).card = 3 := by
  rw [triple, Finset.card_image_of_injective _ (vert_injective_of_triple i)]
  simp

theorem triple_subset_carrier (i : Fin E.numTriples) : E.triple i ⊆ E.carrier := by
  intro v hv
  obtain ⟨j, rfl⟩ := mem_triple_iff.1 hv
  exact mem_carrier i j

/-- Distinct triples of a tripled set are disjoint (Definition 4.1 of TR26-179). -/
theorem triple_disjoint {i i' : Fin E.numTriples} (h : i ≠ i') :
    Disjoint (E.triple i) (E.triple i') := by
  rw [Finset.disjoint_left]
  rintro v hv hv'
  obtain ⟨j, rfl⟩ := mem_triple_iff.1 hv
  obtain ⟨j', hj'⟩ := mem_triple_iff.1 hv'
  have := E.vert_injective (a₁ := (i', j')) (a₂ := (i, j)) hj'
  exact h (congrArg Prod.fst this).symm

/-- A tripled set has `3` times as many elements as it has triples (Definition 4.1). -/
theorem card_carrier : E.carrier.card = 3 * E.numTriples := by
  rw [carrier, Finset.card_image_of_injective _ E.vert_injective]
  simp [Nat.mul_comm]

theorem carrier_nonempty_iff : E.carrier.Nonempty ↔ 0 < E.numTriples := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
    exact p.1.pos
  · intro h
    exact ⟨E.vert ⟨0, h⟩ 0, mem_carrier _ _⟩

end Tripled

/-! ## Definition 4.2: `H^⊔k` and the family `𝓔(H,k)` -/

/-! The 3-uniform hypergraph type is `Hardness.FourToOne.Hypergraph3`, defined in
`Hardness.FourToOne.AppendixA.HypergraphCore` (§3.2.1).  Definition 4.2 uses the same type, so that
the outer PCP and the hypergraph colouring hardness of Theorem 3.1 speak about the same objects and
compose in the reduction of Theorem 1.6. -/

variable {V : Type*} [LinearOrder V]

/-- Definition 4.2 of TR26-179: the vertex set `𝒱(H,k) = [k] × 𝒱(H)` of `H^⊔k`. -/
abbrev VertexIndex (V : Type*) (k : ℕ) : Type _ := Fin k × V

/-- Definition 4.2 of TR26-179: `𝓔ᵢ(H,k)`, the edges of the `i`-th copy of `H` inside `H^⊔k`. -/
def edgesAt (H : Hypergraph3 V) {k : ℕ} (i : Fin k) : Finset (Finset (VertexIndex V k)) :=
  H.edges.image fun e => e.image fun v => (i, v)

/-- Definition 4.2 of TR26-179: the edge set `⋃ᵢ 𝓔ᵢ(H,k)` of the `k`-fold vertex-disjoint union
`H^⊔k`. -/
def disjUnionEdges (H : Hypergraph3 V) (k : ℕ) : Finset (Finset (VertexIndex V k)) :=
  Finset.univ.biUnion fun i : Fin k => edgesAt H i

/-- Definition 4.2 of TR26-179: the data determining an element of `𝓔(H,k)`, namely a choice of
one edge from each of the `k` copies of `H`. -/
def EdgeChoice (H : Hypergraph3 V) (k : ℕ) : Type _ :=
  Fin k → {e : Finset V // e ∈ H.edges}

instance (H : Hypergraph3 V) (k : ℕ) : Fintype (EdgeChoice H k) :=
  inferInstanceAs (Fintype (Fin k → {e : Finset V // e ∈ H.edges}))

instance (H : Hypergraph3 V) (k : ℕ) : DecidableEq (EdgeChoice H k) :=
  inferInstanceAs (DecidableEq (Fin k → {e : Finset V // e ∈ H.edges}))

/-- The increasing enumeration of a 3-element set; this is the ordering of the elements inside a
triple referred to in Remark 4.3 of TR26-179. -/
def tripleEnum (e : Finset V) (he : e.card = 3) : Fin 3 → V :=
  e.orderEmbOfFin he

theorem tripleEnum_injective (e : Finset V) (he : e.card = 3) :
    Function.Injective (tripleEnum e he) :=
  (e.orderEmbOfFin he).injective

@[simp] theorem tripleEnum_mem (e : Finset V) (he : e.card = 3) (j : Fin 3) :
    tripleEnum e he j ∈ e :=
  Finset.orderEmbOfFin_mem e he j

theorem image_tripleEnum (e : Finset V) (he : e.card = 3) :
    Finset.univ.image (tripleEnum e he) = e := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact tripleEnum_mem e he j
  · rw [Finset.card_image_of_injective _ (tripleEnum_injective e he)]
    simp [he]

/-- Definition 4.2 of TR26-179: the tripled set `E ∈ 𝓔(H,k)` determined by a choice of one edge
from each copy of `H`.  Its `i`-th triple is `{i} × (the chosen edge of the i-th copy)`. -/
def tripledOf {H : Hypergraph3 V} {k : ℕ} (E : EdgeChoice H k) : Tripled (VertexIndex V k) where
  numTriples := k
  vert i j := (i, tripleEnum (E i).1 (H.card_eq_three _ (E i).2) j)
  vert_injective := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hi, hv⟩ := h
    subst hi
    have : j = j' := tripleEnum_injective _ _ hv
    simp [this]

@[simp] theorem tripledOf_numTriples {H : Hypergraph3 V} {k : ℕ} (E : EdgeChoice H k) :
    (tripledOf E).numTriples = k := rfl

/-- The `i`-th triple of the tripled set of Definition 4.2 really is an edge of the `i`-th copy of
`H` inside `H^⊔k`. -/
theorem triple_tripledOf_mem_edgesAt {H : Hypergraph3 V} {k : ℕ} (E : EdgeChoice H k)
    (i : Fin k) :
    (tripledOf E).triple i ∈ edgesAt H i := by
  refine Finset.mem_image.2 ⟨(E i).1, (E i).2, ?_⟩
  rw [← image_tripleEnum (E i).1 (H.card_eq_three _ (E i).2), Finset.image_image]
  rfl

/-- Definition 4.2 of TR26-179: the collection `𝓔(H,k)` of all vertex subsets of `[k] × 𝒱(H)`
obtained by picking one edge from each `𝓔ᵢ(H,k)`. -/
def edgeFamily (H : Hypergraph3 V) (k : ℕ) : Finset (Finset (VertexIndex V k)) :=
  Finset.univ.image fun E : EdgeChoice H k => (tripledOf E).carrier

/-! ## Definition 4.4: thinning -/

variable [Fintype ι]

/-- Definition 4.4 of TR26-179, the choice made for a single triple: with probability `1-β` keep
the whole triple (`none`), and with probability `β` keep only the `j`-th element of the triple
(`some j`), where `j` is uniform in `Fin 3`. -/
def thinChoice (β : NNReal) (hβ : β ≤ 1) : FDist (Option (Fin 3)) where
  p x := match x with
    | none => 1 - β
    | some _ => β / 3
  mass_one := by
    rw [Fintype.sum_option]
    show (1 - β) + ∑ _j : Fin 3, β / 3 = 1
    have h : ∑ _j : Fin 3, β / 3 = β := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_comm, div_mul_cancel₀]
      norm_num
    rw [h]
    exact tsub_add_cancel_of_le hβ

@[simp] theorem thinChoice_none (β : NNReal) (hβ : β ≤ 1) :
    (thinChoice β hβ).p none = 1 - β := rfl

@[simp] theorem thinChoice_some (β : NNReal) (hβ : β ≤ 1) (j : Fin 3) :
    (thinChoice β hβ).p (some j) = β / 3 := rfl

/-- Definition 4.4 of TR26-179: the independent per-triple choices of a `β`-thinning. -/
def thinChoices (β : NNReal) (hβ : β ≤ 1) (n : ℕ) : FDist (Fin n → Option (Fin 3)) :=
  FDist.iid (thinChoice β hβ) n

/-- Definition 4.4 of TR26-179: the subset of a tripled set kept by a vector of per-triple
choices. -/
def thinSet (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3)) : Finset ι :=
  Finset.univ.biUnion fun i =>
    match c i with
    | none => E.triple i
    | some j => {E.vert i j}

/-- Definition 4.4 of TR26-179: the random subset `E' ~ Thin_β(E)`.  Independently for each triple
`T` of `E`, all of `T` is kept with probability `1-β` and a uniformly random single element of `T`
is kept with probability `β`. -/
def thin (β : NNReal) (hβ : β ≤ 1) (E : Tripled ι) : FDist (Finset ι) :=
  (thinChoices β hβ E.numTriples).map (thinSet E)

omit [Fintype ι] in
theorem thinSet_subset_carrier (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3)) :
    thinSet E c ⊆ E.carrier := by
  intro v hv
  obtain ⟨i, -, hv⟩ := Finset.mem_biUnion.1 hv
  revert hv
  cases hc : c i with
  | none => intro hv; exact E.triple_subset_carrier i (by simpa [hc] using hv)
  | some j =>
      intro hv
      have : v = E.vert i j := by simpa [hc] using hv
      subst this
      exact Tripled.mem_carrier i j

omit [Fintype ι] in
@[simp] theorem thinSet_none (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3))
    {i : Fin E.numTriples} (hc : c i = none) : E.triple i ⊆ thinSet E c := by
  intro v hv
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [hc, hv]⟩

omit [Fintype ι] in
theorem thinSet_some (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3))
    {i : Fin E.numTriples} {j : Fin 3} (hc : c i = some j) : E.vert i j ∈ thinSet E c :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [hc]⟩

omit [Fintype ι] in
/-- **A thinning never drops a triple entirely**, so it keeps at least one vertex from each of the
`numTriples` triples.  Since the triples are disjoint (`Tripled.vert_injective`), this is a
*pointwise* lower bound on the whole support of `thin`:

    `E.numTriples ≤ |thinSet E c|`   for every choice function `c`.

The witness is `i ↦ E.vert i ((c i).getD 0)`: the kept vertex when `c i = some j`, and the first
vertex of the triple when `c i = none`.

Proposition 6.23 (`tv_condProb_sigmaAdv_le`) has a hypothesis `2^{ℓ+2}s ≤ |E'_c|`.  By this bound
it holds for every thinning `E'` once `2^{ℓ+2}s ≤ k`, where `k = numTriples`, which is a condition
on the parameters of Table 1 rather than a high-probability event. -/
theorem numTriples_le_card_thinSet (E : Tripled ι) (c : Fin E.numTriples → Option (Fin 3)) :
    E.numTriples ≤ (thinSet E c).card := by
  classical
  have hmem : ∀ i : Fin E.numTriples, i ∈ (Finset.univ : Finset (Fin E.numTriples)) →
      E.vert i ((c i).getD 0) ∈ thinSet E c := by
    intro i _
    cases hc : c i with
    | none => exact thinSet_none E c hc (by simpa [hc] using Tripled.mem_triple i (0 : Fin 3))
    | some j => simpa [hc] using thinSet_some E c hc
  have hinj : ∀ i ∈ (Finset.univ : Finset (Fin E.numTriples)),
      ∀ i' ∈ (Finset.univ : Finset (Fin E.numTriples)),
      E.vert i ((c i).getD 0) = E.vert i' ((c i').getD 0) → i = i' := by
    intro i _ i' _ h
    have := E.vert_injective (a₁ := (i, (c i).getD 0)) (a₂ := (i', (c i').getD 0)) h
    exact (Prod.mk.injEq _ _ _ _ ▸ this).1
  have := Finset.card_le_card_of_injOn (fun i => E.vert i ((c i).getD 0)) hmem hinj
  simpa using this

/-! ## Definition 4.5: the outer joint distribution `𝒥_out` -/

/-- Remark 4.6 of TR26-179: the uniform distribution on `𝔽₂^S`, viewed inside the ambient space
`𝔽₂^ι` as the image of the coordinate projection `coordProj S`. -/
def uniformCoord (S : Finset ι) : FDist (F2Vec ι) :=
  (FDist.uniform (F2Vec ι)).map (coordProj S)

/-- Remark 4.6 of TR26-179: a vector sampled from `uniformCoord S` really does lie in the
coordinate subspace `𝔽₂^S`. -/
theorem mem_coordSubspace_of_uniformCoord_pos {S : Finset ι} {x : F2Vec ι}
    (h : (uniformCoord S).p x ≠ 0) : x ∈ coordSubspace S := by
  classical
  by_contra hx
  refine h ?_
  rw [uniformCoord, FDist.map_apply]
  refine Finset.sum_eq_zero ?_
  intro y _hy
  have hy : ¬ (coordProj S y = x) := fun hy => hx (hy ▸ coordProj_mem S y)
  simp [hy]

/-- Definition 4.5 of TR26-179: the outer joint distribution `𝒥_out(E, q₁, q₂, β)`.  One samples a
`β`-thinning `E' ~ Thin_β(E)`, then `q₁ + q₂` independent uniform vectors of `𝔽₂^{E'}` (viewed in
the ambient `𝔽₂^E` by Remark 4.6), and outputs `(E', A_in, A_mid)` where `A_in` are the first `q₁`
vectors and `A_mid` the last `q₂`. -/
def outerJoint (E : Tripled ι) (q₁ q₂ : ℕ) (β : NNReal) (hβ : β ≤ 1) :
    FDist (Finset ι × (Fin q₁ → F2Vec ι) × (Fin q₂ → F2Vec ι)) :=
  (thin β hβ E).bind fun S =>
    ((FDist.iid (uniformCoord S) q₁).prod (FDist.iid (uniformCoord S) q₂)).map
      fun A => (S, A.1, A.2)

end

end Hardness.FourToOne.Outer
