import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Prod
import Grassmann.Pseudorandom.AppendixA.SpanFinrank

/-!
# Independence of product-basis blocks (Lemma A.3)

The proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), used in §5.4 to build the families `A₈ … A₁₁` of
basis (19), repeatedly builds blocks of vectors in `P × Q` whose fresh coordinate lies on one
side while an arbitrary correction term lies on the other, such as `(p_i, σ(q))`. This file
proves the linear-algebra facts about such blocks used there: their projections, linear
independence, disjointness from a tail family, spanning, and the resulting bases of `P × Q` or
of their span.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

variable {R : Type u} {P : Type v} {Q : Type w}
variable [Ring R] [AddCommGroup P] [AddCommGroup Q]
variable [Module R P] [Module R Q]

/-- The block `i ↦ (p i, qNoise i)`: fresh `P` coordinates with arbitrary `Q` corrections. -/
def leftNoiseFamily
    {ι : Type x} (p : ι → P) (qNoise : ι → Q) : ι → P × Q :=
  fun i => (p i, qNoise i)

/-- The block `k ↦ (pNoise k, q k)`: fresh `Q` coordinates with arbitrary `P` corrections. -/
def rightNoiseFamily
    {κ : Type y} (pNoise : κ → P) (q : κ → Q) : κ → P × Q :=
  fun k => (pNoise k, q k)

/--
The block `(p i, qNoise i)` followed by the pure right block `(0, q k)`. This is the shape of the
independence check for `C₁ ∪ C₂` in the proof of Lemma A.3, where `C₁` (the family
`A₁₀ = {p_i + σ(q_{Ω₁})}`) and `C₂` (the family `A₁₁ = {q_j : j ∈ Ω₂}`) are the last two blocks.
-/
def leftNoiseRightPureFamily
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q) (q : κ → Q) :
    ι ⊕ κ → P × Q :=
  Sum.elim (leftNoiseFamily p qNoise) (fun k => (0, q k))

/--
The pure left block `(p i, 0)` followed by the block `(pNoise k, q k)`, the mirror image of
`leftNoiseRightPureFamily`.
-/
def leftPureRightNoiseFamily
    {ι : Type x} {κ : Type y} (p : ι → P) (pNoise : κ → P) (q : κ → Q) :
    ι ⊕ κ → P × Q :=
  Sum.elim (fun i => (p i, 0)) (rightNoiseFamily pNoise q)

/-- The first projection of a left-noise block span is exactly its fresh `P` span. -/
theorem map_span_leftNoiseFamily_fst
    {ι : Type x} (p : ι → P) (qNoise : ι → Q) :
    (Submodule.span R (Set.range (leftNoiseFamily p qNoise))).map
        (LinearMap.fst R P Q) =
      Submodule.span R (Set.range p) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact Submodule.subset_span
      ⟨leftNoiseFamily p qNoise i, ⟨i, rfl⟩, rfl⟩

/-- The second projection of a right-noise block span is exactly its fresh `Q` span. -/
theorem map_span_rightNoiseFamily_snd
    {κ : Type y} (pNoise : κ → P) (q : κ → Q) :
    (Submodule.span R (Set.range (rightNoiseFamily pNoise q))).map
        (LinearMap.snd R P Q) =
      Submodule.span R (Set.range q) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨k, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨k, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    exact Submodule.subset_span
      ⟨rightNoiseFamily pNoise q k, ⟨k, rfl⟩, rfl⟩

/--
The first projection of a left-noise/right-pure span is exactly the fresh
left-coordinate span.
-/
theorem map_span_leftNoiseRightPureFamily_fst
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q) (q : κ → Q) :
    (Submodule.span R
        (Set.range (leftNoiseRightPureFamily p qNoise q))).map
        (LinearMap.fst R P Q) =
      Submodule.span R (Set.range p) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl i =>
        exact Submodule.subset_span ⟨i, rfl⟩
    | inr _ =>
        simp [leftNoiseRightPureFamily]
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact Submodule.subset_span
      ⟨leftNoiseRightPureFamily p qNoise q (Sum.inl i), ⟨Sum.inl i, rfl⟩,
        rfl⟩

/--
The second projection of a left-noise/right-pure span is the span of the
left-block noise together with the fresh right block.
-/
theorem map_span_leftNoiseRightPureFamily_snd
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q) (q : κ → Q) :
    (Submodule.span R
        (Set.range (leftNoiseRightPureFamily p qNoise q))).map
        (LinearMap.snd R P Q) =
      Submodule.span R (Set.range (Sum.elim qNoise q)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨s, ?_⟩
    cases s <;> rfl
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨leftNoiseRightPureFamily p qNoise q s, ⟨s, rfl⟩, ?_⟩
    cases s <;> rfl

/--
The first projection of a left-pure/right-noise span is the span of the fresh
left block together with the right-block noise.
-/
theorem map_span_leftPureRightNoiseFamily_fst
    {ι : Type x} {κ : Type y} (p : ι → P) (pNoise : κ → P) (q : κ → Q) :
    (Submodule.span R
        (Set.range (leftPureRightNoiseFamily p pNoise q))).map
        (LinearMap.fst R P Q) =
      Submodule.span R (Set.range (Sum.elim p pNoise)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨s, ?_⟩
    cases s <;> rfl
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    refine Submodule.subset_span ?_
    refine ⟨leftPureRightNoiseFamily p pNoise q s, ⟨s, rfl⟩, ?_⟩
    cases s <;> rfl

/-- The second projection of a left-pure/right-noise span is exactly its fresh `Q` span. -/
theorem map_span_leftPureRightNoiseFamily_snd
    {ι : Type x} {κ : Type y} (p : ι → P) (pNoise : κ → P) (q : κ → Q) :
    (Submodule.span R
        (Set.range (leftPureRightNoiseFamily p pNoise q))).map
        (LinearMap.snd R P Q) =
      Submodule.span R (Set.range q) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨v, ⟨s, rfl⟩, rfl⟩
    cases s with
    | inl _ =>
        simp [leftPureRightNoiseFamily]
    | inr k =>
        exact Submodule.subset_span ⟨k, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    exact Submodule.subset_span
      ⟨leftPureRightNoiseFamily p pNoise q (Sum.inr k), ⟨Sum.inr k, rfl⟩,
        rfl⟩

/--
A block with independent fresh `P` coordinates remains independent after adding
arbitrary `Q`-coordinate correction terms.
-/
theorem leftNoiseFamily_linearIndependent
    {ι : Type x} (p : ι → P) (qNoise : ι → Q)
    (hp : LinearIndependent R p) :
    LinearIndependent R (leftNoiseFamily p qNoise) := by
  have hproj :
      LinearIndependent R
        ((LinearMap.fst R P Q) ∘ leftNoiseFamily p qNoise) := by
    have hfun :
        (LinearMap.fst R P Q) ∘ leftNoiseFamily p qNoise = p := by
      funext i
      rfl
    rw [hfun]
    exact hp
  exact LinearIndependent.of_comp (LinearMap.fst R P Q) hproj

/--
A block with independent fresh `Q` coordinates remains independent after adding
arbitrary `P`-coordinate correction terms.
-/
theorem rightNoiseFamily_linearIndependent
    {κ : Type y} (pNoise : κ → P) (q : κ → Q)
    (hq : LinearIndependent R q) :
    LinearIndependent R (rightNoiseFamily pNoise q) := by
  have hproj :
      LinearIndependent R
        ((LinearMap.snd R P Q) ∘ rightNoiseFamily pNoise q) := by
    have hfun :
        (LinearMap.snd R P Q) ∘ rightNoiseFamily pNoise q = q := by
      funext k
      rfl
    rw [hfun]
    exact hq
  exact LinearIndependent.of_comp (LinearMap.snd R P Q) hproj

/--
If all first-coordinate projections of a tail family lie in a subspace
disjoint from the fresh `P` span, then the tail span is disjoint from the
left-noise block span.
-/
theorem leftNoiseTail_span_disjoint_of_fst_disjoint
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q)
    (tail : κ → P × Q) (S : Submodule R P)
    (hp : LinearIndependent R p)
    (htailFst_le :
      Submodule.span R (Set.range ((LinearMap.fst R P Q) ∘ tail)) ≤ S)
    (hdis : Disjoint (Submodule.span R (Set.range p)) S) :
    Disjoint
      (Submodule.span R (Set.range (leftNoiseFamily p qNoise)))
      (Submodule.span R (Set.range tail)) := by
  let left : ι → P × Q := leftNoiseFamily p qNoise
  have hleftProj :
      LinearIndependent R ((LinearMap.fst R P Q) ∘ left) := by
    have hfun : (LinearMap.fst R P Q) ∘ left = p := by
      funext i
      rfl
    rw [hfun]
    exact hp
  have hleftMap :
      (Submodule.span R (Set.range left)).map (LinearMap.fst R P Q) =
        Submodule.span R (Set.range p) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨left i, ⟨i, rfl⟩, rfl⟩
  have htailMap :
      (Submodule.span R (Set.range tail)).map (LinearMap.fst R P Q) =
        Submodule.span R (Set.range ((LinearMap.fst R P Q) ∘ tail)) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨v, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨tail k, ⟨k, rfl⟩, rfl⟩
  have hspanDis :
      Disjoint (Submodule.span R (Set.range left)) (Submodule.span R (Set.range tail)) := by
    rw [disjoint_iff_inf_le]
    intro v hv
    have hvFstLeft :
        (LinearMap.fst R P Q) v ∈ Submodule.span R (Set.range p) := by
      rw [← hleftMap]
      exact ⟨v, hv.1, rfl⟩
    have hvFstTailSpan :
        (LinearMap.fst R P Q) v ∈
          Submodule.span R (Set.range ((LinearMap.fst R P Q) ∘ tail)) := by
      rw [← htailMap]
      exact ⟨v, hv.2, rfl⟩
    have hvFstTail : (LinearMap.fst R P Q) v ∈ S :=
      htailFst_le hvFstTailSpan
    have hvFstZero : (LinearMap.fst R P Q) v = 0 := by
      rw [disjoint_iff_inf_le] at hdis
      have hbot : (LinearMap.fst R P Q) v ∈ (⊥ : Submodule R P) :=
        hdis ⟨hvFstLeft, hvFstTail⟩
      simpa using hbot
    have hvKer : v ∈ LinearMap.ker (LinearMap.fst R P Q) := by
      simp [LinearMap.mem_ker, hvFstZero]
    have hleftKerDis :=
      (Submodule.range_ker_disjoint hleftProj)
    rw [disjoint_iff_inf_le] at hleftKerDis
    exact hleftKerDis ⟨hv.1, hvKer⟩
  simpa [left] using hspanDis

/--
If all first-coordinate projections of a tail family lie in a subspace
disjoint from the fresh `P` span, then adjoining a left-noise block preserves
linear independence.
-/
theorem leftNoiseTailFamily_linearIndependent_of_fst_disjoint
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q)
    (tail : κ → P × Q) (S : Submodule R P)
    (hp : LinearIndependent R p) (htail : LinearIndependent R tail)
    (htailFst_le :
      Submodule.span R (Set.range ((LinearMap.fst R P Q) ∘ tail)) ≤ S)
    (hdis : Disjoint (Submodule.span R (Set.range p)) S) :
    LinearIndependent R (Sum.elim (leftNoiseFamily p qNoise) tail) := by
  exact LinearIndependent.sum_type
    (leftNoiseFamily_linearIndependent p qNoise hp)
    htail
    (leftNoiseTail_span_disjoint_of_fst_disjoint
      p qNoise tail S hp htailFst_le hdis)

/--
If all second-coordinate projections of a tail family lie in a subspace
disjoint from the fresh `Q` span, then the tail span is disjoint from the
right-noise block span.
-/
theorem tailRightNoise_span_disjoint_of_snd_disjoint
    {ι : Type x} {κ : Type y} (tail : ι → P × Q) (pNoise : κ → P)
    (q : κ → Q) (S : Submodule R Q)
    (hq : LinearIndependent R q)
    (htailSnd_le :
      Submodule.span R (Set.range ((LinearMap.snd R P Q) ∘ tail)) ≤ S)
    (hdis : Disjoint S (Submodule.span R (Set.range q))) :
    Disjoint (Submodule.span R (Set.range tail))
      (Submodule.span R (Set.range (rightNoiseFamily pNoise q))) := by
  let right : κ → P × Q := rightNoiseFamily pNoise q
  have hrightProj :
      LinearIndependent R ((LinearMap.snd R P Q) ∘ right) := by
    have hfun : (LinearMap.snd R P Q) ∘ right = q := by
      funext k
      rfl
    rw [hfun]
    exact hq
  have htailMap :
      (Submodule.span R (Set.range tail)).map (LinearMap.snd R P Q) =
        Submodule.span R (Set.range ((LinearMap.snd R P Q) ∘ tail)) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨tail i, ⟨i, rfl⟩, rfl⟩
  have hrightMap :
      (Submodule.span R (Set.range right)).map (LinearMap.snd R P Q) =
        Submodule.span R (Set.range q) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨v, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨right k, ⟨k, rfl⟩, rfl⟩
  have hspanDis :
      Disjoint (Submodule.span R (Set.range tail)) (Submodule.span R (Set.range right)) := by
    rw [disjoint_iff_inf_le]
    intro v hv
    have hvSndTailSpan :
        (LinearMap.snd R P Q) v ∈
          Submodule.span R (Set.range ((LinearMap.snd R P Q) ∘ tail)) := by
      rw [← htailMap]
      exact ⟨v, hv.1, rfl⟩
    have hvSndTail : (LinearMap.snd R P Q) v ∈ S :=
      htailSnd_le hvSndTailSpan
    have hvSndRight :
        (LinearMap.snd R P Q) v ∈ Submodule.span R (Set.range q) := by
      rw [← hrightMap]
      exact ⟨v, hv.2, rfl⟩
    have hvSndZero : (LinearMap.snd R P Q) v = 0 := by
      rw [disjoint_iff_inf_le] at hdis
      have hbot : (LinearMap.snd R P Q) v ∈ (⊥ : Submodule R Q) :=
        hdis ⟨hvSndTail, hvSndRight⟩
      simpa using hbot
    have hvKer : v ∈ LinearMap.ker (LinearMap.snd R P Q) := by
      simp [LinearMap.mem_ker, hvSndZero]
    have hrightKerDis :=
      Submodule.range_ker_disjoint hrightProj
    rw [disjoint_iff_inf_le] at hrightKerDis
    exact hrightKerDis ⟨hv.2, hvKer⟩
  simpa [right] using hspanDis

/--
If all second-coordinate projections of a tail family lie in a subspace
disjoint from the fresh `Q` span, then adjoining a right-noise block preserves
linear independence.
-/
theorem tailRightNoiseFamily_linearIndependent_of_snd_disjoint
    {ι : Type x} {κ : Type y} (tail : ι → P × Q) (pNoise : κ → P)
    (q : κ → Q) (S : Submodule R Q)
    (htail : LinearIndependent R tail) (hq : LinearIndependent R q)
    (htailSnd_le :
      Submodule.span R (Set.range ((LinearMap.snd R P Q) ∘ tail)) ≤ S)
    (hdis : Disjoint S (Submodule.span R (Set.range q))) :
    LinearIndependent R (Sum.elim tail (rightNoiseFamily pNoise q)) := by
  exact LinearIndependent.sum_type
    htail
    (rightNoiseFamily_linearIndependent pNoise q hq)
    (tailRightNoise_span_disjoint_of_snd_disjoint
      tail pNoise q S hq htailSnd_le hdis)

/--
A left-noise block and a pure right block form an independent family whenever
their fresh coordinate families are independent.
-/
theorem leftNoiseRightPureFamily_linearIndependent
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q) (q : κ → Q)
    (hp : LinearIndependent R p) (hq : LinearIndependent R q) :
    LinearIndependent R (leftNoiseRightPureFamily p qNoise q) := by
  let left : ι → P × Q := leftNoiseFamily p qNoise
  let right : κ → P × Q := fun k => (0, q k)
  have hleftProj :
      LinearIndependent R ((LinearMap.fst R P Q) ∘ left) := by
    have hfun : (LinearMap.fst R P Q) ∘ left = p := by
      funext i
      rfl
    rw [hfun]
    exact hp
  have hleft : LinearIndependent R left :=
    LinearIndependent.of_comp (LinearMap.fst R P Q) hleftProj
  have hrightProj :
      LinearIndependent R ((LinearMap.snd R P Q) ∘ right) := by
    have hfun : (LinearMap.snd R P Q) ∘ right = q := by
      funext k
      rfl
    rw [hfun]
    exact hq
  have hright : LinearIndependent R right :=
    LinearIndependent.of_comp (LinearMap.snd R P Q) hrightProj
  have hright_le :
      Submodule.span R (Set.range right) ≤ LinearMap.ker (LinearMap.fst R P Q) := by
    rw [Submodule.span_le]
    rintro x ⟨k, rfl⟩
    simp [right]
  have hdis :
      Disjoint (Submodule.span R (Set.range left)) (Submodule.span R (Set.range right)) :=
    Disjoint.mono_right hright_le (Submodule.range_ker_disjoint hleftProj)
  have hsum : LinearIndependent R (Sum.elim left right) :=
    LinearIndependent.sum_type hleft hright hdis
  simpa [leftNoiseRightPureFamily, left, right] using hsum

/--
A pure left block and a right-noise block form an independent family whenever
their fresh coordinate families are independent.
-/
theorem leftPureRightNoiseFamily_linearIndependent
    {ι : Type x} {κ : Type y} (p : ι → P) (pNoise : κ → P) (q : κ → Q)
    (hp : LinearIndependent R p) (hq : LinearIndependent R q) :
    LinearIndependent R (leftPureRightNoiseFamily p pNoise q) := by
  let left : ι → P × Q := fun i => (p i, 0)
  let right : κ → P × Q := rightNoiseFamily pNoise q
  have hleftProj :
      LinearIndependent R ((LinearMap.fst R P Q) ∘ left) := by
    have hfun : (LinearMap.fst R P Q) ∘ left = p := by
      funext i
      rfl
    rw [hfun]
    exact hp
  have hleft : LinearIndependent R left :=
    LinearIndependent.of_comp (LinearMap.fst R P Q) hleftProj
  have hrightProj :
      LinearIndependent R ((LinearMap.snd R P Q) ∘ right) := by
    have hfun : (LinearMap.snd R P Q) ∘ right = q := by
      funext k
      rfl
    rw [hfun]
    exact hq
  have hright : LinearIndependent R right :=
    LinearIndependent.of_comp (LinearMap.snd R P Q) hrightProj
  have hleft_le :
      Submodule.span R (Set.range left) ≤ LinearMap.ker (LinearMap.snd R P Q) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    simp [left]
  have hdis :
      Disjoint (Submodule.span R (Set.range left)) (Submodule.span R (Set.range right)) :=
    Disjoint.mono_left hleft_le (Submodule.range_ker_disjoint hrightProj).symm
  have hsum : LinearIndependent R (Sum.elim left right) :=
    LinearIndependent.sum_type hleft hright hdis
  simpa [leftPureRightNoiseFamily, left, right] using hsum

/--
A subspace of `P × Q` is all of `P × Q` if its first projection is all of `P` and it contains
the kernel `0 × Q` of the first projection.
-/
theorem eq_top_of_fst_map_eq_top_of_ker_fst_le
    (S : Submodule R (P × Q))
    (hmap : S.map (LinearMap.fst R P Q) = ⊤)
    (hker : LinearMap.ker (LinearMap.fst R P Q) ≤ S) :
    S = ⊤ := by
  apply eq_top_iff.mpr
  intro x
  have hxmap : (LinearMap.fst R P Q) x ∈ S.map (LinearMap.fst R P Q) := by
    rw [hmap]
    simp
  rcases hxmap with ⟨y, hyS, hy_eq⟩
  have hdiff_ker : x - y ∈ LinearMap.ker (LinearMap.fst R P Q) := by
    rw [LinearMap.mem_ker]
    simp [map_sub, hy_eq]
  have hdiffS : x - y ∈ S := hker hdiff_ker
  have hsum : y + (x - y) ∈ S := S.add_mem hyS hdiffS
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsum

/--
A subspace of `P × Q` is all of `P × Q` if its second projection is all of `Q` and it contains
the kernel `P × 0` of the second projection.
-/
theorem eq_top_of_snd_map_eq_top_of_ker_snd_le
    (S : Submodule R (P × Q))
    (hmap : S.map (LinearMap.snd R P Q) = ⊤)
    (hker : LinearMap.ker (LinearMap.snd R P Q) ≤ S) :
    S = ⊤ := by
  apply eq_top_iff.mpr
  intro x
  have hxmap : (LinearMap.snd R P Q) x ∈ S.map (LinearMap.snd R P Q) := by
    rw [hmap]
    simp
  rcases hxmap with ⟨y, hyS, hy_eq⟩
  have hdiff_ker : x - y ∈ LinearMap.ker (LinearMap.snd R P Q) := by
    rw [LinearMap.mem_ker]
    simp [map_sub, hy_eq]
  have hdiffS : x - y ∈ S := hker hdiff_ker
  have hsum : y + (x - y) ∈ S := S.add_mem hyS hdiffS
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsum

/--
If the fresh `P` block spans `P` and the pure right block spans `Q`, then the
left-noise/right-pure family spans the full product.
-/
theorem span_leftNoiseRightPureFamily_eq_top
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q) (q : κ → Q)
    (hp_span : Submodule.span R (Set.range p) = ⊤)
    (hq_span : Submodule.span R (Set.range q) = ⊤) :
    Submodule.span R (Set.range (leftNoiseRightPureFamily p qNoise q)) =
      ⊤ := by
  let S : Submodule R (P × Q) :=
    Submodule.span R (Set.range (leftNoiseRightPureFamily p qNoise q))
  have hmap : S.map (LinearMap.fst R P Q) = ⊤ := by
    change
      (Submodule.span R
          (Set.range (leftNoiseRightPureFamily p qNoise q))).map
          (LinearMap.fst R P Q) = ⊤
    rw [map_span_leftNoiseRightPureFamily_fst, hp_span]
  have hpure_le :
      Submodule.span R (Set.range fun k : κ => ((0 : P), q k)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr k, rfl⟩
  have hker : LinearMap.ker (LinearMap.fst R P Q) ≤ S := by
    intro x hx
    rcases x with ⟨xp, xq⟩
    simp [LinearMap.mem_ker] at hx
    subst xp
    have hxq : xq ∈ Submodule.span R (Set.range q) := by
      rw [hq_span]
      simp
    apply hpure_le
    refine
      Submodule.span_induction
        (p := fun y _ => ((0 : P), y) ∈
          Submodule.span R (Set.range fun k : κ => ((0 : P), q k)))
        ?base ?zero ?add ?smul hxq
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    · exact Submodule.zero_mem _
    · intro y z _hy _hz hy hz
      simpa using Submodule.add_mem _ hy hz
    · intro a y _hy hy
      simpa using Submodule.smul_mem _ a hy
  simpa [S] using eq_top_of_fst_map_eq_top_of_ker_fst_le S hmap hker

/--
If the pure left block spans `P` and the fresh `Q` block spans `Q`, then the
left-pure/right-noise family spans the full product.
-/
theorem span_leftPureRightNoiseFamily_eq_top
    {ι : Type x} {κ : Type y} (p : ι → P) (pNoise : κ → P) (q : κ → Q)
    (hp_span : Submodule.span R (Set.range p) = ⊤)
    (hq_span : Submodule.span R (Set.range q) = ⊤) :
    Submodule.span R (Set.range (leftPureRightNoiseFamily p pNoise q)) =
      ⊤ := by
  let S : Submodule R (P × Q) :=
    Submodule.span R (Set.range (leftPureRightNoiseFamily p pNoise q))
  have hmap : S.map (LinearMap.snd R P Q) = ⊤ := by
    change
      (Submodule.span R
          (Set.range (leftPureRightNoiseFamily p pNoise q))).map
          (LinearMap.snd R P Q) = ⊤
    rw [map_span_leftPureRightNoiseFamily_snd, hq_span]
  have hpure_le :
      Submodule.span R (Set.range fun i : ι => (p i, (0 : Q))) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hker : LinearMap.ker (LinearMap.snd R P Q) ≤ S := by
    intro x hx
    rcases x with ⟨xp, xq⟩
    simp [LinearMap.mem_ker] at hx
    subst xq
    have hxp : xp ∈ Submodule.span R (Set.range p) := by
      rw [hp_span]
      simp
    apply hpure_le
    refine
      Submodule.span_induction
        (p := fun x _ => (x, (0 : Q)) ∈
          Submodule.span R (Set.range fun i : ι => (p i, (0 : Q))))
        ?base ?zero ?add ?smul hxp
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y _hx _hy hx hy
      simpa using Submodule.add_mem _ hx hy
    · intro a x _hx hx
      simpa using Submodule.smul_mem _ a hx
  simpa [S] using eq_top_of_snd_map_eq_top_of_ker_snd_le S hmap hker

/--
For bases `p` of `P` and `q` of `Q`, the family `leftNoiseRightPureFamily p qNoise q` is a basis
of `P × Q`, whatever the corrections `qNoise`.
-/
noncomputable def leftNoiseRightPureBasis
    {ι : Type x} {κ : Type y} (p : Basis ι R P) (qNoise : ι → Q)
    (q : Basis κ R Q) :
    Basis (ι ⊕ κ) R (P × Q) :=
  Basis.mk
    (leftNoiseRightPureFamily_linearIndependent
      (fun i => p i) qNoise (fun k => q k) p.linearIndependent q.linearIndependent)
    (by
      rw [span_leftNoiseRightPureFamily_eq_top
        (fun i => p i) qNoise (fun k => q k) p.span_eq q.span_eq])

/--
If the fresh families `p` and `q` are linearly independent, `leftNoiseRightPureFamily p qNoise q`
is a basis of its span, which need not be all of `P × Q`.
-/
noncomputable def leftNoiseRightPureSpanBasis
    {ι : Type x} {κ : Type y} (p : ι → P) (qNoise : ι → Q) (q : κ → Q)
    (hp : LinearIndependent R p) (hq : LinearIndependent R q) :
    Basis (ι ⊕ κ) R
      (Submodule.span R
        (Set.range (leftNoiseRightPureFamily p qNoise q))) :=
  linearIndependentSpanBasis
    (leftNoiseRightPureFamily p qNoise q)
    (leftNoiseRightPureFamily_linearIndependent p qNoise q hp hq)

/--
For bases `p` of `P` and `q` of `Q`, the family `leftPureRightNoiseFamily p pNoise q` is a basis
of `P × Q`, whatever the corrections `pNoise`.
-/
noncomputable def leftPureRightNoiseBasis
    {ι : Type x} {κ : Type y} (p : Basis ι R P) (pNoise : κ → P)
    (q : Basis κ R Q) :
    Basis (ι ⊕ κ) R (P × Q) :=
  Basis.mk
    (leftPureRightNoiseFamily_linearIndependent
      (fun i => p i) pNoise (fun k => q k) p.linearIndependent q.linearIndependent)
    (by
      rw [span_leftPureRightNoiseFamily_eq_top
        (fun i => p i) pNoise (fun k => q k) p.span_eq q.span_eq])

/--
If the fresh families `p` and `q` are linearly independent, `leftPureRightNoiseFamily p pNoise q`
is a basis of its span, which need not be all of `P × Q`.
-/
noncomputable def leftPureRightNoiseSpanBasis
    {ι : Type x} {κ : Type y} (p : ι → P) (pNoise : κ → P) (q : κ → Q)
    (hp : LinearIndependent R p) (hq : LinearIndependent R q) :
    Basis (ι ⊕ κ) R
      (Submodule.span R
        (Set.range (leftPureRightNoiseFamily p pNoise q))) :=
  linearIndependentSpanBasis
    (leftPureRightNoiseFamily p pNoise q)
    (leftPureRightNoiseFamily_linearIndependent p pNoise q hp hq)


end FinePartition
end Grassmann.Pseudorandom
