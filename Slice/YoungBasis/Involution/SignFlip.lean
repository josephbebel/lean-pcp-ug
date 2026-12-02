import Slice.YoungBasis.Involution.Interval
import Slice.YoungBasis.Orthogonality.PermSign
import Slice.YoungBasis.ReverseOnSet
import Slice.YoungBasis.Basic
open Finset

namespace Slice
open Boolean

open BigOperators

/-!
# Permutation identities for the sign-flipping involution

Ingredients of the sign-reversing involution in the proof of Theorem 3.1 (orthogonality of the
Young basis) of Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*.

* `sliceInner_restrictSlice_permute`, `sliceInner_restrictSlice_permute_inv`: the inner product
  `YoungBasis.sliceInner` of two restricted polynomials is unchanged when both polynomials are
  permuted by the same `σ`.
* Operations on labelled directed edges: relabelling the endpoints by a permutation
  (`permuteLabeledEdge`, `permuteLabeledEdgeSet`), reversing the direction (`flipLabeledEdge`),
  reversing exactly the edges inside a vertex set `I` (`flipInside`), and their composite
  `transformEdge I π`, which is an involution when `π` is an involution preserving `I`
  (`transformEdge_involutive`).

The transform on edge sets and its effect on the quadratic graph are in
`Slice.YoungBasis.Involution.Transform.Graph`.
-/

section SliceInnerPermute

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The slice inner product of the restrictions of `p` and `q` equals that of the restrictions of
`p` and `q` permuted by `σ⁻¹`. -/
lemma sliceInner_restrictSlice_permute_inv
    (p q : MultilinearPoly n) (σ : Equiv.Perm (Fin n)) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) p)
        (restrictSlice (n := n) (r := r) q) =
      YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ p))
        (restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ q)) := by
  classical
  -- Reindex the sum defining `sliceInner` by `permOnSlice σ`.
  let w : Slice n r → ℝ := fun _ => (1 : ℝ)
  have hw : ExchangeableWeight (n := n) (r := r) w := by
    intro _ _
    simp [w]
  -- Apply exchangeability to the product integrand.
  let f : Slice n r → ℝ := fun S =>
    restrictSlice (n := n) (r := r) p S *
      restrictSlice (n := n) (r := r) q S
  have hperm :
      (∑ S, w S * f (permOnSlice (n := n) (r := r) σ S)) =
        ∑ S, w S * f S :=
    sum_weighted_permOnSlice_eq (n := n) (r := r) (w := w) (f := f) hw σ
  -- Rewrite `f (permOnSlice σ S)` using `restrictSlice_permOnSlice_eq_permute_inv`.
  have hrewrite : ∀ S,
      f (permOnSlice (n := n) (r := r) σ S) =
        restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ p) S *
          restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ q) S := by
    intro S
    have hp :
        restrictSlice (n := n) (r := r) p
            (permOnSlice (n := n) (r := r) σ S) =
          restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ p) S :=
      restrictSlice_permOnSlice_eq_permute_inv (n := n) (r := r) (p := p) (σ := σ) (S := S)
    have hq :
        restrictSlice (n := n) (r := r) q
            (permOnSlice (n := n) (r := r) σ S) =
          restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ q) S :=
      restrictSlice_permOnSlice_eq_permute_inv (n := n) (r := r) (p := q) (σ := σ) (S := S)
    simp [f, hp, hq]
  unfold YoungBasis.sliceInner
  have hperm' :
      (∑ S : Slice n r, f (permOnSlice (n := n) (r := r) σ S)) =
        ∑ S : Slice n r, f S := by
    simpa [w, one_mul] using hperm
  calc
    (∑ S : Slice n r,
        restrictSlice (n := n) (r := r) p S *
          restrictSlice (n := n) (r := r) q S)
        =
      (∑ S : Slice n r, f S) := by
        simp [f]
    _ = ∑ S : Slice n r, f (permOnSlice (n := n) (r := r) σ S) := by
        simpa using hperm'.symm
    _ = ∑ S : Slice n r,
          restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ p) S *
            restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ⁻¹ q) S := by
        refine Finset.sum_congr rfl ?_
        intro S _
        simp [hrewrite S, f]

/-- The slice inner product of the restrictions of `p` and `q` equals that of the restrictions of
`p` and `q` permuted by `σ`. -/
lemma sliceInner_restrictSlice_permute
    (p q : MultilinearPoly n) (σ : Equiv.Perm (Fin n)) :
    YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) p)
        (restrictSlice (n := n) (r := r) q) =
      YoungBasis.sliceInner (n := n) (r := r)
        (restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ p))
        (restrictSlice (n := n) (r := r) (MultilinearPoly.permute σ q)) := by
  -- `sliceInner_restrictSlice_permute_inv` with `σ⁻¹` in place of `σ`.
  simpa using
    (sliceInner_restrictSlice_permute_inv (n := n) (r := r) (p := p) (q := q)
      (σ := (σ⁻¹ : Equiv.Perm (Fin n))))

end SliceInnerPermute

section LabeledEdgePermute

variable {n : ℕ} [DecidableEq (Fin n)]

/-- Apply a vertex permutation to a labelled directed edge (label unchanged). -/
def permuteLabeledEdge (σ : Equiv.Perm (Fin n)) (e : LabeledEdge n) : LabeledEdge n :=
  ((σ e.1.1, σ e.1.2), e.2)

omit [DecidableEq (Fin n)] in
lemma permuteLabeledEdge_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permuteLabeledEdge (n := n) σ) := by
  intro e₁ e₂ h
  cases e₁ with
  | mk e₁ lab₁ =>
    cases e₂ with
    | mk e₂ lab₂ =>
      cases e₁ with
      | mk u₁ v₁ =>
        cases e₂ with
        | mk u₂ v₂ =>
          have h' :
              ((σ u₁, σ v₁), lab₁) = ((σ u₂, σ v₂), lab₂) := by
            simpa [permuteLabeledEdge] using h
          have hlab : lab₁ = lab₂ := by
            simpa using congrArg Prod.snd h'
          have huv : (σ u₁, σ v₁) = (σ u₂, σ v₂) := by
            simpa [hlab] using congrArg Prod.fst h'
          have hu : u₁ = u₂ := σ.injective (by simpa using congrArg Prod.fst huv)
          have hv : v₁ = v₂ := σ.injective (by simpa using congrArg Prod.snd huv)
          subst hu
          subst hv
          subst hlab
          rfl

/-- The image of a finset of labelled edges under `permuteLabeledEdge σ`. -/
noncomputable def permuteLabeledEdgeSet (σ : Equiv.Perm (Fin n)) (E : Finset (LabeledEdge n)) :
    Finset (LabeledEdge n) :=
  E.image (permuteLabeledEdge (n := n) σ)

@[simp] lemma mem_permuteLabeledEdgeSet_iff {σ : Equiv.Perm (Fin n)} {E : Finset (LabeledEdge n)}
    {e : LabeledEdge n} :
    e ∈ permuteLabeledEdgeSet (n := n) σ E ↔ ∃ e' ∈ E, permuteLabeledEdge (n := n) σ e' = e := by
  classical
  simp [permuteLabeledEdgeSet]

/-- Flip the direction of a labelled edge (label unchanged). -/
def flipLabeledEdge (e : LabeledEdge n) : LabeledEdge n :=
  ((e.1.2, e.1.1), e.2)

omit [DecidableEq (Fin n)] in
lemma flipLabeledEdge_involutive : Function.Involutive (flipLabeledEdge (n := n)) := by
  intro e
  cases e with
  | mk e lab =>
    cases e with
    | mk u v =>
      rfl

lemma mem_of_mem_permuteLabeledEdgeSet
    {σ : Equiv.Perm (Fin n)} {E : Finset (LabeledEdge n)} {e : LabeledEdge n}
    (he : e ∈ E) :
    permuteLabeledEdge (n := n) σ e ∈ permuteLabeledEdgeSet (n := n) σ E := by
  classical
  refine Finset.mem_image.mpr ?_
  exact ⟨e, he, rfl⟩

lemma permuteLabeledEdge_mem_iff {σ : Equiv.Perm (Fin n)} {I : Finset (Fin n)}
    {u : Fin n} :
    σ u ∈ I ↔ u ∈ (I.image (σ⁻¹ : Equiv.Perm (Fin n))) := by
  classical
  constructor
  · intro h
    refine Finset.mem_image.mpr ?_
    refine ⟨σ u, h, ?_⟩
    simp
  · intro h
    rcases Finset.mem_image.mp h with ⟨x, hxI, hx⟩
    have : x = σ u := by
      have := congrArg σ hx
      simpa using this
    simpa [this] using hxI

/-- Flip a labelled edge iff both endpoints lie in a given vertex set `I`. -/
def flipInside (I : Finset (Fin n)) (e : LabeledEdge n) : LabeledEdge n :=
  if e.1.1 ∈ I ∧ e.1.2 ∈ I then
    flipLabeledEdge (n := n) e
  else
    e

lemma flipInside_eq_self_of_not {I : Finset (Fin n)} {e : LabeledEdge n}
    (h : ¬ (e.1.1 ∈ I ∧ e.1.2 ∈ I)) :
    flipInside (n := n) I e = e := by
  simp [flipInside, h]

lemma flipInside_eq_flip_of_mem {I : Finset (Fin n)} {e : LabeledEdge n}
    (h : e.1.1 ∈ I ∧ e.1.2 ∈ I) :
    flipInside (n := n) I e = flipLabeledEdge (n := n) e := by
  simp [flipInside, h]

lemma flipInside_involutive (I : Finset (Fin n)) :
    Function.Involutive (flipInside (n := n) I) := by
  classical
  intro e
  by_cases h : e.1.1 ∈ I ∧ e.1.2 ∈ I
  · -- both endpoints in `I`: the edge is flipped twice
    have h' : (flipLabeledEdge (n := n) e).1.1 ∈ I ∧ (flipLabeledEdge (n := n) e).1.2 ∈ I := by
      simpa [flipLabeledEdge, and_comm] using And.intro h.2 h.1
    have : flipLabeledEdge (n := n) (flipLabeledEdge (n := n) e) = e :=
      flipLabeledEdge_involutive (n := n) e
    simp [flipInside, h, h', this]
  · -- otherwise it is the identity
    simp [flipInside, h]

/-- The edge transform that builds the graph `G^r` of the proof of Theorem 3.1 from `G` (detach the
interval `I`, reverse it, reattach): permute vertices by `π`, then flip exactly the edges with
both endpoints in `I`. -/
def transformEdge (I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (e : LabeledEdge n) : LabeledEdge n :=
  flipInside (n := n) I (permuteLabeledEdge (n := n) π e)

omit [DecidableEq (Fin n)] in
@[simp] lemma permuteLabeledEdge_flipLabeledEdge (σ : Equiv.Perm (Fin n)) (e : LabeledEdge n) :
    permuteLabeledEdge (n := n) σ (flipLabeledEdge (n := n) e) =
      flipLabeledEdge (n := n) (permuteLabeledEdge (n := n) σ e) := by
  rfl

lemma permuteLabeledEdge_flipInside
    (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσI : ∀ x, x ∈ I ↔ σ x ∈ I) (e : LabeledEdge n) :
    permuteLabeledEdge (n := n) σ (flipInside (n := n) I e) =
      flipInside (n := n) I (permuteLabeledEdge (n := n) σ e) := by
  classical
  by_cases h : e.1.1 ∈ I ∧ e.1.2 ∈ I
  · have hσ : (σ e.1.1 ∈ I ∧ σ e.1.2 ∈ I) := by
      exact And.intro ((hσI _).1 h.1) ((hσI _).1 h.2)
    simp [flipInside, h, hσ, permuteLabeledEdge, flipLabeledEdge]
  · have hσ : ¬ (σ e.1.1 ∈ I ∧ σ e.1.2 ∈ I) := by
      intro h'
      apply h
      exact And.intro ((hσI _).2 h'.1) ((hσI _).2 h'.2)
    simp [flipInside, h, hσ, permuteLabeledEdge]

omit [DecidableEq (Fin n)] in
lemma permuteLabeledEdge_involutive
    (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) :
    Function.Involutive (permuteLabeledEdge (n := n) σ) := by
  intro e
  cases e with
  | mk e lab =>
    cases e with
    | mk u v =>
      simp [permuteLabeledEdge, hσ u, hσ v]

/-- `transformEdge I π` is an involution when `π` is an involution and `I` is stable under `π`. -/
lemma transformEdge_involutive
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : Function.Involutive π)
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I) :
    Function.Involutive (transformEdge (n := n) I π) := by
  classical
  intro e
  -- `transformEdge` is a composition of:
  -- - `permuteLabeledEdge π` (an involution when `π` is),
  -- - `flipInside I` (always an involution),
  -- and the two commute when `I` is stable under `π`.
  calc
    transformEdge (n := n) I π (transformEdge (n := n) I π e)
        = flipInside (n := n) I
            (permuteLabeledEdge (n := n) π (flipInside (n := n) I (permuteLabeledEdge (n := n) π e))) := by
          rfl
    _ = flipInside (n := n) I
          (flipInside (n := n) I (permuteLabeledEdge (n := n) π (permuteLabeledEdge (n := n) π e))) := by
          -- Commute `permuteLabeledEdge` past `flipInside`.
          have :=
            (permuteLabeledEdge_flipInside (n := n) (I := I) (σ := π) hπI
              (e := permuteLabeledEdge (n := n) π e))
          simpa using congrArg (flipInside (n := n) I) this
    _ = flipInside (n := n) I (flipInside (n := n) I e) := by
          -- `permuteLabeledEdge π` is an involution if `π` is.
          have hpe : permuteLabeledEdge (n := n) π (permuteLabeledEdge (n := n) π e) = e := by
            simpa using (permuteLabeledEdge_involutive (n := n) π hπ e)
          simp [hpe]
    _ = e := by
          simpa using (flipInside_involutive (n := n) I e)

end LabeledEdgePermute

end Slice
