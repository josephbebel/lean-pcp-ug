import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Reading one position per block, and what happens to a set of answers

Reference: Johan Håstad, *Some optimal inapproximability results*, JACM 48 (2001), Appendix A.

In the two-prover protocol `P₁` answers `u` clauses, so an answer is a `u`-tuple of assignments to
three positions, `Fin u → Fin 3 → Bool`, and the verifier reads one position `k j` of each block.
`restrictAt k` is that reading map and `projCard k S` is the paper's `|π_U(β)|`.

Appendix A analyses the reading block by block.  After the first `j` positions are fixed, the
elements of `β` are partitioned into *groups* by what has been read so far; deciding the next
position splits each group in two.  This file defines that split:

* `side p s S` — the part of the group `S` whose block-`0` answer reads `s` at position `p`,
  with block `0` deleted.  These are the two children of `S`.
* `cls a S` — the part of `S` whose block-`0` answer is exactly `a`, with block `0` deleted.
  The eight classes `cls a S` are the paper's `D^j_{x,α}`; each child `side p s S` is the union of
  the four classes with `a p = s`.
* `projCard_cons` — the number of readings of a group is the sum over its two children, and
  `card_eq_sum_cls` — the group is the disjoint union of its eight classes (before deleting
  block `0`).

The union of four classes forming a child need not be disjoint: elements of different classes can
have the same tail, so `|side p s S|` can be smaller than the sum of the four `|cls a S|`.  Only
the inclusion `cls a S ⊆ side p (a p) S` (`cls_subset_side`) is used.
-/

namespace Hardness.HastadKhot

open scoped BigOperators

namespace ProjShrink

variable {u : ℕ}

/-- **The verifier's reading map.**  `k j` is the position read in block `j`; `restrictAt k b` is
what `P₂` must answer if `P₁` answers `b`.  This is the paper's coordinate restriction `π_U`. -/
def restrictAt (k : Fin u → Fin 3) (b : Fin u → Fin 3 → Bool) : Fin u → Bool :=
  fun j => b j (k j)

/-- The paper's `|π_U(β)|`: the number of distinct readings of a set of answers. -/
def projCard (k : Fin u → Fin 3) (S : Finset (Fin u → Fin 3 → Bool)) : ℕ :=
  (S.image (restrictAt k)).card

/-- **A child of the group `S`**: the answers of `S` reading `s` at position `p` of block `0`,
with block `0` deleted.  Choosing the position `p` in block `0` splits `S` into
`side p true S` and `side p false S`. -/
def side (p : Fin 3) (s : Bool) (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    Finset (Fin u → Fin 3 → Bool) :=
  (S.filter fun b => b 0 p = s).image Fin.tail

/-- **A class of the group `S`** (the paper's `D^j_{x,α}`): the answers of `S` whose block-`0`
answer is exactly `a`, with block `0` deleted. -/
def cls (a : Fin 3 → Bool) (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    Finset (Fin u → Fin 3 → Bool) :=
  (S.filter fun b => b 0 = a).image Fin.tail

/-- Reading position `p` of block `0` and then `k` of the rest. -/
theorem restrictAt_cons (p : Fin 3) (k : Fin u → Fin 3) (b : Fin (u + 1) → Fin 3 → Bool) :
    restrictAt (Fin.cons p k) b = Fin.cons (b 0 p) (restrictAt k (Fin.tail b)) := by
  funext j
  refine Fin.cases ?_ ?_ j <;> simp [restrictAt, Fin.tail]

/-- The readings of `S` are the readings of its two children, tagged by which child they come
from. -/
theorem image_restrictAt_cons (p : Fin 3) (k : Fin u → Fin 3)
    (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    S.image (restrictAt (Fin.cons p k))
      = ((side p true S).image (restrictAt k)).image (Fin.cons true)
        ∪ ((side p false S).image (restrictAt k)).image (Fin.cons false) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_union, side, Finset.mem_filter]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [restrictAt_cons]
    cases hbp : b 0 p
    · exact Or.inr ⟨restrictAt k (Fin.tail b), ⟨Fin.tail b, ⟨b, ⟨hb, hbp⟩, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨restrictAt k (Fin.tail b), ⟨Fin.tail b, ⟨b, ⟨hb, hbp⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro (⟨w, ⟨t, ⟨b, ⟨hb, hbp⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨w, ⟨t, ⟨b, ⟨hb, hbp⟩, rfl⟩, rfl⟩, rfl⟩) <;>
      exact ⟨b, hb, by rw [restrictAt_cons, hbp]⟩

/-- **The reading splits along the children**: the number of readings of `S` is the sum of the
numbers of readings of its two children.  This is how Appendix A passes from `j` read blocks to
`j + 1`. -/
theorem projCard_cons (p : Fin 3) (k : Fin u → Fin 3)
    (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    projCard (Fin.cons p k) S
      = projCard k (side p true S) + projCard k (side p false S) := by
  have hdisj : Disjoint
      (((side p true S).image (restrictAt k)).image
        (Fin.cons (α := fun _ : Fin (u + 1) => Bool) true))
      (((side p false S).image (restrictAt k)).image
        (Fin.cons (α := fun _ : Fin (u + 1) => Bool) false)) := by
    refine Finset.disjoint_left.2 ?_
    intro z hz hz'
    rw [Finset.mem_image] at hz hz'
    obtain ⟨w, -, rfl⟩ := hz
    obtain ⟨w', -, hw'⟩ := hz'
    have := congrFun hw' 0
    simp only [Fin.cons_zero] at this
    exact Bool.noConfusion this
  unfold projCard
  rw [image_restrictAt_cons, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _
      (Fin.cons_right_injective (α := fun _ : Fin (u + 1) => Bool) true),
    Finset.card_image_of_injective _
      (Fin.cons_right_injective (α := fun _ : Fin (u + 1) => Bool) false)]

/-- `|cls a S|` is the number of answers of `S` with block-`0` answer `a`: deleting block `0` is
injective on them. -/
theorem card_cls (a : Fin 3 → Bool) (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    (cls a S).card = (S.filter fun b => b 0 = a).card := by
  refine Finset.card_image_of_injOn ?_
  intro b hb b' hb' h
  rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
  rw [← Fin.cons_self_tail b, ← Fin.cons_self_tail b', hb.2, hb'.2, h]

/-- **A group is the disjoint union of its eight classes.** -/
theorem card_eq_sum_cls (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    S.card = ∑ a : Fin 3 → Bool, (cls a S).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun b => b 0) (t := Finset.univ)
    (fun b _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun a _ => (card_cls a S).symm

/-- **Each class sits inside one of the two children**: `cls a S ⊆ side p (a p) S`.  The child is
the union of four classes whose tails can coincide, so its cardinality can be smaller than the sum
of theirs. -/
theorem cls_subset_side (a : Fin 3 → Bool) (p : Fin 3)
    (S : Finset (Fin (u + 1) → Fin 3 → Bool)) :
    cls a S ⊆ side p (a p) S := by
  intro t ht
  rw [cls, Finset.mem_image] at ht
  obtain ⟨b, hb, rfl⟩ := ht
  rw [Finset.mem_filter] at hb
  refine Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb.1, ?_⟩, rfl⟩
  rw [hb.2]

end ProjShrink

end Hardness.HastadKhot
