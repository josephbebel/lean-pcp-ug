import Mathlib

/-!
# The averaging step of [DRS05, Lemma 2.2]

Dinur–Regev–Smyth, *The Hardness of 3-Uniform Hypergraph Coloring* ([DRS05]), Lemma 2.2.  The
averaging part of the lemma is a double count.  Its abstract form:

Let `G` be a finite ground set ("the vertices of the Kneser graph") and let `B : I → Finset V`
be a family of *blocks* ("the vertex sets of the Schrijver graphs `SG(n,s,π)`") such that

* every block has the same size `m`, and
* every point of `G` lies in the same number `d` of blocks.

Then choosing a uniformly random block and then a uniformly random point of it is the same as
choosing a uniformly random point of `G`.  Consequently, if `T ⊆ G` meets at least two points of
each block in some set `J` of blocks, and `J` is at least a `1/c` fraction of all blocks, then
`T` is at least a `2/(c * m)` fraction of `G` (`two_mul_card_le_of_blocks`).  The pigeonhole
lemma `exists_large_fiber` supplies such a `J` from a `c`-colouring of the blocks.

Everything is stated multiplicatively over `ℕ`: the conclusion `2 * G.card ≤ c * m * T.card`
*is* `T.card / G.card ≥ 2 / (c * m)`.
-/

namespace Hardness.DRS

open Finset

section Blocks

variable {V I : Type*} [DecidableEq V] [Fintype I]

/-- The first double count: `∑_i |B i ∩ T| = d * |T|` when every point of `T` lies in exactly
`d` blocks. -/
theorem sum_card_inter_eq {B : I → Finset V} {d : ℕ} {G T : Finset V} (hT : T ⊆ G)
    (hd : ∀ v ∈ G, (Finset.univ.filter fun i => v ∈ B i).card = d) :
    ∑ i : I, (B i ∩ T).card = d * T.card := by
  classical
  have h1 : ∀ i : I, (B i ∩ T).card = ∑ v ∈ T, if v ∈ B i then 1 else 0 := by
    intro i
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [Finset.mem_inter, and_comm]
  calc ∑ i : I, (B i ∩ T).card
      = ∑ i : I, ∑ v ∈ T, if v ∈ B i then 1 else 0 := by simp_rw [h1]
    _ = ∑ v ∈ T, ∑ i : I, if v ∈ B i then 1 else 0 := Finset.sum_comm
    _ = ∑ _v ∈ T, d := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [← Finset.card_filter]
        exact hd v (hT hv)
    _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The second double count: `|I| * m = d * |G|`. -/
theorem card_mul_card_eq {B : I → Finset V} {m d : ℕ} {G : Finset V}
    (hsub : ∀ i, B i ⊆ G) (hm : ∀ i, (B i).card = m)
    (hd : ∀ v ∈ G, (Finset.univ.filter fun i => v ∈ B i).card = d) :
    Fintype.card I * m = d * G.card := by
  classical
  have h := sum_card_inter_eq (B := B) (d := d) (G := G) (T := G) (Finset.Subset.refl G) hd
  have h2 : ∑ i : I, (B i ∩ G).card = ∑ _i : I, m :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.inter_eq_left.2 (hsub i), hm i]
  rw [← h, h2, Finset.sum_const, smul_eq_mul, Finset.card_univ]

/-- **The averaging step of [DRS05, Lemma 2.2].**

If each block `B i` has `m` elements, each point of `G` lies in `d` blocks, `J` is a set of at
least a `1/c` fraction of the blocks, and every block in `J` contains at least two points of
`T ⊆ G`, then `T` occupies at least a `2/(c * m)` fraction of `G`. -/
theorem two_mul_card_le_of_blocks {B : I → Finset V} {m d c : ℕ} {G T : Finset V}
    (hI : 0 < Fintype.card I) (hsub : ∀ i, B i ⊆ G) (hm : ∀ i, (B i).card = m)
    (hd : ∀ v ∈ G, (Finset.univ.filter fun i => v ∈ B i).card = d)
    (hT : T ⊆ G) (J : Finset I) (hJ : Fintype.card I ≤ c * J.card)
    (hJT : ∀ i ∈ J, 2 ≤ (B i ∩ T).card) :
    2 * G.card ≤ c * m * T.card := by
  classical
  have hJne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hJ
    omega
  obtain ⟨i₀, hi₀⟩ := hJne
  -- each block has at least two points, so `m ≥ 2`
  have hm2 : 2 ≤ m := by
    calc 2 ≤ (B i₀ ∩ T).card := hJT i₀ hi₀
      _ ≤ (B i₀).card := Finset.card_le_card Finset.inter_subset_left
      _ = m := hm i₀
  have hcount := card_mul_card_eq hsub hm hd
  have hposIm : 0 < Fintype.card I * m := Nat.mul_pos hI (by omega)
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rw [Nat.zero_mul] at hcount; omega
    · exact hpos
  -- `2 * |I| ≤ c * ∑_i |B i ∩ T| = c * d * |T|`
  have hsum := sum_card_inter_eq (B := B) (d := d) (G := G) (T := T) hT hd
  have hlow : 2 * J.card ≤ ∑ i : I, (B i ∩ T).card := by
    calc 2 * J.card = ∑ _i ∈ J, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J, (B i ∩ T).card := Finset.sum_le_sum hJT
      _ ≤ ∑ i : I, (B i ∩ T).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have key : 2 * Fintype.card I ≤ c * (d * T.card) := by
    calc 2 * Fintype.card I ≤ 2 * (c * J.card) := by omega
      _ = c * (2 * J.card) := by ring
      _ ≤ c * (∑ i : I, (B i ∩ T).card) := Nat.mul_le_mul_left _ hlow
      _ = c * (d * T.card) := by rw [hsum]
  -- multiply through by `m` and cancel the common factor `d`
  have key2 : d * (2 * G.card) ≤ d * (c * m * T.card) := by
    calc d * (2 * G.card) = 2 * (Fintype.card I * m) := by rw [hcount]; ring
      _ = (2 * Fintype.card I) * m := by ring
      _ ≤ (c * (d * T.card)) * m := Nat.mul_le_mul_right _ key
      _ = d * (c * m * T.card) := by ring
  exact Nat.le_of_mul_le_mul_left key2 hdpos

end Blocks

/-- Pigeonhole: some fibre of a map into `Fin c` has at least a `1/c` fraction of the domain. -/
theorem exists_large_fiber {I : Type*} [Fintype I] {c : ℕ} (hc : 0 < c) (g : I → Fin c) :
    ∃ γ : Fin c, Fintype.card I ≤ c * (Finset.univ.filter fun i => g i = γ).card := by
  classical
  by_contra hcon
  push Not at hcon
  have hsum : ∑ γ : Fin c, (Finset.univ.filter fun i => g i = γ).card = Fintype.card I := by
    rw [← Finset.card_univ (α := I)]
    exact (Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (g i))).symm
  have hne : (Finset.univ : Finset (Fin c)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.1 hc
  have hlt : ∑ γ : Fin c, c * (Finset.univ.filter fun i => g i = γ).card
      < ∑ _γ : Fin c, Fintype.card I :=
    Finset.sum_lt_sum_of_nonempty hne (fun γ _ => hcon γ)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_fin] at hlt
  omega

end Hardness.DRS
