import Hardness.BhangaleKhot.SplitGame

/-!
# Bhangale–Khot Claim 3.3: the distribution of `x`

In the edge distribution of the split game (`Hardness.BhangaleKhot.SplitGame`), `y` is uniform
on `Y = (L + H_U) \ (L' + H_U)` and `x = xOf y` is the nonzero vector of `span{y, H_U} ∩ R_𝒞`.

> **Claim 3.3.** `x` is distributed uniformly in `R_𝒞 \ (H_U + L')` conditioned on
> `(U, V, L, L')`.

Formal content, for a `SplitGeom` (and hence for every good edge, via `goodEdgeGeom`):

* `span_sup_inf_eq` — `span{y, H_U} ∩ R = span{xOf y}`: `xOf` is the paper's `x`.
* `xOf_mem_Xset` — `xOf y ∈ R \ (H_U + L')` (`Xset`).
* `mem_fiber_iff_span` — the fibre of `xOf` over `x̃ ∈ R \ (H_U + L')` is `span{x̃, H_U} \ H_U`;
  `card_fiber` — it has `2^{dim H_U}` elements, independently of `x̃`.
* `card_Xset` — `|R \ (H_U + L')| = 2^{dim L'}` (`= 2^{ℓ-1}` on an edge, `card_Xset_edge`), and
  `natCard_ne_zero` — `|R \ {0}| = 2^{dim R} - 1` (`= 2^ℓ - 1`, `natCard_repSpace_ne_zero`).
* `sum_Y_div_card` — the pushforward statement: averaging `f (xOf y)` over `y ∈ Y` is averaging
  `f` over `R \ (H_U + L')`.
-/

noncomputable section

namespace Hardness.BhangaleKhot

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin Module

open scoped BigOperators
open Boolean

/-- A submodule, as a `Finset` of a finite `F₂`-module, has `2^{dim}` elements. -/
theorem card_univ_filter_mem_submodule {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (S : Submodule F2 V) [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (· ∈ S)).card = 2 ^ finrank F2 S := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_eq_fintype_card, ZMod.card]

namespace SplitGeom

variable {V : Type*} [AddCommGroup V] [Module F2 V] (G : SplitGeom V)

/-! ## `xOf` is the paper's `x` -/

/-- **`span{y, H_U} ∩ R_𝒞 = span{x}`**: `xOf y` spans the intersection, so (being nonzero for
`y ∈ Y`) it is the unique nonzero vector there, as in the paper. -/
theorem span_sup_inf_eq {y : V} (hy : y ∈ G.R ⊔ G.H) :
    ((F2 ∙ y) ⊔ G.H) ⊓ G.R = F2 ∙ G.xOf y := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · intro z hz
    obtain ⟨hz1, hzR⟩ := Submodule.mem_inf.1 hz
    obtain ⟨a, ha, h, hh, rfl⟩ := Submodule.mem_sup.1 hz1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    have hd : c • y + h - c • G.xOf y ∈ G.R ⊓ G.H := by
      refine Submodule.mem_inf.2 ⟨G.R.sub_mem hzR (G.R.smul_mem c (G.xOf_mem y)), ?_⟩
      have : c • y + h - c • G.xOf y = c • (y - G.xOf y) + h := by
        rw [smul_sub]; abel
      rw [this]
      exact G.H.add_mem (G.H.smul_mem c (G.sub_xOf_mem hy)) hh
    rw [G.R_inf, Submodule.mem_bot, sub_eq_zero] at hd
    exact hd.symm
  · refine Submodule.mem_inf.2 ⟨?_, G.xOf_mem y⟩
    have : G.xOf y = y - (y - G.xOf y) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self y))
      (Submodule.mem_sup_right (G.sub_xOf_mem hy))

/-! ## The target set `R \ (H_U + L')` -/

variable [Fintype V]

open Boolean
open Classical in
/-- The set `R_𝒞 \ (H_U + L')`, as a `Finset`. -/
def Xset : Finset V :=
  Finset.univ.filter fun x => x ∈ G.R ∧ x ∉ G.L' ⊔ G.H

theorem mem_Xset {x : V} : x ∈ G.Xset ↔ x ∈ G.R ∧ x ∉ G.L' ⊔ G.H := by
  unfold Xset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **`x ∈ R_𝒞 \ (H_U + L')`** (first half of Claim 3.3). -/
theorem xOf_mem_Xset {y : V} (hy : y ∈ G.Y) : G.xOf y ∈ G.Xset :=
  G.mem_Xset.2 ⟨G.xOf_mem y, G.xOf_not_mem hy⟩

/-! ## The fibres of `xOf` -/

/-- The fibre of `xOf` over `x̃ ∈ R \ (H_U + L')` is the coset `x̃ + H_U`. -/
theorem mem_fiber_iff {x : V} (hx : x ∈ G.Xset) {y : V} :
    (y ∈ G.Y ∧ G.xOf y = x) ↔ y - x ∈ G.H := by
  obtain ⟨hxR, hxL'⟩ := G.mem_Xset.1 hx
  constructor
  · rintro ⟨hy, rfl⟩
    exact G.sub_xOf_mem (G.sup_eq ▸ (G.mem_Y.1 hy).1)
  · intro h
    refine ⟨G.mem_Y.2 ⟨?_, fun hy => hxL' ?_⟩, G.xOf_eq hxR h⟩
    · rw [G.sup_eq]
      have : y = x + (y - x) := by abel
      rw [this]
      exact Submodule.add_mem_sup hxR h
    · have : x = y - (y - x) := by abel
      rw [this]
      exact Submodule.sub_mem _ hy (Submodule.mem_sup_right h)

/-- **The paper's form of the fibre**: `{y ∈ Y : xOf y = x̃} = span{x̃, H_U} \ H_U`. -/
theorem mem_fiber_iff_span {x : V} (hx : x ∈ G.Xset) {y : V} :
    (y ∈ G.Y ∧ G.xOf y = x) ↔ y ∈ (F2 ∙ x) ⊔ G.H ∧ y ∉ G.H := by
  rw [G.mem_fiber_iff hx]
  obtain ⟨_, hxL'⟩ := G.mem_Xset.1 hx
  have hxH : x ∉ G.H := fun h => hxL' (Submodule.mem_sup_right h)
  constructor
  · intro h
    refine ⟨?_, fun hy => hxH ?_⟩
    · have : y = x + (y - x) := by abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self x) h
    · have : x = y - (y - x) := by abel
      rw [this]
      exact G.H.sub_mem hy h
  · rintro ⟨hy, hyH⟩
    obtain ⟨a, ha, h, hh, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rcases (show ∀ c : F2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · exact absurd (by simpa using hh) hyH
    · simpa using hh

/-- **Every fibre has `2^{dim H_U}` elements** (second half of Claim 3.3). -/
theorem card_fiber [DecidableEq V] {x : V} (hx : x ∈ G.Xset) :
    (G.Y.filter fun y => G.xOf y = x).card = 2 ^ finrank F2 G.H := by
  classical
  have hfib : (G.Y.filter fun y => G.xOf y = x)
      = (Finset.univ.filter (· ∈ G.H)).image (· + x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    rw [G.mem_fiber_iff hx]
    constructor
    · intro h
      exact ⟨y - x, h, sub_add_cancel y x⟩
    · rintro ⟨h, hh, rfl⟩
      simpa using hh
  rw [hfib, Finset.card_image_of_injective _ (add_left_injective x),
    card_univ_filter_mem_submodule]

/-! ## Counting -/

variable [Module.Finite F2 V]

omit [Fintype V] in
theorem finrank_R : finrank F2 G.R = finrank F2 G.L := by
  have h := congrArg (fun S : Submodule F2 V => finrank F2 S) G.sup_eq
  rw [finrank_sup_eq_add_of_inf_eq_bot G.L_inf, finrank_sup_eq_add_of_inf_eq_bot G.R_inf] at h
  omega

omit [Module.Finite F2 V] in
/-- `|Y| = |R \ (H_U + L')| · 2^{dim H_U}`, by the fibres. -/
theorem card_Y_eq_mul : G.Y.card = G.Xset.card * 2 ^ finrank F2 G.H := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := G.xOf) (t := G.Xset)
    (fun y hy => G.xOf_mem_Xset hy)]
  rw [Finset.sum_congr rfl (fun x hx => G.card_fiber hx), Finset.sum_const, smul_eq_mul]

/-- `|Y| = 2^{dim L' + dim H_U}`. -/
theorem card_Y (hcodim : finrank F2 G.L = finrank F2 G.L' + 1) :
    G.Y.card = 2 ^ (finrank F2 G.L' + finrank F2 G.H) := by
  classical
  have hY : G.Y = (Finset.univ.filter (· ∈ G.L ⊔ G.H)) \ (Finset.univ.filter (· ∈ G.L' ⊔ G.H)) := by
    ext y
    rw [G.mem_Y]
    simp
  have hsub : (Finset.univ.filter (· ∈ G.L' ⊔ G.H)) ⊆ (Finset.univ.filter (· ∈ G.L ⊔ G.H)) := by
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => sup_le_sup_right G.nested _ h
  rw [hY, Finset.card_sdiff_of_subset hsub, card_univ_filter_mem_submodule, card_univ_filter_mem_submodule,
    finrank_sup_eq_add_of_inf_eq_bot G.L_inf, finrank_sup_eq_add_of_inf_eq_bot G.L'_inf, hcodim,
    show finrank F2 G.L' + 1 + finrank F2 G.H = (finrank F2 G.L' + finrank F2 G.H) + 1 by ring,
    pow_succ]
  omega

/-- **`|R \ (H_U + L')| = 2^{dim L'}`**, i.e. half of `|R|`. -/
theorem card_Xset (hcodim : finrank F2 G.L = finrank F2 G.L' + 1) :
    G.Xset.card = 2 ^ finrank F2 G.L' := by
  have h := G.card_Y_eq_mul
  rw [G.card_Y hcodim, pow_add] at h
  exact (Nat.eq_of_mul_eq_mul_right (by positivity) h).symm

/-- `|R \ {0}| = 2^{dim R} - 1`. -/
theorem natCard_ne_zero : Nat.card {v : G.R // v ≠ 0} = 2 ^ finrank F2 G.R - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F2), Nat.card_eq_fintype_card,
    ZMod.card]

omit [Module.Finite F2 V] in
/-- **Claim 3.3, as an expectation.**  For uniform `y ∈ Y`, `xOf y` is uniform on
`R \ (H_U + L')`: averaging `f ∘ xOf` over `Y` is averaging `f` over `R \ (H_U + L')`. -/
theorem sum_Y_div_card (f : V → ℝ) :
    (∑ y ∈ G.Y, f (G.xOf y)) / G.Y.card = (∑ x ∈ G.Xset, f x) / G.Xset.card := by
  classical
  have hsum : ∑ y ∈ G.Y, f (G.xOf y) = (2 : ℝ) ^ finrank F2 G.H * ∑ x ∈ G.Xset, f x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.xOf) (t := G.Xset)
      (fun y hy => G.xOf_mem_Xset hy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.1 hy).2]), Finset.sum_const,
      G.card_fiber hx, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum, G.card_Y_eq_mul, Nat.cast_mul, mul_comm (G.Xset.card : ℝ)]
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

end SplitGeom

/-! ## On the edges of the split game -/

section Edge

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ} {hthin : inst.PairwiseThin}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-- On a folded edge, `|R_𝒞 \ (H_U + L')| = 2^{ℓ-1}`. -/
theorem card_Xset_edge (edge : FoldedEdge hthin k ell) (hell1 : 1 ≤ ell) :
    (edgeGeom edge).Xset.card = 2 ^ (ell - 1) := by
  rw [(edgeGeom edge).card_Xset (edgeGeom_codim edge hell1)]
  change 2 ^ finrank F2 edge.right.L = _
  rw [edge.right.finrank_L]

/-- `|R_𝒞 \ {0}| = 2^ℓ - 1`. -/
theorem natCard_repSpace_ne_zero (c : FoldedVertex hthin k ell) :
    Nat.card {v : c.repSpace // v ≠ 0} = 2 ^ ell - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F2), Nat.card_eq_fintype_card,
    ZMod.card, FoldedVertex.finrank_repSpace]

end Edge

end Hardness.BhangaleKhot
