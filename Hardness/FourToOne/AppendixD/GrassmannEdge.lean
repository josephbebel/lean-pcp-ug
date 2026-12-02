import Hardness.FourToOne.Prelim.BilinearForms

/-!
# Regularity of the Grassmann graph on a zoom window

Theorem 3.2 and Theorem 3.3 of TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with
Perfect Completeness", Appendix D) both need one purely combinatorial fact about the Grassmann graph
`𝒢(𝔽₂^n, ℓ)` that the paper uses without comment: **its first-coordinate edge marginal is the
uniform distribution on vertices**.  Equivalently, the graph is regular.

The degree is computed here by a double count rather than by a transitivity argument.  For a
vertex `L` of the window `{L' ≤ B | dim L' = ℓ}`, a neighbour `L'` is determined by the pair
`(H, L')` with `H = L ⊓ L'`; conversely every hyperplane `H` of `L` and every `ℓ`-space
`L' ≠ L` above `H` inside `B` gives a neighbour.  So

`deg(L) = [ℓ, ℓ-1]₂ · ([dim B - (ℓ-1), 1]₂ - 1)`,

which does not mention `L` (`card_sliceFinset_filter_adjacent`).  Both factors are counts of
`sliceFinset`, the interval of subspaces of a given dimension from
`Hardness.FourToOne.Prelim.BilinearForms`.

The last section fibres the edge set over the `(ℓ+1)`-spaces of the window: an ordered edge is an
`(ℓ+1)`-space together with an ordered pair of distinct hyperplanes of it
(`sliceEdge_eq_biUnion`).
-/

namespace Hardness.FourToOne

open scoped BigOperators
open Module Grassmann.NonExpanding

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section EdgeRegularity

variable {B : Submodule (ZMod 2) (F2Vec ι)}

omit [DecidableEq ι] in
/-- Two distinct `ℓ`-spaces meet in dimension at most `ℓ - 1`. -/
theorem finrank_inf_lt_of_ne {L L' : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (hL : finrank (ZMod 2) L = ell) (hL' : finrank (ZMod 2) L' = ell) (hne : L ≠ L') :
    finrank (ZMod 2) ↥(L ⊓ L') < ell := by
  rcases lt_or_eq_of_le (Submodule.finrank_mono (inf_le_left : L ⊓ L' ≤ L)) with h | h
  · omega
  · exfalso
    have hEq : L ⊓ L' = L := Submodule.eq_of_le_of_finrank_eq inf_le_left h
    have hLL' : L ≤ L' := hEq ▸ inf_le_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hLL' (by rw [hL, hL']))

omit [DecidableEq ι] in
/-- If `H ≤ L`, `H ≤ L'` with `dim H = ℓ - 1` and `L ≠ L'` are both `ℓ`-dimensional, then
`H = L ⊓ L'`. -/
theorem eq_inf_of_le_of_ne {H L L' : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ} (hell : 1 ≤ ell)
    (hH : finrank (ZMod 2) H = ell - 1) (hHL : H ≤ L) (hHL' : H ≤ L')
    (hL : finrank (ZMod 2) L = ell) (hL' : finrank (ZMod 2) L' = ell) (hne : L ≠ L') :
    H = L ⊓ L' := by
  have hlt := finrank_inf_lt_of_ne hL hL' hne
  have hle : H ≤ L ⊓ L' := le_inf hHL hHL'
  exact Submodule.eq_of_le_of_finrank_eq hle (by
    have := Submodule.finrank_mono hle
    omega)

open scoped Classical in
/-- **The neighbourhood of `L` in the window `{L' ≤ B | dim L' = ℓ}`, as a disjoint union.**
A neighbour `L'` is exactly an `ℓ`-space of `B` other than `L` containing one of the `ℓ-1`
dimensional subspaces of `L`. -/
theorem sliceFinset_filter_adjacent_eq_biUnion (L : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ)
    (hell : 1 ≤ ell) (hLB : L ≤ B) (hL : finrank (ZMod 2) L = ell) :
    ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) B ell).filter
        fun L' => finrank (ZMod 2) ↥(L ⊓ L') = ell - 1)
      = (sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) L (ell - 1)).biUnion
          fun H => (sliceFinset H B ell).erase L := by
  classical
  ext L'
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, mem_sliceFinset]
  constructor
  · rintro ⟨⟨-, hL'B, hL'dim⟩, hinf⟩
    have hne : L' ≠ L := by
      rintro rfl
      rw [inf_idem, hL'dim] at hinf
      omega
    exact ⟨L ⊓ L', ⟨bot_le, inf_le_left, hinf⟩,
      hne, ⟨inf_le_right, hL'B, hL'dim⟩⟩
  · rintro ⟨H, ⟨-, hHL, hHdim⟩, hne, hHL', hL'B, hL'dim⟩
    refine ⟨⟨bot_le, hL'B, hL'dim⟩, ?_⟩
    have := eq_inf_of_le_of_ne hell hHdim hHL hHL' hL hL'dim (Ne.symm hne)
    rw [← this, hHdim]

open scoped Classical in
/-- **The Grassmann graph on a zoom window is regular**, with the degree computed explicitly.
The right-hand side does not mention `L`, which is the only thing the marginal argument of
Theorem 3.3 needs. -/
theorem card_sliceFinset_filter_adjacent (L : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ)
    (hell : 1 ≤ ell) (hLB : L ≤ B) (hL : finrank (ZMod 2) L = ell) :
    ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) B ell).filter
        fun L' => finrank (ZMod 2) ↥(L ⊓ L') = ell - 1).card
      = gauss2 ell (ell - 1) * (gauss2 (finrank (ZMod 2) B - (ell - 1)) 1 - 1) := by
  classical
  rw [sliceFinset_filter_adjacent_eq_biUnion L ell hell hLB hL]
  rw [Finset.card_biUnion]
  · have hcard : ∀ H ∈ sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) L (ell - 1),
        ((sliceFinset H B ell).erase L).card
          = gauss2 (finrank (ZMod 2) B - (ell - 1)) 1 - 1 := by
      intro H hH
      obtain ⟨-, hHL, hHdim⟩ := mem_sliceFinset.1 hH
      have hLmem : L ∈ sliceFinset H B ell := mem_sliceFinset.2 ⟨hHL, hLB, hL⟩
      rw [Finset.card_erase_of_mem hLmem,
        card_sliceFinset_eq_gauss2 (hHL.trans hLB) (by omega), hHdim]
      congr 2
      omega
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      card_sliceFinset_eq_gauss2 (bot_le : (⊥ : Submodule (ZMod 2) (F2Vec ι)) ≤ L) (by simp)]
    simp [hL]
  · intro H₁ h₁ H₂ h₂ hne
    obtain ⟨-, hH₁L, hH₁dim⟩ := mem_sliceFinset.1 h₁
    obtain ⟨-, hH₂L, hH₂dim⟩ := mem_sliceFinset.1 h₂
    refine Finset.disjoint_left.2 ?_
    intro L' hL'₁ hL'₂
    rw [Finset.mem_erase, mem_sliceFinset] at hL'₁ hL'₂
    obtain ⟨hL'ne, hH₁L', hL'B, hL'dim⟩ := hL'₁
    obtain ⟨-, hH₂L', -, -⟩ := hL'₂
    exact hne (((eq_inf_of_le_of_ne hell hH₁dim hH₁L hH₁L' hL hL'dim (Ne.symm hL'ne)).trans
      (eq_inf_of_le_of_ne hell hH₂dim hH₂L hH₂L' hL hL'dim (Ne.symm hL'ne)).symm))

omit [Fintype ι] [DecidableEq ι] in
/-- The degree is positive as soon as the window has an `ℓ`-space to spare, i.e. as soon as
`ℓ < dim B`.  (With `ℓ = dim B` the window is a single vertex and the graph has no edges.) -/
theorem card_sliceFinset_filter_adjacent_pos (ell : ℕ)
    (hell : 1 ≤ ell) (hlt : ell < finrank (ZMod 2) B) :
    0 < gauss2 ell (ell - 1) * (gauss2 (finrank (ZMod 2) B - (ell - 1)) 1 - 1) := by
  have h₁ : 0 < gauss2 ell (ell - 1) := gauss2_pos (by omega)
  have h₂ : gauss2 (finrank (ZMod 2) B - (ell - 1)) 1 + 1
      = 2 ^ (finrank (ZMod 2) B - (ell - 1)) := gauss2_one_add_one _
  have h₃ : 2 ^ 2 ≤ 2 ^ (finrank (ZMod 2) B - (ell - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ≤ gauss2 (finrank (ZMod 2) B - (ell - 1)) 1 := by omega
  exact Nat.mul_pos h₁ (by omega)

end EdgeRegularity

/-! ## The edge set fibred over the spans

Step 3 of Lemma 5.15 of TR26-179 needs the other direction of the same picture: an ordered edge
`(U₁, U₂)` of `Gr(𝔽₂^S, ℓ)` is the same thing as an `(ℓ+1)`-space `W = U₁ ⊔ U₂` of the window
together with an ordered pair of *distinct* hyperplanes of `W`.  So the map `(U₁,U₂) ↦ U₁ ⊔ U₂`
fibres the edge set over `Gr(𝔽₂^S, ℓ+1)` with constant fibres, which is exactly the statement
"a uniform `W` together with a uniform ordered pair of distinct `U₁, U₂ ∈ Gr(W, ℓ)` is a uniform
edge". -/

section EdgeFibration

variable {B : Submodule (ZMod 2) (F2Vec ι)}

omit [DecidableEq ι] in
/-- Rank-nullity: two `ℓ`-spaces meeting in dimension `ℓ-1` span an `(ℓ+1)`-space. -/
theorem finrank_sup_of_finrank_inf {L L' : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (hell : 1 ≤ ell) (hL : finrank (ZMod 2) L = ell) (hL' : finrank (ZMod 2) L' = ell)
    (hinf : finrank (ZMod 2) ↥(L ⊓ L') = ell - 1) :
    finrank (ZMod 2) ↥(L ⊔ L') = ell + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L L'
  omega

omit [DecidableEq ι] in
/-- Two *distinct* `ℓ`-spaces inside a common `(ℓ+1)`-space span it and meet in dimension `ℓ-1`.
This is the converse of `finrank_sup_of_finrank_inf`, and the reason the fibres of
`(U₁,U₂) ↦ U₁ ⊔ U₂` are exactly the ordered pairs of distinct hyperplanes. -/
theorem sup_eq_and_finrank_inf_of_le_of_ne {L L' W : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (hL : finrank (ZMod 2) L = ell) (hL' : finrank (ZMod 2) L' = ell) (hne : L ≠ L')
    (hLW : L ≤ W) (hL'W : L' ≤ W) (hW : finrank (ZMod 2) W = ell + 1) :
    L ⊔ L' = W ∧ finrank (ZMod 2) ↥(L ⊓ L') = ell - 1 := by
  have hsupW : L ⊔ L' ≤ W := sup_le hLW hL'W
  have hmono : finrank (ZMod 2) ↥(L ⊔ L') ≤ ell + 1 := by
    have := Submodule.finrank_mono hsupW
    omega
  have hge : ell ≤ finrank (ZMod 2) ↥(L ⊔ L') := by
    have := Submodule.finrank_mono (le_sup_left : L ≤ L ⊔ L')
    omega
  have hne' : finrank (ZMod 2) ↥(L ⊔ L') ≠ ell := by
    intro hEq
    have hLsup : L = L ⊔ L' :=
      Submodule.eq_of_le_of_finrank_eq (le_sup_left : L ≤ L ⊔ L') (by rw [hEq, hL])
    have hle : L' ≤ L := by rw [hLsup]; exact le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hL, hL'])).symm
  have hsup : finrank (ZMod 2) ↥(L ⊔ L') = ell + 1 := by omega
  refine ⟨Submodule.eq_of_le_of_finrank_eq hsupW (by rw [hsup, hW]), ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq L L'
  omega

open scoped Classical in
/-- **The edge set of the Grassmann graph on the window `B`, fibred over the `(ℓ+1)`-spaces.**
An ordered edge is an `(ℓ+1)`-space `W ≤ B` together with an ordered pair of distinct
`ℓ`-dimensional subspaces of `W`. -/
theorem sliceEdge_eq_biUnion (B : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) (hell : 1 ≤ ell) :
    ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) B ell ×ˢ
        sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) B ell).filter
          fun p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι) =>
            finrank (ZMod 2) ↥(p.1 ⊓ p.2) = ell - 1)
      = (sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) B (ell + 1)).biUnion
          fun W => ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell ×ˢ
            sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W ell).filter fun p => p.1 ≠ p.2) := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, mem_sliceFinset]
  constructor
  · rintro ⟨⟨⟨-, h1B, h1d⟩, ⟨-, h2B, h2d⟩⟩, hinf⟩
    have hne : p.1 ≠ p.2 := by
      rintro h
      rw [h, inf_idem, h2d] at hinf
      omega
    exact ⟨p.1 ⊔ p.2, ⟨bot_le, sup_le h1B h2B, finrank_sup_of_finrank_inf hell h1d h2d hinf⟩,
      ⟨⟨bot_le, le_sup_left, h1d⟩, ⟨bot_le, le_sup_right, h2d⟩⟩, hne⟩
  · rintro ⟨W, ⟨-, hWB, hWd⟩, ⟨⟨-, h1W, h1d⟩, ⟨-, h2W, h2d⟩⟩, hne⟩
    exact ⟨⟨⟨bot_le, h1W.trans hWB, h1d⟩, ⟨bot_le, h2W.trans hWB, h2d⟩⟩,
      (sup_eq_and_finrank_inf_of_le_of_ne h1d h2d hne h1W h2W hWd).2⟩

open scoped Classical in
/-- The fibres of `sliceEdge_eq_biUnion` are pairwise disjoint, because `W` is recovered from a
pair as `U₁ ⊔ U₂`. -/
theorem sliceEdge_fibre_disjoint (ell : ℕ) {W₁ W₂ : Submodule (ZMod 2) (F2Vec ι)}
    (h₁ : finrank (ZMod 2) W₁ = ell + 1) (h₂ : finrank (ZMod 2) W₂ = ell + 1) (hne : W₁ ≠ W₂) :
    Disjoint
      ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W₁ ell ×ˢ
        sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W₁ ell).filter fun p => p.1 ≠ p.2)
      ((sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W₂ ell ×ˢ
        sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec ι)) W₂ ell).filter fun p => p.1 ≠ p.2) := by
  classical
  refine Finset.disjoint_left.2 ?_
  intro p hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_product, mem_sliceFinset] at hp₁ hp₂
  obtain ⟨⟨⟨-, h1W₁, h1d⟩, ⟨-, h2W₁, h2d⟩⟩, hpne⟩ := hp₁
  obtain ⟨⟨⟨-, h1W₂, -⟩, ⟨-, h2W₂, -⟩⟩, -⟩ := hp₂
  exact hne (((sup_eq_and_finrank_inf_of_le_of_ne h1d h2d hpne h1W₁ h2W₁ h₁).1).symm.trans
    (sup_eq_and_finrank_inf_of_le_of_ne h1d h2d hpne h1W₂ h2W₂ h₂).1)

end EdgeFibration

end

end Hardness.FourToOne
