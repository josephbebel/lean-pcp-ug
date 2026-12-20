import Grassmann.MZ.Basic
import Hardness.FourToOne.Prelim.BilinearForms

/-!
# The column-space fibration `𝔽₂^{n×ℓ} → Gr(𝔽₂^n, ℓ)`

Appendix D of TR26-179 (Fei, Minzer and Wang, "On the Hardness of 4-to-1 Games with Perfect
Completeness") transfers a Grassmann collection `𝓛 ⊆ Gr(𝔽₂^n, ℓ)` to the bilinear scheme through
`Grassmann.MZ.colIndicator ℓ 𝓛 : X ↦ 1[rank X = ℓ ∧ col X ∈ 𝓛]` (Definition D.2's `F`).  Every
probability statement about that transfer rests on one fact:

> the map `X ↦ col X = range X.mulVecLin` has **constant fibres** over `Gr(𝔽₂^n, ℓ)`, of size
> `|GL_ℓ(𝔽₂)| = ∏_{k<ℓ}(2^ℓ - 2^k)`.

That is `Grassmann.MZ.card_spanningTuples` read through the bijection `X ↦ X.col` between
`𝔽₂^{n×ℓ}` and `ℓ`-tuples of vectors of `𝔽₂^n`: `col X = span (range X.col)`
(`Matrix.range_mulVecLin`), so the `X` with `col X = L` are exactly the spanning `ℓ`-tuples of
`L`, and there are `∏_{k<ℓ}(2^ℓ - 2^k)` of those for any `L` of dimension `ℓ`.

Consequently the column space of a uniform *full-rank* `X` is a **uniform** Grassmann vertex, which
is the vertex half of the Appendix D sampling identity (`sum_colIndicator`,
`avgOn_colIndicator_eq`).
-/

noncomputable section

namespace Hardness.FourToOne

open Finset
open scoped Classical
open Grassmann.NonExpanding (gauss2 gauss2_pos)

/-! ## A general constant-fibre count -/

/-- A map whose fibre over every point of `s` has the same size `D` pulls `s` back to `D · |s|`
points. -/
theorem card_filter_mem_of_card_fibre {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (s : Finset β) (D : ℕ)
    (hD : ∀ b ∈ s, (Finset.univ.filter fun a => g a = b).card = D) :
    (Finset.univ.filter fun a => g a ∈ s).card = D * s.card := by
  classical
  have hmaps : Set.MapsTo g ↑(Finset.univ.filter fun a => g a ∈ s) ↑s := by
    intro a ha
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha
    exact ha.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ b ∈ s,
      ((Finset.univ.filter fun a => g a ∈ s).filter fun a => g a = b).card = D := by
    intro b hb
    rw [← hD b hb]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hb, h⟩⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## `|GL_ℓ(𝔽₂)|` -/

/-- `|GL_ℓ(𝔽₂)| = ∏_{k<ℓ}(2^ℓ - 2^k)`: the number of ordered bases of an `ℓ`-dimensional
`𝔽₂`-space, hence the size of every column fibre. -/
def glCard (ell : ℕ) : ℕ := ∏ k : Fin ell, (2 ^ ell - 2 ^ (k : ℕ))

theorem glCard_pos (ell : ℕ) : 0 < glCard ell := by
  refine Finset.prod_pos fun k _ => ?_
  have : (2 : ℕ) ^ (k : ℕ) < 2 ^ ell := Nat.pow_lt_pow_right (by norm_num) k.2
  omega

/-! ## `Gr(𝔽₂^n, ℓ)` in the `Fin n` model -/

/-- The `ℓ`-dimensional subspaces of `𝔽₂^{Fin n}`. -/
def grFin (n ell : ℕ) : Finset (Submodule (ZMod 2) (F2Vec (Fin n))) :=
  Finset.univ.filter fun L => Module.finrank (ZMod 2) L = ell

theorem mem_grFin {n ell : ℕ} {L : Submodule (ZMod 2) (F2Vec (Fin n))} :
    L ∈ grFin n ell ↔ Module.finrank (ZMod 2) L = ell := by
  classical
  rw [grFin, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem finrank_top_fin (n : ℕ) :
    Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (F2Vec (Fin n))) = n := by
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem grFin_eq_sliceFinset (n ell : ℕ) :
    grFin n ell = sliceFinset (⊥ : Submodule (ZMod 2) (F2Vec (Fin n))) ⊤ ell := by
  ext L
  rw [mem_grFin, mem_sliceFinset]
  exact ⟨fun h => ⟨bot_le, le_top, h⟩, fun h => h.2.2⟩

theorem card_grFin (n ell : ℕ) : (grFin n ell).card = gauss2 n ell := by
  rw [grFin_eq_sliceFinset,
    card_sliceFinset_eq_gauss2 (bot_le : (⊥ : Submodule (ZMod 2) (F2Vec (Fin n))) ≤ ⊤) (by simp),
    finrank_top_fin]
  simp

theorem card_grFin_pos {n ell : ℕ} (hn : ell ≤ n) : 0 < (grFin n ell).card := by
  rw [card_grFin]
  exact gauss2_pos hn

/-! ## The column fibre -/

/-- **The column fibre is constant.**  For every `ℓ`-dimensional `L ⊆ 𝔽₂^n` there are exactly
`|GL_ℓ(𝔽₂)|` matrices `X ∈ 𝔽₂^{n×ℓ}` with column space exactly `L`. -/
theorem card_colFibre {n ell : ℕ} (L : Submodule (ZMod 2) (F2Vec (Fin n)))
    (hL : Module.finrank (ZMod 2) L = ell) :
    (Finset.univ.filter fun X : Grassmann.EKL.Bil (ZMod 2) n ell =>
        LinearMap.range X.mulVecLin = L).card = glCard ell := by
  classical
  have hcs := Grassmann.MZ.card_spanningTuples (K := ZMod 2) (U := F2Vec (Fin n)) L hL
  have hcard2 : Fintype.card (ZMod 2) = 2 := by simp
  rw [hcard2] at hcs
  have e : {X : Grassmann.EKL.Bil (ZMod 2) n ell // LinearMap.range X.mulVecLin = L} ≃
      {y : Fin ell → F2Vec (Fin n) // Submodule.span (ZMod 2) (Set.range y) = L} :=
    { toFun := fun X => ⟨X.1.col, by rw [← Matrix.range_mulVecLin]; exact X.2⟩
      invFun := fun y => ⟨Matrix.of fun i j => y.1 j i, by
        rw [Matrix.range_mulVecLin]; exact y.2⟩
      left_inv := fun X => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl }
  calc (Finset.univ.filter fun X : Grassmann.EKL.Bil (ZMod 2) n ell =>
          LinearMap.range X.mulVecLin = L).card
      = Nat.card {X : Grassmann.EKL.Bil (ZMod 2) n ell // LinearMap.range X.mulVecLin = L} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card {y : Fin ell → F2Vec (Fin n) // Submodule.span (ZMod 2) (Set.range y) = L} :=
        Nat.card_congr e
    _ = glCard ell := hcs

/-- Pulling a set of Grassmann vertices back along `X ↦ col X` multiplies its size by
`|GL_ℓ(𝔽₂)|`. -/
theorem card_filter_col_mem {n ell : ℕ} (s : Finset (Submodule (ZMod 2) (F2Vec (Fin n))))
    (hs : s ⊆ grFin n ell) :
    (Finset.univ.filter fun X : Grassmann.EKL.Bil (ZMod 2) n ell =>
        LinearMap.range X.mulVecLin ∈ s).card = glCard ell * s.card :=
  card_filter_mem_of_card_fibre _ s (glCard ell)
    (fun L hL => card_colFibre L (mem_grFin.1 (hs hL)))

/-! ## The vertex half of the Appendix D sampling identity -/

/-- The column indicator summed over `𝔽₂^{n×ℓ}` counts the Grassmann vertices in `𝓛`, each with
multiplicity `|GL_ℓ(𝔽₂)|`.

There is no hypothesis on `𝓛`: only its `ℓ`-dimensional members contribute, because
`Grassmann.MZ.colIndicator` requires `rank X = ℓ`. -/
theorem sum_colIndicator {n ell : ℕ} (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    ∑ X : Grassmann.EKL.Bil (ZMod 2) n ell, Grassmann.MZ.colIndicator ell 𝓛 X
      = (glCard ell : ℝ) * (((grFin n ell).filter fun L => L ∈ 𝓛).card : ℝ) := by
  classical
  set s : Finset (Submodule (ZMod 2) (F2Vec (Fin n))) :=
    (grFin n ell).filter fun L => L ∈ 𝓛 with hs
  have hpt : ∀ X : Grassmann.EKL.Bil (ZMod 2) n ell,
      Grassmann.MZ.colIndicator ell 𝓛 X = if LinearMap.range X.mulVecLin ∈ s then (1 : ℝ) else 0 := by
    intro X
    unfold Grassmann.MZ.colIndicator
    refine if_congr ?_ rfl rfl
    rw [hs, Finset.mem_filter, mem_grFin, Matrix.finrank_range_mulVecLin]
  rw [Finset.sum_congr rfl (fun X _ => hpt X), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one,
    card_filter_col_mem s (Finset.filter_subset _ _)]
  push_cast
  ring

/-- `𝔼_X[1[rank X = ℓ ∧ col X ∈ 𝓛]]` as an explicit ratio. -/
theorem avgOn_colIndicator_eq {n ell : ℕ} (𝓛 : Set (Submodule (ZMod 2) (F2Vec (Fin n)))) :
    Grassmann.EKL.avgOn Finset.univ (Grassmann.MZ.colIndicator ell 𝓛)
      = (glCard ell : ℝ) * (((grFin n ell).filter fun L => L ∈ 𝓛).card : ℝ)
          / (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) := by
  rw [Grassmann.EKL.avgOn, sum_colIndicator, Finset.card_univ]

/-- The `𝓛 = univ` case: `ℙ_X[rank X = ℓ] = |GL_ℓ(𝔽₂)| · |Gr(𝔽₂^n, ℓ)| / |𝔽₂^{n×ℓ}|`. -/
theorem avgOn_colIndicator_univ {n ell : ℕ} :
    Grassmann.EKL.avgOn Finset.univ
        (Grassmann.MZ.colIndicator ell (Set.univ : Set (Submodule (ZMod 2) (F2Vec (Fin n)))))
      = (glCard ell : ℝ) * ((grFin n ell).card : ℝ)
          / (Fintype.card (Grassmann.EKL.Bil (ZMod 2) n ell) : ℝ) := by
  rw [avgOn_colIndicator_eq]
  simp only [Set.mem_univ, Finset.filter_true]

end Hardness.FourToOne

end
