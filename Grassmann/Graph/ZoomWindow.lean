import Grassmann.Graph.QuotientCorrespondence

/-!
# Zoom windows in the Grassmann graph

Section 2.3 of Dinur, Khot, Kindler, Minzer and Safra, *Towards a proof of the 2-to-1 Games
Conjecture?* (DKKMS).  The paper's zoom window is

```
Zoom[Q,W] = { L ∈ Gr(X,ℓ) | Q ⊆ L ⊆ W } ,
```

which is `Grassmann.grSlice`; this file gives it the paper's name (`zoom`) and proves the two
facts the conditional probabilities on a zoom window need: the window is nonempty under the
expected dimension constraints (`zoom_nonempty`), and its size is the number of
`(ℓ-q)`-dimensional subspaces of `W/Q` in the quotient `X/Q` (`card_zoom`).
-/

noncomputable section

namespace Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Submodules of prescribed dimension -/

/-- Every dimension up to the ambient one is realized by some subspace, spanned by an initial
segment of a basis. -/
theorem exists_finrank_eq {M : Type*} [AddCommGroup M] [Module F2 M] [Module.Finite F2 M]
    {m : ℕ} (hm : m ≤ Module.finrank F2 M) :
    ∃ N : Submodule F2 M, Module.finrank F2 N = m := by
  classical
  let b := Module.finBasis F2 M
  have hinj : Function.Injective (fun i : Fin m => Fin.castLE hm i) := by
    intro i j hij
    simpa [Fin.ext_iff] using hij
  have hli : LinearIndependent F2 (fun i : Fin m => b (Fin.castLE hm i)) :=
    b.linearIndependent.comp _ hinj
  refine ⟨Submodule.span F2 (Set.range fun i : Fin m => b (Fin.castLE hm i)), ?_⟩
  rw [finrank_span_eq_card hli]
  simp

variable [Finite V] [Module.Finite F2 V]

/-! ## Zoom windows -/

variable {ell : ℕ}

/-- `Zoom[Q,W]`, the `ℓ`-dimensional subspaces caught between a zoom-in `Q` and a zoom-out
`W`.  This is `Grassmann.grSlice` under the paper's name. -/
def zoom (ell : ℕ) (Q W : Submodule F2 V) : Finset (GrVertex ell V) :=
  grSlice ell Q W

omit [Module.Finite F2 V] in
@[simp] theorem zoom_eq_grSlice (ell : ℕ) (Q W : Submodule F2 V) :
    zoom ell Q W = grSlice ell Q W :=
  rfl

omit [Module.Finite F2 V] in
theorem mem_zoom {Q W : Submodule F2 V} {L : GrVertex ell V} :
    L ∈ zoom ell Q W ↔ Q ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ W := by
  show L ∈ grSlice ell Q W ↔ _
  exact mem_grSlice

omit [Module.Finite F2 V] in
/-- The `ℓ`-dimensional subspaces containing `Q`, i.e. `Zoom[Q,X]`. -/
theorem mem_zoom_top {Q : Submodule F2 V} {L : GrVertex ell V} :
    L ∈ zoom ell Q (⊤ : Submodule F2 V) ↔ Q ≤ (L : Submodule F2 V) := by
  rw [mem_zoom]
  simp

/-- A zoom window is nonempty as soon as its dimension constraints are consistent: this is the
statement that a subspace of `W` of dimension `ℓ` containing `Q` exists. -/
theorem zoom_nonempty {Q W : Submodule F2 V} (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q ≤ ell) (hW : ell ≤ Module.finrank F2 W) :
    (zoom ell Q W).Nonempty := by
  classical
  set q := Module.finrank F2 Q with hq
  -- pass to the quotient `W/Q`, where we only need *some* subspace of dimension `ℓ - q`
  have hcomap : Submodule.comap Q.mkQ (Submodule.map Q.mkQ W) = W := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 hQW]
  have hrank : Module.finrank F2 (Submodule.map Q.mkQ W) + q = Module.finrank F2 W := by
    have := Grassmann.Counting.finrank_comap_mkQ Q (Submodule.map Q.mkQ W)
    rw [hcomap] at this
    omega
  have hle : ell - q ≤ Module.finrank F2 (Submodule.map Q.mkQ W) := by omega
  obtain ⟨N, hN⟩ := exists_finrank_eq (M := (Submodule.map Q.mkQ W : Submodule F2 (V ⧸ Q)))
    (m := ell - q) hle
  set K : Submodule F2 (V ⧸ Q) := N.map (Submodule.map Q.mkQ W).subtype with hK
  have hKrank : Module.finrank F2 K = ell - q := by
    rw [hK, Submodule.finrank_map_subtype_eq, hN]
  have hKle : K ≤ Submodule.map Q.mkQ W := by
    rw [hK]
    exact Submodule.map_subtype_le _ _
  have hLrank : Module.finrank F2 (Submodule.comap Q.mkQ K) = ell := by
    rw [Grassmann.Counting.finrank_comap_mkQ, hKrank, ← hq]
    omega
  refine ⟨(⟨Submodule.comap Q.mkQ K, hLrank⟩ : GrVertex ell V),
    mem_zoom.2 ⟨Submodule.le_comap_mkQ Q _, ?_⟩⟩
  show Submodule.comap Q.mkQ K ≤ W
  rw [← map_mkQ_le_iff (L := Submodule.comap Q.mkQ K) hQW,
    Submodule.map_comap_eq_self (by simp)]
  exact hKle

/-- `Gr(X,ℓ)` is nonempty whenever `ℓ` does not exceed the ambient dimension. -/
theorem grVertex_nonempty (hell : ell ≤ Module.finrank F2 V) :
    Nonempty (GrVertex ell V) := by
  obtain ⟨L, _⟩ := zoom_nonempty (ell := ell) (Q := (⊥ : Submodule F2 V))
    (W := (⊤ : Submodule F2 V)) bot_le (by simp) (by simpa using hell)
  exact ⟨L⟩

/-- The subtype of `Gr(X,ℓ)` picked out by a zoom window. -/
abbrev ZoomType (ell : ℕ) (Q W : Submodule F2 V) : Type u :=
  {L : GrVertex ell V // Q ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ W}

/-- The equivalence between `ZoomType` and the subtype of members of `zoom`. -/
def zoomTypeEquiv (Q W : Submodule F2 V) :
    ZoomType ell Q W ≃ {L : GrVertex ell V // L ∈ zoom ell Q W} :=
  Equiv.subtypeEquivRight fun _ => mem_zoom.symm

variable {q : ℕ}

/-- **The zoom correspondence, cardinal form.**  `|Zoom[Q,W]|` is the number of
`(ℓ-q)`-dimensional subspaces of `X/Q` contained in `W/Q`. -/
theorem card_zoom (Q W : Submodule F2 V) (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell) :
    (zoom ell Q W).card =
      Nat.card {K : GrVertex (ell - q) (V ⧸ Q) //
        (K : Submodule F2 (V ⧸ Q)) ≤ Submodule.map Q.mkQ W} := by
  classical
  rw [Nat.card_congr (zoomQuotientEquiv Q W hQW hQ hq),
    Nat.card_congr (zoomTypeEquiv (ell := ell) Q W), Nat.card_eq_finsetCard]

end Grassmann
