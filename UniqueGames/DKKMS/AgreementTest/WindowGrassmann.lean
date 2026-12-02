import Grassmann.Graph.ZoomWindow
import UniqueGames.DKKMS.AgreementTest.Assignment

/-!
# A window is a Grassmannian in its own right

Step 3 of the soundness proof of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of
the 2-to-1 Games Conjecture?* (Lemma (Soundness), Section 5.2), applies
`qList_nonempty_and_small`, which is stated for an `Assignment ell V` on a type `V`, to the table
`A U`, which lives on the window `Zoom[⊥, X_U]`.  Connecting the two needs the identification

    `Gr(↥W, ℓ)  ≃  {L ∈ Gr(V, ℓ) : L ≤ W}` ,

which this file supplies.  It complements `Grassmann.grQuotientEquiv`, which identifies the
`ℓ`-spaces containing `Q` with subspaces of `V ⧸ Q`; here `Q = ⊥` and one restricts to `W`
instead of quotienting by `Q`.

The underlying order isomorphism is standard; the work here is the dimension bookkeeping, which
is `Submodule.finrank_map_subtype_eq` one way and `Submodule.comapSubtypeEquivOfLe` the other.

## Main definitions

* `windowGrEquiv` / `card_grVertex_window` — the identification and the count;
* `windowRestrict` — an ambient table restricted to the window, with `windowRestrict_apply`
  showing the two readings of a label agree;
* `windowPush_le_iff` / `windowZoomEquiv` — the correspondence respects containment, so the
  nested window `Zoom[Lp, W]` matches the `ℓ`-spaces of `↥W` above `Lp`;
* `avg_eq_avgOn_of_equiv` / `avgOn_eq_avgOn_of_equiv` — reindexing uniform averages along an
  equivalence.

The resulting identity

    `agr (windowRestrict F W) = agrOn F W`

is `UniqueGames.DKKMS.Soundness.agr_windowRestrict` (module
`UniqueGames.DKKMS.AgreementTest.AgrOn`, where `agrOn` is defined).  Its ingredients are all here:
the outer average is transported by `windowGrEquiv`, the inner two by `windowZoomEquiv`, and the
integrand matches by `windowRestrict_apply`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

/-- The image in `V` of an `ℓ`-dimensional subspace of `↥W`, as a member of the window
`Zoom[⊥, W]`. -/
def windowPush (W : Submodule F2 V) (K : GrVertex ell ↥W) : ZoomType ell (⊥ : Submodule F2 V) W :=
  ⟨⟨(K : Submodule F2 ↥W).map W.subtype, by
      rw [Submodule.finrank_map_subtype_eq]
      exact K.2⟩,
    bot_le, by
      intro x hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2⟩

/-- The preimage in `↥W` of a subspace of `V` contained in `W`. -/
def windowPull (W : Submodule F2 V) (L : ZoomType ell (⊥ : Submodule F2 V) W) :
    GrVertex ell ↥W :=
  ⟨Submodule.comap W.subtype (L.1 : Submodule F2 V), by
    have hle : (L.1 : Submodule F2 V) ≤ W := L.2.2
    have := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    rw [this]
    exact L.1.2⟩

/-- **A window is a Grassmannian.**  The `ℓ`-dimensional subspaces of `↥W` are exactly the
`ℓ`-dimensional subspaces of `V` lying inside `W`. -/
def windowGrEquiv (W : Submodule F2 V) :
    GrVertex ell ↥W ≃ ZoomType ell (⊥ : Submodule F2 V) W where
  toFun := windowPush W
  invFun := windowPull W
  left_inv K := by
    apply GrVertex.ext
    show Submodule.comap W.subtype ((K : Submodule F2 ↥W).map W.subtype) = (K : Submodule F2 ↥W)
    exact Submodule.comap_map_eq_of_injective W.injective_subtype _
  right_inv L := by
    apply Subtype.ext
    apply GrVertex.ext
    show Submodule.map W.subtype (Submodule.comap W.subtype (L.1 : Submodule F2 V))
      = (L.1 : Submodule F2 V)
    rw [Submodule.map_comap_eq_of_le]
    rw [Submodule.range_subtype]
    exact L.2.2

/-- The window correspondence, as an equivalence with the `Finset` form of the zoom. -/
def windowGrEquivZoom [Finite V] (W : Submodule F2 V) :
    GrVertex ell ↥W ≃ {L : GrVertex ell V // L ∈ zoom ell (⊥ : Submodule F2 V) W} :=
  (windowGrEquiv W).trans (zoomTypeEquiv _ _)

/-- **The window has as many `ℓ`-spaces as the zoom lists.** -/
theorem card_grVertex_window [Finite V] (W : Submodule F2 V) :
    Nat.card (GrVertex ell ↥W) = (zoom ell (⊥ : Submodule F2 V) W).card := by
  classical
  rw [Nat.card_congr (windowGrEquivZoom (ell := ell) W), Nat.card_eq_finsetCard]

/-! ## Transporting the labels

A table on the ambient space restricts to one on the window.  The label at `K : Gr(↥W, ℓ)` is the
label the ambient table gives to `K`'s image, read through the linear equivalence
`↥K ≃ ↥(K.map W.subtype)`.
-/

/-- The label of a window space, pulled back from the label of its image. -/
def windowFunPull (W : Submodule F2 V) (K : GrVertex ell ↥W)
    (f : VertexFun (windowPush W K).1) : VertexFun K :=
  f.comp (Submodule.equivSubtypeMap W (K : Submodule F2 ↥W)).toLinearMap

/-- **A table on `V` restricts to a table on the window `W`.** -/
def windowRestrict (F : Assignment ell V) (W : Submodule F2 V) : Assignment ell ↥W :=
  fun K => windowFunPull W K (F (windowPush W K).1)

@[simp] theorem windowFunPull_apply (W : Submodule F2 V) (K : GrVertex ell ↥W)
    (f : VertexFun (windowPush W K).1) (x : (K : Submodule F2 ↥W)) :
    windowFunPull W K f x = f (Submodule.equivSubtypeMap W (K : Submodule F2 ↥W) x) :=
  rfl

/-- **The restricted table agrees with the ambient one, pointwise.**  Reading a label on the
window and reading it on the image are the same computation, up to the identification of the two
underlying spaces. -/
theorem windowRestrict_apply (F : Assignment ell V) (W : Submodule F2 V) (K : GrVertex ell ↥W)
    (x : (K : Submodule F2 ↥W)) :
    windowRestrict F W K x
      = F (windowPush W K).1 (Submodule.equivSubtypeMap W (K : Submodule F2 ↥W) x) :=
  rfl

/-! ## Nested windows

`agr` is a nested average — over a `t`-space `Lp`, then over the `ℓ`-spaces above it — so
transporting it needs the correspondence to respect containment.  It does: pushing forward is
`Submodule.map` along an injection, which is an order embedding.
-/

/-- Pushing forward reflects and preserves containment. -/
theorem windowPush_le_iff (W : Submodule F2 V) {t : ℕ} (Lp : GrVertex t ↥W)
    (K : GrVertex ell ↥W) :
    ((windowPush W Lp).1 : Submodule F2 V) ≤ ((windowPush W K).1 : Submodule F2 V)
      ↔ (Lp : Submodule F2 ↥W) ≤ (K : Submodule F2 ↥W) :=
  Submodule.map_le_map_iff_of_injective W.injective_subtype _ _

/-- **The window above a window.**  The `ℓ`-spaces of `↥W` containing `Lp` correspond to the
`ℓ`-spaces of `V` between `Lp`'s image and `W` — that is, to the zoom `Zoom[image, W]`. -/
def windowZoomEquiv (W : Submodule F2 V) {t : ℕ} (Lp : GrVertex t ↥W) :
    {K : GrVertex ell ↥W // (Lp : Submodule F2 ↥W) ≤ (K : Submodule F2 ↥W)}
      ≃ ZoomType ell ((windowPush W Lp).1 : Submodule F2 V) W where
  toFun K := ⟨(windowPush W K.1).1, (windowPush_le_iff W Lp K.1).2 K.2, (windowPush W K.1).2.2⟩
  invFun L := ⟨windowPull W ⟨L.1, bot_le, L.2.2⟩, by
    have hround : windowPush W (windowPull W (⟨L.1, bot_le, L.2.2⟩ : ZoomType ell _ W))
        = ⟨L.1, bot_le, L.2.2⟩ := (windowGrEquiv W).right_inv _
    have hcoe : ((windowPush W (windowPull W (⟨L.1, bot_le, L.2.2⟩ : ZoomType ell _ W))).1
        : Submodule F2 V) = (L.1 : Submodule F2 V) := by rw [hround]
    rw [← windowPush_le_iff W Lp, hcoe]
    exact L.2.1⟩
  left_inv K := by
    apply Subtype.ext
    exact (windowGrEquiv W).left_inv K.1
  right_inv L := by
    apply Subtype.ext
    exact congrArg (fun z : ZoomType ell (⊥ : Submodule F2 V) W => z.1)
      ((windowGrEquiv W).right_inv ⟨L.1, bot_le, L.2.2⟩)

/-! ## Transporting the test's integrand

`agreeOn` compares two labels after restricting both to a common subspace.  Under the window
correspondence the restriction commutes with the transport — both amount to "read the label at
the underlying vector" — so the comparison is unchanged.
-/

/-- Restriction commutes with the transport. -/
theorem resLE_windowRestrict (F : Assignment ell V) (W : Submodule F2 V)
    {t : ℕ} {Lp : GrVertex t ↥W} {K : GrVertex ell ↥W}
    (h : (Lp : Submodule F2 ↥W) ≤ (K : Submodule F2 ↥W))
    (h' : ((windowPush W Lp).1 : Submodule F2 V) ≤ ((windowPush W K).1 : Submodule F2 V)) :
    resLE h (windowRestrict F W K)
      = (resLE h' (F (windowPush W K).1)).comp
          (Submodule.equivSubtypeMap W (Lp : Submodule F2 ↥W)).toLinearMap := by
  ext x
  rfl

/-- **The test's integrand is unchanged by the transport.** -/
theorem agreeOn_windowRestrict (F : Assignment ell V) (W : Submodule F2 V)
    {t : ℕ} (Lp : GrVertex t ↥W) (K₁ K₂ : GrVertex ell ↥W) :
    agreeOn (windowRestrict F W) (Lp : Submodule F2 ↥W) K₁ K₂
      = agreeOn F ((windowPush W Lp).1 : Submodule F2 V) (windowPush W K₁).1
          (windowPush W K₂).1 := by
  classical
  rw [agreeOn, agreeOn]
  by_cases hc : (Lp : Submodule F2 ↥W) ≤ (K₁ : Submodule F2 ↥W) ∧
      (Lp : Submodule F2 ↥W) ≤ (K₂ : Submodule F2 ↥W)
  · have hc' : ((windowPush W Lp).1 : Submodule F2 V) ≤ ((windowPush W K₁).1 : Submodule F2 V) ∧
        ((windowPush W Lp).1 : Submodule F2 V) ≤ ((windowPush W K₂).1 : Submodule F2 V) :=
      ⟨(windowPush_le_iff W Lp K₁).2 hc.1, (windowPush_le_iff W Lp K₂).2 hc.2⟩
    rw [dite_eq_left hc, dite_eq_left hc']
    have hiff : (resLE hc.1 (windowRestrict F W K₁) = resLE hc.2 (windowRestrict F W K₂))
        ↔ (resLE hc'.1 (F (windowPush W K₁).1) = resLE hc'.2 (F (windowPush W K₂).1)) := by
      rw [resLE_windowRestrict F W hc.1 hc'.1, resLE_windowRestrict F W hc.2 hc'.2]
      refine ⟨fun heq => ?_, fun heq => by rw [heq]⟩
      ext y
      obtain ⟨x, rfl⟩ :=
        (Submodule.equivSubtypeMap W (Lp : Submodule F2 ↥W)).surjective y
      exact congrFun (congrArg DFunLike.coe heq) x
    by_cases hres : resLE hc.1 (windowRestrict F W K₁) = resLE hc.2 (windowRestrict F W K₂)
    · rw [ite_eq_left hres, ite_eq_left (hiff.1 hres)]
    · rw [ite_eq_right hres, ite_eq_right fun hcon => hres (hiff.2 hcon)]
  · have hc' : ¬ (((windowPush W Lp).1 : Submodule F2 V)
        ≤ ((windowPush W K₁).1 : Submodule F2 V) ∧
        ((windowPush W Lp).1 : Submodule F2 V)
        ≤ ((windowPush W K₂).1 : Submodule F2 V)) := by
      intro hcon
      exact hc ⟨(windowPush_le_iff W Lp K₁).1 hcon.1, (windowPush_le_iff W Lp K₂).1 hcon.2⟩
    rw [dite_eq_right hc, dite_eq_right hc']

/-! ## Reindexing an average along an equivalence

`agr` averages over a *type* and `agrOn` over a `Finset`; the window correspondence is exactly an
equivalence between the two, so transporting the test is reindexing.  Nothing here is about
windows.
-/

/-- **A uniform average over a type is the uniform average over a `Finset` it is equivalent to.**
The empty case needs no hypothesis: both sides are `0`, since `Probability.avg` divides by zero and
`Probability.avgOn` is defined to be `0`. -/
theorem avg_eq_avgOn_of_equiv {α β : Type*} [Fintype α] [DecidableEq β] {s : Finset β}
    (e : α ≃ {x // x ∈ s}) (g : β → ℝ) :
    Probability.avg (fun a => g (e a).1) = Probability.avgOn s g := by
  classical
  have hsum : ∑ a : α, g (e a).1 = ∑ x ∈ s, g x := by
    rw [Equiv.sum_comp e (fun x : {x // x ∈ s} => g x.1)]
    exact Finset.sum_coe_sort s g
  have hcard : Fintype.card α = s.card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  unfold Probability.avg Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc]
    rw [hcard, hc]
    simp
  · rw [dite_eq_right hc, hsum, hcard]

/-- **Two uniform averages over equivalent `Finset`s agree**, when the integrands match under the
equivalence. -/
theorem avgOn_eq_avgOn_of_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : {x // x ∈ s} ≃ {y // y ∈ t})
    (f : α → ℝ) (g : β → ℝ) (h : ∀ x : {x // x ∈ s}, f x.1 = g (e x).1) :
    Probability.avgOn s f = Probability.avgOn t g := by
  classical
  have hsum : ∑ x ∈ s, f x = ∑ y ∈ t, g y := by
    rw [← Finset.sum_coe_sort s f, ← Finset.sum_coe_sort t g,
      ← Equiv.sum_comp e (fun y : {y // y ∈ t} => g y.1)]
    exact Finset.sum_congr rfl fun x _ => h x
  have hcard : s.card = t.card := by
    rw [← Fintype.card_coe s, ← Fintype.card_coe t, Fintype.card_congr e]
  unfold Probability.avgOn
  by_cases hc : s.card = 0
  · rw [dite_eq_left hc, dite_eq_left (hcard ▸ hc)]
  · rw [dite_eq_right hc, dite_eq_right (hcard ▸ hc), hsum, hcard]

/-- The nested window, as an equivalence of the two `Finset`s the test averages over. -/
def windowZoomEquivFinset [Finite V] (W : Submodule F2 V) {t : ℕ} (Lp : GrVertex t ↥W) :
    {K : GrVertex ell ↥W // K ∈ zoom ell (Lp : Submodule F2 ↥W) (⊤ : Submodule F2 ↥W)}
      ≃ {L : GrVertex ell V // L ∈ zoom ell ((windowPush W Lp).1 : Submodule F2 V) W} :=
  (Equiv.subtypeEquivRight fun K => by
      rw [mem_zoom]
      exact ⟨fun h => h.1, fun h => ⟨h, le_top⟩⟩).trans
    ((windowZoomEquiv W Lp).trans (zoomTypeEquiv _ _))

end UniqueGames.DKKMS
