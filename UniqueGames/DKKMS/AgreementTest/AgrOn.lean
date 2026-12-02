import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import UniqueGames.DKKMS.ListDecoding.LocalAgreement

/-!
# The agreement test inside a zoom-out

`agrT` (module `UniqueGames.DKKMS.AgreementTest.Assignment`) runs the Grassmann agreement test of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS) on all of `Gr(X,ℓ)`. Section 5 of the paper also runs it
on `Gr(X_U,ℓ)`, written `agr(F_U)`. Here `agrTOn F t W` is the same average with every subspace
confined to a zoom-out `W`, and `agrOn F W = agrTOn F (ℓ-1) W`.

`agrT_eq_agrTOn_top` shows that `agrTOn` at `W = ⊤` is `agrT`, and `agrT_windowRestrict` shows
that `agrTOn F t W` is `agrT` of the restricted table `windowRestrict F W`, an assignment on the
Grassmannian of `↥W`. The second identity lets lemmas stated for an assignment on a type, such as
the agreement lemma for intersection size `t = ℓ/10` (Section 3), be applied to a table on a
zoom-out; the local agreement bound of Section 3.4 and the soundness proof of Section 5.2 use it
this way.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators
open Boolean Grassmann

namespace Soundness
open Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] {ell : ℕ}
variable [Module.Finite F2 V]

/-- The agreement probability `agr_t(F)` (DKKMS §2.2) computed on `Gr(W, ℓ)` rather than on
`Gr(X, ℓ)`: `L'` is a uniform `t`-dimensional subspace of `W`, and `L₁, L₂` are independent
uniform `ℓ`-dimensional subspaces with `L' ≤ Lᵢ ≤ W`. -/
def agrTOn (F : Assignment ell V) (t : ℕ) (W : Submodule F2 V) : ℝ :=
  Probability.avgOn (zoom t (⊥ : Submodule F2 V) W) fun Lp =>
    Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₁ =>
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₂ =>
        agreeOn F (Lp : Submodule F2 V) L₁ L₂

omit [Module.Finite F2 V] in
/-- **The agreement test on a window is the test on its Grassmannian.** Running the test on the
restricted table over `↥W` is running it on `F` confined to `W`.

The proof reindexes the outer average by `windowGrEquivZoom` and the two inner ones by
`windowZoomEquivFinset`, and matches the integrands by `agreeOn_windowRestrict`. -/
theorem agrT_windowRestrict (F : Assignment ell V) (W : Submodule F2 V) (t : ℕ) :
    agrT (windowRestrict F W) t = agrTOn F t W := by
  classical
  rw [agrT, agrTOn,
    ← avg_eq_avgOn_of_equiv (windowGrEquivZoom (ell := t) W)
      (fun Lp : GrVertex t V => Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₁ =>
        Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₂ =>
          agreeOn F (Lp : Submodule F2 V) L₁ L₂)]
  congr 1
  funext Lp
  -- the two inner averages, reindexed by the nested-window correspondence
  refine avgOn_eq_avgOn_of_equiv (windowZoomEquivFinset (ell := ell) W Lp) _ _ ?_
  intro K₁
  refine avgOn_eq_avgOn_of_equiv (windowZoomEquivFinset (ell := ell) W Lp) _ _ ?_
  intro K₂
  exact agreeOn_windowRestrict F W Lp K₁.1 K₂.1

/-- `agr(F)` on a zoom-out, i.e. `agr_{ℓ-1}` confined to `W`.  The paper's `agr(F_U)` is this with
`W = X_U`. -/
def agrOn (F : Assignment ell V) (W : Submodule F2 V) : ℝ :=
  agrTOn F (ell - 1) W

omit [Module.Finite F2 V] in
theorem zoom_bot_top (t : ℕ) : zoom t (⊥ : Submodule F2 V) (⊤ : Submodule F2 V) = Finset.univ :=
  Finset.eq_univ_of_forall fun _L => mem_zoom.2 ⟨bot_le, le_top⟩

theorem avgOn_univ {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    Probability.avgOn (Finset.univ : Finset α) f = Probability.avg f := by
  classical
  unfold Probability.avgOn Probability.avg
  by_cases hc : (Finset.univ : Finset α).card = 0
  · rw [dite_eq_left hc, Finset.card_univ] at *
    rw [hc]
    simp
  · rw [dite_eq_right hc, Finset.card_univ]

omit [Module.Finite F2 V] in
/-- The zoom-out form specializes to `agrT` at `W = ⊤`. -/
theorem agrT_eq_agrTOn_top (F : Assignment ell V) (t : ℕ) :
    agrT F t = agrTOn F t (⊤ : Submodule F2 V) := by
  rw [agrTOn, zoom_bot_top, avgOn_univ, agrT]

omit [Module.Finite F2 V] in
/-- **The test on a window is the window-confined test.** `agr` of the restricted table is
`agrOn` of the ambient one. The soundness proof (Lemma (Soundness), §5.2) uses this to apply a
lemma stated for an assignment on a type to a table on a window. -/
theorem agr_windowRestrict (F : Assignment ell V) (W : Submodule F2 V) :
    agr (windowRestrict F W) = agrOn F W :=
  agrT_windowRestrict F W (ell - 1)

end Soundness

end UniqueGames.DKKMS
