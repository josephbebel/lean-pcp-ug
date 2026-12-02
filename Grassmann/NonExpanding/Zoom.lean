import Grassmann.NonExpanding.Basic

/-!
# TR17-094 §2.2: zoom-ins and zoom-outs

Definitions 2.6, 2.8 and 2.9 of Dinur, Khot, Kindler, Minzer and Safra, *On Non-Optimally
Expanding Sets in Grassmann Graphs* (ECCC TR17-094), average a function over
the `ℓ`-spaces that contain a fixed `Q`, that are contained in a fixed `W`, or both:

* `μ_{Q,in}(F)   = E_{L ⊇ Q} [F[L]]`,
* `μ_{W,out}(F)  = E_{L ⊆ W} [F[L]]`,
* `μ_{(Q,in),(W,out)}(F) = E_{Q ⊆ L ⊆ W} [F[L]]`.

All three are the same operation on the interval `Gr_{k,ℓ}[Q, W]`, which is
`Grassmann.grSlice`.  So we define the general two-sided average `zoomAvg` and get the
one-sided ones by specializing `W = ⊤` and `Q = ⊥`.

The set-valued Definition 1.5 is `Grassmann.grLocalDensity`;
`zoomAvg_grIndicator` below connects the two.  The file also defines `(m, ε)`-pseudorandom
functions (Definition 3.1, `PseudorandomFun`) and proves the paper's remark after
Definition 3.1, that for indicators it implies the set-valued Definition 1.6
(`PseudorandomFun.localDensity_le`).
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Zoom

variable [Finite V]

/-- **TR17-094 Definition 2.9**.  `μ_{(Q,in),(W,out)}(F) = E_{Q ⊆ L ⊆ W} [F[L]]`,
the average of `F` over the interval subgraph `Gr_{k,ℓ}[Q, W]`.

When the interval is empty this is `0`, matching `grLocalDensity`'s `0/0`. -/
def zoomAvg (ell : ℕ) (Q W : Submodule F2 V) (F : GrVertex ell V → ℝ) : ℝ :=
  Probability.avgOn (grSlice ell Q W) F

/-- **TR17-094 Definition 2.6**.  `μ_{Q,in}(F) = E_{L ⊇ Q} [F[L]]`. -/
def zoomIn (ell : ℕ) (Q : Submodule F2 V) (F : GrVertex ell V → ℝ) : ℝ :=
  zoomAvg ell Q ⊤ F

/-- **TR17-094 Definition 2.8**.  `μ_{W,out}(F) = E_{L ⊆ W} [F[L]]`. -/
def zoomOut (ell : ℕ) (W : Submodule F2 V) (F : GrVertex ell V → ℝ) : ℝ :=
  zoomAvg ell ⊥ W F

/-- A zoom-in is the zoom average with no zoom-out (`W = ⊤`). -/
theorem zoomIn_def (Q : Submodule F2 V) (F : GrVertex ell V → ℝ) :
    zoomIn ell Q F = zoomAvg ell Q ⊤ F := rfl

/-- A zoom-out is the zoom average with no zoom-in (`Q = ⊥`). -/
theorem zoomOut_def (W : Submodule F2 V) (F : GrVertex ell V → ℝ) :
    zoomOut ell W F = zoomAvg ell ⊥ W F := rfl

/-- Zooming in on `⊥` and out to `⊤` is the plain average `μ(F)` of §2.4.1. -/
theorem zoomAvg_bot_top (F : GrVertex ell V → ℝ) :
    zoomAvg ell (⊥ : Submodule F2 V) ⊤ F = grMu F := by
  classical
  have hslice : grSlice ell (⊥ : Submodule F2 V) ⊤ = (Finset.univ : Finset (GrVertex ell V)) :=
    grSlice_bot_top
  unfold zoomAvg grMu Probability.avgOn Probability.avg
  rw [hslice, Finset.card_univ]
  split_ifs with hcard
  · rw [hcard]; simp
  · rfl

/-- A uniformly bounded `F` has uniformly bounded zooms. -/
theorem abs_zoomAvg_le {Q W : Submodule F2 V} {F : GrVertex ell V → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M) : |zoomAvg ell Q W F| ≤ M := by
  classical
  exact abs_avgOn_le hM0 hM

/-- A zoom-in inherits any uniform bound on `F`, being an average of its values. -/
theorem abs_zoomIn_le {Q : Submodule F2 V} {F : GrVertex ell V → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M) : |zoomIn ell Q F| ≤ M :=
  abs_zoomAvg_le hM0 hM

/-! ## The indicator case: the set-valued Definition 1.5 -/

/-- The zoom average of an indicator is the local density
`μ_{(Q,in),(W,out)}(S)` of Definition 1.5. -/
theorem zoomAvg_grIndicator [Fintype V] (S : Finset (GrVertex ell V))
    (Q W : Submodule F2 V) :
    zoomAvg ell Q W (grIndicator S) = grLocalDensity S Q W := by
  classical
  unfold zoomAvg grLocalDensity Probability.avgOn grIndicator
  have hsum : ∑ L ∈ grSlice ell Q W, (if L ∈ S then (1 : ℝ) else 0)
      = ((S ∩ grSlice ell Q W).card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  split_ifs with hcard
  · rw [hcard]; simp
  · rw [hsum]

end Zoom

/-! ## Definition 3.1: pseudorandom functions

> We say a function `F : [V choose ℓ] → ℝ` is `(m, ε)` pseudo-random if for every integers
> `q, r` such that `q + r = m`, `q`-dimensional subspace `Q` and `W` of co-dimension `r`,
> `|μ_{(Q,in),(W,out)}(F) - μ(F)| ≤ ε`.

The printed definition leaves the interval's non-degeneracy implicit; Definition 2.9
supplies it as `dim(Q) ≤ ℓ ≤ dim(W)`, and the definition below assumes it.  Without it
an empty interval would force `μ(F) ≤ ε` for spurious reasons.
-/

section Pseudorandom

variable [Finite V]

/-- **TR17-094 Definition 3.1**.  `F` is `(m, ε)`-pseudorandom: for all `Q ≤ W` with
`dim Q ≤ ℓ ≤ dim W` and `dim Q + codim W = m`, `|μ_{(Q,in),(W,out)}(F) - μ(F)| ≤ ε`. -/
def PseudorandomFun (ell m : ℕ) (eps : ℝ) (F : GrVertex ell V → ℝ) : Prop :=
  ∀ Q W : Submodule F2 V, Q ≤ W →
    Module.finrank F2 Q ≤ ell → ell ≤ Module.finrank F2 W →
    Module.finrank F2 Q + submoduleCodim W = m →
    |zoomAvg ell Q W F - grMu F| ≤ eps

/-- Pseudorandomness weakens as `ε` grows. -/
theorem PseudorandomFun.mono_eps {m : ℕ} {eps₁ eps₂ : ℝ} {F : GrVertex ell V → ℝ}
    (hF : PseudorandomFun ell m eps₁ F) (h : eps₁ ≤ eps₂) : PseudorandomFun ell m eps₂ F :=
  fun Q W hQW hQ hW hdim => (hF Q W hQW hQ hW hdim).trans h

/-- **Remark after TR17-094 Definition 3.1.**  For an indicator, Definition 3.1 implies the
one-sided Definition 1.6 bound `μ_{(Q,in),(W,out)}(S) ≤ μ(S) + ε`.  (The paper remarks that the
two definitions agree once `ε ≥ μ(F)`; only this direction is needed downstream.) -/
theorem PseudorandomFun.localDensity_le [Fintype V] {m : ℕ} {eps : ℝ}
    {S : Finset (GrVertex ell V)}
    (hS : PseudorandomFun ell m eps (grIndicator S))
    (Q W : Submodule F2 V) (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q ≤ ell) (hW : ell ≤ Module.finrank F2 W)
    (hdim : Module.finrank F2 Q + submoduleCodim W = m) :
    grLocalDensity S Q W ≤ grDensity S + eps := by
  have h := hS Q W hQW hQ hW hdim
  rw [zoomAvg_grIndicator, grMu_grIndicator] at h
  have := abs_le.mp h
  linarith [this.2]

end Pseudorandom

end Grassmann.NonExpanding
