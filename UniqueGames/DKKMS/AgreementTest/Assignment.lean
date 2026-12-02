import Grassmann.Graph.ZoomWindow
import Probability.Average.Lemmas

/-!
# Assignments and the Grassmann agreement test

This file follows Sections 2.2 and 3 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof
of the 2-to-1 Games Conjecture?*. An **assignment** (a "table") for `Gr(X,ℓ)` attaches to every
`ℓ`-dimensional subspace `L` a linear function `F[L] : L → F₂`. The Grassmann agreement test
picks a random `L'` of dimension `t`, two independent `L₁, L₂ ⊇ L'`, and accepts when
`F[L₁]|_{L'} = F[L₂]|_{L'}`; its success probability is the paper's `agr_t(F)` (§2.2), and
`agr(F)` is shorthand for `agr_{ℓ-1}(F)`.

This file defines those objects and proves the first of the paper's two opening observations,
**perfect completeness**: the table of restrictions of a global linear function passes with
probability one (`agrT_globalAssignment`). The second observation, that the test is `2`-to-`2`,
is in `UniqueGames.DKKMS.AgreementTest.TwoToTwo`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Assignments -/

/-- An assignment (table) for `Gr(X,ℓ)`: a linear function on each `ℓ`-dimensional subspace. -/
def Assignment (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] : Type u :=
  ∀ L : GrVertex ell V, VertexFun L

variable {ell t : ℕ}

/-- The table encoding a global linear function `g : X → F₂`, namely `L ↦ g|_L`.  Assignments
of this shape are the ones the test is designed to accept. -/
def globalAssignment (g : V →ₗ[F2] F2) : Assignment ell V :=
  fun L => globalRes g (L : Submodule F2 V)

/-! ## The agreement indicator -/

/-- The `{0,1}`-indicator of the test's acceptance on a triple `L' ⊆ L₁, L₂`.  Outside the
containment condition the value is `0`; the averages below only ever evaluate it inside a zoom
window, where the condition holds. -/
def agreeOn (F : Assignment ell V) (Lp : Submodule F2 V) (L₁ L₂ : GrVertex ell V) : ℝ := by
  classical
  exact
    if h : Lp ≤ (L₁ : Submodule F2 V) ∧ Lp ≤ (L₂ : Submodule F2 V) then
      (if resLE h.1 (F L₁) = resLE h.2 (F L₂) then (1 : ℝ) else 0)
    else 0

theorem agreeOn_nonneg (F : Assignment ell V) (Lp : Submodule F2 V)
    (L₁ L₂ : GrVertex ell V) : 0 ≤ agreeOn F Lp L₁ L₂ := by
  classical
  unfold agreeOn
  split
  · split <;> norm_num
  · norm_num

/-- On a valid triple, the indicator is `1` exactly when the two restrictions agree. -/
theorem agreeOn_eq_one_iff (F : Assignment ell V) {Lp : Submodule F2 V}
    {L₁ L₂ : GrVertex ell V} (h₁ : Lp ≤ (L₁ : Submodule F2 V))
    (h₂ : Lp ≤ (L₂ : Submodule F2 V)) :
    agreeOn F Lp L₁ L₂ = 1 ↔ resLE h₁ (F L₁) = resLE h₂ (F L₂) := by
  classical
  unfold agreeOn
  rw [dite_eq_left ⟨h₁, h₂⟩]
  split <;> simp_all

/-! ## The test -/

variable [Finite V] [Module.Finite F2 V]

open Boolean Grassmann
open Classical in
/-- **The agreement probability `agr_t(F)`** (DKKMS §2.2): pick `L'` of dimension `t`
uniformly, then `L₁, L₂` independently and uniformly among the `ℓ`-dimensional subspaces
containing `L'`, and accept when the two tables agree on `L'`. -/
def agrT (F : Assignment ell V) (t : ℕ) : ℝ :=
  Probability.avg fun Lp : GrVertex t V =>
    Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₁ =>
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₂ =>
        agreeOn F (Lp : Submodule F2 V) L₁ L₂

/-- `agr(F)`, the success probability of the Grassmann agreement test proper, is `agr_{ℓ-1}(F)`. -/
def agr (F : Assignment ell V) : ℝ :=
  agrT F (ell - 1)

/-! ## Perfect completeness -/

/-- A finite average of a function that is identically `1` on a nonempty set is `1`. -/
theorem avgOn_eq_one_of_forall {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ} (hf : ∀ x ∈ s, f x = 1) : Probability.avgOn s f = 1 := by
  classical
  have hcard : s.card ≠ 0 := (Finset.card_pos.2 hs).ne'
  unfold Probability.avgOn
  rw [dite_eq_right hcard, Finset.sum_congr rfl hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 hcard)

omit [Finite V] [Module.Finite F2 V] in
/-- A global table agrees with itself on every intersection. -/
theorem agreeOn_globalAssignment (g : V →ₗ[F2] F2) {Lp : Submodule F2 V}
    {L₁ L₂ : GrVertex ell V} (h₁ : Lp ≤ (L₁ : Submodule F2 V))
    (h₂ : Lp ≤ (L₂ : Submodule F2 V)) :
    agreeOn (globalAssignment (ell := ell) g) Lp L₁ L₂ = 1 := by
  rw [agreeOn_eq_one_iff _ h₁ h₂]
  show resLE h₁ (globalRes g (L₁ : Submodule F2 V)) =
    resLE h₂ (globalRes g (L₂ : Submodule F2 V))
  rw [resLE_globalRes, resLE_globalRes]

/-- **Perfect completeness.**  If `F[L] = g|_L` for a global linear function `g`, the agreement
test accepts with probability `1`, at every intersection dimension `t ≤ ℓ ≤ dim X`. -/
theorem agrT_globalAssignment (g : V →ₗ[F2] F2) (htl : t ≤ ell)
    (hell : ell ≤ Module.finrank F2 V) :
    agrT (globalAssignment (ell := ell) g) t = 1 := by
  classical
  have hnonempty : Nonempty (GrVertex t V) := grVertex_nonempty (htl.trans hell)
  have hinner : ∀ Lp : GrVertex t V,
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) (fun L₁ =>
        Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₂ =>
          agreeOn (globalAssignment (ell := ell) g) (Lp : Submodule F2 V) L₁ L₂) = 1 := by
    intro Lp
    have hz : (zoom ell (Lp : Submodule F2 V) (⊤ : Submodule F2 V)).Nonempty := by
      refine zoom_nonempty le_top ?_ (by simpa using hell)
      exact Lp.2.le.trans htl
    refine avgOn_eq_one_of_forall hz ?_
    intro L₁ hL₁
    refine avgOn_eq_one_of_forall hz ?_
    intro L₂ hL₂
    exact agreeOn_globalAssignment g (mem_zoom.1 hL₁).1 (mem_zoom.1 hL₂).1
  calc agrT (globalAssignment (ell := ell) g) t
      = Probability.avg (fun _ : GrVertex t V => (1 : ℝ)) := Probability.avg_eq_of_const hinner
    _ = 1 := Probability.avg_const 1

end UniqueGames.DKKMS
