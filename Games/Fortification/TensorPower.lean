import Games.Fortification.Corollary

/-!
# Tensor powers, and the parallel-repetition bound for robust games

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, Lemma C.1 and Corollary C.2; Moshkovitz, *Parallel Repetition from
Fortification* (stated as Theorem 1.4 in BSVV).

`Games.Fortification.value_tensor_le` is the one-step recursion and
`Games.Fortification.recursion_bound_of_le` unfolds an abstract affine recursion.  This file
joins them into the bound (`value_tensorPow_le`)

`val(G^{⊗k}) ≤ (val(G) + ε)^k + k · d`  whenever `δ · (|A|·|B|)^j ≤ d` for all `j`,

which is BSVV's `val(G^k) ≤ (val(G) + ε)^k + k·ε` when `d = ε`
(`value_tensorPow_le_of_step_le_eps`).  The same bound holds, without bi-regularity, for
Moshkovitz's notion of robustness on heavy rectangles (`value_tensorPow_le_of_heavy`).

## Why `PowType` rather than `Fin k → X`

The `k`-fold repetition is built here by iterating `Game.tensor`, so the question type of
`G^{⊗(k+1)}` is *definitionally* `PowType X k × X`.  That makes
`tensorPow G (k+1) = (tensorPow G k).tensor G` true by `rfl` and lets the induction go through
with no transport at all.

`Game.parallelRepeat` indexes by `Fin k → X` instead.  The two are identified, together with
invariance of `Game.value` under relabelling of the question and answer types, in
`Games.Fortification.ParallelRepeatBridge`, which transfers the bound to
`Game.parallelRepeat`.
-/

namespace Games.Fortification

open Games
open scoped BigOperators
open Probability

noncomputable section

universe u

/-! ## Iterated products -/

/-- `PowType X k` is the `k`-fold product `X × ⋯ × X`, associated to the left with a `PUnit` at
the base.  Chosen so that `PowType X (k+1)` is *definitionally* `PowType X k × X`.

The universe is pinned to that of `X`, so `Game (PowType X k) (PowType Y k) …` stays in the same
universes as `Game X Y …` and the induction needs no lifting. -/
def PowType (X : Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => PowType X k × X

instance instFintypePowType {X : Type u} [Fintype X] : (k : ℕ) → Fintype (PowType X k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 => @instFintypeProd _ _ (instFintypePowType k) _

instance instNonemptyPowType {X : Type u} [Nonempty X] : (k : ℕ) → Nonempty (PowType X k)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | k + 1 => @instNonemptyProd _ _ (instNonemptyPowType k) _

instance instDecidableEqPowType {X : Type u} [DecidableEq X] : (k : ℕ) → DecidableEq (PowType X k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k + 1 => @instDecidableEqProd _ _ (instDecidableEqPowType k) _

instance instSubsingletonPowTypeZero {X : Type u} : Subsingleton (PowType X 0) :=
  inferInstanceAs (Subsingleton PUnit)

instance instNonemptyPowTypeZero {X : Type u} : Nonempty (PowType X 0) :=
  inferInstanceAs (Nonempty PUnit)

/-- The alphabet of the `k`-fold repetition has size `|X|^k`. -/
theorem card_powType {X : Type u} [Fintype X] :
    ∀ k : ℕ, Fintype.card (PowType X k) = (Fintype.card X) ^ k
  | 0 => by
      simp only [pow_zero]
      exact Fintype.card_punit
  | k + 1 => by
      have : Fintype.card (PowType X (k + 1)) =
          Fintype.card (PowType X k) * Fintype.card X := Fintype.card_prod _ _
      rw [this, card_powType k, pow_succ]

/-! ## The trivial game, and tensor powers -/

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The one-point game that always accepts: the empty repetition `G^{⊗0}`. -/
def trivialGame : Game PUnit PUnit PUnit PUnit where
  q := FDist.pure (PUnit.unit, PUnit.unit)
  accept := fun _ _ _ _ => True

/-- **The `k`-fold tensor power**: parallel repetition, built by iterating `Game.tensor`. -/
def tensorPow (G : Game X Y A B) :
    (k : ℕ) → Game (PowType X k) (PowType Y k) (PowType A k) (PowType B k)
  | 0 => trivialGame
  | k + 1 => (tensorPow G k).tensor G

@[simp]
theorem tensorPow_zero (G : Game X Y A B) : tensorPow G 0 = trivialGame := rfl

@[simp]
theorem tensorPow_succ (G : Game X Y A B) (k : ℕ) :
    tensorPow G (k + 1) = (tensorPow G k).tensor G := rfl

/-! ## The repetition bound -/

variable [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]

/-- The one-step recursion for tensor powers of a rectangle-controlled game:
`val(G^{⊗(k+1)}) ≤ val(G^{⊗k}) · v + δ · |A|^k · |B|^k`. -/
theorem value_tensorPow_succ_le_of_control (G : Game X Y A B)
    {large : Finset X → Finset Y → Prop} {v δ : ℝ} (hδ : 0 ≤ δ)
    (hctl : IsRectControlled G large v δ) (k : ℕ) :
    (tensorPow G (k + 1)).value ≤
      (tensorPow G k).value * v +
        δ * (((Fintype.card A : ℝ)) ^ k * ((Fintype.card B : ℝ)) ^ k) := by
  have h := value_tensor_le_of_control (tensorPow G k) G hδ hctl
  have hcardA : (Fintype.card (PowType A k) : ℝ) = ((Fintype.card A : ℝ)) ^ k := by
    rw [card_powType k]; push_cast; ring
  have hcardB : (Fintype.card (PowType B k) : ℝ) = ((Fintype.card B : ℝ)) ^ k := by
    rw [card_powType k]; push_cast; ring
  rw [hcardA, hcardB] at h
  exact h

/-- **Parallel repetition for rectangle-controlled games.**

`val(G^{⊗k}) ≤ v^k + k·d`, where `v` bounds the value of every large rectangle and `d` bounds the
per-step small-rectangle error `δ·(|A|·|B|)^j` for every `j`.

This is the general form; both largeness notions in the literature instantiate it. -/
theorem value_tensorPow_le_of_control (G : Game X Y A B)
    {large : Finset X → Finset Y → Prop} {v δ d : ℝ}
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hctl : IsRectControlled G large v δ)
    (hstep : ∀ j : ℕ, δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j) ≤ d)
    (k : ℕ) :
    (tensorPow G k).value ≤ v ^ k + k * d := by
  by_cases hc : v ≤ 1
  · refine recursion_bound_of_le hctl.bound_nonneg hc hd (fun j => (tensorPow G j).value)
      (fun j => δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j)) ?_ ?_ hstep k
    · exact Game.value_le_one _
    · exact fun j => value_tensorPow_succ_le_of_control G hδ hctl j
  · -- If `v > 1` the bound is vacuous: values never exceed `1 ≤ v^k`.
    rw [not_le] at hc
    have hone : (1 : ℝ) ≤ v ^ k := one_le_pow₀ hc.le
    have hkd : (0 : ℝ) ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) hd
    have := Game.value_le_one (tensorPow G k)
    linarith

/-- The one-step recursion, specialized to tensor powers of a bi-regular robust game. -/
theorem value_tensorPow_succ_le (G : Game X Y A B) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hbi : G.IsBiregular) (hrob : G.IsRobust δ ε) (k : ℕ) :
    (tensorPow G (k + 1)).value ≤
      (tensorPow G k).value * (G.value + ε) +
        δ * (((Fintype.card A : ℝ)) ^ k * ((Fintype.card B : ℝ)) ^ k) :=
  value_tensorPow_succ_le_of_control G hδ (isRectControlled_of_robust G hε hbi hrob) k

/-- **Parallel repetition for robust games** (BSVV Corollary C.2, from Lemma C.1).

If `G` is bi-regular and `(δ, ε)`-robust, then for every `k`

`val(G^{⊗k}) ≤ (val(G) + ε)^k + k · d`

for any `d ≥ 0` dominating the per-step error `δ·(|A|·|B|)^j` for every `j`.  Taking `d = ε`
gives BSVV's `(val(G)+ε)^k + k·ε` (`value_tensorPow_le_of_step_le_eps`). -/
theorem value_tensorPow_le (G : Game X Y A B) {δ ε d : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (hbi : G.IsBiregular) (hrob : G.IsRobust δ ε)
    (hstep : ∀ j : ℕ, δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j) ≤ d)
    (k : ℕ) :
    (tensorPow G k).value ≤ (G.value + ε) ^ k + k * d :=
  value_tensorPow_le_of_control G hδ hd (isRectControlled_of_robust G hε hbi hrob) hstep k

/-- The BSVV form: when the per-step error `δ·(|A|·|B|)^j` is at most `ε` for every `j`, the bound
reads

`val(G^{⊗k}) ≤ (val(G) + ε)^k + k·ε`. -/
theorem value_tensorPow_le_of_step_le_eps (G : Game X Y A B) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hbi : G.IsBiregular) (hrob : G.IsRobust δ ε)
    (hstep : ∀ j : ℕ, δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j) ≤ ε)
    (k : ℕ) :
    (tensorPow G k).value ≤ (G.value + ε) ^ k + k * ε :=
  value_tensorPow_le G hδ hε hε hbi hrob hstep k

/-- **Parallel repetition for games robust on *heavy* rectangles**, Moshkovitz's largeness
notion, measured by the rectangle's edge mass rather than by the densities of its two sides.  If
every rectangle of mass at least `δ` has conditioned value at most `v`, then
`val(G^{⊗k}) ≤ v^k + k·d`.  No bi-regularity is required.

It is `value_tensorPow_le_of_control` applied to `isRectControlled_of_heavy`. -/
theorem value_tensorPow_le_of_heavy (G : Game X Y A B) {δ v d : ℝ}
    (hδ : 0 ≤ δ) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hheavy : ∀ (S : Finset X) (T : Finset Y) (h : G.rectMassNNReal S T ≠ 0),
      δ ≤ G.rectMass S T → (G.onRect S T h).value ≤ v)
    (hstep : ∀ j : ℕ, δ * (((Fintype.card A : ℝ)) ^ j * ((Fintype.card B : ℝ)) ^ j) ≤ d)
    (k : ℕ) :
    (tensorPow G k).value ≤ v ^ k + k * d :=
  value_tensorPow_le_of_control G hδ hd (isRectControlled_of_heavy G hv hheavy) hstep k

end

end Games.Fortification
