import PCP.HarshaSudan.AroraSudan.Composition
import Probability.Average.GroupDensity

/-!
# Reparameterizing §B.2's curve by its value at a reference parameter

The step of the five-case soundness analysis in §B.2 of Arora–Sudan, *Improved low-degree testing
and its applications*, that the paper does not justify is the *conditioning* step of case 2.
The case bound is a root count — two distinct univariate polynomials of degree at most `kd` agree
at few parameters — but applying it needs the two polynomials held fixed while `t₁` varies, and
in step 4 the curve `C` is *pinned to the tested point at `t₁`*.  So `C`, and with it the query
put to `π_curves` and hence its answer `g`, moves with `t₁`.  The paper fixes `C` and treats `t₁`
as free without remarking on this.

The fix is a change of variables.  Fix the `k` forced points.  For a non-forced parameter `t`,
let `Φ(t, w)` be the degree-`k` curve through the forced points with `Φ(t,w)(t) = w`.  Then for
any second non-forced parameter `t₀`,

> `Φ(t₁, w) = Φ(t₀, Φ(t₁, w)(t₀))`,

because both sides are curves of degree `≤ k` agreeing at the `k+1` distinct parameters
`1, …, k, t₀` — uniqueness of interpolation.  So the curve is equally well parameterized by its
value `v` at the *fixed* reference `t₀`, and in that parameterization it no longer depends on
`t₁`.  Since `w ↦ Φ(t₁,w)(t₀)` is a bijection of `F^m` for each `t₁`
(`PCP.MRAlmostLinear.PpcptoRandomCurve.ppcptoAnchorCurve_eq_smul_add_indexed`, whose scaling factor
is a Lagrange basis value at a non-forced parameter and hence nonzero), `t₁` and `v` are independent
and uniform.  The root count then applies at fixed `v`.

This file proves the reparameterization identity (`anchoredInterpolant_reparam`
and its curve form), the bijection in event form (`eventProb_anchoredCurve_value`), the
marginalization of the composed sample onto `(t₁, w)`, and the case-2 estimate itself, abstractly
as `curveTest_eventProb_le` and for the composed verifier as `case2_le`.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open scoped BigOperators

noncomputable section

section Reparam

variable {F : Type} [Field F] {k : ℕ}

/-- The interpolant through the `k` forced nodes `1, …, k` and the anchor node at parameter `t`,
with value `w` there. -/
def anchoredInterpolant (forced : Fin k → F) (t w : F) : Polynomial F :=
  Lagrange.interpolate (Finset.univ : Finset (Fin (k + 1))) (curveCoord k t) (Fin.snoc forced w)

@[simp] theorem anchoredInterpolant_eval_forced (forced : Fin k → F) (t w : F)
    (hinj : Set.InjOn (curveCoord k t) (Finset.univ : Finset (Fin (k + 1)))) (j : Fin k) :
    Polynomial.eval (curveCoord k t (Fin.castSucc j)) (anchoredInterpolant forced t w) =
      forced j := by
  rw [anchoredInterpolant,
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ (Fin.castSucc j))]
  simp

@[simp] theorem anchoredInterpolant_eval_anchor (forced : Fin k → F) (t w : F)
    (hinj : Set.InjOn (curveCoord k t) (Finset.univ : Finset (Fin (k + 1)))) :
    Polynomial.eval t (anchoredInterpolant forced t w) = w := by
  have h := Lagrange.eval_interpolate_at_node
    (v := curveCoord k t) (r := (Fin.snoc forced w : Fin (k + 1) → F))
    (s := (Finset.univ : Finset (Fin (k + 1)))) hinj (Finset.mem_univ (Fin.last k))
  rw [curveCoord_last] at h
  rw [anchoredInterpolant, h]
  simp

/-- The interpolant has degree below the number of nodes. -/
theorem anchoredInterpolant_degree_lt (forced : Fin k → F) (t w : F)
    (hinj : Set.InjOn (curveCoord k t) (Finset.univ : Finset (Fin (k + 1)))) :
    (anchoredInterpolant forced t w).degree <
      ((Finset.univ : Finset (Fin (k + 1))).card : ℕ) := by
  simpa [anchoredInterpolant] using Lagrange.degree_interpolate_lt
    (v := curveCoord k t) (r := (Fin.snoc forced w : Fin (k + 1) → F))
    (s := (Finset.univ : Finset (Fin (k + 1)))) hinj

/-- **The reparameterization identity.**

The curve pinned to `w` at the anchor parameter `t₁` is the *same* curve as the one pinned, at a
second non-forced parameter `t₀`, to its own value there.  Both sides are degree-`≤ k`
interpolants agreeing at the `k+1` distinct parameters `1, …, k, t₀`.

This is what lets case 2's root count treat `t₁` as free with the curve held fixed. -/
theorem anchoredInterpolant_reparam (forced : Fin k → F) (w t₁ t₀ : F)
    (hinj₁ : Set.InjOn (curveCoord k t₁) (Finset.univ : Finset (Fin (k + 1))))
    (hinj₀ : Set.InjOn (curveCoord k t₀) (Finset.univ : Finset (Fin (k + 1)))) :
    anchoredInterpolant forced t₁ w =
      anchoredInterpolant forced t₀
        (Polynomial.eval t₀ (anchoredInterpolant forced t₁ w)) := by
  classical
  set f := anchoredInterpolant forced t₁ w with hf
  refine Lagrange.eq_interpolate_of_eval_eq
    (r := (Fin.snoc forced (Polynomial.eval t₀ f) : Fin (k + 1) → F))
    (v := curveCoord k t₀) hinj₀ (anchoredInterpolant_degree_lt forced t₁ w hinj₁) ?_
  intro i _
  refine Fin.lastCases ?_ ?_ i
  · -- the anchor node: by construction
    rw [curveCoord_last]
    simp
  · -- a forced node: the two coordinate maps agree there
    intro j
    rw [curveCoord_castSucc]
    have hval : Polynomial.eval (curveCoord k t₁ (Fin.castSucc j)) f = forced j :=
      anchoredInterpolant_eval_forced forced t₁ w hinj₁ j
    rw [curveCoord_castSucc] at hval
    rw [hval]
    simp

/-! ### The same identity for the `m`-coordinate curve

`ppcptoInterpolatingCoordinatePolynomial` is the scalar interpolant coordinatewise, so the
identity lifts by applying it in each coordinate. -/

variable {m : ℕ}

omit [Field F] in
/-- `Fin.snoc` of tuple-valued data, applied at a coordinate. -/
theorem snoc_apply_comm {α : Type*} (forced : Fin k → (Fin m → α)) (w : Fin m → α)
    (i : Fin (k + 1)) (s : Fin m) :
    (Fin.snoc forced w : Fin (k + 1) → (Fin m → α)) i s =
      (Fin.snoc (fun j => forced j s) (w s) : Fin (k + 1) → α) i := by
  refine Fin.lastCases ?_ ?_ i <;> simp

/-- **The reparameterization identity for the curve.**

The degree-`k` curve through the forced points pinned to `w` at `t₁` is the same curve as the one
pinned at `t₀` to its own value there.  Stated on the coordinate polynomials, which is the form
`composedCurve` — and hence the query put to `π_curves` — is built from. -/
theorem ppcptoInterpolatingCoordinatePolynomial_reparam
    (forced : Fin k → (Fin m → F)) (w : Fin m → F) (t₁ t₀ : F)
    (hinj₁ : Set.InjOn (curveCoord k t₁) (Finset.univ : Finset (Fin (k + 1))))
    (hinj₀ : Set.InjOn (curveCoord k t₀) (Finset.univ : Finset (Fin (k + 1)))) :
    PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial (Finset.univ : Finset (Fin (k + 1)))
        (curveCoord k t₁) (Fin.snoc forced w) =
      PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial (Finset.univ : Finset (Fin (k + 1)))
        (curveCoord k t₀)
        (Fin.snoc forced
          (PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
            (curveCoord k t₁) (Fin.snoc forced w) t₀)) := by
  classical
  funext s
  have hscalar := anchoredInterpolant_reparam (fun j => forced j s) (w s) t₁ t₀ hinj₁ hinj₀
  unfold PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
  have hleft : (fun i => (Fin.snoc forced w : Fin (k + 1) → (Fin m → F)) i s) =
      (Fin.snoc (fun j => forced j s) (w s) : Fin (k + 1) → F) := by
    funext i; exact snoc_apply_comm forced w i s
  have hanchor :
      PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
        (curveCoord k t₁) (Fin.snoc forced w) t₀ s =
        Polynomial.eval t₀ (anchoredInterpolant (fun j => forced j s) t₁ (w s)) := by
    unfold PCP.MRAlmostLinear.ppcptoInterpolatingCurve
      PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial anchoredInterpolant
    rw [MvPolynomial.eval_toMvPolynomial, hleft]
  have hright : (fun i =>
      (Fin.snoc forced
        (PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
          (curveCoord k t₁) (Fin.snoc forced w) t₀) : Fin (k + 1) → (Fin m → F)) i s) =
      (Fin.snoc (fun j => forced j s)
        (Polynomial.eval t₀ (anchoredInterpolant (fun j => forced j s) t₁ (w s)))
        : Fin (k + 1) → F) := by
    funext i
    rw [snoc_apply_comm, hanchor]
  rw [hleft, hright]
  exact congrArg (fun P : Polynomial F => P.toMvPolynomial 0) hscalar

/-! ### The bijection half

Reparameterizing is only useful if the new parameter `v` is *uniform*.  It is: by
`PCP.MRAlmostLinear.PpcptoRandomCurve.ppcptoAnchorCurve_eq_smul_add_indexed` the curve's value at
`t₀` is `c • w + offset` in the anchor point `w`, with `c` the Lagrange basis value at the anchor
node — nonzero exactly because `t₀` is not one of the forced nodes.  `avg_randomAnchorCurve_eq`
states that as an averaging identity; here it is in event form. -/

omit [Field F] in
/-- The anchored point family, written as `Fin.snoc`, is the "replace the anchor's point" family
that `avg_randomAnchorCurve_eq` is stated with. -/
theorem snoc_eq_update_anchor {α : Type*} (forced : Fin k → α) (w z : α) :
    (fun u : Fin (k + 1) => if u = Fin.last k then w else (Fin.snoc forced z : Fin (k + 1) → α) u)
      = Fin.snoc forced w := by
  funext u
  refine Fin.lastCases ?_ ?_ u
  · simp
  · intro j
    have hne : (Fin.castSucc j) ≠ Fin.last k := Fin.castSucc_lt_last j |>.ne
    simp [hne]

/-- **The bijection half of case 2's change of variables**, in event form.

For a fixed anchor parameter `t₁` and a reference parameter `t₀` avoiding the forced nodes, the
curve's value at `t₀` is a bijective — indeed affine, with nonzero scaling — function of the
anchor point `w`.  So an event in that value has the probability of the corresponding event in a
uniform point of `F^m`. -/
theorem eventProb_anchoredCurve_value [Fintype F] [DecidableEq F] [Nonempty F]
    (forced : Fin k → (Fin m → F)) (t₁ t₀ : F)
    (hinj₁ : Set.InjOn (curveCoord k t₁) (Finset.univ : Finset (Fin (k + 1))))
    (ht₀ : ∀ j : Fin k, t₀ ≠ curveCoord k t₁ (Fin.castSucc j))
    (E : (Fin m → F) → Prop) :
    Probability.eventProb (fun w : Fin m → F =>
        E (PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
          (curveCoord k t₁) (Fin.snoc forced w) t₀)) =
      Probability.eventProb E := by
  classical
  have hnode : ∀ i : Fin (k + 1), i ∈ (Finset.univ : Finset (Fin (k + 1))) →
      i ≠ Fin.last k → t₀ ≠ curveCoord k t₁ i := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · intro _ h; exact absurd rfl h
    · intro j _ _; exact ht₀ j
  have havg := avg_randomAnchorCurve_eq (K := F) (σ := Fin m) (ι := Fin (k + 1))
    (Finset.univ : Finset (Fin (k + 1))) (curveCoord k t₁) (Fin.last k)
    (Finset.mem_univ _) hinj₁ (t := t₀) hnode
    (Fin.snoc forced (0 : Fin m → F)) (fun x => if E x then (1 : ℝ) else 0)
  have hfam : ∀ w : Fin m → F,
      (fun u : Fin (k + 1) => if u = Fin.last k then w
        else (Fin.snoc forced (0 : Fin m → F) : Fin (k + 1) → (Fin m → F)) u) =
        (Fin.snoc forced w : Fin (k + 1) → (Fin m → F)) :=
    fun w => snoc_eq_update_anchor forced w 0
  show Probability.avg (fun w : Fin m → F => if E (PCP.MRAlmostLinear.ppcptoInterpolatingCurve
      (Finset.univ : Finset (Fin (k + 1))) (curveCoord k t₁) (Fin.snoc forced w) t₀)
      then (1 : ℝ) else 0) = Probability.avg (fun x => if E x then (1 : ℝ) else 0)
  rw [← havg]
  exact Probability.avg_eq_of_const fun w => by rw [hfam w]

/-! ### Marginalizing the composed sample onto `(t₁, w)`

Case 2's estimate only involves the anchor parameter `t₁` and the tested point `w = ℘(coords)`.
The plane sampler is point-uniform (`PCP.HarshaSudan.eventProb_pointAt`), so those two are jointly
uniform on `F × F^m` and everything else marginalizes away. -/

omit [Field F] in
/-- Marginalization for real-valued averages: drop the first factor. -/
theorem avg_snd {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] (G : B → ℝ) :
    Probability.avg (fun z : A × B => G z.2) = Probability.avg G :=
  (avg_equiv (Equiv.prodComm A B) (fun z : B × A => G z.1)).trans
    (Probability.avg_product_right_const G)

/-- The plane and its parameters, together with the anchor parameter, present `(t₁, w)` as a
uniform pair. -/
theorem eventProb_planeParam [Fintype F] [DecidableEq F] [Nonempty F]
    {T : Type*} [Fintype T] [Nonempty T] (E : T → (Fin m → F) → Prop) :
    Probability.eventProb (fun z : PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × T) =>
        E z.2.2 (z.1.pointAt z.2.1)) =
      Probability.eventProb (fun z : (Fin m → F) × T => E z.2 z.1) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_left
      (fun z : PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × T) => E z.2.2 (z.1.pointAt z.2.1)),
    Probability.eventProb_prod_eq_avg_left (fun z : (Fin m → F) × T => E z.2 z.1)]
  have hinner : ∀ ct : (Fin 2 → F) × T,
      Probability.eventProb (fun ℘ : PCP.HarshaSudan.HSPlane F m => E ct.2 (℘.pointAt ct.1)) =
        Probability.eventProb (E ct.2) := fun ct => PCP.HarshaSudan.eventProb_pointAt ct.1 (E ct.2)
  calc
    Probability.avg (fun ct : (Fin 2 → F) × T =>
        Probability.eventProb (fun ℘ : PCP.HarshaSudan.HSPlane F m => E ct.2 (℘.pointAt ct.1)))
        = Probability.avg (fun ct : (Fin 2 → F) × T => Probability.eventProb (E ct.2)) :=
      Probability.avg_eq_of_const fun ct => hinner ct
    _ = Probability.avg (fun t : T => Probability.eventProb (E t)) :=
      avg_snd (A := Fin 2 → F) (fun t : T => Probability.eventProb (E t))

/-- `InnerSample` with the low-degree test's plane, its parameters, and the anchor parameter
isolated as the second factor. -/
def innerSampleTestEquiv (F : Type) [Field F] (m r₂ p a₂ : ℕ) :
    InnerSample F m r₂ p a₂ ≃
      (RandTape r₂ × (Fin p → (Fin m → F))) ×
        (PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × NonForcedParam F (a₂ + p))) where
  toFun t := ((t.inner, t.anchors), (t.plane, (t.coords, ⟨t.t₁, t.t₁_nonForced⟩)))
  invFun z := ⟨z.1.1, z.1.2, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Marginalization for case 2. An event in the anchor parameter and the tested point alone has
the probability it would have if those two were sampled uniformly and independently. -/
theorem eventProb_anchorAndPoint [Fintype F] [DecidableEq F] [Nonempty F] {r₂ p : ℕ}
    [Nonempty (NonForcedParam F (a₂ + p))]
    (E : NonForcedParam F (a₂ + p) → (Fin m → F) → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
        E ⟨t.t₁, t.t₁_nonForced⟩ (t.plane.pointAt t.coords)) =
      Probability.eventProb (fun z : (Fin m → F) × NonForcedParam F (a₂ + p) => E z.2 z.1) := by
  classical
  rw [Probability.eventProb_equiv (innerSampleTestEquiv F m r₂ p a₂)
    (fun t : InnerSample F m r₂ p a₂ => E ⟨t.t₁, t.t₁_nonForced⟩ (t.plane.pointAt t.coords))
    (fun z : (RandTape r₂ × (Fin p → (Fin m → F))) ×
      (PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × NonForcedParam F (a₂ + p))) =>
        E z.2.2.2 (z.2.1.pointAt z.2.2.1))
    (fun _ => Iff.rfl)]
  rw [eventProb_snd (A := RandTape r₂ × (Fin p → (Fin m → F)))
    (fun z : PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × NonForcedParam F (a₂ + p)) =>
      E z.2.2 (z.1.pointAt z.2.1))]
  exact eventProb_planeParam E

/-! ### Case 2's estimate, assembled

Everything above combines into the bound the soundness analysis asserts for its second case, on an
abstract prover `g` and target `target` — which is where §B.2 has the curve oracle's answer and
`f^{(j)}` restricted to the curve. -/

/-- The curve through the forced points, anchored at parameter `t` with value `w` there. -/
def curveOf (forced : Fin k → (Fin m → F)) (t : F) (w : Fin m → F) :
    Fin m → MvPolynomial (Fin 1) F :=
  PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial (Finset.univ : Finset (Fin (k + 1)))
    (curveCoord k t) (Fin.snoc forced w)

/-- The curve's value at the reference parameter `t₀` — the new coordinate. -/
def anchorValue (forced : Fin k → (Fin m → F)) (t₁ t₀ : F) (w : Fin m → F) : Fin m → F :=
  PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
    (curveCoord k t₁) (Fin.snoc forced w) t₀

theorem curveOf_reparam (forced : Fin k → (Fin m → F)) (t₁ t₀ : F) (w : Fin m → F)
    (hinj₁ : Set.InjOn (curveCoord k t₁) (Finset.univ : Finset (Fin (k + 1))))
    (hinj₀ : Set.InjOn (curveCoord k t₀) (Finset.univ : Finset (Fin (k + 1)))) :
    curveOf forced t₁ w = curveOf forced t₀ (anchorValue forced t₁ t₀ w) :=
  ppcptoInterpolatingCoordinatePolynomial_reparam forced w t₁ t₀ hinj₁ hinj₀
section CurveDegree

variable {F : Type} [Field F] {m k d : ℕ}

/-- Each coordinate of the interpolating curve through `k+1` prescribed points has degree at most
`k`. -/
theorem curveOf_totalDegree_le (forced : Fin k → (Fin m → F)) (t : NonForcedParam F k)
    (w : Fin m → F) (hforced : Function.Injective (forcedCoord F k)) (s : Fin m) :
    (curveOf forced t.1 w s).totalDegree ≤ k := by
  classical
  have h := PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial_totalDegree_le_pred_card
    (Finset.univ : Finset (Fin (k + 1))) (curveCoord k t.1) (Fin.snoc forced w)
    (curveCoord_injOn hforced t) s
  simpa [curveOf, Finset.card_univ] using h

/-- A degree-`d` polynomial restricted to the degree-`k` interpolating curve is a univariate
polynomial of degree at most `d·k`. -/
theorem bind₁_curveOf_totalDegree_le (forced : Fin k → (Fin m → F)) (t : NonForcedParam F k)
    (w : Fin m → F) (hforced : Function.Injective (forcedCoord F k))
    (j : MvPolynomial (Fin m) F) (hj : j.totalDegree ≤ d) :
    (MvPolynomial.bind₁ (curveOf forced t.1 w) j).totalDegree ≤ d * k := by
  classical
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (curveOf forced t.1 w) (curveOf_totalDegree_le forced t w hforced) j
  exact h.trans (Nat.mul_le_mul_right k hj)

/-- **Why the degree hypotheses must be restricted to the curves that occur.**

Quantified over *all* coordinate families `c`, a hypothesis
`∀ c j, j.totalDegree ≤ d → (bind₁ c j).totalDegree ≤ D` fails for every degree bound `D` as
soon as there is a variable to substitute for (`m ≥ 1`) and a degree to spend (`d ≥ 1`):
substituting `X 0 ^ (D+1)` for the variable `X 0` of `j = X 0` produces total degree `D + 1`.

A theorem assuming that hypothesis would be vacuous.  `case2_le` and the lemmas it uses impose
the bound only at `curveOf forced t w`, where `bind₁_curveOf_totalDegree_le` proves it with
`D = d * k`. -/
theorem not_forall_bind₁_totalDegree_le (D : ℕ) (hm : 0 < m) (hd : 0 < d) :
    ¬ ∀ (c : Fin m → MvPolynomial (Fin 1) F) (j : MvPolynomial (Fin m) F),
        j.totalDegree ≤ d → (MvPolynomial.bind₁ c j).totalDegree ≤ D := by
  intro h
  have hj : (MvPolynomial.X (⟨0, hm⟩ : Fin m) : MvPolynomial (Fin m) F).totalDegree ≤ d := by
    rw [MvPolynomial.totalDegree_X]
    exact hd
  have hbad := h (fun _ => (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) ^ (D + 1))
    (MvPolynomial.X ⟨0, hm⟩) hj
  rw [MvPolynomial.bind₁_X_right, MvPolynomial.totalDegree_X_pow] at hbad
  omega

end CurveDegree

/-- Swapping the two factors of a product sample space. -/
theorem eventProb_prodComm {A B : Type*} [Fintype A] [Fintype B] (E : A → B → Prop) :
    Probability.eventProb (fun z : A × B => E z.1 z.2) =
      Probability.eventProb (fun z : B × A => E z.2 z.1) :=
  Probability.eventProb_equiv (Equiv.prodComm A B) _ _ (fun _ => Iff.rfl)

/-- `eventProb` as a normalized count. -/
theorem eventProb_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E =
      (((Finset.univ : Finset Ω).filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  simp only [Probability.eventProb, Probability.avg]
  congr 1
  convert Finset.sum_boole (fun ω => E ω) Finset.univ using 3

/-- The number of parameters at which two distinct degree-`≤ D` univariate polynomials agree is
at most `D`.  This is `univariate_agree_eventProb_le` read as a count rather than a probability,
which is what the *restricted* parameter set of step 2 needs. -/
theorem card_agree_le [Fintype F] [DecidableEq F] [Nonempty F] {D : ℕ}
    (g h : MvPolynomial (Fin 1) F) (hne : g ≠ h)
    (hg : g.totalDegree ≤ D) (hh : h.totalDegree ≤ D) :
    (((Finset.univ : Finset F).filter (fun t : F =>
        MvPolynomial.eval (fun _ : Fin 1 => t) g =
          MvPolynomial.eval (fun _ : Fin 1 => t) h)).card : ℝ) ≤ (D : ℝ) := by
  classical
  have hprob := univariate_agree_eventProb_le g h hne hg hh
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hrw : Probability.eventProb (fun t : F => MvPolynomial.eval (fun _ : Fin 1 => t) g =
      MvPolynomial.eval (fun _ : Fin 1 => t) h) =
      (((Finset.univ : Finset F).filter (fun t : F =>
        MvPolynomial.eval (fun _ : Fin 1 => t) g =
          MvPolynomial.eval (fun _ : Fin 1 => t) h)).card : ℝ) / (Fintype.card F : ℝ) :=
    eventProb_eq_card_div _
  rw [hrw, div_le_div_iff_of_pos_right hcard] at hprob
  exact hprob

/-- **The root count on step 2's restricted parameter set.**  Sampling `t₁` away from the forced
nodes only shrinks the sample space, so the bound becomes `D` over the *restricted* count — the
paper's `kd/(|F|−k)`. -/
theorem univariate_agree_eventProb_le_sub [Fintype F] [DecidableEq F] [Nonempty F] {D k : ℕ}
    (g h : MvPolynomial (Fin 1) F) (hne : g ≠ h)
    (hg : g.totalDegree ≤ D) (hh : h.totalDegree ≤ D) :
    Probability.eventProb (fun t : NonForcedParam F k =>
        MvPolynomial.eval (fun _ : Fin 1 => t.1) g =
          MvPolynomial.eval (fun _ : Fin 1 => t.1) h) ≤
      (D : ℝ) / (Fintype.card (NonForcedParam F k) : ℝ) := by
  classical
  have hrw : Probability.eventProb (fun t : NonForcedParam F k =>
      MvPolynomial.eval (fun _ : Fin 1 => t.1) g =
        MvPolynomial.eval (fun _ : Fin 1 => t.1) h) =
      (((Finset.univ : Finset (NonForcedParam F k)).filter (fun t =>
        MvPolynomial.eval (fun _ : Fin 1 => t.1) g =
          MvPolynomial.eval (fun _ : Fin 1 => t.1) h)).card : ℝ) /
        (Fintype.card (NonForcedParam F k) : ℝ) :=
    eventProb_eq_card_div _
  rw [hrw]
  by_cases hpos : (0 : ℝ) < (Fintype.card (NonForcedParam F k) : ℝ)
  · rw [div_le_div_iff_of_pos_right hpos]
    refine le_trans ?_ (card_agree_le g h hne hg hh)
    have hmap : ∀ t ∈ (Finset.univ : Finset (NonForcedParam F k)).filter (fun t =>
        MvPolynomial.eval (fun _ : Fin 1 => t.1) g =
          MvPolynomial.eval (fun _ : Fin 1 => t.1) h),
        (t : F) ∈ (Finset.univ : Finset F).filter (fun x : F =>
          MvPolynomial.eval (fun _ : Fin 1 => x) g =
            MvPolynomial.eval (fun _ : Fin 1 => x) h) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    have hcnt := Finset.card_le_card_of_injOn (fun t : NonForcedParam F k => (t : F))
      hmap (fun a _ b _ hab => Subtype.ext hab)
    exact_mod_cast hcnt
  · have hzero : (Fintype.card (NonForcedParam F k) : ℝ) = 0 := by
      have := Nat.cast_nonneg (α := ℝ) (Fintype.card (NonForcedParam F k))
      linarith
    rw [hzero, div_zero, div_zero]

/-- At a fixed curve `c` the test is a root count, so its failure probability is at most `D` over
the restricted parameter count.

The degree hypotheses are imposed only at the curve `c` the statement is about; quantifying them
over all coordinate families would be contradictory, see `not_forall_bind₁_totalDegree_le`. -/
theorem curveTest_fixed_le [Fintype F] [DecidableEq F] [Nonempty F] {D : ℕ}
    (c : Fin m → MvPolynomial (Fin 1) F)
    (g target : (Fin m → MvPolynomial (Fin 1) F) → MvPolynomial (Fin 1) F)
    (hg : (g c).totalDegree ≤ D) (htar : (target c).totalDegree ≤ D) :
    Probability.eventProb (fun t : NonForcedParam F k =>
        MvPolynomial.eval (fun _ : Fin 1 => t.1) (g c) =
          MvPolynomial.eval (fun _ : Fin 1 => t.1) (target c) ∧ g c ≠ target c) ≤
      (D : ℝ) / (Fintype.card (NonForcedParam F k) : ℝ) := by
  classical
  by_cases hne : g c = target c
  · have hempty : ∀ t : NonForcedParam F k,
        (MvPolynomial.eval (fun _ : Fin 1 => t.1) (g c) =
          MvPolynomial.eval (fun _ : Fin 1 => t.1) (target c) ∧ g c ≠ target c) → False :=
      fun t h => h.2 hne
    have h0 := Probability.eventProb_mono hempty
    have hf : Probability.eventProb (fun _ : NonForcedParam F k => False) = 0 := Probability.eventProb_false
    have hnn := Probability.eventProb_nonneg (fun t : NonForcedParam F k =>
        MvPolynomial.eval (fun _ : Fin 1 => t.1) (g c) =
          MvPolynomial.eval (fun _ : Fin 1 => t.1) (target c) ∧ g c ≠ target c)
    have hle : Probability.eventProb (fun t : NonForcedParam F k =>
        MvPolynomial.eval (fun _ : Fin 1 => t.1) (g c) =
          MvPolynomial.eval (fun _ : Fin 1 => t.1) (target c) ∧ g c ≠ target c) = 0 := by
      linarith [h0, hnn, hf.le, hf.ge]
    rw [hle]
    positivity
  · refine (Probability.eventProb_mono (fun t h => h.1)).trans ?_
    exact univariate_agree_eventProb_le_sub (g c) (target c) hne hg htar

/-- **Case 2's estimate**, for an abstract curve prover `g` and target `target`.

The event is: the curve prover's answer agrees with the target at the anchor parameter, and yet
the two differ as polynomials.  The bound is `D` over the count of step 2's restricted parameter
set — the paper's `kd/(|F|−k)`.

The proof is this file's change of variables: reparameterize the curve by its value `v` at a
fixed reference parameter (`curveOf_reparam`), note `v` is then uniform and independent of `t₁`
(`eventProb_anchoredCurve_value`), swap the two averages, and apply the root count at fixed `v`.
Nondegeneracy is not a side condition: `t₁` ranges over `NonForcedParam`, so
`curveCoord_injOn` supplies it.

The two degree hypotheses are imposed only on the curves that occur,
`curveOf forced t w`.  Quantifying them over all coordinate families would be contradictory
(`not_forall_bind₁_totalDegree_le`); on those curves they are true and, for the target
`c ↦ bind₁ c j`, proved by `bind₁_curveOf_totalDegree_le`. -/
theorem curveTest_eventProb_le [Fintype F] [DecidableEq F] [Nonempty F]
    [Nonempty (NonForcedParam F k)] {D : ℕ}
    (forced : Fin k → (Fin m → F)) (t₀ : NonForcedParam F k)
    (hforced : Function.Injective (forcedCoord F k))
    (g target : (Fin m → MvPolynomial (Fin 1) F) → MvPolynomial (Fin 1) F)
    (hg : ∀ (t : NonForcedParam F k) (v : Fin m → F),
      (g (curveOf forced t.1 v)).totalDegree ≤ D)
    (htar : ∀ (t : NonForcedParam F k) (v : Fin m → F),
      (target (curveOf forced t.1 v)).totalDegree ≤ D) :
    Probability.eventProb (fun z : (Fin m → F) × NonForcedParam F k =>
        MvPolynomial.eval (fun _ : Fin 1 => z.2.1) (g (curveOf forced z.2.1 z.1)) =
          MvPolynomial.eval (fun _ : Fin 1 => z.2.1) (target (curveOf forced z.2.1 z.1)) ∧
        g (curveOf forced z.2.1 z.1) ≠ target (curveOf forced z.2.1 z.1)) ≤
      (D : ℝ) / (Fintype.card (NonForcedParam F k) : ℝ) := by
  classical
  set Bad : (Fin m → F) → NonForcedParam F k → Prop := fun v t =>
    MvPolynomial.eval (fun _ : Fin 1 => t.1) (g (curveOf forced t₀.1 v)) =
        MvPolynomial.eval (fun _ : Fin 1 => t.1) (target (curveOf forced t₀.1 v)) ∧
      g (curveOf forced t₀.1 v) ≠ target (curveOf forced t₀.1 v) with hBad
  have hinj₀ : Set.InjOn (curveCoord k t₀.1) (Finset.univ : Finset (Fin (k + 1))) :=
    curveCoord_injOn hforced t₀
  -- Step 1: reparameterize
  have hmono : ∀ z : (Fin m → F) × NonForcedParam F k,
      (MvPolynomial.eval (fun _ : Fin 1 => z.2.1) (g (curveOf forced z.2.1 z.1)) =
          MvPolynomial.eval (fun _ : Fin 1 => z.2.1) (target (curveOf forced z.2.1 z.1)) ∧
        g (curveOf forced z.2.1 z.1) ≠ target (curveOf forced z.2.1 z.1)) →
      Bad (anchorValue forced z.2.1 t₀.1 z.1) z.2 := by
    rintro ⟨w, t₁⟩ ⟨heq, hne⟩
    rw [hBad]
    rw [curveOf_reparam forced t₁.1 t₀.1 w (curveCoord_injOn hforced t₁) hinj₀] at heq hne
    exact ⟨heq, hne⟩
  refine (Probability.eventProb_mono hmono).trans ?_
  -- Step 2: condition on `t₁`, then change variables `w ↦ v` inside
  rw [Probability.eventProb_prod_eq_avg_left
    (fun z : (Fin m → F) × NonForcedParam F k => Bad (anchorValue forced z.2.1 t₀.1 z.1) z.2)]
  have hchange : ∀ t₁ : NonForcedParam F k,
      Probability.eventProb (fun w : Fin m → F => Bad (anchorValue forced t₁.1 t₀.1 w) t₁) =
        Probability.eventProb (fun v : Fin m → F => Bad v t₁) := by
    intro t₁
    exact eventProb_anchoredCurve_value forced t₁.1 t₀.1 (curveCoord_injOn hforced t₁)
      (fun i => by simpa [curveCoord_castSucc] using t₀.2 i) (fun v => Bad v t₁)
  rw [Probability.avg_eq_of_const hchange]
  -- Step 3: swap, so that `v` is outside and `t₁` inside
  rw [← Probability.eventProb_prod_eq_avg_left (fun z : (Fin m → F) × NonForcedParam F k => Bad z.1 z.2),
    eventProb_prodComm Bad,
    Probability.eventProb_prod_eq_avg_left (fun z : NonForcedParam F k × (Fin m → F) => Bad z.2 z.1)]
  -- Step 4: at fixed `v` the curve is fixed, so the root count applies
  refine (Probability.avg_le_avg (g := fun _ : Fin m → F =>
    (D : ℝ) / (Fintype.card (NonForcedParam F k) : ℝ)) ?_).trans ?_
  · intro v
    exact curveTest_fixed_le (curveOf forced t₀.1 v) g target (hg t₀ v) (htar t₀ v)
  · exact le_of_eq (Probability.avg_const _)

/-- **The marginalization, conditioned on the data that fixes the forced points.**

`V₂`'s random string and the block points determine the `k` forced points of the curve, so they
must be held fixed; what remains — the anchor parameter and the tested point — is uniform. -/
theorem eventProb_anchorAndPoint_cond [Fintype F] [DecidableEq F] [Nonempty F] {r₂ p : ℕ}
    [Nonempty (NonForcedParam F (a₂ + p))]
    (E : RandTape r₂ → (Fin p → (Fin m → F)) → NonForcedParam F (a₂ + p) →
      (Fin m → F) → Prop) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
        E t.inner t.anchors ⟨t.t₁, t.t₁_nonForced⟩ (t.plane.pointAt t.coords)) =
      Probability.avg (fun ia : RandTape r₂ × (Fin p → (Fin m → F)) =>
        Probability.eventProb (fun z : (Fin m → F) × NonForcedParam F (a₂ + p) =>
          E ia.1 ia.2 z.2 z.1)) := by
  classical
  rw [Probability.eventProb_equiv (innerSampleTestEquiv F m r₂ p a₂)
    (fun t : InnerSample F m r₂ p a₂ =>
      E t.inner t.anchors ⟨t.t₁, t.t₁_nonForced⟩ (t.plane.pointAt t.coords))
    (fun z : (RandTape r₂ × (Fin p → (Fin m → F))) ×
      (PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × NonForcedParam F (a₂ + p))) =>
        E z.1.1 z.1.2 z.2.2.2 (z.2.1.pointAt z.2.2.1))
    (fun _ => Iff.rfl)]
  rw [eventProb_prodComm (fun ia : RandTape r₂ × (Fin p → (Fin m → F))
      => fun tst : PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × NonForcedParam F (a₂ + p)) =>
        E ia.1 ia.2 tst.2.2 (tst.1.pointAt tst.2.1)),
    Probability.eventProb_prod_eq_avg_left
      (fun z : (PCP.HarshaSudan.HSPlane F m × ((Fin 2 → F) × NonForcedParam F (a₂ + p))) ×
        (RandTape r₂ × (Fin p → (Fin m → F))) =>
          E z.2.1 z.2.2 z.1.2.2 (z.1.1.pointAt z.1.2.1))]
  exact Probability.avg_eq_of_const fun ia => eventProb_planeParam (fun t w => E ia.1 ia.2 t w)

end Reparam

/-! ## Case 2 for the composed verifier -/

section Case2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Nonempty F]
  {Stmt Q : Type*} {m a₂ d r r₂ p : ℕ}

omit [Fintype F] [DecidableEq F] [Nonempty F] in
/-- Evaluating `f^{(j)}` restricted to the curve is evaluating `f^{(j)}` on the curve. -/
theorem eval_bind₁_curve (c : Fin m → MvPolynomial (Fin 1) F) (j : MvPolynomial (Fin m) F)
    (u : F) :
    MvPolynomial.eval (fun _ : Fin 1 => u) (MvPolynomial.bind₁ c j) =
      MvPolynomial.eval (fun s => MvPolynomial.eval (fun _ : Fin 1 => u) (c s)) j := by
  rw [PCP.HarshaSudan.eval_bind₁']

/-- **Case 2 of §B.2's soundness analysis**, for the composed verifier.

The event is the part of acceptance the case uses: the point answer equals the curve's value at
the anchor (6(b)), the point answer is explained by `f^{(j)}` (the case's standing assumption),
and yet the curve is not consistent with `f^{(j)}`.

There is no nondegeneracy side condition: step 2 samples `t₁` off the forced nodes, so
`NonForcedParam` carries it and `curveCoord_injOn` supplies it.

The common degree bound is the paper's `kd`, here `d * (a₂ + p)`: the curve oracle
is required to answer degree-`kd` polynomials on the curves that occur, and the restriction of
the degree-`d` polynomial `f^{(j)}` to a degree-`k` curve has degree at most `kd` by
`bind₁_curveOf_totalDegree_le`.  The bound is `kd`
over the restricted parameter count, i.e. `kd/(|F|−k)`. -/
theorem case2_le [Nonempty (NonForcedParam F (a₂ + p))]
    (V₂ : CircuitVerifier F Stmt m a₂ r₂)
    (ρ : PCP.HarshaSudan.AroraSafra.BlockProjection F m p)
    (circuit : RandTape r → Stmt)
    (π : ComposedProvers F Q m r a₂ p) (R : RandTape r)
    (j : MvPolynomial (Fin m) F) (t₀ : NonForcedParam F (a₂ + p))
    (hforced : Function.Injective (forcedCoord F (a₂ + p)))
    (hgdeg : ∀ (forced : Fin (a₂ + p) → (Fin m → F)) (t : NonForcedParam F (a₂ + p))
      (w : Fin m → F), (π.curves R (curveOf forced t.1 w)).totalDegree ≤ d * (a₂ + p))
    (hjdeg : j.totalDegree ≤ d) :
    Probability.eventProb (fun t : InnerSample F m r₂ p a₂ =>
        π.point R (t.toComposed R).ldtPoint =
          curveValue V₂ ρ circuit π (t.toComposed R) t.t₁ ∧
        π.point R (t.toComposed R).ldtPoint =
          MvPolynomial.eval ((t.toComposed R).ldtPoint) j ∧
        ¬ CurveConsistent V₂ ρ circuit π R j t) ≤
      ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ) := by
  classical
  have hcurve : ∀ t : InnerSample F m r₂ p a₂,
      composedCurve V₂ ρ circuit (t.toComposed R) =
        curveOf (Fin.append (V₂.queries (circuit R) t.inner)
          (fun i => ρ.rho i (t.anchors i))) t.t₁ (t.plane.pointAt t.coords) := fun _ => rfl
  have hsub : ∀ t : InnerSample F m r₂ p a₂,
      (π.point R (t.toComposed R).ldtPoint =
          curveValue V₂ ρ circuit π (t.toComposed R) t.t₁ ∧
        π.point R (t.toComposed R).ldtPoint =
          MvPolynomial.eval ((t.toComposed R).ldtPoint) j ∧
        ¬ CurveConsistent V₂ ρ circuit π R j t) →
      (MvPolynomial.eval (fun _ : Fin 1 => t.t₁)
            (π.curves R (curveOf (Fin.append (V₂.queries (circuit R) t.inner)
              (fun i => ρ.rho i (t.anchors i))) t.t₁ (t.plane.pointAt t.coords))) =
          MvPolynomial.eval (fun _ : Fin 1 => t.t₁)
            (MvPolynomial.bind₁ (curveOf (Fin.append (V₂.queries (circuit R) t.inner)
              (fun i => ρ.rho i (t.anchors i))) t.t₁ (t.plane.pointAt t.coords)) j) ∧
        π.curves R (curveOf (Fin.append (V₂.queries (circuit R) t.inner)
            (fun i => ρ.rho i (t.anchors i))) t.t₁ (t.plane.pointAt t.coords)) ≠
          MvPolynomial.bind₁ (curveOf (Fin.append (V₂.queries (circuit R) t.inner)
            (fun i => ρ.rho i (t.anchors i))) t.t₁ (t.plane.pointAt t.coords)) j) := by
    rintro t ⟨h6b, hagree, hncons⟩
    have hnd : Set.InjOn (curveCoord (a₂ + p) t.t₁) (Finset.univ : Finset (Fin (a₂ + p + 1))) :=
      curveCoord_injOn hforced ⟨t.t₁, t.t₁_nonForced⟩
    have hanchor : (fun s => MvPolynomial.eval (fun _ : Fin 1 => t.t₁)
        (composedCurve V₂ ρ circuit (t.toComposed R) s)) = (t.toComposed R).ldtPoint := by
      have h := PCP.MRAlmostLinear.ppcptoInterpolatingCurve_eval_node
        (Finset.univ : Finset (Fin (a₂ + p + 1))) (curveCoord (a₂ + p) t.t₁)
        (composedCurvePoints V₂ ρ circuit (t.toComposed R)) hnd
        (Finset.mem_univ (Fin.last (a₂ + p)))
      rw [curveCoord_last] at h
      show PCP.MRAlmostLinear.ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (a₂ + p + 1)))
        (curveCoord (a₂ + p) t.t₁) (composedCurvePoints V₂ ρ circuit (t.toComposed R)) t.t₁ = _
      rw [h, composedCurvePoints, curvePoints_anchor]
    refine ⟨?_, ?_⟩
    · rw [← hcurve t, eval_bind₁_curve, hanchor, ← hagree]
      exact h6b.symm
    · rw [← hcurve t]
      intro hEq
      refine hncons ?_
      intro u
      show MvPolynomial.eval (fun _ : Fin 1 => u)
        (π.curves R (composedCurve V₂ ρ circuit (t.toComposed R))) = _
      rw [hEq, eval_bind₁_curve]
      rfl
  refine (Probability.eventProb_mono hsub).trans ?_
  rw [eventProb_anchorAndPoint_cond (m := m) (r₂ := r₂) (p := p) (a₂ := a₂)
    (fun inner anchors t₁ w =>
      MvPolynomial.eval (fun _ : Fin 1 => t₁.1)
          (π.curves R (curveOf (Fin.append (V₂.queries (circuit R) inner)
            (fun i => ρ.rho i (anchors i))) t₁.1 w)) =
        MvPolynomial.eval (fun _ : Fin 1 => t₁.1)
          (MvPolynomial.bind₁ (curveOf (Fin.append (V₂.queries (circuit R) inner)
            (fun i => ρ.rho i (anchors i))) t₁.1 w) j) ∧
      π.curves R (curveOf (Fin.append (V₂.queries (circuit R) inner)
          (fun i => ρ.rho i (anchors i))) t₁.1 w) ≠
        MvPolynomial.bind₁ (curveOf (Fin.append (V₂.queries (circuit R) inner)
          (fun i => ρ.rho i (anchors i))) t₁.1 w) j)]
  refine (Probability.avg_le_avg
    (g := fun _ : RandTape r₂ × (Fin p → (Fin m → F)) =>
      ((d * (a₂ + p) : ℕ) : ℝ) / (Fintype.card (NonForcedParam F (a₂ + p)) : ℝ)) ?_).trans
    (le_of_eq (Probability.avg_const _))
  intro ia
  exact curveTest_eventProb_le
    (Fin.append (V₂.queries (circuit R) ia.1) (fun i => ρ.rho i (ia.2 i))) t₀ hforced
    (fun c => π.curves R c) (fun c => MvPolynomial.bind₁ c j)
    (hgdeg (Fin.append (V₂.queries (circuit R) ia.1) (fun i => ρ.rho i (ia.2 i))))
    (fun t w => bind₁_curveOf_totalDegree_le
      (Fin.append (V₂.queries (circuit R) ia.1) (fun i => ρ.rho i (ia.2 i))) t w hforced j hjdeg)

end Case2

end

end AroraSudan
end
end PCP.HarshaSudan
