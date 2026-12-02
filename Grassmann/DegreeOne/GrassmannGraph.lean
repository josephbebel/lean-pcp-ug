import Grassmann.DegreeOne.Basic
import Grassmann.Affine.Flat.Carrier
import Grassmann.Affine.Flat.QuotientCounts
import Grassmann.Affine.Graph.Adjacency
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Data.ZMod.Basic

/-!
# Boolean degree-one functions on Grassmann graphs

The quotient-fibre calculations and induction step from Section 4 of Filmus
and Ihringer's *Boolean degree 1 functions on some classical association
schemes*. This module proves the classification for the four-dimensional binary
case and gives the duality of planes and codimension-two subspaces.
-/

namespace Grassmann.DegreeOne

namespace GrassmannGraph

open Grassmann.Affine

noncomputable section

open scoped Classical BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **`p^+`**: the indicator that the point `p` lies inside the `k`-space `S`. This is the
coordinate-indicator family for `IsBooleanDegreeOne` on Grassmann graphs (points play the role
that ground-set elements play for Johnson graphs). -/
def pointIndicator {k : ℕ} (p : LinFlat K V 1) : LinFlat K V k → ℝ :=
  fun S => if p.carrier ≤ S.carrier then 1 else 0

/-- **`π^+`**: the indicator that the `k`-space `S` lies inside the hyperplane-type flat `π`
(a flat of any fixed dimension `h`; `π` is a hyperplane, i.e. `h + 1 = Module.finrank K
V`, in every use below). -/
def hyperplaneIndicator {h k : ℕ} (π : LinFlat K V h) : LinFlat K V k → ℝ :=
  fun S => if S.carrier ≤ π.carrier then 1 else 0

/-- **`(p ∨ π)^+`**: the indicator that `S` contains `p` or lies inside `π`. -/
def pointOrHyperplaneIndicator {h k : ℕ} (p : LinFlat K V 1) (π : LinFlat K V h) :
    LinFlat K V k → ℝ :=
  fun S => if p.carrier ≤ S.carrier ∨ S.carrier ≤ π.carrier then 1 else 0

/-- **Trivial Grassmann Boolean degree-1 function** (paper §4, list (a)-(d) before
Theorem 4.1).

`f` on `k`-spaces of an `n`-dimensional `V` is trivial if `f` or `1 - f` is one of: the constant
`1`, a point indicator `p^+`, a hyperplane indicator `π^+`, or `p^+ ∨ π^+` for a point `p` and
hyperplane `π` with `p ⊄ π`. -/
def IsTrivial {n k : ℕ} (_hn : Module.finrank K V = n) (f : LinFlat K V k → ℝ) : Prop :=
  (f = fun _ => (1 : ℝ)) ∨ (f = fun _ => (0 : ℝ)) ∨
  (∃ p : LinFlat K V 1, f = pointIndicator p ∨ f = fun S => 1 - pointIndicator p S) ∨
  (∃ π : LinFlat K V (n - 1), f = hyperplaneIndicator π ∨ f = fun S => 1 - hyperplaneIndicator π S) ∨
  (∃ (p : LinFlat K V 1) (π : LinFlat K V (n - 1)), ¬ (p.carrier ≤ π.carrier) ∧
      (f = pointOrHyperplaneIndicator p π ∨ f = fun S => 1 - pointOrHyperplaneIndicator p π S))

variable [Fintype V]

/-- **Coordinate restriction `f_a`** (§4): the fiber of `f` at a point `a`, i.e. the restriction
of `f` to `k`-spaces through `a`. This is literally the restriction along the inclusion
`LinFlat.Above a k ↪ LinFlat K V k`; the paper's further identification of `Above a k` with the
Grassmannian of `(k-1)`-spaces of `V ⧸ a.carrier` is used through `quotientFiber`. -/
def fiberThrough {k : ℕ} (a : LinFlat K V 1) (f : LinFlat K V k → ℝ) :
    LinFlat.Above a k → ℝ :=
  fun H => f H.val

/-! ### Quotient transport for a point fiber

The following lemmas are the algebraic part of the paper's quotient-fiber step.  An ambient
point different from the anchor maps to a quotient point; several ambient points can map to the
same quotient point, so the coefficient transport explicitly groups the finite sum by fibers of
that map. -/

theorem pointCarrier_inf_eq_bot_of_ne {p a : LinFlat K V 1} (hpa : p ≠ a) :
    p.carrier ⊓ a.carrier = ⊥ := by
  have hle : p.carrier ⊓ a.carrier ≤ p.carrier := inf_le_left
  have hdimle : Module.finrank K ((p.carrier ⊓ a.carrier : Submodule K V)) ≤ 1 := by
    simpa [p.finrank_eq] using Submodule.finrank_mono hle
  rcases Nat.eq_zero_or_pos (Module.finrank K ((p.carrier ⊓ a.carrier : Submodule K V))) with
    hzero | hpos
  · exact (Submodule.finrank_eq_zero.mp hzero)
  · have hone : Module.finrank K ((p.carrier ⊓ a.carrier : Submodule K V)) = 1 := by
      omega
    have hinf_eq_p : p.carrier ⊓ a.carrier = p.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      simpa [p.finrank_eq] using hone
    have hp_le_a : p.carrier ≤ a.carrier := by
      rw [← hinf_eq_p]
      exact inf_le_right
    have hpa_carrier : p.carrier = a.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hp_le_a
      rw [p.finrank_eq, a.finrank_eq]
    exact False.elim (hpa (LinFlat.ext hpa_carrier))

/-- The ambient point coordinates different from a fixed anchor. -/
abbrev PointAway (a : LinFlat K V 1) := {p : LinFlat K V 1 // p ≠ a}

instance pointAwayFintype (a : LinFlat K V 1) : Fintype (PointAway a) := by
  classical
  exact Fintype.ofInjective (fun p : PointAway a => p.1) Subtype.coe_injective

/-- Quotient map restricted to an ambient point different from the anchor. -/
def quotientPointMap (a : LinFlat K V 1) (p : PointAway a) :
    p.1.carrier →ₗ[K] V ⧸ a.carrier :=
  a.carrier.mkQ.comp p.1.carrier.subtype

/-- The quotient point induced by an ambient point away from the anchor. -/
def quotientPoint (a : LinFlat K V 1) (p : PointAway a) :
    LinFlat K (V ⧸ a.carrier) 1 where
  carrier := LinearMap.range (quotientPointMap a p)
  finrank_eq := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (quotientPointMap a p)
    have hker : LinearMap.ker (quotientPointMap a p) = ⊥ := by
      ext x
      constructor
      · intro hx
        have hxa : (x.1 : V) ∈ a.carrier := by
          apply (Submodule.Quotient.mk_eq_zero a.carrier).mp
          exact hx
        have hxin : (x.1 : V) ∈ p.1.carrier ⊓ a.carrier := ⟨x.2, hxa⟩
        have hxbot : (x.1 : V) ∈ (⊥ : Submodule K V) := by
          rw [← pointCarrier_inf_eq_bot_of_ne p.2]
          exact hxin
        have hxzero : (x.1 : V) = 0 := by simpa using hxbot
        exact Subtype.ext hxzero
      · intro hx
        have hxzero : (x : p.1.carrier) = 0 := by simpa using hx
        subst x
        simp
    have hzero : Module.finrank K (⊥ : Submodule K p.1.carrier) = 0 := by simp
    have hsum' := hsum
    rw [hker, hzero, p.1.finrank_eq] at hsum'
    omega

/-- Incidence with an ambient point is exactly incidence with its quotient point. -/
theorem quotientPoint_incidence {k : ℕ} (a : LinFlat K V 1) (p : PointAway a)
    (H : LinFlat.Above a k) :
    p.1.carrier ≤ H.1.carrier ↔
      (quotientPoint a p).carrier ≤ (LinFlat.aboveToQuotient a H).carrier := by
  constructor
  · intro hpH z hz
    rcases LinearMap.mem_range.mp hz with ⟨x, hx⟩
    have hxP : (x : V) ∈ p.1.carrier := x.2
    have hxH : (x : V) ∈ H.1.carrier := hpH hxP
    exact LinearMap.mem_range.mpr ⟨⟨x, hxH⟩, hx⟩
  · intro hq x hxP
    have hqmem : a.carrier.mkQ x ∈ (quotientPoint a p).carrier := by
      exact LinearMap.mem_range.mpr ⟨⟨x, hxP⟩, rfl⟩
    have hqrange : a.carrier.mkQ x ∈
        LinearMap.range (LinFlat.aboveQuotientMap a H) := hq hqmem
    rcases LinearMap.mem_range.mp hqrange with ⟨y, hy⟩
    have hyH : (y : V) ∈ H.1.carrier := y.2
    have hxy : (x : V) - (y : V) ∈ a.carrier := by
      apply (Submodule.Quotient.eq a.carrier).mp
      exact hy.symm
    have hsum : (x : V) = (y : V) + ((x : V) - (y : V)) := by
      abel
    rw [hsum]
    exact H.1.carrier.add_mem hyH (H.2 hxy)

theorem quotientPoint_indicator_eval {k : ℕ} (a : LinFlat K V 1) (p : PointAway a)
    (H : LinFlat.Above a k) :
    pointIndicator p.1 H.1 =
      pointIndicator (K := K) (V := V ⧸ a.carrier) (quotientPoint a p)
        (LinFlat.aboveToQuotient a H) := by
  by_cases hp : p.1.carrier ≤ H.1.carrier
  · have hq := (quotientPoint_incidence a p H).mp hp
    simp [pointIndicator, hp, hq]
  · have hq : ¬ (quotientPoint a p).carrier ≤
        (LinFlat.aboveToQuotient a H).carrier :=
      fun h => hp ((quotientPoint_incidence a p H).mpr h)
    simp [pointIndicator, hp, hq]

/-- Coefficients obtained by grouping all ambient points which induce one quotient point. -/
def quotientCoefficient {a : LinFlat K V 1} (coeff : LinFlat K V 1 → ℝ)
    (q : LinFlat K (V ⧸ a.carrier) 1) : ℝ :=
  ∑ p : PointAway a, if quotientPoint a p = q then coeff p.1 else 0

theorem sum_quotientPoint_coefficients {a : LinFlat K V 1}
    (coeff : LinFlat K V 1 → ℝ)
    {k : ℕ} (Q : LinFlat K (V ⧸ a.carrier) (k - 1)) :
    (∑ q, quotientCoefficient coeff q *
        pointIndicator (K := K) (V := V ⧸ a.carrier) q Q) =
      ∑ p : PointAway a, coeff p.1 *
        pointIndicator (K := K) (V := V ⧸ a.carrier) (quotientPoint a p) Q := by
  unfold quotientCoefficient
  calc
    (∑ q, (∑ p : PointAway a, if quotientPoint a p = q then coeff p.1 else 0) *
        pointIndicator (K := K) (V := V ⧸ a.carrier) q Q) =
        ∑ q, ∑ p : PointAway a,
          (if quotientPoint a p = q then coeff p.1 else 0) *
            pointIndicator (K := K) (V := V ⧸ a.carrier) q Q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_mul]
    _ = ∑ q, ∑ p ∈ (Finset.univ : Finset (PointAway a)) with
        quotientPoint a p = q, coeff p.1 *
          pointIndicator (K := K) (V := V ⧸ a.carrier) q Q := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : quotientPoint a p = q <;> simp [h]
    _ = ∑ q, ∑ p ∈ (Finset.univ : Finset (PointAway a)) with
        quotientPoint a p = q, coeff p.1 *
          pointIndicator (K := K) (V := V ⧸ a.carrier) (quotientPoint a p) Q := by
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro p hp
      have hpq : quotientPoint a p = q := by simpa using hp
      rw [hpq]
    _ = ∑ p : PointAway a, coeff p.1 *
        pointIndicator (K := K) (V := V ⧸ a.carrier) (quotientPoint a p) Q := by
      exact Finset.sum_fiberwise (Finset.univ : Finset (PointAway a))
        (fun p => quotientPoint a p)
        (fun p => coeff p.1 *
          pointIndicator (K := K) (V := V ⧸ a.carrier) (quotientPoint a p) Q)

/-- Restricting to subspaces through a point preserves Boolean degree one after quotienting. -/
def quotientFiber {k : ℕ} (hk : 1 ≤ k) (a : LinFlat K V 1)
    (f : LinFlat K V k → ℝ) :
    LinFlat K (V ⧸ a.carrier) (k - 1) → ℝ :=
  fun Q => f (LinFlat.quotientToAbove hk a Q).1

theorem isBooleanDegreeOne_quotientFiber [Fintype K] {k : ℕ} (hk : 1 ≤ k)
    (a : LinFlat K V 1) {f : LinFlat K V k → ℝ}
    (hf : IsBooleanDegreeOne (pointIndicator (K := K) (V := V) (k := k)) f) :
    IsBooleanDegreeOne
      (pointIndicator (K := K) (V := V ⧸ a.carrier) (k := k - 1))
      (quotientFiber hk a f) := by
  classical
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let coeff' : LinFlat K (V ⧸ a.carrier) 1 → ℝ := quotientCoefficient coeff
  refine ⟨fun Q => ?_, c + coeff a, coeff', fun Q => ?_⟩
  · exact hbool _
  · let H := LinFlat.quotientToAbove hk a Q
    have hQ : quotientFiber hk a f Q = f H.1 := rfl
    rw [hQ, heq]
    have haind : pointIndicator a H.1 = 1 := by
      simp [pointIndicator, H.2]
    have hsumAway :
        ∑ p ∈ ({a} : Finset (LinFlat K V 1))ᶜ,
            coeff p * pointIndicator p H.1 =
          ∑ p : PointAway a, coeff p.1 * pointIndicator p.1 H.1 := by
      rw [Finset.sum_subtype (p := fun p : LinFlat K V 1 => p ≠ a)
        (({a} : Finset (LinFlat K V 1))ᶜ) (fun p => by simp)]
    rw [Fintype.sum_eq_add_sum_compl a
      (fun p => coeff p * pointIndicator p H.1), haind, hsumAway]
    have hsumEval :
        (∑ p : PointAway a, coeff p.1 * pointIndicator p.1 H.1) =
          ∑ p : PointAway a, coeff p.1 *
            pointIndicator (K := K) (V := V ⧸ a.carrier) (quotientPoint a p)
              (LinFlat.aboveToQuotient a H) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [quotientPoint_indicator_eval a p H]
    rw [hsumEval]
    rw [← sum_quotientPoint_coefficients coeff (LinFlat.aboveToQuotient a H)]
    rw [LinFlat.aboveToQuotient_right_inverse hk a Q]
    ring

/-! ### Quotient-to-ambient fiber transport

These are the paper's direct incidence transport steps: a quotient coordinate on the fiber
through `a` is represented by an ambient point different from `a`, while a quotient hyperplane
lifts to an ambient hyperplane containing `a`. -/

theorem exists_quotientPoint_lift (a : LinFlat K V 1)
    (q : LinFlat K (V ⧸ a.carrier) 1) :
    ∃ (p : LinFlat K V 1) (hp : p ≠ a), quotientPoint a ⟨p, hp⟩ = q := by
  let H₂ : LinFlat.Above a 2 := LinFlat.quotientToAbove (by omega) a q
  have hnotle : ¬H₂.1.carrier ≤ a.carrier := by
    intro hle
    have hdim := Submodule.finrank_mono hle
    rw [H₂.1.finrank_eq, a.finrank_eq] at hdim
    omega
  have hv : ∃ v : V, v ∈ H₂.1.carrier ∧ v ∉ a.carrier := by
    by_contra hnone
    apply hnotle
    intro v hvH
    by_contra hva
    exact hnone ⟨v, hvH, hva⟩
  rcases hv with ⟨v, hvH, hva⟩
  have hv0 : v ≠ 0 := by
    intro hv0
    apply hva
    rw [hv0]
    exact a.carrier.zero_mem
  let p : LinFlat K V 1 := {
    carrier := Submodule.span K ({v} : Set V)
    finrank_eq := by rw [finrank_span_singleton hv0]
  }
  have hpH : p.carrier ≤ H₂.1.carrier := by
    exact (Submodule.span_singleton_le_iff_mem v H₂.1.carrier).2 hvH
  have hpne : p ≠ a := by
    intro hpa
    apply hva
    have hvp : v ∈ p.carrier := Submodule.subset_span (Set.mem_singleton v)
    rw [hpa] at hvp
    exact hvp
  have hEq : quotientPoint a ⟨p, hpne⟩ = q := by
    apply LinFlat.ext
    have hrange : (quotientPoint a ⟨p, hpne⟩).carrier =
        (LinFlat.aboveToQuotient a H₂).carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
      · intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact LinearMap.mem_range.mpr ⟨⟨(x : V), hpH x.2⟩, rfl⟩
      · rw [(quotientPoint a ⟨p, hpne⟩).finrank_eq,
          (LinFlat.aboveToQuotient a H₂).finrank_eq]
    exact hrange.trans (by
      dsimp [H₂]
      exact congrArg (fun R => R.carrier)
        (LinFlat.aboveToQuotient_right_inverse (t := 1) (h := 2) (by omega) a q))
  exact ⟨p, hpne, hEq⟩

theorem pointIndicator_quotient_fiber_lift {k : ℕ} (hk : 1 ≤ k)
    (a : LinFlat K V 1) (q : LinFlat K (V ⧸ a.carrier) 1)
    (f : LinFlat K V k → ℝ)
    (hg : quotientFiber hk a f = pointIndicator q) :
    ∃ p : LinFlat K V 1, p ≠ a ∧
      ∀ H : LinFlat.Above a k, f H.1 = pointIndicator p H.1 := by
  obtain ⟨p, hpne, hEq⟩ := exists_quotientPoint_lift a q
  refine ⟨p, hpne, ?_⟩
  intro H
  have hleft := LinFlat.aboveToQuotient_left_inverse hk a H
  have hqeval := quotientPoint_indicator_eval a ⟨p, hpne⟩ H
  rw [hEq] at hqeval
  have hqf : quotientFiber hk a f (LinFlat.aboveToQuotient a H) = f H.1 := by
    dsimp [quotientFiber]
    rw [hleft]
  calc
    f H.1 = quotientFiber hk a f (LinFlat.aboveToQuotient a H) := hqf.symm
    _ = pointIndicator q (LinFlat.aboveToQuotient a H) := by rw [hg]
    _ = pointIndicator p H.1 := hqeval.symm

theorem hyperplaneIndicator_quotient_fiber_lift {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : LinFlat K V 1) (πq : LinFlat K (V ⧸ a.carrier) ((n - 1) - 1))
    (f : LinFlat K V k → ℝ)
    (hg : quotientFiber hk a f = hyperplaneIndicator πq) :
    ∃ π : LinFlat K V (n - 1), a.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above a k, f H.1 = hyperplaneIndicator π H.1 := by
  let πA : LinFlat.Above a (n - 1) :=
    LinFlat.quotientToAbove (t := 1) (h := n - 1) (by omega) a πq
  let π : LinFlat K V (n - 1) := πA.1
  have haπ : a.carrier ≤ π.carrier := πA.2
  have hinc : ∀ H : LinFlat.Above a k,
      (LinFlat.aboveToQuotient a H).carrier ≤ πq.carrier ↔ H.1.carrier ≤ π.carrier := by
    intro H
    constructor
    · intro hQ x hxH
      have hxQ : a.carrier.mkQ x ∈ (LinFlat.aboveToQuotient a H).carrier := by
        exact LinearMap.mem_range.mpr ⟨⟨x, hxH⟩, rfl⟩
      have hxπq : a.carrier.mkQ x ∈ πq.carrier := hQ hxQ
      change a.carrier.mkQ x ∈ πq.carrier
      exact hxπq
    · intro hπ x hxQ
      rcases LinearMap.mem_range.mp hxQ with ⟨y, hyx⟩
      have hyπ : (y : V) ∈ π.carrier := hπ y.2
      have hyq : (LinFlat.aboveQuotientMap a H) y ∈ πq.carrier := by
        change a.carrier.mkQ (y : V) ∈ πq.carrier
        exact hyπ
      rw [hyx] at hyq
      exact hyq
  refine ⟨π, haπ, ?_⟩
  intro H
  have hleft := LinFlat.aboveToQuotient_left_inverse hk a H
  have hqf : quotientFiber hk a f (LinFlat.aboveToQuotient a H) = f H.1 := by
    dsimp [quotientFiber]
    rw [hleft]
  by_cases hQ : (LinFlat.aboveToQuotient a H).carrier ≤ πq.carrier
  · have hπ : H.1.carrier ≤ π.carrier := (hinc H).mp hQ
    calc
      f H.1 = quotientFiber hk a f (LinFlat.aboveToQuotient a H) := hqf.symm
      _ = hyperplaneIndicator πq (LinFlat.aboveToQuotient a H) := by rw [hg]
      _ = 1 := by simp [hyperplaneIndicator, hQ]
      _ = hyperplaneIndicator π H.1 := by simp [hyperplaneIndicator, hπ]
  · have hπ : ¬H.1.carrier ≤ π.carrier := fun h => hQ ((hinc H).mpr h)
    calc
      f H.1 = quotientFiber hk a f (LinFlat.aboveToQuotient a H) := hqf.symm
      _ = hyperplaneIndicator πq (LinFlat.aboveToQuotient a H) := by rw [hg]
      _ = 0 := by simp [hyperplaneIndicator, hQ]
      _ = hyperplaneIndicator π H.1 := by simp [hyperplaneIndicator, hπ]

theorem pointOrHyperplaneIndicator_quotient_fiber_lift {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : LinFlat K V 1) (q : LinFlat K (V ⧸ a.carrier) 1)
    (πq : LinFlat K (V ⧸ a.carrier) ((n - 1) - 1))
    (hqπq : ¬q.carrier ≤ πq.carrier)
    (f : LinFlat K V k → ℝ)
    (hg : quotientFiber hk a f = pointOrHyperplaneIndicator q πq) :
    ∃ p : LinFlat K V 1, ∃ π : LinFlat K V (n - 1), p ≠ a ∧
      a.carrier ≤ π.carrier ∧ ¬p.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above a k, f H.1 = pointOrHyperplaneIndicator p π H.1 := by
  obtain ⟨p, hpne, hEq⟩ := exists_quotientPoint_lift a q
  let πA : LinFlat.Above a (n - 1) :=
    LinFlat.quotientToAbove (t := 1) (h := n - 1) (by omega) a πq
  let π : LinFlat K V (n - 1) := πA.1
  have haπ : a.carrier ≤ π.carrier := πA.2
  have hinc : ∀ H : LinFlat.Above a k,
      (LinFlat.aboveToQuotient a H).carrier ≤ πq.carrier ↔ H.1.carrier ≤ π.carrier := by
    intro H
    constructor
    · intro hQ x hxH
      have hxQ : a.carrier.mkQ x ∈ (LinFlat.aboveToQuotient a H).carrier := by
        exact LinearMap.mem_range.mpr ⟨⟨x, hxH⟩, rfl⟩
      have hxπq : a.carrier.mkQ x ∈ πq.carrier := hQ hxQ
      change a.carrier.mkQ x ∈ πq.carrier
      exact hxπq
    · intro hπ x hxQ
      rcases LinearMap.mem_range.mp hxQ with ⟨y, hyx⟩
      have hyπ : (y : V) ∈ π.carrier := hπ y.2
      have hyq : (LinFlat.aboveQuotientMap a H) y ∈ πq.carrier := by
        change a.carrier.mkQ (y : V) ∈ πq.carrier
        exact hyπ
      rw [hyx] at hyq
      exact hyq
  have hpnotπ : ¬p.carrier ≤ π.carrier := by
    intro hpπ
    apply hqπq
    rw [← hEq]
    intro y hy
    rcases hy with ⟨x, hxy⟩
    have hyq : (quotientPointMap a ⟨p, hpne⟩ x) ∈ πq.carrier := by
      change a.carrier.mkQ (x : V) ∈ πq.carrier
      exact hpπ x.2
    rw [hxy] at hyq
    exact hyq
  refine ⟨p, π, hpne, haπ, hpnotπ, ?_⟩
  intro H
  have hleft := LinFlat.aboveToQuotient_left_inverse hk a H
  have hqf : quotientFiber hk a f (LinFlat.aboveToQuotient a H) = f H.1 := by
    dsimp [quotientFiber]
    rw [hleft]
  have hpoint : q.carrier ≤ (LinFlat.aboveToQuotient a H).carrier ↔
      p.carrier ≤ H.1.carrier := by
    rw [← hEq]
    exact (quotientPoint_incidence a ⟨p, hpne⟩ H).symm
  have hhyper : (LinFlat.aboveToQuotient a H).carrier ≤ πq.carrier ↔
      H.1.carrier ≤ π.carrier := hinc H
  calc
    f H.1 = quotientFiber hk a f (LinFlat.aboveToQuotient a H) := hqf.symm
    _ = pointOrHyperplaneIndicator q πq (LinFlat.aboveToQuotient a H) := by rw [hg]
    _ = pointOrHyperplaneIndicator p π H.1 := by
      simp [pointOrHyperplaneIndicator, hpoint, hhyper]

theorem quotientFiber_isTrivial_lift {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (a : LinFlat K V 1)
    (hVq : Module.finrank K (V ⧸ a.carrier) = n - 1)
    (f : LinFlat K V k → ℝ)
    (htriv : IsTrivial hVq (quotientFiber hk a f)) :
    (∀ H : LinFlat.Above a k, f H.1 = 1) ∨
    (∀ H : LinFlat.Above a k, f H.1 = 0) ∨
    (∃ p : LinFlat K V 1, ∀ H : LinFlat.Above a k,
      f H.1 = pointIndicator p H.1) ∨
    (∃ p : LinFlat K V 1, ∀ H : LinFlat.Above a k,
      f H.1 = 1 - pointIndicator p H.1) ∨
    (∃ π : LinFlat K V (n - 1), a.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above a k, f H.1 = hyperplaneIndicator π H.1) ∨
    (∃ π : LinFlat K V (n - 1), a.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above a k, f H.1 = 1 - hyperplaneIndicator π H.1) ∨
    (∃ p : LinFlat K V 1, ∃ π : LinFlat K V (n - 1), p ≠ a ∧
      a.carrier ≤ π.carrier ∧ ¬p.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above a k,
        f H.1 = pointOrHyperplaneIndicator p π H.1) ∨
    (∃ p : LinFlat K V 1, ∃ π : LinFlat K V (n - 1), p ≠ a ∧
      a.carrier ≤ π.carrier ∧ ¬p.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above a k,
        f H.1 = 1 - pointOrHyperplaneIndicator p π H.1) := by
  have hEval : ∀ (g : LinFlat K V k → ℝ) (H : LinFlat.Above a k),
      quotientFiber hk a g (LinFlat.aboveToQuotient a H) = g H.1 := by
    intro g H
    dsimp [quotientFiber]
    rw [LinFlat.aboveToQuotient_left_inverse hk a H]
  rcases htriv with h1 | h0 | ⟨q, hq | hq⟩ | ⟨πq, hπq | hπq⟩ |
    ⟨q, πq, hqπq, hmix | hmix⟩
  · left
    intro H
    calc
      f H.1 = quotientFiber hk a f (LinFlat.aboveToQuotient a H) := (hEval f H).symm
      _ = 1 := by rw [h1]
  · right; left
    intro H
    calc
      f H.1 = quotientFiber hk a f (LinFlat.aboveToQuotient a H) := (hEval f H).symm
      _ = 0 := by rw [h0]
  · right; right; left
    obtain ⟨p, _hpne, hp⟩ := pointIndicator_quotient_fiber_lift hk a q f hq
    exact ⟨p, hp⟩
  · right; right; right; left
    let fc : LinFlat K V k → ℝ := fun S => 1 - f S
    have hgc : quotientFiber hk a fc = pointIndicator q := by
      funext Q
      have hqQ := congrFun hq Q
      calc
        quotientFiber hk a fc Q = 1 - quotientFiber hk a f Q := by rfl
        _ = 1 - (1 - pointIndicator q Q) := by rw [hqQ]
        _ = pointIndicator q Q := by ring
    obtain ⟨p, _hpne, hfc⟩ := pointIndicator_quotient_fiber_lift hk a q fc hgc
    refine ⟨p, ?_⟩
    intro H
    have hfcH := hfc H
    change 1 - f H.1 = pointIndicator p H.1 at hfcH
    linarith
  · right; right; right; right; left
    obtain ⟨π, haπ, hπ⟩ := hyperplaneIndicator_quotient_fiber_lift hn hk a πq f hπq
    exact ⟨π, haπ, hπ⟩
  · right; right; right; right; right; left
    let fc : LinFlat K V k → ℝ := fun S => 1 - f S
    have hgc : quotientFiber hk a fc = hyperplaneIndicator πq := by
      funext Q
      have hqQ := congrFun hπq Q
      calc
        quotientFiber hk a fc Q = 1 - quotientFiber hk a f Q := by rfl
        _ = 1 - (1 - hyperplaneIndicator πq Q) := by rw [hqQ]
        _ = hyperplaneIndicator πq Q := by ring
    obtain ⟨π, haπ, hfc⟩ := hyperplaneIndicator_quotient_fiber_lift hn hk a πq fc hgc
    refine ⟨π, haπ, ?_⟩
    intro H
    have hfcH := hfc H
    change 1 - f H.1 = hyperplaneIndicator π H.1 at hfcH
    linarith
  · right; right; right; right; right; right; left
    obtain ⟨p, π, hpne, haπ, hpπ, hmixf⟩ :=
      pointOrHyperplaneIndicator_quotient_fiber_lift hn hk a q πq hqπq f hmix
    exact ⟨p, π, hpne, haπ, hpπ, hmixf⟩
  · right; right; right; right; right; right; right
    let fc : LinFlat K V k → ℝ := fun S => 1 - f S
    have hgc : quotientFiber hk a fc = pointOrHyperplaneIndicator q πq := by
      funext Q
      have hqQ := congrFun hmix Q
      calc
        quotientFiber hk a fc Q = 1 - quotientFiber hk a f Q := by rfl
        _ = 1 - (1 - pointOrHyperplaneIndicator q πq Q) := by rw [hqQ]
        _ = pointOrHyperplaneIndicator q πq Q := by ring
    obtain ⟨p, π, hpne, haπ, hpπ, hfc⟩ :=
      pointOrHyperplaneIndicator_quotient_fiber_lift hn hk a q πq hqπq fc hgc
    refine ⟨p, π, hpne, haπ, hpπ, ?_⟩
    intro H
    have hfcH := hfc H
    change 1 - f H.1 = pointOrHyperplaneIndicator p π H.1 at hfcH
    linarith

/-- The converse incidence transport: the quotient fiber of an ambient mixed form
`(p ∨ π)^+` is the corresponding quotient mixed form. The non-incidence hypothesis is retained
because it is part of the paper's mixed trivial form. -/
theorem quotientFiber_pointOrHyperplaneIndicator {n k : ℕ} (hk : 1 ≤ k)
    (a : LinFlat K V 1) (p : LinFlat K V 1) (hpne : p ≠ a)
    (π : LinFlat K V (n - 1)) (haπ : a.carrier ≤ π.carrier)
    (_hpπ : ¬p.carrier ≤ π.carrier) :
    quotientFiber hk a (pointOrHyperplaneIndicator p π) =
      pointOrHyperplaneIndicator (quotientPoint a ⟨p, hpne⟩)
        (LinFlat.aboveToQuotient a (⟨π, haπ⟩ : LinFlat.Above a (n - 1))) := by
  funext Q
  let πA : LinFlat.Above a (n - 1) := ⟨π, haπ⟩
  let πq := LinFlat.aboveToQuotient a πA
  let H := LinFlat.quotientToAbove hk a Q
  have hinc : H.1.carrier ≤ π.carrier ↔
      (LinFlat.aboveToQuotient a H).carrier ≤ πq.carrier := by
    constructor
    · intro hH x hxHq
      rcases LinearMap.mem_range.mp hxHq with ⟨y, hyx⟩
      have hyπ : (y : V) ∈ π.carrier := hH y.2
      have hyQ : (LinFlat.aboveQuotientMap a H) y ∈ πq.carrier := by
        change a.carrier.mkQ (y : V) ∈ LinearMap.range
          (LinFlat.aboveQuotientMap a πA)
        exact LinearMap.mem_range.mpr ⟨⟨y, hyπ⟩, rfl⟩
      rw [hyx] at hyQ
      exact hyQ
    · intro hQ x hxH
      have hxQ : a.carrier.mkQ x ∈ (LinFlat.aboveToQuotient a H).carrier := by
        exact LinearMap.mem_range.mpr ⟨⟨x, hxH⟩, rfl⟩
      have hxπq := hQ hxQ
      rcases LinearMap.mem_range.mp hxπq with ⟨y, hyQ⟩
      have hyπ : (y : V) ∈ π.carrier := y.2
      have hEqQ : a.carrier.mkQ x = a.carrier.mkQ (y : V) := by
        change a.carrier.mkQ x = (LinFlat.aboveQuotientMap a πA) y
        exact hyQ.symm
      have hdiff : x - (y : V) ∈ a.carrier :=
        (Submodule.Quotient.eq a.carrier).mp hEqQ
      have hsum : x = (y : V) + (x - (y : V)) := by abel
      rw [hsum]
      exact π.carrier.add_mem hyπ (haπ hdiff)
  have hpoint : (quotientPoint a ⟨p, hpne⟩).carrier ≤
      (LinFlat.aboveToQuotient a H).carrier ↔ p.carrier ≤ H.1.carrier :=
    (quotientPoint_incidence a ⟨p, hpne⟩ H).symm
  have hhyper : H.1.carrier ≤ π.carrier ↔
      (LinFlat.aboveToQuotient a H).carrier ≤ πq.carrier := hinc
  calc
    quotientFiber hk a (pointOrHyperplaneIndicator p π) Q =
        pointOrHyperplaneIndicator p π H.1 := by rfl
    _ = pointOrHyperplaneIndicator (quotientPoint a ⟨p, hpne⟩) πq
          (LinFlat.aboveToQuotient a H) := by
      simp [pointOrHyperplaneIndicator, hpoint, hhyper]
    _ = pointOrHyperplaneIndicator (quotientPoint a ⟨p, hpne⟩) πq Q := by
      dsimp [H]
      rw [LinFlat.aboveToQuotient_right_inverse hk a Q]

/-! ### Extension and a first quotient-case subcase

The point case of Lemma 4.5 needs only one geometric fact: a prescribed
subspace can be extended to the requested dimension while avoiding a prescribed vector outside
it.  The construction first takes a separating hyperplane and then repeatedly chooses predecessor
subflats inside that hyperplane. -/

theorem exists_flat_between_of_le {r k d : ℕ} (U : LinFlat K V r)
    (S : LinFlat K V (k + d)) (hUS : U.carrier ≤ S.carrier) (hrk : r ≤ k) :
    ∃ C : LinFlat K V k, U.carrier ≤ C.carrier ∧ C.carrier ≤ S.carrier := by
  induction d with
  | zero =>
      let C : LinFlat K V k := {
        carrier := S.carrier
        finrank_eq := by simpa using S.finrank_eq
      }
      exact ⟨C, hUS, le_rfl⟩
  | succ d ih =>
      have hUlt : Module.finrank K U.carrier < k + Nat.succ d := by
        rw [U.finrank_eq]
        omega
      obtain ⟨S', hUS', hS'S⟩ :=
        Grassmann.Affine.LinFlat.exists_pred_subflat_between S hUS hUlt
      let S'' : LinFlat K V (k + d) := {
        carrier := S'.carrier
        finrank_eq := by
          have hS' := S'.finrank_eq
          omega
      }
      obtain ⟨C, hUC, hCS'⟩ := ih S'' hUS'
      refine ⟨C, hUC, ?_⟩
      exact le_trans hCS' hS'S

/-- A first overlap obstruction for the hull arguments: two distinct anchors cannot carry
opposite constant fiber values, since a common `k`-flat through both exists. -/
theorem not_const_one_zero_fibers {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (a b : LinFlat K V 1) (hab : a ≠ b) (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = 1)
    (hfb : ∀ H : LinFlat.Above b k, f H.1 = 0) : False := by
  let U : LinFlat K V 2 := {
    carrier := a.carrier ⊔ b.carrier
    finrank_eq := by
      have hinter : a.carrier ⊓ b.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne (fun h => hab h.symm)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier b.carrier
      rw [hinter, finrank_bot, a.finrank_eq, b.finrank_eq] at hsum
      omega
  }
  let Top : LinFlat K V (k + (n - k)) := {
    carrier := ⊤
    finrank_eq := by rw [finrank_top, hV]; omega
  }
  obtain ⟨C, hUC, _hCTop⟩ := exists_flat_between_of_le U Top le_top (by omega)
  have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
  have hbC : b.carrier ≤ C.carrier := le_trans le_sup_right hUC
  have hfaC : f C = 1 := hfa ⟨C, haC⟩
  have hfbC : f C = 0 := hfb ⟨C, hbC⟩
  linarith

theorem exists_flat_superset_avoiding {r k n : ℕ} (hV : Module.finrank K V = n)
    (U : LinFlat K V r) (q : V) (hq : q ∉ U.carrier)
    (hrk : r ≤ k) (hkn : k < n) :
    ∃ C : LinFlat K V k, U.carrier ≤ C.carrier ∧ q ∉ C.carrier := by
  obtain ⟨φ, hφq, hUφ⟩ := Submodule.exists_le_ker_of_notMem hq
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨(y / φ q) • q, ?_⟩
    have hscale : y / φ q * φ q = y := div_mul_cancel₀ y hφq
    simp [map_smul, hscale]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  have hkerfin : Module.finrank K (LinearMap.ker φ) = n - 1 := by
    rw [hrange, finrank_top, Module.finrank_self K, hV] at hsum
    omega
  let H : LinFlat K V (n - 1) := { carrier := LinearMap.ker φ, finrank_eq := hkerfin }
  have hUH : U.carrier ≤ H.carrier := hUφ
  have hkd : k + (n - 1 - k) = n - 1 := by omega
  let H' : LinFlat K V (k + (n - 1 - k)) := {
    carrier := H.carrier
    finrank_eq := by simpa [hkd] using H.finrank_eq
  }
  obtain ⟨C, hUC, hCH⟩ := exists_flat_between_of_le U H' hUH hrk
  refine ⟨C, hUC, ?_⟩
  intro hqC
  apply hφq
  exact hCH hqC

/-- A point-fiber overlap relation used by the point and antiflag hull cases. -/
theorem point_fiber_overlap_span {n k : ℕ} (hV : Module.finrank K V = n)
    (hk3 : 3 ≤ k) (hkn : k < n)
    (a b p q : LinFlat K V 1) (hab : a ≠ b) (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = pointIndicator p H.1)
    (hfb : ∀ H : LinFlat.Above b k, f H.1 = pointIndicator q H.1) :
    q.carrier ≤ a.carrier ⊔ b.carrier ⊔ p.carrier := by
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ b.carrier
    finrank_eq := by
      have hinter : a.carrier ⊓ b.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne (fun h => hab h.symm)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier b.carrier
      rw [hinter, finrank_bot, a.finrank_eq, b.finrank_eq] at hsum
      omega
  }
  by_contra hqU
  by_cases hpA : p.carrier ≤ A.carrier
  · have hqA : ¬q.carrier ≤ A.carrier := by
      intro hqA
      apply hqU
      exact le_trans hqA (by
        dsimp [A]
        exact le_sup_left)
    have hqaway : ∃ w : V, w ∈ q.carrier ∧ w ∉ A.carrier := by
      by_contra hnone
      apply hqA
      intro w hw
      by_contra hwA
      exact hnone ⟨w, hw, hwA⟩
    rcases hqaway with ⟨w, hwq, hwA⟩
    obtain ⟨C, hUC, hwC⟩ := exists_flat_superset_avoiding hV A w hwA (by omega) hkn
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hbC : b.carrier ≤ C.carrier := le_trans le_sup_right hUC
    have hpC : p.carrier ≤ C.carrier := le_trans hpA hUC
    have hone : f C = 1 := by
      rw [hfa ⟨C, haC⟩]
      simp [pointIndicator, hpC]
    have hzero : f C = 0 := by
      rw [hfb ⟨C, hbC⟩]
      simp [pointIndicator]
      intro hqC
      exact hwC (hqC hwq)
    linarith
  · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ A.carrier := by
      by_contra hnone
      apply hpA
      intro v hv
      by_contra hva
      exact hnone ⟨v, hv, hva⟩
    rcases hpaway with ⟨v, hvp, hvA⟩
    let U : LinFlat K V 3 := {
      carrier := A.carrier ⊔ Submodule.span K ({v} : Set V)
      finrank_eq := by rw [Submodule.finrank_sup_span_singleton hvA, A.finrank_eq]
    }
    have hv0 : v ≠ 0 := by
      intro hv0
      apply hvA
      rw [hv0]
      exact A.carrier.zero_mem
    have hpEq : p.carrier = Submodule.span K ({v} : Set V) := by
      have hEq : Submodule.span K ({v} : Set V) = p.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp)
        rw [finrank_span_singleton hv0, p.finrank_eq]
      exact hEq.symm
    have hvU : v ∈ U.carrier := by
      exact (show Submodule.span K ({v} : Set V) ≤ U.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton v))
    have hpU : p.carrier ≤ U.carrier := by
      rw [hpEq]
      exact (Submodule.span_singleton_le_iff_mem v U.carrier).2 hvU
    have hspanp : Submodule.span K ({v} : Set V) ≤ p.carrier := by
      exact (Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp
    have hUtarget : U.carrier ≤ a.carrier ⊔ b.carrier ⊔ p.carrier := by
      dsimp [U, A]
      exact sup_le le_sup_left (le_trans hspanp le_sup_right)
    have hqU' : ¬q.carrier ≤ U.carrier := by
      intro hqU'
      apply hqU
      exact le_trans hqU' hUtarget
    have hqaway : ∃ w : V, w ∈ q.carrier ∧ w ∉ U.carrier := by
      by_contra hnone
      apply hqU'
      intro w hw
      by_contra hwU
      exact hnone ⟨w, hw, hwU⟩
    rcases hqaway with ⟨w, hwq, hwU⟩
    obtain ⟨C, hUC, hwC⟩ := exists_flat_superset_avoiding hV U w hwU hk3 hkn
    have haU : a.carrier ≤ U.carrier := by
      dsimp [U, A]
      exact le_trans le_sup_left le_sup_left
    have hbU : b.carrier ≤ U.carrier := by
      dsimp [U, A]
      exact le_trans le_sup_right le_sup_left
    have haC : a.carrier ≤ C.carrier := le_trans haU hUC
    have hbC : b.carrier ≤ C.carrier := le_trans hbU hUC
    have hpC : p.carrier ≤ C.carrier := le_trans hpU hUC
    have hone : f C = 1 := by
      rw [hfa ⟨C, haC⟩]
      simp [pointIndicator, hpC]
    have hzero : f C = 0 := by
      rw [hfb ⟨C, hbC⟩]
      simp [pointIndicator]
      intro hqC
      exact hwC (hqC hwq)
    linarith

/-- If the second anchor lies outside the mixed hyperplane, its mixed fiber reduces to a point
fiber on the common anchor span. -/
theorem point_mixed_fiber_overlap_span {n k : ℕ} (hV : Module.finrank K V = n)
    (hk3 : 3 ≤ k) (hkn : k < n)
    (a b p q : LinFlat K V 1) (π : LinFlat K V (n - 1)) (hab : a ≠ b)
    (hbπ : ¬b.carrier ≤ π.carrier) (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = pointIndicator p H.1)
    (hfb : ∀ H : LinFlat.Above b k,
      f H.1 = pointOrHyperplaneIndicator q π H.1) :
    q.carrier ≤ a.carrier ⊔ b.carrier ⊔ p.carrier := by
  have hfb' : ∀ H : LinFlat.Above b k, f H.1 = pointIndicator q H.1 := by
    intro H
    have hnotHπ : ¬H.1.carrier ≤ π.carrier := by
      intro hHπ
      exact hbπ (le_trans H.2 hHπ)
    rw [hfb H]
    simp [pointIndicator, pointOrHyperplaneIndicator, hnotHπ]
  exact point_fiber_overlap_span hV hk3 hkn a b p q hab f hfa hfb'

/-- The antiflag overlap step: when both anchors lie in the mixed hyperplane, the second point
lies in the span of the two anchors and the first point. -/
theorem mixed_fiber_overlap_span {n k : ℕ} (hV : Module.finrank K V = n)
    (hk3 : 3 ≤ k) (hkn : k < n)
    (a b p q : LinFlat K V 1) (π : LinFlat K V (n - 1)) (hab : a ≠ b)
    (haπ : a.carrier ≤ π.carrier) (hbπ : b.carrier ≤ π.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier) (_hqπ : ¬q.carrier ≤ π.carrier)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k,
      f H.1 = pointOrHyperplaneIndicator p π H.1)
    (hfb : ∀ H : LinFlat.Above b k,
      f H.1 = pointOrHyperplaneIndicator q π H.1) :
    q.carrier ≤ a.carrier ⊔ b.carrier ⊔ p.carrier := by
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ b.carrier
    finrank_eq := by
      have hinter : a.carrier ⊓ b.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne (fun h => hab h.symm)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier b.carrier
      rw [hinter, finrank_bot, a.finrank_eq, b.finrank_eq] at hsum
      omega
  }
  have hAπ : A.carrier ≤ π.carrier := by
    dsimp [A]
    exact sup_le haπ hbπ
  have hpA : ¬p.carrier ≤ A.carrier := by
    intro hpA
    exact hpπ (le_trans hpA hAπ)
  have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ A.carrier := by
    by_contra hnone
    apply hpA
    intro v hv
    by_contra hva
    exact hnone ⟨v, hv, hva⟩
  rcases hpaway with ⟨v, hvp, hvA⟩
  let U : LinFlat K V 3 := {
    carrier := A.carrier ⊔ Submodule.span K ({v} : Set V)
    finrank_eq := by rw [Submodule.finrank_sup_span_singleton hvA, A.finrank_eq]
  }
  have hv0 : v ≠ 0 := by
    intro hv0
    apply hvA
    rw [hv0]
    exact A.carrier.zero_mem
  have hpEq : p.carrier = Submodule.span K ({v} : Set V) := by
    have hEq : Submodule.span K ({v} : Set V) = p.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp)
      rw [finrank_span_singleton hv0, p.finrank_eq]
    exact hEq.symm
  have hvU : v ∈ U.carrier := by
    exact (show Submodule.span K ({v} : Set V) ≤ U.carrier from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton v))
  have hpU : p.carrier ≤ U.carrier := by
    rw [hpEq]
    exact (Submodule.span_singleton_le_iff_mem v U.carrier).2 hvU
  have hspanp : Submodule.span K ({v} : Set V) ≤ p.carrier := by
    exact (Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp
  have hUtarget : U.carrier ≤ a.carrier ⊔ b.carrier ⊔ p.carrier := by
    dsimp [U, A]
    exact sup_le le_sup_left (le_trans hspanp le_sup_right)
  by_contra hqtarget
  have hqU : ¬q.carrier ≤ U.carrier := by
    intro hqU
    apply hqtarget
    exact le_trans hqU hUtarget
  have hqaway : ∃ w : V, w ∈ q.carrier ∧ w ∉ U.carrier := by
    by_contra hnone
    apply hqU
    intro w hw
    by_contra hwU
    exact hnone ⟨w, hw, hwU⟩
  rcases hqaway with ⟨w, hwq, hwU⟩
  obtain ⟨C, hUC, hwC⟩ := exists_flat_superset_avoiding hV U w hwU hk3 hkn
  have haU : a.carrier ≤ U.carrier := by
    dsimp [U, A]
    exact le_trans le_sup_left le_sup_left
  have hbU : b.carrier ≤ U.carrier := by
    dsimp [U, A]
    exact le_trans le_sup_right le_sup_left
  have haC : a.carrier ≤ C.carrier := le_trans haU hUC
  have hbC : b.carrier ≤ C.carrier := le_trans hbU hUC
  have hpC : p.carrier ≤ C.carrier := le_trans hpU hUC
  have hCπ : ¬C.carrier ≤ π.carrier := by
    intro hCπ
    exact hpπ (le_trans hpC hCπ)
  have hone : f C = 1 := by
    rw [hfa ⟨C, haC⟩]
    simp [pointOrHyperplaneIndicator, hpC]
  have hzero : f C = 0 := by
    rw [hfb ⟨C, hbC⟩]
    simp [pointOrHyperplaneIndicator]
    constructor
    · intro hqC
      exact hwC (hqC hwq)
    · exact hCπ
  linarith

theorem mixed_fiber_overlap_span_eq {n k : ℕ} (hV : Module.finrank K V = n)
    (hk3 : 3 ≤ k) (hkn : k < n)
    (a b p q : LinFlat K V 1) (π : LinFlat K V (n - 1)) (hab : a ≠ b)
    (haπ : a.carrier ≤ π.carrier) (hbπ : b.carrier ≤ π.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier) (hqπ : ¬q.carrier ≤ π.carrier)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k,
      f H.1 = pointOrHyperplaneIndicator p π H.1)
    (hfb : ∀ H : LinFlat.Above b k,
      f H.1 = pointOrHyperplaneIndicator q π H.1) :
    q.carrier ≤ a.carrier ⊔ b.carrier ⊔ p.carrier ∧
      p.carrier ≤ a.carrier ⊔ b.carrier ⊔ q.carrier := by
  constructor
  · exact mixed_fiber_overlap_span hV hk3 hkn a b p q π hab haπ hbπ hpπ hqπ f hfa hfb
  · have hba : b ≠ a := fun h => hab h.symm
    have hp' := mixed_fiber_overlap_span hV hk3 hkn b a q p π hba hbπ haπ hqπ hpπ f hfb hfa
    simpa [sup_comm, sup_left_comm, sup_assoc] using hp'

/-- If the positive mixed fibers over all anchors in one hyperplane have the same point,
the fiber values glue to the corresponding global mixed indicator. -/

theorem mixed_indicator_of_fibers_on_hyperplane {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hkn : k < n)
    (π : LinFlat K V (n - 1)) (p : LinFlat K V 1)
    (f : LinFlat K V k → ℝ)
    (hf : ∀ a : LinFlat K V 1, a.carrier ≤ π.carrier →
      ∀ H : LinFlat.Above a k,
        f H.1 = pointOrHyperplaneIndicator p π H.1) :
    f = pointOrHyperplaneIndicator p π := by
  funext S
  have hkn' : k ≤ n := Nat.le_of_lt hkn
  have hex : ∃ a : LinFlat K V 1, a.carrier ≤ S.carrier ∧ a.carrier ≤ π.carrier := by
    by_cases hSπ : S.carrier ≤ π.carrier
    · have hSne : S.carrier ≠ ⊥ := by
        intro hSbot
        have hzero := S.finrank_eq
        rw [hSbot, finrank_bot] at hzero
        omega
      have hv : ∃ v : V, v ∈ S.carrier ∧ v ≠ 0 := by
        by_contra hnone
        apply hSne
        apply le_antisymm
        · intro v hv
          by_contra hv0
          exact hnone ⟨v, hv, hv0⟩
        · exact bot_le
      rcases hv with ⟨v, hvS, hv0⟩
      let a : LinFlat K V 1 := {
        carrier := Submodule.span K ({v} : Set V)
        finrank_eq := by rw [finrank_span_singleton hv0]
      }
      refine ⟨a, ?_, ?_⟩
      · exact (Submodule.span_singleton_le_iff_mem v S.carrier).2 hvS
      · exact le_trans ((Submodule.span_singleton_le_iff_mem v S.carrier).2 hvS) hSπ
    · have hsup : S.carrier ⊔ π.carrier = ⊤ := by
        by_contra hsup
        have hdimlt := Submodule.finrank_lt hsup
        rw [hV] at hdimlt
        have hdimge : n - 1 ≤ Module.finrank K
            (S.carrier ⊔ π.carrier : Submodule K V) := by
          simpa [π.finrank_eq] using
            Submodule.finrank_mono (show π.carrier ≤ S.carrier ⊔ π.carrier from le_sup_right)
        have hdim : Module.finrank K
            (S.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by omega
        have hEq : π.carrier = S.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_right
          rw [π.finrank_eq, hdim]
        apply hSπ
        calc
          S.carrier ≤ S.carrier ⊔ π.carrier := le_sup_left
          _ = π.carrier := hEq.symm
      let I : Submodule K V := S.carrier ⊓ π.carrier
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S.carrier π.carrier
      rw [hsup, finrank_top, hV, S.finrank_eq, π.finrank_eq] at hsum
      have hsum' : n + Module.finrank K I = k + (n - 1) := by
        simpa [I] using hsum
      have hIfin : Module.finrank K I = k - 1 := by omega
      have hIne : I ≠ ⊥ := by
        intro hIbot
        have hk1 : k - 1 ≠ 0 := by omega
        apply hk1
        calc
          k - 1 = Module.finrank K I := hIfin.symm
          _ = Module.finrank K (⊥ : Submodule K V) := by rw [hIbot]
          _ = 0 := by simp
      have hv : ∃ v : V, v ∈ I ∧ v ≠ 0 := by
        by_contra hnone
        apply hIne
        apply le_antisymm
        · intro v hv
          by_contra hv0
          exact hnone ⟨v, hv, hv0⟩
        · exact bot_le
      rcases hv with ⟨v, hvI, hv0⟩
      let a : LinFlat K V 1 := {
        carrier := Submodule.span K ({v} : Set V)
        finrank_eq := by rw [finrank_span_singleton hv0]
      }
      refine ⟨a, ?_, ?_⟩
      · exact (Submodule.span_singleton_le_iff_mem v S.carrier).2
          ((inf_le_left : S.carrier ⊓ π.carrier ≤ S.carrier) hvI)
      · exact (Submodule.span_singleton_le_iff_mem v π.carrier).2
          ((inf_le_right : S.carrier ⊓ π.carrier ≤ π.carrier) hvI)
  rcases hex with ⟨a, haS, haπ⟩
  let H : LinFlat.Above a k := ⟨S, haS⟩
  have hH := hf a haπ H
  simpa [H] using hH

/-- The span containment can be sharpened on the fiber through the second anchor: remove the
anchor component from a representative of the second point. -/

theorem mixed_point_representation_mod_anchor
    {n k : ℕ} (a c p q : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hcπ : c.carrier ≤ π.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier) (hqπ : ¬q.carrier ≤ π.carrier)
    (hqspan : q.carrier ≤ a.carrier ⊔ c.carrier ⊔ p.carrier) :
    ∃ r : LinFlat K V 1, r.carrier ≤ a.carrier ⊔ p.carrier ∧
      ¬r.carrier ≤ π.carrier ∧
      ∀ S : LinFlat K V k, c.carrier ≤ S.carrier →
        pointIndicator q S = pointIndicator r S := by
  have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ π.carrier := by
    by_contra hnone
    apply hpπ
    intro v hv
    by_contra hvπ
    exact hnone ⟨v, hv, hvπ⟩
  rcases hpaway with ⟨vp, hvp, hvpπ⟩
  have hvp0 : vp ≠ 0 := by
    intro hvp0
    apply hvpπ
    rw [hvp0]
    exact π.carrier.zero_mem
  have hpEq' : Submodule.span K ({vp} : Set V) = p.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem vp p.carrier).2 hvp)
    rw [finrank_span_singleton hvp0, p.finrank_eq]
  have hpEq : p.carrier = Submodule.span K ({vp} : Set V) := hpEq'.symm
  have hqaway : ∃ v : V, v ∈ q.carrier ∧ v ∉ π.carrier := by
    by_contra hnone
    apply hqπ
    intro v hv
    by_contra hvπ
    exact hnone ⟨v, hv, hvπ⟩
  rcases hqaway with ⟨vq, hvq, hvqπ⟩
  have hvq0 : vq ≠ 0 := by
    intro hvq0
    apply hvqπ
    rw [hvq0]
    exact π.carrier.zero_mem
  have hqEq' : Submodule.span K ({vq} : Set V) = q.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem vq q.carrier).2 hvq)
    rw [finrank_span_singleton hvq0, q.finrank_eq]
  have hqEq : q.carrier = Submodule.span K ({vq} : Set V) := hqEq'.symm
  have hqvSup : vq ∈ a.carrier ⊔ c.carrier ⊔ p.carrier := hqspan hvq
  rcases (Submodule.mem_sup.mp hqvSup) with ⟨uac, huac, up, hup, hsum⟩
  rcases (Submodule.mem_sup.mp huac) with ⟨ua, hua, uc, huc, hac⟩
  have hup' : up ∈ Submodule.span K ({vp} : Set V) := by
    rw [← hpEq]
    exact hup
  rcases Submodule.mem_span_singleton.mp hup' with ⟨cscale, hcscale⟩
  have hvqEq : vq = (ua + cscale • vp) + uc := by
    calc
      vq = uac + up := hsum.symm
      _ = (ua + uc) + (cscale • vp) := by rw [hac, hcscale]
      _ = (ua + cscale • vp) + uc := by abel
  let rvec : V := ua + cscale • vp
  have hvqEq' : vq = rvec + uc := by simpa [rvec] using hvqEq
  have hr0 : rvec ≠ 0 := by
    intro hr0
    apply hvqπ
    rw [hvqEq', hr0]
    simp only [zero_add]
    exact hcπ huc
  let r : LinFlat K V 1 := {
    carrier := Submodule.span K ({rvec} : Set V)
    finrank_eq := by rw [finrank_span_singleton hr0]
  }
  have hrle : r.carrier ≤ a.carrier ⊔ p.carrier := by
    apply (Submodule.span_singleton_le_iff_mem rvec
      (a.carrier ⊔ p.carrier)).2
    dsimp [rvec]
    exact (Submodule.mem_sup.mpr ⟨ua, hua, cscale • vp,
      p.carrier.smul_mem cscale hvp, rfl⟩)
  have hrπ : ¬r.carrier ≤ π.carrier := by
    intro hrπ
    have hrvecπ : rvec ∈ π.carrier := hrπ
      (Submodule.subset_span (Set.mem_singleton rvec))
    apply hvqπ
    rw [hvqEq']
    exact π.carrier.add_mem hrvecπ (hcπ huc)
  refine ⟨r, hrle, hrπ, ?_⟩
  intro S hcS
  have hqr : q.carrier ≤ S.carrier ↔ r.carrier ≤ S.carrier := by
    constructor
    · intro hqS
      apply (Submodule.span_singleton_le_iff_mem rvec S.carrier).2
      have hvqS : vq ∈ S.carrier := hqS hvq
      have hucS : uc ∈ S.carrier := hcS huc
      have hrvecEq : rvec = vq - uc := by
        rw [hvqEq']
        abel
      rw [hrvecEq]
      exact S.carrier.sub_mem hvqS hucS
    · intro hrS
      rw [hqEq]
      apply (Submodule.span_singleton_le_iff_mem vq S.carrier).2
      have hrvecS : rvec ∈ S.carrier := hrS
        (Submodule.subset_span (Set.mem_singleton rvec))
      have hucS : uc ∈ S.carrier := hcS huc
      rw [hvqEq']
      exact S.carrier.add_mem hrvecS hucS
  simp [pointIndicator, hqr]

/-- Point indicators on one anchor fiber are unique up to adding the anchor. -/

theorem same_anchor_point_indicator_span {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hkn : k < n)
    (c r s : LinFlat K V 1) (f : LinFlat K V k → ℝ)
    (hfr : ∀ H : LinFlat.Above c k, f H.1 = pointIndicator r H.1)
    (hfs : ∀ H : LinFlat.Above c k, f H.1 = pointIndicator s H.1) :
    r.carrier ≤ c.carrier ⊔ s.carrier ∧ s.carrier ≤ c.carrier ⊔ r.carrier := by
  constructor
  · by_contra hr
    have hraway : ∃ v : V, v ∈ r.carrier ∧ v ∉ c.carrier ⊔ s.carrier := by
      by_contra hnone
      apply hr
      intro v hv
      by_contra hvU
      exact hnone ⟨v, hv, hvU⟩
    rcases hraway with ⟨v, hvr, hvU⟩
    by_cases hcs : c = s
    · have hvc : v ∉ c.carrier := by
        intro hvc
        apply hvU
        exact (show c.carrier ≤ c.carrier ⊔ s.carrier from le_sup_left) hvc
      obtain ⟨C, hcC, hvC⟩ := exists_flat_superset_avoiding hV c v hvc (by omega) hkn
      have hrsC : s.carrier ≤ C.carrier := by
        rw [← hcs]
        exact hcC
      have hfrC : f C = 0 := by
        rw [hfr ⟨C, hcC⟩]
        simp [pointIndicator]
        intro hrv
        exact hvC (hrv hvr)
      have hfsC : f C = 1 := by
        rw [hfs ⟨C, hcC⟩]
        simp [pointIndicator, hrsC]
      linarith
    · have hsc : s ≠ c := fun h => hcs h.symm
      let U : LinFlat K V 2 := {
        carrier := c.carrier ⊔ s.carrier
        finrank_eq := by
          have hinter : c.carrier ⊓ s.carrier = ⊥ := by
            rw [inf_comm]
            exact pointCarrier_inf_eq_bot_of_ne hsc
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq c.carrier s.carrier
          rw [hinter, finrank_bot, c.finrank_eq, s.finrank_eq] at hsum
          omega
      }
      obtain ⟨C, hUC, hvC⟩ := exists_flat_superset_avoiding hV U v hvU hk hkn
      have hcC : c.carrier ≤ C.carrier := le_trans le_sup_left hUC
      have hsC : s.carrier ≤ C.carrier := le_trans le_sup_right hUC
      have hfrC : f C = 0 := by
        rw [hfr ⟨C, hcC⟩]
        simp [pointIndicator]
        intro hrv
        exact hvC (hrv hvr)
      have hfsC : f C = 1 := by
        rw [hfs ⟨C, hcC⟩]
        simp [pointIndicator, hsC]
      linarith
  · by_contra hs
    have hsaway : ∃ v : V, v ∈ s.carrier ∧ v ∉ c.carrier ⊔ r.carrier := by
      by_contra hnone
      apply hs
      intro v hv
      by_contra hvU
      exact hnone ⟨v, hv, hvU⟩
    rcases hsaway with ⟨v, hvs, hvU⟩
    by_cases hcr : c = r
    · have hvc : v ∉ c.carrier := by
        intro hvc
        apply hvU
        exact (show c.carrier ≤ c.carrier ⊔ r.carrier from le_sup_left) hvc
      obtain ⟨C, hcC, hvC⟩ := exists_flat_superset_avoiding hV c v hvc (by omega) hkn
      have hsrC : r.carrier ≤ C.carrier := by
        rw [← hcr]
        exact hcC
      have hfsC : f C = 0 := by
        rw [hfs ⟨C, hcC⟩]
        simp [pointIndicator]
        intro hsv
        exact hvC (hsv hvs)
      have hfrC : f C = 1 := by
        rw [hfr ⟨C, hcC⟩]
        simp [pointIndicator, hsrC]
      linarith
    · have hcr' : r ≠ c := fun h => hcr h.symm
      let U : LinFlat K V 2 := {
        carrier := c.carrier ⊔ r.carrier
        finrank_eq := by
          have hinter : c.carrier ⊓ r.carrier = ⊥ := by
            rw [inf_comm]
            exact pointCarrier_inf_eq_bot_of_ne hcr'
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq c.carrier r.carrier
          rw [hinter, finrank_bot, c.finrank_eq, r.finrank_eq] at hsum
          omega
      }
      obtain ⟨C, hUC, hvC⟩ := exists_flat_superset_avoiding hV U v hvU hk hkn
      have hcC : c.carrier ≤ C.carrier := le_trans le_sup_left hUC
      have hrC : r.carrier ≤ C.carrier := le_trans le_sup_right hUC
      have hfsC : f C = 0 := by
        rw [hfs ⟨C, hcC⟩]
        simp [pointIndicator]
        intro hsv
        exact hvC (hsv hvs)
      have hfrC : f C = 1 := by
        rw [hfr ⟨C, hcC⟩]
        simp [pointIndicator, hrC]
      linarith

/-- A point in `A` represented using an external anchor and a point of `B` must already lie in
`B`; otherwise the anchor itself lies in `A ⊔ B`. -/

theorem strip_anchor_submodule
    (A B : Submodule K V) (c r : LinFlat K V 1)
    (hc : ¬c.carrier ≤ A ⊔ B)
    (hrA : r.carrier ≤ A) (hrSup : r.carrier ≤ c.carrier ⊔ B) :
    r.carrier ≤ B := by
  intro x hx
  rcases (Submodule.mem_sup.mp (hrSup hx)) with ⟨uc, huc, uB, huB, hsum⟩
  by_cases huc0 : uc = 0
  · have hxB : x ∈ B := by
      rw [← hsum, huc0]
      simpa using huB
    exact hxB
  · have hxa : x ∈ A := hrA hx
    have hucEq : uc = x - uB := by
      calc
        uc = (uc + uB) - uB := by abel
        _ = x - uB := by rw [hsum]
    have hucAB : uc ∈ A ⊔ B := by
      rw [hucEq]
      exact (A ⊔ B).sub_mem
        ((show A ≤ A ⊔ B from le_sup_left) hxa)
        ((show B ≤ A ⊔ B from le_sup_right) huB)
    have hcEq : Submodule.span K ({uc} : Set V) = c.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem uc c.carrier).2 huc)
      rw [finrank_span_singleton huc0, c.finrank_eq]
    have hc_le : c.carrier ≤ A ⊔ B := by
      calc
        c.carrier = Submodule.span K ({uc} : Set V) := hcEq.symm
        _ ≤ A ⊔ B := (Submodule.span_singleton_le_iff_mem uc
          (A ⊔ B)).2 hucAB
    exact (hc hc_le).elim

/-- The three-anchor intersection step: two anchor-relative point representatives coincide when
the anchor is outside the sum of the two candidate 2-flats and their intersection is a point. -/

theorem anchor_intersection_point
    (A B : LinFlat K V 2) (c r₁ r₂ : LinFlat K V 1)
    (hc : ¬c.carrier ≤ A.carrier ⊔ B.carrier)
    (hr₁A : r₁.carrier ≤ A.carrier) (hr₂B : r₂.carrier ≤ B.carrier)
    (hr₁ : r₁.carrier ≤ c.carrier ⊔ r₂.carrier)
    (hr₂ : r₂.carrier ≤ c.carrier ⊔ r₁.carrier)
    (hI : Module.finrank K (A.carrier ⊓ B.carrier : Submodule K V) = 1) :
    r₁.carrier = r₂.carrier := by
  have hfirst : r₁.carrier ≤ B.carrier :=
    strip_anchor_submodule A.carrier B.carrier c r₁ hc hr₁A
      (le_trans hr₁ (sup_le_sup_left hr₂B c.carrier))
  have hsecond : r₂.carrier ≤ A.carrier :=
    strip_anchor_submodule B.carrier A.carrier c r₂ (by
      simpa [sup_comm] using hc) hr₂B
      (le_trans hr₂ (sup_le_sup_left hr₁A c.carrier))
  have hr₁I : r₁.carrier ≤ A.carrier ⊓ B.carrier := le_inf hr₁A hfirst
  have hr₂I : r₂.carrier ≤ A.carrier ⊓ B.carrier := le_inf hsecond hr₂B
  have hr₁eq : r₁.carrier = A.carrier ⊓ B.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq hr₁I
    rw [r₁.finrank_eq, hI]
  have hr₂eq : r₂.carrier = A.carrier ⊓ B.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq hr₂I
    rw [r₂.finrank_eq, hI]
  exact hr₁eq.trans hr₂eq.symm

/-- Antiflag transport for a second anchor: its mixed point can be represented in the first
anchor's 2-flat without changing the restriction to the second fiber. -/

theorem mixed_fiber_representation_on_second_anchor {n k : ℕ}
    (hV : Module.finrank K V = n) (hk3 : 3 ≤ k) (hkn : k < n)
    (a b p q : LinFlat K V 1) (π : LinFlat K V (n - 1)) (hab : a ≠ b)
    (haπ : a.carrier ≤ π.carrier) (hbπ : b.carrier ≤ π.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier) (hqπ : ¬q.carrier ≤ π.carrier)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k,
      f H.1 = pointOrHyperplaneIndicator p π H.1)
    (hfb : ∀ H : LinFlat.Above b k,
      f H.1 = pointOrHyperplaneIndicator q π H.1) :
    ∃ r : LinFlat K V 1, r.carrier ≤ a.carrier ⊔ p.carrier ∧
      ¬r.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator r π H.1 := by
  have hqspan :=
    mixed_fiber_overlap_span hV hk3 hkn a b p q π hab haπ hbπ hpπ hqπ f hfa hfb
  obtain ⟨r, hrA, hrπ, hqr⟩ :=
    mixed_point_representation_mod_anchor a b p q π hbπ hpπ hqπ hqspan
  refine ⟨r, hrA, hrπ, ?_⟩
  intro H
  rw [hfb H]
  have hqrH := hqr H.1 H.2
  by_cases hHπ : H.1.carrier ≤ π.carrier
  · simp [pointOrHyperplaneIndicator, hHπ]
  · simp only [pointOrHyperplaneIndicator, hHπ, or_false]
    simpa [pointIndicator] using hqrH

/-- Remove an external anchor component from a point representative while preserving its fiber
indicator. -/
theorem point_representation_mod_anchor {k : ℕ} (A : Submodule K V) (c r : LinFlat K V 1)
    (hr : r.carrier ≤ A ⊔ c.carrier) (hrc : r ≠ c) :
    ∃ t : LinFlat K V 1, t.carrier ≤ A ∧
      ∀ S : LinFlat K V k, c.carrier ≤ S.carrier →
        pointIndicator r S = pointIndicator t S := by
  have hvr : ∃ v : V, v ∈ r.carrier ∧ v ≠ 0 := by
    have hrne : r.carrier ≠ (⊥ : Submodule K V) := by
      intro hrbot
      have hdim := r.finrank_eq
      rw [hrbot, finrank_bot] at hdim
      omega
    by_contra hnone
    apply hrne
    apply le_antisymm
    · intro v hv
      by_contra hv0
      exact hnone ⟨v, hv, hv0⟩
    · exact bot_le
  rcases hvr with ⟨v, hvr, hv0⟩
  have hspanr : Submodule.span K ({v} : Set V) = r.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem v r.carrier).2 hvr)
    rw [finrank_span_singleton hv0, r.finrank_eq]
  rcases Submodule.mem_sup.mp (hr hvr) with ⟨u, huA, uc, huc, huv⟩
  have hu0 : u ≠ 0 := by
    intro hu
    have hvC : v ∈ c.carrier := by
      have hveq : v = uc := by
        calc
          v = u + uc := huv.symm
          _ = uc := by rw [hu, zero_add]
      rw [hveq]
      exact huc
    have hrC : r.carrier ≤ c.carrier := by
      rw [← hspanr]
      exact (Submodule.span_singleton_le_iff_mem v c.carrier).2 hvC
    have hrEqC : r.carrier = c.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hrC
      rw [r.finrank_eq, c.finrank_eq]
    exact hrc (LinFlat.ext hrEqC)
  let t : LinFlat K V 1 := {
    carrier := Submodule.span K ({u} : Set V)
    finrank_eq := by rw [finrank_span_singleton hu0]
  }
  have htA : t.carrier ≤ A := by
    exact (Submodule.span_singleton_le_iff_mem u A).2 huA
  refine ⟨t, htA, ?_⟩
  intro S hcS
  have hiff : r.carrier ≤ S.carrier ↔ t.carrier ≤ S.carrier := by
    constructor
    · intro hrS
      apply (Submodule.span_singleton_le_iff_mem u S.carrier).2
      have hvS : v ∈ S.carrier := hrS hvr
      have hucS : uc ∈ S.carrier := hcS huc
      have huEq : u = v - uc := by
        rw [← huv]
        abel
      rw [huEq]
      exact S.carrier.sub_mem hvS hucS
    · intro htS
      rw [← hspanr]
      apply (Submodule.span_singleton_le_iff_mem v S.carrier).2
      have huS : u ∈ S.carrier := htS
        (Submodule.subset_span (Set.mem_singleton u))
      have hucS : uc ∈ S.carrier := hcS huc
      rw [← huv]
      exact S.carrier.add_mem huS hucS
  simp [pointIndicator, hiff]
/-- The paper's three-anchor antiflag step. Two representations of the third fiber, one through
each of the first two 2-flats, are forced to be the same point in their one-dimensional
intersection. -/

theorem mixed_three_anchor_intersection {n k : ℕ}
    (hV : Module.finrank K V = n) (hk3 : 3 ≤ k) (hkn : k < n)
    (a b c p r s : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hac : a ≠ c) (hbc : b ≠ c)
    (haπ : a.carrier ≤ π.carrier) (hbπ : b.carrier ≤ π.carrier)
    (hcπ : c.carrier ≤ π.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier) (hrπ : ¬r.carrier ≤ π.carrier)
    (hsπ : ¬s.carrier ≤ π.carrier)
    (hbA : ¬b.carrier ≤ a.carrier ⊔ p.carrier)
    (hcAB : ¬c.carrier ≤
      (a.carrier ⊔ p.carrier) ⊔ (b.carrier ⊔ r.carrier))
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k,
      f H.1 = pointOrHyperplaneIndicator p π H.1)
    (hfb : ∀ H : LinFlat.Above b k,
      f H.1 = pointOrHyperplaneIndicator r π H.1)
    (hfc : ∀ H : LinFlat.Above c k,
      f H.1 = pointOrHyperplaneIndicator s π H.1) :
    ∃ tA tB : LinFlat K V 1,
      tA.carrier ≤ a.carrier ⊔ p.carrier ∧
      ¬tA.carrier ≤ π.carrier ∧
      tB.carrier ≤ b.carrier ⊔ r.carrier ∧
      ¬tB.carrier ≤ π.carrier ∧
      tA.carrier = tB.carrier ∧
      (∀ H : LinFlat.Above c k,
        f H.1 = pointOrHyperplaneIndicator tA π H.1) ∧
      (∀ H : LinFlat.Above c k,
        f H.1 = pointOrHyperplaneIndicator tB π H.1) := by
  have hpa : p ≠ a := by
    intro hpa
    apply hpπ
    rw [hpa]
    exact haπ
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ p.carrier
    finrank_eq := by
      have hinter : a.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hpa
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
      rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
      omega
  }
  have hbr : r ≠ b := by
    intro hbr
    apply hrπ
    rw [hbr]
    exact hbπ
  let B : LinFlat K V 2 := {
    carrier := b.carrier ⊔ r.carrier
    finrank_eq := by
      have hinter : b.carrier ⊓ r.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hbr
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq b.carrier r.carrier
      rw [hinter, finrank_bot, b.finrank_eq, r.finrank_eq] at hsum
      omega
  }
  have hspanA :=
    mixed_fiber_overlap_span hV hk3 hkn a c p s π hac haπ hcπ hpπ hsπ f hfa hfc
  obtain ⟨tA, htAA, htAπ, htAs⟩ :=
    mixed_point_representation_mod_anchor a c p s π hcπ hpπ hsπ hspanA
  have hspanB :=
    mixed_fiber_overlap_span hV hk3 hkn b c r s π hbc hbπ hcπ hrπ hsπ f hfb hfc
  obtain ⟨tB, htBB, htBπ, htBs⟩ :=
    mixed_point_representation_mod_anchor b c r s π hcπ hrπ hsπ hspanB
  have hstA : ∀ H : LinFlat.Above c k,
      pointIndicator s H.1 = pointIndicator tA H.1 := by
    intro H
    exact htAs H.1 H.2
  have hstB : ∀ H : LinFlat.Above c k,
      pointIndicator s H.1 = pointIndicator tB H.1 := by
    intro H
    exact htBs H.1 H.2
  have hk2 : 2 ≤ k := by omega
  have hspan := same_anchor_point_indicator_span hV hk2 hkn c tA tB
    (pointIndicator s) hstA hstB
  have htAI : tA.carrier ≤ A.carrier ⊓ B.carrier := by
    have htAB : tA.carrier ≤ B.carrier :=
      strip_anchor_submodule A.carrier B.carrier c tA (by
        simpa [A, B, sup_assoc, sup_left_comm, sup_comm] using hcAB) htAA
        (le_trans hspan.1 (sup_le_sup_left htBB c.carrier))
    exact le_inf (by simpa [A] using htAA) htAB
  have htBI : tB.carrier ≤ A.carrier ⊓ B.carrier := by
    have htBA : tB.carrier ≤ A.carrier :=
      strip_anchor_submodule B.carrier A.carrier c tB (by
        simpa [A, B, sup_assoc, sup_left_comm, sup_comm] using hcAB) htBB
        (le_trans hspan.2 (sup_le_sup_left htAA c.carrier))
    exact le_inf htBA (by simpa [B] using htBB)
  have hIle : Module.finrank K (A.carrier ⊓ B.carrier : Submodule K V) ≤ 2 := by
    have hmono :
        Module.finrank K (A.carrier ⊓ B.carrier : Submodule K V) ≤
          Module.finrank K A.carrier :=
      Submodule.finrank_mono
        (show (A.carrier ⊓ B.carrier : Submodule K V) ≤ A.carrier from inf_le_left)
    simpa [A.finrank_eq] using hmono
  have hIge : 1 ≤ Module.finrank K (A.carrier ⊓ B.carrier : Submodule K V) := by
    have hmono : Module.finrank K tA.carrier ≤
        Module.finrank K (A.carrier ⊓ B.carrier : Submodule K V) :=
      Submodule.finrank_mono htAI
    simpa [tA.finrank_eq] using hmono
  have hABne : A.carrier ≠ B.carrier := by
    intro hEq
    have hbB : b.carrier ≤ B.carrier := by simp [B]
    have hbA' : b.carrier ≤ A.carrier := by
      rw [hEq]
      exact hbB
    apply hbA
    simpa [A] using hbA'
  have hIneq2 : Module.finrank K (A.carrier ⊓ B.carrier : Submodule K V) ≠ 2 := by
    intro hI2
    have hAeq : A.carrier = A.carrier ⊓ B.carrier := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq inf_le_left
      rw [hI2, A.finrank_eq]
    have hBeq : B.carrier = A.carrier ⊓ B.carrier := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq inf_le_right
      rw [hI2, B.finrank_eq]
    apply hABne
    exact hAeq.trans hBeq.symm
  have hIfin : Module.finrank K (A.carrier ⊓ B.carrier : Submodule K V) = 1 := by omega
  have htEq : tA.carrier = tB.carrier :=
    anchor_intersection_point A B c tA tB
      (by simpa [A, B, sup_assoc, sup_left_comm, sup_comm] using hcAB)
      (by simpa [A] using htAA) (by simpa [B] using htBB)
      hspan.1 hspan.2 hIfin
  refine ⟨tA, tB, htAA, htAπ, htBB, htBπ, htEq, ?_, ?_⟩
  · intro H
    rw [hfc H]
    have htAsH := htAs H.1 H.2
    by_cases hHπ : H.1.carrier ≤ π.carrier
    · simp [pointOrHyperplaneIndicator, hHπ]
    · simp only [pointOrHyperplaneIndicator, hHπ, or_false]
      simpa [pointIndicator] using htAsH
  · intro H
    rw [hfc H]
    have htBsH := htBs H.1 H.2
    by_cases hHπ : H.1.carrier ≤ π.carrier
    · simp [pointOrHyperplaneIndicator, hHπ]
    · simp only [pointOrHyperplaneIndicator, hHπ, or_false]
      simpa [pointIndicator] using htBsH

/-- The paper's common-point extraction from a third anchor.  The two representatives returned
by `mixed_three_anchor_intersection` are equivalent to the first two representatives on their
respective anchor fibers, because each pair spans the same rank-two flat with its anchor. -/
theorem mixed_common_representative {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hkn : k < n)
    (a b c p q s : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hac : a ≠ c) (hbc : b ≠ c)
    (haπ : a.carrier ≤ π.carrier) (hbπ : b.carrier ≤ π.carrier)
    (hcπ : c.carrier ≤ π.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier) (hqπ : ¬q.carrier ≤ π.carrier)
    (hsπ : ¬s.carrier ≤ π.carrier)
    (hpa : p ≠ a) (hqb : q ≠ b)
    (hbA : ¬b.carrier ≤ a.carrier ⊔ p.carrier)
    (hcAB : ¬c.carrier ≤
      (a.carrier ⊔ p.carrier) ⊔ (b.carrier ⊔ q.carrier))
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k,
      f H.1 = pointOrHyperplaneIndicator p π H.1)
    (hfb : ∀ H : LinFlat.Above b k,
      f H.1 = pointOrHyperplaneIndicator q π H.1)
    (hfc : ∀ H : LinFlat.Above c k,
      f H.1 = pointOrHyperplaneIndicator s π H.1) :
    ∃ t : LinFlat K V 1, t.carrier ≤ a.carrier ⊔ p.carrier ∧
      ¬t.carrier ≤ π.carrier ∧
      (∀ H : LinFlat.Above a k,
        f H.1 = pointOrHyperplaneIndicator t π H.1) ∧
      (∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator t π H.1) ∧
      (∀ H : LinFlat.Above c k,
        f H.1 = pointOrHyperplaneIndicator t π H.1) := by
  obtain ⟨tA, tB, htAA, htAπ, htBB, htBπ, htEq, htcA, htcB⟩ :=
    mixed_three_anchor_intersection hV hk hkn a b c p q s π hac hbc haπ hbπ hcπ
      hpπ hqπ hsπ hbA hcAB f hfa hfb hfc
  have htAne : tA ≠ a := by
    intro h
    apply htAπ
    rw [h]
    exact haπ
  have hptA : p.carrier ≤ a.carrier ⊔ tA.carrier := by
    have hsum : Module.finrank K (a.carrier ⊔ tA.carrier : Submodule K V) = 2 := by
      have hInf : a.carrier ⊓ tA.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne htAne
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq a.carrier tA.carrier
      rw [hInf, finrank_bot, a.finrank_eq, tA.finrank_eq] at hdim
      omega
    have hle : a.carrier ⊔ tA.carrier ≤ a.carrier ⊔ p.carrier := by
      exact sup_le (by simp) htAA
    have heq : a.carrier ⊔ tA.carrier = a.carrier ⊔ p.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [hsum]
      have hsumP : Module.finrank K (a.carrier ⊔ p.carrier : Submodule K V) = 2 := by
        have hInf : a.carrier ⊓ p.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hpa
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
        rw [hInf, finrank_bot, a.finrank_eq, p.finrank_eq] at hdim
        omega
      exact hsumP.symm
    rw [heq]
    exact le_sup_right
  have htAeq : tA.carrier ≤ a.carrier ⊔ p.carrier := htAA
  have hpaA : p.carrier ≤ a.carrier ⊔ tA.carrier := hptA
  have htaA : tA.carrier ≤ a.carrier ⊔ p.carrier := htAeq
  have htBne : tB ≠ b := by
    intro h
    apply htBπ
    rw [h]
    exact hbπ
  have hqtB : q.carrier ≤ b.carrier ⊔ tB.carrier := by
    have hsum : Module.finrank K (b.carrier ⊔ tB.carrier : Submodule K V) = 2 := by
      have hInf : b.carrier ⊓ tB.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne htBne
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq b.carrier tB.carrier
      rw [hInf, finrank_bot, b.finrank_eq, tB.finrank_eq] at hdim
      omega
    have hle : b.carrier ⊔ tB.carrier ≤ b.carrier ⊔ q.carrier := by
      exact sup_le (by simp) htBB
    have heq : b.carrier ⊔ tB.carrier = b.carrier ⊔ q.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [hsum]
      have hsumQ : Module.finrank K (b.carrier ⊔ q.carrier : Submodule K V) = 2 := by
        have hInf : b.carrier ⊓ q.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hqb
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq b.carrier q.carrier
        rw [hInf, finrank_bot, b.finrank_eq, q.finrank_eq] at hdim
        omega
      exact hsumQ.symm
    rw [heq]
    exact le_sup_right
  have htbB : tB.carrier ≤ b.carrier ⊔ q.carrier := htBB
  have hqB : q.carrier ≤ b.carrier ⊔ tB.carrier := hqtB
  have hta_eq : tA.carrier = tB.carrier := htEq
  refine ⟨tA, htAA, htAπ, ?_, ?_, ?_⟩
  · intro H
    rw [hfa H]
    by_cases hHπ : H.1.carrier ≤ π.carrier
    · simp [pointOrHyperplaneIndicator, hHπ]
    · have hpt : p.carrier ≤ H.1.carrier ↔ tA.carrier ≤ H.1.carrier := by
        constructor
        · intro hpH
          exact le_trans htaA (sup_le H.2 hpH)
        · intro htH
          exact le_trans hpaA (sup_le H.2 htH)
      simp [pointOrHyperplaneIndicator, hHπ, hpt]
  · intro H
    rw [hfb H]
    by_cases hHπ : H.1.carrier ≤ π.carrier
    · simp [pointOrHyperplaneIndicator, hHπ]
    · have hqt : q.carrier ≤ H.1.carrier ↔ tA.carrier ≤ H.1.carrier := by
        constructor
        · intro hqH
          have htBH : tB.carrier ≤ H.1.carrier :=
            le_trans htbB (sup_le H.2 hqH)
          rw [hta_eq]
          exact htBH
        · intro htH
          have htBH : tB.carrier ≤ H.1.carrier := by simpa [hta_eq] using htH
          exact le_trans hqB (sup_le H.2 htBH)
      simp [pointOrHyperplaneIndicator, hHπ, hqt]
  · exact htcA

/-- A point representative in a carrier disjoint from an external anchor is unique on that
anchor fiber.  This is the rank-two incidence sharpening used to compare two choices of the
third anchor in the antiflag hull. -/
theorem same_anchor_point_indicator_eq_of_external
    {n k : ℕ} (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hkn : k < n)
    (A : Submodule K V) (c r s : LinFlat K V 1)
    (hcA : ¬c.carrier ≤ A) (hrA : r.carrier ≤ A) (hsA : s.carrier ≤ A)
    (hfr : ∀ H : LinFlat.Above c k,
      pointIndicator r H.1 = pointIndicator s H.1) :
    r.carrier = s.carrier := by
  have hspan := same_anchor_point_indicator_span hV hk hkn c r s
    (pointIndicator r) (by intro H; rfl) (by intro H; exact hfr H)
  have hrs : r.carrier ≤ s.carrier :=
    strip_anchor_submodule A s.carrier c r
      (fun h => hcA (le_trans h (sup_le le_rfl hsA))) hrA hspan.1
  have hsr : s.carrier ≤ r.carrier :=
    strip_anchor_submodule A r.carrier c s
      (fun h => hcA (le_trans h (sup_le le_rfl hrA))) hsA hspan.2
  exact le_antisymm hrs hsr

/-- A version of the avoiding extension `exists_flat_between_of_le` which keeps the carrier
inside a prescribed flat. -/

theorem exists_flat_between_avoiding_vector {r k s : ℕ}
    (S : LinFlat K V s) (U : LinFlat K V r) (hUS : U.carrier ≤ S.carrier)
    (q : V) (hqS : q ∈ S.carrier) (hqU : q ∉ U.carrier)
    (hrk : r ≤ k) (hks : k < s) :
    ∃ C : LinFlat K V k, U.carrier ≤ C.carrier ∧ C.carrier ≤ S.carrier ∧ q ∉ C.carrier := by
  let I : Submodule K S.carrier := U.carrier.comap S.carrier.subtype
  let qS : S.carrier := ⟨q, hqS⟩
  have hqI : qS ∉ I := by
    intro hqI
    exact hqU hqI
  obtain ⟨ψ, hψq, hIψ⟩ := Submodule.exists_le_ker_of_notMem hqI
  have hsurj : Function.Surjective ψ := by
    intro y
    refine ⟨(y / ψ qS) • qS, ?_⟩
    have hscale : y / ψ qS * ψ qS = y := div_mul_cancel₀ y hψq
    simp [map_smul, hscale]
  have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hsum := LinearMap.finrank_range_add_finrank_ker ψ
  have hHsubfin : Module.finrank K (LinearMap.ker ψ) = s - 1 := by
    rw [hrange, finrank_top, S.finrank_eq] at hsum
    have hs : 1 + Module.finrank K (LinearMap.ker ψ) = s := by
      simpa using hsum
    omega
  let Hsub : Submodule K S.carrier := LinearMap.ker ψ
  let Hcarrier : Submodule K V := Hsub.map S.carrier.subtype
  have hHfin : Module.finrank K Hcarrier = s - 1 := by
    rw [Submodule.finrank_map_subtype_eq, hHsubfin]
  have hHS : Hcarrier ≤ S.carrier := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact y.2
  have hUH : U.carrier ≤ Hcarrier := by
    intro x hx
    refine ⟨⟨x, hUS hx⟩, ?_, rfl⟩
    exact hIψ hx
  let Htop : LinFlat K V (k + (s - 1 - k)) := {
    carrier := Hcarrier
    finrank_eq := by
      rw [hHfin]
      omega
  }
  obtain ⟨C, hUC, hCH⟩ := exists_flat_between_of_le U Htop hUH hrk
  refine ⟨C, hUC, le_trans hCH hHS, ?_⟩
  intro hqC
  have hqH : q ∈ Hcarrier := hCH hqC
  rcases hqH with ⟨y, hy, hyq⟩
  have hy_eq : (y : V) = q := by simpa using hyq
  have hyS : y = qS := by
    apply Subtype.ext
    exact hy_eq
  apply hψq
  simpa [Hsub, hyS] using hy

/-- The two witness flats used throughout the mixed point/hyperplane quotient case
(Lemma 4.7). -/

theorem exists_mixed_fiber_witnesses {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier) :
    ∃ C₁ C₀ : LinFlat K V k,
      a.carrier ≤ C₁.carrier ∧ C₁.carrier ≤ π₀.carrier ∧
      a.carrier ≤ C₀.carrier ∧ ¬C₀.carrier ≤ π₀.carrier ∧
      ¬ell.carrier ≤ C₁.carrier ∧ ¬ell.carrier ≤ C₀.carrier := by
  have hkn : k < n := by omega
  have hks : k < n - 1 := by omega
  let P₀ : LinFlat K V (k + (n - 1 - k)) := {
    carrier := π₀.carrier
    finrank_eq := by rw [π₀.finrank_eq]; omega
  }
  obtain ⟨C₁, haC₁, hC₁P₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
  have hC₁π₀ : C₁.carrier ≤ π₀.carrier := by
    simpa [P₀] using hC₁P₀
  have hπ₀notell : ¬π₀.carrier ≤ ell.carrier := by
    intro hπ₀ell
    have hdim := Submodule.finrank_mono hπ₀ell
    rw [π₀.finrank_eq, ell.finrank_eq] at hdim
    omega
  have hC₁ell : ¬ell.carrier ≤ C₁.carrier := by
    intro hellC₁
    exact hellπ₀ (le_trans hellC₁ hC₁π₀)
  have hvaway : ∃ v : V, v ∈ ell.carrier ∧ v ∉ π₀.carrier := by
    by_contra hnone
    apply hellπ₀
    intro v hv
    by_contra hvπ₀
    exact hnone ⟨v, hv, hvπ₀⟩
  have hway : ∃ w : V, w ∈ π₀.carrier ∧ w ∉ ell.carrier := by
    by_contra hnone
    apply hπ₀notell
    intro w hw
    by_contra hwEll
    exact hnone ⟨w, hw, hwEll⟩
  rcases hvaway with ⟨v, hvell, hvπ₀⟩
  rcases hway with ⟨w, hwπ₀, hwEll⟩
  let r : V := v + w
  have hrπ₀ : r ∉ π₀.carrier := by
    intro hr
    apply hvπ₀
    have hsub : v = r - w := by
      change v = (v + w) - w
      abel
    rw [hsub]
    exact π₀.carrier.sub_mem hr hwπ₀
  have hrEll : r ∉ ell.carrier := by
    intro hr
    apply hwEll
    have hsub : w = r - v := by
      change w = (v + w) - v
      abel
    rw [hsub]
    exact ell.carrier.sub_mem hr hvell
  have hra : r ∉ a.carrier := by
    intro hra
    exact hrπ₀ (haπ₀ hra)
  let U : LinFlat K V 2 := {
    carrier := a.carrier ⊔ Submodule.span K ({r} : Set V)
    finrank_eq := by rw [Submodule.finrank_sup_span_singleton hra, a.finrank_eq]
  }
  have hrU : r ∈ U.carrier := by
    exact (show Submodule.span K ({r} : Set V) ≤ U.carrier from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton r))
  have hellnotU : ¬ell.carrier ≤ U.carrier := by
    intro hellU
    have hEq : ell.carrier = U.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hellU
      rw [ell.finrank_eq, U.finrank_eq]
    exact hrEll (by rw [hEq]; exact hrU)
  have hqaway : ∃ q : V, q ∈ ell.carrier ∧ q ∉ U.carrier := by
    by_contra hnone
    apply hellnotU
    intro q hq
    by_contra hqU
    exact hnone ⟨q, hq, hqU⟩
  rcases hqaway with ⟨q, hqell, hqU⟩
  obtain ⟨C₀, hUC₀, hqC₀⟩ := exists_flat_superset_avoiding hV U q hqU (by omega) hkn
  have haC₀ : a.carrier ≤ C₀.carrier := le_trans le_sup_left hUC₀
  have hrC₀ : r ∈ C₀.carrier := hUC₀ hrU
  have hC₀π₀ : ¬C₀.carrier ≤ π₀.carrier := by
    intro hC₀π₀
    exact hrπ₀ (hC₀π₀ hrC₀)
  have hC₀ell : ¬ell.carrier ≤ C₀.carrier := by
    intro hellC₀
    exact hqC₀ (hellC₀ hqell)
  exact ⟨C₁, C₀, haC₁, hC₁π₀, haC₀, hC₀π₀, hC₁ell, hC₀ell⟩

/-- The constant alternatives cannot realize a positive mixed fiber. -/
theorem not_constant_quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (hconst : f = (fun _ => (1 : ℝ)) ∨ f = (fun _ => (0 : ℝ))) : False := by
  obtain ⟨C₁, C₀, haC₁, hC₁π₀, haC₀, hC₀π₀, hC₁ell, hC₀ell⟩ :=
    exists_mixed_fiber_witnesses hV hk hnk π₀ a haπ₀ ell hellπ₀
  have hone : f C₁ = 1 := by
    rw [hfiber C₁ haC₁]
    simp [hC₁π₀]
  have hzero : f C₀ = 0 := by
    rw [hfiber C₀ haC₀]
    simp [hC₀π₀, hC₀ell]
  rcases hconst with hconst1 | hconst0
  · have hconst1' : f C₀ = 1 := by rw [hconst1]
    linarith
  · have hconst0' : f C₁ = 0 := by rw [hconst0]
    linarith

/-- A positive point indicator cannot realize a positive mixed fiber. -/
theorem not_pointIndicator_quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (hfp : f = pointIndicator p) : False := by
  obtain ⟨C₁, C₀, haC₁, hC₁π₀, haC₀, hC₀π₀, _hC₁ell, hC₀ell⟩ :=
    exists_mixed_fiber_witnesses hV hk hnk π₀ a haπ₀ ell hellπ₀
  have hone : f C₁ = 1 := by
    rw [hfiber C₁ haC₁]
    simp [hC₁π₀]
  have hzero : f C₀ = 0 := by
    rw [hfiber C₀ haC₀]
    simp [hC₀π₀, hC₀ell]
  by_cases hpa : p = a
  · subst p
    have hfpzero : f C₀ = 1 := by
      calc
        f C₀ = pointIndicator a C₀ := by rw [hfp]
        _ = 1 := by simp [pointIndicator, haC₀]
    linarith
  · by_cases hpπ₀ : p.carrier ≤ π₀.carrier
    · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ a.carrier := by
        by_contra hnone
        apply hpa
        apply LinFlat.ext
        apply Submodule.eq_of_le_of_finrank_eq
        · intro v hv
          by_contra hva
          exact hnone ⟨v, hv, hva⟩
        · rw [p.finrank_eq, a.finrank_eq]
      rcases hpaway with ⟨v, hvp, hva⟩
      have hkn : k < n := by omega
      have hks : k < n - 1 := by omega
      obtain ⟨C, haC, hCπ₀, hvC⟩ :=
        exists_flat_between_avoiding_vector (r := 1) (k := k) (s := n - 1)
          π₀ a haπ₀ v (hpπ₀ hvp) hva (by omega) hks
      have hpC : ¬p.carrier ≤ C.carrier := by
        intro hpC
        exact hvC (hpC hvp)
      have hfone : f C = 1 := by
        rw [hfiber C haC]
        simp [hCπ₀]
      have hfzero : f C = 0 := by
        calc
          f C = pointIndicator p C := by rw [hfp]
          _ = 0 := by simp [pointIndicator, hpC]
      linarith
    · have hpC : ¬p.carrier ≤ C₁.carrier := by
        intro hpC
        exact hpπ₀ (le_trans hpC hC₁π₀)
      have hfzero : f C₁ = 0 := by
        calc
          f C₁ = pointIndicator p C₁ := by rw [hfp]
          _ = 0 := by simp [pointIndicator, hpC]
      linarith

/-- The negative point case is impossible unless `k = 2` and `p ∉ ell`. This is the first
case in the paper's mixed-fiber argument. -/
theorem not_pointNeg_quotient_case_pt_pl_k_gt_two_or_mem {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1)
    (ell : LinFlat K V 2) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (hfp : f = fun S => 1 - pointIndicator p S)
    (hk3 : 3 ≤ k ∨ p.carrier ≤ ell.carrier) : False := by
  have hkn : k < n := by omega
  by_cases hpell : p.carrier ≤ ell.carrier
  · let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨C, hEllC, _⟩ := exists_flat_between_of_le ell Top le_top (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans haell hEllC
    have hpC : p.carrier ≤ C.carrier := le_trans hpell hEllC
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hEllC]
    have hzero : f C = 0 := by
      calc
        f C = 1 - pointIndicator p C := by rw [hfp]
        _ = 0 := by simp [pointIndicator, hpC]
    linarith
  · have hk3' : 3 ≤ k := hk3.resolve_right hpell
    have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ ell.carrier := by
      by_contra hnone
      apply hpell
      intro v hv
      by_contra hvell
      exact hnone ⟨v, hv, hvell⟩
    rcases hpaway with ⟨v, hvp, hvell⟩
    have hv0 : v ≠ 0 := by
      intro hv0
      apply hvell
      rw [hv0]
      exact ell.carrier.zero_mem
    let U : LinFlat K V 3 := {
      carrier := ell.carrier ⊔ Submodule.span K ({v} : Set V)
      finrank_eq := by
        rw [Submodule.finrank_sup_span_singleton hvell, ell.finrank_eq]
    }
    have hEllU : ell.carrier ≤ U.carrier := le_sup_left
    have hpU : p.carrier ≤ U.carrier := by
      have hEqpv : p.carrier = Submodule.span K ({v} : Set V) := by
        have hEq : Submodule.span K ({v} : Set V) = p.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp)
          rw [finrank_span_singleton hv0, p.finrank_eq]
        exact hEq.symm
      rw [hEqpv]
      exact (Submodule.span_singleton_le_iff_mem v U.carrier).2
        ((show Submodule.span K ({v} : Set V) ≤ U.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton v)))
    let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨C, hUC, _⟩ := exists_flat_between_of_le U Top le_top (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans haell (le_trans hEllU hUC)
    have hpC : p.carrier ≤ C.carrier := le_trans hpU hUC
    have hEllC : ell.carrier ≤ C.carrier := le_trans hEllU hUC
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hEllC]
    have hzero : f C = 0 := by
      calc
        f C = 1 - pointIndicator p C := by rw [hfp]
        _ = 0 := by simp [pointIndicator, hpC]
    linarith

/-- The remaining negative-point case `k = 2`, `p ∉ ell` is ruled out by a 2-flat through
the anchor which avoids both the point and the mixed line while leaving the prescribed
hyperplane. -/
theorem not_pointNeg_quotient_case_pt_pl_k_eq_two {n : ℕ}
    (hV : Module.finrank K V = n) (hnk : 2 ≤ n - 2)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2) (haell : a.carrier ≤ ell.carrier)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V 2 → ℝ)
    (hfiber : ∀ K : LinFlat K V 2, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (hpell : ¬p.carrier ≤ ell.carrier)
    (hfp : f = fun S => 1 - pointIndicator p S) : False := by
  have hn : 4 ≤ n := by omega
  have hpa : p ≠ a := by
    intro hpa
    apply hpell
    rw [hpa]
    exact haell
  have hpaway : ∃ u : V, u ∈ p.carrier ∧ u ∉ ell.carrier := by
    by_contra hnone
    apply hpell
    intro u hu
    by_contra huell
    exact hnone ⟨u, hu, huell⟩
  rcases hpaway with ⟨u, hup, huell⟩
  have hu0 : u ≠ 0 := by
    intro hu0
    apply huell
    rw [hu0]
    exact ell.carrier.zero_mem
  have hEqpu : p.carrier = Submodule.span K ({u} : Set V) := by
    have hEq : Submodule.span K ({u} : Set V) = p.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem u p.carrier).2 hup)
      rw [finrank_span_singleton hu0, p.finrank_eq]
    exact hEq.symm
  let W : LinFlat K V 3 := {
    carrier := ell.carrier ⊔ Submodule.span K ({u} : Set V)
    finrank_eq := by
      rw [Submodule.finrank_sup_span_singleton huell, ell.finrank_eq]
  }
  have hpW : p.carrier ≤ W.carrier := by
    rw [hEqpu]
    exact (Submodule.span_singleton_le_iff_mem u W.carrier).2
      ((show Submodule.span K ({u} : Set V) ≤ W.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton u)))
  have hπ₀notW : ¬π₀.carrier ≤ W.carrier := by
    intro hπ₀W
    have hdim := Submodule.finrank_mono hπ₀W
    rw [π₀.finrank_eq, W.finrank_eq] at hdim
    have hn4 : n = 4 := by omega
    have hEq : π₀.carrier = W.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hπ₀W
      rw [π₀.finrank_eq, W.finrank_eq, hn4]
    apply hellπ₀
    rw [hEq]
    exact le_sup_left
  have hway : ∃ w : V, w ∈ π₀.carrier ∧ w ∉ W.carrier := by
    by_contra hnone
    apply hπ₀notW
    intro w hw
    by_contra hwW
    exact hnone ⟨w, hw, hwW⟩
  have hvaway : ∃ v : V, v ∈ ell.carrier ∧ v ∉ π₀.carrier := by
    by_contra hnone
    apply hellπ₀
    intro v hv
    by_contra hvπ₀
    exact hnone ⟨v, hv, hvπ₀⟩
  rcases hway with ⟨w, hwπ₀, hwW⟩
  rcases hvaway with ⟨v, hvell, hvπ₀⟩
  let r : V := v + w
  have hrπ₀ : r ∉ π₀.carrier := by
    intro hr
    apply hvπ₀
    have hsub : v = r - w := by
      change v = (v + w) - w
      abel
    rw [hsub]
    exact π₀.carrier.sub_mem hr hwπ₀
  have hrW : r ∉ W.carrier := by
    intro hr
    apply hwW
    have hsub : w = r - v := by
      change w = (v + w) - v
      abel
    rw [hsub]
    exact W.carrier.sub_mem hr ((le_sup_left : ell.carrier ≤ W.carrier) hvell)
  have hra : r ∉ a.carrier := by
    intro hra
    exact hrπ₀ (haπ₀ hra)
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ p.carrier
    finrank_eq := by
      have hinter : a.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hpa
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
      rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
      omega
  }
  have hAW : A.carrier ≤ W.carrier := by
    refine sup_le ?_ hpW
    exact le_trans haell le_sup_left
  let U : LinFlat K V 2 := {
    carrier := a.carrier ⊔ Submodule.span K ({r} : Set V)
    finrank_eq := by rw [Submodule.finrank_sup_span_singleton hra, a.finrank_eq]
  }
  have hrU : r ∈ U.carrier := by
    exact (show Submodule.span K ({r} : Set V) ≤ U.carrier from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton r))
  have hpU : ¬p.carrier ≤ U.carrier := by
    intro hpU
    have hAU : A.carrier ≤ U.carrier := sup_le le_sup_left hpU
    have hEq : A.carrier = U.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hAU
      rw [A.finrank_eq, U.finrank_eq]
    exact hrW (hAW (by rw [hEq]; exact hrU))
  have haU : a.carrier ≤ U.carrier := le_sup_left
  have hnotellU : ¬ell.carrier ≤ U.carrier := by
    intro hellU
    have hEq : ell.carrier = U.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hellU
      rw [ell.finrank_eq, U.finrank_eq]
    have hrEll : r ∈ ell.carrier := by rw [hEq]; exact hrU
    exact hrW ((le_sup_left : ell.carrier ≤ W.carrier) hrEll)
  have hnotUπ₀ : ¬U.carrier ≤ π₀.carrier := by
    intro hUπ₀
    exact hrπ₀ (hUπ₀ hrU)
  have hzero : f U = 0 := by
    rw [hfiber U haU]
    simp [hnotUπ₀, hnotellU]
  have hone : f U = 1 := by
    calc
      f U = 1 - pointIndicator p U := by rw [hfp]
      _ = 1 := by simp [pointIndicator, hpU]
  linarith

/-- A positive hyperplane indicator cannot realize a mixed fiber. -/
theorem not_hyperplaneIndicator_quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2) (haell : a.carrier ≤ ell.carrier)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (π : LinFlat K V (n - 1)) (hfp : f = hyperplaneIndicator π) : False := by
  have hkn : k < n := by omega
  let Top : LinFlat K V (k + (n - k)) := {
    carrier := ⊤
    finrank_eq := by rw [finrank_top, hV]; omega
  }
  obtain ⟨Cell, hEllCell, _⟩ := exists_flat_between_of_le ell Top le_top (by omega)
  have haCell : a.carrier ≤ Cell.carrier := le_trans haell hEllCell
  by_cases hellπ : ell.carrier ≤ π.carrier
  · have hπ₀notπ : ¬π₀.carrier ≤ π.carrier := by
      intro hπ₀π
      have hEq : π₀.carrier = π.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hπ₀π
        rw [π₀.finrank_eq, π.finrank_eq]
      apply hellπ₀
      rw [hEq]
      exact hellπ
    have hqaway : ∃ q : V, q ∈ π₀.carrier ∧ q ∉ π.carrier := by
      by_contra hnone
      apply hπ₀notπ
      intro q hq
      by_contra hqπ
      exact hnone ⟨q, hq, hqπ⟩
    rcases hqaway with ⟨q, hqπ₀, hqπ⟩
    have hqa : q ∉ a.carrier := by
      intro hqa
      exact hqπ (hellπ (haell hqa))
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
      finrank_eq := by rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
    }
    have hUπ₀ : U.carrier ≤ π₀.carrier := by
      refine sup_le haπ₀ ?_
      exact (Submodule.span_singleton_le_iff_mem q π₀.carrier).2 hqπ₀
    let P₀ : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π₀.carrier
      finrank_eq := by rw [π₀.finrank_eq]; omega
    }
    obtain ⟨C, hUC, hCP₀⟩ := exists_flat_between_of_le U P₀ hUπ₀ (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
    have hqU : q ∈ U.carrier := by
      exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton q))
    have hqC : q ∈ C.carrier := hUC hqU
    have hnotCπ : ¬C.carrier ≤ π.carrier := by
      intro hCπ
      exact hqπ (hCπ hqC)
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hCπ₀]
    have hzero : f C = 0 := by
      calc
        f C = hyperplaneIndicator π C := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hnotCπ]
    linarith
  · have hnotCellπ : ¬Cell.carrier ≤ π.carrier := by
      intro hCellπ
      exact hellπ (le_trans hEllCell hCellπ)
    have hone : f Cell = 1 := by
      rw [hfiber Cell haCell]
      simp [hEllCell]
    have hzero : f Cell = 0 := by
      calc
        f Cell = hyperplaneIndicator π Cell := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hnotCellπ]
    linarith

/-- A complemented hyperplane indicator cannot realize a positive mixed fiber. -/
theorem not_hyperplaneNeg_quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (π : LinFlat K V (n - 1)) (hfp : f = fun S => 1 - hyperplaneIndicator π S) : False := by
  have hkn : k < n := by omega
  let P₀ : LinFlat K V (k + (n - 1 - k)) := {
    carrier := π₀.carrier
    finrank_eq := by rw [π₀.finrank_eq]; omega
  }
  obtain ⟨Cinside, haCinside, hCinsideP₀⟩ :=
    exists_flat_between_of_le a P₀ haπ₀ (by omega)
  have hCinsideπ₀ : Cinside.carrier ≤ π₀.carrier := by
    simpa [P₀] using hCinsideP₀
  have honeinside : f Cinside = 1 := by
    rw [hfiber Cinside haCinside]
    simp [hCinsideπ₀]
  by_cases hEq : π.carrier = π₀.carrier
  · have hzero : f Cinside = 0 := by
      calc
        f Cinside = 1 - hyperplaneIndicator π Cinside := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hCinsideπ₀, hEq]
    linarith
  · by_cases haπ : a.carrier ≤ π.carrier
    · have hsup : π₀.carrier ⊔ π.carrier = ⊤ := by
        by_contra hsup
        have hdimlt := Submodule.finrank_lt hsup
        rw [hV] at hdimlt
        have hdimge : n - 1 ≤ Module.finrank K
            (π₀.carrier ⊔ π.carrier : Submodule K V) := by
          simpa [π₀.finrank_eq] using
            Submodule.finrank_mono (show π₀.carrier ≤ π₀.carrier ⊔ π.carrier from le_sup_left)
        have hdim : Module.finrank K
            (π₀.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by omega
        have hEq₀ : π₀.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_left
          rw [π₀.finrank_eq, hdim]
        have hEqπ : π.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_right
          rw [π.finrank_eq, hdim]
        apply hEq
        exact (hEq₀.trans hEqπ.symm).symm
      let I : Submodule K V := π₀.carrier ⊓ π.carrier
      have hIfin : Module.finrank K I = n - 2 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq π₀.carrier π.carrier
        rw [hsup, finrank_top, hV, π₀.finrank_eq, π.finrank_eq] at hsum
        have hsum' : n + Module.finrank K
            (π₀.carrier ⊓ π.carrier : Submodule K V) = (n - 1) + (n - 1) := by
          simpa using hsum
        have hIfin' : Module.finrank K
            (π₀.carrier ⊓ π.carrier : Submodule K V) = n - 2 := by omega
        simpa [I] using hIfin'
      have haI : a.carrier ≤ I := le_inf haπ₀ haπ
      let P : LinFlat K V (k + (n - 2 - k)) := {
        carrier := I
        finrank_eq := by rw [hIfin]; omega
      }
      obtain ⟨C, haC, hCP⟩ := exists_flat_between_of_le a P haI (by omega)
      have hCπ₀ : C.carrier ≤ π₀.carrier := le_trans hCP inf_le_left
      have hCπ : C.carrier ≤ π.carrier := le_trans hCP inf_le_right
      have hone : f C = 1 := by
        rw [hfiber C haC]
        simp [hCπ₀]
      have hzero : f C = 0 := by
        calc
          f C = 1 - hyperplaneIndicator π C := by rw [hfp]
          _ = 0 := by simp [hyperplaneIndicator, hCπ]
      linarith
    · rcases exists_mixed_fiber_witnesses hV hk hnk π₀ a haπ₀ ell hellπ₀ with
        ⟨C₁, C₀, haC₁, hC₁π₀, haC₀, hC₀π₀, hC₁ell, hC₀ell⟩
      have hnotC₀π : ¬C₀.carrier ≤ π.carrier := by
        intro hC₀π
        exact haπ (le_trans haC₀ hC₀π)
      have hzero : f C₀ = 0 := by
        rw [hfiber C₀ haC₀]
        simp [hC₀π₀, hC₀ell]
      have hone : f C₀ = 1 := by
        calc
          f C₀ = 1 - hyperplaneIndicator π C₀ := by rw [hfp]
          _ = 1 := by simp [hyperplaneIndicator, hnotC₀π]
      linarith

/-- In the positive mixed case, once the global hyperplane is the fiber hyperplane, the point
must lie on the mixed line and cannot be the anchor. -/
theorem pointOrHyperplaneIndicator_same_hyperplane_quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1)) (hpπ : ¬p.carrier ≤ π.carrier)
    (hEq : π.carrier = π₀.carrier)
    (hfp : f = pointOrHyperplaneIndicator p π) : p.carrier ≤ ell.carrier ∧ p ≠ a := by
  have hkn : k < n := by omega
  obtain ⟨C₁, C₀, haC₁, hC₁π₀, haC₀, hC₀π₀, _hC₁ell, hC₀ell⟩ :=
    exists_mixed_fiber_witnesses hV hk hnk π₀ a haπ₀ ell hellπ₀
  have hzero : f C₀ = 0 := by
    rw [hfiber C₀ haC₀]
    simp [hC₀π₀, hC₀ell]
  have hpne : p ≠ a := by
    intro hpa
    subst p
    have hone : f C₀ = 1 := by
      calc
        f C₀ = pointOrHyperplaneIndicator a π C₀ := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, haC₀]
    linarith
  have hpell : p.carrier ≤ ell.carrier := by
    by_contra hpell
    have hpπ₀ : ¬p.carrier ≤ π₀.carrier := by
      intro hpπ₀
      apply hpπ
      simpa [hEq] using hpπ₀
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ p.carrier
      finrank_eq := by
        have hinter : a.carrier ⊓ p.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hpne
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
        rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
        omega
    }
    have hpU : p.carrier ≤ U.carrier := le_sup_right
    have hUπ₀ : ¬U.carrier ≤ π₀.carrier := by
      intro hUπ₀
      exact hpπ₀ (le_trans hpU hUπ₀)
    have hEllU : ¬ell.carrier ≤ U.carrier := by
      intro hEllU
      have hEqU : ell.carrier = U.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hEllU
        rw [ell.finrank_eq, U.finrank_eq]
      apply hpell
      rw [hEqU]
      exact le_sup_right
    have hqaway : ∃ q : V, q ∈ ell.carrier ∧ q ∉ U.carrier := by
      by_contra hnone
      apply hEllU
      intro q hq
      by_contra hqU
      exact hnone ⟨q, hq, hqU⟩
    rcases hqaway with ⟨q, hqell, hqU⟩
    obtain ⟨C, hUC, hqC⟩ := exists_flat_superset_avoiding hV U q hqU hk hkn
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hpC : p.carrier ≤ C.carrier := le_trans hpU hUC
    have hnotCπ₀ : ¬C.carrier ≤ π₀.carrier := by
      intro hCπ₀
      exact hpπ₀ (le_trans hpC hCπ₀)
    have hnotellC : ¬ell.carrier ≤ C.carrier := by
      intro hEllC
      exact hqC (hEllC hqell)
    have hzeroC : f C = 0 := by
      rw [hfiber C haC]
      simp [hnotCπ₀, hnotellC]
    have honeC : f C = 1 := by
      calc
        f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, hpC]
    linarith
  exact ⟨hpell, hpne⟩

/-- A pair of distinct hyperplanes admits an anchored `k`-flat inside `π₀`, outside `π`, and
avoiding a prescribed point. This is the incidence witness for the distinct-hyperplane mixed
case. -/
theorem exists_flat_inside_pi0_outside_pi_avoiding_point {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (π : LinFlat K V (n - 1))
    (hneq : π.carrier ≠ π₀.carrier)
    (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (p : LinFlat K V 1) (hpπ : ¬p.carrier ≤ π.carrier) (hpne : p ≠ a) :
    ∃ C : LinFlat K V k, a.carrier ≤ C.carrier ∧ C.carrier ≤ π₀.carrier ∧
      ¬C.carrier ≤ π.carrier ∧ ¬p.carrier ≤ C.carrier := by
  have hkn : k < n := by omega
  have hks : k < n - 1 := by omega
  have hsup : π₀.carrier ⊔ π.carrier = ⊤ := by
    by_contra hsup
    have hdimlt := Submodule.finrank_lt hsup
    rw [hV] at hdimlt
    have hdimge : n - 1 ≤ Module.finrank K
        (π₀.carrier ⊔ π.carrier : Submodule K V) := by
      simpa [π₀.finrank_eq] using
        Submodule.finrank_mono (show π₀.carrier ≤ π₀.carrier ⊔ π.carrier from le_sup_left)
    have hdim : Module.finrank K
        (π₀.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by omega
    have hEq₀ : π₀.carrier = π₀.carrier ⊔ π.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq le_sup_left
      rw [π₀.finrank_eq, hdim]
    have hEqπ : π.carrier = π₀.carrier ⊔ π.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq le_sup_right
      rw [π.finrank_eq, hdim]
    apply hneq
    exact (hEq₀.trans hEqπ.symm).symm
  let I : Submodule K V := π₀.carrier ⊓ π.carrier
  have hIfin : Module.finrank K I = n - 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq π₀.carrier π.carrier
    rw [hsup, finrank_top, hV, π₀.finrank_eq, π.finrank_eq] at hsum
    have hsum' : n + Module.finrank K
        (π₀.carrier ⊓ π.carrier : Submodule K V) = (n - 1) + (n - 1) := by
      simpa using hsum
    have hIfin' : Module.finrank K
        (π₀.carrier ⊓ π.carrier : Submodule K V) = n - 2 := by omega
    simpa [I] using hIfin'
  have hπ₀notπ : ¬π₀.carrier ≤ π.carrier := by
    intro hπ₀π
    have hEq : π₀.carrier = π.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hπ₀π
      rw [π₀.finrank_eq, π.finrank_eq]
    exact hneq hEq.symm
  have hqaway : ∃ q : V, q ∈ π₀.carrier ∧ q ∉ π.carrier := by
    by_contra hnone
    apply hπ₀notπ
    intro q hq
    by_contra hqπ
    exact hnone ⟨q, hq, hqπ⟩
  rcases hqaway with ⟨q₀, hq₀π₀, hq₀π⟩
  by_cases hpπ₀ : p.carrier ≤ π₀.carrier
  · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ a.carrier := by
      by_contra hnone
      apply hpne
      apply LinFlat.ext
      apply Submodule.eq_of_le_of_finrank_eq
      · intro v hv
        by_contra hva
        exact hnone ⟨v, hv, hva⟩
      · rw [p.finrank_eq, a.finrank_eq]
    rcases hpaway with ⟨v, hvp, hva⟩
    let A : LinFlat K V 2 := {
      carrier := a.carrier ⊔ p.carrier
      finrank_eq := by
        have hinter : a.carrier ⊓ p.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hpne
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
        rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
        omega
    }
    have hInotA : ¬I ≤ A.carrier := by
      intro hIA
      have hdim := Submodule.finrank_mono hIA
      rw [hIfin, A.finrank_eq] at hdim
      have hn4 : n = 4 := by omega
      have hEqIA : I = A.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hIA
        rw [hIfin, A.finrank_eq, hn4]
      apply hpπ
      have hpI : p.carrier ≤ I := by
        rw [hEqIA]
        exact le_sup_right
      exact le_trans hpI inf_le_right
    have hqawayA : ∃ q : V, q ∈ π₀.carrier ∧ q ∉ π.carrier ∧ q ∉ A.carrier := by
      by_cases hq₀A : q₀ ∈ A.carrier
      · have hIaway : ∃ t : V, t ∈ I ∧ t ∉ A.carrier := by
          by_contra hnone
          apply hInotA
          intro t ht
          by_contra htA
          exact hnone ⟨t, ht, htA⟩
        rcases hIaway with ⟨t, htI, htA⟩
        let q : V := q₀ + t
        have hqπ₀ : q ∈ π₀.carrier :=
          π₀.carrier.add_mem hq₀π₀ ((inf_le_left : I ≤ π₀.carrier) htI)
        have hqπ : q ∉ π.carrier := by
          intro hqπ
          apply hq₀π
          have hsub : q₀ = q - t := by
            change q₀ = (q₀ + t) - t
            abel
          rw [hsub]
          exact π.carrier.sub_mem hqπ ((inf_le_right : I ≤ π.carrier) htI)
        have hqA : q ∉ A.carrier := by
          intro hqA
          apply htA
          have hsub : t = q - q₀ := by
            change t = (q₀ + t) - q₀
            abel
          rw [hsub]
          exact A.carrier.sub_mem hqA hq₀A
        exact ⟨q, hqπ₀, hqπ, hqA⟩
      · exact ⟨q₀, hq₀π₀, hq₀π, hq₀A⟩
    rcases hqawayA with ⟨q, hqπ₀, hqπ, hqA⟩
    have hqa : q ∉ a.carrier := by
      intro hqa
      exact hqA ((le_sup_left : a.carrier ≤ A.carrier) hqa)
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
      finrank_eq := by rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
    }
    have hUπ₀ : U.carrier ≤ π₀.carrier := by
      refine sup_le haπ₀ ?_
      exact (Submodule.span_singleton_le_iff_mem q π₀.carrier).2 hqπ₀
    have hqU : q ∈ U.carrier := by
      exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton q))
    have hv0 : v ≠ 0 := by
      intro hv0
      apply hva
      rw [hv0]
      exact a.carrier.zero_mem
    have hEqpv : p.carrier = Submodule.span K ({v} : Set V) := by
      have hEq : Submodule.span K ({v} : Set V) = p.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem v p.carrier).2 hvp)
        rw [finrank_span_singleton hv0, p.finrank_eq]
      exact hEq.symm
    have hvU : v ∉ U.carrier := by
      intro hvU
      have hpU : p.carrier ≤ U.carrier := by
        rw [hEqpv]
        exact (Submodule.span_singleton_le_iff_mem v U.carrier).2 hvU
      have hAU : A.carrier ≤ U.carrier := sup_le le_sup_left hpU
      have hEqAU : A.carrier = U.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hAU
        rw [A.finrank_eq, U.finrank_eq]
      exact hqA (hEqAU.symm ▸ hqU)
    have hvπ₀ : v ∈ π₀.carrier := hpπ₀ hvp
    obtain ⟨C, hUC, hCπ₀, hvC⟩ :=
      exists_flat_between_avoiding_vector (r := 2) (k := k) (s := n - 1)
        π₀ U hUπ₀ v hvπ₀ hvU (by omega) hks
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hpC : ¬p.carrier ≤ C.carrier := by
      intro hpC
      exact hvC (hpC hvp)
    have hqC : q ∈ C.carrier := hUC hqU
    have hnotCπ : ¬C.carrier ≤ π.carrier := by
      intro hCπ
      exact hqπ (hCπ hqC)
    exact ⟨C, haC, hCπ₀, hnotCπ, hpC⟩
  · have hInota : ¬I ≤ a.carrier := by
      intro hIa
      have hdim := Submodule.finrank_mono hIa
      rw [hIfin, a.finrank_eq] at hdim
      omega
    have hqawayA : ∃ q : V, q ∈ π₀.carrier ∧ q ∉ π.carrier ∧ q ∉ a.carrier := by
      by_cases hq₀a : q₀ ∈ a.carrier
      · have hIaway : ∃ t : V, t ∈ I ∧ t ∉ a.carrier := by
          by_contra hnone
          apply hInota
          intro t ht
          by_contra htA
          exact hnone ⟨t, ht, htA⟩
        rcases hIaway with ⟨t, htI, htA⟩
        let q : V := q₀ + t
        have hqπ₀ : q ∈ π₀.carrier :=
          π₀.carrier.add_mem hq₀π₀ ((inf_le_left : I ≤ π₀.carrier) htI)
        have hqπ : q ∉ π.carrier := by
          intro hqπ
          apply hq₀π
          have hsub : q₀ = q - t := by
            change q₀ = (q₀ + t) - t
            abel
          rw [hsub]
          exact π.carrier.sub_mem hqπ ((inf_le_right : I ≤ π.carrier) htI)
        have hqa : q ∉ a.carrier := by
          intro hqa
          apply htA
          have hsub : t = q - q₀ := by
            change t = (q₀ + t) - q₀
            abel
          rw [hsub]
          exact a.carrier.sub_mem hqa hq₀a
        exact ⟨q, hqπ₀, hqπ, hqa⟩
      · exact ⟨q₀, hq₀π₀, hq₀π, hq₀a⟩
    rcases hqawayA with ⟨q, hqπ₀, hqπ, hqa⟩
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
      finrank_eq := by rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
    }
    have hUπ₀ : U.carrier ≤ π₀.carrier := by
      refine sup_le haπ₀ ?_
      exact (Submodule.span_singleton_le_iff_mem q π₀.carrier).2 hqπ₀
    let P₀ : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π₀.carrier
      finrank_eq := by rw [π₀.finrank_eq]; omega
    }
    obtain ⟨C, hUC, hCP₀⟩ := exists_flat_between_of_le U P₀ hUπ₀ (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
    have hqU : q ∈ U.carrier := by
      exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton q))
    have hqC : q ∈ C.carrier := hUC hqU
    have hnotCπ : ¬C.carrier ≤ π.carrier := by
      intro hCπ
      exact hqπ (hCπ hqC)
    have hpC : ¬p.carrier ≤ C.carrier := by
      intro hpC
      exact hpπ₀ (le_trans hpC hCπ₀)
    exact ⟨C, haC, hCπ₀, hnotCπ, hpC⟩

/-- The distinct-hyperplane positive mixed case is incompatible with the quotient fiber: the
incidence lemma `exists_flat_inside_pi0_outside_pi_avoiding_point` supplies a single anchored flat
on which both indicators vanish. -/
theorem not_pointOrHyperplaneIndicator_distinct_hyperplane_quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2) (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hneq : π.carrier ≠ π₀.carrier) (hpπ : ¬p.carrier ≤ π.carrier)
    (hfp : f = pointOrHyperplaneIndicator p π) : False := by
  obtain ⟨C₁, C₀, haC₁, hC₁π₀, haC₀, hC₀π₀, _hC₁ell, hC₀ell⟩ :=
    exists_mixed_fiber_witnesses hV hk hnk π₀ a haπ₀ ell hellπ₀
  have hzero : f C₀ = 0 := by
    rw [hfiber C₀ haC₀]
    simp [hC₀π₀, hC₀ell]
  have hpne : p ≠ a := by
    intro hpa
    subst p
    have hone : f C₀ = 1 := by
      calc
        f C₀ = pointOrHyperplaneIndicator a π C₀ := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, haC₀]
    linarith
  obtain ⟨C, haC, hCπ₀, hCπ, hpC⟩ :=
    exists_flat_inside_pi0_outside_pi_avoiding_point hV hk hnk π₀ π hneq a haπ₀ p hpπ hpne
  have honeC : f C = 1 := by
    rw [hfiber C haC]
    simp [hCπ₀]
  have hzeroC : f C = 0 := by
    calc
      f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
      _ = 0 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
  linarith

/-- The remaining sign case of Lemma 4.7, in the range `3 ≤ n - k`: a complemented global
mixed indicator `f = 1 - (p⁺ ∨ π⁺)` cannot satisfy the positive mixed fiber rule
`f(K) = 1` iff `K ≤ π₀` or `ell ≤ K` on the `k`-flats `K` through the anchor. -/

theorem not_mixedNeg_quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 3 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2) (haell : a.carrier ≤ ell.carrier)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hfp : f = fun S => 1 - pointOrHyperplaneIndicator p π S) : False := by
  have find_out : ∀ (T U : Submodule K V), U ≤ T →
      Module.finrank K U < Module.finrank K T →
      ∃ z : V, z ∈ T ∧ z ∉ U := by
    intro T U hUT hdim
    by_contra hnone
    have hTU : T ≤ U := by
      intro z hz
      by_contra hzU
      exact hnone ⟨z, hz, hzU⟩
    have hEq : T = U := le_antisymm hTU hUT
    have hdimEq := congrArg (fun W : Submodule K V => Module.finrank K W) hEq
    rw [hEq] at hdim
    omega
  have avoid_two : ∀ (H₁ H₂ S L P E : Submodule K V),
      S = H₁ ⊓ H₂ → L ≤ S → P ⊓ S = L → E ⊓ S = L →
      Module.finrank K L + 2 ≤ Module.finrank K S →
      (∃ r : V, r ∉ H₁ ∧ r ∉ H₂) →
      ∃ r : V, r ∉ H₁ ∧ r ∉ H₂ ∧ r ∉ P ∧ r ∉ E := by
    intro H₁ H₂ S L P E hS hLS hPS hES hdim hbase
    rcases hbase with ⟨r₀, hr₀₁, hr₀₂⟩
    have hS₁ : S ≤ H₁ := by rw [hS]; exact inf_le_left
    have hS₂ : S ≤ H₂ := by rw [hS]; exact inf_le_right
    have hLSlt : Module.finrank K L < Module.finrank K S := by omega
    have chooseS : ∃ z : V, z ∈ S ∧ z ∉ L := find_out S L hLS hLSlt
    by_cases hP : ∃ w : V, w ∈ S ∧ r₀ + w ∈ P
    · by_cases hE : ∃ w : V, w ∈ S ∧ r₀ + w ∈ E
      · obtain ⟨w₁, hw₁S, hw₁P⟩ := hP
        obtain ⟨w₂, hw₂S, hw₂E⟩ := hE
        let d : V := w₂ - w₁
        by_cases hd : d ∈ L
        · obtain ⟨z, hzS, hzL⟩ := chooseS
          let w : V := z + w₁
          have hwS : w ∈ S := by
            dsimp [w]
            exact S.add_mem hzS hw₁S
          have hzdL : z - d ∉ L := by
            intro hzd
            apply hzL
            have hzEq : z = (z - d) + d := by abel
            rw [hzEq]
            exact L.add_mem hzd hd
          refine ⟨r₀ + w, ?_, ?_, ?_, ?_⟩
          · intro hr
            apply hr₀₁
            have hrEq : r₀ = (r₀ + w) - w := by abel
            rw [hrEq]
            exact H₁.sub_mem hr (hS₁ hwS)
          · intro hr
            apply hr₀₂
            have hrEq : r₀ = (r₀ + w) - w := by abel
            rw [hrEq]
            exact H₂.sub_mem hr (hS₂ hwS)
          · intro hr
            have htmp := P.sub_mem hr hw₁P
            have hdiff : z ∈ P := by
              have heq : (r₀ + w) - (r₀ + w₁) = z := by
                dsimp [w]
                abel
              rw [heq] at htmp
              exact htmp
            have hzInf : z ∈ P ⊓ S := ⟨hdiff, hzS⟩
            rw [hPS] at hzInf
            exact hzL hzInf
          · intro hr
            have htmp := E.sub_mem hr hw₂E
            have hdiff : z - d ∈ E := by
              have heq : (r₀ + w) - (r₀ + w₂) = z - d := by
                dsimp [w, d]
                abel
              rw [heq] at htmp
              exact htmp
            have hdiffS : z - d ∈ S := by
              dsimp [d]
              exact S.sub_mem hzS (S.sub_mem hw₂S hw₁S)
            have hzInf : z - d ∈ E ⊓ S := ⟨hdiff, hdiffS⟩
            rw [hES] at hzInf
            exact hzdL hzInf
        · let U : Submodule K V := L ⊔ Submodule.span K ({d} : Set V)
          have hdS : d ∈ S := by
            dsimp [d]
            exact S.sub_mem hw₂S hw₁S
          have hUS : U ≤ S := by
            dsimp [U]
            exact sup_le hLS
              ((Submodule.span_singleton_le_iff_mem d S).2 hdS)
          have hUfin : Module.finrank K U = Module.finrank K L + 1 := by
            dsimp [U]
            rw [Submodule.finrank_sup_span_singleton hd]
          have hUlt : Module.finrank K U < Module.finrank K S := by
            rw [hUfin]
            omega
          obtain ⟨z, hzS, hzU⟩ := find_out S U hUS hUlt
          let w : V := z + w₁
          have hwS : w ∈ S := by
            dsimp [w]
            exact S.add_mem hzS hw₁S
          have hzdL : z - d ∉ L := by
            intro hzd
            apply hzU
            have hzEq : z = (z - d) + d := by abel
            rw [hzEq]
            exact U.add_mem ((show L ≤ U from le_sup_left) hzd)
              ((show Submodule.span K ({d} : Set V) ≤ U from le_sup_right)
                (Submodule.subset_span (Set.mem_singleton d)))
          refine ⟨r₀ + w, ?_, ?_, ?_, ?_⟩
          · intro hr
            apply hr₀₁
            have hrEq : r₀ = (r₀ + w) - w := by abel
            rw [hrEq]
            exact H₁.sub_mem hr (hS₁ hwS)
          · intro hr
            apply hr₀₂
            have hrEq : r₀ = (r₀ + w) - w := by abel
            rw [hrEq]
            exact H₂.sub_mem hr (hS₂ hwS)
          · intro hr
            have htmp := P.sub_mem hr hw₁P
            have hdiff : z ∈ P := by
              have heq : (r₀ + w) - (r₀ + w₁) = z := by
                dsimp [w]
                abel
              rw [heq] at htmp
              exact htmp
            have hzInf : z ∈ P ⊓ S := ⟨hdiff, hzS⟩
            rw [hPS] at hzInf
            exact hzU ((show L ≤ U from le_sup_left) hzInf)
          · intro hr
            have htmp := E.sub_mem hr hw₂E
            have hdiff : z - d ∈ E := by
              have heq : (r₀ + w) - (r₀ + w₂) = z - d := by
                dsimp [w, d]
                abel
              rw [heq] at htmp
              exact htmp
            have hdiffS : z - d ∈ S := by
              dsimp [d]
              exact S.sub_mem hzS (S.sub_mem hw₂S hw₁S)
            have hzInf : z - d ∈ E ⊓ S := ⟨hdiff, hdiffS⟩
            rw [hES] at hzInf
            exact hzdL hzInf
      · obtain ⟨w₁, hw₁S, hw₁P⟩ := hP
        obtain ⟨z, hzS, hzL⟩ := chooseS
        let w : V := z + w₁
        have hwS : w ∈ S := by
          dsimp [w]
          exact S.add_mem hzS hw₁S
        refine ⟨r₀ + w, ?_, ?_, ?_, ?_⟩
        · intro hr
          apply hr₀₁
          have hrEq : r₀ = (r₀ + w) - w := by abel
          rw [hrEq]
          exact H₁.sub_mem hr (hS₁ hwS)
        · intro hr
          apply hr₀₂
          have hrEq : r₀ = (r₀ + w) - w := by abel
          rw [hrEq]
          exact H₂.sub_mem hr (hS₂ hwS)
        · intro hr
          have htmp := P.sub_mem hr hw₁P
          have hdiff : z ∈ P := by
            have heq : (r₀ + w) - (r₀ + w₁) = z := by
              dsimp [w]
              abel
            rw [heq] at htmp
            exact htmp
          have hzInf : z ∈ P ⊓ S := ⟨hdiff, hzS⟩
          rw [hPS] at hzInf
          exact hzL hzInf
        · intro hr
          exact hE ⟨w, hwS, hr⟩
    · by_cases hE : ∃ w : V, w ∈ S ∧ r₀ + w ∈ E
      · obtain ⟨w₂, hw₂S, hw₂E⟩ := hE
        obtain ⟨z, hzS, hzL⟩ := chooseS
        let w : V := z + w₂
        have hwS : w ∈ S := by
          dsimp [w]
          exact S.add_mem hzS hw₂S
        refine ⟨r₀ + w, ?_, ?_, ?_, ?_⟩
        · intro hr
          apply hr₀₁
          have hrEq : r₀ = (r₀ + w) - w := by abel
          rw [hrEq]
          exact H₁.sub_mem hr (hS₁ hwS)
        · intro hr
          apply hr₀₂
          have hrEq : r₀ = (r₀ + w) - w := by abel
          rw [hrEq]
          exact H₂.sub_mem hr (hS₂ hwS)
        · intro hr
          exact hP ⟨w, hwS, hr⟩
        · intro hr
          have htmp := E.sub_mem hr hw₂E
          have hdiff : z ∈ E := by
            have heq : (r₀ + w) - (r₀ + w₂) = z := by
              dsimp [w]
              abel
            rw [heq] at htmp
            exact htmp
          have hzInf : z ∈ E ⊓ S := ⟨hdiff, hzS⟩
          rw [hES] at hzInf
          exact hzL hzInf
      · obtain ⟨z, hzS, hzL⟩ := chooseS
        let r := r₀ + z
        have hrS : z ∈ S := hzS
        refine ⟨r, ?_, ?_, ?_, ?_⟩
        · intro hr
          apply hr₀₁
          have hrEq : r₀ = r - z := by dsimp [r]; abel
          rw [hrEq]
          exact H₁.sub_mem hr (hS₁ hrS)
        · intro hr
          apply hr₀₂
          have hrEq : r₀ = r - z := by dsimp [r]; abel
          rw [hrEq]
          exact H₂.sub_mem hr (hS₂ hrS)
        · exact fun hr => hP ⟨z, hzS, hr⟩
        · exact fun hr => hE ⟨z, hzS, hr⟩
  have hnk2 : 2 ≤ n - k := by omega
  have hkn : k < n := by omega
  have hellπ : ¬ell.carrier ≤ π.carrier := by
    intro hellπ
    let P : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π.carrier
      finrank_eq := by rw [π.finrank_eq]; omega
    }
    obtain ⟨C, hEllC, hCP⟩ := exists_flat_between_of_le ell P hellπ (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans haell hEllC
    have hCπ : C.carrier ≤ π.carrier := by simpa [P] using hCP
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hEllC]
    have hzero : f C = 0 := by
      calc
        f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 0 := by simp [pointOrHyperplaneIndicator, hCπ]
    linarith
  have point_inf_bot : ∀ (q : LinFlat K V 1) (S : Submodule K V),
      ¬q.carrier ≤ S → q.carrier ⊓ S = ⊥ := by
    intro q S hqS
    have hle : (q.carrier ⊓ S : Submodule K V) ≤ q.carrier := inf_le_left
    have hdimle : Module.finrank K (q.carrier ⊓ S : Submodule K V) ≤ 1 := by
      simpa [q.finrank_eq] using Submodule.finrank_mono hle
    rcases Nat.eq_zero_or_pos (Module.finrank K (q.carrier ⊓ S : Submodule K V)) with
      hzero | hpos
    · exact Submodule.finrank_eq_zero.mp hzero
    · have hone : Module.finrank K (q.carrier ⊓ S : Submodule K V) = 1 := by omega
      have hEq : q.carrier ⊓ S = q.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hle
        simpa [q.finrank_eq] using hone
      exact False.elim (hqS (by rw [← hEq]; exact inf_le_right))
  have hell_inf_pi0 : ell.carrier ⊓ π₀.carrier = a.carrier := by
    have hainter : a.carrier ≤ ell.carrier ⊓ π₀.carrier := by
      intro x hx
      exact ⟨haell hx, haπ₀ hx⟩
    have hleell : (ell.carrier ⊓ π₀.carrier : Submodule K V) ≤ ell.carrier := inf_le_left
    have hdimle : Module.finrank K (ell.carrier ⊓ π₀.carrier : Submodule K V) ≤ 2 := by
      simpa [ell.finrank_eq] using Submodule.finrank_mono hleell
    have hdimne : Module.finrank K (ell.carrier ⊓ π₀.carrier : Submodule K V) ≠ 2 := by
      intro htwo
      have hEq : ell.carrier ⊓ π₀.carrier = ell.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hleell
        rw [ell.finrank_eq]
        exact htwo
      exact hellπ₀ (by rw [← hEq]; exact inf_le_right)
    have hdimle1 : Module.finrank K (ell.carrier ⊓ π₀.carrier : Submodule K V) ≤ 1 := by
      omega
    have hdimge : 1 ≤ Module.finrank K (ell.carrier ⊓ π₀.carrier : Submodule K V) := by
      have hdim := Submodule.finrank_mono hainter
      simpa [a.finrank_eq] using hdim
    have hdim : Module.finrank K (ell.carrier ⊓ π₀.carrier : Submodule K V) = 1 := by omega
    symm
    apply Submodule.eq_of_le_of_finrank_eq hainter
    rw [a.finrank_eq, hdim]
  by_cases haπ : a.carrier ≤ π.carrier
  · by_cases hEqπ : π.carrier = π₀.carrier
    · let Pbase : LinFlat K V ((k - 1) + (n - k)) := {
        carrier := π₀.carrier
        finrank_eq := by rw [π₀.finrank_eq]; omega
      }
      have haPbase : a.carrier ≤ Pbase.carrier := by simpa [Pbase] using haπ₀
      obtain ⟨L, hLa, hLP⟩ := exists_flat_between_of_le a Pbase haPbase (by omega)
      have hLS : L.carrier ≤ π₀.carrier := by simpa [Pbase] using hLP
      have hpπ₀ : ¬p.carrier ≤ π₀.carrier := by
        intro hpπ₀
        exact hpπ (by simpa [hEqπ] using hpπ₀)
      have hpS : ¬p.carrier ≤ π₀.carrier := hpπ₀
      have hpInf : p.carrier ⊓ π₀.carrier = ⊥ := point_inf_bot p π₀.carrier hpS
      have hpL : ¬p.carrier ≤ L.carrier := by
        intro hpL
        apply hpπ₀
        intro x hx
        exact hLS (hpL hx)
      have hPL : L.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact point_inf_bot p L.carrier hpL
      have hPfin : Module.finrank K (L.carrier ⊔ p.carrier : Submodule K V) = k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.carrier p.carrier
        rw [hPL, finrank_bot, L.finrank_eq, p.finrank_eq] at hsum
        omega
      have hLell : L.carrier ⊓ ell.carrier = a.carrier := by
        have hle : L.carrier ⊓ ell.carrier ≤ a.carrier := by
          intro x hx
          have hxπ₀ : x ∈ π₀.carrier := hLS hx.1
          have hxinf : x ∈ ell.carrier ⊓ π₀.carrier := ⟨hx.2, hxπ₀⟩
          rw [hell_inf_pi0] at hxinf
          exact hxinf
        apply Submodule.eq_of_le_of_finrank_eq hle
        have hge : 1 ≤ Module.finrank K (L.carrier ⊓ ell.carrier : Submodule K V) := by
          have hle' : a.carrier ≤ L.carrier ⊓ ell.carrier := by
            intro x hx
            exact ⟨hLa hx, haell hx⟩
          simpa [a.finrank_eq] using Submodule.finrank_mono hle'
        have hle' : Module.finrank K (L.carrier ⊓ ell.carrier : Submodule K V) ≤ 1 := by
          simpa [a.finrank_eq] using Submodule.finrank_mono hle
        rw [a.finrank_eq]
        omega
      have hEfin : Module.finrank K (L.carrier ⊔ ell.carrier : Submodule K V) = k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.carrier ell.carrier
        rw [hLell, L.finrank_eq, ell.finrank_eq, a.finrank_eq] at hsum
        omega
      have hPS : (L.carrier ⊔ p.carrier) ⊓ π₀.carrier = L.carrier := by
        rw [sup_inf_assoc_of_le p.carrier hLS, hpInf]
        simp
      have hES : (L.carrier ⊔ ell.carrier) ⊓ π₀.carrier = L.carrier := by
        rw [sup_inf_assoc_of_le ell.carrier hLS]
        have hEllS : ell.carrier ⊓ π₀.carrier ≤ L.carrier := by
          rw [hell_inf_pi0]
          exact hLa
        exact sup_eq_left.mpr hEllS
      obtain ⟨r, hr0⟩ : ∃ r : V, r ∉ π₀.carrier := by
        have hlt : Module.finrank K π₀.carrier < Module.finrank K (⊤ : Submodule K V) := by
          rw [π₀.finrank_eq, finrank_top, hV]
          omega
        obtain ⟨r, _hrtop, hr⟩ := find_out (⊤ : Submodule K V) π₀.carrier le_top hlt
        exact ⟨r, hr⟩
      obtain ⟨r, hr1, hr2, hrP, hrE⟩ :=
        avoid_two π₀.carrier π₀.carrier π₀.carrier L.carrier
          (L.carrier ⊔ p.carrier) (L.carrier ⊔ ell.carrier)
          (by simp) hLS hPS hES (by rw [L.finrank_eq, π₀.finrank_eq]; omega)
          ⟨r, hr0, hr0⟩
      have hrL : r ∉ L.carrier := by
        intro hrL
        exact hrP ((show L.carrier ≤ L.carrier ⊔ p.carrier from le_sup_left) hrL)
      let C : LinFlat K V k := {
        carrier := L.carrier ⊔ Submodule.span K ({r} : Set V)
        finrank_eq := by rw [Submodule.finrank_sup_span_singleton hrL, L.finrank_eq]; omega
      }
      have haC : a.carrier ≤ C.carrier := le_trans hLa le_sup_left
      have hrC : r ∈ C.carrier := by
        exact (show Submodule.span K ({r} : Set V) ≤ C.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton r))
      have hpC : ¬p.carrier ≤ C.carrier := by
        intro hpC
        have hPC : L.carrier ⊔ p.carrier ≤ C.carrier := sup_le le_sup_left hpC
        have hEq : L.carrier ⊔ p.carrier = C.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hPC
          rw [hPfin, C.finrank_eq]
        exact hrP (by rw [hEq]; exact hrC)
      have hellC : ¬ell.carrier ≤ C.carrier := by
        intro hellC
        have hEC : L.carrier ⊔ ell.carrier ≤ C.carrier := sup_le le_sup_left hellC
        have hEq : L.carrier ⊔ ell.carrier = C.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hEC
          rw [hEfin, C.finrank_eq]
        exact hrE (by rw [hEq]; exact hrC)
      have hCπ₀ : ¬C.carrier ≤ π₀.carrier := by intro h; exact hr1 (h hrC)
      have hCπ : ¬C.carrier ≤ π.carrier := by
        intro h
        exact hCπ₀ (by simpa [hEqπ] using h)
      have hzero : f C = 0 := by
        rw [hfiber C haC]
        simp [hCπ₀, hellC]
      have hone : f C = 1 := by
        calc
          f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
          _ = 1 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
      linarith
    · let S : Submodule K V := π₀.carrier ⊓ π.carrier
      have hπ₀notπ : ¬π₀.carrier ≤ π.carrier := by
        intro h
        have hEq : π₀.carrier = π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq h
          rw [π₀.finrank_eq, π.finrank_eq]
        exact hEqπ hEq.symm
      have hπnotπ₀ : ¬π.carrier ≤ π₀.carrier := by
        intro h
        have hEq : π.carrier = π₀.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq h
          rw [π.finrank_eq, π₀.finrank_eq]
        exact hEqπ hEq
      have hsup : π₀.carrier ⊔ π.carrier = ⊤ := by
        by_contra h
        have hdimlt := Submodule.finrank_lt h
        rw [hV] at hdimlt
        have hdimge : n - 1 ≤ Module.finrank K
            (π₀.carrier ⊔ π.carrier : Submodule K V) := by
          simpa [π₀.finrank_eq] using
            Submodule.finrank_mono (show π₀.carrier ≤ π₀.carrier ⊔ π.carrier from le_sup_left)
        have hdim : Module.finrank K
            (π₀.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by omega
        have hEq₀ : π₀.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_left
          rw [π₀.finrank_eq, hdim]
        have hEqπ' : π.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_right
          rw [π.finrank_eq, hdim]
        exact hEqπ (hEq₀.trans hEqπ'.symm).symm
      have hSfin : Module.finrank K S = n - 2 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq π₀.carrier π.carrier
        rw [hsup, finrank_top, hV, π₀.finrank_eq, π.finrank_eq] at hsum
        dsimp [S]
        omega
      have haS : a.carrier ≤ S := by
        intro x hx
        exact ⟨haπ₀ hx, haπ hx⟩
      let Pbase : LinFlat K V ((k - 1) + (n - k - 1)) := {
        carrier := S
        finrank_eq := by rw [hSfin]; omega
      }
      obtain ⟨L, hLa, hLP⟩ := exists_flat_between_of_le a Pbase haS (by omega)
      have hLS : L.carrier ≤ S := by simpa [Pbase] using hLP
      have hpS : ¬p.carrier ≤ S := by
        intro hpS
        exact hpπ (le_trans hpS inf_le_right)
      have hpInf : p.carrier ⊓ S = ⊥ := point_inf_bot p S hpS
      have hpL : ¬p.carrier ≤ L.carrier := by
        intro hpL
        apply hpS
        intro x hx
        exact hLS (hpL hx)
      have hPL : L.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact point_inf_bot p L.carrier hpL
      have hPfin : Module.finrank K (L.carrier ⊔ p.carrier : Submodule K V) = k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.carrier p.carrier
        rw [hPL, finrank_bot, L.finrank_eq, p.finrank_eq] at hsum
        omega
      have hLell : L.carrier ⊓ ell.carrier = a.carrier := by
        have hle : L.carrier ⊓ ell.carrier ≤ a.carrier := by
          intro x hx
          have hxπ₀ : x ∈ π₀.carrier := (show S ≤ π₀.carrier from inf_le_left) (hLS hx.1)
          have hxinf : x ∈ ell.carrier ⊓ π₀.carrier := ⟨hx.2, hxπ₀⟩
          rw [hell_inf_pi0] at hxinf
          exact hxinf
        apply Submodule.eq_of_le_of_finrank_eq hle
        have hge : 1 ≤ Module.finrank K (L.carrier ⊓ ell.carrier : Submodule K V) := by
          have hle' : a.carrier ≤ L.carrier ⊓ ell.carrier := by
            intro x hx
            exact ⟨hLa hx, haell hx⟩
          simpa [a.finrank_eq] using Submodule.finrank_mono hle'
        have hle' : Module.finrank K (L.carrier ⊓ ell.carrier : Submodule K V) ≤ 1 := by
          simpa [a.finrank_eq] using Submodule.finrank_mono hle
        rw [a.finrank_eq]
        omega
      have hEfin : Module.finrank K (L.carrier ⊔ ell.carrier : Submodule K V) = k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.carrier ell.carrier
        rw [hLell, L.finrank_eq, ell.finrank_eq, a.finrank_eq] at hsum
        omega
      have hPS : (L.carrier ⊔ p.carrier) ⊓ S = L.carrier := by
        rw [sup_inf_assoc_of_le p.carrier hLS, hpInf]
        simp
      have hES : (L.carrier ⊔ ell.carrier) ⊓ S = L.carrier := by
        rw [sup_inf_assoc_of_le ell.carrier hLS]
        have hEllS : ell.carrier ⊓ S ≤ L.carrier := by
          exact le_trans (inf_le_inf_left ell.carrier (show S ≤ π₀.carrier from inf_le_left)) (by
            rw [hell_inf_pi0]
            exact hLa)
        exact sup_eq_left.mpr hEllS
      have hbase : ∃ r : V, r ∉ π₀.carrier ∧ r ∉ π.carrier := by
        obtain ⟨u, huπ₀, huπ⟩ : ∃ u : V, u ∈ π₀.carrier ∧ u ∉ π.carrier := by
          by_contra hnone
          apply hπ₀notπ
          intro u hu
          by_contra huπ'
          exact hnone ⟨u, hu, huπ'⟩
        obtain ⟨v, hvπ, hvπ₀⟩ : ∃ v : V, v ∈ π.carrier ∧ v ∉ π₀.carrier := by
          by_contra hnone
          apply hπnotπ₀
          intro v hv
          by_contra hvπ₀'
          exact hnone ⟨v, hv, hvπ₀'⟩
        let r : V := u + v
        have hrπ₀ : r ∉ π₀.carrier := by
          intro hr
          apply hvπ₀
          have hsub : v = r - u := by dsimp [r]; abel
          rw [hsub]
          exact π₀.carrier.sub_mem hr huπ₀
        have hrπ : r ∉ π.carrier := by
          intro hr
          apply huπ
          have hsub : u = r - v := by dsimp [r]; abel
          rw [hsub]
          exact π.carrier.sub_mem hr hvπ
        exact ⟨r, hrπ₀, hrπ⟩
      obtain ⟨r, hrπ₀, hrπ, hrP, hrE⟩ :=
        avoid_two π₀.carrier π.carrier S L.carrier (L.carrier ⊔ p.carrier)
          (L.carrier ⊔ ell.carrier) (by rfl) hLS hPS hES
          (by rw [L.finrank_eq, hSfin]; omega) hbase
      have hrL : r ∉ L.carrier := by
        intro h
        exact hrP ((show L.carrier ≤ L.carrier ⊔ p.carrier from le_sup_left) h)
      let C : LinFlat K V k := {
        carrier := L.carrier ⊔ Submodule.span K ({r} : Set V)
        finrank_eq := by rw [Submodule.finrank_sup_span_singleton hrL, L.finrank_eq]; omega
      }
      have haC : a.carrier ≤ C.carrier := le_trans hLa le_sup_left
      have hrC : r ∈ C.carrier := by
        exact (show Submodule.span K ({r} : Set V) ≤ C.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton r))
      have hCπ₀ : ¬C.carrier ≤ π₀.carrier := by intro h; exact hrπ₀ (h hrC)
      have hCπ : ¬C.carrier ≤ π.carrier := by intro h; exact hrπ (h hrC)
      have hpC : ¬p.carrier ≤ C.carrier := by
        intro hpC
        have hPC : L.carrier ⊔ p.carrier ≤ C.carrier := sup_le le_sup_left hpC
        have hEq : L.carrier ⊔ p.carrier = C.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hPC
          rw [hPfin, C.finrank_eq]
        exact hrP (by rw [hEq]; exact hrC)
      have hellC : ¬ell.carrier ≤ C.carrier := by
        intro hellC
        have hEC : L.carrier ⊔ ell.carrier ≤ C.carrier := sup_le le_sup_left hellC
        have hEq : L.carrier ⊔ ell.carrier = C.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hEC
          rw [hEfin, C.finrank_eq]
        exact hrE (by rw [hEq]; exact hrC)
      have hzero : f C = 0 := by
        rw [hfiber C haC]
        simp [hCπ₀, hellC]
      have hone : f C = 1 := by
        calc
          f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
          _ = 1 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
      linarith
  · by_cases hpπ₀ : p.carrier ≤ π₀.carrier
    · by_cases hpa : p = a
      · subst p
        let Pbase : LinFlat K V (k + (n - 1 - k)) := {
          carrier := π₀.carrier
          finrank_eq := by rw [π₀.finrank_eq]; omega
        }
        obtain ⟨C, haC, hCP⟩ := exists_flat_between_of_le a Pbase haπ₀ (by omega)
        have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [Pbase] using hCP
        have hone : f C = 1 := by rw [hfiber C haC]; simp [hCπ₀]
        have hzero : f C = 0 := by
          calc
            f C = 1 - pointOrHyperplaneIndicator a π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, haC]
        linarith
      · let U : LinFlat K V 2 := {
          carrier := a.carrier ⊔ p.carrier
          finrank_eq := by
            have hinter : a.carrier ⊓ p.carrier = ⊥ := by
              rw [inf_comm]
              exact pointCarrier_inf_eq_bot_of_ne hpa
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
            rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
            omega
        }
        let Pbase : LinFlat K V (k + (n - 1 - k)) := {
          carrier := π₀.carrier
          finrank_eq := by rw [π₀.finrank_eq]; omega
        }
        obtain ⟨C, hUC, hCP⟩ := exists_flat_between_of_le U Pbase
          (sup_le haπ₀ hpπ₀) (by omega)
        have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
        have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
        have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [Pbase] using hCP
        have hone : f C = 1 := by rw [hfiber C haC]; simp [hCπ₀]
        have hzero : f C = 0 := by
          calc
            f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, hpC]
        linarith
    · by_cases hpell : p.carrier ≤ ell.carrier
      · let Top : LinFlat K V (k + (n - k)) := {
          carrier := ⊤
          finrank_eq := by rw [finrank_top, hV]; omega
        }
        obtain ⟨C, hEllC, _⟩ := exists_flat_between_of_le ell Top le_top (by omega)
        have haC : a.carrier ≤ C.carrier := le_trans haell hEllC
        have hpC : p.carrier ≤ C.carrier := le_trans hpell hEllC
        have hone : f C = 1 := by rw [hfiber C haC]; simp [hEllC]
        have hzero : f C = 0 := by
          calc
            f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, hpC]
        linarith
      · by_cases hk3 : 3 ≤ k
        · have hpInf : (ell.carrier ⊓ p.carrier : Submodule K V) = ⊥ := by
            have hle : (ell.carrier ⊓ p.carrier : Submodule K V) ≤ p.carrier := inf_le_right
            have hdimle : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) ≤ 1 := by
              simpa [p.finrank_eq] using Submodule.finrank_mono hle
            rcases Nat.eq_zero_or_pos (Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V)) with
              hzero | hpos
            · exact Submodule.finrank_eq_zero.mp hzero
            · have hone : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) = 1 := by omega
              have hEq : ell.carrier ⊓ p.carrier = p.carrier := by
                apply Submodule.eq_of_le_of_finrank_eq hle
                simpa [p.finrank_eq] using hone
              exact False.elim (hpell (by rw [← hEq]; exact inf_le_left))
          let U : LinFlat K V 3 := {
            carrier := ell.carrier ⊔ p.carrier
            finrank_eq := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq ell.carrier p.carrier
              rw [hpInf, finrank_bot, ell.finrank_eq, p.finrank_eq] at hsum
              omega
          }
          let Top : LinFlat K V (k + (n - k)) := {
            carrier := ⊤
            finrank_eq := by rw [finrank_top, hV]; omega
          }
          obtain ⟨C, hUC, _⟩ := exists_flat_between_of_le U Top le_top hk3
          have haC : a.carrier ≤ C.carrier := le_trans haell (le_trans le_sup_left hUC)
          have hEllC : ell.carrier ≤ C.carrier := le_trans le_sup_left hUC
          have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
          have hone : f C = 1 := by rw [hfiber C haC]; simp [hEllC]
          have hzero : f C = 0 := by
            calc
              f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
              _ = 0 := by simp [pointOrHyperplaneIndicator, hpC]
          linarith
        · have hk2 : k = 2 := by omega
          subst k
          have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ ell.carrier := by
            by_contra hnone
            apply hpell
            intro v hv
            by_contra hvell
            exact hnone ⟨v, hv, hvell⟩
          rcases hpaway with ⟨v, hvp, hvell⟩
          obtain ⟨H, hEllH, hvH⟩ :=
            exists_flat_superset_avoiding hV ell v hvell (by omega) (k := n - 1) (by omega)
          have hHneq : H.carrier ≠ π₀.carrier := by
            intro hEq
            apply hellπ₀
            rw [← hEq]
            exact hEllH
          have hπ₀notH : ¬π₀.carrier ≤ H.carrier := by
            intro h
            have hEq : π₀.carrier = H.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq h
              rw [π₀.finrank_eq, H.finrank_eq]
            exact hHneq hEq.symm
          have hHnotπ₀ : ¬H.carrier ≤ π₀.carrier := by
            intro h
            have hEq : H.carrier = π₀.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq h
              rw [H.finrank_eq, π₀.finrank_eq]
            exact hHneq hEq
          let S : Submodule K V := π₀.carrier ⊓ H.carrier
          have hsup : π₀.carrier ⊔ H.carrier = ⊤ := by
            by_contra h
            have hdimlt := Submodule.finrank_lt h
            rw [hV] at hdimlt
            have hdimge : n - 1 ≤ Module.finrank K
                (π₀.carrier ⊔ H.carrier : Submodule K V) := by
              simpa [π₀.finrank_eq] using
                Submodule.finrank_mono (show π₀.carrier ≤ π₀.carrier ⊔ H.carrier from le_sup_left)
            have hdim : Module.finrank K
                (π₀.carrier ⊔ H.carrier : Submodule K V) = n - 1 := by omega
            have hEq₀ : π₀.carrier = π₀.carrier ⊔ H.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq le_sup_left
              rw [π₀.finrank_eq, hdim]
            have hEqH : H.carrier = π₀.carrier ⊔ H.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq le_sup_right
              rw [H.finrank_eq, hdim]
            exact hHneq (hEq₀.trans hEqH.symm).symm
          have hSfin : Module.finrank K S = n - 2 := by
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq π₀.carrier H.carrier
            rw [hsup, finrank_top, hV, π₀.finrank_eq, H.finrank_eq] at hsum
            dsimp [S]
            omega
          have haa : a.carrier ≠ ell.carrier := by
            intro hEq
            have hdim := congrArg (fun W : Submodule K V => Module.finrank K W) hEq
            rw [a.finrank_eq, ell.finrank_eq] at hdim
            omega
          have hqaway : ∃ q : V, q ∈ ell.carrier ∧ q ∉ a.carrier := by
            by_contra hnone
            apply (lt_of_le_of_ne haell haa).2
            intro q hq
            by_contra hqa
            exact hnone ⟨q, hq, hqa⟩
          rcases hqaway with ⟨q, hqell, hqa⟩
          have haS : a.carrier ≤ S := by
            intro x hx
            dsimp [S]
            exact ⟨haπ₀ hx, hEllH (haell hx)⟩
          have hpS : ¬p.carrier ≤ S := by
            intro hpS
            exact hpπ₀ (le_trans hpS inf_le_left)
          have hpInf : p.carrier ⊓ S = ⊥ := point_inf_bot p S hpS
          have hPS : (a.carrier ⊔ p.carrier) ⊓ S = a.carrier := by
            rw [sup_inf_assoc_of_le p.carrier haS, hpInf]
            simp
          have hES : ell.carrier ⊓ S = a.carrier := by
            apply Submodule.eq_of_le_of_finrank_eq
              (show ell.carrier ⊓ S ≤ a.carrier from by
                intro x hx
                have hxπ₀ : x ∈ π₀.carrier := (show S ≤ π₀.carrier from inf_le_left) hx.2
                have hxinf : x ∈ ell.carrier ⊓ π₀.carrier := ⟨hx.1, hxπ₀⟩
                rw [hell_inf_pi0] at hxinf
                exact hxinf)
            rw [a.finrank_eq]
            have hge : 1 ≤ Module.finrank K (ell.carrier ⊓ S : Submodule K V) := by
              have hle : a.carrier ≤ ell.carrier ⊓ S := by
                intro x hx
                dsimp [S]
                exact ⟨haell hx, ⟨haπ₀ hx, hEllH (haell hx)⟩⟩
              simpa [a.finrank_eq] using Submodule.finrank_mono hle
            have hle : Module.finrank K (ell.carrier ⊓ S : Submodule K V) ≤ 1 := by
              have hle' : ell.carrier ⊓ S ≤ a.carrier := by
                intro x hx
                have hxπ₀ : x ∈ π₀.carrier := (show S ≤ π₀.carrier from by
                  dsimp [S]
                  exact inf_le_left) hx.2
                have hxinf : x ∈ ell.carrier ⊓ π₀.carrier := ⟨hx.1, hxπ₀⟩
                rw [hell_inf_pi0] at hxinf
                exact hxinf
              simpa [a.finrank_eq] using Submodule.finrank_mono hle'
            omega
          have hbase : ∃ r : V, r ∉ π₀.carrier ∧ r ∉ H.carrier := by
            obtain ⟨u, huπ₀, huH⟩ : ∃ u : V, u ∈ π₀.carrier ∧ u ∉ H.carrier := by
              by_contra hnone
              apply hπ₀notH
              intro u hu
              by_contra huH'
              exact hnone ⟨u, hu, huH'⟩
            obtain ⟨v, hvH, hvπ₀⟩ : ∃ v : V, v ∈ H.carrier ∧ v ∉ π₀.carrier := by
              by_contra hnone
              apply hHnotπ₀
              intro v hv
              by_contra hvπ₀'
              exact hnone ⟨v, hv, hvπ₀'⟩
            let r : V := u + v
            have hrπ₀ : r ∉ π₀.carrier := by
              intro hr
              apply hvπ₀
              have hsub : v = r - u := by dsimp [r]; abel
              rw [hsub]
              exact π₀.carrier.sub_mem hr huπ₀
            have hrH : r ∉ H.carrier := by
              intro hr
              apply huH
              have hsub : u = r - v := by dsimp [r]; abel
              rw [hsub]
              exact H.carrier.sub_mem hr hvH
            exact ⟨r, hrπ₀, hrH⟩
          obtain ⟨r, hrπ₀, hrH, hrP, hrE⟩ :=
            avoid_two π₀.carrier H.carrier S a.carrier (a.carrier ⊔ p.carrier) ell.carrier
              (by rfl) haS hPS hES (by rw [a.finrank_eq, hSfin]; omega) hbase
          have hrA : r ∉ a.carrier := by
            intro h
            exact hrP ((show a.carrier ≤ a.carrier ⊔ p.carrier from le_sup_left) h)
          let C : LinFlat K V 2 := {
            carrier := a.carrier ⊔ Submodule.span K ({r} : Set V)
            finrank_eq := by rw [Submodule.finrank_sup_span_singleton hrA, a.finrank_eq]
          }
          have haC : a.carrier ≤ C.carrier := le_sup_left
          have hrC : r ∈ C.carrier := by
            exact (show Submodule.span K ({r} : Set V) ≤ C.carrier from le_sup_right)
              (Submodule.subset_span (Set.mem_singleton r))
          have hCπ₀ : ¬C.carrier ≤ π₀.carrier := by intro h; exact hrπ₀ (h hrC)
          have hCπ : ¬C.carrier ≤ π.carrier := by
            intro h
            exact haπ (le_trans haC h)
          have hpC : ¬p.carrier ≤ C.carrier := by
            intro hpC
            have hPC : a.carrier ⊔ p.carrier ≤ C.carrier := sup_le le_sup_left hpC
            have hEq : a.carrier ⊔ p.carrier = C.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq hPC
              have hPfin : Module.finrank K (a.carrier ⊔ p.carrier : Submodule K V) = 2 := by
                have hpa : p ≠ a := by
                  intro hpa
                  apply hpπ₀
                  rw [hpa]
                  exact haπ₀
                have hInf : a.carrier ⊓ p.carrier = ⊥ := by
                  rw [inf_comm]
                  exact pointCarrier_inf_eq_bot_of_ne hpa
                have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
                rw [hInf, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
                omega
              rw [hPfin, C.finrank_eq]
            exact hrP (by rw [hEq]; exact hrC)
          have hellC : ¬ell.carrier ≤ C.carrier := by
            intro hellC
            have hEq : ell.carrier = C.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq hellC
              rw [ell.finrank_eq, C.finrank_eq]
            exact hrE (by rw [hEq]; exact hrC)
          have hzero : f C = 0 := by
            rw [hfiber C haC]
            simp [hCπ₀, hellC]
          have hone : f C = 1 := by
            calc
              f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
              _ = 1 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
          linarith

/-- **Lemma 4.7 of Filmus–Ihringer** (the mixed case), for `k ≥ 2`, `n - k ≥ 3`. Let `a` be a
point of the hyperplane `π₀` and `ell ⊄ π₀` a line through `a`. If a trivial `f` satisfies
`f K = 1 ↔ K ≤ π₀ ∨ ell ≤ K` on the `k`-flats `K` through `a`, then `f = (p ∨ π₀)^+` for a point
`p ≠ a` of `ell` outside `π₀`. -/

theorem quotient_case_pt_pl {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 2 ≤ k) (hnk : 3 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (ell : LinFlat K V 2) (haell : a.carrier ≤ ell.carrier)
    (hellπ₀ : ¬ell.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier ∨ ell.carrier ≤ K.carrier then 1 else 0)
    (htriv : IsTrivial hV f) :
    ∃ p : LinFlat K V 1, p.carrier ≤ ell.carrier ∧ p ≠ a ∧
      ¬p.carrier ≤ π₀.carrier ∧ f = pointOrHyperplaneIndicator p π₀ := by
  have hnk2 : 2 ≤ n - k := by omega
  rcases htriv with h1 | h0 | ⟨p, hp | hp⟩ | ⟨π, hπ | hπ⟩ |
    ⟨p, π, hpπ, hmix | hmix⟩
  · exfalso
    exact not_constant_quotient_case_pt_pl hV hk hnk2 π₀ a haπ₀ ell hellπ₀ f hfiber
      (Or.inl h1)
  · exfalso
    exact not_constant_quotient_case_pt_pl hV hk hnk2 π₀ a haπ₀ ell hellπ₀ f hfiber
      (Or.inr h0)
  · exfalso
    exact not_pointIndicator_quotient_case_pt_pl hV hk hnk2 π₀ a haπ₀ ell hellπ₀ f hfiber p hp
  · exfalso
    by_cases hk2 : k = 2
    · subst k
      by_cases hpell : p.carrier ≤ ell.carrier
      · exact not_pointNeg_quotient_case_pt_pl_k_gt_two_or_mem hV (by omega) hnk2 π₀ a ell haell
          f hfiber p hp (Or.inr hpell)
      · exact not_pointNeg_quotient_case_pt_pl_k_eq_two hV (by omega) π₀ a haπ₀ ell haell hellπ₀
          f hfiber p hpell hp
    · have hk3 : 3 ≤ k := by omega
      exact not_pointNeg_quotient_case_pt_pl_k_gt_two_or_mem hV hk hnk2 π₀ a ell haell
        f hfiber p hp (Or.inl hk3)
  · exfalso
    exact not_hyperplaneIndicator_quotient_case_pt_pl hV hk hnk2 π₀ a haπ₀ ell haell hellπ₀
      f hfiber π hπ
  · exfalso
    exact not_hyperplaneNeg_quotient_case_pt_pl hV hk hnk2 π₀ a haπ₀ ell hellπ₀
      f hfiber π hπ
  · by_cases hEq : π.carrier = π₀.carrier
    · have hp' := pointOrHyperplaneIndicator_same_hyperplane_quotient_case_pt_pl hV hk hnk2
        π₀ a haπ₀ ell hellπ₀ f hfiber p π hpπ hEq hmix
      have hmix0 : f = pointOrHyperplaneIndicator p π₀ := by
        calc
          f = pointOrHyperplaneIndicator p π := hmix
          _ = pointOrHyperplaneIndicator p π₀ := by
            funext S
            simp [pointOrHyperplaneIndicator, hEq]
      have hpπ₀ : ¬p.carrier ≤ π₀.carrier := by
        intro hpπ₀
        apply hpπ
        rw [hEq]
        exact hpπ₀
      exact ⟨p, hp'.1, hp'.2, hpπ₀, hmix0⟩
    · exfalso
      exact not_pointOrHyperplaneIndicator_distinct_hyperplane_quotient_case_pt_pl hV hk hnk2
        π₀ a haπ₀ ell hellπ₀ f hfiber p π hEq hpπ hmix
  · exfalso
    exact not_mixedNeg_quotient_case_pt_pl hV hk hnk π₀ a haπ₀ ell haell hellπ₀ f hfiber p π
      hpπ hmix

theorem exists_flat_superset_containing_vector {r k n : ℕ}
    (hV : Module.finrank K V = n) (U : LinFlat K V r) (q : V)
    (hq : q ∉ U.carrier) (hr : r + 1 ≤ k) (hk : k ≤ n) :
    ∃ C : LinFlat K V k, U.carrier ≤ C.carrier ∧ q ∈ C.carrier := by
  let U' : LinFlat K V (r + 1) := {
    carrier := U.carrier ⊔ Submodule.span K ({q} : Set V)
    finrank_eq := by
      rw [Submodule.finrank_sup_span_singleton hq, U.finrank_eq]
  }
  let Top : LinFlat K V (k + (n - k)) := {
    carrier := ⊤
    finrank_eq := by
      rw [finrank_top, hV]
      omega
  }
  obtain ⟨C, hU'C, hCTop⟩ := exists_flat_between_of_le U' Top le_top (by omega)
  refine ⟨C, le_trans le_sup_left hU'C, ?_⟩
  have hqU' : q ∈ U'.carrier := by
    exact (show Submodule.span K ({q} : Set V) ≤ U'.carrier from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton q))
  exact hU'C hqU'

/-- Point-indicator subcase of Lemma 4.5.

If the values on the fiber through `a` are exactly the indicator of a line `ell`, and the global
trivial function is a point indicator, then that point lies on `ell` and is different from `a`. -/
theorem pointIndicator_quotient_case_pt {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (hfp : f = pointIndicator p) :
    p.carrier ≤ ell.carrier ∧ p ≠ a := by
  have hkn : k < n := by omega
  have haa : a.carrier ≠ ell.carrier := by
    intro hEq
    have hdim : Module.finrank K a.carrier = Module.finrank K ell.carrier :=
      congrArg (fun W : Submodule K V => Module.finrank K W) hEq
    rw [a.finrank_eq, ell.finrank_eq] at hdim
    omega
  have haell_lt : a.carrier < ell.carrier := lt_of_le_of_ne haell haa
  have hqaway : ∃ q : V, q ∈ ell.carrier ∧ q ∉ a.carrier := by
    by_contra hnone
    apply haell_lt.2
    intro q hq
    by_contra hqa
    exact hnone ⟨q, hq, hqa⟩
  have hpa : p ≠ a := by
    intro hpa
    subst p
    rcases hqaway with ⟨q, hqell, hqa⟩
    obtain ⟨K, haK, hqK⟩ := exists_flat_superset_avoiding hV a q hqa (by omega) hkn
    have hnotell : ¬ ell.carrier ≤ K.carrier := by
      intro hEll
      exact hqK (hEll hqell)
    have hzero : f K = 0 := by
      rw [hfiber K haK]
      simp [hnotell]
    rw [hfp] at hzero
    simp [pointIndicator, haK] at hzero
  constructor
  · by_contra hpell
    have hpa' : p ≠ a := by
      intro hEq
      apply hpell
      rw [hEq]
      exact haell
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ p.carrier
      finrank_eq := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
        have hinter : a.carrier ⊓ p.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hpa'
        rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
        omega
    }
    have haU : a.carrier ≤ U.carrier := le_sup_left
    have hpU : p.carrier ≤ U.carrier := le_sup_right
    have hEllU : ¬ ell.carrier ≤ U.carrier := by
      intro hEllU
      have hEq : ell.carrier = U.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hEllU
        rw [ell.finrank_eq, U.finrank_eq]
      apply hpell
      rw [hEq]
      exact hpU
    have hqUaway : ∃ q : V, q ∈ ell.carrier ∧ q ∉ U.carrier := by
      by_contra hnone
      apply hEllU
      intro q hq
      by_contra hqU
      exact hnone ⟨q, hq, hqU⟩
    rcases hqUaway with ⟨q, hqell, hqU⟩
    obtain ⟨K, hUK, hqK⟩ := exists_flat_superset_avoiding hV U q hqU (by omega) hkn
    have haK : a.carrier ≤ K.carrier := le_trans haU hUK
    have hpK : p.carrier ≤ K.carrier := le_trans hpU hUK
    have hnotell : ¬ ell.carrier ≤ K.carrier := by
      intro hEll
      exact hqK (hEll hqell)
    have hzero : f K = 0 := by
      rw [hfiber K haK]
      simp [hnotell]
    rw [hfp] at hzero
    simp [pointIndicator, hpK] at hzero
  · exact hpa

/-- The positive hyperplane-indicator case of Lemma 4.5 is impossible
under the prescribed line pattern. -/
theorem not_hyperplaneIndicator_quotient_case_pt {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (π : LinFlat K V (n - 1)) (hfp : f = hyperplaneIndicator π) : False := by
  have hkn : k < n := by omega
  have hπtop : π.carrier ≠ (⊤ : Submodule K V) := by
    intro htop
    have hdim : Module.finrank K π.carrier = Module.finrank K (⊤ : Submodule K V) :=
      congrArg (fun W : Submodule K V => Module.finrank K W) htop
    rw [π.finrank_eq, finrank_top, hV] at hdim
    omega
  have hqout : ∃ q : V, q ∉ π.carrier := by
    by_contra hnone
    apply hπtop
    apply top_unique
    intro q hq
    by_contra hqπ
    exact hnone ⟨q, hqπ⟩
  by_cases hellπ : ell.carrier ≤ π.carrier
  · by_cases hk2 : k = 2
    · subst k
      have hπnotell : ¬ π.carrier ≤ ell.carrier := by
        intro hπell
        have hdim := Submodule.finrank_mono hπell
        rw [π.finrank_eq, ell.finrank_eq] at hdim
        omega
      have hqaway : ∃ q : V, q ∈ π.carrier ∧ q ∉ ell.carrier := by
        by_contra hnone
        apply hπnotell
        intro q hq
        by_contra hqell
        exact hnone ⟨q, hq, hqell⟩
      rcases hqaway with ⟨q, hqπ, hqell⟩
      have hqa : q ∉ a.carrier := by
        intro hqa
        exact hqell (haell hqa)
      let C : LinFlat K V 2 := {
        carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
        finrank_eq := by
          rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
      }
      have haC : a.carrier ≤ C.carrier := le_sup_left
      have hqC : q ∈ C.carrier := by
        exact (show Submodule.span K ({q} : Set V) ≤ C.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton q))
      have hCπ : C.carrier ≤ π.carrier := by
        refine sup_le (le_trans haell hellπ) ?_
        exact (Submodule.span_singleton_le_iff_mem q π.carrier).2 hqπ
      have hnotell : ¬ ell.carrier ≤ C.carrier := by
        intro hellC
        have hEq : ell.carrier = C.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hellC
          rw [ell.finrank_eq, C.finrank_eq]
        exact hqell (by rw [hEq]; exact hqC)
      have hzero : f C = 0 := by
        rw [hfiber C haC]
        simp [hnotell]
      have hone : f C = 1 := by
        calc
          f C = hyperplaneIndicator π C := by rw [hfp]
          _ = 1 := by simp [hyperplaneIndicator, hCπ]
      linarith
    · have hk3 : 3 ≤ k := by omega
      rcases hqout with ⟨q, hqπ⟩
      have hqell : q ∉ ell.carrier := fun hqell => hqπ (hellπ hqell)
      obtain ⟨K, hEllK, hqK⟩ :=
        exists_flat_superset_containing_vector hV ell q hqell hk3 (Nat.le_of_lt hkn)
      have haK : a.carrier ≤ K.carrier := le_trans haell hEllK
      have hnotπ : ¬ K.carrier ≤ π.carrier := by
        intro hKπ
        exact hqπ (hKπ hqK)
      have hone : f K = 1 := by
        rw [hfiber K haK]
        simp [hEllK]
      have hzero : f K = 0 := by
        calc
          f K = hyperplaneIndicator π K := by rw [hfp]
          _ = 0 := by simp [hyperplaneIndicator, hnotπ]
      linarith
  · let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨K, hEllK, _⟩ := exists_flat_between_of_le ell Top le_top (by omega)
    have haK : a.carrier ≤ K.carrier := le_trans haell hEllK
    have hnotπ : ¬ K.carrier ≤ π.carrier := by
      intro hKπ
      apply hellπ
      exact le_trans hEllK hKπ
    have hone : f K = 1 := by
      rw [hfiber K haK]
      simp [hEllK]
    have hzero : f K = 0 := by
      calc
        f K = hyperplaneIndicator π K := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hnotπ]
    linarith

/-- The direct hyperplane case of Lemma 4.6.

If the fiber through `a` is the positive indicator of `π₀`, a global positive hyperplane
indicator must use the same hyperplane. Otherwise a `k`-flat inside `π₀` but outside the global
hyperplane gives the incompatible fiber values. -/
theorem hyperplaneIndicator_quotient_case_pl_pos {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier then 1 else 0)
    (π : LinFlat K V (n - 1)) (hfp : f = hyperplaneIndicator π) :
    π.carrier = π₀.carrier := by
  have hkn : k < n := by omega
  by_contra hneq
  have hcarneq : π.carrier ≠ π₀.carrier := by
    intro hEq
    exact hneq hEq
  by_cases haπ : a.carrier ≤ π.carrier
  · have hπ₀notπ : ¬π₀.carrier ≤ π.carrier := by
      intro hπ₀π
      have hdim := Submodule.finrank_mono hπ₀π
      rw [π₀.finrank_eq, π.finrank_eq] at hdim
      have hEq : π₀.carrier = π.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hπ₀π
        rw [π₀.finrank_eq, π.finrank_eq]
      exact hcarneq hEq.symm
    have hqaway : ∃ q : V, q ∈ π₀.carrier ∧ q ∉ π.carrier := by
      by_contra hnone
      apply hπ₀notπ
      intro q hq
      by_contra hqπ
      exact hnone ⟨q, hq, hqπ⟩
    rcases hqaway with ⟨q, hqπ₀, hqπ⟩
    have hqa : q ∉ a.carrier := by
      intro hqa
      exact hqπ (haπ hqa)
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
      finrank_eq := by
        rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
    }
    have hUπ₀ : U.carrier ≤ π₀.carrier := by
      refine sup_le haπ₀ ?_
      exact (Submodule.span_singleton_le_iff_mem q π₀.carrier).2 hqπ₀
    let P₀ : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π₀.carrier
      finrank_eq := by
        rw [π₀.finrank_eq]
        omega
    }
    obtain ⟨C, hUC, hCP₀⟩ := exists_flat_between_of_le U P₀ hUπ₀ (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hCπ₀ : C.carrier ≤ π₀.carrier := hCP₀
    have hqU : q ∈ U.carrier := by
      exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton q))
    have hnotCπ : ¬C.carrier ≤ π.carrier := by
      intro hCπ
      exact hqπ (hCπ (hUC hqU))
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hCπ₀]
    have hzero : f C = 0 := by
      calc
        f C = hyperplaneIndicator π C := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hnotCπ]
    linarith
  · let P₀ : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π₀.carrier
      finrank_eq := by
        rw [π₀.finrank_eq]
        omega
    }
    obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
    have hCπ₀ : C.carrier ≤ π₀.carrier := hCP₀
    have hnotCπ : ¬C.carrier ≤ π.carrier := by
      intro hCπ
      exact haπ (le_trans haC hCπ)
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hCπ₀]
    have hzero : f C = 0 := by
      calc
        f C = hyperplaneIndicator π C := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hnotCπ]
    linarith

/-- The complemented hyperplane case of Lemma 4.6 is impossible. -/
theorem not_hyperplaneNeg_quotient_case_pl {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier then 1 else 0)
    (π : LinFlat K V (n - 1))
    (hfp : f = fun S => 1 - hyperplaneIndicator π S) : False := by
  have hkn : k < n := by omega
  by_cases hEq : π.carrier = π₀.carrier
  · let P₀ : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π₀.carrier
      finrank_eq := by rw [π₀.finrank_eq]; omega
    }
    obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
    have hCπ₀ : C.carrier ≤ π₀.carrier := hCP₀
    have hCπ : C.carrier ≤ π.carrier := by simpa [hEq] using hCπ₀
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hCπ₀]
    have hzero : f C = 0 := by
      calc
        f C = 1 - hyperplaneIndicator π C := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hCπ]
    linarith
  · by_cases haπ : a.carrier ≤ π.carrier
    · have hsup : π₀.carrier ⊔ π.carrier = ⊤ := by
        by_contra hsup
        have hdimlt := Submodule.finrank_lt hsup
        rw [hV] at hdimlt
        have hdimge : n - 1 ≤ Module.finrank K
            (π₀.carrier ⊔ π.carrier : Submodule K V) := by
          simpa [π₀.finrank_eq] using
            Submodule.finrank_mono (show π₀.carrier ≤ π₀.carrier ⊔ π.carrier from le_sup_left)
        have hdim : Module.finrank K (π₀.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by
          omega
        have hEq₀ : π₀.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_left
          rw [π₀.finrank_eq, hdim]
        have hEqπ : π.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_right
          rw [π.finrank_eq, hdim]
        apply hEq
        exact (hEq₀.trans hEqπ.symm).symm
      let I : Submodule K V := π₀.carrier ⊓ π.carrier
      have hIfin : Module.finrank K I = n - 2 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq π₀.carrier π.carrier
        rw [hsup, finrank_top, hV, π₀.finrank_eq, π.finrank_eq] at hsum
        have hn2 : 2 ≤ n := by omega
        have hsum' : n + Module.finrank K
            (π₀.carrier ⊓ π.carrier : Submodule K V) = (n - 1) + (n - 1) := by
          simpa using hsum
        have hIfin' : Module.finrank K
            (π₀.carrier ⊓ π.carrier : Submodule K V) = n - 2 := by omega
        simpa [I] using hIfin'
      have haI : a.carrier ≤ I := le_inf haπ₀ haπ
      let P : LinFlat K V (k + (n - 2 - k)) := {
        carrier := I
        finrank_eq := by rw [hIfin]; omega
      }
      obtain ⟨C, haC, hCP⟩ := exists_flat_between_of_le a P haI (by omega)
      have hCπ₀ : C.carrier ≤ π₀.carrier := le_trans hCP inf_le_left
      have hCπ : C.carrier ≤ π.carrier := le_trans hCP inf_le_right
      have hone : f C = 1 := by
        rw [hfiber C haC]
        simp [hCπ₀]
      have hzero : f C = 0 := by
        calc
          f C = 1 - hyperplaneIndicator π C := by rw [hfp]
          _ = 0 := by simp [hyperplaneIndicator, hCπ]
      linarith
    · have hqout : ∃ q : V, q ∉ π₀.carrier := by
        by_contra hnone
        have htop : π₀.carrier = ⊤ := by
          apply top_unique
          intro q hq
          by_contra hqπ₀
          exact hnone ⟨q, hqπ₀⟩
        have hdim := π₀.finrank_eq
        rw [htop, finrank_top, hV] at hdim
        omega
      rcases hqout with ⟨q, hqπ₀⟩
      have hqa : q ∉ a.carrier := by
        intro hqa
        exact hqπ₀ (haπ₀ hqa)
      obtain ⟨C, haC, hqC⟩ := exists_flat_superset_containing_vector hV a q hqa
        (by omega) (Nat.le_of_lt hkn)
      have hnotCπ₀ : ¬C.carrier ≤ π₀.carrier := by
        intro hCπ₀
        exact hqπ₀ (hCπ₀ hqC)
      have hnotCπ : ¬C.carrier ≤ π.carrier := by
        intro hCπ
        exact haπ (le_trans haC hCπ)
      have hzero : f C = 0 := by
        rw [hfiber C haC]
        simp [hnotCπ₀]
      have hone : f C = 1 := by
        calc
          f C = 1 - hyperplaneIndicator π C := by rw [hfp]
          _ = 1 := by simp [hyperplaneIndicator, hnotCπ]
      linarith

/-- The positive point case of Lemma 4.6 is impossible. -/
theorem not_pointIndicator_quotient_case_pl {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier then 1 else 0)
    (p : LinFlat K V 1) (hfp : f = pointIndicator p) : False := by
  have hkn : k < n := by omega
  have hneq : p ≠ a := by
    intro hpa
    subst p
    have hqout : ∃ q : V, q ∉ π₀.carrier := by
      by_contra hnone
      have htop : π₀.carrier = ⊤ := by
        apply top_unique
        intro q hq
        by_contra hqπ₀
        exact hnone ⟨q, hqπ₀⟩
      have hdim := π₀.finrank_eq
      rw [htop, finrank_top, hV] at hdim
      omega
    rcases hqout with ⟨q, hqπ₀⟩
    have hqa : q ∉ a.carrier := by
      intro hqa
      exact hqπ₀ (haπ₀ hqa)
    obtain ⟨C, haC, hqC⟩ := exists_flat_superset_containing_vector hV a q hqa
      (by omega) (Nat.le_of_lt hkn)
    have hnotCπ₀ : ¬C.carrier ≤ π₀.carrier := by
      intro hCπ₀
      exact hqπ₀ (hCπ₀ hqC)
    have hzero : f C = 0 := by
      rw [hfiber C haC]
      simp [hnotCπ₀]
    have hone : f C = 1 := by
      calc
        f C = pointIndicator a C := by rw [hfp]
        _ = 1 := by simp [pointIndicator, haC]
    linarith
  by_cases hpπ₀ : p.carrier ≤ π₀.carrier
  · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ a.carrier := by
      by_contra hnone
      apply hneq
      apply LinFlat.ext
      apply Submodule.eq_of_le_of_finrank_eq
      · intro v hv
        by_contra hva
        exact hnone ⟨v, hv, hva⟩
      · rw [p.finrank_eq, a.finrank_eq]
    rcases hpaway with ⟨v, hvp, hva⟩
    let I : Submodule K π₀.carrier := a.carrier.comap π₀.carrier.subtype
    let vW : π₀.carrier := ⟨v, hpπ₀ hvp⟩
    have hvWnotI : vW ∉ I := by
      intro hvI
      exact hva hvI
    obtain ⟨ψ, hψv, hIψ⟩ := Submodule.exists_le_ker_of_notMem hvWnotI
    have hsurj : Function.Surjective ψ := by
      intro y
      refine ⟨(y / ψ vW) • vW, ?_⟩
      have hscale : y / ψ vW * ψ vW = y := div_mul_cancel₀ y hψv
      simp [map_smul, hscale]
    have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hsum := LinearMap.finrank_range_add_finrank_ker ψ
    have hHsubfin : Module.finrank K (LinearMap.ker ψ) = n - 2 := by
      rw [hrange, finrank_top, π₀.finrank_eq] at hsum
      have hn2 : 2 ≤ n := by omega
      have hsum' : 1 + Module.finrank K (LinearMap.ker ψ) = n - 1 := by
        simpa using hsum
      omega
    let Hsub : Submodule K π₀.carrier := LinearMap.ker ψ
    let Hcarrier : Submodule K V := Hsub.map π₀.carrier.subtype
    have hHfin : Module.finrank K Hcarrier = n - 2 := by
      rw [Submodule.finrank_map_subtype_eq, hHsubfin]
    have hHπ₀ : Hcarrier ≤ π₀.carrier := by
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      exact y.2
    have haH : a.carrier ≤ Hcarrier := by
      intro x hx
      refine ⟨⟨x, haπ₀ hx⟩, ?_, rfl⟩
      exact hIψ hx
    have hvH : v ∉ Hcarrier := by
      intro hvH
      rcases hvH with ⟨y, hy, hyx⟩
      have hy_eq : (y : V) = v := by simpa using hyx
      have hyW : y = vW := by
        apply Subtype.ext
        exact hy_eq
      exact hψv (by simpa [Hsub, hyW] using hy)
    let Htop : LinFlat K V (k + (n - k - 2)) := {
      carrier := Hcarrier
      finrank_eq := by rw [hHfin]; omega
    }
    obtain ⟨C, haC, hCH⟩ := exists_flat_between_of_le a Htop haH (by omega)
    have hCπ₀ : C.carrier ≤ π₀.carrier := le_trans hCH hHπ₀
    have hpC : ¬p.carrier ≤ C.carrier := by
      intro hpC
      exact hvH (hCH (hpC hvp))
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hCπ₀]
    have hzero : f C = 0 := by
      calc
        f C = pointIndicator p C := by rw [hfp]
        _ = 0 := by simp [pointIndicator, hpC]
    linarith
  · let P₀ : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π₀.carrier
      finrank_eq := by rw [π₀.finrank_eq]; omega
    }
    obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
    have hCπ₀ : C.carrier ≤ π₀.carrier := hCP₀
    have hpC : ¬p.carrier ≤ C.carrier := by
      intro hpC
      exact hpπ₀ (le_trans hpC hCπ₀)
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hCπ₀]
    have hzero : f C = 0 := by
      calc
        f C = pointIndicator p C := by rw [hfp]
        _ = 0 := by simp [pointIndicator, hpC]
    linarith

/-- The complemented point case of Lemma 4.6 is impossible. -/
theorem not_pointNeg_quotient_case_pl {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier then 1 else 0)
    (p : LinFlat K V 1) (hfp : f = fun S => 1 - pointIndicator p S) : False := by
  have hkn : k < n := by omega
  by_cases hpπ₀ : p.carrier ≤ π₀.carrier
  · by_cases hpa : p = a
    · subst p
      let P₀ : LinFlat K V (k + (n - 1 - k)) := {
        carrier := π₀.carrier
        finrank_eq := by rw [π₀.finrank_eq]; omega
      }
      obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
      have hCπ₀ : C.carrier ≤ π₀.carrier := hCP₀
      have hone : f C = 1 := by
        rw [hfiber C haC]
        simp [hCπ₀]
      have hzero : f C = 0 := by
        calc
          f C = 1 - pointIndicator a C := by rw [hfp]
          _ = 0 := by simp [pointIndicator, haC]
      linarith
    · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ a.carrier := by
        by_contra hnone
        apply hpa
        apply LinFlat.ext
        apply Submodule.eq_of_le_of_finrank_eq
        · intro v hv
          by_contra hva
          exact hnone ⟨v, hv, hva⟩
        · rw [p.finrank_eq, a.finrank_eq]
      rcases hpaway with ⟨v, hvp, hva⟩
      let U : LinFlat K V 2 := {
        carrier := a.carrier ⊔ p.carrier
        finrank_eq := by
          have hinter : a.carrier ⊓ p.carrier = ⊥ := by
            rw [inf_comm]
            exact pointCarrier_inf_eq_bot_of_ne hpa
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
          rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
          omega
      }
      let P₀ : LinFlat K V (k + (n - 1 - k)) := {
        carrier := π₀.carrier
        finrank_eq := by rw [π₀.finrank_eq]; omega
      }
      obtain ⟨C, hUC, hCP₀⟩ := exists_flat_between_of_le U P₀
        (sup_le haπ₀ hpπ₀) (by omega)
      have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
      have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
      have hCπ₀ : C.carrier ≤ π₀.carrier := hCP₀
      have hone : f C = 1 := by
        rw [hfiber C haC]
        simp [hCπ₀]
      have hzero : f C = 0 := by
        calc
          f C = 1 - pointIndicator p C := by rw [hfp]
          _ = 0 := by simp [pointIndicator, hpC]
      linarith
  · let P : LinFlat K V ((k - 1) + (n - k)) := {
      carrier := π₀.carrier
      finrank_eq := by rw [π₀.finrank_eq]; omega
    }
    have hPπ₀ : P.carrier ≤ π₀.carrier := by simp [P]
    have haP : a.carrier ≤ P.carrier := by simpa [P] using haπ₀
    obtain ⟨L, hLa, hLπ₀⟩ := exists_flat_between_of_le a P haP (by omega)
    have hpaway : ∃ q : V, q ∈ p.carrier ∧ q ∉ π₀.carrier := by
      by_contra hnone
      apply hpπ₀
      intro q hq
      by_contra hqπ₀
      exact hnone ⟨q, hq, hqπ₀⟩
    rcases hpaway with ⟨q, hqp, hqπ₀⟩
    have hqL : q ∉ L.carrier := by
      intro hqL
      exact hqπ₀ (hPπ₀ (hLπ₀ hqL))
    let U : LinFlat K V k := {
      carrier := L.carrier ⊔ Submodule.span K ({q} : Set V)
      finrank_eq := by
        rw [Submodule.finrank_sup_span_singleton hqL, L.finrank_eq]
        omega
    }
    have hqU : q ∈ U.carrier := by
      exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton q))
    have hUπ₀ : ¬U.carrier ≤ π₀.carrier := by
      intro hUπ₀
      exact hqπ₀ (hUπ₀ hqU)
    have hπ₀notU : ¬π₀.carrier ≤ U.carrier := by
      intro hπ₀U
      have hdim := Submodule.finrank_mono hπ₀U
      rw [π₀.finrank_eq, U.finrank_eq] at hdim
      omega
    have haway : ∃ u : V, u ∈ π₀.carrier ∧ u ∉ U.carrier := by
      by_contra hnone
      apply hπ₀notU
      intro u hu
      by_contra huU
      exact hnone ⟨u, hu, huU⟩
    rcases haway with ⟨u, huπ₀, huU⟩
    let r : V := u + q
    have hrπ₀ : r ∉ π₀.carrier := by
      intro hrπ₀
      apply hqπ₀
      have hsub : r - u ∈ π₀.carrier := π₀.carrier.sub_mem hrπ₀ huπ₀
      simpa [r] using hsub
    have hrU : r ∉ U.carrier := by
      intro hrU
      apply huU
      have hsub : r - q ∈ U.carrier := U.carrier.sub_mem hrU hqU
      simpa [r] using hsub
    let C : LinFlat K V k := {
      carrier := L.carrier ⊔ Submodule.span K ({r} : Set V)
      finrank_eq := by
        rw [Submodule.finrank_sup_span_singleton (by
          intro hrL
          exact hrπ₀ (hPπ₀ (hLπ₀ hrL))), L.finrank_eq]
        omega
    }
    have haC : a.carrier ≤ C.carrier := le_trans hLa
      (le_sup_left : L.carrier ≤ C.carrier)
    have hrC : r ∈ C.carrier := by
      exact (show Submodule.span K ({r} : Set V) ≤ C.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton r))
    have hCπ₀ : ¬C.carrier ≤ π₀.carrier := by
      intro hCπ₀
      exact hrπ₀ (hCπ₀ hrC)
    have hpC : ¬p.carrier ≤ C.carrier := by
      intro hpC
      have hUC : U.carrier ≤ C.carrier := by
        have hLC : L.carrier ≤ C.carrier := le_sup_left
        refine sup_le hLC ?_
        exact (Submodule.span_singleton_le_iff_mem q C.carrier).2 (hpC hqp)
      have hEq : U.carrier = C.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hUC
        rw [U.finrank_eq, C.finrank_eq]
      exact hrU (by rw [hEq]; exact hrC)
    have hzero : f C = 0 := by
      rw [hfiber C haC]
      simp [hCπ₀]
    have hone : f C = 1 := by
      calc
        f C = 1 - pointIndicator p C := by rw [hfp]
        _ = 1 := by simp [pointIndicator, hpC]
    linarith

/-- The complemented point-indicator case of Lemma 4.5 is impossible
under the prescribed positive line pattern. -/
theorem not_pointNeg_quotient_case_pt {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (hfp : f = fun S => 1 - pointIndicator p S) : False := by
  have hkn : k < n := by omega
  by_cases hpell : p.carrier ≤ ell.carrier
  · let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨C, hEllC, _⟩ := exists_flat_between_of_le ell Top le_top (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans haell hEllC
    have hpC : p.carrier ≤ C.carrier := le_trans hpell hEllC
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hEllC]
    have hzero : f C = 0 := by
      calc
        f C = 1 - pointIndicator p C := by rw [hfp]
        _ = 0 := by simp [pointIndicator, hpC]
    linarith
  · by_cases hk2 : k = 2
    · subst k
      have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ ell.carrier := by
        by_contra hnone
        apply hpell
        intro v hv
        by_contra hvell
        exact hnone ⟨v, hv, hvell⟩
      rcases hpaway with ⟨v, hvp, hvell⟩
      obtain ⟨φ, hφv, hEllφ⟩ := Submodule.exists_le_ker_of_notMem hvell
      have hsurj : Function.Surjective φ := by
        intro y
        refine ⟨(y / φ v) • v, ?_⟩
        have hscale : y / φ v * φ v = y := div_mul_cancel₀ y hφv
        simp [map_smul, hscale]
      have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hsum := LinearMap.finrank_range_add_finrank_ker φ
      have hkerfin : Module.finrank K (LinearMap.ker φ) = n - 1 := by
        rw [hrange, finrank_top, Module.finrank_self K, hV] at hsum
        omega
      let H : LinFlat K V (n - 1) := {
        carrier := LinearMap.ker φ
        finrank_eq := hkerfin
      }
      have hEllH : ell.carrier ≤ H.carrier := hEllφ
      have hHnotell : ¬ H.carrier ≤ ell.carrier := by
        intro hHEll
        have hdim := Submodule.finrank_mono hHEll
        rw [H.finrank_eq, ell.finrank_eq] at hdim
        omega
      have hqaway : ∃ q : V, q ∈ H.carrier ∧ q ∉ ell.carrier := by
        by_contra hnone
        apply hHnotell
        intro q hq
        by_contra hqell
        exact hnone ⟨q, hq, hqell⟩
      rcases hqaway with ⟨q, hqH, hqell⟩
      have hqa : q ∉ a.carrier := by
        intro hqa
        exact hqell (haell hqa)
      let C : LinFlat K V 2 := {
        carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
        finrank_eq := by
          rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
      }
      have haC : a.carrier ≤ C.carrier := le_sup_left
      have hqC : q ∈ C.carrier := by
        exact (show Submodule.span K ({q} : Set V) ≤ C.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton q))
      have hCH : C.carrier ≤ H.carrier := by
        refine sup_le (le_trans haell hEllH) ?_
        exact (Submodule.span_singleton_le_iff_mem q H.carrier).2 hqH
      have hpC : ¬p.carrier ≤ C.carrier := by
        intro hpC
        apply hφv
        exact hCH (hpC hvp)
      have hnotell : ¬ ell.carrier ≤ C.carrier := by
        intro hellC
        have hEq : ell.carrier = C.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hellC
          rw [ell.finrank_eq, C.finrank_eq]
        exact hqell (by rw [hEq]; exact hqC)
      have hzero : f C = 0 := by
        rw [hfiber C haC]
        simp [hnotell]
      have hone : f C = 1 := by
        calc
          f C = 1 - pointIndicator p C := by rw [hfp]
          _ = 1 := by simp [pointIndicator, hpC]
      linarith
    · have hk3 : 3 ≤ k := by omega
      have hpInf : (ell.carrier ⊓ p.carrier : Submodule K V) = ⊥ := by
        have hle : (ell.carrier ⊓ p.carrier : Submodule K V) ≤ p.carrier := inf_le_right
        have hdimle : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) ≤ 1 := by
          simpa [p.finrank_eq] using Submodule.finrank_mono hle
        rcases Nat.eq_zero_or_pos (Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V)) with
          hzero | hpos
        · exact Submodule.finrank_eq_zero.mp hzero
        · have hone : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) = 1 := by omega
          have hinf_eq_p : (ell.carrier ⊓ p.carrier : Submodule K V) = p.carrier := by
            apply Submodule.eq_of_le_of_finrank_eq hle
            simpa [p.finrank_eq] using hone
          have hpell' : p.carrier ≤ ell.carrier := by
            rw [← hinf_eq_p]
            exact inf_le_left
          exact False.elim (hpell hpell')
      let U : LinFlat K V 3 := {
        carrier := ell.carrier ⊔ p.carrier
        finrank_eq := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq ell.carrier p.carrier
          rw [hpInf, finrank_bot, ell.finrank_eq, p.finrank_eq] at hsum
          omega
      }
      let Top : LinFlat K V (k + (n - k)) := {
        carrier := ⊤
        finrank_eq := by rw [finrank_top, hV]; omega
      }
      obtain ⟨C, hUC, _⟩ := exists_flat_between_of_le U Top le_top hk3
      have haC : a.carrier ≤ C.carrier := le_trans haell (le_trans le_sup_left hUC)
      have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
      have hone : f C = 1 := by
        rw [hfiber C haC]
        simp [le_trans le_sup_left hUC]
      have hzero : f C = 0 := by
        calc
          f C = 1 - pointIndicator p C := by rw [hfp]
          _ = 0 := by simp [pointIndicator, hpC]
      linarith

/-- The complemented hyperplane-indicator case of Lemma 4.5 is impossible
under the prescribed positive line pattern. -/
theorem not_hyperplaneNeg_quotient_case_pt {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (π : LinFlat K V (n - 1)) (hfp : f = fun S => 1 - hyperplaneIndicator π S) : False := by
  have hkn : k < n := by omega
  have haa : a.carrier ≠ ell.carrier := by
    intro hEq
    have hdim : Module.finrank K a.carrier = Module.finrank K ell.carrier :=
      congrArg (fun W : Submodule K V => Module.finrank K W) hEq
    rw [a.finrank_eq, ell.finrank_eq] at hdim
    omega
  have hqell : ∃ q : V, q ∈ ell.carrier ∧ q ∉ a.carrier := by
    by_contra hnone
    apply (lt_of_le_of_ne haell haa).2
    intro q hq
    by_contra hqa
    exact hnone ⟨q, hq, hqa⟩
  rcases hqell with ⟨q, hqell, hqa⟩
  obtain ⟨C, haC, hqC⟩ := exists_flat_superset_avoiding hV a q hqa (by omega) hkn
  have hnotellC : ¬ ell.carrier ≤ C.carrier := by
    intro hellC
    exact hqC (hellC hqell)
  have hzeroC : f C = 0 := by
    rw [hfiber C haC]
    simp [hnotellC]
  have hCπ : C.carrier ≤ π.carrier := by
    by_contra hnot
    have honeC : f C = 1 := by
      calc
        f C = 1 - hyperplaneIndicator π C := by rw [hfp]
        _ = 1 := by simp [hyperplaneIndicator, hnot]
    linarith
  have haπ : a.carrier ≤ π.carrier := le_trans haC hCπ
  have hellπ : ¬ ell.carrier ≤ π.carrier := by
    intro hellπ
    let P : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π.carrier
      finrank_eq := by rw [π.finrank_eq]; omega
    }
    obtain ⟨C, hEllC, hCP⟩ := exists_flat_between_of_le ell P hellπ (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans haell hEllC
    have hCπ : C.carrier ≤ π.carrier := hCP
    have honeC : f C = 1 := by
      rw [hfiber C haC]
      simp [hEllC]
    have hzeroC : f C = 0 := by
      calc
        f C = 1 - hyperplaneIndicator π C := by rw [hfp]
        _ = 0 := by simp [hyperplaneIndicator, hCπ]
    linarith
  let P : LinFlat K V ((k - 1) + (n - k)) := {
    carrier := π.carrier
    finrank_eq := by rw [π.finrank_eq]; omega
  }
  obtain ⟨L, hLa, hLπ⟩ := exists_flat_between_of_le a P haπ (by omega)
  have hqout : ∃ q : V, q ∈ ell.carrier ∧ q ∉ π.carrier := by
    by_contra hnone
    apply hellπ
    intro q hq
    by_contra hqπ
    exact hnone ⟨q, hq, hqπ⟩
  rcases hqout with ⟨q, hqell, hqπ⟩
  have hqL : q ∉ L.carrier := by
    intro hqL
    exact hqπ (hLπ hqL)
  let U : LinFlat K V k := {
    carrier := L.carrier ⊔ Submodule.span K ({q} : Set V)
    finrank_eq := by
      rw [Submodule.finrank_sup_span_singleton hqL, L.finrank_eq]
      omega
  }
  have hqU : q ∈ U.carrier := by
    exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton q))
  have hUπ : ¬ U.carrier ≤ π.carrier := by
    intro hUπ
    exact hqπ (hUπ hqU)
  have hπnotU : ¬ π.carrier ≤ U.carrier := by
    intro hπU
    have hdim := Submodule.finrank_mono hπU
    rw [π.finrank_eq, U.finrank_eq] at hdim
    omega
  have haway : ∃ u : V, u ∈ π.carrier ∧ u ∉ U.carrier := by
    by_contra hnone
    apply hπnotU
    intro u hu
    by_contra huU
    exact hnone ⟨u, hu, huU⟩
  rcases haway with ⟨u, huπ, huU⟩
  let r : V := u + q
  have hrπ : r ∉ π.carrier := by
    intro hrπ
    apply hqπ
    have hsub : r - u ∈ π.carrier := π.carrier.sub_mem hrπ huπ
    simpa [r] using hsub
  have hrU : r ∉ U.carrier := by
    intro hrU
    apply huU
    have hsub : r - q ∈ U.carrier := U.carrier.sub_mem hrU hqU
    simpa [r] using hsub
  have hrL : r ∉ L.carrier := by
    intro hrL
    apply hrπ
    exact hLπ hrL
  let C : LinFlat K V k := {
    carrier := L.carrier ⊔ Submodule.span K ({r} : Set V)
    finrank_eq := by
      rw [Submodule.finrank_sup_span_singleton hrL, L.finrank_eq]
      omega
  }
  have hLC : L.carrier ≤ C.carrier := le_sup_left
  have hrC : r ∈ C.carrier := by
    exact (show Submodule.span K ({r} : Set V) ≤ C.carrier from le_sup_right)
      (Submodule.subset_span (Set.mem_singleton r))
  have hCπ : ¬ C.carrier ≤ π.carrier := by
    intro hCπ
    exact hrπ (hCπ hrC)
  have hqC : q ∉ C.carrier := by
    intro hqC
    have hUC : U.carrier ≤ C.carrier := by
      refine sup_le hLC ?_
      exact (Submodule.span_singleton_le_iff_mem q C.carrier).2 hqC
    have hEq : U.carrier = C.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hUC
      rw [U.finrank_eq, C.finrank_eq]
    exact hrU (by rw [hEq]; exact hrC)
  have hnotell : ¬ ell.carrier ≤ C.carrier := by
    intro hellC
    exact hqC (hellC hqell)
  have haC : a.carrier ≤ C.carrier := le_trans hLa hLC
  have hzeroC : f C = 0 := by
    rw [hfiber C haC]
    simp [hnotell]
  have honeC : f C = 1 := by
    calc
      f C = 1 - hyperplaneIndicator π C := by rw [hfp]
      _ = 1 := by simp [hyperplaneIndicator, hCπ]
  linarith

/-- The negative mixed case of Lemma 4.5 is impossible for `k ≥ 3`. -/
theorem not_mixedNeg_quotient_case_pt {n k : ℕ} (hV : Module.finrank K V = n)
    (hk3 : 3 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hfp : f = fun S => 1 - pointOrHyperplaneIndicator p π S) : False := by
  have hkn : k < n := by omega
  by_cases hpell : p.carrier ≤ ell.carrier
  · let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨C, hEllC, _⟩ := exists_flat_between_of_le ell Top le_top (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans haell hEllC
    have hpC : p.carrier ≤ C.carrier := le_trans hpell hEllC
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hEllC]
    have hzero : f C = 0 := by
      calc
        f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 0 := by simp [pointOrHyperplaneIndicator, hpC]
    linarith
  · have hpInf : (ell.carrier ⊓ p.carrier : Submodule K V) = ⊥ := by
      have hle : (ell.carrier ⊓ p.carrier : Submodule K V) ≤ p.carrier := inf_le_right
      have hdimle : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) ≤ 1 := by
        simpa [p.finrank_eq] using Submodule.finrank_mono hle
      rcases Nat.eq_zero_or_pos (Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V)) with
        hzero | hpos
      · exact Submodule.finrank_eq_zero.mp hzero
      · have hone : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) = 1 := by omega
        have hinf_eq_p : (ell.carrier ⊓ p.carrier : Submodule K V) = p.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hle
          simpa [p.finrank_eq] using hone
        have hpell' : p.carrier ≤ ell.carrier := by
          rw [← hinf_eq_p]
          exact inf_le_left
        exact False.elim (hpell hpell')
    let U : LinFlat K V 3 := {
      carrier := ell.carrier ⊔ p.carrier
      finrank_eq := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq ell.carrier p.carrier
        rw [hpInf, finrank_bot, ell.finrank_eq, p.finrank_eq] at hsum
        omega
    }
    let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨C, hUC, _⟩ := exists_flat_between_of_le U Top le_top hk3
    have haC : a.carrier ≤ C.carrier := le_trans haell (le_trans le_sup_left hUC)
    have hEllC : ell.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
    have hone : f C = 1 := by
      rw [hfiber C haC]
      simp [hEllC]
    have hzero : f C = 0 := by
      calc
        f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 0 := by simp [pointOrHyperplaneIndicator, hpC]
    linarith

/-- The negative mixed case of Lemma 4.5 is impossible for `k = 2`. -/
theorem not_mixedNeg_quotient_case_pt_k_eq_two {n : ℕ} (hV : Module.finrank K V = n)
    (hnk : 2 ≤ n - 2)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V 2 → ℝ)
    (hfiber : ∀ K : LinFlat K V 2, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1)) (hpπ : ¬p.carrier ≤ π.carrier)
    (hfp : f = fun S => 1 - pointOrHyperplaneIndicator p π S) : False := by
  have hn : 4 ≤ n := by omega
  by_cases hpell : p.carrier ≤ ell.carrier
  · have haC : a.carrier ≤ ell.carrier := haell
    have hone : f ell = 1 := by
      rw [hfiber ell haC]
      simp
    have hzero : f ell = 0 := by
      calc
        f ell = 1 - pointOrHyperplaneIndicator p π ell := by rw [hfp]
        _ = 0 := by simp [pointOrHyperplaneIndicator, hpell]
    linarith
  · by_cases haπ : a.carrier ≤ π.carrier
    · by_cases hellπ : ell.carrier ≤ π.carrier
      · let C : LinFlat K V 2 := ell
        have haC : a.carrier ≤ C.carrier := haell
        have hCπ : C.carrier ≤ π.carrier := hellπ
        have hone : f C = 1 := by
          rw [hfiber C haC]
          simp [show ell.carrier ≤ C.carrier from le_rfl]
        have hzero : f C = 0 := by
          calc
            f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, hCπ]
        linarith
      · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ ell.carrier := by
          by_contra hnone
          apply hpell
          intro v hv
          by_contra hvell
          exact hnone ⟨v, hv, hvell⟩
        rcases hpaway with ⟨v, hvp, hvell⟩
        let W : LinFlat K V 3 := {
          carrier := ell.carrier ⊔ p.carrier
          finrank_eq := by
            have hinter : ell.carrier ⊓ p.carrier = ⊥ := by
              have hle : (ell.carrier ⊓ p.carrier : Submodule K V) ≤ p.carrier := inf_le_right
              have hdimle : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) ≤ 1 := by
                simpa [p.finrank_eq] using Submodule.finrank_mono hle
              rcases Nat.eq_zero_or_pos
                  (Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V)) with
                hzero | hpos
              · exact Submodule.finrank_eq_zero.mp hzero
              · have hone : Module.finrank K (ell.carrier ⊓ p.carrier : Submodule K V) = 1 := by
                  omega
                have hinf_eq_p : (ell.carrier ⊓ p.carrier : Submodule K V) = p.carrier := by
                  apply Submodule.eq_of_le_of_finrank_eq hle
                  simpa [p.finrank_eq] using hone
                have hpell' : p.carrier ≤ ell.carrier := by
                  rw [← hinf_eq_p]
                  exact inf_le_left
                exact False.elim (hpell hpell')
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq ell.carrier p.carrier
            rw [hinter, finrank_bot, ell.finrank_eq, p.finrank_eq] at hsum
            omega
        }
        have hπnotW : ¬π.carrier ≤ W.carrier := by
          intro hπW
          have hdim := Submodule.finrank_mono hπW
          rw [π.finrank_eq, W.finrank_eq] at hdim
          have hn4 : n = 4 := by omega
          have hEq : π.carrier = W.carrier := by
            apply Submodule.eq_of_le_of_finrank_eq hπW
            rw [π.finrank_eq, W.finrank_eq, hn4]
          apply hpπ
          rw [hEq]
          exact le_sup_right
        have haway : ∃ u : V, u ∈ π.carrier ∧ u ∉ W.carrier := by
          by_contra hnone
          apply hπnotW
          intro u hu
          by_contra huW
          exact hnone ⟨u, hu, huW⟩
        have hqout : ∃ q : V, q ∈ ell.carrier ∧ q ∉ π.carrier := by
          by_contra hnone
          apply hellπ
          intro q hq
          by_contra hqπ
          exact hnone ⟨q, hq, hqπ⟩
        rcases haway with ⟨u, huπ, huW⟩
        rcases hqout with ⟨q, hqell, hqπ⟩
        let r : V := u + q
        have hrπ : r ∉ π.carrier := by
          intro hrπ
          apply hqπ
          have hsub : r - u ∈ π.carrier := π.carrier.sub_mem hrπ huπ
          simpa [r] using hsub
        have hrW : r ∉ W.carrier := by
          intro hrW
          apply huW
          have hsub : r - q ∈ W.carrier := W.carrier.sub_mem hrW
            ((le_sup_left : ell.carrier ≤ W.carrier) hqell)
          simpa [r] using hsub
        have hqa : r ∉ a.carrier := by
          intro hra
          exact hrπ (haπ hra)
        let C : LinFlat K V 2 := {
          carrier := a.carrier ⊔ Submodule.span K ({r} : Set V)
          finrank_eq := by
            rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
        }
        have haC : a.carrier ≤ C.carrier := le_sup_left
        have hrC : r ∈ C.carrier := by
          exact (show Submodule.span K ({r} : Set V) ≤ C.carrier from le_sup_right)
            (Submodule.subset_span (Set.mem_singleton r))
        have hCπ : ¬C.carrier ≤ π.carrier := by
          intro hCπ
          exact hrπ (hCπ hrC)
        have hnotell : ¬ell.carrier ≤ C.carrier := by
          intro hellC
          have hEq : ell.carrier = C.carrier := by
            apply Submodule.eq_of_le_of_finrank_eq hellC
            rw [ell.finrank_eq, C.finrank_eq]
          have hrEll : r ∈ ell.carrier := by rw [hEq]; exact hrC
          exact hrW ((le_sup_left : ell.carrier ≤ W.carrier) hrEll)
        have hpC : ¬p.carrier ≤ C.carrier := by
          intro hpC
          let A : LinFlat K V 2 := {
            carrier := a.carrier ⊔ p.carrier
            finrank_eq := by
              have hpa : p ≠ a := by
                intro hpa
                apply hpπ
                rw [hpa]
                exact haπ
              have hinter : a.carrier ⊓ p.carrier = ⊥ := by
                rw [inf_comm]
                exact pointCarrier_inf_eq_bot_of_ne hpa
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
              rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
              omega
          }
          have hAC : A.carrier ≤ C.carrier := sup_le haC hpC
          have hEq : A.carrier = C.carrier := by
            apply Submodule.eq_of_le_of_finrank_eq hAC
            rw [A.finrank_eq, C.finrank_eq]
          apply hrW
          have hrA : r ∈ A.carrier := by
            rw [hEq]
            exact hrC
          exact (show A.carrier ≤ W.carrier from
            sup_le (le_trans haell le_sup_left) le_sup_right) hrA
        have hzero : f C = 0 := by
          rw [hfiber C haC]
          simp [hnotell]
        have hone : f C = 1 := by
          calc
            f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
            _ = 1 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
        linarith
    · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ ell.carrier := by
        by_contra hnone
        apply hpell
        intro v hv
        by_contra hvell
        exact hnone ⟨v, hv, hvell⟩
      rcases hpaway with ⟨v, hvp, hvell⟩
      obtain ⟨φ, hφv, hEllφ⟩ := Submodule.exists_le_ker_of_notMem hvell
      have hsurj : Function.Surjective φ := by
        intro y
        refine ⟨(y / φ v) • v, ?_⟩
        have hscale : y / φ v * φ v = y := div_mul_cancel₀ y hφv
        simp [map_smul, hscale]
      have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hsum := LinearMap.finrank_range_add_finrank_ker φ
      have hkerfin : Module.finrank K (LinearMap.ker φ) = n - 1 := by
        rw [hrange, finrank_top, Module.finrank_self K, hV] at hsum
        omega
      let H : LinFlat K V (n - 1) := { carrier := LinearMap.ker φ, finrank_eq := hkerfin }
      have hHnotell : ¬ H.carrier ≤ ell.carrier := by
        intro hHEll
        have hdim := Submodule.finrank_mono hHEll
        rw [H.finrank_eq, ell.finrank_eq] at hdim
        omega
      have hqaway : ∃ q : V, q ∈ H.carrier ∧ q ∉ ell.carrier := by
        by_contra hnone
        apply hHnotell
        intro q hq
        by_contra hqell
        exact hnone ⟨q, hq, hqell⟩
      rcases hqaway with ⟨q, hqH, hqell⟩
      have hqa : q ∉ a.carrier := by
        intro hqa
        exact hqell (haell hqa)
      let C : LinFlat K V 2 := {
        carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
        finrank_eq := by
          rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
      }
      have haC : a.carrier ≤ C.carrier := le_sup_left
      have hqC : q ∈ C.carrier := by
        exact (show Submodule.span K ({q} : Set V) ≤ C.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton q))
      have hCH : C.carrier ≤ H.carrier := by
        refine sup_le (le_trans haell hEllφ) ?_
        exact (Submodule.span_singleton_le_iff_mem q H.carrier).2 hqH
      have hpC : ¬p.carrier ≤ C.carrier := by
        intro hpC
        apply hφv
        exact hCH (hpC hvp)
      have hnotell : ¬ell.carrier ≤ C.carrier := by
        intro hellC
        have hEq : ell.carrier = C.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hellC
          rw [ell.finrank_eq, C.finrank_eq]
        exact hqell (by rw [hEq]; exact hqC)
      have hCπ : ¬C.carrier ≤ π.carrier := by
        intro hCπ
        exact haπ (le_trans haC hCπ)
      have hzero : f C = 0 := by
        rw [hfiber C haC]
        simp [hnotell]
      have hone : f C = 1 := by
        calc
          f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
          _ = 1 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
      linarith

/-- The point part of the positive mixed case of Lemma 4.5. -/
theorem pointOrHyperplaneIndicator_point_quotient_case_pt {n k : ℕ}
    (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1)) (_hpπ : ¬p.carrier ≤ π.carrier)
    (hfp : f = pointOrHyperplaneIndicator p π) : p.carrier ≤ ell.carrier ∧ p ≠ a := by
  have hkn : k < n := by omega
  have haa : a.carrier ≠ ell.carrier := by
    intro hEq
    have hdim : Module.finrank K a.carrier = Module.finrank K ell.carrier :=
      congrArg (fun W : Submodule K V => Module.finrank K W) hEq
    rw [a.finrank_eq, ell.finrank_eq] at hdim
    omega
  have hqellA : ∃ q : V, q ∈ ell.carrier ∧ q ∉ a.carrier := by
    by_contra hnone
    apply (lt_of_le_of_ne haell haa).2
    intro q hq
    by_contra hqa
    exact hnone ⟨q, hq, hqa⟩
  have hpne : p ≠ a := by
    intro hpa
    subst p
    rcases hqellA with ⟨q, hqell, hqa⟩
    obtain ⟨C, haC, hqC⟩ := exists_flat_superset_avoiding hV a q hqa (by omega) hkn
    have hnotellC : ¬ell.carrier ≤ C.carrier := by
      intro hellC
      exact hqC (hellC hqell)
    have hzero : f C = 0 := by
      rw [hfiber C haC]
      simp [hnotellC]
    have hone : f C = 1 := by
      calc
        f C = pointOrHyperplaneIndicator a π C := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, haC]
    linarith
  have hpell : p.carrier ≤ ell.carrier := by
    by_contra hpell
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ p.carrier
      finrank_eq := by
        have hinter : a.carrier ⊓ p.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hpne
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
        rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
        omega
    }
    have hUell : ¬ell.carrier ≤ U.carrier := by
      intro hEllU
      have hEq : ell.carrier = U.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hEllU
        rw [ell.finrank_eq, U.finrank_eq]
      apply hpell
      rw [hEq]
      exact le_sup_right
    have hqaway : ∃ q : V, q ∈ ell.carrier ∧ q ∉ U.carrier := by
      by_contra hnone
      apply hUell
      intro q hq
      by_contra hqU
      exact hnone ⟨q, hq, hqU⟩
    rcases hqaway with ⟨q, hqell, hqU⟩
    obtain ⟨C, hUC, hqC⟩ := exists_flat_superset_avoiding hV U q hqU hk hkn
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
    have hnotellC : ¬ell.carrier ≤ C.carrier := by
      intro hEllC
      exact hqC (hEllC hqell)
    have hzero : f C = 0 := by
      rw [hfiber C haC]
      simp [hnotellC]
    have hone : f C = 1 := by
      calc
        f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, hpC]
    linarith
  exact ⟨hpell, hpne⟩

/-- The hyperplane part of the positive mixed case of Lemma 4.5.

If the anchor were contained in the hyperplane `π`, the positive mixed indicator would be one
on every suitable fiber vertex lying inside `π`.  The fiber rule supplies a vertex where it is
zero: first directly when `ell` is not contained in `π`, and otherwise by separating a point of
`ell` from a two-flat inside `π` with a codimension-one kernel before extending inside that
kernel. -/
theorem pointOrHyperplaneIndicator_not_anchor_quotient_case_pt {n k : ℕ}
    (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1)) (_hpπ : ¬p.carrier ≤ π.carrier)
    (hfp : f = pointOrHyperplaneIndicator p π) : ¬a.carrier ≤ π.carrier := by
  have hkn : k < n := by omega
  intro haπ
  by_cases hellπ : ell.carrier ≤ π.carrier
  · have hπnotell : ¬π.carrier ≤ ell.carrier := by
      intro hπell
      have hdim := Submodule.finrank_mono hπell
      rw [π.finrank_eq, ell.finrank_eq] at hdim
      omega
    have hqaway : ∃ q : V, q ∈ π.carrier ∧ q ∉ ell.carrier := by
      by_contra hnone
      apply hπnotell
      intro q hq
      by_contra hqell
      exact hnone ⟨q, hq, hqell⟩
    rcases hqaway with ⟨q, hqπ, hqell⟩
    have hqa : q ∉ a.carrier := by
      intro hqa
      exact hqell (haell hqa)
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
      finrank_eq := by
        rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
    }
    have hqU : q ∈ U.carrier := by
      exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton q))
    have hUπ : U.carrier ≤ π.carrier := by
      refine sup_le haπ ?_
      exact (Submodule.span_singleton_le_iff_mem q π.carrier).2 hqπ
    have hnotellU : ¬ell.carrier ≤ U.carrier := by
      intro hEllU
      have hEq : ell.carrier = U.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hEllU
        rw [ell.finrank_eq, U.finrank_eq]
      exact hqell (by rw [hEq]; exact hqU)
    have hraway : ∃ r : V, r ∈ ell.carrier ∧ r ∉ U.carrier := by
      by_contra hnone
      apply hnotellU
      intro r hr
      by_contra hrU
      exact hnone ⟨r, hr, hrU⟩
    rcases hraway with ⟨r, hrEll, hrU⟩
    let I : Submodule K π.carrier := U.carrier.comap π.carrier.subtype
    let rW : π.carrier := ⟨r, hellπ hrEll⟩
    have hrWnotI : rW ∉ I := by
      intro hrI
      exact hrU hrI
    obtain ⟨ψ, hψr, hIψ⟩ := Submodule.exists_le_ker_of_notMem hrWnotI
    have hsurj : Function.Surjective ψ := by
      intro y
      refine ⟨(y / ψ rW) • rW, ?_⟩
      have hscale : y / ψ rW * ψ rW = y := div_mul_cancel₀ y hψr
      simp [map_smul, hscale]
    have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hsum := LinearMap.finrank_range_add_finrank_ker ψ
    have hHsubfin : Module.finrank K (LinearMap.ker ψ) = n - 2 := by
      rw [hrange, finrank_top, π.finrank_eq] at hsum
      have hn : 2 ≤ n := by omega
      have hsum' : 1 + Module.finrank K (LinearMap.ker ψ) = n - 1 := by
        simpa using hsum
      omega
    let Hsub : Submodule K π.carrier := LinearMap.ker ψ
    let Hcarrier : Submodule K V := Hsub.map π.carrier.subtype
    have hHfin : Module.finrank K Hcarrier = n - 2 := by
      rw [Submodule.finrank_map_subtype_eq, hHsubfin]
    have hHπ : Hcarrier ≤ π.carrier := by
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      exact y.2
    have hUH : U.carrier ≤ Hcarrier := by
      intro x hx
      refine ⟨⟨x, hUπ hx⟩, ?_, rfl⟩
      exact hIψ hx
    have hrH : r ∉ Hcarrier := by
      intro hrH
      rcases hrH with ⟨y, hy, hyx⟩
      have hy_eq : (y : V) = r := by simpa using hyx
      have hyW : y = rW := by
        apply Subtype.ext
        exact hy_eq
      exact hψr (by simpa [Hsub, hyW] using hy)
    let Htop : LinFlat K V (k + (n - k - 2)) := {
      carrier := Hcarrier
      finrank_eq := by
        rw [hHfin]
        omega
    }
    obtain ⟨C, hUC, hCH⟩ := exists_flat_between_of_le U Htop hUH (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hCπ : C.carrier ≤ π.carrier := le_trans hCH hHπ
    have hrC : r ∉ C.carrier := by
      intro hrC
      exact hrH (hCH hrC)
    have hnotellC : ¬ell.carrier ≤ C.carrier := by
      intro hellC
      exact hrC (hellC hrEll)
    have hzero : f C = 0 := by
      rw [hfiber C haC]
      simp [hnotellC]
    have hone : f C = 1 := by
      calc
        f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, hCπ]
    linarith

  · let PItop : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π.carrier
      finrank_eq := by
        rw [π.finrank_eq]
        omega
    }
    obtain ⟨C, haC, hCPi⟩ := exists_flat_between_of_le a PItop haπ (by omega)
    have hCπ : C.carrier ≤ π.carrier := hCPi
    have hnotellC : ¬ell.carrier ≤ C.carrier := by
      intro hellC
      exact hellπ (le_trans hellC hCπ)
    have hzero : f C = 0 := by
      rw [hfiber C haC]
      simp [hnotellC]
    have hone : f C = 1 := by
      calc
        f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, hCπ]
    linarith

/-- **Lemma 4.5 of Filmus–Ihringer** (the point case). Let `a` be a point of the line `ell`. If a
trivial `f` satisfies `f K = 1 ↔ ell ≤ K` on the `k`-flats `K` through `a`, then either
`f = p^+` for a point `p ≠ a` of `ell`, or `f = (p ∨ π)^+` for such a `p` and a hyperplane `π`
containing neither `p` nor `a`. -/

theorem quotient_case_pt {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (ell : LinFlat K V 2) (a : LinFlat K V 1) (haell : a.carrier ≤ ell.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if ell.carrier ≤ K.carrier then 1 else 0)
    (htriv : IsTrivial hV f) :
    (∃ p : LinFlat K V 1, p.carrier ≤ ell.carrier ∧ p ≠ a ∧
      f = pointIndicator p) ∨
    (∃ p : LinFlat K V 1, ∃ π : LinFlat K V (n - 1),
      p.carrier ≤ ell.carrier ∧ p ≠ a ∧ ¬p.carrier ≤ π.carrier ∧
      ¬a.carrier ≤ π.carrier ∧ f = pointOrHyperplaneIndicator p π) := by
  have hkn : k < n := by omega
  have haa : a.carrier ≠ ell.carrier := by
    intro hEq
    have hdim : Module.finrank K a.carrier = Module.finrank K ell.carrier :=
      congrArg (fun W : Submodule K V => Module.finrank K W) hEq
    rw [a.finrank_eq, ell.finrank_eq] at hdim
    omega
  have hqaway : ∃ q : V, q ∈ ell.carrier ∧ q ∉ a.carrier := by
    by_contra hnone
    apply (lt_of_le_of_ne haell haa).2
    intro q hq
    by_contra hqa
    exact hnone ⟨q, hq, hqa⟩
  have hOne : ∃ C : LinFlat K V k, a.carrier ≤ C.carrier ∧ f C = 1 := by
    let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨C, hEllC, _⟩ := exists_flat_between_of_le ell Top le_top (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans haell hEllC
    refine ⟨C, haC, ?_⟩
    rw [hfiber C haC]
    simp [hEllC]
  have hZero : ∃ C : LinFlat K V k, a.carrier ≤ C.carrier ∧ f C = 0 := by
    rcases hqaway with ⟨q, hqell, hqa⟩
    obtain ⟨C, haC, hqC⟩ := exists_flat_superset_avoiding hV a q hqa (by omega) hkn
    have hnotell : ¬ell.carrier ≤ C.carrier := by
      intro hEllC
      exact hqC (hEllC hqell)
    refine ⟨C, haC, ?_⟩
    rw [hfiber C haC]
    simp [hnotell]
  rcases htriv with h1 | h0 | ⟨p, hp | hp⟩ | ⟨π, hπ | hπ⟩ |
    ⟨p, π, hpπ, hmix | hmix⟩
  · rcases hOne with ⟨C₁, _, hC₁⟩
    rcases hZero with ⟨C₀, _, hC₀⟩
    rw [h1] at hC₀
    exfalso
    norm_num at hC₀
  · rcases hOne with ⟨C₁, _, hC₁⟩
    rcases hZero with ⟨C₀, _, hC₀⟩
    rw [h0] at hC₁
    exfalso
    norm_num at hC₁
  · have hp' := pointIndicator_quotient_case_pt hV hk hnk ell a haell f hfiber p hp
    exact Or.inl ⟨p, hp'.1, hp'.2, hp⟩
  · exfalso
    exact not_pointNeg_quotient_case_pt hV hk hnk ell a haell f hfiber p hp
  · exfalso
    exact not_hyperplaneIndicator_quotient_case_pt hV hk hnk ell a haell f hfiber π hπ
  · exfalso
    exact not_hyperplaneNeg_quotient_case_pt hV hk hnk ell a haell f hfiber π hπ
  · have hp' :=
      pointOrHyperplaneIndicator_point_quotient_case_pt hV hk hnk ell a haell f hfiber p π hpπ hmix
    have ha' :=
      pointOrHyperplaneIndicator_not_anchor_quotient_case_pt hV hk hnk ell a haell f hfiber p π hpπ hmix
    exact Or.inr ⟨p, π, hp'.1, hp'.2, hpπ, ha', hmix⟩
  · exfalso
    by_cases hk2 : k = 2
    · subst k
      exact not_mixedNeg_quotient_case_pt_k_eq_two hV hnk ell a haell f hfiber p π hpπ hmix
    · have hk3 : 3 ≤ k := by omega
      exact not_mixedNeg_quotient_case_pt hV hk3 hnk ell a haell f hfiber p π hmix

/-- Inclusion of quotient images is exactly inclusion of the containing ambient flats. -/
theorem aboveToQuotient_le_iff {r s : ℕ} (b : LinFlat K V 1)
    (X : LinFlat.Above b r) (Y : LinFlat.Above b s) :
    (LinFlat.aboveToQuotient b X).carrier ≤
        (LinFlat.aboveToQuotient b Y).carrier ↔ X.1.carrier ≤ Y.1.carrier := by
  constructor
  · intro hQ x hxX
    have hxQ : b.carrier.mkQ x ∈ (LinFlat.aboveToQuotient b X).carrier := by
      exact LinearMap.mem_range.mpr ⟨⟨x, hxX⟩, rfl⟩
    have hxYQ := hQ hxQ
    rcases LinearMap.mem_range.mp hxYQ with ⟨y, hyYQ⟩
    have hyY : (y : V) ∈ Y.1.carrier := y.2
    have hxy : x - (y : V) ∈ b.carrier := by
      apply (Submodule.Quotient.eq b.carrier).mp
      exact hyYQ.symm
    have hsum : x = (y : V) + (x - (y : V)) := by abel
    rw [hsum]
    exact Y.1.carrier.add_mem hyY (Y.2 hxy)
  · intro hY x hxXQ
    rcases LinearMap.mem_range.mp hxXQ with ⟨y, hyXQ⟩
    have hyY : (y : V) ∈ Y.1.carrier := hY y.2
    exact LinearMap.mem_range.mpr ⟨⟨(y : V), hyY⟩, hyXQ⟩

/-- A second-anchor corollary of the point quotient case. Suppose the fiber through `a` is
the positive point fiber of `p`, and `b` is a second anchor outside `⟨a, p⟩`. After quotienting
by `b`, the common `(a,b)`-fiber is the positive line rule for the 3-flat generated by `a`, `b`
and `p`; hence the whole `b`-fiber is a positive point fiber or a positive mixed fiber
`(q ∨ π)^+` with `b ∈ π`. -/
theorem point_fiber_second_anchor_quotient {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (a b p : LinFlat K V 1) (hab : a ≠ b) (hpa : p ≠ a)
    (hbA : ¬b.carrier ≤ a.carrier ⊔ p.carrier)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = pointIndicator p H.1)
    (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1)
    (htriv : IsTrivial hVb
      (quotientFiber (by omega) b f)) :
    (∃ q : LinFlat K V 1,
      ∀ H : LinFlat.Above b k, f H.1 = pointIndicator q H.1) ∨
    (∃ q : LinFlat K V 1, ∃ π : LinFlat K V (n - 1),
      b.carrier ≤ π.carrier ∧ ¬q.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator q π H.1) := by
  have hpb : p ≠ b := by
    intro hpb
    apply hbA
    rw [hpb]
    exact le_sup_right
  have hkq : 2 ≤ k - 1 := by omega
  have hnkq : 2 ≤ (n - 1) - (k - 1) := by omega
  let aQ : LinFlat K (V ⧸ b.carrier) 1 := quotientPoint b ⟨a, hab⟩
  let pQ : LinFlat K (V ⧸ b.carrier) 1 := quotientPoint b ⟨p, hpb⟩
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ p.carrier
    finrank_eq := by
      have hinter : a.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hpa
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
      rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
      omega
  }
  let B : LinFlat K V 3 := {
    carrier := A.carrier ⊔ b.carrier
    finrank_eq := by
      have hle : A.carrier ⊓ b.carrier ≤ b.carrier := inf_le_right
      have hdimle : Module.finrank K (A.carrier ⊓ b.carrier : Submodule K V) ≤ 1 := by
        simpa [b.finrank_eq] using Submodule.finrank_mono hle
      have hdimne : Module.finrank K (A.carrier ⊓ b.carrier : Submodule K V) ≠ 1 := by
        intro hdim
        have heq : A.carrier ⊓ b.carrier = b.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hle
          rw [b.finrank_eq]
          exact hdim
        apply hbA
        have hbA' : b.carrier ≤ A.carrier := by
          rw [← heq]
          exact inf_le_left
        exact le_trans hbA' (by simp [A])
      have hdimzero : Module.finrank K (A.carrier ⊓ b.carrier : Submodule K V) = 0 := by
        omega
      have hinter : A.carrier ⊓ b.carrier = (⊥ : Submodule K V) :=
        Submodule.finrank_eq_zero.mp hdimzero
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.carrier b.carrier
      rw [hinter, finrank_bot, A.finrank_eq, b.finrank_eq] at hsum
      omega
  }
  let HB : LinFlat.Above b 3 := ⟨B, le_sup_right⟩
  let ellQ : LinFlat K (V ⧸ b.carrier) 2 :=
    LinFlat.aboveToQuotient b HB
  have haQell : aQ.carrier ≤ ellQ.carrier := by
    have haB : a.carrier ≤ B.carrier := by
      exact le_trans (by simp [A]) le_sup_left
    exact (quotientPoint_incidence b ⟨a, hab⟩ HB).mp haB
  have quotient_inc : ∀ {r s : ℕ} (X : LinFlat.Above b r) (Y : LinFlat.Above b s),
      (LinFlat.aboveToQuotient b X).carrier ≤
          (LinFlat.aboveToQuotient b Y).carrier ↔ X.1.carrier ≤ Y.1.carrier := by
    intro r s X Y
    constructor
    · intro hQ x hxX
      have hxQ : b.carrier.mkQ x ∈ (LinFlat.aboveToQuotient b X).carrier := by
        exact LinearMap.mem_range.mpr ⟨⟨x, hxX⟩, rfl⟩
      have hxYQ := hQ hxQ
      rcases LinearMap.mem_range.mp hxYQ with ⟨y, hyYQ⟩
      have hyY : (y : V) ∈ Y.1.carrier := y.2
      have hxy : x - (y : V) ∈ b.carrier := by
        apply (Submodule.Quotient.eq b.carrier).mp
        exact hyYQ.symm
      have hsum : x = (y : V) + (x - (y : V)) := by abel
      rw [hsum]
      exact Y.1.carrier.add_mem hyY (Y.2 hxy)
    · intro hY x hxXQ
      rcases LinearMap.mem_range.mp hxXQ with ⟨y, hyXQ⟩
      have hyY : (y : V) ∈ Y.1.carrier := hY y.2
      exact LinearMap.mem_range.mpr ⟨⟨(y : V), hyY⟩, hyXQ⟩
  have hfiberQ : ∀ Q : LinFlat K (V ⧸ b.carrier) (k - 1),
      aQ.carrier ≤ Q.carrier →
      quotientFiber (by omega) b f Q = if ellQ.carrier ≤ Q.carrier then 1 else 0 := by
    intro Q hQ
    let H : LinFlat.Above b k := LinFlat.quotientToAbove (by omega) b Q
    have hright : LinFlat.aboveToQuotient b H = Q := by
      exact LinFlat.aboveToQuotient_right_inverse (by omega) b Q
    have haQH : aQ.carrier ≤ (LinFlat.aboveToQuotient b H).carrier := by
      rw [hright]
      exact hQ
    have haH : a.carrier ≤ H.1.carrier :=
      (quotientPoint_incidence b ⟨a, hab⟩ H).mpr haQH
    have hBHQ : ellQ.carrier ≤ Q.carrier ↔ B.carrier ≤ H.1.carrier := by
      rw [← hright]
      exact quotient_inc HB H
    have hBp : B.carrier ≤ H.1.carrier ↔ p.carrier ≤ H.1.carrier := by
      constructor
      · intro hB
        exact le_trans
          (le_trans (by simp [A]) le_sup_left) hB
      · intro hpH
        apply sup_le
        · simpa [A] using sup_le haH hpH
        · exact H.2
    have hph : p.carrier ≤ H.1.carrier ↔ pQ.carrier ≤ Q.carrier := by
      rw [← hright]
      change p.carrier ≤ H.1.carrier ↔
        (quotientPoint b ⟨p, hpb⟩).carrier ≤
          (LinFlat.aboveToQuotient b H).carrier
      exact quotientPoint_incidence b ⟨p, hpb⟩ H
    have hEq : ellQ.carrier ≤ Q.carrier ↔ p.carrier ≤ H.1.carrier :=
      hBHQ.trans hBp
    have hQeval : quotientFiber (by omega) b f Q = f H.1 := by
      rfl
    rw [hQeval, hfa ⟨H.1, haH⟩]
    by_cases hpH : p.carrier ≤ H.1.carrier
    · simp [pointIndicator, hpH, hEq.mpr hpH]
    · have hellQ : ¬ellQ.carrier ≤ Q.carrier := fun h => hpH (hEq.mp h)
      simp [pointIndicator, hpH, hellQ]
  rcases quotient_case_pt hVb hkq hnkq ellQ aQ haQell
      (quotientFiber (by omega) b f)
      hfiberQ htriv with hpoint | hmix
  · rcases hpoint with ⟨qQ, hqQell, hqQne, hfbQ⟩
    obtain ⟨q, hqne, hq⟩ := pointIndicator_quotient_fiber_lift (by omega) b qQ
      (f) hfbQ
    exact Or.inl ⟨q, hq⟩
  · rcases hmix with ⟨qQ, πQ, hqQell, hqQne, hqQπ, hbQπ, hfbQ⟩
    obtain ⟨q, π, hqne, hbπ, hqπ, hq⟩ :=
      pointOrHyperplaneIndicator_quotient_fiber_lift (n := n) (by omega) (by omega) b qQ πQ hqQπ
        f hfbQ
    exact Or.inr ⟨q, π, hbπ, hqπ, hq⟩

/-- Nested quotient transport for an antiflag fiber.  If `a,b` lie in the mixed hyperplane,
the common `(a,b)`-fiber is the positive line/hyperplane rule for the quotient images of
`⟨a,b,p⟩` and `π`; `quotient_case_pt_pl` lifts this to a positive mixed fiber at `b`. -/
theorem mixed_fiber_second_anchor_quotient {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (a b p : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hab : a ≠ b) (haπ : a.carrier ≤ π.carrier) (hbπ : b.carrier ≤ π.carrier)
    (hpa : p ≠ a) (hpπ : ¬p.carrier ≤ π.carrier)
    (hbA : ¬b.carrier ≤ a.carrier ⊔ p.carrier)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k,
      f H.1 = pointOrHyperplaneIndicator p π H.1)
    (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1)
    (htriv : IsTrivial hVb (quotientFiber (by omega) b f)) :
    ∃ q : LinFlat K V 1, ¬q.carrier ≤ π.carrier ∧
      ∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator q π H.1 := by
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ p.carrier
    finrank_eq := by
      have hinter : a.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hpa
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
      rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
      omega
  }
  let B : LinFlat K V 3 := {
    carrier := A.carrier ⊔ b.carrier
    finrank_eq := by
      have hle : A.carrier ⊓ b.carrier ≤ b.carrier := inf_le_right
      have hdimle : Module.finrank K (A.carrier ⊓ b.carrier : Submodule K V) ≤ 1 := by
        simpa [b.finrank_eq] using Submodule.finrank_mono hle
      have hdimne : Module.finrank K (A.carrier ⊓ b.carrier : Submodule K V) ≠ 1 := by
        intro hdim
        have heq : A.carrier ⊓ b.carrier = b.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hle
          rw [b.finrank_eq]
          exact hdim
        apply hbA
        have hbA' : b.carrier ≤ A.carrier := by
          rw [← heq]
          exact inf_le_left
        exact le_trans hbA' (by simp [A])
      have hdimzero : Module.finrank K (A.carrier ⊓ b.carrier : Submodule K V) = 0 := by
        omega
      have hinter : A.carrier ⊓ b.carrier = (⊥ : Submodule K V) :=
        Submodule.finrank_eq_zero.mp hdimzero
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.carrier b.carrier
      rw [hinter, finrank_bot, A.finrank_eq, b.finrank_eq] at hsum
      omega
  }
  let HB : LinFlat.Above b 3 := ⟨B, le_sup_right⟩
  let ellQ : LinFlat K (V ⧸ b.carrier) 2 := LinFlat.aboveToQuotient b HB
  let aQ : LinFlat K (V ⧸ b.carrier) 1 := quotientPoint b ⟨a, hab⟩
  let πA : LinFlat.Above b (n - 1) := ⟨π, hbπ⟩
  let πQ : LinFlat K (V ⧸ b.carrier) ((n - 1) - 1) :=
    LinFlat.aboveToQuotient b πA
  have haQell : aQ.carrier ≤ ellQ.carrier := by
    have haB : a.carrier ≤ B.carrier := by
      exact le_trans (by simp [A]) le_sup_left
    exact (quotientPoint_incidence b ⟨a, hab⟩ HB).mp haB
  have haQπQ : aQ.carrier ≤ πQ.carrier := by
    exact (quotientPoint_incidence b ⟨a, hab⟩ πA).mp haπ
  have hfiberQ : ∀ Q : LinFlat K (V ⧸ b.carrier) (k - 1),
      aQ.carrier ≤ Q.carrier →
      quotientFiber (by omega) b f Q =
        if Q.carrier ≤ πQ.carrier ∨ ellQ.carrier ≤ Q.carrier then 1 else 0 := by
    intro Q hQ
    let H : LinFlat.Above b k := LinFlat.quotientToAbove (by omega) b Q
    have hright : LinFlat.aboveToQuotient b H = Q := by
      exact LinFlat.aboveToQuotient_right_inverse (by omega) b Q
    have haQH : aQ.carrier ≤ (LinFlat.aboveToQuotient b H).carrier := by
      rw [hright]
      exact hQ
    have haH : a.carrier ≤ H.1.carrier :=
      (quotientPoint_incidence b ⟨a, hab⟩ H).mpr haQH
    have hπ : Q.carrier ≤ πQ.carrier ↔ H.1.carrier ≤ π.carrier := by
      rw [← hright]
      exact aboveToQuotient_le_iff b H πA
    have hBHp : B.carrier ≤ H.1.carrier ↔ p.carrier ≤ H.1.carrier := by
      constructor
      · intro hB
        exact le_trans (le_trans (by simp [A]) le_sup_left) hB
      · intro hpH
        apply sup_le
        · simpa [A] using sup_le haH hpH
        · exact H.2
    have hell : ellQ.carrier ≤ Q.carrier ↔ p.carrier ≤ H.1.carrier := by
      rw [← hright]
      exact (aboveToQuotient_le_iff b HB H).trans hBHp
    have hQeval : quotientFiber (by omega) b f Q = f H.1 := by
      rfl
    rw [hQeval, hfa ⟨H.1, haH⟩]
    by_cases hπH : H.1.carrier ≤ π.carrier
    · simp [pointOrHyperplaneIndicator, hπH, hπ.mpr hπH]
    · by_cases hpH : p.carrier ≤ H.1.carrier
      · simp [pointOrHyperplaneIndicator, hπH, hpH, hell.mpr hpH]
      · have hπQ : ¬Q.carrier ≤ πQ.carrier := fun h => hπH (hπ.mp h)
        have hellQ : ¬ellQ.carrier ≤ Q.carrier := fun h => hpH (hell.mp h)
        simp [pointOrHyperplaneIndicator, hπH, hpH, hπQ, hellQ]
  have hkq : 2 ≤ k - 1 := by omega
  have hnkq : 3 ≤ (n - 1) - (k - 1) := by omega
  have hellπQ : ¬ellQ.carrier ≤ πQ.carrier := by
    intro hEllπQ
    have hBπ : B.carrier ≤ π.carrier := by
      exact (aboveToQuotient_le_iff b HB πA).mp hEllπQ
    have hpB : p.carrier ≤ B.carrier := by
      exact le_trans (by simp [A]) le_sup_left
    exact hpπ (le_trans hpB hBπ)
  obtain ⟨qQ, hqQell, hqQne, hqQπ, hfbQ⟩ :=
    quotient_case_pt_pl hVb hkq hnkq πQ aQ haQπQ ellQ haQell hellπQ
      (quotientFiber (by omega) b f) hfiberQ htriv
  obtain ⟨q, hqne, hqQ⟩ := exists_quotientPoint_lift b qQ
  have hqπ : ¬q.carrier ≤ π.carrier := by
    intro hqπ
    apply hqQπ
    rw [← hqQ]
    simpa [πQ] using (quotientPoint_incidence b ⟨q, hqne⟩ πA).mp hqπ
  have hinc : ∀ H : LinFlat.Above b k,
      (LinFlat.aboveToQuotient b H).carrier ≤ πQ.carrier ↔
        H.1.carrier ≤ π.carrier := by
    intro H
    exact aboveToQuotient_le_iff b H πA
  have hpoint : ∀ H : LinFlat.Above b k,
      q.carrier ≤ H.1.carrier ↔
      qQ.carrier ≤ (LinFlat.aboveToQuotient b H).carrier := by
    intro H
    calc
      q.carrier ≤ H.1.carrier ↔
          (quotientPoint b ⟨q, hqne⟩).carrier ≤
            (LinFlat.aboveToQuotient b H).carrier :=
        (quotientPoint_incidence b ⟨q, hqne⟩ H)
      _ ↔ qQ.carrier ≤ (LinFlat.aboveToQuotient b H).carrier := by rw [hqQ]
  refine ⟨q, hqπ, ?_⟩
  intro H
  have hleft := LinFlat.aboveToQuotient_left_inverse (by omega) b H
  have hqf : quotientFiber (by omega) b f (LinFlat.aboveToQuotient b H) = f H.1 := by
    dsimp [quotientFiber]
    rw [hleft]
  calc
    f H.1 = quotientFiber (by omega) b f (LinFlat.aboveToQuotient b H) := hqf.symm
    _ = pointOrHyperplaneIndicator qQ πQ (LinFlat.aboveToQuotient b H) := by
      rw [hfbQ]
    _ = pointOrHyperplaneIndicator q π H.1 := by
      simp [pointOrHyperplaneIndicator, hpoint H, hinc H]

/-- Antiflag hull (compare Lemma 4.10), for `n ≥ 6` and `k, n - k ≥ 3`: if every quotient
fiber of `f` is trivial and the fiber through `a ∈ π` is the mixed form `(p ∨ π)^+` with `p ∉ π`,
then `f = (t ∨ π)^+` globally for some point `t ∉ π`. -/
theorem mixed_hull_of_trivial_fibers_large {n k : ℕ} (hV : Module.finrank K V = n) (hn6 : 6 ≤ n)
    (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (a p : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hpa : p ≠ a) (haπ : a.carrier ≤ π.carrier)
    (hpπ : ¬p.carrier ≤ π.carrier)
    (f : LinFlat K V k → ℝ)
    (htriv : ∀ (b : LinFlat K V 1)
      (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
      IsTrivial hVb (quotientFiber (by omega) b f))
    (hfa : ∀ H : LinFlat.Above a k,
      f H.1 = pointOrHyperplaneIndicator p π H.1) :
    ∃ t : LinFlat K V 1, ¬t.carrier ≤ π.carrier ∧
      f = pointOrHyperplaneIndicator t π := by
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ p.carrier
    finrank_eq := by
      have hInf : a.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hpa
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
      rw [hInf, finrank_bot, a.finrank_eq, p.finrank_eq] at hdim
      omega
  }
  have hAnotπ : ¬A.carrier ≤ π.carrier := by
    intro hAπ
    exact hpπ (le_trans (by simp [A]) hAπ)
  have hπnotA : ¬π.carrier ≤ A.carrier := by
    intro hπA
    have hdim := Submodule.finrank_mono hπA
    rw [π.finrank_eq, A.finrank_eq] at hdim
    omega
  have hline_eq_a : ∀ b : LinFlat K V 1, b.carrier ≤ π.carrier →
      b.carrier ≤ A.carrier → b = a := by
    intro b hbπ hbA
    have hba : b.carrier ≤ A.carrier ⊓ π.carrier := le_inf hbA hbπ
    have hIle : Module.finrank K (A.carrier ⊓ π.carrier : Submodule K V) ≤ 1 := by
      have hmono := Submodule.finrank_mono (show (A.carrier ⊓ π.carrier : Submodule K V) ≤ A.carrier
        from inf_le_left)
      have hmono' : Module.finrank K (A.carrier ⊓ π.carrier : Submodule K V) ≤ 2 := by
        simpa [A.finrank_eq] using hmono
      by_contra hne
      have hone : Module.finrank K (A.carrier ⊓ π.carrier : Submodule K V) = 2 := by omega
      have hEq : A.carrier ⊓ π.carrier = A.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq inf_le_left
        rw [hone, A.finrank_eq]
      exact (hAnotπ (by rw [← hEq]; exact inf_le_right)).elim
    have hIge : 1 ≤ Module.finrank K (A.carrier ⊓ π.carrier : Submodule K V) := by
      have hmono := Submodule.finrank_mono hba
      simpa [b.finrank_eq] using hmono
    have hIfin : Module.finrank K (A.carrier ⊓ π.carrier : Submodule K V) = 1 := by omega
    have hEqI' : a.carrier = A.carrier ⊓ π.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq
        (le_inf (by simp [A]) haπ)
      rw [a.finrank_eq, hIfin]
    have hEqI : A.carrier ⊓ π.carrier = a.carrier := hEqI'.symm
    apply LinFlat.ext
    have hbEq : b.carrier = A.carrier ⊓ π.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hba
      rw [b.finrank_eq, hIfin]
    exact hbEq.trans hEqI
  have hfb : ∀ b : LinFlat K V 1, b.carrier ≤ π.carrier →
      ¬b.carrier ≤ A.carrier →
      ∃ q : LinFlat K V 1, q.carrier ≤ A.carrier ∧ ¬q.carrier ≤ π.carrier ∧
        ∀ H : LinFlat.Above b k,
          f H.1 = pointOrHyperplaneIndicator q π H.1 := by
    intro b hbπ hbA
    have hab : a ≠ b := by
      intro hab
      apply hbA
      rw [← hab]
      exact le_sup_left
    have hVb : Module.finrank K (V ⧸ b.carrier) = n - 1 := by
      simpa [hV, b.finrank_eq] using (LinFlat.finrank_quotient b)
    obtain ⟨q, hqπ, hfbq⟩ :=
      mixed_fiber_second_anchor_quotient hV hk hnk a b p π hab haπ hbπ hpa hpπ
        hbA f hfa hVb (htriv b hVb)
    have hkn : k < n := by omega
    obtain ⟨r, hrA, hrπ, hfbr⟩ :=
      mixed_fiber_representation_on_second_anchor hV hk hkn a b p q π hab haπ hbπ hpπ hqπ
        f hfa hfbq
    exact ⟨r, hrA, hrπ, hfbr⟩
  have hvec : ∃ v : V, v ∈ π.carrier ∧ v ∉ A.carrier := by
    by_contra hnone
    apply hπnotA
    intro v hv
    by_contra hvA
    exact hnone ⟨v, hv, hvA⟩
  rcases hvec with ⟨v0, hv0π, hv0A⟩
  have hv00 : v0 ≠ 0 := by
    intro hv
    apply hv0A
    rw [hv]
    exact A.carrier.zero_mem
  let b0 : LinFlat K V 1 := {
    carrier := Submodule.span K ({v0} : Set V)
    finrank_eq := by rw [finrank_span_singleton hv00]
  }
  have hb0π : b0.carrier ≤ π.carrier :=
    (Submodule.span_singleton_le_iff_mem v0 π.carrier).2 hv0π
  have hb0A : ¬b0.carrier ≤ A.carrier := by
    intro hb0A
    exact hv0A (hb0A (Submodule.subset_span (Set.mem_singleton v0)))
  obtain ⟨q0, hq0A, hq0π, hfb0⟩ := hfb b0 hb0π hb0A
  have hq0b0 : q0 ≠ b0 := by
    intro h
    apply hb0A
    rw [← h]
    exact hq0A
  have hsup_finrank : ∀ U W : Submodule K V,
      Module.finrank K (U ⊔ W : Submodule K V) ≤ Module.finrank K U + Module.finrank K W := by
    intro U W
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    omega
  have hcommon : ∀ (b : LinFlat K V 1) (hbπ : b.carrier ≤ π.carrier)
      (hbA : ¬b.carrier ≤ A.carrier),
      ∃ t : LinFlat K V 1, t.carrier ≤ A.carrier ∧ ¬t.carrier ≤ π.carrier ∧
        (∀ H : LinFlat.Above a k,
          f H.1 = pointOrHyperplaneIndicator t π H.1) ∧
        (∀ H : LinFlat.Above b0 k,
          f H.1 = pointOrHyperplaneIndicator t π H.1) ∧
        (∀ H : LinFlat.Above b k,
          f H.1 = pointOrHyperplaneIndicator t π H.1) := by
    intro b hbπ hbA
    obtain ⟨q, hqA, hqπ, hfbq⟩ := hfb b hbπ hbA
    let E : Submodule K V := A.carrier ⊔ b0.carrier ⊔ b.carrier
    have hdimE : Module.finrank K E ≤ 4 := by
      dsimp [E]
      have h1 := hsup_finrank A.carrier b0.carrier
      have h2 := hsup_finrank (A.carrier ⊔ b0.carrier) b.carrier
      have hA : Module.finrank K A.carrier = 2 := A.finrank_eq
      have hb0 : Module.finrank K b0.carrier = 1 := b0.finrank_eq
      have hb : Module.finrank K b.carrier = 1 := b.finrank_eq
      omega
    have hπnotE : ¬π.carrier ≤ E := by
      intro hπE
      have hdim := Submodule.finrank_mono hπE
      rw [π.finrank_eq] at hdim
      omega
    have hvecC : ∃ v : V, v ∈ π.carrier ∧ v ∉ E := by
      by_contra hnone
      apply hπnotE
      intro v hv
      by_contra hvE
      exact hnone ⟨v, hv, hvE⟩
    rcases hvecC with ⟨vC, hvCπ, hvCE⟩
    have hvC0 : vC ≠ 0 := by
      intro hv
      apply hvCE
      rw [hv]
      exact E.zero_mem
    let c : LinFlat K V 1 := {
      carrier := Submodule.span K ({vC} : Set V)
      finrank_eq := by rw [finrank_span_singleton hvC0]
    }
    have hcπ : c.carrier ≤ π.carrier :=
      (Submodule.span_singleton_le_iff_mem vC π.carrier).2 hvCπ
    have hcE : ¬c.carrier ≤ E := by
      intro hcE
      exact hvCE (hcE (Submodule.subset_span (Set.mem_singleton vC)))
    have hcA : ¬c.carrier ≤ A.carrier := by
      intro hcA
      have hAE : A.carrier ≤ E := by
        dsimp [E]
        exact le_trans le_sup_left le_sup_left
      exact hcE (le_trans hcA hAE)
    have hEleft : A.carrier ⊔ b0.carrier ≤ E := by
      dsimp [E]
      exact le_sup_left
    have hEright : b.carrier ≤ E := by
      dsimp [E]
      exact le_sup_right
    have hAE : A.carrier ≤ E := le_trans le_sup_left hEleft
    have haE : a.carrier ≤ E := by
      exact le_trans (by simp [A]) hAE
    have hb0E : b0.carrier ≤ E := le_trans le_sup_right hEleft
    have hbE : b.carrier ≤ E := hEright
    have hB0q0E : b0.carrier ⊔ q0.carrier ≤ E := by
      apply sup_le
      · exact hb0E
      · exact le_trans hq0A hAE
    have hBqE : b.carrier ⊔ q.carrier ≤ E := by
      apply sup_le
      · exact hbE
      · exact le_trans hqA hAE
    obtain ⟨s, hsA, hsπ, hfc⟩ := hfb c hcπ hcA
    have hac : a ≠ c := by
      intro hac
      apply hcE
      rw [← hac]
      exact haE
    have hbc0 : b0 ≠ c := by
      intro hbc
      apply hcE
      rw [← hbc]
      exact hb0E
    have hbc : b ≠ c := by
      intro hbc
      apply hcE
      rw [← hbc]
      exact hbE
    obtain ⟨t0, ht0A, ht0π, hfa0, hfb0t, hfc0⟩ :=
      mixed_common_representative hV hk (by omega) a b0 c p q0 s π hac hbc0
        haπ hb0π hcπ hpπ hq0π hsπ hpa hq0b0 hb0A
        (by
          intro hcAB
          apply hcE
          have hsub : (a.carrier ⊔ p.carrier) ⊔
              (b0.carrier ⊔ q0.carrier) ≤ E := by
            apply sup_le
            · exact le_trans (by simp [A]) hEleft
            · exact hB0q0E
          exact le_trans hcAB hsub) f hfa hfb0 hfc
    obtain ⟨t, htA, htπ, hfat, hfbt, hfct⟩ :=
      mixed_common_representative hV hk (by omega) a b c p q s π hac hbc
        haπ hbπ hcπ hpπ hqπ hsπ hpa (by
          intro h
          apply hqπ
          rw [h]
          exact hbπ) hbA
        (by
          intro hcAB
          apply hcE
          have hsub : (a.carrier ⊔ p.carrier) ⊔
              (b.carrier ⊔ q.carrier) ≤ E := by
            apply sup_le
            · exact le_trans (by simp [A]) hEleft
            · exact hBqE
          exact le_trans hcAB hsub) f hfa hfbq hfc
    have hpoint : ∀ H : LinFlat.Above c k,
        pointIndicator t0 H.1 = pointIndicator t H.1 := by
      intro (H : LinFlat.Above c k)
      by_cases hHπ : H.1.carrier ≤ π.carrier
      · have ht0H : ¬t0.carrier ≤ H.1.carrier := by
          intro ht0H
          exact ht0π (le_trans ht0H hHπ)
        have htH : ¬t.carrier ≤ H.1.carrier := by
          intro htH
          exact htπ (le_trans htH hHπ)
        simp only [pointIndicator, ite_eq_right ht0H, ite_eq_right htH]
      · calc
          pointIndicator t0 H.1 = pointOrHyperplaneIndicator t0 π H.1 := by
            simp [pointIndicator, pointOrHyperplaneIndicator, hHπ]
          _ = f H.1 := (hfc0 H).symm
          _ = pointOrHyperplaneIndicator t π H.1 := hfct H
          _ = pointIndicator t H.1 := by
            simp [pointIndicator, pointOrHyperplaneIndicator, hHπ]
    have htEq : t0.carrier = t.carrier :=
      same_anchor_point_indicator_eq_of_external hV (by omega) (by omega)
        A.carrier c t0 t hcA ht0A htA hpoint
    refine ⟨t0, ht0A, ht0π, hfa0, hfb0t, ?_⟩
    intro (H : LinFlat.Above b k)
    calc
      f H.1 = pointOrHyperplaneIndicator t π H.1 := hfbt ⟨H.1, H.2⟩
      _ = pointOrHyperplaneIndicator t0 π H.1 := by
        change (if t.carrier ≤ H.1.carrier ∨ H.1.carrier ≤ π.carrier then (1 : ℝ) else 0) =
          (if t0.carrier ≤ H.1.carrier ∨ H.1.carrier ≤ π.carrier then 1 else 0)
        rw [htEq]
  obtain ⟨t0, ht0A, ht0π, hfa0, hfb0t, _⟩ := hcommon b0 hb0π hb0A
  have hall : ∀ b : LinFlat K V 1, b.carrier ≤ π.carrier →
      ∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator t0 π H.1 := by
    intro b hbπ H
    by_cases hbA : b.carrier ≤ A.carrier
    · have hba : b = a := hline_eq_a b hbπ hbA
      subst b
      exact hfa0 ⟨H.1, H.2⟩
    · obtain ⟨t, htA, htπ, _hfat, hfb0t', hfbt'⟩ := hcommon b hbπ hbA
      have hpoint : ∀ H' : LinFlat.Above b0 k,
          pointIndicator t H'.1 = pointIndicator t0 H'.1 := by
        intro (H' : LinFlat.Above b0 k)
        by_cases hHπ : H'.1.carrier ≤ π.carrier
        · have htH : ¬t.carrier ≤ H'.1.carrier := by
            intro htH
            exact htπ (le_trans htH hHπ)
          have ht0H : ¬t0.carrier ≤ H'.1.carrier := by
            intro ht0H
            exact ht0π (le_trans ht0H hHπ)
          simp [pointIndicator, htH, ht0H]
        · calc
            pointIndicator t H'.1 = pointOrHyperplaneIndicator t π H'.1 := by
              simp [pointIndicator, pointOrHyperplaneIndicator, hHπ]
            _ = f H'.1 := (hfb0t' ⟨H'.1, H'.2⟩).symm
            _ = pointOrHyperplaneIndicator t0 π H'.1 := hfb0t ⟨H'.1, H'.2⟩
            _ = pointIndicator t0 H'.1 := by
              simp [pointIndicator, pointOrHyperplaneIndicator, hHπ]
      have htEq : t.carrier = t0.carrier :=
        same_anchor_point_indicator_eq_of_external hV (by omega) (by omega)
          A.carrier b0 t t0 hb0A htA ht0A hpoint
      calc
        f H.1 = pointOrHyperplaneIndicator t π H.1 := hfbt' ⟨H.1, H.2⟩
        _ = pointOrHyperplaneIndicator t0 π H.1 := by
          change (if t.carrier ≤ H.1.carrier ∨ H.1.carrier ≤ π.carrier then (1 : ℝ) else 0) =
            (if t0.carrier ≤ H.1.carrier ∨ H.1.carrier ≤ π.carrier then 1 else 0)
          rw [htEq]
  exact ⟨t0, ht0π,
    mixed_indicator_of_fibers_on_hyperplane hV (by omega) (by omega) π t0 f hall⟩
/-- Hyperplane-fiber transport for a second anchor in the same hyperplane.  The inner quotient
fiber is the positive hyperplane rule obtained by `aboveToQuotient_le_iff`; the assembled
`quotient_case_pl` therefore returns the original hyperplane, not a new representative. -/
theorem hyperplane_fiber_second_anchor_transport {n k : ℕ}
    (hk : 3 ≤ k) (b : LinFlat K V 1)
    (π : LinFlat K V (n - 1))
    (hbπ : b.carrier ≤ π.carrier)
    (f : LinFlat K V k → ℝ)
    (hfbQ : quotientFiber (by omega) b f =
      hyperplaneIndicator
        (LinFlat.aboveToQuotient b (⟨π, hbπ⟩ : LinFlat.Above b (n - 1)))) :
    ∀ H : LinFlat.Above b k, f H.1 = hyperplaneIndicator π H.1 := by
  let πA : LinFlat.Above b (n - 1) := ⟨π, hbπ⟩
  let πQ : LinFlat K (V ⧸ b.carrier) ((n - 1) - 1) :=
    LinFlat.aboveToQuotient b πA
  intro H
  let Q := LinFlat.aboveToQuotient b H
  have hinc : Q.carrier ≤ πQ.carrier ↔ H.1.carrier ≤ π.carrier := by
    exact aboveToQuotient_le_iff b H πA
  have hQeval : quotientFiber (by omega) b f Q = f H.1 := by
    dsimp [quotientFiber]
    rw [LinFlat.aboveToQuotient_left_inverse (by omega) b H]
  calc
    f H.1 = quotientFiber (by omega) b f Q := hQeval.symm
    _ = hyperplaneIndicator πQ Q := by
      rw [hfbQ]
    _ = hyperplaneIndicator π H.1 := by
      simp [hyperplaneIndicator, hinc]

/-- The positive mixed case of the hyperplane quotient case (Lemma 4.6) is impossible. -/

theorem not_pointOrHyperplaneIndicator_quotient_case_pl {n k : ℕ}
    (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hfp : f = pointOrHyperplaneIndicator p π) : False := by
  have hkn : k < n := by omega
  have hks : k < n - 1 := by omega
  by_cases hEq : π.carrier = π₀.carrier
  · have hpπ₀ : ¬p.carrier ≤ π₀.carrier := by
      intro hpπ₀
      apply hpπ
      simpa [hEq] using hpπ₀
    have hpne : p ≠ a := by
      intro hpa
      apply hpπ₀
      rw [hpa]
      exact haπ₀
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ p.carrier
      finrank_eq := by
        have hinter : a.carrier ⊓ p.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hpne
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
        rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
        omega
    }
    let Top : LinFlat K V (k + (n - k)) := {
      carrier := ⊤
      finrank_eq := by rw [finrank_top, hV]; omega
    }
    obtain ⟨C, hUC, _⟩ := exists_flat_between_of_le U Top le_top (by omega)
    have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
    have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
    have hnotCπ₀ : ¬C.carrier ≤ π₀.carrier := by
      intro hCπ₀
      exact hpπ₀ (le_trans hpC hCπ₀)
    have hzero : f C = 0 := by
      rw [hfiber C haC]
      simp [hnotCπ₀]
    have hone : f C = 1 := by
      calc
        f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
        _ = 1 := by simp [pointOrHyperplaneIndicator, hpC]
    linarith
  · by_cases hpπ₀ : p.carrier ≤ π₀.carrier
    · by_cases hpa : p = a
      · subst p
        have hqout : ∃ q : V, q ∉ π₀.carrier := by
          by_contra hnone
          have htop : π₀.carrier = ⊤ := by
            apply top_unique
            intro q hq
            by_contra hqπ₀
            exact hnone ⟨q, hqπ₀⟩
          have hdim := π₀.finrank_eq
          rw [htop, finrank_top, hV] at hdim
          omega
        rcases hqout with ⟨q, hqπ₀⟩
        have hqa : q ∉ a.carrier := by
          intro hqa
          exact hqπ₀ (haπ₀ hqa)
        obtain ⟨C, haC, hqC⟩ := exists_flat_superset_containing_vector hV a q hqa
          (by omega) (Nat.le_of_lt hkn)
        have hnotCπ₀ : ¬C.carrier ≤ π₀.carrier := by
          intro hCπ₀
          exact hqπ₀ (hCπ₀ hqC)
        have hzero : f C = 0 := by
          rw [hfiber C haC]
          simp [hnotCπ₀]
        have hone : f C = 1 := by
          calc
            f C = pointOrHyperplaneIndicator a π C := by rw [hfp]
            _ = 1 := by simp [pointOrHyperplaneIndicator, haC]
        linarith
      · by_cases haπ : a.carrier ≤ π.carrier
        · have hsup : π₀.carrier ⊔ π.carrier = ⊤ := by
            by_contra hsup
            have hdimlt := Submodule.finrank_lt hsup
            rw [hV] at hdimlt
            have hdimge : n - 1 ≤ Module.finrank K
                (π₀.carrier ⊔ π.carrier : Submodule K V) := by
              simpa [π₀.finrank_eq] using
                Submodule.finrank_mono (show π₀.carrier ≤ π₀.carrier ⊔ π.carrier from le_sup_left)
            have hdim : Module.finrank K
                (π₀.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by omega
            have hEq₀ : π₀.carrier = π₀.carrier ⊔ π.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq le_sup_left
              rw [π₀.finrank_eq, hdim]
            have hEqπ : π.carrier = π₀.carrier ⊔ π.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq le_sup_right
              rw [π.finrank_eq, hdim]
            apply hEq
            exact (hEq₀.trans hEqπ.symm).symm
          let I : Submodule K V := π₀.carrier ⊓ π.carrier
          have hIfin : Module.finrank K I = n - 2 := by
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq π₀.carrier π.carrier
            rw [hsup, finrank_top, hV, π₀.finrank_eq, π.finrank_eq] at hsum
            have hsum' : n + Module.finrank K
                (π₀.carrier ⊓ π.carrier : Submodule K V) = (n - 1) + (n - 1) := by
              simpa using hsum
            have hIfin' : Module.finrank K
                (π₀.carrier ⊓ π.carrier : Submodule K V) = n - 2 := by omega
            simpa [I] using hIfin'
          have haI : a.carrier ≤ I := le_inf haπ₀ haπ
          let PInt : LinFlat K V ((k - 1) + (n - k - 1)) := {
            carrier := I
            finrank_eq := by rw [hIfin]; omega
          }
          obtain ⟨L, hLa, hLI⟩ := exists_flat_between_of_le a PInt haI (by omega)
          have hLInt : L.carrier ≤ I := by simpa [PInt] using hLI
          have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ π.carrier := by
            by_contra hnone
            apply hpπ
            intro v hv
            by_contra hvπ
            exact hnone ⟨v, hv, hvπ⟩
          rcases hpaway with ⟨v, hvp, hvπ⟩
          have hpL : ¬p.carrier ≤ L.carrier := by
            intro hpL
            exact hvπ ((inf_le_right : I ≤ π.carrier) (hLInt (hpL hvp)))
          have hInf : (L.carrier ⊓ p.carrier : Submodule K V) = ⊥ := by
            have hle : (L.carrier ⊓ p.carrier : Submodule K V) ≤ p.carrier := inf_le_right
            have hdimle : Module.finrank K (L.carrier ⊓ p.carrier : Submodule K V) ≤ 1 := by
              simpa [p.finrank_eq] using Submodule.finrank_mono hle
            rcases Nat.eq_zero_or_pos
                (Module.finrank K (L.carrier ⊓ p.carrier : Submodule K V)) with hzero | hpos
            · exact Submodule.finrank_eq_zero.mp hzero
            · have hone : Module.finrank K (L.carrier ⊓ p.carrier : Submodule K V) = 1 := by
                omega
              have hEqInf : L.carrier ⊓ p.carrier = p.carrier := by
                apply Submodule.eq_of_le_of_finrank_eq hle
                simpa [p.finrank_eq] using hone
              have hpL' : p.carrier ≤ L.carrier := by
                rw [← hEqInf]
                exact inf_le_left
              exact False.elim (hpL hpL')
          let A : LinFlat K V k := {
            carrier := L.carrier ⊔ p.carrier
            finrank_eq := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.carrier p.carrier
              rw [hInf, finrank_bot, L.finrank_eq, p.finrank_eq] at hsum
              omega
          }
          have hIA : ¬I ≤ A.carrier := by
            intro hIA
            have hdim := Submodule.finrank_mono hIA
            rw [hIfin, A.finrank_eq] at hdim
            by_cases hnk3 : 3 ≤ n - k
            · omega
            · have hnk2 : n - k = 2 := by omega
              have hEqIA : I = A.carrier := by
                apply Submodule.eq_of_le_of_finrank_eq hIA
                have hdim' : n - 2 = k := by omega
                rw [hIfin, A.finrank_eq, hdim']
              apply hpπ
              have hpA : p.carrier ≤ A.carrier := le_sup_right
              have hpI : p.carrier ≤ I := by
                rw [hEqIA]
                exact hpA
              exact le_trans hpI inf_le_right
          have haway : ∃ u : V, u ∈ I ∧ u ∉ A.carrier := by
            by_contra hnone
            apply hIA
            intro u hu
            by_contra huA
            exact hnone ⟨u, hu, huA⟩
          rcases haway with ⟨u, huI, huA⟩
          let r : V := v + u
          have hrπ₀ : r ∈ π₀.carrier := by
            exact π₀.carrier.add_mem (hpπ₀ hvp)
              ((inf_le_left : I ≤ π₀.carrier) huI)
          have hrπ : r ∉ π.carrier := by
            intro hrπ
            apply hvπ
            have hsub : v = r - u := by
              change v = (v + u) - u
              abel
            rw [hsub]
            exact π.carrier.sub_mem hrπ ((inf_le_right : I ≤ π.carrier) huI)
          have hrA : r ∉ A.carrier := by
            intro hrA
            apply huA
            have hsub : u = r - v := by
              change u = (v + u) - v
              abel
            rw [hsub]
            exact A.carrier.sub_mem hrA ((le_sup_right : p.carrier ≤ A.carrier) hvp)
          have hrL : r ∉ L.carrier := by
            intro hrL
            exact hrπ ((inf_le_right : I ≤ π.carrier) (hLInt hrL))
          let C : LinFlat K V k := {
            carrier := L.carrier ⊔ Submodule.span K ({r} : Set V)
            finrank_eq := by
              rw [Submodule.finrank_sup_span_singleton hrL, L.finrank_eq]
              omega
          }
          have haC : a.carrier ≤ C.carrier := le_trans hLa le_sup_left
          have hrC : r ∈ C.carrier := by
            exact (show Submodule.span K ({r} : Set V) ≤ C.carrier from le_sup_right)
              (Submodule.subset_span (Set.mem_singleton r))
          have hCπ₀ : C.carrier ≤ π₀.carrier := by
            refine sup_le (le_trans hLInt inf_le_left) ?_
            exact (Submodule.span_singleton_le_iff_mem r π₀.carrier).2 hrπ₀
          have hpC : ¬p.carrier ≤ C.carrier := by
            intro hpC
            have hAC : A.carrier ≤ C.carrier := sup_le le_sup_left hpC
            have hEqAC : A.carrier = C.carrier := by
              apply Submodule.eq_of_le_of_finrank_eq hAC
              rw [A.finrank_eq, C.finrank_eq]
            exact hrA (by rw [hEqAC]; exact hrC)
          have hCπ : ¬C.carrier ≤ π.carrier := by
            intro hCπ
            exact hrπ (hCπ hrC)
          have hzero : f C = 1 := by
            rw [hfiber C haC]
            simp [hCπ₀]
          have hone : f C = 0 := by
            calc
              f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
              _ = 0 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
          linarith
        · have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ a.carrier := by
            by_contra hnone
            apply hpa
            apply LinFlat.ext
            apply Submodule.eq_of_le_of_finrank_eq
            · intro v hv
              by_contra hva
              exact hnone ⟨v, hv, hva⟩
            · rw [p.finrank_eq, a.finrank_eq]
          rcases hpaway with ⟨v, hvp, hva⟩
          obtain ⟨C, haC, hCπ₀, hvC⟩ := exists_flat_between_avoiding_vector π₀ a haπ₀ v
            (hpπ₀ hvp) hva (by omega) hks
          have hpC : ¬p.carrier ≤ C.carrier := by
            intro hpC
            exact hvC (hpC hvp)
          have hCπ : ¬C.carrier ≤ π.carrier := by
            intro hCπ
            exact haπ (le_trans haC hCπ)
          have hzero : f C = 1 := by
            rw [hfiber C haC]
            simp [hCπ₀]
          have hone : f C = 0 := by
            calc
              f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
              _ = 0 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
          linarith
    · by_cases haπ : a.carrier ≤ π.carrier
      · have hqaway : ∃ q : V, q ∈ π₀.carrier ∧ q ∉ π.carrier := by
          by_contra hnone
          have hle : π₀.carrier ≤ π.carrier := by
            intro q hq
            by_contra hqπ
            exact hnone ⟨q, hq, hqπ⟩
          have hEq₀ : π₀.carrier = π.carrier := by
            apply Submodule.eq_of_le_of_finrank_eq hle
            rw [π₀.finrank_eq, π.finrank_eq]
          exact hEq hEq₀.symm
        rcases hqaway with ⟨q, hqπ₀, hqπ⟩
        have hqa : q ∉ a.carrier := by
          intro hqa
          exact hqπ (haπ hqa)
        let U : LinFlat K V 2 := {
          carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
          finrank_eq := by
            rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
        }
        have hUπ₀ : U.carrier ≤ π₀.carrier := by
          refine sup_le haπ₀ ?_
          exact (Submodule.span_singleton_le_iff_mem q π₀.carrier).2 hqπ₀
        let P₀ : LinFlat K V (k + (n - 1 - k)) := {
          carrier := π₀.carrier
          finrank_eq := by rw [π₀.finrank_eq]; omega
        }
        obtain ⟨C, hUC, hCP₀⟩ := exists_flat_between_of_le U P₀ hUπ₀ (by omega)
        have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
        have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
        have hqC : q ∈ C.carrier := by
          exact hUC ((le_sup_right : Submodule.span K ({q} : Set V) ≤ U.carrier)
            (Submodule.subset_span (Set.mem_singleton q)))
        have hCπ : ¬C.carrier ≤ π.carrier := by
          intro hCπ
          exact hqπ (hCπ hqC)
        have hpC : ¬p.carrier ≤ C.carrier := by
          intro hpC
          exact hpπ₀ (le_trans hpC hCπ₀)
        have hzero : f C = 1 := by
          rw [hfiber C haC]
          simp [hCπ₀]
        have hone : f C = 0 := by
          calc
            f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
        linarith
      · let P₀ : LinFlat K V (k + (n - 1 - k)) := {
          carrier := π₀.carrier
          finrank_eq := by rw [π₀.finrank_eq]; omega
        }
        obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
        have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
        have hCπ : ¬C.carrier ≤ π.carrier := by
          intro hCπ
          exact haπ (le_trans haC hCπ)
        have hpC : ¬p.carrier ≤ C.carrier := by
          intro hpC
          exact hpπ₀ (le_trans hpC hCπ₀)
        have hzero : f C = 1 := by
          rw [hfiber C haC]
          simp [hCπ₀]
        have hone : f C = 0 := by
          calc
            f C = pointOrHyperplaneIndicator p π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
        linarith

/-- The complemented mixed case of Lemma 4.6 is impossible. -/
theorem not_mixedNeg_quotient_case_pl {n k : ℕ}
    (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier then 1 else 0)
    (p : LinFlat K V 1) (π : LinFlat K V (n - 1))
    (hpπ : ¬p.carrier ≤ π.carrier)
    (hfp : f = fun S => 1 - pointOrHyperplaneIndicator p π S) : False := by
  have hkn : k < n := by omega
  by_cases haπ : a.carrier ≤ π.carrier
  · by_cases hEq : π.carrier = π₀.carrier
    · let P₀ : LinFlat K V (k + (n - 1 - k)) := {
        carrier := π₀.carrier
        finrank_eq := by rw [π₀.finrank_eq]; omega
      }
      obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
      have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
      have hCπ : C.carrier ≤ π.carrier := by simpa [hEq] using hCπ₀
      have hone : f C = 1 := by
        rw [hfiber C haC]
        simp [hCπ₀]
      have hzero : f C = 0 := by
        calc
          f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
          _ = 0 := by simp [pointOrHyperplaneIndicator, hCπ]
      linarith
    · have hsup : π₀.carrier ⊔ π.carrier = ⊤ := by
        by_contra hsup
        have hdimlt := Submodule.finrank_lt hsup
        rw [hV] at hdimlt
        have hdimge : n - 1 ≤ Module.finrank K
            (π₀.carrier ⊔ π.carrier : Submodule K V) := by
          simpa [π₀.finrank_eq] using
            Submodule.finrank_mono (show π₀.carrier ≤ π₀.carrier ⊔ π.carrier from le_sup_left)
        have hdim : Module.finrank K
            (π₀.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by omega
        have hEq₀ : π₀.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_left
          rw [π₀.finrank_eq, hdim]
        have hEqπ : π.carrier = π₀.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_right
          rw [π.finrank_eq, hdim]
        apply hEq
        exact (hEq₀.trans hEqπ.symm).symm
      let I : Submodule K V := π₀.carrier ⊓ π.carrier
      have hIfin : Module.finrank K I = n - 2 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq π₀.carrier π.carrier
        rw [hsup, finrank_top, hV, π₀.finrank_eq, π.finrank_eq] at hsum
        have hsum' : n + Module.finrank K
            (π₀.carrier ⊓ π.carrier : Submodule K V) = (n - 1) + (n - 1) := by
          simpa using hsum
        have hIfin' : Module.finrank K
            (π₀.carrier ⊓ π.carrier : Submodule K V) = n - 2 := by omega
        simpa [I] using hIfin'
      have haI : a.carrier ≤ I := le_inf haπ₀ haπ
      let PInt : LinFlat K V (k + (n - 2 - k)) := {
        carrier := I
        finrank_eq := by rw [hIfin]; omega
      }
      obtain ⟨C, haC, hCInt⟩ := exists_flat_between_of_le a PInt haI (by omega)
      have hCInt' : C.carrier ≤ I := by simpa [PInt] using hCInt
      have hCπ₀ : C.carrier ≤ π₀.carrier := le_trans hCInt' inf_le_left
      have hCπ : C.carrier ≤ π.carrier := le_trans hCInt' inf_le_right
      have hone : f C = 1 := by
        rw [hfiber C haC]
        simp [hCπ₀]
      have hzero : f C = 0 := by
        calc
          f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
          _ = 0 := by simp [pointOrHyperplaneIndicator, hCπ]
      linarith
  · by_cases hpπ₀ : p.carrier ≤ π₀.carrier
    · by_cases hpa : p = a
      · subst p
        let P₀ : LinFlat K V (k + (n - 1 - k)) := {
          carrier := π₀.carrier
          finrank_eq := by rw [π₀.finrank_eq]; omega
        }
        obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
        have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
        have hCπ : ¬C.carrier ≤ π.carrier := by
          intro hCπ
          exact haπ (le_trans haC hCπ)
        have hone : f C = 1 := by
          rw [hfiber C haC]
          simp [hCπ₀]
        have hzero : f C = 0 := by
          calc
            f C = 1 - pointOrHyperplaneIndicator a π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, haC]
        linarith
      · let U : LinFlat K V 2 := {
          carrier := a.carrier ⊔ p.carrier
          finrank_eq := by
            have hinter : a.carrier ⊓ p.carrier = ⊥ := by
              rw [inf_comm]
              exact pointCarrier_inf_eq_bot_of_ne hpa
            have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
            rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
            omega
        }
        have hUπ₀ : U.carrier ≤ π₀.carrier := sup_le haπ₀ hpπ₀
        let P₀ : LinFlat K V (k + (n - 1 - k)) := {
          carrier := π₀.carrier
          finrank_eq := by rw [π₀.finrank_eq]; omega
        }
        obtain ⟨C, hUC, hCP₀⟩ := exists_flat_between_of_le U P₀ hUπ₀ (by omega)
        have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
        have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
        have hpC : p.carrier ≤ C.carrier := le_trans le_sup_right hUC
        have hCπ : ¬C.carrier ≤ π.carrier := by
          intro hCπ
          exact haπ (le_trans haC hCπ)
        have hone : f C = 1 := by
          rw [hfiber C haC]
          simp [hCπ₀]
        have hzero : f C = 0 := by
          calc
            f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
            _ = 0 := by simp [pointOrHyperplaneIndicator, hpC]
        linarith
    · have hpne : p ≠ a := by
        intro hpa
        apply hpπ₀
        rw [hpa]
        exact haπ₀
      let A : LinFlat K V 2 := {
        carrier := a.carrier ⊔ p.carrier
        finrank_eq := by
          have hinter : a.carrier ⊓ p.carrier = ⊥ := by
            rw [inf_comm]
            exact pointCarrier_inf_eq_bot_of_ne hpne
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
          rw [hinter, finrank_bot, a.finrank_eq, p.finrank_eq] at hsum
          omega
      }
      have hAπ₀ : ¬A.carrier ≤ π₀.carrier := by
        intro hAπ₀
        exact hpπ₀ (le_trans (le_sup_right : p.carrier ≤ A.carrier) hAπ₀)
      have hπ₀A : ¬π₀.carrier ≤ A.carrier := by
        intro hπ₀A
        have hdim := Submodule.finrank_mono hπ₀A
        rw [π₀.finrank_eq, A.finrank_eq] at hdim
        omega
      have haway : ∃ v : V, v ∈ π₀.carrier ∧ v ∉ A.carrier := by
        by_contra hnone
        apply hπ₀A
        intro v hv
        by_contra hvA
        exact hnone ⟨v, hv, hvA⟩
      have hpaway : ∃ u : V, u ∈ p.carrier ∧ u ∉ π₀.carrier := by
        by_contra hnone
        apply hpπ₀
        intro u hu
        by_contra huπ₀
        exact hnone ⟨u, hu, huπ₀⟩
      rcases haway with ⟨v, hvAπ₀, hvA⟩
      rcases hpaway with ⟨u, hup, huπ₀⟩
      let q : V := u + v
      have hqπ₀ : q ∉ π₀.carrier := by
        intro hqπ₀
        apply huπ₀
        have hsub : u = q - v := by
          change u = (u + v) - v
          abel
        rw [hsub]
        exact π₀.carrier.sub_mem hqπ₀ hvAπ₀
      have hqA : q ∉ A.carrier := by
        intro hqA
        apply hvA
        have hsub : v = q - u := by
          change v = (u + v) - u
          abel
        rw [hsub]
        exact A.carrier.sub_mem hqA ((le_sup_right : p.carrier ≤ A.carrier) hup)
      have hqa : q ∉ a.carrier := by
        intro hqa
        exact hqA ((le_sup_left : a.carrier ≤ A.carrier) hqa)
      have hu0 : u ≠ 0 := by
        intro hu0
        apply huπ₀
        rw [hu0]
        exact π₀.carrier.zero_mem
      let U : LinFlat K V 2 := {
        carrier := a.carrier ⊔ Submodule.span K ({q} : Set V)
        finrank_eq := by
          rw [Submodule.finrank_sup_span_singleton hqa, a.finrank_eq]
      }
      have hqU : q ∈ U.carrier := by
        exact (show Submodule.span K ({q} : Set V) ≤ U.carrier from le_sup_right)
          (Submodule.subset_span (Set.mem_singleton q))
      have hpU : ¬p.carrier ≤ U.carrier := by
        intro hpU
        have hAU : A.carrier ≤ U.carrier := sup_le le_sup_left hpU
        have hEqAU : A.carrier = U.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq hAU
          rw [A.finrank_eq, U.finrank_eq]
        exact hqA (by rw [hEqAU]; exact hqU)
      have hEqpu : p.carrier = Submodule.span K ({u} : Set V) := by
        have hEq : Submodule.span K ({u} : Set V) = p.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem u p.carrier).2 hup)
          rw [finrank_span_singleton hu0, p.finrank_eq]
        exact hEq.symm
      have huU : u ∉ U.carrier := by
        intro huU
        apply hpU
        rw [hEqpu]
        exact (Submodule.span_singleton_le_iff_mem u U.carrier).2 huU
      let Top : LinFlat K V (k + (n - k)) := {
        carrier := ⊤
        finrank_eq := by rw [finrank_top, hV]; omega
      }
      have hUTop : U.carrier ≤ Top.carrier := by simp [Top]
      have huTop : u ∈ Top.carrier := by simp [Top]
      obtain ⟨C, hUC, _hCTop, huC⟩ :=
        exists_flat_between_avoiding_vector (r := 2) (k := k) (s := k + (n - k))
          Top U hUTop u huTop huU hk (by omega)
      have haC : a.carrier ≤ C.carrier := le_trans le_sup_left hUC
      have hqC : q ∈ C.carrier := hUC hqU
      have hpC : ¬p.carrier ≤ C.carrier := by
        intro hpC
        exact huC (hpC hup)
      have hnotCπ₀ : ¬C.carrier ≤ π₀.carrier := by
        intro hCπ₀
        exact hqπ₀ (hCπ₀ hqC)
      have hCπ : ¬C.carrier ≤ π.carrier := by
        intro hCπ
        exact haπ (le_trans haC hCπ)
      have hone : f C = 0 := by
        rw [hfiber C haC]
        simp [hnotCπ₀]
      have hzero : f C = 1 := by
        calc
          f C = 1 - pointOrHyperplaneIndicator p π C := by rw [hfp]
          _ = 1 := by simp [pointOrHyperplaneIndicator, hpC, hCπ]
      linarith

/-- **Lemma 4.6 of Filmus–Ihringer** (the hyperplane case). Let `a` be a point of the hyperplane
`π₀`. If a trivial `f` satisfies `f K = 1 ↔ K ≤ π₀` on the `k`-flats `K` through `a`, then
`f = π₀^+`. -/

theorem quotient_case_pl {n k : ℕ} (hV : Module.finrank K V = n)
    (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (π₀ : LinFlat K V (n - 1)) (a : LinFlat K V 1) (haπ₀ : a.carrier ≤ π₀.carrier)
    (f : LinFlat K V k → ℝ)
    (hfiber : ∀ K : LinFlat K V k, a.carrier ≤ K.carrier →
      f K = if K.carrier ≤ π₀.carrier then 1 else 0)
    (htriv : IsTrivial hV f) :
    f = hyperplaneIndicator π₀ := by
  have hkn : k < n := by omega
  have hπ₀top : π₀.carrier ≠ (⊤ : Submodule K V) := by
    intro htop
    have hdim : Module.finrank K π₀.carrier = Module.finrank K (⊤ : Submodule K V) :=
      congrArg (fun W : Submodule K V => Module.finrank K W) htop
    rw [π₀.finrank_eq, finrank_top, hV] at hdim
    omega
  have hqout : ∃ q : V, q ∉ π₀.carrier := by
    by_contra hnone
    apply hπ₀top
    apply top_unique
    intro q hq
    by_contra hqπ₀
    exact hnone ⟨q, hqπ₀⟩
  have hOne : ∃ C : LinFlat K V k, a.carrier ≤ C.carrier ∧ f C = 1 := by
    let P₀ : LinFlat K V (k + (n - 1 - k)) := {
      carrier := π₀.carrier
      finrank_eq := by rw [π₀.finrank_eq]; omega
    }
    obtain ⟨C, haC, hCP₀⟩ := exists_flat_between_of_le a P₀ haπ₀ (by omega)
    have hCπ₀ : C.carrier ≤ π₀.carrier := by simpa [P₀] using hCP₀
    refine ⟨C, haC, ?_⟩
    rw [hfiber C haC]
    simp [hCπ₀]
  have hZero : ∃ C : LinFlat K V k, a.carrier ≤ C.carrier ∧ f C = 0 := by
    rcases hqout with ⟨q, hqπ₀⟩
    have hqa : q ∉ a.carrier := by
      intro hqa
      exact hqπ₀ (haπ₀ hqa)
    obtain ⟨C, haC, hqC⟩ :=
      exists_flat_superset_containing_vector hV a q hqa hk (Nat.le_of_lt hkn)
    have hnotCπ₀ : ¬C.carrier ≤ π₀.carrier := by
      intro hCπ₀
      exact hqπ₀ (hCπ₀ hqC)
    refine ⟨C, haC, ?_⟩
    rw [hfiber C haC]
    simp [hnotCπ₀]
  rcases htriv with h1 | h0 | ⟨p, hp | hp⟩ | ⟨π, hπ | hπ⟩ |
    ⟨p, π, hpπ, hmix | hmix⟩
  · rcases hZero with ⟨C, _, hC⟩
    rw [h1] at hC
    norm_num at hC
  · rcases hOne with ⟨C, _, hC⟩
    rw [h0] at hC
    norm_num at hC
  · exfalso
    exact not_pointIndicator_quotient_case_pl hV hk hnk π₀ a haπ₀ f hfiber p hp
  · exfalso
    exact not_pointNeg_quotient_case_pl hV hk hnk π₀ a haπ₀ f hfiber p hp
  · have hEq := hyperplaneIndicator_quotient_case_pl_pos hV hk hnk π₀ a haπ₀ f hfiber π hπ
    funext S
    rw [hπ]
    simp [hyperplaneIndicator, hEq]
  · exfalso
    exact not_hyperplaneNeg_quotient_case_pl hV hk hnk π₀ a haπ₀ f hfiber π hπ
  · exfalso
    exact not_pointOrHyperplaneIndicator_quotient_case_pl hV hk hnk π₀ a haπ₀ f hfiber p π hpπ hmix
  · exfalso
    exact not_mixedNeg_quotient_case_pl hV hk hnk π₀ a haπ₀ f hfiber p π hpπ hmix

/-- Full second-anchor hyperplane transport: classify the quotient fiber with
`quotient_case_pl`, then apply `hyperplane_fiber_second_anchor_transport`. -/
theorem hyperplane_fiber_second_anchor_quotient {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (a b : LinFlat K V 1) (hab : a ≠ b)
    (π : LinFlat K V (n - 1)) (haπ : a.carrier ≤ π.carrier)
    (hbπ : b.carrier ≤ π.carrier)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = hyperplaneIndicator π H.1)
    (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1)
    (htriv : IsTrivial hVb (quotientFiber (by omega) b f)) :
    ∀ H : LinFlat.Above b k, f H.1 = hyperplaneIndicator π H.1 := by
  have hkq : 2 ≤ k - 1 := by omega
  have hnkq : 2 ≤ (n - 1) - (k - 1) := by omega
  let aQ : LinFlat K (V ⧸ b.carrier) 1 := quotientPoint b ⟨a, hab⟩
  let πA : LinFlat.Above b (n - 1) := ⟨π, hbπ⟩
  let πQ : LinFlat K (V ⧸ b.carrier) ((n - 1) - 1) :=
    LinFlat.aboveToQuotient b πA
  have haQπQ : aQ.carrier ≤ πQ.carrier := by
    exact (quotientPoint_incidence b ⟨a, hab⟩ πA).mp haπ
  have hfiberQ : ∀ Q : LinFlat K (V ⧸ b.carrier) (k - 1),
      aQ.carrier ≤ Q.carrier →
      quotientFiber (by omega) b f Q = if Q.carrier ≤ πQ.carrier then 1 else 0 := by
    intro Q hQ
    let H : LinFlat.Above b k := LinFlat.quotientToAbove (by omega) b Q
    have hright : LinFlat.aboveToQuotient b H = Q := by
      exact LinFlat.aboveToQuotient_right_inverse (by omega) b Q
    have haQH : aQ.carrier ≤ (LinFlat.aboveToQuotient b H).carrier := by
      rw [hright]
      exact hQ
    have haH : a.carrier ≤ H.1.carrier :=
      (quotientPoint_incidence b ⟨a, hab⟩ H).mpr haQH
    have hinc : Q.carrier ≤ πQ.carrier ↔ H.1.carrier ≤ π.carrier := by
      rw [← hright]
      exact aboveToQuotient_le_iff b H πA
    have hQeval : quotientFiber (by omega) b f Q = f H.1 := by
      rfl
    rw [hQeval, hfa ⟨H.1, haH⟩]
    by_cases hπH : H.1.carrier ≤ π.carrier
    · simp [hyperplaneIndicator, hπH, hinc.mpr hπH]
    · have hπQ : ¬Q.carrier ≤ πQ.carrier := fun h => hπH (hinc.mp h)
      simp [hyperplaneIndicator, hπH, hπQ]
  have hfbQ : quotientFiber (by omega) b f = hyperplaneIndicator πQ := by
    exact quotient_case_pl hVb hkq hnkq πQ aQ haQπQ
      (quotientFiber (by omega) b f) hfiberQ htriv
  have hfbQ' : quotientFiber (by omega) b f =
      hyperplaneIndicator
        (LinFlat.aboveToQuotient b (⟨π, hbπ⟩ : LinFlat.Above b (n - 1))) := by
    simpa [πA, πQ] using hfbQ
  exact hyperplane_fiber_second_anchor_transport hk b π hbπ f hfbQ'

/-- Hyperplane hull (compare Lemma 4.14).  Once every quotient fiber is trivial, a positive
hyperplane fiber through one point propagates to every point of that hyperplane; every `k`-flat
has a point in its intersection with the hyperplane, so the ambient function is the same
hyperplane indicator. -/
theorem hyperplane_hull_of_trivial_fibers {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (π : LinFlat K V (n - 1)) (f : LinFlat K V k → ℝ)
    (htriv : ∀ (b : LinFlat K V 1)
      (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
      IsTrivial hVb (quotientFiber (by omega) b f))
    (a : LinFlat K V 1) (haπ : a.carrier ≤ π.carrier)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = hyperplaneIndicator π H.1) :
    f = hyperplaneIndicator π := by
  have exists_anchor : ∀ S : LinFlat K V k,
      ∃ b : LinFlat K V 1, b.carrier ≤ S.carrier ∧ b.carrier ≤ π.carrier := by
    intro S
    by_cases hSπ : S.carrier ≤ π.carrier
    · have hSne : S.carrier ≠ ⊥ := by
        intro hSbot
        have hdim := S.finrank_eq
        rw [hSbot, finrank_bot] at hdim
        omega
      have hv : ∃ v : V, v ∈ S.carrier ∧ v ≠ 0 := by
        by_contra hnone
        apply hSne
        apply le_antisymm
        · intro v hvS
          by_contra hv0
          exact hnone ⟨v, hvS, hv0⟩
        · exact bot_le
      rcases hv with ⟨v, hvS, hv0⟩
      let b : LinFlat K V 1 := {
        carrier := Submodule.span K ({v} : Set V)
        finrank_eq := by rw [finrank_span_singleton hv0]
      }
      refine ⟨b, ?_, ?_⟩
      · exact (Submodule.span_singleton_le_iff_mem v S.carrier).2 hvS
      · exact le_trans ((Submodule.span_singleton_le_iff_mem v S.carrier).2 hvS) hSπ
    · have hsup : S.carrier ⊔ π.carrier = ⊤ := by
        by_contra hsup
        have hdimlt := Submodule.finrank_lt hsup
        rw [hV] at hdimlt
        have hdimge : n - 1 ≤ Module.finrank K
            (S.carrier ⊔ π.carrier : Submodule K V) := by
          simpa [π.finrank_eq] using
            Submodule.finrank_mono (show π.carrier ≤ S.carrier ⊔ π.carrier from le_sup_right)
        have hdim : Module.finrank K
            (S.carrier ⊔ π.carrier : Submodule K V) = n - 1 := by omega
        have hEq : π.carrier = S.carrier ⊔ π.carrier := by
          apply Submodule.eq_of_le_of_finrank_eq le_sup_right
          rw [π.finrank_eq, hdim]
        apply hSπ
        calc
          S.carrier ≤ S.carrier ⊔ π.carrier := le_sup_left
          _ = π.carrier := hEq.symm
      let I : Submodule K V := S.carrier ⊓ π.carrier
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S.carrier π.carrier
      rw [hsup, finrank_top, hV, S.finrank_eq, π.finrank_eq] at hsum
      have hIfin : Module.finrank K I = k - 1 := by
        have hsum' : n + Module.finrank K I = k + (n - 1) := by
          simpa [I] using hsum
        omega
      have hIne : I ≠ ⊥ := by
        intro hIbot
        have hdim := hIfin
        rw [hIbot, finrank_bot] at hdim
        omega
      have hv : ∃ v : V, v ∈ I ∧ v ≠ 0 := by
        by_contra hnone
        apply hIne
        apply le_antisymm
        · intro v hvI
          by_contra hv0
          exact hnone ⟨v, hvI, hv0⟩
        · exact bot_le
      rcases hv with ⟨v, hvI, hv0⟩
      let b : LinFlat K V 1 := {
        carrier := Submodule.span K ({v} : Set V)
        finrank_eq := by rw [finrank_span_singleton hv0]
      }
      refine ⟨b, ?_, ?_⟩
      · exact (Submodule.span_singleton_le_iff_mem v S.carrier).2
          ((inf_le_left : I ≤ S.carrier) hvI)
      · exact (Submodule.span_singleton_le_iff_mem v π.carrier).2
          ((inf_le_right : I ≤ π.carrier) hvI)
  funext S
  obtain ⟨b, hbS, hbπ⟩ := exists_anchor S
  have hVb : Module.finrank K (V ⧸ b.carrier) = n - 1 := by
    simpa [hV, b.finrank_eq] using (LinFlat.finrank_quotient b)
  have hfb : ∀ H : LinFlat.Above b k, f H.1 = hyperplaneIndicator π H.1 := by
    by_cases hba : b = a
    · subst b
      exact hfa
    · have hab' : a ≠ b := fun h => hba h.symm
      exact hyperplane_fiber_second_anchor_quotient hV hk hnk a b hab' π haπ hbπ f hfa
        hVb (htriv b hVb)
  exact hfb ⟨S, hbS⟩

/-- Point hull for a second anchor (compare Corollary 4.11).  Suppose every quotient fiber of
`f` is trivial, the fiber through `a` is `p^+`, and no anchor carries a positive mixed fiber with
its anchor in the mixed hyperplane. Then the nested point quotient case makes the fiber through
every anchor `b` outside `⟨a,p⟩` a point fiber `q^+` with `q ∈ ⟨a,b,p⟩`, and
`point_fiber_overlap_span` records the projective span in which its representative must lie. -/
theorem point_hull_second_anchor_of_no_mixed {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (a p : LinFlat K V 1) (hpa : p ≠ a)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = pointIndicator p H.1)
    (htriv : ∀ (b : LinFlat K V 1)
      (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
      IsTrivial hVb (quotientFiber (by omega) b f))
    (hno : ∀ (b q : LinFlat K V 1) (π : LinFlat K V (n - 1)),
      b.carrier ≤ π.carrier →
      ¬q.carrier ≤ π.carrier →
      ¬ (∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator q π H.1)) :
    ∀ b : LinFlat K V 1, ¬b.carrier ≤ a.carrier ⊔ p.carrier →
      ∃ q : LinFlat K V 1,
        q.carrier ≤ a.carrier ⊔ b.carrier ⊔ p.carrier ∧
        ∀ H : LinFlat.Above b k, f H.1 = pointIndicator q H.1 := by
  intro b hbA
  have hab : a ≠ b := by
    intro hab
    apply hbA
    rw [hab]
    exact le_sup_left
  have hVb : Module.finrank K (V ⧸ b.carrier) = n - 1 := by
    simpa [hV, b.finrank_eq] using (LinFlat.finrank_quotient b)
  rcases point_fiber_second_anchor_quotient hV hk hnk a b p hab hpa hbA f hfa
      hVb (htriv b hVb) with hpoint | hmix
  · rcases hpoint with ⟨q, hq⟩
    have hkn : k < n := by omega
    have hspan := point_fiber_overlap_span hV hk hkn a b p q hab f hfa hq
    exact ⟨q, hspan, hq⟩
  · rcases hmix with ⟨q, π, hbπ, hqπ, hq⟩
    exact (hno b q π hbπ hqπ hq).elim

theorem point_hull_second_anchor_in_span {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (a p b : LinFlat K V 1) (hpa : p ≠ a)
    (hbA : ¬b.carrier ≤ a.carrier ⊔ p.carrier)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = pointIndicator p H.1)
    (htriv : ∀ (b : LinFlat K V 1)
      (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
      IsTrivial hVb (quotientFiber (by omega) b f))
    (hno : ∀ (b q : LinFlat K V 1) (π : LinFlat K V (n - 1)),
      b.carrier ≤ π.carrier →
      ¬q.carrier ≤ π.carrier →
      ¬ (∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator q π H.1)) :
    ∃ q : LinFlat K V 1, q.carrier ≤ a.carrier ⊔ p.carrier ∧
      ∀ H : LinFlat.Above b k, f H.1 = pointIndicator q H.1 := by
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ p.carrier
    finrank_eq := by
      have hInf : a.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hpa
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
      rw [hInf, finrank_bot, a.finrank_eq, p.finrank_eq] at hdim
      omega
  }
  obtain ⟨q, hqspan, hqb⟩ :=
    point_hull_second_anchor_of_no_mixed hV hk hnk a p hpa f hfa htriv hno b hbA
  have hqspan' : q.carrier ≤ A.carrier ⊔ b.carrier := by
    exact le_trans hqspan (by
      dsimp [A]
      simp [sup_comm, sup_left_comm])
  have hqbne : q ≠ b := by
    intro hqbne
    have hab : a ≠ b := by
      intro hab
      apply hbA
      rw [hab]
      exact le_sup_left
    let U : LinFlat K V 2 := {
      carrier := a.carrier ⊔ b.carrier
      finrank_eq := by
        have hInf : a.carrier ⊓ b.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hab.symm
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq a.carrier b.carrier
        rw [hInf, finrank_bot, a.finrank_eq, b.finrank_eq] at hdim
        omega
    }
    have hpU : ¬p.carrier ≤ U.carrier := by
      intro hpU
      have hAU : A.carrier ≤ U.carrier := by
        dsimp [A, U]
        exact sup_le le_sup_left hpU
      have hEq : A.carrier = U.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hAU
        rw [A.finrank_eq, U.finrank_eq]
      apply hbA
      have hbU : b.carrier ≤ U.carrier := by
        dsimp [U]
        exact le_sup_right
      have hbA' : b.carrier ≤ A.carrier := by
        rw [hEq]
        exact hbU
      simpa [A] using hbA'
    have hpaway : ∃ v : V, v ∈ p.carrier ∧ v ∉ U.carrier := by
      by_contra hnone
      apply hpU
      intro v hv
      by_contra hvU
      exact hnone ⟨v, hv, hvU⟩
    rcases hpaway with ⟨vp, hvp, hvpU⟩
    obtain ⟨C, hUC, hvpC⟩ := exists_flat_superset_avoiding hV U vp hvpU
      (show 2 ≤ k by omega) (show k < n by omega)
    have haC : a.carrier ≤ C.carrier := le_trans (by dsimp [U]; exact le_sup_left) hUC
    have hbC : b.carrier ≤ C.carrier := le_trans (by dsimp [U]; exact le_sup_right) hUC
    have hpC : ¬p.carrier ≤ C.carrier := by
      intro hpC
      exact hvpC (hpC hvp)
    have hfaC : f C = 0 := by
      rw [hfa ⟨C, haC⟩]
      simp [pointIndicator, hpC]
    have hfbC : f C = 1 := by
      rw [hqb ⟨C, hbC⟩]
      rw [hqbne]
      simp [pointIndicator, hbC]
    linarith
  obtain ⟨r, hrA, hbr⟩ := point_representation_mod_anchor A.carrier b q hqspan' hqbne
  refine ⟨r, hrA, ?_⟩
  intro H
  calc
    f H.1 = pointIndicator q H.1 := hqb H
    _ = pointIndicator r H.1 := hbr H.1 H.2

/-- Point hull (compare Lemma 4.12): if every quotient fiber of `f` is trivial, the fiber
through `a` is `p^+`, and no anchor carries a positive mixed fiber with its anchor in the mixed
hyperplane, then `f = q^+` for a point `q` of `⟨a, p⟩`. -/
theorem point_hull_of_no_mixed {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (a p : LinFlat K V 1) (hpa : p ≠ a)
    (f : LinFlat K V k → ℝ)
    (hfa : ∀ H : LinFlat.Above a k, f H.1 = pointIndicator p H.1)
    (htriv : ∀ (b : LinFlat K V 1)
      (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
      IsTrivial hVb (quotientFiber (by omega) b f))
    (hno : ∀ (b q : LinFlat K V 1) (π : LinFlat K V (n - 1)),
      b.carrier ≤ π.carrier →
      ¬q.carrier ≤ π.carrier →
      ¬ (∀ H : LinFlat.Above b k,
        f H.1 = pointOrHyperplaneIndicator q π H.1)) :
    ∃ q : LinFlat K V 1, q.carrier ≤ a.carrier ⊔ p.carrier ∧
      f = pointIndicator q := by
  let A : LinFlat K V 2 := {
    carrier := a.carrier ⊔ p.carrier
    finrank_eq := by
      have hInf : a.carrier ⊓ p.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hpa
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq a.carrier p.carrier
      rw [hInf, finrank_bot, a.finrank_eq, p.finrank_eq] at hdim
      omega
  }
  have hvec0 : ∃ v : V, v ∉ A.carrier := by
    by_contra hnone
    have htop : A.carrier = (⊤ : Submodule K V) := by
      apply top_unique
      intro v hv
      by_contra hvA
      exact hnone ⟨v, hvA⟩
    have hdim := congrArg (fun W : Submodule K V => Module.finrank K W) htop
    rw [A.finrank_eq, finrank_top, hV] at hdim
    omega
  rcases hvec0 with ⟨v0, hv0A⟩
  have hv00 : v0 ≠ 0 := by
    intro hv
    apply hv0A
    rw [hv]
    exact A.carrier.zero_mem
  let b0 : LinFlat K V 1 := {
    carrier := Submodule.span K ({v0} : Set V)
    finrank_eq := by rw [finrank_span_singleton hv00]
  }
  have hb0A : ¬b0.carrier ≤ A.carrier := by
    intro hb0A
    exact hv0A (hb0A (Submodule.subset_span (Set.mem_singleton v0)))
  obtain ⟨q0, hq0A, hfb0⟩ := point_hull_second_anchor_in_span hV hk hnk a p b0
    hpa hb0A f hfa htriv hno
  have hq0b0 : q0 ≠ b0 := by
    intro h
    apply hb0A
    rw [← h]
    exact hq0A
  let B0 : LinFlat K V 2 := {
    carrier := b0.carrier ⊔ q0.carrier
    finrank_eq := by
      have hInf : b0.carrier ⊓ q0.carrier = ⊥ := by
        rw [inf_comm]
        exact pointCarrier_inf_eq_bot_of_ne hq0b0
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq b0.carrier q0.carrier
      rw [hInf, finrank_bot, b0.finrank_eq, q0.finrank_eq] at hdim
      omega
  }
  have hsup_finrank : ∀ U W : Submodule K V,
      Module.finrank K (U ⊔ W : Submodule K V) ≤ Module.finrank K U + Module.finrank K W := by
    intro U W
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    omega
  have hline_eq_of_flats : ∀ (X Y : LinFlat K V 2) (r s : LinFlat K V 1),
      r.carrier ≤ X.carrier → s.carrier ≤ X.carrier →
      r.carrier ≤ Y.carrier → s.carrier ≤ Y.carrier →
      X.carrier ≠ Y.carrier → r.carrier = s.carrier := by
    intro X Y r s hrX hsX hrY hsY hXY
    let I : Submodule K V := X.carrier ⊓ Y.carrier
    have hrI : r.carrier ≤ I := le_inf hrX hrY
    have hsI : s.carrier ≤ I := le_inf hsX hsY
    have hIle : Module.finrank K I ≤ 1 := by
      have hmono := Submodule.finrank_mono
        (show I ≤ X.carrier from inf_le_left)
      have hmono' : Module.finrank K I ≤ 2 := by
        simpa [I, X.finrank_eq] using hmono
      by_contra hne
      have hI2 : Module.finrank K I = 2 := by omega
      have hIX : I = X.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq inf_le_left
        rw [hI2, X.finrank_eq]
      have hXI : X.carrier = I := hIX.symm
      have hXYle : X.carrier ≤ Y.carrier := by
        rw [hXI]
        exact inf_le_right
      apply hXY
      apply Submodule.eq_of_le_of_finrank_eq hXYle
      rw [X.finrank_eq, Y.finrank_eq]
    have hIge : 1 ≤ Module.finrank K I := by
      have hmono := Submodule.finrank_mono hrI
      simpa [r.finrank_eq] using hmono
    have hIfin : Module.finrank K I = 1 := by omega
    have hrEq : r.carrier = I := by
      apply Submodule.eq_of_le_of_finrank_eq hrI
      rw [r.finrank_eq, hIfin]
    have hsEq : s.carrier = I := by
      apply Submodule.eq_of_le_of_finrank_eq hsI
      rw [s.finrank_eq, hIfin]
    exact hrEq.trans hsEq.symm
  have hfixed : ∀ (b : LinFlat K V 1), ¬b.carrier ≤ A.carrier →
      ∀ H : LinFlat.Above b k, f H.1 = pointIndicator q0 H.1 := by
    intro b hbA H
    obtain ⟨q, hqA, hfb⟩ := point_hull_second_anchor_in_span hV hk hnk a p b
      hpa hbA f hfa htriv hno
    have hqb : q ≠ b := by
      intro h
      apply hbA
      rw [← h]
      exact hqA
    let B : LinFlat K V 2 := {
      carrier := b.carrier ⊔ q.carrier
      finrank_eq := by
        have hInf : b.carrier ⊓ q.carrier = ⊥ := by
          rw [inf_comm]
          exact pointCarrier_inf_eq_bot_of_ne hqb
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq b.carrier q.carrier
        rw [hInf, finrank_bot, b.finrank_eq, q.finrank_eq] at hdim
        omega
    }
    let E : Submodule K V := A.carrier ⊔ b0.carrier ⊔ b.carrier
    have hEleft : A.carrier ⊔ b0.carrier ≤ E := by
      dsimp [E]
      exact le_sup_left
    have hEright : b.carrier ≤ E := by
      dsimp [E]
      exact le_sup_right
    have hb0E : b0.carrier ≤ E := le_trans le_sup_right hEleft
    have hbE : b.carrier ≤ E := hEright
    have hdimE : Module.finrank K E ≤ 4 := by
      dsimp [E]
      have h1 := hsup_finrank A.carrier b0.carrier
      have h2 := hsup_finrank (A.carrier ⊔ b0.carrier) b.carrier
      have hA : Module.finrank K A.carrier = 2 := A.finrank_eq
      have hb0 : Module.finrank K b0.carrier = 1 := b0.finrank_eq
      have hb : Module.finrank K b.carrier = 1 := b.finrank_eq
      omega
    have hπnotE : ¬(⊤ : Submodule K V) ≤ E := by
      intro htop
      have hdim := Submodule.finrank_mono htop
      rw [finrank_top, hV] at hdim
      omega
    have hvecC : ∃ v : V, v ∉ E := by
      by_contra hnone
      apply hπnotE
      intro v hv
      by_contra hvE
      exact hnone ⟨v, hvE⟩
    rcases hvecC with ⟨vC, hvCE⟩
    have hvC0 : vC ≠ 0 := by
      intro hv
      apply hvCE
      rw [hv]
      exact E.zero_mem
    let c : LinFlat K V 1 := {
      carrier := Submodule.span K ({vC} : Set V)
      finrank_eq := by rw [finrank_span_singleton hvC0]
    }
    have hcE : ¬c.carrier ≤ E := by
      intro hcE
      exact hvCE (hcE (Submodule.subset_span (Set.mem_singleton vC)))
    have hcA : ¬c.carrier ≤ A.carrier := by
      intro hcA
      apply hcE
      exact le_trans hcA (by dsimp [E]; exact le_trans le_sup_left le_sup_left)
    obtain ⟨r, hrA, hfc⟩ := point_hull_second_anchor_in_span hV hk hnk a p c
      hpa hcA f hfa htriv hno
    have hrc : r ≠ c := by
      intro h
      apply hcA
      rw [← h]
      exact hrA
    have hrB0raw := point_fiber_overlap_span hV hk (by omega) b0 c q0 r
      (by
        intro h
        apply hcE
        rw [← h]
        exact hb0E)
      f hfb0 hfc
    have hrBraw := point_fiber_overlap_span hV hk (by omega) b c q r
      (by
        intro h
        apply hcE
        rw [← h]
        exact hbE)
      f hfb hfc
    have hrB0 : r.carrier ≤ c.carrier ⊔ B0.carrier := by
      have hsup : (b0.carrier ⊔ c.carrier) ⊔ q0.carrier ≤
          c.carrier ⊔ B0.carrier := by
        apply sup_le
        · apply sup_le
          · exact le_trans (show b0.carrier ≤ B0.carrier by dsimp [B0]; exact le_sup_left)
              le_sup_right
          · exact le_sup_left
        · exact le_trans (show q0.carrier ≤ B0.carrier by dsimp [B0]; exact le_sup_right)
            le_sup_right
      exact le_trans hrB0raw hsup
    have hrB : r.carrier ≤ c.carrier ⊔ B.carrier := by
      have hsup : (b.carrier ⊔ c.carrier) ⊔ q.carrier ≤
          c.carrier ⊔ B.carrier := by
        apply sup_le
        · apply sup_le
          · exact le_trans (show b.carrier ≤ B.carrier by dsimp [B]; exact le_sup_left)
              le_sup_right
          · exact le_sup_left
        · exact le_trans (show q.carrier ≤ B.carrier by dsimp [B]; exact le_sup_right)
            le_sup_right
      exact le_trans hrBraw hsup
    have hAE : A.carrier ≤ E := le_trans le_sup_left hEleft
    have hB0E : B0.carrier ≤ E := by
      apply sup_le
      · exact hb0E
      · exact le_trans hq0A hAE
    have hBE : B.carrier ≤ E := by
      apply sup_le
      · exact hbE
      · exact le_trans hqA hAE
    have hA_B0 : A.carrier ⊔ B0.carrier ≤ E := by
      exact sup_le hAE hB0E
    have hA_B : A.carrier ⊔ B.carrier ≤ E := by
      exact sup_le hAE hBE
    have hrB0' : r.carrier ≤ B0.carrier :=
      strip_anchor_submodule A.carrier B0.carrier c r
        (fun h => hcE (le_trans h hA_B0)) hrA hrB0
    have hrB' : r.carrier ≤ B.carrier :=
      strip_anchor_submodule A.carrier B.carrier c r
        (fun h => hcE (le_trans h hA_B)) hrA hrB
    have hAB0 : A.carrier ≠ B0.carrier := by
      intro h
      apply hb0A
      have hb0B0 : b0.carrier ≤ B0.carrier := by dsimp [B0]; exact le_sup_left
      rw [h]
      exact hb0B0
    have hAB : A.carrier ≠ B.carrier := by
      intro h
      apply hbA
      have hbB : b.carrier ≤ B.carrier := by dsimp [B]; exact le_sup_left
      rw [h]
      exact hbB
    have hrq0 : r.carrier = q0.carrier :=
      hline_eq_of_flats A B0 r q0 hrA hq0A hrB0' (by dsimp [B0]; exact le_sup_right) hAB0
    have hrq : r.carrier = q.carrier :=
      hline_eq_of_flats A B r q hrA hqA hrB' (by dsimp [B]; exact le_sup_right) hAB
    have hqEq : q.carrier = q0.carrier := hrq.symm.trans hrq0
    calc
      f H.1 = pointIndicator q H.1 := hfb H
      _ = pointIndicator q0 H.1 := by
        change (if q.carrier ≤ H.1.carrier then (1 : ℝ) else 0) =
          (if q0.carrier ≤ H.1.carrier then 1 else 0)
        rw [hqEq]
  refine ⟨q0, hq0A, ?_⟩
  funext S
  have houtside : ∃ b : LinFlat K V 1, b.carrier ≤ S.carrier ∧
      ¬b.carrier ≤ A.carrier := by
    by_contra hnone
    have hSle : S.carrier ≤ A.carrier := by
      intro v hvS
      by_contra hvA
      have hv0 : v ≠ 0 := by
        intro hv
        apply hvA
        rw [hv]
        exact A.carrier.zero_mem
      let b : LinFlat K V 1 := {
        carrier := Submodule.span K ({v} : Set V)
        finrank_eq := by rw [finrank_span_singleton hv0]
      }
      have hbS : b.carrier ≤ S.carrier :=
        (Submodule.span_singleton_le_iff_mem v S.carrier).2 hvS
      have hbA : b.carrier ≤ A.carrier := by
        by_contra hbA
        exact hnone ⟨b, hbS, hbA⟩
      exact hvA (hbA (Submodule.subset_span (Set.mem_singleton v)))
    have hdim := Submodule.finrank_mono hSle
    rw [S.finrank_eq, A.finrank_eq] at hdim
    omega
  obtain ⟨b, hbS, hbA⟩ := houtside
  exact hfixed b hbA ⟨S, hbS⟩
omit [Fintype V] in
/-- Complementation preserves the Grassmann notion of a trivial function. -/
theorem isTrivial_complement {n k : ℕ} (hV : Module.finrank K V = n)
    {f : LinFlat K V k → ℝ} (hf : IsTrivial hV f) :
    IsTrivial hV (fun S => 1 - f S) := by
  rcases hf with hconst1 | hconst0 | hpoint | hhyperplane | hmixed
  · exact Or.inr (Or.inl (by simp [hconst1]))
  · exact Or.inl (by simp [hconst0])
  · rcases hpoint with ⟨p, hp | hp⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      refine ⟨p, Or.inr ?_⟩
      funext S
      rw [hp]
    · refine Or.inr (Or.inr (Or.inl ?_))
      refine ⟨p, Or.inl (by
        funext S
        rw [hp]
        ring)⟩
  · rcases hhyperplane with ⟨π, hπ | hπ⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      refine ⟨π, Or.inr (by
        funext S
        rw [hπ])⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      refine ⟨π, Or.inl (by
        funext S
        rw [hπ]
        ring)⟩
  · rcases hmixed with ⟨p, π, hpπ, hmix | hmix⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      refine ⟨p, π, hpπ, ?_⟩
      exact Or.inr (by
        funext S
        rw [hmix])
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      refine ⟨p, π, hpπ, ?_⟩
      exact Or.inl (by
        funext S
        rw [hmix]
        ring)

/-- One-dimensional flats are exactly projective points: the equivalence
`LinFlat K U 1 ≃ Projectivization K U`. It is used by the binary Fano-plane count and by the
transport to the `GrassmannDegreeOne` library (`ExternalQ2.pointEquiv`). -/
noncomputable def linFlatOneEquivProjective {U : Type*} [AddCommGroup U] [Module K U] :
    LinFlat K U 1 ≃ Projectivization K U where
  toFun S := Projectivization.mk'' S.carrier S.finrank_eq
  invFun P := {
    carrier := P.submodule
    finrank_eq := P.finrank_submodule
  }
  left_inv S := by
    apply LinFlat.ext
    simp
  right_inv P := by
    simp

/-- In a 3-dimensional space, the dual annihilator `S ↦ S^⊥` identifies 2-flats with points
of the dual space. Used for the counts in the Fano-plane restriction of the `J_2(4,2)` base
case. -/
def binaryFlatTwoDualEquivThree {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (hU : Module.finrank K U = 3) :
    LinFlat K U 2 ≃ LinFlat K (Module.Dual K U) 1 where
  toFun S := {
    carrier := S.carrier.dualAnnihilator
    finrank_eq := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S.carrier
      rw [S.finrank_eq, hU] at h
      omega
  }
  invFun T := {
    carrier := T.carrier.dualCoannihilator
    finrank_eq := by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq T.carrier
      rw [T.finrank_eq, hU] at h
      omega
  }
  left_inv S := by
    apply LinFlat.ext
    exact Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv T := by
    apply LinFlat.ext
    exact Subspace.dualCoannihilator_dualAnnihilator_eq

lemma binaryCardFlatOne {U : Type*} [AddCommGroup U] [Module K U] [Fintype U] [Fintype K]
    {r : ℕ}
    (hU : Module.finrank K U = r) (hq : Fintype.card K = 2) :
    Fintype.card (LinFlat K U 1) = ∑ i ∈ Finset.range r, 2 ^ i := by
  let : Fintype (Projectivization K U) := Fintype.ofFinite _
  rw [Fintype.card_congr (linFlatOneEquivProjective (K := K) (U := U))]
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank K U hU]
  have hcardK : Nat.card K = 2 := by
    rw [← Fintype.card_eq_nat_card, hq]
  rw [hcardK]

lemma binaryCardFlatTwoOfFinrankThree {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3) (hq : Fintype.card K = 2) :
    Fintype.card (LinFlat K U 2) = 7 := by
  let : Finite (Module.Dual K U) :=
    Finite.of_injective (fun φ : Module.Dual K U => (φ : U → K))
      LinearMap.coe_injective
  let : Fintype (Module.Dual K U) := Fintype.ofFinite _
  rw [Fintype.card_congr (binaryFlatTwoDualEquivThree hU)]
  have h := binaryCardFlatOne (K := K) (U := Module.Dual K U)
    (r := 3) (by rw [Subspace.dual_finrank_eq, hU]) hq
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma binaryCardBelowTwoOfFinrankThree {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] {A : LinFlat K U 3} (hq : Fintype.card K = 2) :
    Fintype.card (A.Below 2) = 7 := by
  rw [Fintype.card_congr (LinFlat.belowEquivSubspace A)]
  exact binaryCardFlatTwoOfFinrankThree (K := K) A.finrank_eq hq

lemma binaryCardAboveTwoOfFinrankThree {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (p : LinFlat K U 1) (hq : Fintype.card K = 2) :
    Fintype.card (LinFlat.Above p 2) = 3 := by
  rw [LinFlat.card_above_eq_gaussianBinom_quotient (by omega) p]
  change Fintype.card (LinFlat K (U ⧸ p.carrier) 1) = 3
  have hquot : Module.finrank K (U ⧸ p.carrier) = 2 := by
    have h := LinFlat.finrank_quotient p
    rw [hU] at h
    norm_num at h ⊢
    exact h
  have h := binaryCardFlatOne (K := K) (U := U ⧸ p.carrier)
    (r := 2) hquot hq
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma binaryCardBelowOneOfFinrankTwo {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] {T : LinFlat K U 2} (hq : Fintype.card K = 2) :
    Fintype.card (T.Below 1) = 3 := by
  rw [Fintype.card_congr (LinFlat.belowEquivSubspace T)]
  have h := binaryCardFlatOne (K := K) (U := T.carrier) (r := 2) T.finrank_eq hq
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma binarySpanPointPair {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (p q : LinFlat K U 1) (hpq : p ≠ q) :
    ∃! L : LinFlat K U 2, p.carrier ≤ L.carrier ∧ q.carrier ≤ L.carrier := by
  let L : LinFlat K U 2 := {
    carrier := p.carrier ⊔ q.carrier
    finrank_eq := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.carrier q.carrier
      rw [pointCarrier_inf_eq_bot_of_ne hpq, finrank_bot, p.finrank_eq, q.finrank_eq] at hsum
      omega
  }
  refine ⟨L, ⟨le_sup_left, le_sup_right⟩, ?_⟩
  intro M hM
  have hLM : L.carrier ≤ M.carrier := by
    exact sup_le hM.1 hM.2
  have hEq : L.carrier = M.carrier := by
    apply Submodule.eq_of_le_of_finrank_eq hLM
    rw [L.finrank_eq, M.finrank_eq]
  exact LinFlat.ext hEq.symm

lemma binaryDistinctLinesMeetPoint {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (L M : LinFlat K U 2) (hLM : L ≠ M) :
    ∃! p : LinFlat K U 1, p.carrier ≤ L.carrier ∧ p.carrier ≤ M.carrier := by
  let I : Submodule K U := L.carrier ⊓ M.carrier
  have hI_le_L : I ≤ L.carrier := inf_le_left
  have hI_le_M : I ≤ M.carrier := inf_le_right
  have hI_le_two : Module.finrank K I ≤ 2 := by
    simpa [I, L.finrank_eq] using Submodule.finrank_mono hI_le_L
  have hI_ge_one : 1 ≤ Module.finrank K I := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.carrier M.carrier
    have hsup_le : Module.finrank K (L.carrier ⊔ M.carrier : Submodule K U) ≤ 3 := by
      have hle : L.carrier ⊔ M.carrier ≤ (⊤ : Submodule K U) := le_top
      simpa [hU] using Submodule.finrank_mono hle
    have hsum' : Module.finrank K (L.carrier ⊔ M.carrier : Submodule K U) +
        Module.finrank K I = 4 := by
      simpa [I, L.finrank_eq, M.finrank_eq] using hsum
    omega
  have hI_lt_two : Module.finrank K I < 2 := by
    by_contra hnot
    have hIeq : Module.finrank K I = 2 := by omega
    have hI_eq_L : I = L.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hI_le_L
      simpa [L.finrank_eq] using hIeq
    have hL_le_M : L.carrier ≤ M.carrier := by
      intro x hx
      have hxI : x ∈ I := by simpa [hI_eq_L] using hx
      exact hxI.2
    have hLM' : L.carrier = M.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hL_le_M
      rw [L.finrank_eq, M.finrank_eq]
    exact hLM (LinFlat.ext hLM')
  have hIfin : Module.finrank K I = 1 := by omega
  let p : LinFlat K U 1 := { carrier := I, finrank_eq := hIfin }
  refine ⟨p, ⟨hI_le_L, hI_le_M⟩, ?_⟩
  intro q hq
  have hqI : q.carrier ≤ I := le_inf hq.1 hq.2
  have hEq : q.carrier = I := by
    apply Submodule.eq_of_le_of_finrank_eq hqI
    rw [q.finrank_eq, hIfin]
  exact LinFlat.ext hEq

lemma binaryPairLineIndicatorSum {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (p q : LinFlat K U 1)
    (hU : Module.finrank K U = 3) (hq : Fintype.card K = 2) :
    (∑ L : LinFlat K U 2, pointIndicator p L * pointIndicator q L) =
      if p = q then 3 else 1 := by
  classical
  have hsum : (∑ L : LinFlat K U 2, pointIndicator p L * pointIndicator q L) =
      ∑ L : LinFlat K U 2,
        if p.carrier ≤ L.carrier ∧ q.carrier ≤ L.carrier then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro L hL
    by_cases hp : p.carrier ≤ L.carrier <;>
      by_cases hq' : q.carrier ≤ L.carrier <;>
      simp [pointIndicator, hp, hq']
  rw [hsum, Finset.sum_boole]
  rw [← Fintype.card_subtype]
  by_cases hpq : p = q
  · subst q
    have hcard : Fintype.card {L : LinFlat K U 2 // p.carrier ≤ L.carrier} = 3 := by
      simpa [LinFlat.Above] using binaryCardAboveTwoOfFinrankThree hU p hq
    have hcard' : Fintype.card {L : LinFlat K U 2 //
        p.carrier ≤ L.carrier ∧ p.carrier ≤ L.carrier} = 3 := by
      simpa using hcard
    rw [hcard']
    simp
  · have hcard : Fintype.card {L : LinFlat K U 2 //
        p.carrier ≤ L.carrier ∧ q.carrier ≤ L.carrier} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      obtain ⟨L, hL, hLuniq⟩ := binarySpanPointPair p q hpq
      refine ⟨⟨L, hL⟩, ?_⟩
      intro M
      apply Subtype.ext
      exact hLuniq M.1 M.2
    rw [hcard]
    simp [hpq]

lemma binaryLinePointIndicatorSum {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (L : LinFlat K U 2) (hq : Fintype.card K = 2) :
    (∑ p : LinFlat K U 1, pointIndicator p L) = 3 := by
  classical
  have hsum : (∑ p : LinFlat K U 1, pointIndicator p L) =
      ∑ p : LinFlat K U 1, if p.carrier ≤ L.carrier then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [pointIndicator]
  rw [hsum, Finset.sum_boole, ← Fintype.card_subtype]
  have hcard : Fintype.card {p : LinFlat K U 1 // p.carrier ≤ L.carrier} = 3 := by
    simpa [LinFlat.Below] using binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
  rw [hcard]
  norm_num

lemma binaryPointLineIndicatorSum {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (p : LinFlat K U 1) (hq : Fintype.card K = 2) :
    (∑ L : LinFlat K U 2, pointIndicator p L) = 3 := by
  classical
  have hsum : (∑ L : LinFlat K U 2, pointIndicator p L) =
      ∑ L : LinFlat K U 2, if p.carrier ≤ L.carrier then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro L hL
    simp [pointIndicator]
  rw [hsum, Finset.sum_boole, ← Fintype.card_subtype]
  have hcard : Fintype.card {L : LinFlat K U 2 // p.carrier ≤ L.carrier} = 3 := by
    simpa [LinFlat.Above] using binaryCardAboveTwoOfFinrankThree (K := K) hU p hq
  rw [hcard]
  norm_num

lemma binaryFanoCoefficientFormula {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (p : LinFlat K U 1) :
    d p = (∑ L, pointIndicator p L * f L) / 2 - (∑ L, f L) / 6 := by
  have htotal : (∑ L : LinFlat K U 2, f L) =
      3 * (∑ q : LinFlat K U 1, d q) := by
    calc
      _ = ∑ L : LinFlat K U 2, ∑ q : LinFlat K U 1,
          d q * pointIndicator q L := by
        apply Finset.sum_congr rfl
        intro L hL
        rw [hf L]
      _ = ∑ q : LinFlat K U 1, ∑ L : LinFlat K U 2,
          d q * pointIndicator q L := by
        rw [Finset.sum_comm]
      _ = ∑ q : LinFlat K U 1, d q *
          (∑ L : LinFlat K U 2, pointIndicator q L) := by
        apply Finset.sum_congr rfl
        intro q hq'
        rw [Finset.mul_sum]
      _ = ∑ q : LinFlat K U 1, d q * 3 := by
        apply Finset.sum_congr rfl
        intro q hq'
        rw [binaryPointLineIndicatorSum (K := K) hU q hq]
      _ = 3 * (∑ q : LinFlat K U 1, d q) := by
        calc
          (∑ q : LinFlat K U 1, d q * 3) =
              ∑ q : LinFlat K U 1, 3 * d q := by
            apply Finset.sum_congr rfl
            intro q hq'
            ring
          _ = 3 * (∑ q : LinFlat K U 1, d q) := by
            rw [Finset.mul_sum]
  have hpoint : (∑ L : LinFlat K U 2, pointIndicator p L * f L) =
      2 * d p + ∑ q : LinFlat K U 1, d q := by
    calc
      _ = ∑ L : LinFlat K U 2, pointIndicator p L *
          (∑ q : LinFlat K U 1, d q * pointIndicator q L) := by
        apply Finset.sum_congr rfl
        intro L hL
        rw [hf L]
      _ = ∑ q : LinFlat K U 1, ∑ L : LinFlat K U 2,
          pointIndicator p L * (d q * pointIndicator q L) := by
        calc
          (∑ L : LinFlat K U 2, pointIndicator p L *
              (∑ q : LinFlat K U 1, d q * pointIndicator q L)) =
              ∑ L : LinFlat K U 2, ∑ q : LinFlat K U 1,
                pointIndicator p L * (d q * pointIndicator q L) := by
            apply Finset.sum_congr rfl
            intro L hL
            rw [Finset.mul_sum]
          _ = ∑ q : LinFlat K U 1, ∑ L : LinFlat K U 2,
              pointIndicator p L * (d q * pointIndicator q L) := by
            rw [Finset.sum_comm]
      _ = ∑ q : LinFlat K U 1, d q *
          (∑ L : LinFlat K U 2, pointIndicator p L * pointIndicator q L) := by
        apply Finset.sum_congr rfl
        intro q hq'
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro L hL
        ring
      _ = ∑ q : LinFlat K U 1, d q * (if p = q then 3 else 1) := by
        apply Finset.sum_congr rfl
        intro q hq'
        rw [binaryPairLineIndicatorSum (K := K) p q hU hq]
      _ = 2 * d p + ∑ q : LinFlat K U 1, d q := by
        calc
          _ = ∑ q : LinFlat K U 1,
              (d q + if p = q then 2 * d q else 0) := by
            apply Finset.sum_congr rfl
            intro q hq'
            by_cases h : p = q
            · simp [h]
              ring
            · simp [h]
          _ = (∑ q : LinFlat K U 1, d q) +
              (∑ q : LinFlat K U 1, if p = q then 2 * d q else 0) := by
            rw [Finset.sum_add_distrib]
          _ = 2 * d p + ∑ q : LinFlat K U 1, d q := by
            simp [Finset.sum_ite_eq]
            ring
  rw [hpoint, htotal]
  ring

/-- The palette `C₊ = {-1/2, 0, 1/2, 1}` of point coefficients in the binary Fano-plane
restriction. The three palettes are predicates rather than sets so that the residue-class
arguments below unfold directly. -/
def binaryCPlus (x : ℝ) : Prop :=
  x = -(1 : ℝ) / 2 ∨ x = 0 ∨ x = (1 : ℝ) / 2 ∨ x = 1

/-- The palette `C₋ = {-2/3, -1/6, 1/3, 5/6}` of point coefficients in the binary Fano-plane
restriction. -/
def binaryCMinus (x : ℝ) : Prop :=
  x = -(2 : ℝ) / 3 ∨ x = -(1 : ℝ) / 6 ∨ x = (1 : ℝ) / 3 ∨ x = (5 : ℝ) / 6

/-- The palette `D = {-1/3, 1/6, 2/3}` of point coefficients in the binary Fano-plane
restriction; it is disjoint from `C₊` and `C₋` (`binaryCDisjointD`). -/
def binaryD (x : ℝ) : Prop :=
  x = -(1 : ℝ) / 3 ∨ x = (1 : ℝ) / 6 ∨ x = (2 : ℝ) / 3

lemma binaryCDisjointD {x : ℝ} :
    (binaryCPlus x ∨ binaryCMinus x) → ¬binaryD x := by
  intro hC hD
  rcases hC with hC | hC
  · rcases hC with hC | hC | hC | hC <;>
      rcases hD with hD | hD | hD <;> linarith
  · rcases hC with hC | hC | hC | hC <;>
      rcases hD with hD | hD | hD <;> linarith

lemma binaryBooleanSumCard {α : Type*} [Fintype α] (g : α → ℝ)
    (hg : ∀ a, g a = 0 ∨ g a = 1) :
    (∑ a, g a) = Fintype.card {a // g a = 1} := by
  have hsum : (∑ a, g a) = ∑ a, if g a = 1 then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    rcases hg a with h | h <;> simp [h]
  rw [hsum, Finset.sum_boole, ← Fintype.card_subtype]

lemma binaryBooleanIncidenceSumCard {α : Type*} [Fintype α] (g : α → ℝ)
    (hg : ∀ a, g a = 0 ∨ g a = 1) (P : α → Prop) [DecidablePred P] :
    (∑ a, (if P a then (1 : ℝ) else 0) * g a) =
      Fintype.card {a // P a ∧ g a = 1} := by
  have hsum : (∑ a, (if P a then (1 : ℝ) else 0) * g a) =
      ∑ a, if P a ∧ g a = 1 then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    rcases hg a with h | h <;> by_cases hp : P a <;> simp [hp, h]
  rw [hsum, Finset.sum_boole, ← Fintype.card_subtype]

/-- The finite arithmetic step of the Fano-plane argument.  The hypotheses `T ≤ B` and
`3 - T ≤ 7 - B` are the two incidence inclusions used in the exposition: the one-lines through a
point are a subset of all one-lines, and the zero-lines through it are a subset of all
zero-lines. -/
lemma binaryFanoPaletteArithmetic (B T : ℕ)
    (hB : B ≤ 7) (hT : T ≤ 3) (hTB : T ≤ B)
    (hcomp : 3 - T ≤ 7 - B) :
    ((B % 3 = 0 ∧
        ((T : ℝ) / 2 - (B : ℝ) / 6 = -(1 : ℝ) / 2 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = 0 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = (1 : ℝ) / 2 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = 1)) ∨
      (B % 3 = 1 ∧
        ((T : ℝ) / 2 - (B : ℝ) / 6 = -(2 : ℝ) / 3 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = -(1 : ℝ) / 6 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = (1 : ℝ) / 3 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = (5 : ℝ) / 6)) ∨
      (B % 3 = 2 ∧
        ((T : ℝ) / 2 - (B : ℝ) / 6 = -(1 : ℝ) / 3 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = (1 : ℝ) / 6 ∨
         (T : ℝ) / 2 - (B : ℝ) / 6 = (2 : ℝ) / 3))) := by
  have hBmod : B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2 := by omega
  rcases hBmod with hB0 | hBmod
  · have hBcases : B = 0 ∨ B = 3 ∨ B = 6 := by omega
    rcases hBcases with hB0 | hBcases
    · subst B
      have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
      rcases hTcases with hT0 | hTcases
      · subst T; norm_num
      · rcases hTcases with hT1 | hTcases
        · subst T; norm_num
        · rcases hTcases with hT2 | hT3
          · subst T; norm_num
          · subst T; norm_num; omega
    · rcases hBcases with hB3 | hB6
      · subst B
        have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
        rcases hTcases with hT0 | hTcases
        · subst T; norm_num
        · rcases hTcases with hT1 | hTcases
          · subst T; norm_num
          · rcases hTcases with hT2 | hT3
            · subst T; norm_num
            · subst T; norm_num
      · subst B
        have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
        rcases hTcases with hT0 | hTcases
        · subst T; norm_num; omega
        · rcases hTcases with hT1 | hTcases
          · subst T; norm_num
          · rcases hTcases with hT2 | hT3
            · subst T; norm_num
            · subst T; norm_num
  · rcases hBmod with hB1 | hB2
    · have hBcases : B = 1 ∨ B = 4 ∨ B = 7 := by omega
      rcases hBcases with hB1 | hBcases
      · subst B
        have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
        rcases hTcases with hT0 | hTcases
        · subst T; norm_num
        · rcases hTcases with hT1 | hTcases
          · subst T; norm_num
          · rcases hTcases with hT2 | hT3
            · subst T; norm_num
            · subst T; norm_num; omega
      · rcases hBcases with hB4 | hB7
        · subst B
          have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
          rcases hTcases with hT0 | hTcases
          · subst T; norm_num
          · rcases hTcases with hT1 | hTcases
            · subst T; norm_num
            · rcases hTcases with hT2 | hT3
              · subst T; norm_num
              · subst T; norm_num
        · subst B
          have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
          rcases hTcases with hT0 | hTcases
          · subst T; norm_num; omega
          · rcases hTcases with hT1 | hTcases
            · subst T; norm_num
            · rcases hTcases with hT2 | hT3
              · subst T; norm_num
              · subst T; norm_num
    · have hBcases : B = 2 ∨ B = 5 := by omega
      rcases hBcases with hB2 | hB5
      · subst B
        have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
        rcases hTcases with hT0 | hTcases
        · subst T; norm_num
        · rcases hTcases with hT1 | hTcases
          · subst T; norm_num
          · rcases hTcases with hT2 | hT3
            · subst T; norm_num
            · subst T; norm_num; omega
      · subst B
        have hTcases : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3 := by omega
        rcases hTcases with hT0 | hTcases
        · subst T; norm_num; omega
        · rcases hTcases with hT1 | hTcases
          · subst T; norm_num
          · rcases hTcases with hT2 | hT3
            · subst T; norm_num
            · subst T; norm_num

lemma binaryTwoLineMiddlePointCount {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (hq : Fintype.card K = 2) (L M : LinFlat K U 2) (hLM : L ≠ M) :
    Fintype.card {p : LinFlat K U 1 //
      pointIndicator p L + pointIndicator p M = 1} = 4 := by
  classical
  let x : LinFlat K U 1 → ℝ := fun p => pointIndicator p L + pointIndicator p M
  have hN2 : Fintype.card {p : LinFlat K U 1 // x p = 2} = 1 := by
    have hcard : Fintype.card {p : LinFlat K U 1 //
        p.carrier ≤ L.carrier ∧ p.carrier ≤ M.carrier} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      obtain ⟨r, hr, hrunique⟩ := binaryDistinctLinesMeetPoint (K := K) hU L M hLM
      refine ⟨⟨r, hr⟩, ?_⟩
      intro p
      apply Subtype.ext
      exact hrunique p.1 p.2
    have heq : Fintype.card {p : LinFlat K U 1 // x p = 2} =
        Fintype.card {p : LinFlat K U 1 //
          p.carrier ≤ L.carrier ∧ p.carrier ≤ M.carrier} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hL : p.carrier ≤ L.carrier <;>
        by_cases hM : p.carrier ≤ M.carrier <;>
        norm_num [x, pointIndicator, hL, hM]
    rw [heq, hcard]
  have hsumx : (∑ p : LinFlat K U 1, x p) = 6 := by
    dsimp [x]
    rw [Finset.sum_add_distrib,
      binaryLinePointIndicatorSum (K := K) L hq,
      binaryLinePointIndicatorSum (K := K) M hq]
    norm_num
  let g₁ : LinFlat K U 1 → ℝ := fun p => if x p = 1 then 1 else 0
  let g₂ : LinFlat K U 1 → ℝ := fun p => if x p = 2 then 1 else 0
  have hg₁ : ∀ p, g₁ p = 0 ∨ g₁ p = 1 := by
    intro p
    by_cases h : x p = 1 <;> simp [g₁, h]
  have hg₂ : ∀ p, g₂ p = 0 ∨ g₂ p = 1 := by
    intro p
    by_cases h : x p = 2 <;> simp [g₂, h]
  have hsum₁ : (∑ p : LinFlat K U 1, g₁ p) =
      Fintype.card {p : LinFlat K U 1 // x p = 1} := by
    simpa [g₁] using binaryBooleanSumCard g₁ hg₁
  have hsum₂ : (∑ p : LinFlat K U 1, g₂ p) =
      Fintype.card {p : LinFlat K U 1 // x p = 2} := by
    simpa [g₂] using binaryBooleanSumCard g₂ hg₂
  have hid : ∀ p : LinFlat K U 1,
      x p = g₁ p + 2 * g₂ p := by
    intro p
    by_cases hL : p.carrier ≤ L.carrier <;>
      by_cases hM : p.carrier ≤ M.carrier <;>
      norm_num [x, g₁, g₂, pointIndicator, hL, hM]
  have hsumid : (∑ p : LinFlat K U 1, x p) =
      (∑ p : LinFlat K U 1, g₁ p) + 2 * (∑ p : LinFlat K U 1, g₂ p) := by
    calc
      _ = ∑ p : LinFlat K U 1, (g₁ p + 2 * g₂ p) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hid]
      _ = (∑ p : LinFlat K U 1, g₁ p) +
          (∑ p : LinFlat K U 1, 2 * g₂ p) := by rw [Finset.sum_add_distrib]
      _ = (∑ p : LinFlat K U 1, g₁ p) +
          2 * (∑ p : LinFlat K U 1, g₂ p) := by rw [Finset.mul_sum]
  rw [hsumx, hsum₁, hsum₂, hN2] at hsumid
  have hN1real :
      (Fintype.card {p : LinFlat K U 1 // x p = 1} : ℝ) = 4 := by
    norm_num at hsumid
    linarith [hsumid]
  exact_mod_cast hN1real

lemma binaryTwoSelectedLinePointCount {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (hq : Fintype.card K = 2) (g : LinFlat K U 2 → ℝ)
    (hcard : Fintype.card {L : LinFlat K U 2 // g L = 1} = 2) :
    Fintype.card {p : LinFlat K U 1 //
      Fintype.card {L : LinFlat K U 2 // p.carrier ≤ L.carrier ∧ g L = 1} = 1} = 4 := by
  classical
  let s : Finset (LinFlat K U 2) := Finset.univ.filter (fun L => g L = 1)
  have hs_card : s.card = 2 := by
    simpa [s, Fintype.card_subtype] using hcard
  obtain ⟨L, M, hLM, hs⟩ := Finset.card_eq_two.mp hs_card
  have hLmem : L ∈ s := by rw [hs]; simp [hLM]
  have hMmem : M ∈ s := by rw [hs]; simp
  have hLone : g L = 1 := by simpa [s] using hLmem
  have hMone : g M = 1 := by simpa [s] using hMmem
  have hTpair : ∀ p : LinFlat K U 1,
      Fintype.card {R : LinFlat K U 2 //
        p.carrier ≤ R.carrier ∧ g R = 1} =
        (if p.carrier ≤ L.carrier then 1 else 0) +
          (if p.carrier ≤ M.carrier then 1 else 0) := by
    intro p
    have hfilter : Finset.filter (fun R : LinFlat K U 2 =>
        p.carrier ≤ R.carrier) s =
        (Finset.filter (fun R : LinFlat K U 2 => p.carrier ≤ R.carrier) {L, M}) := by
      rw [hs]
    have hcardfilter :
        (Finset.filter (fun R : LinFlat K U 2 => p.carrier ≤ R.carrier) s).card =
          Fintype.card {R : LinFlat K U 2 //
            p.carrier ≤ R.carrier ∧ g R = 1} := by
      rw [Fintype.card_subtype]
      congr 1
      ext R
      simp [s, and_comm]
    rw [← hcardfilter, hfilter]
    by_cases hLp : p.carrier ≤ L.carrier <;>
      by_cases hMp : p.carrier ≤ M.carrier <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hLp, hMp, hLM]
  have hcardPair := binaryTwoLineMiddlePointCount (K := K) hU hq L M hLM
  have heq : Fintype.card {p : LinFlat K U 1 //
      Fintype.card {R : LinFlat K U 2 //
        p.carrier ≤ R.carrier ∧ g R = 1} = 1} =
      Fintype.card {p : LinFlat K U 1 //
        pointIndicator p L + pointIndicator p M = 1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpair := hTpair p
    rw [hpair]
    by_cases hLp : p.carrier ≤ L.carrier <;>
      by_cases hMp : p.carrier ≤ M.carrier <;>
      norm_num [pointIndicator, hLp, hMp]
  exact heq.trans hcardPair

lemma binaryPlanePalette {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1) :
    (∀ p, binaryCPlus (d p) ∨ binaryCMinus (d p)) ∨
      (∀ p, binaryD (d p)) := by
  classical
  let B : ℕ := Fintype.card {L : LinFlat K U 2 // f L = 1}
  have hcardLines : Fintype.card (LinFlat K U 2) = 7 :=
    binaryCardFlatTwoOfFinrankThree (K := K) hU hq
  have hB_le : B ≤ 7 := by
    dsimp [B]
    calc
      Fintype.card {L : LinFlat K U 2 // f L = 1} ≤
          Fintype.card (LinFlat K U 2) := Fintype.card_subtype_le _
      _ = 7 := hcardLines
  have hsum : (∑ L : LinFlat K U 2, f L) = (B : ℝ) := by
    simpa [B] using binaryBooleanSumCard f hbool
  have hmod : B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2 := by omega
  have hcoeff : ∀ p : LinFlat K U 1,
      (B % 3 = 0 ∧ binaryCPlus (d p)) ∨
        (B % 3 = 1 ∧ binaryCMinus (d p)) ∨
        (B % 3 = 2 ∧ binaryD (d p)) := by
    intro p
    let T : ℕ := Fintype.card
      {L : LinFlat K U 2 // p.carrier ≤ L.carrier ∧ f L = 1}
    have hT_le3 : T ≤ 3 := by
      dsimp [T]
      calc
        Fintype.card {L : LinFlat K U 2 //
            p.carrier ≤ L.carrier ∧ f L = 1} ≤
            Fintype.card {L : LinFlat K U 2 // p.carrier ≤ L.carrier} :=
          Fintype.card_subtype_mono _ _ (fun _ h => h.1)
        _ = 3 := by
          simpa [LinFlat.Above] using binaryCardAboveTwoOfFinrankThree (K := K) hU p hq
    have hT_leB : T ≤ B := by
      dsimp [T, B]
      exact Fintype.card_subtype_mono _ _ (fun _ h => h.2)
    have hsumT : (∑ L : LinFlat K U 2,
        (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * f L) = (T : ℝ) := by
      simpa [T] using
        (binaryBooleanIncidenceSumCard f hbool (fun L : LinFlat K U 2 =>
          p.carrier ≤ L.carrier))
    have hsumP : (∑ L : LinFlat K U 2,
        if p.carrier ≤ L.carrier then (1 : ℝ) else 0) = 3 := by
      simpa [pointIndicator] using binaryPointLineIndicatorSum (K := K) hU p hq
    have hzeroBound : (∑ L : LinFlat K U 2,
        (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * (1 - f L)) ≤
        ∑ L : LinFlat K U 2, (1 - f L) := by
      apply Finset.sum_le_sum
      intro L hL
      rcases hbool L with h | h <;>
        by_cases hp : p.carrier ≤ L.carrier <;>
        simp [hp, h]
    have hleft : (∑ L : LinFlat K U 2,
        (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * (1 - f L)) =
        3 - (T : ℝ) := by
      calc
        _ = (∑ L : LinFlat K U 2,
            if p.carrier ≤ L.carrier then (1 : ℝ) else 0) -
            ∑ L : LinFlat K U 2,
              (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * f L := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro L hL
          ring
        _ = 3 - (T : ℝ) := by rw [hsumP, hsumT]
    have hright : (∑ L : LinFlat K U 2, (1 - f L)) =
        7 - (B : ℝ) := by
      calc
        _ = (∑ _L : LinFlat K U 2, (1 : ℝ)) -
            ∑ L : LinFlat K U 2, f L := by
          rw [← Finset.sum_sub_distrib]
        _ = 7 - (B : ℝ) := by simp [hcardLines, hsum]
    have hcomp : 3 - T ≤ 7 - B := by
      have hcompR : (3 : ℝ) - (T : ℝ) ≤ 7 - (B : ℝ) := by
        rw [← hleft, ← hright]
        exact hzeroBound
      exact_mod_cast hcompR
    have hformula := binaryFanoCoefficientFormula (K := K) hU hq f d hf p
    have hformula' : d p = (T : ℝ) / 2 - (B : ℝ) / 6 := by
      rw [← hsumT, ← hsum]
      exact hformula
    have harith := binaryFanoPaletteArithmetic B T hB_le hT_le3 hT_leB hcomp
    rcases harith with ⟨h0, hp0⟩ | ⟨h1, hp1⟩ | ⟨h2, hp2⟩
    · have hc : binaryCPlus (d p) := by
        dsimp [binaryCPlus]
        rw [hformula']
        exact hp0
      exact Or.inl ⟨h0, hc⟩
    · have hc : binaryCMinus (d p) := by
        dsimp [binaryCMinus]
        rw [hformula']
        exact hp1
      exact Or.inr (Or.inl ⟨h1, hc⟩)
    · have hc : binaryD (d p) := by
        dsimp [binaryD]
        rw [hformula']
        exact hp2
      exact Or.inr (Or.inr ⟨h2, hc⟩)
  rcases hmod with h0 | hmod
  · left
    intro p
    rcases hcoeff p with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
    · exact Or.inl hp
    · omega
    · omega
  · rcases hmod with h1 | h2
    · left
      intro p
      rcases hcoeff p with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
      · omega
      · exact Or.inr hp
      · omega
    · right
      intro p
      rcases hcoeff p with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
      · omega
      · omega
      · exact hp

lemma binaryPlaneDOneSixCount {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 3)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hD : ∀ p, binaryD (d p)) :
    Fintype.card {p : LinFlat K U 1 // d p = (1 : ℝ) / 6} = 4 := by
  classical
  let B : ℕ := Fintype.card {L : LinFlat K U 2 // f L = 1}
  let T : LinFlat K U 1 → ℕ := fun p => Fintype.card
    {L : LinFlat K U 2 // p.carrier ≤ L.carrier ∧ f L = 1}
  have hcardLines : Fintype.card (LinFlat K U 2) = 7 :=
    binaryCardFlatTwoOfFinrankThree (K := K) hU hq
  have hB_le : B ≤ 7 := by
    dsimp [B]
    calc
      Fintype.card {L : LinFlat K U 2 // f L = 1} ≤
          Fintype.card (LinFlat K U 2) := Fintype.card_subtype_le _
      _ = 7 := hcardLines
  have hsum : (∑ L : LinFlat K U 2, f L) = (B : ℝ) := by
    simpa [B] using binaryBooleanSumCard f hbool
  have hdata : ∀ p : LinFlat K U 1,
      T p ≤ 3 ∧ T p ≤ B ∧ 3 - T p ≤ 7 - B ∧
        d p = (T p : ℝ) / 2 - (B : ℝ) / 6 := by
    intro p
    have hT_le3 : T p ≤ 3 := by
      dsimp [T]
      calc
        Fintype.card {L : LinFlat K U 2 //
            p.carrier ≤ L.carrier ∧ f L = 1} ≤
            Fintype.card {L : LinFlat K U 2 // p.carrier ≤ L.carrier} :=
          Fintype.card_subtype_mono _ _ (fun _ h => h.1)
        _ = 3 := by
          simpa [LinFlat.Above] using binaryCardAboveTwoOfFinrankThree (K := K) hU p hq
    have hT_leB : T p ≤ B := by
      dsimp [T, B]
      exact Fintype.card_subtype_mono _ _ (fun _ h => h.2)
    have hsumT : (∑ L : LinFlat K U 2,
        (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * f L) = (T p : ℝ) := by
      simpa [T] using
        (binaryBooleanIncidenceSumCard f hbool (fun L : LinFlat K U 2 =>
          p.carrier ≤ L.carrier))
    have hsumP : (∑ L : LinFlat K U 2,
        if p.carrier ≤ L.carrier then (1 : ℝ) else 0) = 3 := by
      simpa [pointIndicator] using binaryPointLineIndicatorSum (K := K) hU p hq
    have hzeroBound : (∑ L : LinFlat K U 2,
        (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * (1 - f L)) ≤
        ∑ L : LinFlat K U 2, (1 - f L) := by
      apply Finset.sum_le_sum
      intro L hL
      rcases hbool L with h | h <;>
        by_cases hp : p.carrier ≤ L.carrier <;>
        simp [hp, h]
    have hleft : (∑ L : LinFlat K U 2,
        (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * (1 - f L)) =
        3 - (T p : ℝ) := by
      calc
        _ = (∑ L : LinFlat K U 2,
            if p.carrier ≤ L.carrier then (1 : ℝ) else 0) -
            ∑ L : LinFlat K U 2,
              (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * f L := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro L hL
          ring
        _ = 3 - (T p : ℝ) := by rw [hsumP, hsumT]
    have hright : (∑ L : LinFlat K U 2, (1 - f L)) =
        7 - (B : ℝ) := by
      calc
        _ = (∑ _L : LinFlat K U 2, (1 : ℝ)) -
            ∑ L : LinFlat K U 2, f L := by
          rw [← Finset.sum_sub_distrib]
        _ = 7 - (B : ℝ) := by simp [hcardLines, hsum]
    have hcomp : 3 - T p ≤ 7 - B := by
      have hcompR : (3 : ℝ) - (T p : ℝ) ≤ 7 - (B : ℝ) := by
        rw [← hleft, ← hright]
        exact hzeroBound
      exact_mod_cast hcompR
    have hformula := binaryFanoCoefficientFormula (K := K) hU hq f d hf p
    have hformula' : d p = (T p : ℝ) / 2 - (B : ℝ) / 6 := by
      rw [← hsumT, ← hsum]
      exact hformula
    exact ⟨hT_le3, hT_leB, hcomp, hformula'⟩
  have hpcard : Fintype.card (LinFlat K U 1) = 7 := by
    have h := binaryCardFlatOne (K := K) (U := U) (r := 3) hU hq
    norm_num [Finset.sum_range_succ] at h
    exact h
  let : Nonempty (LinFlat K U 1) := Fintype.card_pos_iff.mp (by rw [hpcard]; omega)
  let p₀ : LinFlat K U 1 := Classical.choice (inferInstance : Nonempty (LinFlat K U 1))
  have hmod : B % 3 = 2 := by
    rcases binaryFanoPaletteArithmetic B (T p₀)
        hB_le (hdata p₀).1 (hdata p₀).2.1 (hdata p₀).2.2.1 with
      ⟨h0, hx⟩ | ⟨h1, hx⟩ | ⟨h2, hx⟩
    · have hC : binaryCPlus (d p₀) := by
        dsimp [binaryCPlus]
        rw [(hdata p₀).2.2.2]
        exact hx
      exact False.elim (binaryCDisjointD (Or.inl hC) (hD p₀))
    · have hC : binaryCMinus (d p₀) := by
        dsimp [binaryCMinus]
        rw [(hdata p₀).2.2.2]
        exact hx
      exact False.elim (binaryCDisjointD (Or.inr hC) (hD p₀))
    · exact h2
  have hBcases : B = 2 ∨ B = 5 := by omega
  rcases hBcases with hB2 | hB5
  · have hselected : Fintype.card {L : LinFlat K U 2 // f L = 1} = 2 := by
      simpa [B] using hB2
    have hmiddle := binaryTwoSelectedLinePointCount (K := K) hU hq f hselected
    have heq : Fintype.card {p : LinFlat K U 1 // d p = (1 : ℝ) / 6} =
        Fintype.card {p : LinFlat K U 1 // T p = 1} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      congr 1
      ext p
      have hiff : d p = (1 : ℝ) / 6 ↔ T p = 1 := by
        rw [(hdata p).2.2.2, hB2]
        constructor
        · intro h
          have hreal : (T p : ℝ) = 1 := by linarith
          exact_mod_cast hreal
        · intro h
          have hreal : (T p : ℝ) = 1 := by exact_mod_cast h
          rw [hreal]
          norm_num
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hiff
    rw [heq, hmiddle]
  · let g0 : LinFlat K U 2 → ℝ := fun L => 1 - f L
    have hg0 : ∀ L, g0 L = 0 ∨ g0 L = 1 := by
      intro L
      rcases hbool L with h | h <;> simp [g0, h]
    have hzeroCard : Fintype.card {L : LinFlat K U 2 // g0 L = 1} = 2 := by
      have hcompCard := Fintype.card_subtype_compl (fun L : LinFlat K U 2 => f L = 1)
      have hBcard : Fintype.card {L : LinFlat K U 2 // f L = 1} = 5 := by
        simpa [B] using hB5
      rw [hcardLines, hBcard] at hcompCard
      have hfilter : Fintype.card {L : LinFlat K U 2 // g0 L = 1} =
          Fintype.card {L : LinFlat K U 2 // ¬f L = 1} := by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        congr 1
        ext L
        rcases hbool L with h | h <;> simp [g0, h]
      rw [hfilter, hcompCard]
      /- The complement cardinality is the two zero-lines left by `B = 5`. -/
    /- The selected zero-lines have the same four middle points as in the `B = 2` case. -/
    have hmiddle := binaryTwoSelectedLinePointCount (K := K) hU hq g0 hzeroCard
    let T0 : LinFlat K U 1 → ℕ := fun p => Fintype.card
      {L : LinFlat K U 2 // p.carrier ≤ L.carrier ∧ g0 L = 1}
    have hTsum : ∀ p, (T p : ℝ) + (T0 p : ℝ) = 3 := by
      intro p
      have hsumT : (∑ L : LinFlat K U 2,
          (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * f L) = (T p : ℝ) := by
        simpa [T] using
          (binaryBooleanIncidenceSumCard f hbool (fun L : LinFlat K U 2 =>
            p.carrier ≤ L.carrier))
      have hsumT0 : (∑ L : LinFlat K U 2,
          (if p.carrier ≤ L.carrier then (1 : ℝ) else 0) * g0 L) = (T0 p : ℝ) := by
        simpa [T0] using
          (binaryBooleanIncidenceSumCard g0 hg0 (fun L : LinFlat K U 2 =>
            p.carrier ≤ L.carrier))
      have hsumP : (∑ L : LinFlat K U 2,
          if p.carrier ≤ L.carrier then (1 : ℝ) else 0) = 3 := by
        simpa [pointIndicator] using binaryPointLineIndicatorSum (K := K) hU p hq
      have hreal : (T p : ℝ) + (T0 p : ℝ) = 3 := by
        rw [← hsumT, ← hsumT0, ← Finset.sum_add_distrib]
        calc
          _ = ∑ L : LinFlat K U 2,
              if p.carrier ≤ L.carrier then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro L hL
            dsimp [g0]
            by_cases hp : p.carrier ≤ L.carrier <;>
              rcases hbool L with h | h <;> simp [hp, h]
          _ = 3 := hsumP
      exact hreal
    have heq : Fintype.card {p : LinFlat K U 1 // d p = (1 : ℝ) / 6} =
        Fintype.card {p : LinFlat K U 1 // T0 p = 1} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      congr 1
      ext p
      have hiff : d p = (1 : ℝ) / 6 ↔ T0 p = 1 := by
        rw [(hdata p).2.2.2, hB5]
        constructor
        · intro h
          have hTtwo : T p = 2 := by
            have hreal : (T p : ℝ) = 2 := by linarith
            exact_mod_cast hreal
          have hsum := hTsum p
          have hT0real : (T0 p : ℝ) = 1 := by linarith [hsum]
          exact_mod_cast hT0real
        · intro h
          have hsum := hTsum p
          have hT0real : (T0 p : ℝ) = 1 := by exact_mod_cast h
          have hTreal : (T p : ℝ) = 2 := by linarith [hsum]
          have hTtwo : T p = 2 := by exact_mod_cast hTreal
          rw [hTtwo]
          norm_num
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hiff
    rw [heq, hmiddle]

/-- The subspace model of a plane uses the same point incidence relation as the ambient model.
This is the order-preserving part of the restriction to a 3-flat. -/
lemma binaryBelowPointIndicator {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (A : LinFlat K U 3)
    (L : LinFlat K A.carrier 2) (p : LinFlat K A.carrier 1) :
    pointIndicator ((LinFlat.belowEquivSubspace A (t := 1)).symm p).1
        ((LinFlat.belowEquivSubspace A (t := 2)).symm L).1 =
      pointIndicator p L := by
  classical
  have hle :
      (((LinFlat.belowEquivSubspace A (t := 1)).symm p).1.carrier ≤
        ((LinFlat.belowEquivSubspace A (t := 2)).symm L).1.carrier) ↔
      p.carrier ≤ L.carrier := by
    change p.carrier.map A.carrier.subtype ≤ L.carrier.map A.carrier.subtype ↔
      p.carrier ≤ L.carrier
    constructor
    · intro h
      have h' : p.carrier ≤ Submodule.comap A.carrier.subtype
          (L.carrier.map A.carrier.subtype) :=
        (Submodule.map_le_iff_le_comap).mp h
      rw [Submodule.comap_map_eq_of_injective (Submodule.subtype_injective A.carrier)] at h'
      exact h'
    · intro h
      exact Submodule.map_mono h
  simp only [pointIndicator]
  rw [hle]

lemma binaryRestrictPointSum {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] {A : LinFlat K U 3} {L : LinFlat K U 2}
    (hLA : L.carrier ≤ A.carrier) (g : LinFlat K U 1 → ℝ) :
    (∑ p : LinFlat K U 1, g p * pointIndicator p L) =
      ∑ p : A.Below 1, g p.1 * pointIndicator p.1 L := by
  classical
  let s : Finset (LinFlat K U 1) :=
    Finset.univ.filter (fun p => p.carrier ≤ A.carrier)
  have hs : (∑ p : LinFlat K U 1, g p * pointIndicator p L) =
      s.sum (fun p => g p * pointIndicator p L) := by
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro p hp
      simp [s] at hp ⊢
    · intro p hp
      have hnotA : ¬p.carrier ≤ A.carrier := by
        simpa [s] using hp
      have hnotL : ¬p.carrier ≤ L.carrier := fun hpL => hnotA (le_trans hpL hLA)
      simp [pointIndicator, hnotL]
    · intro p hp
      rfl
  rw [hs]
  have hsub :
      s.sum (fun p : LinFlat K U 1 => g p * pointIndicator p L) =
        ∑ p : {p : LinFlat K U 1 // p.carrier ≤ A.carrier},
          g p.1 * pointIndicator p.1 L := by
    exact Finset.sum_subtype s (by intro p; simp [s]) _
  simpa [LinFlat.Below] using hsub

lemma binaryPlanePaletteAmbient {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] {A : LinFlat K U 3}
    (f : LinFlat K U 2 → ℝ) (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hq : Fintype.card K = 2) :
    (∀ p : A.Below 1, binaryCPlus (d p.1) ∨ binaryCMinus (d p.1)) ∨
      (∀ p : A.Below 1, binaryD (d p.1)) := by
  classical
  let e₁ := LinFlat.belowEquivSubspace A (t := 1)
  let e₂ := LinFlat.belowEquivSubspace A (t := 2)
  let fA : LinFlat K A.carrier 2 → ℝ := fun L => f (e₂.symm L).1
  let dA : LinFlat K A.carrier 1 → ℝ := fun p => d (e₁.symm p).1
  have hfA : ∀ L, fA L = ∑ p, dA p * pointIndicator p L := by
    intro L
    have hLambient : (e₂.symm L).1.carrier ≤ A.carrier := (e₂.symm L).2
    have hrestrict := binaryRestrictPointSum (K := K) (A := A)
      hLambient d
    have hreindex :
        (∑ p : A.Below 1,
          d p.1 * pointIndicator p.1 (e₂.symm L).1) =
          ∑ p : LinFlat K A.carrier 1,
            d (e₁.symm p).1 * pointIndicator (e₁.symm p).1 (e₂.symm L).1 := by
      apply Fintype.sum_equiv e₁
      intro p
      simp [e₁]
    calc
      fA L = f (e₂.symm L).1 := rfl
      _ = ∑ p : LinFlat K U 1,
          d p * pointIndicator p (e₂.symm L).1 := hf (e₂.symm L).1
      _ = ∑ p : A.Below 1,
          d p.1 * pointIndicator p.1 (e₂.symm L).1 := hrestrict
      _ = ∑ p : LinFlat K A.carrier 1,
          d (e₁.symm p).1 * pointIndicator (e₁.symm p).1 (e₂.symm L).1 := hreindex
      _ = ∑ p : LinFlat K A.carrier 1,
          dA p * pointIndicator p L := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [binaryBelowPointIndicator A L p]
  have hboolA : ∀ L, fA L = 0 ∨ fA L = 1 := by
    intro L
    exact hbool (e₂.symm L).1
  have hpalette := binaryPlanePalette (K := K) A.finrank_eq hq fA dA hfA hboolA
  rcases hpalette with hC | hD
  · left
    intro p
    simpa [dA, e₁] using hC (e₁ p)
  · right
    intro p
    simpa [dA, e₁] using hD (e₁ p)

lemma binaryCommonLineOfPlanes {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (A B : LinFlat K U 3) :
    ∃ L : LinFlat K U 2, L.carrier ≤ A.carrier ∧ L.carrier ≤ B.carrier := by
  classical
  by_cases hAB : A = B
  · subst B
    obtain ⟨L, _, hLA⟩ := LinFlat.exists_pred_subflat_between A
      (I := (⊥ : Submodule K U)) bot_le (by norm_num [finrank_bot])
    exact ⟨L, hLA, hLA⟩
  · let I : Submodule K U := A.carrier ⊓ B.carrier
    have hI_le_A : I ≤ A.carrier := inf_le_left
    have hI_le_B : I ≤ B.carrier := inf_le_right
    have hI_le_three : Module.finrank K I ≤ 3 := by
      simpa [I, A.finrank_eq] using Submodule.finrank_mono hI_le_A
    have hI_ge_two : 2 ≤ Module.finrank K I := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.carrier B.carrier
      have hsup_le : Module.finrank K (A.carrier ⊔ B.carrier : Submodule K U) ≤ 4 := by
        have hle : A.carrier ⊔ B.carrier ≤ (⊤ : Submodule K U) := le_top
        simpa [hU] using Submodule.finrank_mono hle
      have hsum' : Module.finrank K (A.carrier ⊔ B.carrier : Submodule K U) +
          Module.finrank K I = 6 := by
        simpa [I, A.finrank_eq, B.finrank_eq] using hsum
      omega
    have hI_lt_three : Module.finrank K I < 3 := by
      by_contra hnot
      have hIeq : Module.finrank K I = 3 := by omega
      have hI_eq_A : I = A.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hI_le_A
        simpa [A.finrank_eq] using hIeq
      have hA_le_B : A.carrier ≤ B.carrier := by
        intro x hx
        have hxI : x ∈ I := by simpa [hI_eq_A] using hx
        exact hxI.2
      have hAB' : A.carrier = B.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hA_le_B
        rw [A.finrank_eq, B.finrank_eq]
      exact hAB (LinFlat.ext hAB')
    have hIfin : Module.finrank K I = 2 := by omega
    let L : LinFlat K U 2 := { carrier := I, finrank_eq := hIfin }
    exact ⟨L, hI_le_A, hI_le_B⟩

lemma binaryPlaneTypeUniform {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (f : LinFlat K U 2 → ℝ) (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hq : Fintype.card K = 2) :
    ((∀ A : LinFlat K U 3, ∀ p : A.Below 1,
        binaryCPlus (d p.1) ∨ binaryCMinus (d p.1)) ∨
      (∀ A : LinFlat K U 3, ∀ p : A.Below 1, binaryD (d p.1))) := by
  classical
  have htype : ∀ A : LinFlat K U 3,
      (∀ p : A.Below 1, binaryCPlus (d p.1) ∨ binaryCMinus (d p.1)) ∨
        (∀ p : A.Below 1, binaryD (d p.1)) := by
    intro A
    exact binaryPlanePaletteAmbient (K := K) (A := A) f d hf hbool hq
  by_cases hex : ∃ A : LinFlat K U 3,
      ∀ p : A.Below 1, binaryCPlus (d p.1) ∨ binaryCMinus (d p.1)
  · left
    intro B pB
    rcases htype B with hCB | hDB
    · exact hCB pB
    · exfalso
      rcases hex with ⟨A, hCA⟩
      obtain ⟨L, hLA, hLB⟩ := binaryCommonLineOfPlanes (K := K) hU A B
      have hcardP : Fintype.card (L.Below 1) = 3 :=
        binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
      let : Nonempty (L.Below 1) := Fintype.card_pos_iff.mp (by rw [hcardP]; omega)
      let p : L.Below 1 := Classical.choice (inferInstance : Nonempty (L.Below 1))
      let pA : A.Below 1 := ⟨p.1, le_trans p.2 hLA⟩
      let pB' : B.Below 1 := ⟨p.1, le_trans p.2 hLB⟩
      have hCval := hCA pA
      have hDval := hDB pB'
      exact binaryCDisjointD (by simpa [pA, pB'] using hCval)
        (by simpa [pA, pB'] using hDval)
  · right
    intro A pA
    rcases htype A with hCA | hDA
    · exact False.elim (hex ⟨A, hCA⟩)
    · exact hDA pA

/-- In a 4-dimensional space, the dual annihilator identifies 3-flats with points of the dual
space. Used for the rank-four counts in the global incidence contradiction of the `J_2(4,2)`
base case. -/
def binaryFlatThreeDualEquivFour {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (hU : Module.finrank K U = 4) :
    LinFlat K U 3 ≃ LinFlat K (Module.Dual K U) 1 where
  toFun S := {
    carrier := S.carrier.dualAnnihilator
    finrank_eq := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S.carrier
      rw [S.finrank_eq, hU] at h
      omega
  }
  invFun T := {
    carrier := T.carrier.dualCoannihilator
    finrank_eq := by
      have h := Subspace.finrank_add_finrank_dualCoannihilator_eq T.carrier
      rw [T.finrank_eq, hU] at h
      omega
  }
  left_inv S := by
    apply LinFlat.ext
    exact Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv T := by
    apply LinFlat.ext
    exact Subspace.dualCoannihilator_dualAnnihilator_eq

lemma binaryCardFlatThreeOfFinrankFour {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) :
    Fintype.card (LinFlat K U 3) = 15 := by
  let : Finite (Module.Dual K U) :=
    Finite.of_injective (fun φ : Module.Dual K U => (φ : U → K))
      LinearMap.coe_injective
  let : Fintype (Module.Dual K U) := Fintype.ofFinite _
  rw [Fintype.card_congr (binaryFlatThreeDualEquivFour hU)]
  have h := binaryCardFlatOne (K := K) (U := Module.Dual K U)
    (r := 4) (by rw [Subspace.dual_finrank_eq, hU]) hq
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma binaryCardAboveThreeOfFinrankFour {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (p : LinFlat K U 1) (hq : Fintype.card K = 2) :
    Fintype.card (LinFlat.Above p 3) = 7 := by
  rw [LinFlat.card_above_eq_gaussianBinom_quotient (by omega) p]
  change Fintype.card (LinFlat K (U ⧸ p.carrier) 2) = 7
  have hquot : Module.finrank K (U ⧸ p.carrier) = 3 := by
    have h := LinFlat.finrank_quotient p
    rw [hU] at h
    norm_num at h ⊢
    exact h
  exact binaryCardFlatTwoOfFinrankThree (K := K) hquot hq

lemma binaryPlaneDOneSixCountAmbient {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] {A : LinFlat K U 3}
    (f : LinFlat K U 2 → ℝ) (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hq : Fintype.card K = 2)
    (hD : ∀ p : A.Below 1, binaryD (d p.1)) :
    Fintype.card {p : A.Below 1 // d p.1 = (1 : ℝ) / 6} = 4 := by
  classical
  let e₁ := LinFlat.belowEquivSubspace A (t := 1)
  let e₂ := LinFlat.belowEquivSubspace A (t := 2)
  let fA : LinFlat K A.carrier 2 → ℝ := fun L => f (e₂.symm L).1
  let dA : LinFlat K A.carrier 1 → ℝ := fun p => d (e₁.symm p).1
  have hfA : ∀ L, fA L = ∑ p, dA p * pointIndicator p L := by
    intro L
    have hLambient : (e₂.symm L).1.carrier ≤ A.carrier := (e₂.symm L).2
    have hrestrict := binaryRestrictPointSum (K := K) (A := A) hLambient d
    have hreindex :
        (∑ p : A.Below 1,
          d p.1 * pointIndicator p.1 (e₂.symm L).1) =
          ∑ p : LinFlat K A.carrier 1,
            d (e₁.symm p).1 * pointIndicator (e₁.symm p).1 (e₂.symm L).1 := by
      apply Fintype.sum_equiv e₁
      intro p
      simp [e₁]
    calc
      fA L = f (e₂.symm L).1 := rfl
      _ = ∑ p : LinFlat K U 1,
          d p * pointIndicator p (e₂.symm L).1 := hf (e₂.symm L).1
      _ = ∑ p : A.Below 1,
          d p.1 * pointIndicator p.1 (e₂.symm L).1 := hrestrict
      _ = ∑ p : LinFlat K A.carrier 1,
          d (e₁.symm p).1 * pointIndicator (e₁.symm p).1 (e₂.symm L).1 := hreindex
      _ = ∑ p : LinFlat K A.carrier 1,
          dA p * pointIndicator p L := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [binaryBelowPointIndicator A L p]
  have hboolA : ∀ L, fA L = 0 ∨ fA L = 1 := by
    intro L
    exact hbool (e₂.symm L).1
  have hDA : ∀ p : LinFlat K A.carrier 1, binaryD (dA p) := by
    intro p
    simpa [dA, e₁] using hD (e₁.symm p)
  have hcount := binaryPlaneDOneSixCount (K := K) A.finrank_eq hq fA dA hfA hboolA hDA
  let e : {p : A.Below 1 // d p.1 = (1 : ℝ) / 6} ≃
      {p : LinFlat K A.carrier 1 // dA p = (1 : ℝ) / 6} := {
    toFun := fun p => ⟨e₁ p.1, by simpa [dA, e₁] using p.2⟩
    invFun := fun p => ⟨e₁.symm p.1, by simpa [dA, e₁] using p.2⟩
    left_inv := by
      intro p
      apply Subtype.ext
      exact e₁.left_inv p.1
    right_inv := by
      intro p
      apply Subtype.ext
      exact e₁.right_inv p.1
  }
  rw [Fintype.card_congr e, hcount]

/-- Point-plane incidences counted from either side: pairs (3-flat `A`, point of `A`)
correspond to pairs (point `p`, 3-flat through `p`). -/
def binaryPlanePointSigmaEquiv {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] :
    (Σ A : LinFlat K U 3, A.Below 1) ≃
      (Σ p : LinFlat K U 1, LinFlat.Above p 3) where
  toFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  invFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  left_inv z := by
    cases z
    rfl
  right_inv z := by
    cases z
    rfl

lemma binaryDGlobalContradiction {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hD : ∀ A : LinFlat K U 3, ∀ p : A.Below 1, binaryD (d p.1)) : False := by
  classical
  let g : LinFlat K U 1 → ℝ := fun p => if d p = (1 : ℝ) / 6 then 1 else 0
  have hg : ∀ p : LinFlat K U 1, g p = 0 ∨ g p = 1 := by
    intro p
    by_cases h : d p = (1 : ℝ) / 6 <;> norm_num [g, h]
  have hplanes : Fintype.card (LinFlat K U 3) = 15 :=
    binaryCardFlatThreeOfFinrankFour (K := K) hU hq
  have hsumPlane :
      (∑ A : LinFlat K U 3, ∑ p : A.Below 1, g p.1) = (15 : ℝ) * 4 := by
    calc
      _ = ∑ A : LinFlat K U 3, (4 : ℝ) := by
        apply Finset.sum_congr rfl
        intro A hA
        have hgA : ∀ p : A.Below 1, g p.1 = 0 ∨ g p.1 = 1 := by
          intro p
          exact hg p.1
        have hlocal :
            (∑ p : A.Below 1, g p.1) =
              Fintype.card {p : A.Below 1 // d p.1 = (1 : ℝ) / 6} := by
          simpa [g] using binaryBooleanSumCard (fun p : A.Below 1 => g p.1) hgA
        rw [hlocal, binaryPlaneDOneSixCountAmbient (K := K) f d hf hbool hq (hD A)]
        norm_num
      _ = (15 : ℝ) * 4 := by simp [hplanes]
  have hsumReindex :
      (∑ A : LinFlat K U 3, ∑ p : A.Below 1, g p.1) =
        ∑ p : LinFlat K U 1, ∑ A : LinFlat.Above p 3, g p := by
    calc
      _ = ∑ z : (Σ A : LinFlat K U 3, A.Below 1), g z.2.1 :=
        (Fintype.sum_sigma'
          (fun (A : LinFlat K U 3) (p : A.Below 1) => g p.1)).symm
      _ = ∑ z : (Σ p : LinFlat K U 1, LinFlat.Above p 3), g z.1 := by
        apply Fintype.sum_equiv binaryPlanePointSigmaEquiv
        intro z
        rfl
      _ = _ := Fintype.sum_sigma'
        (fun (p : LinFlat K U 1) (_A : LinFlat.Above p 3) => g p)
  have hsumAbove :
      (∑ p : LinFlat K U 1, ∑ A : LinFlat.Above p 3, g p) =
        7 * (∑ p : LinFlat K U 1, g p) := by
    calc
      _ = ∑ p : LinFlat K U 1, (7 : ℝ) * g p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [binaryCardAboveThreeOfFinrankFour (K := K) hU p hq]
      _ = 7 * (∑ p : LinFlat K U 1, g p) := by rw [Finset.mul_sum]
  have hsumX : (∑ p : LinFlat K U 1, g p) =
      (Fintype.card {p : LinFlat K U 1 // g p = 1} : ℝ) :=
    binaryBooleanSumCard g hg
  have hEqR : (15 : ℝ) * 4 =
      7 * (Fintype.card {p : LinFlat K U 1 // g p = 1} : ℝ) := by
    calc
      (15 : ℝ) * 4 = ∑ A : LinFlat K U 3, ∑ p : A.Below 1, g p.1 := hsumPlane.symm
      _ = ∑ p : LinFlat K U 1, ∑ A : LinFlat.Above p 3, g p := hsumReindex
      _ = 7 * (∑ p : LinFlat K U 1, g p) := hsumAbove
      _ = 7 * (Fintype.card {p : LinFlat K U 1 // g p = 1} : ℝ) := by rw [hsumX]
  have hEqN : 15 * 4 =
      7 * Fintype.card {p : LinFlat K U 1 // g p = 1} := by exact_mod_cast hEqR
  omega

lemma binaryLineCoefficientSum {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (L : LinFlat K U 2) (d : LinFlat K U 1 → ℝ) :
    (∑ p : LinFlat K U 1, d p * pointIndicator p L) =
      ∑ p : L.Below 1, d p.1 := by
  classical
  let s : Finset (LinFlat K U 1) :=
    Finset.univ.filter (fun p => p.carrier ≤ L.carrier)
  have hs : (∑ p : LinFlat K U 1, d p * pointIndicator p L) =
      s.sum (fun p => d p * pointIndicator p L) := by
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro p hp
      simp [s] at hp ⊢
    · intro p hp
      have hnot : ¬p.carrier ≤ L.carrier := by simpa [s] using hp
      simp [pointIndicator, hnot]
    · intro p hp
      rfl
  rw [hs]
  have hsub : s.sum (fun p : LinFlat K U 1 => d p * pointIndicator p L) =
      ∑ p : {p : LinFlat K U 1 // p.carrier ≤ L.carrier},
        d p.1 * pointIndicator p.1 L := by
    exact Finset.sum_subtype s (by intro p; simp [s]) _
  calc
    _ = ∑ p : {p : LinFlat K U 1 // p.carrier ≤ L.carrier},
        d p.1 * pointIndicator p.1 L := hsub
    _ = ∑ p : L.Below 1, d p.1 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [pointIndicator, p.2]

lemma binaryCTripleArithmetic {a b c : ℝ}
    (ha : binaryCPlus a ∨ binaryCMinus a)
    (hb : binaryCPlus b ∨ binaryCMinus b)
    (hc : binaryCPlus c ∨ binaryCMinus c)
    (hsum : a + b + c = 0 ∨ a + b + c = 1) :
    (binaryCPlus a ∧ binaryCPlus b ∧ binaryCPlus c) ∨
      (binaryCMinus a ∧ binaryCMinus b ∧ binaryCMinus c) := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · rcases hc with hc | hc
      · exact Or.inl ⟨ha, hb, hc⟩
      · exfalso
        rcases ha with ha | ha | ha | ha <;>
          rcases hb with hb | hb | hb | hb <;>
          rcases hc with hc | hc | hc | hc <;>
          rcases hsum with hsum | hsum <;>
          norm_num [ha, hb, hc] at hsum
    · rcases hc with hc | hc
      · exfalso
        rcases ha with ha | ha | ha | ha <;>
          rcases hb with hb | hb | hb | hb <;>
          rcases hc with hc | hc | hc | hc <;>
          rcases hsum with hsum | hsum <;>
          norm_num [ha, hb, hc] at hsum
      · exfalso
        rcases ha with ha | ha | ha | ha <;>
          rcases hb with hb | hb | hb | hb <;>
          rcases hc with hc | hc | hc | hc <;>
          rcases hsum with hsum | hsum <;>
          norm_num [ha, hb, hc] at hsum
  · rcases hb with hb | hb
    · rcases hc with hc | hc
      · exfalso
        rcases ha with ha | ha | ha | ha <;>
          rcases hb with hb | hb | hb | hb <;>
          rcases hc with hc | hc | hc | hc <;>
          rcases hsum with hsum | hsum <;>
          norm_num [ha, hb, hc] at hsum
      · exfalso
        rcases ha with ha | ha | ha | ha <;>
          rcases hb with hb | hb | hb | hb <;>
          rcases hc with hc | hc | hc | hc <;>
          rcases hsum with hsum | hsum <;>
          norm_num [ha, hb, hc] at hsum
    · rcases hc with hc | hc
      · exfalso
        rcases ha with ha | ha | ha | ha <;>
          rcases hb with hb | hb | hb | hb <;>
          rcases hc with hc | hc | hc | hc <;>
          rcases hsum with hsum | hsum <;>
          norm_num [ha, hb, hc] at hsum
      · exact Or.inr ⟨ha, hb, hc⟩

lemma binaryLinePlaneExtension {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (L : LinFlat K U 2) : ∃ A : LinFlat K U 3, L.carrier ≤ A.carrier := by
  let W : LinFlat K U 4 := {
    carrier := ⊤
    finrank_eq := by rw [finrank_top]; exact hU
  }
  obtain ⟨A, hLA, _⟩ := LinFlat.exists_pred_subflat_between W
    (I := L.carrier) le_top (by rw [L.finrank_eq]; omega)
  exact ⟨A, hLA⟩

lemma binaryLineCClass {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2)
    (f : LinFlat K U 2 → ℝ) (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hC : ∀ A : LinFlat K U 3, ∀ p : A.Below 1,
      binaryCPlus (d p.1) ∨ binaryCMinus (d p.1))
    (L : LinFlat K U 2) :
    (∀ p : L.Below 1, binaryCPlus (d p.1)) ∨
      (∀ p : L.Below 1, binaryCMinus (d p.1)) := by
  classical
  obtain ⟨A, hLA⟩ := binaryLinePlaneExtension (K := K) hU L
  have hlineC : ∀ p : L.Below 1,
      binaryCPlus (d p.1) ∨ binaryCMinus (d p.1) := by
    intro p
    exact hC A ⟨p.1, le_trans p.2 hLA⟩
  have hsum : (∑ p : L.Below 1, d p.1) = 0 ∨
      (∑ p : L.Below 1, d p.1) = 1 := by
    rw [← binaryLineCoefficientSum (K := K) L d, ← hf L]
    exact hbool L
  have hcardP : Fintype.card (L.Below 1) = 3 :=
    binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
  let e : L.Below 1 ≃ Fin 3 := Fintype.equivFinOfCardEq hcardP
  have hsumFin : d (e.symm 0).1 + d (e.symm 1).1 + d (e.symm 2).1 = 0 ∨
      d (e.symm 0).1 + d (e.symm 1).1 + d (e.symm 2).1 = 1 := by
    have hsum' := hsum
    rw [Fintype.sum_equiv e
      (fun p : L.Below 1 => d p.1)
      (fun i : Fin 3 => d (e.symm i).1)
      (by intro p; simp)] at hsum'
    simpa [Fin.sum_univ_three] using hsum'
  have htriple := binaryCTripleArithmetic (hlineC (e.symm 0))
    (hlineC (e.symm 1)) (hlineC (e.symm 2)) hsumFin
  rcases htriple with hplus | hminus
  · left
    intro p
    obtain ⟨i, rfl⟩ := e.symm.surjective p
    fin_cases i
    · exact hplus.1
    · exact hplus.2.1
    · exact hplus.2.2
  · right
    intro p
    obtain ⟨i, rfl⟩ := e.symm.surjective p
    fin_cases i
    · exact hminus.1
    · exact hminus.2.1
    · exact hminus.2.2

lemma binaryCPlusDisjointCMinus {x : ℝ} :
    binaryCPlus x → binaryCMinus x → False := by
  intro hplus hminus
  rcases hplus with hplus | hplus | hplus | hplus <;>
    rcases hminus with hminus | hminus | hminus | hminus <;>
    linarith

lemma binaryAdjacentLinesMeetPoint {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] {L M : LinFlat K U 2}
    (hadj : LinFlat.Adjacent L M) :
    ∃ p : LinFlat K U 1, p.carrier ≤ L.carrier ∧ p.carrier ≤ M.carrier := by
  let I : Submodule K U := L.carrier ⊓ M.carrier
  have hIfin : Module.finrank K I = 1 := by
    simpa [I, LinFlat.Adjacent] using hadj
  let p : LinFlat K U 1 := { carrier := I, finrank_eq := hIfin }
  exact ⟨p, inf_le_left, inf_le_right⟩

lemma binaryCardAboveTwoOfFinrankFour {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (p : LinFlat K U 1) (hq : Fintype.card K = 2) :
    Fintype.card (LinFlat.Above p 2) = 7 := by
  rw [LinFlat.card_above_eq_gaussianBinom_quotient (by omega) p]
  change Fintype.card (LinFlat K (U ⧸ p.carrier) 1) = 7
  have hquot : Module.finrank K (U ⧸ p.carrier) = 3 := by
    have h := LinFlat.finrank_quotient p
    rw [hU] at h
    norm_num at h ⊢
    exact h
  have h := binaryCardFlatOne (K := K) (U := U ⧸ p.carrier)
    (r := 3) hquot hq
  norm_num [Finset.sum_range_succ] at h
  exact h

lemma binaryGlobalCClass {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2)
    (f : LinFlat K U 2 → ℝ) (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hC : ∀ A : LinFlat K U 3, ∀ p : A.Below 1,
      binaryCPlus (d p.1) ∨ binaryCMinus (d p.1)) :
    (∀ p : LinFlat K U 1, binaryCPlus (d p)) ∨
      (∀ p : LinFlat K U 1, binaryCMinus (d p)) := by
  classical
  have hlineType : ∀ L : LinFlat K U 2,
      (∀ p : L.Below 1, binaryCPlus (d p.1)) ∨
        (∀ p : L.Below 1, binaryCMinus (d p.1)) := by
    intro L
    exact binaryLineCClass (K := K) hU hq f d hf hbool hC L
  have hplusStep : ∀ {L M : LinFlat K U 2}, LinFlat.Adjacent L M →
      (∀ p : L.Below 1, binaryCPlus (d p.1)) →
        (∀ p : M.Below 1, binaryCPlus (d p.1)) := by
    intro L M hadj hL
    rcases hlineType M with hM | hM
    · exact hM
    · obtain ⟨p, hpL, hpM⟩ := binaryAdjacentLinesMeetPoint hadj
      exact False.elim (binaryCPlusDisjointCMinus (hL ⟨p, hpL⟩) (hM ⟨p, hpM⟩))
  have hminusStep : ∀ {L M : LinFlat K U 2}, LinFlat.Adjacent L M →
      (∀ p : L.Below 1, binaryCMinus (d p.1)) →
        (∀ p : M.Below 1, binaryCMinus (d p.1)) := by
    intro L M hadj hL
    rcases hlineType M with hM | hM
    · obtain ⟨p, hpL, hpM⟩ := binaryAdjacentLinesMeetPoint hadj
      exact False.elim (binaryCPlusDisjointCMinus (hM ⟨p, hpM⟩) (hL ⟨p, hpL⟩))
    · exact hM
  have hpropPlus : ∀ {L M : LinFlat K U 2},
      FiniteGraph.Walk (fun X Y : LinFlat K U 2 => LinFlat.Adjacent X Y) L M →
      (∀ p : L.Below 1, binaryCPlus (d p.1)) →
        (∀ p : M.Below 1, binaryCPlus (d p.1)) := by
    intro L M w
    induction w with
    | nil X => exact fun hX => hX
    | cons hxy _ ih =>
        intro hX
        apply ih
        exact hplusStep hxy hX
  have hpropMinus : ∀ {L M : LinFlat K U 2},
      FiniteGraph.Walk (fun X Y : LinFlat K U 2 => LinFlat.Adjacent X Y) L M →
      (∀ p : L.Below 1, binaryCMinus (d p.1)) →
        (∀ p : M.Below 1, binaryCMinus (d p.1)) := by
    intro L M w
    induction w with
    | nil X => exact fun hX => hX
    | cons hxy _ ih =>
        intro hX
        apply ih
        exact hminusStep hxy hX
  let W : LinFlat K U 4 := {
    carrier := ⊤
    finrank_eq := by rw [finrank_top]; exact hU
  }
  obtain ⟨A, hA, _⟩ := LinFlat.exists_pred_subflat_between W
    (I := (⊥ : Submodule K U)) bot_le (by norm_num)
  have hcardLines : Fintype.card (A.Below 2) = 7 :=
    binaryCardBelowTwoOfFinrankThree (K := K) (A := A) hq
  let : Nonempty (A.Below 2) := Fintype.card_pos_iff.mp (by rw [hcardLines]; omega)
  let L₀ : LinFlat K U 2 :=
    (Classical.choice (inferInstance : Nonempty (A.Below 2))).1
  rcases hlineType L₀ with hplus₀ | hminus₀
  · left
    intro p
    have hcard := binaryCardAboveTwoOfFinrankFour (K := K) hU p hq
    let : Nonempty (LinFlat.Above p 2) :=
      Fintype.card_pos_iff.mp (by rw [hcard]; omega)
    let H : LinFlat.Above p 2 := Classical.choice
      (inferInstance : Nonempty (LinFlat.Above p 2))
    have hwalk := LinFlat.walk_connected_adjacent L₀ H.1
    exact hpropPlus hwalk hplus₀ ⟨p, H.2⟩
  · right
    intro p
    have hcard := binaryCardAboveTwoOfFinrankFour (K := K) hU p hq
    let : Nonempty (LinFlat.Above p 2) :=
      Fintype.card_pos_iff.mp (by rw [hcard]; omega)
    let H : LinFlat.Above p 2 := Classical.choice
      (inferInstance : Nonempty (LinFlat.Above p 2))
    have hwalk := LinFlat.walk_connected_adjacent L₀ H.1
    exact hpropMinus hwalk hminus₀ ⟨p, H.2⟩

/-- Point-line incidences counted from either side: pairs (2-flat `L`, point of `L`) correspond
to pairs (point `p`, 2-flat through `p`). Used in the incidence count of the final
projective-space step. -/
def binaryLinePointSigmaEquiv {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] :
    (Σ L : LinFlat K U 2, L.Below 1) ≃
      (Σ p : LinFlat K U 1, LinFlat.Above p 2) where
  toFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  invFun z := ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
  left_inv z := by
    cases z
    rfl
  right_inv z := by
    cases z
    rfl

lemma binaryCardFlatTwoOfFinrankFour {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) :
    Fintype.card (LinFlat K U 2) = 35 := by
  classical
  have hpoints : Fintype.card (LinFlat K U 1) = 15 := by
    have h := binaryCardFlatOne (K := K) (U := U) (r := 4) hU hq
    norm_num [Finset.sum_range_succ] at h
    exact h
  have hsigma := Fintype.card_congr
    (binaryLinePointSigmaEquiv (K := K) (U := U))
  rw [Fintype.card_sigma, Fintype.card_sigma] at hsigma
  have hleft :
      (∑ L : LinFlat K U 2, Fintype.card (L.Below 1)) =
        3 * Fintype.card (LinFlat K U 2) := by
    calc
      _ = ∑ _L : LinFlat K U 2, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro L hL
        rw [binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq]
      _ = 3 * Fintype.card (LinFlat K U 2) := by
        simp [Nat.mul_comm]
  have hright :
      (∑ p : LinFlat K U 1, Fintype.card (LinFlat.Above p 2)) =
        7 * Fintype.card (LinFlat K U 1) := by
    calc
      _ = ∑ _p : LinFlat K U 1, (7 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [binaryCardAboveTwoOfFinrankFour (K := K) hU p hq]
      _ = 7 * Fintype.card (LinFlat K U 1) := by
        simp [Nat.mul_comm]
  have hcard : 3 * Fintype.card (LinFlat K U 2) =
      7 * Fintype.card (LinFlat K U 1) := by
    calc
      3 * Fintype.card (LinFlat K U 2) =
          ∑ L : LinFlat K U 2, Fintype.card (L.Below 1) := hleft.symm
      _ = ∑ p : LinFlat K U 1, Fintype.card (LinFlat.Above p 2) := hsigma
      _ = 7 * Fintype.card (LinFlat K U 1) := hright
  rw [hpoints] at hcard
  omega

/-- A coefficient value in `{0, 1}`. -/
def binaryZCoefficient (x : ℝ) : Prop := x = 0 ∨ x = 1

lemma binaryFinThreeCard (P : Fin 3 → Prop) [DecidablePred P] :
    Fintype.card {i : Fin 3 // P i} =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
        (if P 2 then 1 else 0) := by
  rw [Fintype.card_subtype, Finset.card_filter]
  rw [Fin.sum_univ_three]

lemma binaryCPlusLineZCard {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (L : LinFlat K U 2) (d : LinFlat K U 1 → ℝ)
    (hline : ∀ p : L.Below 1, binaryCPlus (d p.1))
    (hsum : (∑ p : L.Below 1, d p.1) = 0 ∨
      (∑ p : L.Below 1, d p.1) = 1)
    (hq : Fintype.card K = 2) :
    Fintype.card {p : L.Below 1 // binaryZCoefficient (d p.1)} = 1 ∨
      Fintype.card {p : L.Below 1 // binaryZCoefficient (d p.1)} = 3 := by
  classical
  have hcardP : Fintype.card (L.Below 1) = 3 :=
    binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
  let e : L.Below 1 ≃ Fin 3 := Fintype.equivFinOfCardEq hcardP
  have hsumFin : d (e.symm 0).1 + d (e.symm 1).1 + d (e.symm 2).1 = 0 ∨
      d (e.symm 0).1 + d (e.symm 1).1 + d (e.symm 2).1 = 1 := by
    have hsum' := hsum
    rw [Fintype.sum_equiv e
      (fun p : L.Below 1 => d p.1)
      (fun i : Fin 3 => d (e.symm i).1)
      (by intro p; simp)] at hsum'
    simpa [Fin.sum_univ_three] using hsum'
  have hcardEq :
      Fintype.card {p : L.Below 1 // binaryZCoefficient (d p.1)} =
        Fintype.card {i : Fin 3 // binaryZCoefficient (d (e.symm i).1)} := by
    let z : L.Below 1 → Prop := fun p => binaryZCoefficient (d p.1)
    let z' : Fin 3 → Prop := fun i => binaryZCoefficient (d (e.symm i).1)
    let ee : {p : L.Below 1 // z p} ≃ {i : Fin 3 // z' i} := {
      toFun := fun p => ⟨e p.1, by simpa [z, z'] using p.2⟩
      invFun := fun i => ⟨e.symm i.1, by simpa [z, z'] using i.2⟩
      left_inv := by
        intro p
        apply Subtype.ext
        exact e.left_inv p.1
      right_inv := by
        intro i
        apply Subtype.ext
        exact e.right_inv i.1
    }
    exact Fintype.card_congr ee
  rw [hcardEq]
  have hval (i : Fin 3) :
      d (e.symm i).1 = -(1 : ℝ) / 2 ∨ d (e.symm i).1 = 0 ∨
        d (e.symm i).1 = (1 : ℝ) / 2 ∨ d (e.symm i).1 = 1 := by
    exact hline (e.symm i)
  rcases hval 0 with h0 | h0 | h0 | h0 <;>
    rcases hval 1 with h1 | h1 | h1 | h1 <;>
  rcases hval 2 with h2 | h2 | h2 | h2 <;>
    rcases hsumFin with hsumFin | hsumFin
  all_goals
    try norm_num [h0, h1, h2] at hsumFin
  all_goals
    rw [binaryFinThreeCard]
    norm_num [binaryZCoefficient, h0, h1, h2]

lemma binaryCPlusLineZAll {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (L : LinFlat K U 2) (d : LinFlat K U 1 → ℝ)
    (hline : ∀ p : L.Below 1, binaryCPlus (d p.1))
    (hsum : (∑ p : L.Below 1, d p.1) = 0 ∨
      (∑ p : L.Below 1, d p.1) = 1)
    (hq : Fintype.card K = 2) {p q : L.Below 1}
    (hp : binaryZCoefficient (d p.1))
    (hqz : binaryZCoefficient (d q.1)) :
    p = q ∨ ∀ r : L.Below 1, binaryZCoefficient (d r.1) := by
  classical
  by_cases hpq : p = q
  · exact Or.inl hpq
  right
  have hcardZ := binaryCPlusLineZCard (K := K) L d hline hsum hq
  have hcardZne : Fintype.card {r : L.Below 1 //
      binaryZCoefficient (d r.1)} ≠ 1 := by
    intro hcard
    obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hcard
    apply hpq
    exact congrArg Subtype.val ((hr ⟨p, hp⟩).trans (hr ⟨q, hqz⟩).symm)
  have hcardZ3 : Fintype.card {r : L.Below 1 //
      binaryZCoefficient (d r.1)} = 3 := by
    have hle : Fintype.card {r : L.Below 1 //
        binaryZCoefficient (d r.1)} ≤ 3 := by
      calc
        _ ≤ Fintype.card (L.Below 1) := Fintype.card_subtype_le _
        _ = 3 := binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
    omega
  intro r
  by_contra hr
  have hlt : Fintype.card {s : L.Below 1 //
      binaryZCoefficient (d s.1)} < Fintype.card (L.Below 1) :=
    Fintype.card_subtype_lt hr
  rw [hcardZ3, binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq] at hlt
  omega

lemma binaryCPlusZAddClosed {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (d : LinFlat K U 1 → ℝ)
    (hline : ∀ L : LinFlat K U 2, ∀ p : L.Below 1,
      binaryCPlus (d p.1))
    (hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1)
    (hq : Fintype.card K = 2)
    {v w : U} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v + w ≠ 0)
    (hp : binaryZCoefficient
      (d ((linFlatOneEquivProjective (K := K) (U := U)).symm
        (Projectivization.mk K v hv))))
    (hwz : binaryZCoefficient
      (d ((linFlatOneEquivProjective (K := K) (U := U)).symm
        (Projectivization.mk K w hw)))) :
    binaryZCoefficient
      (d ((linFlatOneEquivProjective (K := K) (U := U)).symm
        (Projectivization.mk K (v + w) hvw))) := by
  let e := linFlatOneEquivProjective (K := K) (U := U)
  let p : LinFlat K U 1 := e.symm (Projectivization.mk K v hv)
  let q : LinFlat K U 1 := e.symm (Projectivization.mk K w hw)
  let r : LinFlat K U 1 := e.symm (Projectivization.mk K (v + w) hvw)
  have hp' : binaryZCoefficient (d p) := by
    simpa [p, e] using hp
  have hq' : binaryZCoefficient (d q) := by
    simpa [q, e] using hwz
  have hvp : v ∈ p.carrier := by
    change v ∈ (Projectivization.mk K v hv).submodule
    simp
  have hwq : w ∈ q.carrier := by
    change w ∈ (Projectivization.mk K w hw).submodule
    simp
  by_cases hpq : p = q
  · have hwP : w ∈ p.carrier := by simpa [hpq] using hwq
    have hvwP : v + w ∈ p.carrier := p.carrier.add_mem hvp hwP
    have hrle : r.carrier ≤ p.carrier := by
      change (Projectivization.mk K (v + w) hvw).submodule ≤ p.carrier
      exact (Submodule.span_singleton_le_iff_mem (v + w) p.carrier).2 hvwP
    have hreq : r = p := by
      apply LinFlat.ext
      apply Submodule.eq_of_le_of_finrank_eq hrle
      rw [r.finrank_eq, p.finrank_eq]
    change binaryZCoefficient (d r)
    rw [hreq]
    exact hp'
  · obtain ⟨L, hL, _⟩ := binarySpanPointPair p q hpq
    have hvL : v ∈ L.carrier := hL.1 hvp
    have hwL : w ∈ L.carrier := hL.2 hwq
    have hvwL : v + w ∈ L.carrier := L.carrier.add_mem hvL hwL
    have hrle : r.carrier ≤ L.carrier := by
      change (Projectivization.mk K (v + w) hvw).submodule ≤ L.carrier
      exact (Submodule.span_singleton_le_iff_mem (v + w) L.carrier).2 hvwL
    have hlineZ := binaryCPlusLineZAll (K := K) L d (hline L) (hsum L) hq
      (p := ⟨p, hL.1⟩) (q := ⟨q, hL.2⟩)
    have hsubne : (⟨p, hL.1⟩ : L.Below 1) ≠ ⟨q, hL.2⟩ := by
      intro h
      exact hpq (congrArg Subtype.val h)
    have hres := hlineZ hp' hq'
    rcases hres with heq | hall
    · exact False.elim (hsubne heq)
    · change binaryZCoefficient (d r)
      exact hall ⟨r, hrle⟩

lemma binaryCPlusZProjectiveSubspace {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K]
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hC : ∀ p : LinFlat K U 1, binaryCPlus (d p)) :
    ∃ Z : Projectivization.Subspace K U,
      ∀ P : Projectivization K U,
        P ∈ Z ↔ binaryZCoefficient (d
          ((linFlatOneEquivProjective (K := K) (U := U)).symm P)) := by
  classical
  have hline : ∀ L : LinFlat K U 2, ∀ p : L.Below 1,
      binaryCPlus (d p.1) := by
    intro L p
    exact hC p.1
  have hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1 := by
    intro L
    rw [← binaryLineCoefficientSum (K := K) L d, ← hf L]
    exact hbool L
  let e := linFlatOneEquivProjective (K := K) (U := U)
  let Z : Projectivization.Subspace K U := {
    carrier := {P | binaryZCoefficient (d (e.symm P))}
    mem_add' := by
      intro v w hv hw hvw hPv hPw
      change binaryZCoefficient (d (e.symm (Projectivization.mk K (v + w) hvw)))
      apply binaryCPlusZAddClosed (K := K) d hline hsum hq hv hw hvw
      · simpa [e] using hPv
      · simpa [e] using hPw
  }
  refine ⟨Z, ?_⟩
  intro P
  rfl

lemma binaryCPlusZCardLowerBound {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hC : ∀ p : LinFlat K U 1, binaryCPlus (d p)) :
    5 ≤ Fintype.card {p : LinFlat K U 1 //
      binaryZCoefficient (d p)} := by
  classical
  let z : LinFlat K U 1 → Prop := fun p => binaryZCoefficient (d p)
  let g : LinFlat K U 1 → ℝ := fun p => if z p then 1 else 0
  have hg : ∀ p : LinFlat K U 1, g p = 0 ∨ g p = 1 := by
    intro p
    by_cases hp : z p <;> simp [g, hp]
  have hline : ∀ L : LinFlat K U 2, ∀ p : L.Below 1,
      binaryCPlus (d p.1) := by
    intro L p
    exact hC p.1
  have hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1 := by
    intro L
    rw [← binaryLineCoefficientSum (K := K) L d, ← hf L]
    exact hbool L
  have hlineZ : ∀ L : LinFlat K U 2,
      0 < Fintype.card {p : L.Below 1 // z p.1} := by
    intro L
    have hcard := binaryCPlusLineZCard (K := K) L d (hline L) (hsum L) hq
    have hcard' : Fintype.card {p : L.Below 1 // z p.1} = 1 ∨
        Fintype.card {p : L.Below 1 // z p.1} = 3 := by
      simpa [z] using hcard
    rcases hcard' with hcard' | hcard' <;> rw [hcard'] <;> omega
  have hlineLower : ∀ L : LinFlat K U 2,
      (1 : ℝ) ≤ ∑ p : L.Below 1, g p.1 := by
    intro L
    have hgL : ∀ p : L.Below 1, g p.1 = 0 ∨ g p.1 = 1 := by
      intro p
      exact hg p.1
    have hsumL := binaryBooleanSumCard (fun p : L.Below 1 => g p.1) hgL
    have hpos : 0 < Fintype.card {p : L.Below 1 // g p.1 = 1} := by
      obtain ⟨p, hp⟩ := Fintype.card_pos_iff.mp (hlineZ L)
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨p, ?_⟩⟩
      simp [g, z, hp]
    have hone : 1 ≤ Fintype.card {p : L.Below 1 // g p.1 = 1} := by
      omega
    rw [hsumL]
    exact_mod_cast hone
  have hlines : Fintype.card (LinFlat K U 2) = 35 :=
    binaryCardFlatTwoOfFinrankFour (K := K) hU hq
  have htotalLower : (35 : ℝ) ≤
      ∑ L : LinFlat K U 2, ∑ p : L.Below 1, g p.1 := by
    calc
      (35 : ℝ) = ∑ _L : LinFlat K U 2, (1 : ℝ) := by simp [hlines]
      _ ≤ ∑ L : LinFlat K U 2, ∑ p : L.Below 1, g p.1 := by
        exact Finset.sum_le_sum (fun L hL => hlineLower L)
  have hsumReindex :
      (∑ L : LinFlat K U 2, ∑ p : L.Below 1, g p.1) =
        ∑ p : LinFlat K U 1, ∑ L : LinFlat.Above p 2, g p := by
    calc
      _ = ∑ z : (Σ L : LinFlat K U 2, L.Below 1), g z.2.1 :=
        (Fintype.sum_sigma'
          (fun (L : LinFlat K U 2) (p : L.Below 1) => g p.1)).symm
      _ = ∑ z : (Σ p : LinFlat K U 1, LinFlat.Above p 2), g z.1 := by
        apply Fintype.sum_equiv binaryLinePointSigmaEquiv
        intro z
        rfl
      _ = _ := Fintype.sum_sigma'
        (fun (p : LinFlat K U 1) (_L : LinFlat.Above p 2) => g p)
  have hsumAbove :
      (∑ p : LinFlat K U 1, ∑ L : LinFlat.Above p 2, g p) =
        7 * (∑ p : LinFlat K U 1, g p) := by
    calc
      _ = ∑ p : LinFlat K U 1, (7 : ℝ) * g p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [binaryCardAboveTwoOfFinrankFour (K := K) hU p hq]
      _ = 7 * (∑ p : LinFlat K U 1, g p) := by rw [Finset.mul_sum]
  have hsumZ : (∑ p : LinFlat K U 1, g p) =
      (Fintype.card {p : LinFlat K U 1 // z p} : ℝ) := by
    calc
      _ = (Fintype.card {p : LinFlat K U 1 // g p = 1} : ℝ) :=
        binaryBooleanSumCard g hg
      _ = (Fintype.card {p : LinFlat K U 1 // z p} : ℝ) := by
        let e : {p : LinFlat K U 1 // g p = 1} ≃
            {p : LinFlat K U 1 // z p} := {
          toFun := fun p => ⟨p.1, by simpa [g] using p.2⟩
          invFun := fun p => ⟨p.1, by simp [g, p.2]⟩
          left_inv := by intro p; rfl
          right_inv := by intro p; rfl
        }
        have hcard := Fintype.card_congr e
        exact_mod_cast hcard
  have hEqR : (35 : ℝ) ≤
      7 * (Fintype.card {p : LinFlat K U 1 // z p} : ℝ) := by
    calc
      (35 : ℝ) ≤ ∑ L : LinFlat K U 2, ∑ p : L.Below 1, g p.1 := htotalLower
      _ = ∑ p : LinFlat K U 1, ∑ L : LinFlat.Above p 2, g p := hsumReindex
      _ = 7 * (∑ p : LinFlat K U 1, g p) := hsumAbove
      _ = 7 * (Fintype.card {p : LinFlat K U 1 // z p} : ℝ) := by rw [hsumZ]
  have hEqN : 35 ≤ 7 * Fintype.card {p : LinFlat K U 1 // z p} := by
    exact_mod_cast hEqR
  have hcardz : Fintype.card {p : LinFlat K U 1 // z p} ≥ 5 := by omega
  simpa [z] using hcardz

lemma binaryCPlusZRankAtLeastThree {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K]
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hC : ∀ p : LinFlat K U 1, binaryCPlus (d p))
    (Z : Projectivization.Subspace K U)
    (hZ : ∀ P : Projectivization K U,
      P ∈ Z ↔ binaryZCoefficient (d
        ((linFlatOneEquivProjective (K := K) (U := U)).symm P)))
    (hcard : 5 ≤ Fintype.card {p : LinFlat K U 1 //
      binaryZCoefficient (d p)}) :
    3 ≤ Module.finrank K Z.submodule := by
  classical
  let z : LinFlat K U 1 → Prop := fun p => binaryZCoefficient (d p)
  let e := linFlatOneEquivProjective (K := K) (U := U)
  have hZ' : ∀ P : Projectivization K U, P ∈ Z ↔ z (e.symm P) := by
    intro P
    simpa [z, e] using hZ P
  have hline : ∀ L : LinFlat K U 2, ∀ p : L.Below 1,
      binaryCPlus (d p.1) := by
    intro L p
    exact hC p.1
  have hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1 := by
    intro L
    rw [← binaryLineCoefficientSum (K := K) L d, ← hf L]
    exact hbool L
  have hcard' : 5 ≤ Fintype.card {p : LinFlat K U 1 // z p} := by
    simpa [z] using hcard
  have hZW : (Z.submodule).projectivization = Z :=
    Projectivization.Subspace.submodule.symm_apply_apply Z
  have hpointW : ∀ p : LinFlat K U 1, z p → p.carrier ≤ Z.submodule := by
    intro p hp
    have hpZ : e p ∈ Z := (hZ' (e p)).2 (by simpa using hp)
    have hpZ' : e p ∈ (Z.submodule).projectivization := by
      rw [hZW]
      exact hpZ
    have hsub : (e p).submodule ≤ Z.submodule :=
      (Submodule.mem_projectivization_iff_submodule_le Z.submodule (e p)).1 hpZ'
    simpa [e, linFlatOneEquivProjective] using hsub
  have hcardgt : 1 < Fintype.card {p : LinFlat K U 1 // z p} := by omega
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card hcardgt
  have hpq' : p.1 ≠ q.1 := by
    intro h
    exact hpq (Subtype.ext h)
  obtain ⟨L, hL, _⟩ := binarySpanPointPair p.1 q.1 hpq'
  have hlineZ := binaryCPlusLineZAll (K := K) L d (hline L) (hsum L) hq
    (p := ⟨p.1, hL.1⟩) (q := ⟨q.1, hL.2⟩) p.2 q.2
  have hsubne : (⟨p.1, hL.1⟩ : L.Below 1) ≠ ⟨q.1, hL.2⟩ := by
    intro h
    have h' : p.1 = q.1 := congrArg (fun x : L.Below 1 => x.1) h
    exact hpq' h'
  have hlineAll : ∀ r : L.Below 1, z r.1 := by
    have hres := hlineZ
    rcases hres with heq | hall
    · exact False.elim (hsubne heq)
    · intro r
      simpa [z] using hall r
  have hout : ∃ r : {p : LinFlat K U 1 // z p},
      ¬r.1.carrier ≤ L.carrier := by
    by_contra hno
    have hno' : ∀ r : {p : LinFlat K U 1 // z p}, r.1.carrier ≤ L.carrier := by
      intro r
      by_contra hr
      exact hno ⟨r, hr⟩
    let j : {p : LinFlat K U 1 // z p} →
        {r : L.Below 1 // z r.1} := fun r =>
      ⟨⟨r.1, hno' r⟩, r.2⟩
    have hj : Function.Injective j := by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun x : L.Below 1 => x.1)
        (congrArg Subtype.val hab)
    have hcardj := Fintype.card_le_of_injective j hj
    let eLine : L.Below 1 ≃ {r : L.Below 1 // z r.1} := {
      toFun := fun r => ⟨r, hlineAll r⟩
      invFun := fun r => r.1
      left_inv := by intro r; rfl
      right_inv := by intro r; apply Subtype.ext; rfl
    }
    have hcardLine := Fintype.card_congr eLine
    rw [binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq] at hcardLine
    rw [← hcardLine] at hcardj
    omega
  obtain ⟨r, hrL⟩ := hout
  have hsupfin : Module.finrank K
      ((p.1).carrier ⊔ (q.1).carrier : Submodule K U) = 2 := by
    have hsumPQ := Submodule.finrank_sup_add_finrank_inf_eq (p.1).carrier (q.1).carrier
    rw [pointCarrier_inf_eq_bot_of_ne hpq', finrank_bot,
      p.1.finrank_eq, q.1.finrank_eq] at hsumPQ
    omega
  have hsupLeL : ((p.1).carrier ⊔ (q.1).carrier : Submodule K U) ≤ L.carrier :=
    sup_le hL.1 hL.2
  have hLsup : L.carrier = ((p.1).carrier ⊔ (q.1).carrier : Submodule K U) := by
    have heq : ((p.1).carrier ⊔ (q.1).carrier : Submodule K U) = L.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq hsupLeL
      rw [L.finrank_eq, hsupfin]
    exact heq.symm
  have hLW : L.carrier ≤ Z.submodule := by
    rw [hLsup]
    exact sup_le (hpointW p.1 p.2) (hpointW q.1 q.2)
  have hrW : r.1.carrier ≤ Z.submodule := hpointW r.1 r.2
  let I : Submodule K U := L.carrier ⊓ (r.1).carrier
  have hIle : Module.finrank K I ≤ 1 := by
    have hmono := Submodule.finrank_mono (show I ≤ (r.1).carrier from inf_le_right)
    simpa [I, r.1.finrank_eq] using hmono
  have hIzero : Module.finrank K I = 0 := by
    by_contra hnot
    have hIone : Module.finrank K I = 1 := by omega
    have hIeq : I = (r.1).carrier := by
      apply Submodule.eq_of_le_of_finrank_eq inf_le_right
      rw [hIone, r.1.finrank_eq]
    have hrL' : (r.1).carrier ≤ L.carrier := by
      intro x hx
      have hxI : x ∈ I := by simpa [hIeq] using hx
      exact hxI.1
    exact hrL hrL'
  have hsumDim := Submodule.finrank_sup_add_finrank_inf_eq L.carrier (r.1).carrier
  have hsumDim' : Module.finrank K
        (L.carrier ⊔ (r.1).carrier : Submodule K U) +
      Module.finrank K I = Module.finrank K L.carrier +
        Module.finrank K (r.1).carrier := by
    simpa [I] using hsumDim
  rw [L.finrank_eq, r.1.finrank_eq, hIzero] at hsumDim'
  have hsupfin' : Module.finrank K
      (L.carrier ⊔ (r.1).carrier : Submodule K U) = 3 := by
    omega
  have hsupLeW : (L.carrier ⊔ (r.1).carrier : Submodule K U) ≤ Z.submodule :=
    sup_le hLW hrW
  have hmono := Submodule.finrank_mono hsupLeW
  rw [hsupfin'] at hmono
  exact hmono

/-- The rank split in the global `C₊` case: the points with coefficient `0` or `1` form either
the whole projective space or a projective hyperplane. -/
lemma binaryCPlusZRankCase {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hC : ∀ p : LinFlat K U 1, binaryCPlus (d p))
    (Z : Projectivization.Subspace K U)
    (hZ : ∀ P : Projectivization K U,
      P ∈ Z ↔ binaryZCoefficient (d
        ((linFlatOneEquivProjective (K := K) (U := U)).symm P)))
    (hcard : 5 ≤ Fintype.card {p : LinFlat K U 1 //
      binaryZCoefficient (d p)}) :
    (∀ p : LinFlat K U 1, binaryZCoefficient (d p)) ∨
      ∃ π : LinFlat K U 3, ∀ p : LinFlat K U 1,
        binaryZCoefficient (d p) ↔ p.carrier ≤ π.carrier := by
  classical
  let e := linFlatOneEquivProjective (K := K) (U := U)
  have hZW : (Z.submodule).projectivization = Z :=
    Projectivization.Subspace.submodule.symm_apply_apply Z
  have hpointiff : ∀ p : LinFlat K U 1,
      binaryZCoefficient (d p) ↔ p.carrier ≤ Z.submodule := by
    intro p
    constructor
    · intro hp
      have hpZ : e p ∈ Z := (hZ (e p)).2 (by simpa [e] using hp)
      have hpZ' : e p ∈ (Z.submodule).projectivization := by
        rw [hZW]
        exact hpZ
      have hsub : (e p).submodule ≤ Z.submodule :=
        (Submodule.mem_projectivization_iff_submodule_le Z.submodule (e p)).1 hpZ'
      simpa [e, linFlatOneEquivProjective] using hsub
    · intro hp
      have hsub : (e p).submodule ≤ Z.submodule := by
        simpa [e, linFlatOneEquivProjective] using hp
      have hpZ' : e p ∈ (Z.submodule).projectivization :=
        (Submodule.mem_projectivization_iff_submodule_le Z.submodule (e p)).2 hsub
      have hpZ : e p ∈ Z := by
        rw [← hZW]
        exact hpZ'
      have hp' := (hZ (e p)).1 (by simpa [e] using hpZ)
      simpa [e] using hp'
  have hrank : 3 ≤ Module.finrank K Z.submodule :=
    binaryCPlusZRankAtLeastThree (K := K) hq f d hf hbool hC Z hZ hcard
  have hupper : Module.finrank K Z.submodule ≤ 4 := by
    have hmono := Submodule.finrank_mono (show Z.submodule ≤ (⊤ : Submodule K U) from le_top)
    simpa [finrank_top, hU] using hmono
  have hrankCases : Module.finrank K Z.submodule = 3 ∨
      Module.finrank K Z.submodule = 4 := by omega
  rcases hrankCases with hrank3 | hrank4
  · right
    let π : LinFlat K U 3 := {
      carrier := Z.submodule
      finrank_eq := hrank3
    }
    refine ⟨π, ?_⟩
    intro p
    simpa [π] using hpointiff p
  · left
    have htop : Z.submodule = (⊤ : Submodule K U) := by
      apply Submodule.eq_top_of_finrank_eq
      simpa [hU] using hrank4
    intro p
    apply (hpointiff p).2
    rw [htop]
    exact le_top

/-- The full-space case of the binary `C₊` case.  The line sum forbids two coefficients
equal to one, so the coefficient vector is either zero or a single point, and `f` is trivial. -/
lemma binaryCPlusRankFourClassification {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hAll : ∀ p : LinFlat K U 1, binaryZCoefficient (d p)) :
    IsTrivial hU f := by
  classical
  have hcoeff : ∀ p : LinFlat K U 1, d p = 0 ∨ d p = 1 := by
    intro p
    simpa [binaryZCoefficient] using hAll p
  have hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1 := by
    intro L
    rw [← binaryLineCoefficientSum (K := K) L d, ← hf L]
    exact hbool L
  have hone_pair : ∀ {p q : LinFlat K U 1}, d p = 1 → d q = 1 → p = q := by
    intro p q hp hqv
    by_contra hpq
    obtain ⟨L, hL, _⟩ := binarySpanPointPair p q hpq
    let pL : L.Below 1 := ⟨p, hL.1⟩
    let qL : L.Below 1 := ⟨q, hL.2⟩
    have hpLqL : pL ≠ qL := by
      intro heq
      exact hpq (congrArg Subtype.val heq)
    let s : Finset (L.Below 1) := {pL, qL}
    have hs : s ⊆ (Finset.univ : Finset (L.Below 1)) := by
      intro r hr
      simp [s] at hr
      rcases hr with rfl | rfl <;> simp
    have hnonneg : ∀ r ∈ (Finset.univ : Finset (L.Below 1)), r ∉ s →
        0 ≤ d r.1 := by
      intro r hr hrs
      rcases hcoeff r.1 with h0 | h1
      · simp [h0]
      · simp [h1]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : L.Below 1 => d r.1)
      hs hnonneg
    have hsumS : s.sum (fun r => d r.1) = d p + d q := by
      have hsumS' : s.sum (fun r => d r.1) = d pL.1 + d qL.1 := by
        rw [show s = insert pL ({qL} : Finset (L.Below 1)) by rfl,
          Finset.sum_insert]
        · simp
        · simp [hpLqL]
      simpa [pL, qL] using hsumS'
    have hle' : d p + d q ≤ ∑ r : L.Below 1, d r.1 := by
      calc
        d p + d q = s.sum (fun r => d r.1) := hsumS.symm
        _ ≤ (Finset.univ : Finset (L.Below 1)).sum (fun r => d r.1) := hle
        _ = ∑ r : L.Below 1, d r.1 := by rfl
    have hsumL := hsum L
    rcases hsumL with hsumL | hsumL <;> nlinarith [hle']
  by_cases hzero : ∀ p : LinFlat K U 1, d p = 0
  · exact Or.inr (Or.inl (by
      funext L
      rw [hf L]
      apply Finset.sum_eq_zero
      intro p hp
      rw [hzero p]
      simp))
  · obtain ⟨p, hp⟩ : ∃ p : LinFlat K U 1, d p = 1 := by
      by_contra hnone
      apply hzero
      intro p
      rcases hcoeff p with h0 | h1
      · exact h0
      · exact False.elim (hnone ⟨p, h1⟩)
    refine Or.inr (Or.inr (Or.inl ⟨p, Or.inl ?_⟩))
    funext L
    rw [hf L]
    have hd : ∀ q : LinFlat K U 1, d q = if q = p then 1 else 0 := by
      intro q
      by_cases hqp : q = p
      · simp [hqp, hp]
      · rcases hcoeff q with h0 | h1
        · simp [hqp, h0]
        · exact False.elim (hqp (hone_pair h1 hp))
    simp_rw [hd]
    simp

lemma binaryOneCoefficientUnique {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (L : LinFlat K U 2) (d : LinFlat K U 1 → ℝ)
    (hcoeff : ∀ p : L.Below 1, d p.1 = 0 ∨ d p.1 = 1)
    (hsum : (∑ p : L.Below 1, d p.1) = 0 ∨
      (∑ p : L.Below 1, d p.1) = 1) :
    ∀ {p q : L.Below 1}, d p.1 = 1 → d q.1 = 1 → p = q := by
  classical
  intro p q hp hqv
  by_contra hpq
  let s : Finset (L.Below 1) := {p, q}
  have hs : s ⊆ (Finset.univ : Finset (L.Below 1)) := by
    intro r hr
    simp [s] at hr
    rcases hr with rfl | rfl <;> simp
  have hnonneg : ∀ r ∈ (Finset.univ : Finset (L.Below 1)), r ∉ s →
      0 ≤ d r.1 := by
    intro r hr hrs
    rcases hcoeff r with h0 | h1
    · simp [h0]
    · simp [h1]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun r : L.Below 1 => d r.1) hs hnonneg
  have hsumS : s.sum (fun r => d r.1) = d p.1 + d q.1 := by
    have hsumS' : s.sum (fun r => d r.1) = d p.1 + d q.1 := by
      rw [show s = insert p ({q} : Finset (L.Below 1)) by rfl,
        Finset.sum_insert]
      · simp
      · simp [hpq]
    simpa using hsumS'
  have hle' : d p.1 + d q.1 ≤ ∑ r : L.Below 1, d r.1 := by
    calc
      d p.1 + d q.1 = s.sum (fun r => d r.1) := hsumS.symm
      _ ≤ (Finset.univ : Finset (L.Below 1)).sum (fun r => d r.1) := hle
      _ = ∑ r : L.Below 1, d r.1 := by rfl
  rcases hsum with hsumL | hsumL <;> nlinarith [hle']

lemma binaryCPlusInsideLineCard {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K]
    (hq : Fintype.card K = 2) (p : LinFlat K U 1)
    (π : LinFlat K U 3) (hpπ : p.carrier ≤ π.carrier) :
    Fintype.card {L : LinFlat.Above p 2 // L.1.carrier ≤ π.carrier} = 3 := by
  classical
  let e₁ := LinFlat.belowEquivSubspace π (t := 1)
  let e₂ := LinFlat.belowEquivSubspace π (t := 2)
  let pπ : LinFlat K π.carrier 1 := e₁ ⟨p, hpπ⟩
  let e : {L : LinFlat.Above p 2 // L.1.carrier ≤ π.carrier} ≃
      LinFlat.Above pπ 2 := {
    toFun := fun L => ⟨e₂ ⟨L.1.1, L.2⟩, by
      intro x hx
      change (x : U) ∈ p.carrier at hx
      change (x : U) ∈ L.1.1.carrier
      exact L.1.2 hx⟩
    invFun := fun L => ⟨⟨(e₂.symm L.1).1, by
      intro x hx
      let xπ : π.carrier := ⟨x, hpπ hx⟩
      have hxπ : xπ ∈ L.1.carrier := by
        apply L.2
        exact hx
      change x ∈ (e₂.symm L.1).1.carrier
      exact ⟨xπ, hxπ, rfl⟩⟩, (e₂.symm L.1).2⟩
    left_inv := by
      intro L
      apply Subtype.ext
      apply Subtype.ext
      apply LinFlat.ext
      exact congrArg (fun T : π.Below 2 => T.1.carrier)
        (e₂.symm_apply_apply ⟨L.1.1, L.2⟩)
    right_inv := by
      intro L
      apply Subtype.ext
      apply LinFlat.ext
      exact congrArg (fun T : LinFlat K π.carrier 2 => T.carrier)
        (e₂.apply_symm_apply L.1)
  }
  rw [Fintype.card_congr e]
  simpa [LinFlat.Above] using binaryCardAboveTwoOfFinrankThree
    (K := K) π.finrank_eq pπ hq

lemma binaryLineHyperplaneMeetPoint {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (L : LinFlat K U 2) (π : LinFlat K U 3)
    (hnot : ¬ L.carrier ≤ π.carrier) :
    ∃! p : L.Below 1, p.1.carrier ≤ π.carrier := by
  classical
  let I : Submodule K U := L.carrier ⊓ π.carrier
  have hIle : Module.finrank K I ≤ 2 := by
    have hmono := Submodule.finrank_mono (show I ≤ L.carrier from inf_le_left)
    simpa [I, L.finrank_eq] using hmono
  have hIne2 : Module.finrank K I ≠ 2 := by
    intro hI2
    have hIeql : I = L.carrier := by
      apply Submodule.eq_of_le_of_finrank_eq inf_le_left
      rw [hI2, L.finrank_eq]
    apply hnot
    intro x hx
    have hxI : x ∈ I := by simpa [hIeql] using hx
    exact hxI.2
  have hIpos : 0 < Module.finrank K I := by
    by_contra hIpos
    have hIzero : Module.finrank K I = 0 := by omega
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq L.carrier π.carrier
    rw [L.finrank_eq, π.finrank_eq, hIzero] at hsum
    have hmono := Submodule.finrank_mono
      (show L.carrier ⊔ π.carrier ≤ (⊤ : Submodule K U) from le_top)
    rw [finrank_top, hU] at hmono
    omega
  have hIone : Module.finrank K I = 1 := by omega
  let r : LinFlat K U 1 := { carrier := I, finrank_eq := hIone }
  let p : L.Below 1 := ⟨r, by
    change I ≤ L.carrier
    exact inf_le_left⟩
  have hp : p.1.carrier ≤ π.carrier := by
    change I ≤ π.carrier
    exact inf_le_right
  refine ⟨p, hp, ?_⟩
  intro q hq
  apply Subtype.ext
  apply LinFlat.ext
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    change x ∈ I
    exact ⟨q.2 hx, hq hx⟩
  · rw [q.1.finrank_eq, r.finrank_eq]

lemma binaryLineHyperplaneCoefficientSum {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (L : LinFlat K U 2) (π : LinFlat K U 3)
    (hnot : ¬ L.carrier ≤ π.carrier) (d : LinFlat K U 1 → ℝ) (b a : ℝ)
    (hin : ∀ p : L.Below 1, p.1.carrier ≤ π.carrier → d p.1 = b)
    (hout : ∀ p : L.Below 1, ¬p.1.carrier ≤ π.carrier → d p.1 = a) :
    (∑ p : L.Below 1, d p.1) = b + 2 * a := by
  classical
  obtain ⟨p, hp, huniq⟩ := binaryLineHyperplaneMeetPoint (K := K) hU L π hnot
  have hcardP : Fintype.card (L.Below 1) = 3 :=
    binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
  let e : L.Below 1 ≃ Fin 3 := Fintype.equivFinOfCardEq hcardP
  obtain ⟨i, rfl⟩ := e.symm.surjective p
  have hval (j : Fin 3) : d (e.symm j).1 = if j = i then b else a := by
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
      exact hin _ hp
    · have hnotj : ¬(e.symm j).1.carrier ≤ π.carrier := by
        intro hj
        have heq : e.symm j = e.symm i := huniq (e.symm j) hj
        exact hji (e.symm.injective heq)
      rw [ite_eq_right hji]
      exact hout _ hnotj
  calc
    (∑ p : L.Below 1, d p.1) =
        d (e.symm 0).1 + d (e.symm 1).1 + d (e.symm 2).1 := by
      rw [Fintype.sum_equiv e
        (fun p : L.Below 1 => d p.1)
        (fun j : Fin 3 => d (e.symm j).1)
        (by intro p; simp)]
      simp [Fin.sum_univ_three]
    _ = b + 2 * a := by
      fin_cases i <;> simp [hval] <;> ring

lemma binaryLineSumThree {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hq : Fintype.card K = 2)
    (L : LinFlat K U 2) (d : LinFlat K U 1 → ℝ)
    (p q r : L.Below 1) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (∑ s : L.Below 1, d s.1) = d p.1 + d q.1 + d r.1 := by
  classical
  have hcard : Fintype.card (L.Below 1) = 3 :=
    binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
  have hsetcard : ({p, q, r} : Finset (L.Below 1)).card = 3 := by
    simp [hpq, hpr, hqr]
  have huniv : ({p, q, r} : Finset (L.Below 1)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le
    · simp
    · have hunivcard : (Finset.univ : Finset (L.Below 1)).card = 3 := by
        simpa using hcard
      omega
  rw [← huniv]
  simp [hpq, hpr, hqr, add_left_comm, add_comm]

lemma binaryLineThirdPoint {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hq : Fintype.card K = 2)
    (L : LinFlat K U 2) (p q : L.Below 1) (hpq : p ≠ q) :
    ∃! r : L.Below 1, r ≠ p ∧ r ≠ q := by
  classical
  let E := {r : L.Below 1 // r = p ∨ r = q}
  let e : E ≃ Fin 2 :=
    { toFun := fun r => if r.1 = p then 0 else 1
      invFun := fun i => if i = 0 then ⟨p, Or.inl rfl⟩ else ⟨q, Or.inr rfl⟩
      left_inv := by
        intro r
        rcases r.2 with hr | hr
        · apply Subtype.ext
          simp [hr]
        · have hrp : ¬r.1 = p := by
            intro h
            exact hpq (h.symm.trans hr)
          apply Subtype.ext
          simpa [hrp] using hr.symm
      right_inv := by
        intro i
        fin_cases i <;> simp [Ne.symm hpq] }
  have hpair : Fintype.card E = 2 := by
    rw [Fintype.card_congr e]
    simp
  have hcomp := Fintype.card_subtype_compl
    (fun r : L.Below 1 => r = p ∨ r = q)
  have hcard : Fintype.card (L.Below 1) = 3 :=
    binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
  have hthird : Fintype.card {r : L.Below 1 // ¬(r = p ∨ r = q)} = 1 := by
    rw [hcard, hpair] at hcomp
    exact hcomp
  obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hthird
  refine ⟨r.1, ?_, ?_⟩
  · exact ⟨by
      intro h
      exact r.2 (Or.inl h), by
      intro h
      exact r.2 (Or.inr h)⟩
  · intro s hs
    have hsnot : ¬(s = p ∨ s = q) := by
      intro h
      rcases h with h | h
      · exact hs.1 h
      · exact hs.2 h
    have hs' : (⟨s, hsnot⟩ : {r : L.Below 1 // ¬(r = p ∨ r = q)}) = r := hr _
    exact congrArg Subtype.val hs'

lemma binaryCPlusRankThreeNoInsideOne {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (d : LinFlat K U 1 → ℝ)
    (hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1)
    (π : LinFlat K U 3)
    (hinside : ∀ p : LinFlat K U 1,
      p.carrier ≤ π.carrier → d p = 0 ∨ d p = 1)
    (houtside : ∀ p : LinFlat K U 1,
      ¬p.carrier ≤ π.carrier → d p = (-1 : ℝ) / 2 ∨ d p = (1 : ℝ) / 2) :
    ∀ p : LinFlat K U 1, p.carrier ≤ π.carrier → d p = 0 := by
  classical
  intro p hpπ
  rcases hinside p hpπ with hp0 | hp1
  · exact hp0
  · have hcardAll : Fintype.card (LinFlat.Above p 2) = 7 :=
      binaryCardAboveTwoOfFinrankFour (K := K) hU p hq
    have hcardIn : Fintype.card {L : LinFlat.Above p 2 //
        L.1.carrier ≤ π.carrier} = 3 :=
    binaryCPlusInsideLineCard (K := K) hq p π hpπ
    have hcomp := Fintype.card_subtype_compl
      (fun L : LinFlat.Above p 2 => L.1.carrier ≤ π.carrier)
    have hcardOut : Fintype.card {L : LinFlat.Above p 2 //
        ¬L.1.carrier ≤ π.carrier} = 4 := by
      rw [hcardAll, hcardIn] at hcomp
      omega
    have hminusOnLine : ∀ L : {L : LinFlat.Above p 2 //
        ¬L.1.carrier ≤ π.carrier},
        ∃ q : L.1.1.Below 1,
          ¬q.1.carrier ≤ π.carrier ∧ d q.1 = (-1 : ℝ) / 2 := by
      intro L
      obtain ⟨s, hsπ, hsuniq⟩ := binaryLineHyperplaneMeetPoint
        (K := K) hU L.1.1 π L.2
      let pL : L.1.1.Below 1 := ⟨p, L.1.2⟩
      by_contra hnone
      have hin : ∀ r : L.1.1.Below 1,
          r.1.carrier ≤ π.carrier → d r.1 = 1 := by
        intro r hr
        have hrp : r = pL := by
          exact (hsuniq r hr).trans (hsuniq pL hpπ).symm
        simpa [hrp] using hp1
      have hout : ∀ r : L.1.1.Below 1,
          ¬r.1.carrier ≤ π.carrier → d r.1 = (1 : ℝ) / 2 := by
        intro r hr
        rcases houtside r.1 hr with hneg | hpos
        · by_contra hne
          exact hnone ⟨r, hr, hneg⟩
        · exact hpos
      have hsumL := binaryLineHyperplaneCoefficientSum
        (K := K) hU hq L.1.1 π L.2 d 1 ((1 : ℝ) / 2) hin hout
      rcases hsum L.1.1 with hzero | hone
      · nlinarith [hsumL]
      · nlinarith [hsumL]
    have hcardgt : 1 < Fintype.card {L : LinFlat.Above p 2 //
        ¬L.1.carrier ≤ π.carrier} := by rw [hcardOut]; omega
    obtain ⟨L, M, hLM⟩ := Fintype.exists_pair_of_one_lt_card hcardgt
    obtain ⟨qL, hqLπ, hqLminus⟩ := hminusOnLine L
    obtain ⟨qM, hqMπ, hqMminus⟩ := hminusOnLine M
    have hpqL : p ≠ qL.1 := by
      intro heq
      apply hqLπ
      simpa [heq] using hpπ
    have hpqM : p ≠ qM.1 := by
      intro heq
      apply hqMπ
      simpa [heq] using hpπ
    have hqLqM : qL.1 ≠ qM.1 := by
      intro heq
      apply hLM
      obtain ⟨R, hR, hRuniq⟩ := binarySpanPointPair p qL.1 hpqL
      have hL := hRuniq L.1.1 ⟨L.1.2, qL.2⟩
      have hM := hRuniq M.1.1 ⟨M.1.2, by simpa [heq] using qM.2⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hL.trans hM.symm
    obtain ⟨N, hN, _hNuniq⟩ := binarySpanPointPair qL.1 qM.1 hqLqM
    have hNπ : ¬N.carrier ≤ π.carrier := by
      intro hNπ
      exact hqLπ (le_trans hN.1 hNπ)
    obtain ⟨s, hsπ, hsuniq⟩ := binaryLineHyperplaneMeetPoint
      (K := K) hU N π hNπ
    let qLN : N.Below 1 := ⟨qL.1, hN.1⟩
    let qMN : N.Below 1 := ⟨qM.1, hN.2⟩
    have hqLNs : qLN ≠ s := by
      intro heq
      have heq' : qL.1.carrier = s.1.carrier := by
        simpa [qLN] using congrArg (fun t : N.Below 1 => t.1.carrier) heq
      apply hqLπ
      rw [heq']
      exact hsπ
    have hqMNs : qMN ≠ s := by
      intro heq
      have heq' : qM.1.carrier = s.1.carrier := by
        simpa [qMN] using congrArg (fun t : N.Below 1 => t.1.carrier) heq
      apply hqMπ
      rw [heq']
      exact hsπ
    have hqLNM : qLN ≠ qMN := by
      intro heq
      exact hqLqM (congrArg Subtype.val heq)
    have hsumN := hsum N
    rw [binaryLineSumThree (K := K) hq N d qLN qMN s hqLNM hqLNs hqMNs] at hsumN
    have hsval : d s.1 = 0 ∨ d s.1 = 1 := hinside s.1 hsπ
    have hsone : d s.1 = 1 := by
      rcases hsumN with hzero | hone <;>
        rcases hsval with hs0 | hs1 <;>
        nlinarith [hqLminus, hqMminus]
    have hpN : ¬p.carrier ≤ N.carrier := by
      intro hpN
      obtain ⟨R, hR, hRuniq⟩ := binarySpanPointPair p qL.1 hpqL
      have hN' := hRuniq N ⟨hpN, hN.1⟩
      have hL' := hRuniq L.1.1 ⟨L.1.2, qL.2⟩
      have hNL : N = L.1.1 := hN'.trans hL'.symm
      obtain ⟨R', hR', hR'uniq⟩ := binarySpanPointPair p qM.1 hpqM
      have hM' := hR'uniq M.1.1 ⟨M.1.2, qM.2⟩
      have hL'' := hR'uniq L.1.1 ⟨L.1.2, by
        rw [← hNL]
        exact hN.2⟩
      apply hLM
      apply Subtype.ext
      apply Subtype.ext
      exact hL''.trans hM'.symm
    have hps : p ≠ s.1 := by
      intro hps
      apply hpN
      simpa [hps] using s.2
    obtain ⟨P, hP, _hPuniq⟩ := binarySpanPointPair p s.1 hps
    have hsupLe : (p.carrier ⊔ s.1.carrier : Submodule K U) ≤ P.carrier :=
      sup_le hP.1 hP.2
    have hsupfin : Module.finrank K (p.carrier ⊔ s.1.carrier : Submodule K U) = 2 := by
      have hsumDim := Submodule.finrank_sup_add_finrank_inf_eq p.carrier s.1.carrier
      rw [pointCarrier_inf_eq_bot_of_ne hps, finrank_bot,
        p.finrank_eq, s.1.finrank_eq] at hsumDim
      omega
    have hPspan : P.carrier = p.carrier ⊔ s.1.carrier := by
      have hEq : p.carrier ⊔ s.1.carrier = P.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq hsupLe
        rw [P.finrank_eq, hsupfin]
      exact hEq.symm
    have hPπ : P.carrier ≤ π.carrier := by
      rw [hPspan]
      exact sup_le hpπ hsπ
    let pP : P.Below 1 := ⟨p, hP.1⟩
    let sP : P.Below 1 := ⟨s.1, hP.2⟩
    have hcoeffP : ∀ r : P.Below 1, d r.1 = 0 ∨ d r.1 = 1 := by
      intro r
      exact hinside r.1 (le_trans r.2 hPπ)
    have hsumP := hsum P
    have huniqOne := binaryOneCoefficientUnique (K := K) P d hcoeffP hsumP
      (p := pP) (q := sP) hp1 hsone
    have hneq : pP ≠ sP := by
      intro heq
      exact hps (congrArg Subtype.val heq)
    exact False.elim (hneq huniqOne)

lemma binaryCPlusRankThreeOutsideMinusUnique {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (d : LinFlat K U 1 → ℝ)
    (hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1)
    (π : LinFlat K U 3)
    (hzero : ∀ p : LinFlat K U 1,
      p.carrier ≤ π.carrier → d p = 0) :
    ∀ {q r : LinFlat K U 1},
      ¬q.carrier ≤ π.carrier → d q = (-1 : ℝ) / 2 →
      ¬r.carrier ≤ π.carrier → d r = (-1 : ℝ) / 2 → q = r := by
  classical
  intro q r hqπ hqminus hrπ hrminus
  by_contra hqr
  obtain ⟨L, hL, _hLuniq⟩ := binarySpanPointPair q r hqr
  have hLπ : ¬L.carrier ≤ π.carrier := by
    intro hLπ
    exact hqπ (le_trans hL.1 hLπ)
  obtain ⟨s, hsπ, _hsuniq⟩ := binaryLineHyperplaneMeetPoint
    (K := K) hU L π hLπ
  let qL : L.Below 1 := ⟨q, hL.1⟩
  let rL : L.Below 1 := ⟨r, hL.2⟩
  have hqLs : qL ≠ s := by
    intro heq
    have heq' : q.carrier = s.1.carrier := by
      simpa [qL] using congrArg (fun t : L.Below 1 => t.1.carrier) heq
    exact hqπ (by rw [heq']; exact hsπ)
  have hrLs : rL ≠ s := by
    intro heq
    have heq' : r.carrier = s.1.carrier := by
      simpa [rL] using congrArg (fun t : L.Below 1 => t.1.carrier) heq
    exact hrπ (by rw [heq']; exact hsπ)
  have hqrL : qL ≠ rL := by
    intro heq
    exact hqr (congrArg Subtype.val heq)
  have hsumL := hsum L
  rw [binaryLineSumThree (K := K) hq L d qL rL s hqrL hqLs hrLs] at hsumL
  have hs0 : d s.1 = 0 := hzero s.1 hsπ
  rcases hsumL with hzeroL | honeL <;>
    nlinarith [hqminus, hrminus, hs0]

/-- The hyperplane case of the binary `C₊` case.  The three points on every line, together
with the unique `-1/2` point outside the hyperplane when it exists, give the two configurations of
the exposition, and `f` is trivial. -/
lemma binaryCPlusRankThreeClassification {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hC : ∀ p : LinFlat K U 1, binaryCPlus (d p))
    (π : LinFlat K U 3)
    (hZπ : ∀ p : LinFlat K U 1,
      binaryZCoefficient (d p) ↔ p.carrier ≤ π.carrier) :
    IsTrivial hU f := by
  classical
  have hlineSum : ∀ L : LinFlat K U 2,
      f L = ∑ p : L.Below 1, d p.1 := by
    intro L
    rw [hf L, binaryLineCoefficientSum]
  have hsum : ∀ L : LinFlat K U 2,
      (∑ p : L.Below 1, d p.1) = 0 ∨
        (∑ p : L.Below 1, d p.1) = 1 := by
    intro L
    rw [← hlineSum L]
    exact hbool L
  have hinside : ∀ p : LinFlat K U 1,
      p.carrier ≤ π.carrier → d p = 0 ∨ d p = 1 := by
    intro p hp
    simpa [binaryZCoefficient] using (hZπ p).2 hp
  have houtside : ∀ p : LinFlat K U 1,
      ¬p.carrier ≤ π.carrier →
        d p = (-1 : ℝ) / 2 ∨ d p = (1 : ℝ) / 2 := by
    intro p hp
    rcases hC p with hneg | hzero | hpos | hone
    · exact Or.inl hneg
    · exact False.elim (hp ((hZπ p).1 (Or.inl hzero)))
    · exact Or.inr hpos
    · exact False.elim (hp ((hZπ p).1 (Or.inr hone)))
  have hzero : ∀ p : LinFlat K U 1,
      p.carrier ≤ π.carrier → d p = 0 :=
    binaryCPlusRankThreeNoInsideOne (K := K) hU hq d hsum π hinside houtside
  have hminusUnique : ∀ {q r : LinFlat K U 1},
      ¬q.carrier ≤ π.carrier → d q = (-1 : ℝ) / 2 →
      ¬r.carrier ≤ π.carrier → d r = (-1 : ℝ) / 2 → q = r :=
    binaryCPlusRankThreeOutsideMinusUnique (K := K) hU hq d hsum π hzero
  by_cases hminus : ∃ q : LinFlat K U 1,
      ¬q.carrier ≤ π.carrier ∧ d q = (-1 : ℝ) / 2
  · obtain ⟨q, hqπ, hqminus⟩ := hminus
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q, π, hqπ, ?_⟩)))
    right
    funext L
    by_cases hLπ : L.carrier ≤ π.carrier
    · have hsum0 : (∑ p : L.Below 1, d p.1) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact hzero p.1 (le_trans p.2 hLπ)
      rw [hlineSum L, hsum0]
      simp [pointOrHyperplaneIndicator, hLπ]
    · by_cases hqL : q.carrier ≤ L.carrier
      · obtain ⟨s, hsπ, hsuniq⟩ := binaryLineHyperplaneMeetPoint
          (K := K) hU L π hLπ
        let qL : L.Below 1 := ⟨q, hqL⟩
        have hqLs : qL ≠ s := by
          intro heq
          have heq' : q.carrier = s.1.carrier := by
            simpa [qL] using congrArg (fun t : L.Below 1 => t.1.carrier) heq
          exact hqπ (by rw [heq']; exact hsπ)
        obtain ⟨r, hr, _hruniq⟩ := binaryLineThirdPoint
          (K := K) hq L qL s hqLs
        rcases hr with ⟨hrq, hrs⟩
        have hrπ : ¬r.1.carrier ≤ π.carrier := by
          intro hrπ
          exact hrs (hsuniq r hrπ)
        have hrval : d r.1 = (1 : ℝ) / 2 := by
          rcases houtside r.1 hrπ with hrminus | hrplus
          · have heq : r.1 = q := hminusUnique hrπ hrminus hqπ hqminus
            exact False.elim (hrq (by
              apply Subtype.ext
              exact heq))
          · exact hrplus
        have hsumL := hsum L
        have hthree := binaryLineSumThree (K := K) hq L d qL s r
          hqLs hrq.symm hrs.symm
        rw [hthree] at hsumL
        have hs0 : d s.1 = 0 := hzero s.1 hsπ
        have hsumL' : d q + d s.1 + d r.1 = 0 ∨
            d q + d s.1 + d r.1 = 1 := by
          simpa [qL] using hsumL
        have hsumEq : (∑ p : L.Below 1, d p.1) = 0 := by
          rw [hthree]
          rcases hsumL' with hzeroL | honeL <;>
            nlinarith [hqminus, hrval, hs0]
        have hfzero : f L = 0 := by
          rw [hlineSum L, hsumEq]
        rw [hfzero]
        simp [pointOrHyperplaneIndicator, hLπ, hqL]
      · have hplusOutside : ∀ p : L.Below 1,
            ¬p.1.carrier ≤ π.carrier → d p.1 = (1 : ℝ) / 2 := by
          intro p hp
          rcases houtside p.1 hp with hpminus | hpplus
          · have heq : p.1 = q := hminusUnique hp hpminus hqπ hqminus
            have hqsub : q.carrier ≤ L.carrier := by
              rw [← heq]
              exact p.2
            exact False.elim (hqL hqsub)
          · exact hpplus
        have hin : ∀ p : L.Below 1,
            p.1.carrier ≤ π.carrier → d p.1 = 0 := by
          intro p hp
          exact hzero p.1 hp
        have hsumL := binaryLineHyperplaneCoefficientSum
          (K := K) hU hq L π hLπ d 0 ((1 : ℝ) / 2) hin hplusOutside
        rw [hlineSum L, hsumL]
        simp [pointOrHyperplaneIndicator, hLπ, hqL]
  · have hplusOutside : ∀ p : LinFlat K U 1,
        ¬p.carrier ≤ π.carrier → d p = (1 : ℝ) / 2 := by
      intro p hp
      rcases houtside p hp with hpminus | hpplus
      · exact False.elim (hminus ⟨p, hp, hpminus⟩)
      · exact hpplus
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨π, ?_⟩)))
    right
    funext L
    by_cases hLπ : L.carrier ≤ π.carrier
    · have hsum0 : (∑ p : L.Below 1, d p.1) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact hzero p.1 (le_trans p.2 hLπ)
      rw [hlineSum L, hsum0]
      simp [hyperplaneIndicator, hLπ]
    · have hin : ∀ p : L.Below 1,
          p.1.carrier ≤ π.carrier → d p.1 = 0 := by
        intro p hp
        exact hzero p.1 hp
      have hsumL := binaryLineHyperplaneCoefficientSum
        (K := K) hU hq L π hLπ d 0 ((1 : ℝ) / 2) hin
        (fun p hp => hplusOutside p.1 hp)
      rw [hlineSum L, hsumL]
      simp [hyperplaneIndicator, hLπ]

/-- The `C₋` palette is the complementary normalization: `d' = 1/3 - d` and
`f' = 1 - f` put the coefficients back in `C₊`, after which the preceding classification applies. -/
lemma binaryCMinusClassification {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] [Fintype K] (hU : Module.finrank K U = 4)
    (hq : Fintype.card K = 2) (f : LinFlat K U 2 → ℝ)
    (d : LinFlat K U 1 → ℝ)
    (hf : ∀ L, f L = ∑ p, d p * pointIndicator p L)
    (hbool : ∀ L, f L = 0 ∨ f L = 1)
    (hCminus : ∀ p : LinFlat K U 1, binaryCMinus (d p)) :
    IsTrivial hU f := by
  classical
  let d' : LinFlat K U 1 → ℝ := fun p => (1 : ℝ) / 3 - d p
  let f' : LinFlat K U 2 → ℝ := fun L => 1 - f L
  have hf' : ∀ L, f' L = ∑ p, d' p * pointIndicator p L := by
    intro L
    have hcard : Fintype.card (L.Below 1) = 3 :=
      binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
    have hsumOne : (∑ p : L.Below 1, (1 : ℝ)) = 3 := by
      simp [hcard]
    calc
      f' L = 1 - ∑ p : LinFlat K U 1, d p * pointIndicator p L := by
        simp [f', hf L]
      _ = 1 - ∑ p : L.Below 1, d p.1 := by
        rw [binaryLineCoefficientSum (K := K) L d]
      _ =
          (1 : ℝ) / 3 * (∑ p : L.Below 1, (1 : ℝ)) -
            ∑ p : L.Below 1, d p.1 := by rw [hsumOne]; norm_num
      _ = (∑ p : L.Below 1, (1 : ℝ) / 3) -
            ∑ p : L.Below 1, d p.1 := by
        simp [mul_comm]
      _ = ∑ p : L.Below 1, ((1 : ℝ) / 3 - d p.1) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ p : L.Below 1, d' p.1 := by simp [d']
      _ = ∑ p : LinFlat K U 1, d' p * pointIndicator p L := by
        rw [binaryLineCoefficientSum (K := K) L d']
  have hbool' : ∀ L, f' L = 0 ∨ f' L = 1 := by
    intro L
    rcases hbool L with h | h <;> simp [f', h]
  have hCplus' : ∀ p : LinFlat K U 1, binaryCPlus (d' p) := by
    intro p
    rcases hCminus p with hneg | hmidneg | hzero | hhigh
    · exact Or.inr (Or.inr (Or.inr (by dsimp [d']; linarith)))
    · exact Or.inr (Or.inr (Or.inl (by dsimp [d']; linarith)))
    · exact Or.inr (Or.inl (by dsimp [d']; linarith))
    · exact Or.inl (by dsimp [d']; linarith)
  obtain ⟨Z, hZ⟩ := binaryCPlusZProjectiveSubspace
    (K := K) hq f' d' hf' hbool' hCplus'
  have hcardZ := binaryCPlusZCardLowerBound
    (K := K) hU hq f' d' hf' hbool' hCplus'
  rcases binaryCPlusZRankCase (K := K) hU hq f' d' hf' hbool' hCplus'
      Z hZ hcardZ with hAll | ⟨π, hZπ⟩
  · have htriv' := binaryCPlusRankFourClassification
      (K := K) hU f' d' hf' hbool' hAll
    simpa [f'] using (isTrivial_complement (K := K) hU htriv')
  · have htriv' := binaryCPlusRankThreeClassification
      (K := K) hU hq f' d' hf' hbool' hCplus' π hZπ
    simpa [f'] using (isTrivial_complement (K := K) hU htriv')


/-- **`J_2(4,2)` is degree-one trivial** (Proposition 5.1 of Filmus's exposition *Boolean degree
one functions on the Grassmann scheme*): over `F₂` with `dim V = 4`, every Boolean degree-1
function on the 2-flats is trivial, or its complement is. The proof normalizes the constant term
by putting `c/3` into each point coefficient, then follows the exposition's plane-palette,
global-palette and projective-support argument. -/
lemma binaryQ2RankFourClassification {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype K] (hV : Module.finrank K V = 4)
    (hq : Fintype.card K = 2) (f : LinFlat K V 2 → ℝ)
    (hf : IsBooleanDegreeOne
      (pointIndicator (K := K) (V := V) (k := 2)) f) :
    IsTrivial hV f ∨ IsTrivial hV (fun S => 1 - f S) := by
  classical
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let d : LinFlat K V 1 → ℝ := fun p => c / 3 + coeff p
  have hfd : ∀ L, f L = ∑ p, d p * pointIndicator p L := by
    intro L
    have hcard : Fintype.card (L.Below 1) = 3 :=
      binaryCardBelowOneOfFinrankTwo (K := K) (T := L) hq
    have hsumOne : (∑ p : L.Below 1, (1 : ℝ)) = 3 := by
      simp [hcard]
    calc
      f L = c + ∑ p : LinFlat K V 1, coeff p * pointIndicator p L := heq L
      _ = c + ∑ p : L.Below 1, coeff p.1 := by
        rw [binaryLineCoefficientSum (K := K) L coeff]
      _ = (c / 3) * (∑ p : L.Below 1, (1 : ℝ)) +
          ∑ p : L.Below 1, coeff p.1 := by
        rw [hsumOne]
        ring
      _ = (∑ p : L.Below 1, c / 3) +
          ∑ p : L.Below 1, coeff p.1 := by
        rw [Finset.mul_sum]
        simp
      _ = ∑ p : L.Below 1, (c / 3 + coeff p.1) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ p : LinFlat K V 1, d p * pointIndicator p L := by
        rw [binaryLineCoefficientSum (K := K) L d]
  rcases binaryPlaneTypeUniform (K := K) hV f d hfd hbool hq with hCplane | hDplane
  · have hCglobal : ∀ A : LinFlat K V 3, ∀ p : A.Below 1,
        binaryCPlus (d p.1) ∨ binaryCMinus (d p.1) := by
      intro A p
      exact hCplane A p
    rcases binaryGlobalCClass (K := K) hV hq f d hfd hbool hCglobal with
      hCplus | hCminus
    · obtain ⟨Z, hZ⟩ := binaryCPlusZProjectiveSubspace
        (K := K) hq f d hfd hbool hCplus
      have hcardZ := binaryCPlusZCardLowerBound
        (K := K) hV hq f d hfd hbool hCplus
      rcases binaryCPlusZRankCase (K := K) hV hq f d hfd hbool hCplus
          Z hZ hcardZ with hAll | ⟨π, hZπ⟩
      · exact Or.inl (binaryCPlusRankFourClassification
          (K := K) hV f d hfd hbool hAll)
      · exact Or.inl (binaryCPlusRankThreeClassification
          (K := K) hV hq f d hfd hbool hCplus π hZπ)
    · exact Or.inl (binaryCMinusClassification
        (K := K) hV hq f d hfd hbool hCminus)
  · exact False.elim (binaryDGlobalContradiction
      (K := K) hV hq f d hfd hbool hDplane)


/-- **Theorem 4.15 of Filmus–Ihringer** (the inductive step).  For `k, n - k ≥ 3`, if every
Boolean degree-1 function on the `(k-1)`-spaces of each quotient `V ⧸ b` is trivial (the
hypothesis `hP`, the paper's induction hypothesis on `J_q(n-1,k-1)`), then every Boolean degree-1
function on `J_q(n,k)` is trivial; the point, hyperplane and antiflag hulls assemble the ambient
classification. -/
theorem grassmann_inductive_step [Fintype K] {n k : ℕ}
    (hV : Module.finrank K V = n) (hk : 3 ≤ k) (hnk : 3 ≤ n - k)
    (hP : ∀ (b : LinFlat K V 1)
      (hW : Module.finrank K (V ⧸ b.carrier) = n - 1)
      {g : LinFlat K (V ⧸ b.carrier) (k - 1) → ℝ},
      IsBooleanDegreeOne
        (pointIndicator (K := K) (V := V ⧸ b.carrier) (k := k - 1)) g →
      IsTrivial hW g ∨ IsTrivial hW (fun S => 1 - g S))
    (f : LinFlat K V k → ℝ)
    (hf : IsBooleanDegreeOne (pointIndicator (K := K) (V := V) (k := k)) f) :
    IsTrivial hV f ∨ IsTrivial hV (fun S => 1 - f S) := by
  have htriv : ∀ (b : LinFlat K V 1)
      (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
      IsTrivial hVb (quotientFiber (by omega) b f) := by
    intro b hVb
    have hfq := isBooleanDegreeOne_quotientFiber (by omega) b hf
    have hrec := hP b hVb hfq
    rcases hrec with hqtriv | hqcomp
    · exact hqtriv
    · simpa using isTrivial_complement hVb hqcomp
  have htrivc : ∀ (b : LinFlat K V 1)
      (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
      IsTrivial hVb (quotientFiber (by omega) b (fun S => 1 - f S)) := by
    intro b hVb
    have hc := isTrivial_complement hVb (htriv b hVb)
    change IsTrivial hVb (fun Q => 1 - quotientFiber (by omega) b f Q)
    exact hc
  have solve_hyperplane : ∀ (g : LinFlat K V k → ℝ),
      (∀ (b : LinFlat K V 1)
        (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
        IsTrivial hVb (quotientFiber (by omega) b g)) →
      ∀ (a : LinFlat K V 1) (π : LinFlat K V (n - 1)),
        a.carrier ≤ π.carrier →
        (∀ H : LinFlat.Above a k, g H.1 = hyperplaneIndicator π H.1) →
        IsTrivial hV g := by
    intro g hgtriv a π haπ hga
    have hEq := hyperplane_hull_of_trivial_fibers hV hk hnk π g hgtriv a haπ hga
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨π, Or.inl hEq⟩)))
  have solve_mixed : ∀ (g : LinFlat K V k → ℝ),
      (∀ (b : LinFlat K V 1)
        (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
        IsTrivial hVb (quotientFiber (by omega) b g)) →
      ∀ (a p : LinFlat K V 1) (π : LinFlat K V (n - 1)),
        p ≠ a → a.carrier ≤ π.carrier → ¬p.carrier ≤ π.carrier →
        (∀ H : LinFlat.Above a k,
          g H.1 = pointOrHyperplaneIndicator p π H.1) →
        IsTrivial hV g := by
    intro g hgtriv a p π hpa haπ hpπ hga
    obtain ⟨t, htπ, hEq⟩ := mixed_hull_of_trivial_fibers_large hV (by omega)
      hk hnk a p π hpa haπ hpπ g hgtriv hga
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, π, htπ, Or.inl hEq⟩)))
  have solve_point : ∀ (g : LinFlat K V k → ℝ),
      (∀ (b : LinFlat K V 1)
        (hVb : Module.finrank K (V ⧸ b.carrier) = n - 1),
        IsTrivial hVb (quotientFiber (by omega) b g)) →
      ∀ (a p : LinFlat K V 1),
        p ≠ a →
        (∀ H : LinFlat.Above a k, g H.1 = pointIndicator p H.1) →
        IsTrivial hV g := by
    intro g hgtriv a p hpa hga
    by_cases hbad : ∃ (b : LinFlat K V 1) (q : LinFlat K V 1)
        (π : LinFlat K V (n - 1)), b.carrier ≤ π.carrier ∧ ¬q.carrier ≤ π.carrier ∧
          (∀ H : LinFlat.Above b k,
            g H.1 = pointOrHyperplaneIndicator q π H.1)
    · rcases hbad with ⟨b, q, π, hbπ, hqπ, hgb⟩
      have hqb : q ≠ b := by
        intro hqb
        apply hqπ
        rw [hqb]
        exact hbπ
      exact solve_mixed g hgtriv b q π hqb hbπ hqπ hgb
    · have hno : ∀ (b q : LinFlat K V 1) (π : LinFlat K V (n - 1)),
          b.carrier ≤ π.carrier →
          ¬q.carrier ≤ π.carrier →
          ¬ (∀ H : LinFlat.Above b k,
            g H.1 = pointOrHyperplaneIndicator q π H.1) := by
        intro b q π hbπ hqπ hgb
        exact hbad ⟨b, q, π, hbπ, hqπ, hgb⟩
      obtain ⟨r, _hrA, hgr⟩ := point_hull_of_no_mixed hV hk hnk a p hpa g hga hgtriv hno
      exact Or.inr (Or.inr (Or.inl ⟨r, Or.inl hgr⟩))
  have point_in_flat : ∀ S : LinFlat K V k,
      ∃ a : LinFlat K V 1, a.carrier ≤ S.carrier := by
    intro S
    have hSne : S.carrier ≠ (⊥ : Submodule K V) := by
      intro hSbot
      have hdim := S.finrank_eq
      rw [hSbot, finrank_bot] at hdim
      omega
    have hv : ∃ v : V, v ∈ S.carrier ∧ v ≠ 0 := by
      by_contra hnone
      apply hSne
      apply le_antisymm
      · intro v hvS
        by_contra hv0
        exact hnone ⟨v, hvS, hv0⟩
      · exact bot_le
    rcases hv with ⟨v, hvS, hv0⟩
    let a : LinFlat K V 1 := {
      carrier := Submodule.span K ({v} : Set V)
      finrank_eq := by rw [finrank_span_singleton hv0]
    }
    exact ⟨a, (Submodule.span_singleton_le_iff_mem v S.carrier).2 hvS⟩
  have hconst_global :
      (∀ a : LinFlat K V 1, ∃ c : ℝ,
        ∀ H : LinFlat.Above a k, f H.1 = c) →
      IsTrivial hV f := by
    intro hall
    obtain ⟨a0, _ha0⟩ :=
      (show ∃ a : LinFlat K V 1, True from by
        let U : LinFlat K V 0 := { carrier := ⊥, finrank_eq := by simp }
        let Top : LinFlat K V (k + (n - k)) := {
          carrier := ⊤
          finrank_eq := by rw [finrank_top, hV]; omega
        }
        obtain ⟨C, _, _⟩ := exists_flat_between_of_le U Top bot_le (by omega)
        have hv : ∃ v : V, v ∈ C.carrier ∧ v ≠ 0 := by
          by_contra hnone
          have hbot : C.carrier = (⊥ : Submodule K V) := by
            apply le_antisymm
            · intro v hvC
              by_contra hv0
              exact hnone ⟨v, hvC, hv0⟩
            · exact bot_le
          have hdim := C.finrank_eq
          rw [hbot, finrank_bot] at hdim
          omega
        rcases hv with ⟨v, hvC, hv0⟩
        let a : LinFlat K V 1 := {
          carrier := Submodule.span K ({v} : Set V)
          finrank_eq := by rw [finrank_span_singleton hv0]
        }
        exact ⟨a, trivial⟩)
    have hca_bool : ∀ a : LinFlat K V 1, ∃ c : ℝ,
        (∀ H : LinFlat.Above a k, f H.1 = c) ∧ (c = 0 ∨ c = 1) := by
      intro a
      rcases hall a with ⟨c, hc⟩
      obtain ⟨C, haC, _⟩ := exists_flat_between_of_le a
        (show LinFlat K V (k + (n - k)) from {
          carrier := ⊤
          finrank_eq := by rw [finrank_top, hV]; omega }) le_top (by omega)
      rcases (isBoolean_of_isBooleanDegreeOne hf C) with hC | hC
      · exact ⟨c, hc, by left; rw [← hc ⟨C, haC⟩, hC]⟩
      · exact ⟨c, hc, by right; rw [← hc ⟨C, haC⟩, hC]⟩
    obtain ⟨c0, hc0, hc0bool⟩ := hca_bool a0
    have hsame : ∀ a : LinFlat K V 1, ∀ c : ℝ,
        (∀ H : LinFlat.Above a k, f H.1 = c) → c = c0 := by
      intro a c hca
      by_cases haa : a = a0
      · subst a
        obtain ⟨C, haC, _⟩ := exists_flat_between_of_le a0
          (show LinFlat K V (k + (n - k)) from {
            carrier := ⊤
            finrank_eq := by rw [finrank_top, hV]; omega }) le_top (by omega)
        exact (hca ⟨C, haC⟩).symm.trans (hc0 ⟨C, haC⟩)
      · have hca_orig : ∀ H : LinFlat.Above a k, f H.1 = c := hca
        obtain ⟨cA, hcaA, hcABool⟩ := hca_bool a
        have hcEq : c = cA := by
          obtain ⟨C, haC, _⟩ := exists_flat_between_of_le a
            (show LinFlat K V (k + (n - k)) from {
              carrier := ⊤
              finrank_eq := by rw [finrank_top, hV]; omega }) le_top (by omega)
          exact (hca_orig ⟨C, haC⟩).symm.trans (hcaA ⟨C, haC⟩)
        rcases hcABool with hcA0 | hcA1
        · rcases hc0bool with hc00 | hc01
          · exact hcEq.trans (hcA0.trans hc00.symm)
          · exfalso
            exact not_const_one_zero_fibers hV (by omega) (by omega) a0 a
              (fun h => haa h.symm) f
              (by intro H; rw [hc0 H, hc01])
              (by intro H; rw [hca_orig H, hcEq, hcA0])
        · rcases hc0bool with hc00 | hc01
          · exfalso
            exact not_const_one_zero_fibers hV (by omega) (by omega) a a0 haa f
              (by intro H; rw [hca_orig H, hcEq, hcA1])
              (by intro H; rw [hc0 H, hc00])
          · exact hcEq.trans (hcA1.trans hc01.symm)
    have hfun : f = fun _ => c0 := by
      funext S
      obtain ⟨a, haS⟩ := point_in_flat S
      rcases hall a with ⟨c, hc⟩
      rw [hc ⟨S, haS⟩, hsame a c hc]
    rcases hc0bool with hc00 | hc01
    · exact Or.inr (Or.inl (by simpa [hc00] using hfun))
    · exact Or.inl (by simpa [hc01] using hfun)
  by_cases hna : ∃ a : LinFlat K V 1, ¬ (∃ c : ℝ,
      ∀ H : LinFlat.Above a k, f H.1 = c)
  · obtain ⟨a, ha⟩ := hna
    have hVa : Module.finrank K (V ⧸ a.carrier) = n - 1 := by
      simpa [hV, a.finrank_eq] using (LinFlat.finrank_quotient a)
    have hnot1 : ¬ (∀ H : LinFlat.Above a k, f H.1 = 1) := by
      intro h1
      apply ha
      exact ⟨1, h1⟩
    have hnot0 : ¬ (∀ H : LinFlat.Above a k, f H.1 = 0) := by
      intro h0
      apply ha
      exact ⟨0, h0⟩
    rcases quotientFiber_isTrivial_lift (by omega) (by omega) a hVa f
        (htriv a hVa) with h1 | h0 | hpoint | hpointNeg | hhyper | hhyperNeg |
          hmix | hmixNeg
    · exact (hnot1 h1).elim
    · exact (hnot0 h0).elim
    · rcases hpoint with ⟨p, hfa⟩
      have hpa : p ≠ a := by
        intro hpa
        apply ha
        refine ⟨1, ?_⟩
        intro H
        rw [hfa H, hpa]
        simp [pointIndicator, H.2]
      exact Or.inl (solve_point f htriv a p hpa hfa)
    · rcases hpointNeg with ⟨p, hfa⟩
      have hpa : p ≠ a := by
        intro hpa
        apply ha
        refine ⟨0, ?_⟩
        intro H
        rw [hfa H, hpa]
        simp [pointIndicator, H.2]
      have hfc : ∀ H : LinFlat.Above a k,
          (fun S => 1 - f S) H.1 = pointIndicator p H.1 := by
        intro H
        dsimp
        rw [hfa H]
        ring
      exact Or.inr (solve_point (fun S => 1 - f S) htrivc a p hpa hfc)
    · rcases hhyper with ⟨π, haπ, hfa⟩
      exact Or.inl (solve_hyperplane f htriv a π haπ hfa)
    · rcases hhyperNeg with ⟨π, haπ, hfa⟩
      have hfc : ∀ H : LinFlat.Above a k,
          (fun S => 1 - f S) H.1 = hyperplaneIndicator π H.1 := by
        intro H
        dsimp
        rw [hfa H]
        ring
      exact Or.inr (solve_hyperplane (fun S => 1 - f S) htrivc a π haπ hfc)
    · rcases hmix with ⟨p, π, hpa, haπ, hpπ, hfa⟩
      exact Or.inl (solve_mixed f htriv a p π hpa haπ hpπ hfa)
    · rcases hmixNeg with ⟨p, π, hpa, haπ, hpπ, hfa⟩
      have hfc : ∀ H : LinFlat.Above a k,
          (fun S => 1 - f S) H.1 = pointOrHyperplaneIndicator p π H.1 := by
        intro H
        dsimp
        rw [hfa H]
        ring
      exact Or.inr (solve_mixed (fun S => 1 - f S) htrivc a p π hpa haπ hpπ hfc)
  · have hall : ∀ a : LinFlat K V 1, ∃ c : ℝ,
        ∀ H : LinFlat.Above a k, f H.1 = c := by
      intro a
      by_contra h
      exact hna ⟨a, h⟩
    exact Or.inl (hconst_global hall)

section DualGrassmann

variable [Fintype K]
variable [Fintype (Module.Dual K V)]

/-- Annihilator of a codimension-two flat, represented as a 2-flat in the dual. -/
def annihilatorCodimTwo {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (S : LinFlat K V (n - 2)) : LinFlat K (Module.Dual K V) 2 where
  carrier := S.carrier.dualAnnihilator
  finrank_eq := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq S.carrier
    rw [S.finrank_eq, hV] at h
    omega

/-- Coannihilator of a dual 2-flat, represented as a codimension-two flat. -/
def coannihilatorTwo {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (T : LinFlat K (Module.Dual K V) 2) : LinFlat K V (n - 2) where
  carrier := T.carrier.dualCoannihilator
  finrank_eq := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq T.carrier
    rw [T.finrank_eq, hV] at h
    omega

omit [Fintype K] [Fintype (Module.Dual K V)] in
lemma coannihilatorTwo_annihilatorCodimTwo {n : ℕ} (hV : Module.finrank K V = n)
    (hn : 2 ≤ n) (S : LinFlat K V (n - 2)) :
    coannihilatorTwo hV hn (annihilatorCodimTwo hV hn S) = S := by
  apply LinFlat.ext
  exact Subspace.dualAnnihilator_dualCoannihilator_eq

omit [Fintype (Module.Dual K V)] in
lemma annihilatorCodimTwo_coannihilatorTwo {n : ℕ} (hV : Module.finrank K V = n)
    (hn : 2 ≤ n) (T : LinFlat K (Module.Dual K V) 2) :
    annihilatorCodimTwo hV hn (coannihilatorTwo hV hn T) = T := by
  apply LinFlat.ext
  exact Subspace.dualCoannihilator_dualAnnihilator_eq

/-- The dual hyperplane associated with an original point. -/
def dualHyperplaneOfPoint' {n : ℕ} (hV : Module.finrank K V = n)
    (p : LinFlat K V 1) : LinFlat K (Module.Dual K V) (n - 1) where
  carrier := p.carrier.dualAnnihilator
  finrank_eq := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq p.carrier
    rw [p.finrank_eq, hV] at h
    omega

/-- The original hyperplane associated with a dual point. -/
def hyperplaneOfDualPoint' {n : ℕ} (hV : Module.finrank K V = n)
    (r : LinFlat K (Module.Dual K V) 1) : LinFlat K V (n - 1) where
  carrier := r.carrier.dualCoannihilator
  finrank_eq := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq r.carrier
    rw [r.finrank_eq, hV] at h
    omega

/-- The original point associated with a dual hyperplane. -/
def pointOfDualHyperplane' {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (π : LinFlat K (Module.Dual K V) (n - 1)) : LinFlat K V 1 where
  carrier := π.carrier.dualCoannihilator
  finrank_eq := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq π.carrier
    rw [π.finrank_eq, hV] at h
    omega

omit [Fintype (Module.Dual K V)] in
lemma point_dualFiber_indicator {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (p : LinFlat K V 1) (T : LinFlat K (Module.Dual K V) 2) :
    pointIndicator p (coannihilatorTwo hV hn T) =
      hyperplaneIndicator (dualHyperplaneOfPoint' hV p) T := by
  have hi : p.carrier ≤ (coannihilatorTwo hV hn T).carrier ↔
      T.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier := by
    constructor
    · intro hp
      have ha := Submodule.dualAnnihilator_anti hp
      change (T.carrier.dualCoannihilator).dualAnnihilator ≤ p.carrier.dualAnnihilator at ha
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
      simpa [dualHyperplaneOfPoint'] using ha
    · intro ht
      have hc := Submodule.dualCoannihilator_anti ht
      change (p.carrier.dualAnnihilator).dualCoannihilator ≤
        T.carrier.dualCoannihilator at hc
      simpa [coannihilatorTwo] using hc
  rw [pointIndicator, hyperplaneIndicator]
  exact congrArg (fun b : Prop => if b then (1 : ℝ) else 0) (propext hi)

omit [Fintype (Module.Dual K V)] in
lemma dualPoint_indicator {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (r : LinFlat K (Module.Dual K V) 1) (S : LinFlat K V (n - 2)) :
    pointIndicator r (annihilatorCodimTwo hV hn S) =
      hyperplaneIndicator (hyperplaneOfDualPoint' hV r) S := by
  have hi : r.carrier ≤ (annihilatorCodimTwo hV hn S).carrier ↔
      S.carrier ≤ (hyperplaneOfDualPoint' hV r).carrier := by
    constructor
    · intro hr
      have hc := Submodule.dualCoannihilator_anti hr
      change S.carrier.dualAnnihilator.dualCoannihilator ≤ r.carrier.dualCoannihilator at hc
      simpa [hyperplaneOfDualPoint'] using hc
    · intro hs
      have ha := Submodule.dualAnnihilator_anti hs
      change (r.carrier.dualCoannihilator).dualAnnihilator ≤
        S.carrier.dualAnnihilator at ha
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
      simpa [annihilatorCodimTwo] using ha
  rw [pointIndicator, hyperplaneIndicator]
  exact congrArg (fun b : Prop => if b then (1 : ℝ) else 0) (propext hi)

omit [Fintype (Module.Dual K V)] in
lemma dualHyperplane_indicator {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (π : LinFlat K (Module.Dual K V) (n - 1)) (S : LinFlat K V (n - 2)) :
    hyperplaneIndicator π (annihilatorCodimTwo hV hn S) =
      pointIndicator (pointOfDualHyperplane' hV hn π) S := by
  have hi : (annihilatorCodimTwo hV hn S).carrier ≤ π.carrier ↔
      (pointOfDualHyperplane' hV hn π).carrier ≤ S.carrier := by
    constructor
    · intro ht
      have hc := Submodule.dualCoannihilator_anti ht
      change π.carrier.dualCoannihilator ≤ S.carrier.dualAnnihilator.dualCoannihilator at hc
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at hc
      exact hc
    · intro hp
      have ha := Submodule.dualAnnihilator_anti hp
      change S.carrier.dualAnnihilator ≤
        (π.carrier.dualCoannihilator).dualAnnihilator at ha
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
      exact ha
  rw [hyperplaneIndicator, pointIndicator]
  exact congrArg (fun b : Prop => if b then (1 : ℝ) else 0) (propext hi)

omit [Fintype (Module.Dual K V)] in
lemma dual_nonincidence {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (r : LinFlat K (Module.Dual K V) 1)
    (π : LinFlat K (Module.Dual K V) (n - 1)) :
    ¬r.carrier ≤ π.carrier ↔
      ¬(pointOfDualHyperplane' hV hn π).carrier ≤
        (hyperplaneOfDualPoint' hV r).carrier := by
  constructor
  · intro hr hp
    have ha := Submodule.dualAnnihilator_anti hp
    change (r.carrier.dualCoannihilator).dualAnnihilator ≤
      (π.carrier.dualCoannihilator).dualAnnihilator at ha
    have hcontra : r.carrier ≤ π.carrier := by
      simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using ha
    exact hr hcontra
  · intro hp hr
    have hc := Submodule.dualCoannihilator_anti hr
    change π.carrier.dualCoannihilator ≤ r.carrier.dualCoannihilator at hc
    apply hp
    exact hc

variable {W : Type*} [AddCommGroup W] [Module K W] [Fintype W]

lemma card_linFlat_one_of_finrank_one {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] (hU : Module.finrank K U = 1) :
    Fintype.card (LinFlat K U 1) = 1 := by
  let : Fintype (Projectivization K U) := Fintype.ofFinite _
  have h := Projectivization.card_of_finrank K U hU
  rw [Fintype.card_congr (linFlatOneEquivProjective (K := K))]
  rw [Fintype.card_eq_nat_card]
  have hsum : (∑ i ∈ Finset.range 1, Nat.card K ^ i) = 1 := by
    simp
  rw [hsum] at h
  exact h

lemma card_linFlat_one_of_finrank_two {U : Type*} [AddCommGroup U] [Module K U]
    [Fintype U] (hU : Module.finrank K U = 2) :
    Fintype.card (LinFlat K U 1) = Fintype.card K + 1 := by
  let : Fintype (Projectivization K U) := Fintype.ofFinite _
  rw [Fintype.card_congr (linFlatOneEquivProjective (K := K)),
    Fintype.card_eq_nat_card, Projectivization.card_of_finrank_two K U hU,
    ← Fintype.card_eq_nat_card]

lemma card_below_one_of_finrank_two (T : LinFlat K W 2) :
    Fintype.card (T.Below 1) = Fintype.card K + 1 := by
  rw [Fintype.card_congr (LinFlat.belowEquivSubspace T)]
  exact card_linFlat_one_of_finrank_two T.finrank_eq

lemma card_below_one_of_finrank_one (I : LinFlat K W 1) :
    Fintype.card (I.Below 1) = 1 := by
  rw [Fintype.card_congr (LinFlat.belowEquivSubspace I)]
  exact card_linFlat_one_of_finrank_one I.finrank_eq

omit [Fintype K] in
lemma sum_ite_one_eq_card_subtype (P : LinFlat K W 1 → Prop) [DecidablePred P] :
    (∑ p : LinFlat K W 1, if P p then (1 : ℝ) else 0) =
      (Fintype.card {p : LinFlat K W 1 // P p} : ℝ) := by
  rw [Finset.sum_boole]
  simp [Fintype.card_subtype]

lemma card_points_in_flat_and_hyperplane {n : ℕ} (hV : Module.finrank K W = n)
    (π : LinFlat K W (n - 1)) (T : LinFlat K W 2) :
    Fintype.card {p : LinFlat K W 1 // p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} =
      if T.carrier ≤ π.carrier then Fintype.card K + 1 else 1 := by
  classical
  by_cases hTπ : T.carrier ≤ π.carrier
  · let e : {p : LinFlat K W 1 // p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} ≃
      T.Below 1 := {
      toFun := fun p => ⟨p.1, p.2.2⟩
      invFun := fun p => ⟨p.1, ⟨fun x hx => hTπ (p.2 hx), p.2⟩⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl
    }
    rw [Fintype.card_congr e, card_below_one_of_finrank_two T]
    simp [hTπ]
  · have hIle : Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) ≤ 1 := by
      have hle : Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) ≤ 2 := by
        have hm := Submodule.finrank_mono (R := K) (M := W)
          (s := T.carrier ⊓ π.carrier) (t := T.carrier) inf_le_left
        simpa [T.finrank_eq] using hm
      by_contra hnotle
      have hI2 : Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) = 2 := by omega
      have hEq : T.carrier ⊓ π.carrier = T.carrier := by
        apply Submodule.eq_of_le_of_finrank_eq inf_le_left
        simpa [T.finrank_eq] using hI2
      apply hTπ
      rw [← hEq]
      exact inf_le_right
    have hIge : 1 ≤ Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq T.carrier π.carrier
      have hsup_le : Module.finrank K (T.carrier ⊔ π.carrier : Submodule K W) ≤ n := by
        have hm := Submodule.finrank_mono
          (show T.carrier ⊔ π.carrier ≤ (⊤ : Submodule K W) from sup_le le_top le_top)
        simpa [finrank_top, hV] using hm
      rw [T.finrank_eq, π.finrank_eq] at hsum
      by_contra hnot
      have hI0 : Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) = 0 := by omega
      omega
    have hIfin : Module.finrank K (T.carrier ⊓ π.carrier : Submodule K W) = 1 := by omega
    let I : LinFlat K W 1 := {
      carrier := T.carrier ⊓ π.carrier
      finrank_eq := hIfin
    }
    let e : {p : LinFlat K W 1 // p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} ≃
        I.Below 1 := {
      toFun := fun p => ⟨p.1, by simpa [I] using le_inf p.2.2 p.2.1⟩
      invFun := fun p => ⟨p.1, ⟨p.2.trans inf_le_right, p.2.trans inf_le_left⟩⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl
    }
    rw [Fintype.card_congr e, card_below_one_of_finrank_one I]
    simp [hTπ]

lemma hyperplaneIndicator_two_eq_point_sum {n : ℕ} (hV : Module.finrank K W = n)
    (π : LinFlat K W (n - 1)) (T : LinFlat K W 2) :
    hyperplaneIndicator π T =
      ((∑ p : LinFlat K W 1,
          (if p.carrier ≤ π.carrier then (1 : ℝ) else 0) * pointIndicator p T) - 1) /
        (Fintype.card K : ℝ) := by
  classical
  have hsum : (∑ p : LinFlat K W 1,
      (if p.carrier ≤ π.carrier then (1 : ℝ) else 0) * pointIndicator p T) =
      (Fintype.card {p : LinFlat K W 1 //
        p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} : ℝ) := by
    calc
      _ = ∑ p : LinFlat K W 1,
          if p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hpπ : p.carrier ≤ π.carrier <;>
          by_cases hpT : p.carrier ≤ T.carrier <;>
          simp [pointIndicator, hpπ, hpT]
      _ = _ := sum_ite_one_eq_card_subtype _
  have hcard := card_points_in_flat_and_hyperplane hV π T
  by_cases hTπ : T.carrier ≤ π.carrier
  · have hcard' : Fintype.card {p : LinFlat K W 1 //
        p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} = Fintype.card K + 1 := by
      simpa [hTπ] using hcard
    rw [hyperplaneIndicator, ite_eq_left hTπ, hsum, hcard']
    have hq : (Fintype.card K : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
    field_simp
    norm_num [Nat.cast_add]
  · have hcard' : Fintype.card {p : LinFlat K W 1 //
        p.carrier ≤ π.carrier ∧ p.carrier ≤ T.carrier} = 1 := by
      simpa [hTπ] using hcard
    rw [hyperplaneIndicator, ite_eq_right hTπ, hsum, hcard']
    simp

lemma isBooleanDegreeOne_dual_codim_two {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (f : LinFlat K V (n - 2) → ℝ)
    (hf : IsBooleanDegreeOne
      (pointIndicator (K := K) (V := V) (k := n - 2)) f) :
    IsBooleanDegreeOne
      (pointIndicator (K := K) (V := Module.Dual K V) (k := 2))
      (fun T => f (coannihilatorTwo hV hn T)) := by
  classical
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let qR : ℝ := Fintype.card K
  let coeff' : LinFlat K (Module.Dual K V) 1 → ℝ := fun r =>
    (∑ p : LinFlat K V 1,
      coeff p * (if r.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier then (1 : ℝ) else 0)) * qR⁻¹
  have hVdual : Module.finrank K (Module.Dual K V) = n := by
    rw [Subspace.dual_finrank_eq, hV]
  refine ⟨fun T => hbool (coannihilatorTwo hV hn T),
    c - (∑ p : LinFlat K V 1, coeff p) * qR⁻¹, coeff', ?_⟩
  intro T
  have hpt : ∀ p : LinFlat K V 1,
      pointIndicator p (coannihilatorTwo hV hn T) =
        ((∑ r : LinFlat K (Module.Dual K V) 1,
          (if r.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier then (1 : ℝ) else 0) *
            pointIndicator r T) - 1) * qR⁻¹ := by
    intro p
    rw [point_dualFiber_indicator hV hn p T,
      hyperplaneIndicator_two_eq_point_sum hVdual (dualHyperplaneOfPoint' hV p) T,
      div_eq_mul_inv]
  change f (coannihilatorTwo hV hn T) = _
  rw [heq]
  simp_rw [hpt]
  dsimp [coeff']
  have hReindex :
      (∑ r : LinFlat K (Module.Dual K V) 1,
        ((∑ p : LinFlat K V 1, coeff p *
          (if r.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier then (1 : ℝ) else 0)) * qR⁻¹) *
          pointIndicator r T) =
        (∑ p : LinFlat K V 1, coeff p *
          ((∑ r : LinFlat K (Module.Dual K V) 1,
            (if r.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier then (1 : ℝ) else 0) *
              pointIndicator r T) * qR⁻¹)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hReindex]
  simp_rw [sub_mul, mul_sub]
  rw [Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul]
  have hcomm : (∑ p : LinFlat K V 1, coeff p * qR⁻¹) =
      ∑ p : LinFlat K V 1, qR⁻¹ * coeff p := by
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hcomm]
  have hscale : ∀ p : LinFlat K V 1,
      (∑ r : LinFlat K (Module.Dual K V) 1,
        (if r.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier then (1 : ℝ) else 0) *
          pointIndicator r T * qR⁻¹) =
      ∑ r : LinFlat K (Module.Dual K V) 1,
        (qR⁻¹ * (if r.carrier ≤ (dualHyperplaneOfPoint' hV p).carrier then (1 : ℝ) else 0)) *
          pointIndicator r T := by
    intro p
    apply Finset.sum_congr rfl
    intro r hr
    ring
  simp_rw [hscale]
  ring_nf

omit [Fintype (Module.Dual K V)] in
lemma dualPoint_incidence' {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (r : LinFlat K (Module.Dual K V) 1) (S : LinFlat K V (n - 2)) :
    r.carrier ≤ (annihilatorCodimTwo hV hn S).carrier ↔
      S.carrier ≤ (hyperplaneOfDualPoint' hV r).carrier := by
  constructor
  · intro hr
    have hc := Submodule.dualCoannihilator_anti hr
    change S.carrier.dualAnnihilator.dualCoannihilator ≤ r.carrier.dualCoannihilator at hc
    simpa [hyperplaneOfDualPoint'] using hc
  · intro hs
    have ha := Submodule.dualAnnihilator_anti hs
    change (r.carrier.dualCoannihilator).dualAnnihilator ≤ S.carrier.dualAnnihilator at ha
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
    exact ha

omit [Fintype (Module.Dual K V)] in
lemma dualHyperplane_incidence' {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (π : LinFlat K (Module.Dual K V) (n - 1)) (S : LinFlat K V (n - 2)) :
    (annihilatorCodimTwo hV hn S).carrier ≤ π.carrier ↔
      (pointOfDualHyperplane' hV hn π).carrier ≤ S.carrier := by
  constructor
  · intro ht
    have hc := Submodule.dualCoannihilator_anti ht
    change π.carrier.dualCoannihilator ≤ S.carrier.dualAnnihilator.dualCoannihilator at hc
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at hc
    exact hc
  · intro hp
    have ha := Submodule.dualAnnihilator_anti hp
    change S.carrier.dualAnnihilator ≤ (π.carrier.dualCoannihilator).dualAnnihilator at ha
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at ha
    exact ha

omit [Fintype (Module.Dual K V)] in
lemma dualMixed_indicator {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    (r : LinFlat K (Module.Dual K V) 1)
    (π : LinFlat K (Module.Dual K V) (n - 1))
    (S : LinFlat K V (n - 2)) :
    pointOrHyperplaneIndicator r π (annihilatorCodimTwo hV hn S) =
      pointOrHyperplaneIndicator (pointOfDualHyperplane' hV hn π)
        (hyperplaneOfDualPoint' hV r) S := by
  have hi := dualPoint_incidence' hV hn r S
  have hj := dualHyperplane_incidence' hV hn π S
  unfold pointOrHyperplaneIndicator
  let hiff := (or_congr hi hj).trans (or_comm)
  by_cases hs : r.carrier ≤ (annihilatorCodimTwo hV hn S).carrier ∨
      (annihilatorCodimTwo hV hn S).carrier ≤ π.carrier
  · have ht : (pointOfDualHyperplane' hV hn π).carrier ≤ S.carrier ∨
        S.carrier ≤ (hyperplaneOfDualPoint' hV r).carrier := hiff.mp hs
    simp [hs, ht]
  · have ht : ¬ ((pointOfDualHyperplane' hV hn π).carrier ≤ S.carrier ∨
        S.carrier ≤ (hyperplaneOfDualPoint' hV r).carrier) := by
      intro ht
      exact hs (hiff.mpr ht)
    simp [hs, ht]

omit [Fintype (Module.Dual K V)] in
lemma isTrivial_of_dualPullback_trivial {n : ℕ} (hV : Module.finrank K V = n) (hn : 2 ≤ n)
    {f : LinFlat K V (n - 2) → ℝ}
    (htriv : IsTrivial (show Module.finrank K (Module.Dual K V) = n by
      rw [Subspace.dual_finrank_eq, hV])
      (fun T => f (coannihilatorTwo hV hn T))) :
    IsTrivial hV f := by
  rcases htriv with h1 | h0 | hp | hpi | hmix
  · left
    funext S
    have hs := congrFun h1 (annihilatorCodimTwo hV hn S)
    rw [coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
    exact hs
  · right; left
    funext S
    have hs := congrFun h0 (annihilatorCodimTwo hV hn S)
    rw [coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
    exact hs
  · rcases hp with ⟨r, hpos | hneg⟩
    · right; right; right; left
      refine ⟨hyperplaneOfDualPoint' hV r, Or.inl ?_⟩
      funext S
      have hs := congrFun hpos (annihilatorCodimTwo hV hn S)
      rw [dualPoint_indicator hV hn r S,
        coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
      exact hs
    · right; right; right; left
      refine ⟨hyperplaneOfDualPoint' hV r, Or.inr ?_⟩
      funext S
      have hs := congrFun hneg (annihilatorCodimTwo hV hn S)
      rw [dualPoint_indicator hV hn r S,
        coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
      exact hs
  · rcases hpi with ⟨π, hpos | hneg⟩
    · right; right; left
      refine ⟨pointOfDualHyperplane' hV hn π, Or.inl ?_⟩
      funext S
      have hs := congrFun hpos (annihilatorCodimTwo hV hn S)
      rw [dualHyperplane_indicator hV hn π S,
        coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
      exact hs
    · right; right; left
      refine ⟨pointOfDualHyperplane' hV hn π, Or.inr ?_⟩
      funext S
      have hs := congrFun hneg (annihilatorCodimTwo hV hn S)
      rw [dualHyperplane_indicator hV hn π S,
        coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
      exact hs
  · rcases hmix with ⟨r, π, hrπ, hpos | hneg⟩
    · right; right; right; right
      refine ⟨pointOfDualHyperplane' hV hn π, hyperplaneOfDualPoint' hV r, ?_, Or.inl ?_⟩
      · exact (dual_nonincidence hV hn r π).mp hrπ
      · funext S
        have hs := congrFun hpos (annihilatorCodimTwo hV hn S)
        rw [dualMixed_indicator hV hn r π S,
          coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
        exact hs
    · right; right; right; right
      refine ⟨pointOfDualHyperplane' hV hn π, hyperplaneOfDualPoint' hV r, ?_, Or.inr ?_⟩
      · exact (dual_nonincidence hV hn r π).mp hrπ
      · funext S
        have hs := congrFun hneg (annihilatorCodimTwo hV hn S)
        rw [dualMixed_indicator hV hn r π S,
          coannihilatorTwo_annihilatorCodimTwo hV hn S] at hs
        exact hs

end DualGrassmann

end

end GrassmannGraph

end Grassmann.DegreeOne
