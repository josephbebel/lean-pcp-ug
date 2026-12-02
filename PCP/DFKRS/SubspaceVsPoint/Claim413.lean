import PCP.DFKRS.SubspaceVsPoint.Lemma46
import PCP.MRLowDegree.Section8.Spotting.Polynomial
import PCP.MRLowDegree.Section8.Canonical.SamplerCounting
import Probability.Events.ProductConditioning

/-!
# Claim 4.13 of DFKRS: the affine-Grassmann incidence statistical-distance bound

This file formalizes **Claim 4.13** of §4.2 of Dinur–Fischer–Kindler–Raz–Safra, "PCP
Characterizations of NP: Towards a Polynomially-Small Error-Probability", together with the
underlying *Subspace-vs-Point (SP) subspace-selection model* `SubSp(R)`.

## The model (`SubSp(R)`)

`SubSp(R)` is the family of `(k+2)`-dimensional affine subspaces of `F^d` that contain
a fixed `(k-1)`-dimensional affine flat `U₀` (the "tail" common to every SP query). We
parameterize:

* `U₀ = z₀ + span(w₁, …, w_m)`, a fixed flat of "dimension" `m` (the paper's `m = k-1`),
  given by a fixed base point `z₀` and `m` fixed direction vectors `w`.
* A subspace `U ∈ SubSp(R)` extends `U₀` by three further direction vectors
  `e₁, e₂, e₃` (so `U` has dimension `m + 3 = k + 2`). Choosing `U` uniformly is modeled
  as choosing `e : Fin 3 → (F^d)` uniformly (`SubSpRand`).
* A random point `y ∈ U` is `z₀ + Σ wᵢ·sᵢ + Σ eⱼ·tⱼ` with `(s, t)` uniform.

This matches the paper's regime: `|U₀| / |U| = |F|^m / |F|^{m+3} = |F|^{-3}`, the source
of the `O(|F|⁻¹)` slack.

## What Claim 4.13 says

Sampling `U ∈ SubSp(R)`, a plane `P ⊆ U`, and a point `y ∈ P`, Claim 4.13 gives
separate statistical-distance bounds of order `O(|F|⁻¹)` for the point and plane
marginals relative to their uniform laws:

* **Second inequality (point marginal).** Since every `U ∈ SubSp(R)`
  contains `U₀`, the random point `y ∈ U` over-weights `U₀` and under-weights its
  complement, with total L1 deviation `= 2·Pr[y ∈ U₀] = 2|F|⁻³ = O(|F|⁻¹)`.
  (`statDistPoint_le`.)
* **First inequality (plane law).** Two observations: (a) three i.i.d. points in `U` are
  within statistical distance (SD) `O(|F|⁻¹)` of three i.i.d. uniform points in `F^d` (apply
  the point argument 3× with conditioning); (b) the affine span of 3 i.i.d. uniform points is
  within SD `O(|F|⁻¹)` of a uniform plane. The triangle inequality combines the two
  (`statDistPlane_le`).

## Structure of the proof

* **Point part:** `subSpY_extra_zero_prob` (`Pr[y ∈ U₀] = |F|⁻³`), the L1 folding identity
  `statDist_eq_two_mul_overweight` (`statDist = 2·overweight`), the off-tail sub-uniformity
  `subSpY_eq_and_extra_ne_zero_le`, and their assembly `statDistPoint_le`
  (`statDist (subSpYLaw) (uniform) ≤ 2|F|⁻³`, the second inequality of Claim 4.13).
* The transfer from an `O(|F|⁻¹)` statistical distance to event probabilities is
  `DHK.abs_weightedSum_filter_sub_le` (in `PCP.DFKRS.Foundations`); `claim_4_13_transfer`
  (in `PCP.DFKRS.SubspaceVsPoint.Claims47To416`) is the form in which Claim 4.13 is used.
* **Plane part:** this is over the single-`U` model `SubSpThree` (one subspace `U`, three
  points in that same `U`, not three independent subspace draws). It composes:
  - `threePoints_statDist_le` (single-`U` three-point law ≈ 3 i.i.d. uniform, bound
    `2|F|⁻³ + 2|F|⁻² + 2|F|⁻¹`), proved by a 3-step hybrid/telescoping argument with
    endpoints `hybridLaw_zero`/`hybridLaw_three`. The per-step bound
    `hybrid_step_statDist_le` (`≤ 2|F|⁻⁽ⁱ⁺¹⁾`) uses L1 folding via
    `statDist_eq_two_mul_overweight` over the over-weight set and `sum_hybridLaw_eq_one`.
    The over-weight mass bound `hybridStep_overweight_le` (`≤ |F|⁻⁽ⁱ⁺¹⁾ = |flat|/|U|`) proves
    the `i = 2` step from the point marginal `statDistPoint_le` (the conditioning is vacuous,
    via `statDist_hybrid_two_three_eq`), and the `i ∈ {0, 1}` steps via
    `hybridStep_overweight_le_constrained`, the constrained-`R` conditional over-weight
    (the affine-Grassmann count that the paper only sketches as "more tedious" in §4.2). Its
    off-flat sub-uniformity rests on the fact that linearly independent `t`'s give jointly
    uniform SP points (`evalMat_jointly_uniform`: a surjective `F`-linear map pushes uniform
    to uniform, applied row-wise to the random extra directions `E = R.extraDirs`); and
  - `affineSpan_statDist_le` (span of 3 uniform points ≈ uniform plane), via the
    `planeOfThreeEquiv` bijection (for the `Plane` type used here, which admits degenerate
    planes, this distance is `0`).
  The composition `statDistPlane_le` and the top-level `claim_4_13` are assembled from these
  over `SubSpThree`/`subSpPlaneLaw`, with an `O(|F|⁻¹)` constant.

The first inequality, which the paper only sketches, is proved here in full via the row-wise
surjective-linear-map uniformization `evalMat_jointly_uniform`.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint

open scoped BigOperators
open PCP.DHK

noncomputable section

/-! ## Statistical distance on a finite type

The L1 / total-variation distance between two probability mass functions on a finite
type. The paper's Claim 4.13 displayed inequalities are exactly `statDist (law) (uniform)`
in this sense, where `law y₀ = Pr[sample = y₀]`. -/

/-- L1 (total-variation, unnormalized) distance between two real mass functions on a
finite type: `∑ x, |p x - q x|`. This is the paper's form `∑_{P₀}|Pr(P=P₀) - |Plns|⁻¹|`, where
`Plns` is the set of planes. -/
def statDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ x, |p x - q x|

theorem statDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ statDist p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem statDist_comm {α : Type*} [Fintype α] (p q : α → ℝ) :
    statDist p q = statDist q p := by
  unfold statDist; exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

/-- **Triangle inequality for statistical distance.** `statDist p r ≤ statDist p q +
statDist q r`, summing the pointwise `|p - r| ≤ |p - q| + |q - r|`. -/
theorem statDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    statDist p r ≤ statDist p q + statDist q r := by
  unfold statDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have := abs_sub_abs_le_abs_sub (p x - q x) (r x - q x)
  calc |p x - r x| = |(p x - q x) - (r x - q x)| := by ring_nf
    _ ≤ |p x - q x| + |r x - q x| := abs_sub _ _
    _ = |p x - q x| + |q x - r x| := by rw [abs_sub_comm (r x) (q x)]

/-- **Event-transfer from statistical distance.** If two mass functions `p, q` are within
L1 distance `δ`, then any event's `p`-mass and `q`-mass differ by at most `δ`. This is the
precise sense in which the `O(|F|⁻¹)` SD bound of Claim 4.13 is *used* downstream:
a uniform-plane event bound transfers to the SP distribution up to `δ`. -/
theorem abs_event_sub_le_statDist {α : Type*} [Fintype α] (p q : α → ℝ)
    (E : α → Prop) [DecidablePred E] :
    |∑ x ∈ Finset.univ.filter E, p x - ∑ x ∈ Finset.univ.filter E, q x| ≤
      statDist p q :=
  DHK.abs_weightedSum_filter_sub_le p q E

/-- **L1 folding identity** (the computation behind the second inequality of Claim 4.13).
If `p, q` have the same total mass, `q ≤ p` on the set `S` (where `p` over-weights) and
`p ≤ q` off `S` (where `p` under-weights), then the L1 distance is twice the over-weight mass
on `S`: `statDist p q = 2 · ∑_{x∈S} (p x - q x)`.

In the paper `S` is the tail flat `U₀`, whose over-weight mass is at most `Pr[y ∈ U₀]`, giving
`statDist ≤ 2·Pr[y ∈ U₀]`. -/
theorem statDist_eq_two_mul_overweight {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) (S : Finset α)
    (hsum : ∑ x, p x = ∑ x, q x)
    (hon : ∀ x ∈ S, q x ≤ p x) (hoff : ∀ x ∉ S, p x ≤ q x) :
    statDist p q = 2 * ∑ x ∈ S, (p x - q x) := by
  classical
  -- Split the L1 sum over `S` and its complement.
  have hsplit : statDist p q =
      (∑ x ∈ S, |p x - q x|) + ∑ x ∈ Sᶜ, |p x - q x| := by
    unfold statDist
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp
  -- On `S`: |p - q| = p - q. Off `S`: |p - q| = q - p.
  have hon' : ∑ x ∈ S, |p x - q x| = ∑ x ∈ S, (p x - q x) :=
    Finset.sum_congr rfl fun x hx => abs_of_nonneg (by linarith [hon x hx])
  have hoff' : ∑ x ∈ Sᶜ, |p x - q x| = ∑ x ∈ Sᶜ, (q x - p x) :=
    Finset.sum_congr rfl fun x hx =>
      abs_of_nonpos (by linarith [hoff x (Finset.mem_compl.mp hx)]) |>.trans (by ring)
  -- The off-`S` over-deficit equals the on-`S` over-weight (probabilities sum to 1).
  have hbal : ∑ x ∈ Sᶜ, (q x - p x) = ∑ x ∈ S, (p x - q x) := by
    have h1 : ∑ x ∈ S, (p x - q x) + ∑ x ∈ Sᶜ, (p x - q x) = 0 := by
      rw [Finset.sum_add_sum_compl S (fun x => p x - q x)]
      rw [Finset.sum_sub_distrib]
      linarith [hsum]
    have h2 : ∑ x ∈ Sᶜ, (q x - p x) = - ∑ x ∈ Sᶜ, (p x - q x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2]; linarith
  rw [hsplit, hon', hoff', hbal]; ring

/-! ## The `SubSp(R)` subspace-selection model

Fixed data: a base point `z₀` and `m` fixed directions `w` spanning the common flat `U₀`.
A subspace `U ∈ SubSp(R)` is determined by 3 extra direction vectors. -/

variable {F : Type*}

/-- Fixed common-flat data for `SubSp(R)`: the base point and the `m` directions spanning
`U₀`. (The paper's `U₀` is the `(k-1)`-dim flat common to every SP subspace; here `m = k-1`.) -/
structure CommonFlat (F : Type*) (d m : ℕ) where
  /-- The fixed base point `z₀ ∈ F^d`. -/
  base : Fin d → F
  /-- The `m` fixed directions spanning the tail `U₀`. -/
  tailDirs : Fin m → Fin d → F

/-- The random data selecting a subspace `U ∈ SubSp(R)`: three extra direction vectors
extending `U₀` to a `(k+2)`-dimensional subspace. -/
structure SubSpRand (F : Type*) (d : ℕ) where
  /-- The three extra direction vectors `e₁, e₂, e₃`. -/
  extraDirs : Fin 3 → Fin d → F

/-- `SubSpRand` is equivalent to its single field. -/
def SubSpRand.equivProd (F : Type*) (d : ℕ) :
    SubSpRand F d ≃ (Fin 3 → Fin d → F) where
  toFun R := R.extraDirs
  invFun e := ⟨e⟩
  left_inv := by rintro ⟨e⟩; rfl
  right_inv := by intro e; rfl

instance {F : Type*} [Fintype F] {d : ℕ} : Fintype (SubSpRand F d) :=
  Fintype.ofEquiv _ (SubSpRand.equivProd F d).symm

instance {F : Type*} [Nonempty F] {d : ℕ} : Nonempty (SubSpRand F d) :=
  ⟨⟨fun _ _ => Classical.arbitrary F⟩⟩

variable [CommSemiring F]

/-- A point of the subspace `U` selected by `(C, R)`, at flat-parameter `s ∈ F^m` and
extra-parameter `t ∈ F^3`:
`z₀ + Σᵢ sᵢ · wᵢ + Σⱼ tⱼ · eⱼ`. -/
def subSpPoint {d m : ℕ} (C : CommonFlat F d m) (R : SubSpRand F d)
    (s : Fin m → F) (t : Fin 3 → F) : Fin d → F :=
  fun a => C.base a + (∑ i : Fin m, s i * C.tailDirs i a)
    + (∑ j : Fin 3, t j * R.extraDirs j a)

/-- A point of the **tail flat** `U₀` at flat-parameter `s`:
`z₀ + Σᵢ sᵢ · wᵢ` (the `t = 0` slice of `subSpPoint`). -/
def tailPoint {d m : ℕ} (C : CommonFlat F d m) (s : Fin m → F) : Fin d → F :=
  fun a => C.base a + (∑ i : Fin m, s i * C.tailDirs i a)

/-- The point of `U` at `t = 0` is a tail point. -/
theorem subSpPoint_zero {d m : ℕ} (C : CommonFlat F d m) (R : SubSpRand F d)
    (s : Fin m → F) : subSpPoint C R s 0 = tailPoint C s := by
  funext a; unfold subSpPoint tailPoint; simp

end

/-! ## The point marginal (second, easier inequality of Claim 4.13)

The sample space for the random point `y ∈ U` is `Ω = SubSpRand × F^m × F^3` (uniform
subspace selection, uniform flat-parameter, uniform extra-parameter), and
`y = subSpPoint C R s t`.

When the extra-parameter vanishes, `t = 0`, the point `y` lies in `U₀`; over a uniform
`t ∈ F^3`, `Pr[t = 0] = |F|⁻³`. The point-marginal bound is stated in terms of this event. -/

section PointMarginal

noncomputable section

open Probability

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The SP point-sample space: the random subspace data, flat-parameter and extra-parameter. -/
abbrev SubSpY (F : Type*) (d m : ℕ) := SubSpRand F d × (Fin m → F) × (Fin 3 → F)

/-- The random point `y ∈ U` as a function of the SP point-sample. -/
def subSpY {d m : ℕ} (C : CommonFlat F d m) (ω : SubSpY F d m) : Fin d → F :=
  subSpPoint C ω.1 ω.2.1 ω.2.2

/-- The mass function of the random point `y`: `law y₀ = Pr[subSpY = y₀]`. -/
def subSpYLaw {d m : ℕ} (C : CommonFlat F d m) (y₀ : Fin d → F) : ℝ :=
  Probability.eventProb (fun ω : SubSpY F d m => subSpY C ω = y₀)

/-- The uniform point mass function on `F^d`: `|F|⁻ᵈ`. -/
def uniformPointLaw (F : Type*) [Fintype F] (d : ℕ) (_y₀ : Fin d → F) : ℝ :=
  (Fintype.card F : ℝ)⁻¹ ^ d

/-- Probability a uniform element of a nonempty finite type equals a fixed constant is
`(card)⁻¹`. -/
theorem eventProb_eq_const {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (c : α) :
    Probability.eventProb (fun x : α => x = c) = (Fintype.card α : ℝ)⁻¹ := by
  classical
  rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable]
  rw [Finset.filter_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]
  rw [Finset.card_singleton, Nat.cast_one, one_div]

/-- Probability of an event depending only on the third coordinate of a triple product,
equals the probability over that coordinate alone. -/
theorem eventProb_thd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] (Q : C → Prop) :
    Probability.eventProb (fun ω : A × B × C => Q ω.2.2) = Probability.eventProb Q := by
  classical
  -- reindex `A × B × C ≃ C × (A × B)`, then marginalize away `A × B`.
  let e : A × B × C ≃ C × (A × B) :=
    { toFun := fun ω => (ω.2.2, (ω.1, ω.2.1))
      invFun := fun ω => (ω.2.1, ω.2.2, ω.1)
      left_inv := by rintro ⟨a, b, c⟩; rfl
      right_inv := by rintro ⟨c, a, b⟩; rfl }
  have h1 := DHK.eventProb_comp_equiv e (fun ω : C × (A × B) => Q ω.1)
  have h2 := DHK.eventProb_fst (β := A × B) Q
  exact h1.trans h2

/-- **The over-weighting of the tail flat `U₀`.** Over the SP point-sample, the probability
that the extra-parameter `t` vanishes is exactly `|F|⁻³ = |U₀|/|U|`. This is the source of the
over-weighting of `U₀` behind the `O(|F|⁻¹)` statistical distance.

The event `y ∈ U₀` is modeled by `ω.2.2 = 0` (the extra-parameter vanishes); a point with
`t = 0` is `subSpPoint C R s 0 = tailPoint C s ∈ U₀`. -/
theorem subSpY_extra_zero_prob {d m : ℕ} (_C : CommonFlat F d m) :
    Probability.eventProb (fun ω : SubSpY F d m => ω.2.2 = 0) =
      (Fintype.card F : ℝ)⁻¹ ^ 3 := by
  classical
  -- `Pr[t = 0]` over uniform `t ∈ F^3` is `|F^3|⁻¹ = |F|⁻³`.
  rw [eventProb_thd (A := SubSpRand F d) (B := Fin m → F)
      (Q := fun t : Fin 3 → F => t = 0)]
  rw [eventProb_eq_const (0 : Fin 3 → F)]
  rw [Fintype.card_fun, Nat.cast_pow, inv_pow, Fintype.card_fin]

end

end PointMarginal

/-! ## Statistical-distance bounds (the two Claim 4.13 inequalities)

We now state the two displayed inequalities of Claim 4.13 and the top-level claim. The
point part is reduced to the tail-overweight computation; the plane part rests on the two
affine-Grassmann observations. -/

section StatDist

noncomputable section

open PCP.DHK

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### The point-marginal decomposition (`subSpYLaw = on-tail + off-tail`)

We split the SP point law by whether the extra-parameter `t = ω.2.2` vanishes:
`subSpYLaw C y₀ = Pr[y = y₀ ∧ t = 0] + Pr[y = y₀ ∧ t ≠ 0]`. The on-tail piece sums to
`Pr[t = 0] = |F|⁻³` (`subSpY_extra_zero_prob`); the off-tail piece is *sub-uniform*: it is
`≤ |F|⁻ᵈ = uniformPointLaw` at every point. These two facts drive the folding inequality. -/

/-- **On-tail / off-tail split of the SP point law.** `subSpYLaw C y₀` is the sum of the
probability that `y = y₀` with the extra-parameter `t` vanishing and the probability that
`y = y₀` with `t ≠ 0`. -/
theorem subSpYLaw_eq_extra_zero_add_extra_ne_zero {d m : ℕ} (C : CommonFlat F d m)
    (y₀ : Fin d → F) :
    subSpYLaw C y₀ =
      Probability.eventProb (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 = 0) +
        Probability.eventProb (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 ≠ 0) := by
  classical
  unfold subSpYLaw
  rw [DHK.eventProb_eq_card_filter_div, DHK.eventProb_eq_card_filter_div,
      DHK.eventProb_eq_card_filter_div, ← add_div]
  congr 1
  rw [← Nat.cast_add]
  congr 1
  -- The two refined filters partition the `subSpY = y₀` filter by `t = 0` vs `t ≠ 0`.
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro h; by_cases ht : ω.2.2 = 0
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ⟨h, ht⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rw [Finset.disjoint_left]
    rintro ω h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1.2

/-- **Coordinatewise scaling of `F^d` by a unit is a measure-preserving bijection.**
For `c ≠ 0`, the map `x ↦ c • x` (`fun a => c * x a`) on `Fin d → F` is an equivalence
(inverse `x ↦ c⁻¹ • x`). This is the "rescaling by the unit `t j₀`" step. -/
def scaleEquiv {d : ℕ} (c : F) (hc : c ≠ 0) : (Fin d → F) ≃ (Fin d → F) where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := by funext a; show c⁻¹ * (c * x a) = x a; field_simp
  right_inv x := by funext a; show c * (c⁻¹ * x a) = x a; field_simp

omit [DecidableEq F] in
/-- **Uniform base, rescaled-and-translated, stays uniform.** For a unit `c ≠ 0`, fixed
offset `g : F^d`, and any predicate `P`, sampling `x` uniformly in `F^d` and forming
`g + c • x` gives a uniform point: `Pr_x[P (g + c • x)] = Pr_x[P x]`. (Scaling by the unit
`c` is a bijection — `scaleEquiv` — then translation by `g` is a bijection.) -/
theorem eventProb_offset_add_scale_eq {d : ℕ} (c : F) (hc : c ≠ 0)
    (g : Fin d → F) (P : (Fin d → F) → Prop) :
    Probability.eventProb (fun x : Fin d → F => P (g + c • x)) = Probability.eventProb P := by
  classical
  -- Translation `y ↦ g + y` is an equivalence of `Fin d → F`.
  let etrans : (Fin d → F) ≃ (Fin d → F) :=
    { toFun := fun y => g + y
      invFun := fun y => y - g
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  -- `P (g + c • x) = (fun y => P (g + y)) (scaleEquiv c hc x)` and `P (g + y) = P (etrans y)`.
  rw [show (fun x : Fin d → F => P (g + c • x)) =
        (fun x : Fin d → F => (fun y : Fin d → F => P (g + y)) (scaleEquiv c hc x)) from rfl,
      DHK.eventProb_comp_equiv (scaleEquiv c hc) (fun y : Fin d → F => P (g + y))]
  rw [show (fun y : Fin d → F => P (g + y)) =
        (fun y : Fin d → F => P (etrans y)) from rfl,
      DHK.eventProb_comp_equiv etrans P]

omit [Fintype F] [DecidableEq F] in
/-- **Single-coordinate variation of `subSpPoint`.** If two subspace selections `R, R'`
agree on every extra direction except the `j₀`-th, then `subSpPoint C R s t` differs from
`subSpPoint C R' s t` only by `t j₀ · (R.extraDirs j₀ − R'.extraDirs j₀)`. (Only the `j₀`
term of `Σⱼ tⱼ eⱼ` changes; `Finset.sum_eq_single`.) -/
theorem subSpPoint_eq_add_single_diff {d m : ℕ} (C : CommonFlat F d m)
    (R R' : SubSpRand F d) (s : Fin m → F) (t : Fin 3 → F) (j₀ : Fin 3)
    (hagree : ∀ j, j ≠ j₀ → R.extraDirs j = R'.extraDirs j) (a : Fin d) :
    subSpPoint C R s t a =
      subSpPoint C R' s t a + t j₀ * (R.extraDirs j₀ a - R'.extraDirs j₀ a) := by
  unfold subSpPoint
  have key : (∑ j : Fin 3, t j * R.extraDirs j a) - (∑ j : Fin 3, t j * R'.extraDirs j a)
      = t j₀ * (R.extraDirs j₀ a - R'.extraDirs j₀ a) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j₀]
    · ring
    · intro j _ hj; rw [hagree j hj]; ring
    · intro h; exact absurd (Finset.mem_univ j₀) h
  linear_combination key

/-- **Per-`t` off-tail uniformity, fixed `t ≠ 0`.** For a fixed extra-parameter `t ≠ 0`, the
point `subSpPoint C R s t` is uniform over the random `R, s`: `Pr[subSpPoint C R s t = y₀] ≤
|F|⁻ᵈ`. We isolate the `j₀`-th extra direction (`t j₀ ≠ 0`) as the uniform base; everything
else folds into a fixed offset, and `subSpPoint = offset + (t j₀) • (extraDirs j₀)`. -/
theorem subSpPoint_fixed_t_uniform {d m : ℕ} (C : CommonFlat F d m)
    (t : Fin 3 → F) (j₀ : Fin 3) (ht : t j₀ ≠ 0) (y₀ : Fin d → F) :
    Probability.eventProb (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpPoint C rest.1 rest.2 t = y₀) ≤ (Fintype.card F : ℝ)⁻¹ ^ d := by
  classical
  -- Reindex the subspace data so the `j₀`-th extra direction is the first (uniform) factor.
  -- `eRand : (Fin d → F) × ({j // j ≠ j₀} → Fin d → F) ≃ SubSpRand F d` reconstructs
  -- `extraDirs` from its `j₀`-coordinate and the rest.
  let eRand : ((Fin d → F) × ({j : Fin 3 // j ≠ j₀} → Fin d → F)) ≃ SubSpRand F d :=
    (Equiv.funSplitAt j₀ (Fin d → F)).symm.trans (SubSpRand.equivProd F d).symm
  -- The full reindex: `(extraDirs j₀) × (rest of extraDirs × s) ≃ SubSpRand × s`.
  let e : ((Fin d → F) × (({j : Fin 3 // j ≠ j₀} → Fin d → F) × (Fin m → F))) ≃
      (SubSpRand F d × (Fin m → F)) :=
    (Equiv.prodAssoc (Fin d → F) ({j : Fin 3 // j ≠ j₀} → Fin d → F) (Fin m → F)).symm.trans
      (Equiv.prodCongr eRand (Equiv.refl (Fin m → F)))
  rw [← DHK.eventProb_comp_equiv e (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpPoint C rest.1 rest.2 t = y₀)]
  -- Bound each `b`-fiber (fix the rest `b`, vary the uniform base `x = extraDirs j₀`).
  refine Probability.eventProb_prod_le_of_left_fiber_bound
    (A := Fin d → F) (B := ({j : Fin 3 // j ≠ j₀} → Fin d → F) × (Fin m → F))
    (fun p => subSpPoint C (e p).1 (e p).2 t = y₀) ?_
  rintro ⟨others, s⟩
  -- For fixed `(others, s)`, the offset is the `x = 0` point; `subSpPoint = offset + tⱼ₀ • x`.
  set g : Fin d → F := subSpPoint C (e ((0 : Fin d → F), others, s)).1
    (e ((0 : Fin d → F), others, s)).2 t with hg
  have hpoint : ∀ x : Fin d → F,
      (fun x : Fin d → F => subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = y₀) x
        = (fun x : Fin d → F => (g + t j₀ • x) = y₀) x := by
    intro x
    simp only
    -- Reconstructed `extraDirs` of the `x` and `0` selections, and the `s`-coordinate.
    have hR : (e (x, others, s)).1.extraDirs = fun j =>
        if h : j = j₀ then x else others ⟨j, h⟩ := by
      simp only [e, eRand, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
        Equiv.coe_refl, Prod.map_apply, id_eq, SubSpRand.equivProd, Equiv.coe_fn_symm_mk,
        Equiv.funSplitAt, Equiv.piSplitAt]
      funext j; split <;> simp [eq_rec_constant]
    have hR0 : (e ((0 : Fin d → F), others, s)).1.extraDirs = fun j =>
        if h : j = j₀ then (0 : Fin d → F) else others ⟨j, h⟩ := by
      simp only [e, eRand, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
        Equiv.coe_refl, Prod.map_apply, id_eq, SubSpRand.equivProd, Equiv.coe_fn_symm_mk,
        Equiv.funSplitAt, Equiv.piSplitAt]
      funext j; split <;> simp [eq_rec_constant]
    have hs : (e (x, others, s)).2 = s := by
      simp only [e, eRand, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
        Equiv.coe_refl, Prod.map_apply, id_eq]
    have hs0 : (e ((0 : Fin d → F), others, s)).2 = s := by
      simp only [e, eRand, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
        Equiv.coe_refl, Prod.map_apply, id_eq]
    -- The two selections agree off `j₀`; `extraDirs j₀` is `x` resp. `0`.
    have hagree : ∀ j, j ≠ j₀ →
        (e (x, others, s)).1.extraDirs j = (e ((0 : Fin d → F), others, s)).1.extraDirs j := by
      intro j hj; rw [hR, hR0]; simp only [dite_eq_right hj]
    have hxj : (e (x, others, s)).1.extraDirs j₀ = x := by rw [hR]; simp
    have h0j : (e ((0 : Fin d → F), others, s)).1.extraDirs j₀ = (0 : Fin d → F) := by
      rw [hR0]; simp
    have hgval : g = subSpPoint C (e ((0 : Fin d → F), others, s)).1 s t := by
      rw [hg, hs0]
    -- Assemble: `subSpPoint(x) = g + t j₀ • x`.
    have hbody : subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = g + t j₀ • x := by
      funext a
      rw [hs]
      have hdiff := subSpPoint_eq_add_single_diff C (e (x, others, s)).1
        (e ((0 : Fin d → F), others, s)).1 s t j₀ hagree a
      rw [hdiff, hxj, h0j, hgval]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hbody]
  have hfun : (fun x : Fin d → F => subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = y₀)
      = (fun x : Fin d → F => (g + t j₀ • x) = y₀) := funext hpoint
  show Probability.eventProb (fun x : Fin d → F =>
      subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = y₀) ≤ _
  rw [hfun]
  rw [eventProb_offset_add_scale_eq (t j₀) ht g (fun z : Fin d → F => z = y₀)]
  rw [eventProb_eq_const y₀]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

/-- **Constrained per-`t` uniformity, one pinned later point.** For fixed extra-parameters
`t` (coordinate `i`) and `t'` (a later coordinate), a direction `j₀` with `t j₀ ≠ 0`, a later
flat-parameter `s'`, a pinned value `q` and a target `y₀`, the probability that the
coordinate-`i` point `subSpPoint C R s t` equals `y₀` and the later point `subSpPoint C R s' t'`
equals `q` is at most `|F|⁻ᵈ`.

This generalizes `subSpPoint_fixed_t_uniform`: the `j₀`-th extra direction is the uniform base
`x`, the coordinate-`i` point is `offset + (t j₀) • x`, and the second conjunct only shrinks each
fiber, so the left-fiber bound `|F|⁻ᵈ` still holds (`eventProb_mono`). In applications `j₀` is
chosen with `t' j₀ = 0`, transverse to the conditioning flat, but the bound does not need
this. -/
theorem subSpPoint_fixed_t_constrained_uniform {d m : ℕ} (C : CommonFlat F d m)
    (t t' : Fin 3 → F) (j₀ : Fin 3) (ht : t j₀ ≠ 0)
    (s' : Fin m → F) (q : Fin d → F) (y₀ : Fin d → F) :
    Probability.eventProb (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpPoint C rest.1 rest.2 t = y₀ ∧ subSpPoint C rest.1 s' t' = q)
      ≤ (Fintype.card F : ℝ)⁻¹ ^ d := by
  classical
  -- Same reindex as `subSpPoint_fixed_t_uniform`: isolate the `j₀`-th extra direction.
  let eRand : ((Fin d → F) × ({j : Fin 3 // j ≠ j₀} → Fin d → F)) ≃ SubSpRand F d :=
    (Equiv.funSplitAt j₀ (Fin d → F)).symm.trans (SubSpRand.equivProd F d).symm
  let e : ((Fin d → F) × (({j : Fin 3 // j ≠ j₀} → Fin d → F) × (Fin m → F))) ≃
      (SubSpRand F d × (Fin m → F)) :=
    (Equiv.prodAssoc (Fin d → F) ({j : Fin 3 // j ≠ j₀} → Fin d → F) (Fin m → F)).symm.trans
      (Equiv.prodCongr eRand (Equiv.refl (Fin m → F)))
  rw [← DHK.eventProb_comp_equiv e (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpPoint C rest.1 rest.2 t = y₀ ∧ subSpPoint C rest.1 s' t' = q)]
  refine Probability.eventProb_prod_le_of_left_fiber_bound
    (A := Fin d → F) (B := ({j : Fin 3 // j ≠ j₀} → Fin d → F) × (Fin m → F))
    (fun p => subSpPoint C (e p).1 (e p).2 t = y₀ ∧ subSpPoint C (e p).1 s' t' = q) ?_
  rintro ⟨others, s⟩
  -- For fixed `(others, s)`, the coord-`i` offset is the `x = 0` point.
  set g : Fin d → F := subSpPoint C (e ((0 : Fin d → F), others, s)).1
    (e ((0 : Fin d → F), others, s)).2 t with hg
  -- The reconstructed `extraDirs` of the `x` and `0` selections, and the `s`-coordinate.
  have hR : ∀ x : Fin d → F, (e (x, others, s)).1.extraDirs = fun j =>
      if h : j = j₀ then x else others ⟨j, h⟩ := by
    intro x
    simp only [e, eRand, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
      Equiv.coe_refl, Prod.map_apply, id_eq, SubSpRand.equivProd, Equiv.coe_fn_symm_mk,
      Equiv.funSplitAt, Equiv.piSplitAt]
    funext j; split <;> simp [eq_rec_constant]
  have hs : ∀ x : Fin d → F, (e (x, others, s)).2 = s := by
    intro x
    simp only [e, eRand, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
      Equiv.coe_refl, Prod.map_apply, id_eq]
  -- coord-`i` point `= g + (t j₀) • x`.
  have hagree : ∀ x : Fin d → F, ∀ j, j ≠ j₀ →
      (e (x, others, s)).1.extraDirs j = (e ((0 : Fin d → F), others, s)).1.extraDirs j := by
    intro x j hj; rw [hR x, hR (0 : Fin d → F)]; simp only [dite_eq_right hj]
  have hxj : ∀ x : Fin d → F, (e (x, others, s)).1.extraDirs j₀ = x := by
    intro x; rw [hR x]; simp
  have h0j : (e ((0 : Fin d → F), others, s)).1.extraDirs j₀ = (0 : Fin d → F) := by
    rw [hR (0 : Fin d → F)]; simp
  have hgval : g = subSpPoint C (e ((0 : Fin d → F), others, s)).1 s t := by
    rw [hg, hs (0 : Fin d → F)]
  have hbody : ∀ x : Fin d → F,
      subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = g + t j₀ • x := by
    intro x; funext a
    rw [hs x]
    have hdiff := subSpPoint_eq_add_single_diff C (e (x, others, s)).1
      (e ((0 : Fin d → F), others, s)).1 s t j₀ (hagree x) a
    rw [hdiff, hxj x, h0j, hgval]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Drop the later conjunct: it only shrinks the fiber (`eventProb_mono`).
  have hmono : Probability.eventProb (fun x : Fin d → F =>
        subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = y₀ ∧
          subSpPoint C (e (x, others, s)).1 s' t' = q)
      ≤ Probability.eventProb (fun x : Fin d → F =>
        subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = y₀) :=
    Probability.eventProb_mono (fun x hx => hx.1)
  show Probability.eventProb (fun x : Fin d → F =>
      subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = y₀ ∧
        subSpPoint C (e (x, others, s)).1 s' t' = q) ≤ _
  refine le_trans hmono ?_
  have hfun : (fun x : Fin d → F =>
        subSpPoint C (e (x, others, s)).1 (e (x, others, s)).2 t = y₀)
      = (fun x : Fin d → F => (g + t j₀ • x) = y₀) := by
    funext x; rw [hbody x]
  rw [hfun, eventProb_offset_add_scale_eq (t j₀) ht g (fun z : Fin d → F => z = y₀),
    eventProb_eq_const y₀, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

/-! ### Finite linear algebra behind off-flat sub-uniformity

The off-flat leaves of Claim 4.13(a) rest on a model-independent fact of finite linear
algebra: if the target vectors `t : Fin r → F³`
are linearly independent, then the `r` evaluated points `SPᵢ = gᵢ + E·tᵢ` (over a uniform
random matrix `E = R.extraDirs : Fin 3 → Fin d → F`) are jointly uniform on `(Fᵈ)ʳ`. The
linear map used is the "transpose" `evalRowLin t : F³ →ₗ Fʳ`, `ρ ↦ (⟨tᵢ, ρ⟩)ᵢ`; it is
surjective iff `{tᵢ}` are linearly independent, and a surjective `F`-linear map pushes the
uniform distribution to the uniform distribution (all fibers are equinumerous kernel cosets). -/

/-- The transpose / dual-coordinate map `ρ ↦ fun i => ∑ j, t i j * ρ j` (`L ρ i = ⟨tᵢ, ρ⟩`). -/
def evalRowLin {r : ℕ} (t : Fin r → (Fin 3 → F)) : (Fin 3 → F) →ₗ[F] (Fin r → F) where
  toFun := fun ρ => fun i => ∑ j : Fin 3, t i j * ρ j
  map_add' := by intro x y; funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; funext i; simp [Finset.mul_sum, mul_left_comm]

/-- The linear-combination map `c ↦ ∑ i, c i • t i` (`g c = combLin t c`); its injectivity
is exactly `LinearIndependent F t`. -/
def combLin {r : ℕ} (t : Fin r → (Fin 3 → F)) : (Fin r → F) →ₗ[F] (Fin 3 → F) where
  toFun := fun c => fun j => ∑ i : Fin r, c i * t i j
  map_add' := by intro x y; funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intro c x; funext j; simp [Finset.mul_sum, mul_assoc]

omit [Fintype F] [DecidableEq F] in
/-- `combLin t` is injective iff `{t i}` linearly independent (`combLin t c = ∑ i c i • t i`). -/
theorem combLin_injective {r : ℕ} (t : Fin r → (Fin 3 → F)) (ht : LinearIndependent F t) :
    Function.Injective (combLin t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have hcomb : combLin t c = ∑ i : Fin r, c i • t i := by
    funext j; simp only [combLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hcomb] at hc
  funext i
  exact (Fintype.linearIndependent_iff.1 ht) c hc i

/-- The standard dot product as a bilinear form `(Fⁿ) →ₗ (Fⁿ) →ₗ F`. -/
def dotForm (n : ℕ) : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F where
  toFun := fun u => { toFun := fun v => ∑ j, u j * v j
                      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
                      map_smul' := by intro c x; simp [Finset.mul_sum, mul_left_comm] }
  map_add' := by intro x y; apply LinearMap.ext; intro v; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intro c x; apply LinearMap.ext; intro v; simp [Finset.mul_sum, mul_assoc]

omit [Fintype F] [DecidableEq F] in
/-- The standard dot form on `Fⁿ` is nondegenerate: `dotForm n u = 0 ↔ u = 0`. -/
theorem dotForm_eq_zero_iff {n : ℕ} (u : Fin n → F) :
    dotForm (F := F) n u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext j
    have := LinearMap.congr_fun h (Pi.single j 1)
    simp only [dotForm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro h; subst h; apply LinearMap.ext; intro v; simp [dotForm]

omit [Fintype F] [DecidableEq F] in
/-- **The transpose map is surjective when `{t i}` are linearly independent.** Via the
self-dual bilinear form `B c ρ = ⟨combLin t c, ρ⟩`: `Injective B ↔ Injective (combLin t) ↔
LinearIndependent`, and `flip_surjective_iff₂` turns this into surjectivity of
`B.flip ρ = dotForm r (evalRowLin t ρ)`; nondegeneracy of `dotForm` extracts surjectivity of
`evalRowLin t`. -/
theorem evalRowLin_surjective {r : ℕ} (t : Fin r → (Fin 3 → F)) (ht : LinearIndependent F t) :
    Function.Surjective (evalRowLin t) := by
  set B : (Fin r → F) →ₗ[F] (Fin 3 → F) →ₗ[F] F :=
    (dotForm (F := F) 3).comp (combLin t) with hB
  have hBinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hc0 : combLin t c = 0 := by rw [← dotForm_eq_zero_iff]; exact hc
    exact combLin_injective t ht (by rw [hc0]; simp)
  have hflip : Function.Surjective B.flip := by
    rw [LinearMap.flip_surjective_iff₂]; exact hBinj
  have hflipval : ∀ ρ : Fin 3 → F, B.flip ρ = dotForm (F := F) r (evalRowLin t ρ) := by
    intro ρ
    apply LinearMap.ext; intro c
    show B c ρ = _
    simp only [hB, LinearMap.comp_apply, dotForm, LinearMap.coe_mk, AddHom.coe_mk,
      combLin, evalRowLin]
    rw [show (∑ x : Fin 3, (∑ i : Fin r, c i * t i x) * ρ x)
          = ∑ x : Fin 3, ∑ i : Fin r, (c i * t i x) * ρ x from by
        apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  intro w
  obtain ⟨ρ, hρ⟩ := hflip (dotForm (F := F) r w)
  refine ⟨ρ, ?_⟩
  rw [hflipval ρ] at hρ
  have hzero : dotForm (F := F) r (evalRowLin t ρ - w) = 0 := by rw [map_sub, hρ, sub_self]
  rw [dotForm_eq_zero_iff] at hzero
  exact sub_eq_zero.1 hzero

/-- **Per-row uniformity (surjective ⟹ uniform pushforward).** For linearly independent
`{t i}` and any target `w : Fʳ`, the probability over a uniform single row `ρ ∈ F³` that
`evalRowLin t ρ = w` is exactly `|F|⁻ʳ`. (All fibers of the surjection `evalRowLin t` are
equinumerous kernel cosets, so each filter has the same card `N` with `N·|F|ʳ = |F|³`.) -/
theorem eventProb_evalRowLin_eq {r : ℕ} (t : Fin r → (Fin 3 → F)) (ht : LinearIndependent F t)
    (w : Fin r → F) :
    Probability.eventProb (fun ρ : Fin 3 → F => evalRowLin t ρ = w)
      = (Fintype.card F : ℝ)⁻¹ ^ r := by
  classical
  have hsurj := evalRowLin_surjective t ht
  let f : (Fin 3 → F) →+ (Fin r → F) := (evalRowLin t).toAddMonoidHom
  have hsurjf : Function.Surjective f := hsurj
  set N : ℕ := Fintype.card {ρ : Fin 3 → F // evalRowLin t ρ = (0 : Fin r → F)} with hN
  have hfiber : ∀ point : Fin r → F,
      Fintype.card {ρ : Fin 3 → F // evalRowLin t ρ = point} = N := by
    intro point
    let e1 : {ρ : Fin 3 → F // evalRowLin t ρ = point} ≃ (f ⁻¹' {point} : Set _) :=
      Equiv.subtypeEquivRight (fun ρ => by simp [f, Set.mem_preimage])
    let e0 : {ρ : Fin 3 → F // evalRowLin t ρ = (0 : Fin r → F)}
        ≃ (f ⁻¹' {(0 : Fin r → F)} : Set _) :=
      Equiv.subtypeEquivRight (fun ρ => by simp [f, Set.mem_preimage])
    have hcong := AddMonoidHom.fiberEquivOfSurjective hsurjf point (0 : Fin r → F)
    rw [hN, Fintype.card_congr e1, Fintype.card_congr hcong, ← Fintype.card_congr e0]
  have hfiltercard : ∀ w : Fin r → F,
      (Finset.univ.filter (fun ρ : Fin 3 → F => evalRowLin t ρ = w)).card = N := by
    intro w; rw [← hfiber w, Fintype.card_subtype]
  have htotal : ∑ _w : Fin r → F, N = Fintype.card (Fin 3 → F) := by
    have hsum :
        ∑ w : Fin r → F, (Finset.univ.filter (fun ρ : Fin 3 → F => evalRowLin t ρ = w)).card
          = Fintype.card (Fin 3 → F) := by
      rw [← Finset.card_biUnion]
      · rw [← Finset.card_univ]
        congr 1
        apply Finset.eq_univ_of_forall
        intro ρ
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨evalRowLin t ρ, rfl⟩
      · intro w1 _ w2 _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
          true_and]
        intro ρ h1 h2; exact hne (h1.symm.trans h2)
    rw [← hsum]
    apply Finset.sum_congr rfl; intro w _; exact (hfiltercard w).symm
  rw [DHK.eventProb_eq_card_filter_div, hfiltercard w]
  have hcardF3 : Fintype.card (Fin 3 → F) = Fintype.card F ^ 3 := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hcardFr : Fintype.card (Fin r → F) = Fintype.card F ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [Finset.sum_const, Finset.card_univ, hcardFr, hcardF3, smul_eq_mul] at htotal
  rw [Fintype.card_fun, Fintype.card_fin]
  have htotalR : (Fintype.card F : ℝ) ^ r * (N : ℝ) = (Fintype.card F : ℝ) ^ 3 := by
    have := htotal; exact_mod_cast this
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Nat.cast_pow, inv_pow]
  rw [div_eq_iff (by positivity : ((Fintype.card F : ℝ) ^ 3) ≠ 0),
      inv_mul_eq_div, eq_div_iff (by positivity : ((Fintype.card F : ℝ) ^ r) ≠ 0)]
  rw [mul_comm]; exact htotalR

/-- **Independent-coordinate product over a `Π`-type.** For a finite power sample space
`Fin d → X`, the probability that every coordinate `a` satisfies its own predicate `P a`
factors as the product of the per-coordinate probabilities. (The filter is a
`Fintype.piFinset`, whose card is the product of the per-coordinate filter cards.) -/
theorem eventProb_pi_forall_eq_prod {d : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (P : Fin d → X → Prop) :
    Probability.eventProb (fun M : Fin d → X => ∀ a : Fin d, P a (M a))
      = ∏ a : Fin d, Probability.eventProb (fun x : X => P a x) := by
  classical
  rw [DHK.eventProb_eq_card_filter_div]
  have hfilter : (Finset.univ.filter (fun M : Fin d → X => ∀ a : Fin d, P a (M a)))
      = Fintype.piFinset (fun a : Fin d => Finset.univ.filter (fun x : X => P a x)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  rw [hfilter, Fintype.card_piFinset]
  -- RHS: ∏ a, (filter card)/|X| ; both sides = (∏ filter card)/|X|^d.
  rw [Finset.prod_congr rfl
        (fun a _ => DHK.eventProb_eq_card_filter_div (fun x : X => P a x))]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

omit [DecidableEq F] in
/-- **Row decomposition of `E·t`.** Reindex `E : Fin 3 → Fin d → F` as the `d` rows
`a ↦ (fun j => E j a) ∈ F³`; the probability that every row `a` satisfies its predicate
`P a` factors over the (independent) rows. -/
theorem eventProb_evalMat_rows_factor {d : ℕ} (P : Fin d → (Fin 3 → F) → Prop) :
    Probability.eventProb (fun E : Fin 3 → Fin d → F => ∀ a : Fin d, P a (fun j => E j a))
      = ∏ a : Fin d, Probability.eventProb (fun ρ : Fin 3 → F => P a ρ) := by
  classical
  -- swap E : Fin 3 → Fin d → F  ≃  M : Fin d → Fin 3 → F  (M a j = E j a).
  let eSwap : (Fin d → Fin 3 → F) ≃ (Fin 3 → Fin d → F) :=
    { toFun := fun M => fun j a => M a j
      invFun := fun E => fun a j => E j a
      left_inv := by intro M; rfl
      right_inv := by intro E; rfl }
  rw [← DHK.eventProb_comp_equiv eSwap
        (fun E : Fin 3 → Fin d → F => ∀ a : Fin d, P a (fun j => E j a))]
  -- pulled-back event is `∀ a, P a (M a)`.
  have hev : (fun M : Fin d → Fin 3 → F =>
        (fun E : Fin 3 → Fin d → F => ∀ a : Fin d, P a (fun j => E j a)) (eSwap M))
      = (fun M : Fin d → Fin 3 → F => ∀ a : Fin d, P a (M a)) := by
    funext M; rfl
  rw [hev, eventProb_pi_forall_eq_prod (fun a : Fin d => fun ρ : Fin 3 → F => P a ρ)]

/-- **Joint uniformity of evaluated points.** If the target vectors `t : Fin r → F³` are
linearly independent (so `r ≤ 3`), then over a uniform random matrix `E : Fin 3 → Fin d → F`
the `r` evaluated points `SPᵢ = gᵢ + E·tᵢ` are jointly uniform on `(Fᵈ)ʳ`: the probability
that `SPᵢ = vᵢ` for all `i` is exactly `|F|⁻⁽ᵈ·ʳ⁾`. (Row-decompose `E` into `d` i.i.d. rows
`rₐ ∈ F³`; per row the event is `evalRowLin t rₐ = (vᵢ a − gᵢ a)ᵢ`, of probability `|F|⁻ʳ`
by surjective-pushforward `eventProb_evalRowLin_eq`; multiply over the `d` rows.) -/
theorem evalMat_jointly_uniform {d r : ℕ} (t : Fin r → (Fin 3 → F))
    (ht : LinearIndependent F t) (g v : Fin r → (Fin d → F)) :
    Probability.eventProb (fun E : Fin 3 → Fin d → F =>
        ∀ i : Fin r, (fun a => g i a + ∑ j : Fin 3, t i j * E j a) = v i)
      = (Fintype.card F : ℝ)⁻¹ ^ (d * r) := by
  classical
  -- rewrite the per-`i` event as a per-row (`a`) event on `evalRowLin t`.
  have hev : (fun E : Fin 3 → Fin d → F =>
        ∀ i : Fin r, (fun a => g i a + ∑ j : Fin 3, t i j * E j a) = v i)
      = (fun E : Fin 3 → Fin d → F =>
        ∀ a : Fin d, evalRowLin t (fun j => E j a) = (fun i => v i a - g i a)) := by
    funext E
    apply propext
    constructor
    · intro h a
      funext i
      have hi := congrFun (h i) a
      simp only [evalRowLin, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination hi
    · intro h i
      funext a
      have ha := congrFun (h a) i
      simp only [evalRowLin, LinearMap.coe_mk, AddHom.coe_mk] at ha
      linear_combination ha
  rw [hev, eventProb_evalMat_rows_factor
        (fun a : Fin d => fun ρ : Fin 3 → F => evalRowLin t ρ = (fun i => v i a - g i a))]
  -- each row factor is |F|⁻ʳ.
  rw [Finset.prod_congr rfl
        (fun a _ => eventProb_evalRowLin_eq t ht (fun i => v i a - g i a))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- **Pushforward decomposition of an `eventProb`-law.** For a sample map `φ : Ω → α` and a
post-composition `h : α → β`, the probability that `h (φ ω) = b` is the sum, over the
`h`-fiber of `b`, of the single-point masses `Pr[φ ω = a]`. (The events `{φ ω = a}` for `a`
in the fiber are disjoint and union to `{h (φ ω) = b}`.) -/
theorem eventProb_comp_eq_sum_fiber {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [DecidableEq β] (φ : Ω → α) (h : α → β) (b : β) :
    Probability.eventProb (fun ω : Ω => h (φ ω) = b) =
      ∑ a ∈ Finset.univ.filter (fun a => h a = b),
        Probability.eventProb (fun ω : Ω => φ ω = a) := by
  classical
  simp only [DHK.eventProb_eq_card_filter_div]
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  -- The `h ∘ φ = b` filter is the disjoint biUnion of the per-value `φ = a` filters.
  rw [← Finset.card_biUnion]
  · congr 1
    ext ω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hω; exact ⟨φ ω, hω, rfl⟩
    · rintro ⟨a, ha, hφ⟩; rw [hφ]; exact ha
  · intro a₁ _ a₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rintro ω h1 h2
    exact hne (h1.symm.trans h2)

omit [Fintype F] [DecidableEq F] in
/-- **Transverse functional witness.** If `t₀ ∉ span{t₁, t₂}`, there is a "row vector"
`ρ₀ ∈ F³` with `⟨t₀, ρ₀⟩ = 1` but `⟨t₁, ρ₀⟩ = ⟨t₂, ρ₀⟩ = 0`. (A linear functional vanishing on
the span but not on `t₀`, `Submodule.exists_le_ker_of_notMem`, scaled to value `1`; realized
as a vector via the standard basis.) -/
theorem exists_transverse_row (t₀ t₁ t₂ : Fin 3 → F)
    (hns : t₀ ∉ Submodule.span F ({t₁, t₂} : Set (Fin 3 → F))) :
    ∃ ρ₀ : Fin 3 → F, (∑ j, t₀ j * ρ₀ j) = 1 ∧
      (∑ j, t₁ j * ρ₀ j) = 0 ∧ (∑ j, t₂ j * ρ₀ j) = 0 := by
  classical
  obtain ⟨f, hf0, hfker⟩ := Submodule.exists_le_ker_of_notMem hns
  -- Rescale `f` so `f t₀ = 1`.
  set g : (Fin 3 → F) →ₗ[F] F := (f t₀)⁻¹ • f with hg
  have hgt₀ : g t₀ = 1 := by
    simp only [hg, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  have hgt₁ : g t₁ = 0 := by
    have : f t₁ = 0 := hfker (Submodule.subset_span (by left; rfl))
    simp only [hg, LinearMap.smul_apply, smul_eq_mul, this, mul_zero]
  have hgt₂ : g t₂ = 0 := by
    have : f t₂ = 0 := hfker (Submodule.subset_span (by right; rfl))
    simp only [hg, LinearMap.smul_apply, smul_eq_mul, this, mul_zero]
  -- Realize `g` as a vector `ρ₀ j = g (eⱼ)`; then `g x = ∑ⱼ xⱼ ρ₀ⱼ`
  -- (`LinearMap.pi_apply_eq_sum_univ`).
  have hreal : ∀ x : Fin 3 → F, (∑ j, x j * g (Pi.single j (1 : F))) = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_eq_mul]
    congr 1
    congr 1
    funext k; simp [Pi.single_apply, eq_comm]
  refine ⟨fun j => g (Pi.single j 1), ?_, ?_, ?_⟩
  · rw [hreal, hgt₀]
  · rw [hreal, hgt₁]
  · rw [hreal, hgt₂]

/-- **Per-row conditional uniformity (transverse coordinate).** Given a transverse row `ρ₀`
(`⟨t₀,ρ₀⟩ = 1`, `⟨t₁,ρ₀⟩ = ⟨t₂,ρ₀⟩ = 0`), the single-row event that all three dot products hit
their targets has probability `|F|⁻¹` times the two-target event: shifting `ρ ↦ ρ + λ·ρ₀`
sweeps `⟨t₀,ρ⟩` through all of `F` while fixing `⟨t₁,ρ⟩, ⟨t₂,ρ⟩`. -/
theorem eventProb_row_cond (t₀ t₁ t₂ ρ₀ : Fin 3 → F)
    (h0 : (∑ j, t₀ j * ρ₀ j) = 1) (h1 : (∑ j, t₁ j * ρ₀ j) = 0)
    (h2 : (∑ j, t₂ j * ρ₀ j) = 0) (w₀ w₁ w₂ : F) :
    Probability.eventProb (fun ρ : Fin 3 → F =>
        (∑ j, t₀ j * ρ j) = w₀ ∧ (∑ j, t₁ j * ρ j) = w₁ ∧ (∑ j, t₂ j * ρ j) = w₂)
      = (Fintype.card F : ℝ)⁻¹ *
          Probability.eventProb (fun ρ : Fin 3 → F =>
            (∑ j, t₁ j * ρ j) = w₁ ∧ (∑ j, t₂ j * ρ j) = w₂) := by
  classical
  -- Partition the two-target event by the value of `⟨t₀,ρ⟩`; all `|F|` slices are equinumerous.
  have hpart := eventProb_comp_eq_sum_fiber
    (fun ρ : Fin 3 → F => ((∑ j, t₀ j * ρ j), (∑ j, t₁ j * ρ j), (∑ j, t₂ j * ρ j)))
    (fun w : F × F × F => (w.2.1, w.2.2)) (w₁, w₂)
  simp only at hpart
  -- The fiber of the projection `(w₀',w₁,w₂) ↦ (w₁,w₂)` over `(w₁,w₂)` is `{(v, w₁, w₂) : v}`.
  -- Each slice probability equals the `w₀`-slice (translation by `(v - w₀)•ρ₀`), hence the
  -- two-target event mass is `|F|` times the three-target mass.
  -- Translation `tr λ : ρ ↦ ρ + λ•ρ₀` is a bijection; it shifts `⟨t₀,ρ⟩` by `λ`, fixes the rest.
  have htr : ∀ v : F, Probability.eventProb (fun ρ : Fin 3 → F =>
        (∑ j, t₀ j * ρ j) = v ∧ (∑ j, t₁ j * ρ j) = w₁ ∧ (∑ j, t₂ j * ρ j) = w₂)
      = Probability.eventProb (fun ρ : Fin 3 → F =>
        (∑ j, t₀ j * ρ j) = w₀ ∧ (∑ j, t₁ j * ρ j) = w₁ ∧ (∑ j, t₂ j * ρ j) = w₂) := by
    intro v
    let tr : (Fin 3 → F) ≃ (Fin 3 → F) :=
      { toFun := fun ρ => ρ + (w₀ - v) • ρ₀
        invFun := fun ρ => ρ - (w₀ - v) • ρ₀
        left_inv := fun ρ => by simp
        right_inv := fun ρ => by simp }
    rw [← DHK.eventProb_comp_equiv tr
      (fun ρ : Fin 3 → F =>
        (∑ j, t₀ j * ρ j) = w₀ ∧ (∑ j, t₁ j * ρ j) = w₁ ∧ (∑ j, t₂ j * ρ j) = w₂)]
    congr 1; funext ρ
    have e0 : (∑ j, t₀ j * (tr ρ) j) = (∑ j, t₀ j * ρ j) + (w₀ - v) := by
      show (∑ j, t₀ j * (ρ j + (w₀ - v) * ρ₀ j)) = _
      rw [show (∑ j, t₀ j * (ρ j + (w₀ - v) * ρ₀ j))
            = (∑ j, t₀ j * ρ j) + (w₀ - v) * (∑ j, t₀ j * ρ₀ j) from by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring]
      rw [h0]; ring
    have e1 : (∑ j, t₁ j * (tr ρ) j) = (∑ j, t₁ j * ρ j) := by
      show (∑ j, t₁ j * (ρ j + (w₀ - v) * ρ₀ j)) = _
      rw [show (∑ j, t₁ j * (ρ j + (w₀ - v) * ρ₀ j))
            = (∑ j, t₁ j * ρ j) + (w₀ - v) * (∑ j, t₁ j * ρ₀ j) from by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring]
      rw [h1]; ring
    have e2 : (∑ j, t₂ j * (tr ρ) j) = (∑ j, t₂ j * ρ j) := by
      show (∑ j, t₂ j * (ρ j + (w₀ - v) * ρ₀ j)) = _
      rw [show (∑ j, t₂ j * (ρ j + (w₀ - v) * ρ₀ j))
            = (∑ j, t₂ j * ρ j) + (w₀ - v) * (∑ j, t₂ j * ρ₀ j) from by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring]
      rw [h2]; ring
    show ((∑ j, t₀ j * ρ j) = v ∧ _ ∧ _)
      = ((∑ j, t₀ j * (tr ρ) j) = w₀ ∧ (∑ j, t₁ j * (tr ρ) j) = w₁ ∧
          (∑ j, t₂ j * (tr ρ) j) = w₂)
    rw [eq_iff_iff, e0, e1, e2]
    constructor
    · rintro ⟨ha, hb, hc⟩; exact ⟨by rw [ha]; ring, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨by linear_combination ha, hb, hc⟩
  -- Rewrite the `∧`-form events in the `Prod`-equality form used by `hpart`.
  have hbridge2 : Probability.eventProb (fun ρ : Fin 3 → F =>
        (∑ j, t₁ j * ρ j) = w₁ ∧ (∑ j, t₂ j * ρ j) = w₂)
      = Probability.eventProb (fun ω : Fin 3 → F =>
        ((∑ j, t₁ j * ω j), (∑ j, t₂ j * ω j)) = (w₁, w₂)) := by
    congr 1; funext ρ; rw [eq_iff_iff, Prod.ext_iff]
  have hbridge3 : ∀ v : F, Probability.eventProb (fun ρ : Fin 3 → F =>
        (∑ j, t₀ j * ρ j) = v ∧ (∑ j, t₁ j * ρ j) = w₁ ∧ (∑ j, t₂ j * ρ j) = w₂)
      = Probability.eventProb (fun ω : Fin 3 → F =>
        ((∑ j, t₀ j * ω j), (∑ j, t₁ j * ω j), (∑ j, t₂ j * ω j)) = (v, w₁, w₂)) := by
    intro v; congr 1; funext ρ; rw [eq_iff_iff, Prod.ext_iff, Prod.ext_iff]
  -- Assemble: two-target mass = ∑ over the fiber slices = |F| · (three-target mass).
  rw [hbridge2, hpart]
  have hfilter : (Finset.univ.filter (fun w : F × F × F => (w.2.1, w.2.2) = (w₁, w₂)))
      = Finset.univ.image (fun v : F => (v, w₁, w₂)) := by
    ext w
    obtain ⟨w0, w1, w2⟩ := w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨w0, rfl, rfl, rfl⟩
    · rintro ⟨v, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  rw [hfilter, Finset.sum_image (by intro x _ y _ h; exact congrArg Prod.fst h)]
  rw [Finset.sum_congr rfl (fun v _ => (hbridge3 v).symm.trans (htr v))]
  rw [Finset.sum_const, Finset.card_univ]
  rw [nsmul_eq_mul]
  have hne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Joint uniformity of `r` SP points over the subspace randomness (fixed params).** For
linearly independent extra-parameters `t : Fin r → F³` and any flat-parameters `s` and targets
`v`, the probability over a uniform subspace selection `R` that the `r` SP points
`subSpPoint C R (s i) (t i)` simultaneously equal `v i` is exactly `|F|⁻⁽ᵈ·ʳ⁾`. (Each SP point
is `gᵢ + E·tᵢ` with `E = R.extraDirs`; reindex `R ≃ E` and apply `evalMat_jointly_uniform`.) -/
theorem eventProb_subSpPoint_joint_uniform {d m r : ℕ} (C : CommonFlat F d m)
    (t : Fin r → (Fin 3 → F)) (ht : LinearIndependent F t)
    (s : Fin r → (Fin m → F)) (v : Fin r → (Fin d → F)) :
    Probability.eventProb (fun R : SubSpRand F d =>
        ∀ i : Fin r, subSpPoint C R (s i) (t i) = v i)
      = (Fintype.card F : ℝ)⁻¹ ^ (d * r) := by
  classical
  -- Reindex `R : SubSpRand F d ≃ E : Fin 3 → Fin d → F` via `extraDirs`.
  rw [← DHK.eventProb_comp_equiv (SubSpRand.equivProd F d).symm
        (fun R : SubSpRand F d => ∀ i : Fin r, subSpPoint C R (s i) (t i) = v i)]
  -- The pulled-back event is the `evalMat_jointly_uniform` form with offset
  -- `g i a = C.base a + ∑ k, s i k * C.tailDirs k a`.
  have hev : (fun E : Fin 3 → Fin d → F =>
        (fun R : SubSpRand F d => ∀ i : Fin r, subSpPoint C R (s i) (t i) = v i)
          ((SubSpRand.equivProd F d).symm E))
      = (fun E : Fin 3 → Fin d → F =>
        ∀ i : Fin r,
          (fun a => (C.base a + ∑ k : Fin m, s i k * C.tailDirs k a)
            + ∑ j : Fin 3, t i j * E j a) = v i) := by
    funext E
    apply propext
    constructor
    · intro h i; funext a
      have := congrFun (h i) a
      simpa [subSpPoint, SubSpRand.equivProd] using this
    · intro h i; funext a
      have := congrFun (h i) a
      simpa [subSpPoint, SubSpRand.equivProd] using this
  rw [hev]
  exact evalMat_jointly_uniform t ht
    (fun i => fun a => C.base a + ∑ k : Fin m, s i k * C.tailDirs k a) v

/-- **Off-tail sub-uniformity.** For every target `y₀`, the probability that the SP point
equals `y₀` and the extra-parameter `t` is nonzero is at most `|F|⁻ᵈ`. Conditioning on
`t ≠ 0`, the point is uniform over the subspace randomness (`subSpPoint_fixed_t_uniform`). -/
theorem subSpY_eq_and_extra_ne_zero_le {d m : ℕ} (C : CommonFlat F d m)
    (y₀ : Fin d → F) :
    Probability.eventProb (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 ≠ 0) ≤
      (Fintype.card F : ℝ)⁻¹ ^ d := by
  classical
  -- Reindex to put the extra-parameter `t` first; condition on its value.
  let e2 : ((Fin 3 → F) × (SubSpRand F d × (Fin m → F))) ≃ SubSpY F d m :=
    { toFun := fun p => (p.2.1, (p.2.2, p.1))
      invFun := fun ω => (ω.2.2, (ω.1, ω.2.1))
      left_inv := by rintro ⟨t, R, s⟩; rfl
      right_inv := by rintro ⟨R, s, t⟩; rfl }
  rw [← DHK.eventProb_comp_equiv e2
        (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 ≠ 0)]
  -- For each fixed `t`, bound the conditional probability over the rest `(R, s)`.
  refine Probability.eventProb_prod_le_of_right_fiber_bound
    (A := Fin 3 → F) (B := SubSpRand F d × (Fin m → F))
    (fun p => (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 ≠ 0) (e2 p)) ?_
  intro t
  -- The fiber event over `(R, s)` is `subSpPoint C R s t = y₀ ∧ t ≠ 0`.
  show Probability.eventProb (fun rest : SubSpRand F d × (Fin m → F) =>
      subSpY C (e2 (t, rest)) = y₀ ∧ (e2 (t, rest)).2.2 ≠ 0) ≤ _
  have hev : (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpY C (e2 (t, rest)) = y₀ ∧ (e2 (t, rest)).2.2 ≠ 0)
      = (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpPoint C rest.1 rest.2 t = y₀ ∧ t ≠ 0) := by
    funext rest; rfl
  rw [hev]
  by_cases ht : t = 0
  · -- `t = 0`: the conjunct `t ≠ 0` is false, so the probability is `0`.
    have : (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpPoint C rest.1 rest.2 t = y₀ ∧ t ≠ 0)
        = (fun _ : SubSpRand F d × (Fin m → F) => False) := by
      funext rest; simp [ht]
    rw [this, Probability.eventProb_false]
    positivity
  · -- `t ≠ 0`: pick `j₀` with `t j₀ ≠ 0`; the conjunct `t ≠ 0` is true.
    obtain ⟨j₀, hj₀⟩ : ∃ j, t j ≠ 0 := by
      by_contra h
      exact ht (funext fun j => not_not.mp (fun hj => h ⟨j, hj⟩))
    have hmono : Probability.eventProb (fun rest : SubSpRand F d × (Fin m → F) =>
        subSpPoint C rest.1 rest.2 t = y₀ ∧ t ≠ 0) ≤
        Probability.eventProb (fun rest : SubSpRand F d × (Fin m → F) =>
          subSpPoint C rest.1 rest.2 t = y₀) :=
      Probability.eventProb_mono (fun rest hrest => hrest.1)
    exact le_trans hmono (subSpPoint_fixed_t_uniform C t j₀ hj₀ y₀)

/-- **On-tail total mass.** Summing the on-tail joint law over all target points recovers
`Pr[t = 0] = |F|⁻³` (`subSpY_extra_zero_prob`): the fibers `{subSpY = y₀ ∧ t = 0}` over
varying `y₀` partition the event `{t = 0}`. -/
theorem sum_subSpY_eq_and_extra_zero {d m : ℕ} (C : CommonFlat F d m) :
    ∑ y₀ : Fin d → F,
        Probability.eventProb (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 = 0) =
      (Fintype.card F : ℝ)⁻¹ ^ 3 := by
  classical
  rw [← subSpY_extra_zero_prob (F := F) (d := d) (m := m) C]
  -- `∑_{y₀} Pr[subSpY = y₀ ∧ t = 0] = Pr[t = 0]`: partition the `t = 0` event by the value
  -- of `subSpY`.
  simp only [DHK.eventProb_eq_card_filter_div, ← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1
    ext ω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, _, h⟩; exact h
    · intro h; exact ⟨subSpY C ω, rfl, h⟩
  · intro y₁ _ y₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rintro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)

/-- **Claim 4.13, second inequality (point marginal).** The statistical distance between
the SP point law and the uniform point law on `F^d` is at most `2|F|⁻³ = O(|F|⁻¹)`.

This is the easier inequality, proved in the paper by: `U₀` is over-weighted and its
complement under-weighted, so the total L1 deviation telescopes to `2·Pr[y ∈ U₀] =
2|U₀|/|U| = 2|F|⁻³`.

The folding identity `statDist_eq_two_mul_overweight` is applied with `S` the over-weighted
set `{y₀ : uniform ≤ subSpYLaw}` (so the on/off domination hypotheses are *definitional*).
The over-weight mass is then bounded using the on-tail/off-tail split: at each `y₀ ∈ S`,
`subSpYLaw - uniform ≤ Pr[y = y₀ ∧ t = 0]` (off-tail piece is sub-uniform,
`subSpY_eq_and_extra_ne_zero_le`), and these on-tail masses sum to `|F|⁻³`
(`sum_subSpY_eq_and_extra_zero`). -/
theorem statDistPoint_le {d m : ℕ} (C : CommonFlat F d m) :
    statDist (subSpYLaw C) (uniformPointLaw F d) ≤
      2 * (Fintype.card F : ℝ)⁻¹ ^ 3 := by
  classical
  -- The over-weighted set `S = {y₀ : uniform ≤ subSpYLaw}`.
  set q : (Fin d → F) → ℝ := uniformPointLaw F d with hq
  set p : (Fin d → F) → ℝ := subSpYLaw C with hp
  set S : Finset (Fin d → F) := Finset.univ.filter (fun y₀ => q y₀ ≤ p y₀) with hS
  -- Both laws sum to one.
  have hsumP : ∑ y₀, p y₀ = 1 :=
    Probability.sum_eventProb_eq_one_of_unique (fun ω : SubSpY F d m => subSpY C ω)
  have hsumQ : ∑ y₀ : Fin d → F, q y₀ = 1 := by
    rw [hq]
    simp only [uniformPointLaw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
    have hpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_inv_cancel₀ hpos, one_pow]
  -- Apply the folding identity (on/off domination is definitional for this `S`).
  have hfold : statDist p q = 2 * ∑ y₀ ∈ S, (p y₀ - q y₀) := by
    apply statDist_eq_two_mul_overweight p q S (hsumP.trans hsumQ.symm)
    · intro y₀ hy₀
      rw [hS, Finset.mem_filter] at hy₀
      exact hy₀.2
    · intro y₀ hy₀
      rw [hS, Finset.mem_filter] at hy₀
      exact le_of_not_ge fun hge => hy₀ ⟨Finset.mem_univ y₀, hge⟩
  rw [hfold]
  -- Bound the over-weight mass by the on-tail mass, then sum to `|F|⁻³`.
  have hkey : ∑ y₀ ∈ S, (p y₀ - q y₀) ≤ (Fintype.card F : ℝ)⁻¹ ^ 3 := by
    calc ∑ y₀ ∈ S, (p y₀ - q y₀)
        ≤ ∑ y₀ ∈ S,
            Probability.eventProb (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 = 0) := by
          apply Finset.sum_le_sum
          intro y₀ _
          -- `p - q ≤ on-tail` because `q = uniform ≥ off-tail` (`subSpY_eq_and_extra_ne_zero_le`).
          rw [hp]
          rw [subSpYLaw_eq_extra_zero_add_extra_ne_zero C y₀]
          have hoff := subSpY_eq_and_extra_ne_zero_le C y₀
          have hquniform : q y₀ = (Fintype.card F : ℝ)⁻¹ ^ d := rfl
          rw [hquniform]
          linarith [hoff]
      _ ≤ ∑ y₀ : Fin d → F,
            Probability.eventProb (fun ω : SubSpY F d m => subSpY C ω = y₀ ∧ ω.2.2 = 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro y₀ _ _
          exact Probability.eventProb_nonneg _
      _ = (Fintype.card F : ℝ)⁻¹ ^ 3 := sum_subSpY_eq_and_extra_zero C
  linarith [hkey]

/-! ### Generic statistical-distance toolkit

Two elementary, fully general facts used to assemble the plane inequality: the
pushforward of an `eventProb`-law along a map decomposes as a fiberwise sum, and the
pushforward operation is L1-nonexpansive. -/

/-- **Pushforward is L1-nonexpansive.** For any map `h : α → β`, pushing two mass functions
`p, q` forward (`b ↦ ∑_{h a = b} p a`) does not increase their statistical distance:
`statDist (pushforward p) (pushforward q) ≤ statDist p q`. Elementary: `|∑ (p - q)| ≤
∑ |p - q|` fiberwise, then regroup the fibers (`Finset.sum_fiberwise`). -/
theorem statDist_pushforward_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (h : α → β) (p q : α → ℝ) :
    statDist
      (fun b : β => ∑ a ∈ Finset.univ.filter (fun a => h a = b), p a)
      (fun b : β => ∑ a ∈ Finset.univ.filter (fun a => h a = b), q a) ≤
      statDist p q := by
  classical
  unfold statDist
  calc ∑ b : β, |(∑ a ∈ Finset.univ.filter (fun a => h a = b), p a) -
          ∑ a ∈ Finset.univ.filter (fun a => h a = b), q a|
      = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a => h a = b), (p a - q a)| := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => h a = b), |p a - q a| := by
        apply Finset.sum_le_sum
        intro b _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |p a - q a| := Finset.sum_fiberwise Finset.univ h (fun a => |p a - q a|)

/-- **Chain rule for L1 distance on a product space.** The statistical distance between two
mass functions on `Ctx × X` is the sum, over the context `c : Ctx`, of the statistical distances
of the fibers over `c` (`Fintype.sum_prod_type` applied to `∑ |p - q|`). It splits a hybrid
step's statistical distance into its fibers conditioned on the context. -/
theorem statDist_prod_eq_sum_fiber {Ctx X : Type*} [Fintype Ctx] [Fintype X]
    (p q : Ctx × X → ℝ) :
    statDist p q = ∑ c : Ctx, statDist (fun x : X => p (c, x)) (fun x : X => q (c, x)) := by
  unfold statDist
  rw [Fintype.sum_prod_type]

/-- **Fiberwise bound on a product-space statistical distance.** If each context fiber's
statistical distance is bounded by `g c`, then the whole product-space statistical distance is
bounded by `∑ c, g c` (`statDist_prod_eq_sum_fiber` and `Finset.sum_le_sum`). -/
theorem statDist_fiber_le_of_forall {Ctx X : Type*} [Fintype Ctx] [Fintype X]
    (p q : Ctx × X → ℝ) (g : Ctx → ℝ)
    (hfib : ∀ c : Ctx, statDist (fun x => p (c, x)) (fun x => q (c, x)) ≤ g c) :
    statDist p q ≤ ∑ c, g c := by
  rw [statDist_prod_eq_sum_fiber]
  exact Finset.sum_le_sum fun c _ => hfib c

/-- **Statistical distance is invariant under reindexing the type.** Pulling both mass
functions back along an equivalence `e : β ≃ α` preserves `statDist`: `statDist (p ∘ e)
(q ∘ e) = statDist p q` (`Equiv.sum_comp`). -/
theorem statDist_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (p q : α → ℝ) :
    statDist (fun x => p (e x)) (fun x => q (e x)) = statDist p q := by
  unfold statDist
  exact e.sum_comp (fun x => |p x - q x|)

/-- **Nonnegative constant pulls out of statistical distance.** For `0 ≤ c`,
`statDist (c · p) (c · q) = c · statDist p q`. (`|c·p - c·q| = c·|p - q|` pointwise, then
`Finset.mul_sum`.) -/
theorem statDist_const_smul {α : Type*} [Fintype α] (c : ℝ) (hc : 0 ≤ c)
    (p q : α → ℝ) :
    statDist (fun x => c * p x) (fun x => c * q x) = c * statDist p q := by
  unfold statDist
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]

omit [DecidableEq F] in
/-- **Monotonicity of `|F|⁻ⁿ` in the exponent.** Since `|F|⁻¹ ≤ 1` (any finite field has at
least one element), a larger exponent gives a smaller power: `|F|⁻³ ≤ |F|⁻⁽³⁻ⁱ⁾` for `i < 3`. -/
theorem pow_inv_card_le_of_le (i : ℕ) (hi : i < 3) :
    (Fintype.card F : ℝ)⁻¹ ^ 3 ≤ (Fintype.card F : ℝ)⁻¹ ^ (3 - i) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hinv0 : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  have hinv1 : (Fintype.card F : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact hcard
  exact pow_le_pow_of_le_one hinv0 hinv1 (by omega)

/-- **Independence / product factorization of `eventProb`.** Over a product sample space
`A × B` (independent uniform coordinates), the probability of a coordinatewise conjunction
factors: `Pr[E a.1 ∧ F a.2] = Pr[E] · Pr[F]`. (The conjunction filter is the Finset product
of the two filters; cardinalities multiply.) -/
theorem eventProb_prod_and {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (E : A → Prop) (G : B → Prop) :
    Probability.eventProb (fun p : A × B => E p.1 ∧ G p.2) =
      Probability.eventProb E * Probability.eventProb G := by
  classical
  rw [DHK.eventProb_eq_card_filter_div, DHK.eventProb_eq_card_filter_div,
      DHK.eventProb_eq_card_filter_div]
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, Fintype.card_prod]
  congr 2
  rw [← Finset.univ_product_univ, Finset.filter_product, Finset.card_product]

/-- **Statistical distance is sub-additive over independent products** (the hybrid /
triangle bound). For normalized mass functions (`∑ = 1`) on `A` and on `B`, the product law
`(a,b) ↦ p₁ a · q₁ b` is within L1 distance `statDist p₁ p₂ + statDist q₁ q₂` of
`(a,b) ↦ p₂ a · q₂ b`. The single intermediate hybrid `(a,b) ↦ p₂ a · q₁ b` gives the
two-term telescope. -/
theorem statDist_prod_le {A B : Type*} [Fintype A] [Fintype B]
    (p₁ p₂ : A → ℝ) (q₁ q₂ : B → ℝ)
    (hp₂ : ∑ a, p₂ a = 1) (hq₁ : ∑ b, q₁ b = 1)
    (hp₂nn : ∀ a, 0 ≤ p₂ a) (hq₁nn : ∀ b, 0 ≤ q₁ b) :
    statDist (fun ab : A × B => p₁ ab.1 * q₁ ab.2)
        (fun ab : A × B => p₂ ab.1 * q₂ ab.2) ≤
      statDist p₁ p₂ + statDist q₁ q₂ := by
  classical
  -- Triangle through the hybrid `(a,b) ↦ p₂ a · q₁ b`.
  refine (statDist_triangle _ (fun ab : A × B => p₂ ab.1 * q₁ ab.2) _).trans ?_
  gcongr
  · -- First term: `∑ |p₁ a q₁ b − p₂ a q₁ b| = (∑_b q₁ b)(∑_a |p₁ a − p₂ a|) = statDist p₁ p₂`.
    unfold statDist
    rw [Fintype.sum_prod_type]
    calc ∑ a : A, ∑ b : B, |p₁ a * q₁ b - p₂ a * q₁ b|
        = ∑ a : A, ∑ b : B, |p₁ a - p₂ a| * q₁ b := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [← sub_mul, abs_mul, abs_of_nonneg (hq₁nn b)]
      _ = ∑ a : A, |p₁ a - p₂ a| * (∑ b : B, q₁ b) := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      _ = ∑ a : A, |p₁ a - p₂ a| := by rw [hq₁]; simp
      _ ≤ ∑ a : A, |p₁ a - p₂ a| := le_refl _
  · -- Second term: `∑ |p₂ a q₁ b − p₂ a q₂ b| = (∑_a p₂ a)(∑_b |q₁ b − q₂ b|) = statDist q₁ q₂`.
    unfold statDist
    rw [Fintype.sum_prod_type]
    calc ∑ a : A, ∑ b : B, |p₂ a * q₁ b - p₂ a * q₂ b|
        = ∑ a : A, p₂ a * (∑ b : B, |q₁ b - q₂ b|) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hp₂nn a)]
      _ = (∑ a : A, p₂ a) * (∑ b : B, |q₁ b - q₂ b|) := by rw [Finset.sum_mul]
      _ = ∑ b : B, |q₁ b - q₂ b| := by rw [hp₂]; simp
      _ ≤ ∑ b : B, |q₁ b - q₂ b| := le_refl _

/-! ### The plane law (first, harder inequality)

The plane-distribution inequality rests on two affine-Grassmann observations: (a) the three
points of `U` are close to three independent uniform points, and (b) the plane through three
uniform points is a uniform plane. The statistical distances are stated for mass functions, and
each observation is a separate lemma. -/

/-- The plane spanned by three points `a, b, c ∈ F^d`: base `a`, directions `b - a`,
`c - a`. -/
def planeOfThree {d : ℕ} (a b c : Fin d → F) : Plane F d :=
  { base := a, dir1 := fun j => b j - a j, dir2 := fun j => c j - a j }

/-- **`planeOfThree` is a bijection** `(F^d)³ ≃ Plane F d`. The `Plane` structure here is
just `base + 2 directions` with no independence requirement, so the affine-span map
`(a, b, c) ↦ {base := a, dir1 := b - a, dir2 := c - a}` is invertible coordinatewise:
its inverse is `P ↦ (P.base, P.base + P.dir1, P.base + P.dir2)`. (This is why the
"degenerate triple" slack of the paper's observation (b) is `0` for this `Plane` type, which
admits degenerate planes: the deviation the paper attributes to affinely dependent triples
appears only when planes are required to be 2-dimensional flats.) -/
def planeOfThreeEquiv (d : ℕ) :
    ((Fin d → F) × (Fin d → F) × (Fin d → F)) ≃ Plane F d where
  toFun abc := planeOfThree abc.1 abc.2.1 abc.2.2
  invFun P := (P.base, fun j => P.base j + P.dir1 j, fun j => P.base j + P.dir2 j)
  left_inv := by
    rintro ⟨a, b, c⟩
    simp only [planeOfThree]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext j <;> ring
  right_inv := by
    rintro ⟨base, dir1, dir2⟩
    simp only [planeOfThree]
    refine Plane.ext rfl ?_ ?_ <;> funext j <;> ring

/-! ### The single-`U` three-point model `SubSpThree` (the Claim 4.13 coupling)

The paper samples one subspace `U ∈ SubSp(R)` and then three points *in that same
`U`* (the plane `P ⊆ U` is their affine span). The shared `U` is what makes Claim 4.13's
conditioning argument nontrivial; modelling the three points as three *independent* `U`-draws
trivializes it (and gives the wrong bound). We therefore work over a single shared `R`.

`SubSpThree F d m = SubSpRand F d × Param × Param × Param`, where `Param = F^m × F^3` is one
`(s, t)` flat- and extra-parameter pair: one subspace `U` (selected by `R`) and three
independent parameter pairs selecting three points `subSpPoint C R sᵢ tᵢ ∈ U`. -/

/-- One `(s, t)` parameter pair selecting a point of `U`: flat-parameter `s ∈ F^m` and
extra-parameter `t ∈ F^3`. -/
abbrev SubSpParam (F : Type*) (m : ℕ) := (Fin m → F) × (Fin 3 → F)

/-- The single-`U` three-point sample space: one subspace selection `R` (one `U`) together
with three independent parameter pairs, selecting three points of the same `U`. -/
abbrev SubSpThree (F : Type*) (d m : ℕ) :=
  SubSpRand F d × SubSpParam F m × SubSpParam F m × SubSpParam F m

/-- The `i`-th (0,1,2) point of the *shared* subspace `U` selected by `ω : SubSpThree`. All
three points lie in the same `U` (= `ω.1`). -/
def subSpThreePt {d m : ℕ} (C : CommonFlat F d m) (ω : SubSpThree F d m) :
    Fin 3 → (Fin d → F)
  | 0 => subSpPoint C ω.1 ω.2.1.1 ω.2.1.2
  | 1 => subSpPoint C ω.1 ω.2.2.1.1 ω.2.2.1.2
  | 2 => subSpPoint C ω.1 ω.2.2.2.1 ω.2.2.2.2

/-- The **single-`U` three-point joint law**: the probability, over a uniform
`ω : SubSpThree` (one subspace `U`, three parameter pairs), that the three shared-`U` points
equal `(a, b, c)`. This is the paper's "three random points chosen within `U`" joint law. -/
def threePtLaw {d m : ℕ} (C : CommonFlat F d m)
    (abc : (Fin d → F) × (Fin d → F) × (Fin d → F)) : ℝ :=
  Probability.eventProb (fun ω : SubSpThree F d m =>
    subSpThreePt C ω 0 = abc.1 ∧ subSpThreePt C ω 1 = abc.2.1 ∧
      subSpThreePt C ω 2 = abc.2.2)

/-- The uniform three-point law on `(F^d)³`: `|F|⁻ᵈ · |F|⁻ᵈ · |F|⁻ᵈ`. -/
def uniformThreeLaw (F : Type*) [Fintype F] (d : ℕ)
    (_abc : (Fin d → F) × (Fin d → F) × (Fin d → F)) : ℝ :=
  (Fintype.card F : ℝ)⁻¹ ^ d * ((Fintype.card F : ℝ)⁻¹ ^ d * (Fintype.card F : ℝ)⁻¹ ^ d)

/-! #### The 3-step hybrid (telescoping) over the joint law `(R, p₁, p₂, p₃)`

Following the paper (§4.2): "apply the second-inequality argument three
consecutive times; at each application, `U` is conditioned on containing the affine space
generated by `U₀` and the previously selected points." We realize this as a telescoping
through hybrids that swap one point at a time from "shared-`U` SP point" to "uniform point".

To express each intermediate as a mass function on a fixed sample space we extend the sample
space by three *independent uniform* points `q ∈ (F^d)³` (`SubSpThreeExt`). The hybrid `H i`
uses the uniform `q j` for the first `i` coordinates and the shared-`U` SP point `subSpThreePt`
for coordinates `j ≥ i`:

* `H 0 = threePtLaw C` (all three coordinates shared-`U`; the `q`'s marginalize out);
* `H 3 = uniformThreeLaw` (all three coordinates uniform; the `R`/params marginalize out);
* the step `H i → H (i+1)` swaps coordinate `i` from the shared-`U` SP point to uniform.

The step `H i → H (i+1)` is the paper's conditional over-weight on the conditioning flat
generated by `U₀` and the `2 - i` later SP points (dimension `m + 2 - i`), bounded by
`|U_cond| / |U| = |F|^{(m+2-i) - (m+3)} = |F|^{-(i+1)}` (`hybrid_step_statDist_le`). -/

/-- The extended sample space: the single-`U` three-point sample together with three
*independent uniform* points (used to realize the hybrids). -/
abbrev SubSpThreeExt (F : Type*) (d m : ℕ) :=
  SubSpThree F d m × (Fin d → F) × (Fin d → F) × (Fin d → F)

/-- The three independent uniform points carried by an extended sample. -/
def extPt {d m : ℕ} (ω : SubSpThreeExt F d m) : Fin 3 → (Fin d → F)
  | 0 => ω.2.1
  | 1 => ω.2.2.1
  | 2 => ω.2.2.2

/-- The `i`-th coordinate of hybrid `H k`: the uniform point `extPt i` if `i < k`, else the
shared-`U` SP point `subSpThreePt i`. -/
def hybridCoord {d m : ℕ} (C : CommonFlat F d m) (k : ℕ) (ω : SubSpThreeExt F d m)
    (i : Fin 3) : Fin d → F :=
  if (i : ℕ) < k then extPt ω i else subSpThreePt C ω.1 i

/-- The hybrid mass function `H k` on `(F^d)³`: coordinates `< k` are uniform, the rest are
the shared-`U` SP points. `H 0 = threePtLaw`, `H 3 = uniformThreeLaw` (proved below). -/
def hybridLaw {d m : ℕ} (C : CommonFlat F d m) (k : ℕ)
    (abc : (Fin d → F) × (Fin d → F) × (Fin d → F)) : ℝ :=
  Probability.eventProb (fun ω : SubSpThreeExt F d m =>
    hybridCoord C k ω 0 = abc.1 ∧ hybridCoord C k ω 1 = abc.2.1 ∧
      hybridCoord C k ω 2 = abc.2.2)

/-- **Each hybrid law is a probability mass function** (sums to 1). `hybridLaw C k` is the
fiber-probability of the map `ω ↦ (hybridCoord C k ω 0, hybridCoord C k ω 1, hybridCoord C k ω 2)`,
so its total mass over all target triples is `1` (`sum_eventProb_eq_one_of_unique`). -/
theorem sum_hybridLaw_eq_one {d m : ℕ} (C : CommonFlat F d m) (k : ℕ) :
    ∑ abc : (Fin d → F) × (Fin d → F) × (Fin d → F), hybridLaw C k abc = 1 := by
  classical
  have hrw : (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) => hybridLaw C k abc)
      = (fun abc => Probability.eventProb (fun ω : SubSpThreeExt F d m =>
          (hybridCoord C k ω 0, hybridCoord C k ω 1, hybridCoord C k ω 2) = abc)) := by
    funext abc
    unfold hybridLaw
    congr 1
    funext ω
    simp only [Prod.ext_iff]
  rw [hrw]
  exact Probability.sum_eventProb_eq_one_of_unique
    (fun ω : SubSpThreeExt F d m =>
      (hybridCoord C k ω 0, hybridCoord C k ω 1, hybridCoord C k ω 2))

omit [DecidableEq F] in
/-- **Hybrid endpoint `k = 0` is the shared-`U` three-point law.** With `k = 0` no
coordinate is uniform (`hybridCoord` is always the SP point), so the three independent
uniform points `q` are unused and marginalize out, leaving `threePtLaw`. -/
theorem hybridLaw_zero {d m : ℕ} (C : CommonFlat F d m) :
    hybridLaw C 0 = threePtLaw C := by
  classical
  funext abc
  unfold hybridLaw threePtLaw
  have hcoord : ∀ ω : SubSpThreeExt F d m, ∀ i : Fin 3,
      hybridCoord C 0 ω i = subSpThreePt C ω.1 i := by
    intro ω i; unfold hybridCoord; simp
  -- The event depends only on `ω.1 : SubSpThree`, so marginalize away the three uniform points.
  rw [show (fun ω : SubSpThreeExt F d m =>
        hybridCoord C 0 ω 0 = abc.1 ∧ hybridCoord C 0 ω 1 = abc.2.1 ∧
          hybridCoord C 0 ω 2 = abc.2.2) =
      (fun ω : SubSpThreeExt F d m =>
        (fun w : SubSpThree F d m => subSpThreePt C w 0 = abc.1 ∧
          subSpThreePt C w 1 = abc.2.1 ∧ subSpThreePt C w 2 = abc.2.2) ω.1) by
        funext ω; simp only [hcoord ω]]
  exact DHK.eventProb_fst (β := (Fin d → F) × (Fin d → F) × (Fin d → F))
    (fun w : SubSpThree F d m => subSpThreePt C w 0 = abc.1 ∧
      subSpThreePt C w 1 = abc.2.1 ∧ subSpThreePt C w 2 = abc.2.2)

/-- **Hybrid endpoint `k = 3` is the uniform three-point law.** With `k = 3` every
coordinate is the corresponding *independent uniform* point `q i`, so the joint law is the
product of three independent uniform-point laws `= |F|⁻ᵈ · |F|⁻ᵈ · |F|⁻ᵈ`. -/
theorem hybridLaw_three {d m : ℕ} (C : CommonFlat F d m) :
    hybridLaw C 3 = uniformThreeLaw F d := by
  classical
  funext abc
  unfold hybridLaw uniformThreeLaw
  have : Nonempty (SubSpThree F d m) := inferInstance
  -- With `k = 3`, every `hybridCoord` is the uniform `extPt`, depending only on `ω.2`.
  have hcoord : ∀ ω : SubSpThreeExt F d m, ∀ i : Fin 3,
      hybridCoord C 3 ω i = extPt ω i := by
    intro ω i; unfold hybridCoord; simp [Fin.is_lt]
  rw [show (fun ω : SubSpThreeExt F d m =>
        hybridCoord C 3 ω 0 = abc.1 ∧ hybridCoord C 3 ω 1 = abc.2.1 ∧
          hybridCoord C 3 ω 2 = abc.2.2) =
      (fun ω : SubSpThree F d m × ((Fin d → F) × (Fin d → F) × (Fin d → F)) =>
        (fun q : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          q.1 = abc.1 ∧ q.2.1 = abc.2.1 ∧ q.2.2 = abc.2.2)
            ((Equiv.prodComm (SubSpThree F d m)
              ((Fin d → F) × (Fin d → F) × (Fin d → F)) ω)).1) by
        funext ω
        simp only [hcoord ω, extPt, Equiv.prodComm_apply, Prod.swap]]
  -- Marginalize away `ω.1 : SubSpThree` via `prodComm` + `eventProb_fst`.
  rw [DHK.eventProb_comp_equiv (Equiv.prodComm (SubSpThree F d m)
        ((Fin d → F) × (Fin d → F) × (Fin d → F)))
      (fun p : ((Fin d → F) × (Fin d → F) × (Fin d → F)) × SubSpThree F d m =>
        p.1.1 = abc.1 ∧ p.1.2.1 = abc.2.1 ∧ p.1.2.2 = abc.2.2),
      DHK.eventProb_fst (β := SubSpThree F d m)
        (fun q : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          q.1 = abc.1 ∧ q.2.1 = abc.2.1 ∧ q.2.2 = abc.2.2)]
  -- Factor the three independent uniform points.
  rw [eventProb_prod_and (A := Fin d → F) (B := (Fin d → F) × (Fin d → F))
    (E := fun a => a = abc.1) (G := fun bc => bc.1 = abc.2.1 ∧ bc.2 = abc.2.2)]
  rw [eventProb_prod_and (A := Fin d → F) (B := Fin d → F)
    (E := fun b => b = abc.2.1) (G := fun c => c = abc.2.2)]
  rw [eventProb_eq_const abc.1, eventProb_eq_const abc.2.1, eventProb_eq_const abc.2.2]
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [inv_pow]

/-- **Coordinate-0 marginal (pushforward) of the hybrid law.** Summing `hybridLaw C k`
over the fiber `{abc.1 = y₀}` (the `Prod.fst` pushforward) recovers the marginal
single-point probability `Pr[hybridCoord C k · 0 = y₀]`. This is the data-processing tool
that lets us lower-bound the per-step joint SD by the coordinate-0 single-point SD. -/
theorem hybridLaw_fst_marginal {d m : ℕ} (C : CommonFlat F d m) (k : ℕ) (y₀ : Fin d → F) :
    (∑ abc ∈ Finset.univ.filter
        (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) => abc.1 = y₀), hybridLaw C k abc) =
      Probability.eventProb (fun ω : SubSpThreeExt F d m => hybridCoord C k ω 0 = y₀) := by
  classical
  have hfib := eventProb_comp_eq_sum_fiber
    (fun ω : SubSpThreeExt F d m => (hybridCoord C k ω 0, hybridCoord C k ω 1, hybridCoord C k ω 2))
    (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) => abc.1) y₀
  simp only at hfib
  rw [hfib]
  apply Finset.sum_congr rfl
  intro abc _
  unfold hybridLaw
  congr 1
  funext ω
  simp only [Prod.ext_iff]

omit [DecidableEq F] in
/-- **The `H 0` coordinate-0 marginal is the SP point law.** With `k = 0`, coordinate `0`
is the shared-`U` SP point `subSpThreePt C ω.1 0 = subSpPoint C R s₀ t₀`; marginalizing away
the two other parameter pairs and the three extension points recovers `subSpYLaw`. -/
theorem hybridCoord_zero_marginal {d m : ℕ} (C : CommonFlat F d m) (y₀ : Fin d → F) :
    Probability.eventProb (fun ω : SubSpThreeExt F d m => hybridCoord C 0 ω 0 = y₀) = subSpYLaw C y₀ := by
  classical
  have hc : (fun ω : SubSpThreeExt F d m => hybridCoord C 0 ω 0 = y₀)
      = (fun ω : SubSpThreeExt F d m => subSpPoint C ω.1.1 ω.1.2.1.1 ω.1.2.1.2 = y₀) := by
    funext ω; unfold hybridCoord; simp only [Nat.not_lt_zero, ite_false]; rfl
  rw [hc]
  let e : SubSpThreeExt F d m ≃
      SubSpY F d m × (SubSpParam F m × SubSpParam F m × ((Fin d → F) × (Fin d → F) × (Fin d → F))) :=
    { toFun := fun ω => ((ω.1.1, ω.1.2.1.1, ω.1.2.1.2), (ω.1.2.2.1, ω.1.2.2.2, ω.2))
      invFun := fun p => ((p.1.1, (p.1.2.1, p.1.2.2), p.2.1, p.2.2.1), p.2.2.2)
      left_inv := by rintro ⟨⟨R, ⟨s,t⟩, p1, p2⟩, q⟩; rfl
      right_inv := by rintro ⟨⟨R, s, t⟩, p1, p2, q⟩; rfl }
  rw [show (fun ω : SubSpThreeExt F d m => subSpPoint C ω.1.1 ω.1.2.1.1 ω.1.2.1.2 = y₀)
      = (fun ω : SubSpThreeExt F d m =>
        (fun p : SubSpY F d m × _ => subSpPoint C p.1.1 p.1.2.1 p.1.2.2 = y₀) (e ω)) from rfl]
  rw [DHK.eventProb_comp_equiv e
    (fun p : SubSpY F d m × (SubSpParam F m × SubSpParam F m ×
        ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
      subSpPoint C p.1.1 p.1.2.1 p.1.2.2 = y₀)]
  rw [DHK.eventProb_fst (β := SubSpParam F m × SubSpParam F m ×
        ((Fin d → F) × (Fin d → F) × (Fin d → F)))
    (fun ω' : SubSpY F d m => subSpPoint C ω'.1 ω'.2.1 ω'.2.2 = y₀)]
  rfl

/-- **The `H 1` coordinate-0 marginal is the uniform point law.** With `k = 1`, coordinate
`0` is the independent uniform extension point `extPt ω 0 = ω.2.1`, so its marginal is the
uniform `|F|⁻ᵈ`. -/
theorem hybridCoord_one_marginal {d m : ℕ} (C : CommonFlat F d m) (y₀ : Fin d → F) :
    Probability.eventProb (fun ω : SubSpThreeExt F d m => hybridCoord C 1 ω 0 = y₀)
      = uniformPointLaw F d y₀ := by
  classical
  have hc : (fun ω : SubSpThreeExt F d m => hybridCoord C 1 ω 0 = y₀)
      = (fun ω : SubSpThreeExt F d m => ω.2.1 = y₀) := by
    funext ω; unfold hybridCoord extPt; simp
  rw [hc]
  let e : SubSpThreeExt F d m ≃ (Fin d → F) × (SubSpThree F d m × (Fin d → F) × (Fin d → F)) :=
    { toFun := fun ω => (ω.2.1, (ω.1, ω.2.2.1, ω.2.2.2))
      invFun := fun p => (p.2.1, (p.1, p.2.2.1, p.2.2.2))
      left_inv := by rintro ⟨a,b,c,d⟩; rfl
      right_inv := by rintro ⟨a,b,c,d⟩; rfl }
  rw [show (fun ω : SubSpThreeExt F d m => ω.2.1 = y₀)
      = (fun ω : SubSpThreeExt F d m =>
        (fun p : (Fin d → F) × (SubSpThree F d m × (Fin d → F) × (Fin d → F)) => p.1 = y₀)
          (e ω)) from rfl]
  rw [DHK.eventProb_comp_equiv e
    (fun p : (Fin d → F) × (SubSpThree F d m × (Fin d → F) × (Fin d → F)) => p.1 = y₀)]
  rw [DHK.eventProb_fst (β := SubSpThree F d m × (Fin d → F) × (Fin d → F))
    (fun a : Fin d → F => a = y₀)]
  rw [eventProb_eq_const y₀, uniformPointLaw, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, inv_pow]

/-- **Data-processing lower bound for the first hybrid step.** The coordinate-0 `Prod.fst`
pushforward is L1-nonexpansive (`statDist_pushforward_le`) and carries `hybridLaw C 0` to
`subSpYLaw C` and `hybridLaw C 1` to `uniformPointLaw F d` (`hybridCoord_zero_marginal`,
`hybridCoord_one_marginal`). Hence the joint statistical distance `statDist (H 0) (H 1)` is at
least the single-point statistical distance `statDist (subSpYLaw) (uniform)`.

So the first hybrid step is at least the point-marginal distance of the second inequality of
Claim 4.13, which is `2·Pr[y ∈ U₀]` (the folded L1 distance; `statDistPoint_le` bounds it by
`2|F|⁻³`), not `|F|⁻³`. -/
theorem statDistPoint_le_hybrid_step_zero {d m : ℕ} (C : CommonFlat F d m) :
    statDist (subSpYLaw C) (uniformPointLaw F d) ≤
      statDist (hybridLaw C 0) (hybridLaw C 1) := by
  classical
  have hpf := statDist_pushforward_le
    (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) => abc.1)
    (hybridLaw C 0) (hybridLaw C 1)
  have hp0 : (fun y₀ : Fin d → F =>
        ∑ abc ∈ Finset.univ.filter (fun abc => abc.1 = y₀), hybridLaw C 0 abc)
      = subSpYLaw C := by
    funext y₀; rw [hybridLaw_fst_marginal C 0 y₀, hybridCoord_zero_marginal C y₀]
  have hp1 : (fun y₀ : Fin d → F =>
        ∑ abc ∈ Finset.univ.filter (fun abc => abc.1 = y₀), hybridLaw C 1 abc)
      = uniformPointLaw F d := by
    funext y₀; rw [hybridLaw_fst_marginal C 1 y₀, hybridCoord_one_marginal C y₀]
  rw [hp0, hp1] at hpf
  exact hpf

/-- **Product form of the `H 2` hybrid law.** With `k = 2`, coordinate `0` is the
independent uniform point `extPt 0 = ω.2.1`, coordinate `1` the independent uniform
`extPt 1 = ω.2.2.1`, and coordinate `2` the shared-`U` SP point
`subSpThreePt C ω.1 2 = subSpPoint C R s₂ t₂`. These three are independent factors of the
sample, so the joint law factors as `|F|⁻ᵈ · |F|⁻ᵈ · subSpYLaw C c`. (The third factor is the
SP point law, exactly the coordinate-2 conditional; the first two are uniform.) -/
theorem hybridLaw_two_eq_prod {d m : ℕ} (C : CommonFlat F d m)
    (abc : (Fin d → F) × (Fin d → F) × (Fin d → F)) :
    hybridLaw C 2 abc =
      uniformPointLaw F d abc.1 *
        (uniformPointLaw F d abc.2.1 * subSpYLaw C abc.2.2) := by
  classical
  obtain ⟨a, b, c⟩ := abc
  unfold hybridLaw
  have hc : (fun ω : SubSpThreeExt F d m =>
        hybridCoord C 2 ω 0 = a ∧ hybridCoord C 2 ω 1 = b ∧ hybridCoord C 2 ω 2 = c)
      = (fun ω : SubSpThreeExt F d m =>
        ω.2.1 = a ∧ ω.2.2.1 = b ∧
          subSpPoint C ω.1.1 ω.1.2.2.2.1 ω.1.2.2.2.2 = c) := by
    funext ω
    unfold hybridCoord extPt subSpThreePt
    simp
  rw [hc]
  -- Reindex `SubSpThreeExt` to `(extPt0) × (extPt1) × (SubSpY-for-coord-2)`, discarding the
  -- unused params/ext-point.
  let e : SubSpThreeExt F d m ≃
      ((Fin d → F) × (Fin d → F) × SubSpY F d m) ×
        (SubSpParam F m × SubSpParam F m × (Fin d → F)) :=
    { toFun := fun ω =>
        ((ω.2.1, ω.2.2.1, (ω.1.1, ω.1.2.2.2.1, ω.1.2.2.2.2)),
          (ω.1.2.1, ω.1.2.2.1, ω.2.2.2))
      invFun := fun p =>
        ((p.1.2.2.1, p.2.1, p.2.2.1, (p.1.2.2.2.1, p.1.2.2.2.2)),
          (p.1.1, p.1.2.1, p.2.2.2))
      left_inv := by rintro ⟨⟨R, s0t0, s1t1, ⟨s2, t2⟩⟩, e0, e1, e2⟩; rfl
      right_inv := by rintro ⟨⟨e0, e1, ⟨R, s2, t2⟩⟩, s0t0, s1t1, e2⟩; rfl }
  rw [show (fun ω : SubSpThreeExt F d m =>
        ω.2.1 = a ∧ ω.2.2.1 = b ∧ subSpPoint C ω.1.1 ω.1.2.2.2.1 ω.1.2.2.2.2 = c)
      = (fun ω : SubSpThreeExt F d m =>
        (fun p : ((Fin d → F) × (Fin d → F) × SubSpY F d m) × _ =>
          p.1.1 = a ∧ p.1.2.1 = b ∧ subSpPoint C p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 = c)
            (e ω)) from rfl]
  rw [DHK.eventProb_comp_equiv e
    (fun p : ((Fin d → F) × (Fin d → F) × SubSpY F d m) ×
        (SubSpParam F m × SubSpParam F m × (Fin d → F)) =>
      p.1.1 = a ∧ p.1.2.1 = b ∧ subSpPoint C p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 = c)]
  -- Marginalize away the unused second component.
  rw [DHK.eventProb_fst (β := SubSpParam F m × SubSpParam F m × (Fin d → F))
    (fun p : (Fin d → F) × (Fin d → F) × SubSpY F d m =>
      p.1 = a ∧ p.2.1 = b ∧ subSpPoint C p.2.2.1 p.2.2.2.1 p.2.2.2.2 = c)]
  -- Factor the three independent uniform/SP coordinates.
  rw [eventProb_prod_and (A := Fin d → F) (B := (Fin d → F) × SubSpY F d m)
    (E := fun x => x = a)
    (G := fun bc => bc.1 = b ∧ subSpPoint C bc.2.1 bc.2.2.1 bc.2.2.2 = c)]
  rw [eventProb_prod_and (A := Fin d → F) (B := SubSpY F d m)
    (E := fun x => x = b)
    (G := fun ω' => subSpPoint C ω'.1 ω'.2.1 ω'.2.2 = c)]
  rw [eventProb_eq_const a, eventProb_eq_const b]
  -- The remaining factor is the SP point law `subSpYLaw C c`.
  have hsub : Probability.eventProb (fun ω' : SubSpY F d m =>
        subSpPoint C ω'.1 ω'.2.1 ω'.2.2 = c) = subSpYLaw C c := rfl
  rw [hsub]
  rw [uniformPointLaw, uniformPointLaw, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, inv_pow]

/-- **Product form of the `H 3` hybrid law.** With `k = 3`, all three coordinates are the
independent uniform points `extPt 0/1/2`, so the joint law factors as `|F|⁻ᵈ · |F|⁻ᵈ ·
|F|⁻ᵈ = uniformPointLaw · uniformPointLaw · uniformPointLaw`. (A reformulation of
`hybridLaw_three` in the product shape matching `hybridLaw_two_eq_prod`.) -/
theorem hybridLaw_three_eq_prod {d m : ℕ} (C : CommonFlat F d m)
    (abc : (Fin d → F) × (Fin d → F) × (Fin d → F)) :
    hybridLaw C 3 abc =
      uniformPointLaw F d abc.1 *
        (uniformPointLaw F d abc.2.1 * uniformPointLaw F d abc.2.2) := by
  rw [hybridLaw_three]
  unfold uniformThreeLaw uniformPointLaw
  ring

/-- **The joint law of coords 1,2 (two SP points sharing one `U`).** The probability, over a
uniform extended sample, that the two shared-`U` SP points `subSpThreePt C ω.1 1` and
`subSpThreePt C ω.1 2` equal `(b, c)`. This is the coord-(1,2) marginal in `H 1`; coord 0
(uniform `extPt 0`) factors out. -/
def twoPtSharedULaw {d m : ℕ} (C : CommonFlat F d m) (b c : Fin d → F) : ℝ :=
  Probability.eventProb (fun ω : SubSpThreeExt F d m =>
    subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)

/-- **Product form of the `H 1` hybrid law.** With `k = 1`, coordinate `0` is the independent
uniform point `extPt 0 = ω.2.1`, and coordinates `1, 2` are the two shared-`U` SP points
`subSpThreePt C ω.1 1`, `subSpThreePt C ω.1 2`. The uniform coord 0 is independent of the
shared-`U` two-point block, so the joint law factors as
`uniformPointLaw F d abc.1 · twoPtSharedULaw C abc.2.1 abc.2.2`. -/
theorem hybridLaw_one_eq_prod {d m : ℕ} (C : CommonFlat F d m)
    (abc : (Fin d → F) × (Fin d → F) × (Fin d → F)) :
    hybridLaw C 1 abc =
      uniformPointLaw F d abc.1 * twoPtSharedULaw C abc.2.1 abc.2.2 := by
  classical
  obtain ⟨a, b, c⟩ := abc
  unfold hybridLaw twoPtSharedULaw
  -- coord 0 = ω.2.1 (uniform); coords 1,2 = the two SP points (depend on ω.1).
  have hc : (fun ω : SubSpThreeExt F d m =>
        hybridCoord C 1 ω 0 = a ∧ hybridCoord C 1 ω 1 = b ∧ hybridCoord C 1 ω 2 = c)
      = (fun ω : SubSpThreeExt F d m =>
        ω.2.1 = a ∧ subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) := by
    funext ω
    unfold hybridCoord extPt
    simp
  rw [hc]
  -- Reindex `SubSpThreeExt` as `(extPt0) × (SubSpThree × ext1 × ext2)`.
  let e : SubSpThreeExt F d m ≃
      (Fin d → F) × (SubSpThree F d m × (Fin d → F) × (Fin d → F)) :=
    { toFun := fun ω => (ω.2.1, (ω.1, ω.2.2.1, ω.2.2.2))
      invFun := fun p => (p.2.1, (p.1, p.2.2.1, p.2.2.2))
      left_inv := by rintro ⟨w, e0, e1, e2⟩; rfl
      right_inv := by rintro ⟨e0, w, e1, e2⟩; rfl }
  rw [show (fun ω : SubSpThreeExt F d m =>
        ω.2.1 = a ∧ subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)
      = (fun ω : SubSpThreeExt F d m =>
        (fun p : (Fin d → F) × (SubSpThree F d m × (Fin d → F) × (Fin d → F)) =>
          p.1 = a ∧ subSpThreePt C p.2.1 1 = b ∧ subSpThreePt C p.2.1 2 = c) (e ω)) from rfl]
  rw [DHK.eventProb_comp_equiv e
    (fun p : (Fin d → F) × (SubSpThree F d m × (Fin d → F) × (Fin d → F)) =>
      p.1 = a ∧ subSpThreePt C p.2.1 1 = b ∧ subSpThreePt C p.2.1 2 = c)]
  -- Factor uniform coord 0 from the (SubSpThree × ext) block.
  rw [eventProb_prod_and (A := Fin d → F)
    (B := SubSpThree F d m × (Fin d → F) × (Fin d → F))
    (E := fun x => x = a)
    (G := fun p => subSpThreePt C p.1 1 = b ∧ subSpThreePt C p.1 2 = c)]
  rw [eventProb_eq_const a]
  -- The two-point block depends only on `SubSpThree` (`ω.1`); marginalize away `ext1 × ext2`.
  rw [DHK.eventProb_fst (β := (Fin d → F) × (Fin d → F))
    (fun w : SubSpThree F d m => subSpThreePt C w 1 = b ∧ subSpThreePt C w 2 = c)]
  -- Re-inflate to `SubSpThreeExt` for `twoPtSharedULaw` (marginalize back in `ext`).
  rw [show Probability.eventProb (fun ω : SubSpThreeExt F d m =>
        subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)
      = Probability.eventProb (fun p : SubSpThree F d m × ((Fin d → F) × (Fin d → F) × (Fin d → F)) =>
        (fun w : SubSpThree F d m => subSpThreePt C w 1 = b ∧ subSpThreePt C w 2 = c) p.1)
      from rfl]
  rw [DHK.eventProb_fst (β := (Fin d → F) × (Fin d → F) × (Fin d → F))
    (fun w : SubSpThree F d m => subSpThreePt C w 1 = b ∧ subSpThreePt C w 2 = c)]
  rw [uniformPointLaw, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]

/-- **Coord-2 marginal of the shared-`U` two-point law.** Summing `twoPtSharedULaw C b c`
over `b` recovers the single SP-point law `subSpYLaw C c` of coordinate 2: the fibers
`{SP1 = b ∧ SP2 = c}` partition `{SP2 = c}`, whose probability is exactly the marginal law
of one shared-`U` SP point (`subSpYLaw`, after discarding the unused params/ext points).
This is the chain-rule weight `M(c)` (which sums to `1`) for the coord-2 fiber split. -/
theorem twoPtSharedULaw_snd_marginal {d m : ℕ} (C : CommonFlat F d m) (c : Fin d → F) :
    ∑ b : Fin d → F, twoPtSharedULaw C b c = subSpYLaw C c := by
  classical
  unfold twoPtSharedULaw
  -- `∑_b Pr[SP1 = b ∧ SP2 = c] = Pr[SP2 = c]`: partition the `SP2 = c` event by `SP1`.
  have hpart : ∑ b : Fin d → F,
        Probability.eventProb (fun ω : SubSpThreeExt F d m =>
          subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)
      = Probability.eventProb (fun ω : SubSpThreeExt F d m => subSpThreePt C ω.1 2 = c) := by
    simp only [DHK.eventProb_eq_card_filter_div, ← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, _, h⟩; exact h
      · intro h; exact ⟨subSpThreePt C ω.1 1, rfl, h⟩
    · intro b₁ _ b₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rintro ω h1 h2
      exact hne (h1.1.symm.trans h2.1)
  rw [hpart]
  -- `Pr[SP2 = c]` depends only on `(R, s₂, t₂)`; reindex to `SubSpY` and discard the rest.
  unfold subSpYLaw subSpY
  have hc2 : (fun ω : SubSpThreeExt F d m => subSpThreePt C ω.1 2 = c)
      = (fun ω : SubSpThreeExt F d m =>
        subSpPoint C ω.1.1 ω.1.2.2.2.1 ω.1.2.2.2.2 = c) := by
    funext ω; rfl
  rw [hc2]
  let e : SubSpThreeExt F d m ≃
      SubSpY F d m × (SubSpParam F m × SubSpParam F m × ((Fin d → F) × (Fin d → F) × (Fin d → F))) :=
    { toFun := fun ω => ((ω.1.1, ω.1.2.2.2.1, ω.1.2.2.2.2), (ω.1.2.1, ω.1.2.2.1, ω.2))
      invFun := fun p => ((p.1.1, p.2.1, p.2.2.1, (p.1.2.1, p.1.2.2)), p.2.2.2)
      left_inv := by rintro ⟨⟨R, p0, p1, ⟨s2, t2⟩⟩, q⟩; rfl
      right_inv := by rintro ⟨⟨R, s2, t2⟩, p0, p1, q⟩; rfl }
  rw [show (fun ω : SubSpThreeExt F d m => subSpPoint C ω.1.1 ω.1.2.2.2.1 ω.1.2.2.2.2 = c)
      = (fun ω : SubSpThreeExt F d m =>
        (fun p : SubSpY F d m × _ => subSpPoint C p.1.1 p.1.2.1 p.1.2.2 = c) (e ω)) from rfl]
  rw [DHK.eventProb_comp_equiv e
    (fun p : SubSpY F d m × (SubSpParam F m × SubSpParam F m ×
        ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
      subSpPoint C p.1.1 p.1.2.1 p.1.2.2 = c)]
  rw [DHK.eventProb_fst (β := SubSpParam F m × SubSpParam F m ×
        ((Fin d → F) × (Fin d → F) × (Fin d → F)))
    (fun ω' : SubSpY F d m => subSpPoint C ω'.1 ω'.2.1 ω'.2.2 = c)]

/-- **The `H 2 → H 3` step distance equals the point-marginal distance.** Coordinates `0, 1`
are independent uniform in both `H 2` and `H 3` (and factor out with total mass `1`), and the
law of coordinate `2` is `subSpYLaw C` in `H 2` and `uniformPointLaw F d` in `H 3`; so the joint
statistical distance equals `statDist (subSpYLaw C) (uniformPointLaw F d)`. This is the `i = 2`
case of the paper's per-step argument, where the conditioning is vacuous: no later SP points
constrain `U`. -/
theorem statDist_hybrid_two_three_eq {d m : ℕ} (C : CommonFlat F d m) :
    statDist (hybridLaw C 2) (hybridLaw C 3) =
      statDist (subSpYLaw C) (uniformPointLaw F d) := by
  classical
  -- Reindex the value-triple `(a,b,c)` as `((a,b), c) : Ctx × X` with `Ctx = (F^d)²`.
  let r : ((Fin d → F) × (Fin d → F)) × (Fin d → F) ≃
      (Fin d → F) × (Fin d → F) × (Fin d → F) :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun abc => ((abc.1, abc.2.1), abc.2.2)
      left_inv := by rintro ⟨⟨a, b⟩, c⟩; rfl
      right_inv := by rintro ⟨a, b, c⟩; rfl }
  rw [← statDist_comp_equiv r (hybridLaw C 2) (hybridLaw C 3)]
  -- Chain rule over the context `(a,b)`.
  rw [statDist_prod_eq_sum_fiber
    (fun p => hybridLaw C 2 (r p)) (fun p => hybridLaw C 3 (r p))]
  -- Each context fiber is `|F|⁻²ᵈ · (subSpYLaw vs uniform)`; pull out the constant, sum to 1.
  have hfib : ∀ ab : (Fin d → F) × (Fin d → F),
      statDist (fun c => hybridLaw C 2 (r (ab, c))) (fun c => hybridLaw C 3 (r (ab, c)))
        = (uniformPointLaw F d ab.1 * uniformPointLaw F d ab.2) *
            statDist (subSpYLaw C) (uniformPointLaw F d) := by
    intro ab
    have h2 : (fun c => hybridLaw C 2 (r (ab, c)))
        = (fun c => (uniformPointLaw F d ab.1 * uniformPointLaw F d ab.2) * subSpYLaw C c) := by
      funext c
      rw [show r (ab, c) = (ab.1, ab.2, c) from rfl, hybridLaw_two_eq_prod]
      ring
    have h3 : (fun c => hybridLaw C 3 (r (ab, c)))
        = (fun c => (uniformPointLaw F d ab.1 * uniformPointLaw F d ab.2)
            * uniformPointLaw F d c) := by
      funext c
      rw [show r (ab, c) = (ab.1, ab.2, c) from rfl, hybridLaw_three_eq_prod]
      ring
    rw [h2, h3]
    have hcnn : (0 : ℝ) ≤ uniformPointLaw F d ab.1 * uniformPointLaw F d ab.2 := by
      unfold uniformPointLaw; positivity
    exact statDist_const_smul _ hcnn (subSpYLaw C) (uniformPointLaw F d)
  rw [Finset.sum_congr rfl (fun ab _ => hfib ab)]
  -- The context weights `∑_{ab} |F|⁻²ᵈ = 1`.
  rw [← Finset.sum_mul]
  have hweights : ∑ ab : (Fin d → F) × (Fin d → F),
      uniformPointLaw F d ab.1 * uniformPointLaw F d ab.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hu : ∑ x : Fin d → F, uniformPointLaw F d x = 1 := by
      unfold uniformPointLaw
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ← mul_pow]
      have hpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [mul_inv_cancel₀ hpos, one_pow]
    calc ∑ a : Fin d → F, ∑ b : Fin d → F,
          uniformPointLaw F d a * uniformPointLaw F d b
        = ∑ a : Fin d → F, uniformPointLaw F d a * (∑ b : Fin d → F, uniformPointLaw F d b) := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      _ = (∑ a : Fin d → F, uniformPointLaw F d a) * (∑ b : Fin d → F, uniformPointLaw F d b) := by
          rw [Finset.sum_mul]
      _ = 1 := by rw [hu]; ring
  rw [hweights, one_mul]

/-! ### The constrained per-context (coord-2 = `c`) conditional over-weight (`i = 1`)

The statistical distance between the (un-normalized) coord-1 fiber `b ↦ twoPtSharedULaw C b c`
(the joint mass `Pr[SP1 = b ∧ SP2 = c]`) and the re-scaled uniform `b ↦ subSpYLaw C c · |F|⁻ᵈ`
is at most `subSpYLaw C c · 2|F|⁻²` (`statDist_twoPt_fiber_le`). Conditioned on the *later*
point being `c`, the subspace `U` is forced to contain `aff(U₀, c)` (a flat of dimension
`m + 1`), and the fresh coord-1 SP point over-weights that flat by
`|aff(U₀,c)|/|U| = |F|^{(m+1)-(m+3)} = |F|⁻²`. The assembly mirrors `statDistPoint_le`: an
L1-fold over the over-weighted set (`statDist_twoPt_fiber_le`), the off-flat part sub-uniform
(`twoPtOffFlatLaw_le`, via the row-wise jointly-uniform fact `evalMat_jointly_uniform`), and the
on-flat mass totalling at most `|F|⁻² · subSpYLaw C c` (`sum_twoPtOnFlatLaw`, the `|flat|/|U|`
count). This is the count the paper sketches in §4.2. -/

/-- **Colinearity count.** Over a uniform extra-parameter `t₁ ∈ F³`, the probability that `t₁`
is colinear with a fixed `t₂` (`∃ lam, t₁ = lam • t₂`) is at most `|F|⁻²`: the colinear set is
the image of `F` under `lam ↦ lam • t₂` (`≤ |F|` points), out of `|F³| = |F|³` total. This is
the `≤ |F|⁻²` over-weight of the (≤1-dimensional) line `span{t₂}` in `F³`. -/
theorem colinear_prob_le (t₂ : Fin 3 → F) :
    Probability.eventProb (fun t₁ : Fin 3 → F => ∃ lam : F, t₁ = lam • t₂)
      ≤ (Fintype.card F : ℝ)⁻¹ ^ 2 := by
  classical
  have hcard : (Finset.univ.filter
      (fun t₁ : Fin 3 → F => ∃ lam : F, t₁ = lam • t₂)).card ≤ Fintype.card F := by
    have hsub : Finset.univ.filter (fun t₁ : Fin 3 → F => ∃ lam : F, t₁ = lam • t₂)
        ⊆ Finset.univ.image (fun lam : F => lam • t₂) := by
      intro t₁ ht
      simp only [Finset.mem_filter] at ht
      obtain ⟨lam, hlam⟩ := ht.2
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨lam, hlam.symm⟩
    calc (Finset.univ.filter (fun t₁ : Fin 3 → F => ∃ lam : F, t₁ = lam • t₂)).card
        ≤ (Finset.univ.image (fun lam : F => lam • t₂)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset F).card := Finset.card_image_le
      _ = Fintype.card F := Finset.card_univ
  rw [DHK.eventProb_eq_card_filter_div, Fintype.card_fun, Fintype.card_fin,
    div_le_iff₀ (by positivity)]
  push_cast
  have hc : ((Finset.univ.filter (fun t₁ : Fin 3 → F => ∃ lam : F, t₁ = lam • t₂)).card : ℝ)
      ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard
  calc ((Finset.univ.filter (fun t₁ : Fin 3 → F => ∃ lam : F, t₁ = lam • t₂)).card : ℝ)
      ≤ (Fintype.card F : ℝ) := hc
    _ = (Fintype.card F : ℝ)⁻¹ ^ 2 * (Fintype.card F) ^ 3 := by
        have hpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp

/-- **Weighted-fiber conjunction bound.** On a product `A × B`, if the second-coordinate
conditional probability of `Q a ·` is at most `δ ≥ 0` for every `a`, then the joint
probability of `P p.1 ∧ Q p.1 p.2` is at most `δ` times the marginal probability of `P`.
(`Pr[E] = avg_a Pr_b[E(a,b)]` via `eventProb_prod_eq_avg_right`; the fiber `Pr_b[P a ∧ Q a b]`
is `≤ δ · ⟦P a⟧` because it is `0` when `¬P a` and `≤ δ` when `P a`; sum and divide.) -/
theorem eventProb_and_fiber_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (P : A → Prop) (Q : A → B → Prop) (δ : ℝ)
    (hfib : ∀ a : A, Probability.eventProb (fun b => Q a b) ≤ δ) :
    Probability.eventProb (fun p : A × B => P p.1 ∧ Q p.1 p.2)
      ≤ δ * Probability.eventProb (fun p : A × B => P p.1) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right (fun p : A × B => P p.1 ∧ Q p.1 p.2)]
  rw [Probability.eventProb_prod_eq_avg_right (fun p : A × B => P p.1)]
  unfold Probability.avg
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only
  -- Fiber: `Pr_b[P a ∧ Q a b] ≤ Pr[P a] · δ` (pull the constant `P a` out / zero it).
  by_cases hPa : P a
  · -- `P a` true: marginal-of-`P a` fiber is `1`, joint fiber `≤ δ`.
    have hPfib : Probability.eventProb (fun b : B => P a) = 1 := by
      rw [show (fun _ : B => P a) = (fun _ : B => True) from by funext b; simp [hPa]]
      rw [DHK.eventProb_eq_card_filter_div]; simp
    have hjoint : Probability.eventProb (fun b : B => P a ∧ Q a b) ≤ δ := by
      refine le_trans (Probability.eventProb_mono (fun b hb => hb.2)) (hfib a)
    rw [hPfib]; linarith [hjoint]
  · -- `¬P a`: both fibers are `0`.
    have hPfib : Probability.eventProb (fun b : B => P a) = 0 := by
      rw [show (fun _ : B => P a) = (fun _ : B => False) from by funext b; simp [hPa]]
      exact Probability.eventProb_false
    have hjoint : Probability.eventProb (fun b : B => P a ∧ Q a b) = 0 := by
      rw [show (fun b : B => P a ∧ Q a b) = (fun _ : B => False) from by
        funext b; simp [hPa]]
      exact Probability.eventProb_false
    rw [hPfib, hjoint, mul_zero]

/-- The on-flat coordinate-1 mass given coordinate 2 `= c`: the probability that the two
shared-`U` points equal `(b, c)` and the coordinate-1 extra-parameter `t₁` is colinear with `t₂`
(so the coordinate-1 point lies on the conditioning flat `aff(U₀, c)`). Here `t₁ = ω.1.2.2.1.2`
and `t₂ = ω.1.2.2.2.2`. -/
def twoPtOnFlatLaw {d m : ℕ} (C : CommonFlat F d m) (b c : Fin d → F) : ℝ :=
  Probability.eventProb (fun ω : SubSpThreeExt F d m =>
    (subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
      ∃ lam : F, ω.1.2.2.1.2 = lam • ω.1.2.2.2.2)

/-- The off-flat coordinate-1 mass given coordinate 2 `= c`: as `twoPtOnFlatLaw`, with `t₁`
not colinear with `t₂`. -/
def twoPtOffFlatLaw {d m : ℕ} (C : CommonFlat F d m) (b c : Fin d → F) : ℝ :=
  Probability.eventProb (fun ω : SubSpThreeExt F d m =>
    (subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
      ¬ ∃ lam : F, ω.1.2.2.1.2 = lam • ω.1.2.2.2.2)

/-- **On-flat / off-flat split of the shared-`U` two-point law.** `twoPtSharedULaw C b c` is
the sum of its on-flat (`t₁` colinear with `t₂`) and off-flat (not colinear) parts. (Partition
by the decidable colinearity predicate; mirrors `subSpYLaw_eq_extra_zero_add_extra_ne_zero`.) -/
theorem twoPtSharedULaw_eq_onFlat_add_offFlat {d m : ℕ} (C : CommonFlat F d m)
    (b c : Fin d → F) :
    twoPtSharedULaw C b c = twoPtOnFlatLaw C b c + twoPtOffFlatLaw C b c := by
  classical
  unfold twoPtSharedULaw twoPtOnFlatLaw twoPtOffFlatLaw
  rw [DHK.eventProb_eq_card_filter_div, DHK.eventProb_eq_card_filter_div,
      DHK.eventProb_eq_card_filter_div, ← add_div]
  congr 1
  rw [← Nat.cast_add]
  congr 1
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hcol : ∃ lam : F, ω.1.2.2.1.2 = lam • ω.1.2.2.2.2
      · exact Or.inl ⟨h, hcol⟩
      · exact Or.inr ⟨h, hcol⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rw [Finset.disjoint_left]
    rintro ω h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1.2

omit [Fintype F] [DecidableEq F] in
/-- **Single-vector independence from nonzero.** `t ≠ 0 ⟹ LinearIndependent F ![t]`. -/
theorem linearIndependent_one_of_ne_zero (t : Fin 3 → F) (ht : t ≠ 0) :
    LinearIndependent F ![t] := by
  have : (![t] : Fin 1 → (Fin 3 → F)) 0 ≠ 0 := by simpa using ht
  exact LinearIndependent.of_subsingleton (0 : Fin 1) this

omit [Fintype F] [DecidableEq F] in
/-- **Independence of the pair from non-colinearity (generic case).** If `t₂ ≠ 0` and `t₁` is
not colinear with `t₂` (`¬∃lam, t₁ = lam•t₂`), then `![t₁, t₂]` is linearly independent. -/
theorem linearIndependent_pair_of_not_colinear (t₁ t₂ : Fin 3 → F) (ht₂ : t₂ ≠ 0)
    (hnc : ¬ ∃ lam : F, t₁ = lam • t₂) :
    LinearIndependent F ![t₁, t₂] := by
  rw [linearIndependent_fin2]
  refine ⟨by simpa using ht₂, ?_⟩
  intro a ha
  exact hnc ⟨a, by simpa using ha.symm⟩

omit [Fintype F] in
/-- **Non-colinear with dependent pair forces `t₂ = 0`.** If `t₁` is not colinear with `t₂`
but `![t₁, t₂]` is linearly *dependent*, then `t₂ = 0`. (`linearIndependent_fin2`:
independence is `t₂ ≠ 0 ∧ ¬colinear`; with `¬colinear` true the only failure is `t₂ = 0`.) -/
theorem eq_zero_of_not_colinear_not_indep (t₁ t₂ : Fin 3 → F)
    (hnc : ¬ ∃ lam : F, t₁ = lam • t₂)
    (hdep : ¬ LinearIndependent F ![t₁, t₂]) : t₂ = 0 := by
  by_contra ht₂
  exact hdep (linearIndependent_pair_of_not_colinear t₁ t₂ ht₂ hnc)

/-- **Per-parameter conditional sub-uniformity (used for the `i = 1` step).** For fixed flat-
and extra-parameters with `t₁` not colinear with `t₂`, the joint probability over the subspace
randomness `R` that `SP1 = b ∧ SP2 = c` is at most `|F|⁻ᵈ` times the marginal probability
that `SP2 = c`. Equivalently: conditioned on `SP2 = c`, the fresh point `SP1` is sub-uniform.
Both cases (linear independence ⟹ joint `|F|⁻²ᵈ` factoring as `|F|⁻ᵈ · |F|⁻ᵈ`; corner
`t₂ = 0` ⟹ `SP2 = c` is `R`-independent and `SP1` alone is uniform `|F|⁻ᵈ`) give equality. -/
theorem eventProb_R_two_le {d m : ℕ} (C : CommonFlat F d m)
    (s₁ s₂ : Fin m → F) (t₁v t₂v : Fin 3 → F) (b c : Fin d → F)
    (hnc : ¬ ∃ lam : F, t₁v = lam • t₂v) :
    Probability.eventProb (fun R : SubSpRand F d =>
        subSpPoint C R s₁ t₁v = b ∧ subSpPoint C R s₂ t₂v = c)
      ≤ (Fintype.card F : ℝ)⁻¹ ^ d *
          Probability.eventProb (fun R : SubSpRand F d => subSpPoint C R s₂ t₂v = c) := by
  classical
  -- `t₁v ≠ 0`: else `t₁v = 0 = (0 : F) • t₂v`, contradicting `¬colinear`.
  have ht₁ : t₁v ≠ 0 := by
    intro h; exact hnc ⟨0, by rw [h]; simp⟩
  by_cases hdep : LinearIndependent F ![t₁v, t₂v]
  · -- Generic case: `{t₁v, t₂v}` independent. Joint `|F|⁻²ᵈ`; `Pr[SP2=c] = |F|⁻ᵈ`.
    have ht₂ : t₂v ≠ 0 := by
      have := (linearIndependent_fin2.1 hdep).1
      simpa using this
    -- Joint over `R` is `|F|⁻²ᵈ` via the `r = 2` joint-uniformity.
    have hjoint : Probability.eventProb (fun R : SubSpRand F d =>
          subSpPoint C R s₁ t₁v = b ∧ subSpPoint C R s₂ t₂v = c)
        = (Fintype.card F : ℝ)⁻¹ ^ (d * 2) := by
      have := eventProb_subSpPoint_joint_uniform C ![t₁v, t₂v] hdep ![s₁, s₂] ![b, c]
      rw [← this]
      congr 1
      funext R
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        intro i; fin_cases i <;> simpa using ‹_›
      · intro h
        exact ⟨by simpa using h 0, by simpa using h 1⟩
    -- Marginal `Pr[SP2=c] = |F|⁻ᵈ` via the `r = 1` joint-uniformity (`![t₂v]`).
    have hmarg : Probability.eventProb (fun R : SubSpRand F d => subSpPoint C R s₂ t₂v = c)
        = (Fintype.card F : ℝ)⁻¹ ^ d := by
      have h0 := eventProb_subSpPoint_joint_uniform C ![t₂v]
        (linearIndependent_one_of_ne_zero t₂v ht₂) ![s₂] ![c]
      rw [show d * 1 = d from by ring] at h0
      rw [← h0]
      congr 1
      funext R
      apply propext
      constructor
      · intro h i; fin_cases i; simpa using h
      · intro h; simpa using h 0
    rw [hjoint, hmarg, ← pow_add]
    rw [show d * 2 = d + d from by ring]
  · -- Degenerate case `t₂v = 0`: `SP2 = c` does not depend on `R`; `SP1` alone is uniform.
    have ht₂ : t₂v = 0 := eq_zero_of_not_colinear_not_indep t₁v t₂v hnc hdep
    -- With `t₂v = 0`, `subSpPoint C R s₂ t₂v = tailPoint C s₂` (no `R` dependence).
    have hSP2 : ∀ R : SubSpRand F d, subSpPoint C R s₂ t₂v = tailPoint C s₂ := by
      intro R; funext a; simp [subSpPoint, tailPoint, ht₂]
    by_cases hc : tailPoint C s₂ = c
    · -- `SP2 = c` always holds; both events reduce to `SP1 = b`, `Pr ≤ |F|⁻ᵈ`.
      have hmarg : Probability.eventProb (fun R : SubSpRand F d => subSpPoint C R s₂ t₂v = c) = 1 := by
        rw [show (fun R : SubSpRand F d => subSpPoint C R s₂ t₂v = c)
              = (fun _ : SubSpRand F d => True) from by
          funext R; simp [hSP2 R, hc]]
        rw [DHK.eventProb_eq_card_filter_div]; simp
      rw [hmarg, mul_one]
      have hjoint : (fun R : SubSpRand F d =>
            subSpPoint C R s₁ t₁v = b ∧ subSpPoint C R s₂ t₂v = c)
          = (fun R : SubSpRand F d => subSpPoint C R s₁ t₁v = b) := by
        funext R; simp [hSP2 R, hc]
      rw [hjoint]
      -- `Pr_R[SP1 = b] = |F|⁻ᵈ` via the `r = 1` joint-uniformity (`![t₁v]`).
      have h1 := eventProb_subSpPoint_joint_uniform C ![t₁v]
        (linearIndependent_one_of_ne_zero t₁v ht₁) ![s₁] ![b]
      rw [show d * 1 = d from by ring] at h1
      have hrw : Probability.eventProb (fun R : SubSpRand F d => subSpPoint C R s₁ t₁v = b)
          = (Fintype.card F : ℝ)⁻¹ ^ d := by
        rw [← h1]
        congr 1; funext R; apply propext
        constructor
        · intro h i; fin_cases i; simpa using h
        · intro h; simpa using h 0
      rw [hrw]
    · -- `SP2 ≠ c` always; both events are impossible, `Pr = 0 ≤ 0`.
      have hmarg : Probability.eventProb (fun R : SubSpRand F d => subSpPoint C R s₂ t₂v = c) = 0 := by
        rw [show (fun R : SubSpRand F d => subSpPoint C R s₂ t₂v = c)
              = (fun _ : SubSpRand F d => False) from by
          funext R; simp [hSP2 R, hc]]
        exact Probability.eventProb_false
      have hjoint : Probability.eventProb (fun R : SubSpRand F d =>
            subSpPoint C R s₁ t₁v = b ∧ subSpPoint C R s₂ t₂v = c) = 0 := by
        rw [show (fun R : SubSpRand F d =>
              subSpPoint C R s₁ t₁v = b ∧ subSpPoint C R s₂ t₂v = c)
              = (fun _ : SubSpRand F d => False) from by
          funext R; simp [hSP2 R, hc]]
        exact Probability.eventProb_false
      rw [hmarg, hjoint, mul_zero]

/-- **Per-parameter conditional sub-uniformity for `i = 0`.** For
fixed flat- and extra-parameters with `t₀ ∉ span{t₁, t₂}`, the joint probability over the
subspace randomness `R` that `SP0 = a ∧ SP1 = b ∧ SP2 = c` is at most `|F|⁻ᵈ` times the
two-point marginal `Pr_R[SP1 = b ∧ SP2 = c]`. (Row-decompose `E = R.extraDirs`; per row, the
transverse-witness translation `eventProb_row_cond` gives the conditional `|F|⁻¹`; multiply
over the `d` independent rows.) -/
theorem eventProb_R_three_le {d m : ℕ} (C : CommonFlat F d m)
    (s₀ s₁ s₂ : Fin m → F) (t₀ t₁ t₂ : Fin 3 → F) (a b c : Fin d → F)
    (hns : t₀ ∉ Submodule.span F ({t₁, t₂} : Set (Fin 3 → F))) :
    Probability.eventProb (fun R : SubSpRand F d =>
        subSpPoint C R s₀ t₀ = a ∧ subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c)
      ≤ (Fintype.card F : ℝ)⁻¹ ^ d *
          Probability.eventProb (fun R : SubSpRand F d =>
            subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c) := by
  classical
  obtain ⟨ρ₀, hρ0, hρ1, hρ2⟩ := exists_transverse_row t₀ t₁ t₂ hns
  -- Offsets `g i a = C.base a + ∑ k, s i k * C.tailDirs k a`.
  set g0 : Fin d → F := fun x => C.base x + ∑ k : Fin m, s₀ k * C.tailDirs k x with hg0
  set g1 : Fin d → F := fun x => C.base x + ∑ k : Fin m, s₁ k * C.tailDirs k x with hg1
  set g2 : Fin d → F := fun x => C.base x + ∑ k : Fin m, s₂ k * C.tailDirs k x with hg2
  -- Reindex `R ≃ E`, then row-factor both joints.
  rw [← DHK.eventProb_comp_equiv (SubSpRand.equivProd F d).symm
        (fun R : SubSpRand F d =>
          subSpPoint C R s₀ t₀ = a ∧ subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c)]
  rw [← DHK.eventProb_comp_equiv (SubSpRand.equivProd F d).symm
        (fun R : SubSpRand F d => subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c)]
  -- Per-coordinate identity: the SP point at row `x` equals `gᵢ x + ⟨tᵢ, rowₐ⟩`, and the
  -- equation `SPᵢ = vᵢ` (coordinatewise) is `⟨tᵢ, row⟩ = vᵢ - gᵢ`.
  have hcoord : ∀ (E : Fin 3 → Fin d → F) (s : Fin m → F) (tv : Fin 3 → F) (v : Fin d → F),
      (subSpPoint C ((SubSpRand.equivProd F d).symm E) s tv = v)
        ↔ (∀ x : Fin d, (∑ j, tv j * E j x)
            = v x - (C.base x + ∑ k : Fin m, s k * C.tailDirs k x)) := by
    intro E s tv v
    rw [funext_iff]
    apply forall_congr'; intro x
    show (C.base x + (∑ i, s i * C.tailDirs i x) + ∑ j, tv j * E j x = v x) ↔ _
    constructor <;> intro h <;> linear_combination h
  -- Express each event as a per-row predicate on `fun j => E j x`.
  have hev3 : (fun E : Fin 3 → Fin d → F =>
        (fun R : SubSpRand F d =>
          subSpPoint C R s₀ t₀ = a ∧ subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c)
            ((SubSpRand.equivProd F d).symm E))
      = (fun E : Fin 3 → Fin d → F => ∀ x : Fin d,
          (∑ j, t₀ j * E j x) = (a x - g0 x) ∧ (∑ j, t₁ j * E j x) = (b x - g1 x) ∧
            (∑ j, t₂ j * E j x) = (c x - g2 x)) := by
    funext E; apply propext
    rw [show (fun R : SubSpRand F d =>
            subSpPoint C R s₀ t₀ = a ∧ subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c)
          ((SubSpRand.equivProd F d).symm E)
        = ((subSpPoint C ((SubSpRand.equivProd F d).symm E) s₀ t₀ = a) ∧
            (subSpPoint C ((SubSpRand.equivProd F d).symm E) s₁ t₁ = b) ∧
            (subSpPoint C ((SubSpRand.equivProd F d).symm E) s₂ t₂ = c)) from rfl]
    rw [hcoord E s₀ t₀ a, hcoord E s₁ t₁ b, hcoord E s₂ t₂ c]
    simp only [hg0, hg1, hg2]
    constructor
    · rintro ⟨ha, hb, hc⟩ x; exact ⟨ha x, hb x, hc x⟩
    · intro h; exact ⟨fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2⟩
  have hev2 : (fun E : Fin 3 → Fin d → F =>
        (fun R : SubSpRand F d => subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c)
            ((SubSpRand.equivProd F d).symm E))
      = (fun E : Fin 3 → Fin d → F => ∀ x : Fin d,
          (∑ j, t₁ j * E j x) = (b x - g1 x) ∧ (∑ j, t₂ j * E j x) = (c x - g2 x)) := by
    funext E; apply propext
    rw [show (fun R : SubSpRand F d => subSpPoint C R s₁ t₁ = b ∧ subSpPoint C R s₂ t₂ = c)
          ((SubSpRand.equivProd F d).symm E)
        = ((subSpPoint C ((SubSpRand.equivProd F d).symm E) s₁ t₁ = b) ∧
            (subSpPoint C ((SubSpRand.equivProd F d).symm E) s₂ t₂ = c)) from rfl]
    rw [hcoord E s₁ t₁ b, hcoord E s₂ t₂ c]
    simp only [hg1, hg2]
    constructor
    · rintro ⟨hb, hc⟩ x; exact ⟨hb x, hc x⟩
    · intro h; exact ⟨fun x => (h x).1, fun x => (h x).2⟩
  rw [hev3, hev2]
  rw [eventProb_evalMat_rows_factor (fun x => fun ρ : Fin 3 → F =>
        (∑ j, t₀ j * ρ j) = (a x - g0 x) ∧ (∑ j, t₁ j * ρ j) = (b x - g1 x) ∧
          (∑ j, t₂ j * ρ j) = (c x - g2 x))]
  rw [eventProb_evalMat_rows_factor (fun x => fun ρ : Fin 3 → F =>
        (∑ j, t₁ j * ρ j) = (b x - g1 x) ∧ (∑ j, t₂ j * ρ j) = (c x - g2 x))]
  -- Per row: 3-target prob = |F|⁻¹ · 2-target prob (`eventProb_row_cond`).
  rw [Finset.prod_congr rfl (fun x _ =>
        eventProb_row_cond t₀ t₁ t₂ ρ₀ hρ0 hρ1 hρ2 (a x - g0 x) (b x - g1 x) (c x - g2 x))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Off-flat sub-uniformity (constrained `i = 1`).** Conditioned on coord 2 `= c`, the
off-flat coord-1 mass is sub-uniform: `twoPtOffFlatLaw C b c ≤ subSpYLaw C c · |F|⁻ᵈ`.

This is the constrained analog of `subSpY_eq_and_extra_ne_zero_le`. For each fixed choice of
the parameters with `t₁` not colinear with `t₂`, `eventProb_R_two_le` bounds the probability
over `R` of `SP1 = b ∧ SP2 = c` by `|F|⁻ᵈ · Pr_R[SP2 = c]`; averaging over the parameters
recovers the `subSpYLaw C c` factor. -/
theorem twoPtOffFlatLaw_le {d m : ℕ} (C : CommonFlat F d m) (b c : Fin d → F) :
    twoPtOffFlatLaw C b c ≤ subSpYLaw C c * (Fintype.card F : ℝ)⁻¹ ^ d := by
  classical
  -- Reindex `SubSpThreeExt ≃ Ctx × SubSpRand` isolating `R = ω.1.1`; `Ctx` holds all params.
  let Ctx := (SubSpParam F m × SubSpParam F m × SubSpParam F m) ×
    ((Fin d → F) × (Fin d → F) × (Fin d → F))
  let e : SubSpThreeExt F d m ≃ Ctx × SubSpRand F d :=
    { toFun := fun ω => ((ω.1.2, ω.2), ω.1.1)
      invFun := fun p => ((p.2, p.1.1), p.1.2)
      left_inv := by rintro ⟨⟨R, ps⟩, tr⟩; rfl
      right_inv := by rintro ⟨⟨ps, tr⟩, R⟩; rfl }
  unfold twoPtOffFlatLaw
  rw [← DHK.eventProb_comp_equiv e.symm
    (fun ω : SubSpThreeExt F d m =>
      (subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
        ¬ ∃ lam : F, ω.1.2.2.1.2 = lam • ω.1.2.2.2.2)]
  -- The pulled-back event reads `R = p.2` and params `= p.1`.
  have hev : (fun p : Ctx × SubSpRand F d =>
        (subSpThreePt C (e.symm p).1 1 = b ∧ subSpThreePt C (e.symm p).1 2 = c) ∧
          ¬ ∃ lam : F, (e.symm p).1.2.2.1.2 = lam • (e.symm p).1.2.2.2.2)
      = (fun p : Ctx × SubSpRand F d =>
        (¬ ∃ lam : F, p.1.1.2.1.2 = lam • p.1.1.2.2.2) ∧
          (subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
            subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c)) := by
    funext p
    apply propext
    constructor
    · rintro ⟨⟨h1, h2⟩, hnc⟩; exact ⟨hnc, h1, h2⟩
    · rintro ⟨hnc, h1, h2⟩; exact ⟨⟨h1, h2⟩, hnc⟩
  rw [hev]
  -- Average over the context (params); the inner `eventProb` is over `R`.
  rw [Probability.eventProb_prod_eq_avg_right
    (fun p : Ctx × SubSpRand F d =>
      (¬ ∃ lam : F, p.1.1.2.1.2 = lam • p.1.1.2.2.2) ∧
        (subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
          subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c))]
  -- Per-context fiber bound: `≤ |F|⁻ᵈ · Pr_R[SP2 = c]`.
  have hfib : ∀ ctx : Ctx,
      Probability.eventProb (fun R : SubSpRand F d =>
        (¬ ∃ lam : F, ctx.1.2.1.2 = lam • ctx.1.2.2.2) ∧
          (subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
            subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c))
      ≤ (Fintype.card F : ℝ)⁻¹ ^ d *
          Probability.eventProb (fun R : SubSpRand F d =>
            subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c) := by
    intro ctx
    by_cases hnc : ¬ ∃ lam : F, ctx.1.2.1.2 = lam • ctx.1.2.2.2
    · -- ¬colinear: drop the (true) indicator and apply `eventProb_R_two_le`.
      rw [show (fun R : SubSpRand F d =>
            (¬ ∃ lam : F, ctx.1.2.1.2 = lam • ctx.1.2.2.2) ∧
              (subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
                subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c))
          = (fun R : SubSpRand F d =>
              subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
                subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c) from by
        funext R; rw [eq_iff_iff]; exact ⟨fun h => h.2, fun h => ⟨hnc, h⟩⟩]
      exact eventProb_R_two_le C ctx.1.2.1.1 ctx.1.2.2.1 ctx.1.2.1.2 ctx.1.2.2.2 b c hnc
    · -- colinear: the indicator is false, so the whole event is impossible (`Pr = 0`).
      rw [show (fun R : SubSpRand F d =>
            (¬ ∃ lam : F, ctx.1.2.1.2 = lam • ctx.1.2.2.2) ∧
              (subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
                subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c))
          = (fun _ : SubSpRand F d => False) from by
        funext R; rw [eq_iff_iff]
        exact ⟨fun h => absurd (not_not.mp hnc) h.1, fun h => h.elim⟩]
      rw [Probability.eventProb_false]
      exact mul_nonneg (by positivity) (Probability.eventProb_nonneg _)
  -- Bound the average; pull out `|F|⁻ᵈ`; the average of `Pr_R[SP2=c]` is `subSpYLaw C c`.
  -- First: the `Ctx × R` marginal of `SP2 = c` is `subSpYLaw C c`.
  have hmarg2 : Probability.eventProb (fun p : Ctx × SubSpRand F d =>
        subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c) = subSpYLaw C c := by
    -- Reindex `Ctx × R ≃ SubSpY × junk`, discarding the unused params/ext points.
    let e2 : Ctx × SubSpRand F d ≃ SubSpY F d m ×
        (SubSpParam F m × SubSpParam F m × ((Fin d → F) × (Fin d → F) × (Fin d → F))) :=
      { toFun := fun p => ((p.2, p.1.1.2.2.1, p.1.1.2.2.2),
          (p.1.1.1, p.1.1.2.1, p.1.2))
        invFun := fun q => (((q.2.1, q.2.2.1, (q.1.2.1, q.1.2.2)), q.2.2.2), q.1.1)
        left_inv := by rintro ⟨⟨⟨p0, p1, ⟨s2, t2⟩⟩, tr⟩, R⟩; rfl
        right_inv := by rintro ⟨⟨R, s2, t2⟩, p0, p1, tr⟩; rfl }
    rw [show (fun p : Ctx × SubSpRand F d => subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c)
        = (fun p : Ctx × SubSpRand F d =>
          (fun q : SubSpY F d m × _ => subSpPoint C q.1.1 q.1.2.1 q.1.2.2 = c) (e2 p)) from rfl]
    rw [DHK.eventProb_comp_equiv e2
      (fun q : SubSpY F d m × (SubSpParam F m × SubSpParam F m ×
          ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
        subSpPoint C q.1.1 q.1.2.1 q.1.2.2 = c)]
    rw [DHK.eventProb_fst (β := SubSpParam F m × SubSpParam F m ×
          ((Fin d → F) × (Fin d → F) × (Fin d → F)))
      (fun ω' : SubSpY F d m => subSpPoint C ω'.1 ω'.2.1 ω'.2.2 = c)]
    rfl
  -- Rewrite RHS marginal as the average; then compare averages termwise via `hfib`.
  rw [mul_comm (subSpYLaw C c)]
  rw [show (Fintype.card F : ℝ)⁻¹ ^ d * subSpYLaw C c
        = (Fintype.card F : ℝ)⁻¹ ^ d *
            Probability.avg (fun ctx : Ctx => Probability.eventProb (fun R : SubSpRand F d =>
              subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c)) from by
    rw [← Probability.eventProb_prod_eq_avg_right
      (fun p : Ctx × SubSpRand F d => subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c), hmarg2]]
  unfold Probability.avg
  rw [mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro ctx _
  exact hfib ctx

/-- **On-flat total mass bound (constrained `i = 1` count).** Conditioned on coord 2 `= c`, the
total on-flat coord-1 mass satisfies `∑_b twoPtOnFlatLaw C b c ≤ subSpYLaw C c · |F|⁻²`: the
coord-1 point lands on the conditioning flat `aff(U₀, c)` (dimension `≤ m + 1`) inside `U`
(dimension `m + 3`) with probability `≤ |F|^{(m+1)-(m+3)} = |F|⁻²`.

This is stated as `≤`, not `=`: the colinearity event `∃lam, t₁ = lam • t₂` has conditional
`t₁`-probability exactly `|F|⁻²` when `t₂ ≠ 0` (the generic case, flat `aff(U₀,c)` truly of
dimension `m + 1`), but `|F|⁻³ < |F|⁻²` in the degenerate fiber `t₂ = 0` (where `SP2 = c ∈ U₀`
and the conditioning flat collapses to `U₀`, dimension `m`). Summing the per-`t₂` conditional
`≤ |F|⁻²` against the `SP2 = c` marginal `subSpYLaw C c` gives the bound, which is what the
over-weight assembly `statDist_twoPt_fiber_le` uses. The equality fails for `c ∈ U₀`. -/
theorem sum_twoPtOnFlatLaw {d m : ℕ} (C : CommonFlat F d m) (c : Fin d → F) :
    ∑ b : Fin d → F, twoPtOnFlatLaw C b c ≤ subSpYLaw C c * (Fintype.card F : ℝ)⁻¹ ^ 2 := by
  classical
  -- `∑_b onFlat = Pr[SP2 = c ∧ ∃lam, t₁ = lam•t₂]` (partition by `SP1 = b`).
  have hpart : ∑ b : Fin d → F, twoPtOnFlatLaw C b c
      = Probability.eventProb (fun ω : SubSpThreeExt F d m =>
          subSpThreePt C ω.1 2 = c ∧ ∃ lam : F, ω.1.2.2.1.2 = lam • ω.1.2.2.2.2) := by
    unfold twoPtOnFlatLaw
    simp only [DHK.eventProb_eq_card_filter_div, ← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ⟨_, h2⟩, hcol⟩; exact ⟨h2, hcol⟩
      · rintro ⟨h2, hcol⟩; exact ⟨subSpThreePt C ω.1 1, ⟨rfl, h2⟩, hcol⟩
    · intro b₁ _ b₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rintro ω ⟨⟨h1, _⟩, _⟩ ⟨⟨h2, _⟩, _⟩
      exact hne (h1.symm.trans h2)
  rw [hpart]
  -- Reindex `SubSpThreeExt` to isolate `t₁ = ω.1.2.2.1.2` as a `(Fin 3 → F)` factor.
  -- `Rest` collects everything else; `P rest = (SP2 = c)`, `Q rest t₁ = ∃lam, t₁ = lam•t₂`.
  let Rest := SubSpRand F d × SubSpParam F m × (Fin m → F) × SubSpParam F m ×
    ((Fin d → F) × (Fin d → F) × (Fin d → F))
  let e : SubSpThreeExt F d m ≃ Rest × (Fin 3 → F) :=
    { toFun := fun ω => ((ω.1.1, ω.1.2.1, ω.1.2.2.1.1, ω.1.2.2.2, ω.2), ω.1.2.2.1.2)
      invFun := fun p => ((p.1.1, p.1.2.1, (p.1.2.2.1, p.2), p.1.2.2.2.1), p.1.2.2.2.2)
      left_inv := by rintro ⟨⟨R, p0, ⟨s1, t1⟩, p2⟩, q⟩; rfl
      right_inv := by rintro ⟨⟨R, p0, s1, p2, q⟩, t1⟩; rfl }
  rw [← DHK.eventProb_comp_equiv e.symm
    (fun ω : SubSpThreeExt F d m =>
      subSpThreePt C ω.1 2 = c ∧ ∃ lam : F, ω.1.2.2.1.2 = lam • ω.1.2.2.2.2)]
  -- The pulled-back event is `P (e ω).1 ∧ Q (e ω).1 (e ω).2` with `P`/`Q` reading off `Rest`/`t₁`.
  have hev : (fun ω : Rest × (Fin 3 → F) =>
        subSpThreePt C (e.symm ω).1 2 = c ∧
          ∃ lam : F, (e.symm ω).1.2.2.1.2 = lam • (e.symm ω).1.2.2.2.2)
      = (fun ω : Rest × (Fin 3 → F) =>
        (fun r : Rest => subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c) ω.1 ∧
          (fun (r : Rest) (t : Fin 3 → F) => ∃ lam : F, t = lam • r.2.2.2.1.2) ω.1 ω.2) := by
    funext ω; rfl
  show Probability.eventProb (fun ω : Rest × (Fin 3 → F) =>
      subSpThreePt C (e.symm ω).1 2 = c ∧
        ∃ lam : F, (e.symm ω).1.2.2.1.2 = lam • (e.symm ω).1.2.2.2.2) ≤ _
  rw [hev]
  -- Apply the weighted-fiber conjunction bound with `δ = |F|⁻²`.
  refine le_trans (eventProb_and_fiber_le
    (fun r : Rest => subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c)
    (fun (r : Rest) (t : Fin 3 → F) => ∃ lam : F, t = lam • r.2.2.2.1.2)
    ((Fintype.card F : ℝ)⁻¹ ^ 2)
    (fun r => colinear_prob_le r.2.2.2.1.2)) ?_
  -- The marginal `Pr[SP2 = c]` (over `Rest`) is `subSpYLaw C c`; rearrange the product.
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  -- Marginalize away the `t₁` factor (the marginal of `P` does not depend on it).
  rw [DHK.eventProb_fst (β := Fin 3 → F)
    (fun r : Rest => subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c)]
  -- `Pr_Rest[SP2 = c] = subSpYLaw C c`: reindex `Rest` to `SubSpY` (discard unused params/ext).
  let e2 : Rest ≃ SubSpY F d m ×
      (SubSpParam F m × (Fin m → F) × ((Fin d → F) × (Fin d → F) × (Fin d → F))) :=
    { toFun := fun r => ((r.1, r.2.2.2.1.1, r.2.2.2.1.2), (r.2.1, r.2.2.1, r.2.2.2.2))
      invFun := fun p => (p.1.1, p.2.1, p.2.2.1, (p.1.2.1, p.1.2.2), p.2.2.2)
      left_inv := by rintro ⟨R, p0, s1, ⟨s2, t2⟩, q⟩; rfl
      right_inv := by rintro ⟨⟨R, s2, t2⟩, p0, s1, q⟩; rfl }
  rw [show (fun r : Rest => subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c)
      = (fun r : Rest =>
        (fun p : SubSpY F d m × _ => subSpPoint C p.1.1 p.1.2.1 p.1.2.2 = c) (e2 r)) from rfl]
  rw [DHK.eventProb_comp_equiv e2
    (fun p : SubSpY F d m × (SubSpParam F m × (Fin m → F) ×
        ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
      subSpPoint C p.1.1 p.1.2.1 p.1.2.2 = c)]
  rw [DHK.eventProb_fst (β := SubSpParam F m × (Fin m → F) ×
        ((Fin d → F) × (Fin d → F) × (Fin d → F)))
    (fun ω' : SubSpY F d m => subSpPoint C ω'.1 ω'.2.1 ω'.2.2 = c)]
  rfl

/-- **Conditional over-weight for the `i = 1` step.** For each value `c` of coordinate 2, the
L1 distance between the coordinate-1 fiber `b ↦ twoPtSharedULaw C b c` and the rescaled
uniform law `b ↦ subSpYLaw C c · |F|⁻ᵈ` is at most `subSpYLaw C c · 2|F|⁻²`. As in
`statDistPoint_le`, the proof folds the L1 sum over the over-weighted set, bounds the off-flat
part by `twoPtOffFlatLaw_le` and the on-flat mass by `sum_twoPtOnFlatLaw`. -/
theorem statDist_twoPt_fiber_le {d m : ℕ} (C : CommonFlat F d m) (c : Fin d → F) :
    statDist (fun b : Fin d → F => twoPtSharedULaw C b c)
        (fun b : Fin d → F => subSpYLaw C c * uniformPointLaw F d b)
      ≤ subSpYLaw C c * (2 * (Fintype.card F : ℝ)⁻¹ ^ 2) := by
  classical
  -- Mirror `statDistPoint_le`: fold over the over-weighted set `S`; both laws sum to `subSpY c`.
  set p : (Fin d → F) → ℝ := fun b => twoPtSharedULaw C b c with hp
  set q : (Fin d → F) → ℝ := fun b => subSpYLaw C c * uniformPointLaw F d b with hq
  set S : Finset (Fin d → F) := Finset.univ.filter (fun b => q b ≤ p b) with hS
  have hsumP : ∑ b, p b = subSpYLaw C c := twoPtSharedULaw_snd_marginal C c
  have hsumQ : ∑ b : Fin d → F, q b = subSpYLaw C c := by
    rw [hq]
    rw [← Finset.mul_sum]
    have hu : ∑ b : Fin d → F, uniformPointLaw F d b = 1 := by
      unfold uniformPointLaw
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ← mul_pow]
      have hpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [mul_inv_cancel₀ hpos, one_pow]
    rw [hu, mul_one]
  -- Folding identity over the over-weighted set `S` (on/off domination definitional).
  have hfold : statDist p q = 2 * ∑ b ∈ S, (p b - q b) := by
    apply statDist_eq_two_mul_overweight p q S (hsumP.trans hsumQ.symm)
    · intro b hb
      rw [hS, Finset.mem_filter] at hb
      exact hb.2
    · intro b hb
      rw [hS, Finset.mem_filter] at hb
      exact le_of_not_ge fun hge => hb ⟨Finset.mem_univ b, hge⟩
  rw [hfold]
  -- Over-weight `≤ on-flat mass`, then sum to `subSpY c · |F|⁻²`.
  have hkey : ∑ b ∈ S, (p b - q b) ≤ subSpYLaw C c * (Fintype.card F : ℝ)⁻¹ ^ 2 := by
    calc ∑ b ∈ S, (p b - q b)
        ≤ ∑ b ∈ S, twoPtOnFlatLaw C b c := by
          apply Finset.sum_le_sum
          intro b _
          -- `p b - q b ≤ on-flat` because `q b = subSpY c · |F|⁻ᵈ ≥ off-flat` (sub-uniformity).
          have hpv : p b = twoPtOnFlatLaw C b c + twoPtOffFlatLaw C b c := by
            rw [hp]; exact twoPtSharedULaw_eq_onFlat_add_offFlat C b c
          have hoff := twoPtOffFlatLaw_le C b c
          have hqv : q b = subSpYLaw C c * (Fintype.card F : ℝ)⁻¹ ^ d := by
            rw [hq]; rfl
          rw [hpv, hqv]; linarith [hoff]
      _ ≤ ∑ b : Fin d → F, twoPtOnFlatLaw C b c := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro b _ _
          exact Probability.eventProb_nonneg _
      _ ≤ subSpYLaw C c * (Fintype.card F : ℝ)⁻¹ ^ 2 := sum_twoPtOnFlatLaw C c
  linarith [hkey]

/-- **The `H 1 → H 2` step statistical distance bound (`i = 1`).** The
hybrid step swapping coordinate 1 from a shared-`U` SP point to an independent uniform point,
with coordinate 0 already uniform and coordinate 2 still a shared-`U` SP point, has statistical
distance at most `2|F|⁻²`.

The assembly mirrors `statDist_hybrid_two_three_eq`, extended to the
constrained conditioning:
* **Peel coord 0** (uniform `extPt 0` in both `H 1` and `H 2`, independent of the rest):
  reindex `(a,b,c)` as `a × (b,c)`, chain-rule over `a` (`statDist_prod_eq_sum_fiber`), pull
  out the uniform constant `|F|⁻ᵈ` (`statDist_const_smul`), weights `∑_a |F|⁻ᵈ = 1`.
* **Chain-rule the later coord `c`**: reindex `(b,c)` as `c × b`; the `c`-marginal is the same
  in both laws (`twoPtSharedULaw_snd_marginal`: `∑_b twoPt(b,c) = subSpYLaw c`, and
  `∑_b subSpY(c)·|F|⁻ᵈ = subSpY(c)`), so the chain-rule weights `M(c) = subSpYLaw c` sum to 1.
* **Per-`c` constrained over-weight**: `statDist_twoPt_fiber_le` (`≤ subSpYLaw c · 2|F|⁻²`).
* **Assemble**: `∑_c subSpYLaw c · 2|F|⁻² = 2|F|⁻² · ∑_c subSpYLaw c = 2|F|⁻²`. -/
theorem statDist_hybrid_one_two_le {d m : ℕ} (C : CommonFlat F d m) :
    statDist (hybridLaw C 1) (hybridLaw C 2) ≤ 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 := by
  classical
  -- Reindex `(a,b,c)` as `a × (b,c)` and peel coord 0.
  let r : (Fin d → F) × ((Fin d → F) × (Fin d → F)) ≃
      (Fin d → F) × (Fin d → F) × (Fin d → F) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2)
      invFun := fun abc => (abc.1, abc.2.1, abc.2.2)
      left_inv := by rintro ⟨a, b, c⟩; rfl
      right_inv := by rintro ⟨a, b, c⟩; rfl }
  rw [← statDist_comp_equiv r (hybridLaw C 1) (hybridLaw C 2)]
  rw [statDist_prod_eq_sum_fiber
    (fun p => hybridLaw C 1 (r p)) (fun p => hybridLaw C 2 (r p))]
  -- Each coord-0 fiber `= |F|⁻ᵈ · statDist(twoPt fiber-law)(uniform⊗subSpY)`.
  have hfib : ∀ a : Fin d → F,
      statDist (fun bc => hybridLaw C 1 (r (a, bc))) (fun bc => hybridLaw C 2 (r (a, bc)))
        = uniformPointLaw F d a *
            statDist (fun bc : (Fin d → F) × (Fin d → F) => twoPtSharedULaw C bc.1 bc.2)
              (fun bc : (Fin d → F) × (Fin d → F) =>
                uniformPointLaw F d bc.1 * subSpYLaw C bc.2) := by
    intro a
    have h1 : (fun bc : (Fin d → F) × (Fin d → F) => hybridLaw C 1 (r (a, bc)))
        = (fun bc => uniformPointLaw F d a * twoPtSharedULaw C bc.1 bc.2) := by
      funext bc
      rw [show r (a, bc) = (a, bc.1, bc.2) from rfl, hybridLaw_one_eq_prod]
    have h2 : (fun bc : (Fin d → F) × (Fin d → F) => hybridLaw C 2 (r (a, bc)))
        = (fun bc => uniformPointLaw F d a * (uniformPointLaw F d bc.1 * subSpYLaw C bc.2)) := by
      funext bc
      rw [show r (a, bc) = (a, bc.1, bc.2) from rfl, hybridLaw_two_eq_prod]
    rw [h1, h2]
    have hcnn : (0 : ℝ) ≤ uniformPointLaw F d a := by unfold uniformPointLaw; positivity
    exact statDist_const_smul _ hcnn
      (fun bc : (Fin d → F) × (Fin d → F) => twoPtSharedULaw C bc.1 bc.2)
      (fun bc : (Fin d → F) × (Fin d → F) => uniformPointLaw F d bc.1 * subSpYLaw C bc.2)
  rw [Finset.sum_congr rfl (fun a _ => hfib a)]
  rw [← Finset.sum_mul]
  -- Coord-0 weights `∑_a |F|⁻ᵈ = 1`.
  have hua : ∑ a : Fin d → F, uniformPointLaw F d a = 1 := by
    unfold uniformPointLaw
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← mul_pow]
    have hpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_inv_cancel₀ hpos, one_pow]
  rw [hua, one_mul]
  -- Chain rule over the later coordinate `c`: reindex `(b,c)` as `c × b`.
  let r2 : (Fin d → F) × (Fin d → F) ≃ (Fin d → F) × (Fin d → F) :=
    { toFun := fun p => (p.2, p.1)
      invFun := fun p => (p.2, p.1)
      left_inv := by rintro ⟨b, c⟩; rfl
      right_inv := by rintro ⟨c, b⟩; rfl }
  rw [← statDist_comp_equiv r2
    (fun bc : (Fin d → F) × (Fin d → F) => twoPtSharedULaw C bc.1 bc.2)
    (fun bc : (Fin d → F) × (Fin d → F) => uniformPointLaw F d bc.1 * subSpYLaw C bc.2)]
  rw [statDist_prod_eq_sum_fiber
    (fun p : (Fin d → F) × (Fin d → F) => twoPtSharedULaw C (r2 p).1 (r2 p).2)
    (fun p : (Fin d → F) × (Fin d → F) =>
      uniformPointLaw F d (r2 p).1 * subSpYLaw C (r2 p).2)]
  -- Per-`c` fiber `= statDist(b ↦ twoPt(b,c))(b ↦ subSpY(c)·|F|⁻ᵈ) ≤ subSpY c · 2|F|⁻²`.
  calc ∑ c : Fin d → F,
        statDist (fun b : Fin d → F => twoPtSharedULaw C (r2 (c, b)).1 (r2 (c, b)).2)
          (fun b : Fin d → F => uniformPointLaw F d (r2 (c, b)).1 * subSpYLaw C (r2 (c, b)).2)
      ≤ ∑ c : Fin d → F, subSpYLaw C c * (2 * (Fintype.card F : ℝ)⁻¹ ^ 2) := by
        apply Finset.sum_le_sum
        intro c _
        have heq1 : (fun b : Fin d → F => twoPtSharedULaw C (r2 (c, b)).1 (r2 (c, b)).2)
            = (fun b : Fin d → F => twoPtSharedULaw C b c) := by
          funext b; rfl
        have heq2 : (fun b : Fin d → F =>
              uniformPointLaw F d (r2 (c, b)).1 * subSpYLaw C (r2 (c, b)).2)
            = (fun b : Fin d → F => subSpYLaw C c * uniformPointLaw F d b) := by
          funext b
          show uniformPointLaw F d b * subSpYLaw C c = subSpYLaw C c * uniformPointLaw F d b
          ring
        rw [heq1, heq2]
        exact statDist_twoPt_fiber_le C c
    _ = 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 := by
        rw [← Finset.sum_mul]
        have hsub : ∑ c : Fin d → F, subSpYLaw C c = 1 :=
          Probability.sum_eventProb_eq_one_of_unique (fun ω : SubSpY F d m => subSpY C ω)
        rw [hsub, one_mul]

/-! ### The constrained per-context (coords-(1,2) = `(b,c)`) conditional over-weight (`i = 0`)

The `i = 0` step swaps coordinate `0` from a shared-`U` SP point to an independent uniform
point, while coordinates `1, 2` stay shared-`U` SP points in both hybrids. By the L1 chain
rule (splitting the value-triple `(a,b,c)` as context `(b,c)` × value `a`), the per-step
over-weight is the context-average over the values `(b,c)` of the *conditional* over-weight of
coordinate `0`. The context-marginal is `twoPtSharedULaw C b c` (identical in `H 0` and `H 1`,
since coords `1, 2` are SP in both), summing to `1`. Fixing `(b,c)` pins the two later points
`p₁, p₂`, so the subspace `U ⊇ aff(U₀, p₁, p₂)` (a flat of dimension `m + 2`); a fresh coord-`0`
SP point of that conditioned `U` over-weights the flat by `|flat|/|U| = |F|⁻¹`. The reduction
mirrors the `i = 1` case (`statDist_hybrid_one_two_le`); the geometric input is the
per-context bound `statDist_threePt_fiber_le`. -/

/-- **The joint law of all three shared-`U` points.** The probability, over a uniform extended
sample, that the three shared-`U` SP points equal `(a, b, c)`. This is the joint law of
coordinates `0, 1, 2` in `H 0`; it does not factor, since all three points lie in the same
`U`. -/
def threePtSharedULaw {d m : ℕ} (C : CommonFlat F d m) (a b c : Fin d → F) : ℝ :=
  Probability.eventProb (fun ω : SubSpThreeExt F d m =>
    subSpThreePt C ω.1 0 = a ∧ subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)

omit [DecidableEq F] in
/-- **`H 0` fiber form (coord-0 conditional joint with the later pins).** With `k = 0`, all
three coordinates are the shared-`U` SP points, so `hybridLaw C 0 (a,b,c)` is exactly the
joint `threePtSharedULaw C a b c`. (The three independent uniform extension points are unused
and marginalize out — this is `hybridLaw_zero`/`threePtLaw` restated in the fiber shape.) -/
theorem hybridLaw_zero_eq_threePt {d m : ℕ} (C : CommonFlat F d m) (a b c : Fin d → F) :
    hybridLaw C 0 (a, b, c) = threePtSharedULaw C a b c := by
  classical
  unfold hybridLaw threePtSharedULaw
  congr 1

/-- **`H 1` fiber form (coord-0 uniform, independent of the later SP block).** With `k = 1`,
coordinate `0` is the independent uniform point `extPt 0`, and coordinates `1, 2` are the two
shared-`U` SP points. The uniform coord-0 factors out of the SP block, so
`hybridLaw C 1 (a,b,c) = uniformPointLaw F d a · twoPtSharedULaw C b c`. (This is exactly
`hybridLaw_one_eq_prod` re-stated on the explicit triple.) -/
theorem hybridLaw_one_eq_uniform_mul_twoPt {d m : ℕ} (C : CommonFlat F d m) (a b c : Fin d → F) :
    hybridLaw C 1 (a, b, c) = uniformPointLaw F d a * twoPtSharedULaw C b c :=
  hybridLaw_one_eq_prod C (a, b, c)

/-- **Coord-(1,2) marginal of the three-point shared-`U` law.** Summing `threePtSharedULaw`
over the coord-0 value `a` recovers the two-point law `twoPtSharedULaw C b c` of coords `1, 2`:
the fibers `{SP0 = a ∧ SP1 = b ∧ SP2 = c}` partition `{SP1 = b ∧ SP2 = c}`. This is the
chain-rule weight `M(b,c) = twoPtSharedULaw C b c` for the coord-0 fiber split (it sums to
`1` over `(b,c)` by the marginal-of-a-marginal). -/
theorem sum_threePtSharedULaw {d m : ℕ} (C : CommonFlat F d m) (b c : Fin d → F) :
    ∑ a : Fin d → F, threePtSharedULaw C a b c = twoPtSharedULaw C b c := by
  classical
  unfold threePtSharedULaw twoPtSharedULaw
  -- `∑_a Pr[SP0 = a ∧ SP1 = b ∧ SP2 = c] = Pr[SP1 = b ∧ SP2 = c]`: partition by `SP0`.
  simp only [DHK.eventProb_eq_card_filter_div, ← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · congr 1
    ext ω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, _, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨subSpThreePt C ω.1 0, rfl, h1, h2⟩
  · intro a₁ _ a₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rintro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)

/-- **Span-pair count.** Over a uniform `t₀ ∈ F³`, the probability that `t₀` lies in the
(≤2-dimensional) `span{t₁, t₂}` is at most `|F|⁻¹`: the span is the image of `F²` under
`(l₁, l₂) ↦ l₁ • t₁ + l₂ • t₂` (`≤ |F|²` points) out of `|F³| = |F|³` total. (`i = 0` analog
of `colinear_prob_le`.) The membership predicate is `∃ l₁ l₂, t₀ = l₁ • t₁ + l₂ • t₂`. -/
theorem span_pair_prob_le (t₁ t₂ : Fin 3 → F) :
    Probability.eventProb (fun t₀ : Fin 3 → F => ∃ l₁ l₂ : F, t₀ = l₁ • t₁ + l₂ • t₂)
      ≤ (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hcard : (Finset.univ.filter
      (fun t₀ : Fin 3 → F => ∃ l₁ l₂ : F, t₀ = l₁ • t₁ + l₂ • t₂)).card
        ≤ Fintype.card F ^ 2 := by
    have hsub : Finset.univ.filter (fun t₀ : Fin 3 → F => ∃ l₁ l₂ : F, t₀ = l₁ • t₁ + l₂ • t₂)
        ⊆ Finset.univ.image (fun l : F × F => l.1 • t₁ + l.2 • t₂) := by
      intro t₀ ht
      simp only [Finset.mem_filter] at ht
      obtain ⟨l₁, l₂, hl⟩ := ht.2
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨(l₁, l₂), hl.symm⟩
    calc (Finset.univ.filter
            (fun t₀ : Fin 3 → F => ∃ l₁ l₂ : F, t₀ = l₁ • t₁ + l₂ • t₂)).card
        ≤ (Finset.univ.image (fun l : F × F => l.1 • t₁ + l.2 • t₂)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (F × F)).card := Finset.card_image_le
      _ = Fintype.card F ^ 2 := by rw [Finset.card_univ, Fintype.card_prod]; ring
  rw [DHK.eventProb_eq_card_filter_div, Fintype.card_fun, Fintype.card_fin,
    div_le_iff₀ (by positivity)]
  push_cast
  have hc : ((Finset.univ.filter
      (fun t₀ : Fin 3 → F => ∃ l₁ l₂ : F, t₀ = l₁ • t₁ + l₂ • t₂)).card : ℝ)
      ≤ (Fintype.card F : ℝ) ^ 2 := by exact_mod_cast hcard
  calc ((Finset.univ.filter
        (fun t₀ : Fin 3 → F => ∃ l₁ l₂ : F, t₀ = l₁ • t₁ + l₂ • t₂)).card : ℝ)
      ≤ (Fintype.card F : ℝ) ^ 2 := hc
    _ = (Fintype.card F : ℝ)⁻¹ * (Fintype.card F) ^ 3 := by
        have hpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp

/-- The on-flat coordinate-0 mass given coordinates 1, 2 `= (b,c)`: the probability that the
three shared-`U` points equal `(a,b,c)` and the coordinate-0 extra-parameter `t₀` lies in
`span{t₁, t₂}` (so the coordinate-0 point lands on the conditioning flat `aff(U₀, p₁, p₂)`).
Here `t₀ = ω.1.2.1.2`, `t₁ = ω.1.2.2.1.2`, `t₂ = ω.1.2.2.2.2`. -/
def threePtOnFlatLaw {d m : ℕ} (C : CommonFlat F d m) (a b c : Fin d → F) : ℝ :=
  Probability.eventProb (fun ω : SubSpThreeExt F d m =>
    (subSpThreePt C ω.1 0 = a ∧ subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
      ∃ l₁ l₂ : F, ω.1.2.1.2 = l₁ • ω.1.2.2.1.2 + l₂ • ω.1.2.2.2.2)

/-- The off-flat coordinate-0 mass given coordinates 1, 2 `= (b,c)`: as `threePtOnFlatLaw`, with
`t₀ ∉ span{t₁, t₂}`. -/
def threePtOffFlatLaw {d m : ℕ} (C : CommonFlat F d m) (a b c : Fin d → F) : ℝ :=
  Probability.eventProb (fun ω : SubSpThreeExt F d m =>
    (subSpThreePt C ω.1 0 = a ∧ subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
      ¬ ∃ l₁ l₂ : F, ω.1.2.1.2 = l₁ • ω.1.2.2.1.2 + l₂ • ω.1.2.2.2.2)

/-- **On-flat / off-flat split of the three-point shared-`U` law.** `threePtSharedULaw C a b c`
is the sum of its on-flat (`t₀ ∈ span{t₁,t₂}`) and off-flat (not) parts. -/
theorem threePtSharedULaw_eq_onFlat_add_offFlat {d m : ℕ} (C : CommonFlat F d m)
    (a b c : Fin d → F) :
    threePtSharedULaw C a b c = threePtOnFlatLaw C a b c + threePtOffFlatLaw C a b c := by
  classical
  unfold threePtSharedULaw threePtOnFlatLaw threePtOffFlatLaw
  rw [DHK.eventProb_eq_card_filter_div, DHK.eventProb_eq_card_filter_div,
      DHK.eventProb_eq_card_filter_div, ← add_div]
  congr 1
  rw [← Nat.cast_add]
  congr 1
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hsp : ∃ l₁ l₂ : F, ω.1.2.1.2 = l₁ • ω.1.2.2.1.2 + l₂ • ω.1.2.2.2.2
      · exact Or.inl ⟨h, hsp⟩
      · exact Or.inr ⟨h, hsp⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rw [Finset.disjoint_left]
    rintro ω h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 h1.2

/-- **Off-flat sub-uniformity (`i = 0`).** Conditioned on coords (1,2) `= (b,c)`, the off-flat
coord-0 mass is sub-uniform: `threePtOffFlatLaw C a b c ≤ twoPtSharedULaw C b c · |F|⁻ᵈ`.
When `t₀ ∉ span{t₁,t₂}`, the conditional law of the fresh coord-0 point given the two later
pins is uniform (`eventProb_R_three_le`); averaging over the joint randomness recovers the
`twoPtSharedULaw C b c` factor. -/
theorem threePtOffFlatLaw_le {d m : ℕ} (C : CommonFlat F d m) (a b c : Fin d → F) :
    threePtOffFlatLaw C a b c ≤ twoPtSharedULaw C b c * (Fintype.card F : ℝ)⁻¹ ^ d := by
  classical
  -- Reindex `SubSpThreeExt ≃ Ctx × SubSpRand` isolating `R = ω.1.1`; `Ctx` holds all params.
  let Ctx := (SubSpParam F m × SubSpParam F m × SubSpParam F m) ×
    ((Fin d → F) × (Fin d → F) × (Fin d → F))
  let e : SubSpThreeExt F d m ≃ Ctx × SubSpRand F d :=
    { toFun := fun ω => ((ω.1.2, ω.2), ω.1.1)
      invFun := fun p => ((p.2, p.1.1), p.1.2)
      left_inv := by rintro ⟨⟨R, ps⟩, tr⟩; rfl
      right_inv := by rintro ⟨⟨ps, tr⟩, R⟩; rfl }
  unfold threePtOffFlatLaw
  rw [← DHK.eventProb_comp_equiv e.symm
    (fun ω : SubSpThreeExt F d m =>
      (subSpThreePt C ω.1 0 = a ∧ subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
        ¬ ∃ l₁ l₂ : F, ω.1.2.1.2 = l₁ • ω.1.2.2.1.2 + l₂ • ω.1.2.2.2.2)]
  have hev : (fun p : Ctx × SubSpRand F d =>
        (subSpThreePt C (e.symm p).1 0 = a ∧ subSpThreePt C (e.symm p).1 1 = b ∧
            subSpThreePt C (e.symm p).1 2 = c) ∧
          ¬ ∃ l₁ l₂ : F, (e.symm p).1.2.1.2 = l₁ • (e.symm p).1.2.2.1.2 + l₂ • (e.symm p).1.2.2.2.2)
      = (fun p : Ctx × SubSpRand F d =>
        (¬ ∃ l₁ l₂ : F, p.1.1.1.2 = l₁ • p.1.1.2.1.2 + l₂ • p.1.1.2.2.2) ∧
          (subSpPoint C p.2 p.1.1.1.1 p.1.1.1.2 = a ∧
            subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
            subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c)) := by
    funext p
    apply propext
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hsp⟩; exact ⟨hsp, h0, h1, h2⟩
    · rintro ⟨hsp, h0, h1, h2⟩; exact ⟨⟨h0, h1, h2⟩, hsp⟩
  rw [hev]
  rw [Probability.eventProb_prod_eq_avg_right
    (fun p : Ctx × SubSpRand F d =>
      (¬ ∃ l₁ l₂ : F, p.1.1.1.2 = l₁ • p.1.1.2.1.2 + l₂ • p.1.1.2.2.2) ∧
        (subSpPoint C p.2 p.1.1.1.1 p.1.1.1.2 = a ∧
          subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
          subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c))]
  -- Per-context fiber bound: `≤ |F|⁻ᵈ · Pr_R[SP1 = b ∧ SP2 = c]`.
  have hfib : ∀ ctx : Ctx,
      Probability.eventProb (fun R : SubSpRand F d =>
        (¬ ∃ l₁ l₂ : F, ctx.1.1.2 = l₁ • ctx.1.2.1.2 + l₂ • ctx.1.2.2.2) ∧
          (subSpPoint C R ctx.1.1.1 ctx.1.1.2 = a ∧
            subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
            subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c))
      ≤ (Fintype.card F : ℝ)⁻¹ ^ d *
          Probability.eventProb (fun R : SubSpRand F d =>
            subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
              subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c) := by
    intro ctx
    by_cases hsp : ¬ ∃ l₁ l₂ : F, ctx.1.1.2 = l₁ • ctx.1.2.1.2 + l₂ • ctx.1.2.2.2
    · -- off-flat: drop the (true) indicator, apply `eventProb_R_three_le`.
      rw [show (fun R : SubSpRand F d =>
            (¬ ∃ l₁ l₂ : F, ctx.1.1.2 = l₁ • ctx.1.2.1.2 + l₂ • ctx.1.2.2.2) ∧
              (subSpPoint C R ctx.1.1.1 ctx.1.1.2 = a ∧
                subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
                subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c))
          = (fun R : SubSpRand F d =>
              subSpPoint C R ctx.1.1.1 ctx.1.1.2 = a ∧
                subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
                subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c) from by
        funext R; rw [eq_iff_iff]; exact ⟨fun h => h.2, fun h => ⟨hsp, h⟩⟩]
      -- Translate `¬∃l₁l₂` into `∉ span{t₁,t₂}` for `eventProb_R_three_le`.
      have hns : ctx.1.1.2 ∉ Submodule.span F ({ctx.1.2.1.2, ctx.1.2.2.2} : Set (Fin 3 → F)) := by
        intro hmem
        rw [Submodule.mem_span_pair] at hmem
        obtain ⟨l₁, l₂, hl⟩ := hmem
        exact hsp ⟨l₁, l₂, by rw [← hl]⟩
      exact eventProb_R_three_le C ctx.1.1.1 ctx.1.2.1.1 ctx.1.2.2.1
        ctx.1.1.2 ctx.1.2.1.2 ctx.1.2.2.2 a b c hns
    · -- on-flat: indicator false, whole event impossible (`Pr = 0`).
      rw [show (fun R : SubSpRand F d =>
            (¬ ∃ l₁ l₂ : F, ctx.1.1.2 = l₁ • ctx.1.2.1.2 + l₂ • ctx.1.2.2.2) ∧
              (subSpPoint C R ctx.1.1.1 ctx.1.1.2 = a ∧
                subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
                subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c))
          = (fun _ : SubSpRand F d => False) from by
        funext R; rw [eq_iff_iff]
        exact ⟨fun h => absurd (not_not.mp hsp) h.1, fun h => h.elim⟩]
      rw [Probability.eventProb_false]
      exact mul_nonneg (by positivity) (Probability.eventProb_nonneg _)
  -- The `Ctx × R` marginal of `SP1 = b ∧ SP2 = c` is `twoPtSharedULaw C b c`.
  have hmarg2 : Probability.eventProb (fun p : Ctx × SubSpRand F d =>
        subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
          subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c) = twoPtSharedULaw C b c := by
    unfold twoPtSharedULaw
    rw [show (fun ω : SubSpThreeExt F d m =>
          subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)
        = (fun ω : SubSpThreeExt F d m =>
          (fun p : Ctx × SubSpRand F d =>
            subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
              subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c) (e ω)) from rfl]
    rw [DHK.eventProb_comp_equiv e
      (fun p : Ctx × SubSpRand F d =>
        subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
          subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c)]
  -- Rewrite RHS marginal as the average; compare averages termwise via `hfib`.
  rw [mul_comm (twoPtSharedULaw C b c)]
  rw [show (Fintype.card F : ℝ)⁻¹ ^ d * twoPtSharedULaw C b c
        = (Fintype.card F : ℝ)⁻¹ ^ d *
            Probability.avg (fun ctx : Ctx => Probability.eventProb (fun R : SubSpRand F d =>
              subSpPoint C R ctx.1.2.1.1 ctx.1.2.1.2 = b ∧
                subSpPoint C R ctx.1.2.2.1 ctx.1.2.2.2 = c)) from by
    rw [← Probability.eventProb_prod_eq_avg_right
      (fun p : Ctx × SubSpRand F d =>
        subSpPoint C p.2 p.1.1.2.1.1 p.1.1.2.1.2 = b ∧
          subSpPoint C p.2 p.1.1.2.2.1 p.1.1.2.2.2 = c), hmarg2]]
  unfold Probability.avg
  rw [mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro ctx _
  exact hfib ctx

/-- **On-flat total mass bound (`i = 0` count).** Conditioned on coords (1,2) `= (b,c)`, the
total on-flat coord-0 mass satisfies `∑_a threePtOnFlatLaw C a b c ≤ twoPtSharedULaw C b c · |F|⁻¹`:
the coord-0 point lands on the conditioning flat `aff(U₀, p₁, p₂)` (dimension `≤ m + 2`) inside
`U` (dimension `m + 3`) with probability `≤ |F|⁻¹` (`span_pair_prob_le`). -/
theorem sum_threePtOnFlatLaw {d m : ℕ} (C : CommonFlat F d m) (b c : Fin d → F) :
    ∑ a : Fin d → F, threePtOnFlatLaw C a b c ≤ twoPtSharedULaw C b c * (Fintype.card F : ℝ)⁻¹ := by
  classical
  -- `∑_a onFlat = Pr[SP1=b ∧ SP2=c ∧ t₀ ∈ span]` (partition by `SP0 = a`).
  have hpart : ∑ a : Fin d → F, threePtOnFlatLaw C a b c
      = Probability.eventProb (fun ω : SubSpThreeExt F d m =>
          (subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
            ∃ l₁ l₂ : F, ω.1.2.1.2 = l₁ • ω.1.2.2.1.2 + l₂ • ω.1.2.2.2.2) := by
    unfold threePtOnFlatLaw
    simp only [DHK.eventProb_eq_card_filter_div, ← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1
      ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ⟨_, h1, h2⟩, hsp⟩; exact ⟨⟨h1, h2⟩, hsp⟩
      · rintro ⟨⟨h1, h2⟩, hsp⟩; exact ⟨subSpThreePt C ω.1 0, ⟨rfl, h1, h2⟩, hsp⟩
    · intro a₁ _ a₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rintro ω ⟨⟨h1, _⟩, _⟩ ⟨⟨h2, _⟩, _⟩
      exact hne (h1.symm.trans h2)
  rw [hpart]
  -- Reindex to isolate `t₀ = ω.1.2.1.2` as the `(Fin 3 → F)` factor.
  let Rest := SubSpRand F d × (Fin m → F) × SubSpParam F m × SubSpParam F m ×
    ((Fin d → F) × (Fin d → F) × (Fin d → F))
  let e : SubSpThreeExt F d m ≃ Rest × (Fin 3 → F) :=
    { toFun := fun ω => ((ω.1.1, ω.1.2.1.1, ω.1.2.2.1, ω.1.2.2.2, ω.2), ω.1.2.1.2)
      invFun := fun p => ((p.1.1, (p.1.2.1, p.2), p.1.2.2.1, p.1.2.2.2.1), p.1.2.2.2.2)
      left_inv := by rintro ⟨⟨R, ⟨s0, t0⟩, p1, p2⟩, q⟩; rfl
      right_inv := by rintro ⟨⟨R, s0, p1, p2, q⟩, t0⟩; rfl }
  rw [← DHK.eventProb_comp_equiv e.symm
    (fun ω : SubSpThreeExt F d m =>
      (subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c) ∧
        ∃ l₁ l₂ : F, ω.1.2.1.2 = l₁ • ω.1.2.2.1.2 + l₂ • ω.1.2.2.2.2)]
  have hev : (fun ω : Rest × (Fin 3 → F) =>
        (subSpThreePt C (e.symm ω).1 1 = b ∧ subSpThreePt C (e.symm ω).1 2 = c) ∧
          ∃ l₁ l₂ : F, (e.symm ω).1.2.1.2 = l₁ • (e.symm ω).1.2.2.1.2 + l₂ • (e.symm ω).1.2.2.2.2)
      = (fun ω : Rest × (Fin 3 → F) =>
        (fun r : Rest => subSpPoint C r.1 r.2.2.1.1 r.2.2.1.2 = b ∧
            subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c) ω.1 ∧
          (fun (r : Rest) (t : Fin 3 → F) =>
            ∃ l₁ l₂ : F, t = l₁ • r.2.2.1.2 + l₂ • r.2.2.2.1.2) ω.1 ω.2) := by
    funext ω; rfl
  rw [hev]
  refine le_trans (eventProb_and_fiber_le
    (fun r : Rest => subSpPoint C r.1 r.2.2.1.1 r.2.2.1.2 = b ∧
        subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c)
    (fun (r : Rest) (t : Fin 3 → F) => ∃ l₁ l₂ : F, t = l₁ • r.2.2.1.2 + l₂ • r.2.2.2.1.2)
    ((Fintype.card F : ℝ)⁻¹)
    (fun r => span_pair_prob_le r.2.2.1.2 r.2.2.2.1.2)) ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  -- The marginal `Pr[SP1=b ∧ SP2=c]` (over `Rest`) is `twoPtSharedULaw C b c`.
  rw [DHK.eventProb_fst (β := Fin 3 → F)
    (fun r : Rest => subSpPoint C r.1 r.2.2.1.1 r.2.2.1.2 = b ∧
        subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c)]
  -- Both `Rest`-marginal and `twoPtSharedULaw` reduce to `Pr_{(R,p1,p2)}[SP1=b ∧ SP2=c]`.
  -- Target type `Q = SubSpRand × SubSpParam × SubSpParam` (the variables SP1, SP2 truly use).
  let eRest : Rest ≃ (SubSpRand F d × SubSpParam F m × SubSpParam F m) ×
      ((Fin m → F) × ((Fin d → F) × (Fin d → F) × (Fin d → F))) :=
    { toFun := fun r => ((r.1, r.2.2.1, r.2.2.2.1), (r.2.1, r.2.2.2.2))
      invFun := fun q => (q.1.1, q.2.1, q.1.2.1, q.1.2.2, q.2.2)
      left_inv := by rintro ⟨R, s0, p1, p2, q⟩; rfl
      right_inv := by rintro ⟨⟨R, p1, p2⟩, s0, q⟩; rfl }
  rw [show (fun r : Rest => subSpPoint C r.1 r.2.2.1.1 r.2.2.1.2 = b ∧
        subSpPoint C r.1 r.2.2.2.1.1 r.2.2.2.1.2 = c)
      = (fun r : Rest =>
        (fun qj : (SubSpRand F d × SubSpParam F m × SubSpParam F m) ×
            ((Fin m → F) × ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
          subSpPoint C qj.1.1 qj.1.2.1.1 qj.1.2.1.2 = b ∧
            subSpPoint C qj.1.1 qj.1.2.2.1 qj.1.2.2.2 = c)
            (eRest r)) from rfl]
  rw [DHK.eventProb_comp_equiv eRest
    (fun qj : (SubSpRand F d × SubSpParam F m × SubSpParam F m) ×
        ((Fin m → F) × ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
      subSpPoint C qj.1.1 qj.1.2.1.1 qj.1.2.1.2 = b ∧
        subSpPoint C qj.1.1 qj.1.2.2.1 qj.1.2.2.2 = c)]
  rw [DHK.eventProb_fst (β := (Fin m → F) × ((Fin d → F) × (Fin d → F) × (Fin d → F)))
    (fun q : SubSpRand F d × SubSpParam F m × SubSpParam F m =>
      subSpPoint C q.1 q.2.1.1 q.2.1.2 = b ∧ subSpPoint C q.1 q.2.2.1 q.2.2.2 = c)]
  unfold twoPtSharedULaw
  let eExt : SubSpThreeExt F d m ≃ (SubSpRand F d × SubSpParam F m × SubSpParam F m) ×
      (SubSpParam F m × ((Fin d → F) × (Fin d → F) × (Fin d → F))) :=
    { toFun := fun ω => ((ω.1.1, ω.1.2.2.1, ω.1.2.2.2), (ω.1.2.1, ω.2))
      invFun := fun q => ((q.1.1, q.2.1, q.1.2.1, q.1.2.2), q.2.2)
      left_inv := by rintro ⟨⟨R, p0, p1, p2⟩, tr⟩; rfl
      right_inv := by rintro ⟨⟨R, p1, p2⟩, p0, tr⟩; rfl }
  rw [show (fun ω : SubSpThreeExt F d m =>
        subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)
      = (fun ω : SubSpThreeExt F d m =>
        (fun qj : (SubSpRand F d × SubSpParam F m × SubSpParam F m) ×
            (SubSpParam F m × ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
          subSpPoint C qj.1.1 qj.1.2.1.1 qj.1.2.1.2 = b ∧
            subSpPoint C qj.1.1 qj.1.2.2.1 qj.1.2.2.2 = c)
            (eExt ω)) from rfl]
  rw [DHK.eventProb_comp_equiv eExt
    (fun qj : (SubSpRand F d × SubSpParam F m × SubSpParam F m) ×
        (SubSpParam F m × ((Fin d → F) × (Fin d → F) × (Fin d → F))) =>
      subSpPoint C qj.1.1 qj.1.2.1.1 qj.1.2.1.2 = b ∧
        subSpPoint C qj.1.1 qj.1.2.2.1 qj.1.2.2.2 = c)]
  rw [DHK.eventProb_fst (β := SubSpParam F m × ((Fin d → F) × (Fin d → F) × (Fin d → F)))
    (fun q : SubSpRand F d × SubSpParam F m × SubSpParam F m =>
      subSpPoint C q.1 q.2.1.1 q.2.1.2 = b ∧ subSpPoint C q.1 q.2.2.1 q.2.2.2 = c)]

/-- **The constrained per-context (coord-(1,2) = `(b,c)`) over-weight bound (`i = 0`).** The
statistical distance between the (un-normalized) coord-0 fiber `a ↦ threePtSharedULaw C a b c`
(the joint mass `Pr[SP0 = a ∧ SP1 = b ∧ SP2 = c]`) and the re-scaled uniform
`a ↦ twoPtSharedULaw C b c · |F|⁻ᵈ` is at most `twoPtSharedULaw C b c · 2|F|⁻¹`.

Mirrors `statDist_twoPt_fiber_le` (`i = 1`) with TWO pins `(b,c)`: L1-fold over the
over-weighted set, off-flat part sub-uniform (`threePtOffFlatLaw_le`), on-flat mass totalling
`twoPtSharedULaw C b c · |F|⁻¹` (`sum_threePtOnFlatLaw`). -/
theorem statDist_threePt_fiber_le {d m : ℕ} (C : CommonFlat F d m) (b c : Fin d → F) :
    statDist (fun a : Fin d → F => threePtSharedULaw C a b c)
        (fun a : Fin d → F => twoPtSharedULaw C b c * uniformPointLaw F d a)
      ≤ twoPtSharedULaw C b c * (2 * (Fintype.card F : ℝ)⁻¹ ^ 1) := by
  classical
  -- Mirror `statDist_twoPt_fiber_le`: fold over the over-weighted set `S`; both laws sum to
  -- `twoPtSharedULaw C b c`.
  set p : (Fin d → F) → ℝ := fun a => threePtSharedULaw C a b c with hp
  set q : (Fin d → F) → ℝ := fun a => twoPtSharedULaw C b c * uniformPointLaw F d a with hq
  set S : Finset (Fin d → F) := Finset.univ.filter (fun a => q a ≤ p a) with hS
  have hsumP : ∑ a, p a = twoPtSharedULaw C b c := sum_threePtSharedULaw C b c
  have hsumQ : ∑ a : Fin d → F, q a = twoPtSharedULaw C b c := by
    rw [hq]
    rw [← Finset.mul_sum]
    have hu : ∑ a : Fin d → F, uniformPointLaw F d a = 1 := by
      unfold uniformPointLaw
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ← mul_pow]
      have hpos : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [mul_inv_cancel₀ hpos, one_pow]
    rw [hu, mul_one]
  have hfold : statDist p q = 2 * ∑ a ∈ S, (p a - q a) := by
    apply statDist_eq_two_mul_overweight p q S (hsumP.trans hsumQ.symm)
    · intro a ha
      rw [hS, Finset.mem_filter] at ha
      exact ha.2
    · intro a ha
      rw [hS, Finset.mem_filter] at ha
      exact le_of_not_ge fun hge => ha ⟨Finset.mem_univ a, hge⟩
  rw [hfold]
  -- Over-weight `≤ on-flat mass`, then sum to `twoPtSharedULaw c · |F|⁻¹`.
  have hkey : ∑ a ∈ S, (p a - q a) ≤ twoPtSharedULaw C b c * (Fintype.card F : ℝ)⁻¹ := by
    calc ∑ a ∈ S, (p a - q a)
        ≤ ∑ a ∈ S, threePtOnFlatLaw C a b c := by
          apply Finset.sum_le_sum
          intro a _
          have hpv : p a = threePtOnFlatLaw C a b c + threePtOffFlatLaw C a b c := by
            rw [hp]; exact threePtSharedULaw_eq_onFlat_add_offFlat C a b c
          have hoff := threePtOffFlatLaw_le C a b c
          have hqv : q a = twoPtSharedULaw C b c * (Fintype.card F : ℝ)⁻¹ ^ d := by
            rw [hq]; rfl
          rw [hpv, hqv]; linarith [hoff]
      _ ≤ ∑ a : Fin d → F, threePtOnFlatLaw C a b c := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro a _ _
          exact Probability.eventProb_nonneg _
      _ ≤ twoPtSharedULaw C b c * (Fintype.card F : ℝ)⁻¹ := sum_threePtOnFlatLaw C b c
  have h1 : (Fintype.card F : ℝ)⁻¹ ^ 1 = (Fintype.card F : ℝ)⁻¹ := by rw [pow_one]
  rw [h1]
  nlinarith [hkey, Probability.eventProb_nonneg
    (fun ω : SubSpThreeExt F d m => subSpThreePt C ω.1 1 = b ∧ subSpThreePt C ω.1 2 = c)]

/-- **The `H 0 → H 1` step statistical distance bound (`i = 0`).** The hybrid step
swapping coordinate `0` from a shared-`U` SP point to an independent uniform point, with
coordinates `1, 2` still shared-`U` SP points, has statistical distance at most `2|F|⁻¹`.

The assembly mirrors `statDist_hybrid_one_two_le`, with the swapped coordinate 0
chain-ruled against the *context* `(b,c)` of the two later SP points (which do not factor: all
three points share the one `U`):
* **Chain-rule the value-triple** `(a,b,c)` as context `(b,c)` × value `a`
  (`statDist_prod_eq_sum_fiber`): the context-marginal `M(b,c) = twoPtSharedULaw C b c` is the
  same in both laws (coords `1, 2` are SP in `H 0` and `H 1`), so the weights sum to `1`.
* **Per-`(b,c)` constrained over-weight**: `statDist_threePt_fiber_le`
  (`≤ twoPtSharedULaw C b c · 2|F|⁻¹`).
* **Assemble**: `∑_{(b,c)} twoPtSharedULaw C b c · 2|F|⁻¹ = 2|F|⁻¹ · 1 = 2|F|⁻¹`. -/
theorem statDist_hybrid_zero_one_le {d m : ℕ} (C : CommonFlat F d m) :
    statDist (hybridLaw C 0) (hybridLaw C 1) ≤ 2 * (Fintype.card F : ℝ)⁻¹ ^ 1 := by
  classical
  -- Reindex `(a,b,c)` as context `(b,c)` × value `a`.
  let r : ((Fin d → F) × (Fin d → F)) × (Fin d → F) ≃
      (Fin d → F) × (Fin d → F) × (Fin d → F) :=
    { toFun := fun p => (p.2, p.1.1, p.1.2)
      invFun := fun abc => ((abc.2.1, abc.2.2), abc.1)
      left_inv := by rintro ⟨⟨b, c⟩, a⟩; rfl
      right_inv := by rintro ⟨a, b, c⟩; rfl }
  rw [← statDist_comp_equiv r (hybridLaw C 0) (hybridLaw C 1)]
  rw [statDist_prod_eq_sum_fiber
    (fun p => hybridLaw C 0 (r p)) (fun p => hybridLaw C 1 (r p))]
  -- Per-context fiber `≤ twoPtSharedULaw C b c · 2|F|⁻¹`.
  calc ∑ bc : (Fin d → F) × (Fin d → F),
        statDist (fun a : Fin d → F => hybridLaw C 0 (r (bc, a)))
          (fun a : Fin d → F => hybridLaw C 1 (r (bc, a)))
      ≤ ∑ bc : (Fin d → F) × (Fin d → F),
          twoPtSharedULaw C bc.1 bc.2 * (2 * (Fintype.card F : ℝ)⁻¹ ^ 1) := by
        apply Finset.sum_le_sum
        intro bc _
        obtain ⟨b, c⟩ := bc
        have heq0 : (fun a : Fin d → F => hybridLaw C 0 (r ((b, c), a)))
            = (fun a : Fin d → F => threePtSharedULaw C a b c) := by
          funext a
          rw [show r ((b, c), a) = (a, b, c) from rfl, hybridLaw_zero_eq_threePt]
        have heq1 : (fun a : Fin d → F => hybridLaw C 1 (r ((b, c), a)))
            = (fun a : Fin d → F => twoPtSharedULaw C b c * uniformPointLaw F d a) := by
          funext a
          rw [show r ((b, c), a) = (a, b, c) from rfl, hybridLaw_one_eq_uniform_mul_twoPt,
            mul_comm]
        rw [heq0, heq1]
        exact statDist_threePt_fiber_le C b c
    _ = 2 * (Fintype.card F : ℝ)⁻¹ ^ 1 := by
        rw [← Finset.sum_mul]
        -- The context weights `∑_{(b,c)} twoPtSharedULaw C b c = 1`.
        have hsub : ∑ bc : (Fin d → F) × (Fin d → F), twoPtSharedULaw C bc.1 bc.2 = 1 := by
          rw [Fintype.sum_prod_type]
          have hmarg : ∀ c : Fin d → F, ∑ b : Fin d → F, twoPtSharedULaw C b c = subSpYLaw C c :=
            fun c => twoPtSharedULaw_snd_marginal C c
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl (fun c _ => hmarg c)]
          exact Probability.sum_eventProb_eq_one_of_unique (fun ω : SubSpY F d m => subSpY C ω)
        rw [hsub, one_mul]

/-- **Over-weight mass = ½·statDist (the L1 folding for the hybrid step).** The over-weight
mass of `H i` against `H (i+1)`, summed over the dominated set `S = {abc : H (i+1) ≤ H i}`,
is exactly half the statistical distance `statDist (H i) (H (i+1))`. This is the folding
identity `statDist_eq_two_mul_overweight` (both laws are probability mass functions by
`sum_hybridLaw_eq_one`, and the on/off domination holds by definition of `S`), solved for the
over-weight. -/
theorem hybridStep_overweight_eq_half_statDist {d m : ℕ} (C : CommonFlat F d m) (i : ℕ) :
    ∑ abc ∈ Finset.univ.filter
        (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          hybridLaw C (i + 1) abc ≤ hybridLaw C i abc),
      (hybridLaw C i abc - hybridLaw C (i + 1) abc) =
      statDist (hybridLaw C i) (hybridLaw C (i + 1)) / 2 := by
  classical
  set p : (Fin d → F) × (Fin d → F) × (Fin d → F) → ℝ := hybridLaw C i with hp
  set q : (Fin d → F) × (Fin d → F) × (Fin d → F) → ℝ := hybridLaw C (i + 1) with hq
  set S : Finset ((Fin d → F) × (Fin d → F) × (Fin d → F)) :=
    Finset.univ.filter (fun abc => q abc ≤ p abc) with hS
  have hsumP : ∑ abc, p abc = 1 := by rw [hp]; exact sum_hybridLaw_eq_one C i
  have hsumQ : ∑ abc, q abc = 1 := by rw [hq]; exact sum_hybridLaw_eq_one C (i + 1)
  have hfold : statDist p q = 2 * ∑ abc ∈ S, (p abc - q abc) := by
    apply statDist_eq_two_mul_overweight p q S (hsumP.trans hsumQ.symm)
    · intro abc habc
      rw [hS, Finset.mem_filter] at habc
      exact habc.2
    · intro abc habc
      rw [hS, Finset.mem_filter] at habc
      exact le_of_not_ge fun hge => habc ⟨Finset.mem_univ abc, hge⟩
  rw [hfold]; ring

/-- **The constrained-`R` conditional over-weight.**
For the early steps `i ∈ {0, 1}` of the hybrid telescope, the over-weight mass of `H i`
against `H (i+1)` (summed over the dominated set) is at most `|F|⁻⁽ⁱ⁺¹⁾`.

This is the geometric fact that the paper only sketches in Claim 4.13(a) (§4.2). Stepping
`H i → H (i+1)` swaps coordinate `i` from the shared-`U` SP point
to an independent uniform point while every other coordinate is an *identical* function of the
sample (coords `< i` are the same uniform `extPt`, coords `> i` are the same shared-`U` SP point).
By the L1 chain rule (`statDist_prod_eq_sum_fiber`, splitting the value-triple as
`(coord i value) × (other coords)`), the per-step over-weight is the context-average over the
values `c` of the other coordinates of the *conditional* over-weight of coordinate `i`:

  `Σ_c M(c) · overweight( law(coord i | other coords = c) , uniform )`,

where `M` is the shared marginal of the other coords (identical in `H i`, `H (i+1)`, so the
weights `M` sum to `1`). Fixing the other coords' values `c` constrains the subspace data `R`:
the `2 - i` *later* SP coordinates (`j > i`) must equal their components of `c`, forcing
`U ⊇ aff(U₀, p_{i+1}, …, p₂)`, a flat of dimension `m + (2 - i)`. A fresh SP point of that
conditioned `U` over-weights the flat by at most `|flat|/|U| = |F|^{(m+2-i)-(m+3)} = |F|⁻⁽ⁱ⁺¹⁾`,
and (the weights `M` sum to `1`) the context-average is `≤ |F|⁻⁽ⁱ⁺¹⁾`.

The conditional over-weight count is the constrained generalization of
`subSpPoint_fixed_t_uniform`: on the *linearly independent* `t`-slice the fresh point's off-flat
part is sub-uniform (`≤ |F|⁻ᵈ`) because linearly independent `t`'s give jointly uniform SP points
(`evalMat_jointly_uniform`: a surjective `F`-linear map pushes uniform to uniform, applied
row-wise to `E = R.extraDirs`), and the on-flat mass totals at most `|F|⁻⁽ⁱ⁺¹⁾`. The paper writes
only "this follows by applying the [second-inequality] argument three consecutive times … at each
application `U` is conditioned on containing the affine space generated by `U₀` and the previously
selected points"; the count is carried out in full in `statDist_hybrid_zero_one_le` /
`statDist_hybrid_one_two_le`, via `twoPtOffFlatLaw_le` / `statDist_threePt_fiber_le`.

The `i = 2` step needs no constrained count (there are no later SP points: coords `0, 1` are
uniform, independent of `U`); its conditioning is vacuous and it is handled directly in
`hybridStep_overweight_le` from `statDistPoint_le`. -/
theorem hybridStep_overweight_le_constrained {d m : ℕ} (C : CommonFlat F d m) (i : ℕ)
    (hi : i < 2) :
    ∑ abc ∈ Finset.univ.filter
        (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          hybridLaw C (i + 1) abc ≤ hybridLaw C i abc),
      (hybridLaw C i abc - hybridLaw C (i + 1) abc) ≤ (Fintype.card F : ℝ)⁻¹ ^ (i + 1) := by
  -- Fold to ½·statDist, then bound `statDist (H i)(H (i+1)) ≤ 2|F|⁻⁽ⁱ⁺¹⁾` by the constrained
  -- count (`statDist_hybrid_zero_one_le`, `statDist_hybrid_one_two_le`): the conditioning flat
  -- is `aff(U₀, p₁, p₂)` for `i = 0` and `aff(U₀, p₂)` for `i = 1`.
  rw [hybridStep_overweight_eq_half_statDist C i]
  interval_cases i
  · -- `i = 0`: `statDist (H 0)(H 1) ≤ 2|F|⁻¹`, so the over-weight is at most `|F|⁻¹`.
    have hstep := statDist_hybrid_zero_one_le C
    have : statDist (hybridLaw C 0) (hybridLaw C 1) / 2 ≤ (Fintype.card F : ℝ)⁻¹ ^ (0 + 1) := by
      have h2 : (Fintype.card F : ℝ)⁻¹ ^ (0 + 1) = (Fintype.card F : ℝ)⁻¹ ^ 1 := by norm_num
      rw [h2]; linarith [hstep]
    simpa using this
  · -- `i = 1`: `statDist (H 1)(H 2) ≤ 2|F|⁻²`, so the over-weight is at most `|F|⁻²`.
    have hstep := statDist_hybrid_one_two_le C
    have : statDist (hybridLaw C 1) (hybridLaw C 2) / 2 ≤ (Fintype.card F : ℝ)⁻¹ ^ (1 + 1) := by
      have h2 : (Fintype.card F : ℝ)⁻¹ ^ (1 + 1) = (Fintype.card F : ℝ)⁻¹ ^ 2 := by norm_num
      rw [h2]; linarith [hstep]
    simpa using this

/-- **The affine-Grassmann conditional over-weight bound for one hybrid step.**
The total over-weight mass of `H i` against `H (i+1)`, summed over the dominated set, is at most
`|F|⁻⁽ⁱ⁺¹⁾`, for every step `i < 3`.

The three steps:
* `i = 2` (vacuous conditioning, no later SP points): from the point
  marginal `statDistPoint_le` (the over-weight equals `statDist(subSpYLaw, uniform)/2 ≤ |F|⁻³`),
  via the exact reduction `statDist_hybrid_two_three_eq`.
* `i ∈ {0, 1}` (constrained-`R` count): via `hybridStep_overweight_le_constrained`,
  which uses the row-wise surjective-linear-map uniformization (see its docstring). -/
theorem hybridStep_overweight_le {d m : ℕ} (C : CommonFlat F d m) (i : ℕ) (hi : i < 3) :
    ∑ abc ∈ Finset.univ.filter
        (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          hybridLaw C (i + 1) abc ≤ hybridLaw C i abc),
      (hybridLaw C i abc - hybridLaw C (i + 1) abc) ≤ (Fintype.card F : ℝ)⁻¹ ^ (i + 1) := by
  -- For `i ∈ {0, 1}` use the constrained-`R` count; for `i = 2` prove it here directly.
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · exact hybridStep_overweight_le_constrained C i hlt
  · -- `i = 2` (since `2 ≤ i < 3`). Vacuous conditioning: `statDist (H 2)(H 3) =
    -- statDist (subSpYLaw)(uniform) ≤ 2|F|⁻³`, so the over-weight
    -- `= statDist/2 ≤ |F|⁻³ = |F|⁻⁽²⁺¹⁾`.
    have hi2 : i = 2 := by omega
    subst hi2
    rw [hybridStep_overweight_eq_half_statDist C 2, statDist_hybrid_two_three_eq C]
    have hpt := statDistPoint_le C
    have : statDist (subSpYLaw C) (uniformPointLaw F d) / 2 ≤ (Fintype.card F : ℝ)⁻¹ ^ 3 := by
      linarith [hpt]
    simpa using this

/-- **Per-step conditional over-weight bound for Claim 4.13(a).**
The statistical distance between consecutive hybrids `H i` and `H (i+1)` is at most
`2 |F|^{-(i+1)}`, for `i ∈ {0, 1, 2}`.

This is the paper's "second-inequality argument applied at step `i`" (§4.2).
The swap of coordinate `i` keeps coordinates `j > i` as shared-`U` SP points in *both*
hybrids (`2 - i` *later* SP points), so the conditional law of coordinate `i` is a fresh
uniform point in `U` with `U` conditioned to contain `aff(U₀, p_{i+1}, …, p₂)`, a flat of
dimension `m + (2 - i)`. The over-weight of that conditioning flat inside `U` (of dimension
`m + 3 = k + 2`) is `|F|^{(m + 2 - i) - (m + 3)} = |F|^{-(i+1)}`, recovered by the same
L1-folding computation as `statDistPoint_le`. For `i = 2` (no later SP points; coords 0,1 are
uniform, independent of `U`) this is exactly the single-point base case `statDistPoint_le`
(conditioning flat `= U₀`, over-weight `|F|⁻³`).

The L1-folding identity (`statDist_eq_two_mul_overweight`, with `S` the over-weighted set, so
its on/off domination hypotheses are *definitional*) reduces the per-step SD to
`2·(over-weight mass)`; the over-weight mass is bounded by `|F|⁻⁽ⁱ⁺¹⁾` by
`hybridStep_overweight_le`.

`hi : i < 3` indexes the three steps; the bound is `2|F|⁻¹, 2|F|⁻², 2|F|⁻³` for `i = 0, 1, 2`. -/
theorem hybrid_step_statDist_le {d m : ℕ} (C : CommonFlat F d m) (i : ℕ) (hi : i < 3) :
    statDist (hybridLaw C i) (hybridLaw C (i + 1)) ≤ 2 * (Fintype.card F : ℝ)⁻¹ ^ (i + 1) := by
  classical
  -- The over-weighted set `S = {abc : H (i+1) ≤ H i}` (`p = H i`, `q = H (i+1)`).
  set p : (Fin d → F) × (Fin d → F) × (Fin d → F) → ℝ := hybridLaw C i with hp
  set q : (Fin d → F) × (Fin d → F) × (Fin d → F) → ℝ := hybridLaw C (i + 1) with hq
  set S : Finset ((Fin d → F) × (Fin d → F) × (Fin d → F)) :=
    Finset.univ.filter (fun abc => q abc ≤ p abc) with hS
  -- Both hybrid laws are probability mass functions.
  have hsumP : ∑ abc, p abc = 1 := by rw [hp]; exact sum_hybridLaw_eq_one C i
  have hsumQ : ∑ abc, q abc = 1 := by rw [hq]; exact sum_hybridLaw_eq_one C (i + 1)
  -- L1-folding: SD = 2·(over-weight mass on `S`); on/off domination is definitional for `S`.
  have hfold : statDist p q = 2 * ∑ abc ∈ S, (p abc - q abc) := by
    apply statDist_eq_two_mul_overweight p q S (hsumP.trans hsumQ.symm)
    · intro abc habc
      rw [hS, Finset.mem_filter] at habc
      exact habc.2
    · intro abc habc
      rw [hS, Finset.mem_filter] at habc
      exact le_of_not_ge fun hge => habc ⟨Finset.mem_univ abc, hge⟩
  rw [hfold]
  -- The over-weight mass is `≤ |F|⁻⁽ⁱ⁺¹⁾` (`hybridStep_overweight_le`).
  have hov : ∑ abc ∈ S, (p abc - q abc) ≤ (Fintype.card F : ℝ)⁻¹ ^ (i + 1) := by
    rw [hp, hq, hS]; exact hybridStep_overweight_le C i hi
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  nlinarith [hov]

/-- **Observation (a): three single-`U` SP points ≈ three uniform points.** The
single-`U` three-point joint law `threePtLaw` (one subspace `U`, three points *in that same
`U`*) is within statistical distance `2|F|⁻³ + 2|F|⁻² + 2|F|⁻¹ = O(|F|⁻¹)` of the law of three
i.i.d. uniform points in `F^d`.

This is the paper's first observation (§4.2): apply the second-inequality
argument three consecutive times, at each step conditioning `U` on containing the affine
space generated by `U₀` and the previously selected points. We telescope through the hybrids
`H 0 = threePtLaw → H 1 → H 2 → H 3 = uniform`, with per-step bounds `2|F|⁻¹, 2|F|⁻², 2|F|⁻³`
(`hybrid_step_statDist_le`).

The three points share one `U`; a model with three independent subspace draws would not
capture the paper's coupling. -/
theorem threePoints_statDist_le {d m : ℕ} (C : CommonFlat F d m) :
    statDist (threePtLaw C) (uniformThreeLaw F d) ≤
      2 * (Fintype.card F : ℝ)⁻¹ ^ 3 + 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 +
        2 * (Fintype.card F : ℝ)⁻¹ := by
  classical
  -- Telescope `H0 → H1 → H2 → H3` via the triangle inequality.
  have htri : statDist (hybridLaw C 0) (hybridLaw C 3) ≤
      statDist (hybridLaw C 0) (hybridLaw C 1) +
        (statDist (hybridLaw C 1) (hybridLaw C 2) +
          statDist (hybridLaw C 2) (hybridLaw C 3)) :=
    (statDist_triangle (hybridLaw C 0) (hybridLaw C 1) (hybridLaw C 3)).trans
      (by gcongr; exact statDist_triangle (hybridLaw C 1) (hybridLaw C 2) (hybridLaw C 3))
  rw [hybridLaw_zero, hybridLaw_three] at htri
  -- Per-step bounds (the conditional over-weights `2|F|⁻⁽ⁱ⁺¹⁾`), at the endpoints.
  have h0 : statDist (threePtLaw C) (hybridLaw C 1) ≤ 2 * (Fintype.card F : ℝ)⁻¹ := by
    have := hybrid_step_statDist_le C 0 (by norm_num)
    rw [hybridLaw_zero] at this; simpa using this
  have h1 : statDist (hybridLaw C 1) (hybridLaw C 2) ≤ 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 := by
    have := hybrid_step_statDist_le C 1 (by norm_num); simpa using this
  have h2 : statDist (hybridLaw C 2) (uniformThreeLaw F d) ≤ 2 * (Fintype.card F : ℝ)⁻¹ ^ 3 := by
    have := hybrid_step_statDist_le C 2 (by norm_num)
    rw [hybridLaw_three] at this; simpa using this
  linarith [htri, h0, h1, h2]

omit [DecidableEq F] in
/-- **Observation (b): span of three uniform points ≈ uniform plane.** The law of the
affine span (`planeOfThree`) of three i.i.d. uniform points in `F^d` is within statistical
distance `O(|F|⁻¹)` of the uniform law on planes. The paper calls this "an easy exercise."

In the paper the `O(|F|⁻¹)` slack is the probability that the three points are affinely
dependent (degenerate plane): with prob `1 - O(|F|⁻¹)` they are in general position, and
then their span is a uniform plane. For the `Plane` type used here, which admits degenerate
planes, `planeOfThree` is a bijection and the distance is `0`. -/
theorem affineSpan_statDist_le (d : ℕ) :
    statDist
      (fun P₀ : Plane F d =>
        Probability.eventProb (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          planeOfThree abc.1 abc.2.1 abc.2.2 = P₀))
      (fun _P₀ : Plane F d => (Fintype.card (Plane F d) : ℝ)⁻¹) ≤
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  -- `planeOfThree` is a bijection `(F^d)³ ≃ Plane F d` (`planeOfThreeEquiv`), so the span law
  -- is the uniform plane law and the statistical distance is `0`.
  have : Nonempty (Plane F d) := ⟨planeOfThreeEquiv d ⟨0, 0, 0⟩⟩
  -- The span law at each `P₀` equals `|Plane|⁻¹` exactly.
  have hpoint : ∀ P₀ : Plane F d,
      Probability.eventProb (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          planeOfThree abc.1 abc.2.1 abc.2.2 = P₀) =
        (Fintype.card (Plane F d) : ℝ)⁻¹ := by
    intro P₀
    have hrw : (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          planeOfThree abc.1 abc.2.1 abc.2.2 = P₀) =
        (fun abc => (fun P : Plane F d => P = P₀) (planeOfThreeEquiv d abc)) := rfl
    rw [hrw, DHK.eventProb_comp_equiv (planeOfThreeEquiv d) (fun P => P = P₀),
        eventProb_eq_const P₀]
  -- Each term of the L1 sum vanishes.
  have : statDist
      (fun P₀ : Plane F d =>
        Probability.eventProb (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          planeOfThree abc.1 abc.2.1 abc.2.2 = P₀))
      (fun _P₀ : Plane F d => (Fintype.card (Plane F d) : ℝ)⁻¹) = 0 := by
    unfold statDist
    apply Finset.sum_eq_zero
    intro P₀ _
    simp only [hpoint P₀, sub_self, abs_zero]
  rw [this]
  positivity

/-- The **single-`U` SP plane law**: the probability that the affine span
(`planeOfThree`) of the three shared-`U` points `subSpThreePt C ω 0/1/2` (one subspace `U`,
three points in it) equals `P₀`. This is the paper's "random plane `P ⊆ U`" law. -/
def subSpPlaneLaw {d m : ℕ} (C : CommonFlat F d m) (P₀ : Plane F d) : ℝ :=
  Probability.eventProb (fun ω : SubSpThree F d m =>
    planeOfThree (subSpThreePt C ω 0) (subSpThreePt C ω 1) (subSpThreePt C ω 2) = P₀)

/-- **Claim 4.13, first inequality (plane marginal), single-`U` model.** The statistical
distance between the single-`U` SP plane law (`subSpPlaneLaw`: span of three points
in one `U`) and the uniform law on `Plane F d` is at most
`(2|F|⁻³ + 2|F|⁻² + 2|F|⁻¹) + |F|⁻¹`.

Proved by composing observations (a) (`threePoints_statDist_le`, single-`U`) and (b)
(`affineSpan_statDist_le`) via the triangle inequality for `statDist` through the
intermediate "span of three uniform points" law. -/
theorem statDistPlane_le {d m : ℕ} (C : CommonFlat F d m) :
    statDist (subSpPlaneLaw C)
      (fun _P₀ : Plane F d => (Fintype.card (Plane F d) : ℝ)⁻¹) ≤
      (2 * (Fintype.card F : ℝ)⁻¹ ^ 3 + 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 +
        2 * (Fintype.card F : ℝ)⁻¹) + (Fintype.card F : ℝ)⁻¹ := by
  classical
  -- Abbreviations: the single-`U` three-point law `tp = threePtLaw`, the uniform-triple law
  -- `ut = uniformThreeLaw`, the span map `h = planeOfThree`, and the "span of three uniform
  -- points" intermediate law `Uspan`.
  set tp : (Fin d → F) × (Fin d → F) × (Fin d → F) → ℝ := threePtLaw C with htp
  set ut : (Fin d → F) × (Fin d → F) × (Fin d → F) → ℝ := uniformThreeLaw F d with hut
  set h : (Fin d → F) × (Fin d → F) × (Fin d → F) → Plane F d := fun abc =>
    planeOfThree abc.1 abc.2.1 abc.2.2 with hh
  -- The intermediate law: pushforward of `ut` along `h` (= span of three uniform points).
  set Uspan : Plane F d → ℝ := fun P₀ =>
    Probability.eventProb (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
      planeOfThree abc.1 abc.2.1 abc.2.2 = P₀) with hUspan
  -- (1) SP plane law = pushforward of `tp` along `h`.
  have hSP : ∀ P₀ : Plane F d,
      subSpPlaneLaw C P₀ = ∑ abc ∈ Finset.univ.filter (fun abc => h abc = P₀), tp abc := by
    intro P₀
    unfold subSpPlaneLaw
    rw [show (fun ω : SubSpThree F d m =>
          planeOfThree (subSpThreePt C ω 0) (subSpThreePt C ω 1) (subSpThreePt C ω 2) = P₀) =
        (fun ω => h ((fun ω : SubSpThree F d m =>
          (subSpThreePt C ω 0, subSpThreePt C ω 1, subSpThreePt C ω 2)) ω) = P₀)
        from rfl]
    rw [eventProb_comp_eq_sum_fiber
      (fun ω : SubSpThree F d m =>
        (subSpThreePt C ω 0, subSpThreePt C ω 1, subSpThreePt C ω 2)) h P₀]
    apply Finset.sum_congr rfl
    intro abc _
    rw [htp, threePtLaw]
    congr 1
    funext ω
    simp only [Prod.ext_iff]
  -- (2) span-of-uniform law `Uspan` = pushforward of `ut` along `h`.
  have hUS : ∀ P₀ : Plane F d,
      Uspan P₀ = ∑ abc ∈ Finset.univ.filter (fun abc => h abc = P₀), ut abc := by
    intro P₀
    show Probability.eventProb (fun abc : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
          planeOfThree abc.1 abc.2.1 abc.2.2 = P₀) =
        ∑ abc ∈ Finset.univ.filter (fun abc => h abc = P₀), ut abc
    have hfib := eventProb_comp_eq_sum_fiber
      (id : (Fin d → F) × (Fin d → F) × (Fin d → F) → _) h P₀
    simp only [id_eq] at hfib
    refine hfib.trans ?_
    apply Finset.sum_congr rfl
    intro abc _
    rw [hut, uniformThreeLaw]
    -- single-point uniform mass = |triple|⁻¹ = |F|⁻ᵈ·(|F|⁻ᵈ·|F|⁻ᵈ).
    rw [eventProb_eq_const abc]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_inv, mul_inv, inv_pow]
  -- Triangle: SP plane → Uspan → uniform plane.
  refine (statDist_triangle _ Uspan _).trans ?_
  have hstep1 : statDist (subSpPlaneLaw C) Uspan ≤
      2 * (Fintype.card F : ℝ)⁻¹ ^ 3 + 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 +
        2 * (Fintype.card F : ℝ)⁻¹ := by
    -- This SD is the pushforward (under `h`) of `statDist tp ut`, bounded by observation (a).
    have hrw : statDist (subSpPlaneLaw C) Uspan =
      statDist
        (fun P₀ : Plane F d => ∑ abc ∈ Finset.univ.filter (fun abc => h abc = P₀), tp abc)
        (fun P₀ : Plane F d => ∑ abc ∈ Finset.univ.filter (fun abc => h abc = P₀), ut abc) := by
      unfold statDist
      apply Finset.sum_congr rfl
      intro P₀ _
      simp only []
      rw [hSP P₀, hUS P₀]
    rw [hrw]
    refine (statDist_pushforward_le h tp ut).trans ?_
    -- `statDist tp ut` is exactly observation (a) `threePoints_statDist_le` (single-`U`).
    rw [htp, hut]
    exact threePoints_statDist_le C
  have hstep2 : statDist Uspan
      (fun _P₀ : Plane F d => (Fintype.card (Plane F d) : ℝ)⁻¹) ≤
        (Fintype.card F : ℝ)⁻¹ := affineSpan_statDist_le d
  linarith [hstep1, hstep2]

/-- **Claim 4.13 of DFKRS (combined, single-`U` model).** For `U ∈ SubSp(R)`, the law of a
uniform point `y ∈ U` and the law of the plane `P ⊆ U` spanned by three points of `U` are close
to uniform, with explicit `O(|F|⁻¹)` constants:

* point marginal: `statDist (subSpYLaw) (uniform) ≤ 2|F|⁻³`;
* plane marginal: `statDist (single-U SP plane law) (uniform plane) ≤
  (2|F|⁻³ + 2|F|⁻² + 2|F|⁻¹) + |F|⁻¹`. -/
theorem claim_4_13 {d m : ℕ} (C : CommonFlat F d m) :
    statDist (subSpYLaw C) (uniformPointLaw F d) ≤
        2 * (Fintype.card F : ℝ)⁻¹ ^ 3 ∧
    statDist (subSpPlaneLaw C)
      (fun _P₀ : Plane F d => (Fintype.card (Plane F d) : ℝ)⁻¹) ≤
        (2 * (Fintype.card F : ℝ)⁻¹ ^ 3 + 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 +
          2 * (Fintype.card F : ℝ)⁻¹) + (Fintype.card F : ℝ)⁻¹ :=
  ⟨statDistPoint_le C, statDistPlane_le C⟩

end

end StatDist

end SubspaceVsPoint
end
end PCP.DFKRS
