import Mathlib.Algebra.BigOperators.Field
import Games.Fortification.Fortifier

/-!
# Distributions from large rectangles are close to uniform

Reference: Bhangale, Saptharishi, Varma, Venkat (BSVV), *On Fortification of Projection Games*,
arXiv:1504.05556, Lemma 4.1 with Claims 4.2 and 4.3.

Setting.  `G = ((X, Y), E)` is a bi-regular bipartite graph, recorded by its walk kernel
`Gk : WalkKernel X Y` (`Gk.step x y` is the probability that a random `G`-neighbour of `x` is
`y`).  Two probability distributions `μS` on `X` and `μT` on `Y` are given; in the application
they are the distributions a fortifier produces from the two sides of a large rectangle.

The verifier of the sub-game `(H₁ ∘ G ∘ H₂)_{S × T}` checks the constraint on the `G`-edge
`(x, y)` with probability proportional to `μS(x)·μT(y)` (BSVV equation (3.1)).  Written as a
measure on *pairs*, with the multiplicity of `(x, y)` folded in as `Gk.step x y`, that is
`rectEdge`, against which the uniform-on-edges measure is `unifEdge`.

The theorem (`l1_rectEdge_sub_unifEdge_le`) is that these are close in `ℓ¹`:

`∑ₓ ∑_y |rectEdge x y − unifEdge x y| ≤ 2ε₁ + ε₁² + 2λ₀ε₂`,

where `ε₁, ε₂` bound the `ℓ¹` and `ℓ²` deviation of `μS`, `μT` from uniform and `λ₀` is the
expansion of `G`.  Since every bi-regular graph is a `1`-expander (`hasExpansion_one`), the
`λ₀ = 1` instance `l1_rectEdge_sub_unifEdge_le_one` needs no expansion hypothesis; it is the
instance the proof of BSVV Theorem 1.6 (fortifiers imply robustness) uses.

The proof is the paper's: split by the triangle inequality through the intermediate measure
`m·μS(x)·μT(y)·step(x,y)` (`claim1_bound` and `claim2_bound`).
-/

namespace Games.Fortification

open scoped BigOperators

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

namespace WalkKernel

/-! ## Linearity of the walk -/

theorem push_sub (Gk : WalkKernel X Y) (a b : X → ℝ) :
    Gk.push (fun x => a x - b x) = fun y => Gk.push a y - Gk.push b y := by
  funext y
  unfold push
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem push_smul (Gk : WalkKernel X Y) (c : ℝ) (a : X → ℝ) :
    Gk.push (fun x => c * a x) = fun y => c * Gk.push a y := by
  funext y
  unfold push
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The walk preserves total mass: this is exactly `row_sum`. -/
theorem sum_push (Gk : WalkKernel X Y) (a : X → ℝ) :
    (∑ y, Gk.push a y) = ∑ x, a x := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, Gk.row_sum x, mul_one]

/-! ## Expansion -/

/-- **`λ₀`-expansion of a bi-regular bipartite graph**, in the normalization the fortification
proof uses: the walk contracts mean-zero weightings by `λ₀` in `ℓ²`, up to the aspect ratio
`|X|/|Y|` that a bi-regular walk carries for free.

`hasExpansion_one` shows `λ₀ = 1` always holds, so the hypothesis has content only for
`λ₀ < 1`. -/
def HasExpansion (Gk : WalkKernel X Y) (lam0 : ℝ) : Prop :=
  ∀ g : X → ℝ, (∑ x, g x) = 0 →
    (∑ y, (Gk.push g y) ^ 2) ≤
      lam0 ^ 2 * ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) * ∑ x, (g x) ^ 2

/-- **Every bi-regular bipartite graph is a `1`-expander.**

By Cauchy–Schwarz against the row distribution, `‖Gg‖² ≤ (|X|/|Y|)·‖g‖²`; no mean-zero
hypothesis is needed.  This is what makes BSVV Theorem 1.6 (fortifiers imply robustness) the
case `λ₀ = 1` of Theorem 1.8. -/
theorem hasExpansion_one (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y] :
    Gk.HasExpansion 1 := by
  classical
  intro g _hg
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  -- Pointwise Cauchy–Schwarz: `(∑ₓ g x · s x)² ≤ (∑ₓ s x)·(∑ₓ g x² · s x)`.
  have hpt : ∀ y : Y, (Gk.push g y) ^ 2 ≤
      ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) * ∑ x, (g x) ^ 2 * Gk.step x y := by
    intro y
    have hcs : (∑ x, g x * Gk.step x y) ^ 2 ≤
        (∑ x, Gk.step x y) * ∑ x, (g x) ^ 2 * Gk.step x y := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset X)
        (r := fun x => g x * Gk.step x y) (f := fun x => Gk.step x y)
        (g := fun x => (g x) ^ 2 * Gk.step x y) (fun x _ => Gk.nonneg x y)
        (fun x _ => mul_nonneg (sq_nonneg _) (Gk.nonneg x y)) ?_
      intro x _
      have hs : 0 ≤ Gk.step x y := Gk.nonneg x y
      nlinarith [sq_nonneg (g x), hs]
    rw [Gk.col_sum y] at hcs
    exact hcs
  calc
    (∑ y, (Gk.push g y) ^ 2)
        ≤ ∑ y, ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) * ∑ x, (g x) ^ 2 * Gk.step x y :=
          Finset.sum_le_sum fun y _ => hpt y
    _ = ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) *
          ∑ y, ∑ x, (g x) ^ 2 * Gk.step x y := by rw [Finset.mul_sum]
    _ = ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) * ∑ x, (g x) ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, Gk.row_sum x, mul_one]
    _ = 1 ^ 2 * ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) * ∑ x, (g x) ^ 2 := by ring

/-! ## The pairing `⟪G a, b⟫` -/

/-- The bilinear pairing the fortification estimates are written in. -/
def ipPush (Gk : WalkKernel X Y) (a : X → ℝ) (b : Y → ℝ) : ℝ :=
  ∑ y, Gk.push a y * b y

/-- The pairing is bounded by the expansion of `G` times the two `ℓ²` norms.

This is BSVV's `|⟪Gμ_S^⊥, μ_T^⊥⟫| ≤ λ₀‖μ_S^⊥‖‖μ_T^⊥‖√(n/m)` combined with the two `ℓ²`
hypotheses; it is used twice, once for Claim 4.2 (`claim1_bound`) and once inside Claim 4.3
(`abs_pairing_bound`). -/
theorem abs_ipPush_le_of_expansion (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y]
    {lam0 eps2 : ℝ}
    (hlam : 0 ≤ lam0) (heps : 0 ≤ eps2) (hexp : Gk.HasExpansion lam0)
    (a : X → ℝ) (ha : (∑ x, a x) = 0) (b : Y → ℝ)
    (hA : (∑ x, (a x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hB : (∑ y, (b y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ)) :
    |Gk.ipPush a b| ≤ lam0 * eps2 / (Fintype.card Y : ℝ) := by
  classical
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcs : (Gk.ipPush a b) ^ 2 ≤ (∑ y, (Gk.push a y) ^ 2) * ∑ y, (b y) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hpush : (∑ y, (Gk.push a y) ^ 2) ≤ lam0 ^ 2 * eps2 / (Fintype.card Y : ℝ) := by
    refine (hexp a ha).trans ?_
    have hcoef : (0 : ℝ) ≤ lam0 ^ 2 * ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) := by
      positivity
    calc
      lam0 ^ 2 * ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) * ∑ x, (a x) ^ 2
          ≤ lam0 ^ 2 * ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) *
              (eps2 / (Fintype.card X : ℝ)) := mul_le_mul_of_nonneg_left hA hcoef
      _ = lam0 ^ 2 * eps2 / (Fintype.card Y : ℝ) := by field_simp
  have hb0 : (0 : ℝ) ≤ ∑ y, (b y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hp0 : (0 : ℝ) ≤ ∑ y, (Gk.push a y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hsq : (Gk.ipPush a b) ^ 2 ≤ (lam0 * eps2 / (Fintype.card Y : ℝ)) ^ 2 := by
    refine hcs.trans ?_
    calc
      (∑ y, (Gk.push a y) ^ 2) * ∑ y, (b y) ^ 2
          ≤ (lam0 ^ 2 * eps2 / (Fintype.card Y : ℝ)) * ∑ y, (b y) ^ 2 :=
            mul_le_mul_of_nonneg_right hpush hb0
      _ ≤ (lam0 ^ 2 * eps2 / (Fintype.card Y : ℝ)) * (eps2 / (Fintype.card Y : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hB ?_
            positivity
      _ = (lam0 * eps2 / (Fintype.card Y : ℝ)) ^ 2 := by field_simp
  have htgt : (0 : ℝ) ≤ lam0 * eps2 / (Fintype.card Y : ℝ) := by positivity
  nlinarith [sq_abs (Gk.ipPush a b), abs_nonneg (Gk.ipPush a b), hsq, htgt]

/-! ## Centring -/

/-- The mean-zero part of a weighting. -/
def centre (f : X → ℝ) : X → ℝ :=
  fun x => f x - (∑ x', f x') / (Fintype.card X : ℝ)

theorem sum_centre [Nonempty X] (f : X → ℝ) : (∑ x, centre f x) = 0 := by
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold centre
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (ne_of_gt hX), sub_self]

/-- Centring only decreases the energy. -/
theorem sum_sq_centre_le [Nonempty X] (f : X → ℝ) :
    (∑ x, (centre f x) ^ 2) ≤ ∑ x, (f x) ^ 2 := by
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  set α : ℝ := (∑ x', f x') / (Fintype.card X : ℝ) with hα
  have hexp : ∀ x : X, (centre f x) ^ 2 = (f x) ^ 2 - 2 * α * f x + α ^ 2 := by
    intro x; unfold centre; rw [← hα]; ring
  have hsum : (∑ x, (centre f x) ^ 2) =
      (∑ x, (f x) ^ 2) - 2 * α * (∑ x, f x) + (Fintype.card X : ℝ) * α ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfsum : (∑ x, f x) = (Fintype.card X : ℝ) * α := by
    rw [hα]; field_simp
  rw [hsum, hfsum]
  nlinarith [sq_nonneg α, hX]

/-- **Resolving both arguments along the uniform direction.**

`⟪Gf, g⟫ = (∑f)(∑g)/|Y| + ⟪G f^⊥, g^⊥⟫`: the parallel components contribute
`α₁α₂⟪u_Y, u_Y⟫` and the cross terms vanish (the walk preserves total mass). -/
theorem ipPush_centre (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y]
    (f : X → ℝ) (g : Y → ℝ) :
    Gk.ipPush f g =
      (∑ x, f x) * (∑ y, g y) / (Fintype.card Y : ℝ) + Gk.ipPush (centre f) (centre g) := by
  classical
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  set α : ℝ := ∑ x, f x with hαdef
  set β : ℝ := ∑ y, g y with hβdef
  -- `push (centre f) y = push f y - α / |Y|`.
  have hpush : ∀ y : Y, Gk.push (centre f) y = Gk.push f y - α / (Fintype.card Y : ℝ) := by
    intro y
    have hsplit : Gk.push (centre f) y
        = Gk.push f y - Gk.push (fun x => α * unifDist X x) y := by
      have := Gk.push_sub f (fun x => α * unifDist X x)
      have hfun : (fun x => f x - α * unifDist X x) = centre f := by
        funext x
        unfold centre unifDist
        rw [← hαdef]
        field_simp
      rw [hfun] at this
      exact congrFun this y
    have hunif : Gk.push (fun x => α * unifDist X x) y = α / (Fintype.card Y : ℝ) := by
      rw [congrFun (Gk.push_smul α (unifDist X)) y, congrFun Gk.push_unif y]
      unfold unifDist
      ring
    rw [hsplit, hunif]
  -- Expand the pairing of the centred parts.
  have hcentre : Gk.ipPush (centre f) (centre g)
      = Gk.ipPush f g - α * β / (Fintype.card Y : ℝ) := by
    unfold ipPush
    have hterm : ∀ y : Y, Gk.push (centre f) y * centre g y
        = Gk.push f y * g y - (β / (Fintype.card Y : ℝ)) * Gk.push f y
          - (α / (Fintype.card Y : ℝ)) * g y
          + α * β / (Fintype.card Y : ℝ) ^ 2 := by
      intro y
      rw [hpush y]
      unfold centre
      rw [← hβdef]
      ring
    rw [Finset.sum_congr rfl fun y _ => hterm y]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Gk.sum_push f, ← hαdef, ← hβdef]
    field_simp
    ring
  rw [hcentre]
  ring

/-! ## Summing against the walk -/

theorem sum_sum_step_left (Gk : WalkKernel X Y) (f : X → ℝ) :
    (∑ x, ∑ y, Gk.step x y * f x) = ∑ x, f x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, Gk.row_sum x, one_mul]

theorem sum_sum_step_right (Gk : WalkKernel X Y) (g : Y → ℝ) :
    (∑ x, ∑ y, Gk.step x y * g y) =
      ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) * ∑ y, g y := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, Gk.col_sum y]

theorem sum_sum_mul_step (Gk : WalkKernel X Y) (f : X → ℝ) (g : Y → ℝ) :
    (∑ x, ∑ y, f x * g y * Gk.step x y) = Gk.ipPush f g := by
  unfold ipPush push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ## The three edge laws -/

/-- **The law on `G`-edges induced by a large rectangle** (BSVV equation (3.1)), written as a
measure on *pairs* with the edge multiplicity folded into `Gk.step`. -/
def rectEdge (Gk : WalkKernel X Y) (μS : X → ℝ) (μT : Y → ℝ) : X → Y → ℝ :=
  fun x y => μS x * μT y * Gk.step x y / Gk.ipPush μS μT

/-- The intermediate measure the paper's triangle inequality passes through: the same weights
normalized by the *expected* denominator `d/m` instead of the true one. -/
def midEdge (Gk : WalkKernel X Y) (μS : X → ℝ) (μT : Y → ℝ) : X → Y → ℝ :=
  fun x y => (Fintype.card Y : ℝ) * (μS x * μT y) * Gk.step x y

/-- The uniform law on `G`-edges. -/
def unifEdge (Gk : WalkKernel X Y) : X → Y → ℝ :=
  fun x y => Gk.step x y / (Fintype.card X : ℝ)

/-- The normalizing constant of `rectEdge` is exactly the pairing `⟪Gμ_S, μ_T⟫`. -/
theorem sum_sum_rect_weight (Gk : WalkKernel X Y) (μS : X → ℝ) (μT : Y → ℝ) :
    (∑ x, ∑ y, μS x * μT y * Gk.step x y) = Gk.ipPush μS μT :=
  Gk.sum_sum_mul_step μS μT

/-- `⟪Gμ_S, μ_T⟫ = 1/|Y| + ⟪Gμ_S^⊥, μ_T^⊥⟫` for probability distributions `μ_S, μ_T`. -/
theorem ipPush_eq_add (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y]
    (μS : X → ℝ) (μT : Y → ℝ) (hS : (∑ x, μS x) = 1) (hT : (∑ y, μT y) = 1) :
    Gk.ipPush μS μT =
      1 / (Fintype.card Y : ℝ) + Gk.ipPush (centre μS) (centre μT) := by
  rw [Gk.ipPush_centre μS μT, hS, hT]
  norm_num

/-- The normalizing constant is positive as soon as `λ₀·ε₂ < 1`. -/
theorem ipPush_pos (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y] {lam0 eps2 : ℝ}
    (hlam : 0 ≤ lam0) (heps2 : 0 ≤ eps2) (hexp : Gk.HasExpansion lam0)
    (μS : X → ℝ) (μT : Y → ℝ) (hS : (∑ x, μS x) = 1) (hT : (∑ y, μT y) = 1)
    (hS2 : (∑ x, (centre μS x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hT2 : (∑ y, (centre μT y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ))
    (hsmall : lam0 * eps2 < 1) :
    0 < Gk.ipPush μS μT := by
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hJ : |Gk.ipPush (centre μS) (centre μT)| ≤ lam0 * eps2 / (Fintype.card Y : ℝ) :=
    Gk.abs_ipPush_le_of_expansion hlam heps2 hexp _ (sum_centre μS) _ hS2 hT2
  have hJ' := abs_le.mp hJ
  rw [Gk.ipPush_eq_add μS μT hS hT]
  have hkey : (1 - lam0 * eps2) / (Fintype.card Y : ℝ) ≤
      1 / (Fintype.card Y : ℝ) + Gk.ipPush (centre μS) (centre μT) := by
    rw [sub_div]
    linarith [hJ'.1]
  have hpos2 : (0 : ℝ) < (1 - lam0 * eps2) / (Fintype.card Y : ℝ) :=
    div_pos (by linarith) hY
  linarith

/-! ## BSVV Claim 4.2 -/

/-- **BSVV Claim 4.2.**  Replacing the true normalizing constant `⟪Gμ_S, μ_T⟫` by
its ideal value `1/|Y|` costs at most `λ₀ε₂` in `ℓ¹`. -/
theorem claim1_bound (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y] {lam0 eps2 : ℝ}
    (hlam : 0 ≤ lam0) (heps2 : 0 ≤ eps2) (hexp : Gk.HasExpansion lam0)
    (μS : X → ℝ) (μT : Y → ℝ)
    (hS0 : ∀ x, 0 ≤ μS x) (hT0 : ∀ y, 0 ≤ μT y)
    (hS : (∑ x, μS x) = 1) (hT : (∑ y, μT y) = 1)
    (hS2 : (∑ x, (centre μS x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hT2 : (∑ y, (centre μT y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ))
    (hpos : 0 < Gk.ipPush μS μT) :
    (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y|) ≤ lam0 * eps2 := by
  classical
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  set I : ℝ := Gk.ipPush μS μT with hI
  set c : ℝ := |1 / I - (Fintype.card Y : ℝ)| with hc
  -- Each term factors as the (nonnegative) weight times the common relative error.
  have hpt : ∀ x y, |Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y| =
      (μS x * μT y * Gk.step x y) * c := by
    intro x y
    have hw : (0 : ℝ) ≤ μS x * μT y * Gk.step x y :=
      mul_nonneg (mul_nonneg (hS0 x) (hT0 y)) (Gk.nonneg x y)
    have hfac : Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y =
        (μS x * μT y * Gk.step x y) * (1 / I - (Fintype.card Y : ℝ)) := by
      unfold rectEdge midEdge
      rw [← hI]
      field_simp
    rw [hfac, abs_mul, abs_of_nonneg hw, ← hc]
  have hsum : (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y|) = I * c := by
    rw [Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => hpt x y]
    rw [Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ c).symm, ← Finset.sum_mul,
      Gk.sum_sum_rect_weight μS μT, ← hI]
  -- `I · |1/I − m| = |1 − m·I| = m·|⟪Gμ_S^⊥, μ_T^⊥⟫|`.
  have hIc : I * c = |1 - (Fintype.card Y : ℝ) * I| := by
    rw [hc, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
    congr 1
    field_simp
  have hJ : |Gk.ipPush (centre μS) (centre μT)| ≤ lam0 * eps2 / (Fintype.card Y : ℝ) :=
    Gk.abs_ipPush_le_of_expansion hlam heps2 hexp _ (sum_centre μS) _ hS2 hT2
  have hIeq : 1 - (Fintype.card Y : ℝ) * I =
      -((Fintype.card Y : ℝ) * Gk.ipPush (centre μS) (centre μT)) := by
    rw [hI, Gk.ipPush_eq_add μS μT hS hT]
    field_simp
    ring
  rw [hsum, hIc, hIeq, abs_neg, abs_mul, abs_of_pos hY]
  calc
    (Fintype.card Y : ℝ) * |Gk.ipPush (centre μS) (centre μT)|
        ≤ (Fintype.card Y : ℝ) * (lam0 * eps2 / (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hJ hY.le
    _ = lam0 * eps2 := by field_simp

/-! ## BSVV Claim 4.3 -/

/-- The main estimate inside BSVV Claim 4.3: if `a`, `b` have `ℓ¹` norm at most `ε₁` and
squared `ℓ²` norms at most `ε₂/|X|`, `ε₂/|Y|`, then the pairing of their absolute values
satisfies `m·⟪G|a|, |b|⟫ ≤ ε₁² + λ₀ε₂` (applied with `a = μ_S^⊥`, `b = μ_T^⊥`).

This is where the paper resolves `f_S = |μ_S^⊥|` along the uniform direction: the parallel parts
give `α₁α₂ ≤ ε₁²`, and the orthogonal parts are controlled by the expansion. -/
theorem abs_pairing_bound (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y]
    {lam0 eps1 eps2 : ℝ} (hlam : 0 ≤ lam0) (heps2 : 0 ≤ eps2) (hexp : Gk.HasExpansion lam0)
    (a : X → ℝ) (b : Y → ℝ)
    (hA1 : (∑ x, |a x|) ≤ eps1) (hB1 : (∑ y, |b y|) ≤ eps1)
    (hA2 : (∑ x, (a x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hB2 : (∑ y, (b y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ)) :
    (Fintype.card Y : ℝ) * Gk.ipPush (fun x => |a x|) (fun y => |b y|) ≤
      eps1 ^ 2 + lam0 * eps2 := by
  classical
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  set fS : X → ℝ := fun x => |a x| with hfS
  set fT : Y → ℝ := fun y => |b y| with hfT
  have hA2' : (∑ x, (centre fS x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ) := by
    refine (sum_sq_centre_le fS).trans ?_
    refine le_trans (le_of_eq ?_) hA2
    exact Finset.sum_congr rfl fun x _ => by rw [hfS]; exact sq_abs _
  have hB2' : (∑ y, (centre fT y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ) := by
    refine (sum_sq_centre_le fT).trans ?_
    refine le_trans (le_of_eq ?_) hB2
    exact Finset.sum_congr rfl fun y _ => by rw [hfT]; exact sq_abs _
  have hJ : |Gk.ipPush (centre fS) (centre fT)| ≤ lam0 * eps2 / (Fintype.card Y : ℝ) :=
    Gk.abs_ipPush_le_of_expansion hlam heps2 hexp _ (sum_centre fS) _ hA2' hB2'
  have hsplit := Gk.ipPush_centre fS fT
  have hα : (0 : ℝ) ≤ ∑ x, fS x := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hβ : (0 : ℝ) ≤ ∑ y, fT y := Finset.sum_nonneg fun y _ => abs_nonneg _
  have hprod : (∑ x, fS x) * (∑ y, fT y) ≤ eps1 ^ 2 := by
    have := mul_le_mul hA1 hB1 hβ (le_trans hα hA1)
    nlinarith [this]
  have hJ' := (abs_le.mp hJ).2
  have hmul : (Fintype.card Y : ℝ) * Gk.ipPush fS fT =
      (∑ x, fS x) * (∑ y, fT y) +
        (Fintype.card Y : ℝ) * Gk.ipPush (centre fS) (centre fT) := by
    rw [hsplit]
    field_simp
  rw [hmul]
  have hlast : (Fintype.card Y : ℝ) * Gk.ipPush (centre fS) (centre fT) ≤ lam0 * eps2 := by
    calc
      (Fintype.card Y : ℝ) * Gk.ipPush (centre fS) (centre fT)
          ≤ (Fintype.card Y : ℝ) * (lam0 * eps2 / (Fintype.card Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hJ' hY.le
      _ = lam0 * eps2 := by field_simp
  linarith

/-- **BSVV Claim 4.3.**  For functions `μ_S`, `μ_T` of total mass `1` whose centred parts have
`ℓ¹` norm at most `ε₁` and squared `ℓ²` norms at most `ε₂/|X|`, `ε₂/|Y|`, the intermediate
measure `midEdge` is within `2ε₁ + ε₁² + λ₀ε₂` of `unifEdge` in `ℓ¹`. -/
theorem claim2_bound (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y] {lam0 eps1 eps2 : ℝ}
    (hlam : 0 ≤ lam0) (heps2 : 0 ≤ eps2) (hexp : Gk.HasExpansion lam0)
    (μS : X → ℝ) (μT : Y → ℝ)
    (hS : (∑ x, μS x) = 1) (hT : (∑ y, μT y) = 1)
    (hS1 : (∑ x, |centre μS x|) ≤ eps1) (hT1 : (∑ y, |centre μT y|) ≤ eps1)
    (hS2 : (∑ x, (centre μS x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hT2 : (∑ y, (centre μT y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ)) :
    (∑ x, ∑ y, |Gk.midEdge μS μT x y - Gk.unifEdge x y|) ≤
      2 * eps1 + eps1 ^ 2 + lam0 * eps2 := by
  classical
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  set a : X → ℝ := centre μS with hadef
  set b : Y → ℝ := centre μT with hbdef
  have haval : ∀ x, μS x = 1 / (Fintype.card X : ℝ) + a x := by
    intro x; rw [hadef]; unfold centre; rw [hS]; ring
  have hbval : ∀ y, μT y = 1 / (Fintype.card Y : ℝ) + b y := by
    intro y; rw [hbdef]; unfold centre; rw [hT]; ring
  -- Pointwise triangle inequality, after substituting the two decompositions.
  have hpt : ∀ x y, |Gk.midEdge μS μT x y - Gk.unifEdge x y| ≤
      Gk.step x y * |a x| +
        Gk.step x y * (((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y|) +
        Gk.step x y * ((Fintype.card Y : ℝ) * (|a x| * |b y|)) := by
    intro x y
    have hfac : Gk.midEdge μS μT x y - Gk.unifEdge x y =
        Gk.step x y * (a x + ((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * b y +
          (Fintype.card Y : ℝ) * (a x * b y)) := by
      unfold midEdge unifEdge
      rw [haval x, hbval y]
      field_simp
      ring
    rw [hfac, abs_mul, abs_of_nonneg (Gk.nonneg x y)]
    have htri : |a x + ((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * b y +
        (Fintype.card Y : ℝ) * (a x * b y)| ≤
        |a x| + ((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y| +
          (Fintype.card Y : ℝ) * (|a x| * |b y|) := by
      refine (abs_add_le _ _).trans ?_
      have h1 : |a x + ((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * b y| ≤
          |a x| + ((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤
          (Fintype.card Y : ℝ) / (Fintype.card X : ℝ))]
      have h2 : |(Fintype.card Y : ℝ) * (a x * b y)| =
          (Fintype.card Y : ℝ) * (|a x| * |b y|) := by
        rw [abs_mul, abs_of_nonneg hY.le, abs_mul]
      rw [h2]
      linarith
    nlinarith [htri, Gk.nonneg x y, abs_nonneg (a x + ((Fintype.card Y : ℝ) /
      (Fintype.card X : ℝ)) * b y + (Fintype.card Y : ℝ) * (a x * b y))]
  -- Sum the three pieces.
  have hle : (∑ x, ∑ y, |Gk.midEdge μS μT x y - Gk.unifEdge x y|) ≤
      ∑ x, ∑ y, (Gk.step x y * |a x| +
        Gk.step x y * (((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y|) +
        Gk.step x y * ((Fintype.card Y : ℝ) * (|a x| * |b y|))) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
  have hsplit : (∑ x, ∑ y, (Gk.step x y * |a x| +
        Gk.step x y * (((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y|) +
        Gk.step x y * ((Fintype.card Y : ℝ) * (|a x| * |b y|)))) =
      (∑ x, ∑ y, Gk.step x y * |a x|) +
      (∑ x, ∑ y, Gk.step x y * (((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y|)) +
      (∑ x, ∑ y, Gk.step x y * ((Fintype.card Y : ℝ) * (|a x| * |b y|))) := by
    simp only [Finset.sum_add_distrib]
  have hT1' : (∑ x, ∑ y, Gk.step x y * |a x|) ≤ eps1 := by
    rw [Gk.sum_sum_step_left (fun x => |a x|)]
    exact hS1
  have hT2' : (∑ x, ∑ y,
      Gk.step x y * (((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y|)) ≤ eps1 := by
    rw [Gk.sum_sum_step_right (fun y => ((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) * |b y|),
      ← Finset.mul_sum]
    have hcoef : ((Fintype.card X : ℝ) / (Fintype.card Y : ℝ)) *
        ((Fintype.card Y : ℝ) / (Fintype.card X : ℝ)) = 1 := by field_simp
    rw [← mul_assoc, hcoef, one_mul]
    exact hT1
  have hT3' : (∑ x, ∑ y, Gk.step x y * ((Fintype.card Y : ℝ) * (|a x| * |b y|))) ≤
      eps1 ^ 2 + lam0 * eps2 := by
    have hrew : (∑ x, ∑ y, Gk.step x y * ((Fintype.card Y : ℝ) * (|a x| * |b y|))) =
        (Fintype.card Y : ℝ) * ∑ x, ∑ y, |a x| * |b y| * Gk.step x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew, Gk.sum_sum_mul_step (fun x => |a x|) (fun y => |b y|)]
    exact Gk.abs_pairing_bound hlam heps2 hexp a b hS1 hT1 hS2 hT2
  linarith [hle, hsplit ▸ hle]

/-! ## BSVV Lemma 4.1 -/

/-- **BSVV Lemma 4.1** (*distributions from large rectangles are close to uniform*).

Let `μ_S`, `μ_T` be probability distributions that deviate from uniform by at most `ε₁` in `ℓ¹`
and by `ε₂/|X|`, `ε₂/|Y|` in squared `ℓ²` (as the outputs of `(δ, ε₁, ε₂)`-fortifiers do), and
assume the normalizing constant `⟪Gμ_S, μ_T⟫` is positive.  Then the law (3.1) that the
sub-game on the rectangle induces on the edges of a bi-regular `λ₀`-expander `G` is
`(2ε₁ + ε₁² + 2λ₀ε₂)`-close to uniform in `ℓ¹`. -/
theorem l1_rectEdge_sub_unifEdge_le (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y]
    {lam0 eps1 eps2 : ℝ}
    (hlam : 0 ≤ lam0) (heps2 : 0 ≤ eps2) (hexp : Gk.HasExpansion lam0)
    (μS : X → ℝ) (μT : Y → ℝ)
    (hS0 : ∀ x, 0 ≤ μS x) (hT0 : ∀ y, 0 ≤ μT y)
    (hS : (∑ x, μS x) = 1) (hT : (∑ y, μT y) = 1)
    (hS1 : (∑ x, |centre μS x|) ≤ eps1) (hT1 : (∑ y, |centre μT y|) ≤ eps1)
    (hS2 : (∑ x, (centre μS x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hT2 : (∑ y, (centre μT y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ))
    (hpos : 0 < Gk.ipPush μS μT) :
    (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.unifEdge x y|) ≤
      2 * eps1 + eps1 ^ 2 + 2 * (lam0 * eps2) := by
  classical
  have htri : (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.unifEdge x y|) ≤
      (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y|) +
        ∑ x, ∑ y, |Gk.midEdge μS μT x y - Gk.unifEdge x y| := by
    have hpt : ∀ x y, |Gk.rectEdge μS μT x y - Gk.unifEdge x y| ≤
        |Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y| +
          |Gk.midEdge μS μT x y - Gk.unifEdge x y| := by
      intro x y
      have := abs_add_le (Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y)
        (Gk.midEdge μS μT x y - Gk.unifEdge x y)
      simpa using this
    calc
      (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.unifEdge x y|)
          ≤ ∑ x, ∑ y, (|Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y| +
              |Gk.midEdge μS μT x y - Gk.unifEdge x y|) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      _ = (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.midEdge μS μT x y|) +
            ∑ x, ∑ y, |Gk.midEdge μS μT x y - Gk.unifEdge x y| := by
            simp only [Finset.sum_add_distrib]
  have h1 := Gk.claim1_bound hlam heps2 hexp μS μT hS0 hT0 hS hT hS2 hT2 hpos
  have h2 := Gk.claim2_bound hlam heps2 hexp μS μT hS hT hS1 hT1 hS2 hT2
  linarith

/-- The `λ₀ = 1` instance, which needs no expansion hypothesis: every bi-regular bipartite graph
is a `1`-expander (`hasExpansion_one`).  Here `ε₂ < 1` replaces the positivity hypothesis, and
the bound is `2ε₁ + ε₁² + 2ε₂`.  This is the form the proof of BSVV Theorem 1.6 uses. -/
theorem l1_rectEdge_sub_unifEdge_le_one (Gk : WalkKernel X Y) [Nonempty X] [Nonempty Y]
    {eps1 eps2 : ℝ} (heps2 : 0 ≤ eps2)
    (μS : X → ℝ) (μT : Y → ℝ)
    (hS0 : ∀ x, 0 ≤ μS x) (hT0 : ∀ y, 0 ≤ μT y)
    (hS : (∑ x, μS x) = 1) (hT : (∑ y, μT y) = 1)
    (hS1 : (∑ x, |centre μS x|) ≤ eps1) (hT1 : (∑ y, |centre μT y|) ≤ eps1)
    (hS2 : (∑ x, (centre μS x) ^ 2) ≤ eps2 / (Fintype.card X : ℝ))
    (hT2 : (∑ y, (centre μT y) ^ 2) ≤ eps2 / (Fintype.card Y : ℝ))
    (hsmall : eps2 < 1) :
    (∑ x, ∑ y, |Gk.rectEdge μS μT x y - Gk.unifEdge x y|) ≤
      2 * eps1 + eps1 ^ 2 + 2 * eps2 := by
  have hexp := Gk.hasExpansion_one
  have hpos : 0 < Gk.ipPush μS μT :=
    Gk.ipPush_pos zero_le_one heps2 hexp μS μT hS hT hS2 hT2 (by simpa using hsmall)
  have := Gk.l1_rectEdge_sub_unifEdge_le zero_le_one heps2 hexp μS μT hS0 hT0 hS hT
    hS1 hT1 hS2 hT2 hpos
  simpa using this

/-! ## Both edge laws are probability distributions -/

theorem sum_sum_unifEdge (Gk : WalkKernel X Y) [Nonempty X] :
    (∑ x, ∑ y, Gk.unifEdge x y) = 1 := by
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold unifEdge
  have hrow : ∀ x : X, (∑ y, Gk.step x y / (Fintype.card X : ℝ)) =
      1 / (Fintype.card X : ℝ) := by
    intro x
    rw [← Finset.sum_div, Gk.row_sum x]
  rw [Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem unifEdge_nonneg (Gk : WalkKernel X Y) (x : X) (y : Y) : 0 ≤ Gk.unifEdge x y := by
  unfold unifEdge
  exact div_nonneg (Gk.nonneg x y) (by positivity)

theorem sum_sum_rectEdge (Gk : WalkKernel X Y) (μS : X → ℝ) (μT : Y → ℝ)
    (hpos : 0 < Gk.ipPush μS μT) :
    (∑ x, ∑ y, Gk.rectEdge μS μT x y) = 1 := by
  have hfac : ∀ x, (∑ y, Gk.rectEdge μS μT x y) =
      (∑ y, μS x * μT y * Gk.step x y) / Gk.ipPush μS μT := by
    intro x
    unfold rectEdge
    rw [← Finset.sum_div]
  rw [Finset.sum_congr rfl fun x _ => hfac x, ← Finset.sum_div,
    Gk.sum_sum_rect_weight μS μT, div_self (ne_of_gt hpos)]

theorem rectEdge_nonneg (Gk : WalkKernel X Y) (μS : X → ℝ) (μT : Y → ℝ)
    (hS0 : ∀ x, 0 ≤ μS x) (hT0 : ∀ y, 0 ≤ μT y) (hpos : 0 < Gk.ipPush μS μT)
    (x : X) (y : Y) : 0 ≤ Gk.rectEdge μS μT x y := by
  unfold rectEdge
  exact div_nonneg (mul_nonneg (mul_nonneg (hS0 x) (hT0 y)) (Gk.nonneg x y)) hpos.le

end WalkKernel

end

end Games.Fortification
