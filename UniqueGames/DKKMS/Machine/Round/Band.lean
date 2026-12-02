import UniqueGames.DKKMS.Machine.Numerator.WeightRatio

/-!
# The two rounding levels as integer tables

This file computes, in integer arithmetic, the values that the RAM program for the DKKMS
reduction stores in its marginal band (`roundMargBase`) and conditional band (`roundCondBase`):
the marginal rounding of the right-vertex masses and the conditional rounding of the edge weights
within each fibre.

The input is a game whose weights are given as `a e / d` with `a` and `d` natural numbers
(`foldedGame_weight_ratio` provides such a presentation); this is assumed as the hypothesis `hw`.
From it:

* `rightMass_ratio`: a fibre's mass is `fibreNum / d`, the total of the fibre's numerators over the
  same denominator. So the marginal level divides by `d`, one divisor for the whole pass.
* `condWeight_ratio`: on a fibre of nonzero mass the two `d`s cancel, so the conditional level
  divides by `fibreNum b`, the sum of the fibre's own numerators. One pass computes the fibre
  total and the next divides by it, so the divisor of `divmodCmd` changes once per fibre rather
  than once per edge.

Each level is stated twice: off the distinguished atom (one division) and at it (that division
plus a truncated subtraction). Neither conclusion contains an `if`, so they do not involve the
`Decidable` instance in `roundDist`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

namespace RoundedSquare

open WeightedTwoToOneSquare

variable {A B Ed LA LB : Type*}
variable [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB]
variable [DecidableEq A] [DecidableEq B] [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB]
variable {G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)}
variable {a : Ed → ℕ} {d : ℕ}

/-! ## §1  The fibre totals -/

/-- The numerator total `∑ e ∈ incident G b, a e` of the fibre over the right vertex `b`. It is the
numerator of the marginal level and the denominator of the conditional level. -/
def fibreNum (G : WeightedGame A B Ed (fun _ => LA) (fun _ => LB)) (a : Ed → ℕ) (b : B) : ℕ :=
  ∑ e ∈ incident G b, a e

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- If every edge weight is `a e / d`, the mass of the fibre over `b` is `fibreNum G a b / d`. -/
theorem rightMass_ratio (hw : ∀ e ∈ G.edges, G.weight e = (a e : ℝ) / (d : ℝ)) (b : B) :
    rightMass G b = (fibreNum G a b : ℝ) / (d : ℝ) := by
  classical
  rw [rightMass, fibreNum]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun e he => hw e (Finset.mem_filter.1 he).1

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- If every edge weight is `a e / d`, a fibre of nonzero mass has nonzero numerator total. -/
theorem fibreNum_ne_zero (hw : ∀ e ∈ G.edges, G.weight e = (a e : ℝ) / (d : ℝ)) {b : B}
    (hb : rightMass G b ≠ 0) : fibreNum G a b ≠ 0 := by
  intro h
  exact hb (by rw [rightMass_ratio hw b, h, Nat.cast_zero, zero_div])

/-! ## §2  The marginal level

`margOf G M` is `roundDist (liveRight …) (min' …) (rightMass …) M`; the two lemmas below evaluate
it off and at the distinguished vertex. -/

omit [Fintype A] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The marginal rounding of a live right vertex `b ≠ b₀` is the single division
`fibreNum G a b * M / d`. -/
theorem margOf_ratio_of_ne (hw : ∀ e ∈ G.edges, G.weight e = (a e : ℝ) / (d : ℝ)) (b₀ : B)
    (M : ℕ) {b : B} (hb : b ∈ liveRight G) (hne : b ≠ b₀) :
    roundDist (liveRight G) b₀ (rightMass G) M b = fibreNum G a b * M / d := by
  classical
  rw [roundDist_congr (liveRight G) b₀
    (w' := fun b' => (fibreNum G a b' : ℝ) / (d : ℝ))
    (fun b' _ => rightMass_ratio hw b') M]
  exact roundDist_ratio_of_ne (liveRight G) b₀ (fibreNum G a) d M hb hne

omit [Fintype A] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- The marginal rounding at the distinguished vertex `b₀` is `fibreNum G a b₀ * M / d` plus the
truncated leftover `M - ∑ b', fibreNum G a b' * M / d`. -/
theorem margOf_ratio_at (hw : ∀ e ∈ G.edges, G.weight e = (a e : ℝ) / (d : ℝ)) {b₀ : B}
    (M : ℕ) (hb₀ : b₀ ∈ liveRight G) :
    roundDist (liveRight G) b₀ (rightMass G) M b₀
      = fibreNum G a b₀ * M / d
        + (M - ∑ b' ∈ liveRight G, fibreNum G a b' * M / d) := by
  classical
  rw [roundDist_congr (liveRight G) b₀
    (w' := fun b' => (fibreNum G a b' : ℝ) / (d : ℝ))
    (fun b' _ => rightMass_ratio hw b') M]
  exact roundDist_ratio_at (liveRight G) b₀ (fibreNum G a) d M hb₀

/-! ## §3  The conditional level -/

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- For `0 < d` and a fibre of nonzero mass, the two denominators cancel: the conditional weight
of an edge `e` of the fibre is `a e / fibreNum G a b`. -/
theorem condWeight_ratio (hd : 0 < d) (hw : ∀ e ∈ G.edges, G.weight e = (a e : ℝ) / (d : ℝ))
    {b : B} (hb : rightMass G b ≠ 0) {e : Ed} (he : e ∈ incident G b) :
    G.weight e / rightMass G b = (a e : ℝ) / (fibreNum G a b : ℝ) := by
  classical
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hF' : ((fibreNum G a b : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (fibreNum_ne_zero hw hb)
  rw [hw e (Finset.mem_filter.1 he).1, rightMass_ratio hw b]
  field_simp

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- For `0 < d`, the conditional rounding of an edge `e ≠ e₀` of a fibre of nonzero mass is the
single division `a e * K / fibreNum G a b` by the fibre's own total. -/
theorem condOf_ratio_of_ne (hd : 0 < d) (hw : ∀ e ∈ G.edges, G.weight e = (a e : ℝ) / (d : ℝ))
    {b : B} (hb : rightMass G b ≠ 0) (e₀ : Ed) (K : ℕ) {e : Ed} (he : e ∈ incident G b)
    (hne : e ≠ e₀) :
    roundDist (incident G b) e₀ (fun x => G.weight x / rightMass G b) K e
      = a e * K / fibreNum G a b := by
  classical
  rw [roundDist_congr (incident G b) e₀
    (w' := fun x => (a x : ℝ) / (fibreNum G a b : ℝ))
    (fun x hx => condWeight_ratio hd hw hb hx) K]
  exact roundDist_ratio_of_ne (incident G b) e₀ a (fibreNum G a b) K he hne

omit [Fintype A] [Fintype B] [Fintype Ed] [Fintype LA] [Fintype LB] [DecidableEq A]
  [DecidableEq Ed] [DecidableEq LA] [DecidableEq LB] in
/-- For `0 < d`, the conditional rounding at the distinguished edge `e₀` of a fibre of nonzero mass
is `a e₀ * K / fibreNum G a b` plus the truncated leftover
`K - ∑ x, a x * K / fibreNum G a b`. -/
theorem condOf_ratio_at (hd : 0 < d) (hw : ∀ e ∈ G.edges, G.weight e = (a e : ℝ) / (d : ℝ))
    {b : B} (hb : rightMass G b ≠ 0) {e₀ : Ed} (K : ℕ) (he₀ : e₀ ∈ incident G b) :
    roundDist (incident G b) e₀ (fun x => G.weight x / rightMass G b) K e₀
      = a e₀ * K / fibreNum G a b
        + (K - ∑ x ∈ incident G b, a x * K / fibreNum G a b) := by
  classical
  rw [roundDist_congr (incident G b) e₀
    (w' := fun x => (a x : ℝ) / (fibreNum G a b : ℝ))
    (fun x hx => condWeight_ratio hd hw hb hx) K]
  exact roundDist_ratio_at (incident G b) e₀ a (fibreNum G a b) K he₀

end RoundedSquare

end UniqueGames.DKKMS

end
