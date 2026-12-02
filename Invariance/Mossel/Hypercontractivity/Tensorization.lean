import Invariance.MOO.PropBdd

/-!
# Tensorization of finite hypercontractivity

This file formalizes the product tensorization argument cited in Mossel, *Gaussian bounds for
noise correlation of functions*, for Theorem 3.16 and Propositions 3.14 and 3.15. The proof is
the standard finite mixed-norm Minkowski argument: one-coordinate `L^p → L^q` contractions
tensorize over independent finite probability spaces when `1 ≤ p ≤ q`.
-/

namespace Invariance.Mossel


open Invariance.MOO
open scoped BigOperators
open Probability

noncomputable section

variable {Ω Ξ X Y : Type*}

namespace FiniteProbabilityMass

variable [Fintype Ω] [Fintype Ξ] [Fintype X] [Fintype Y]

/--
The operator `T` is an `L^p(P) → L^q(P)` contraction: `‖T f‖_q ≤ ‖f‖_p` for every `f`. This is
the hypercontractive-operator hypothesis of Mossel's paper.
-/
def FiniteLpContraction
    (P : FiniteProbabilityMass Ω) (p q : ℝ) (T : (Ω → ℝ) → Ω → ℝ) : Prop :=
  ∀ f : Ω → ℝ, lpNormReal P q (T f) ≤ lpNormReal P p f

/-- Tensor product of two finite operators, applying the right coordinate first. -/
def finiteProductTensorOp
    (TX : (X → ℝ) → X → ℝ) (TY : (Y → ℝ) → Y → ℝ)
    (F : X × Y → ℝ) : X × Y → ℝ :=
  fun p => TX (fun x : X => TY (fun y : Y => F (x, y)) p.2) p.1

@[simp] theorem lpNormReal_zero
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hq : 0 < q) :
    lpNormReal P q (fun _ : Ω => 0) = 0 := by
  simpa using (lpNormReal_const P hq 0)

/-- Finite Minkowski for a finite sum of functions. -/
theorem lpNormReal_finset_sum_le_sum_lpNormReal
    (P : FiniteProbabilityMass Ω) {ι : Type*} (s : Finset ι)
    {q : ℝ} (hq : 1 ≤ q) (F : ι → Ω → ℝ) :
    lpNormReal P q (fun ω : Ω => s.sum (fun i => F i ω))
      ≤ s.sum (fun i => lpNormReal P q (F i)) := by
  classical
  refine Finset.induction_on s ?empty ?insert
  · simp [lpNormReal_zero P (lt_of_lt_of_le zero_lt_one hq)]
  · intro a s has ih
    have htri :=
      lpNormReal_add_le P hq (F a) (fun ω : Ω => s.sum (fun i => F i ω))
    calc
      lpNormReal P q (fun ω : Ω => (insert a s).sum (fun i => F i ω))
          = lpNormReal P q (fun ω : Ω => F a ω + s.sum (fun i => F i ω)) := by
              simp [has]
      _ ≤ lpNormReal P q (F a)
            + lpNormReal P q (fun ω : Ω => s.sum (fun i => F i ω)) := htri
      _ ≤ lpNormReal P q (F a) + s.sum (fun i => lpNormReal P q (F i)) := by
              exact add_le_add le_rfl ih
      _ = (insert a s).sum (fun i => lpNormReal P q (F i)) := by
              simp [has]

/--
Finite weighted Minkowski in expectation form:
`|| E_i F_i ||_q <= E_i ||F_i||_q`.
-/
theorem lpNormReal_avg_le_avg_lpNormReal
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    {q : ℝ} (hq : 1 ≤ q) (F : Ω → Ξ → ℝ) :
    lpNormReal Q q (fun ξ : Ξ => P.avg (fun ω : Ω => F ω ξ))
      ≤ P.avg (fun ω : Ω => lpNormReal Q q (F ω)) := by
  classical
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hsum :=
    lpNormReal_finset_sum_le_sum_lpNormReal Q (Finset.univ : Finset Ω) hq
      (fun ω : Ω => fun ξ : Ξ => P.weight ω * F ω ξ)
  calc
    lpNormReal Q q (fun ξ : Ξ => P.avg (fun ω : Ω => F ω ξ))
        =
      lpNormReal Q q
        (fun ξ : Ξ => ∑ ω : Ω, P.weight ω * F ω ξ) := by
        rfl
    _ ≤ ∑ ω : Ω,
        lpNormReal Q q (fun ξ : Ξ => P.weight ω * F ω ξ) := hsum
    _ = P.avg (fun ω : Ω => lpNormReal Q q (F ω)) := by
        unfold FiniteProbabilityMass.avg
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        rw [lpNormReal_smul Q hq_pos (P.weight ω) (F ω)]
        rw [abs_of_nonneg (P.nonneg ω)]

/-- Raising a finite `L^p` norm to the `p` power recovers the `p`-moment. -/
theorem lpNormReal_rpow_eq_moment
    (P : FiniteProbabilityMass Ω) {p : ℝ} (hp : 0 < p) (F : Ω → ℝ) :
    (lpNormReal P p F) ^ p = lpMomentReal P p F := by
  unfold lpNormReal
  exact Real.rpow_inv_rpow (lpMomentReal_nonneg P p F) (ne_of_gt hp)

/--
Powering a function converts an `L^(q/p)` norm into the `p`-th power of its
`L^q` norm.
-/
theorem lpNormReal_abs_rpow_eq_rpow_lpNormReal
    (P : FiniteProbabilityMass Ω) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (F : Ω → ℝ) :
    lpNormReal P (q / p) (fun ω : Ω => |F ω| ^ p)
      = (lpNormReal P q F) ^ p := by
  have hqp : 0 < q / p := div_pos hq hp
  have hmoment :
      lpMomentReal P (q / p) (fun ω : Ω => |F ω| ^ p)
        = lpMomentReal P q F := by
    unfold lpMomentReal
    refine congrArg (FiniteProbabilityMass.avg P) ?_
    funext ω
    have hF : 0 ≤ |F ω| := abs_nonneg (F ω)
    calc
      |(|F ω| ^ p)| ^ (q / p)
          = (|F ω| ^ p) ^ (q / p) := by
              rw [abs_of_nonneg (Real.rpow_nonneg hF p)]
      _ = |F ω| ^ (p * (q / p)) := by
              exact (Real.rpow_mul hF p (q / p)).symm
      _ = |F ω| ^ q := by
              have : p * (q / p) = q := by field_simp [ne_of_gt hp]
              rw [this]
  unfold lpNormReal
  rw [hmoment]
  have hM : 0 ≤ lpMomentReal P q F := lpMomentReal_nonneg P q F
  calc
    (lpMomentReal P q F) ^ (q / p)⁻¹
        = (lpMomentReal P q F) ^ (p * q⁻¹) := by
            congr 1
            field_simp [ne_of_gt hp, ne_of_gt hq]
    _ = (lpMomentReal P q F) ^ (q⁻¹ * p) := by
            congr 1
            ring
    _ = ((lpMomentReal P q F) ^ q⁻¹) ^ p := by
            exact Real.rpow_mul hM q⁻¹ p

/-- Swapping the two factors of a product probability mass preserves `L^p` norms. -/
theorem lpNormReal_prod_swap
    (P : FiniteProbabilityMass X) (Q : FiniteProbabilityMass Y)
    (p : ℝ) (F : X → Y → ℝ) :
    lpNormReal (P.prod Q) p (fun z : X × Y => F z.1 z.2)
      =
    lpNormReal (Q.prod P) p (fun z : Y × X => F z.2 z.1) := by
  unfold lpNormReal lpMomentReal
  have hswap :
      (P.prod Q).avg (fun z : X × Y => |F z.1 z.2| ^ p)
        =
      (Q.prod P).avg (fun z : Y × X => |F z.2 z.1| ^ p) := by
    calc
      (P.prod Q).avg (fun z : X × Y => |F z.1 z.2| ^ p)
          = Q.avg (fun y : Y => P.avg (fun x : X => |F x y| ^ p)) :=
          FiniteProbabilityMass.prod_avg_swap P Q
            (fun x : X => fun y : Y => |F x y| ^ p)
      _ =
        (Q.prod P).avg (fun z : Y × X => |F z.2 z.1| ^ p) := by
          exact
            (FiniteProbabilityMass.prod_avg Q P
              (fun y : Y => fun x : X => |F x y| ^ p)).symm
  rw [hswap]

/--
Finite mixed-norm Minkowski:
`|| ||F(x,y)||_{L^p_x} ||_{L^q_y}
 <= || ||F(x,y)||_{L^q_y} ||_{L^p_x}` for `1 <= p <= q`.
-/
theorem lpNormReal_mixed_minkowski
    (P : FiniteProbabilityMass X) (Q : FiniteProbabilityMass Y)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p ≤ q) (F : X → Y → ℝ) :
    lpNormReal Q q (fun y : Y => lpNormReal P p (fun x : X => F x y))
      ≤ lpNormReal P p (fun x : X => lpNormReal Q q (F x)) := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let r : ℝ := q / p
  have hr1 : 1 ≤ r := by
    dsimp [r]
    exact (one_le_div hp).mpr hpq
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hleft_pow :
      (lpNormReal Q q (fun y : Y => lpNormReal P p (fun x : X => F x y))) ^ p
        =
      lpNormReal Q r (fun y : Y => lpMomentReal P p (fun x : X => F x y)) := by
    have hbase :
        lpNormReal Q r
            (fun y : Y =>
              |lpNormReal P p (fun x : X => F x y)| ^ p)
          =
        (lpNormReal Q q
            (fun y : Y => lpNormReal P p (fun x : X => F x y))) ^ p :=
      lpNormReal_abs_rpow_eq_rpow_lpNormReal Q hp hq
        (fun y : Y => lpNormReal P p (fun x : X => F x y))
    have hpoint :
        (fun y : Y =>
            |lpNormReal P p (fun x : X => F x y)| ^ p)
          =
        fun y : Y => lpMomentReal P p (fun x : X => F x y) := by
      funext y
      rw [abs_of_nonneg (lpNormReal_nonneg P p (fun x : X => F x y))]
      exact lpNormReal_rpow_eq_moment P hp (fun x : X => F x y)
    rw [← hbase, hpoint]
  have hmink :
      lpNormReal Q r (fun y : Y => lpMomentReal P p (fun x : X => F x y))
        ≤
      P.avg (fun x : X => lpNormReal Q r (fun y : Y => |F x y| ^ p)) := by
    unfold lpMomentReal
    exact lpNormReal_avg_le_avg_lpNormReal P Q hr1
      (fun x : X => fun y : Y => |F x y| ^ p)
  have hright_avg :
      P.avg (fun x : X => lpNormReal Q r (fun y : Y => |F x y| ^ p))
        =
      P.avg (fun x : X => (lpNormReal Q q (F x)) ^ p) := by
    refine congrArg (FiniteProbabilityMass.avg P) ?_
    funext x
    exact lpNormReal_abs_rpow_eq_rpow_lpNormReal Q hp hq (F x)
  have hright_pow :
      P.avg (fun x : X => (lpNormReal Q q (F x)) ^ p)
        =
      (lpNormReal P p (fun x : X => lpNormReal Q q (F x))) ^ p := by
    have h :=
      lpNormReal_rpow_eq_moment P hp
        (fun x : X => lpNormReal Q q (F x))
    unfold lpMomentReal at h
    have habs :
        P.avg
            (fun x : X => |lpNormReal Q q (F x)| ^ p)
          =
        P.avg (fun x : X => (lpNormReal Q q (F x)) ^ p) := by
      refine congrArg (FiniteProbabilityMass.avg P) ?_
      funext x
      rw [abs_of_nonneg (lpNormReal_nonneg Q q (F x))]
    exact habs ▸ h.symm
  have hpow :
      (lpNormReal Q q (fun y : Y => lpNormReal P p (fun x : X => F x y))) ^ p
        ≤
      (lpNormReal P p (fun x : X => lpNormReal Q q (F x))) ^ p := by
    rw [hleft_pow]
    calc
      lpNormReal Q r (fun y : Y => lpMomentReal P p (fun x : X => F x y))
          ≤ P.avg (fun x : X => lpNormReal Q r (fun y : Y => |F x y| ^ p)) := hmink
      _ = P.avg (fun x : X => (lpNormReal Q q (F x)) ^ p) := hright_avg
      _ = (lpNormReal P p (fun x : X => lpNormReal Q q (F x))) ^ p := hright_pow
  exact
    (Real.rpow_le_rpow_iff
      (lpNormReal_nonneg Q q
        (fun y : Y => lpNormReal P p (fun x : X => F x y)))
      (lpNormReal_nonneg P p (fun x : X => lpNormReal Q q (F x))) hp).mp hpow

/-- Product `L^p` norm as an iterated fiber norm. -/
theorem lpNormReal_prod_eq_iterated
    (P : FiniteProbabilityMass X) (Q : FiniteProbabilityMass Y)
    {p : ℝ} (hp : 0 < p) (F : X → Y → ℝ) :
    lpNormReal (P.prod Q) p (fun z : X × Y => F z.1 z.2)
      = lpNormReal P p (fun x : X => lpNormReal Q p (F x)) := by
  have hmoment :
      lpMomentReal (P.prod Q) p (fun z : X × Y => F z.1 z.2)
        =
      lpMomentReal P p (fun x : X => lpNormReal Q p (F x)) := by
    unfold lpMomentReal
    calc
      (P.prod Q).avg (fun z : X × Y => |F z.1 z.2| ^ p)
          =
        P.avg (fun x : X => Q.avg (fun y : Y => |F x y| ^ p)) :=
          FiniteProbabilityMass.prod_avg P Q
            (fun x : X => fun y : Y => |F x y| ^ p)
      _ =
        P.avg (fun x : X => |lpNormReal Q p (F x)| ^ p) := by
          refine congrArg (FiniteProbabilityMass.avg P) ?_
          funext x
          rw [abs_of_nonneg (lpNormReal_nonneg Q p (F x))]
          exact (lpNormReal_rpow_eq_moment Q hp (F x)).symm
  change
    (lpMomentReal (P.prod Q) p (fun z : X × Y => F z.1 z.2)) ^ p⁻¹
      =
    (lpMomentReal P p (fun x : X => lpNormReal Q p (F x))) ^ p⁻¹
  rw [hmoment]

/--
Proposition 3.14 of Mossel's paper: two finite `L^p → L^q` contractions, `1 ≤ p ≤ q`, tensorize
to an `L^p → L^q` contraction on the independent product space.
-/
theorem finiteProductTensorOp_lpContraction
    (P : FiniteProbabilityMass X) (Q : FiniteProbabilityMass Y)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    {TX : (X → ℝ) → X → ℝ} {TY : (Y → ℝ) → Y → ℝ}
    (hX : FiniteLpContraction P p q TX)
    (hY : FiniteLpContraction Q p q TY) :
    FiniteLpContraction (P.prod Q) p q (finiteProductTensorOp TX TY) := by
  intro F
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let G : X → Y → ℝ := fun x y => TY (fun y' : Y => F (x, y')) y
  let H : Y → X → ℝ := fun y x => TX (fun x' : X => G x' y) x
  have htensor :
      finiteProductTensorOp TX TY F = fun z : X × Y => H z.2 z.1 := by
    funext z
    rfl
  have hfirst :
      lpNormReal (P.prod Q) q (finiteProductTensorOp TX TY F)
        ≤ lpNormReal Q q (fun y : Y => lpNormReal P p (fun x : X => G x y)) := by
    rw [htensor]
    calc
      lpNormReal (P.prod Q) q (fun z : X × Y => H z.2 z.1)
          =
        lpNormReal (Q.prod P) q (fun z : Y × X => H z.1 z.2) :=
          lpNormReal_prod_swap P Q q (fun x : X => fun y : Y => H y x)
      _ ≤ lpNormReal Q q (fun y : Y => lpNormReal P p (fun x : X => G x y)) :=
      lpNormReal_prod_le_of_fiber_lpNorm_le Q P hq
        (fun y : Y => fun x : X => H y x)
        (fun y : Y => lpNormReal P p (fun x : X => G x y))
        (fun y => lpNormReal_nonneg P p (fun x : X => G x y))
        (fun y => hX (fun x : X => G x y))
  have hmixed :
      lpNormReal Q q (fun y : Y => lpNormReal P p (fun x : X => G x y))
        ≤
      lpNormReal P p (fun x : X => lpNormReal Q q (G x)) :=
    lpNormReal_mixed_minkowski P Q hp1 hpq G
  have hsecond :
      lpNormReal P p (fun x : X => lpNormReal Q q (G x))
        ≤
      lpNormReal P p (fun x : X => lpNormReal Q p (fun y : Y => F (x, y))) := by
    have hpoint :
        ∀ x : X,
          lpNormReal Q q (G x) ≤ lpNormReal Q p (fun y : Y => F (x, y)) := by
      intro x
      exact hY (fun y : Y => F (x, y))
    have hpow :
        lpMomentReal P p (fun x : X => lpNormReal Q q (G x))
          ≤
        lpMomentReal P p (fun x : X => lpNormReal Q p (fun y : Y => F (x, y))) := by
      unfold lpMomentReal
      refine P.avg_le_of_pointwise ?_
      intro x
      have hleft_nonneg : 0 ≤ lpNormReal Q q (G x) :=
        lpNormReal_nonneg Q q (G x)
      have hright_nonneg : 0 ≤ lpNormReal Q p (fun y : Y => F (x, y)) :=
        lpNormReal_nonneg Q p (fun y : Y => F (x, y))
      have hmono := Real.rpow_le_rpow hleft_nonneg (hpoint x) hp.le
      simpa [abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg] using hmono
    exact Real.rpow_le_rpow
      (lpMomentReal_nonneg P p (fun x : X => lpNormReal Q q (G x)))
      hpow (inv_nonneg.mpr hp.le)
  calc
    lpNormReal (P.prod Q) q (finiteProductTensorOp TX TY F)
        ≤ lpNormReal Q q (fun y : Y => lpNormReal P p (fun x : X => G x y)) := hfirst
    _ ≤ lpNormReal P p (fun x : X => lpNormReal Q q (G x)) := hmixed
    _ ≤ lpNormReal P p (fun x : X => lpNormReal Q p (fun y : Y => F (x, y))) := hsecond
    _ = lpNormReal (P.prod Q) p (fun z : X × Y => F z) := by
        exact (lpNormReal_prod_eq_iterated P Q hp
          (fun x : X => fun y : Y => F (x, y))).symm

end FiniteProbabilityMass

end

end Invariance.Mossel
