import Invariance.MOO.FiniteLp
import Probability.FiniteMass.Product

/-!
# Hypercontractivity of finite degree decompositions

Finite forms of the ensemble hypercontractivity statements of Mossel–O'Donnell–Oleszkiewicz
(MOO), "Noise stability of functions with low influences: invariance and optimality" (Section 3.2,
proved in Appendix A). A polynomial is given by its homogeneous degree components `C`, with the
noise operator `T_eta` acting by `eta^k` on degree `k` (`degreeSum`, `degreeNoise`). The main
results are `prop_hypercon_finite` (the bound `‖Q‖_q ≤ eta^(-d) ‖Q‖_2` for degree-`d` `Q`) and
`prop_join_hypercon_finite` (tensorization over two independent coordinates), with finite
Minkowski inequalities for `lpNormReal` along the way.
-/

namespace Invariance.MOO
section

open scoped BigOperators
open Probability

noncomputable section
variable {Ω : Type*} [Fintype Ω]

/-- The pointwise sum of the homogeneous degree components of a finite polynomial. -/
def degreeSum {d : ℕ} (C : Fin (d + 1) → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ i : Fin (d + 1), C i ω

/-- The noise operator `T_eta` on a finite family of degree components: the sum
`∑ₖ eta^k C k`. -/
def degreeNoise {d : ℕ} (eta : ℝ) (C : Fin (d + 1) → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ i : Fin (d + 1), eta ^ (i : ℕ) * C i ω

/--
Finite form of `(2,q,eta)` sequence hypercontractivity for polynomials of degree at most `d`:
`‖∑ₖ eta^k C k‖_q ≤ ‖∑ₖ C k‖_2` for every family `C` of `d + 1` functions. The sums are
`T_eta Q` and `Q` when `C` lists the homogeneous components of `Q`.

The quantifier does not require the components to be orthogonal. For `d ≥ 1` and `eta < 1` the
family `C 0 = f`, `C 1 = -f` gives `(1 - eta) ‖f‖_q ≤ 0`, so the proposition fails on every
space carrying a function with `‖f‖_q ≠ 0`; it is strictly stronger than the paper's notion,
which quantifies over multilinear polynomials whose components are orthogonal.
-/
def FiniteDegreeHypercontractive {d : ℕ}
    (P : FiniteProbabilityMass Ω) (q eta : ℝ) : Prop :=
  ∀ C : Fin (d + 1) → Ω → ℝ,
    lpNormReal P q (degreeNoise eta C) ≤ l2Norm P (degreeSum C)

lemma avg_fin_sum {m : ℕ} (P : FiniteProbabilityMass Ω)
    (f : Fin m → Ω → ℝ) :
    P.avg (fun ω => ∑ i : Fin m, f i ω) =
      ∑ i : Fin m, P.avg (f i) := by
  unfold FiniteProbabilityMass.avg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

/-- Parseval's finite sum identity for pairwise orthogonal components. -/
lemma secondMoment_sum_orthogonal {m : ℕ} (P : FiniteProbabilityMass Ω)
    (f : Fin m → Ω → ℝ)
    (horth : ∀ i j : Fin m, i ≠ j →
      P.avg (fun ω => f i ω * f j ω) = 0) :
    P.secondMoment (fun ω => ∑ i : Fin m, f i ω) =
      ∑ i : Fin m, P.secondMoment (f i) := by
  unfold FiniteProbabilityMass.secondMoment
  change P.avg (fun ω => (∑ i : Fin m, f i ω) ^ (2 : ℕ)) =
    ∑ i : Fin m, P.secondMoment (f i)
  have hexpand (ω : Ω) :
      (∑ i : Fin m, f i ω) ^ (2 : ℕ) =
        ∑ i : Fin m, ∑ j : Fin m, f i ω * f j ω := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  rw [show (fun ω => (∑ i : Fin m, f i ω) ^ (2 : ℕ)) =
      (fun ω => ∑ i : Fin m, ∑ j : Fin m, f i ω * f j ω) by
        funext ω; exact hexpand ω]
  rw [avg_fin_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [avg_fin_sum]
  have hsum :
      (∑ j : Fin m, P.avg (fun ω => f i ω * f j ω)) =
        P.avg (fun ω => f i ω * f i ω) := by
    exact Finset.sum_eq_single i
      (fun j hj hji => horth i j (Ne.symm hji))
      (fun hi0 => False.elim (hi0 (Finset.mem_univ i)))
  rw [hsum]
  unfold FiniteProbabilityMass.secondMoment
  congr 1
  funext ω
  ring

/-- Scaling a finite second moment by a real coefficient. -/
lemma secondMoment_smul (P : FiniteProbabilityMass Ω)
    (c : ℝ) (F : Ω → ℝ) :
    P.secondMoment (fun ω => c * F ω) =
      c ^ (2 : ℕ) * P.secondMoment F := by
  unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

lemma avg_const_mul (P : FiniteProbabilityMass Ω) (c : ℝ) (F : Ω → ℝ) :
    P.avg (fun ω => c * F ω) = c * P.avg F := by
  unfold FiniteProbabilityMass.avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  ring

/-! ### Finite Minkowski sums -/

lemma lpNormReal_sum_le {ι : Type*} (P : FiniteProbabilityMass Ω)
    (s : Finset ι) {q : ℝ} (hq : 1 ≤ q) (f : ι → Ω → ℝ) :
    lpNormReal P q (fun ω => (∑ i ∈ s, f i ω)) ≤
      ∑ i ∈ s, lpNormReal P q (f i) := by
  classical
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  induction s using Finset.induction_on with
  | empty =>
      simp [lpNormReal, lpMomentReal, FiniteProbabilityMass.avg, hqpos.ne']
  | @insert a s ha ih =>
      have hsum :
          (fun ω => (∑ i ∈ insert a s, f i ω)) =
            (fun ω => (∑ i ∈ s, f i ω) + f a ω) := by
        funext ω
        rw [Finset.sum_insert ha]
        ring
      rw [hsum]
      calc
        lpNormReal P q (fun ω => (∑ i ∈ s, f i ω) + f a ω) ≤
            lpNormReal P q (fun ω => (∑ i ∈ s, f i ω)) +
              lpNormReal P q (f a) :=
          lpNormReal_add_le P hq _ _
        _ ≤ (∑ i ∈ s, lpNormReal P q (f i)) +
              lpNormReal P q (f a) := add_le_add ih le_rfl
        _ = ∑ i ∈ insert a s, lpNormReal P q (f i) := by
          rw [Finset.sum_insert ha]
          ring

lemma lpNormReal_mono_of_nonneg
    (P : FiniteProbabilityMass Ω) {q : ℝ} (hqpos : 0 < q)
    (F G : Ω → ℝ) (hF : ∀ ω, 0 ≤ F ω) (hG : ∀ ω, 0 ≤ G ω)
    (hFG : ∀ ω, F ω ≤ G ω) :
    lpNormReal P q F ≤ lpNormReal P q G := by
  have hmoment : lpMomentReal P q F ≤ lpMomentReal P q G := by
    apply P.avg_le_of_pointwise
    intro ω
    rw [abs_of_nonneg (hF ω), abs_of_nonneg (hG ω)]
    exact Real.rpow_le_rpow (hF ω) (hFG ω) hqpos.le
  have hnorm := Real.rpow_le_rpow (lpMomentReal_nonneg P q F)
    hmoment (inv_nonneg.mpr hqpos.le)
  simpa [lpNormReal] using hnorm

lemma lpNormReal_prod_eq_iterated
    {Ξ : Type*} [Fintype Ξ]
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    {r : ℝ} (hr : 0 < r) (F : Ω → Ξ → ℝ) :
    lpNormReal (P.prod Q) r (fun p : Ω × Ξ => F p.1 p.2) =
      lpNormReal P r (fun x => lpNormReal Q r (F x)) := by
  have hmoment :
      lpMomentReal (P.prod Q) r (fun p : Ω × Ξ => F p.1 p.2) =
        lpMomentReal P r (fun x => lpNormReal Q r (F x)) := by
    unfold lpMomentReal
    change
      (P.prod Q).avg (fun p : Ω × Ξ => |F p.1 p.2| ^ r) =
        P.avg (fun x => |lpNormReal Q r (F x)| ^ r)
    calc
      (P.prod Q).avg (fun p : Ω × Ξ => |F p.1 p.2| ^ r) =
          P.avg (fun x => Q.avg (fun y => |F x y| ^ r)) :=
        FiniteProbabilityMass.prod_avg P Q (fun x => fun y => |F x y| ^ r)
      _ = P.avg (fun x => |lpNormReal Q r (F x)| ^ r) := by
        apply congrArg (FiniteProbabilityMass.avg P)
        funext x
        have hnorm0 : 0 ≤ lpNormReal Q r (F x) :=
          lpNormReal_nonneg Q r (F x)
        have hpow :
            (lpNormReal Q r (F x)) ^ r = lpMomentReal Q r (F x) := by
          unfold lpNormReal
          exact Real.rpow_inv_rpow (lpMomentReal_nonneg Q r (F x)) (ne_of_gt hr)
        rw [abs_of_nonneg hnorm0, hpow]
        rfl
  change
    (lpMomentReal (P.prod Q) r (fun p : Ω × Ξ => F p.1 p.2)) ^ r⁻¹ =
      (lpMomentReal P r (fun x => lpNormReal Q r (F x))) ^ r⁻¹
  rw [hmoment]

lemma lpNormReal_prod_eq_iterated_swap
    {Ξ : Type*} [Fintype Ξ]
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    {r : ℝ} (hr : 0 < r) (F : Ω → Ξ → ℝ) :
    lpNormReal (P.prod Q) r (fun p : Ω × Ξ => F p.1 p.2) =
      lpNormReal Q r (fun y => lpNormReal P r (fun x => F x y)) := by
  have hmoment :
      lpMomentReal (P.prod Q) r (fun p : Ω × Ξ => F p.1 p.2) =
        lpMomentReal Q r (fun y => lpNormReal P r (fun x => F x y)) := by
    unfold lpMomentReal
    change
      (P.prod Q).avg (fun p : Ω × Ξ => |F p.1 p.2| ^ r) =
        Q.avg (fun y => |lpNormReal P r (fun x => F x y)| ^ r)
    calc
      (P.prod Q).avg (fun p : Ω × Ξ => |F p.1 p.2| ^ r) =
          Q.avg (fun y => P.avg (fun x => |F x y| ^ r)) :=
        FiniteProbabilityMass.prod_avg_swap P Q (fun x y => |F x y| ^ r)
      _ = Q.avg (fun y => |lpNormReal P r (fun x => F x y)| ^ r) := by
        apply congrArg (FiniteProbabilityMass.avg Q)
        funext y
        have hnorm0 : 0 ≤ lpNormReal P r (fun x => F x y) :=
          lpNormReal_nonneg P r (fun x => F x y)
        have hpow :
            (lpNormReal P r (fun x => F x y)) ^ r =
              lpMomentReal P r (fun x => F x y) := by
          unfold lpNormReal
          exact Real.rpow_inv_rpow
            (lpMomentReal_nonneg P r (fun x => F x y)) (ne_of_gt hr)
        rw [abs_of_nonneg hnorm0, hpow]
        rfl
  change
    (lpMomentReal (P.prod Q) r (fun p : Ω × Ξ => F p.1 p.2)) ^ r⁻¹ =
      (lpMomentReal Q r (fun y => lpNormReal P r (fun x => F x y))) ^ r⁻¹
  rw [hmoment]

lemma lpNormReal_rpow_comp
    (P : FiniteProbabilityMass Ω) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (G : Ω → ℝ)
    (hG : ∀ ω, 0 ≤ G ω) :
    lpNormReal P (q / p) (fun ω => G ω ^ p) =
      (lpNormReal P q G) ^ p := by
  have hmoment :
      lpMomentReal P (q / p) (fun ω => G ω ^ p) =
        lpMomentReal P q G := by
    unfold lpMomentReal
    apply congrArg (FiniteProbabilityMass.avg P)
    funext ω
    calc
      |G ω ^ p| ^ (q / p) = (G ω ^ p) ^ (q / p) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (hG ω) p)]
      _ = G ω ^ (p * (q / p)) :=
        (Real.rpow_mul (hG ω) p (q / p)).symm
      _ = G ω ^ q := by
        congr 1
        field_simp [ne_of_gt hp]
      _ = |G ω| ^ q := by rw [abs_of_nonneg (hG ω)]
  have hqpinv : (q / p)⁻¹ = q⁻¹ * p := by
    field_simp [ne_of_gt hp, ne_of_gt hq]
  unfold lpNormReal
  rw [hmoment, hqpinv]
  exact Real.rpow_mul (lpMomentReal_nonneg P q G) q⁻¹ p

lemma lpNormReal_abs
    (P : FiniteProbabilityMass Ω) (q : ℝ) (F : Ω → ℝ) :
    lpNormReal P q (fun ω => |F ω|) = lpNormReal P q F := by
  unfold lpNormReal lpMomentReal
  congr 1
  apply congrArg (FiniteProbabilityMass.avg P)
  funext ω
  rw [abs_abs]

lemma lpNormReal_prod_mixed_minkowski
    {Ξ : Type*} [Fintype Ξ]
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (F : Ω → Ξ → ℝ) :
    lpNormReal P q (fun x => lpNormReal Q p (F x)) ≤
      lpNormReal Q p (fun y => lpNormReal P q (fun x => F x y)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  let r : ℝ := q / p
  have hr0 : 0 < r := by
    dsimp [r]
    exact div_pos hq0 hp0
  have hr1 : 1 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ hp0).2
    linarith
  let H : Ξ → Ω → ℝ := fun y x => Q.weight y * |F x y| ^ p
  have hsum_H (x : Ω) :
      (∑ y : Ξ, H y x) = (lpNormReal Q p (F x)) ^ p := by
    calc
      (∑ y : Ξ, H y x) = Q.avg (fun y => |F x y| ^ p) := by
        unfold H FiniteProbabilityMass.avg
        rfl
      _ = lpMomentReal Q p (F x) := by rfl
      _ = (lpNormReal Q p (F x)) ^ p := by
        symm
        unfold lpNormReal
        exact Real.rpow_inv_rpow
          (lpMomentReal_nonneg Q p (F x)) (ne_of_gt hp0)
  have hMink :
      lpNormReal P r (fun x => ∑ y : Ξ, H y x) ≤
        ∑ y : Ξ, lpNormReal P r (H y) := by
    simpa using (lpNormReal_sum_le P (Finset.univ : Finset Ξ) hr1 H)
  have hleft :
      lpNormReal P r (fun x => ∑ y : Ξ, H y x) =
        (lpNormReal P q (fun x => lpNormReal Q p (F x))) ^ p := by
    calc
      lpNormReal P r (fun x => ∑ y : Ξ, H y x) =
          lpNormReal P r (fun x => (lpNormReal Q p (F x)) ^ p) := by
            congr 1
            funext x
            rw [hsum_H]
      _ = (lpNormReal P q (fun x => lpNormReal Q p (F x))) ^ p := by
        simpa [r] using
          (lpNormReal_rpow_comp P hp0 hq0
            (fun x => lpNormReal Q p (F x))
            (fun x => lpNormReal_nonneg Q p (F x)))
  have hterm (y : Ξ) :
      lpNormReal P r (H y) =
        Q.weight y * (lpNormReal P q (fun x => F x y)) ^ p := by
    calc
      lpNormReal P r (H y) =
          lpNormReal P r (fun x => Q.weight y * |F x y| ^ p) := by
            rfl
      _ = |Q.weight y| * lpNormReal P r (fun x => |F x y| ^ p) :=
        lpNormReal_smul P hr0 (Q.weight y) (fun x => |F x y| ^ p)
      _ = Q.weight y * lpNormReal P r (fun x => |F x y| ^ p) := by
        rw [abs_of_nonneg (Q.nonneg y)]
      _ = Q.weight y * (lpNormReal P q (fun x => |F x y|)) ^ p := by
        rw [show lpNormReal P r (fun x => |F x y| ^ p) =
            (lpNormReal P q (fun x => |F x y|)) ^ p by
              simpa [r] using
                (lpNormReal_rpow_comp P hp0 hq0
                  (fun x => |F x y|) (fun x => abs_nonneg (F x y)))]
      _ = Q.weight y * (lpNormReal P q (fun x => F x y)) ^ p := by
        rw [lpNormReal_abs]
  have hright :
      (∑ y : Ξ, lpNormReal P r (H y)) =
        (lpNormReal Q p (fun y => lpNormReal P q (fun x => F x y))) ^ p := by
    calc
      (∑ y : Ξ, lpNormReal P r (H y)) =
          ∑ y : Ξ, Q.weight y * (lpNormReal P q (fun x => F x y)) ^ p := by
            apply Finset.sum_congr rfl
            intro y hy
            exact hterm y
      _ = lpMomentReal Q p (fun y => lpNormReal P q (fun x => F x y)) := by
            unfold lpMomentReal FiniteProbabilityMass.avg
            apply Finset.sum_congr rfl
            intro y hy
            change Q.weight y *
                (lpNormReal P q (fun x => F x y)) ^ p =
              Q.weight y *
                |lpNormReal P q (fun x => F x y)| ^ p
            rw [abs_of_nonneg (lpNormReal_nonneg P q (fun x => F x y))]
      _ = (lpNormReal Q p (fun y => lpNormReal P q (fun x => F x y))) ^ p := by
            symm
            unfold lpNormReal
            exact Real.rpow_inv_rpow
              (lpMomentReal_nonneg Q p (fun y => lpNormReal P q (fun x => F x y)))
              (ne_of_gt hp0)
  have hpow :
      (lpNormReal P q (fun x => lpNormReal Q p (F x))) ^ p ≤
        (lpNormReal Q p (fun y => lpNormReal P q (fun x => F x y))) ^ p := by
    rw [← hleft, ← hright]
    exact hMink
  exact (Real.rpow_le_rpow_iff
    (lpNormReal_nonneg P q (fun x => lpNormReal Q p (F x)))
    (lpNormReal_nonneg Q p (fun y => lpNormReal P q (fun x => F x y))) hp0).mp hpow

/-- The sum `∑ᵢ ∑ⱼ C i j` of a two-coordinate family of bidegree components, as a function on
`Ω × Ξ`. -/
def bidegreeSum {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ) : Ω × Ξ → ℝ :=
  fun p => ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), C i j p.1 p.2

/-- The product noise operator on bidegree components: `∑ᵢ ∑ⱼ eta^i eta^j C i j`. -/
def bidegreeNoise {m n : ℕ} (eta : ℝ)
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ) : Ω × Ξ → ℝ :=
  fun p => ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    eta ^ (i : ℕ) * eta ^ (j : ℕ) * C i j p.1 p.2

/-- The degree components in the second coordinate at a fixed first coordinate `x`, after noise
has been applied in the first coordinate: `j ↦ ∑ᵢ eta^i C i j x`. -/
def yFiber {m n : ℕ} (eta : ℝ)
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ) (x : Ω) :
    Fin (n + 1) → Ξ → ℝ :=
  fun j y => ∑ i : Fin (m + 1), eta ^ (i : ℕ) * C i j x y

/-- The degree components in the first coordinate at a fixed second coordinate `y`:
`i ↦ (x ↦ ∑ⱼ C i j x y)`. -/
def xFiber {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ) (y : Ξ) :
    Fin (m + 1) → Ω → ℝ :=
  fun i x => ∑ j : Fin (n + 1), C i j x y

omit [Fintype Ω] in
lemma bidegreeNoise_eq_yFiber {m n : ℕ} (eta : ℝ)
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ)
    (x : Ω) (y : Ξ) :
    bidegreeNoise eta C (x, y) = degreeNoise eta (yFiber eta C x) y := by
  unfold bidegreeNoise degreeNoise yFiber
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

omit [Fintype Ω] in
lemma degreeSum_yFiber_eq_xFiber_noise {m n : ℕ} (eta : ℝ)
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ)
    (x : Ω) (y : Ξ) :
    degreeSum (yFiber eta C x) y = degreeNoise eta (xFiber C y) x := by
  unfold degreeSum degreeNoise yFiber xFiber
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

omit [Fintype Ω] in
lemma degreeSum_xFiber_eq_bidegreeSum {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ)
    (x : Ω) (y : Ξ) :
    degreeSum (xFiber C y) x = bidegreeSum C (x, y) := by
  rfl

omit [Fintype Ω] in
lemma degreeNoise_inv_degreeSum {d : ℕ} {eta : ℝ}
    (heta : eta ≠ 0) (C : Fin (d + 1) → Ω → ℝ) :
    degreeNoise eta (fun i => eta⁻¹ ^ (i : ℕ) • C i) = degreeSum C := by
  funext ω
  unfold degreeNoise degreeSum
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    eta ^ (i : ℕ) * (eta⁻¹ ^ (i : ℕ) * C i ω) =
        (eta ^ (i : ℕ) * eta⁻¹ ^ (i : ℕ)) * C i ω := by ring
    _ = C i ω := by
      rw [← mul_pow, mul_inv_cancel₀ heta, one_pow, one_mul]

/-- The inverse-noise degree sum has at most `eta^(-2d)` times the original energy. -/
lemma degreeSum_inv_energy_le {d : ℕ} {eta : ℝ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (P : FiniteProbabilityMass Ω) (C : Fin (d + 1) → Ω → ℝ)
    (horth : ∀ i j : Fin (d + 1), i ≠ j →
      P.avg (fun ω => C i ω * C j ω) = 0) :
    (l2Norm P (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i))) ^ (2 : ℕ) ≤
      ((eta⁻¹) ^ d * l2Norm P (degreeSum C)) ^ (2 : ℕ) := by
  have hinv0 : 0 ≤ eta⁻¹ := le_of_lt (inv_pos.mpr heta0)
  have hinv1 : 1 ≤ eta⁻¹ := (one_le_inv₀ heta0).2 heta1
  have horth' : ∀ i j : Fin (d + 1), i ≠ j →
      P.avg (fun ω =>
        (eta⁻¹ ^ (i : ℕ) * C i ω) *
          (eta⁻¹ ^ (j : ℕ) * C j ω)) = 0 := by
    intro i j hij
    rw [show (fun ω =>
        (eta⁻¹ ^ (i : ℕ) * C i ω) *
          (eta⁻¹ ^ (j : ℕ) * C j ω)) =
        (fun ω => (eta⁻¹ ^ (i : ℕ) * eta⁻¹ ^ (j : ℕ)) *
          (C i ω * C j ω)) by
            funext ω; ring]
    rw [avg_const_mul, horth i j hij]
    ring
  have henergy_sum := secondMoment_sum_orthogonal P
    (fun i : Fin (d + 1) => fun ω => eta⁻¹ ^ (i : ℕ) * C i ω) horth'
  have henergy_orig := secondMoment_sum_orthogonal P C horth
  have hscaled :
      ∑ i : Fin (d + 1), P.secondMoment
        (fun ω => eta⁻¹ ^ (i : ℕ) * C i ω) =
        ∑ i : Fin (d + 1), (eta⁻¹ ^ (i : ℕ)) ^ (2 : ℕ) *
          P.secondMoment (C i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact secondMoment_smul P (eta⁻¹ ^ (i : ℕ)) (C i)
  have hcoeff : ∀ i : Fin (d + 1),
      (eta⁻¹ ^ (i : ℕ)) ^ (2 : ℕ) ≤ (eta⁻¹ ^ d) ^ (2 : ℕ) := by
    intro i
    exact pow_le_pow_left₀ (pow_nonneg hinv0 _)
      (pow_le_pow_right₀ hinv1 (Fin.is_le i)) 2
  have hsum_bound :
      (∑ i : Fin (d + 1), (eta⁻¹ ^ (i : ℕ)) ^ (2 : ℕ) *
          P.secondMoment (C i)) ≤
        (eta⁻¹ ^ d) ^ (2 : ℕ) *
          ∑ i : Fin (d + 1), P.secondMoment (C i) := by
    calc
      (∑ i : Fin (d + 1), (eta⁻¹ ^ (i : ℕ)) ^ (2 : ℕ) *
          P.secondMoment (C i)) ≤
        ∑ i : Fin (d + 1), (eta⁻¹ ^ d) ^ (2 : ℕ) *
          P.secondMoment (C i) := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_right (hcoeff i)
              (P.secondMoment_nonneg (C i))
      _ = (eta⁻¹ ^ d) ^ (2 : ℕ) *
          ∑ i : Fin (d + 1), P.secondMoment (C i) := by
            rw [Finset.mul_sum]
  have henergy :
      P.secondMoment (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i)) ≤
        (eta⁻¹ ^ d) ^ (2 : ℕ) * P.secondMoment (degreeSum C) := by
    calc
      P.secondMoment (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i)) =
          ∑ i : Fin (d + 1), P.secondMoment
            (fun ω => eta⁻¹ ^ (i : ℕ) * C i ω) := henergy_sum
      _ = ∑ i : Fin (d + 1), (eta⁻¹ ^ (i : ℕ)) ^ (2 : ℕ) *
          P.secondMoment (C i) := hscaled
      _ ≤ (eta⁻¹ ^ d) ^ (2 : ℕ) *
          ∑ i : Fin (d + 1), P.secondMoment (C i) := hsum_bound
      _ = (eta⁻¹ ^ d) ^ (2 : ℕ) * P.secondMoment (degreeSum C) := by
          change (eta⁻¹ ^ d) ^ (2 : ℕ) *
              ∑ i : Fin (d + 1), P.secondMoment (C i) =
            (eta⁻¹ ^ d) ^ (2 : ℕ) *
              P.secondMoment (fun ω => ∑ i : Fin (d + 1), C i ω)
          exact congrArg (fun z => (eta⁻¹ ^ d) ^ (2 : ℕ) * z)
            henergy_orig.symm
  have hleft :
      (l2Norm P (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i))) ^ (2 : ℕ) =
        P.secondMoment (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i)) := by
    unfold l2Norm
    exact Real.sq_sqrt (P.secondMoment_nonneg _)
  have hright :
      ((eta⁻¹) ^ d * l2Norm P (degreeSum C)) ^ (2 : ℕ) =
        (eta⁻¹ ^ d) ^ (2 : ℕ) * P.secondMoment (degreeSum C) := by
    rw [mul_pow]
    unfold l2Norm
    rw [Real.sq_sqrt (P.secondMoment_nonneg _)]
  rw [hleft, hright]
  exact henergy

/--
Finite orthogonal-degree form of MOO's degree-`d` hypercontractivity bound: if
`FiniteDegreeHypercontractive P q eta` holds with `0 < eta ≤ 1` and the components `C` are
pairwise orthogonal, then `‖∑ₖ C k‖_q ≤ eta^(-d) ‖∑ₖ C k‖_2`.
The proof follows the paper: invert the noise, apply the hypothesis, and bound the energy using
orthogonality. See `FiniteDegreeHypercontractive` for the strength of the hypothesis.
-/
theorem prop_hypercon_finite {d : ℕ} {q eta : ℝ}
    (P : FiniteProbabilityMass Ω) (C : Fin (d + 1) → Ω → ℝ)
    (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hHC : FiniteDegreeHypercontractive (d := d) P q eta)
    (horth : ∀ i j : Fin (d + 1), i ≠ j →
      P.avg (fun ω => C i ω * C j ω) = 0) :
    lpNormReal P q (degreeSum C) ≤
      (eta⁻¹) ^ d * l2Norm P (degreeSum C) := by
  have hinv : eta ≠ 0 := ne_of_gt heta0
  have hnoise := degreeNoise_inv_degreeSum hinv C
  have hhc := hHC (fun i => eta⁻¹ ^ (i : ℕ) • C i)
  rw [hnoise] at hhc
  have henergy := degreeSum_inv_energy_le heta0 heta1 P C horth
  have hbound :
      l2Norm P (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i)) ≤
        eta⁻¹ ^ d * l2Norm P (degreeSum C) := by
    have hR0 : 0 ≤ eta⁻¹ ^ d * l2Norm P (degreeSum C) :=
      mul_nonneg (pow_nonneg (le_of_lt (inv_pos.mpr heta0)) _) (l2Norm_nonneg _ _)
    have hsq :
        (l2Norm P (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i))) ^ (2 : ℕ) ≤
          (eta⁻¹ ^ d * l2Norm P (degreeSum C)) ^ (2 : ℕ) := by
      simpa using henergy
    calc
      l2Norm P (degreeSum (fun i => eta⁻¹ ^ (i : ℕ) • C i)) ≤
          Real.sqrt ((eta⁻¹ ^ d * l2Norm P (degreeSum C)) ^ (2 : ℕ)) :=
        Real.le_sqrt_of_sq_le hsq
      _ = eta⁻¹ ^ d * l2Norm P (degreeSum C) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hR0]
  exact hhc.trans hbound

/--
The finite tensorization form of MOO's proposition that the union of two independent
`(p,q,eta)`-hypercontractive sequences of ensembles is `(p,q,eta)`-hypercontractive. The two
fiber hypotheses are the estimates for the two coordinates; the proof is the paper's `Y`-fiber
estimate, mixed Minkowski step, and `X`-fiber estimate.
-/
theorem prop_join_hypercon_finite
    {Ξ : Type*} [Fintype Ξ]
    {m n : ℕ} {p q eta : ℝ}
    (P : FiniteProbabilityMass Ω) (Q : FiniteProbabilityMass Ξ)
    (C : Fin (m + 1) → Fin (n + 1) → Ω → Ξ → ℝ)
    (hp : 1 ≤ p) (hpq : p ≤ q)
    (hY : ∀ x : Ω,
      lpNormReal Q q (degreeNoise eta (yFiber eta C x)) ≤
        lpNormReal Q p (degreeSum (yFiber eta C x)))
    (hX : ∀ y : Ξ,
      lpNormReal P q (degreeNoise eta (xFiber C y)) ≤
        lpNormReal P p (degreeSum (xFiber C y))) :
    lpNormReal (P.prod Q) q (bidegreeNoise eta C) ≤
      lpNormReal (P.prod Q) p (bidegreeSum C) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hnoiseFiber :
      (fun x : Ω => lpNormReal Q q
        (fun y : Ξ => bidegreeNoise eta C (x, y))) =
      (fun x : Ω => lpNormReal Q q
        (fun y : Ξ => degreeNoise eta (yFiber eta C x) y)) := by
    funext x
    apply congrArg (lpNormReal Q q)
    funext y
    exact bidegreeNoise_eq_yFiber eta C x y
  have hYmono :
      lpNormReal P q (fun x => lpNormReal Q q
        (fun y => degreeNoise eta (yFiber eta C x) y)) ≤
      lpNormReal P q (fun x => lpNormReal Q p
        (fun y => degreeSum (yFiber eta C x) y)) := by
    apply lpNormReal_mono_of_nonneg P hq0
    · intro x
      exact lpNormReal_nonneg Q q _
    · intro x
      exact lpNormReal_nonneg Q p _
    · intro x
      exact hY x
  have hsumFiber :
      (fun y : Ξ => lpNormReal P q
        (fun x : Ω => degreeSum (yFiber eta C x) y)) =
      (fun y : Ξ => lpNormReal P q
        (fun x : Ω => degreeNoise eta (xFiber C y) x)) := by
    funext y
    apply congrArg (lpNormReal P q)
    funext x
    exact degreeSum_yFiber_eq_xFiber_noise eta C x y
  have hXmono :
      lpNormReal Q p (fun y => lpNormReal P q
        (fun x => degreeNoise eta (xFiber C y) x)) ≤
      lpNormReal Q p (fun y => lpNormReal P p
        (fun x => degreeSum (xFiber C y) x)) := by
    apply lpNormReal_mono_of_nonneg Q hp0
    · intro y
      exact lpNormReal_nonneg P q _
    · intro y
      exact lpNormReal_nonneg P p _
    · intro y
      exact hX y
  have hfinal :
      lpNormReal (P.prod Q) p (bidegreeSum C) =
        lpNormReal Q p (fun y => lpNormReal P p
          (fun x => degreeSum (xFiber C y) x)) := by
    calc
      lpNormReal (P.prod Q) p (bidegreeSum C) =
          lpNormReal Q p (fun y => lpNormReal P p
            (fun x => bidegreeSum C (x, y))) := by
        exact lpNormReal_prod_eq_iterated_swap P Q hp0
          (fun x y => bidegreeSum C (x, y))
      _ = lpNormReal Q p (fun y => lpNormReal P p
          (fun x => degreeSum (xFiber C y) x)) := by
        apply congrArg (lpNormReal Q p)
        funext y
        apply congrArg (lpNormReal P p)
        funext x
        exact (degreeSum_xFiber_eq_bidegreeSum C x y).symm
  calc
    lpNormReal (P.prod Q) q (bidegreeNoise eta C) =
        lpNormReal P q (fun x => lpNormReal Q q
          (fun y => bidegreeNoise eta C (x, y))) := by
      exact lpNormReal_prod_eq_iterated P Q hq0
        (fun x y => bidegreeNoise eta C (x, y))
    _ = lpNormReal P q (fun x => lpNormReal Q q
        (fun y => degreeNoise eta (yFiber eta C x) y)) :=
      congrArg (lpNormReal P q) hnoiseFiber
    _ ≤ lpNormReal P q (fun x => lpNormReal Q p
        (fun y => degreeSum (yFiber eta C x) y)) := hYmono
    _ ≤ lpNormReal Q p (fun y => lpNormReal P q
        (fun x => degreeSum (yFiber eta C x) y)) :=
      lpNormReal_prod_mixed_minkowski P Q hp hpq
        (fun x y => degreeSum (yFiber eta C x) y)
    _ = lpNormReal Q p (fun y => lpNormReal P q
        (fun x => degreeNoise eta (xFiber C y) x)) :=
      congrArg (lpNormReal Q p) hsumFiber
    _ ≤ lpNormReal Q p (fun y => lpNormReal P p
        (fun x => degreeSum (xFiber C y) x)) := hXmono
    _ = lpNormReal (P.prod Q) p (bidegreeSum C) := hfinal.symm

end
end
end Invariance.MOO
