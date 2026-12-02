import Grassmann.Affine.PrimeField.Newton

/-!
# Newton expansion in the first coordinate

The one-variable step of the representation of functions on `(ZMod p)^(n+1)` of bounded
finite-difference degree by polynomials. With `Δ` the forward difference in the first coordinate,
the `k`th coefficient `firstCoordDiffCoeff p n k f y = (Δᵏ f)(0, y)` gives the Gregory–Newton
expansion `f (a, y) = ∑_{k < p} N_k(a) · (Δᵏ f)(0, y)` with the Newton basis `N_k`
(`firstCoord_newton_sum_fullRange`). If `f` has degree `≤ d`, the `k`th coefficient has degree
`≤ d - k` in the remaining variables (`degreeLE_firstCoordDiffCoeff_of_degreeLE`) and vanishes for
`k > d` (`firstCoordDiffCoeff_eq_zero_of_degreeLE_lt`).
-/

namespace Grassmann.Affine

open scoped BigOperators
open fwdDiff

noncomputable section

namespace FiniteDifference

variable {A R V K : Type*} {n d k : ℕ}

/-- The `k`-fold additive derivative `x ↦ Δ_h^k f x` in the fixed direction `h`, where
`Δ_h f x = f (x + h) - f x`. -/
def iterAdditiveDerivative [Add V] [Sub K]
    (h : V) : ℕ → (V → K) → (V → K)
  | 0, f => f
  | k + 1, f => additiveDerivative (iterAdditiveDerivative h k f) h

/--
For `k ≤ d`, the `k`-fold additive derivative in a fixed direction of a function of
finite-difference degree `≤ d` has degree `≤ d - k`.
-/
theorem degreeLE_iterAdditiveDerivative_of_degreeLE
    [AddCommMonoid V] [Ring K]
    {f : V → K} (h : V) {d k : ℕ}
    (hk : k ≤ d) (hdeg : DegreeLE d f) :
    DegreeLE (d - k) (iterAdditiveDerivative h k f) := by
  induction k generalizing d f with
  | zero =>
      simpa [iterAdditiveDerivative] using hdeg
  | succ k ih =>
      cases d with
      | zero =>
          exact False.elim (Nat.not_succ_le_zero k hk)
      | succ d =>
          have hk' : k ≤ d := Nat.succ_le_succ_iff.mp hk
          have hiter :
              DegreeLE ((d - k) + 1) (iterAdditiveDerivative h k f) := by
            have hk_succ : k ≤ d + 1 := hk'.trans (Nat.le_succ d)
            have hiter' := ih (d := d + 1) (f := f) hk_succ hdeg
            have hnat : (d + 1) - k = (d - k) + 1 := Nat.succ_sub hk'
            simpa [hnat] using hiter'
          have hder :=
            degreeLE_additiveDerivative_of_degreeLE_succ (d := d - k) h hiter
          simpa [iterAdditiveDerivative, Nat.succ_sub_succ_eq_sub] using hder

/-- The cube vertex at a point with first coordinate `0`, spanned by directions with first
coordinate `0`, is the tail cube vertex with `0` prepended. -/
theorem cubePoint_finCons_zero_tail
    [AddCommMonoid A]
    (x : Fin n → A) (dirs : Fin (d + 1) → (Fin n → A))
    (bits : Fin (d + 1) → Bool) :
    cubePoint (Fin.cons (α := fun _ : Fin (n + 1) => A) 0 x)
        (fun j : Fin (d + 1) =>
          Fin.cons (α := fun _ : Fin (n + 1) => A) 0 (dirs j)) bits =
      Fin.cons (α := fun _ : Fin (n + 1) => A) 0
        (cubePoint (V := Fin n → A) x dirs bits) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [cubePoint, Pi.add_apply, Fin.cons_zero, zero_add]
    rw [Fintype.sum_apply]
    apply Finset.sum_eq_zero
    intro c _hc
    by_cases hb : bits c = true
    · simp only [hb, ↓reduceIte, Fin.cons_zero]
    · have hbc : bits c = false := by
        cases hbits : bits c <;> simp [hbits] at hb ⊢
      simp [hbc]
  · intro i
    simp only [cubePoint, Pi.add_apply, Fin.cons_succ]
    congr 1
    rw [Fintype.sum_apply, Fintype.sum_apply]
    apply Finset.sum_congr rfl
    intro c _hc
    by_cases hb : bits c = true
    · simp only [hb, ↓reduceIte, Fin.cons_succ]
    · have hbc : bits c = false := by
        cases hbits : bits c <;> simp [hbits] at hb ⊢
      simp [hbc]

/--
Restricting a function of finite-difference degree `≤ d` on `Fin (n+1)` variables to the
hyperplane where the first coordinate is zero gives a function of degree `≤ d` in the remaining
`n` variables.
-/
theorem degreeLE_finSucc_tail_zero_of_degreeLE
    [AddCommMonoid A] [Ring R]
    {g : (Fin (n + 1) → A) → R} (hg : DegreeLE d g) :
    DegreeLE d (fun y : Fin n → A => g (Fin.cons 0 y)) := by
  intro x dirs
  have h := hg (Fin.cons 0 x)
    (fun j : Fin (d + 1) => Fin.cons 0 (dirs j))
  have hsum :
      alternatingCubeSum (fun y : Fin n → A => g (Fin.cons 0 y)) x dirs =
        alternatingCubeSum g (Fin.cons 0 x)
          (fun j : Fin (d + 1) => Fin.cons 0 (dirs j)) := by
    unfold alternatingCubeSum
    apply Finset.sum_congr rfl
    intro bits _hbits
    congr 1
    rw [cubePoint_finCons_zero_tail]
  rw [hsum]
  exact h

/-- The first standard basis vector of `Fin (n+1) → ZMod p`. -/
def firstCoordDirection (p n : ℕ) : Fin (n + 1) → ZMod p :=
  Fin.cons 1 (fun _ : Fin n => 0)

/-- The point `(0, y)` of the hyperplane where the first coordinate is zero. -/
def tailZeroPoint (p n : ℕ) (y : Fin n → ZMod p) : Fin (n + 1) → ZMod p :=
  Fin.cons 0 y

/--
The `k`th Newton coefficient in the first coordinate, as a function of the remaining variables:
`y ↦ (Δᵏ f)(0, y)`, with `Δ` the forward difference in the first coordinate.
-/
def firstCoordDiffCoeff (p n k : ℕ)
    (f : (Fin (n + 1) → ZMod p) → ZMod p) : (Fin n → ZMod p) → ZMod p :=
  fun y => iterAdditiveDerivative (firstCoordDirection p n) k f (tailZeroPoint p n y)

/--
For `k ≤ d`, the `k`th first-coordinate Newton coefficient of a function of finite-difference
degree `≤ d` has degree at most `d - k` in the remaining variables.
-/
theorem degreeLE_firstCoordDiffCoeff_of_degreeLE
    {p n d k : ℕ}
    {f : (Fin (n + 1) → ZMod p) → ZMod p}
    (hk : k ≤ d) (hdeg : DegreeLE d f) :
    DegreeLE (d - k) (firstCoordDiffCoeff p n k f) := by
  unfold firstCoordDiffCoeff
  exact degreeLE_finSucc_tail_zero_of_degreeLE
    (degreeLE_iterAdditiveDerivative_of_degreeLE
      (h := firstCoordDirection p n) hk hdeg)

/-- The recursive iterated additive derivative agrees with `fwdDiff` iteration. -/
theorem iterAdditiveDerivative_eq_fwdDiff_iter
    [AddCommMonoid V] [AddCommGroup K]
    (h : V) (k : ℕ) (f : V → K) :
    iterAdditiveDerivative h k f = (fwdDiff h)^[k] f := by
  induction k generalizing f with
  | zero =>
      rfl
  | succ k ih =>
      change additiveDerivative (iterAdditiveDerivative h k f) h =
        (fwdDiff h)^[k + 1] f
      rw [ih]
      rw [Function.iterate_succ_apply']
      rfl

/--
Moving `a.val` steps in the first-coordinate direction from the zero tail
point gives the point with first coordinate `a`.
-/
theorem tailZeroPoint_add_nsmul_firstCoordDirection
    (p n : ℕ) [Fact p.Prime] (a : ZMod p) (y : Fin n → ZMod p) :
    tailZeroPoint p n y + a.val • firstCoordDirection p n =
      Fin.cons a y := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  ext i
  refine Fin.cases ?_ ?_ i
  · change (0 : ZMod p) + a.val • (1 : ZMod p) = a
    rw [zero_add]
    simp
  · intro i
    simp [tailZeroPoint, firstCoordDirection]

/--
Gregory–Newton expansion in the first coordinate:
`f (a, y) = ∑_{k ≤ a.val} (a.val choose k) · firstCoordDiffCoeff p n k f y`.
-/
theorem firstCoord_newton_sum
    {p n : ℕ} [Fact p.Prime]
    (f : (Fin (n + 1) → ZMod p) → ZMod p)
    (a : ZMod p) (y : Fin n → ZMod p) :
    f (Fin.cons a y) =
      ∑ k ∈ Finset.range (a.val + 1),
        (a.val.choose k : ZMod p) * firstCoordDiffCoeff p n k f y := by
  have hformula := shift_eq_sum_fwdDiff_iter
    (h := firstCoordDirection p n) f a.val (tailZeroPoint p n y)
  rw [tailZeroPoint_add_nsmul_firstCoordDirection] at hformula
  rw [hformula]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [firstCoordDiffCoeff, iterAdditiveDerivative_eq_fwdDiff_iter]
  simp [nsmul_eq_mul]

/--
The first-coordinate Newton expansion with the sum over all `k < p` and the Newton basis
polynomial in place of the binomial coefficient. The extra terms `a.val < k < p` vanish because
the basis polynomial evaluates to `a.val.choose k = 0`.
-/
theorem firstCoord_newton_sum_fullRange
    {p n : ℕ} [Fact p.Prime]
    (f : (Fin (n + 1) → ZMod p) → ZMod p)
    (a : ZMod p) (y : Fin n → ZMod p) :
    f (Fin.cons a y) =
      ∑ k ∈ Finset.range p,
        Polynomial.eval a (zmodNewtonBasis p k) *
          firstCoordDiffCoeff p n k f y := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hval_lt : a.val < p := ZMod.val_lt a
  have hsub : Finset.range (a.val + 1) ⊆ Finset.range p := by
    intro k hk
    exact Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_iff.mpr hval_lt))
  calc
    f (Fin.cons a y) =
        ∑ k ∈ Finset.range (a.val + 1),
          (a.val.choose k : ZMod p) * firstCoordDiffCoeff p n k f y := by
        exact firstCoord_newton_sum f a y
    _ =
        ∑ k ∈ Finset.range (a.val + 1),
          Polynomial.eval a (zmodNewtonBasis p k) *
            firstCoordDiffCoeff p n k f y := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkltp : k < p :=
          (Finset.mem_range.mp hk).trans_le (Nat.succ_le_iff.mpr hval_lt)
        rw [zmodNewtonBasis_eval (p := p) (k := k) hkltp a]
    _ =
        ∑ k ∈ Finset.range p,
          Polynomial.eval a (zmodNewtonBasis p k) *
            firstCoordDiffCoeff p n k f y := by
        apply Finset.sum_subset hsub
        intro k hkp hnot
        have hkgt : a.val < k := Nat.lt_of_succ_le
          (Nat.le_of_not_gt (fun hklt => hnot (Finset.mem_range.mpr hklt)))
        have hkltp : k < p := Finset.mem_range.mp hkp
        rw [zmodNewtonBasis_eval (p := p) (k := k) hkltp a]
        simp [Nat.choose_eq_zero_of_lt hkgt]

/--
For a function of finite-difference degree `≤ d`, every `k`-fold derivative in a fixed direction
with `d < k` is zero.
-/
theorem iterAdditiveDerivative_eq_zero_of_degreeLE_lt
    [AddCommMonoid V] [Ring K]
    {f : V → K} (h : V) {d k : ℕ}
    (hdeg : DegreeLE d f) (hk : d < k) :
    iterAdditiveDerivative h k f = 0 := by
  have hzero_succ : iterAdditiveDerivative h (d + 1) f = 0 := by
    rw [iterAdditiveDerivative_eq_fwdDiff_iter]
    funext x
    have hcube := hdeg x (fun _ : Fin (d + 1) => h)
    rwa [alternatingCubeSum_const_dirs_eq_fwdDiff_iter] at hcube
  have hzero_ge :
      ∀ t : ℕ, iterAdditiveDerivative h (d + 1 + t) f = 0 := by
    intro t
    induction t with
    | zero =>
        simpa using hzero_succ
    | succ t ih =>
        rw [Nat.add_succ, iterAdditiveDerivative]
        rw [ih]
        funext x
        simp [additiveDerivative]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.mpr hk)
  rw [ht]
  exact hzero_ge t

/-- For `d < k`, the `k`th first-coordinate Newton coefficient of a function of
finite-difference degree `≤ d` is zero. -/
theorem firstCoordDiffCoeff_eq_zero_of_degreeLE_lt
    {p n d k : ℕ}
    {f : (Fin (n + 1) → ZMod p) → ZMod p}
    (hdeg : DegreeLE d f) (hk : d < k) :
    firstCoordDiffCoeff p n k f = 0 := by
  unfold firstCoordDiffCoeff
  rw [iterAdditiveDerivative_eq_zero_of_degreeLE_lt
    (h := firstCoordDirection p n) hdeg hk]
  rfl

end FiniteDifference

end

end Grassmann.Affine
