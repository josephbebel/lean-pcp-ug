import Mathlib

/-!
# The Margulis–Gabber–Galil spectral bound via the discrete Fourier transform

This file formalizes the elementary Fourier-analytic proof (Jimbo–Maruoka) that the 8-regular
Margulis–Gabber–Galil (MGG) graph on `V_m = (ZMod m) × (ZMod m)` has normalized
second-eigenvalue bound `5·√2/8`. The labels (2.1)–(2.12) in the docstrings below number the
steps of this argument; the labels (4.1)–(4.3) refer to the steps of the `ZMod 5`-lift argument in
`PCP.DinurReingold.MGG.Lift`, which uses the phased operators at the end of this file.

## The construction

Four affine permutations of `V_m` and their inverses:
```
H0(x,y) = (x+2y, y)      H0⁻¹(x,y) = (x-2y, y)
H1(x,y) = (x+2y+1, y)    H1⁻¹(x,y) = (x-2y-1, y)
V0(x,y) = (x, y+2x)      V0⁻¹(x,y) = (x, y-2x)
V1(x,y) = (x, y+2x+1)    V1⁻¹(x,y) = (x, y-2x-1)
```
`Q = H0 + H1 + V0 + V1` is the "positive half" of the adjacency operator; the full
adjacency operator is `A = Q + Q*`.

## The proof

With `ω = exp(2πi/m)` (`ZMod.stdAddChar`) and
`f̂(u,v) = ∑_{x,y} f(x,y) ω^(-ux-vy)` (`mggDFT`):

* `mggDFT_shearX` / `mggDFT_shearY` — the two shear identities (2.1)–(2.2);
* `mggDFT_Qop` — the transform of `Q` (2.3):
  `Q̂f(u,v) = (1+ω^u) f̂(u, v-2u) + (1+ω^v) f̂(u-2v, v)`;
* `abs_one_add_ch` — `|1+ω^a| = 2|cos(πa/m)|` (2.4);
* `mggPlancherel` — Parseval/Plancherel for `mggDFT`;
* `fourierSide_bound` — the Fourier-side estimate (2.5), derived from the weighted
  AM–GM (2.6)–(2.9) and the two-variable trigonometric bound (2.10);
* `mggC_le` — **(2.10)**: the sharp two-variable case
  inequality `C(z) ≤ 5√2/2`, proved in §4.1–§4.7 below;
* `abs_inn_Qop_le` — `|⟨f,Qf⟩| ≤ (5√2/2)‖f‖²` (2.11) for mean-zero `f`;
* `abs_inn_Aop_le` — `|⟨f,Af⟩| ≤ 5√2 ‖f‖²`, i.e. the normalized bound `5√2/8` (2.12).

The overall shape (discrete Fourier
transform → character orthogonality → Parseval → coefficient bound) mirrors
`Expanders.ZigZag.Base.AffinePlane`, which carries out the analogous argument for the
Reingold–Vadhan–Wigderson affine-plane graph over a finite field.

The loop-free `ZMod 5`-lift of this graph is in `PCP.DinurReingold.MGG.Lift`.
-/

open scoped BigOperators ComplexConjugate
open Finset Complex

namespace PCP.DinurReingold
section
namespace MGG

noncomputable section

variable {m : ℕ} [NeZero m]

/-! ## §0. The vertex set and the standard additive character -/

/-- The MGG vertex set `V_m = (ZMod m)²`. -/
abbrev Vtx (m : ℕ) : Type := ZMod m × ZMod m

/-- `ch a = ω^a` where `ω = exp(2πi/m)`: the standard additive character of `ZMod m`. -/
def ch (a : ZMod m) : ℂ := ZMod.stdAddChar a

@[simp] lemma ch_zero : ch (0 : ZMod m) = 1 := AddChar.map_zero_eq_one _

lemma ch_add (a b : ZMod m) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _

lemma ch_apply (a : ZMod m) : ch a = Complex.exp (2 * Real.pi * Complex.I * a.val / m) := by
  rw [ch, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

@[simp] lemma abs_ch (a : ZMod m) : ‖ch (m := m) a‖ = 1 := by
  rw [ch, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma ch_ne_zero (a : ZMod m) : ch (m := m) a ≠ 0 := by
  intro h; have := abs_ch (m := m) a; rw [h] at this; simp at this

lemma ch_mul_ch_neg (a : ZMod m) : ch (m := m) a * ch (-a) = 1 := by
  rw [← ch_add]; simp

lemma ch_neg (a : ZMod m) : ch (-a) = conj (ch (m := m) a) := by
  have h1 : ch (m := m) (-a) * ch a = 1 := by rw [← ch_add]; simp
  have h2 : conj (ch (m := m) a) * ch a = 1 := by
    rw [Complex.conj_mul', abs_ch]; norm_num
  exact mul_right_cancel₀ (ch_ne_zero a) (h1.trans h2.symm)

/-! ## §0.1 Character orthogonality on `ZMod m` and on `V_m` -/

/-- One-dimensional character orthogonality: `∑_x ω^(a·x) = m` if `a = 0`, else `0`. -/
lemma sum_ch_mul (a : ZMod m) :
    (∑ x : ZMod m, ch (x * a)) = if a = 0 then (m : ℂ) else 0 := by
  classical
  have := AddChar.sum_mulShift (R := ZMod m) (R' := ℂ) a (ZMod.isPrimitive_stdAddChar m)
  simpa [ch, ZMod.card] using this

/-- Two-dimensional character orthogonality: `∑_{z ∈ V_m} ω^(z₁w₁+z₂w₂) = m²` if
`w₁ = w₂ = 0`, else `0`.  This is the relation underlying Parseval for `mggDFT`. -/
lemma sum_ch_pair (w1 w2 : ZMod m) :
    (∑ z : Vtx m, ch (z.1 * w1 + z.2 * w2)) = if w1 = 0 ∧ w2 = 0 then (m : ℂ) ^ 2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ z1 z2 : ZMod m, ch (z1 * w1 + z2 * w2) = ch (z1 * w1) * ch (z2 * w2) :=
    fun z1 z2 => ch_add _ _
  simp only [hsplit]
  rw [← Finset.sum_mul_sum, sum_ch_mul w1, sum_ch_mul w2]
  by_cases h1 : w1 = 0 <;> by_cases h2 : w2 = 0 <;> simp [h1, h2, sq]

/-- The form of orthogonality used in Plancherel: the `z`-sum of `ω^(z·(x−y))`. -/
lemma sum_ch_diff (x y : Vtx m) :
    (∑ z : Vtx m, ch (z.1 * (x.1 - y.1) + z.2 * (x.2 - y.2)))
      = if x = y then (m : ℂ) ^ 2 else 0 := by
  classical
  rw [sum_ch_pair (x.1 - y.1) (x.2 - y.2)]
  congr 1
  simp [Prod.ext_iff, sub_eq_zero]

/-! ## §1. The discrete Fourier transform on `V_m` -/

/-- The discrete Fourier transform on `V_m`:
`f̂(u,v) = ∑_{x,y} f(x,y) ω^(-(ux+vy))`. -/
def mggDFT (f : Vtx m → ℂ) (z : Vtx m) : ℂ :=
  ∑ x : Vtx m, f x * ch (-(z.1 * x.1 + z.2 * x.2))

/-- The (unnormalized) Hermitian inner product `⟨f,g⟩ = ∑_x conj(f x)·g x`. -/
def inn (f g : Vtx m → ℂ) : ℂ := ∑ x : Vtx m, conj (f x) * g x

/-- `‖f‖² = ∑_x |f x|²` (unnormalized). -/
def nrm2 (f : Vtx m → ℂ) : ℝ := ∑ x : Vtx m, ‖f x‖ ^ 2

lemma nrm2_nonneg (f : Vtx m → ℂ) : 0 ≤ nrm2 f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Plancherel** for `mggDFT`: `∑_z conj(f̂ z)·ĝ z = m² · ⟨f,g⟩`. -/
lemma mggPlancherel (f g : Vtx m → ℂ) :
    (∑ z : Vtx m, conj (mggDFT f z) * mggDFT g z) = (m : ℂ) ^ 2 * inn f g := by
  classical
  have hconj : ∀ z : Vtx m, conj (mggDFT f z)
      = ∑ x : Vtx m, conj (f x) * ch (z.1 * x.1 + z.2 * x.2) := by
    intro z
    rw [mggDFT, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ← ch_neg, neg_neg]
  -- expand into a triple sum
  have step1 : (∑ z : Vtx m, conj (mggDFT f z) * mggDFT g z)
      = ∑ z : Vtx m, ∑ x : Vtx m, ∑ y : Vtx m,
          conj (f x) * g y * ch (z.1 * (x.1 - y.1) + z.2 * (x.2 - y.2)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hconj z, mggDFT, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hch : ch (m := m) (z.1 * x.1 + z.2 * x.2) * ch (-(z.1 * y.1 + z.2 * y.2))
        = ch (z.1 * (x.1 - y.1) + z.2 * (x.2 - y.2)) := by
      rw [← ch_add]; congr 1; ring
    rw [← hch]; ring
  -- swap the sums so that the `z`-sum is innermost, then apply orthogonality
  have step2 : ∀ x : Vtx m,
      (∑ z : Vtx m, ∑ y : Vtx m,
        conj (f x) * g y * ch (z.1 * (x.1 - y.1) + z.2 * (x.2 - y.2)))
        = (m : ℂ) ^ 2 * (conj (f x) * g x) := by
    intro x
    rw [Finset.sum_comm]
    have hy : ∀ y : Vtx m,
        (∑ z : Vtx m, conj (f x) * g y * ch (z.1 * (x.1 - y.1) + z.2 * (x.2 - y.2)))
          = if x = y then (m : ℂ) ^ 2 * (conj (f x) * g y) else 0 := by
      intro y
      rw [← Finset.mul_sum, sum_ch_diff]
      by_cases h : x = y <;> simp [h, mul_comm]
    simp only [hy]
    rw [Finset.sum_ite_eq Finset.univ x]
    simp
  rw [step1, Finset.sum_comm]
  simp only [step2]
  rw [inn, Finset.mul_sum]

/-- **Parseval**: `∑_z |f̂ z|² = m² ‖f‖²`. -/
lemma mggParseval (f : Vtx m → ℂ) :
    (∑ z : Vtx m, ‖mggDFT f z‖ ^ 2) = (m : ℝ) ^ 2 * nrm2 f := by
  have h := mggPlancherel f f
  have hL : (∑ z : Vtx m, conj (mggDFT f z) * mggDFT f z)
      = ((∑ z : Vtx m, ‖mggDFT f z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.conj_mul']
  have hR : inn (m := m) f f = ((nrm2 f : ℝ) : ℂ) := by
    rw [inn, nrm2]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.conj_mul']
  rw [hL, hR] at h
  exact_mod_cast h

/-! ## §2. The generators, the shear identities (2.1)–(2.2), and (2.3) -/

/-- The `x`-shear `(x,y) ↦ (x + c·y + d, y)` as a permutation of `V_m`. -/
def shearX (c d : ZMod m) : Vtx m ≃ Vtx m where
  toFun p := (p.1 + c * p.2 + d, p.2)
  invFun p := (p.1 - c * p.2 - d, p.2)
  left_inv p := by obtain ⟨x, y⟩ := p; simp; ring
  right_inv p := by obtain ⟨x, y⟩ := p; simp; ring

/-- The `y`-shear `(x,y) ↦ (x, y + c·x + d)` as a permutation of `V_m`. -/
def shearY (c d : ZMod m) : Vtx m ≃ Vtx m where
  toFun p := (p.1, p.2 + c * p.1 + d)
  invFun p := (p.1, p.2 - c * p.1 - d)
  left_inv p := by obtain ⟨x, y⟩ := p; simp; ring
  right_inv p := by obtain ⟨x, y⟩ := p; simp; ring

omit [NeZero m] in
@[simp] lemma shearX_apply (c d : ZMod m) (p : Vtx m) :
    shearX c d p = (p.1 + c * p.2 + d, p.2) := rfl

omit [NeZero m] in
@[simp] lemma shearY_apply (c d : ZMod m) (p : Vtx m) :
    shearY c d p = (p.1, p.2 + c * p.1 + d) := rfl

/-- **Shear identity (2.2)**: `(f(x+cy+d, y))^(u,v) = ω^{du} f̂(u, v−cu)`. -/
lemma mggDFT_shearX (f : Vtx m → ℂ) (c d : ZMod m) (z : Vtx m) :
    mggDFT (fun p => f (shearX c d p)) z = ch (d * z.1) * mggDFT f (z.1, z.2 - c * z.1) := by
  set g : Vtx m → ℂ := fun y => f y * ch (-(z.1 * y.1 + (z.2 - c * z.1) * y.2)) with hg
  have key : ∀ x : Vtx m,
      f (shearX c d x) * ch (-(z.1 * x.1 + z.2 * x.2)) = ch (d * z.1) * g (shearX c d x) := by
    intro x
    simp only [hg, shearX_apply]
    rw [show -(z.1 * (x.1 + c * x.2 + d) + (z.2 - c * z.1) * x.2)
          = -(d * z.1) + -(z.1 * x.1 + z.2 * x.2) by ring, ch_add]
    linear_combination (-(f (x.1 + c * x.2 + d, x.2) * ch (-(z.1 * x.1 + z.2 * x.2))))
      * ch_mul_ch_neg (m := m) (d * z.1)
  rw [mggDFT]
  simp only [key]
  rw [← Finset.mul_sum, Equiv.sum_comp (shearX (m := m) c d) g]
  rfl

/-- **Shear identity (2.1)**: `(f(x, y+cx+d))^(u,v) = ω^{dv} f̂(u−cv, v)`. -/
lemma mggDFT_shearY (f : Vtx m → ℂ) (c d : ZMod m) (z : Vtx m) :
    mggDFT (fun p => f (shearY c d p)) z = ch (d * z.2) * mggDFT f (z.1 - c * z.2, z.2) := by
  set g : Vtx m → ℂ := fun y => f y * ch (-((z.1 - c * z.2) * y.1 + z.2 * y.2)) with hg
  have key : ∀ x : Vtx m,
      f (shearY c d x) * ch (-(z.1 * x.1 + z.2 * x.2)) = ch (d * z.2) * g (shearY c d x) := by
    intro x
    simp only [hg, shearY_apply]
    rw [show -((z.1 - c * z.2) * x.1 + z.2 * (x.2 + c * x.1 + d))
          = -(d * z.2) + -(z.1 * x.1 + z.2 * x.2) by ring, ch_add]
    linear_combination (-(f (x.1, x.2 + c * x.1 + d) * ch (-(z.1 * x.1 + z.2 * x.2))))
      * ch_mul_ch_neg (m := m) (d * z.2)
  rw [mggDFT]
  simp only [key]
  rw [← Finset.mul_sum, Equiv.sum_comp (shearY (m := m) c d) g]
  rfl

/-- `H₀(x,y) = (x+2y, y)`. -/
def genH0 : Vtx m ≃ Vtx m := shearX 2 0

/-- `H₁(x,y) = (x+2y+1, y)`. -/
def genH1 : Vtx m ≃ Vtx m := shearX 2 1

/-- `V₀(x,y) = (x, y+2x)`. -/
def genV0 : Vtx m ≃ Vtx m := shearY 2 0

/-- `V₁(x,y) = (x, y+2x+1)`. -/
def genV1 : Vtx m ≃ Vtx m := shearY 2 1

/-- The "positive half" `Q = H₀ + H₁ + V₀ + V₁` of the MGG adjacency operator. -/
def Qop (f : Vtx m → ℂ) : Vtx m → ℂ :=
  fun x => f (genH0 x) + f (genH1 x) + f (genV0 x) + f (genV1 x)

/-- The "negative half" `Q* = H₀⁻¹ + H₁⁻¹ + V₀⁻¹ + V₁⁻¹`. -/
def Qstar (f : Vtx m → ℂ) : Vtx m → ℂ :=
  fun x => f (genH0.symm x) + f (genH1.symm x) + f (genV0.symm x) + f (genV1.symm x)

/-- The full MGG adjacency operator `A = Q + Q*`: the sum of `f` over the eight
labelled neighbours of `x`. -/
def Aop (f : Vtx m → ℂ) : Vtx m → ℂ := fun x => Qop f x + Qstar f x

lemma mggDFT_add (f g : Vtx m → ℂ) (z : Vtx m) :
    mggDFT (fun x => f x + g x) z = mggDFT f z + mggDFT g z := by
  rw [mggDFT, mggDFT, mggDFT, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **The transform of `Q` (2.3)**:
`Q̂f(u,v) = (1+ω^u)·f̂(u, v−2u) + (1+ω^v)·f̂(u−2v, v)`. -/
lemma mggDFT_Qop (f : Vtx m → ℂ) (z : Vtx m) :
    mggDFT (Qop f) z
      = (1 + ch z.1) * mggDFT f (z.1, z.2 - 2 * z.1)
        + (1 + ch z.2) * mggDFT f (z.1 - 2 * z.2, z.2) := by
  have h0 : mggDFT (fun p => f (genH0 p)) z = mggDFT f (z.1, z.2 - 2 * z.1) := by
    rw [genH0, mggDFT_shearX]; simp
  have h1 : mggDFT (fun p => f (genH1 p)) z = ch z.1 * mggDFT f (z.1, z.2 - 2 * z.1) := by
    rw [genH1, mggDFT_shearX]; simp
  have h2 : mggDFT (fun p => f (genV0 p)) z = mggDFT f (z.1 - 2 * z.2, z.2) := by
    rw [genV0, mggDFT_shearY]; simp
  have h3 : mggDFT (fun p => f (genV1 p)) z = ch z.2 * mggDFT f (z.1 - 2 * z.2, z.2) := by
    rw [genV1, mggDFT_shearY]; simp
  have hsplit : mggDFT (Qop f) z
      = mggDFT (fun p => f (genH0 p)) z + mggDFT (fun p => f (genH1 p)) z
        + mggDFT (fun p => f (genV0 p)) z + mggDFT (fun p => f (genV1 p)) z := by
    have e1 : (Qop f) = (fun x : Vtx m =>
        ((fun p => f (genH0 p)) x + (fun p => f (genH1 p)) x + (fun p => f (genV0 p)) x)
          + (fun p => f (genV1 p)) x) := rfl
    rw [e1, mggDFT_add, mggDFT_add, mggDFT_add]
  rw [hsplit, h0, h1, h2, h3]
  ring


/-! ## §3. The elementary identity (2.4): `|1 + ω^a| = 2|cos(π a/m)|` -/

/-- The trigonometric weight `τ(a) = |cos(π a / m)|` of (2.5). -/
def tau (a : ZMod m) : ℝ := |Real.cos (Real.pi * a.val / m)|

omit [NeZero m] in
lemma tau_nonneg (a : ZMod m) : 0 ≤ tau (m := m) a := abs_nonneg _

omit [NeZero m] in
lemma tau_le_one (a : ZMod m) : tau (m := m) a ≤ 1 := Real.abs_cos_le_one _

/-- `ω^a = exp(iθ)` with `θ = 2π a/m` a *real* angle. -/
lemma ch_eq_exp_mul_I (a : ZMod m) :
    ch (m := m) a = Complex.exp ((((2 * Real.pi * a.val / m : ℝ)) : ℂ) * Complex.I) := by
  rw [ch_apply]
  congr 1
  push_cast
  ring

/-- **(2.4)** `|1 + ω^a| = 2·τ(a) = 2|cos(π a/m)|`. -/
lemma abs_one_add_ch (a : ZMod m) : ‖1 + ch (m := m) a‖ = 2 * tau (m := m) a := by
  set θ : ℝ := 2 * Real.pi * a.val / m with hθ
  have hhalf : (θ / 2 : ℝ) = Real.pi * a.val / m := by rw [hθ]; ring
  -- `1 + e^{iθ} = e^{iθ/2}·(2cos(θ/2))`
  have hfac : (1 : ℂ) + ch (m := m) a
      = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
    rw [ch_eq_exp_mul_I]
    have h2c : ((2 * Real.cos (θ / 2) : ℝ) : ℂ)
        = Complex.exp ((((θ / 2 : ℝ)) : ℂ) * Complex.I)
          + Complex.exp (-(((θ / 2 : ℝ)) : ℂ) * Complex.I) := by
      push_cast
      rw [← Complex.two_cos]
    rw [h2c, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I
        = ((θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : ((θ / 2 : ℝ) : ℂ) * Complex.I + -((θ / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [e1, e2, Complex.exp_zero]
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, hhalf]
  simp [tau]


/-! ## §4. The weighted AM–GM (2.6)–(2.9) and the Fourier-side bound (2.5)

`S₁(u,v) = (u−2v, v)` and `S₂(u,v) = (u, v−2u)` are the two Fourier-side shifts
appearing in (2.3); `T₁ = S₁⁻¹`, `T₂ = S₂⁻¹`.  Note `S₂` fixes the first coordinate
and `S₁` fixes the second — this is what makes the reindexing in (2.9) work. -/

omit [NeZero m] in
@[simp] lemma shearX_symm_apply (c d : ZMod m) (p : Vtx m) :
    (shearX c d).symm p = (p.1 - c * p.2 - d, p.2) := rfl

omit [NeZero m] in
@[simp] lemma shearY_symm_apply (c d : ZMod m) (p : Vtx m) :
    (shearY c d).symm p = (p.1, p.2 - c * p.1 - d) := rfl

/-- The Fourier-side shift `S₁(u,v) = (u − 2v, v)`. -/
def S1 : Vtx m ≃ Vtx m := shearX (-2) 0

/-- The Fourier-side shift `S₂(u,v) = (u, v − 2u)`. -/
def S2 : Vtx m ≃ Vtx m := shearY (-2) 0

omit [NeZero m] in
@[simp] lemma S1_apply (z : Vtx m) : S1 z = (z.1 - 2 * z.2, z.2) := by
  simp only [S1, shearX_apply, Prod.mk.injEq]; exact ⟨by ring, trivial⟩

omit [NeZero m] in
@[simp] lemma S2_apply (z : Vtx m) : S2 z = (z.1, z.2 - 2 * z.1) := by
  simp only [S2, shearY_apply, Prod.mk.injEq]; exact ⟨trivial, by ring⟩

omit [NeZero m] in
@[simp] lemma S1_symm_apply (z : Vtx m) : S1.symm z = (z.1 + 2 * z.2, z.2) := by
  simp only [S1, shearX_symm_apply, Prod.mk.injEq]; exact ⟨by ring, trivial⟩

omit [NeZero m] in
@[simp] lemma S2_symm_apply (z : Vtx m) : S2.symm z = (z.1, z.2 + 2 * z.1) := by
  simp only [S2, shearY_symm_apply, Prod.mk.injEq]; exact ⟨trivial, by ring⟩

/-- The "distance from the middle" `ρ(a) = |a/m − 1/2|` used to order Fourier modes. -/
def rho (a : ZMod m) : ℝ := |(a.val : ℝ) / m - 1 / 2|

/-- `r(z) < r(w)`: coordinatewise `≤` on `(ρ z₁, ρ z₂)` with at least one strict
inequality (the partial order used in the AM–GM step (2.6)). -/
def rlt (z w : Vtx m) : Prop :=
  rho z.1 ≤ rho w.1 ∧ rho z.2 ≤ rho w.2 ∧ (rho z.1 < rho w.1 ∨ rho z.2 < rho w.2)

omit [NeZero m] in
/-- The order `rlt` is asymmetric. -/
lemma rlt_asymm {z w : Vtx m} (h : rlt z w) : ¬ rlt w z := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨g1, g2, g3⟩ := h
  rcases g3 with g3 | g3
  · exact absurd h1 (not_le.mpr g3)
  · exact absurd h2 (not_le.mpr g3)

instance rltDecidable (z w : Vtx m) : Decidable (rlt (m := m) z w) := by
  unfold rlt; infer_instance

/-- The weight `γ(z,w)` of (2.6): `√2` if `r(z) < r(w)`, `1/√2` if `r(w) < r(z)`,
and `1` otherwise. -/
def gam (z w : Vtx m) : ℝ :=
  if rlt z w then Real.sqrt 2 else if rlt w z then 1 / Real.sqrt 2 else 1

omit [NeZero m] in
lemma gam_pos (z w : Vtx m) : 0 < gam (m := m) z w := by
  unfold gam
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  split_ifs <;> positivity

omit [NeZero m] in
/-- **(2.7)** `γ(z,w)·γ(w,z) = 1`. -/
lemma gam_mul_gam (z w : Vtx m) : gam (m := m) z w * gam w z = 1 := by
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold gam
  by_cases h : rlt z w
  · rw [ite_eq_left h, ite_eq_right (rlt_asymm h), ite_eq_left h]
    field_simp
  · by_cases h' : rlt w z
    · rw [ite_eq_right h, ite_eq_left h', ite_eq_left h']
      field_simp
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h', ite_eq_right h]
      norm_num

/-- **(2.8)**, the weighted AM–GM: for `p·q = 1` with `p,q > 0` and `x,y ≥ 0`,
`2xy ≤ p x² + q y²` (expand `(√p·x − √q·y)² ≥ 0`). -/
lemma weighted_amgm {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p * q = 1) :
    2 * (x * y) ≤ p * x ^ 2 + q * y ^ 2 := by
  have hsq : Real.sqrt p * Real.sqrt q = 1 := by
    rw [← Real.sqrt_mul hp.le, hpq, Real.sqrt_one]
  have hp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have h := sq_nonneg (Real.sqrt p * x - Real.sqrt q * y)
  have expand : (Real.sqrt p * x - Real.sqrt q * y) ^ 2
      = Real.sqrt p ^ 2 * x ^ 2 - 2 * (Real.sqrt p * Real.sqrt q) * (x * y)
        + Real.sqrt q ^ 2 * y ^ 2 := by ring
  rw [expand, hp2, hq2, hsq] at h
  linarith

/-- The coefficient `C(z)` of (2.9). -/
def mggC (z : Vtx m) : ℝ :=
  tau z.1 * (gam z (S2 z) + gam z (S2.symm z))
    + tau z.2 * (gam z (S1 z) + gam z (S1.symm z))

/-! ## §4.1 The distance to the nearest integer

The proof of (2.10) is easiest in terms of `‖x‖ = dist x ℤ` rather than the
"distance from the middle" `ρ`; the two are related by `ρ(a) = 1/2 − ‖a/m‖`
(`rho_eq_half_sub`).  The point of the change of variable is that `‖·‖` interacts
simply with the shifts `z₂ ↦ z₂ ∓ 2z₁`. -/

/-- `nd1 x` is the distance from `x` to the nearest integer. -/
def nd1 (x : ℝ) : ℝ := |x - round x|

lemma nd1_le_half (x : ℝ) : nd1 x ≤ 1/2 := abs_sub_round x

lemma nd1_nonneg (x : ℝ) : 0 ≤ nd1 x := abs_nonneg _

/-- Any integer within `1/2` of `x` computes `nd1 x`. -/
lemma nd1_eq_of {x : ℝ} {k : ℤ} (h : |x - k| ≤ 1/2) : nd1 x = |x - k| := by
  by_cases hk : k = round x
  · rw [hk, nd1]
  · have h1 : |x - (round x : ℝ)| ≤ 1/2 := abs_sub_round x
    have hne : (1:ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      have h2 : (1:ℤ) ≤ |k - round x| := Int.one_le_abs (sub_ne_zero.mpr hk)
      have h3 : ((1:ℤ) : ℝ) ≤ ((|k - round x| : ℤ) : ℝ) := by exact_mod_cast h2
      rwa [Int.cast_abs, Int.cast_sub, Int.cast_one] at h3
    have htri : |(k:ℝ) - (round x : ℝ)| ≤ |x - (round x:ℝ)| + |x - (k:ℝ)| := by
      calc |(k:ℝ) - (round x:ℝ)| = |(x - (round x:ℝ)) - (x - (k:ℝ))| := by ring_nf
        _ ≤ |x - (round x:ℝ)| + |x - (k:ℝ)| := abs_sub _ _
    rw [nd1]
    linarith

lemma nd1_add_int (x : ℝ) (k : ℤ) : nd1 (x + k) = nd1 x := by
  have h : |(x + (k:ℝ)) - ((round x + k : ℤ) : ℝ)| ≤ 1/2 := by
    push_cast
    rw [show x + (k:ℝ) - ((round x : ℝ) + k) = x - (round x : ℝ) by ring]
    exact abs_sub_round x
  rw [nd1_eq_of h]
  push_cast
  rw [show x + (k:ℝ) - ((round x : ℝ) + k) = x - (round x : ℝ) by ring]
  rfl

lemma nd1_neg (x : ℝ) : nd1 (-x) = nd1 x := by
  have h : |(-x) - ((-round x : ℤ) : ℝ)| ≤ 1/2 := by
    push_cast
    rw [show -x - -(round x : ℝ) = -(x - (round x:ℝ)) by ring, abs_neg]
    exact abs_sub_round x
  rw [nd1_eq_of h]
  push_cast
  rw [show -x - -(round x : ℝ) = -(x - (round x:ℝ)) by ring, abs_neg]
  rfl

lemma nd1_eq_abs {v : ℝ} (h : |v| ≤ 1/2) : nd1 v = |v| := by
  have := nd1_eq_of (x := v) (k := 0) (by simpa using h)
  simpa using this

lemma nd1_of_Icc01 {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : nd1 v = min v (1 - v) := by
  rcases le_or_gt v (1/2) with hv | hv
  · rw [nd1_eq_abs (by rw [abs_of_nonneg h0]; linarith), abs_of_nonneg h0,
      min_eq_left (by linarith)]
  · have h2 : nd1 v = |v - ((1:ℤ):ℝ)| :=
      nd1_eq_of (by push_cast; rw [abs_of_nonpos (by linarith)]; linarith)
    rw [h2]
    push_cast
    rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring

/-- Doubling: `‖2x‖ = min (2‖x‖) (1 − 2‖x‖)`. -/
lemma nd1_double (x : ℝ) : nd1 (2 * x) = min (2 * nd1 x) (1 - 2 * nd1 x) := by
  set r : ℤ := round x with hr
  set v : ℝ := x - r with hv
  have hvabs : |v| ≤ 1/2 := abs_sub_round x
  have hnv : nd1 x = |v| := rfl
  have h2 : 2 * x = 2 * v + ((2 * r : ℤ) : ℝ) := by push_cast [hv]; ring
  rw [h2, nd1_add_int, hnv]
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0]
    exact nd1_of_Icc01 (by linarith) (by linarith [abs_of_nonneg hv0 ▸ hvabs])
  · rw [abs_of_neg hv0]
    rw [show 2 * v = -(2 * -v) by ring, nd1_neg]
    have hva : |v| = -v := abs_of_neg hv0
    exact nd1_of_Icc01 (by linarith) (by linarith [hva ▸ hvabs])

/-- The two shifted points `a ∓ b` sit, in some order, at distances `‖‖a‖−‖b‖‖`
and `min (‖a‖+‖b‖) (1−‖a‖−‖b‖)` from the integers. -/
lemma nd1_pair_aux {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) :
    (nd1 (a - b) = |(|a| - |b|)| ∧ nd1 (a + b) = min (|a| + |b|) (1 - (|a| + |b|)))
    ∨ (nd1 (a + b) = |(|a| - |b|)| ∧ nd1 (a - b) = min (|a| + |b|) (1 - (|a| + |b|))) := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
    exact Or.inl ⟨nd1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩),
      nd1_of_Icc01 (by linarith) (by linarith)⟩
  · rw [abs_of_nonneg ha0, abs_of_neg hb0]
    refine Or.inr ⟨?_, ?_⟩
    · rw [show a - -b = a + b from by ring]
      exact nd1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [show a + -b = a - b from by ring]
      exact nd1_of_Icc01 (by linarith) (by linarith)
  · rw [abs_of_neg ha0, abs_of_nonneg hb0]
    refine Or.inr ⟨?_, ?_⟩
    · rw [← nd1_neg (a + b), show -(a + b) = -a - b from by ring]
      exact nd1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [← nd1_neg (a - b), show -(a - b) = -a + b from by ring]
      exact nd1_of_Icc01 (by linarith) (by linarith)
  · rw [abs_of_neg ha0, abs_of_neg hb0]
    refine Or.inl ⟨?_, ?_⟩
    · rw [← nd1_neg (a - b), show -(a - b) = -a - -b from by ring]
      exact nd1_eq_abs (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [← nd1_neg (a + b), show -(a + b) = -a + -b from by ring]
      exact nd1_of_Icc01 (by linarith) (by linarith)

lemma nd1_pair (x y : ℝ) :
    (nd1 (x - y) = |(nd1 x - nd1 y)| ∧
        nd1 (x + y) = min (nd1 x + nd1 y) (1 - (nd1 x + nd1 y)))
    ∨ (nd1 (x + y) = |(nd1 x - nd1 y)| ∧
        nd1 (x - y) = min (nd1 x + nd1 y) (1 - (nd1 x + nd1 y))) := by
  have hx : nd1 x = |x - (round x : ℝ)| := rfl
  have hy : nd1 y = |y - (round y : ℝ)| := rfl
  have esub : x - y = (x - (round x:ℝ)) - (y - (round y:ℝ)) + ((round x - round y : ℤ) : ℝ) := by
    push_cast; ring
  have eadd : x + y = (x - (round x:ℝ)) + (y - (round y:ℝ)) + ((round x + round y : ℤ) : ℝ) := by
    push_cast; ring
  rw [esub, eadd, nd1_add_int, nd1_add_int, hx, hy]
  exact nd1_pair_aux (abs_sub_round x) (abs_sub_round y)

/-- **Cosine and distance to the nearest integer**: `|cos (π u)| = cos (π ‖u‖)`. -/
lemma abs_cos_pi_eq (u : ℝ) : |Real.cos (Real.pi * u)| = Real.cos (Real.pi * nd1 u) := by
  have hpi := Real.pi_pos
  set k : ℤ := round u with hk
  set v : ℝ := u - k with hv
  have hvabs : |v| ≤ 1/2 := abs_sub_round u
  have hnd : nd1 u = |v| := rfl
  have hsq : Real.cos (Real.pi * u) ^ 2 = Real.cos (Real.pi * v) ^ 2 := by
    rw [Real.cos_sq, Real.cos_sq]
    rw [show 2 * (Real.pi * u) = 2 * (Real.pi * v) + k * (2 * Real.pi) by rw [hv]; ring,
      Real.cos_add_int_mul_two_pi]
  have habs : |Real.cos (Real.pi * u)| = |Real.cos (Real.pi * v)| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq]
  have hnn : 0 ≤ Real.cos (Real.pi * v) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have h1 : -(1/2 : ℝ) ≤ v := (abs_le.mp hvabs).1
      nlinarith
    · have h2 : v ≤ (1/2 : ℝ) := (abs_le.mp hvabs).2
      nlinarith
  rw [habs, abs_of_nonneg hnn, hnd,
    show Real.pi * |v| = |Real.pi * v| by rw [abs_mul, abs_of_pos hpi], Real.cos_abs]

/-! ## §4.2 Numerical facts about `√2` and the amplitude (Cauchy–Schwarz) bound -/

lemma sqrt2_pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma one_le_sqrt2 : (1:ℝ) ≤ Real.sqrt 2 := by nlinarith [sqrt2_sq, sqrt2_pos]

lemma sqrt2_le : Real.sqrt 2 ≤ 3/2 := by nlinarith [sqrt2_sq, sqrt2_pos]

lemma inv_sqrt2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  field_simp
  nlinarith [sqrt2_sq]

lemma num_two_add : (2:ℝ) + Real.sqrt 2 ≤ 5 * Real.sqrt 2 / 2 := by
  nlinarith [sqrt2_sq, sqrt2_pos]

lemma num_two_mul : 2 * Real.sqrt 2 ≤ 5 * Real.sqrt 2 / 2 := by nlinarith [sqrt2_pos]

/-- The amplitude bound `a·s + b·t ≤ √(a²+b²) ≤ 5√2/2` when `s² + t² ≤ 1`.  With
`(a,b) = (2√2, 3√2/2)` the hypothesis `2(a²+b²) ≤ 25` holds with equality: this is
exactly where the constant `5√2/2` of (2.10) comes from. -/
lemma cauchy_bound {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s ^ 2 + t ^ 2 ≤ 1) (hab : 2 * (a ^ 2 + b ^ 2) ≤ 25) :
    a * s + b * t ≤ 5 * Real.sqrt 2 / 2 := by
  have hX : 0 ≤ a * s + b * t := by positivity
  have h1 : (a * s + b * t) ^ 2 ≤ (a ^ 2 + b ^ 2) * (s ^ 2 + t ^ 2) := by
    nlinarith [sq_nonneg (a * t - b * s)]
  have hab0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h2 : (a * s + b * t) ^ 2 ≤ 25 / 2 := by nlinarith
  have h3 : (5 * Real.sqrt 2 / 2) ^ 2 = 25 / 2 := by nlinarith [sqrt2_sq]
  nlinarith [sqrt2_pos]

/-! ## §4.3 Elementary trigonometric facts on `[0, 1/2]` -/

lemma cos_pi_nonneg {P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1/2) : 0 ≤ Real.cos (Real.pi * P) :=
  Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

lemma cos_pi_le_one (P : ℝ) : Real.cos (Real.pi * P) ≤ 1 := Real.cos_le_one _

lemma sin_pi_nonneg {P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1/2) : 0 ≤ Real.sin (Real.pi * P) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

lemma sin_cos_sq (P : ℝ) :
    Real.sin (Real.pi * P) ^ 2 + Real.cos (Real.pi * P) ^ 2 = 1 := Real.sin_sq_add_cos_sq _

lemma cos_pi_half : Real.cos (Real.pi * (1/2 : ℝ)) = 0 := by
  rw [show Real.pi * (1/2:ℝ) = Real.pi/2 by ring, Real.cos_pi_div_two]

lemma cos_pi_quarter : Real.cos (Real.pi * (1/4 : ℝ)) = Real.sqrt 2 / 2 := by
  rw [show Real.pi * (1/4:ℝ) = Real.pi/4 by ring, Real.cos_pi_div_four]

lemma cos_pi_compl (P : ℝ) : Real.cos (Real.pi * (1/2 - P)) = Real.sin (Real.pi * P) := by
  rw [show Real.pi * (1/2 - P) = Real.pi/2 - Real.pi * P by ring, Real.cos_pi_div_two_sub]

lemma cos_pi_le_sin {P Q : ℝ} (hP1 : P ≤ 1/2) (hQ1 : Q ≤ 1/2) (h : 1/2 - P ≤ Q) :
    Real.cos (Real.pi * Q) ≤ Real.sin (Real.pi * P) := by
  have hpi := Real.pi_pos
  rw [← cos_pi_compl]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)

lemma cos_pi_le_of_quarter_le {Q : ℝ} (hQ1 : Q ≤ 1/2) (h : 1/4 ≤ Q) :
    Real.cos (Real.pi * Q) ≤ Real.sqrt 2 / 2 := by
  have hpi := Real.pi_pos
  rw [← cos_pi_quarter]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith) (by nlinarith)

/-! ## §4.4 The abstract weight and bracket

`wgt n p` is the value of `γ` for a neighbour whose distance-to-the-integers is `n`
against the base value `p`, and `brk P s` is the value of a bracket
`γ(z,S z) + γ(z,S⁻¹ z)` in terms of `P = ‖z₂/m‖` and `s = ‖2z₁/m‖`. -/

/-- `γ` as a function of the two distances-to-the-integers. -/
def wgt (n p : ℝ) : ℝ :=
  if n < p then Real.sqrt 2 else if p < n then 1 / Real.sqrt 2 else 1

lemma wgt_lt {n p : ℝ} (h : n < p) : wgt n p = Real.sqrt 2 := by simp [wgt, h]

lemma wgt_gt {n p : ℝ} (h : p < n) : wgt n p = 1 / Real.sqrt 2 := by
  simp [wgt, not_lt.mpr h.le, h]

lemma wgt_eq {n p : ℝ} (h : n = p) : wgt n p = 1 := by simp [wgt, h]

lemma wgt_le (n p : ℝ) : wgt n p ≤ Real.sqrt 2 := by
  unfold wgt
  have h1 : 1/Real.sqrt 2 ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ sqrt2_pos]; nlinarith [sqrt2_sq]
  split_ifs <;> [rfl; exact h1; exact one_le_sqrt2]

lemma wgt_nonneg (n p : ℝ) : 0 ≤ wgt n p := by
  unfold wgt
  have := sqrt2_pos
  split_ifs <;> positivity

/-- The bracket `γ(z, S z) + γ(z, S⁻¹ z)` as a function of `P` and of the shift size `s`. -/
def brk (P s : ℝ) : ℝ :=
  wgt |P - s| P + wgt (min (P + s) (1 - (P + s))) P

lemma brk_le (P s : ℝ) : brk P s ≤ 2 * Real.sqrt 2 := by
  unfold brk; linarith [wgt_le |P - s| P, wgt_le (min (P + s) (1 - (P + s))) P]

lemma brk_nonneg (P s : ℝ) : 0 ≤ brk P s := by
  unfold brk; linarith [wgt_nonneg |P - s| P, wgt_nonneg (min (P + s) (1 - (P + s))) P]

section brkValues
variable {P s : ℝ}

lemma w1_sqrt (h0 : 0 < s) (h : s < 2 * P) : wgt |P - s| P = Real.sqrt 2 :=
  wgt_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)

lemma w1_one_zero (hP0 : 0 ≤ P) (h : s = 0) : wgt |P - s| P = 1 :=
  wgt_eq (by rw [h, sub_zero, abs_of_nonneg hP0])

lemma w1_one (hP0 : 0 ≤ P) (h : s = 2 * P) : wgt |P - s| P = 1 :=
  wgt_eq (by rw [h, abs_of_nonpos (by linarith)]; ring)

lemma w1_inv (hP0 : 0 ≤ P) (h : 2 * P < s) : wgt |P - s| P = 1 / Real.sqrt 2 :=
  wgt_gt (by rw [abs_of_nonpos (by linarith)]; linarith)

lemma w2_sqrt (h : 1 - 2 * P < s) : wgt (min (P + s) (1 - (P + s))) P = Real.sqrt 2 :=
  wgt_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))

lemma w2_one_zero (hP1 : P ≤ 1/2) (h : s = 0) : wgt (min (P + s) (1 - (P + s))) P = 1 :=
  wgt_eq (by rw [h, add_zero, min_eq_left (by linarith)])

lemma w2_one (hs0 : 0 ≤ s) (h : s = 1 - 2 * P) : wgt (min (P + s) (1 - (P + s))) P = 1 :=
  wgt_eq (by rw [min_eq_right (by rw [h]; linarith), h]; ring)

lemma w2_inv (h0 : 0 < s) (h : s < 1 - 2 * P) :
    wgt (min (P + s) (1 - (P + s))) P = 1 / Real.sqrt 2 :=
  wgt_gt (lt_min (by linarith) (by linarith))

/-- Degenerate shift `s = 0`: both neighbours are at the same distance. -/
lemma brk_of_zero (hP0 : 0 ≤ P) (hP1 : P ≤ 1/2) (h : s = 0) : brk P s = 2 := by
  rw [brk, w1_one_zero hP0 h, w2_one_zero hP1 h]; norm_num

/-- `s` strictly below both thresholds. -/
lemma brk_of_lt_lt (h0 : 0 < s) (h1 : s < 2 * P) (h2 : s < 1 - 2 * P) :
    brk P s = 3 * Real.sqrt 2 / 2 := by
  rw [brk, w1_sqrt h0 h1, w2_inv h0 h2, inv_sqrt2]; ring

/-- `s` between the two thresholds: **the maximal bracket** `2√2`. -/
lemma brk_of_gt_lt (hP1 : P ≤ 1/2) (h1 : 1 - 2 * P < s) (h2 : s < 2 * P) :
    brk P s = 2 * Real.sqrt 2 := by
  rw [brk, w1_sqrt (by linarith) h2, w2_sqrt h1]; ring

/-- `s` above `2P` and below `1−2P`: the minimal bracket `√2`. -/
lemma brk_of_gt_gt (hP0 : 0 ≤ P) (h1 : 2 * P < s) (h2 : s < 1 - 2 * P) :
    brk P s = Real.sqrt 2 := by
  rw [brk, w1_inv hP0 h1, w2_inv (by linarith) h2, inv_sqrt2]; ring

lemma brk_of_eq_lt (hP0 : 0 ≤ P) (h0 : 0 < s) (h1 : s = 2 * P) (h2 : s < 1 - 2 * P) :
    brk P s = 1 + Real.sqrt 2 / 2 := by
  rw [brk, w1_one hP0 h1, w2_inv h0 h2, inv_sqrt2]

lemma brk_of_lt_eq (h0 : 0 < s) (h1 : s < 2 * P) (h2 : s = 1 - 2 * P) :
    brk P s = 1 + Real.sqrt 2 := by
  rw [brk, w1_sqrt h0 h1, w2_one h0.le h2]; ring

lemma brk_of_eq_eq (hP0 : 0 ≤ P) (h0 : 0 ≤ s) (h1 : s = 2 * P) (h2 : s = 1 - 2 * P) :
    brk P s = 2 := by
  rw [brk, w1_one hP0 h1, w2_one h0 h2]; norm_num

end brkValues

/-! ## §4.5 The two-variable inequality

`Fval P Q` is `C(z)` expressed in `P = ‖z₂/m‖`, `Q = ‖z₁/m‖`; the shift sizes are
`‖2z₁/m‖ = min (2Q) (1−2Q)` and `‖2z₂/m‖ = min (2P) (1−2P)`. -/

lemma thr_nonneg {P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1/2) : 0 ≤ min (2*P) (1 - 2*P) :=
  le_min (by linarith) (by linarith)

lemma thr_le_half {P : ℝ} : min (2*P) (1 - 2*P) ≤ 1/2 := by
  rcases le_total (2*P) (1 - 2*P) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

lemma thr_pos {P : ℝ} (h0 : 0 < P) (h1 : P < 1/2) : 0 < min (2*P) (1 - 2*P) :=
  lt_min (by linarith) (by linarith)

lemma thr_eq_cases {P Q : ℝ} (h : min (2*P) (1 - 2*P) = min (2*Q) (1 - 2*Q)) :
    P = Q ∨ P + Q = 1/2 := by
  rcases le_total (2*P) (1 - 2*P) with h1 | h1 <;> rcases le_total (2*Q) (1 - 2*Q) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2] at h; exact Or.inl (by linarith)
  · rw [min_eq_left h1, min_eq_right h2] at h; exact Or.inr (by linarith)
  · rw [min_eq_right h1, min_eq_left h2] at h; exact Or.inr (by linarith)
  · rw [min_eq_right h1, min_eq_right h2] at h; exact Or.inl (by linarith)

/-- The coefficient `C(z)` of (2.9) as a function of the two nearest-integer distances. -/
def Fval (P Q : ℝ) : ℝ :=
  Real.cos (Real.pi * Q) * brk P (min (2*Q) (1 - 2*Q))
    + Real.cos (Real.pi * P) * brk Q (min (2*P) (1 - 2*P))

lemma Fval_comm (P Q : ℝ) : Fval P Q = Fval Q P := by unfold Fval; ring

/-- Degenerate case `Q = 0`, i.e. `z₁ = 0` (and then `z₂ ≠ 0`). -/
lemma Fval_of_Q_zero {P : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1/2) :
    Fval P 0 ≤ 5 * Real.sqrt 2 / 2 := by
  have hz : min (2*(0:ℝ)) (1 - 2*0) = 0 := by norm_num
  have hb1 : brk P (min (2*(0:ℝ)) (1 - 2*0)) = 2 := brk_of_zero hP0.le hP1 hz
  have hc0 : Real.cos (Real.pi * (0:ℝ)) = 1 := by simp
  rcases eq_or_lt_of_le hP1 with hP | hP
  · rw [Fval, hb1, hc0, hP, cos_pi_half]
    nlinarith [sqrt2_pos, sqrt2_sq]
  · have hτ : 0 < min (2*P) (1 - 2*P) := thr_pos hP0 hP
    have hb2 : brk 0 (min (2*P) (1 - 2*P)) = Real.sqrt 2 :=
      brk_of_gt_gt le_rfl (by linarith) (by linarith [thr_le_half (P := P)])
    rw [Fval, hb1, hc0, hb2]
    nlinarith [cos_pi_le_one P, sqrt2_pos, num_two_add]

/-- Degenerate case `Q = 1/2`, i.e. `2z₁ = 0`: then `τ(z₁) = 0`. -/
lemma Fval_of_Q_half {P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1/2) :
    Fval P (1/2) ≤ 5 * Real.sqrt 2 / 2 := by
  rw [Fval, cos_pi_half]
  have h1 : Real.cos (Real.pi * P) ≤ 1 := cos_pi_le_one P
  have h2 : 0 ≤ Real.cos (Real.pi * P) := cos_pi_nonneg hP0 hP1
  have h3 : brk (1/2 : ℝ) (min (2*P) (1 - 2*P)) ≤ 2 * Real.sqrt 2 := brk_le _ _
  have h4 : 0 ≤ brk (1/2 : ℝ) (min (2*P) (1 - 2*P)) := brk_nonneg _ _
  nlinarith [num_two_mul, sqrt2_pos]

/-- **The main case**: the shift of `z₂` is strictly larger than the shift of `z₁`.
Then the `S₂`-bracket is maximal (`2√2`) exactly when `‖z₂/m‖ > 1/4`, and the
`S₁`-bracket is forced down to `3√2/2`; the amplitude bound then gives `5√2/2`. -/
lemma Fval_of_thr_lt {P Q : ℝ} (hP0 : 0 < P) (hP1 : P < 1/2) (hQ0 : 0 < Q) (hQ1 : Q < 1/2)
    (h : min (2*P) (1 - 2*P) < min (2*Q) (1 - 2*Q)) : Fval P Q ≤ 5 * Real.sqrt 2 / 2 := by
  have hτ0 : 0 < min (2*P) (1 - 2*P) := thr_pos hP0 hP1
  have hσ_half : min (2*Q) (1 - 2*Q) ≤ 1/2 := thr_le_half
  have hb1 : brk Q (min (2*P) (1 - 2*P)) = 3 * Real.sqrt 2 / 2 :=
    brk_of_lt_lt hτ0 (lt_of_lt_of_le h (min_le_left _ _)) (lt_of_lt_of_le h (min_le_right _ _))
  have hcQ0 : 0 ≤ Real.cos (Real.pi * Q) := cos_pi_nonneg hQ0.le hQ1.le
  have hcP0 : 0 ≤ Real.cos (Real.pi * P) := cos_pi_nonneg hP0.le hP1.le
  rcases lt_or_ge (1/4 : ℝ) P with hP4 | hP4
  · have hτv : min (2*P) (1 - 2*P) = 1 - 2*P := min_eq_right (by linarith)
    rw [hτv] at h
    have hb2 : brk P (min (2*Q) (1 - 2*Q)) = 2 * Real.sqrt 2 :=
      brk_of_gt_lt hP1.le h (by linarith)
    have hQP : 1/2 - P ≤ Q := by linarith [min_le_left (2*Q) (1 - 2*Q)]
    have hcos : Real.cos (Real.pi * Q) ≤ Real.sin (Real.pi * P) :=
      cos_pi_le_sin hP1.le hQ1.le hQP
    have hcs := cauchy_bound (a := 2*Real.sqrt 2) (b := 3*Real.sqrt 2/2)
      (s := Real.sin (Real.pi*P)) (t := Real.cos (Real.pi*P))
      (by positivity) (by positivity) (sin_pi_nonneg hP0.le hP1.le) hcP0
      (by rw [sin_cos_sq]) (by nlinarith [sqrt2_sq])
    have hmul : (2*Real.sqrt 2) * Real.cos (Real.pi * Q)
        ≤ (2*Real.sqrt 2) * Real.sin (Real.pi * P) :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    rw [Fval, hb1, hb2]
    linarith
  · have hτv : min (2*P) (1 - 2*P) = 2*P := min_eq_left (by linarith)
    rw [hτv] at h
    have hlt : min (2*Q) (1 - 2*Q) < 1 - 2*P := by
      rcases lt_or_ge (min (2*Q) (1 - 2*Q)) (1 - 2*P) with h' | h'
      · exact h'
      · exact absurd h (by linarith)
    have hb2 : brk P (min (2*Q) (1 - 2*Q)) = Real.sqrt 2 := brk_of_gt_gt hP0.le h hlt
    rw [Fval, hb1, hb2]
    nlinarith [cos_pi_le_one P, cos_pi_le_one Q, sqrt2_pos]

lemma brk_tie_lt {P s : ℝ} (hP0 : 0 < P) (h4 : P < 1/4) (hs : s = min (2*P) (1 - 2*P)) :
    brk P s = 1 + Real.sqrt 2 / 2 := by
  have hv : s = 2*P := by rw [hs, min_eq_left (by linarith)]
  exact brk_of_eq_lt hP0.le (by linarith) hv (by linarith)

lemma brk_tie_eq {P s : ℝ} (h4 : P = 1/4) (hs : s = min (2*P) (1 - 2*P)) : brk P s = 2 := by
  have hv : s = 1/2 := by rw [hs, h4]; norm_num
  exact brk_of_eq_eq (by linarith) (by linarith) (by rw [hv, h4]; norm_num)
    (by rw [hv, h4]; norm_num)

lemma brk_tie_gt {P s : ℝ} (hP1 : P < 1/2) (h4 : 1/4 < P) (hs : s = min (2*P) (1 - 2*P)) :
    brk P s = 1 + Real.sqrt 2 := by
  have hv : s = 1 - 2*P := by rw [hs, min_eq_right (by linarith)]
  exact brk_of_lt_eq (by linarith) (by linarith) hv

/-- The tie case with `P = Q`. -/
lemma Fval_of_eq {P : ℝ} (hP0 : 0 < P) (hP1 : P < 1/2) : Fval P P ≤ 5 * Real.sqrt 2 / 2 := by
  have hc0 : 0 ≤ Real.cos (Real.pi * P) := cos_pi_nonneg hP0.le hP1.le
  have hc1 : Real.cos (Real.pi * P) ≤ 1 := cos_pi_le_one P
  rcases lt_trichotomy P (1/4 : ℝ) with h4 | h4 | h4
  · rw [Fval, brk_tie_lt hP0 h4 rfl]
    nlinarith [num_two_add, sqrt2_pos]
  · rw [Fval, brk_tie_eq h4 rfl, h4, cos_pi_quarter]
    nlinarith [num_two_mul, sqrt2_pos]
  · have hcq : Real.cos (Real.pi * P) ≤ Real.sqrt 2 / 2 := cos_pi_le_of_quarter_le hP1.le h4.le
    rw [Fval, brk_tie_gt hP1 h4 rfl]
    nlinarith [num_two_add, sqrt2_pos, sqrt2_sq]

/-- The tie case with `P + Q = 1/2` and `P < 1/4`. -/
lemma Fval_of_compl {P : ℝ} (hP0 : 0 < P) (h4 : P < 1/4)
    (h : min (2*P) (1 - 2*P) = min (2*(1/2 - P)) (1 - 2*(1/2 - P))) :
    Fval P (1/2 - P) ≤ 5 * Real.sqrt 2 / 2 := by
  have hQ4 : 1/4 < 1/2 - P := by linarith
  have hQ1 : (1/2 : ℝ) - P < 1/2 := by linarith
  have hb2 : brk P (min (2*(1/2 - P)) (1 - 2*(1/2 - P))) = 1 + Real.sqrt 2 / 2 :=
    brk_tie_lt hP0 h4 h.symm
  have hb1 : brk (1/2 - P) (min (2*P) (1 - 2*P)) = 1 + Real.sqrt 2 := brk_tie_gt hQ1 hQ4 h
  rw [Fval, hb1, hb2, cos_pi_compl]
  have hcs := cauchy_bound (a := 1 + Real.sqrt 2 / 2) (b := 1 + Real.sqrt 2)
    (s := Real.sin (Real.pi*P)) (t := Real.cos (Real.pi*P))
    (by positivity) (by positivity) (sin_pi_nonneg hP0.le (by linarith))
    (cos_pi_nonneg hP0.le (by linarith)) (by rw [sin_cos_sq])
    (by nlinarith [sqrt2_sq, sqrt2_le])
  linarith [hcs]

/-- The tie case `‖2z₁/m‖ = ‖2z₂/m‖`. -/
lemma Fval_of_thr_eq {P Q : ℝ} (hP0 : 0 < P) (hP1 : P < 1/2) (hQ0 : 0 < Q) (hQ1 : Q < 1/2)
    (h : min (2*P) (1 - 2*P) = min (2*Q) (1 - 2*Q)) : Fval P Q ≤ 5 * Real.sqrt 2 / 2 := by
  rcases thr_eq_cases h with hPQ | hPQ
  · subst hPQ; exact Fval_of_eq hP0 hP1
  · have hQv : Q = 1/2 - P := by linarith
    subst hQv
    rcases lt_trichotomy P (1/4 : ℝ) with h4 | h4 | h4
    · exact Fval_of_compl hP0 h4 h
    · have he : (1/2 : ℝ) - P = P := by rw [h4]; norm_num
      rw [he]; exact Fval_of_eq hP0 hP1
    · have hcomm : Fval P (1/2 - P) = Fval (1/2 - P) (1/2 - (1/2 - P)) := by
        rw [show (1/2 : ℝ) - (1/2 - P) = P by ring, Fval, Fval]; ring
      rw [hcomm]
      refine Fval_of_compl (by linarith) (by linarith) ?_
      rw [show (1/2 : ℝ) - (1/2 - P) = P by ring]
      exact h.symm

/-- **The two-variable inequality behind (2.10)**. -/
lemma Fval_le {P Q : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1/2) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1/2)
    (hne : ¬(P = 0 ∧ Q = 0)) : Fval P Q ≤ 5 * Real.sqrt 2 / 2 := by
  rcases eq_or_lt_of_le hQ0 with hQz | hQpos
  · have hQ : Q = 0 := hQz.symm
    subst hQ
    have hP : (0:ℝ) ≠ P := fun hh => hne ⟨hh.symm, rfl⟩
    exact Fval_of_Q_zero (lt_of_le_of_ne hP0 hP) hP1
  rcases eq_or_lt_of_le hP0 with hPz | hPpos
  · have hP : P = 0 := hPz.symm
    subst hP
    rw [Fval_comm]
    exact Fval_of_Q_zero hQpos hQ1
  rcases eq_or_lt_of_le hQ1 with hQh | hQlt
  · subst hQh; exact Fval_of_Q_half hP0 hP1
  rcases eq_or_lt_of_le hP1 with hPh | hPlt
  · subst hPh; rw [Fval_comm]; exact Fval_of_Q_half hQ0 hQ1
  rcases lt_trichotomy (min (2*P) (1 - 2*P)) (min (2*Q) (1 - 2*Q)) with h | h | h
  · exact Fval_of_thr_lt hPpos hPlt hQpos hQlt h
  · exact Fval_of_thr_eq hPpos hPlt hQpos hQlt h
  · rw [Fval_comm]; exact Fval_of_thr_lt hQpos hQlt hPpos hPlt h

/-! ## §4.6 From `ZMod m` to the real line -/

/-- The real representative `a.val / m ∈ [0,1)` of a Fourier index. -/
def rep (a : ZMod m) : ℝ := (a.val : ℝ) / m

/-- The distance from `a/m` to the nearest integer; `ρ(a) = 1/2 − ndz a`. -/
def ndz (a : ZMod m) : ℝ := nd1 (rep a)

lemma cast_m_pos : (0:ℝ) < (m:ℝ) := by
  have : (m:ℕ) ≠ 0 := NeZero.ne m
  exact_mod_cast Nat.pos_of_ne_zero this

omit [NeZero m] in
lemma rep_nonneg (a : ZMod m) : 0 ≤ rep a := by rw [rep]; positivity

lemma rep_lt_one (a : ZMod m) : rep a < 1 := by
  rw [rep, div_lt_one cast_m_pos]
  exact_mod_cast ZMod.val_lt a

omit [NeZero m] in
lemma ndz_nonneg (a : ZMod m) : 0 ≤ ndz a := nd1_nonneg _

omit [NeZero m] in
lemma ndz_le_half (a : ZMod m) : ndz a ≤ 1/2 := nd1_le_half _

lemma ndz_eq_min (a : ZMod m) : ndz a = min (rep a) (1 - rep a) :=
  nd1_of_Icc01 (rep_nonneg a) (rep_lt_one a).le

omit [NeZero m] in
lemma rho_eq_abs (a : ZMod m) : rho a = |rep a - 1/2| := rfl

lemma rho_eq_half_sub (a : ZMod m) : rho a = 1/2 - ndz a := by
  rw [rho_eq_abs, ndz_eq_min]
  rcases le_or_gt (rep a) (1/2) with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
  · rw [abs_of_pos (by linarith), min_eq_right (by linarith)]; ring

omit [NeZero m] in
/-- `τ(a) = cos (π ‖a/m‖)`: the trigonometric weight in terms of `ndz`. -/
lemma tau_eq_cos (a : ZMod m) : tau a = Real.cos (Real.pi * ndz a) := by
  rw [tau, mul_div_assoc, abs_cos_pi_eq]
  rfl

lemma ndz_eq_zero_iff (a : ZMod m) : ndz a = 0 ↔ a = 0 := by
  rw [ndz_eq_min]
  constructor
  · intro h
    have h1 : rep a = 0 := by
      rcases min_cases (rep a) (1 - rep a) with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he] at h; exact h
      · rw [he] at h; linarith [rep_lt_one a]
    have h2 : (a.val : ℝ) = 0 := by
      rw [rep, div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (ne_of_gt cast_m_pos)
    have h3 : a.val = 0 := by exact_mod_cast h2
    exact (ZMod.val_eq_zero a).mp h3
  · intro h
    subst h
    have h4 : rep (0 : ZMod m) = 0 := by
      show ((0 : ZMod m).val : ℝ)/m = 0
      rw [ZMod.val_zero]; simp
    rw [h4]; simp

/-- `a ↦ a.val/m` is additive modulo `ℤ`. -/
lemma rep_add (a b : ZMod m) : ∃ k : ℤ, rep (a + b) = rep a + rep b + k := by
  set q : ℕ := (a.val + b.val) / m with hq
  refine ⟨-(q : ℤ), ?_⟩
  have hm : (m:ℝ) ≠ 0 := ne_of_gt cast_m_pos
  have h : (a.val + b.val) % m + m * q = a.val + b.val := Nat.mod_add_div _ _
  have hR : ((((a.val + b.val) % m : ℕ)) : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (m:ℝ) * (q:ℝ) := by
    have h2 := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at h2
    linarith
  show ((a + b).val : ℝ)/(m:ℝ) = (a.val : ℝ)/(m:ℝ) + (b.val : ℝ)/(m:ℝ) + ((-(q:ℤ) : ℤ) : ℝ)
  rw [ZMod.val_add, hR]
  push_cast
  field_simp
  ring

lemma ndz_add (a b : ZMod m) : ndz (a + b) = nd1 (rep a + rep b) := by
  obtain ⟨k, hk⟩ := rep_add a b
  rw [ndz, hk, nd1_add_int]

lemma ndz_sub (a b : ZMod m) : ndz (a - b) = nd1 (rep a - rep b) := by
  obtain ⟨k, hk⟩ := rep_add (a - b) b
  rw [sub_add_cancel] at hk
  have h : rep (a - b) = rep a - rep b + (-k : ℤ) := by push_cast; linarith
  rw [ndz, h, nd1_add_int]

lemma ndz_two_mul (a : ZMod m) : ndz (2 * a) = min (2 * ndz a) (1 - 2 * ndz a) := by
  rw [two_mul, ndz_add, ← two_mul, nd1_double, ndz]

/-! ## §4.7 `mggC` in the coordinates `(‖z₂/m‖, ‖z₁/m‖)` -/

omit [NeZero m] in
/-- If `w` and `z` agree in the first coordinate, `rlt` compares only the second. -/
lemma rlt_snd {z w : Vtx m} (h1 : w.1 = z.1) : rlt z w ↔ rho z.2 < rho w.2 := by
  constructor
  · rintro ⟨-, -, h3 | h3⟩
    · rw [h1] at h3; exact absurd h3 (lt_irrefl _)
    · exact h3
  · exact fun h => ⟨le_of_eq (by rw [h1]), h.le, Or.inr h⟩

omit [NeZero m] in
/-- If `w` and `z` agree in the second coordinate, `rlt` compares only the first. -/
lemma rlt_fst {z w : Vtx m} (h2 : w.2 = z.2) : rlt z w ↔ rho z.1 < rho w.1 := by
  constructor
  · rintro ⟨-, -, h3 | h3⟩
    · exact h3
    · rw [h2] at h3; exact absurd h3 (lt_irrefl _)
  · exact fun h => ⟨h.le, le_of_eq (by rw [h2]), Or.inl h⟩

lemma gam_eq_wgt_snd {z w : Vtx m} (h1 : w.1 = z.1) : gam z w = wgt (ndz w.2) (ndz z.2) := by
  have e1 : rlt z w ↔ ndz w.2 < ndz z.2 := by
    rw [rlt_snd h1, rho_eq_half_sub, rho_eq_half_sub]
    constructor <;> intro h <;> linarith
  have e2 : rlt w z ↔ ndz z.2 < ndz w.2 := by
    rw [rlt_snd h1.symm, rho_eq_half_sub, rho_eq_half_sub]
    constructor <;> intro h <;> linarith
  unfold gam wgt
  by_cases h : ndz w.2 < ndz z.2
  · rw [ite_eq_left (e1.mpr h), ite_eq_left h]
  · by_cases h' : ndz z.2 < ndz w.2
    · rw [ite_eq_right (fun hc => h (e1.mp hc)), ite_eq_left (e2.mpr h'), ite_eq_right h, ite_eq_left h']
    · rw [ite_eq_right (fun hc => h (e1.mp hc)), ite_eq_right (fun hc => h' (e2.mp hc)), ite_eq_right h, ite_eq_right h']

lemma gam_eq_wgt_fst {z w : Vtx m} (h2 : w.2 = z.2) : gam z w = wgt (ndz w.1) (ndz z.1) := by
  have e1 : rlt z w ↔ ndz w.1 < ndz z.1 := by
    rw [rlt_fst h2, rho_eq_half_sub, rho_eq_half_sub]
    constructor <;> intro h <;> linarith
  have e2 : rlt w z ↔ ndz z.1 < ndz w.1 := by
    rw [rlt_fst h2.symm, rho_eq_half_sub, rho_eq_half_sub]
    constructor <;> intro h <;> linarith
  unfold gam wgt
  by_cases h : ndz w.1 < ndz z.1
  · rw [ite_eq_left (e1.mpr h), ite_eq_left h]
  · by_cases h' : ndz z.1 < ndz w.1
    · rw [ite_eq_right (fun hc => h (e1.mp hc)), ite_eq_left (e2.mpr h'), ite_eq_right h, ite_eq_left h']
    · rw [ite_eq_right (fun hc => h (e1.mp hc)), ite_eq_right (fun hc => h' (e2.mp hc)), ite_eq_right h, ite_eq_right h']

/-- The `S₂`-bracket of (2.9) equals the abstract bracket at `(‖z₂/m‖, ‖2z₁/m‖)`. -/
lemma bracket_S2 (z : Vtx m) :
    gam z (S2 z) + gam z (S2.symm z) = brk (ndz z.2) (ndz (2 * z.1)) := by
  rw [gam_eq_wgt_snd (z := z) (w := S2 z) (by simp),
    gam_eq_wgt_snd (z := z) (w := S2.symm z) (by simp)]
  simp only [S2_apply, S2_symm_apply]
  rw [ndz_sub, ndz_add]
  rcases nd1_pair (rep z.2) (rep (2 * z.1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2, brk]; exact add_comm _ _

/-- The `S₁`-bracket of (2.9) equals the abstract bracket at `(‖z₁/m‖, ‖2z₂/m‖)`. -/
lemma bracket_S1 (z : Vtx m) :
    gam z (S1 z) + gam z (S1.symm z) = brk (ndz z.1) (ndz (2 * z.2)) := by
  rw [gam_eq_wgt_fst (z := z) (w := S1 z) (by simp),
    gam_eq_wgt_fst (z := z) (w := S1.symm z) (by simp)]
  simp only [S1_apply, S1_symm_apply]
  rw [ndz_sub, ndz_add]
  rcases nd1_pair (rep z.1) (rep (2 * z.2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2, brk]; exact add_comm _ _

/-- `C(z) = Fval ‖z₂/m‖ ‖z₁/m‖`. -/
lemma mggC_eq_Fval (z : Vtx m) : mggC z = Fval (ndz z.2) (ndz z.1) := by
  rw [mggC, bracket_S1, bracket_S2, tau_eq_cos, tau_eq_cos, ndz_two_mul, ndz_two_mul, Fval]

/-- **(2.10)** of the Jimbo–Maruoka proof: for every nonzero
Fourier mode `z`, `C(z) ≤ 5√2/2`.

This is the two-variable trigonometric case inequality of the argument. The constant is
`5√2/2 = √((2√2)² + (3√2/2)²)`, the amplitude appearing in `cauchy_bound`; it is sharp, being
approached but not attained in the main case of `Fval_le`.

The proof runs through the change of variable `ρ(a) = 1/2 − ‖a/m‖` of
`rho_eq_half_sub`, where `‖·‖` is the distance to the nearest integer (`nd1`):

* `tau_eq_cos` — `τ(a) = cos(π‖a/m‖)`;
* `rlt_snd`/`rlt_fst` — because `S₂` fixes the first coordinate and `S₁` the second,
  the partial order `rlt` collapses to a *one-dimensional* comparison;
* `nd1_pair` — the two neighbours `z₂ ∓ 2z₁` sit, in some order, at distances
  `|P − s|` and `min (P+s) (1−P−s)` from the integers, where `P = ‖z₂/m‖` and
  `s = ‖2z₁/m‖`;
* `mggC_eq_Fval` — hence `C(z) = Fval P Q` with `P = ‖z₂/m‖`, `Q = ‖z₁/m‖`,
  `‖2z₁/m‖ = min (2Q) (1−2Q)` (`ndz_two_mul`);
* `brk_of_*` — each bracket takes one of the six values
  `{2√2, 1+√2, 3√2/2, 2, 1+√2/2, √2}`, according to the position of the shift size
  relative to the two thresholds `2P` and `1−2P`;
* `Fval_le` — the resulting finite case analysis.  The maximal bracket `2√2` occurs
  exactly when `min (2Q) (1−2Q) > 1 − 2P`, which forces the *other* bracket down to
  `3√2/2`; the two maxima are mutually exclusive, and `cauchy_bound` converts the
  remaining one-parameter family into the sharp constant `5√2/2`.

A fully machine-checked derivation of the same `5√2/2` bound exists in the Isabelle
AFP entry `Expander_Graphs`, where it is used to sharpen the `73/80` normalized constant of the
Hoory–Linial–Wigderson exposition. -/
lemma mggC_le (z : Vtx m) (hz : z ≠ 0) : mggC (m := m) z ≤ 5 * Real.sqrt 2 / 2 := by
  rw [mggC_eq_Fval]
  refine Fval_le (ndz_nonneg _) (ndz_le_half _) (ndz_nonneg _) (ndz_le_half _) ?_
  rintro ⟨h2, h1⟩
  exact hz (Prod.ext ((ndz_eq_zero_iff z.1).mp h1) ((ndz_eq_zero_iff z.2).mp h2))

/-- The `S₂`-half of the AM–GM step, after reindexing (the second term of (2.9)). -/
lemma sum_S2_reindex (F : Vtx m → ℝ) :
    (∑ z : Vtx m, tau z.1 * (gam (S2 z) z * F (S2 z) ^ 2))
      = ∑ z : Vtx m, tau z.1 * (gam z (S2.symm z) * F z ^ 2) := by
  rw [← Equiv.sum_comp (S2 (m := m))
    (fun w => tau w.1 * (gam w (S2.symm w) * F w ^ 2))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.symm_apply_apply]
  simp

/-- The `S₁`-half of the AM–GM step, after reindexing (the fourth term of (2.9)). -/
lemma sum_S1_reindex (F : Vtx m → ℝ) :
    (∑ z : Vtx m, tau z.2 * (gam (S1 z) z * F (S1 z) ^ 2))
      = ∑ z : Vtx m, tau z.2 * (gam z (S1.symm z) * F z ^ 2) := by
  rw [← Equiv.sum_comp (S1 (m := m))
    (fun w => tau w.2 * (gam w (S1.symm w) * F w ^ 2))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.symm_apply_apply]
  simp

omit [NeZero m] in
/-- Pointwise AM–GM with the `τ` weight, for the `S₂` term. -/
lemma amgm_S2 (F : Vtx m → ℝ) (z : Vtx m) :
    2 * (tau z.1 * (F z * F (S2 z)))
      ≤ tau z.1 * (gam z (S2 z) * F z ^ 2) + tau z.1 * (gam (S2 z) z * F (S2 z) ^ 2) := by
  have h := weighted_amgm (gam_pos (m := m) z (S2 z)) (gam_pos (m := m) (S2 z) z)
    (gam_mul_gam (m := m) z (S2 z)) (x := F z) (y := F (S2 z))
  nlinarith [mul_le_mul_of_nonneg_left h (tau_nonneg (m := m) z.1)]

omit [NeZero m] in
/-- Pointwise AM–GM with the `τ` weight, for the `S₁` term. -/
lemma amgm_S1 (F : Vtx m → ℝ) (z : Vtx m) :
    2 * (tau z.2 * (F z * F (S1 z)))
      ≤ tau z.2 * (gam z (S1 z) * F z ^ 2) + tau z.2 * (gam (S1 z) z * F (S1 z) ^ 2) := by
  have h := weighted_amgm (gam_pos (m := m) z (S1 z)) (gam_pos (m := m) (S1 z) z)
    (gam_mul_gam (m := m) z (S1 z)) (x := F z) (y := F (S1 z))
  nlinarith [mul_le_mul_of_nonneg_left h (tau_nonneg (m := m) z.2)]

/-- The AM–GM + reindexing step (2.8)–(2.9): the quadratic form is dominated by
`(1/2)·∑ C(z)·F(z)²`. -/
lemma sum_le_sum_mggC (F : Vtx m → ℝ) :
    2 * (∑ z : Vtx m, F z * (tau z.1 * F (S2 z) + tau z.2 * F (S1 z)))
      ≤ ∑ z : Vtx m, mggC z * F z ^ 2 := by
  have hsplit : (∑ z : Vtx m, F z * (tau z.1 * F (S2 z) + tau z.2 * F (S1 z)))
      = (∑ z : Vtx m, tau z.1 * (F z * F (S2 z)))
        + ∑ z : Vtx m, tau z.2 * (F z * F (S1 z)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h2 : 2 * (∑ z : Vtx m, tau z.1 * (F z * F (S2 z)))
      ≤ (∑ z : Vtx m, tau z.1 * (gam z (S2 z) * F z ^ 2))
        + ∑ z : Vtx m, tau z.1 * (gam (S2 z) z * F (S2 z) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => amgm_S2 F z
  have h1 : 2 * (∑ z : Vtx m, tau z.2 * (F z * F (S1 z)))
      ≤ (∑ z : Vtx m, tau z.2 * (gam z (S1 z) * F z ^ 2))
        + ∑ z : Vtx m, tau z.2 * (gam (S1 z) z * F (S1 z) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => amgm_S1 F z
  rw [sum_S2_reindex] at h2
  rw [sum_S1_reindex] at h1
  have hC : (∑ z : Vtx m, mggC z * F z ^ 2)
      = ((∑ z : Vtx m, tau z.1 * (gam z (S2 z) * F z ^ 2))
          + ∑ z : Vtx m, tau z.1 * (gam z (S2.symm z) * F z ^ 2))
        + ((∑ z : Vtx m, tau z.2 * (gam z (S1 z) * F z ^ 2))
          + ∑ z : Vtx m, tau z.2 * (gam z (S1.symm z) * F z ^ 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by simp only [mggC]; ring
  rw [hsplit, hC]
  linarith [h1, h2]

/-- **The Fourier-side estimate (2.5)**: for any nonnegative `F` vanishing at the
zero mode,
`∑_z F(z)·[τ(z₁)F(S₂z) + τ(z₂)F(S₁z)] ≤ (5√2/4)·∑_z F(z)²`.

The proof combines `sum_le_sum_mggC` with `mggC_le` (2.10). -/
lemma fourierSide_bound (F : Vtx m → ℝ) (hF0 : F 0 = 0) :
    (∑ z : Vtx m, F z * (tau z.1 * F (S2 z) + tau z.2 * F (S1 z)))
      ≤ (5 * Real.sqrt 2 / 4) * ∑ z : Vtx m, F z ^ 2 := by
  have hptwise : ∀ z : Vtx m, mggC (m := m) z * F z ^ 2 ≤ (5 * Real.sqrt 2 / 2) * F z ^ 2 := by
    intro z
    by_cases hz : z = 0
    · subst hz; rw [hF0]; simp
    · exact mul_le_mul_of_nonneg_right (mggC_le z hz) (sq_nonneg _)
  have hsum : (∑ z : Vtx m, mggC (m := m) z * F z ^ 2)
      ≤ (5 * Real.sqrt 2 / 2) * ∑ z : Vtx m, F z ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => hptwise z
  have := sum_le_sum_mggC F
  linarith [this, hsum]


/-! ## §5. The operator bounds (2.11)–(2.12)

Everything here is stated for the *phased* half-operator
`Q_{α,β} = α(H₀+H₁) + β(V₀+V₁)` with `|α| = |β| = 1`, because the estimate
starts by taking absolute values, so unit phases are invisible to it.  This is
exactly the observation that `PCP.DinurReingold.MGG.Lift` exploits for the `ZMod 5`
lift, where `α = ζ^t` and `β = ζ^{2t}`.  Taking `α = β = 1` gives `Q` itself. -/

lemma mggDFT_smul (α : ℂ) (f : Vtx m → ℂ) (z : Vtx m) :
    mggDFT (fun x => α * f x) z = α * mggDFT f z := by
  rw [mggDFT, mggDFT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma mggDFT_zero_mode (f : Vtx m → ℂ) : mggDFT f 0 = ∑ x : Vtx m, f x := by
  rw [mggDFT]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- The phased positive half `Q_{α,β} = α(H₀+H₁) + β(V₀+V₁)`. -/
def QopPh (α β : ℂ) (f : Vtx m → ℂ) : Vtx m → ℂ :=
  fun x => α * (f (genH0 x) + f (genH1 x)) + β * (f (genV0 x) + f (genV1 x))

omit [NeZero m] in
lemma QopPh_one_one (f : Vtx m → ℂ) : QopPh 1 1 f = Qop f := by
  funext x; simp [QopPh, Qop]; ring

/-- **(4.2)/(2.3) with phases**:
`Q̂_{α,β}f(u,v) = α(1+ω^u) f̂(S₂(u,v)) + β(1+ω^v) f̂(S₁(u,v))`. -/
lemma mggDFT_QopPh (α β : ℂ) (f : Vtx m → ℂ) (z : Vtx m) :
    mggDFT (QopPh α β f) z
      = α * ((1 + ch z.1) * mggDFT f (S2 z)) + β * ((1 + ch z.2) * mggDFT f (S1 z)) := by
  have e1 : (QopPh α β f) = (fun x : Vtx m =>
      (fun p : Vtx m => α * ((fun q : Vtx m => f (genH0 q) + f (genH1 q)) p)) x
      + (fun p : Vtx m => β * ((fun q : Vtx m => f (genV0 q) + f (genV1 q)) p)) x) := rfl
  rw [e1, mggDFT_add,
    mggDFT_smul α (fun q : Vtx m => f (genH0 q) + f (genH1 q)),
    mggDFT_smul β (fun q : Vtx m => f (genV0 q) + f (genV1 q)),
    mggDFT_add, mggDFT_add]
  have h0 : mggDFT (fun p => f (genH0 p)) z = mggDFT f (z.1, z.2 - 2 * z.1) := by
    rw [genH0, mggDFT_shearX]; simp
  have h1 : mggDFT (fun p => f (genH1 p)) z = ch z.1 * mggDFT f (z.1, z.2 - 2 * z.1) := by
    rw [genH1, mggDFT_shearX]; simp
  have h2 : mggDFT (fun p => f (genV0 p)) z = mggDFT f (z.1 - 2 * z.2, z.2) := by
    rw [genV0, mggDFT_shearY]; simp
  have h3 : mggDFT (fun p => f (genV1 p)) z = ch z.2 * mggDFT f (z.1 - 2 * z.2, z.2) := by
    rw [genV1, mggDFT_shearY]; simp
  rw [h0, h1, h2, h3, S1_apply, S2_apply]
  ring

/-- The pointwise Fourier-coefficient bound following from (2.4). -/
lemma abs_mggDFT_QopPh_le {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (f : Vtx m → ℂ) (z : Vtx m) :
    ‖mggDFT (QopPh α β f) z‖
      ≤ 2 * (tau z.1 * ‖mggDFT f (S2 z)‖ + tau z.2 * ‖mggDFT f (S1 z)‖) := by
  rw [mggDFT_QopPh]
  have hstep : ‖α * ((1 + ch z.1) * mggDFT f (S2 z)) + β * ((1 + ch z.2) * mggDFT f (S1 z))‖
      ≤ ‖α * ((1 + ch z.1) * mggDFT f (S2 z))‖ + ‖β * ((1 + ch z.2) * mggDFT f (S1 z))‖ :=
    norm_add_le _ _
  have heq : ‖α * ((1 + ch (m := m) z.1) * mggDFT f (S2 z))‖
        + ‖β * ((1 + ch (m := m) z.2) * mggDFT f (S1 z))‖
      = 2 * (tau z.1 * ‖mggDFT f (S2 z)‖ + tau z.2 * ‖mggDFT f (S1 z)‖) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hα, hβ, abs_one_add_ch, abs_one_add_ch]
    ring
  rw [heq] at hstep
  linarith

/-- **(2.11)/(4.3)** — the main operator bound.  For mean-zero `f` and unit phases
`α, β`, `|⟨f, Q_{α,β} f⟩| ≤ (5√2/2)·‖f‖²`. -/
theorem abs_inn_QopPh_le {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (f : Vtx m → ℂ) (hf : ∑ x : Vtx m, f x = 0) :
    ‖inn f (QopPh α β f)‖ ≤ (5 * Real.sqrt 2 / 2) * nrm2 f := by
  have hm0 : (0:ℝ) < (m : ℝ) := by
    have : (m : ℕ) ≠ 0 := NeZero.ne m
    exact_mod_cast Nat.pos_of_ne_zero this
  have hm2 : (0:ℝ) < (m : ℝ) ^ 2 := by positivity
  have hF0 : ‖mggDFT f 0‖ = 0 := by rw [mggDFT_zero_mode, hf, norm_zero]
  have hplan : ((m : ℝ) ^ 2) * ‖inn f (QopPh α β f)‖
      = ‖∑ z : Vtx m, conj (mggDFT f z) * mggDFT (QopPh α β f) z‖ := by
    rw [mggPlancherel, norm_mul]
    congr 1
    simp
  have hbound : ‖∑ z : Vtx m, conj (mggDFT f z) * mggDFT (QopPh α β f) z‖
      ≤ 2 * ∑ z : Vtx m,
          ‖mggDFT f z‖ * (tau z.1 * ‖mggDFT f (S2 z)‖ + tau z.2 * ‖mggDFT f (S1 z)‖) := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [norm_mul, Complex.norm_conj]
    have hb := abs_mggDFT_QopPh_le hα hβ f z
    have := mul_le_mul_of_nonneg_left hb (norm_nonneg (mggDFT f z))
    nlinarith [this, norm_nonneg (mggDFT f z)]
  have hfs := fourierSide_bound (m := m) (fun z => ‖mggDFT f z‖) hF0
  have hpars := mggParseval (m := m) f
  have hchain : ((m : ℝ) ^ 2) * ‖inn f (QopPh α β f)‖
      ≤ ((m : ℝ) ^ 2) * ((5 * Real.sqrt 2 / 2) * nrm2 f) := by
    rw [hplan]
    refine hbound.trans ?_
    rw [hpars] at hfs
    calc 2 * ∑ z : Vtx m,
          ‖mggDFT f z‖ * (tau z.1 * ‖mggDFT f (S2 z)‖ + tau z.2 * ‖mggDFT f (S1 z)‖)
        ≤ 2 * (5 * Real.sqrt 2 / 4 * ((m : ℝ) ^ 2 * nrm2 f)) := by linarith
      _ = ((m : ℝ) ^ 2) * ((5 * Real.sqrt 2 / 2) * nrm2 f) := by ring
  exact le_of_mul_le_mul_left hchain hm2

/-- **(2.11)** for `Q` itself. -/
theorem abs_inn_Qop_le (f : Vtx m → ℂ) (hf : ∑ x : Vtx m, f x = 0) :
    ‖inn f (Qop f)‖ ≤ (5 * Real.sqrt 2 / 2) * nrm2 f := by
  have := abs_inn_QopPh_le (m := m) (α := 1) (β := 1) (by simp) (by simp) f hf
  rwa [QopPh_one_one] at this

/-! ### From `Q` to the full adjacency operator `A = Q + Q*` -/

/-- Reindexing identity: `∑_x conj(f x)·f(e⁻¹x) = conj (∑_x conj(f x)·f(e x))`. -/
lemma sum_conj_comp_symm (f : Vtx m → ℂ) (e : Vtx m ≃ Vtx m) :
    (∑ x : Vtx m, conj (f x) * f (e.symm x)) = conj (∑ x : Vtx m, conj (f x) * f (e x)) := by
  rw [map_sum, ← Equiv.sum_comp e (fun x => conj (f x) * f (e.symm x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply, map_mul, Complex.conj_conj]
  ring

/-- `⟨f, Q*f⟩ = conj ⟨f, Qf⟩`: `Q*` really is the adjoint of `Q`. -/
lemma inn_Qstar (f : Vtx m → ℂ) : inn f (Qstar f) = conj (inn f (Qop f)) := by
  have hsplit : ∀ (g0 g1 g2 g3 : Vtx m ≃ Vtx m),
      (∑ x : Vtx m, conj (f x) * (f (g0 x) + f (g1 x) + f (g2 x) + f (g3 x)))
        = (∑ x : Vtx m, conj (f x) * f (g0 x)) + (∑ x : Vtx m, conj (f x) * f (g1 x))
          + (∑ x : Vtx m, conj (f x) * f (g2 x)) + (∑ x : Vtx m, conj (f x) * f (g3 x)) := by
    intro g0 g1 g2 g3
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hL : inn f (Qstar f)
      = (∑ x : Vtx m, conj (f x) * f (genH0.symm x))
        + (∑ x : Vtx m, conj (f x) * f (genH1.symm x))
        + (∑ x : Vtx m, conj (f x) * f (genV0.symm x))
        + (∑ x : Vtx m, conj (f x) * f (genV1.symm x)) := by
    rw [inn, ← hsplit genH0.symm genH1.symm genV0.symm genV1.symm]
    rfl
  have hR : inn f (Qop f)
      = (∑ x : Vtx m, conj (f x) * f (genH0 x))
        + (∑ x : Vtx m, conj (f x) * f (genH1 x))
        + (∑ x : Vtx m, conj (f x) * f (genV0 x))
        + (∑ x : Vtx m, conj (f x) * f (genV1 x)) := by
    rw [inn, ← hsplit genH0 genH1 genV0 genV1]
    rfl
  rw [hL, hR, sum_conj_comp_symm f genH0, sum_conj_comp_symm f genH1,
    sum_conj_comp_symm f genV0, sum_conj_comp_symm f genV1]
  simp only [map_add]

/-- **(2.12)** — the full MGG adjacency bound: for mean-zero `f`,
`|⟨f, Af⟩| ≤ 5√2 · ‖f‖²`.  Since the degree is `8`, this is the normalized
spectral bound `θ(MGG) ≤ 5√2/8 ≈ 0.884`. -/
theorem abs_inn_Aop_le (f : Vtx m → ℂ) (hf : ∑ x : Vtx m, f x = 0) :
    ‖inn f (Aop f)‖ ≤ 5 * Real.sqrt 2 * nrm2 f := by
  have hA : inn f (Aop f) = inn f (Qop f) + conj (inn f (Qop f)) := by
    rw [← inn_Qstar, inn, inn, inn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    show conj (f x) * (Qop f x + Qstar f x) = conj (f x) * Qop f x + conj (f x) * Qstar f x
    ring
  rw [hA]
  have h1 : ‖inn f (Qop f) + conj (inn f (Qop f))‖
      ≤ ‖inn f (Qop f)‖ + ‖conj (inn f (Qop f))‖ := norm_add_le _ _
  rw [Complex.norm_conj] at h1
  have h2 := abs_inn_Qop_le (m := m) f hf
  linarith

/-- The normalized form of (2.12): `|⟨f,Af⟩| ≤ (5√2/8)·8·‖f‖²`, i.e. the normalized
adjacency operator `A/8` has numerical radius at most `5√2/8` on mean-zero vectors. -/
theorem abs_inn_Aop_le_normalized (f : Vtx m → ℂ) (hf : ∑ x : Vtx m, f x = 0) :
    ‖inn f (Aop f)‖ ≤ (5 * Real.sqrt 2 / 8) * (8 * nrm2 f) := by
  have := abs_inn_Aop_le (m := m) f hf
  linarith


/-! ### The phased full operator `A_{α,β} = Q_{α,β} + Q_{α,β}*` (used for the `ZMod 5` lift) -/

/-- The phased negative half `Q*_{α,β} = ᾱ(H₀⁻¹+H₁⁻¹) + β̄(V₀⁻¹+V₁⁻¹)`. -/
def QstarPh (α β : ℂ) (f : Vtx m → ℂ) : Vtx m → ℂ :=
  fun x => conj α * (f (genH0.symm x) + f (genH1.symm x))
    + conj β * (f (genV0.symm x) + f (genV1.symm x))

/-- **(4.1)** The phased full adjacency operator
`A_t = ζ^t(H₀+H₁) + ζ^{−t}(H₀⁻¹+H₁⁻¹) + ζ^{2t}(V₀+V₁) + ζ^{−2t}(V₀⁻¹+V₁⁻¹)`,
written with `α = ζ^t`, `β = ζ^{2t}`. -/
def AopPh (α β : ℂ) (f : Vtx m → ℂ) : Vtx m → ℂ :=
  fun x => QopPh α β f x + QstarPh α β f x

/-- `Q*_{α,β}` really is the adjoint of `Q_{α,β}`: `⟨f, Q*f⟩ = conj ⟨f, Qf⟩`. -/
lemma inn_QstarPh (α β : ℂ) (f : Vtx m → ℂ) :
    inn f (QstarPh α β f) = conj (inn f (QopPh α β f)) := by
  have hexpand : ∀ (a b : ℂ) (g0 g1 g2 g3 : Vtx m ≃ Vtx m),
      (∑ x : Vtx m, conj (f x) * (a * (f (g0 x) + f (g1 x)) + b * (f (g2 x) + f (g3 x))))
        = a * ((∑ x : Vtx m, conj (f x) * f (g0 x)) + ∑ x : Vtx m, conj (f x) * f (g1 x))
          + b * ((∑ x : Vtx m, conj (f x) * f (g2 x))
            + ∑ x : Vtx m, conj (f x) * f (g3 x)) := by
    intro a b g0 g1 g2 g3
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hL : inn f (QstarPh α β f)
      = conj α * ((∑ x : Vtx m, conj (f x) * f (genH0.symm x))
          + ∑ x : Vtx m, conj (f x) * f (genH1.symm x))
        + conj β * ((∑ x : Vtx m, conj (f x) * f (genV0.symm x))
          + ∑ x : Vtx m, conj (f x) * f (genV1.symm x)) := by
    rw [inn, ← hexpand (conj α) (conj β) genH0.symm genH1.symm genV0.symm genV1.symm]
    rfl
  have hR : inn f (QopPh α β f)
      = α * ((∑ x : Vtx m, conj (f x) * f (genH0 x))
          + ∑ x : Vtx m, conj (f x) * f (genH1 x))
        + β * ((∑ x : Vtx m, conj (f x) * f (genV0 x))
          + ∑ x : Vtx m, conj (f x) * f (genV1 x)) := by
    rw [inn, ← hexpand α β genH0 genH1 genV0 genV1]
    rfl
  rw [hL, hR, sum_conj_comp_symm f genH0, sum_conj_comp_symm f genH1,
    sum_conj_comp_symm f genV0, sum_conj_comp_symm f genV1]
  simp only [map_add, map_mul]

/-- **(4.3)** — the phased full-operator bound: for mean-zero `f` and unit phases,
`|⟨f, A_{α,β} f⟩| ≤ 5√2·‖f‖²`.  `PCP.DinurReingold.MGG.Lift` applies this on each of the five
`ZMod 5`-character fibres, with `α = ζ^t` and `β = ζ^{2t}`. -/
theorem abs_inn_AopPh_le {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (f : Vtx m → ℂ) (hf : ∑ x : Vtx m, f x = 0) :
    ‖inn f (AopPh α β f)‖ ≤ 5 * Real.sqrt 2 * nrm2 f := by
  have hA : inn f (AopPh α β f)
      = inn f (QopPh α β f) + conj (inn f (QopPh α β f)) := by
    rw [← inn_QstarPh, inn, inn, inn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    show conj (f x) * (QopPh α β f x + QstarPh α β f x)
      = conj (f x) * QopPh α β f x + conj (f x) * QstarPh α β f x
    ring
  rw [hA]
  have h1 : ‖inn f (QopPh α β f) + conj (inn f (QopPh α β f))‖
      ≤ ‖inn f (QopPh α β f)‖ + ‖conj (inn f (QopPh α β f))‖ := norm_add_le _ _
  rw [Complex.norm_conj] at h1
  have h2 := abs_inn_QopPh_le (m := m) hα hβ f hf
  linarith

end

end MGG
end
end PCP.DinurReingold
