import Invariance.Mossel.LongCode.RealFourierBasis
import Invariance.Mossel.LongCode.InfluenceMonotonicity

/-!
# Translating long-code influences into Mossel coefficient influences

`UniqueGames.longCodeLowDegreeInfluence` measures low-degree influence with
the *complex* additive characters of `(Fin R → ZMod q)`.  The Mossel
coefficient API (`Invariance.Mossel.MultilinearCoefficientModel.lowDegreeInfluence`)
measures it with the *real* orthonormal ensemble
`Invariance.Mossel.longCodeRealCompleteFourierEnsemble`.

This file proves that the two agree.  The proof is a block-by-block Parseval
comparison: for each support set `S ⊆ Fin R` both influence sums restricted to
multi-indices with support `S` are equal to the same double average against the
"active" one-coordinate kernel

  `K(u,v) = q * [u = v] - 1 = (∑_{b ≠ 0} conj χ_b(u) χ_b(v)) = (∑_{a ≠ 0} B_a(u) B_a(v))`,

where the first description is the complex character description and the second
is the description in any *complete* real orthonormal ensemble for the uniform
mass.  Nothing about the specific shape of the real basis is used beyond
completeness, orthonormality and `basis 0 = 1`.
-/

namespace Invariance.Mossel

open UniqueGames
open scoped BigOperators
open scoped ComplexConjugate
open Probability

noncomputable section

/-! ## The combinatorial core: summing a product over one support fiber -/

/--
Summing a coordinatewise product over all multi-indices whose "active support"
is exactly `S` factorizes as a product over `S` of the active one-coordinate
sums.  The factors outside `S` are `1` by hypothesis `hg`.
-/
theorem sum_filter_activeSupport_eq_prod_active_sum
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CommRing A]
    (z : κ) (g : ι → κ → A)
    (hg : ∀ i : ι, g i z = 1) (S : Finset ι) :
    (∑ σ ∈ Finset.univ.filter
          (fun σ : ι → κ => Finset.univ.filter (fun i : ι => σ i ≠ z) = S),
        ∏ i : ι, g i (σ i))
      =
    ∏ i ∈ S, ∑ b ∈ Finset.univ.filter (fun b : κ => b ≠ z), g i b := by
  classical
  set T : ι → Finset κ :=
    fun i => if i ∈ S then Finset.univ.filter (fun b : κ => b ≠ z) else {z} with hT
  have hfin :
      Finset.univ.filter
          (fun σ : ι → κ => Finset.univ.filter (fun i : ι => σ i ≠ z) = S)
        = Fintype.piFinset T := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hσ i
      by_cases hi : i ∈ S
      · have hne : σ i ≠ z := by
          have : i ∈ Finset.univ.filter (fun i : ι => σ i ≠ z) := by
            rw [hσ]; exact hi
          simpa using this
        simp [hT, hi, hne]
      · have heq : σ i = z := by
          by_contra hne
          have : i ∈ Finset.univ.filter (fun i : ι => σ i ≠ z) := by
            simp [hne]
          rw [hσ] at this
          exact hi this
        simp [hT, hi, heq]
    · intro hσ
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S
      · have := hσ i
        rw [hT] at this
        simp only [hi, ite_true] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [hi, this]
      · have := hσ i
        rw [hT] at this
        simp only [hi, ite_false, Finset.mem_singleton] at this
        simp [hi, this]
  have hps :
      (∏ i : ι, ∑ b ∈ T i, g i b)
        = ∑ σ ∈ Fintype.piFinset T, ∏ i : ι, g i (σ i) :=
    Finset.prod_univ_sum (R := A) (κ := fun _ : ι => κ) T (fun i (b : κ) => g i b)
  rw [hfin, ← hps]
  have hfac : ∀ i : ι,
      (∑ b ∈ T i, g i b)
        = if i ∈ S then (∑ b ∈ Finset.univ.filter (fun b : κ => b ≠ z), g i b) else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hT, hi, hg i]
  calc
    (∏ i : ι, ∑ b ∈ T i, g i b)
        = ∏ i : ι,
            (if i ∈ S then
              (∑ b ∈ Finset.univ.filter (fun b : κ => b ≠ z), g i b) else 1) :=
          Finset.prod_congr rfl (fun i _ => hfac i)
    _ = ∏ i ∈ S, ∑ b ∈ Finset.univ.filter (fun b : κ => b ≠ z), g i b := by
          rw [Finset.prod_ite_mem]
          simp

/-! ## The one-coordinate active kernel and the block mass -/

/--
The active one-coordinate kernel `K(u,v) = q·[u = v] − 1` on `LongCodeValue q`.

It is simultaneously the sum over nonzero complex characters and the sum over
nonconstant vectors of a complete real orthonormal ensemble for the uniform
mass; see `sum_active_conj_longCodeValueChar_mul` and, for the real Fourier
basis, `sum_active_longCodeRealFourierBasis_mul`.
-/
def longCodeActiveKernel {q : ℕ} [NeZero q] (u v : LongCodeValue q) : ℝ :=
  (if u = v then (Fintype.card (LongCodeValue q) : ℝ) else 0) - 1

/--
The energy of `h` in the block of multi-indices with active support exactly `S`.
-/
def longCodeBlockMass {q R : ℕ} [NeZero q]
    (h : LongCodeRealFunc q R) (S : Finset (Fin R)) : ℝ :=
  ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹) ^ (2 : ℕ) *
    ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
      h x * h y * ∏ i ∈ S, longCodeActiveKernel (q := q) (x i) (y i)

/-! ## Complex-character side -/

theorem longCodeChar_eq_prod_longCodeValueChar
    {q R : ℕ} [NeZero q] (α x : LongCodePoint q R) :
    longCodeChar (q := q) (R := R) α x
      = ∏ i : Fin R, longCodeValueChar (q := q) (α i) (x i) := rfl

theorem conj_longCodeChar_mul_longCodeChar_eq_prod
    {q R : ℕ} [NeZero q] (α x y : LongCodePoint q R) :
    conj (longCodeChar (q := q) (R := R) α x) *
        longCodeChar (q := q) (R := R) α y
      =
    ∏ i : Fin R,
      (conj (longCodeValueChar (q := q) (α i) (x i)) *
        longCodeValueChar (q := q) (α i) (y i)) := by
  rw [longCodeChar_eq_prod_longCodeValueChar,
    longCodeChar_eq_prod_longCodeValueChar, map_prod, ← Finset.prod_mul_distrib]

/-- The nonzero-character sum is the active one-coordinate kernel. -/
theorem sum_active_conj_longCodeValueChar_mul
    {q : ℕ} [NeZero q] (u v : LongCodeValue q) :
    (∑ b ∈ Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0),
        conj (longCodeValueChar (q := q) b u) * longCodeValueChar (q := q) b v)
      = ((longCodeActiveKernel (q := q) u v : ℝ) : ℂ) := by
  classical
  have hfull := sum_conj_longCodeValueChar_mul_eq_ite (q := q) v u
  have hzero :
      conj (longCodeValueChar (q := q) 0 u) * longCodeValueChar (q := q) 0 v
        = 1 := by
    simp [longCodeValueChar]
  have herase :
      Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0)
        = Finset.univ.erase (0 : LongCodeValue q) := by
    ext b
    simp [Finset.mem_erase]
  rw [herase, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : LongCodeValue q)),
    hfull, hzero]
  unfold longCodeActiveKernel
  by_cases huv : u = v
  · subst huv
    simp
  · have hvu : ¬ (v = u) := fun hc => huv hc.symm
    simp [huv, hvu]

/--
Block Parseval, complex-character side: the total Fourier mass of `h` on
multi-indices with support exactly `S` is the block mass.
-/
theorem sum_normSq_longCodeFourierCoeffReal_support_eq_blockMass
    {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (S : Finset (Fin R)) :
    (∑ α ∈ Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeSupport (q := q) α = S),
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
      = longCodeBlockMass (q := q) (R := R) h S := by
  classical
  set N : ℂ := (Fintype.card (LongCodePoint q R) : ℂ) with hN
  have hconjN : (starRingEnd ℂ) N⁻¹ = N⁻¹ := by
    rw [hN, map_inv₀]
    simp
  -- pointwise expansion of a single squared Fourier coefficient
  have hpoint :
      ∀ α : LongCodePoint q R,
        ((Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) : ℝ) : ℂ)
          =
        N⁻¹ * N⁻¹ *
          ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
            ((h x : ℂ) * (h y : ℂ)) *
              (conj (longCodeChar (q := q) (R := R) α x) *
                longCodeChar (q := q) (R := R) α y) := by
    intro α
    have hc :
        longCodeFourierCoeffReal (q := q) (R := R) h α
          = N⁻¹ * ∑ x : LongCodePoint q R,
              (h x : ℂ) * conj (longCodeChar (q := q) (R := R) α x) := rfl
    have hconjc :
        conj (longCodeFourierCoeffReal (q := q) (R := R) h α)
          = N⁻¹ * ∑ y : LongCodePoint q R,
              (h y : ℂ) * longCodeChar (q := q) (R := R) α y := by
      rw [hc, map_mul, hconjN, map_sum]
      refine congrArg _ (Finset.sum_congr rfl ?_)
      intro y _hy
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [← Complex.mul_conj, hconjc, hc]
    rw [show
        (N⁻¹ * ∑ x : LongCodePoint q R,
            (h x : ℂ) * conj (longCodeChar (q := q) (R := R) α x)) *
          (N⁻¹ * ∑ y : LongCodePoint q R,
            (h y : ℂ) * longCodeChar (q := q) (R := R) α y)
          =
        N⁻¹ * N⁻¹ *
          ((∑ x : LongCodePoint q R,
              (h x : ℂ) * conj (longCodeChar (q := q) (R := R) α x)) *
            (∑ y : LongCodePoint q R,
              (h y : ℂ) * longCodeChar (q := q) (R := R) α y)) from by ring]
    refine congrArg _ ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  -- the fiber sum of characters is the product of active kernels over `S`
  have hfiber :
      ∀ x y : LongCodePoint q R,
        (∑ α ∈ Finset.univ.filter
            (fun α : LongCodePoint q R => longCodeSupport (q := q) α = S),
            conj (longCodeChar (q := q) (R := R) α x) *
              longCodeChar (q := q) (R := R) α y)
          = ∏ i ∈ S, ((longCodeActiveKernel (q := q) (x i) (y i) : ℝ) : ℂ) := by
    intro x y
    have hrw :
        (∑ α ∈ Finset.univ.filter
            (fun α : LongCodePoint q R => longCodeSupport (q := q) α = S),
            conj (longCodeChar (q := q) (R := R) α x) *
              longCodeChar (q := q) (R := R) α y)
          =
        ∑ α ∈ Finset.univ.filter
            (fun α : LongCodePoint q R =>
              Finset.univ.filter (fun i : Fin R => α i ≠ 0) = S),
          ∏ i : Fin R,
            (conj (longCodeValueChar (q := q) (α i) (x i)) *
              longCodeValueChar (q := q) (α i) (y i)) := by
      simp only [longCodeSupport]
      exact Finset.sum_congr rfl fun α _ =>
        conj_longCodeChar_mul_longCodeChar_eq_prod α x y
    rw [hrw,
      sum_filter_activeSupport_eq_prod_active_sum (z := (0 : LongCodeValue q))
        (g := fun (i : Fin R) (b : LongCodeValue q) =>
          conj (longCodeValueChar (q := q) b (x i)) *
            longCodeValueChar (q := q) b (y i))
        (fun _i => by simp [longCodeValueChar]) S]
    exact Finset.prod_congr rfl fun i _ =>
      sum_active_conj_longCodeValueChar_mul (q := q) (x i) (y i)
  -- assemble in `ℂ` and descend
  have hcast :
      ((∑ α ∈ Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeSupport (q := q) α = S),
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) : ℝ) : ℂ)
        = ((longCodeBlockMass (q := q) (R := R) h S : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc
      (∑ α ∈ Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeSupport (q := q) α = S),
          ((Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) : ℝ) : ℂ))
          =
        ∑ α ∈ Finset.univ.filter
            (fun α : LongCodePoint q R => longCodeSupport (q := q) α = S),
          N⁻¹ * N⁻¹ *
            ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
              ((h x : ℂ) * (h y : ℂ)) *
                (conj (longCodeChar (q := q) (R := R) α x) *
                  longCodeChar (q := q) (R := R) α y) :=
          Finset.sum_congr rfl fun α _ => hpoint α
      _ = N⁻¹ * N⁻¹ *
            ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
              ((h x : ℂ) * (h y : ℂ)) *
                ∏ i ∈ S, ((longCodeActiveKernel (q := q) (x i) (y i) : ℝ) : ℂ) := by
          rw [← Finset.mul_sum]
          refine congrArg _ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro y _hy
          rw [← hfiber x y, Finset.mul_sum]
      _ = ((longCodeBlockMass (q := q) (R := R) h S : ℝ) : ℂ) := by
          unfold longCodeBlockMass
          rw [hN]
          push_cast
          ring
  exact_mod_cast hcast

/-! ## Real complete-ensemble side -/

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
variable {Pm : FiniteProbabilityMass Ω}

/--
Reproducing kernel of a complete finite orthonormal ensemble: applying
completeness to a point indicator shows that the basis sum reproduces the
point mass.
-/
theorem weight_mul_sum_basis_mul_basis
    (E : CompleteFiniteOrthonormalEnsemble Pm m) (x y : Ω) :
    Pm.weight y * ∑ a : Fin (m + 1), E.ensemble.basis a y * E.ensemble.basis a x
      = if x = y then 1 else 0 := by
  classical
  have h := congrFun (E.complete (fun ω : Ω => if ω = y then (1 : ℝ) else 0)) x
  have havg : ∀ a : Fin (m + 1),
      Pm.avg (fun ω : Ω => (if ω = y then (1 : ℝ) else 0) * E.ensemble.basis a ω)
        = Pm.weight y * E.ensemble.basis a y := by
    intro a
    unfold FiniteProbabilityMass.avg
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _hb hby
      simp [hby]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  have hlin :
      (∑ a : Fin (m + 1),
          Pm.avg (fun ω : Ω =>
            (if ω = y then (1 : ℝ) else 0) * E.ensemble.basis a ω) *
              E.ensemble.basis a x)
        = if x = y then 1 else 0 := h
  calc
    Pm.weight y * ∑ a : Fin (m + 1), E.ensemble.basis a y * E.ensemble.basis a x
        = ∑ a : Fin (m + 1),
            (Pm.weight y * E.ensemble.basis a y) * E.ensemble.basis a x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin (m + 1),
          Pm.avg (fun ω : Ω =>
            (if ω = y then (1 : ℝ) else 0) * E.ensemble.basis a ω) *
              E.ensemble.basis a x :=
          Finset.sum_congr rfl fun a _ => by rw [havg a]
    _ = if x = y then 1 else 0 := hlin

end CompleteFiniteOrthonormalEnsemble

/--
The nonconstant part of the real long-code Fourier basis reproduces the same
active one-coordinate kernel as the nonzero complex characters.
-/
theorem sum_active_longCodeRealFourierBasis_mul
    {q : ℕ} [NeZero q] (u v : LongCodeValue q) :
    (∑ a ∈ Finset.univ.filter
        (fun a : Fin (longCodeRealFourierBasisDim q + 1) => a ≠ 0),
        longCodeRealFourierBasis (q := q) a u *
          longCodeRealFourierBasis (q := q) a v)
      = longCodeActiveKernel (q := q) u v := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card (LongCodeValue q) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := LongCodeValue q)
  have hcard_ne : (Fintype.card (LongCodeValue q) : ℝ) ≠ 0 := ne_of_gt hcard
  have hker :=
    CompleteFiniteOrthonormalEnsemble.weight_mul_sum_basis_mul_basis
      (longCodeRealCompleteFourierEnsemble q) v u
  have hweight :
      (FiniteProbabilityMass.longCodeValueUniformMass q).weight u
        = (Fintype.card (LongCodeValue q) : ℝ)⁻¹ := rfl
  have hbasis :
      ∀ a : Fin (longCodeRealFourierBasisDim q + 1),
        (longCodeRealCompleteFourierEnsemble q).ensemble.basis a
          = longCodeRealFourierBasis (q := q) a := fun _ => rfl
  have hfull :
      (∑ a : Fin (longCodeRealFourierBasisDim q + 1),
          longCodeRealFourierBasis (q := q) a u *
            longCodeRealFourierBasis (q := q) a v)
        = if v = u then (Fintype.card (LongCodeValue q) : ℝ) else 0 := by
    rw [hweight] at hker
    simp only [hbasis] at hker
    field_simp at hker
    by_cases huv : v = u
    · subst huv
      simpa using hker
    · simpa [huv] using hker
  have hzero :
      longCodeRealFourierBasis (q := q)
          (0 : Fin (longCodeRealFourierBasisDim q + 1)) u *
        longCodeRealFourierBasis (q := q)
          (0 : Fin (longCodeRealFourierBasisDim q + 1)) v = 1 := by
    rw [longCodeRealFourierBasis_zero]
    norm_num
  have herase :
      Finset.univ.filter
          (fun a : Fin (longCodeRealFourierBasisDim q + 1) => a ≠ 0)
        = Finset.univ.erase (0 : Fin (longCodeRealFourierBasisDim q + 1)) := by
    ext a
    simp [Finset.mem_erase]
  rw [herase,
    Finset.sum_erase_eq_sub
      (Finset.mem_univ (0 : Fin (longCodeRealFourierBasisDim q + 1))),
    hfull, hzero]
  unfold longCodeActiveKernel
  by_cases huv : u = v
  · subst huv
    simp
  · have hvu : ¬ (v = u) := fun hc => huv hc.symm
    simp [huv, hvu]

/--
For `q ≥ 2` the real complete long-code Fourier ensemble has a nonconstant basis vector, so the
multi-indices in `MultilinearCoefficientModel.lowDegreeInfluence` are not all zero.

Proof: at two distinct letters the active kernel equals `-1 ≠ 0`, so the sum over nonconstant
basis vectors that computes it is not empty.
-/
theorem exists_ne_zero_longCodeRealFourierBasisIndex
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∃ a : Fin (longCodeRealFourierBasisDim q + 1), a ≠ 0 := by
  classical
  have : Fact (1 < q) := ⟨hq⟩
  have hne : (0 : LongCodeValue q) ≠ 1 := by
    exact zero_ne_one (α := ZMod q)
  by_contra hcon
  push Not at hcon
  have hempty :
      Finset.univ.filter
          (fun a : Fin (longCodeRealFourierBasisDim q + 1) => a ≠ 0) = ∅ := by
    ext a
    simp [hcon a]
  have hsum :=
    sum_active_longCodeRealFourierBasis_mul (q := q) (0 : LongCodeValue q) 1
  rw [hempty, Finset.sum_empty] at hsum
  unfold longCodeActiveKernel at hsum
  rw [ite_eq_right hne] at hsum
  norm_num at hsum

/-- Fin-indexed real tensor Fourier coefficient of a long-code function. -/
def longCodeRealTensorCoeff {q R : ℕ} [NeZero q]
    (h : LongCodeRealFunc q R)
    (σ : MultiIndex R (longCodeRealFourierBasisDim q)) : ℝ :=
  ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹) *
    ∑ x : LongCodePoint q R,
      h x * ∏ i : Fin R, longCodeRealFourierBasis (q := q) (σ i) (x i)

/--
Block Parseval, real complete-ensemble side: the total real coefficient mass of
`h` on multi-indices with active support exactly `S` is the same block mass.
-/
theorem sum_sq_longCodeRealTensorCoeff_support_eq_blockMass
    {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (S : Finset (Fin R)) :
    (∑ σ ∈ Finset.univ.filter
        (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
          Finset.univ.filter (fun i : Fin R => σ i ≠ 0) = S),
        (longCodeRealTensorCoeff (q := q) (R := R) h σ) ^ (2 : ℕ))
      = longCodeBlockMass (q := q) (R := R) h S := by
  classical
  set c : ℝ := ((Fintype.card (LongCodePoint q R) : ℝ)⁻¹) with hc
  have hpoint :
      ∀ σ : MultiIndex R (longCodeRealFourierBasisDim q),
        (longCodeRealTensorCoeff (q := q) (R := R) h σ) ^ (2 : ℕ)
          =
        c * c *
          ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
            (h x * h y) *
              ∏ i : Fin R,
                (longCodeRealFourierBasis (q := q) (σ i) (x i) *
                  longCodeRealFourierBasis (q := q) (σ i) (y i)) := by
    intro σ
    unfold longCodeRealTensorCoeff
    rw [pow_two]
    rw [show
        (c * ∑ x : LongCodePoint q R,
            h x * ∏ i : Fin R, longCodeRealFourierBasis (q := q) (σ i) (x i)) *
          (c * ∑ y : LongCodePoint q R,
            h y * ∏ i : Fin R, longCodeRealFourierBasis (q := q) (σ i) (y i))
          =
        c * c *
          ((∑ x : LongCodePoint q R,
              h x * ∏ i : Fin R, longCodeRealFourierBasis (q := q) (σ i) (x i)) *
            (∑ y : LongCodePoint q R,
              h y * ∏ i : Fin R,
                longCodeRealFourierBasis (q := q) (σ i) (y i))) from by ring]
    refine congrArg _ ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.prod_mul_distrib]
    ring
  have hfiber :
      ∀ x y : LongCodePoint q R,
        (∑ σ ∈ Finset.univ.filter
            (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
              Finset.univ.filter (fun i : Fin R => σ i ≠ 0) = S),
            ∏ i : Fin R,
              (longCodeRealFourierBasis (q := q) (σ i) (x i) *
                longCodeRealFourierBasis (q := q) (σ i) (y i)))
          = ∏ i ∈ S, longCodeActiveKernel (q := q) (x i) (y i) := by
    intro x y
    rw [sum_filter_activeSupport_eq_prod_active_sum
        (z := (0 : Fin (longCodeRealFourierBasisDim q + 1)))
        (g := fun (i : Fin R) (a : Fin (longCodeRealFourierBasisDim q + 1)) =>
          longCodeRealFourierBasis (q := q) a (x i) *
            longCodeRealFourierBasis (q := q) a (y i))
        (fun _i => by rw [longCodeRealFourierBasis_zero]; norm_num) S]
    exact Finset.prod_congr rfl fun i _ =>
      sum_active_longCodeRealFourierBasis_mul (q := q) (x i) (y i)
  calc
    (∑ σ ∈ Finset.univ.filter
        (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
          Finset.univ.filter (fun i : Fin R => σ i ≠ 0) = S),
        (longCodeRealTensorCoeff (q := q) (R := R) h σ) ^ (2 : ℕ))
        =
      ∑ σ ∈ Finset.univ.filter
          (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
            Finset.univ.filter (fun i : Fin R => σ i ≠ 0) = S),
        c * c *
          ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
            (h x * h y) *
              ∏ i : Fin R,
                (longCodeRealFourierBasis (q := q) (σ i) (x i) *
                  longCodeRealFourierBasis (q := q) (σ i) (y i)) :=
        Finset.sum_congr rfl fun σ _ => hpoint σ
    _ = c * c *
          ∑ x : LongCodePoint q R, ∑ y : LongCodePoint q R,
            (h x * h y) * ∏ i ∈ S, longCodeActiveKernel (q := q) (x i) (y i) := by
        rw [← Finset.mul_sum]
        refine congrArg _ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hfiber x y, Finset.mul_sum]
    _ = longCodeBlockMass (q := q) (R := R) h S := by
        unfold longCodeBlockMass
        rw [hc, pow_two]

/-! ## Decomposing a support-predicate sum into support blocks -/

/--
A sum over the multi-indices whose active support satisfies `p` splits as the
sum over supports satisfying `p` of the corresponding block sums.
-/
theorem sum_filter_activeSupport_pred_eq_sum_blocks
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (z : κ) (F : (ι → κ) → ℝ) (p : Finset ι → Prop) [DecidablePred p] :
    (∑ σ ∈ Finset.univ.filter
        (fun σ : ι → κ => p (Finset.univ.filter (fun i : ι => σ i ≠ z))), F σ)
      =
    ∑ S ∈ Finset.univ.filter p,
      ∑ σ ∈ Finset.univ.filter
          (fun σ : ι → κ => Finset.univ.filter (fun i : ι => σ i ≠ z) = S), F σ := by
  classical
  have hmaps :
      ∀ σ ∈ Finset.univ.filter
          (fun σ : ι → κ => p (Finset.univ.filter (fun i : ι => σ i ≠ z))),
        Finset.univ.filter (fun i : ι => σ i ≠ z) ∈ Finset.univ.filter p := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  refine Finset.sum_congr rfl ?_
  intro S hS
  have hSp : p S := by
    simpa using hS
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun hσ => hσ.2
  · intro hσ
    exact ⟨by rw [hσ]; exact hSp, hσ⟩

/-! ## The influence identity -/

/--
Long-code low-degree influence, computed in the real complete Fourier
ensemble, agrees with the complex-character definition
`UniqueGames.longCodeLowDegreeInfluence`.
-/
theorem sum_sq_longCodeRealTensorCoeff_lowDegreeActive_eq_longCodeLowDegreeInfluence
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    (∑ σ ∈ Finset.univ.filter
        (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
          (Finset.univ.filter (fun j : Fin R => σ j ≠ 0)).card ≤ d ∧ σ i ≠ 0),
        (longCodeRealTensorCoeff (q := q) (R := R) h σ) ^ (2 : ℕ))
      = longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  classical
  set p : Finset (Fin R) → Prop := fun S => S.card ≤ d ∧ i ∈ S with hp
  -- real side
  have hrealfilter :
      Finset.univ.filter
          (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
            (Finset.univ.filter (fun j : Fin R => σ j ≠ 0)).card ≤ d ∧ σ i ≠ 0)
        =
      Finset.univ.filter
          (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
            p (Finset.univ.filter (fun j : Fin R => σ j ≠ 0))) := by
    ext σ
    simp [hp]
  have hreal :
      (∑ σ ∈ Finset.univ.filter
          (fun σ : MultiIndex R (longCodeRealFourierBasisDim q) =>
            (Finset.univ.filter (fun j : Fin R => σ j ≠ 0)).card ≤ d ∧ σ i ≠ 0),
          (longCodeRealTensorCoeff (q := q) (R := R) h σ) ^ (2 : ℕ))
        =
      ∑ S ∈ Finset.univ.filter p, longCodeBlockMass (q := q) (R := R) h S := by
    rw [hrealfilter,
      sum_filter_activeSupport_pred_eq_sum_blocks
        (z := (0 : Fin (longCodeRealFourierBasisDim q + 1)))
        (F := fun σ => (longCodeRealTensorCoeff (q := q) (R := R) h σ) ^ (2 : ℕ)) p]
    exact Finset.sum_congr rfl fun S _ =>
      sum_sq_longCodeRealTensorCoeff_support_eq_blockMass (q := q) (R := R) h S
  -- complex side
  have hcplxfilter :
      Finset.univ.filter
          (fun α : LongCodePoint q R =>
            α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
        =
      Finset.univ.filter
          (fun α : LongCodePoint q R =>
            p (Finset.univ.filter (fun j : Fin R => α j ≠ 0))) := by
    ext α
    simp [hp, longCodeDegree, longCodeSupport, and_comm]
  have hcplx :
      longCodeLowDegreeInfluence (q := q) (R := R) d h i
        =
      ∑ S ∈ Finset.univ.filter p, longCodeBlockMass (q := q) (R := R) h S := by
    unfold longCodeLowDegreeInfluence
    rw [hcplxfilter,
      sum_filter_activeSupport_pred_eq_sum_blocks
        (z := (0 : LongCodeValue q))
        (F := fun α : LongCodePoint q R =>
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) p]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← sum_normSq_longCodeFourierCoeffReal_support_eq_blockMass
      (q := q) (R := R) h S]
    rfl
  rw [hreal, hcplx]

/-! ## Comparison with the tensor-power coefficient model -/

namespace FiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω] {Pm : FiniteProbabilityMass Ω} {m : ℕ}

/-- The right-associated tensor basis is the `Fin`-indexed coordinate product. -/
theorem tensorBasis_eq_prod (E : FiniteOrthonormalEnsemble Pm m) :
    ∀ (n : ℕ) (a : FiniteProbabilityMass.NonemptyTensorPowerType (Fin (m + 1)) n)
      (x : FiniteProbabilityMass.NonemptyTensorPowerType Ω n),
      E.tensorBasis n a x
        = ∏ j : Fin (n + 1),
            E.basis
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a) j)
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x) j)
  | 0, a, x => by
      rw [Fin.prod_univ_one]
      rfl
  | n + 1, a, x => by
      have hrec := tensorBasis_eq_prod E n a.2 x.2
      have hA :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) (n + 1) a)
            = Fin.cons a.1
                (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n a.2) :=
        rfl
      have hX :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω (n + 1) x)
            = Fin.cons x.1
                (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n x.2) :=
        rfl
      rw [hA, hX, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hrec]
      rfl

end FiniteOrthonormalEnsemble

namespace FiniteProbabilityMass

/-- The uniform tensor-power mass is uniform. -/
theorem tensorPowerMass_longCodeValueUniformMass_weight (q : ℕ) [NeZero q] :
    ∀ (n : ℕ) (x : NonemptyTensorPowerType (LongCodeValue q) n),
      (tensorPowerMass (longCodeValueUniformMass q) n).weight x
        = ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) ^ (n + 1)
  | 0, x => by
      show (longCodeValueUniformMass q).weight x
        = ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) ^ (0 + 1)
      rw [zero_add, pow_one]
      rfl
  | n + 1, x => by
      change (longCodeValueUniformMass q).weight x.1 *
          (tensorPowerMass (longCodeValueUniformMass q) n).weight x.2 = _
      rw [tensorPowerMass_longCodeValueUniformMass_weight q n x.2]
      simp [pow_succ]
      ring

theorem card_longCodePoint (q n : ℕ) [NeZero q] :
    (Fintype.card (LongCodePoint q (n + 1)) : ℝ)
      = (Fintype.card (LongCodeValue q) : ℝ) ^ (n + 1) := by
  have h : Fintype.card (LongCodePoint q (n + 1))
      = Fintype.card (LongCodeValue q) ^ (n + 1) := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_fun (α := Fin (n + 1)) (β := LongCodeValue q))
  exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) h

/-- Uniform tensor-power averages are uniform averages on the `Fin`-indexed cube. -/
theorem tensorPowerMass_longCodeValueUniformMass_avg
    (q n : ℕ) [NeZero q]
    (g : NonemptyTensorPowerType (LongCodeValue q) n → ℝ) :
    (tensorPowerMass (longCodeValueUniformMass q) n).avg g
      = ((Fintype.card (LongCodePoint q (n + 1)) : ℝ)⁻¹) *
          ∑ y : LongCodePoint q (n + 1),
            g ((nonemptyTensorPowerFinEquiv (LongCodeValue q) n).symm y) := by
  classical
  have hsum :
      (∑ y : LongCodePoint q (n + 1),
          g ((nonemptyTensorPowerFinEquiv (LongCodeValue q) n).symm y))
        = ∑ x : NonemptyTensorPowerType (LongCodeValue q) n, g x :=
    (nonemptyTensorPowerFinEquiv (LongCodeValue q) n).symm.sum_comp g
  have hw :
      ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) ^ (n + 1)
        = ((Fintype.card (LongCodePoint q (n + 1)) : ℝ)⁻¹) := by
    rw [card_longCodePoint q n, ← inv_pow]
  unfold FiniteProbabilityMass.avg
  rw [hsum, ← hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [tensorPowerMass_longCodeValueUniformMass_weight q n x]

end FiniteProbabilityMass

/--
The coefficient of the tensor-power coefficient model built from the real
long-code Fourier ensemble is the `Fin`-indexed real tensor coefficient.
-/
theorem coefficientModel_longCodeRealCompleteFourierEnsemble_coeff
    {q n : ℕ} [NeZero q] (h : LongCodeRealFunc q (n + 1))
    (σ : MultiIndex (n + 1) (longCodeRealFourierBasisDim q)) :
    ((longCodeRealCompleteFourierEnsemble q).coefficientModel n
        (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
          h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (LongCodeValue q) n x))).coeff σ
      = longCodeRealTensorCoeff (q := q) (R := n + 1) h σ := by
  classical
  have hdef :
      ((longCodeRealCompleteFourierEnsemble q).coefficientModel n
          (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
            h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (LongCodeValue q) n x))).coeff σ
        =
      (FiniteProbabilityMass.tensorPowerMass
          (FiniteProbabilityMass.longCodeValueUniformMass q) n).avg
        (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
          h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (LongCodeValue q) n x) *
            (longCodeRealCompleteFourierEnsemble q).ensemble.tensorBasis n
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                (Fin (longCodeRealFourierBasisDim q + 1)) n).symm σ) x) := rfl
  rw [hdef, FiniteProbabilityMass.tensorPowerMass_longCodeValueUniformMass_avg]
  unfold longCodeRealTensorCoeff
  refine congrArg _ (Finset.sum_congr rfl ?_)
  intro y _hy
  rw [Equiv.apply_symm_apply]
  refine congrArg _ ?_
  rw [(longCodeRealCompleteFourierEnsemble q).ensemble.tensorBasis_eq_prod n
    ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
      (Fin (longCodeRealFourierBasisDim q + 1)) n).symm σ)
    ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (LongCodeValue q) n).symm y)]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-! ## The influence translation -/

/--
The low-degree influence of coordinate `i`, computed in the coefficient model of `h` for the real
long-code Fourier ensemble (`MultilinearCoefficientModel.lowDegreeInfluence`), equals the long-code
low-degree influence `UniqueGames.longCodeLowDegreeInfluence d h i` defined with complex
characters.

This connects the long-code influences of §5.2 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games*
(ECCC TR19-141), to Mossel's Majority Is Stablest theorem, whose low-influence hypothesis is
stated with `MultilinearCoefficientModel.lowDegreeInfluence`.
-/
theorem lowDegreeInfluence_coefficientModel_longCodeRealCompleteFourierEnsemble
    {q n : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q (n + 1)) (i : Fin (n + 1)) :
    ((longCodeRealCompleteFourierEnsemble q).coefficientModel n
        (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
          h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (LongCodeValue q) n x))).lowDegreeInfluence d i
      = longCodeLowDegreeInfluence (q := q) (R := n + 1) d h i := by
  classical
  rw [← sum_sq_longCodeRealTensorCoeff_lowDegreeActive_eq_longCodeLowDegreeInfluence
    (q := q) (R := n + 1) d h i, Finset.sum_filter]
  unfold MultilinearCoefficientModel.lowDegreeInfluence
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  have hcoeff :
      ((longCodeRealCompleteFourierEnsemble q).coefficientModel n
          (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
            h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (LongCodeValue q) n x))).coeffSq σ
        = (longCodeRealTensorCoeff (q := q) (R := n + 1) h σ) ^ (2 : ℕ) := by
    unfold MultilinearCoefficientModel.coeffSq
    rw [coefficientModel_longCodeRealCompleteFourierEnsemble_coeff]
  have hdeg :
      ((longCodeRealCompleteFourierEnsemble q).coefficientModel n
          (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
            h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (LongCodeValue q) n x))).degree σ
        = (Finset.univ.filter (fun j : Fin (n + 1) => σ j ≠ 0)).card := rfl
  rw [hdeg, hcoeff]

/-- The tensor-prefix basis for a constant ensemble sequence is the tensor-power basis. -/
theorem FiniteOrthonormalEnsemble.tensorPrefixBasis_const
    {Ω : Type*} [Fintype Ω] {Pm : FiniteProbabilityMass Ω} {m : ℕ}
    (E : FiniteOrthonormalEnsemble Pm m) :
    ∀ (n : ℕ) (a : FiniteProbabilityMass.NonemptyTensorPowerType (Fin (m + 1)) n)
      (x : FiniteProbabilityMass.NonemptyTensorPowerType Ω n),
      FiniteOrthonormalEnsemble.tensorPrefixBasis
          (fun _ : ℕ => Pm) (fun _ : ℕ => E) n a x
        = E.tensorBasis n a x
  | 0, _a, _x => rfl
  | n + 1, a, x => by
      have hrec := FiniteOrthonormalEnsemble.tensorPrefixBasis_const E n a.2 x.2
      show E.basis a.1 x.1 *
          FiniteOrthonormalEnsemble.tensorPrefixBasis
            (fun _ : ℕ => Pm) (fun _ : ℕ => E) n a.2 x.2
        = E.basis a.1 x.1 * E.tensorBasis n a.2 x.2
      rw [hrec]

/-- The tensor-prefix coefficient for a constant ensemble sequence is the tensor-power one. -/
theorem CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff_const
    {Ω : Type*} [Fintype Ω] {Pm : FiniteProbabilityMass Ω} {m : ℕ}
    (E : CompleteFiniteOrthonormalEnsemble Pm m)
    (n : ℕ) (f : FiniteProbabilityMass.NonemptyTensorPowerType Ω n → ℝ)
    (a : FiniteProbabilityMass.NonemptyTensorPowerType (Fin (m + 1)) n) :
    CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff (fun _ : ℕ => E) n f a
      = E.tensorCoeff n f a := by
  refine congrArg (FiniteProbabilityMass.avg
    (FiniteProbabilityMass.tensorPowerMass Pm n)) ?_
  funext x
  show f x * FiniteOrthonormalEnsemble.tensorPrefixBasis
      (fun _ : ℕ => Pm) (fun _ : ℕ => E.ensemble) n a x
    = f x * E.ensemble.tensorBasis n a x
  rw [E.ensemble.tensorPrefixBasis_const n a x]

/--
The prefix coefficient model for a constant ensemble sequence is the tensor-power coefficient
model. It applies to `CompleteFiniteOrthonormalEnsemble.pairLeftSourceModel` and
`pairRightSourceModel`, which are `prefixCoefficientModel` of a constant sequence.
-/
theorem prefixCoefficientModel_const_eq_coefficientModel
    {Ω : Type*} [Fintype Ω] {Pm : FiniteProbabilityMass Ω} {m : ℕ}
    (E : CompleteFiniteOrthonormalEnsemble Pm m)
    (n : ℕ) (f : FiniteProbabilityMass.NonemptyTensorPowerType Ω n → ℝ) :
    CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel (fun _ : ℕ => E) n f
      = E.coefficientModel n f := by
  refine congrArg MultilinearCoefficientModel.mk ?_
  funext σ
  exact E.tensorPrefixCoeff_const n f
    ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n).symm σ)

/--
The influence identity of
`lowDegreeInfluence_coefficientModel_longCodeRealCompleteFourierEnsemble` for the prefix
coefficient model of the constant sequence of real long-code Fourier ensembles.
-/
theorem lowDegreeInfluence_prefixCoefficientModel_longCodeRealCompleteFourierEnsemble
    {q n : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q (n + 1)) (i : Fin (n + 1)) :
    (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
        (fun _ : ℕ => longCodeRealCompleteFourierEnsemble q) n
        (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
          h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (LongCodeValue q) n x))).lowDegreeInfluence d i
      = longCodeLowDegreeInfluence (q := q) (R := n + 1) d h i := by
  rw [prefixCoefficientModel_const_eq_coefficientModel]
  exact lowDegreeInfluence_coefficientModel_longCodeRealCompleteFourierEnsemble d h i

/--
For `d ≤ n + 1`, the coefficient-model low-degree influence of coordinate `i` is at most the full
long-code influence `UniqueGames.longCodeLowDegreeInfluence (n + 1) h i` (which is
`UniqueGames.RichGames.longCodeInfluence h i`).
-/
theorem lowDegreeInfluence_coefficientModel_le_longCodeFullInfluence
    {q n : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q (n + 1)) (i : Fin (n + 1))
    (hd : d ≤ n + 1) :
    ((longCodeRealCompleteFourierEnsemble q).coefficientModel n
        (fun x : FiniteProbabilityMass.NonemptyTensorPowerType (LongCodeValue q) n =>
          h (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (LongCodeValue q) n x))).lowDegreeInfluence d i
      ≤ longCodeLowDegreeInfluence (q := q) (R := n + 1) (n + 1) h i := by
  rw [lowDegreeInfluence_coefficientModel_longCodeRealCompleteFourierEnsemble d h i]
  exact longCodeLowDegreeInfluence_mono (q := q) (R := n + 1) hd h i

end

end Invariance.Mossel
