import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

/-!
# Uniform Boolean-cube Fourier analysis on `{±1}ⁿ`

The uniform `{−1, 1}ⁿ` Fourier basis, Fourier inversion and Parseval's identity. It is used by
the Bonami lemma and FKN anticoncentration in `Boolean.FKN`, by the Long-Code test in Dinur's PCP
proof (`PCP.Dinur.LongCode.Tester`), and by the Harsha–Sudan inner verifier.

Unlike `Boolean.Cube.Character` (the biased cube `μ_p`, with a heavy import chain through the
Gaussian, Hermite and Johnson-scheme toolkits), this module depends only on Mathlib's
`BigOperators`/`Fintype` and proves the uniform-cube facts:

* `chi α x = ∏_{i ∈ α} x i`, the parity character `χ_α`, which is `±1`-valued on cube points;
* `fourierCoeff f α = 𝔼_s[f s · χ_α(s)]`, the uniform Fourier coefficient;
* `orthonormal`: `𝔼_s[χ_α(s) · χ_β(s)] = [α = β]`;
* `sum_chiB_mul_chiB`: the completeness relation `∑_α χ_α(s) χ_α(t) = 2ⁿ · [s = t]`;
* `fourier_inversion`: `f = ∑_α f̂(α) χ_α`;
* `parseval`: `∑_α f̂(α)² = 𝔼_s[f s ²]`.

A point of `{−1,1}ⁿ` is indexed by `s : I → Bool` through `signOf b = if b then -1 else 1`, and
the uniform expectation `expect` is the finite average over `s`. This keeps everything finite
while matching the `{±1}ⁿ` arithmetic.
-/

namespace Boolean
section
namespace CubeFourier

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The `±1`-sign embedding `Bool → ℝ`: `false ↦ 1`, `true ↦ -1`.  A point of the
hypercube `{−1,1}^n` is `signOf ∘ s` for `s : I → Bool`. -/
def signOf (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem signOf_false : signOf false = 1 := rfl
@[simp] theorem signOf_true : signOf true = -1 := rfl

theorem signOf_sq (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> simp [signOf]

theorem signOf_mem (b : Bool) : signOf b = 1 ∨ signOf b = -1 := by
  cases b <;> simp [signOf]

/-- A *cube point* is `cubePoint s i = signOf (s i)`, the `{−1,1}`-valued point
indexed by `s : I → Bool`. -/
def cubePoint (s : I → Bool) : I → ℝ := fun i => signOf (s i)

/-- The **parity character** `χ_α(x) = ∏_{i ∈ α} x i` on `{−1,1}^n`. -/
def chi (α : Finset (I)) (x : I → ℝ) : ℝ := ∏ i ∈ α, x i

omit [Fintype I] [DecidableEq I] in
@[simp] theorem chi_empty (x : I → ℝ) : chi ∅ x = 1 := by simp [chi]

omit [Fintype I] [DecidableEq I] in
/-- On a cube point, the character is a product of `±1`s. -/
theorem chi_cubePoint (α : Finset (I)) (s : I → Bool) :
    chi α (cubePoint s) = ∏ i ∈ α, signOf (s i) := by
  simp [chi, cubePoint]

omit [Fintype I] [DecidableEq I] in
/-- A character evaluated on a cube point is `±1`-valued, hence its square is `1`. -/
theorem chi_cubePoint_sq (α : Finset (I)) (s : I → Bool) :
    chi α (cubePoint s) * chi α (cubePoint s) = 1 := by
  rw [chi_cubePoint, ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl (fun i _ => signOf_sq (s i))]
  simp

/-! ### The uniform expectation -/

/-- The **uniform expectation** of `g : (I → Bool) → ℝ` over the `2^n` cube
points: `𝔼 g = 2^{-n} ∑_s g s`. -/
noncomputable def expect (g : (I → Bool) → ℝ) : ℝ :=
  (∑ s : I → Bool, g s) / (Fintype.card (I → Bool) : ℝ)

theorem card_cube : (Fintype.card (I → Bool) : ℝ) = 2 ^ Fintype.card I := by
  rw [Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

theorem expect_const (c : ℝ) : expect (fun _ : I → Bool => c) = c := by
  unfold expect
  rw [Finset.sum_const, Finset.card_univ]
  have hpos : (0 : ℝ) < (Fintype.card (I → Bool) : ℝ) := by
    rw [card_cube]; positivity
  field_simp
  ring

/-! ### The Fourier coefficient and orthonormality

We work in the `Bool`-indexed model: `A : (I → Bool) → ℝ` is a function on the
cube, and `chiB α s := chi α (cubePoint s)` is the character evaluated at `s`. -/

/-- The character as a function of the `Bool`-index `s` (evaluation at the cube
point). -/
def chiB (α : Finset (I)) (s : I → Bool) : ℝ := chi α (cubePoint s)

omit [Fintype I] [DecidableEq I] in
theorem chiB_apply (α : Finset (I)) (s : I → Bool) :
    chiB α s = ∏ i ∈ α, signOf (s i) := by
  rw [chiB, chi_cubePoint]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem chiB_empty (s : I → Bool) : chiB (∅ : Finset (I)) s = 1 := by
  simp [chiB]

/-- The **uniform Fourier coefficient** `Â_α = 𝔼_s[A s · χ_α(s)]`. -/
noncomputable def fourierCoeff (A : (I → Bool) → ℝ) (α : Finset (I)) : ℝ :=
  expect (fun s => A s * chiB α s)

/-- The coordinate-`i` factor `(if i ∈ α then signOf b else 1)·(if i ∈ β then signOf b else 1)`
of `χ_α · χ_β`; the character product factorizes as the product of these. -/
private def gfun (α β : Finset (I)) (i : I) (b : Bool) : ℝ :=
  (if i ∈ α then signOf b else 1) * (if i ∈ β then signOf b else 1)

/-- `χ_α` extended to a product over all coordinates. -/
private theorem chiB_eq_prod_univ (α : Finset (I)) (s : I → Bool) :
    chiB α s = ∏ i : I, (if i ∈ α then signOf (s i) else 1) := by
  classical
  rw [chiB_apply, ← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext i
  simp

private theorem chiB_mul_eq_prod_gfun (α β : Finset (I)) (s : I → Bool) :
    chiB α s * chiB β s = ∏ i : I, gfun α β i (s i) := by
  rw [chiB_eq_prod_univ, chiB_eq_prod_univ, ← Finset.prod_mul_distrib]
  rfl

omit [Fintype I] in
/-- The per-coordinate sum `∑_b gfun α β i b`. -/
private theorem sum_gfun (α β : Finset (I)) (i : I) :
    (∑ b : Bool, gfun α β i b) = if i ∈ α ↔ i ∈ β then 2 else 0 := by
  classical
  unfold gfun
  by_cases hα : i ∈ α <;> by_cases hβ : i ∈ β <;>
    simp [hα, hβ, signOf]
  all_goals norm_num

theorem expect_chiB_mul_chiB (α β : Finset (I)) :
    expect (fun s => chiB α s * chiB β s) = if α = β then 1 else 0 := by
  classical
  unfold expect
  -- numerator = ∑_s ∏_i gfun i (s i) = ∏_i (∑_b gfun i b)
  have hnum : (∑ s : I → Bool, chiB α s * chiB β s)
      = ∏ i : I, (∑ b : Bool, gfun α β i b) := by
    rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset Bool)) (gfun α β)]
    apply Finset.sum_congr
    · ext s; simp
    · intro s _; rw [chiB_mul_eq_prod_gfun]
  rw [hnum]
  -- evaluate the product using sum_gfun
  rw [Finset.prod_congr rfl (fun i _ => sum_gfun α β i)]
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left rfl]
    have : ∀ i : I, (if (i ∈ α ↔ i ∈ α) then (2 : ℝ) else 0) = 2 := by
      intro i; simp
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const, Finset.card_univ]
    rw [card_cube]
    have : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_right hαβ]
    -- some coordinate distinguishes α and β; its factor is 0
    have hne : ∃ i, ¬ (i ∈ α ↔ i ∈ β) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hαβ (Finset.ext fun i => hc i)
    obtain ⟨i, hi⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · rw [ite_eq_right hi]

/-! ### Orthonormality and Parseval -/

/-- **Orthonormality** of the parity characters under the uniform measure. -/
theorem orthonormal (α β : Finset (I)) :
    expect (fun s => chiB α s * chiB β s) = if α = β then 1 else 0 :=
  expect_chiB_mul_chiB α β

/-- The Fourier coefficient of a character is the Kronecker delta. -/
theorem fourierCoeff_chiB (α β : Finset (I)) :
    fourierCoeff (chiB β) α = if β = α then 1 else 0 := by
  unfold fourierCoeff
  rw [expect_chiB_mul_chiB β α]

/-! ### Completeness of the basis and Fourier inversion

The character family `{χ_α}` over `α : Finset (I)` has `2^n` members and is
orthonormal, hence a complete orthonormal basis.  The dual completeness relation
`∑_α χ_α(s)·χ_α(t) = 2^n · [s = t]` is the "evaluation" counterpart of
orthonormality and yields Fourier inversion `A = ∑_α Â_α χ_α`. -/

omit [DecidableEq I] in
/-- **Completeness relation** `∑_α χ_α(s) χ_α(t) = 2^n · [s = t]`.  For `s ≠ t`
there is a coordinate `i` with `s i ≠ t i`; the indicator subset `{i}` contributes
a `−1` sign that pairs subsets containing `i` with those not containing `i`,
cancelling the sum. -/
theorem sum_chiB_mul_chiB (s t : I → Bool) :
    (∑ α : Finset (I), chiB α s * chiB α t) = if s = t then (2 : ℝ) ^ Fintype.card I else 0 := by
  classical
  -- per-coordinate sign product `f j = signOf (s j) * signOf (t j)`
  set f : I → ℝ := fun j => signOf (s j) * signOf (t j) with hf
  -- `chiB α s * chiB α t = ∏_{j ∈ α} f j`
  have hterm : ∀ α : Finset (I), chiB α s * chiB α t = ∏ j ∈ α, f j := by
    intro α
    rw [chiB_apply, chiB_apply, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun α _ => hterm α)]
  -- `∑_{α ⊆ univ} ∏_{j ∈ α} f j = ∏_j (1 + f j)`
  have hpow : (∑ α : Finset (I), ∏ j ∈ α, f j)
      = ∏ j : I, (1 + f j) := by
    rw [Finset.prod_one_add (Finset.univ : Finset (I)) (f := f)]
    rw [Finset.powerset_univ]
  rw [hpow]
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl]
    -- `f j = signOf (s j)^2 = 1`, so `∏ (1+1) = 2^n`
    have h1 : ∀ j : I, (1 : ℝ) + f j = 2 := by
      intro j; rw [hf]; dsimp; rw [signOf_sq]; ring
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_const, Finset.card_univ]
  · rw [ite_eq_right hst]
    -- some coordinate `i` differs: `f i = -1`, so `1 + f i = 0`
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hf]; dsimp
    -- `s i ≠ t i` ⟹ opposite signs ⟹ product = -1
    cases hsi : s i <;> cases hti : t i <;> simp_all [signOf]

/-- **Fourier inversion** `A s = ∑_α Â_α · χ_α(s)`. -/
theorem fourier_inversion (A : (I → Bool) → ℝ) (s : I → Bool) :
    (∑ α : Finset (I), fourierCoeff A α * chiB α s) = A s := by
  classical
  unfold fourierCoeff expect
  -- pull the χ_α(s) into the sum over t and divide
  have hstep :
      (∑ α : Finset (I),
        (∑ t : I → Bool, A t * chiB α t) / (Fintype.card (I → Bool) : ℝ) * chiB α s)
      = (∑ t : I → Bool, A t * (∑ α : Finset (I), chiB α t * chiB α s))
          / (Fintype.card (I → Bool) : ℝ) := by
    rw [Finset.sum_div]
    -- LHS_α = ∑_t (A t * chiB α t * chiB α s) / card
    have hL : ∀ α : Finset (I),
        (∑ t : I → Bool, A t * chiB α t) / (Fintype.card (I → Bool) : ℝ) * chiB α s
        = (∑ t : I → Bool, A t * chiB α t * chiB α s) / (Fintype.card (I → Bool) : ℝ) := by
      intro α; rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun α _ => hL α)]
    -- RHS = ∑_t (A t * ∑_α chiB α t chiB α s) / card
    rw [← Finset.sum_div, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    ring
  rw [hstep]
  -- use the completeness relation: each inner sum becomes `if t = s then 2^n else 0`
  have hinner : (∑ t : I → Bool, A t * (∑ α : Finset (I), chiB α t * chiB α s))
      = A s * (2 : ℝ) ^ Fintype.card I := by
    rw [Finset.sum_congr rfl (fun t _ => by rw [sum_chiB_mul_chiB t s])]
    rw [Finset.sum_eq_single s]
    · rw [ite_eq_left rfl]
    · intro t _ hts; rw [ite_eq_right hts, mul_zero]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [hinner, card_cube]
  have h2 : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  field_simp

/-- The expectation is `ℝ`-linear in finite sums: `𝔼[∑_α g_α] = ∑_α 𝔼[g_α]`. -/
theorem expect_sum {ι : Type*} (T : Finset ι) (g : ι → (I → Bool) → ℝ) :
    expect (fun s => ∑ α ∈ T, g α s) = ∑ α ∈ T, expect (g α) := by
  unfold expect
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]

/-- The expectation pulls out a scalar: `𝔼[c · g] = c · 𝔼[g]`. -/
theorem expect_const_mul (c : ℝ) (g : (I → Bool) → ℝ) :
    expect (fun s => c * g s) = c * expect g := by
  unfold expect
  rw [← Finset.mul_sum, mul_div_assoc]

/-- **Parseval's identity** `∑_α Â_α² = 𝔼_s[A s ²]`. -/
theorem parseval (A : (I → Bool) → ℝ) :
    (∑ α : Finset (I), (fourierCoeff A α) ^ 2) = expect (fun s => (A s) ^ 2) := by
  classical
  -- 𝔼[A²] = 𝔼[A·(∑_α Â_α χ_α)] = ∑_α Â_α · 𝔼[A χ_α] = ∑_α Â_α²
  have hrw : expect (fun s => (A s) ^ 2)
      = expect (fun s => ∑ α : Finset (I), fourierCoeff A α * (A s * chiB α s)) := by
    apply congrArg
    funext s
    rw [Finset.sum_congr rfl (fun α _ => by ring :
      ∀ α ∈ (Finset.univ : Finset (Finset (I))),
        fourierCoeff A α * (A s * chiB α s) = A s * (fourierCoeff A α * chiB α s))]
    rw [← Finset.mul_sum, fourier_inversion A s]
    ring
  rw [hrw, expect_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [expect_const_mul]
  -- 𝔼_s[A s · χ_α s] = Â_α
  rw [show expect (fun s => A s * chiB α s) = fourierCoeff A α from rfl]
  ring

end CubeFourier
end
end Boolean
