import Boolean.FKN.CubeFourier

/-!
# The Bonami Lemma (hypercontractivity for low-degree functions)

This file proves the **Bonami Lemma**: for a function `f` on the uniform Boolean
cube `{±1}^n` whose Fourier support lies in sets of size `≤ k` ("degree `≤ k`"),
the fourth moment is controlled by the square of the second moment with constant
`9^k`:

`𝔼[f⁴] ≤ 9^k · (𝔼[f²])²`.

This is the hypercontractive estimate behind the FKN theorem.

The proof follows O'Donnell, *Analysis of Boolean Functions* (the Bonami Lemma):
induction on the number of coordinates with a last-coordinate split.
-/

namespace Boolean
section
namespace Bonami

open scoped BigOperators
open Boolean.CubeFourier

/-! ### Averaging over the last coordinate

We split the cube `Fin (n+1) → Bool` as `(Fin n → Bool) × Bool` via `Fin.snoc`,
reducing `expect` on `n+1` coordinates to an average of two `expect`s on `n`. -/

/-- The equivalence `(Fin n → Bool) × Bool ≃ (Fin (n+1) → Bool)`, `(x', b) ↦ Fin.snoc x' b`,
which appends `b` as the last coordinate. -/
def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (Fin.init x, x (Fin.last n))
  left_inv p := by
    ext
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv x := by
    simp [Fin.snoc_init_self]

theorem sum_snoc_split (n : ℕ) (g : (Fin (n + 1) → Bool) → ℝ) :
    (∑ x : Fin (n + 1) → Bool, g x)
      = (∑ x' : Fin n → Bool, g (Fin.snoc x' false))
        + (∑ x' : Fin n → Bool, g (Fin.snoc x' true)) := by
  rw [← Equiv.sum_comp (snocEquiv n) g]
  rw [Fintype.sum_prod_type]
  simp only [snocEquiv, Equiv.coe_fn_mk]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Fintype.sum_bool]
  ring

/-- **The last-coordinate split.**  `expect` over `Fin (n+1)` coordinates is the average
of the two `expect`s over `Fin n` coordinates obtained by fixing the last bit. -/
theorem expect_split_last (n : ℕ) (g : (Fin (n + 1) → Bool) → ℝ) :
    expect g
      = (1 / 2) * (expect (fun x' => g (Fin.snoc x' false))
                    + expect (fun x' => g (Fin.snoc x' true))) := by
  unfold expect
  rw [sum_snoc_split n g]
  rw [card_cube, card_cube, Fintype.card_fin, Fintype.card_fin]
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

/-! ### Behaviour of characters under `Fin.snoc`

For `β : Finset (Fin n)`, the character of `β.map castSuccEmb` on `Fin (n+1)`,
evaluated at `Fin.snoc x' b`, does not see the last coordinate and equals
`chiB β x'`.  Inserting the last coordinate multiplies by `signOf b`. -/

theorem last_notMem_map (n : ℕ) (β : Finset (Fin n)) :
    (Fin.last n) ∉ β.map Fin.castSuccEmb := by
  simp only [Finset.mem_map, Fin.castSuccEmb_apply]
  rintro ⟨x, _, hx⟩
  exact absurd hx (Fin.castSucc_lt_last x).ne

theorem chiB_map_snoc (n : ℕ) (β : Finset (Fin n)) (x' : Fin n → Bool) (b : Bool) :
    chiB (β.map Fin.castSuccEmb) (Fin.snoc x' b) = chiB β x' := by
  rw [chiB_apply, chiB_apply, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fin.castSuccEmb_apply, Fin.snoc_castSucc]

theorem chiB_insert_last_snoc (n : ℕ) (β : Finset (Fin n)) (x' : Fin n → Bool) (b : Bool) :
    chiB (insert (Fin.last n) (β.map Fin.castSuccEmb)) (Fin.snoc x' b)
      = signOf b * chiB β x' := by
  rw [chiB_apply, Finset.prod_insert (last_notMem_map n β), Fin.snoc_last]
  rw [← chiB_apply, chiB_map_snoc]

/-! ### The last-coordinate decomposition `f = signOf(last)·d + e`

Define `d` and `e` directly on `Fin n → Bool`:
* `e x' := (f (snoc x' false) + f (snoc x' true)) / 2`  (the `E_{i₀}` average),
* `d x' := (f (snoc x' false) - f (snoc x' true)) / 2`  (the `D_{i₀}` derivative).

Then `f (snoc x' b) = signOf b · d x' + e x'`. -/

/-- The `E_{last}` part of `f`: the average over the last bit. -/
noncomputable def Eop (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x' => (f (Fin.snoc x' false) + f (Fin.snoc x' true)) / 2

/-- The `D_{last}` part of `f`: the half-difference over the last bit. -/
noncomputable def Dop (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x' => (f (Fin.snoc x' false) - f (Fin.snoc x' true)) / 2

/-- The decomposition `f (snoc x' b) = signOf b · d x' + e x'`. -/
theorem snoc_decomp (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) (x' : Fin n → Bool) (b : Bool) :
    f (Fin.snoc x' b) = signOf b * Dop n f x' + Eop n f x' := by
  cases b <;> simp [Dop, Eop, signOf] <;> ring

/-- Binary additivity of `expect`. -/
theorem expect_add {J : Type*} [Fintype J] [DecidableEq J]
    (g h : (J → Bool) → ℝ) :
    expect (fun s => g s + h s) = expect g + expect h := by
  unfold expect
  rw [← add_div, Finset.sum_add_distrib]

/-! ### Fourier coefficients of `d` and `e` in terms of `f`

`Ê(β) = f̂(β↑)` and `D̂(β) = f̂(insert last β↑)`, where `β↑ = β.map castSuccEmb`. -/

/-- The Fourier coefficient of `Eop` at `β` equals that of `f` at `β.map castSuccEmb`. -/
theorem fourierCoeff_Eop (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) (β : Finset (Fin n)) :
    fourierCoeff (Eop n f) β = fourierCoeff f (β.map Fin.castSuccEmb) := by
  unfold fourierCoeff
  -- split the RHS expectation over the last bit
  rw [expect_split_last n (fun x => f x * chiB (β.map Fin.castSuccEmb) x)]
  -- on each branch, the character is chiB β x'
  have h : ∀ b : Bool, (fun x' => f (Fin.snoc x' b) * chiB (β.map Fin.castSuccEmb) (Fin.snoc x' b))
      = (fun x' => f (Fin.snoc x' b) * chiB β x') := by
    intro b; funext x'; rw [chiB_map_snoc]
  rw [h false, h true]
  -- 1/2 (𝔼[f_false χ] + 𝔼[f_true χ]) = 𝔼[e χ]
  rw [← expect_add, eq_comm]
  rw [show (1:ℝ) / 2 = (1/2 : ℝ) from rfl]
  rw [show (fun x' => f (Fin.snoc x' false) * chiB β x' + f (Fin.snoc x' true) * chiB β x')
      = (fun x' => 2 * (Eop n f x' * chiB β x')) from by
        funext x'; simp only [Eop]; ring]
  rw [expect_const_mul]
  ring

/-- The Fourier coefficient of `Dop` at `β` equals that of `f` at
`insert (last n) (β.map castSuccEmb)`. -/
theorem fourierCoeff_Dop (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) (β : Finset (Fin n)) :
    fourierCoeff (Dop n f) β
      = fourierCoeff f (insert (Fin.last n) (β.map Fin.castSuccEmb)) := by
  unfold fourierCoeff
  rw [expect_split_last n (fun x => f x * chiB (insert (Fin.last n) (β.map Fin.castSuccEmb)) x)]
  have h : ∀ b : Bool,
      (fun x' => f (Fin.snoc x' b) * chiB (insert (Fin.last n) (β.map Fin.castSuccEmb)) (Fin.snoc x' b))
        = (fun x' => f (Fin.snoc x' b) * (signOf b * chiB β x')) := by
    intro b; funext x'; rw [chiB_insert_last_snoc]
  rw [h false, h true]
  rw [← expect_add, eq_comm]
  rw [show (fun x' => f (Fin.snoc x' false) * (signOf false * chiB β x')
        + f (Fin.snoc x' true) * (signOf true * chiB β x'))
      = (fun x' => 2 * (Dop n f x' * chiB β x')) from by
        funext x'; simp only [Dop, signOf_false, signOf_true]; ring]
  rw [expect_const_mul]
  ring

/-! ### Cauchy–Schwarz for `expect` -/

/-- Cauchy–Schwarz for the uniform expectation:
`(𝔼[g·h])² ≤ 𝔼[g²]·𝔼[h²]`. -/
theorem expect_mul_sq_le {J : Type*} [Fintype J] [DecidableEq J]
    (g h : (J → Bool) → ℝ) :
    (expect (fun s => g s * h s)) ^ 2 ≤ expect (fun s => (g s) ^ 2) * expect (fun s => (h s) ^ 2) := by
  unfold expect
  have hcard : (0 : ℝ) < (Fintype.card (J → Bool) : ℝ) := by rw [card_cube]; positivity
  rw [div_pow, div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  beta_reduce
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (J → Bool)) g h
  have key : (∑ s : J → Bool, g s * h s) ^ 2 ≤ (∑ s : J → Bool, (g s) ^ 2) * (∑ s : J → Bool, (h s) ^ 2) := hCS
  nlinarith [key, hcard, sq_nonneg (∑ s : J → Bool, g s * h s),
    Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => sq_nonneg (g s)),
    Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => sq_nonneg (h s))]

/-! ### The arithmetic combining step

Given the inductive bounds on `d` and `e` and Cauchy–Schwarz, conclude the
fourth-moment bound for `f`.  We work with abstract nonnegative reals
`D4,D2,E4,E2,DE` standing for the relevant moments. -/

/-- The arithmetic step of the Bonami induction, in abstract moments. Think of
`q = 9^k`, `cd = 9^(k-1)`, `D4 = 𝔼[d⁴]`, `D2 = 𝔼[d²]`, `E4 = 𝔼[e⁴]`, `E2 = 𝔼[e²]`,
`DE = 𝔼[d²e²]`. If all are nonnegative, `cd ≤ q`, either `9·cd ≤ q` or `D2 = 0`, the inductive
bounds `D4 ≤ cd·D2²`, `E4 ≤ q·E2²` hold, and `DE² ≤ D4·E4` (Cauchy–Schwarz), then
`D4 + 6·DE + E4 ≤ q·(D2 + E2)²`.

The alternative `D2 = 0` covers `k = 0`, where `9·cd ≤ q` fails. -/
theorem bonami_combine (q cd D4 D2 E4 E2 DE : ℝ)
    (hq : 0 ≤ q) (hcd : 0 ≤ cd) (hcdq : cd ≤ q) (h9 : 9 * cd ≤ q ∨ D2 = 0)
    (hD4 : 0 ≤ D4) (hD2 : 0 ≤ D2) (hE4 : 0 ≤ E4) (hE2 : 0 ≤ E2)
    (hDd : D4 ≤ cd * D2 ^ 2) (hEe : E4 ≤ q * E2 ^ 2)
    (hCS : DE ^ 2 ≤ D4 * E4) (hDE : 0 ≤ DE) :
    D4 + 6 * DE + E4 ≤ q * (D2 + E2) ^ 2 := by
  rcases h9 with h9 | hD2zero
  · -- main case: 9·cd ≤ q, so cd·q ≤ (q/3)² and the middle term is controlled
    -- DE² ≤ D4·E4 ≤ cd D2² · q E2²; want 6 DE ≤ 2 q D2 E2
    have hmid : DE ≤ (q / 3) * (D2 * E2) := by
      have hbound : DE ^ 2 ≤ ((q / 3) * (D2 * E2)) ^ 2 := by
        calc DE ^ 2 ≤ D4 * E4 := hCS
          _ ≤ (cd * D2 ^ 2) * (q * E2 ^ 2) := by
              apply mul_le_mul hDd hEe (by positivity) (by positivity)
          _ ≤ ((q / 3) * (D2 * E2)) ^ 2 := by
              have hcdq9 : cd * q ≤ q ^ 2 / 9 := by nlinarith [h9, hq]
              nlinarith [hcdq9, hq, sq_nonneg D2, sq_nonneg E2, mul_nonneg (sq_nonneg D2) (sq_nonneg E2),
                mul_nonneg hcd hq, mul_nonneg (mul_nonneg hcd hq) (mul_nonneg (sq_nonneg D2) (sq_nonneg E2))]
      have hrhs : 0 ≤ (q / 3) * (D2 * E2) := by positivity
      nlinarith [hbound, hrhs, hDE, sq_nonneg (DE - (q/3)*(D2*E2))]
    have hD4q : D4 ≤ q * D2 ^ 2 := le_trans hDd (by nlinarith [hcdq, sq_nonneg D2])
    nlinarith [hmid, hD4q, hEe, hq, hD2, hE2]
  · -- D2 = 0 ⟹ d-moments vanish
    subst hD2zero
    have hD40 : D4 ≤ 0 := by simpa using hDd
    have hD4eq : D4 = 0 := le_antisymm hD40 hD4
    have hDE0 : DE = 0 := by
      have : DE ^ 2 ≤ 0 := by rw [hD4eq] at hCS; simpa using hCS
      nlinarith [sq_nonneg DE, this, hDE]
    rw [hD4eq, hDE0]
    nlinarith [hEe, hq, hE2, sq_nonneg E2]

/-! ### Degree bounds

`f` has *degree `≤ k`* if `fourierCoeff f α = 0` for all `α` with `k < |α|`.
We show `deg e ≤ k` and `deg d ≤ k-1`. -/

/-- Degree-`≤ k` predicate: Fourier support in sets of size `≤ k`. -/
def HasDegLE {J : Type*} [Fintype J] [DecidableEq J]
    (f : (J → Bool) → ℝ) (k : ℕ) : Prop :=
  ∀ α : Finset J, k < α.card → fourierCoeff f α = 0

/-- If `f` has degree `≤ k`, then `Eop n f` has degree `≤ k`. -/
theorem Eop_degLE (n k : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) (hf : HasDegLE f k) :
    HasDegLE (Eop n f) k := by
  intro β hβ
  rw [fourierCoeff_Eop]
  apply hf
  rwa [Finset.card_map]

/-- If `f` has degree `≤ k`, then `Dop n f` has degree `≤ k-1`. -/
theorem Dop_degLE (n k : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) (hf : HasDegLE f k) :
    HasDegLE (Dop n f) (k - 1) := by
  intro β hβ
  rw [fourierCoeff_Dop]
  apply hf
  rw [Finset.card_insert_of_notMem (last_notMem_map n β), Finset.card_map]
  omega

/-! ### Moment identities

Using the split and `signOf b ∈ {±1}` we get
`𝔼[f²] = 𝔼[d²] + 𝔼[e²]` and `𝔼[f⁴] = 𝔼[d⁴] + 6·𝔼[d²e²] + 𝔼[e⁴]`. -/

/-- The second-moment identity `𝔼[f²] = 𝔼[d²] + 𝔼[e²]`. -/
theorem expect_sq_decomp (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    expect (fun x => (f x) ^ 2)
      = expect (fun x' => (Dop n f x') ^ 2) + expect (fun x' => (Eop n f x') ^ 2) := by
  rw [expect_split_last n (fun x => (f x) ^ 2)]
  -- pointwise: 1/2 ((d+e)^2 + (-d+e)^2) = d^2 + e^2
  have hfalse : (fun x' => (f (Fin.snoc x' false)) ^ 2)
      = (fun x' => (signOf false * Dop n f x' + Eop n f x') ^ 2) := by
    funext x'; rw [snoc_decomp n f x' false]
  have htrue : (fun x' => (f (Fin.snoc x' true)) ^ 2)
      = (fun x' => (signOf true * Dop n f x' + Eop n f x') ^ 2) := by
    funext x'; rw [snoc_decomp n f x' true]
  rw [hfalse, htrue]
  -- expand and combine
  have hpt : (fun x' => (signOf false * Dop n f x' + Eop n f x') ^ 2
              + (signOf true * Dop n f x' + Eop n f x') ^ 2)
      = (fun x' => 2 * ((Dop n f x') ^ 2 + (Eop n f x') ^ 2)) := by
    funext x'; simp only [signOf_false, signOf_true]; ring
  rw [← expect_add]
  rw [hpt, expect_const_mul, expect_add]
  ring

/-- The fourth-moment identity `𝔼[f⁴] = 𝔼[d⁴] + 6·𝔼[d²e²] + 𝔼[e⁴]`. -/
theorem expect_pow4_decomp (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    expect (fun x => (f x) ^ 4)
      = expect (fun x' => (Dop n f x') ^ 4)
        + 6 * expect (fun x' => (Dop n f x') ^ 2 * (Eop n f x') ^ 2)
        + expect (fun x' => (Eop n f x') ^ 4) := by
  rw [expect_split_last n (fun x => (f x) ^ 4)]
  have hfalse : (fun x' => (f (Fin.snoc x' false)) ^ 4)
      = (fun x' => (signOf false * Dop n f x' + Eop n f x') ^ 4) := by
    funext x'; rw [snoc_decomp n f x' false]
  have htrue : (fun x' => (f (Fin.snoc x' true)) ^ 4)
      = (fun x' => (signOf true * Dop n f x' + Eop n f x') ^ 4) := by
    funext x'; rw [snoc_decomp n f x' true]
  rw [hfalse, htrue, ← expect_add]
  -- pointwise: 1/2((d+e)^4 + (-d+e)^4) = d^4 + 6 d^2 e^2 + e^4
  have hpt : (fun x' => (signOf false * Dop n f x' + Eop n f x') ^ 4
              + (signOf true * Dop n f x' + Eop n f x') ^ 4)
      = (fun x' => 2 * ((Dop n f x') ^ 4
          + 6 * ((Dop n f x') ^ 2 * (Eop n f x') ^ 2) + (Eop n f x') ^ 4)) := by
    funext x'; simp only [signOf_false, signOf_true]; ring
  rw [hpt, expect_const_mul]
  rw [expect_add, expect_add, expect_const_mul]
  ring

/-! ### Auxiliary facts -/

/-- `expect (g²) ≥ 0`. -/
theorem expect_sq_nonneg {J : Type*} [Fintype J] [DecidableEq J] (g : (J → Bool) → ℝ) :
    0 ≤ expect (fun s => (g s) ^ 2) := by
  unfold expect
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ => sq_nonneg (g s))
  · rw [card_cube]; positivity

/-- `expect (g⁴) ≥ 0`. -/
theorem expect_pow4_nonneg {J : Type*} [Fintype J] [DecidableEq J] (g : (J → Bool) → ℝ) :
    0 ≤ expect (fun s => (g s) ^ 4) := by
  unfold expect
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ => by positivity)
  · rw [card_cube]; positivity

/-- `expect (g²·h²) ≥ 0`. -/
theorem expect_sq_mul_sq_nonneg {J : Type*} [Fintype J] [DecidableEq J] (g h : (J → Bool) → ℝ) :
    0 ≤ expect (fun s => (g s) ^ 2 * (h s) ^ 2) := by
  unfold expect
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ => by positivity)
  · rw [card_cube]; positivity

/-- On `Fin 0 → Bool` every function is constant, so `𝔼[f⁴] = (𝔼[f²])²`. -/
theorem expect_pow4_eq_sq_sq_fin0 (f : (Fin 0 → Bool) → ℝ) :
    expect (fun x => (f x) ^ 4) = (expect (fun x => (f x) ^ 2)) ^ 2 := by
  have hconst : ∀ x : Fin 0 → Bool, f x = f (fun i => i.elim0) := by
    intro x; congr 1; funext i; exact i.elim0
  rw [show (fun x : Fin 0 → Bool => (f x) ^ 4) = (fun _ => (f (fun i => i.elim0)) ^ 4) from by
        funext x; rw [hconst x]]
  rw [show (fun x : Fin 0 → Bool => (f x) ^ 2) = (fun _ => (f (fun i => i.elim0)) ^ 2) from by
        funext x; rw [hconst x]]
  rw [expect_const, expect_const]
  ring

/-! ### The Bonami Lemma on `Fin n` -/

/-- **Bonami Lemma** for the cube `Fin n → Bool`, by induction on `n`. -/
theorem bonami_fin (n : ℕ) (k : ℕ) (f : (Fin n → Bool) → ℝ) (hf : HasDegLE f k) :
    expect (fun x => (f x) ^ 4) ≤ 9 ^ k * (expect (fun x => (f x) ^ 2)) ^ 2 := by
  induction n generalizing k with
  | zero =>
    rw [expect_pow4_eq_sq_sq_fin0 f]
    have h1 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg (expect (fun x : Fin 0 → Bool => (f x) ^ 2)), h1]
  | succ m ih =>
    -- decompose f = signOf(last)·d + e
    set d := Dop m f with hd
    set e := Eop m f with he
    -- moment identities
    rw [expect_pow4_decomp m f, expect_sq_decomp m f]
    -- IH on d (degree ≤ k-1) and e (degree ≤ k)
    have hde : HasDegLE d (k - 1) := Dop_degLE m k f hf
    have hee : HasDegLE e k := Eop_degLE m k f hf
    have ihd := ih (k - 1) d hde
    have ihe := ih k e hee
    set D4 := expect (fun x' => (d x') ^ 4) with hD4
    set D2 := expect (fun x' => (d x') ^ 2) with hD2
    set E4 := expect (fun x' => (e x') ^ 4) with hE4
    set E2 := expect (fun x' => (e x') ^ 2) with hE2
    set DE := expect (fun x' => (d x') ^ 2 * (e x') ^ 2) with hDE
    -- Cauchy–Schwarz on g = d², h = e²
    have hCS : DE ^ 2 ≤ D4 * E4 := by
      have hcs := expect_mul_sq_le (fun x' => (d x') ^ 2) (fun x' => (e x') ^ 2)
      have e1 : expect (fun s => (d s) ^ 2 * (e s) ^ 2) = DE := by rw [hDE]
      have e2 : expect (fun s => ((d s) ^ 2) ^ 2) = D4 := by
        rw [hD4]; apply congrArg; funext x'; ring
      have e3 : expect (fun s => ((e s) ^ 2) ^ 2) = E4 := by
        rw [hE4]; apply congrArg; funext x'; ring
      rw [e1, e2, e3] at hcs
      exact hcs
    -- the constant relation: 9 * 9^(k-1) ≤ 9^k  OR  D2 = 0 (when k = 0)
    have h9 : 9 * (9 : ℝ) ^ (k - 1) ≤ 9 ^ k ∨ D2 = 0 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · -- k = 0: d has degree ≤ 0; show D2 = 0
        right
        subst hk0
        -- HasDegLE d 0: all coeffs with card > 0 vanish; coeff at ∅ is f̂({last}) = 0 too
        -- D2 = 𝔼[d²] = ∑ d̂(β)² (Parseval), and every d̂(β) = 0
        have hall : ∀ β : Finset (Fin m), fourierCoeff d β = 0 := by
          intro β
          rcases Finset.eq_empty_or_nonempty β with hβ | hβ
          · subst hβ
            -- d̂(∅) = f̂({last}); card {last} = 1 > 0
            rw [fourierCoeff_Dop]
            apply hf
            simp
          · exact hde β (by simpa using Finset.card_pos.mpr hβ)
        rw [hD2, ← parseval d]
        apply Finset.sum_eq_zero
        intro β _
        rw [hall β]; ring
      · left
        have hkeq : k = (k - 1) + 1 := by omega
        rw [hkeq, pow_succ']
        rw [Nat.add_sub_cancel]
    -- assemble via bonami_combine
    have hcdq : (9 : ℝ) ^ (k - 1) ≤ 9 ^ k := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    have hcomb := bonami_combine (9 ^ k) (9 ^ (k - 1)) D4 D2 E4 E2 DE
      (by positivity) (by positivity) hcdq h9
      (expect_pow4_nonneg d) (expect_sq_nonneg d) (expect_pow4_nonneg e) (expect_sq_nonneg e)
      ihd ihe hCS (expect_sq_mul_sq_nonneg d e)
    convert hcomb using 2

/-! ### Transport along a relabelling of coordinates

Given an equivalence `e : I ≃ J` of coordinate sets, the *relabelled* function
`relabel e g : (J → Bool) → ℝ := fun y => g (fun i => y (e i))` has the same
`expect`-moments and the same degree (Fourier support is mapped through `e`),
so the Bonami bound transports from `J = Fin (card I)` to a general `I`. -/

/-- Relabel a cube function along `e : I ≃ J`. -/
def relabel {I J : Type*} (e : I ≃ J) (g : (I → Bool) → ℝ) : (J → Bool) → ℝ :=
  fun y => g (fun i => y (e i))

/-- The cube relabelling map `(J → Bool) ≃ (I → Bool)`, `y ↦ (fun i => y (e i))`. -/
def cubeEquiv {I J : Type*} (e : I ≃ J) : (J → Bool) ≃ (I → Bool) :=
  Equiv.arrowCongr e.symm (Equiv.refl Bool)

theorem cubeEquiv_apply {I J : Type*} (e : I ≃ J) (y : J → Bool) :
    (cubeEquiv e) y = (fun i => y (e i)) := by
  funext i
  simp [cubeEquiv, Equiv.arrowCongr]

/-- `expect` is invariant under relabelling. -/
theorem expect_relabel {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (g : (I → Bool) → ℝ) :
    expect (relabel e g) = expect g := by
  unfold expect relabel
  rw [card_cube, card_cube, Fintype.card_congr e]
  congr 1
  rw [← Equiv.sum_comp (cubeEquiv e) g]
  apply Finset.sum_congr rfl
  intro y _
  rw [cubeEquiv_apply]

/-- `chiB` relabels: `χ_{β.map e}(y) = χ_β(fun i => y (e i))`. -/
theorem chiB_relabel {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (β : Finset I) (y : J → Bool) :
    chiB (β.map e.toEmbedding) y = chiB β (fun i => y (e i)) := by
  rw [chiB_apply, chiB_apply, Finset.prod_map]
  rfl

/-- The Fourier coefficient transports: `(relabel e g)^(β.map e) = ĝ(β)`. -/
theorem fourierCoeff_relabel {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (g : (I → Bool) → ℝ) (β : Finset I) :
    fourierCoeff (relabel e g) (β.map e.toEmbedding) = fourierCoeff g β := by
  unfold fourierCoeff
  rw [← expect_relabel e (fun x => g x * chiB β x)]
  apply congrArg
  funext y
  rw [relabel, relabel, chiB_relabel]

/-- If `g` has degree `≤ k`, so does its relabelling. -/
theorem relabel_degLE {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (g : (I → Bool) → ℝ) (k : ℕ) (hg : HasDegLE g k) :
    HasDegLE (relabel e g) k := by
  intro γ hγ
  -- write γ = (γ.map e.symm).map e  (since e ∘ e.symm = id on the index)
  have hγeq : γ = (γ.map e.symm.toEmbedding).map e.toEmbedding := by
    rw [Finset.map_map]
    have : (e.symm.toEmbedding.trans e.toEmbedding) = Function.Embedding.refl J := by
      ext i; simp
    rw [this, Finset.map_refl]
  rw [hγeq, fourierCoeff_relabel]
  apply hg
  rw [Finset.card_map]
  rw [hγeq, Finset.card_map, Finset.card_map] at hγ
  exact hγ

/-! ### The Bonami Lemma (general finite index) -/

/-- **The Bonami Lemma.**  For a function `f` on the uniform Boolean cube
`{±1}^I` whose Fourier support lies in sets of size `≤ k` (degree `≤ k`),
the fourth moment is bounded by `9^k` times the square of the second moment. -/
theorem bonami {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (k : ℕ)
    (hdeg : ∀ α : Finset I, k < α.card → fourierCoeff f α = 0) :
    expect (fun x => (f x) ^ 4) ≤ 9 ^ k * (expect (fun x => (f x) ^ 2)) ^ 2 := by
  classical
  -- relabel to Fin (card I)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hg : HasDegLE (relabel e f) k := relabel_degLE e f k hdeg
  have hb := bonami_fin (Fintype.card I) k (relabel e f) hg
  -- the moments of relabel e f as 4th/2nd powers
  have e4 : expect (fun x => (relabel e f x) ^ 4) = expect (fun x => (f x) ^ 4) := by
    rw [← expect_relabel e (fun x => (f x) ^ 4)]; rfl
  have e2 : expect (fun x => (relabel e f x) ^ 2) = expect (fun x => (f x) ^ 2) := by
    rw [← expect_relabel e (fun x => (f x) ^ 2)]; rfl
  rw [e4, e2] at hb
  exact hb

end Bonami
end
end Boolean
