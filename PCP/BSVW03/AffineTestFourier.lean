import PCP.BSVW03.AffineTest
import PCP.BSVW03.Agreement

/-!
# BSVW §3.3 — Lemma 3.6, the Fourier expansion of the derandomized affineness test

This file proves **Lemma 3.6** of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03).

Verbatim (§3.3):

> **Lemma 3.6.** The acceptance probability of AffTest`_S^f` on `f` preserving scalar
> multiplication is
> ```
>   (1/p) (1 + ∑_{a=1}^{p-1} ∑_{α ∈ Z_p^m} f̂_α² · ⟨f^a, χ_α^a⟩_S)
>     = ∑_{α ∈ Z_p^m} f̂_α² · Pr_{y ∈ S}[f(y) = χ_α(y)]
> ```
> where `g^a(x) := (g(x))^a` and `⟨h, g⟩_S := |S|⁻¹ ∑_{y ∈ S} h(y) conj(g(y))`.

## Structure of the proof

The proof rests on a *pointwise autocorrelation identity*, which involves neither `S` nor
preservation of scalar multiplication and is proved first:

* `avg_autocorrelation_eq_sum_power_spectrum`: for any `g : ZpCube p n → ℂ` and any shift `y`,
  ```
  𝔼_x [ g(x) · conj (g (x + y)) ]  =  ∑_α ‖ĝ(α)‖² · conj (χ_α(y)),
  ```
  with `ĝ(α) := 𝔼_x [g(x) · conj (χ_α(x))]` (`cFhat`). For example, for `g = χ_β` one has
  `ĝ = 𝟙[· = β]` and both sides are `conj (χ_β(y))`.

Applying it to `g_a := ψ ∘ (a · f)` (the paper's `f^a`) and then averaging the shift `y` over the
sample set `S` turns each derandomized character term into a spectral sum:

* `zpDerandBLRTerm_eq_sum_cFhat` (**the form before reindexing**, which is what the soundness
  argument uses)
  ```
  T_a^S(f) = ∑_α ‖ĝ_a(α)‖² · ⟨f^a, χ_α⟩_S.
  ```

Under `RespectsExp` the substitution `α ↦ a · α` identifies `ĝ_a(a · α)` with the ordinary
Fourier coefficient `f̂_α` (`cFhat_zpFPow_mul_of_respectsExp`, a restatement of
`linFhat_scale_eq`), and the reindexed sum is exactly the paper's:

* `zpDerandBLRTerm_eq_sum_linFhat`: `T_a^S(f) = ∑_α ‖f̂_α‖² · ⟨f^a, χ_α^a⟩_S`;
* `zpDerandAffAcceptance_eq_sum_linFhat`: the first displayed formula of Lemma 3.6;
* `zpDerandAffAcceptance_eq_sum_linFhat_mul_agreement`: the second ("cleaner") displayed
  formula, `∑_α f̂_α² · Pr_{y ∈ S}[f(y) = χ_α(y)]`.

Here `χ_α^a = χ_{a·α}` (as the paper notes in the proof of Theorem 3.5, §3.3), which is how the
`a`-th power of a character is written below.
-/

namespace PCP.BSVW03
section

open PCP.HastadWigderson.ZpGraphTest
open PCP (complexAvg)
open scoped BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-! ## Fourier coefficients of complex-valued functions on the cube -/

section CFhat

variable {n : ℕ}

/-- The Fourier coefficient of a **complex-valued** `g : ZpCube p n → ℂ` at frequency `α`:
`ĝ(α) := 𝔼_x [ g(x) · conj (χ_α(x)) ]`.

This is the usual convention (the one for which Fourier inversion reads
`g = ∑_α ĝ(α) · χ_α`), and it agrees with `linFhat` on the functions of interest:
`cFhat (ψ ∘ f) = linFhat f` (`cFhat_psi_eq_linFhat`). -/
def cFhat (g : ZpCube p n → ℂ) (α : Fin n → ZMod p) : ℂ :=
  complexAvg (fun x : ZpCube p n => g x * (starRingEnd ℂ) (linChi α x))

/-- `cFhat` written with `ψ(-α(x))` in place of `conj (χ_α(x))`, and with the normalization
pulled out in front — the shape in which `fourier_inversion` states its coefficient. -/
theorem cFhat_eq (g : ZpCube p n → ℂ) (α : Fin n → ZMod p) :
    cFhat g α =
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ x : ZpCube p n, g x * psi p (-linearOf α x) := by
  unfold cFhat complexAvg
  rw [show (∑ x : ZpCube p n, g x * (starRingEnd ℂ) (linChi α x)) =
        ∑ x : ZpCube p n, g x * psi p (-linearOf α x) from
    Finset.sum_congr rfl fun x _ => by rw [linChi, psi_neg_eq_conj]]
  ring

/-- `cFhat` agrees with `PCP.HastadWigderson.ZpGraphTest.linFhat` on `ψ`-lifts:
`cFhat (ψ ∘ f) α = f̂_α`. -/
theorem cFhat_psi_eq_linFhat (f : ZpCube p n → ZMod p) (α : Fin n → ZMod p) :
    cFhat (fun x => psi p (f x)) α = linFhat f α := by
  rw [cFhat_eq]
  unfold linFhat
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- `cFhat` is `gPHat` at the negated frequency. -/
theorem cFhat_eq_gPHat_neg (g : ZpCube p n → ℂ) (α : Fin n → ZMod p) :
    cFhat g α = gPHat g (fun i => -α i) := by
  rw [cFhat_eq]
  unfold gPHat
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  show -(∑ i : Fin n, α i * x i) = ∑ i : Fin n, (-α i) * x i
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Conjugating a `cFhat` coefficient flips the sign in the character. -/
theorem conj_cFhat (g : ZpCube p n → ℂ) (α : Fin n → ZMod p) :
    (starRingEnd ℂ) (cFhat g α) =
      (1 / (Fintype.card (ZpCube p n) : ℂ)) *
        ∑ x : ZpCube p n, (starRingEnd ℂ) (g x) * psi p (linearOf α x) := by
  rw [cFhat_eq, map_mul, map_sum, map_div₀, map_one, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, ← psi_neg_eq_conj, neg_neg]

/-- **Fourier inversion, in `cFhat` form**: `g(x) = ∑_α ĝ(α) · χ_α(x)`.

This is `fourier_inversion` with the coefficient recognized as `cFhat`. -/
theorem sum_cFhat_mul_linChi (g : ZpCube p n → ℂ) (x : ZpCube p n) :
    (∑ α : Fin n → ZMod p, cFhat g α * linChi α x) = g x := by
  rw [show (∑ α : Fin n → ZMod p, cFhat g α * linChi α x) =
        ∑ α : Fin n → ZMod p,
          ((1 / (Fintype.card (ZpCube p n) : ℂ)) *
            ∑ y : ZpCube p n, g y * psi p (-linearOf α y)) * psi p (linearOf α x) from
    Finset.sum_congr rfl fun α _ => by rw [cFhat_eq, linChi]]
  exact fourier_inversion g x

/-- **Plancherel (bilinear form)**: `∑_α ĝ(α) · conj (ĥ(α)) = 𝔼_x [ g(x) · conj (h(x)) ]`.

*Proof.*  Expand only the second factor, swap the two summations, and collapse the resulting
inner `α`-sum by Fourier inversion (`sum_cFhat_mul_linChi`). -/
theorem sum_cFhat_mul_conj_cFhat (g h : ZpCube p n → ℂ) :
    (∑ α : Fin n → ZMod p, cFhat g α * (starRingEnd ℂ) (cFhat h α)) =
      complexAvg (fun x : ZpCube p n => g x * (starRingEnd ℂ) (h x)) := by
  classical
  set N : ℂ := (Fintype.card (ZpCube p n) : ℂ) with hN
  have hstep : ∀ α : Fin n → ZMod p,
      cFhat g α * (starRingEnd ℂ) (cFhat h α) =
        ∑ x : ZpCube p n,
          (1 / N) * ((starRingEnd ℂ) (h x) * (cFhat g α * linChi α x)) := by
    intro α
    rw [conj_cFhat, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [linChi]; ring
  rw [Finset.sum_congr rfl fun α _ => hstep α, Finset.sum_comm]
  rw [show (∑ x : ZpCube p n, ∑ α : Fin n → ZMod p,
          (1 / N) * ((starRingEnd ℂ) (h x) * (cFhat g α * linChi α x))) =
        ∑ x : ZpCube p n, (1 / N) * ((starRingEnd ℂ) (h x) * g x) from
    Finset.sum_congr rfl fun x _ => by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_cFhat_mul_linChi]]
  rw [← Finset.mul_sum]
  unfold complexAvg
  rw [show (∑ x : ZpCube p n, (starRingEnd ℂ) (h x) * g x) =
        ∑ x : ZpCube p n, g x * (starRingEnd ℂ) (h x) from
    Finset.sum_congr rfl fun x _ => by ring]
  rw [hN]
  ring

end CFhat

/-! ## Translation by a shift, and the autocorrelation identity -/

section Shift

variable {n : ℕ}

/-- `α` is additive: `α(x + y) = α(x) + α(y)`. -/
theorem linearOf_add (α : Fin n → ZMod p) (x y : ZpCube p n) :
    linearOf α (fun i => x i + y i) = linearOf α x + linearOf α y := by
  show (∑ i : Fin n, α i * (x i + y i)) = (∑ i : Fin n, α i * x i) + ∑ i : Fin n, α i * y i
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Translation `x ↦ x + y` is a bijection of the `Z_p`-cube (the additive twin of
`mulEquiv`/`negEquiv`). -/
def addRightEquiv (y : ZpCube p n) : ZpCube p n ≃ ZpCube p n where
  toFun x := fun i => x i + y i
  invFun x := fun i => x i - y i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

@[simp]
theorem addRightEquiv_apply (y x : ZpCube p n) (i : Fin n) :
    addRightEquiv y x i = x i + y i := rfl

/-- **Translation acts on `cFhat` by a character factor**:
`(g(· + y))^(α) = ĝ(α) · χ_α(y)`.

*Proof.*  Reindex the defining sum by `x ↦ x + y` (`addRightEquiv`) and use additivity of `α`. -/
theorem cFhat_shift (g : ZpCube p n → ℂ) (y : ZpCube p n) (α : Fin n → ZMod p) :
    cFhat (fun x : ZpCube p n => g (fun i => x i + y i)) α = cFhat g α * linChi α y := by
  classical
  rw [cFhat_eq, cFhat_eq, linChi]
  rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  rw [show (∑ x : ZpCube p n,
          g (fun i => x i + y i) * psi p (-linearOf α x)) =
        ∑ x : ZpCube p n,
          (fun u : ZpCube p n => g u * psi p (-linearOf α u) * psi p (linearOf α y))
            (addRightEquiv y x) from
    Finset.sum_congr rfl fun x _ => ?_]
  · exact Equiv.sum_comp (addRightEquiv y)
      (fun u : ZpCube p n => g u * psi p (-linearOf α u) * psi p (linearOf α y))
  · show g (fun i => x i + y i) * psi p (-linearOf α x) =
      g (fun i => x i + y i) * psi p (-linearOf α (fun i => x i + y i)) * psi p (linearOf α y)
    rw [mul_assoc, ← AddChar.map_add_eq_mul, linearOf_add]
    congr 2
    ring

/-- **The autocorrelation identity / power spectrum.**  For any `g : ZpCube p n → ℂ` and any
shift `y`,
```
𝔼_x [ g(x) · conj (g(x + y)) ] = ∑_α ‖ĝ(α)‖² · conj (χ_α(y)).
```

For example, for `g = χ_β` the left side is `conj (χ_β(y))` and `ĝ = 𝟙[· = β]`, so the right
side is `conj (χ_β(y))` too.

*Proof.*  `x ↦ g(x + y)` has Fourier coefficients `ĝ(α) · χ_α(y)` (`cFhat_shift`), so the claim
is bilinear Plancherel (`sum_cFhat_mul_conj_cFhat`) applied to `g` and that translate. -/
theorem avg_autocorrelation_eq_sum_power_spectrum (g : ZpCube p n → ℂ) (y : ZpCube p n) :
    complexAvg (fun x : ZpCube p n => g x * (starRingEnd ℂ) (g (fun i => x i + y i))) =
      ∑ α : Fin n → ZMod p,
        ((‖cFhat g α‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (linChi α y) := by
  classical
  rw [← sum_cFhat_mul_conj_cFhat g (fun x : ZpCube p n => g (fun i => x i + y i))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [cFhat_shift, map_mul, ← mul_assoc]
  congr 1
  rw [Complex.mul_conj, ← Complex.sq_norm]

end Shift

/-! ## The paper's `f^a`, and the derandomized character term as a spectral sum -/

section DerandTerm

variable {m : ℕ}

/-- The paper's `f^a` (§3.3, `g^a(x) := (g(x))^a`), written additively: the
`μ_p`-valued function `f^a(x) = ψ(a · f(x))`.  For `a = 1` this is the function `f` itself,
viewed in `μ_p` through the identification of §3.1. -/
def zpFPow (f : ZpCube p m → ZMod p) (a : ZMod p) (x : ZpCube p m) : ℂ :=
  psi p (a * f x)

/-- Averaging over a product type, one factor at a time. -/
theorem complexAvg_prod {A B : Type*} [Fintype A] [Fintype B] (F : A × B → ℂ) :
    complexAvg F = complexAvg (fun b : B => complexAvg (fun a : A => F (a, b))) := by
  classical
  unfold complexAvg
  rw [← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul]
  congr 1
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The test's acceptance indicator factors as `f^a(x) · conj (f^a(x + y)) · f^a(y)`. -/
theorem psi_blr_eq_zpFPow (f : ZpCube p m → ZMod p) (a : ZMod p) (x y : ZpCube p m) :
    psi p (a * (f x + f y - f (fun i => x i + y i))) =
      zpFPow f a x * (starRingEnd ℂ) (zpFPow f a (fun i => x i + y i)) * zpFPow f a y := by
  unfold zpFPow
  rw [← psi_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- **Lemma 3.6, the un-reindexed spectral form of a single character term.**

For every `a ∈ Z_p` and every sample family `S`,
```
T_a^S(f)  =  ∑_α ‖ĝ_a(α)‖² · ⟨f^a, χ_α⟩_S,        ĝ_a := cFhat (f^a).
```

No hypothesis on `f` is needed.  This is the form the soundness analysis uses: the
coefficients are those of `f^a` itself, *not* yet rewritten as coefficients of `f`.

*Proof.*  Average over `x` first: for a fixed sample point `y = S s` the inner average is
`f^a(y) · 𝔼_x[f^a(x) · conj (f^a(x + y))]`, which the autocorrelation identity
(`avg_autocorrelation_eq_sum_power_spectrum`) turns into
`f^a(y) · ∑_α ‖ĝ_a(α)‖² conj (χ_α(y))`.  Averaging over `y ∈ S` and exchanging the average
with the (finite) `α`-sum produces exactly `⟨f^a, χ_α⟩_S` in each summand. -/
theorem zpDerandBLRTerm_eq_sum_cFhat {Y : Type*} [Fintype Y]
    (f : ZpCube p m → ZMod p) (a : ZMod p) (S : Y → ZpCube p m) :
    zpDerandBLRTerm f a S =
      ∑ α : Fin m → ZMod p,
        ((‖cFhat (zpFPow f a) α‖ ^ 2 : ℝ) : ℂ) *
          innerS (fun s : Y => zpFPow f a (S s)) (fun s : Y => linChi α (S s)) := by
  classical
  have hinner : ∀ s : Y,
      complexAvg (fun x : ZpCube p m =>
          psi p (a * (f x + f (S s) - f (fun i => x i + S s i)))) =
        ∑ α : Fin m → ZMod p,
          ((‖cFhat (zpFPow f a) α‖ ^ 2 : ℝ) : ℂ) *
            (zpFPow f a (S s) * (starRingEnd ℂ) (linChi α (S s))) := by
    intro s
    have h1 : complexAvg (fun x : ZpCube p m =>
          psi p (a * (f x + f (S s) - f (fun i => x i + S s i)))) =
        zpFPow f a (S s) *
          complexAvg (fun x : ZpCube p m =>
            zpFPow f a x * (starRingEnd ℂ) (zpFPow f a (fun i => x i + S s i))) := by
      rw [← PCP.complexAvg.const_mul]
      exact congrArg complexAvg (funext fun x => by rw [psi_blr_eq_zpFPow]; ring)
    rw [h1, avg_autocorrelation_eq_sum_power_spectrum (zpFPow f a) (S s), Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  unfold zpDerandBLRTerm
  rw [complexAvg_prod]
  rw [show (fun s : Y => complexAvg (fun x : ZpCube p m =>
        psi p (a * (f x + f (S s) - f (fun i => x i + S s i))))) =
      fun s : Y => ∑ α : Fin m → ZMod p,
        ((‖cFhat (zpFPow f a) α‖ ^ 2 : ℝ) : ℂ) *
          (zpFPow f a (S s) * (starRingEnd ℂ) (linChi α (S s))) from funext hinner]
  rw [PCP.complexAvg.sum (fun (α : Fin m → ZMod p) (s : Y) =>
    ((‖cFhat (zpFPow f a) α‖ ^ 2 : ℝ) : ℂ) *
      (zpFPow f a (S s) * (starRingEnd ℂ) (linChi α (S s))))]
  exact Finset.sum_congr rfl fun α _ => PCP.complexAvg.const_mul _ _

end DerandTerm

/-! ## Reindexing `α ↦ a · α`: back to the coefficients of `f` -/

section Reindex

variable {m : ℕ}

/-- Scaling the frequency scales the linear form: `(a · α)(x) = a · α(x)`. -/
theorem linearOf_smul_left (a : ZMod p) (α : Fin m → ZMod p) (x : ZpCube p m) :
    linearOf (fun i => a * α i) x = a * linearOf α x := by
  show (∑ i : Fin m, a * α i * x i) = a * ∑ i : Fin m, α i * x i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The reindexing identity.** For `f` preserving scalar multiplication and `a ≠ 0`, the
Fourier coefficient of `f^a` at `a · α` is the ordinary Fourier coefficient of `f` at `α`.

This is `PCP.HastadWigderson.ZpGraphTest.linFhat_scale_eq` restated in `cFhat` terms; it is the
same substitution `x ↦ a · x` as in `linFhatTwisted_eq_linFhat_of_respectsExp`. -/
theorem cFhat_zpFPow_mul_of_respectsExp {f : ZpCube p m → ZMod p} (hf : RespectsExp f)
    {a : ZMod p} (ha : a ≠ 0) (α : Fin m → ZMod p) :
    cFhat (zpFPow f a) (fun i => a * α i) = linFhat f α := by
  classical
  have h := linFhat_scale_eq hf ha (fun i => a * α i)
  rw [show (fun i => a⁻¹ * (a * α i)) = α from funext fun i => by
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]] at h
  rw [cFhat_eq, h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold zpFPow
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- **Lemma 3.6, one character term, in the paper's notation.**  For `f` preserving scalar
multiplication and `a ≠ 0`,
```
T_a^S(f)  =  ∑_α f̂_α² · ⟨f^a, χ_α^a⟩_S,
```
where `χ_α^a = χ_{a·α}` (§3.3).

*Proof.*  `zpDerandBLRTerm_eq_sum_cFhat` reindexed by the bijection `α ↦ a · α` of frequency
space (`mulEquiv`), using `cFhat_zpFPow_mul_of_respectsExp` on the coefficients. -/
theorem zpDerandBLRTerm_eq_sum_linFhat {Y : Type*} [Fintype Y]
    {f : ZpCube p m → ZMod p} (hf : RespectsExp f) {a : ZMod p} (ha : a ≠ 0)
    (S : Y → ZpCube p m) :
    zpDerandBLRTerm f a S =
      ∑ α : Fin m → ZMod p,
        ((‖linFhat f α‖ ^ 2 : ℝ) : ℂ) *
          innerS (fun s : Y => zpFPow f a (S s))
            (fun s : Y => linChi (fun i => a * α i) (S s)) := by
  classical
  rw [zpDerandBLRTerm_eq_sum_cFhat f a S]
  rw [← Equiv.sum_comp (mulEquiv a ha) (fun β : Fin m → ZMod p =>
    ((‖cFhat (zpFPow f a) β‖ ^ 2 : ℝ) : ℂ) *
      innerS (fun s : Y => zpFPow f a (S s)) (fun s : Y => linChi β (S s)))]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hβ : (mulEquiv a ha α : ZpCube p m) = fun i => a * α i := rfl
  rw [hβ, cFhat_zpFPow_mul_of_respectsExp hf ha α]

/-- **Lemma 3.6, first displayed formula** (§3.3).  For `f` preserving scalar
multiplication, the acceptance probability of Derandomized AffTest`_S^f` is
```
(1/p) (1 + ∑_{a=1}^{p-1} ∑_α f̂_α² · ⟨f^a, χ_α^a⟩_S).
```
-/
theorem zpDerandAffAcceptance_eq_sum_linFhat {Y : Type*} [Fintype Y] [Nonempty Y]
    {f : ZpCube p m → ZMod p} (hf : RespectsExp f) (S : Y → ZpCube p m) :
    zpDerandAffAcceptance f S =
      (1 / (Fintype.card (ZMod p) : ℂ)) *
        (1 + ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          ∑ α : Fin m → ZMod p,
            ((‖linFhat f α‖ ^ 2 : ℝ) : ℂ) *
              innerS (fun s : Y => zpFPow f a (S s))
                (fun s : Y => linChi (fun i => a * α i) (S s))) := by
  classical
  rw [zpDerandAffAcceptance_eq_sum]
  congr 1
  have hsplit : (∑ a : ZMod p, zpDerandBLRTerm f a S) =
      zpDerandBLRTerm f 0 S +
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, zpDerandBLRTerm f a S :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  rw [hsplit, zpDerandBLRTerm_zero f S]
  congr 1
  exact Finset.sum_congr rfl fun a ha =>
    zpDerandBLRTerm_eq_sum_linFhat hf (Finset.mem_erase.mp ha).1 S

end Reindex

/-! ## The paper's "cleaner" second form -/

section AgreementForm

variable {m : ℕ} {Y : Type*} [Fintype Y]

/-- `⟨f^a, χ_α^a⟩_S = 𝔼_{y ∈ S} ψ(a · (f(y) − α(y)))`. -/
theorem innerS_zpFPow_linChi (f : ZpCube p m → ZMod p) (a : ZMod p) (S : Y → ZpCube p m)
    (α : Fin m → ZMod p) :
    innerS (fun s : Y => zpFPow f a (S s))
        (fun s : Y => linChi (fun i => a * α i) (S s)) =
      complexAvg (fun s : Y => psi p (a * (f (S s) - linearOf α (S s)))) := by
  unfold innerS
  refine congrArg complexAvg (funext fun s => ?_)
  simp only [zpFPow, linChi]
  rw [linearOf_smul_left, ← psi_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- **The `S`-restricted agreement rate**, `Pr_{y ∈ S}[f(y) = χ_α(y)]`, expanded by character
orthogonality:
```
Pr_{y ∈ S}[f(y) = χ_α(y)] = (1/p) ∑_{a ∈ Z_p} ⟨f^a, χ_α^a⟩_S.
```
This is the `S`-restricted version of `PCP.HastadWigderson.ZpGraphTest.zpAgreementRate`; no
hypothesis on `f` is needed. -/
theorem zpAgreementRateOn_eq (f : ZpCube p m → ZMod p) (S : Y → ZpCube p m)
    (α : Fin m → ZMod p) :
    ((Finset.univ.filter (fun s : Y => f (S s) = linearOf α (S s))).card : ℂ) /
        (Fintype.card Y : ℂ) =
      (1 / (Fintype.card (ZMod p) : ℂ)) *
        ∑ a : ZMod p,
          innerS (fun s : Y => zpFPow f a (S s))
            (fun s : Y => linChi (fun i => a * α i) (S s)) := by
  classical
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp_ne : (Fintype.card (ZMod p) : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card (ZMod p) := Fintype.card_pos
    exact_mod_cast h.ne'
  have hind : ∀ s : Y,
      (if f (S s) = linearOf α (S s) then (1 : ℂ) else 0) =
        (1 / (Fintype.card (ZMod p) : ℂ)) *
          ∑ a : ZMod p, psi p (a * (f (S s) - linearOf α (S s))) := by
    intro s
    by_cases hx : f (S s) = linearOf α (S s)
    · have hz : f (S s) - linearOf α (S s) = 0 := sub_eq_zero.mpr hx
      rw [ite_eq_left hx, hz]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp
    · have hz : f (S s) - linearOf α (S s) ≠ 0 := sub_ne_zero.mpr hx
      rw [ite_eq_right hx, zmod_geom_sum_eq_zero_of_ne_zero (p := p) hz]
      simp
  have hlhs : ((Finset.univ.filter (fun s : Y => f (S s) = linearOf α (S s))).card : ℂ) /
        (Fintype.card Y : ℂ) =
      complexAvg (fun s : Y => (if f (S s) = linearOf α (S s) then (1 : ℂ) else 0)) := by
    unfold complexAvg
    congr 1
    rw [← Finset.sum_boole]
  rw [hlhs, show (fun s : Y => (if f (S s) = linearOf α (S s) then (1 : ℂ) else 0)) =
      fun s : Y => (1 / (Fintype.card (ZMod p) : ℂ)) *
        ∑ a : ZMod p, psi p (a * (f (S s) - linearOf α (S s))) from funext hind]
  rw [PCP.complexAvg.const_mul]
  congr 1
  rw [PCP.complexAvg.sum
    (fun (a : ZMod p) (s : Y) => psi p (a * (f (S s) - linearOf α (S s))))]
  exact Finset.sum_congr rfl fun a _ => (innerS_zpFPow_linChi f a S α).symm

/-- Parseval (`sum_normSq_linFhat_eq_one`) with the summand written as `‖f̂_α‖²`: the numbers
`f̂_α²` form a probability distribution on frequencies, as the paper's proof of Theorem 3.5
requires (§3.3). -/
theorem sum_normSq_linFhat_eq_one_complex (f : ZpCube p m → ZMod p) :
    (∑ α : Fin m → ZMod p, ((‖linFhat f α‖ ^ 2 : ℝ) : ℂ)) = 1 := by
  rw [← sum_normSq_linFhat_eq_one f]
  exact Finset.sum_congr rfl fun α _ => by rw [Complex.mul_conj, ← Complex.sq_norm]

/-- Algebraic core of the second form of Lemma 3.6: exchanging the `α`-sum with the `a`-sum
turns `∑_α k_α · (1/p) ∑_a I(a, α)` into `(1/p)(1 + ∑_{a ≠ 0} ∑_α k_α I(a, α))`, provided the
weights `k` sum to `1` (Parseval) and `I(0, ·) ≡ 1`. -/
theorem sum_mul_avg_eq_of_parseval {ι : Type*} [Fintype ι]
    (k : ι → ℂ) (I : ZMod p → ι → ℂ) (hk : ∑ i : ι, k i = 1) (hI0 : ∀ i : ι, I 0 i = 1) :
    (∑ i : ι, k i * ((1 / (Fintype.card (ZMod p) : ℂ)) * ∑ a : ZMod p, I a i)) =
      (1 / (Fintype.card (ZMod p) : ℂ)) *
        (1 + ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, ∑ i : ι, k i * I a i) := by
  classical
  calc (∑ i : ι, k i * ((1 / (Fintype.card (ZMod p) : ℂ)) * ∑ a : ZMod p, I a i))
      = (1 / (Fintype.card (ZMod p) : ℂ)) * ∑ i : ι, ∑ a : ZMod p, k i * I a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (∑ a : ZMod p, k i * I a i) = k i * ∑ a : ZMod p, I a i from
          (Finset.mul_sum _ _ _).symm]
        ring
    _ = (1 / (Fintype.card (ZMod p) : ℂ)) * ∑ a : ZMod p, ∑ i : ι, k i * I a i := by
        rw [Finset.sum_comm]
    _ = (1 / (Fintype.card (ZMod p) : ℂ)) *
          ((∑ i : ι, k i * I 0 i) +
            ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, ∑ i : ι, k i * I a i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    _ = (1 / (Fintype.card (ZMod p) : ℂ)) *
          (1 + ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, ∑ i : ι, k i * I a i) := by
        congr 2
        rw [show (∑ i : ι, k i * I 0 i) = ∑ i : ι, k i from
          Finset.sum_congr rfl fun i _ => by rw [hI0 i, mul_one]]
        exact hk

/-- The `a = 0` inner product is `1`. -/
theorem innerS_zpFPow_linChi_zero [Nonempty Y] (f : ZpCube p m → ZMod p) (S : Y → ZpCube p m)
    (α : Fin m → ZMod p) :
    innerS (fun s : Y => zpFPow f 0 (S s))
      (fun s : Y => linChi (fun i => (0 : ZMod p) * α i) (S s)) = 1 := by
  classical
  have hY : (Fintype.card Y : ℂ) ≠ 0 := by
    have h : 0 < Fintype.card Y := Fintype.card_pos
    exact_mod_cast h.ne'
  rw [innerS_zpFPow_linChi, show
      (fun s : Y => psi p ((0 : ZMod p) * (f (S s) - linearOf α (S s)))) = fun _ : Y => (1 : ℂ)
      from funext fun s => by rw [zero_mul, AddChar.map_zero_eq_one]]
  unfold complexAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- **Lemma 3.6, second displayed formula** (§3.3).  For `f` preserving scalar
multiplication, the acceptance probability of Derandomized AffTest`_S^f` is
```
∑_α f̂_α² · Pr_{y ∈ S}[f(y) = χ_α(y)].
```

*Proof.*  Expand each `S`-restricted agreement rate by orthogonality
(`zpAgreementRateOn_eq`) and exchange the two summations; the `a = 0` slice contributes
`∑_α f̂_α² = 1` by Parseval, leaving the first displayed formula. -/
theorem zpDerandAffAcceptance_eq_sum_linFhat_mul_agreement [Nonempty Y]
    {f : ZpCube p m → ZMod p} (hf : RespectsExp f) (S : Y → ZpCube p m) :
    zpDerandAffAcceptance f S =
      ∑ α : Fin m → ZMod p,
        ((‖linFhat f α‖ ^ 2 : ℝ) : ℂ) *
          (((Finset.univ.filter (fun s : Y => f (S s) = linearOf α (S s))).card : ℂ) /
            (Fintype.card Y : ℂ)) := by
  classical
  rw [zpDerandAffAcceptance_eq_sum_linFhat hf S]
  refine Eq.symm ?_
  rw [show (∑ α : Fin m → ZMod p, ((‖linFhat f α‖ ^ 2 : ℝ) : ℂ) *
        (((Finset.univ.filter (fun s : Y => f (S s) = linearOf α (S s))).card : ℂ) /
          (Fintype.card Y : ℂ))) =
      ∑ α : Fin m → ZMod p, ((‖linFhat f α‖ ^ 2 : ℝ) : ℂ) *
        ((1 / (Fintype.card (ZMod p) : ℂ)) *
          ∑ a : ZMod p, innerS (fun s : Y => zpFPow f a (S s))
            (fun s : Y => linChi (fun i => a * α i) (S s))) from
    Finset.sum_congr rfl fun α _ => by rw [zpAgreementRateOn_eq f S α]]
  exact sum_mul_avg_eq_of_parseval _ _ (sum_normSq_linFhat_eq_one_complex f)
    (fun α => innerS_zpFPow_linChi_zero f S α)

end AgreementForm

end

end
end PCP.BSVW03
