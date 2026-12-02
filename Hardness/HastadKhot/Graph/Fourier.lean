import Hardness.HastadKhot.Graph.Soundness
import Hardness.HastadKhot.Iterated.Fixing

/-!
# The Fourier chain of Håstad–Khot §3.2.2

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.2, the computation in the proof of Theorem 3.4 from the
expression for `T_{2d}` to the upper estimates for `|T_{2d}|` in the cases `d` even and `d` odd.

This file proves that *upper estimate* for the complete bipartite term `T_{2d}`.  It is used by
`abs_TS_Zbip_le_bipTermSum` (in `Hardness.HastadKhot.Graph.Test`), and from there
`exists_strategy_bipartite_TS_pow`; the *lower* estimate on the success probability of the
decoded strategy and the extraction of a prover strategy are in `Hardness.HastadKhot.Graph.Decoding`
and `Hardness.HastadKhot.Graph.Soundness`.

## The shape of the argument

Write `D` for the number of columns and `i₀ ≠ i₁` for the two left indices of the complete
bipartite pattern.  At a fixed question `(U, W_1, …, W_m)`:

1. The algebra (the paper's expression for `T_{2d}`).  Each `g_l` occurs in exactly the two tests
   `(i₀, l)` and `(i₁, l)`, and `B_l(g_l)` is `±1`, so it cancels
   (`accSign_mul_accSign_cancel_g`).  What is left factorises as `prod_pair_quad`:
   * a `g`-part `∏_l B_l(h_{i₀l}) B_l(h_{i₁l})`,
   * an `f`-part `(A(f_{i₀}) A(f_{i₁}))^D`,
   * and an `f',g'`-part `∏_l (A(f'_{i₀}) A(f'_{i₁}) ∧ B_l(g'_l))`, which by `prod_sgn_and_eq` is
     the **four**-term expression `(1 + u + C − uC)/2`, with `u = A(f'_{i₀})A(f'_{i₁})` and
     `C = ∏_l B_l(g'_l)`; the paper writes its terms as `u^a (∏_l χ_{β_l}(…)) C^b`, `a, b ∈ {0,1}`.
2. The `g`-average `E_g[B_l(h_{i₀l}) B_l(h_{i₁l})] = ∑_β B̂_β² χ_β(f_{i₀}f_{i₁}) χ_β(…)`:
   `avg_g_pair`.  It is `basicTest_inner_expansion`'s `g`-step with two *different* left query
   functions, and the same orthogonality collapse proves it.
3. The `f`-average, after expanding the product over the columns.  The `f`-dependence is
   `χ_T(f_{i₀}) A(f_{i₀})^D` and the same at `i₁`, where `T = ⊕_l π₂(β_l)`
   (`chi_prod_parityUnion`); its average is `Â_T` for odd `D` and `[T = ∅]` for even `D`, so the
   pair average is exactly `alphaWeight A D T` (`avg_f_pow_chi`, `uavg_f_pair_alphaWeight`).  This
   is why `alphaWeight` is indexed by the *column count*.
4. The `f', g'` estimate: `abs_avg_fg_prime_le`.  Only the distinguished column is kept —
   `π(β_{l₀}) ⊆ α'` — which is all `bipTermSum` needs, and then the two surviving `g'` averages are
   `avg_restrictSet_empty` and `avg_abs_fhat_restrictSet_le`, i.e. the one-variable Cauchy–Schwarz
   estimate `E_{f'}|B̂_{β ∩ π⁻¹(α)}| ≤ 2^{−|π(β)|/2}` of the basic test.  The four terms and the two
   values of `b` give the factor `2` that `geomFactor` carries.

Keeping only the distinguished column is what makes the paper's `d`-fold Cauchy–Schwarz
unnecessary here: the other `d − 1` columns are discarded with `|B̂| ≤ 1`, and the surviving one is
the *one-variable* estimate that the proof of Lemma 3.2 (soundness of the basic test) already
proves.

## Assembly

`abs_uavg_prod_cols_le` gives the chain at a **fixed question**.
`sum_iterQ_bipColSum_eq` identifies the average of `bipColSum` against the iterated-test
question distribution `iterQ` with `bipTermSum`. The final theorem
`abs_TS_le_bipTermSum_of_pattern` combines this identity with the fixed-question estimate.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## Averaging a coordinatewise product over a tuple

The `4k` query functions of the iterated test live in function spaces `Fin k → BoolCube _`, and
every average below is over such a space of a product of factors each depending on one coordinate.
-/

section UAvgPi

variable {γ : Type*} [Fintype γ] [Nonempty γ]

omit [Nonempty γ] in
/-- **Averaging a coordinatewise product factorises.** -/
theorem uavg_pi_prod {k : ℕ} (F : Fin k → γ → ℝ) :
    uavg (fun z : Fin k → γ => ∏ l : Fin k, F l (z l)) = ∏ l : Fin k, uavg (F l) := by
  classical
  have hcard : (Fintype.card (Fin k → γ) : ℝ) = (Fintype.card γ : ℝ) ^ k := by
    rw [Fintype.card_pi]
    simp
  unfold uavg
  rw [sum_pi_prod' (Y := γ) F, hcard, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The same, over a subset of the coordinates: the coordinates outside `s` are averaged away. -/
theorem uavg_pi_prod_subset {k : ℕ} (s : Finset (Fin k)) (F : Fin k → γ → ℝ) :
    uavg (fun z : Fin k → γ => ∏ l ∈ s, F l (z l)) = ∏ l ∈ s, uavg (F l) := by
  classical
  have key := uavg_pi_prod (fun l : Fin k => if l ∈ s then F l else fun _ : γ => (1 : ℝ))
  have h1 : ∀ z : Fin k → γ,
      (∏ l : Fin k, (if l ∈ s then F l else fun _ : γ => (1 : ℝ)) (z l))
        = ∏ l ∈ s, F l (z l) := by
    intro z
    have hsub := Finset.prod_subset (Finset.subset_univ s)
      (f := fun l : Fin k => (if l ∈ s then F l else fun _ : γ => (1 : ℝ)) (z l))
      (fun l _ hl => by simp [hl])
    rw [← hsub]
    exact Finset.prod_congr rfl fun l hl => by simp [hl]
  have h2 : (∏ l : Fin k, uavg (if l ∈ s then F l else fun _ : γ => (1 : ℝ)))
      = ∏ l ∈ s, uavg (F l) := by
    have hsub := Finset.prod_subset (Finset.subset_univ s)
      (f := fun l : Fin k => uavg (if l ∈ s then F l else fun _ : γ => (1 : ℝ)))
      (fun l _ hl => by simp [hl, uavg_const])
    rw [← hsub]
    exact Finset.prod_congr rfl fun l hl => by simp [hl]
  rw [uavg_congr (fun z => (h1 z).symm), key, h2]

omit [Nonempty γ] in
/-- Uniform averages are linear. -/
theorem uavg_lin (a b : ℝ) (X Y : γ → ℝ) :
    uavg (fun z : γ => a * X z + b * Y z) = a * uavg X + b * uavg Y := by
  unfold uavg
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [Nonempty γ] in
theorem uavg_const_mul (c : ℝ) (F : γ → ℝ) : uavg (fun z : γ => c * F z) = c * uavg F := by
  unfold uavg; rw [← Finset.mul_sum]; ring

omit [Nonempty γ] in
theorem uavg_mul_const (F : γ → ℝ) (c : ℝ) : uavg (fun z : γ => F z * c) = uavg F * c := by
  unfold uavg; rw [← Finset.sum_mul]; ring

/-- A one-coordinate integrand. -/
theorem uavg_coord {k : ℕ} (i : Fin k) (Ψ : γ → ℝ) :
    uavg (fun z : Fin k → γ => Ψ (z i)) = uavg Ψ := by
  classical
  have h := uavg_pi_prod_subset ({i} : Finset (Fin k)) (fun _ : Fin k => Ψ)
  simpa using h

end UAvgPi

/-- Three nested averages of `c · (Fp a · Q b e)` factor: the constant comes out, the first
coordinate is averaged alone, and the last two together. -/
theorem uavg_triple_factor {γ δ ε : Type*} [Fintype γ] [Fintype δ] [Fintype ε]
    (c : ℝ) (Fp : γ → ℝ) (Q : δ → ε → ℝ) :
    uavg (fun a : γ => uavg (fun b : δ => uavg (fun e : ε => c * (Fp a * Q b e))))
      = c * (uavg Fp * uavg (fun b : δ => uavg (fun e : ε => Q b e))) := by
  have h1 : ∀ a : γ, uavg (fun b : δ => uavg (fun e : ε => c * (Fp a * Q b e)))
      = c * (Fp a * uavg (fun b : δ => uavg (fun e : ε => Q b e))) := by
    intro a
    have h2 : ∀ b : δ, uavg (fun e : ε => c * (Fp a * Q b e))
        = c * (Fp a * uavg (fun e : ε => Q b e)) := by
      intro b; rw [uavg_const_mul, uavg_const_mul]
    rw [uavg_congr h2, uavg_const_mul, uavg_const_mul]
  rw [uavg_congr h1, uavg_const_mul, uavg_mul_const]

/-- **Averaging the product of two distinct coordinates.**  Over the uniform choice of the tuple,
`f_{i₀} f_{i₁}` is distributed like a single uniform cube point: `z ↦ z` with the `i₀`-coordinate
multiplied by the `i₁`-coordinate is an involution of the tuple space. -/
theorem uavg_mul_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {i₀ i₁ : Fin k}
    (h : i₀ ≠ i₁) (Ψ : BoolCube ι → ℝ) :
    uavg (fun z : Fin k → BoolCube ι => Ψ (BoolCube.mul (z i₀) (z i₁))) = Boolean.Cube.avg (ι := ι) Ψ := by
  classical
  have hinv : Function.Involutive
      (fun z : Fin k → BoolCube ι => Function.update z i₀ (BoolCube.mul (z i₀) (z i₁))) := by
    intro z
    funext l
    by_cases hl : l = i₀
    · subst hl
      simp only [Function.update_self, Function.update_of_ne (Ne.symm h)]
      rw [BoolCube.mul_assoc, BoolCube.mul_self, BoolCube.mul_one]
    · simp only [Function.update_of_ne hl]
  have hEq := uavg_equiv (hinv.toPerm _) (fun z : Fin k → BoolCube ι => Ψ (z i₀))
  have hpt : ∀ z : Fin k → BoolCube ι,
      Ψ ((hinv.toPerm _) z i₀) = Ψ (BoolCube.mul (z i₀) (z i₁)) := by
    intro z
    simp [Function.Involutive.toPerm]
  rw [uavg_congr (fun z => (hpt z).symm), hEq, uavg_coord i₀ Ψ, uavg_eq_cube_avg]

/-- **Expanding a product of sums over the columns**, as in the paper's substitution of the
`g`-average into the expression for `T_{2d}`.  The columns outside `cols` are given the point mass
at `e` (in the application, `β_l = ∅`), so that the resulting families are indexed by all of
`Fin m`. -/
theorem prod_sum_split {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (cols : Finset (Fin m))
    (e : κ) (f : Fin m → κ → ℝ) :
    (∏ l ∈ cols, ∑ b : κ, f l b)
      = ∑ bv : Fin m → κ,
          (∏ l ∈ cols, f l (bv l)) * ∏ l ∈ colsᶜ, (if bv l = e then (1 : ℝ) else 0) := by
  classical
  set f' : Fin m → κ → ℝ :=
    fun l b => if l ∈ cols then f l b else (if b = e then (1 : ℝ) else 0) with hf'
  have hsum : ∀ l : Fin m, (∑ b : κ, f' l b) = if l ∈ cols then (∑ b : κ, f l b) else 1 := by
    intro l
    by_cases hl : l ∈ cols
    · simp [hf', hl]
    · simp [hf', hl]
  have hprod : ∀ bv : Fin m → κ, (∏ l : Fin m, f' l (bv l))
      = (∏ l ∈ cols, f l (bv l)) * ∏ l ∈ colsᶜ, (if bv l = e then (1 : ℝ) else 0) := by
    intro bv
    rw [← Finset.prod_mul_prod_compl cols (fun l => f' l (bv l))]
    congr 1
    · exact Finset.prod_congr rfl fun l hl => by simp [hf', hl]
    · exact Finset.prod_congr rfl fun l hl => by
        simp [hf', Finset.mem_compl.mp hl]
  have hfinal : (∏ l : Fin m, ∑ b : κ, f' l b) = ∏ l ∈ cols, ∑ b : κ, f l b := by
    rw [Finset.prod_congr rfl fun l _ => hsum l,
      ← Finset.prod_mul_prod_compl cols (fun l => if l ∈ cols then (∑ b : κ, f l b) else 1)]
    have e1 : (∏ l ∈ cols, (if l ∈ cols then (∑ b : κ, f l b) else 1))
        = ∏ l ∈ cols, ∑ b : κ, f l b :=
      Finset.prod_congr rfl fun l hl => by simp [hl]
    have e2 : (∏ l ∈ colsᶜ, (if l ∈ cols then (∑ b : κ, f l b) else 1)) = 1 :=
      Finset.prod_eq_one fun l hl => by simp [Finset.mem_compl.mp hl]
    rw [e1, e2, mul_one]
  calc (∏ l ∈ cols, ∑ b : κ, f l b) = ∏ l : Fin m, ∑ b : κ, f' l b := hfinal.symm
    _ = ∑ bv : Fin m → κ, ∏ l : Fin m, f' l (bv l) := (sum_pi_prod' (Y := κ) f').symm
    _ = _ := Finset.sum_congr rfl fun bv _ => hprod bv

/-! ## Characters of an iterated symmetric difference -/

section ChiParity

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A `±1` value raised to a power is itself for an odd exponent and `1` for an even one. -/
theorem sgn_pow (b : Bool) (n : ℕ) :
    Boolean.Cube.sgn b ^ n = if Odd n then Boolean.Cube.sgn b else 1 := by
  cases b
  · simp
  · by_cases hn : Odd n
    · rw [ite_eq_left hn]
      simpa using hn.neg_one_pow
    · rw [ite_eq_right hn]
      simpa using (Nat.not_odd_iff_even.mp hn).neg_one_pow

/-- **The product of characters is the character of the iterated symmetric difference**:
`∏_i χ_{T_i} = χ_{⊕_i T_i}`. -/
theorem chi_prod_parityUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Finset A) (x : BoolCube A) :
    (∏ i : ι, Boolean.Cube.χ (T i) x) = Boolean.Cube.χ (parityUnion T) x := by
  classical
  have hone : ∀ i : ι, Boolean.Cube.χ (T i) x = ∏ a : A, (if a ∈ T i then Boolean.Cube.sgn (x a) else 1) := by
    intro i
    rw [Boolean.Cube.χ, ← Finset.prod_filter]
    exact Finset.prod_congr (by ext a; simp) fun _ _ => rfl
  rw [Finset.prod_congr rfl fun i _ => hone i, Finset.prod_comm]
  have hcol : ∀ a : A, (∏ i : ι, (if a ∈ T i then Boolean.Cube.sgn (x a) else 1))
      = if a ∈ parityUnion T then Boolean.Cube.sgn (x a) else 1 := by
    intro a
    have hp : (∏ i : ι, (if a ∈ T i then Boolean.Cube.sgn (x a) else 1))
        = Boolean.Cube.sgn (x a) ^ (pcount T a) := by
      rw [pcount, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun i _ => by
        by_cases hi : a ∈ T i <;> simp [hi]
    rw [hp, sgn_pow]
    by_cases hm : a ∈ parityUnion T
    · rw [ite_eq_left hm, ite_eq_left (mem_parityUnion.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun hc => hm (mem_parityUnion.mpr hc))]
  rw [Finset.prod_congr rfl fun a _ => hcol a, ← Finset.prod_filter, Boolean.Cube.χ]
  exact Finset.prod_congr (by ext a; simp) fun _ _ => rfl

end ChiParity

/-! ## The two tests of a column, and the four-term expansion of the `∧` -/

section AndAlgebra

variable {ι : Type*}

/-- Two `∧`s against the same `±1` value combine: `(b ∧ c₀)(b ∧ c₁) = b ∧ (c₀ c₁)`. -/
theorem sgn_and_pair (b c₀ c₁ : Bool) :
    Boolean.Cube.sgn (b && c₀) * Boolean.Cube.sgn (b && c₁) = Boolean.Cube.sgn (b && (Bool.xor c₀ c₁)) := by
  cases b <;> cases c₀ <;> cases c₁ <;> norm_num

/-- **The four-term expansion.**  `∏_l (u ∧ b_l) = u ∧ ∏_l b_l`, written out with
`x ∧ y = (1 + x + y − xy)/2` — the **four** terms `a, b ∈ {0,1}` of the paper's display. -/
theorem prod_sgn_and_eq (s : Finset ι) (b : ι → Bool) (u : Bool) :
    (∏ l ∈ s, Boolean.Cube.sgn (b l && u))
      = (1 + Boolean.Cube.sgn u + (∏ l ∈ s, Boolean.Cube.sgn (b l))
          - Boolean.Cube.sgn u * ∏ l ∈ s, Boolean.Cube.sgn (b l)) / 2 := by
  cases u
  · simp
  · simp only [Bool.and_true, Boolean.Cube.sgn_true]
    ring

/-- **The paper's expression for `T_{2d}`, factorised.**  The product over the columns of the pair
of tests of a column separates into a `g`-part, an `f`-part and the four-term `f', g'` part. -/
theorem prod_pair_quad (s : Finset ι) (p q : ι → ℝ) (a₀ a₁ : ℝ) (b : ι → Bool) (c₀ c₁ : Bool) :
    (∏ l ∈ s, (p l * a₀ * Boolean.Cube.sgn (b l && c₀)) * (q l * a₁ * Boolean.Cube.sgn (b l && c₁)))
      = (∏ l ∈ s, p l * q l) * (a₀ * a₁) ^ s.card
        * ((1 + Boolean.Cube.sgn c₀ * Boolean.Cube.sgn c₁ + (∏ l ∈ s, Boolean.Cube.sgn (b l))
            - Boolean.Cube.sgn c₀ * Boolean.Cube.sgn c₁ * ∏ l ∈ s, Boolean.Cube.sgn (b l)) / 2) := by
  classical
  have hstep : ∀ l ∈ s,
      (p l * a₀ * Boolean.Cube.sgn (b l && c₀)) * (q l * a₁ * Boolean.Cube.sgn (b l && c₁))
        = (p l * q l) * (a₀ * a₁) * Boolean.Cube.sgn (b l && (Bool.xor c₀ c₁)) := by
    intro l _
    rw [← sgn_and_pair (b l) c₀ c₁]; ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, prod_sgn_and_eq s b (Bool.xor c₀ c₁), BoolCube.sgn_xor]

end AndAlgebra

/-! ## The `g`-average of the two tests of a column -/

section Fourier

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- **The `g`-average of the two tests of a column.**  `g_l` occurs in `T_{2d}` only through
`h_{i₀l}` and `h_{i₁l}`, and averaging over it collapses the two Fourier expansions onto the
diagonal:

`E_{g}[B(h_{i₀}) B(h_{i₁})] = ∑_β B̂_β² χ_{π₂β}(f_{i₀}) χ_{π₂β}(f_{i₁}) χ_β(g' ∧ f'_{i₀})
χ_β(g' ∧ f'_{i₁})`.

This is `basicTest_inner_expansion`'s `g`-step with two *different* left query functions; the
orthogonality collapse `avg_sum_chi_mul_sum_chi_id` proves it verbatim. -/
theorem avg_g_pair (π : R → L) (Bt : BoolCube R → Bool)
    (f₀ f₁ f'₀ f'₁ : BoolCube L) (g' : BoolCube R) :
    Boolean.Cube.avg (ι := R) (fun g : BoolCube R =>
        BoolCube.signEval Bt (thirdQuery π f₀ f'₀ g g')
          * BoolCube.signEval Bt (thirdQuery π f₁ f'₁ g g'))
      = ∑ β : Finset R, Boolean.Cube.fhat (BoolCube.signEval Bt) β ^ 2
          * (Boolean.Cube.χ (PCP.Fourier.parityImage π β) f₀ * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f₁)
          * (Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f'₀))
              * Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f'₁))) := by
  classical
  set b : Finset R → ℝ := Boolean.Cube.fhat (BoolCube.signEval Bt) with hb
  have hBexp : ∀ x : BoolCube R,
      BoolCube.signEval Bt x = ∑ T : Finset R, b T * Boolean.Cube.χ T x :=
    fun x => congrFun (Boolean.Cube.fourier_expand (BoolCube.signEval Bt)) x
  have hstep : ∀ g : BoolCube R,
      BoolCube.signEval Bt (thirdQuery π f₀ f'₀ g g')
          * BoolCube.signEval Bt (thirdQuery π f₁ f'₁ g g')
        = (∑ β : Finset R,
            (b β * Boolean.Cube.χ (PCP.Fourier.parityImage π β) f₀
              * Boolean.Cube.χ β (andCube g' (BoolCube.pullback π f'₀))) * Boolean.Cube.χ β g)
          * ∑ T : Finset R,
            (b T * Boolean.Cube.χ (PCP.Fourier.parityImage π T) f₁
              * Boolean.Cube.χ T (andCube g' (BoolCube.pullback π f'₁))) * Boolean.Cube.χ T g := by
    intro g
    rw [hBexp (thirdQuery π f₀ f'₀ g g'), hBexp (thirdQuery π f₁ f'₁ g g')]
    congr 1
    · exact Finset.sum_congr rfl fun β _ => by rw [chi_thirdQuery]; ring
    · exact Finset.sum_congr rfl fun T _ => by rw [chi_thirdQuery]; ring
  simp_rw [hstep]
  rw [avg_sum_chi_mul_sum_chi_id]
  exact Finset.sum_congr rfl fun β _ => by ring

/-! ## The `f`-average, and `alphaWeight` -/

omit [Fintype R] [DecidableEq R] in
/-- **The `f`-average, one of the two left indices.**  The dependence on `f_i` is
`χ_T(f_i) A(f_i)^D` with `T = ⊕_l π₂(β_l)` and `D` the number of columns; its average is `Â_T` for
odd `D` and `[T = ∅]` for even `D`, which is exactly the paper's split on the parity of `d`. -/
theorem avg_f_pow_chi (At : BoolCube L → Bool) (D : ℕ) (T : Finset L) :
    Boolean.Cube.avg (ι := L) (fun f : BoolCube L => Boolean.Cube.χ T f * BoolCube.signEval At f ^ D)
      = if Odd D then Boolean.Cube.fhat (BoolCube.signEval At) T else (if T = ∅ then 1 else 0) := by
  classical
  have hpt : ∀ f : BoolCube L,
      BoolCube.signEval At f ^ D = if Odd D then BoolCube.signEval At f else 1 :=
    fun f => sgn_pow (At f) D
  by_cases hD : Odd D
  · simp_rw [hpt, ite_eq_left hD]
    exact avg_chi_mul_signEval At T
  · simp_rw [hpt, ite_eq_right hD, mul_one]
    exact avg_chi_eq_ite T

omit [Fintype R] [DecidableEq R] in
/-- **The `f`-average, both left indices**: it is `alphaWeight` at the column count.  This is why
`alphaWeight` needs no parity flag — one weight covers the even and the odd case. -/
theorem uavg_f_pair_alphaWeight {k : ℕ} {i₀ i₁ : Fin k} (h : i₀ ≠ i₁)
    (At : BoolCube L → Bool) (D : ℕ) (T : Finset L) :
    uavg (fun z : Fin k → BoolCube L =>
        (Boolean.Cube.χ T (z i₀) * BoolCube.signEval At (z i₀) ^ D)
          * (Boolean.Cube.χ T (z i₁) * BoolCube.signEval At (z i₁) ^ D))
      = alphaWeight At D T := by
  classical
  have hpair : ∀ z : Fin k → BoolCube L,
      (Boolean.Cube.χ T (z i₀) * BoolCube.signEval At (z i₀) ^ D)
          * (Boolean.Cube.χ T (z i₁) * BoolCube.signEval At (z i₁) ^ D)
        = ∏ l ∈ ({i₀, i₁} : Finset (Fin k)),
            (Boolean.Cube.χ T (z l) * BoolCube.signEval At (z l) ^ D) :=
    fun z => (Finset.prod_pair (M := ℝ)
      (f := fun l : Fin k => Boolean.Cube.χ T (z l) * BoolCube.signEval At (z l) ^ D) h).symm
  rw [uavg_congr hpair,
    uavg_pi_prod_subset ({i₀, i₁} : Finset (Fin k))
      (fun _ : Fin k => fun f : BoolCube L => Boolean.Cube.χ T f * BoolCube.signEval At f ^ D),
    Finset.prod_pair h, uavg_eq_cube_avg, avg_f_pow_chi]
  unfold alphaWeight
  by_cases hD : Odd D
  · rw [ite_eq_left hD, ite_eq_left hD]; ring
  · rw [ite_eq_right hD, ite_eq_right hD]
    by_cases hT : T = ∅ <;> simp [hT]

/-! ## The `f'`, `g'` estimate

Only the distinguished column survives.  The paper's bound is `2^{−|α'|/2}` with
`α' = ∪_l π(β_l)`; since `π(β_{l₀}) ⊆ α'` that is at most `2^{−|π(β_{l₀})|/2}`, which is what
`bipTermSum`'s `geomFactor` carries and all the rest of the proof uses.  Keeping only one column is
also what makes the paper's `d`-fold Cauchy–Schwarz unnecessary: the other columns are discarded
using `|B̂| ≤ 1`, and the surviving one is the *one-variable* Cauchy–Schwarz estimate of the basic
test. -/

section FGPrime

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- Two `∧`s of the same `g'` against two pullbacks combine into one, against the product. -/
theorem chi_andCube_pair (π : R → L) (β : Finset R) (g : BoolCube R) (f₀ f₁ : BoolCube L) :
    Boolean.Cube.χ β (andCube g (BoolCube.pullback π f₀))
        * Boolean.Cube.χ β (andCube g (BoolCube.pullback π f₁))
      = Boolean.Cube.χ β (andCube g (BoolCube.pullback π (BoolCube.mul f₀ f₁))) := by
  classical
  unfold Boolean.Cube.χ
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun y _ => sgn_and_pair (g y) (f₀ (π y)) (f₁ (π y))

/-- The arithmetic of the last step: a nonnegative weight times a bounded average. -/
theorem abs_mul_mul_le {c a z g : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hz : |z| ≤ g) :
    |c * (a * z)| ≤ c * a * g := by
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg ha]
  calc c * (a * |z|) = c * a * |z| := by ring
    _ ≤ c * a * g := mul_le_mul_of_nonneg_left hz (mul_nonneg hc ha)

/-- A product of factors in `[0,1]` is at most any one of them. -/
theorem prod_le_of_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) {l₀ : ι} (hl₀ : l₀ ∈ s)
    (a : ι → ℝ) (h0 : ∀ l, 0 ≤ a l) (h1 : ∀ l, a l ≤ 1) : (∏ l ∈ s, a l) ≤ a l₀ := by
  classical
  have hsplit : (∏ l ∈ s, a l) = (∏ l ∈ s.erase l₀, a l) * a l₀ :=
    (Finset.prod_erase_mul s a hl₀).symm
  have hle : (∏ l ∈ s.erase l₀, a l) ≤ 1 :=
    Finset.prod_le_one₀ (fun l _ => h0 l) (fun l _ => h1 l)
  have hnn : (0 : ℝ) ≤ ∏ l ∈ s.erase l₀, a l := Finset.prod_nonneg fun l _ => h0 l
  rw [hsplit]
  nlinarith [h0 l₀]

omit [Fintype L] [DecidableEq L] in
/-- **The `g'`-average of the four terms.**  Two of the four terms have `b = 0` and are the
empty-set indicator; the other two have `b = 1` and are the Fourier coefficient at the restricted
set. -/
theorem uavg_gprime_eq {k : ℕ} (s : Finset (Fin k)) (Bt : Fin k → BoolCube R → Bool)
    (γ : Fin k → Finset R) (u : ℝ) :
    uavg (fun G' : Fin k → BoolCube R =>
        (∏ l ∈ s, Boolean.Cube.χ (γ l) (G' l))
          * ((1 + u + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
              - u * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2))
      = ((1 + u) / 2) * (∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0))
        + ((1 - u) / 2) * ∏ l ∈ s, Boolean.Cube.fhat (BoolCube.signEval (Bt l)) (γ l) := by
  classical
  have hrw : ∀ G' : Fin k → BoolCube R,
      (∏ l ∈ s, Boolean.Cube.χ (γ l) (G' l))
          * ((1 + u + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
              - u * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2)
        = ((1 + u) / 2) * (∏ l ∈ s, Boolean.Cube.χ (γ l) (G' l))
          + ((1 - u) / 2)
              * ∏ l ∈ s, (Boolean.Cube.χ (γ l) (G' l) * BoolCube.signEval (Bt l) (G' l)) := by
    intro G'
    rw [Finset.prod_mul_distrib]
    ring
  have h1 : (∏ l ∈ s, uavg (fun g : BoolCube R => Boolean.Cube.χ (γ l) g))
      = ∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0) :=
    Finset.prod_congr rfl fun l _ => by rw [uavg_eq_cube_avg]; exact avg_chi_eq_ite (γ l)
  have h2 : (∏ l ∈ s, uavg (fun g : BoolCube R =>
        Boolean.Cube.χ (γ l) g * BoolCube.signEval (Bt l) g))
      = ∏ l ∈ s, Boolean.Cube.fhat (BoolCube.signEval (Bt l)) (γ l) :=
    Finset.prod_congr rfl fun l _ => by
      rw [uavg_eq_cube_avg]; exact avg_chi_mul_signEval (Bt l) (γ l)
  rw [uavg_congr hrw, uavg_lin,
    uavg_pi_prod_subset s (fun l : Fin k => fun g : BoolCube R => Boolean.Cube.χ (γ l) g),
    uavg_pi_prod_subset s (fun l : Fin k => fun g : BoolCube R =>
      Boolean.Cube.χ (γ l) g * BoolCube.signEval (Bt l) g), h1, h2]

omit [Fintype L] [DecidableEq L] in
/-- The four terms of the `f', g'` part, bounded by the distinguished column alone. -/
theorem abs_gprime_le {k : ℕ} (s : Finset (Fin k)) {l₀ : Fin k} (hl₀ : l₀ ∈ s)
    (Bt : Fin k → BoolCube R → Bool) (γ : Fin k → Finset R) {u : ℝ} (hu : |u| ≤ 1) :
    |((1 + u) / 2) * (∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0))
        + ((1 - u) / 2) * ∏ l ∈ s, Boolean.Cube.fhat (BoolCube.signEval (Bt l)) (γ l)|
      ≤ (if γ l₀ = ∅ then (1 : ℝ) else 0)
          + |Boolean.Cube.fhat (BoolCube.signEval (Bt l₀)) (γ l₀)| := by
  classical
  have hP1 : |∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0)|
      ≤ (if γ l₀ = ∅ then (1 : ℝ) else 0) := by
    have hnn : (0 : ℝ) ≤ ∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0) :=
      Finset.prod_nonneg fun l _ => by positivity
    rw [abs_of_nonneg hnn]
    exact prod_le_of_mem s hl₀ _ (fun l => by positivity)
      (fun l => by by_cases h : γ l = ∅ <;> simp [h])
  have hP2 : |∏ l ∈ s, Boolean.Cube.fhat (BoolCube.signEval (Bt l)) (γ l)|
      ≤ |Boolean.Cube.fhat (BoolCube.signEval (Bt l₀)) (γ l₀)| := by
    rw [Finset.abs_prod]
    exact prod_le_of_mem s hl₀ _ (fun l => abs_nonneg _)
      (fun l => abs_fhat_signEval_le_one (Bt l) (γ l))
  have hc1 : |(1 + u) / 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ))]
    have := abs_add_le (1 : ℝ) u
    rw [abs_one] at this
    linarith [hu, this]
  have hc2 : |(1 - u) / 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ))]
    have := abs_sub_abs_le_abs_sub (1 : ℝ) u
    have h2 := abs_sub (1 : ℝ) u
    have h3 : |(1 : ℝ) - u| ≤ |(1:ℝ)| + |u| := abs_sub _ _
    rw [abs_one] at h3
    linarith [hu, h3]
  calc |((1 + u) / 2) * (∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0))
        + ((1 - u) / 2) * ∏ l ∈ s, Boolean.Cube.fhat (BoolCube.signEval (Bt l)) (γ l)|
      ≤ |((1 + u) / 2) * (∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0))|
        + |((1 - u) / 2) * ∏ l ∈ s, Boolean.Cube.fhat (BoolCube.signEval (Bt l)) (γ l)| :=
        abs_add_le _ _
    _ ≤ (if γ l₀ = ∅ then (1 : ℝ) else 0)
          + |Boolean.Cube.fhat (BoolCube.signEval (Bt l₀)) (γ l₀)| := by
        rw [abs_mul, abs_mul]
        have hn1 : (0 : ℝ) ≤ |∏ l ∈ s, (if γ l = ∅ then (1 : ℝ) else 0)| := abs_nonneg _
        have hn2 : (0 : ℝ) ≤ |∏ l ∈ s, Boolean.Cube.fhat (BoolCube.signEval (Bt l)) (γ l)| :=
          abs_nonneg _
        nlinarith [abs_nonneg ((1 + u) / 2), abs_nonneg ((1 - u) / 2)]

/-- **The `f'`, `g'` estimate**, with only the distinguished column `l₀` kept.  The bound is
exactly `geomFactor`'s `2 · 2^{−|π(β_{l₀})|/2}`: the four terms of `x ∧ y = (1+x+y−xy)/2` produce
the empty-set indicator (`b = 0`) and the Fourier coefficient at the restricted set (`b = 1`), and
the one-variable Cauchy–Schwarz estimate bounds their `f'`-averages by `2^{−|π(β_{l₀})|}` and
`2^{−|π(β_{l₀})|/2}` respectively. -/
theorem abs_avg_fg_prime_le {k : ℕ} {i₀ i₁ : Fin k} (hne : i₀ ≠ i₁)
    (s : Finset (Fin k)) {l₀ : Fin k} (hl₀ : l₀ ∈ s)
    (At : BoolCube L → Bool) (Bt : Fin k → BoolCube R → Bool)
    (π : Fin k → R → L) (βv : Fin k → Finset R) :
    |uavg (fun F' : Fin k → BoolCube L => uavg (fun G' : Fin k → BoolCube R =>
        (∏ l ∈ s, (Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₀)))
                * Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₁)))))
          * ((1 + BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
                - BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                    * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2)))|
      ≤ 2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (π l₀) (βv l₀)).card) := by
  classical
  set Φ : BoolCube L → ℝ := fun f' =>
    (if restrictSet (π l₀) f' (βv l₀) = ∅ then (1 : ℝ) else 0)
      + |Boolean.Cube.fhat (BoolCube.signEval (Bt l₀)) (restrictSet (π l₀) f' (βv l₀))| with hΦ
  -- At a fixed `f'_{i₀}, f'_{i₁}` the `g'`-average is controlled by the distinguished column.
  have hinner : ∀ F' : Fin k → BoolCube L,
      |uavg (fun G' : Fin k → BoolCube R =>
        (∏ l ∈ s, (Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₀)))
                * Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₁)))))
          * ((1 + BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
                - BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                    * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2))|
        ≤ Φ (BoolCube.mul (F' i₀) (F' i₁)) := by
    intro F'
    have hchi : ∀ (G' : Fin k → BoolCube R) (l : Fin k),
        Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₀)))
            * Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₁)))
          = Boolean.Cube.χ (restrictSet (π l) (BoolCube.mul (F' i₀) (F' i₁)) (βv l)) (G' l) := by
      intro G' l
      rw [chi_andCube_pair, chi_andCube_pullback]
    have hcongr : ∀ G' : Fin k → BoolCube R,
        (∏ l ∈ s, (Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₀)))
                * Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₁)))))
            * ((1 + BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                  + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
                  - BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                      * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2)
          = (∏ l ∈ s,
                Boolean.Cube.χ (restrictSet (π l) (BoolCube.mul (F' i₀) (F' i₁)) (βv l)) (G' l))
              * ((1 + BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                    + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
                    - BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                        * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2) := by
      intro G'
      rw [Finset.prod_congr rfl fun l _ => hchi G' l]
    rw [uavg_congr hcongr,
      uavg_gprime_eq s Bt (fun l => restrictSet (π l) (BoolCube.mul (F' i₀) (F' i₁)) (βv l))]
    have hu : |BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)| ≤ 1 := by
      rw [abs_mul, abs_signEval, abs_signEval]; norm_num
    exact abs_gprime_le s hl₀ Bt _ hu
  -- Average over `f'`; only the product `f'_{i₀} f'_{i₁}` matters.
  calc |uavg (fun F' : Fin k → BoolCube L => uavg (fun G' : Fin k → BoolCube R =>
        (∏ l ∈ s, (Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₀)))
                * Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₁)))))
          * ((1 + BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
                - BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                    * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2)))|
      ≤ uavg (fun F' : Fin k → BoolCube L => |uavg (fun G' : Fin k → BoolCube R =>
        (∏ l ∈ s, (Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₀)))
                * Boolean.Cube.χ (βv l) (andCube (G' l) (BoolCube.pullback (π l) (F' i₁)))))
          * ((1 + BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                + (∏ l ∈ s, BoolCube.signEval (Bt l) (G' l))
                - BoolCube.signEval At (F' i₀) * BoolCube.signEval At (F' i₁)
                    * ∏ l ∈ s, BoolCube.signEval (Bt l) (G' l)) / 2))|) :=
        abs_uavg_le_uavg_abs _
    _ ≤ uavg (fun F' : Fin k → BoolCube L => Φ (BoolCube.mul (F' i₀) (F' i₁))) :=
        uavg_le_uavg hinner
    _ = Boolean.Cube.avg (ι := L) Φ := uavg_mul_coord hne Φ
    _ ≤ 2 * Real.sqrt ((1 / 2 : ℝ) ^ (projImage (π l₀) (βv l₀)).card) := by
        rw [hΦ, cube_avg_add, avg_restrictSet_empty]
        have h2 := avg_abs_fhat_restrictSet_le (π l₀) (Bt l₀) (βv l₀)
        have h3 := geom_factor_le (projImage (π l₀) (βv l₀)).card
        linarith

end FGPrime

end Fourier

/-! ## The expression for `T_{2d}`: the factors `B_l(g_l)` cancel in pairs

The complete bipartite pattern uses each `g_l` in exactly two of its basic tests — those with left
index `1` and `2` — and `B_l(g_l)` is `±1`, so the two occurrences cancel.  That is the first move
of the analysis of `T_{2d}`, and the only one that is pure algebra. -/

section EqT2d

variable {L R : Type*}

/-- `B(g)` is `±1`, so it squares to `1`. -/
theorem sgn_mul_self (b : Bool) : Boolean.Cube.sgn b * Boolean.Cube.sgn b = 1 := by
  cases b <;> norm_num

/-- A repeated `±1` factor drops out of a product of two `4`-fold products. -/
theorem mul_mul_cancel_of_sq_eq_one {s a b c d e f : ℝ} (hs : s * s = 1) :
    a * s * b * c * (d * s * e * f) = a * b * c * (d * e * f) := by
  rw [show a * s * b * c * (d * s * e * f) = (s * s) * (a * b * c * (d * e * f)) by ring, hs,
    one_mul]

/-- **The cancellation of `B(g)`, one column.**  Two basic tests sharing the pair `(g, g')` — the
two left indices of the complete bipartite pattern at a fixed `l` — have product free of `B(g)`:
the two occurrences of that `±1` value cancel. -/
theorem testProduct_mul_testProduct_cancel_g (π : R → L)
    (A : BoolCube L → Bool) (B : BoolCube R → Bool)
    (f₀ f₀' f₁ f₁' : BoolCube L) (g g' : BoolCube R) :
    testProduct π A B f₀ f₀' g g' * testProduct π A B f₁ f₁' g g'
      = (BoolCube.signEval B (thirdQuery π f₀ f₀' g g') * BoolCube.signEval A f₀
            * Boolean.Cube.sgn (B g' && A f₀'))
        * (BoolCube.signEval B (thirdQuery π f₁ f₁' g g') * BoolCube.signEval A f₁
            * Boolean.Cube.sgn (B g' && A f₁')) := by
  unfold testProduct BoolCube.signEval
  exact mul_mul_cancel_of_sq_eq_one (sgn_mul_self (B g))

end EqT2d

section EqT2dIter

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **The cancellation of `B_l(g_l)`** in the notation of the iterated test:
`Acc(i₀,i₀,l) · Acc(i₁,i₁,l)` does not involve `B_l(g_l)`. -/
theorem accSign_mul_accSign_cancel_g (G : ProjectionGame X Y A B)
    (P : PCP.Hastad.InnerProof G) {m : ℕ} (x : X) (yv : Fin m → Y) (w : IterQueries m A B)
    (i₀ i₁ l : Fin m) :
    accSign G P x yv w (i₀, i₀, l) * accSign G P x yv w (i₁, i₁, l)
      = (BoolCube.signEval (P.right (yv l))
            (thirdQuery (G.proj x (yv l)) (w.1 i₀) (w.2.1 i₀) (w.2.2.1 l) (w.2.2.2 l))
          * BoolCube.signEval (P.left x) (w.1 i₀)
          * Boolean.Cube.sgn (P.right (yv l) (w.2.2.2 l) && P.left x (w.2.1 i₀)))
        * (BoolCube.signEval (P.right (yv l))
            (thirdQuery (G.proj x (yv l)) (w.1 i₁) (w.2.1 i₁) (w.2.2.1 l) (w.2.2.2 l))
          * BoolCube.signEval (P.left x) (w.1 i₁)
          * Boolean.Cube.sgn (P.right (yv l) (w.2.2.2 l) && P.left x (w.2.1 i₁))) :=
  testProduct_mul_testProduct_cancel_g _ _ _ _ _ _ _ _ _

end EqT2dIter

/-! ## Assembly -/

section Assembly

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- **Peeling the average over the `4m` query functions** into the four tuple averages, in the
order `f`, `f'`, `g`, `g'`. -/
theorem uavg_queries_split {m : ℕ} (Φ : IterQueries m A B → ℝ) :
    uavg Φ = uavg (fun F : Fin m → BoolCube A => uavg (fun F' : Fin m → BoolCube A =>
      uavg (fun gg : Fin m → BoolCube B => uavg (fun g' : Fin m → BoolCube B =>
        Φ (F, F', gg, g'))))) := by
  refine (uavg_congr (fun z : IterQueries m A B => (rfl : Φ z = Φ (z.1, z.2)))).trans ?_
  rw [uavg_prod (fun a b => Φ (a, b))]
  refine uavg_congr fun F => ?_
  refine (uavg_congr (fun z : (Fin m → BoolCube A) × (Fin m → BoolCube B)
      × (Fin m → BoolCube B) => (rfl : Φ (F, z) = Φ (F, z.1, z.2)))).trans ?_
  rw [uavg_prod (fun a b => Φ (F, a, b))]
  refine uavg_congr fun F' => ?_
  refine (uavg_congr (fun z : (Fin m → BoolCube B) × (Fin m → BoolCube B) =>
      (rfl : Φ (F, F', z) = Φ (F, F', z.1, z.2)))).trans ?_
  rw [uavg_prod (fun a b => Φ (F, F', a, b))]

/-- The columns of the complete bipartite pattern `[2] × [d]` inside the `m`-iterated test. -/
def bipCols (m d : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun l : Fin m => l.val < d

theorem mem_bipCols {m d : ℕ} {l : Fin m} : l ∈ bipCols m d ↔ l.val < d := by
  simp [bipCols]

/-- **The effective number of columns is `min d m`.** -/
theorem card_bipCols (m d : ℕ) : (bipCols m d).card = min d m := by
  classical
  have hmap : bipCols m d = Finset.map (Fin.castLEEmb (min_le_right d m)) Finset.univ := by
    ext l
    simp only [mem_bipCols, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    constructor
    · intro hl
      exact ⟨⟨l.val, lt_min hl l.isLt⟩, by ext; rfl⟩
    · rintro ⟨j, rfl⟩
      exact lt_of_lt_of_le j.isLt (min_le_left d m)
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ### Splitting the `m` columns into the pattern and its complement

The bookkeeping of `sum_iterQ_bipColSum_eq` needs to marginalise the coordinates outside
`bipCols m D`.  Everything below is elementary reindexing along the splitting
`Fin D ⊕ Fin (m − D) ≃ Fin m`; none of it mentions the game or the proof. -/

/-- **The splitting of the `m` columns** into the `D` columns of the pattern and the rest. -/
def colSplit {D m : ℕ} (hDm : D ≤ m) : (Fin D ⊕ Fin (m - D)) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (by omega))

@[simp]
theorem colSplit_inl {D m : ℕ} (hDm : D ≤ m) (j : Fin D) :
    colSplit hDm (Sum.inl j) = Fin.castLE hDm j := by
  ext; simp [colSplit]

@[simp]
theorem colSplit_inr_val {D m : ℕ} (hDm : D ≤ m) (k : Fin (m - D)) :
    (colSplit hDm (Sum.inr k)).val = D + k.val := by
  simp [colSplit]

theorem colSplit_inr_injective {D m : ℕ} (hDm : D ≤ m) :
    Function.Injective (fun k : Fin (m - D) => colSplit hDm (Sum.inr k)) :=
  fun _ _ h => Sum.inr_injective ((colSplit hDm).injective h)

/-- The columns of the pattern are the image of `Fin.castLE`. -/
theorem bipCols_eq_map {D m : ℕ} (hDm : D ≤ m) :
    bipCols m D = Finset.map (Fin.castLEEmb hDm) Finset.univ := by
  ext l
  simp only [mem_bipCols, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · intro hl; exact ⟨⟨l.val, hl⟩, by ext; rfl⟩
  · rintro ⟨j, rfl⟩; exact j.isLt

/-- The columns outside the pattern are the right half of `colSplit`. -/
theorem compl_bipCols_eq_map {D m : ℕ} (hDm : D ≤ m) :
    (bipCols m D)ᶜ = Finset.map
      ⟨fun k : Fin (m - D) => colSplit hDm (Sum.inr k), colSplit_inr_injective hDm⟩
      Finset.univ := by
  ext l
  simp only [Finset.mem_compl, mem_bipCols, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, not_lt]
  constructor
  · intro hl
    refine ⟨⟨l.val - D, by omega⟩, ?_⟩
    apply Fin.ext
    rw [colSplit_inr_val]
    show D + (l.val - D) = l.val
    omega
  · rintro ⟨k, hk⟩
    rw [← hk, colSplit_inr_val]
    omega

/-- A sum over all `m` columns splits into the pattern and its complement. -/
theorem sum_fin_castLE_split {M : Type*} [AddCommMonoid M] {D m : ℕ} (hDm : D ≤ m)
    (f : Fin m → M) :
    (∑ l : Fin m, f l)
      = (∑ j : Fin D, f (Fin.castLE hDm j))
        + ∑ k : Fin (m - D), f (colSplit hDm (Sum.inr k)) := by
  rw [← Fintype.sum_equiv (colSplit hDm) (fun s => f (colSplit hDm s)) f (fun _ => rfl),
    Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by rw [colSplit_inl]) rfl

/-- Summing over the functions on a sum type is summing over the two halves. -/
theorem sum_sumArrow {Z : Type*} [Fintype Z] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (F : (ι ⊕ κ → Z) → ℝ) :
    (∑ u : ι ⊕ κ → Z, F u) = ∑ v : ι → Z, ∑ w : κ → Z, F (Sum.elim v w) := by
  classical
  have h1 : (∑ p : (ι → Z) × (κ → Z), F (Sum.elim p.1 p.2)) = ∑ u : ι ⊕ κ → Z, F u :=
    Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ Z).symm _ _ fun _ => rfl
  rw [← h1, Fintype.sum_prod_type]

/-- **Marginalising the columns outside the pattern.**  If the summand depends on the tuple only
through its restriction to the pattern, and the coordinates outside it carry a probability weight
`c`, then those coordinates sum away.  This is the weighted analogue of `uavg_pi_prod_subset`, and
it is step 2 of `sum_iterQ_bipColSum_eq`. -/
theorem sum_pi_marginal_castLE {Z : Type*} [Fintype Z] {D m : ℕ} (hDm : D ≤ m)
    (c : Z → ℝ) (hc : (∑ z : Z, c z) = 1) (H : (Fin D → Z) → ℝ) :
    (∑ zv : Fin m → Z,
        (∏ l ∈ (bipCols m D)ᶜ, c (zv l)) * H (fun j => zv (Fin.castLE hDm j)))
      = ∑ v : Fin D → Z, H v := by
  classical
  set E := colSplit hDm with hEdef
  have hsymm : ∀ j : Fin D, E.symm (Fin.castLE hDm j) = Sum.inl j := by
    intro j
    rw [Equiv.symm_apply_eq, hEdef, colSplit_inl]
  have htrans : (∑ zv : Fin m → Z,
        (∏ l ∈ (bipCols m D)ᶜ, c (zv l)) * H (fun j => zv (Fin.castLE hDm j)))
      = ∑ u : (Fin D ⊕ Fin (m - D)) → Z,
        (∏ l ∈ (bipCols m D)ᶜ, c (u (E.symm l)))
          * H (fun j => u (E.symm (Fin.castLE hDm j))) :=
    (Fintype.sum_equiv (Equiv.arrowCongr E (Equiv.refl Z)) _ _ fun _ => rfl).symm
  rw [htrans, sum_sumArrow]
  have hprod : ∀ (v : Fin D → Z) (w : Fin (m - D) → Z),
      (∏ l ∈ (bipCols m D)ᶜ, c (Sum.elim v w (E.symm l))) = ∏ k : Fin (m - D), c (w k) := by
    intro v w
    rw [compl_bipCols_eq_map hDm, Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Function.Embedding.coeFn_mk, ← hEdef, Equiv.symm_apply_apply, Sum.elim_inr]
  have hH : ∀ (v : Fin D → Z) (w : Fin (m - D) → Z),
      H (fun j => Sum.elim v w (E.symm (Fin.castLE hDm j))) = H v := by
    intro v w
    congr 1
    funext j
    rw [hsymm j, Sum.elim_inl]
  rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
    rw [hprod v w, hH v w]]
  have hone : (∑ w : Fin (m - D) → Z, ∏ k : Fin (m - D), c (w k)) = 1 := by
    rw [sum_pi_prod' (fun _ : Fin (m - D) => c), Finset.prod_congr rfl fun _ _ => hc]
    simp
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, hone, one_mul]

/-- **Reindexing a `pcount` along the pattern.**  A family that is `∅` outside `bipCols m D`
contributes nothing there, so its `pcount` is that of its restriction.  This is step 3 of
`sum_iterQ_bipColSum_eq`. -/
theorem pcount_ite_bipCols {A' : Type*} [Fintype A'] [DecidableEq A'] {D m : ℕ} (hDm : D ≤ m)
    (T : Fin m → Finset A') (a : A') :
    pcount (fun l : Fin m => if l ∈ bipCols m D then T l else ∅) a
      = pcount (fun j : Fin D => T (Fin.castLE hDm j)) a := by
  classical
  unfold pcount
  rw [sum_fin_castLE_split hDm
    (fun l : Fin m => if a ∈ (if l ∈ bipCols m D then T l else ∅) then 1 else 0)]
  have hleft : ∀ j : Fin D,
      (if a ∈ (if Fin.castLE hDm j ∈ bipCols m D then T (Fin.castLE hDm j) else ∅) then 1 else 0)
        = (if a ∈ T (Fin.castLE hDm j) then 1 else 0) := by
    intro j
    rw [ite_eq_left (mem_bipCols.mpr (by simp))]
  have hright : ∀ k : Fin (m - D),
      (if a ∈ (if colSplit hDm (Sum.inr k) ∈ bipCols m D then T (colSplit hDm (Sum.inr k))
        else ∅) then 1 else 0) = 0 := by
    intro k
    have hk : colSplit hDm (Sum.inr k) ∉ bipCols m D := by
      intro hc
      have hlt := mem_bipCols.mp hc
      rw [colSplit_inr_val] at hlt
      omega
    rw [ite_eq_right hk]
    simp
  rw [Finset.sum_congr rfl fun j _ => hleft j, Finset.sum_congr rfl fun k _ => hright k]
  simp

/-- **Reindexing a `parityUnion` along the pattern.** -/
theorem parityUnion_ite_bipCols {A' : Type*} [Fintype A'] [DecidableEq A'] {D m : ℕ}
    (hDm : D ≤ m) (T : Fin m → Finset A') :
    parityUnion (fun l : Fin m => if l ∈ bipCols m D then T l else ∅)
      = parityUnion (fun j : Fin D => T (Fin.castLE hDm j)) := by
  ext a
  simp only [mem_parityUnion, pcount_ite_bipCols hDm T a]

/-- **The paper's upper estimate for `|T_{2d}|`, at a fixed question.**  This is the bound that
the Fourier chain produces for the complete bipartite term, before the outer average over `U` and
the `W_l`: a sum over families of Fourier sets `(β_l)`, weighted by `∏_{l} B̂²_{l,β_l}`, by the
resonance weight `alphaWeight` at the *column count*, and by the geometric factor of the
distinguished column `l₀`.  The columns outside `cols` are forced to `β_l = ∅`. -/
def bipColSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {m : ℕ}
    (cols : Finset (Fin m)) (l₀ : Fin m) (x : X) (yv : Fin m → Y) : ℝ :=
  ∑ βv : Fin m → Finset B,
    ((∏ l ∈ cols, Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2)
        * ∏ l ∈ colsᶜ, (if βv l = ∅ then (1 : ℝ) else 0))
      * alphaWeight (P.left x) cols.card
          (parityUnion (fun l : Fin m => if l ∈ cols then
            PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅))
      * geomFactor G x (yv l₀) (βv l₀)

omit [DecidableEq X] [DecidableEq Y] in
theorem bipColSum_nonneg (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) {m : ℕ}
    (cols : Finset (Fin m)) (l₀ : Fin m) (x : X) (yv : Fin m → Y) :
    0 ≤ bipColSum G P cols l₀ x yv := by
  classical
  unfold bipColSum
  refine Finset.sum_nonneg fun βv _ => ?_
  have h1 : (0 : ℝ) ≤ (∏ l ∈ cols, Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2)
      * ∏ l ∈ colsᶜ, (if βv l = ∅ then (1 : ℝ) else 0) :=
    mul_nonneg (Finset.prod_nonneg fun l _ => sq_nonneg _)
      (Finset.prod_nonneg fun l _ => by positivity)
  have h2 := alphaWeight_nonneg (P.left x) cols.card
    (parityUnion (fun l : Fin m => if l ∈ cols then
      PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅))
  have h3 : (0 : ℝ) ≤ geomFactor G x (yv l₀) (βv l₀) := by
    unfold geomFactor; positivity
  exact mul_nonneg (mul_nonneg h1 h2) h3

omit [DecidableEq X] in
theorem bipTermSum_nonneg (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) : 0 ≤ bipTermSum G P n := by
  classical
  unfold bipTermSum
  refine Finset.sum_nonneg fun xy _ => mul_nonneg (G.q.p xy).coe_nonneg ?_
  refine Finset.sum_nonneg fun β _ => ?_
  have h3 : (0 : ℝ) ≤ geomFactor G xy.1 xy.2 β := by unfold geomFactor; positivity
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (bipResWeight_nonneg G P n xy.1 xy.2 β)) h3

omit [DecidableEq X] [DecidableEq Y] in
/-- **The Fourier chain of §3.2.2 at a fixed question**: `|E[∏_{l ∈ cols} Acc(i₀,i₀,l)
Acc(i₁,i₁,l)]| ≤ bipColSum`.

The factors `B_l(g_l)` cancel in pairs (`accSign_mul_accSign_cancel_g`), and what is left
factorises (`prod_pair_quad`) into a `g`-part, an `f`-part `(A(f_{i₀})A(f_{i₁}))^{|cols|}` and the
four-term `f',g'` part.  The `g`-average is `avg_g_pair`, followed by the expansion of the product
of sums over the columns.  The `f`-average is `uavg_f_pair_alphaWeight` — this is the paper's split
on the parity of the number of columns — and the `f', g'` average is `abs_avg_fg_prime_le`.

The bookkeeping that composes them is: peeling the average over `IterQueries` into the four tuple
averages (`uavg_queries_split`, `uavg_comm`), the expansion
`∏_{l ∈ cols} ∑_{β_l} = ∑_{βv} ∏_{l ∈ cols}` (`prod_sum_split`), and moving the resulting `∑_{βv}`
outside the three remaining averages (`uavg_finset_sum`). -/
theorem abs_uavg_prod_cols_le (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    {m : ℕ} (cols : Finset (Fin m)) {i₀ i₁ l₀ : Fin m} (hne : i₀ ≠ i₁) (hl₀ : l₀ ∈ cols)
    (x : X) (yv : Fin m → Y) :
    |uavg (fun w : IterQueries m A B =>
        ∏ l ∈ cols, (accSign G P x yv w (i₀, i₀, l) * accSign G P x yv w (i₁, i₁, l)))|
      ≤ bipColSum G P cols l₀ x yv := by
  classical
  -- Cancel the `B_l(g_l)` and factorise.
  have hstep1 : ∀ (F F' : Fin m → BoolCube A) (gg g' : Fin m → BoolCube B),
      (∏ l ∈ cols, (accSign G P x yv (F, F', gg, g') (i₀, i₀, l)
          * accSign G P x yv (F, F', gg, g') (i₁, i₁, l)))
        = (∏ l ∈ cols,
              (BoolCube.signEval (P.right (yv l))
                  (thirdQuery (G.proj x (yv l)) (F i₀) (F' i₀) (gg l) (g' l))
                * BoolCube.signEval (P.right (yv l))
                  (thirdQuery (G.proj x (yv l)) (F i₁) (F' i₁) (gg l) (g' l))))
          * ((BoolCube.signEval (P.left x) (F i₀) * BoolCube.signEval (P.left x) (F i₁))
                ^ cols.card
              * ((1 + BoolCube.signEval (P.left x) (F' i₀) * BoolCube.signEval (P.left x) (F' i₁)
                    + (∏ l ∈ cols, BoolCube.signEval (P.right (yv l)) (g' l))
                    - BoolCube.signEval (P.left x) (F' i₀)
                        * BoolCube.signEval (P.left x) (F' i₁)
                        * ∏ l ∈ cols, BoolCube.signEval (P.right (yv l)) (g' l)) / 2)) := by
    intro F F' gg g'
    rw [Finset.prod_congr rfl fun l _ =>
        accSign_mul_accSign_cancel_g G P x yv (F, F', gg, g') i₀ i₁ l,
      prod_pair_quad cols
        (fun l => BoolCube.signEval (P.right (yv l))
          (thirdQuery (G.proj x (yv l)) (F i₀) (F' i₀) (gg l) (g' l)))
        (fun l => BoolCube.signEval (P.right (yv l))
          (thirdQuery (G.proj x (yv l)) (F i₁) (F' i₁) (gg l) (g' l)))
        (BoolCube.signEval (P.left x) (F i₀)) (BoolCube.signEval (P.left x) (F i₁))
        (fun l => P.right (yv l) (g' l)) (P.left x (F' i₀)) (P.left x (F' i₁))]
    simp only [BoolCube.signEval]
    ring
  -- The `g`-average, then the expansion over the columns.
  have hchiEmpty : ∀ z : BoolCube A, Boolean.Cube.χ (∅ : Finset A) z = 1 := fun _ => Finset.prod_empty
  have hgavg : ∀ (F F' : Fin m → BoolCube A) (g' : Fin m → BoolCube B),
      uavg (fun gg : Fin m → BoolCube B =>
          ∏ l ∈ cols,
            (BoolCube.signEval (P.right (yv l))
                (thirdQuery (G.proj x (yv l)) (F i₀) (F' i₀) (gg l) (g' l))
              * BoolCube.signEval (P.right (yv l))
                (thirdQuery (G.proj x (yv l)) (F i₁) (F' i₁) (gg l) (g' l))))
        = ∑ βv : Fin m → Finset B,
            (∏ l ∈ cols,
              (Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2
                * (Boolean.Cube.χ (PCP.Fourier.parityImage (G.proj x (yv l)) (βv l)) (F i₀)
                    * Boolean.Cube.χ (PCP.Fourier.parityImage (G.proj x (yv l)) (βv l)) (F i₁))
                * (Boolean.Cube.χ (βv l)
                      (andCube (g' l) (BoolCube.pullback (G.proj x (yv l)) (F' i₀)))
                    * Boolean.Cube.χ (βv l)
                      (andCube (g' l) (BoolCube.pullback (G.proj x (yv l)) (F' i₁))))))
              * ∏ l ∈ colsᶜ, (if βv l = ∅ then (1 : ℝ) else 0) := by
    intro F F' g'
    rw [uavg_pi_prod_subset cols (fun l : Fin m => fun g : BoolCube B =>
      BoolCube.signEval (P.right (yv l))
          (thirdQuery (G.proj x (yv l)) (F i₀) (F' i₀) g (g' l))
        * BoolCube.signEval (P.right (yv l))
          (thirdQuery (G.proj x (yv l)) (F i₁) (F' i₁) g (g' l)))]
    have hcol : ∀ l : Fin m,
        uavg (fun g : BoolCube B =>
            BoolCube.signEval (P.right (yv l))
                (thirdQuery (G.proj x (yv l)) (F i₀) (F' i₀) g (g' l))
              * BoolCube.signEval (P.right (yv l))
                (thirdQuery (G.proj x (yv l)) (F i₁) (F' i₁) g (g' l)))
          = ∑ β : Finset B,
              Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) β ^ 2
                * (Boolean.Cube.χ (PCP.Fourier.parityImage (G.proj x (yv l)) β) (F i₀)
                    * Boolean.Cube.χ (PCP.Fourier.parityImage (G.proj x (yv l)) β) (F i₁))
                * (Boolean.Cube.χ β (andCube (g' l) (BoolCube.pullback (G.proj x (yv l)) (F' i₀)))
                    * Boolean.Cube.χ β
                      (andCube (g' l) (BoolCube.pullback (G.proj x (yv l)) (F' i₁)))) := by
      intro l
      rw [uavg_eq_cube_avg]
      exact avg_g_pair (G.proj x (yv l)) (P.right (yv l)) (F i₀) (F i₁) (F' i₀) (F' i₁) (g' l)
    rw [Finset.prod_congr rfl fun l _ => hcol l]
    exact prod_sum_split cols (∅ : Finset B) _
  -- `∏_{l ∈ cols} χ_{π₂(β_l)} = χ_{⊕_l π₂(β_l)}`.
  have hT : ∀ (βv : Fin m → Finset B) (z : BoolCube A),
      (∏ l ∈ cols, Boolean.Cube.χ (PCP.Fourier.parityImage (G.proj x (yv l)) (βv l)) z)
        = Boolean.Cube.χ (parityUnion (fun l : Fin m => if l ∈ cols then
            PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅)) z := by
    intro βv z
    rw [← chi_prod_parityUnion]
    have hsub := Finset.prod_subset (Finset.subset_univ cols)
      (f := fun l : Fin m => Boolean.Cube.χ (if l ∈ cols then
        PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅) z)
      (fun l _ hl => by simp only [ite_eq_right hl]; exact hchiEmpty z)
    rw [← hsub]
    exact Finset.prod_congr rfl fun l hl => by simp only [ite_eq_left hl]
  -- The `g`-average, with the resulting sum over families of Fourier sets pulled out.
  have hmain : ∀ (F F' : Fin m → BoolCube A) (g' : Fin m → BoolCube B),
      uavg (fun gg : Fin m → BoolCube B =>
          ∏ l ∈ cols, (accSign G P x yv (F, F', gg, g') (i₀, i₀, l)
            * accSign G P x yv (F, F', gg, g') (i₁, i₁, l)))
        = ∑ βv : Fin m → Finset B,
            ((∏ l ∈ cols, Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2)
                * ∏ l ∈ colsᶜ, (if βv l = ∅ then (1 : ℝ) else 0))
              * (((Boolean.Cube.χ (parityUnion (fun l : Fin m => if l ∈ cols then
                        PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅)) (F i₀)
                      * BoolCube.signEval (P.left x) (F i₀) ^ cols.card)
                    * (Boolean.Cube.χ (parityUnion (fun l : Fin m => if l ∈ cols then
                        PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅)) (F i₁)
                      * BoolCube.signEval (P.left x) (F i₁) ^ cols.card))
                * ((∏ l ∈ cols,
                      (Boolean.Cube.χ (βv l)
                          (andCube (g' l) (BoolCube.pullback (G.proj x (yv l)) (F' i₀)))
                        * Boolean.Cube.χ (βv l)
                          (andCube (g' l) (BoolCube.pullback (G.proj x (yv l)) (F' i₁)))))
                    * ((1 + BoolCube.signEval (P.left x) (F' i₀)
                            * BoolCube.signEval (P.left x) (F' i₁)
                          + (∏ l ∈ cols, BoolCube.signEval (P.right (yv l)) (g' l))
                          - BoolCube.signEval (P.left x) (F' i₀)
                              * BoolCube.signEval (P.left x) (F' i₁)
                              * ∏ l ∈ cols,
                                  BoolCube.signEval (P.right (yv l)) (g' l)) / 2))) := by
    intro F F' g'
    rw [uavg_congr (fun gg => hstep1 F F' gg g'), uavg_mul_const, hgavg F F' g',
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun βv _ => ?_
    simp only [Finset.prod_mul_distrib]
    rw [hT βv (F i₀), hT βv (F i₁)]
    ring
  -- Peel the average, put `g` innermost, and pull the `∑_{βv}` outside.
  rw [uavg_queries_split]
  rw [uavg_congr fun F : Fin m → BoolCube A => uavg_congr fun F' : Fin m → BoolCube A =>
    uavg_comm (fun (gg g' : Fin m → BoolCube B) =>
      ∏ l ∈ cols, (accSign G P x yv (F, F', gg, g') (i₀, i₀, l)
        * accSign G P x yv (F, F', gg, g') (i₁, i₁, l)))]
  rw [uavg_congr fun F : Fin m → BoolCube A => uavg_congr fun F' : Fin m → BoolCube A =>
    uavg_congr fun g' : Fin m → BoolCube B => hmain F F' g']
  rw [uavg_congr fun F : Fin m → BoolCube A => uavg_congr fun F' : Fin m → BoolCube A =>
      uavg_finset_sum (Finset.univ : Finset (Fin m → Finset B)) _,
    uavg_congr fun F : Fin m → BoolCube A =>
      uavg_finset_sum (Finset.univ : Finset (Fin m → Finset B)) _,
    uavg_finset_sum (Finset.univ : Finset (Fin m → Finset B)) _]
  -- Evaluate the `f`-average and bound the `f', g'` average, one family at a time.
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  unfold bipColSum
  refine Finset.sum_le_sum fun βv _ => ?_
  rw [uavg_triple_factor, uavg_f_pair_alphaWeight hne]
  have hc : (0 : ℝ) ≤ (∏ l ∈ cols, Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2)
      * ∏ l ∈ colsᶜ, (if βv l = ∅ then (1 : ℝ) else 0) :=
    mul_nonneg (Finset.prod_nonneg fun l _ => sq_nonneg _)
      (Finset.prod_nonneg fun l _ => by positivity)
  have ha : (0 : ℝ) ≤ alphaWeight (P.left x) cols.card
      (parityUnion fun l : Fin m => if l ∈ cols then
        PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅) :=
    alphaWeight_nonneg _ _ _
  have hZ := abs_avg_fg_prime_le hne cols hl₀ (P.left x) (fun l : Fin m => P.right (yv l))
    (fun l : Fin m => G.proj x (yv l)) βv
  exact abs_mul_mul_le hc ha hZ

omit [DecidableEq X] [DecidableEq A] [DecidableEq B] in
/-- **The question distribution of the iterated test is a product of conditionals.**  This is
`iterQ`'s definition rewritten with `condY`; the two agree also at the questions `U` of marginal
`0`, where both sides vanish (for `m ≥ 1`) or are `0 · 1` (for `m = 0`). -/
theorem iterQ_eq_prod_condY (G : ProjectionGame X Y A B) [Nonempty Y] {m : ℕ} (x : X)
    (yv : Fin m → Y) :
    iterQ G x yv = qMargin G x * ∏ l : Fin m, condY G x (yv l) := by
  classical
  unfold iterQ condY
  by_cases h : qMargin G x = 0
  · rw [h, zero_mul, zero_mul]
  · exact congrArg _ (Finset.prod_congr rfl fun l _ => by rw [ite_eq_right h])

omit [DecidableEq X] [DecidableEq A] [DecidableEq B] in
/-- **The joint question weight is the marginal times the conditional.**  At the questions `U` of
marginal `0` both sides vanish, because a sum of nonnegatives that vanishes has all terms `0`. -/
theorem q_eq_qMargin_mul_condY (G : ProjectionGame X Y A B) [Nonempty Y] (x : X) (y : Y) :
    (G.q.p (x, y) : ℝ) = qMargin G x * condY G x y := by
  classical
  unfold condY
  by_cases h : qMargin G x = 0
  · rw [ite_eq_left h, h, zero_mul]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y' (_ : y' ∈ (Finset.univ : Finset Y)) => (G.q.p (x, y')).coe_nonneg)).mp h
    exact hz y (Finset.mem_univ y)
  · rw [ite_eq_right h]
    field_simp

/-- Splitting off the first coordinate of a tuple sum. -/
theorem sum_pi_fin_succ {Z : Type*} [Fintype Z] [DecidableEq Z] {n : ℕ}
    (F : (Fin (n + 1) → Z) → ℝ) :
    (∑ v : Fin (n + 1) → Z, F v) = ∑ z : Z, ∑ v' : Fin n → Z, F (Fin.cons z v') := by
  classical
  have h1 : (∑ p : Z × (Fin n → Z), F (Fin.cons p.1 p.2)) = ∑ v : Fin (n + 1) → Z, F v :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Z)) _ _ fun _ => rfl
  rw [← h1, Fintype.sum_prod_type]

omit [DecidableEq X] [DecidableEq Y] in
/-- **Step 2–3 of `sum_iterQ_bipColSum_eq`, at a fixed question.**  The columns outside the pattern
are summed away by `∑_β [β = ∅] = 1`, and what is left is indexed by `Fin D` through
`Fin.castLE`. -/
theorem bipColSum_eq_restrict (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    {m D : ℕ} (hD : 1 ≤ D) (hDm : D ≤ m) (l₀ : Fin m) (hl₀ : l₀.val = 0)
    (x : X) (yv : Fin m → Y) :
    bipColSum G P (bipCols m D) l₀ x yv
      = ∑ b : Fin D → Finset B,
          (∏ j : Fin D,
              Boolean.Cube.fhat (BoolCube.signEval (P.right (yv (Fin.castLE hDm j)))) (b j) ^ 2)
            * alphaWeight (P.left x) D
                (parityUnion (fun j : Fin D =>
                  PCP.Fourier.parityImage (G.proj x (yv (Fin.castLE hDm j))) (b j)))
            * geomFactor G x (yv (Fin.castLE hDm ⟨0, hD⟩)) (b ⟨0, hD⟩) := by
  classical
  have hcard : (bipCols m D).card = D := by rw [card_bipCols, min_eq_left hDm]
  have hl₀' : l₀ = Fin.castLE hDm ⟨0, hD⟩ := Fin.ext (by simp [hl₀])
  have hc : (∑ β : Finset B, (if β = ∅ then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset B) (fun _ => (1 : ℝ))]
    simp
  unfold bipColSum
  rw [hcard]
  refine Eq.trans (Finset.sum_congr rfl fun βv _ => ?_)
    (sum_pi_marginal_castLE hDm (fun β : Finset B => if β = ∅ then (1 : ℝ) else 0) hc
      (fun b : Fin D → Finset B =>
        (∏ j : Fin D,
            Boolean.Cube.fhat (BoolCube.signEval (P.right (yv (Fin.castLE hDm j)))) (b j) ^ 2)
          * alphaWeight (P.left x) D
              (parityUnion (fun j : Fin D =>
                PCP.Fourier.parityImage (G.proj x (yv (Fin.castLE hDm j))) (b j)))
          * geomFactor G x (yv (Fin.castLE hDm ⟨0, hD⟩)) (b ⟨0, hD⟩)))
  have hprod : (∏ l ∈ bipCols m D,
        Boolean.Cube.fhat (BoolCube.signEval (P.right (yv l))) (βv l) ^ 2)
      = ∏ j : Fin D,
          Boolean.Cube.fhat (BoolCube.signEval (P.right (yv (Fin.castLE hDm j)))) (βv (Fin.castLE hDm j))
            ^ 2 := by
    rw [bipCols_eq_map hDm, Finset.prod_map]
    rfl
  have hpar : parityUnion (fun l : Fin m => if l ∈ bipCols m D then
        PCP.Fourier.parityImage (G.proj x (yv l)) (βv l) else ∅)
      = parityUnion (fun j : Fin D =>
          PCP.Fourier.parityImage (G.proj x (yv (Fin.castLE hDm j))) (βv (Fin.castLE hDm j))) :=
    parityUnion_ite_bipCols hDm
      (fun l : Fin m => PCP.Fourier.parityImage (G.proj x (yv l)) (βv l))
  rw [hprod, hpar, hl₀']
  ring

/-- A trivial rearrangement used to recognise `bipResWeight` inside a double sum. -/
theorem sum_sum_const_mul_const {ι κ : Type*} [Fintype ι] [Fintype κ] (c d g : ℝ)
    (f : ι → κ → ℝ) :
    (∑ i : ι, ∑ j : κ, c * (d * f i j * g)) = c * (d * (∑ i : ι, ∑ j : κ, f i j) * g) := by
  have h : ∀ (i : ι) (j : κ), c * (d * f i j * g) = (c * d * g) * f i j := fun i j => by ring
  simp only [h, ← Finset.mul_sum]
  ring

omit [DecidableEq X] in
/-- **`bipResWeight`, written out.**  The seed sum is a sum over the `n` extra questions and the
`n` extra Fourier sets, with `α` pinned to the resonant value. -/
theorem bipResWeight_eq_sum (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) (n : ℕ) (x : X) (y : Y) (β : Finset B) :
    bipResWeight G P n x y β
      = ∑ wv : Fin n → Y, ∑ γv : Fin n → Finset B,
          (∏ l : Fin n, condY G x (wv l))
            * (∏ l : Fin n, Boolean.Cube.fhat (BoolCube.signEval (P.right (wv l))) (γv l) ^ 2)
            * alphaWeight (P.left x) (n + 1)
                (parityUnion (Fin.cons (PCP.Fourier.parityImage (G.proj x y) β)
                  (fun l : Fin n =>
                    PCP.Fourier.parityImage (G.proj x (wv l)) (γv l))
                    : Fin (n + 1) → Finset A)) := by
  unfold bipResWeight
  rw [Fintype.sum_prod_type]
  rfl

omit [DecidableEq X] in
/-- **Steps 2–4 of `sum_iterQ_bipColSum_eq`, at a fixed `U`.**  The `m − D` columns outside the
pattern are marginalised away, the pattern is reindexed as `{l₀} ⊔ Fin (D − 1)`, and what is left
of the last `D − 1` columns is exactly `bipResWeight`. -/
theorem sum_condY_bipColSum_eq (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) {m n : ℕ} (hDm : n + 1 ≤ m) (l₀ : Fin m) (hl₀ : l₀.val = 0)
    (x : X) :
    (∑ yv : Fin m → Y,
        (∏ l : Fin m, condY G x (yv l)) * bipColSum G P (bipCols m (n + 1)) l₀ x yv)
      = ∑ y : Y, condY G x y * ∑ β : Finset B,
          Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
            * geomFactor G x y β := by
  classical
  have hD : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hzero : (⟨0, hD⟩ : Fin (n + 1)) = 0 := by ext; simp
  refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun yv _ => ?_)
    (sum_pi_marginal_castLE hDm (fun y : Y => condY G x y) (sum_condY G x)
      (fun v : Fin (n + 1) → Y =>
        (∏ j : Fin (n + 1), condY G x (v j))
          * ∑ b : Fin (n + 1) → Finset B,
              (∏ j : Fin (n + 1), Boolean.Cube.fhat (BoolCube.signEval (P.right (v j))) (b j) ^ 2)
                * alphaWeight (P.left x) (n + 1)
                    (parityUnion (fun j : Fin (n + 1) =>
                      PCP.Fourier.parityImage (G.proj x (v j)) (b j)))
                * geomFactor G x (v ⟨0, hD⟩) (b ⟨0, hD⟩)))) ?_
  · -- Step 2/3 at a fixed tuple of questions.
    rw [bipColSum_eq_restrict G P hD hDm l₀ hl₀ x yv,
      ← Finset.prod_mul_prod_compl (bipCols m (n + 1)) (fun l => condY G x (yv l))]
    have hcols : (∏ l ∈ bipCols m (n + 1), condY G x (yv l))
        = ∏ j : Fin (n + 1), condY G x (yv (Fin.castLE hDm j)) := by
      rw [bipCols_eq_map hDm, Finset.prod_map]
      rfl
    rw [hcols]
    ring
  · -- Step 4: split off the distinguished column and recognise `bipResWeight`.
    rw [sum_pi_fin_succ]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcondprod : ∀ wv : Fin n → Y,
        (∏ j : Fin (n + 1), condY G x ((Fin.cons y wv : Fin (n + 1) → Y) j))
          = condY G x y * ∏ l : Fin n, condY G x (wv l) := by
      intro wv
      rw [Fin.prod_univ_succ]
      simp
    have hbetaprod : ∀ (wv : Fin n → Y) (β : Finset B) (γv : Fin n → Finset B),
        (∏ j : Fin (n + 1),
            Boolean.Cube.fhat (BoolCube.signEval (P.right ((Fin.cons y wv : Fin (n + 1) → Y) j)))
              ((Fin.cons β γv : Fin (n + 1) → Finset B) j) ^ 2)
          = Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
              * ∏ l : Fin n, Boolean.Cube.fhat (BoolCube.signEval (P.right (wv l))) (γv l) ^ 2 := by
      intro wv β γv
      rw [Fin.prod_univ_succ]
      simp
    have hparfun : ∀ (wv : Fin n → Y) (β : Finset B) (γv : Fin n → Finset B),
        (fun j : Fin (n + 1) =>
            PCP.Fourier.parityImage (G.proj x ((Fin.cons y wv : Fin (n + 1) → Y) j))
              ((Fin.cons β γv : Fin (n + 1) → Finset B) j))
          = (Fin.cons (PCP.Fourier.parityImage (G.proj x y) β)
              (fun l : Fin n => PCP.Fourier.parityImage (G.proj x (wv l)) (γv l))
                : Fin (n + 1) → Finset A) := by
      intro wv β γv
      funext j
      refine Fin.cases ?_ ?_ j <;> simp
    have hinner : ∀ wv : Fin n → Y,
        (∏ j : Fin (n + 1), condY G x ((Fin.cons y wv : Fin (n + 1) → Y) j))
            * ∑ b : Fin (n + 1) → Finset B,
                (∏ j : Fin (n + 1),
                    Boolean.Cube.fhat (BoolCube.signEval (P.right ((Fin.cons y wv : Fin (n + 1) → Y) j)))
                      (b j) ^ 2)
                  * alphaWeight (P.left x) (n + 1)
                      (parityUnion (fun j : Fin (n + 1) =>
                        PCP.Fourier.parityImage
                          (G.proj x ((Fin.cons y wv : Fin (n + 1) → Y) j)) (b j)))
                  * geomFactor G x ((Fin.cons y wv : Fin (n + 1) → Y) ⟨0, hD⟩) (b ⟨0, hD⟩)
          = ∑ β : Finset B, ∑ γv : Fin n → Finset B,
              condY G x y
                * (Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2
                    * ((∏ l : Fin n, condY G x (wv l))
                        * (∏ l : Fin n,
                            Boolean.Cube.fhat (BoolCube.signEval (P.right (wv l))) (γv l) ^ 2)
                        * alphaWeight (P.left x) (n + 1)
                            (parityUnion (Fin.cons (PCP.Fourier.parityImage (G.proj x y) β)
                              (fun l : Fin n =>
                                PCP.Fourier.parityImage (G.proj x (wv l)) (γv l))
                                : Fin (n + 1) → Finset A)))
                    * geomFactor G x y β) := by
      intro wv
      rw [sum_pi_fin_succ, hcondprod wv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γv _ => ?_
      rw [hbetaprod wv β γv, hparfun wv β γv, hzero, Fin.cons_zero, Fin.cons_zero]
      ring
    rw [Finset.sum_congr rfl fun wv _ => hinner wv, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [bipResWeight_eq_sum G P n x y β]
    exact sum_sum_const_mul_const _ _ _ _

omit [DecidableEq X] in
/-- **The outer average of the upper estimate `bipColSum` is `bipTermSum`.**

The `W_l` are conditionally i.i.d. given `U`, so summing `bipColSum` against `iterQ` distributes
the `D` columns as: the distinguished one against `q(U, W)`, and the other `D − 1` against `condY`
— which is exactly `bipResWeight`, and hence `bipTermSum`.  The columns outside `cols` are summed
away by `∑_W condY = 1` together with the `[β_l = ∅]` indicators.

It contains no Fourier analysis at all — every analytic step is discharged by
`abs_uavg_prod_cols_le` above — and is pure question-distribution bookkeeping, in four steps:

1. `iterQ G x yv = qMargin G x · ∏_l condY G x (yv l)` — `iterQ_eq_prod_condY`.
2. **Marginalising the columns outside `cols`.**  The summand depends on `yv` and `βv` only through
   their restrictions to `cols` (the `[β_l = ∅]` indicators kill the rest), so the coordinates
   outside `cols` are summed away by `sum_condY` and `∑_β [β = ∅] = 1`.  This is
   `sum_pi_marginal_castLE`, the weighted analogue of `uavg_pi_prod_subset`, proved by the
   splitting `Fin D ⊕ Fin (m − D) ≃ Fin m` (`colSplit`).
3. **Reindexing `cols` as `{l₀} ⊔ Fin (D − 1)`.**  `cols = bipCols m D` is the image of
   `Fin.castLE : Fin D ↪ Fin m` (`bipCols_eq_map`), and `l₀` is its first element, so
   `Fin D = Fin ((D−1)+1)` splits it via `Fin.cons` (`sum_pi_fin_succ`) — which is exactly the
   shape `resSeed` and `bipSeedWeight` use.  The `parityUnion` of the `Fin m`-indexed family (with
   `∅` outside `cols`) is identified with the `Fin ((D−1)+1)`-indexed one of `resSeed` by
   `parityUnion_ite_bipCols`; `pcount` is a sum of indicators, so that is a `Finset.sum`
   reindexing along the embedding.
4. Recognising the result: the distinguished column against `qMargin G x · condY G x y = q(x,y)`
   (`q_eq_qMargin_mul_condY`) gives `bipTermSum`'s outer `∑_{x,y} q(x,y)`, and the remaining
   `D − 1` columns against `condY` and `B̂²` give exactly `bipResWeight G P (D−1) x y β`
   (`sum_condY_bipColSum_eq`). -/
theorem sum_iterQ_bipColSum_eq (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) {m D : ℕ} (hD : 1 ≤ D) (hDm : D ≤ m) (l₀ : Fin m)
    (hl₀ : l₀.val = 0) :
    (∑ x : X, ∑ yv : Fin m → Y, iterQ G x yv * bipColSum G P (bipCols m D) l₀ x yv)
      = bipTermSum G P (D - 1) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hx : ∀ x : X,
      (∑ yv : Fin m → Y, iterQ G x yv * bipColSum G P (bipCols m (n + 1)) l₀ x yv)
        = ∑ y : Y, (G.q.p (x, y) : ℝ) * ∑ β : Finset B,
            Boolean.Cube.fhat (BoolCube.signEval (P.right y)) β ^ 2 * bipResWeight G P n x y β
              * geomFactor G x y β := by
    intro x
    have h1 : ∀ yv : Fin m → Y,
        iterQ G x yv * bipColSum G P (bipCols m (n + 1)) l₀ x yv
          = qMargin G x
              * ((∏ l : Fin m, condY G x (yv l))
                  * bipColSum G P (bipCols m (n + 1)) l₀ x yv) := by
      intro yv
      rw [iterQ_eq_prod_condY G x yv]
      ring
    rw [Finset.sum_congr rfl fun yv _ => h1 yv, ← Finset.mul_sum,
      sum_condY_bipColSum_eq G P hDm l₀ hl₀ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [q_eq_qMargin_mul_condY G x y]
    ring
  rw [Finset.sum_congr rfl fun x _ => hx x]
  unfold bipTermSum
  rw [Fintype.sum_prod_type]

omit [DecidableEq X] in
/-- **The upper estimate for the complete bipartite term** — Håstad–Khot §3.2.2, the chain from
the expression for `T_{2d}` to the paper's upper estimate for `|T_{2d}|`, stated for any triple set
that *is* the complete bipartite pattern `[2] × [D]` inside the `m`-iterated test:
`|T_S| ≤ bipTermSum G P (D − 1)`. -/
theorem abs_TS_le_bipTermSum_of_pattern (G : ProjectionGame X Y A B) [Nonempty Y]
    (P : PCP.Hastad.InnerProof G) {m D : ℕ} (hm : 2 ≤ m) (hD : 1 ≤ D) (hDm : D ≤ m)
    (S : Finset (Fin m × Fin m × Fin m))
    (hS : ∀ t : Fin m × Fin m × Fin m, t ∈ S ↔ (t.1 = t.2.1 ∧ t.1.val < 2 ∧ t.2.2.val < D)) :
    |TS G P S| ≤ bipTermSum G P (D - 1) := by
  classical
  have hm0 : 0 < m := by omega
  set i₀ : Fin m := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin m := ⟨1, by omega⟩ with hi₁
  have hne : i₀ ≠ i₁ := by
    simp [hi₀, hi₁, Fin.ext_iff]
  have hl₀ : i₀ ∈ bipCols m D := mem_bipCols.mpr (by simp [hi₀]; omega)
  -- `S` is the product of the two rows and the columns.
  have hprod : ∀ (x : X) (yv : Fin m → Y) (w : IterQueries m A B),
      (∏ t ∈ S, accSign G P x yv w t)
        = ∏ l ∈ bipCols m D,
            (accSign G P x yv w (i₀, i₀, l) * accSign G P x yv w (i₁, i₁, l)) := by
    intro x yv w
    have himg : S = Finset.image (fun p : Fin m × Fin m => (p.1, p.1, p.2))
        (({i₀, i₁} : Finset (Fin m)) ×ˢ bipCols m D) := by
      ext ⟨a, b, c⟩
      simp only [hS, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, mem_bipCols, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        subst h1
        refine ⟨a, c, ⟨?_, h3⟩, rfl, rfl, rfl⟩
        have hz : a.val = 0 ∨ a.val = 1 := by omega
        rcases hz with h | h
        · exact Or.inl (Fin.ext (by simpa [hi₀] using h))
        · exact Or.inr (Fin.ext (by simpa [hi₁] using h))
      · rintro ⟨i, l, ⟨hi, hl⟩, h1, h2, h3⟩
        subst h1; subst h2; subst h3
        refine ⟨rfl, ?_, hl⟩
        rcases hi with h | h <;> subst h <;> simp [hi₀, hi₁]
    have hinj : ∀ p ∈ (({i₀, i₁} : Finset (Fin m)) ×ˢ bipCols m D),
        ∀ p' ∈ (({i₀, i₁} : Finset (Fin m)) ×ˢ bipCols m D),
        (fun p : Fin m × Fin m => (p.1, p.1, p.2)) p
          = (fun p : Fin m × Fin m => (p.1, p.1, p.2)) p' → p = p' := by
      intro p _ p' _ h
      exact Prod.ext (congrArg (fun t : Fin m × Fin m × Fin m => t.1) h)
        (congrArg (fun t : Fin m × Fin m × Fin m => t.2.2) h)
    rw [himg, Finset.prod_image hinj, Finset.prod_product_right]
    exact Finset.prod_congr rfl fun l _ =>
      Finset.prod_pair (M := ℝ) (f := fun i : Fin m => accSign G P x yv w (i, i, l)) hne
  calc |TS G P S|
      ≤ ∑ x : X, ∑ yv : Fin m → Y, iterQ G x yv * bipColSum G P (bipCols m D) i₀ x yv := by
        unfold TS
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun yv _ => ?_)
        rw [abs_mul, abs_of_nonneg (iterQ_nonneg G x yv)]
        refine mul_le_mul_of_nonneg_left ?_ (iterQ_nonneg G x yv)
        rw [uavg_congr (hprod x yv)]
        exact abs_uavg_prod_cols_le G P (bipCols m D) hne hl₀ x yv
    _ = bipTermSum G P (D - 1) :=
        sum_iterQ_bipColSum_eq G P hD hDm i₀ (by simp [hi₀])

end Assembly

end

end Hardness.HastadKhot
