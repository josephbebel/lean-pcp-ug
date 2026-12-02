import Grassmann.Pseudorandom.Average.AdditiveReindexing
import Probability.Average.Lemmas
import Mathlib.Tactic

/-!
# Identities and Cauchy–Schwarz steps for uniform averages

Finite-uniform identities and inequalities used in the four-wise argument of Sections 6 and 7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): averaging over unused variables, factorization of averages of separated products
(also after translating the variables), collapsing a `card · [a = b]` weight to the diagonal,
Cauchy–Schwarz for sums and uniform averages, and the specific Cauchy–Schwarz reductions applied
to the four Fourier-coefficient factors in Section 7, inside each outer fiber and frequency.
-/

noncomputable section

namespace Grassmann.Pseudorandom

/-- Pull a right scalar through a finite uniform average. -/
theorem avg_mul_right {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    Probability.avg (fun a : A => f a * c) = Probability.avg f * c := by
  unfold Probability.avg
  rw [← Finset.sum_mul]
  ring

/-- Averaging over an unused inner finite variable does not change the average. -/
theorem avg_avg_unused_right {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun _ : B => f a)) = Probability.avg f := by
  apply congrArg Probability.avg
  funext a
  rw [Probability.avg_const]

/-- Averaging over an unused outer finite variable does not change the average. -/
theorem avg_avg_unused_left {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (f : A → ℝ) :
    Probability.avg (fun _ : B => Probability.avg (fun a : A => f a)) = Probability.avg f := by
  rw [Probability.avg_const]

/-- Repeating a finite average over a nonempty left product coordinate does not change it. -/
theorem avg_product_left_const {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (f : B → ℝ) :
    Probability.avg (fun ab : A × B => f ab.2) = Probability.avg f := by
  classical
  unfold Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul]
  have hA : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hA]

/--
If a two-variable function is independent of its second variable, then the
nested average is the average over the first variable alone.
-/
theorem avg_avg_eq_avg_of_forall_eq_left {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty B] (F : A → B → ℝ) (f : A → ℝ) (h : ∀ a b, F a b = f a) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => F a b)) = Probability.avg f := by
  calc
    Probability.avg (fun a : A => Probability.avg (fun b : B => F a b))
        = Probability.avg (fun a : A => Probability.avg (fun _ : B => f a)) := by
          apply congrArg Probability.avg
          funext a
          apply congrArg Probability.avg
          funext b
          rw [h]
    _ = Probability.avg f := avg_avg_unused_right f

/--
If a two-variable function is independent of its first variable, then the
nested average is the average over the second variable alone.
-/
theorem avg_avg_eq_avg_of_forall_eq_right {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] (F : A → B → ℝ) (g : B → ℝ) (h : ∀ a b, F a b = g b) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => F a b)) = Probability.avg g := by
  calc
    Probability.avg (fun a : A => Probability.avg (fun b : B => F a b))
        = Probability.avg (fun _ : A => Probability.avg (fun b : B => g b)) := by
          apply congrArg Probability.avg
          funext a
          apply congrArg Probability.avg
          funext b
          rw [h]
    _ = Probability.avg g := by
          rw [Probability.avg_const]

/--
Factorization over independent variables: `E_a E_b [F a · G b] = E[F] · E[G]`.
-/
theorem avg_avg_mul_separable {A B : Type*} [Fintype A] [Fintype B]
    (F : A → ℝ) (G : B → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => F a * G b)) =
      Probability.avg F * Probability.avg G := by
  calc
    Probability.avg (fun a : A => Probability.avg (fun b : B => F a * G b))
        = Probability.avg (fun a : A => F a * Probability.avg G) := by
          apply congrArg Probability.avg
          funext a
          rw [Probability.avg_mul_left]
    _ = Probability.avg F * Probability.avg G := avg_mul_right F (Probability.avg G)

/--
A weight `card A · [a = b]` between two independent uniform variables collapses the double
average to the diagonal: `E_a E_b [F a · G b · card A · [a = b]] = E_a [F a · G a]`.  Summing a
shared dual frequency over two independent points produces exactly this weight
(`sum_hCharacter_mul_hCharacter_eq_card_mul_if`), so this lemma merges the two points into one.
-/
theorem avg_avg_mul_card_mul_diagIndicator_eq_avg {A : Type*} [Fintype A]
    [DecidableEq A] [Nonempty A] (F G : A → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : A =>
      F a * G b * ((Fintype.card A : ℝ) * if a = b then 1 else 0))) =
      Probability.avg (fun a : A => F a * G a) := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply congrArg Probability.avg
  funext a
  have hsum :
      (∑ b : A, F a * G b * ((Fintype.card A : ℝ) * if a = b then 1 else 0)) =
        F a * G a * (Fintype.card A : ℝ) := by
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]; ring
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
      ring
    · intro h
      exact absurd (Finset.mem_univ a) h
  unfold Probability.avg
  rw [hsum]
  field_simp

/--
Single-variable form: `E_a [f a · card A · [c = a]] = f c`.  This is the weight that
`sum_hCharacter_mul_hCharacter_eq_card_mul_if` produces once one of the two averaged points is
fixed.
-/
theorem avg_mul_card_ite_eq_apply {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → ℝ) (c : A) :
    Probability.avg (fun a : A => f a * ((Fintype.card A : ℝ) * if c = a then 1 else 0)) =
      f c := by
  have : Nonempty A := ⟨c⟩
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0)
  have hsum :
      (∑ a : A, f a * ((Fintype.card A : ℝ) * if c = a then 1 else 0)) =
        f c * (Fintype.card A : ℝ) := by
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left rfl]; ring
    · intro a _ ha
      rw [ite_eq_right (Ne.symm ha)]
      ring
    · intro h
      exact absurd (Finset.mem_univ c) h
  unfold Probability.avg
  rw [hsum]
  field_simp

/--
Fiberwise form of the factorization:
`E_c E_a E_b [F c a · G c b] = E_c [E_a [F c a] · E_b [G c b]]`.
-/
theorem avg_fiberwise_mul_separable {C A B : Type*} [Fintype C] [Fintype A]
    [Fintype B] (F : C → A → ℝ) (G : C → B → ℝ) :
    Probability.avg (fun c : C =>
        Probability.avg (fun a : A => Probability.avg (fun b : B => F c a * G c b))) =
      Probability.avg (fun c : C => Probability.avg (F c) * Probability.avg (G c)) := by
  apply congrArg Probability.avg
  funext c
  exact avg_avg_mul_separable (F c) (G c)

/--
Factorization of a separated product after translating both independent variables by `ca` and
`cb`: the translations do not change the averages.  This clears additive `σ` shifts before
factoring independent expectations.
-/
theorem avg_avg_mul_separable_shifted {A B : Type*} [AddGroup A] [Fintype A]
    [AddGroup B] [Fintype B] (ca : A) (cb : B) (F : A → ℝ) (G : B → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => F (a + ca) * G (b + cb))) =
      Probability.avg F * Probability.avg G := by
  rw [avg_two_add_right_eq_avg (A := A) (B := B) ca cb (fun a b => F a * G b)]
  exact avg_avg_mul_separable F G

/--
Fiberwise factorization with shifts `ca c`, `cb c` depending on the outer variable `c`. In
Section 7 the `σ` terms depend on variables whose expectations are taken outside the current
Cauchy-Schwarz step.
-/
theorem avg_fiberwise_shifted_mul_separable {C A B : Type*} [Fintype C]
    [AddGroup A] [Fintype A] [AddGroup B] [Fintype B] (ca : C → A) (cb : C → B)
    (F : C → A → ℝ) (G : C → B → ℝ) :
    Probability.avg (fun c : C =>
        Probability.avg (fun a : A => Probability.avg (fun b : B =>
          F c (a + ca c) * G c (b + cb c)))) =
      Probability.avg (fun c : C => Probability.avg (F c) * Probability.avg (G c)) := by
  apply congrArg Probability.avg
  funext c
  exact avg_avg_mul_separable_shifted (ca c) (cb c) (F c) (G c)

/-- Finite Cauchy-Schwarz in the real absolute-product form. -/
theorem finset_sum_abs_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, |f i * g i|) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  classical
  let x : ℝ := ∑ i ∈ s, |f i * g i|
  let sf : ℝ := ∑ i ∈ s, f i ^ 2
  let sg : ℝ := ∑ i ∈ s, g i ^ 2
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact Finset.sum_nonneg (fun i hi => abs_nonneg (f i * g i))
  have hsf_nonneg : 0 ≤ sf := by
    dsimp [sf]
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (f i))
  have hsg_nonneg : 0 ≤ sg := by
    dsimp [sg]
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (g i))
  have hy_nonneg : 0 ≤ Real.sqrt sf * Real.sqrt sg := by
    exact mul_nonneg (Real.sqrt_nonneg sf) (Real.sqrt_nonneg sg)
  have hsq_abs_f : (∑ i ∈ s, |f i| ^ 2) = sf := by
    dsimp [sf]
    apply Finset.sum_congr rfl
    intro i hi
    rw [sq_abs]
  have hsq_abs_g : (∑ i ∈ s, |g i| ^ 2) = sg := by
    dsimp [sg]
    apply Finset.sum_congr rfl
    intro i hi
    rw [sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |f i|) (fun i => |g i|)
  have hx_sq_le : x ^ 2 ≤ (Real.sqrt sf * Real.sqrt sg) ^ 2 := by
    calc
      x ^ 2 = (∑ i ∈ s, |f i| * |g i|) ^ 2 := by
        dsimp [x]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul]
      _ ≤ sf * sg := by
        rw [← hsq_abs_f, ← hsq_abs_g]
        exact hcs
      _ = (Real.sqrt sf * Real.sqrt sg) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsf_nonneg, Real.sq_sqrt hsg_nonneg]
  have habs : |x| ≤ |Real.sqrt sf * Real.sqrt sg| := by
    exact (sq_le_sq.mp hx_sq_le)
  rw [abs_of_nonneg hx_nonneg, abs_of_nonneg hy_nonneg] at habs
  exact habs

/-- Cauchy-Schwarz for the absolute value of a finite real inner product. -/
theorem finset_abs_sum_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i * g i| ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  calc
    |∑ i ∈ s, f i * g i| ≤ ∑ i ∈ s, |f i * g i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) :=
      finset_sum_abs_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq s f g

/-- Normalization identity for moving a positive denominator inside two square roots. -/
theorem sqrt_mul_sqrt_div_eq_sqrt_div_mul_sqrt_div {x y n : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n) :
    (Real.sqrt x * Real.sqrt y) / n =
      Real.sqrt (x / n) * Real.sqrt (y / n) := by
  have hn_nonneg : 0 ≤ n := le_of_lt hn
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hsqrt_n_ne : Real.sqrt n ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 hn)
  rw [Real.sqrt_div hx, Real.sqrt_div hy]
  field_simp [hsqrt_n_ne, hn_ne]
  rw [Real.sq_sqrt hn_nonneg]

/-- The absolute value of a finite uniform average is bounded by the average of absolute values. -/
theorem abs_avg_le_avg_abs {A : Type*} [Fintype A] (f : A → ℝ) :
    |Probability.avg f| ≤ Probability.avg (fun a : A => |f a|) := by
  classical
  unfold Probability.avg
  have hcard_nonneg : 0 ≤ (Fintype.card A : ℝ) := by positivity
  rw [abs_div, abs_of_nonneg hcard_nonneg]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f Finset.univ) hcard_nonneg

/-- Uniform-average Cauchy-Schwarz in absolute-product form. -/
theorem avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
    {A : Type*} [Fintype A] [Nonempty A] (f g : A → ℝ) :
    Probability.avg (fun a : A => |f a * g a|) ≤
      Real.sqrt (Probability.avg (fun a : A => f a ^ 2)) *
        Real.sqrt (Probability.avg (fun a : A => g a ^ 2)) := by
  classical
  let n : ℝ := Fintype.card A
  let sf : ℝ := ∑ a : A, f a ^ 2
  let sg : ℝ := ∑ a : A, g a ^ 2
  have hn_pos : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hsf_nonneg : 0 ≤ sf := by
    exact show 0 ≤ ∑ a : A, f a ^ 2 from
      Finset.sum_nonneg (fun a ha => sq_nonneg (f a))
  have hsg_nonneg : 0 ≤ sg := by
    exact show 0 ≤ ∑ a : A, g a ^ 2 from
      Finset.sum_nonneg (fun a ha => sq_nonneg (g a))
  have hsum := finset_sum_abs_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    (Finset.univ : Finset A) f g
  have hsum' : (∑ a : A, |f a * g a|) ≤ Real.sqrt sf * Real.sqrt sg := by
    simpa [sf, sg] using hsum
  have hdiv : (∑ a : A, |f a * g a|) / n ≤
      (Real.sqrt sf * Real.sqrt sg) / n := by
    exact div_le_div_of_nonneg_right hsum' (le_of_lt hn_pos)
  have hnorm : (Real.sqrt sf * Real.sqrt sg) / n =
      Real.sqrt (sf / n) * Real.sqrt (sg / n) :=
    sqrt_mul_sqrt_div_eq_sqrt_div_mul_sqrt_div hsf_nonneg hsg_nonneg hn_pos
  unfold Probability.avg
  dsimp [n, sf, sg] at hdiv hnorm ⊢
  exact hdiv.trans_eq hnorm

/-- Uniform-average Cauchy-Schwarz for the absolute value of an average product. -/
theorem abs_avg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
    {A : Type*} [Fintype A] [Nonempty A] (f g : A → ℝ) :
    |Probability.avg (fun a : A => f a * g a)| ≤
      Real.sqrt (Probability.avg (fun a : A => f a ^ 2)) *
        Real.sqrt (Probability.avg (fun a : A => g a ^ 2)) := by
  calc
    |Probability.avg (fun a : A => f a * g a)| ≤
        Probability.avg (fun a : A => |f a * g a|) :=
      abs_avg_le_avg_abs (fun a : A => f a * g a)
    _ ≤ Real.sqrt (Probability.avg (fun a : A => f a ^ 2)) *
        Real.sqrt (Probability.avg (fun a : A => g a ^ 2)) :=
      avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq f g

/--
Cauchy–Schwarz over one variable with two constant factors:
`E_a [|l| |f a| |r| |g a|] ≤ |l| √E[f²] · |r| √E[g²]`.  This is the step used in Section 7 when
averaging over a block that appears in only two of the four Fourier coefficients.
-/
theorem avg_const_abs_mul_abs_mul_le_const_mul_sqrt_avg_sq_mul
    {A : Type*} [Fintype A] [Nonempty A] (left right : ℝ) (f g : A → ℝ) :
    Probability.avg (fun a : A => |left| * |f a| * |right| * |g a|) ≤
      |left| * Real.sqrt (Probability.avg (fun a : A => f a ^ 2)) *
        |right| * Real.sqrt (Probability.avg (fun a : A => g a ^ 2)) := by
  have hmain := avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq f g
  have hrewrite :
      Probability.avg (fun a : A => |left| * |f a| * |right| * |g a|) =
        |left| * |right| * Probability.avg (fun a : A => |f a * g a|) := by
    calc
      Probability.avg (fun a : A => |left| * |f a| * |right| * |g a|) =
          Probability.avg (fun a : A => |left| * |right| * |f a * g a|) := by
            apply congrArg Probability.avg
            funext a
            rw [abs_mul]
            ring
      _ = |left| * |right| * Probability.avg (fun a : A => |f a * g a|) := by
            rw [Probability.avg_mul_left]
  calc
    Probability.avg (fun a : A => |left| * |f a| * |right| * |g a|) =
        |left| * |right| * Probability.avg (fun a : A => |f a * g a|) := hrewrite
    _ ≤ |left| * |right| *
        (Real.sqrt (Probability.avg (fun a : A => f a ^ 2)) *
          Real.sqrt (Probability.avg (fun a : A => g a ^ 2))) := by
          exact mul_le_mul_of_nonneg_left hmain
            (mul_nonneg (abs_nonneg left) (abs_nonneg right))
    _ = |left| * Real.sqrt (Probability.avg (fun a : A => f a ^ 2)) *
        |right| * Real.sqrt (Probability.avg (fun a : A => g a ^ 2)) := by
          ring

/--
The bound of `avg_const_abs_mul_abs_mul_le_const_mul_sqrt_avg_sq_mul` applied to the hidden block
inside each outer point `ω` and frequency `s`, under an outer average and a frequency sum.
-/
theorem avg_sum_avg_const_abs_mul_abs_mul_le_after_hidden_cauchy
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Fintype Hidden] [Nonempty Hidden] [Fintype Freq]
    (left right : Omega → Freq → ℝ)
    (f g : Omega → Hidden → Freq → ℝ) :
    Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun h : Hidden =>
          |left omega s| * |f omega h s| * |right omega s| * |g omega h s|)) ≤
      Probability.avg (fun omega : Omega => ∑ s : Freq,
        |left omega s| *
          Real.sqrt (Probability.avg (fun h : Hidden => f omega h s ^ 2)) *
          |right omega s| *
          Real.sqrt (Probability.avg (fun h : Hidden => g omega h s ^ 2))) := by
  apply Probability.avg_le_avg
  intro omega
  apply Finset.sum_le_sum
  intro s hs
  exact avg_const_abs_mul_abs_mul_le_const_mul_sqrt_avg_sq_mul
    (left omega s) (right omega s) (fun h : Hidden => f omega h s)
    (fun h : Hidden => g omega h s)

/--
Cauchy–Schwarz for a block appearing as `p`, `q`, `p + q`, `q`:
`E_q E_p [|f₁ p| |f₂ q| |f₃ (p+q)| |f₄ q|] ≤ √E[f₁²] √E[f₂²] √E[f₃²] √E[f₄²]`.
The proof applies Cauchy-Schwarz in `p` for fixed `q`, clears the translation in `p + q`, and
then applies Cauchy-Schwarz in `q`.
-/
theorem avg_add_pair_abs_mul_le_sqrt_avgs
    {A : Type*} [AddCommGroup A] [Fintype A] [Nonempty A]
    (f₁ f₂ f₃ f₄ : A → ℝ) :
    Probability.avg (fun q : A => Probability.avg (fun p : A =>
        |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ q|)) ≤
      Real.sqrt (Probability.avg (fun p : A => f₁ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₂ q ^ 2)) *
        Real.sqrt (Probability.avg (fun p : A => f₃ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₄ q ^ 2)) := by
  let s13 : ℝ :=
    Real.sqrt (Probability.avg (fun p : A => f₁ p ^ 2)) *
      Real.sqrt (Probability.avg (fun p : A => f₃ p ^ 2))
  have hs13_nonneg : 0 ≤ s13 := by
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hinner : ∀ q : A,
      Probability.avg (fun p : A => |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ q|) ≤
        s13 * (|f₂ q| * |f₄ q|) := by
    intro q
    have hcs :=
      avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq f₁ (fun p : A => f₃ (p + q))
    have hshift :
        Probability.avg (fun p : A => (f₃ (p + q)) ^ 2) =
          Probability.avg (fun p : A => f₃ p ^ 2) := by
      exact avg_add_right_eq_avg q (fun p : A => f₃ p ^ 2)
    have hcs' :
        Probability.avg (fun p : A => |f₁ p * f₃ (p + q)|) ≤ s13 := by
      dsimp [s13]
      rw [hshift] at hcs
      exact hcs
    have hrewrite :
        Probability.avg (fun p : A => |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ q|) =
          (|f₂ q| * |f₄ q|) *
            Probability.avg (fun p : A => |f₁ p * f₃ (p + q)|) := by
      calc
        Probability.avg (fun p : A => |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ q|) =
            Probability.avg (fun p : A =>
              (|f₂ q| * |f₄ q|) * |f₁ p * f₃ (p + q)|) := by
              apply congrArg Probability.avg
              funext p
              rw [abs_mul]
              ring
        _ = (|f₂ q| * |f₄ q|) *
            Probability.avg (fun p : A => |f₁ p * f₃ (p + q)|) := by
              rw [Probability.avg_mul_left]
    calc
      Probability.avg (fun p : A => |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ q|) =
          (|f₂ q| * |f₄ q|) *
            Probability.avg (fun p : A => |f₁ p * f₃ (p + q)|) := hrewrite
      _ ≤ (|f₂ q| * |f₄ q|) * s13 := by
            exact mul_le_mul_of_nonneg_left hcs'
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = s13 * (|f₂ q| * |f₄ q|) := by
            ring
  have hbd :
      Probability.avg (fun q : A => |f₂ q| * |f₄ q|) ≤
        Real.sqrt (Probability.avg (fun q : A => f₂ q ^ 2)) *
          Real.sqrt (Probability.avg (fun q : A => f₄ q ^ 2)) := by
    calc
      Probability.avg (fun q : A => |f₂ q| * |f₄ q|) =
          Probability.avg (fun q : A => |f₂ q * f₄ q|) := by
            apply congrArg Probability.avg
            funext q
            rw [abs_mul]
      _ ≤ Real.sqrt (Probability.avg (fun q : A => f₂ q ^ 2)) *
          Real.sqrt (Probability.avg (fun q : A => f₄ q ^ 2)) :=
            avg_abs_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq f₂ f₄
  calc
    Probability.avg (fun q : A => Probability.avg (fun p : A =>
        |f₁ p| * |f₂ q| * |f₃ (p + q)| * |f₄ q|)) ≤
        Probability.avg (fun q : A => s13 * (|f₂ q| * |f₄ q|)) :=
          Probability.avg_le_avg hinner
    _ = s13 * Probability.avg (fun q : A => |f₂ q| * |f₄ q|) := by
          rw [Probability.avg_mul_left]
    _ ≤ s13 *
        (Real.sqrt (Probability.avg (fun q : A => f₂ q ^ 2)) *
          Real.sqrt (Probability.avg (fun q : A => f₄ q ^ 2))) := by
          exact mul_le_mul_of_nonneg_left hbd hs13_nonneg
    _ = Real.sqrt (Probability.avg (fun p : A => f₁ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₂ q ^ 2)) *
        Real.sqrt (Probability.avg (fun p : A => f₃ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₄ q ^ 2)) := by
          dsimp [s13]
          ring

/--
The bound of `avg_add_pair_abs_mul_le_sqrt_avgs` applied inside each outer point `ω` and
frequency `s`, under an outer average and a frequency sum. This is the reduction the paper
repeats for each `(p_{Δ_s}, q_{Δ_s})` block in Section 7.
-/
theorem avg_sum_avg_add_pair_abs_mul_le_after_pair_cauchy
    {Omega Pair Freq : Type*}
    [Fintype Omega] [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    (f₁ f₂ f₃ f₄ : Omega → Pair → Freq → ℝ) :
    Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
          |f₁ omega p s| * |f₂ omega q s| *
            |f₃ omega (p + q) s| * |f₄ omega q s|))) ≤
      Probability.avg (fun omega : Omega => ∑ s : Freq,
        Real.sqrt (Probability.avg (fun p : Pair => f₁ omega p s ^ 2)) *
          Real.sqrt (Probability.avg (fun q : Pair => f₂ omega q s ^ 2)) *
          Real.sqrt (Probability.avg (fun p : Pair => f₃ omega p s ^ 2)) *
          Real.sqrt (Probability.avg (fun q : Pair => f₄ omega q s ^ 2))) := by
  apply Probability.avg_le_avg
  intro omega
  apply Finset.sum_le_sum
  intro s hs
  exact avg_add_pair_abs_mul_le_sqrt_avgs
    (fun p : Pair => f₁ omega p s)
    (fun q : Pair => f₂ omega q s)
    (fun p : Pair => f₃ omega p s)
    (fun q : Pair => f₄ omega q s)

/--
The bound of `avg_add_pair_abs_mul_le_sqrt_avgs` with the four arguments translated by constants
`s₁, …, s₄`; the translations do not change the right-hand side.  In Section 7 the shifts are
the `σ` terms whose variables lie outside the current Cauchy-Schwarz step.
-/
theorem avg_shifted_add_pair_abs_mul_le_sqrt_avgs
    {A : Type*} [AddCommGroup A] [Fintype A] [Nonempty A]
    (f₁ f₂ f₃ f₄ : A → ℝ) (s₁ s₂ s₃ s₄ : A) :
    Probability.avg (fun q : A => Probability.avg (fun p : A =>
        |f₁ (p + s₁)| * |f₂ (q + s₂)| *
          |f₃ (p + q + s₃)| * |f₄ (q + s₄)|)) ≤
      Real.sqrt (Probability.avg (fun p : A => f₁ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₂ q ^ 2)) *
        Real.sqrt (Probability.avg (fun p : A => f₃ p ^ 2)) *
        Real.sqrt (Probability.avg (fun q : A => f₄ q ^ 2)) := by
  have hbase :=
    avg_add_pair_abs_mul_le_sqrt_avgs
      (fun p : A => f₁ (p + s₁))
      (fun q : A => f₂ (q + s₂))
      (fun p : A => f₃ (p + s₃))
      (fun q : A => f₄ (q + s₄))
  have h₁ :
      Probability.avg (fun p : A => (f₁ (p + s₁)) ^ 2) =
        Probability.avg (fun p : A => f₁ p ^ 2) :=
    avg_add_right_eq_avg s₁ (fun p : A => f₁ p ^ 2)
  have h₂ :
      Probability.avg (fun q : A => (f₂ (q + s₂)) ^ 2) =
        Probability.avg (fun q : A => f₂ q ^ 2) :=
    avg_add_right_eq_avg s₂ (fun q : A => f₂ q ^ 2)
  have h₃ :
      Probability.avg (fun p : A => (f₃ (p + s₃)) ^ 2) =
        Probability.avg (fun p : A => f₃ p ^ 2) :=
    avg_add_right_eq_avg s₃ (fun p : A => f₃ p ^ 2)
  have h₄ :
      Probability.avg (fun q : A => (f₄ (q + s₄)) ^ 2) =
        Probability.avg (fun q : A => f₄ q ^ 2) :=
    avg_add_right_eq_avg s₄ (fun q : A => f₄ q ^ 2)
  rw [h₁, h₂, h₃, h₄] at hbase
  exact hbase

/--
The bound of `avg_shifted_add_pair_abs_mul_le_sqrt_avgs` applied inside each outer point `ω` and
frequency `s` (with shifts depending on `ω` and `s`), under an outer average and a frequency sum.
-/
theorem avg_sum_avg_shifted_add_pair_abs_mul_le_after_pair_cauchy
    {Omega Pair Freq : Type*}
    [Fintype Omega] [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    (f₁ f₂ f₃ f₄ : Omega → Pair → Freq → ℝ)
    (s₁ s₂ s₃ s₄ : Omega → Freq → Pair) :
    Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
          |f₁ omega (p + s₁ omega s) s| *
            |f₂ omega (q + s₂ omega s) s| *
            |f₃ omega (p + q + s₃ omega s) s| *
            |f₄ omega (q + s₄ omega s) s|))) ≤
      Probability.avg (fun omega : Omega => ∑ s : Freq,
        Real.sqrt (Probability.avg (fun p : Pair => f₁ omega p s ^ 2)) *
          Real.sqrt (Probability.avg (fun q : Pair => f₂ omega q s ^ 2)) *
          Real.sqrt (Probability.avg (fun p : Pair => f₃ omega p s ^ 2)) *
          Real.sqrt (Probability.avg (fun q : Pair => f₄ omega q s ^ 2))) := by
  apply Probability.avg_le_avg
  intro omega
  apply Finset.sum_le_sum
  intro s hs
  exact avg_shifted_add_pair_abs_mul_le_sqrt_avgs
    (fun p : Pair => f₁ omega p s)
    (fun q : Pair => f₂ omega q s)
    (fun p : Pair => f₃ omega p s)
    (fun q : Pair => f₄ omega q s)
    (s₁ omega s) (s₂ omega s) (s₃ omega s) (s₄ omega s)

/--
Cauchy–Schwarz for an outer average of a frequency sum, the normalization of Section 7:
`E_ω ∑_s |f g| ≤ √(E_ω ∑_s f²) · √(E_ω ∑_s g²)`.
-/
theorem avg_sum_abs_mul_le_sqrt_avg_sum_sq_mul_sqrt_avg_sum_sq
    {Omega Freq : Type*} [Fintype Omega] [Nonempty Omega] [Fintype Freq]
    (f g : Omega → Freq → ℝ) :
    Probability.avg (fun omega : Omega => ∑ s : Freq, |f omega s * g omega s|) ≤
      Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, f omega s ^ 2)) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, g omega s ^ 2)) := by
  classical
  let n : ℝ := Fintype.card Omega
  let sf : ℝ := ∑ x : Omega × Freq, f x.1 x.2 ^ 2
  let sg : ℝ := ∑ x : Omega × Freq, g x.1 x.2 ^ 2
  have hn_pos : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Omega)
  have hsf_nonneg : 0 ≤ sf := by
    exact show 0 ≤ ∑ x : Omega × Freq, f x.1 x.2 ^ 2 from
      Finset.sum_nonneg (fun x hx => sq_nonneg (f x.1 x.2))
  have hsg_nonneg : 0 ≤ sg := by
    exact show 0 ≤ ∑ x : Omega × Freq, g x.1 x.2 ^ 2 from
      Finset.sum_nonneg (fun x hx => sq_nonneg (g x.1 x.2))
  have hsf_nested : sf = ∑ omega : Omega, ∑ s : Freq, f omega s ^ 2 := by
    dsimp [sf]
    rw [Fintype.sum_prod_type]
  have hsg_nested : sg = ∑ omega : Omega, ∑ s : Freq, g omega s ^ 2 := by
    dsimp [sg]
    rw [Fintype.sum_prod_type]
  have hsum := finset_sum_abs_mul_le_sqrt_sum_sq_mul_sqrt_sum_sq
    (Finset.univ : Finset (Omega × Freq)) (fun x : Omega × Freq => f x.1 x.2)
      (fun x : Omega × Freq => g x.1 x.2)
  have hsum' : (∑ omega : Omega, ∑ s : Freq, |f omega s * g omega s|) ≤
      Real.sqrt sf * Real.sqrt sg := by
    calc
      (∑ omega : Omega, ∑ s : Freq, |f omega s * g omega s|)
          = ∑ x : Omega × Freq, |f x.1 x.2 * g x.1 x.2| := by
            rw [Fintype.sum_prod_type]
      _ ≤ Real.sqrt sf * Real.sqrt sg := by
            simpa [sf, sg] using hsum
  have hdiv : (∑ omega : Omega, ∑ s : Freq, |f omega s * g omega s|) / n ≤
      (Real.sqrt sf * Real.sqrt sg) / n := by
    exact div_le_div_of_nonneg_right hsum' (le_of_lt hn_pos)
  have hnorm : (Real.sqrt sf * Real.sqrt sg) / n =
      Real.sqrt (sf / n) * Real.sqrt (sg / n) :=
    sqrt_mul_sqrt_div_eq_sqrt_div_mul_sqrt_div hsf_nonneg hsg_nonneg hn_pos
  unfold Probability.avg
  dsimp [n] at hdiv hnorm ⊢
  rw [← hsf_nested, ← hsg_nested]
  exact hdiv.trans_eq hnorm

/--
For nonnegative `A, B, C, D`,
`E_ω ∑_s √A √B √C √D ≤ √(E_ω ∑_s A C) · √(E_ω ∑_s D B)`: the final Cauchy–Schwarz of Section 7,
pairing the first with the third and the fourth with the second factor.
-/
theorem avg_sum_sqrt_four_le_sqrt_avg_sum_mul_mul_sqrt_avg_sum_mul
    {Omega Freq : Type*} [Fintype Omega] [Nonempty Omega] [Fintype Freq]
    (A B C D : Omega → Freq → ℝ)
    (hA : ∀ omega s, 0 ≤ A omega s) (hB : ∀ omega s, 0 ≤ B omega s)
    (hC : ∀ omega s, 0 ≤ C omega s) (hD : ∀ omega s, 0 ≤ D omega s) :
    Probability.avg (fun omega : Omega => ∑ s : Freq,
      Real.sqrt (A omega s) * Real.sqrt (B omega s) *
        Real.sqrt (C omega s) * Real.sqrt (D omega s)) ≤
      Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, A omega s * C omega s)) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, D omega s * B omega s)) := by
  let f : Omega → Freq → ℝ := fun omega s =>
    Real.sqrt (A omega s) * Real.sqrt (C omega s)
  let g : Omega → Freq → ℝ := fun omega s =>
    Real.sqrt (D omega s) * Real.sqrt (B omega s)
  have hmain := avg_sum_abs_mul_le_sqrt_avg_sum_sq_mul_sqrt_avg_sum_sq f g
  calc
    Probability.avg (fun omega : Omega => ∑ s : Freq,
      Real.sqrt (A omega s) * Real.sqrt (B omega s) *
        Real.sqrt (C omega s) * Real.sqrt (D omega s))
        = Probability.avg (fun omega : Omega => ∑ s : Freq, |f omega s * g omega s|) := by
          apply congrArg Probability.avg
          funext omega
          apply Finset.sum_congr rfl
          intro s hs
          dsimp [f, g]
          rw [abs_of_nonneg]
          · ring
          · positivity
    _ ≤ Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, f omega s ^ 2)) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, g omega s ^ 2)) := hmain
    _ = Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, A omega s * C omega s)) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq, D omega s * B omega s)) := by
          congr 2
          · apply congrArg Probability.avg
            funext omega
            apply Finset.sum_congr rfl
            intro s hs
            dsimp [f]
            rw [mul_pow, Real.sq_sqrt (hA omega s), Real.sq_sqrt (hC omega s)]
          · apply congrArg Probability.avg
            funext omega
            apply Finset.sum_congr rfl
            intro s hs
            dsimp [g]
            rw [mul_pow, Real.sq_sqrt (hD omega s), Real.sq_sqrt (hB omega s)]

/--
The hidden-block bound of `avg_sum_avg_const_abs_mul_abs_mul_le_after_hidden_cauchy` followed by
the final pairing of `avg_sum_sqrt_four_le_sqrt_avg_sum_mul_mul_sqrt_avg_sum_mul`: the result is
at most `√(E_ω ∑_s l² r²) · √(E_ω ∑_s E_h[g²] E_h[f²])`.  In Section 7 this handles a block that
appears only in the second and fourth coefficient factors.
-/
theorem avg_sum_avg_const_abs_mul_abs_mul_le_sqrt_pair_terms
    {Omega Hidden Freq : Type*}
    [Fintype Omega] [Nonempty Omega] [Fintype Hidden] [Nonempty Hidden] [Fintype Freq]
    (left right : Omega → Freq → ℝ)
    (f g : Omega → Hidden → Freq → ℝ) :
    Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun h : Hidden =>
          |left omega s| * |f omega h s| * |right omega s| * |g omega h s|)) ≤
      Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
        left omega s ^ 2 * right omega s ^ 2)) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
          Probability.avg (fun h : Hidden => g omega h s ^ 2) *
            Probability.avg (fun h : Hidden => f omega h s ^ 2))) := by
  have hhidden :=
    avg_sum_avg_const_abs_mul_abs_mul_le_after_hidden_cauchy left right f g
  have hrewrite :
      Probability.avg (fun omega : Omega => ∑ s : Freq,
          |left omega s| *
            Real.sqrt (Probability.avg (fun h : Hidden => f omega h s ^ 2)) *
            |right omega s| *
            Real.sqrt (Probability.avg (fun h : Hidden => g omega h s ^ 2))) =
        Probability.avg (fun omega : Omega => ∑ s : Freq,
          Real.sqrt (left omega s ^ 2) *
            Real.sqrt (Probability.avg (fun h : Hidden => f omega h s ^ 2)) *
            Real.sqrt (right omega s ^ 2) *
            Real.sqrt (Probability.avg (fun h : Hidden => g omega h s ^ 2))) := by
    apply congrArg Probability.avg
    funext omega
    apply Finset.sum_congr rfl
    intro s hs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have hfinal :=
    avg_sum_sqrt_four_le_sqrt_avg_sum_mul_mul_sqrt_avg_sum_mul
      (A := fun omega s => left omega s ^ 2)
      (B := fun omega s => Probability.avg (fun h : Hidden => f omega h s ^ 2))
      (C := fun omega s => right omega s ^ 2)
      (D := fun omega s => Probability.avg (fun h : Hidden => g omega h s ^ 2))
      (by
        intro omega s
        exact sq_nonneg (left omega s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro h
        exact sq_nonneg (f omega h s))
      (by
        intro omega s
        exact sq_nonneg (right omega s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro h
        exact sq_nonneg (g omega h s))
  calc
    Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun h : Hidden =>
          |left omega s| * |f omega h s| * |right omega s| * |g omega h s|)) ≤
        Probability.avg (fun omega : Omega => ∑ s : Freq,
          |left omega s| *
            Real.sqrt (Probability.avg (fun h : Hidden => f omega h s ^ 2)) *
            |right omega s| *
            Real.sqrt (Probability.avg (fun h : Hidden => g omega h s ^ 2))) := hhidden
    _ = Probability.avg (fun omega : Omega => ∑ s : Freq,
          Real.sqrt (left omega s ^ 2) *
            Real.sqrt (Probability.avg (fun h : Hidden => f omega h s ^ 2)) *
            Real.sqrt (right omega s ^ 2) *
            Real.sqrt (Probability.avg (fun h : Hidden => g omega h s ^ 2))) := hrewrite
    _ ≤ Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
          left omega s ^ 2 * right omega s ^ 2)) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
          Probability.avg (fun h : Hidden => g omega h s ^ 2) *
            Probability.avg (fun h : Hidden => f omega h s ^ 2))) := hfinal

/--
The bound of `avg_sum_avg_add_pair_abs_mul_le_after_pair_cauchy` followed by the final pairing:
the result is at most `√(E_ω ∑_s E[f₁²] E[f₃²]) · √(E_ω ∑_s E[f₄²] E[f₂²])`.  This is the
Section 6 form of the `(p, q, p + q, q)` block reduction.
-/
theorem avg_sum_avg_add_pair_abs_mul_le_sqrt_pair_terms
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    (f₁ f₂ f₃ f₄ : Omega → Pair → Freq → ℝ) :
    Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
          |f₁ omega p s| *
            |f₂ omega q s| *
            |f₃ omega (p + q) s| *
            |f₄ omega q s|))) ≤
      Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun p : Pair => f₁ omega p s ^ 2) *
          Probability.avg (fun p : Pair => f₃ omega p s ^ 2))) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
          Probability.avg (fun q : Pair => f₄ omega q s ^ 2) *
            Probability.avg (fun q : Pair => f₂ omega q s ^ 2))) := by
  have hpair :=
    avg_sum_avg_add_pair_abs_mul_le_after_pair_cauchy f₁ f₂ f₃ f₄
  have hfinal :=
    avg_sum_sqrt_four_le_sqrt_avg_sum_mul_mul_sqrt_avg_sum_mul
      (A := fun omega s => Probability.avg (fun p : Pair => f₁ omega p s ^ 2))
      (B := fun omega s => Probability.avg (fun q : Pair => f₂ omega q s ^ 2))
      (C := fun omega s => Probability.avg (fun p : Pair => f₃ omega p s ^ 2))
      (D := fun omega s => Probability.avg (fun q : Pair => f₄ omega q s ^ 2))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro p
        exact sq_nonneg (f₁ omega p s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro q
        exact sq_nonneg (f₂ omega q s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro p
        exact sq_nonneg (f₃ omega p s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro q
        exact sq_nonneg (f₄ omega q s))
  exact hpair.trans hfinal

/--
The shifted version of `avg_sum_avg_add_pair_abs_mul_le_sqrt_pair_terms`, with shifts depending on
the outer point and the frequency; the bound is the same.  This is the repeated Section 7
reduction for a `(p, q, p + q, q)` block with outer `σ` shifts.
-/
theorem avg_sum_avg_shifted_add_pair_abs_mul_le_sqrt_pair_terms
    {Omega Pair Freq : Type*}
    [Fintype Omega] [Nonempty Omega]
    [AddCommGroup Pair] [Fintype Pair] [Nonempty Pair] [Fintype Freq]
    (f₁ f₂ f₃ f₄ : Omega → Pair → Freq → ℝ)
    (s₁ s₂ s₃ s₄ : Omega → Freq → Pair) :
    Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun q : Pair => Probability.avg (fun p : Pair =>
          |f₁ omega (p + s₁ omega s) s| *
            |f₂ omega (q + s₂ omega s) s| *
            |f₃ omega (p + q + s₃ omega s) s| *
            |f₄ omega (q + s₄ omega s) s|))) ≤
      Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
        Probability.avg (fun p : Pair => f₁ omega p s ^ 2) *
          Probability.avg (fun p : Pair => f₃ omega p s ^ 2))) *
        Real.sqrt (Probability.avg (fun omega : Omega => ∑ s : Freq,
          Probability.avg (fun q : Pair => f₄ omega q s ^ 2) *
            Probability.avg (fun q : Pair => f₂ omega q s ^ 2))) := by
  have hpair :=
    avg_sum_avg_shifted_add_pair_abs_mul_le_after_pair_cauchy
      f₁ f₂ f₃ f₄ s₁ s₂ s₃ s₄
  have hfinal :=
    avg_sum_sqrt_four_le_sqrt_avg_sum_mul_mul_sqrt_avg_sum_mul
      (A := fun omega s => Probability.avg (fun p : Pair => f₁ omega p s ^ 2))
      (B := fun omega s => Probability.avg (fun q : Pair => f₂ omega q s ^ 2))
      (C := fun omega s => Probability.avg (fun p : Pair => f₃ omega p s ^ 2))
      (D := fun omega s => Probability.avg (fun q : Pair => f₄ omega q s ^ 2))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro p
        exact sq_nonneg (f₁ omega p s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro q
        exact sq_nonneg (f₂ omega q s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro p
        exact sq_nonneg (f₃ omega p s))
      (by
        intro omega s
        apply Probability.avg_nonneg
        intro q
        exact sq_nonneg (f₄ omega q s))
  exact hpair.trans hfinal

end Grassmann.Pseudorandom
