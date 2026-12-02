import UniqueGames.EldanMoshkovitz.Sphere.PolynomialSpan
import UniqueGames.EldanMoshkovitz.Sphere.ZonalKernel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Level decomposition of polynomial kernels on the sphere

The spectral part of Lemma 6.2 of Eldan–Moshkovitz (ECCC TR20-093). Let `V_d` be the span in
`L²` of the uniform sphere of restrictions of polynomials of total degree at most `d`. The levels
`spherePolynomialLevelSpan r` are `V_0` and the orthogonal complements `V_{r+1} ⊓ V_rᗮ`; `P_k`
denotes the orthogonal projection onto level `k` and `K_k` the reproducing kernel of level `k`.

## Main results

* `exists_spherePolynomialKernel_level_decomposition`: there are orthonormal polynomial bases of
  `V_r` and of level `r + 1` whose concatenation is an orthonormal basis of `V_{r+1}`, and the
  kernel of the concatenation is the sum of the two kernels.
* `exists_spherePolynomialLevel_quadratic_identity`: for a polynomial `g` of degree at most `d`,
  `g(⟨x, y⟩)` is a combination `∑_k c_k K_k(x, y)` of the level kernels on the sphere, so the
  quadratic form `∫∫ f(x) f(y) g(⟨x, y⟩)` is `∑_k c_k ‖P_k f‖²`.
* `exists_spherePolynomialLevel_oneVariable_quadratic_form_match`: for `n ≥ 2` and a polynomial
  `q` of degree at most `d`, every `L²` function `f` can be replaced by a zonal polynomial
  `u(x) = h(x_i)` with `deg h ≤ d`, `‖u‖ ≤ ‖f‖` and the same quadratic form
  `∫∫ u(x) u(y) q(⟨x, y⟩)`.
-/

open scoped BigOperators ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Set Function Matrix Topology WithLp

namespace UniqueGames.EldanMoshkovitz

noncomputable section

variable {n : ℕ}

lemma inner_spherePolynomialL2_mulVec_transpose {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsCoIsometry Q)
    (p q : MvPolynomial (Fin n) ℝ) :
    inner ℝ (spherePolynomialL2 hn p)
      (spherePolynomialL2 hn (spherePolynomialMulVec Q q)) =
      inner ℝ (spherePolynomialL2 hn (spherePolynomialMulVec Q.transpose p))
        (spherePolynomialL2 hn q) := by
  have hQTQ : Q.transpose * Q = 1 := by
    exact mul_eq_one_comm.1 hQ
  have hp := memLp_two_eval_sphereLaw hn p
  have hq := memLp_two_eval_sphereLaw hn q
  have hQtp := memLp_two_eval_sphereLaw hn (spherePolynomialMulVec Q.transpose p)
  have hG : Measurable (fun z : Fin n → ℝ =>
      MvPolynomial.eval (Q.transpose *ᵥ z) p * MvPolynomial.eval z q) :=
    (MvPolynomial.continuous_eval p).measurable.comp
      (measurable_mulVec Q.transpose) |>.mul
      (MvPolynomial.continuous_eval q).measurable
  calc
    inner ℝ (spherePolynomialL2 hn p)
        (spherePolynomialL2 hn (spherePolynomialMulVec Q q)) =
        ∫ z, MvPolynomial.eval z p *
          MvPolynomial.eval z (spherePolynomialMulVec Q q) ∂sphereLaw n :=
      (integral_mul_eq_l2Inner hp
        (memLp_two_eval_sphereLaw hn (spherePolynomialMulVec Q q))).symm
    _ = ∫ z, MvPolynomial.eval z p *
          MvPolynomial.eval (Q *ᵥ z) q ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [eval_spherePolynomialMulVec]
    _ = ∫ z, (MvPolynomial.eval (Q.transpose *ᵥ z) p *
          MvPolynomial.eval z q) ∂sphereLaw n := by
      have hchange := integral_comp_mulVec_sphereLaw hQ hG
      calc
        (∫ z, MvPolynomial.eval z p *
            MvPolynomial.eval (Q *ᵥ z) q ∂sphereLaw n) =
            ∫ z, (MvPolynomial.eval (Q.transpose *ᵥ (Q *ᵥ z)) p *
              MvPolynomial.eval (Q *ᵥ z) q) ∂sphereLaw n := by
          apply integral_congr_ae
          filter_upwards [] with z
          rw [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec]
        _ = ∫ z, (fun z => MvPolynomial.eval (Q.transpose *ᵥ z) p *
            MvPolynomial.eval z q) (Q *ᵥ z) ∂sphereLaw n := by
          apply integral_congr_ae
          filter_upwards [] with z
          rfl
        _ = ∫ z, (MvPolynomial.eval (Q.transpose *ᵥ z) p *
            MvPolynomial.eval z q) ∂sphereLaw n := hchange
    _ = ∫ z, MvPolynomial.eval z (spherePolynomialMulVec Q.transpose p) *
          MvPolynomial.eval z q ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [eval_spherePolynomialMulVec]
    _ = inner ℝ (spherePolynomialL2 hn (spherePolynomialMulVec Q.transpose p))
        (spherePolynomialL2 hn q) :=
      integral_mul_eq_l2Inner hQtp hq

/-- The levels of the sphere polynomial spaces: level `0` is `V_0`, and level `r + 1` is the
orthogonal complement `V_{r+1} ⊓ V_rᗮ` of `V_r` in `V_{r+1}`. -/
def spherePolynomialLevelSpan {n : ℕ} (hn : 0 < n) : ℕ →
    Submodule ℝ (Lp ℝ 2 (sphereLaw n))
  | 0 => spherePolynomialSpan hn 0
  | r + 1 => spherePolynomialSpan hn (r + 1) ⊓
      (spherePolynomialSpan hn r).orthogonal

lemma spherePolynomialSpan_mono {n : ℕ} (hn : 0 < n)
    {a b : ℕ} (hab : a ≤ b) :
    spherePolynomialSpan hn a ≤ spherePolynomialSpan hn b := by
  apply Submodule.span_le.2
  rintro _ ⟨p, hp, rfl⟩
  exact Submodule.subset_span ⟨p, hp.trans hab, rfl⟩

lemma spherePolynomialSpan_sup_levelSpan {n : ℕ} (hn : 0 < n) (r : ℕ) :
    spherePolynomialSpan hn r ⊔ spherePolynomialLevelSpan hn (r + 1) =
      spherePolynomialSpan hn (r + 1) := by
  dsimp [spherePolynomialLevelSpan]
  let hfd : FiniteDimensional ℝ (spherePolynomialSpan hn r) :=
    spherePolynomialSpan_finiteDimensional hn r
  rw [inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (spherePolynomialSpan_mono hn (Nat.le_succ r))

lemma spherePolynomialMulVec_level_span {n : ℕ} (hn : 0 < n) (r : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsCoIsometry Q)
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hpdeg : ∀ i, (p i).totalDegree ≤ r + 1)
    (hp : Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)))
    (hspanp : Submodule.span ℝ
        (Set.range (fun i => spherePolynomialL2 hn (p i))) =
          spherePolynomialLevelSpan hn (r + 1)) :
    Submodule.span ℝ
        (Set.range (fun i => spherePolynomialL2 hn
          (spherePolynomialMulVec Q (p i)))) =
      spherePolynomialLevelSpan hn (r + 1) := by
  classical
  let hfdSpan : FiniteDimensional ℝ (spherePolynomialSpan hn (r + 1)) :=
    spherePolynomialSpan_finiteDimensional hn (r + 1)
  let hfdLevel : FiniteDimensional ℝ (spherePolynomialLevelSpan hn (r + 1)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hq : Orthonormal ℝ (fun i =>
      spherePolynomialL2 hn (spherePolynomialMulVec Q (p i))) :=
    spherePolynomialMulVec_orthonormal hn Q hQ p hp
  have hqdeg : ∀ i,
      (spherePolynomialMulVec Q (p i)).totalDegree ≤ r + 1 := by
    intro i
    exact (totalDegree_spherePolynomialMulVec Q (p i)).trans (hpdeg i)
  have hqmem : ∀ i, spherePolynomialL2 hn
      (spherePolynomialMulVec Q (p i)) ∈
        spherePolynomialLevelSpan hn (r + 1) := by
    intro i
    have hqV : spherePolynomialL2 hn
        (spherePolynomialMulVec Q (p i)) ∈ spherePolynomialSpan hn (r + 1) := by
      apply Submodule.subset_span
      exact ⟨spherePolynomialMulVec Q (p i), hqdeg i, rfl⟩
    have hqorth : spherePolynomialL2 hn
        (spherePolynomialMulVec Q (p i)) ∈
          (spherePolynomialSpan hn r).orthogonal := by
      apply (Submodule.mem_orthogonal (spherePolynomialSpan hn r)
        (spherePolynomialL2 hn (spherePolynomialMulVec Q (p i)))).2
      intro w hw
      obtain ⟨a, hadeg, ha⟩ :=
        exists_spherePolynomial_representative hn r hw
      have hTmem : spherePolynomialL2 hn
          (spherePolynomialMulVec Q.transpose a) ∈
            spherePolynomialSpan hn r := by
        apply Submodule.subset_span
        exact ⟨spherePolynomialMulVec Q.transpose a,
          (totalDegree_spherePolynomialMulVec Q.transpose a).trans hadeg, rfl⟩
      have hpiLevel : spherePolynomialL2 hn (p i) ∈
          spherePolynomialLevelSpan hn (r + 1) := by
        rw [← hspanp]
        exact Submodule.subset_span ⟨i, rfl⟩
      have hpiorth : spherePolynomialL2 hn (p i) ∈
          (spherePolynomialSpan hn r).orthogonal := by
        rw [show spherePolynomialLevelSpan hn (r + 1) =
            spherePolynomialSpan hn (r + 1) ⊓
              (spherePolynomialSpan hn r).orthogonal by rfl] at hpiLevel
        exact hpiLevel.2
      rw [← ha]
      calc
        inner ℝ (spherePolynomialL2 hn a)
            (spherePolynomialL2 hn (spherePolynomialMulVec Q (p i))) =
            inner ℝ (spherePolynomialL2 hn
              (spherePolynomialMulVec Q.transpose a))
              (spherePolynomialL2 hn (p i)) :=
          inner_spherePolynomialL2_mulVec_transpose hn Q hQ a (p i)
        _ = 0 :=
          (Submodule.mem_orthogonal (spherePolynomialSpan hn r)
            (spherePolynomialL2 hn (p i))).mp hpiorth _ hTmem
    exact (Submodule.mem_inf.mpr ⟨hqV, hqorth⟩)
  have hcard :
      Module.finrank ℝ (spherePolynomialLevelSpan hn (r + 1)) =
        Fintype.card ι := by
    rw [← hspanp]
    exact finrank_span_eq_card hp.linearIndependent
  let qV : ι → spherePolynomialLevelSpan hn (r + 1) := fun i =>
    ⟨spherePolynomialL2 hn (spherePolynomialMulVec Q (p i)), hqmem i⟩
  have hqVli : LinearIndependent ℝ qV := by
    apply LinearIndependent.of_comp
      (spherePolynomialLevelSpan hn (r + 1)).subtype
    simpa [qV, Function.comp_def] using hq.linearIndependent
  have hqVspan : Submodule.span ℝ (Set.range qV) = ⊤ :=
    hqVli.span_eq_top_of_card_eq_finrank' hcard.symm
  exact (Submodule.span_range_subtype_eq_top_iff
    (p := spherePolynomialLevelSpan hn (r + 1))
    (s := fun i => spherePolynomialL2 hn
      (spherePolynomialMulVec Q (p i)))
    hqmem).mp hqVspan

lemma spherePolynomialKernel_level_invariant_of_basis {n : ℕ} (hn : 0 < n) (r : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hpdeg : ∀ i, (p i).totalDegree ≤ r + 1)
    (hp : Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)))
    (hspanp : Submodule.span ℝ
        (Set.range (fun i => spherePolynomialL2 hn (p i))) =
          spherePolynomialLevelSpan hn (r + 1))
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsCoIsometry Q) :
    ∀ x y : Fin n → ℝ, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
      spherePolynomialKernel p (Q *ᵥ x) (Q *ᵥ y) =
        spherePolynomialKernel p x y := by
  have hq : Orthonormal ℝ (fun i =>
      spherePolynomialL2 hn (spherePolynomialMulVec Q (p i))) :=
    spherePolynomialMulVec_orthonormal hn Q hQ p hp
  have hspanq : Submodule.span ℝ
      (Set.range (fun i => spherePolynomialL2 hn
        (spherePolynomialMulVec Q (p i)))) =
      spherePolynomialLevelSpan hn (r + 1) :=
    spherePolynomialMulVec_level_span hn r Q hQ p hpdeg hp hspanp
  intro x y hx hy
  calc
    spherePolynomialKernel p (Q *ᵥ x) (Q *ᵥ y) =
        spherePolynomialKernel
          (fun i => spherePolynomialMulVec Q (p i)) x y := by
      simp only [spherePolynomialKernel, finiteFunctionKernel,
        eval_spherePolynomialMulVec]
    _ = spherePolynomialKernel p x y :=
      (spherePolynomialKernel_eq_of_orthonormal_span hn hp hq hspanp hspanq x y hx hy).symm

/-- Every subspace `V ≤ V_d` has an orthonormal basis consisting of restrictions of polynomials
of total degree at most `d`. -/
lemma exists_spherePolynomial_orthonormal_family_of_le {n : ℕ} (hn : 0 < n) (d : ℕ)
    {V : Submodule ℝ (Lp ℝ 2 (sphereLaw n))}
    (hV : V ≤ spherePolynomialSpan hn d) :
    ∃ p : Fin (Module.finrank ℝ V) → MvPolynomial (Fin n) ℝ,
      (∀ i, (p i).totalDegree ≤ d) ∧
        Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)) ∧
        Submodule.span ℝ (Set.range (fun i => spherePolynomialL2 hn (p i))) = V := by
  let hfdSpan : FiniteDimensional ℝ (spherePolynomialSpan hn d) :=
    spherePolynomialSpan_finiteDimensional hn d
  let hfdV : FiniteDimensional ℝ V :=
    Submodule.finiteDimensional_of_le hV
  let b := stdOrthonormalBasis ℝ V
  let p : Fin (Module.finrank ℝ V) → MvPolynomial (Fin n) ℝ := fun i =>
    Classical.choose (exists_spherePolynomial_representative hn d
      (v := (b i : Lp ℝ 2 (sphereLaw n)))
      (hV (b i).property))
  have hp : ∀ i, (p i).totalDegree ≤ d := by
    intro i
    exact (Classical.choose_spec (exists_spherePolynomial_representative hn d
      (v := (b i : Lp ℝ 2 (sphereLaw n)))
      (hV (b i).property))).1
  have heq : ∀ i, spherePolynomialL2 hn (p i) =
      (b i : Lp ℝ 2 (sphereLaw n)) := by
    intro i
    exact (Classical.choose_spec (exists_spherePolynomial_representative hn d
      (v := (b i : Lp ℝ 2 (sphereLaw n)))
      (hV (b i).property))).2
  have hb : Orthonormal ℝ (fun i => (b i : Lp ℝ 2 (sphereLaw n))) := by
    constructor
    · intro i
      change ‖b i‖ = 1
      exact b.orthonormal.norm_eq_one i
    · intro i j hij
      change inner ℝ (b i) (b j) = 0
      exact b.orthonormal.inner_eq_zero hij
  have hspanB :
      Submodule.span ℝ (Set.range (fun i => (b i : Lp ℝ 2 (sphereLaw n)))) = V :=
    (Submodule.span_range_subtype_eq_top_iff
      (p := V)
      (s := fun i => (b i : Lp ℝ 2 (sphereLaw n)))
      (fun i => (b i).property)).mp b.toBasis.span_eq
  refine ⟨p, hp, ?_, ?_⟩
  · rw [show (fun i => spherePolynomialL2 hn (p i)) =
        (fun i => (b i : Lp ℝ 2 (sphereLaw n))) by
          funext i
          exact heq i]
    exact hb
  · rw [show (fun i => spherePolynomialL2 hn (p i)) =
        (fun i => (b i : Lp ℝ 2 (sphereLaw n))) by
          funext i
          exact heq i]
    exact hspanB

/-- For distinct coordinates `i ≠ j`, the restriction of `X_i^{r+1}` does not lie in `V_r`. -/
lemma spherePolynomialL2_X_pow_not_mem_span {n r : ℕ} (hn : 0 < n)
    {i j : Fin n} (hij : i ≠ j) :
    spherePolynomialL2 hn ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (r + 1)) ∉
      spherePolynomialSpan hn r := by
  intro hv
  obtain ⟨q, hqdeg, hqeq⟩ :=
    exists_spherePolynomial_representative hn r hv
  obtain ⟨qe, qo, hqe, hqo, hsplit⟩ :=
    Gaussian.exists_axisPair_polynomial (n := n) hij q
  have hqe_eval : ∀ t : ℝ, t ^ 2 ≤ 1 → qe.eval t = t ^ (r + 1) := by
    intro t ht
    set s : ℝ := Real.sqrt (1 - t ^ 2) with hsdef
    have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    have hsneg : (-s) ^ 2 = 1 - t ^ 2 := by
      rw [neg_pow]
      simpa using hs
    have haxis : Gaussian.axisPair t s i j ⬝ᵥ
        Gaussian.axisPair t s i j = 1 :=
      Gaussian.dotProduct_self_axisPair_of_sq hij hs
    have haxis' : Gaussian.axisPair t (-s) i j ⬝ᵥ
        Gaussian.axisPair t (-s) i j = 1 :=
      Gaussian.dotProduct_self_axisPair_of_sq hij hsneg
    have hpos : MvPolynomial.eval (Gaussian.axisPair t s i j) q =
        MvPolynomial.eval (Gaussian.axisPair t s i j)
          ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (r + 1)) :=
      eval_eq_of_spherePolynomialL2_eq hn hqeq _ haxis
    have hneg : MvPolynomial.eval (Gaussian.axisPair t (-s) i j) q =
        MvPolynomial.eval (Gaussian.axisPair t (-s) i j)
          ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (r + 1)) :=
      eval_eq_of_spherePolynomialL2_eq hn hqeq _ haxis'
    have h1 : qe.eval t + s * qo.eval t = t ^ (r + 1) := by
      calc
        qe.eval t + s * qo.eval t =
            MvPolynomial.eval (Gaussian.axisPair t s i j) q :=
          (hsplit t s hs).symm
        _ = MvPolynomial.eval (Gaussian.axisPair t s i j)
            ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (r + 1)) := hpos
        _ = t ^ (r + 1) := by
          simp [Gaussian.axisPair_apply_left hij]
    have h2 : qe.eval t + (-s) * qo.eval t = t ^ (r + 1) := by
      calc
        qe.eval t + (-s) * qo.eval t =
            MvPolynomial.eval (Gaussian.axisPair t (-s) i j) q :=
          (hsplit t (-s) hsneg).symm
        _ = MvPolynomial.eval (Gaussian.axisPair t (-s) i j)
            ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (r + 1)) := hneg
        _ = t ^ (r + 1) := by
          simp [Gaussian.axisPair_apply_left hij]
    have hsum : 2 * qe.eval t = 2 * t ^ (r + 1) := by
      calc
        2 * qe.eval t =
            (qe.eval t + s * qo.eval t) +
              (qe.eval t + (-s) * qo.eval t) := by ring
        _ = t ^ (r + 1) + t ^ (r + 1) := by rw [h1, h2]
        _ = 2 * t ^ (r + 1) := by ring
    nlinarith [hsum]
  have hset : Set.Ioo (-1 : ℝ) 1 ⊆
      {t : ℝ | qe.eval t =
        Polynomial.eval t ((Polynomial.X : Polynomial ℝ) ^ (r + 1))} := by
    intro t ht
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h := hqe_eval t ht2
    simpa using h
  have hpoly : qe = (Polynomial.X : Polynomial ℝ) ^ (r + 1) :=
    Polynomial.eq_of_infinite_eval_eq qe
      ((Polynomial.X : Polynomial ℝ) ^ (r + 1))
      (Set.Infinite.mono hset
        (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)))
  have hqdeg' : (q.totalDegree : WithBot ℕ) ≤ (r : WithBot ℕ) :=
    WithBot.coe_le_coe.mpr hqdeg
  have hqe_r : qe.degree ≤ (r : WithBot ℕ) := hqe.trans hqdeg'
  have hbad : ((r + 1 : ℕ) : WithBot ℕ) ≤ (r : WithBot ℕ) := by
    calc
      ((r + 1 : ℕ) : WithBot ℕ) = qe.degree := by
        rw [hpoly, Polynomial.degree_X_pow]
      _ ≤ (r : WithBot ℕ) := hqe_r
  exact (not_le_of_gt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r))) hbad

lemma spherePolynomialSpan_strict_mono_of_fin_pair {n r : ℕ} (hn : 0 < n)
    {i j : Fin n} (hij : i ≠ j) :
    spherePolynomialSpan hn r < spherePolynomialSpan hn (r + 1) := by
  have hmono := spherePolynomialSpan_mono hn (Nat.le_succ r)
  have hnot : ¬ spherePolynomialSpan hn (r + 1) ≤ spherePolynomialSpan hn r := by
    intro h
    have hmem : spherePolynomialL2 hn
        ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (r + 1)) ∈
        spherePolynomialSpan hn (r + 1) := by
      apply Submodule.subset_span
      exact ⟨(MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (r + 1),
        by simp, rfl⟩
    exact spherePolynomialL2_X_pow_not_mem_span hn hij (h hmem)
  exact lt_of_le_of_ne hmono (by
    intro heq
    exact hnot heq.symm.le)

lemma spherePolynomialLevelSpan_succ_ne_bot_of_fin_pair {n r : ℕ} (hn : 0 < n)
    {i j : Fin n} (hij : i ≠ j) :
    spherePolynomialLevelSpan hn (r + 1) ≠ ⊥ := by
  intro hbot
  have heq : spherePolynomialSpan hn (r + 1) =
      spherePolynomialSpan hn r := by
    calc
      spherePolynomialSpan hn (r + 1) =
          spherePolynomialSpan hn r ⊔ spherePolynomialLevelSpan hn (r + 1) :=
        (spherePolynomialSpan_sup_levelSpan hn r).symm
      _ = spherePolynomialSpan hn r := by simp [hbot]
  exact (not_le_of_gt
    (spherePolynomialSpan_strict_mono_of_fin_pair hn hij)) heq.le

/-- The linear polynomial `⟨x, ·⟩ = ∑_i x_i X_i`. -/
def spherePolynomialDotLinear {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, (x i) • MvPolynomial.X i

/-- The zonal polynomial `q(⟨x, ·⟩)`: the univariate polynomial `q` composed with
`spherePolynomialDotLinear x`. -/
def spherePolynomialZonalSection {n : ℕ} (q : Polynomial ℝ) (x : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ m ∈ q.support, (q.coeff m) • (spherePolynomialDotLinear x) ^ m

lemma totalDegree_spherePolynomialDotLinear_le_one {n : ℕ} (x : Fin n → ℝ) :
    (spherePolynomialDotLinear x).totalDegree ≤ 1 := by
  unfold spherePolynomialDotLinear
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact (MvPolynomial.totalDegree_smul_le (x i)
    (MvPolynomial.X i)).trans (by simp)

lemma totalDegree_spherePolynomialZonalSection_le {n r : ℕ} (q : Polynomial ℝ)
    (hqdeg : q.degree ≤ (r : WithBot ℕ)) (x : Fin n → ℝ) :
    (spherePolynomialZonalSection q x).totalDegree ≤ r := by
  classical
  unfold spherePolynomialZonalSection
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  have hmnat : m ≤ r := by
    exact (Polynomial.le_natDegree_of_mem_supp m hm).trans
      (Polynomial.natDegree_le_iff_degree_le.mpr hqdeg)
  calc
    ((q.coeff m) • (spherePolynomialDotLinear x) ^ m).totalDegree ≤
        (spherePolynomialDotLinear x ^ m).totalDegree :=
      MvPolynomial.totalDegree_smul_le _ _
    _ ≤ m * (spherePolynomialDotLinear x).totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    _ ≤ m * 1 := Nat.mul_le_mul_left m
      (totalDegree_spherePolynomialDotLinear_le_one x)
    _ = m := Nat.mul_one m
    _ ≤ r := hmnat

lemma spherePolynomialZonalSection_eval {n : ℕ} (q : Polynomial ℝ)
    (x y : Fin n → ℝ) :
    MvPolynomial.eval y (spherePolynomialZonalSection q x) =
      q.eval (x ⬝ᵥ y) := by
  classical
  unfold spherePolynomialZonalSection
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum, MvPolynomial.eval_sum]
  congr 1
  funext m
  simp [spherePolynomialDotLinear, dotProduct]

lemma exists_unit_eval_ne_zero_of_orthonormal {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hp : Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)))
    (j : ι) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ MvPolynomial.eval x (p j) ≠ 0 := by
  have hpne : spherePolynomialL2 hn (p j) ≠ 0 := by
    intro hz
    have hnorm := hp.norm_eq_one j
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  by_contra h
  push Not at h
  apply hpne
  unfold spherePolynomialL2
  rw [← MemLp.toLp_zero (MemLp.zero :
    MemLp (0 : (Fin n → ℝ) → ℝ) 2 (sphereLaw n))]
  apply (MemLp.toLp_eq_toLp_iff _ _).2
  filter_upwards [ae_dotProduct_self_sphereLaw hn] with x hx
  exact h x hx

lemma spherePolynomialSpan_zero_ne_bot {n : ℕ} (hn : 0 < n) :
    spherePolynomialSpan hn 0 ≠ ⊥ := by
  intro hbot
  have hmem : spherePolynomialL2 hn
      (1 : MvPolynomial (Fin n) ℝ) ∈ spherePolynomialSpan hn 0 := by
    apply Submodule.subset_span
    exact ⟨1, by simp, rfl⟩
  have hz : spherePolynomialL2 hn
      (1 : MvPolynomial (Fin n) ℝ) = 0 := by
    have hmem' : spherePolynomialL2 hn
        (1 : MvPolynomial (Fin n) ℝ) ∈ (⊥ :
          Submodule ℝ (Lp ℝ 2 (sphereLaw n))) := by
      exact hbot ▸ hmem
    simpa using hmem'
  let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact dotProduct_self_single_one ⟨0, hn⟩
  have hz' : spherePolynomialL2 hn
      (1 : MvPolynomial (Fin n) ℝ) =
        spherePolynomialL2 hn (0 : MvPolynomial (Fin n) ℝ) := by
    exact hz.trans (by simp [spherePolynomialL2])
  have hev := eval_eq_of_spherePolynomialL2_eq hn hz' e he
  simp [e] at hev

lemma spherePolynomialLevelZonal_degree_eq_succ {n r : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hp : Orthonormal ℝ (fun a => spherePolynomialL2 hn (p a)))
    (hspan : Submodule.span ℝ (Set.range
      (fun a => spherePolynomialL2 hn (p a))) =
        spherePolynomialLevelSpan hn (r + 1))
    (hSne : spherePolynomialLevelSpan hn (r + 1) ≠ ⊥)
    {q : Polynomial ℝ}
    (hqdeg : q.degree ≤ ((r + 1 : ℕ) : WithBot ℕ))
    (hqpoint : ∀ x y : Fin n → ℝ, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
      spherePolynomialKernel p x y = q.eval (x ⬝ᵥ y)) :
    q.degree = ((r + 1 : ℕ) : WithBot ℕ) := by
  classical
  by_contra hqne
  have hqlt : q.degree < ((r + 1 : ℕ) : WithBot ℕ) :=
    lt_of_le_of_ne hqdeg hqne
  have hqdeg_r : q.degree ≤ (r : WithBot ℕ) := by
    cases hq : q.degree with
    | bot => simp
    | coe a =>
        rw [hq] at hqlt
        have halt : a < r + 1 := WithBot.coe_lt_coe.mp hqlt
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ halt)
  have hι : Nonempty ι := by
    by_contra hne
    let hEmpty : IsEmpty ι := ⟨fun a => hne ⟨a⟩⟩
    have hbot : spherePolynomialLevelSpan hn (r + 1) = ⊥ := by
      rw [← hspan]
      simp
    exact hSne hbot
  obtain ⟨a⟩ := hι
  obtain ⟨x, hx, hxeval⟩ := exists_unit_eval_ne_zero_of_orthonormal hn p hp a
  have hsection_eq : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x) =
        spherePolynomialL2 hn (spherePolynomialZonalSection q x) := by
    unfold spherePolynomialL2
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with y hy
    calc
      MvPolynomial.eval y (spherePolynomialKernelSectionAt p x) =
          spherePolynomialKernel p x y :=
        (spherePolynomialKernel_sectionAt_eval p x y).symm
      _ = q.eval (x ⬝ᵥ y) := hqpoint x y hx hy
      _ = MvPolynomial.eval y (spherePolynomialZonalSection q x) :=
        (spherePolynomialZonalSection_eval q x y).symm
  have hsectionV : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x) ∈ spherePolynomialSpan hn r := by
    rw [hsection_eq]
    apply Submodule.subset_span
    exact ⟨spherePolynomialZonalSection q x,
      totalDegree_spherePolynomialZonalSection_le q hqdeg_r x, rfl⟩
  have haS : spherePolynomialL2 hn (p a) ∈
      spherePolynomialLevelSpan hn (r + 1) := by
    exact hspan ▸ Submodule.subset_span ⟨a, rfl⟩
  have haorth : spherePolynomialL2 hn (p a) ∈
      (spherePolynomialSpan hn r).orthogonal := by
    rw [show spherePolynomialLevelSpan hn (r + 1) =
        spherePolynomialSpan hn (r + 1) ⊓
          (spherePolynomialSpan hn r).orthogonal by rfl] at haS
    exact haS.2
  have hsectionV' := hsectionV
  rw [spherePolynomialKernelSectionAt_l2] at hsectionV'
  have hzero : inner ℝ (spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x))
      (spherePolynomialL2 hn (p a)) = 0 := by
    rw [spherePolynomialKernelSectionAt_l2]
    exact (Submodule.mem_orthogonal (spherePolynomialSpan hn r)
      (spherePolynomialL2 hn (p a))).mp haorth _ hsectionV'
  have heval : inner ℝ (spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x))
      (spherePolynomialL2 hn (p a)) = MvPolynomial.eval x (p a) := by
    rw [spherePolynomialKernelSectionAt_l2]
    exact spherePolynomialKernelSectionAt_inner_basis hn p x hp a
  exact hxeval (heval.symm.trans hzero)

lemma spherePolynomialZeroZonal_degree_eq_zero {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hp : Orthonormal ℝ (fun a => spherePolynomialL2 hn (p a)))
    (hspan : Submodule.span ℝ (Set.range
      (fun a => spherePolynomialL2 hn (p a))) = spherePolynomialSpan hn 0)
    (hSne : spherePolynomialSpan hn 0 ≠ ⊥)
    {q : Polynomial ℝ}
    (hqdeg : q.degree ≤ (0 : WithBot ℕ))
    (hqpoint : ∀ x y : Fin n → ℝ, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
      spherePolynomialKernel p x y = q.eval (x ⬝ᵥ y)) :
    q.degree = (0 : WithBot ℕ) := by
  classical
  have hι : Nonempty ι := by
    by_contra hne
    let hEmpty : IsEmpty ι := ⟨fun a => hne ⟨a⟩⟩
    have hbot : spherePolynomialSpan hn 0 = ⊥ := by
      rw [← hspan]
      simp
    exact hSne hbot
  obtain ⟨a⟩ := hι
  obtain ⟨x, hx, hxeval⟩ := exists_unit_eval_ne_zero_of_orthonormal hn p hp a
  have hsection_eq : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x) =
        spherePolynomialL2 hn (spherePolynomialZonalSection q x) := by
    unfold spherePolynomialL2
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with y hy
    calc
      MvPolynomial.eval y (spherePolynomialKernelSectionAt p x) =
          spherePolynomialKernel p x y :=
        (spherePolynomialKernel_sectionAt_eval p x y).symm
      _ = q.eval (x ⬝ᵥ y) := hqpoint x y hx hy
      _ = MvPolynomial.eval y (spherePolynomialZonalSection q x) :=
        (spherePolynomialZonalSection_eval q x y).symm
  have hqne : q ≠ 0 := by
    intro hzero
    have hzsection : spherePolynomialZonalSection q x = 0 := by
      simp [spherePolynomialZonalSection, hzero]
    have hL2zero : spherePolynomialL2 hn
        (spherePolynomialKernelSectionAt p x) = 0 := by
      rw [hsection_eq, hzsection]
      rfl
    have hinnerzero : inner ℝ (spherePolynomialL2 hn
        (spherePolynomialKernelSectionAt p x))
        (spherePolynomialL2 hn (p a)) = 0 := by
      rw [hL2zero]
      simp
    have heval : inner ℝ (spherePolynomialL2 hn
        (spherePolynomialKernelSectionAt p x))
        (spherePolynomialL2 hn (p a)) = MvPolynomial.eval x (p a) := by
      rw [spherePolynomialKernelSectionAt_l2]
      exact spherePolynomialKernelSectionAt_inner_basis hn p x hp a
    exact hxeval (heval.symm.trans hinnerzero)
  have hnat : q.natDegree ≤ 0 :=
    Polynomial.natDegree_le_iff_degree_le.mpr hqdeg
  have hnat0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hnat
  calc
    q.degree = (q.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree hqne
    _ = (0 : WithBot ℕ) := by simp [hnat0]

lemma exists_spherePolynomialLevelKernel_zonal {n : ℕ} (hn : 0 < n) (r : ℕ)
    {i j : Fin n} (hij : i ≠ j)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    ∃ p : Fin (Module.finrank ℝ
        (spherePolynomialLevelSpan hn (r + 1))) → MvPolynomial (Fin n) ℝ,
      (∀ k, (p k).totalDegree ≤ r + 1) ∧
        Orthonormal ℝ (fun k => spherePolynomialL2 hn (p k)) ∧
        Submodule.span ℝ (Set.range (fun k => spherePolynomialL2 hn (p k))) =
          spherePolynomialLevelSpan hn (r + 1) ∧
        ∃ q : Polynomial ℝ, q.degree ≤ ((r + 1 : ℕ) : WithBot ℕ) ∧
          ∫ x, ∫ y, spherePolynomialKernel p x y * F x y
              ∂sphereLaw n ∂sphereLaw n =
            ∫ x, ∫ y, q.eval (x ⬝ᵥ y) * F x y
              ∂sphereLaw n ∂sphereLaw n := by
  have hV : spherePolynomialLevelSpan hn (r + 1) ≤
      spherePolynomialSpan hn (r + 1) := by
    dsimp [spherePolynomialLevelSpan]
    exact inf_le_left
  obtain ⟨p, hpdeg, hp, hspan⟩ :=
    exists_spherePolynomial_orthonormal_family_of_le hn (r + 1) hV
  have hK : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ x y,
      x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
        spherePolynomialKernel p (Q *ᵥ x) (Q *ᵥ y) =
          spherePolynomialKernel p x y := by
    intro Q hQ x y hx hy
    exact spherePolynomialKernel_level_invariant_of_basis
      hn r p hpdeg hp hspan Q hQ x y hx hy
  obtain ⟨q, hqdeg, hint⟩ :=
    exists_zonal_polynomial_sphereLaw hK hij
      (spherePolynomialKernelSection p i)
      (fun y => spherePolynomialKernel_section_eval p i y) F
  refine ⟨p, hpdeg, hp, hspan, q, ?_, hint⟩
  exact hqdeg.trans (WithBot.coe_le_coe.mpr
    (totalDegree_spherePolynomialKernelSection_le p (r + 1) hpdeg i))

/-- For `n ≥ 2`, each level `r` contains a nonzero zonal polynomial `q(⟨x, ·⟩)` with `x` a unit
vector and `deg q = r`. -/

lemma exists_spherePolynomialLevel_zonalSection_ne_zero {n r : ℕ} (hn : 0 < n)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ q : Polynomial ℝ, ∃ x : Fin n → ℝ,
      x ⬝ᵥ x = 1 ∧
      q.degree = (r : WithBot ℕ) ∧
      spherePolynomialL2 hn (spherePolynomialZonalSection q x) ∈
        spherePolynomialLevelSpan hn r ∧
      spherePolynomialL2 hn (spherePolynomialZonalSection q x) ≠ 0 := by
  classical
  have hV : spherePolynomialLevelSpan hn r ≤ spherePolynomialSpan hn r := by
    cases r with
    | zero => exact le_rfl
    | succ s =>
        dsimp [spherePolynomialLevelSpan]
        exact inf_le_left
  let hfdSpan : FiniteDimensional ℝ (spherePolynomialSpan hn r) :=
    spherePolynomialSpan_finiteDimensional hn r
  let hfdLevel : FiniteDimensional ℝ (spherePolynomialLevelSpan hn r) :=
    Submodule.finiteDimensional_of_le hV
  obtain ⟨p, hpdeg, hp, hspan⟩ :=
    exists_spherePolynomial_orthonormal_family_of_le hn r hV
  have hK : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ x y,
      x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
        spherePolynomialKernel p (Q *ᵥ x) (Q *ᵥ y) =
          spherePolynomialKernel p x y := by
    intro Q hQ x y hx hy
    cases r with
    | zero =>
        have hpdeg0 : ∀ a, (p a).totalDegree ≤ 0 := by
          simpa using hpdeg
        have hspan0 : Submodule.span ℝ (Set.range
            (fun a => spherePolynomialL2 hn (p a))) =
              spherePolynomialSpan hn 0 := by
          simpa [spherePolynomialLevelSpan] using hspan
        exact spherePolynomialKernel_unit_invariant_of_basis
          hn 0 p hpdeg0 hp hspan0 Q hQ x y hx hy
    | succ s =>
        have hpdeg' : ∀ a, (p a).totalDegree ≤ s + 1 := by
          simpa using hpdeg
        have hspan' : Submodule.span ℝ (Set.range
            (fun a => spherePolynomialL2 hn (p a))) =
              spherePolynomialLevelSpan hn (s + 1) := by
          simpa [Nat.succ_eq_add_one] using hspan
        exact spherePolynomialKernel_level_invariant_of_basis
          hn s p hpdeg' hp hspan' Q hQ x y hx hy
  have hK' : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 → ∀ x y,
      x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
        spherePolynomialKernel p (Q *ᵥ x) (Q *ᵥ y) =
          spherePolynomialKernel p x y := by
    intro Q hQ x y hx hy
    exact hK Q hQ x y hx hy
  obtain ⟨q, hqdeg, hqpoint⟩ :=
    Gaussian.exists_zonal_polynomial hK' hij
      (spherePolynomialKernelSection p i)
      (fun y => spherePolynomialKernel_section_eval p i y)
  have hqdeg_r : q.degree ≤ (r : WithBot ℕ) :=
    hqdeg.trans (WithBot.coe_le_coe.mpr
      (totalDegree_spherePolynomialKernelSection_le p r hpdeg i))
  have hS : spherePolynomialLevelSpan hn r ≠ (⊥ :
      Submodule ℝ (Lp ℝ 2 (sphereLaw n))) := by
    cases r with
    | zero =>
        simpa [spherePolynomialLevelSpan] using spherePolynomialSpan_zero_ne_bot hn
    | succ s =>
        exact spherePolynomialLevelSpan_succ_ne_bot_of_fin_pair hn hij
  have hqexact : q.degree = (r : WithBot ℕ) := by
    cases r with
    | zero =>
        simpa using spherePolynomialZeroZonal_degree_eq_zero
          hn p hp (by simpa [spherePolynomialLevelSpan] using hspan) hS
          hqdeg_r hqpoint
    | succ s =>
        simpa [Nat.succ_eq_add_one] using spherePolynomialLevelZonal_degree_eq_succ
          hn p hp (by simpa [Nat.succ_eq_add_one] using hspan) hS
          hqdeg_r hqpoint
  let hnontrivial : Nontrivial (spherePolynomialLevelSpan hn r) :=
    (Submodule.nontrivial_iff_ne_bot).2 hS
  have hfinrank : 0 < Module.finrank ℝ (spherePolynomialLevelSpan hn r) :=
    Module.finrank_pos
  obtain ⟨a⟩ := Fin.pos_iff_nonempty.mp hfinrank
  obtain ⟨x, hx, hxeval⟩ := exists_unit_eval_ne_zero_of_orthonormal hn p hp a
  have hsection_eq : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x) =
        spherePolynomialL2 hn (spherePolynomialZonalSection q x) := by
    unfold spherePolynomialL2
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with y hy
    calc
      MvPolynomial.eval y (spherePolynomialKernelSectionAt p x) =
          spherePolynomialKernel p x y :=
        (spherePolynomialKernel_sectionAt_eval p x y).symm
      _ = q.eval (x ⬝ᵥ y) := hqpoint x y hx hy
      _ = MvPolynomial.eval y (spherePolynomialZonalSection q x) :=
        (spherePolynomialZonalSection_eval q x y).symm
  have hkernel_mem_span : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x) ∈
        Submodule.span ℝ (Set.range (fun a => spherePolynomialL2 hn (p a))) := by
    rw [spherePolynomialKernelSectionAt_l2]
    apply Submodule.sum_mem
    intro b hb
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have hkernel_mem : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x) ∈ spherePolynomialLevelSpan hn r :=
    hspan.le hkernel_mem_span
  have hzonal_mem : spherePolynomialL2 hn
      (spherePolynomialZonalSection q x) ∈ spherePolynomialLevelSpan hn r := by
    rw [← hsection_eq]
    exact hkernel_mem
  have hkernel_ne : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p x) ≠ 0 := by
    intro hzero
    have hinnerzero : inner ℝ
        (spherePolynomialL2 hn (spherePolynomialKernelSectionAt p x))
        (spherePolynomialL2 hn (p a)) = 0 := by
      rw [hzero]
      simp
    have heval : inner ℝ
        (spherePolynomialL2 hn (spherePolynomialKernelSectionAt p x))
        (spherePolynomialL2 hn (p a)) = MvPolynomial.eval x (p a) := by
      rw [spherePolynomialKernelSectionAt_l2]
      exact spherePolynomialKernelSectionAt_inner_basis hn p x hp a
    exact hxeval (heval.symm.trans hinnerzero)
  have hzonal_ne : spherePolynomialL2 hn
      (spherePolynomialZonalSection q x) ≠ 0 := by
    intro hzero
    apply hkernel_ne
    rw [hsection_eq, hzero]
  exact ⟨q, x, hx, hqexact, hzonal_mem, hzonal_ne⟩

/-- The zonal polynomial of `exists_spherePolynomialLevel_zonalSection_ne_zero` can be taken
along the coordinate axis `x = e_i`. -/

lemma exists_spherePolynomialLevel_zonalSection_fixed_axis_ne_zero {n r : ℕ}
    (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    ∃ q : Polynomial ℝ,
      q.degree = (r : WithBot ℕ) ∧
      spherePolynomialL2 hn
        (spherePolynomialZonalSection q (Pi.single i 1)) ≠ 0 ∧
      spherePolynomialL2 hn
        (spherePolynomialZonalSection q (Pi.single i 1)) ∈
          spherePolynomialLevelSpan hn r := by
  classical
  let e : Fin n → ℝ := Pi.single i 1
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact Gaussian.dotProduct_self_single_one i
  have hV : spherePolynomialLevelSpan hn r ≤ spherePolynomialSpan hn r := by
    cases r with
    | zero => exact le_rfl
    | succ s =>
        dsimp [spherePolynomialLevelSpan]
        exact inf_le_left
  let hfdSpan : FiniteDimensional ℝ (spherePolynomialSpan hn r) :=
    spherePolynomialSpan_finiteDimensional hn r
  let hfdLevel : FiniteDimensional ℝ (spherePolynomialLevelSpan hn r) :=
    Submodule.finiteDimensional_of_le hV
  obtain ⟨p, hpdeg, hp, hspan⟩ :=
    exists_spherePolynomial_orthonormal_family_of_le hn r hV
  have hK : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ x y,
      x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
        spherePolynomialKernel p (Matrix.mulVec Q x) (Matrix.mulVec Q y) =
          spherePolynomialKernel p x y := by
    intro Q hQ x y hx hy
    cases r with
    | zero =>
        have hpdeg0 : ∀ a, (p a).totalDegree ≤ 0 := by
          simpa using hpdeg
        have hspan0 : Submodule.span ℝ (Set.range
            (fun a => spherePolynomialL2 hn (p a))) =
              spherePolynomialSpan hn 0 := by
          simpa [spherePolynomialLevelSpan] using hspan
        exact spherePolynomialKernel_unit_invariant_of_basis
          hn 0 p hpdeg0 hp hspan0 Q hQ x y hx hy
    | succ s =>
        have hpdeg' : ∀ a, (p a).totalDegree ≤ s + 1 := by
          simpa using hpdeg
        have hspan' : Submodule.span ℝ (Set.range
            (fun a => spherePolynomialL2 hn (p a))) =
              spherePolynomialLevelSpan hn (s + 1) := by
          simpa [Nat.succ_eq_add_one] using hspan
        exact spherePolynomialKernel_level_invariant_of_basis
          hn s p hpdeg' hp hspan' Q hQ x y hx hy
  have hK' : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Q.transpose = 1 → ∀ x y,
      x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
        spherePolynomialKernel p (Matrix.mulVec Q x) (Matrix.mulVec Q y) =
          spherePolynomialKernel p x y := by
    intro Q hQ x y hx hy
    exact hK Q hQ x y hx hy
  obtain ⟨q, hqdeg, hqpoint⟩ :=
    Gaussian.exists_zonal_polynomial hK' hij
      (spherePolynomialKernelSection p i)
      (fun y => spherePolynomialKernel_section_eval p i y)
  have hqdeg_r : q.degree ≤ (r : WithBot ℕ) :=
    hqdeg.trans (WithBot.coe_le_coe.mpr
      (totalDegree_spherePolynomialKernelSection_le p r hpdeg i))
  have hS : spherePolynomialLevelSpan hn r ≠ (⊥ :
      Submodule ℝ (Lp ℝ 2 (sphereLaw n))) := by
    cases r with
    | zero =>
        simpa [spherePolynomialLevelSpan] using spherePolynomialSpan_zero_ne_bot hn
    | succ s =>
        exact spherePolynomialLevelSpan_succ_ne_bot_of_fin_pair hn hij
  have hqexact : q.degree = (r : WithBot ℕ) := by
    cases r with
    | zero =>
        simpa using spherePolynomialZeroZonal_degree_eq_zero
          hn p hp (by simpa [spherePolynomialLevelSpan] using hspan) hS
          hqdeg_r hqpoint
    | succ s =>
        simpa [Nat.succ_eq_add_one] using spherePolynomialLevelZonal_degree_eq_succ
          hn p hp (by simpa [Nat.succ_eq_add_one] using hspan) hS
          hqdeg_r hqpoint
  let hnontrivial : Nontrivial (spherePolynomialLevelSpan hn r) :=
    (Submodule.nontrivial_iff_ne_bot).2 hS
  obtain ⟨a⟩ := Fin.pos_iff_nonempty.mp (Module.finrank_pos
    (R := ℝ) (M := spherePolynomialLevelSpan hn r))
  obtain ⟨x, hx, hxeval⟩ := exists_unit_eval_ne_zero_of_orthonormal hn p hp a
  have hdiag_x : 0 < spherePolynomialKernel p x x := by
    rw [show spherePolynomialKernel p x x =
        ∑ b, (MvPolynomial.eval x (p b)) ^ 2 by
      simp [spherePolynomialKernel, finiteFunctionKernel, pow_two]]
    apply Finset.sum_pos'
    · intro b hb
      positivity
    · exact ⟨a, Finset.mem_univ _, sq_pos_of_ne_zero hxeval⟩
  obtain ⟨Q, hQQ, hQe₁, hQe₂⟩ :=
    Gaussian.exists_orthogonal_mulVec_pair hx hx he he (by
      simpa [he] using hx.symm)
  have hdiag_transport :
      spherePolynomialKernel p x x = spherePolynomialKernel p e e := by
    have h := hK' Q hQQ e e he he
    simpa [hQe₁, hQe₂] using h
  have hdiag_e : 0 < spherePolynomialKernel p e e := by
    rw [← hdiag_transport]
    exact hdiag_x
  have hqeval_ne : q.eval (e ⬝ᵥ e) ≠ 0 := by
    rw [← hqpoint e e he he]
    exact ne_of_gt hdiag_e
  have hsection_eq : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p e) =
        spherePolynomialL2 hn (spherePolynomialZonalSection q e) := by
    unfold spherePolynomialL2
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with y hy
    calc
      MvPolynomial.eval y (spherePolynomialKernelSectionAt p e) =
          spherePolynomialKernel p e y :=
        (spherePolynomialKernel_section_eval p i y).symm
      _ = q.eval (e ⬝ᵥ y) := hqpoint e y he hy
      _ = MvPolynomial.eval y (spherePolynomialZonalSection q e) :=
        (spherePolynomialZonalSection_eval q e y).symm
  have hkernel_mem_span : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p e) ∈
        Submodule.span ℝ (Set.range (fun a => spherePolynomialL2 hn (p a))) := by
    rw [spherePolynomialKernelSectionAt_l2]
    apply Submodule.sum_mem
    intro b hb
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have hkernel_mem : spherePolynomialL2 hn
      (spherePolynomialKernelSectionAt p e) ∈ spherePolynomialLevelSpan hn r :=
    hspan.le hkernel_mem_span
  have hzonal_mem : spherePolynomialL2 hn
      (spherePolynomialZonalSection q e) ∈ spherePolynomialLevelSpan hn r := by
    rw [← hsection_eq]
    exact hkernel_mem
  have hzonal_ne : spherePolynomialL2 hn
      (spherePolynomialZonalSection q e) ≠ 0 := by
    intro hzero
    have hzero_eval : MvPolynomial.eval e
        (spherePolynomialZonalSection q e) = 0 := by
      have hz : spherePolynomialL2 hn
          (spherePolynomialZonalSection q e) =
            spherePolynomialL2 hn (0 : MvPolynomial (Fin n) ℝ) := by
        rw [hzero]
        rfl
      have hev := eval_eq_of_spherePolynomialL2_eq hn hz e he
      simpa using hev
    have hqzero : q.eval (e ⬝ᵥ e) = 0 := by
      rw [← spherePolynomialZonalSection_eval q e e]
      exact hzero_eval
    exact hqeval_ne hqzero
  exact ⟨q, hqexact, by simpa [e] using hzonal_ne,
    by simpa [e] using hzonal_mem⟩

/-- The family indexed by `Σ k ≤ d`, whose `(k, i)` entry is the `i`-th basis polynomial of
level `k`. -/
def spherePolynomialLevelSumFamily {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (z : Σ k : Fin (d + 1),
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val))) :
    MvPolynomial (Fin n) ℝ :=
  p z.1 z.2

lemma spherePolynomialLevelSpan_le_span_of_lt {n : ℕ} (hn : 0 < n)
    {a b : ℕ} (hab : a < b) :
    spherePolynomialLevelSpan hn a ≤ spherePolynomialSpan hn (b - 1) := by
  have hlevel : spherePolynomialLevelSpan hn a ≤ spherePolynomialSpan hn a := by
    cases a with
    | zero => exact le_rfl
    | succ a =>
        dsimp [spherePolynomialLevelSpan]
        exact inf_le_left
  exact hlevel.trans (spherePolynomialSpan_mono hn (Nat.le_pred_of_lt hab))

lemma spherePolynomialLevelSumFamily_orthonormal {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (hp : ∀ k, Orthonormal ℝ
      (fun i => spherePolynomialL2 hn (p k i)))
    (hspan : ∀ k, Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p k i))) =
        spherePolynomialLevelSpan hn k.val) :
    Orthonormal ℝ (fun z =>
      spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p z)) := by
  classical
  have hmem : ∀ (k : Fin (d + 1)) (i :
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val))),
      spherePolynomialL2 hn (p k i) ∈ spherePolynomialLevelSpan hn k.val := by
    intro k i
    rw [← hspan k]
    exact Submodule.subset_span ⟨i, rfl⟩
  have horth : ∀ (l : Fin (d + 1))
      (v : Lp ℝ 2 (sphereLaw n)),
      v ∈ spherePolynomialLevelSpan hn l.val →
      0 < l.val →
      v ∈ (spherePolynomialSpan hn (l.val - 1)).orthogonal := by
    intro l v hv hl
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt hl)
    rw [hs] at hv ⊢
    simpa [spherePolynomialLevelSpan] using hv.2
  constructor
  · intro z
    rcases z with ⟨k, i⟩
    exact (hp k).norm_eq_one i
  · intro z z' hne
    rcases z with ⟨k, i⟩
    rcases z' with ⟨l, j⟩
    by_cases hkl : k = l
    · subst l
      exact (hp k).inner_eq_zero (by
        intro hij
        apply hne
        cases hij
        rfl)
    · rcases lt_or_gt_of_ne hkl with hkl | hlk
      · have hprev : spherePolynomialL2 hn (p k i) ∈
            spherePolynomialSpan hn (l.val - 1) :=
          (spherePolynomialLevelSpan_le_span_of_lt hn hkl) (hmem k i)
        have hlpos : 0 < l.val :=
          lt_of_le_of_lt (Nat.zero_le k.val) hkl
        have horthl := horth l (spherePolynomialL2 hn (p l j))
          (hmem l j) hlpos
        exact (Submodule.mem_orthogonal
          (spherePolynomialSpan hn (l.val - 1))
          (spherePolynomialL2 hn (p l j))).mp horthl _ hprev
      · have hprev : spherePolynomialL2 hn (p l j) ∈
            spherePolynomialSpan hn (k.val - 1) :=
          (spherePolynomialLevelSpan_le_span_of_lt hn hlk) (hmem l j)
        have hkpos : 0 < k.val :=
          lt_of_le_of_lt (Nat.zero_le l.val) hlk
        have horthk := horth k (spherePolynomialL2 hn (p k i))
          (hmem k i) hkpos
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal
          (spherePolynomialSpan hn (k.val - 1))
          (spherePolynomialL2 hn (p k i))).mp horthk _ hprev

lemma spherePolynomialLevelSumFamily_span {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (hspan : ∀ k, Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p k i))) =
        spherePolynomialLevelSpan hn k.val) :
    Submodule.span ℝ (Set.range (fun z =>
      spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p z))) =
      spherePolynomialSpan hn d := by
  induction d with
  | zero =>
      have hrange : Set.range (fun z =>
          spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p z)) =
          Set.range (fun i => spherePolynomialL2 hn (p 0 i)) := by
        ext v
        constructor
        · rintro ⟨⟨k, i⟩, rfl⟩
          have hk : k = 0 := Fin.eq_zero k
          subst k
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨⟨0, i⟩, rfl⟩
      rw [hrange, hspan 0]
      rfl
  | succ d ih =>
      let pcast : (k : Fin (d + 1)) →
          Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
            MvPolynomial (Fin n) ℝ :=
        fun k => p k.castSucc
      have hspanCast : ∀ k, Submodule.span ℝ (Set.range
          (fun i => spherePolynomialL2 hn (pcast k i))) =
            spherePolynomialLevelSpan hn k.val := by
        intro k
        exact hspan k.castSucc
      have hprev : Submodule.span ℝ (Set.range (fun z =>
          spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn pcast z))) =
            spherePolynomialSpan hn d :=
        ih pcast hspanCast
      have hrange : Set.range (fun z =>
          spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p z)) =
          Set.range (fun z =>
            spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn pcast z)) ∪
            Set.range (fun i => spherePolynomialL2 hn
              (p (Fin.last (d + 1)) i)) := by
        ext v
        constructor
        · rintro ⟨⟨k, i⟩, rfl⟩
          have hcases : ∀ (k : Fin (d + 1 + 1))
              (i : Fin (Module.finrank ℝ
                (spherePolynomialLevelSpan hn k.val))),
              spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p ⟨k, i⟩) ∈
                Set.range (fun z =>
                  spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn pcast z)) ∪
                Set.range (fun i => spherePolynomialL2 hn
                  (p (Fin.last (d + 1)) i)) := by
            intro k
            refine Fin.lastCases ?_ (fun k => ?_) k
            · intro i
              exact Or.inr ⟨i, rfl⟩
            · intro i
              exact Or.inl ⟨⟨k, i⟩, rfl⟩
          exact hcases k i
        · intro hv
          rcases hv with hv | hv
          · obtain ⟨⟨k, i⟩, hi⟩ := hv
            exact ⟨⟨k.castSucc, i⟩, hi⟩
          · obtain ⟨i, hi⟩ := hv
            exact ⟨⟨Fin.last (d + 1), i⟩, hi⟩
      rw [hrange, Submodule.span_union, hprev,
        hspan (Fin.last (d + 1))]
      simpa using spherePolynomialSpan_sup_levelSpan hn d

lemma spherePolynomialKernel_levelSumFamily {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    spherePolynomialKernel (spherePolynomialLevelSumFamily hn p) x y =
      ∑ k : Fin (d + 1), spherePolynomialKernel (p k) x y := by
  simp [spherePolynomialKernel, finiteFunctionKernel,
    spherePolynomialLevelSumFamily, Fintype.sum_sigma]

lemma exists_spherePolynomialLevelFamilies {n d : ℕ} (hn : 0 < n) :
    ∃ p : (k : Fin (d + 1)) →
        Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
          MvPolynomial (Fin n) ℝ,
      (∀ k i, (p k i).totalDegree ≤ k.val) ∧
        (∀ k, Orthonormal ℝ
          (fun i => spherePolynomialL2 hn (p k i))) ∧
        (∀ k, Submodule.span ℝ
          (Set.range (fun i => spherePolynomialL2 hn (p k i))) =
            spherePolynomialLevelSpan hn k.val) := by
  have hex : ∀ k : Fin (d + 1), ∃ p :
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ,
      (∀ i, (p i).totalDegree ≤ k.val) ∧
        Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)) ∧
        Submodule.span ℝ (Set.range
          (fun i => spherePolynomialL2 hn (p i))) =
            spherePolynomialLevelSpan hn k.val := by
    intro k
    have hV : spherePolynomialLevelSpan hn k.val ≤
        spherePolynomialSpan hn k.val := by
      cases hk : k.val with
      | zero =>
          simp [spherePolynomialLevelSpan]
      | succ r =>
          dsimp [spherePolynomialLevelSpan]
          exact inf_le_left
    exact exists_spherePolynomial_orthonormal_family_of_le hn k.val hV
  choose p hpdeg hp hspan using hex
  exact ⟨p, hpdeg, hp, hspan⟩

lemma exists_spherePolynomialKernel_level_fold {n d : ℕ} (hn : 0 < n) :
    ∃ p : (k : Fin (d + 1)) →
        Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
          MvPolynomial (Fin n) ℝ,
      (∀ k i, (p k i).totalDegree ≤ k.val) ∧
        (∀ k, Orthonormal ℝ
          (fun i => spherePolynomialL2 hn (p k i))) ∧
        (∀ k, Submodule.span ℝ
          (Set.range (fun i => spherePolynomialL2 hn (p k i))) =
            spherePolynomialLevelSpan hn k.val) ∧
        Orthonormal ℝ (fun z =>
          spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p z)) ∧
        Submodule.span ℝ (Set.range (fun z =>
          spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p z))) =
            spherePolynomialSpan hn d ∧
        ∀ x y, spherePolynomialKernel (spherePolynomialLevelSumFamily hn p) x y =
          ∑ k : Fin (d + 1), spherePolynomialKernel (p k) x y := by
  obtain ⟨p, hpdeg, hp, hspan⟩ := exists_spherePolynomialLevelFamilies hn
  refine ⟨p, hpdeg, hp, hspan, ?_, ?_, ?_⟩
  · exact spherePolynomialLevelSumFamily_orthonormal hn p hp hspan
  · exact spherePolynomialLevelSumFamily_span hn p hspan
  · intro x y
    exact spherePolynomialKernel_levelSumFamily hn p x y

lemma exists_spherePolynomialLevelZonals_of_families {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (hpdeg : ∀ k i, (p k i).totalDegree ≤ k.val)
    (hp : ∀ k, Orthonormal ℝ
      (fun i => spherePolynomialL2 hn (p k i)))
    (hspan : ∀ k, Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p k i))) =
        spherePolynomialLevelSpan hn k.val)
    {i j : Fin n} (hij : i ≠ j)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    ∃ q : (k : Fin (d + 1)) → Polynomial ℝ,
      (∀ k, (q k).degree = (k.val : WithBot ℕ)) ∧
        (∀ k x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
          spherePolynomialKernel (p k) x y = (q k).eval (x ⬝ᵥ y)) ∧
        (∀ k, ∫ x, ∫ y, spherePolynomialKernel (p k) x y * F x y
            ∂sphereLaw n ∂sphereLaw n =
          ∫ x, ∫ y, (q k).eval (x ⬝ᵥ y) * F x y
            ∂sphereLaw n ∂sphereLaw n) ∧
        (∀ g : Polynomial ℝ, g.degree ≤ (d : WithBot ℕ) →
          g ∈ Submodule.span ℝ (Set.range
            (fun k : Fin (d + 1) => q k))) := by
  classical
  have hqexact' : ∀ k : Fin (d + 1), ∀ q : Polynomial ℝ,
      q.degree ≤ (k.val : WithBot ℕ) →
        (∀ x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
          spherePolynomialKernel (p k) x y = q.eval (x ⬝ᵥ y)) →
        q.degree = (k.val : WithBot ℕ) := by
    intro k
    refine Fin.cases ?_ (fun r => ?_) k
    · intro q hqdeg hqpoint
      have hspan0 : Submodule.span ℝ (Set.range
          (fun a => spherePolynomialL2 hn (p 0 a))) =
            spherePolynomialSpan hn 0 := by
        simpa [spherePolynomialLevelSpan] using hspan 0
      apply spherePolynomialZeroZonal_degree_eq_zero hn (p 0) (hp 0)
        hspan0 (spherePolynomialSpan_zero_ne_bot hn)
      · simpa using hqdeg
      · exact hqpoint
    · intro q hqdeg hqpoint
      have hspan' : Submodule.span ℝ (Set.range
          (fun a => spherePolynomialL2 hn (p r.succ a))) =
            spherePolynomialLevelSpan hn (r.val + 1) := by
        simpa using hspan r.succ
      apply spherePolynomialLevelZonal_degree_eq_succ hn (p r.succ)
        (hp r.succ) hspan'
        (spherePolynomialLevelSpan_succ_ne_bot_of_fin_pair hn hij)
      · simpa using hqdeg
      · exact hqpoint
  have hpoint : ∀ k : Fin (d + 1), ∃ q : Polynomial ℝ,
      q.degree ≤ (k.val : WithBot ℕ) ∧
        (∀ x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
          spherePolynomialKernel (p k) x y = q.eval (x ⬝ᵥ y)) := by
    intro k
    have hK : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ x y,
        x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
          spherePolynomialKernel (p k) (Q *ᵥ x) (Q *ᵥ y) =
            spherePolynomialKernel (p k) x y := by
      intro Q hQ x y hx hy
      refine Fin.cases ?_ (fun k => ?_) k
      · have hpdeg0 : ∀ i, (p 0 i).totalDegree ≤ 0 := by
          simpa using hpdeg 0
        have hspan0 : Submodule.span ℝ (Set.range
            (fun i => spherePolynomialL2 hn (p 0 i))) =
              spherePolynomialSpan hn 0 := by
          simpa [spherePolynomialLevelSpan] using hspan 0
        exact spherePolynomialKernel_unit_invariant_of_basis
          hn 0 (p 0) hpdeg0 (hp 0) hspan0 Q hQ x y hx hy
      · have hpdeg' : ∀ i, (p k.succ i).totalDegree ≤ k.val + 1 := by
          simpa using hpdeg k.succ
        have hspan' : Submodule.span ℝ (Set.range
            (fun i => spherePolynomialL2 hn (p k.succ i))) =
              spherePolynomialLevelSpan hn (k.val + 1) := by
          simpa using hspan k.succ
        exact spherePolynomialKernel_level_invariant_of_basis
          hn k.val (p k.succ) hpdeg' (hp k.succ) hspan' Q hQ x y hx hy
    have hK' : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 → ∀ x y,
        x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
          spherePolynomialKernel (p k) (Q *ᵥ x) (Q *ᵥ y) =
            spherePolynomialKernel (p k) x y := by
      intro Q hQ x y hx hy
      exact hK Q hQ x y hx hy
    obtain ⟨q, hqdeg', hqpoint⟩ :=
      Gaussian.exists_zonal_polynomial hK' hij
        (spherePolynomialKernelSection (p k) i)
        (fun y => spherePolynomialKernel_section_eval (p k) i y)
    have hqdeg : q.degree ≤ (k.val : WithBot ℕ) := hqdeg'.trans
      (WithBot.coe_le_coe.mpr
      (totalDegree_spherePolynomialKernelSection_le (p k) k.val (hpdeg k) i))
    exact ⟨q, hqdeg, hqpoint⟩
  choose q hqdeg hqpoint using hpoint
  have hqexact : ∀ k, (q k).degree = (k.val : WithBot ℕ) := by
    intro k
    exact hqexact' k (q k) (hqdeg k) (hqpoint k)
  have hint : ∀ k, ∫ x, ∫ y, spherePolynomialKernel (p k) x y * F x y
        ∂sphereLaw n ∂sphereLaw n =
      ∫ x, ∫ y, (q k).eval (x ⬝ᵥ y) * F x y
        ∂sphereLaw n ∂sphereLaw n := by
    intro k
    apply integral_congr_ae
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with x hx
    apply integral_congr_ae
    filter_upwards [ae_dotProduct_self_sphereLaw hn] with y hy
    rw [hqpoint k x y hx hy]
  have hqspan : ∀ g : Polynomial ℝ, g.degree ≤ (d : WithBot ℕ) →
      g ∈ Submodule.span ℝ (Set.range
        (fun k : Fin (d + 1) => q k)) := by
    let q' : ℕ → Polynomial ℝ := fun m =>
      if hm : m ≤ d then q ⟨m, Nat.lt_succ_of_le hm⟩ else 0
    have hq'deg : ∀ m, m ≤ d →
        (q' m).degree = (m : WithBot ℕ) := by
      intro m hm
      simp [q', hm, hqexact ⟨m, Nat.lt_succ_of_le hm⟩]
    intro g hg
    have hmem := Gaussian.mem_span_of_degree_le q' hq'deg g hg
    have hq'fin : (fun k : Fin (d + 1) => q' k.val) = q := by
      funext k
      simp [q', Nat.le_of_lt_succ k.isLt]
    rw [hq'fin] at hmem
    exact hmem
  exact ⟨q, hqexact, hqpoint, hint, hqspan⟩

/-- Given orthonormal polynomial bases `p k` of the levels `k ≤ d`, every univariate polynomial
`g` of degree at most `d` satisfies `g(⟨x, y⟩) = ∑_k c_k K_{p k}(x, y)` on the sphere, for some
coefficients `c`. -/
lemma exists_spherePolynomialLevelKernel_polynomial_expansion {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (hpdeg : ∀ k i, (p k i).totalDegree ≤ k.val)
    (hp : ∀ k, Orthonormal ℝ
      (fun i => spherePolynomialL2 hn (p k i)))
    (hspan : ∀ k, Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p k i))) =
        spherePolynomialLevelSpan hn k.val)
    {i j : Fin n} (hij : i ≠ j)
    (g : Polynomial ℝ) (hg : g.degree ≤ (d : WithBot ℕ)) :
    ∃ c : Fin (d + 1) → ℝ,
      ∀ x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
        g.eval (x ⬝ᵥ y) =
          ∑ k : Fin (d + 1), c k * spherePolynomialKernel (p k) x y := by
  obtain ⟨q, _, hqpoint, _, hqspan⟩ :=
    exists_spherePolynomialLevelZonals_of_families
      hn p hpdeg hp hspan hij (fun _ _ => 0)
  have hgmem := hqspan g hg
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp hgmem
  refine ⟨c, ?_⟩
  intro x y hx hy
  have hpoly : g.eval (x ⬝ᵥ y) =
      ∑ k : Fin (d + 1), c k * (q k).eval (x ⬝ᵥ y) := by
    rw [← hc]
    change Polynomial.evalRingHom (x ⬝ᵥ y) (∑ k, c k • q k) =
      ∑ k, c k * (q k).eval (x ⬝ᵥ y)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change (c k • q k).eval (x ⬝ᵥ y) = _
    rw [Polynomial.eval_smul]
    rfl
  calc
    g.eval (x ⬝ᵥ y) =
        ∑ k : Fin (d + 1), c k * (q k).eval (x ⬝ᵥ y) := hpoly
    _ = ∑ k : Fin (d + 1), c k * spherePolynomialKernel (p k) x y := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hqpoint k x y hx hy]

lemma spherePolynomialKernel_quadratic_eq_sum_coefficients {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (sphereLaw n)) :
    (∫ x, ∫ y, f x * f y * spherePolynomialKernel p x y
        ∂sphereLaw n ∂sphereLaw n) =
      ∑ i, (∫ x, f x * MvPolynomial.eval x (p i) ∂sphereLaw n) ^ 2 := by
  let hφ : ∀ i, MemLp (fun x : Fin n → ℝ =>
      MvPolynomial.eval x (p i)) 2 (sphereLaw n) :=
    fun i => memLp_two_eval_sphereLaw hn (p i)
  have hterm : ∀ (x : Fin n → ℝ) (i : ι),
      Integrable (fun y : Fin n → ℝ =>
        f x * f y * (MvPolynomial.eval x (p i) *
          MvPolynomial.eval y (p i))) (sphereLaw n) := by
    intro x i
    have hmul : Integrable (fun y : Fin n → ℝ =>
        f y * MvPolynomial.eval y (p i)) (sphereLaw n) :=
      hf.integrable_mul (hφ i)
    have hscaled := hmul.const_mul
      (f x * MvPolynomial.eval x (p i))
    convert hscaled using 1
    funext y
    ring
  have hinner : ∀ x : Fin n → ℝ,
      (∫ y, f x * f y * spherePolynomialKernel p x y ∂sphereLaw n) =
        ∑ i, (f x * MvPolynomial.eval x (p i)) *
          (∫ y, f y * MvPolynomial.eval y (p i) ∂sphereLaw n) := by
    intro x
    calc
      (∫ y, f x * f y * spherePolynomialKernel p x y ∂sphereLaw n) =
          ∫ y, ∑ i, f x * f y *
            (MvPolynomial.eval x (p i) * MvPolynomial.eval y (p i))
              ∂sphereLaw n := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp [spherePolynomialKernel, finiteFunctionKernel]
        rw [Finset.mul_sum]
      _ = ∑ i, ∫ y, f x * f y *
            (MvPolynomial.eval x (p i) * MvPolynomial.eval y (p i))
              ∂sphereLaw n := by
        rw [integral_finsetSum]
        intro i hi
        exact hterm x i
      _ = ∑ i, (f x * MvPolynomial.eval x (p i)) *
            (∫ y, f y * MvPolynomial.eval y (p i) ∂sphereLaw n) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show (fun y : Fin n → ℝ =>
            f x * f y * (MvPolynomial.eval x (p i) *
              MvPolynomial.eval y (p i))) =
            (fun y => (f x * MvPolynomial.eval x (p i)) *
              (f y * MvPolynomial.eval y (p i))) by
              funext y
              ring]
        rw [integral_const_mul]
  calc
    (∫ x, ∫ y, f x * f y * spherePolynomialKernel p x y
        ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∑ i, (f x * MvPolynomial.eval x (p i)) *
          (∫ y, f y * MvPolynomial.eval y (p i) ∂sphereLaw n)
            ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hinner x
    _ = ∑ i, ∫ x, (f x * MvPolynomial.eval x (p i)) *
          (∫ y, f y * MvPolynomial.eval y (p i) ∂sphereLaw n)
            ∂sphereLaw n := by
      apply integral_finsetSum
      intro i hi
      have hmul : Integrable (fun x : Fin n → ℝ =>
          f x * MvPolynomial.eval x (p i)) (sphereLaw n) :=
        hf.integrable_mul (hφ i)
      exact hmul.mul_const _
    _ = ∑ i, (∫ x, f x * MvPolynomial.eval x (p i) ∂sphereLaw n) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_mul_const]
      ring

lemma finiteOrthonormal_starProjection_norm_sq_eq_sum_inner_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → E) (hu : Orthonormal ℝ u)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hspan : Submodule.span ℝ (Set.range u) = V) (v : E) :
    ‖V.starProjection v‖ ^ 2 =
      ∑ i, (inner ℝ v (u i)) ^ 2 := by
  let w : E := ∑ i, (inner ℝ v (u i)) • u i
  have hinnerw : ∀ j, inner ℝ w (u j) = inner ℝ v (u j) := by
    intro j
    rw [show inner ℝ w (u j) = inner ℝ (u j) w by
      rw [real_inner_comm]]
    rw [inner_sum]
    calc
      (∑ i, inner ℝ (u j) ((inner ℝ v (u i)) • u i)) =
          ∑ i, (inner ℝ v (u i)) * inner ℝ (u j) (u i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [real_inner_smul_right]
      _ = ∑ i, (inner ℝ v (u i)) * (if j = i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(orthonormal_iff_ite.mp hu) j i]
      _ = inner ℝ v (u j) := by simp
  have hgen : ∀ j, inner ℝ (v - w) (u j) = 0 := by
    intro j
    rw [inner_sub_left, hinnerw, sub_self]
  have hwV : w ∈ V := by
    rw [← hspan]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvo : ∀ z ∈ V, inner ℝ (v - w) z = 0 := by
    intro z hz
    rw [← hspan] at hz
    refine Submodule.span_induction (p := fun z _ => inner ℝ (v - w) z = 0)
      ?_ ?_ ?_ ?_ hz
    · intro z hz'
      obtain ⟨j, rfl⟩ := hz'
      exact hgen j
    · simp
    · intro x y hx hy hzx hzy
      rw [inner_add_right, hzx, hzy, add_zero]
    · intro a x hx hzx
      rw [real_inner_smul_right, hzx, mul_zero]
  have hproj : V.starProjection v = w :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hwV hvo
  rw [hproj]
  rw [show ‖w‖ ^ 2 = inner ℝ w w by
    exact (real_inner_self_eq_norm_sq w).symm]
  rw [real_inner_comm, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_right, hinnerw]
  ring

lemma spherePolynomialKernel_quadratic_eq_starProjection_norm_sq {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial (Fin n) ℝ)
    (hp : Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)))
    (V : Submodule ℝ (Lp ℝ 2 (sphereLaw n))) [FiniteDimensional ℝ V]
    (hspan : Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p i))) = V)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (sphereLaw n)) :
    (∫ x, ∫ y, f x * f y * spherePolynomialKernel p x y
        ∂sphereLaw n ∂sphereLaw n) =
      ‖V.starProjection (hf.toLp f)‖ ^ 2 := by
  rw [spherePolynomialKernel_quadratic_eq_sum_coefficients hn p f hf]
  have hcoeff : ∀ i,
      (∫ x, f x * MvPolynomial.eval x (p i) ∂sphereLaw n) =
        inner ℝ (hf.toLp f) (spherePolynomialL2 hn (p i)) := by
    intro i
    exact integral_mul_eq_l2Inner hf (memLp_two_eval_sphereLaw hn (p i))
  rw [show (∑ i, (∫ x, f x * MvPolynomial.eval x (p i) ∂sphereLaw n) ^ 2) =
      ∑ i, (inner ℝ (hf.toLp f) (spherePolynomialL2 hn (p i))) ^ 2 by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff i]]
  exact (finiteOrthonormal_starProjection_norm_sq_eq_sum_inner_sq
    (fun i => spherePolynomialL2 hn (p i)) hp V hspan (hf.toLp f)).symm

lemma spherePolynomialLevelSpan_finiteDimensional {n : ℕ} (hn : 0 < n) (r : ℕ) :
    FiniteDimensional ℝ (spherePolynomialLevelSpan hn r) := by
  have hle : spherePolynomialLevelSpan hn r ≤ spherePolynomialSpan hn r := by
    cases r with
    | zero => rfl
    | succ r => exact inf_le_left
  have hfdSpan : FiniteDimensional ℝ (spherePolynomialSpan hn r) :=
    spherePolynomialSpan_finiteDimensional hn r
  exact Submodule.finiteDimensional_of_le hle

attribute [instance] spherePolynomialLevelSpan_finiteDimensional

instance spherePolynomialLevelSpan_hasOrthogonalProjection {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (spherePolynomialLevelSpan hn r).HasOrthogonalProjection := by
  let hcomplete : CompleteSpace (spherePolynomialLevelSpan hn r) :=
    FiniteDimensional.complete ℝ (spherePolynomialLevelSpan hn r)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace
    (spherePolynomialLevelSpan hn r)

/-- For `n ≥ 2` (two distinct coordinates `i ≠ j`), each level `r` contains a unit vector `v`
whose projection onto every other level vanishes, and there is a unit vector `x` and a polynomial
`q` of degree `r` with `q(⟨x, ·⟩)` in level `r`. The proof takes `v` to be the normalized zonal
polynomial `q(⟨x, ·⟩)`; the statement does not record that relation. -/

lemma exists_spherePolynomialLevel_zonalSection_unit_pure {n r : ℕ} (hn : 0 < n)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ q : Polynomial ℝ, ∃ x : Fin n → ℝ,
      x ⬝ᵥ x = 1 ∧
      q.degree = (r : WithBot ℕ) ∧
      ∃ v : Lp ℝ 2 (sphereLaw n),
        ‖v‖ = 1 ∧
        v ∈ spherePolynomialLevelSpan hn r ∧
        ∀ s : ℕ, (spherePolynomialLevelSpan hn s).starProjection v =
          if s = r then v else 0 := by
  obtain ⟨q, x, hx, hq, hv, hvne⟩ :=
    exists_spherePolynomialLevel_zonalSection_ne_zero hn hij
  let v : Lp ℝ 2 (sphereLaw n) :=
    spherePolynomialL2 hn (spherePolynomialZonalSection q x)
  let vn : Lp ℝ 2 (sphereLaw n) := (‖v‖ : ℝ)⁻¹ • v
  have hv_eq : v = spherePolynomialL2 hn
      (spherePolynomialZonalSection q x) := rfl
  have hvne' : v ≠ 0 := by
    rw [hv_eq]
    exact hvne
  have hvnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne'
  have hvn_norm : ‖vn‖ = 1 := by
    dsimp [vn]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (ne_of_gt hvnormpos)
  have hvn_mem : vn ∈ spherePolynomialLevelSpan hn r := by
    dsimp [vn]
    exact Submodule.smul_mem _ _ hv
  have hvn_proj : ∀ s : ℕ, (spherePolynomialLevelSpan hn s).starProjection vn =
      if s = r then vn else 0 := by
    intro s
    by_cases hsr : s = r
    · have hvn_mem_s : vn ∈ spherePolynomialLevelSpan hn s := by
        simpa [hsr] using hvn_mem
      simpa [hsr] using (Submodule.starProjection_eq_self_iff.mpr hvn_mem_s)
    · have hproj : (spherePolynomialLevelSpan hn s).starProjection vn = 0 := by
        rcases lt_or_gt_of_ne hsr with hsrlt | hrslt
        · have hrpos : 0 < r :=
            lt_of_le_of_lt (Nat.zero_le s) hsrlt
          have hvorth : v ∈ (spherePolynomialSpan hn (r - 1)).orthogonal := by
            obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
            rw [ht] at hv ⊢
            exact hv.2
          have hle := spherePolynomialLevelSpan_le_span_of_lt hn hsrlt
          have hvorth_s : v ∈
              (spherePolynomialLevelSpan hn s).orthogonal :=
            Submodule.orthogonal_le hle hvorth
          apply (Submodule.starProjection_apply_eq_zero_iff
            (spherePolynomialLevelSpan hn s)).2
          dsimp [vn]
          exact Submodule.smul_mem _ _ hvorth_s
        · have hspos : 0 < s :=
            lt_of_le_of_lt (Nat.zero_le r) hrslt
          have hvspan : v ∈ spherePolynomialSpan hn (s - 1) :=
            (spherePolynomialLevelSpan_le_span_of_lt hn hrslt) hv
          apply (Submodule.starProjection_apply_eq_zero_iff
            (spherePolynomialLevelSpan hn s)).2
          apply (Submodule.mem_orthogonal (spherePolynomialLevelSpan hn s) vn).2
          intro u hu
          have huorth : u ∈ (spherePolynomialSpan hn (s - 1)).orthogonal := by
            obtain ⟨t, ht⟩ :=
              Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hspos)
            rw [ht] at hu ⊢
            exact hu.2
          have hzero : inner ℝ u v = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal (spherePolynomialSpan hn (s - 1)) u).mp
              huorth _ hvspan
          dsimp [vn]
          rw [real_inner_smul_right, hzero, mul_zero]
      simpa [hsr] using hproj
  exact ⟨q, x, hx, hq, vn, hvn_norm, hvn_mem, hvn_proj⟩

/-- The axis form of `exists_spherePolynomialLevel_zonalSection_unit_pure`: the normalized zonal
polynomial `q(x_i) / ‖q(x_i)‖` is a unit vector of level `r` with no component in other levels. -/

lemma exists_spherePolynomialLevel_zonalSection_unit_fixed_axis_pure
    {n r : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    ∃ q : Polynomial ℝ, ∃ v : Lp ℝ 2 (sphereLaw n),
      q.degree = (r : WithBot ℕ) ∧
      v = (‖spherePolynomialL2 hn
        (spherePolynomialZonalSection q (Pi.single i 1))‖ : ℝ)⁻¹ •
        spherePolynomialL2 hn (spherePolynomialZonalSection q (Pi.single i 1)) ∧
      ‖v‖ = 1 ∧
      v ∈ spherePolynomialLevelSpan hn r ∧
      ∀ s : ℕ, (spherePolynomialLevelSpan hn s).starProjection v =
        if s = r then v else 0 := by
  let e : Fin n → ℝ := Pi.single i 1
  obtain ⟨q, hq, hvne, hv⟩ :=
    exists_spherePolynomialLevel_zonalSection_fixed_axis_ne_zero hn hij
  let v : Lp ℝ 2 (sphereLaw n) :=
    spherePolynomialL2 hn (spherePolynomialZonalSection q e)
  let vn : Lp ℝ 2 (sphereLaw n) := (‖v‖ : ℝ)⁻¹ • v
  have hv_eq : v = spherePolynomialL2 hn
      (spherePolynomialZonalSection q e) := rfl
  have hvne' : v ≠ 0 := by
    rw [hv_eq]
    simpa [e] using hvne
  have hvnormpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne'
  have hvn_norm : ‖vn‖ = 1 := by
    dsimp [vn]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (ne_of_gt hvnormpos)
  have hvn_mem : vn ∈ spherePolynomialLevelSpan hn r := by
    dsimp [vn]
    exact Submodule.smul_mem _ _ hv
  have hvn_proj : ∀ s : ℕ, (spherePolynomialLevelSpan hn s).starProjection vn =
      if s = r then vn else 0 := by
    intro s
    by_cases hsr : s = r
    · have hvn_mem_s : vn ∈ spherePolynomialLevelSpan hn s := by
        simpa [hsr] using hvn_mem
      simpa [hsr] using (Submodule.starProjection_eq_self_iff.mpr hvn_mem_s)
    · have hproj : (spherePolynomialLevelSpan hn s).starProjection vn = 0 := by
        rcases lt_or_gt_of_ne hsr with hsrlt | hrslt
        · have hrpos : 0 < r :=
            lt_of_le_of_lt (Nat.zero_le s) hsrlt
          have hvorth : v ∈ (spherePolynomialSpan hn (r - 1)).orthogonal := by
            obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
            rw [ht] at hv ⊢
            exact hv.2
          have hle := spherePolynomialLevelSpan_le_span_of_lt hn hsrlt
          have hvorth_s : v ∈
              (spherePolynomialLevelSpan hn s).orthogonal :=
            Submodule.orthogonal_le hle hvorth
          apply (Submodule.starProjection_apply_eq_zero_iff
            (spherePolynomialLevelSpan hn s)).2
          dsimp [vn]
          exact Submodule.smul_mem _ _ hvorth_s
        · have hspos : 0 < s :=
            lt_of_le_of_lt (Nat.zero_le r) hrslt
          have hvspan : v ∈ spherePolynomialSpan hn (s - 1) :=
            (spherePolynomialLevelSpan_le_span_of_lt hn hrslt) hv
          apply (Submodule.starProjection_apply_eq_zero_iff
            (spherePolynomialLevelSpan hn s)).2
          apply (Submodule.mem_orthogonal (spherePolynomialLevelSpan hn s) vn).2
          intro u hu
          have huorth : u ∈ (spherePolynomialSpan hn (s - 1)).orthogonal := by
            obtain ⟨t, ht⟩ :=
              Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hspos)
            rw [ht] at hu ⊢
            exact hu.2
          have hzero : inner ℝ u v = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal (spherePolynomialSpan hn (s - 1)) u).mp
              huorth _ hvspan
          dsimp [vn]
          rw [real_inner_smul_right, hzero, mul_zero]
      simpa [hsr] using hproj
  have hvn_eq : vn = (‖spherePolynomialL2 hn
      (spherePolynomialZonalSection q (Pi.single i 1))‖ : ℝ)⁻¹ •
      spherePolynomialL2 hn (spherePolynomialZonalSection q (Pi.single i 1)) := by
    rfl
  exact ⟨q, vn, hq, hvn_eq, hvn_norm, hvn_mem, hvn_proj⟩

lemma spherePolynomialZonalSection_sum_l2 {n d : ℕ} (hn : 0 < n)
    (e : Fin n → ℝ)
    (q : Fin (d + 1) → Polynomial ℝ)
    (b : Fin (d + 1) → ℝ) :
    spherePolynomialL2 hn
        (spherePolynomialZonalSection (∑ r, b r • q r) e) =
      ∑ r, b r • spherePolynomialL2 hn
        (spherePolynomialZonalSection (q r) e) := by
  let L := spherePolynomialL2Linear hn
  calc
    spherePolynomialL2 hn
        (spherePolynomialZonalSection (∑ r, b r • q r) e) =
        L (spherePolynomialZonalSection (∑ r, b r • q r) e) := rfl
    _ = L (∑ r, b r • spherePolynomialZonalSection (q r) e) := by
      change spherePolynomialL2 hn
          (spherePolynomialZonalSection (∑ r, b r • q r) e) =
        spherePolynomialL2 hn
          (∑ r, b r • spherePolynomialZonalSection (q r) e)
      unfold spherePolynomialL2
      apply (MemLp.toLp_eq_toLp_iff _ _).2
      filter_upwards [] with y
      rw [spherePolynomialZonalSection_eval]
      rw [Polynomial.eval_finsetSum Finset.univ]
      simp only [MvPolynomial.eval_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Polynomial.eval_smul]
      simp [smul_eq_mul, spherePolynomialZonalSection_eval]
    _ = ∑ r, b r • spherePolynomialL2 hn
        (spherePolynomialZonalSection (q r) e) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [map_smul]
      rfl

/-- For an `L²` function `f` on the sphere there is a polynomial `h` of degree at most `d` such that
the zonal function `g(x) = h(x_i)` has the same projection norm as `f` on each level `s ≤ d`. -/

lemma exists_spherePolynomialLevel_oneVariable_projection_match
    {n d : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∃ h : Polynomial ℝ, ∃ g : Lp ℝ 2 (sphereLaw n),
      g = spherePolynomialL2 hn
        (spherePolynomialZonalSection h (Pi.single i 1)) ∧
      h.degree ≤ (d : WithBot ℕ) ∧
      ∀ s : Fin (d + 1),
        ‖(spherePolynomialLevelSpan hn s.val).starProjection g‖ =
          ‖(spherePolynomialLevelSpan hn s.val).starProjection (hf.toLp f)‖ := by
  classical
  let e : Fin n → ℝ := Pi.single i 1
  have hfamily : ∀ r : Fin (d + 1), ∃ q : Polynomial ℝ,
      ∃ v : Lp ℝ 2 (sphereLaw n),
        q.degree = (r.val : WithBot ℕ) ∧
        v = (‖spherePolynomialL2 hn
          (spherePolynomialZonalSection q (Pi.single i 1))‖ : ℝ)⁻¹ •
          spherePolynomialL2 hn
            (spherePolynomialZonalSection q (Pi.single i 1)) ∧
        ‖v‖ = 1 ∧
        v ∈ spherePolynomialLevelSpan hn r.val ∧
        ∀ s : ℕ, (spherePolynomialLevelSpan hn s).starProjection v =
          if s = r.val then v else 0 := by
    intro r
    simpa using
      (exists_spherePolynomialLevel_zonalSection_unit_fixed_axis_pure
        (r := r.val) hn hij)
  choose q v hq hveq hvnorm hvmem hvproj using hfamily
  let a : Fin (d + 1) → ℝ := fun s =>
    ‖(spherePolynomialLevelSpan hn s.val).starProjection (hf.toLp f)‖
  let b : Fin (d + 1) → ℝ := fun r =>
    a r * (‖spherePolynomialL2 hn
      (spherePolynomialZonalSection (q r) e)‖ : ℝ)⁻¹
  let h : Polynomial ℝ := ∑ r, b r • q r
  let g : Lp ℝ 2 (sphereLaw n) := ∑ r, a r • v r
  have hdeg : h.degree ≤ (d : WithBot ℕ) := by
    dsimp [h]
    apply le_trans (Polynomial.degree_sum_le Finset.univ _)
    apply Finset.sup_le
    intro r hr
    calc
      (b r • q r).degree ≤ (q r).degree :=
        Polynomial.degree_smul_le _ _
      _ = (r.val : WithBot ℕ) := hq r
      _ ≤ (d : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ r.isLt)
  have hL2sum : spherePolynomialL2 hn
      (spherePolynomialZonalSection h e) =
      ∑ r, b r • spherePolynomialL2 hn
        (spherePolynomialZonalSection (q r) e) := by
    dsimp [h]
    exact spherePolynomialZonalSection_sum_l2 hn e q b
  have hg_eq : g = spherePolynomialL2 hn
      (spherePolynomialZonalSection h e) := by
    calc
      g = ∑ r, a r •
          ((‖spherePolynomialL2 hn
            (spherePolynomialZonalSection (q r) e)‖ : ℝ)⁻¹ •
            spherePolynomialL2 hn (spherePolynomialZonalSection (q r) e)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hveq r]
      _ = ∑ r, b r • spherePolynomialL2 hn
          (spherePolynomialZonalSection (q r) e) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [b, smul_smul, mul_comm]
      _ = spherePolynomialL2 hn (spherePolynomialZonalSection h e) :=
        hL2sum.symm
  have hproj : ∀ s : Fin (d + 1),
      (spherePolynomialLevelSpan hn s.val).starProjection g = a s • v s := by
    intro s
    dsimp [g]
    simp only [map_sum, map_smul]
    calc
      (∑ r, a r • (spherePolynomialLevelSpan hn s.val).starProjection (v r)) =
          a s • (spherePolynomialLevelSpan hn s.val).starProjection (v s) := by
            apply Fintype.sum_eq_single s
            intro r hrs
            rw [hvproj r s.val]
            have hrs' : s.val ≠ r.val := by
              intro hval
              exact hrs (Fin.ext hval.symm)
            simp [hrs']
      _ = a s • v s := by
        rw [hvproj s s.val]
        simp
  refine ⟨h, g, hg_eq, hdeg, ?_⟩
  intro s
  rw [hproj s, norm_smul, hvnorm s]
  have ha : 0 ≤ a s := norm_nonneg _
  simp [a]

/-- The level-matched zonal section has no more `L²` mass than the original source.  Parseval
on the complete degree-`d` level family turns both norms into the same finite projection sum,
and Bessel controls that sum for the source. -/
lemma exists_spherePolynomialLevel_oneVariable_projection_match_norm_le
    {n d : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∃ h : Polynomial ℝ, ∃ g : Lp ℝ 2 (sphereLaw n),
      g = spherePolynomialL2 hn
        (spherePolynomialZonalSection h (Pi.single i 1)) ∧
      h.degree ≤ (d : WithBot ℕ) ∧
      (∀ s : Fin (d + 1),
        ‖(spherePolynomialLevelSpan hn s.val).starProjection g‖ =
          ‖(spherePolynomialLevelSpan hn s.val).starProjection (hf.toLp f)‖) ∧
      ‖g‖ ≤ ‖hf.toLp f‖ := by
  classical
  obtain ⟨h, g, hg, hdeg, hproj⟩ :=
    exists_spherePolynomialLevel_oneVariable_projection_match hn hij f hf
  obtain ⟨p, hpdeg, hp, hspan⟩ :=
    exists_spherePolynomialLevelFamilies (n := n) (d := d) hn
  let w : (Σ k : Fin (d + 1),
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val))) →
      Lp ℝ 2 (sphereLaw n) := fun z =>
    spherePolynomialL2 hn (spherePolynomialLevelSumFamily hn p z)
  have hw : Orthonormal ℝ w := by
    exact spherePolynomialLevelSumFamily_orthonormal hn p hp hspan
  have hwspan : Submodule.span ℝ (Set.range w) =
      spherePolynomialSpan hn d := by
    exact spherePolynomialLevelSumFamily_span hn p hspan
  have hgmem : g ∈ spherePolynomialSpan hn d := by
    rw [hg]
    apply Submodule.subset_span
    exact ⟨spherePolynomialZonalSection h (Pi.single i 1),
      totalDegree_spherePolynomialZonalSection_le h hdeg (Pi.single i 1), rfl⟩
  let hfdSpan : FiniteDimensional ℝ (spherePolynomialSpan hn d) :=
    spherePolynomialSpan_finiteDimensional hn d
  let hcomplete : CompleteSpace (spherePolynomialSpan hn d) :=
    FiniteDimensional.complete ℝ (spherePolynomialSpan hn d)
  let hprojection : (spherePolynomialSpan hn d).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (spherePolynomialSpan hn d)
  have hgself : (spherePolynomialSpan hn d).starProjection g = g :=
    Submodule.starProjection_eq_self_iff.mpr hgmem
  have hgnormsq : ‖g‖ ^ 2 = ∑ z, (inner ℝ g (w z)) ^ 2 := by
    calc
      ‖g‖ ^ 2 = ‖(spherePolynomialSpan hn d).starProjection g‖ ^ 2 := by
        rw [hgself]
      _ = ∑ z, (inner ℝ g (w z)) ^ 2 :=
        finiteOrthonormal_starProjection_norm_sq_eq_sum_inner_sq
          w hw (spherePolynomialSpan hn d) hwspan g
  have hsumg :
      (∑ z, (inner ℝ g (w z)) ^ 2) =
        ∑ s : Fin (d + 1),
          ‖(spherePolynomialLevelSpan hn s.val).starProjection g‖ ^ 2 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro s hs
    exact (finiteOrthonormal_starProjection_norm_sq_eq_sum_inner_sq
      (fun a => spherePolynomialL2 hn (p s a)) (hp s)
      (spherePolynomialLevelSpan hn s.val) (hspan s) g).symm
  have hsumsrc :
      (∑ s : Fin (d + 1),
          ‖(spherePolynomialLevelSpan hn s.val).starProjection (hf.toLp f)‖ ^ 2) ≤
        ‖hf.toLp f‖ ^ 2 := by
    calc
      (∑ s : Fin (d + 1),
          ‖(spherePolynomialLevelSpan hn s.val).starProjection (hf.toLp f)‖ ^ 2) =
          ∑ s : Fin (d + 1), ∑ a,
            (inner ℝ (hf.toLp f) (spherePolynomialL2 hn (p s a))) ^ 2 := by
              apply Finset.sum_congr rfl
              intro s hs
              exact finiteOrthonormal_starProjection_norm_sq_eq_sum_inner_sq
                (fun a => spherePolynomialL2 hn (p s a)) (hp s)
                (spherePolynomialLevelSpan hn s.val) (hspan s) (hf.toLp f)
      _ = ∑ z, (inner ℝ (hf.toLp f) (w z)) ^ 2 := by
            rw [Fintype.sum_sigma]
            rfl
      _ = ∑ z, ‖inner ℝ (w z) (hf.toLp f)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
      _ ≤ ‖hf.toLp f‖ ^ 2 := hw.sum_inner_products_le (hf.toLp f)
  have hsq : ‖g‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := by
    rw [hgnormsq, hsumg]
    calc
      (∑ s : Fin (d + 1),
          ‖(spherePolynomialLevelSpan hn s.val).starProjection g‖ ^ 2) =
          ∑ s : Fin (d + 1),
            ‖(spherePolynomialLevelSpan hn s.val).starProjection (hf.toLp f)‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro s hs
              rw [hproj s]
      _ ≤ ‖hf.toLp f‖ ^ 2 := hsumsrc
  refine ⟨h, g, hg, hdeg, hproj, ?_⟩
  exact (sq_le_sq₀ (norm_nonneg g) (norm_nonneg (hf.toLp f))).mp hsq

/-- With orthonormal polynomial bases `p k` of the levels `k ≤ d`, a polynomial `g` of degree at
most `d` expands as `g(⟨x, y⟩) = ∑_k c_k K_{p k}(x, y)` on the sphere, and then
`∫∫ f(x) f(y) g(⟨x, y⟩) = ∑_k c_k ‖P_k f‖²` for every `L²` function `f`. -/
lemma exists_spherePolynomialLevel_quadratic_identity {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (hpdeg : ∀ k i, (p k i).totalDegree ≤ k.val)
    (hp : ∀ k, Orthonormal ℝ
      (fun i => spherePolynomialL2 hn (p k i)))
    (hspan : ∀ k, Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p k i))) =
        spherePolynomialLevelSpan hn k.val)
    {i j : Fin n} (hij : i ≠ j)
    (g : Polynomial ℝ) (hg : g.degree ≤ (d : WithBot ℕ))
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (sphereLaw n)) :
    ∃ c : Fin (d + 1) → ℝ,
      (∀ x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
        g.eval (x ⬝ᵥ y) =
          ∑ k : Fin (d + 1), c k * spherePolynomialKernel (p k) x y) ∧
      (∫ x, ∫ y, f x * f y * g.eval (x ⬝ᵥ y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∑ k : Fin (d + 1), c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection (hf.toLp f)‖ ^ 2 := by
  obtain ⟨c, hpoint⟩ :=
    exists_spherePolynomialLevelKernel_polynomial_expansion
      hn p hpdeg hp hspan hij g hg
  let hφ : ∀ k : Fin (d + 1),
      ∀ i : Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)),
      MemLp (fun x : Fin n → ℝ => MvPolynomial.eval x (p k i)) 2
        (sphereLaw n) :=
    fun k i => memLp_two_eval_sphereLaw hn (p k i)
  have hterm : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ)
      (i : Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val))),
      Integrable (fun y : Fin n → ℝ =>
        f x * f y * (MvPolynomial.eval x (p k i) *
          MvPolynomial.eval y (p k i))) (sphereLaw n) := by
    intro k x i
    have hmul : Integrable (fun y : Fin n → ℝ =>
        f y * MvPolynomial.eval y (p k i)) (sphereLaw n) :=
      hf.integrable_mul (hφ k i)
    have hscaled := hmul.const_mul
      (f x * MvPolynomial.eval x (p k i))
    convert hscaled using 1
    funext y
    ring
  have hKterm : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ),
      Integrable (fun y : Fin n → ℝ =>
        f x * f y * spherePolynomialKernel (p k) x y) (sphereLaw n) := by
    intro k x
    have heq : (fun y : Fin n → ℝ =>
        f x * f y * spherePolynomialKernel (p k) x y) =
        (fun y => ∑ i, f x * f y *
          (MvPolynomial.eval x (p k i) * MvPolynomial.eval y (p k i))) := by
      funext y
      simp [spherePolynomialKernel, finiteFunctionKernel]
      rw [Finset.mul_sum]
    rw [heq]
    apply integrable_finsetSum
    intro i hi
    exact hterm k x i
  have hinner : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ),
      (∫ y, f x * f y * spherePolynomialKernel (p k) x y
        ∂sphereLaw n) =
        ∑ i, (f x * MvPolynomial.eval x (p k i)) *
          (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n) := by
    intro k x
    calc
      (∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n) =
          ∫ y, ∑ i, f x * f y *
            (MvPolynomial.eval x (p k i) * MvPolynomial.eval y (p k i))
              ∂sphereLaw n := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp [spherePolynomialKernel, finiteFunctionKernel]
        rw [Finset.mul_sum]
      _ = ∑ i, ∫ y, f x * f y *
            (MvPolynomial.eval x (p k i) * MvPolynomial.eval y (p k i))
              ∂sphereLaw n := by
        exact integral_finsetSum Finset.univ (fun i hi => hterm k x i)
      _ = ∑ i, (f x * MvPolynomial.eval x (p k i)) *
            (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show (fun y : Fin n → ℝ =>
            f x * f y * (MvPolynomial.eval x (p k i) *
              MvPolynomial.eval y (p k i))) =
            (fun y => (f x * MvPolynomial.eval x (p k i)) *
              (f y * MvPolynomial.eval y (p k i))) by
              funext y
              ring]
        rw [integral_const_mul]
  have hinner_integrable : ∀ k : Fin (d + 1),
      Integrable (fun x : Fin n → ℝ =>
        ∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n) (sphereLaw n) := by
    intro k
    have hs : Integrable (fun x : Fin n → ℝ =>
        ∑ i, (f x * MvPolynomial.eval x (p k i)) *
          (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n))
        (sphereLaw n) := by
      apply integrable_finsetSum
      intro i hi
      have hmul : Integrable (fun x : Fin n → ℝ =>
          f x * MvPolynomial.eval x (p k i)) (sphereLaw n) :=
        hf.integrable_mul (hφ k i)
      exact hmul.mul_const _
    rw [show (fun x : Fin n → ℝ =>
        ∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n) =
        (fun x => ∑ i, (f x * MvPolynomial.eval x (p k i)) *
          (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n)) by
          funext x
          exact hinner k x]
    exact hs
  have hscaled : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ),
      Integrable (fun y : Fin n → ℝ =>
        f x * f y * (c k * spherePolynomialKernel (p k) x y))
        (sphereLaw n) := by
    intro k x
    have hs := (hKterm k x).const_mul (c k)
    convert hs using 1
    funext y
    ring
  have hinner_scaled : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ),
      (∫ y, f x * f y * (c k * spherePolynomialKernel (p k) x y)
          ∂sphereLaw n) =
        c k * (∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n) := by
    intro k x
    rw [show (fun y : Fin n → ℝ =>
        f x * f y * (c k * spherePolynomialKernel (p k) x y)) =
        (fun y => c k * (f x * f y * spherePolynomialKernel (p k) x y)) by
          funext y
          ring]
    rw [integral_const_mul]
  have houterterm : ∀ k : Fin (d + 1),
      Integrable (fun x : Fin n → ℝ =>
        c k * (∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n)) (sphereLaw n) := by
    intro k
    exact (hinner_integrable k).const_mul _
  have hquad : ∀ k : Fin (d + 1),
      (∫ x, ∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n ∂sphereLaw n) =
        ‖(spherePolynomialLevelSpan hn k.val).starProjection (hf.toLp f)‖ ^ 2 := by
    intro k
    exact spherePolynomialKernel_quadratic_eq_starProjection_norm_sq
      hn (p k) (hp k) (spherePolynomialLevelSpan hn k.val) (hspan k) f hf
  refine ⟨c, hpoint, ?_⟩
  calc
    (∫ x, ∫ y, f x * f y * g.eval (x ⬝ᵥ y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∫ y, f x * f y *
          (∑ k, c k * spherePolynomialKernel (p k) x y)
            ∂sphereLaw n ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [ae_dotProduct_self_sphereLaw hn] with x hx
      apply integral_congr_ae
      filter_upwards [ae_dotProduct_self_sphereLaw hn] with y hy
      rw [hpoint x y hx hy]
    _ = ∫ x, ∑ k, c k *
          (∫ y, f x * f y * spherePolynomialKernel (p k) x y
            ∂sphereLaw n) ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [] with x
      calc
        (∫ y, f x * f y *
            (∑ k, c k * spherePolynomialKernel (p k) x y)
              ∂sphereLaw n) =
            ∫ y, ∑ k, f x * f y *
              (c k * spherePolynomialKernel (p k) x y)
                ∂sphereLaw n := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [Finset.mul_sum]
        _ = ∑ k, ∫ y, f x * f y *
              (c k * spherePolynomialKernel (p k) x y)
                ∂sphereLaw n := by
          exact integral_finsetSum Finset.univ (fun k hk => hscaled k x)
        _ = ∑ k, c k *
              (∫ y, f x * f y * spherePolynomialKernel (p k) x y
                ∂sphereLaw n) := by
          exact Finset.sum_congr rfl (fun k hk => hinner_scaled k x)
    _ = ∑ k, ∫ x, c k *
          (∫ y, f x * f y * spherePolynomialKernel (p k) x y
            ∂sphereLaw n) ∂sphereLaw n := by
      exact integral_finsetSum Finset.univ (fun k hk => houterterm k)
    _ = ∑ k, c k *
          (∫ x, ∫ y, f x * f y * spherePolynomialKernel (p k) x y
            ∂sphereLaw n ∂sphereLaw n) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_const_mul]
    _ = ∑ k, c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection (hf.toLp f)‖ ^ 2 := by
      exact Finset.sum_congr rfl (fun k hk => by rw [hquad k])

/-- If `g(⟨x, y⟩) = ∑_k c_k K_{p k}(x, y)` on the sphere, then
`∫∫ f(x) f(y) g(⟨x, y⟩) = ∑_k c_k ‖P_k f‖²` for every `L²` function `f`. -/

lemma spherePolynomialLevel_quadratic_form_of_kernel_expansion {n d : ℕ} (hn : 0 < n)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (hp : ∀ k, Orthonormal ℝ
      (fun i => spherePolynomialL2 hn (p k i)))
    (hspan : ∀ k, Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p k i))) =
        spherePolynomialLevelSpan hn k.val)
    (c : Fin (d + 1) → ℝ) (g : Polynomial ℝ)
    (hpoint : ∀ x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 →
      g.eval (x ⬝ᵥ y) =
        ∑ k : Fin (d + 1), c k * spherePolynomialKernel (p k) x y)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (sphereLaw n)) :
    (∫ x, ∫ y, f x * f y * g.eval (x ⬝ᵥ y)
      ∂sphereLaw n ∂sphereLaw n) =
      ∑ k : Fin (d + 1), c k *
        ‖(spherePolynomialLevelSpan hn k.val).starProjection (hf.toLp f)‖ ^ 2 := by
  let hφ : ∀ k : Fin (d + 1),
      ∀ i : Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)),
      MemLp (fun x : Fin n → ℝ => MvPolynomial.eval x (p k i)) 2
        (sphereLaw n) :=
    fun k i => memLp_two_eval_sphereLaw hn (p k i)
  have hterm : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ)
      (i : Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val))),
      Integrable (fun y : Fin n → ℝ =>
        f x * f y * (MvPolynomial.eval x (p k i) *
          MvPolynomial.eval y (p k i))) (sphereLaw n) := by
    intro k x i
    have hmul : Integrable (fun y : Fin n → ℝ =>
        f y * MvPolynomial.eval y (p k i)) (sphereLaw n) :=
      hf.integrable_mul (hφ k i)
    have hscaled := hmul.const_mul
      (f x * MvPolynomial.eval x (p k i))
    convert hscaled using 1
    funext y
    ring
  have hKterm : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ),
      Integrable (fun y : Fin n → ℝ =>
        f x * f y * spherePolynomialKernel (p k) x y) (sphereLaw n) := by
    intro k x
    have heq : (fun y : Fin n → ℝ =>
        f x * f y * spherePolynomialKernel (p k) x y) =
        (fun y => ∑ i, f x * f y *
          (MvPolynomial.eval x (p k i) * MvPolynomial.eval y (p k i))) := by
      funext y
      simp [spherePolynomialKernel, finiteFunctionKernel]
      rw [Finset.mul_sum]
    rw [heq]
    apply integrable_finsetSum
    intro i hi
    exact hterm k x i
  have hinner_integrable : ∀ k : Fin (d + 1),
      Integrable (fun x : Fin n → ℝ =>
        ∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n) (sphereLaw n) := by
    intro k
    have hs : Integrable (fun x : Fin n → ℝ =>
        ∑ i, (f x * MvPolynomial.eval x (p k i)) *
          (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n))
        (sphereLaw n) := by
      apply integrable_finsetSum
      intro i hi
      have hmul : Integrable (fun x : Fin n → ℝ =>
          f x * MvPolynomial.eval x (p k i)) (sphereLaw n) :=
        hf.integrable_mul (hφ k i)
      exact hmul.mul_const _
    rw [show (fun x : Fin n → ℝ =>
        ∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n) =
        (fun x => ∑ i, (f x * MvPolynomial.eval x (p k i)) *
          (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n)) by
          funext x
          have hinner : ∀ x : Fin n → ℝ,
              (∫ y, f x * f y * spherePolynomialKernel (p k) x y
                ∂sphereLaw n) =
              ∑ i, (f x * MvPolynomial.eval x (p k i)) *
                (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n) := by
            intro x
            calc
              (∫ y, f x * f y * spherePolynomialKernel (p k) x y
                  ∂sphereLaw n) =
                  ∫ y, ∑ i, f x * f y *
                    (MvPolynomial.eval x (p k i) * MvPolynomial.eval y (p k i))
                      ∂sphereLaw n := by
                apply integral_congr_ae
                filter_upwards [] with y
                simp [spherePolynomialKernel, finiteFunctionKernel]
                rw [Finset.mul_sum]
              _ = ∑ i, ∫ y, f x * f y *
                    (MvPolynomial.eval x (p k i) * MvPolynomial.eval y (p k i))
                      ∂sphereLaw n := by
                exact integral_finsetSum Finset.univ (fun i hi => hterm k x i)
              _ = ∑ i, (f x * MvPolynomial.eval x (p k i)) *
                    (∫ y, f y * MvPolynomial.eval y (p k i) ∂sphereLaw n) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [show (fun y : Fin n → ℝ =>
                    f x * f y * (MvPolynomial.eval x (p k i) *
                      MvPolynomial.eval y (p k i))) =
                  (fun y => (f x * MvPolynomial.eval x (p k i)) *
                    (f y * MvPolynomial.eval y (p k i))) by
                    funext y
                    ring]
                rw [integral_const_mul]
          exact hinner x]
    exact hs
  have hscaled : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ),
      Integrable (fun y : Fin n → ℝ =>
        f x * f y * (c k * spherePolynomialKernel (p k) x y))
        (sphereLaw n) := by
    intro k x
    have hs := (hKterm k x).const_mul (c k)
    convert hs using 1
    funext y
    ring
  have hinner_scaled : ∀ (k : Fin (d + 1)) (x : Fin n → ℝ),
      (∫ y, f x * f y * (c k * spherePolynomialKernel (p k) x y)
          ∂sphereLaw n) =
        c k * (∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n) := by
    intro k x
    rw [show (fun y : Fin n → ℝ =>
        f x * f y * (c k * spherePolynomialKernel (p k) x y)) =
        (fun y => c k * (f x * f y * spherePolynomialKernel (p k) x y)) by
          funext y
          ring]
    rw [integral_const_mul]
  have houterterm : ∀ k : Fin (d + 1),
      Integrable (fun x : Fin n → ℝ =>
        c k * (∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n)) (sphereLaw n) := by
    intro k
    exact (hinner_integrable k).const_mul _
  have hquad : ∀ k : Fin (d + 1),
      (∫ x, ∫ y, f x * f y * spherePolynomialKernel (p k) x y
          ∂sphereLaw n ∂sphereLaw n) =
        ‖(spherePolynomialLevelSpan hn k.val).starProjection (hf.toLp f)‖ ^ 2 := by
    intro k
    exact spherePolynomialKernel_quadratic_eq_starProjection_norm_sq
      hn (p k) (hp k) (spherePolynomialLevelSpan hn k.val) (hspan k) f hf
  calc
    (∫ x, ∫ y, f x * f y * g.eval (x ⬝ᵥ y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∫ y, f x * f y *
          (∑ k, c k * spherePolynomialKernel (p k) x y)
            ∂sphereLaw n ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [ae_dotProduct_self_sphereLaw hn] with x hx
      apply integral_congr_ae
      filter_upwards [ae_dotProduct_self_sphereLaw hn] with y hy
      rw [hpoint x y hx hy]
    _ = ∫ x, ∑ k, c k *
          (∫ y, f x * f y * spherePolynomialKernel (p k) x y
            ∂sphereLaw n) ∂sphereLaw n := by
      apply integral_congr_ae
      filter_upwards [] with x
      calc
        (∫ y, f x * f y *
            (∑ k, c k * spherePolynomialKernel (p k) x y)
              ∂sphereLaw n) =
            ∫ y, ∑ k, f x * f y *
              (c k * spherePolynomialKernel (p k) x y)
                ∂sphereLaw n := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [Finset.mul_sum]
        _ = ∑ k, ∫ y, f x * f y *
              (c k * spherePolynomialKernel (p k) x y)
                ∂sphereLaw n := by
          exact integral_finsetSum Finset.univ (fun k hk => hscaled k x)
        _ = ∑ k, c k *
              (∫ y, f x * f y * spherePolynomialKernel (p k) x y
                ∂sphereLaw n) := by
          exact Finset.sum_congr rfl (fun k hk => hinner_scaled k x)
    _ = ∑ k, ∫ x, c k *
          (∫ y, f x * f y * spherePolynomialKernel (p k) x y
            ∂sphereLaw n) ∂sphereLaw n := by
      exact integral_finsetSum Finset.univ (fun k hk => houterterm k)
    _ = ∑ k, c k *
          (∫ x, ∫ y, f x * f y * spherePolynomialKernel (p k) x y
            ∂sphereLaw n ∂sphereLaw n) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_const_mul]
    _ = ∑ k, c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection (hf.toLp f)‖ ^ 2 := by
      exact Finset.sum_congr rfl (fun k hk => by rw [hquad k])

/-- The spectral part of Lemma 6.2: an `L²` function `f` on the sphere can be replaced by a zonal
polynomial `u(x) = h(x_i)`, `deg h ≤ d`, with `‖u‖ ≤ ‖f‖` and the same quadratic form
`∫∫ u(x) u(y) q(⟨x, y⟩) = ∫∫ f(x) f(y) q(⟨x, y⟩)` for a polynomial `q` of degree at most `d`. -/

lemma exists_spherePolynomialLevel_oneVariable_quadratic_form_match
    {n d : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j)
    (p : (k : Fin (d + 1)) →
      Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn k.val)) →
        MvPolynomial (Fin n) ℝ)
    (hpdeg : ∀ k i, (p k i).totalDegree ≤ k.val)
    (hp : ∀ k, Orthonormal ℝ
      (fun i => spherePolynomialL2 hn (p k i)))
    (hspan : ∀ k, Submodule.span ℝ (Set.range
      (fun i => spherePolynomialL2 hn (p k i))) =
        spherePolynomialLevelSpan hn k.val)
    (q : Polynomial ℝ) (hq : q.degree ≤ (d : WithBot ℕ))
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∃ h : Polynomial ℝ, ∃ u : Lp ℝ 2 (sphereLaw n),
      u = spherePolynomialL2 hn
        (spherePolynomialZonalSection h (Pi.single i 1)) ∧
      h.degree ≤ (d : WithBot ℕ) ∧
      ‖u‖ ≤ ‖hf.toLp f‖ ∧
      (∫ x, ∫ y, f x * f y * q.eval (x ⬝ᵥ y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∫ y, (u x) * (u y) * q.eval (x ⬝ᵥ y)
          ∂sphereLaw n ∂sphereLaw n := by
  obtain ⟨h, u, hu, hdeg, hproj, hunorm⟩ :=
    exists_spherePolynomialLevel_oneVariable_projection_match_norm_le hn hij f hf
  obtain ⟨c, hpoint, hfquad⟩ :=
    exists_spherePolynomialLevel_quadratic_identity
      hn p hpdeg hp hspan hij q hq f hf
  let huLp : MemLp (fun x : Fin n → ℝ => u x) 2 (sphereLaw n) := Lp.memLp u
  have hu_toLp : huLp.toLp (fun x : Fin n → ℝ => u x) = u := by
    apply Lp.ext
    exact huLp.coeFn_toLp
  have huquad :
      (∫ x, ∫ y, (u x) * (u y) * q.eval (x ⬝ᵥ y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∑ k : Fin (d + 1), c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection
            (huLp.toLp (fun x : Fin n → ℝ => u x))‖ ^ 2 := by
    exact spherePolynomialLevel_quadratic_form_of_kernel_expansion
      hn p hp hspan c q hpoint (fun x : Fin n → ℝ => u x) huLp
  have hsum :
      (∑ k : Fin (d + 1), c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection
            (huLp.toLp (fun x : Fin n → ℝ => u x))‖ ^ 2) =
        ∑ k : Fin (d + 1), c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection
            (hf.toLp f)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hu_toLp, hproj k]
  refine ⟨h, u, hu, hdeg, hunorm, ?_⟩
  calc
    (∫ x, ∫ y, f x * f y * q.eval (x ⬝ᵥ y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∑ k : Fin (d + 1), c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection
            (hf.toLp f)‖ ^ 2 := hfquad
    _ = ∑ k : Fin (d + 1), c k *
          ‖(spherePolynomialLevelSpan hn k.val).starProjection
            (huLp.toLp (fun x : Fin n → ℝ => u x))‖ ^ 2 := hsum.symm
    _ = ∫ x, ∫ y, (u x) * (u y) * q.eval (x ⬝ᵥ y)
          ∂sphereLaw n ∂sphereLaw n := huquad.symm

/-- Splitting the finite kernel over a disjoint sum of index types. -/
lemma spherePolynomialKernel_sum_family {n : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → MvPolynomial (Fin n) ℝ) (q : κ → MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    spherePolynomialKernel (Sum.elim p q) x y =
      spherePolynomialKernel p x y + spherePolynomialKernel q x y := by
  simp [spherePolynomialKernel, finiteFunctionKernel]

/-- Concatenating orthogonal polynomial families gives an orthonormal family spanning their sup. -/
lemma spherePolynomialKernel_union_orthonormal_span {n : ℕ} (hn : 0 < n)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {W V T : Submodule ℝ (Lp ℝ 2 (sphereLaw n))}
    {p : ι → MvPolynomial (Fin n) ℝ}
    {q : κ → MvPolynomial (Fin n) ℝ}
    (hp : Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)))
    (hq : Orthonormal ℝ (fun i => spherePolynomialL2 hn (q i)))
    (hcross : ∀ i j, inner ℝ (spherePolynomialL2 hn (p i))
        (spherePolynomialL2 hn (q j)) = 0)
    (hspanp : Submodule.span ℝ
        (Set.range (fun i => spherePolynomialL2 hn (p i))) = W)
    (hspanq : Submodule.span ℝ
        (Set.range (fun j => spherePolynomialL2 hn (q j))) = V)
    (hsup : W ⊔ V = T) :
    Orthonormal ℝ (fun z : Sum ι κ =>
        spherePolynomialL2 hn ((Sum.elim p q) z)) ∧
      Submodule.span ℝ (Set.range (fun z : Sum ι κ =>
        spherePolynomialL2 hn ((Sum.elim p q) z))) = T := by
  constructor
  · constructor
    · intro z
      cases z with
      | inl i => exact hp.norm_eq_one i
      | inr j => exact hq.norm_eq_one j
    · intro z z' hne
      cases z with
      | inl i =>
        cases z' with
        | inl i' =>
          exact hp.inner_eq_zero (by
            intro heq
            apply hne
            cases heq
            rfl)
        | inr j =>
          exact hcross i j
      | inr j =>
        cases z' with
        | inl i =>
          rw [real_inner_comm]
          exact hcross i j
        | inr j' =>
          exact hq.inner_eq_zero (by
            intro heq
            apply hne
            cases heq
            rfl)
  · have hrange :
        Set.range (fun z : Sum ι κ =>
          spherePolynomialL2 hn ((Sum.elim p q) z)) =
          Set.range (fun i => spherePolynomialL2 hn (p i)) ∪
            Set.range (fun j => spherePolynomialL2 hn (q j)) := by
      ext v
      constructor
      · rintro ⟨z, rfl⟩
        cases z with
        | inl i => exact Or.inl ⟨i, rfl⟩
        | inr j => exact Or.inr ⟨j, rfl⟩
      · intro hv
        cases hv with
        | inl hpv =>
            obtain ⟨i, hi⟩ := hpv
            exact ⟨Sum.inl i, hi⟩
        | inr hqv =>
            obtain ⟨j, hj⟩ := hqv
            exact ⟨Sum.inr j, hj⟩
    rw [hrange, Submodule.span_union, hspanp, hspanq, hsup]

/-- The adjacent-level decomposition: there are orthonormal polynomial bases `p` of `V_r`
(degree `≤ r`) and `q` of level `r + 1` (degree `≤ r + 1`) that are mutually orthogonal, whose
concatenation is an orthonormal basis of `V_{r+1}`, and whose concatenated kernel is
`K_p + K_q`. -/
lemma exists_spherePolynomialKernel_level_decomposition {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∃ p : Fin (Module.finrank ℝ (spherePolynomialSpan hn r)) →
        MvPolynomial (Fin n) ℝ,
      ∃ q : Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn (r + 1))) →
        MvPolynomial (Fin n) ℝ,
      (∀ i, (p i).totalDegree ≤ r) ∧
        (∀ j, (q j).totalDegree ≤ r + 1) ∧
        Orthonormal ℝ (fun i => spherePolynomialL2 hn (p i)) ∧
        Orthonormal ℝ (fun j => spherePolynomialL2 hn (q j)) ∧
        Submodule.span ℝ (Set.range (fun i => spherePolynomialL2 hn (p i))) =
          spherePolynomialSpan hn r ∧
        Submodule.span ℝ (Set.range (fun j => spherePolynomialL2 hn (q j))) =
          spherePolynomialLevelSpan hn (r + 1) ∧
        (∀ i j, inner ℝ (spherePolynomialL2 hn (p i))
          (spherePolynomialL2 hn (q j)) = 0) ∧
        Orthonormal ℝ (fun z : Sum
          (Fin (Module.finrank ℝ (spherePolynomialSpan hn r)))
          (Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn (r + 1)))) =>
          spherePolynomialL2 hn ((Sum.elim p q) z)) ∧
        Submodule.span ℝ (Set.range (fun z : Sum
          (Fin (Module.finrank ℝ (spherePolynomialSpan hn r)))
          (Fin (Module.finrank ℝ (spherePolynomialLevelSpan hn (r + 1)))) =>
          spherePolynomialL2 hn ((Sum.elim p q) z))) =
            spherePolynomialSpan hn (r + 1) ∧
        (∀ x y, spherePolynomialKernel (Sum.elim p q) x y =
          spherePolynomialKernel p x y + spherePolynomialKernel q x y) := by
  have hSle : spherePolynomialLevelSpan hn (r + 1) ≤
      spherePolynomialSpan hn (r + 1) := by
    dsimp [spherePolynomialLevelSpan]
    exact inf_le_left
  obtain ⟨p, hpdeg, hp, hspanp⟩ :=
    exists_spherePolynomial_orthonormal_family_of_le hn r (le_refl _)
  obtain ⟨q, hqdeg, hq, hspanq⟩ :=
    exists_spherePolynomial_orthonormal_family_of_le hn (r + 1) hSle
  have hcross : ∀ i j, inner ℝ (spherePolynomialL2 hn (p i))
      (spherePolynomialL2 hn (q j)) = 0 := by
    intro i j
    have hpi : spherePolynomialL2 hn (p i) ∈ spherePolynomialSpan hn r := by
      rw [← hspanp]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hqj : spherePolynomialL2 hn (q j) ∈
        spherePolynomialLevelSpan hn (r + 1) := by
      rw [← hspanq]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hqorth : spherePolynomialL2 hn (q j) ∈
        (spherePolynomialSpan hn r).orthogonal := by
      rw [show spherePolynomialLevelSpan hn (r + 1) =
          spherePolynomialSpan hn (r + 1) ⊓
            (spherePolynomialSpan hn r).orthogonal by
          rfl] at hqj
      exact hqj.2
    exact (Submodule.mem_orthogonal (spherePolynomialSpan hn r)
      (spherePolynomialL2 hn (q j))).mp hqorth _ hpi
  have hunion := spherePolynomialKernel_union_orthonormal_span
    (hn := hn) hp hq hcross hspanp hspanq
      (spherePolynomialSpan_sup_levelSpan hn r)
  refine ⟨p, q, hpdeg, hqdeg, hp, hq, hspanp, hspanq, hcross,
    hunion.1, hunion.2, ?_⟩
  intro x y
  exact spherePolynomialKernel_sum_family p q x y

end

end UniqueGames.EldanMoshkovitz
