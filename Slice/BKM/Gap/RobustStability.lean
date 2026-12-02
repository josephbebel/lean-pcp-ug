import Slice.BKM.Gap.FKNStability

/-!
# Theorem C: robust stability, from Theorem B and the multislice FKN theorem

This module proves Theorem C (Section 8) of the notes *The BKM Balanced Multislice: Exact
Extremizers, a Constant Spectral Gap, and Robust Stability*.  The main steps are:

* `avg_triangleIncidence_eq_three_mul_avg` — the double count `E_C[B h] = 3 E_x[h]`.
* `lowSpace` / `lowProjection` — the orthogonal decomposition of a set indicator against
  `1 ⊕ L₁`, with `B` constant on that space (`triangleIncidence_eq_of_mem_lowSpace`).
* `engine_inequality` — Theorem B's spectral gap `c` on `(1 ⊕ L₁)^⊥`, combined with
  `triangleIdentity` (`B*B = 6(T + I/2)`), yields `c‖f_{>1}‖² ≤ ⟨f, T f⟩ - μ(3μ-1)/2`.
* `robustStability` — combining that with Filmus's multislice FKN theorem
  (`Slice.FKN.fkn_multislice`, specialized in `fkn_multislice_bkm_indicator`) and the dictator
  identification `fkn_boolean_dictator_to_bkm_dictator`.

Theorem C uses the constant spectral gap `walkOp_ge_of_perp_degreeOne` (Theorem B, in
`Slice.BKM.Gap.MainTheorem`). The gap controls the high-degree mass, and the FKN estimate
converts that control into approximation by a dictator.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators InnerProductSpace

/-- **Double counting for a general weight**: `Σ_C Σ_{x∈C} h(x) = Σ_x h(x) · |{C : x ∈ C}|`. -/
lemma sum_triangleIncidence_eq_sum_incident (n : ℕ) (h : MultiSlice n → ℝ) :
    ∑ C : Triangle n, triangleIncidence n h C =
      ∑ x : MultiSlice n,
        h x * ((Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card : ℝ) := by
  classical
  calc
    ∑ C : Triangle n, triangleIncidence n h C =
        ∑ C : Triangle n, ∑ x : MultiSlice n, if x ∈ C.1 then h x else 0 := by
      refine Finset.sum_congr rfl ?_
      intro C _
      rw [triangleIncidence, Finset.sum_ite_mem]
      simp
    _ = ∑ x : MultiSlice n, ∑ C : Triangle n, if x ∈ C.1 then h x else 0 :=
      Finset.sum_comm
    _ = ∑ x : MultiSlice n,
          h x * ((Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      simp [Finset.sum_ite, mul_comm]

/-- **The triangle-incidence average is three times the vertex average.** -/
theorem avg_triangleIncidence_eq_three_mul_avg (n : ℕ) (hn : 1 ≤ n)
    (h : MultiSlice n → ℝ) :
    Probability.avg (fun C : Triangle n => triangleIncidence n h C) = 3 * Probability.avg h := by
  classical
  let x₀ : MultiSlice n := balancedWord n hn
  let t : ℕ := (Finset.univ.filter (fun C : Triangle n => x₀ ∈ C.1)).card
  have hinc (x : MultiSlice n) :
      (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card = t :=
    (incident_card_eq n x₀ x).symm
  have hsum :
      ∑ C : Triangle n, triangleIncidence n h C = (∑ x : MultiSlice n, h x) * (t : ℝ) := by
    rw [sum_triangleIncidence_eq_sum_incident]
    simp_rw [hinc]
    rw [← Finset.sum_mul]
  have hAll := triangle_card_mul_three_eq_vertex_card_mul_incident n t hinc
  have hAll' :
      (Fintype.card (Triangle n) : ℝ) * 3 =
        (Fintype.card (MultiSlice n) : ℝ) * (t : ℝ) := by
    exact_mod_cast hAll
  have hVpos : 0 < Fintype.card (MultiSlice n) := by
    rw [← Finset.card_univ]
    exact Finset.card_pos.mpr ⟨x₀, Finset.mem_univ _⟩
  have hTpos : 0 < Fintype.card (Triangle n) := triangle_card_pos n hn
  have hV : (Fintype.card (MultiSlice n) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hVpos)
  have hT : (Fintype.card (Triangle n) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hTpos)
  unfold Probability.avg
  rw [hsum]
  field_simp
  linear_combination -(∑ x, h x) * hAll'


/-! ## The low space `1 ⊕ L₁` and its orthogonal projection -/

/-- The constant function `1` on `MultiSlice n`. -/
def oneFun (n : ℕ) : MultiSlice n → ℝ := fun _ => 1

/-- **The low space** `1 ⊕ L₁`: constants together with the degree-one space. -/
def lowSpace (n : ℕ) : Submodule ℝ (MultiSlice n → ℝ) :=
  Submodule.span ℝ {oneFun n} ⊔ degreeOneSpace n

lemma const_mem_lowSpace (n : ℕ) (a : ℝ) :
    (fun _ => a) ∈ lowSpace n := by
  refine Submodule.mem_sup_left ?_
  refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
  funext x
  simp [oneFun]

lemma degreeOneSpace_le_lowSpace (n : ℕ) : degreeOneSpace n ≤ lowSpace n :=
  le_sup_right

/-- Every element of the low space splits as a constant plus a degree-one function. -/
lemma exists_split_of_mem_lowSpace {n : ℕ} {h : MultiSlice n → ℝ} (hh : h ∈ lowSpace n) :
    ∃ (a : ℝ) (L : MultiSlice n → ℝ), L ∈ degreeOneSpace n ∧ h = fun x => a + L x := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hh
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨a, z, hz, ?_⟩
  funext x
  have : y x + z x = h x := congrFun hyz x
  have hyx : y x = a := by
    have := congrFun ha x
    simpa [oneFun] using this.symm
  rw [← this, hyx]

/-- **`B` is constant on the low space.**  `B(a·1 + L) ≡ 3a`. -/
lemma triangleIncidence_eq_of_mem_lowSpace {n : ℕ} {h : MultiSlice n → ℝ}
    (hh : h ∈ lowSpace n) : ∃ β : ℝ, ∀ C : Triangle n, triangleIncidence n h C = β := by
  obtain ⟨a, L, hL, rfl⟩ := exists_split_of_mem_lowSpace hh
  refine ⟨3 * a, ?_⟩
  intro C
  have hLzero : triangleIncidence n L C = 0 :=
    degreeOneSpace_subset_kernel_triangleIncidence n hL C
  unfold triangleIncidence at hLzero ⊢
  rw [Finset.sum_add_distrib, hLzero, Finset.sum_const, C.2.1]
  simp

/-- The low space as a submodule of the Euclidean function space on `MultiSlice n`. -/
def lowSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (MultiSlice n)) where
  carrier := {f | (WithLp.ofLp f : MultiSlice n → ℝ) ∈ lowSpace n}
  zero_mem' := by
    change (fun _ => (0 : ℝ)) ∈ lowSpace n
    exact (lowSpace n).zero_mem
  add_mem' := by
    intro f g hf hg
    exact (lowSpace n).add_mem hf hg
  smul_mem' := by
    intro r f hf
    exact (lowSpace n).smul_mem r hf

/-- **Orthogonal projection onto `1 ⊕ L₁`.** -/
def lowProjection (n : ℕ) (F : MultiSlice n → ℝ) : MultiSlice n → ℝ :=
  WithLp.ofLp ((lowSubspace n).starProjection (WithLp.toLp 2 F))

lemma lowProjection_mem_lowSpace (n : ℕ) (F : MultiSlice n → ℝ) :
    lowProjection n F ∈ lowSpace n :=
  (lowSubspace n).starProjection_apply_mem (WithLp.toLp 2 F)

/-- The projection residual is orthogonal to every element of the low space. -/
lemma innerProd_sub_lowProjection_eq_zero (n : ℕ) (F v : MultiSlice n → ℝ)
    (hv : v ∈ lowSpace n) :
    innerProd n (fun x => F x - lowProjection n F x) v = 0 := by
  classical
  set S := lowSubspace n with hS
  set x : EuclideanSpace ℝ (MultiSlice n) := WithLp.toLp 2 F with hx
  have hvS : (WithLp.toLp 2 v : EuclideanSpace ℝ (MultiSlice n)) ∈ S := hv
  have hortho : ⟪(x - S.starProjection x), (WithLp.toLp 2 v)⟫_ℝ = 0 :=
    S.starProjection_inner_eq_zero x _ hvS
  have hsum : (∑ y : MultiSlice n, (F y - lowProjection n F y) * v y) = 0 := by
    rw [← hortho]
    simp [PiLp.inner_apply, RCLike.inner_apply, lowProjection, hx, hS, mul_comm]
  unfold innerProd Probability.avg
  rw [hsum]
  simp

/-! ## Transporting the low space to Filmus's multislice -/

/-- A single centered BKM coordinate indicator is an affine degree-one function on
Filmus's multislice `Slice.FKN.Multislice`. -/
lemma isDegreeOne_coordIndicator_transport (n : ℕ) (i : Fin (6 * n)) (b : Fin 3) :
    Slice.FKN.IsDegreeOne
      (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
        coordIndicator n i b ((bkmToFkn n).symm u)) := by
  classical
  refine ⟨-(1 / 3), fun j a => if j = i ∧ a = b then 1 else 0, ?_⟩
  funext u
  have hcoord : ((bkmToFkn n).symm u).1 = u.1 := rfl
  have hsum :
      (∑ j : Fin (6 * n), ∑ a : Fin 3,
        (if j = i ∧ a = b then (1 : ℝ) else 0) * Slice.FKN.coordIndicator j a u) =
        Slice.FKN.coordIndicator i b u := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        simp [hab]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    · intro j _ hji
      refine Finset.sum_eq_zero ?_
      intro a _
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  simp [coordIndicator, Slice.FKN.coordIndicator, hcoord]
  ring

/-- Every element of the low space transports to an affine degree-one function on
Filmus's multislice `Slice.FKN.Multislice`. -/
lemma isDegreeOne_transport_of_mem_lowSpace {n : ℕ} {h : MultiSlice n → ℝ}
    (hh : h ∈ lowSpace n) :
    Slice.FKN.IsDegreeOne
      (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
        h ((bkmToFkn n).symm u)) := by
  classical
  obtain ⟨a, L, hL, rfl⟩ := exists_split_of_mem_lowSpace hh
  have hL' :
      Slice.FKN.IsDegreeOne
        (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
          L ((bkmToFkn n).symm u)) := by
    refine Submodule.span_induction
      (p := fun f _ => Slice.FKN.IsDegreeOne
        (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
          f ((bkmToFkn n).symm u))) ?_ ?_ ?_ ?_ hL
    · rintro f ⟨q, rfl⟩
      exact isDegreeOne_coordIndicator_transport n q.1 q.2
    · exact Slice.FKN.isPolyDegreeOne_const 0
    · intro f g _ _ hf hg
      exact Slice.FKN.IsPolyDegreeOne.add hf hg
    · intro r f _ hf
      exact Slice.FKN.IsPolyDegreeOne.smul r hf
  exact Slice.FKN.IsPolyDegreeOne.add (Slice.FKN.isPolyDegreeOne_const a) hL'

/-! ## The engine inequality -/

lemma oneFun_mem_lowSpace (n : ℕ) : oneFun n ∈ lowSpace n :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

/-- `⟨1_A, 1_A⟩ = μ(A)`. -/
lemma innerProd_indicatorFn_self (n : ℕ) (A : Finset (MultiSlice n)) :
    innerProd n (indicatorFn n A) (indicatorFn n A) = measure n A := by
  classical
  unfold innerProd measure Probability.avg
  congr 1
  calc
    (∑ x : MultiSlice n, indicatorFn n A x * indicatorFn n A x) =
        ∑ x : MultiSlice n, if x ∈ A then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hxa : x ∈ A <;> simp [indicatorFn, hxa]
    _ = (A.card : ℝ) := by
      rw [Finset.sum_boole]
      simp

/-- The projection residual has zero mean. -/
lemma avg_sub_lowProjection_eq_zero (n : ℕ) (F : MultiSlice n → ℝ) :
    Probability.avg (fun x => F x - lowProjection n F x) = 0 := by
  have h := innerProd_sub_lowProjection_eq_zero n F (oneFun n) (oneFun_mem_lowSpace n)
  unfold innerProd at h
  simpa [oneFun] using h

/-- The FKN degree-one residual of the transported indicator is at most the BKM low-space
residual energy. -/
lemma degreeOneResidualSq_le_innerProd_residual (n : ℕ) (A : Finset (MultiSlice n)) :
    Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n) (bkmIndicatorOnFkn n A) ≤
      innerProd n (fun x => indicatorFn n A x - lowProjection n (indicatorFn n A) x)
        (fun x => indicatorFn n A x - lowProjection n (indicatorFn n A) x) := by
  classical
  set f : MultiSlice n → ℝ := indicatorFn n A with hf
  set ell : MultiSlice n → ℝ := lowProjection n f with hell
  have hdeg :
      Slice.FKN.IsDegreeOne
        (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
          ell ((bkmToFkn n).symm u)) :=
    isDegreeOne_transport_of_mem_lowSpace (lowProjection_mem_lowSpace n f)
  have hle :=
    Slice.FKN.degreeOneResidualSq_le (6 * n) 3 (balancedWeights n)
      (bkmIndicatorOnFkn n A) _ hdeg
  refine hle.trans_eq ?_
  have htrans :
      Probability.avg (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
          (bkmIndicatorOnFkn n A u - ell ((bkmToFkn n).symm u)) ^ 2) =
        Probability.avg (fun x : MultiSlice n => (f x - ell x) ^ 2) := by
    have := Probability.avg_equiv (bkmToFkn n)
      (fun u : Slice.FKN.Multislice (6 * n) 3 (balancedWeights n) =>
        (bkmIndicatorOnFkn n A u - ell ((bkmToFkn n).symm u)) ^ 2)
    rw [← this]
    apply congrArg Probability.avg
    funext x
    rw [bkmIndicatorOnFkn_comp, hf, Equiv.symm_apply_apply]
  rw [htrans]
  unfold innerProd
  apply congrArg Probability.avg
  funext x
  ring

/-- Averages are additive. -/
lemma avg_add' {α : Type*} [Fintype α] (f g : α → ℝ) :
    Probability.avg (fun x => f x + g x) = Probability.avg f + Probability.avg g := by
  unfold Probability.avg
  rw [Finset.sum_add_distrib, add_div]

/-- Averages commute with scalar multiplication. -/
lemma avg_const_mul' {α : Type*} [Fintype α] (r : ℝ) (f : α → ℝ) :
    Probability.avg (fun x => r * f x) = r * Probability.avg f := by
  unfold Probability.avg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The average of a constant over a nonempty finite type is that constant. -/
lemma avg_const' {α : Type*} [Fintype α] [Nonempty α] (r : ℝ) :
    Probability.avg (fun _ : α => r) = r := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The engine inequality.**

Given the Theorem-B spectral gap `c ≥ 0` on `(1 ⊕ L₁)^⊥`, the FKN degree-one residual energy of
a set indicator, times `c`, is at most its triangle energy minus the exact degree-`≤1`
contribution `μ(3μ-1)/2`.  The proof applies `triangleIdentity` (`B*B = 6(T + I/2)`) to both
`1_A` and its low-space residual, together with `B(1 ⊕ L₁) ≡ 3μ`. -/
theorem engine_inequality (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hc : 0 ≤ c)
    (hB : ∀ h : MultiSlice n → ℝ, Probability.avg h = 0 →
      (∀ v ∈ degreeOneSpace n, innerProd n h v = 0) →
      innerProd n h (walkOp n h) ≥ (-(1 / 2) + c) * innerProd n h h)
    (A : Finset (MultiSlice n)) :
    c * Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n)
        (bkmIndicatorOnFkn n A)
      ≤ innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A))
          - measure n A * (3 * measure n A - 1) / 2 := by
  classical
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hne : Nonempty (Triangle n) := by
    have := triangle_card_pos n hn1
    exact Fintype.card_pos_iff.mp this
  set f : MultiSlice n → ℝ := indicatorFn n A with hf
  set ell : MultiSlice n → ℝ := lowProjection n f with hell
  set g : MultiSlice n → ℝ := fun x => f x - ell x with hg
  have hg0 : Probability.avg g = 0 := avg_sub_lowProjection_eq_zero n f
  have hgperp : ∀ v ∈ degreeOneSpace n, innerProd n g v = 0 := fun v hv =>
    innerProd_sub_lowProjection_eq_zero n f v (degreeOneSpace_le_lowSpace n hv)
  have hBg := hB g hg0 hgperp
  have hTg := triangleIdentity n hn1 g
  have hgE : c * innerProd n g g ≤
      (1 / 6) * Probability.avg (fun C : Triangle n => (triangleIncidence n g C) ^ 2) := by
    rw [← hTg]; linarith
  obtain ⟨β, hβ⟩ := triangleIncidence_eq_of_mem_lowSpace (lowProjection_mem_lowSpace n f)
  have hsplit : ∀ C : Triangle n,
      triangleIncidence n f C = β + triangleIncidence n g C := by
    intro C
    have : triangleIncidence n g C = triangleIncidence n f C - triangleIncidence n ell C := by
      unfold triangleIncidence
      rw [← Finset.sum_sub_distrib]
    rw [this, hβ C]
    ring
  have havgBg : Probability.avg (fun C : Triangle n => triangleIncidence n g C) = 0 := by
    rw [avg_triangleIncidence_eq_three_mul_avg n hn1 g, hg0]; ring
  have havgf : Probability.avg f = measure n A := by
    rw [hf]
    unfold Probability.avg measure indicatorFn
    congr 1
    rw [Finset.sum_boole]
    simp
  have havgBf : Probability.avg (fun C : Triangle n => triangleIncidence n f C) = 3 * measure n A := by
    rw [avg_triangleIncidence_eq_three_mul_avg n hn1 f, havgf]
  have hβval : β = 3 * measure n A := by
    have : Probability.avg (fun C : Triangle n => triangleIncidence n f C) =
        β + Probability.avg (fun C : Triangle n => triangleIncidence n g C) := by
      rw [← avg_const' (α := Triangle n) β, ← avg_add' (fun _ : Triangle n => β)
        (fun C : Triangle n => triangleIncidence n g C)]
      exact congrArg Probability.avg (funext hsplit)
    rw [havgBf, havgBg, add_zero] at this
    exact this.symm
  have hsq : Probability.avg (fun C : Triangle n => (triangleIncidence n f C) ^ 2) =
      β ^ 2 + Probability.avg (fun C : Triangle n => (triangleIncidence n g C) ^ 2) := by
    have hpoint : (fun C : Triangle n => (triangleIncidence n f C) ^ 2) =
        fun C : Triangle n =>
          (β ^ 2 + (2 * β) * triangleIncidence n g C) + (triangleIncidence n g C) ^ 2 := by
      funext C
      rw [hsplit C]; ring
    rw [hpoint, avg_add', avg_add' (fun _ : Triangle n => β ^ 2), avg_const',
      avg_const_mul', havgBg]
    ring
  have hTf := triangleIdentity n hn1 f
  have hff : innerProd n f f = measure n A := innerProd_indicatorFn_self n A
  have hres := degreeOneResidualSq_le_innerProd_residual n A
  have hcres : c * Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n)
      (bkmIndicatorOnFkn n A) ≤ c * innerProd n g g := by
    exact mul_le_mul_of_nonneg_left hres hc
  refine hcres.trans ?_
  rw [hβval] at hsq
  rw [hsq, hff] at hTf
  nlinarith [hgE, hTf]

/-- **Triangle energy is nonnegative**: `⟨1_A, T_n 1_A⟩ = (1/6) E_C[m_C(m_C-1)] ≥ 0`. -/
lemma energy_nonneg (n : ℕ) (hn : 1 ≤ n) (A : Finset (MultiSlice n)) :
    0 ≤ innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A)) := by
  classical
  have hne : Nonempty (Triangle n) :=
    Fintype.card_pos_iff.mp (triangle_card_pos n hn)
  rw [energy_eq_avg_triangleCount_mul_pred n hn A]
  refine mul_nonneg (by norm_num) ?_
  refine Probability.avg_nonneg ?_
  intro C
  rcases Nat.eq_zero_or_pos (triangleCount n A C) with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ (triangleCount n A C : ℝ) := by exact_mod_cast hpos
    nlinarith

/-- The degree-one residual is nonnegative. -/
lemma degreeOneResidualSq_nonneg (n : ℕ) (A : Finset (MultiSlice n)) :
    0 ≤ Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n)
      (bkmIndicatorOnFkn n A) := by
  have := balancedWeights_nonempty n
  exact Probability.avg_nonneg (fun _ => sq_nonneg _)

/-- The exact degree-`≤1` contribution at density `1/3 + τ`. -/
lemma measure_mul_three_sub_one (n : ℕ) (A : Finset (MultiSlice n)) (τ : ℝ)
    (hμ : measure n A = 1 / 3 + τ) :
    measure n A * (3 * measure n A - 1) / 2 = (τ + 3 * τ ^ 2) / 2 := by
  rw [hμ]; ring

/-- **The residual bound.**  Under the Theorem-B gap `c`, a set of density `1/3 + τ` and triangle
energy at most `η` has degree-one residual at most `(η + |τ|)/c`. -/
lemma degreeOneResidualSq_le_of_energy (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hcpos : 0 < c)
    (hB : ∀ h : MultiSlice n → ℝ, Probability.avg h = 0 →
      (∀ v ∈ degreeOneSpace n, innerProd n h v = 0) →
      innerProd n h (walkOp n h) ≥ (-(1 / 2) + c) * innerProd n h h)
    (A : Finset (MultiSlice n)) (τ η : ℝ) (hμ : measure n A = 1 / 3 + τ)
    (hen : innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A)) ≤ η) :
    Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n) (bkmIndicatorOnFkn n A)
      ≤ (η + |τ|) / c := by
  have hengine := engine_inequality n hn c hcpos.le hB A
  rw [measure_mul_three_sub_one n A τ hμ] at hengine
  have hcε : c * Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n)
      (bkmIndicatorOnFkn n A) ≤ η + |τ| := by
    have hτ : -τ ≤ |τ| := neg_le_abs τ
    linarith [hengine, hen, sq_nonneg τ, abs_nonneg τ]
  rw [le_div_iff₀ hcpos, mul_comm]
  exact hcε

/-- The FKN error `4ε + Kε²` is linear in `η + |τ|` once `ε ≤ (η+|τ|)/c` and `η + |τ| ≤ 1`. -/
lemma fkn_error_le (c K s ε : ℝ) (hcpos : 0 < c) (hKpos : 0 < K)
    (hεnn : 0 ≤ ε) (hsnn : 0 ≤ s) (hs1 : s ≤ 1) (hε : ε ≤ s / c) :
    4 * ε + K * ε ^ 2 ≤ (4 / c + K / c ^ 2) * s := by
  have hsc : 0 ≤ s / c := div_nonneg hsnn hcpos.le
  have h4 : 4 * ε ≤ (4 / c) * s := by
    have : 4 * ε ≤ 4 * (s / c) := by linarith
    calc 4 * ε ≤ 4 * (s / c) := this
      _ = (4 / c) * s := by field_simp
  have hsq : ε ^ 2 ≤ (s / c) ^ 2 := by nlinarith
  have hK : K * ε ^ 2 ≤ (K / c ^ 2) * s := by
    have hstep : K * ε ^ 2 ≤ K * (s / c) ^ 2 := by nlinarith
    have hval : K * (s / c) ^ 2 = (K / c ^ 2) * s * s := by
      field_simp
    have hle : (K / c ^ 2) * s * s ≤ (K / c ^ 2) * s := by
      have hKcs : 0 ≤ (K / c ^ 2) * s := by positivity
      have := mul_le_mul_of_nonneg_left hs1 hKcs
      simpa using this
    linarith [hstep, hval.le, hle]
  linarith

/-- **Theorem C, robust stability.**

There are an absolute constant `C > 0`, a threshold `δ > 0`, and a size threshold `N ≥ 2` such
that, for every `n ≥ N` and every `A ⊆ V_n` with `μ(A) = 1/3 + τ` and
`⟨1_A, T_n 1_A⟩ ≤ η` and `η + |τ| ≤ δ`, there is a coordinate `i` and color `a` with
`μ(A △ {x : x_i = a}) ≤ C(η + |τ|)`.  The threshold `N` is the range of `n` in which the
multislice FKN theorem applies; nothing is claimed for smaller `n`.

The engine inequality `engine_inequality` turns Theorem B's spectral gap into
`‖f_{>1}‖² ≤ (η+|τ|)/c`; Filmus's multislice FKN theorem
(`Slice.FKN.fkn_multislice`, specialized at the balanced BKM weights by
`fkn_multislice_bkm_indicator`) upgrades that `L²` closeness to closeness to a Boolean dictator;
and `fkn_boolean_dictator_to_bkm_dictator` identifies that dictator with a BKM coordinate-color
class once `μ` is close to `1/3`. -/
theorem robustStability :
    ∃ (N : ℕ) (C : ℝ), 2 ≤ N ∧ 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, N ≤ n → ∀ A : Finset (MultiSlice n),
        ∀ τ η : ℝ, measure n A = 1 / 3 + τ →
          innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A)) ≤ η →
          η + |τ| ≤ δ →
          ∃ (i : Fin (6 * n)) (a : Fin 3),
            measureSymmDiff n A (dictator n i a) ≤ C * (η + |τ|) := by
  classical
  obtain ⟨c, hcpos, hB⟩ := walkOp_ge_of_perp_degreeOne
  obtain ⟨N₀, K, hKpos, hFKN⟩ := fkn_multislice_bkm_indicator
  set C : ℝ := 4 / c + K / c ^ 2 with hCdef
  have hCpos : 0 < C := by rw [hCdef]; positivity
  refine ⟨max N₀ 2, C, le_max_right _ _, hCpos, min (1 / 12) (min 1 (1 / (24 * C))), ?_, ?_⟩
  · have : (0 : ℝ) < 1 / (24 * C) := by positivity
    simp only [lt_min_iff]
    exact ⟨by norm_num, by norm_num, this⟩
  intro n hn A τ η hμ hen hs
  have hN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
  set s : ℝ := η + |τ| with hsdef
  have hδ12 : s ≤ 1 / 12 := le_trans hs (min_le_left _ _)
  have hδ1 : s ≤ 1 := le_trans hs (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδC : s ≤ 1 / (24 * C) := le_trans hs (le_trans (min_le_right _ _) (min_le_right _ _))
  have hηnn : 0 ≤ η := le_trans (energy_nonneg n hn1 A) hen
  have hsnn : 0 ≤ s := by rw [hsdef]; positivity
  set ε : ℝ := Slice.FKN.degreeOneResidualSq (6 * n) 3 (balancedWeights n)
    (bkmIndicatorOnFkn n A) with hεdef
  have hεnn : 0 ≤ ε := degreeOneResidualSq_nonneg n A
  have hεle : ε ≤ s / c :=
    degreeOneResidualSq_le_of_energy n hn2 c hcpos (hB n hn2) A τ η hμ hen
  obtain ⟨g, hg, herror⟩ := hFKN n hN₀ A ε rfl
  have hfkn : 4 * ε + K * ε ^ 2 ≤ C * s :=
    fkn_error_le c K s ε hcpos hKpos hεnn hsnn hδ1 hεle
  have hsmall : 4 * ε + K * ε ^ 2 < 1 / 12 := by
    have h1 : C * s ≤ C * (1 / (24 * C)) := by
      exact mul_le_mul_of_nonneg_left hδC hCpos.le
    have h2 : C * (1 / (24 * C)) = 1 / 24 := by field_simp
    linarith [hfkn, h1, h2.le, h2.ge]
  have hμ12 : |measure n A - 1 / 3| ≤ 1 / 12 := by
    rw [hμ]
    have : (1 : ℝ) / 3 + τ - 1 / 3 = τ := by ring
    rw [this]
    calc |τ| ≤ s := by rw [hsdef]; linarith [hηnn]
      _ ≤ 1 / 12 := hδ12
  obtain ⟨i, a, hia⟩ :=
    fkn_boolean_dictator_to_bkm_dictator n hn1 A (4 * ε + K * ε ^ 2) g hg hμ12 hsmall herror
  exact ⟨i, a, le_trans hia hfkn⟩

end Slice.BKM.Gap
