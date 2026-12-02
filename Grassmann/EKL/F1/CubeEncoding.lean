import Grassmann.EKL.F1.MapOrderCounting
import Boolean.Hypercontractivity.LowDegreeFourthMoment
import Boolean.Fourier.LowDegreeConsistency

/-!
# The F₁ bound of Ellis–Kindler–Lifshitz via a tagged Boolean cube

This file proves Lemma 5.3 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions
on spaces of linear maps* (EKL), the bound on the `𝓕₁` terms in the proof of the degree-reduction
lemma (Lemma 5.1): `∑_X (∑_{(Y,Z) ∈ 𝓕₁(X)} |f̂(Y) f̂(Z)|)² ≤ 81 q^{6d²} ‖f‖₂⁴` for `f` of degree at
most `d`.

Following the paper, the Fourier coefficients are encoded as two degree-2 functions on a Boolean
cube whose coordinates are pairs `(Y', 1)`, `(X', 2)`; Bonami's lemma for degree-2 functions then
gives the factor `81`.  The two coordinates of a quadratic monomial occupy separately tagged
blocks `L × Fin 2`, which keeps ordered pairs distinct and makes diagonal pairs explicit.

## Main results

* `taggedQuadratic_fourth_le`: Bonami's lemma for a tagged quadratic form.
* `sharedTagCorrelation_sq_sum_le_81`: the Cauchy–Schwarz/Bonami step of the paper's proof.
* `f1_pair_lift`: the `𝓕₁(X)` sum is dominated by a sum over decompositions `X = a ⊕ c`.
* `f1_helper_bound`: EKL Lemma 5.3.
-/

noncomputable section

namespace Grassmann.EKL

open scoped BigOperators
open Classical Finset

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The support `{(a, 0), (b, 1)}` of the tagged monomial `x_{(a,0)} x_{(b,1)}`. -/
def taggedSupport (a b : L) : Finset (L × Fin 2) :=
  {(a, 0), (b, 1)}

/-- The tagged quadratic form `∑_{(a,b)} c(a,b) x_{(a,0)} x_{(b,1)}` on the Boolean cube indexed
by `L × Fin 2`. -/
def taggedQuadratic (c : L × L → ℝ) :
    Boolean.Cube.Ω (L × Fin 2) → ℝ := fun x =>
  ∑ p : L × L, c p * Boolean.Cube.χ (taggedSupport p.1 p.2) x

theorem taggedSupport_card (a b : L) :
    (taggedSupport a b).card = 2 := by
  simp [taggedSupport]

theorem taggedSupport_injective {a b c d : L}
    (h : taggedSupport a b = taggedSupport c d) : a = c ∧ b = d := by
  have ha : a = c := by
    have h0 := congrArg (fun e => (a, (0 : Fin 2)) ∈ e) h
    simpa [taggedSupport] using h0
  have hb : b = d := by
    have h1 := congrArg (fun e => (b, (1 : Fin 2)) ∈ e) h
    simpa [taggedSupport] using h1
  exact ⟨ha, hb⟩

theorem taggedQuadratic_fhat_degree_le (c : L × L → ℝ) :
    ∀ S : Finset (L × Fin 2), 2 < S.card →
      Boolean.Cube.fhat (taggedQuadratic c) S = 0 := by
  intro S hS
  classical
  unfold Boolean.Cube.fhat Boolean.Cube.ip Boolean.Cube.avg taggedQuadratic
  simp only [Finset.mul_sum]
  calc
    ∑ i, 1 / (Fintype.card (Boolean.Cube.Ω (L × Fin 2)) : ℝ) *
        ((∑ p, c p * Boolean.Cube.χ (taggedSupport p.1 p.2) i) * Boolean.Cube.χ S i) =
      ∑ p, c p *
        (∑ i, 1 / (Fintype.card (Boolean.Cube.Ω (L × Fin 2)) : ℝ) *
          (Boolean.Cube.χ (taggedSupport p.1 p.2) i * Boolean.Cube.χ S i)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro i hi
        ring
    _ = ∑ p, c p * (if taggedSupport p.1 p.2 = S then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      rw [← Finset.mul_sum]
      change Boolean.Cube.avg (fun i => Boolean.Cube.χ (taggedSupport p.1 p.2) i * Boolean.Cube.χ S i) = _
      rw [Boolean.Cube.χ_orthonormal]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      by_cases he : taggedSupport p.1 p.2 = S
      · have hc := taggedSupport_card p.1 p.2
        rw [he] at hc
        omega
      · simp [he]

theorem taggedQuadratic_ip_self (c : L × L → ℝ) :
    Boolean.Cube.ip (taggedQuadratic c) (taggedQuadratic c) = ∑ p, (c p) ^ 2 := by
  classical
  calc
    Boolean.Cube.ip (taggedQuadratic c) (taggedQuadratic c) =
        ∑ p, c p * Boolean.Cube.ip
          (Boolean.Cube.χ (taggedSupport p.1 p.2)) (taggedQuadratic c) := by
      unfold taggedQuadratic
      rw [Boolean.Cube.ip_finsum_left]
    _ = ∑ p, ∑ q, c p * c q *
        Boolean.Cube.ip (Boolean.Cube.χ (taggedSupport p.1 p.2))
          (Boolean.Cube.χ (taggedSupport q.1 q.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Boolean.Cube.ip_comm]
      unfold taggedQuadratic
      rw [Boolean.Cube.ip_finsum_left]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Boolean.Cube.ip_comm]
      ring
    _ = ∑ p, ∑ q, c p * c q *
        (if taggedSupport p.1 p.2 = taggedSupport q.1 q.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      congr 1
      unfold Boolean.Cube.ip Boolean.Cube.avg
      change Boolean.Cube.avg (fun x => Boolean.Cube.χ (taggedSupport p.1 p.2) x *
        Boolean.Cube.χ (taggedSupport q.1 q.2) x) = _
      rw [Boolean.Cube.χ_orthonormal]
    _ = ∑ p, (c p) ^ 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hsupp : ∀ q : L × L,
          taggedSupport p.1 p.2 = taggedSupport q.1 q.2 ↔ p = q := by
        intro q
        constructor
        · intro h
          exact Prod.ext (taggedSupport_injective h).1 (taggedSupport_injective h).2
        · intro h
          cases h
          rfl
      simp [hsupp, pow_two]

/-- Bonami's lemma for a tagged quadratic form: `𝔼|Q_c|⁴ ≤ 81 (∑ c²)²`. -/
theorem taggedQuadratic_fourth_le (c : L × L → ℝ) :
    Boolean.Cube.avg (fun x => |taggedQuadratic c x| ^ (4 : ℕ)) ≤
      (81 : ℝ) * (∑ p, (c p) ^ 2) ^ 2 := by
  have hdeg := taggedQuadratic_fhat_degree_le c
  have h :=
    Boolean.Cube.avg_abs_pow_four_le_nine_pow_mul_avg_abs_sq_sq_of_fhat_degree_le
      (ι := L × Fin 2) (taggedQuadratic c) 2 hdeg
  calc
    Boolean.Cube.avg (fun x => |taggedQuadratic c x| ^ (4 : ℕ)) ≤
        ((9 : ℝ) ^ 2) *
          (Boolean.Cube.avg (fun x => |taggedQuadratic c x| ^ (2 : ℕ))) ^ 2 := h
    _ = (81 : ℝ) * (∑ p, (c p) ^ 2) ^ 2 := by
      have havg : Boolean.Cube.avg (fun x => |taggedQuadratic c x| ^ (2 : ℕ)) =
          Boolean.Cube.ip (taggedQuadratic c) (taggedQuadratic c) := by
        unfold Boolean.Cube.ip
        apply congrArg Boolean.Cube.avg
        funext x
        rw [sq_abs]
        ring
      rw [havg, taggedQuadratic_ip_self]
      norm_num

end Grassmann.EKL

namespace Grassmann.EKL

section ConcreteCoefficients

variable {K V W : Type*} [DivisionRing K] [Finite K]
  [Finite V] [Finite W]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- The coefficient of the cube function `f₁` in the proof of EKL Lemma 5.3: at `(a, b)` it is
`|g(a + b)|` when `a + b = a ⊕ b` (that is, `a ≤ a + b` in the order `MapLE`), and `0`
otherwise. Here `g` plays the role of `f̂`. -/
def f1Coefficient (g : (W →ₗ[K] V) → ℝ)
    (a b : W →ₗ[K] V) : ℝ :=
  by classical exact if MapLE a (a + b) then |g (a + b)| else 0

/-- The coefficient of the cube function `f₂` in the proof of EKL Lemma 5.3: at `(a, b)` it is
`|g(a - b)|` when `a - b = a ⊕ (-b)` (that is, `a ≤ a - b`), and `0` otherwise. -/
def f2Coefficient (g : (W →ₗ[K] V) → ℝ)
    (a b : W →ₗ[K] V) : ℝ :=
  by classical exact if MapLE a (a - b) then |g (a - b)| else 0

/-- `∑_{(a,b)} f₁(a, b)² ≤ q^{d²} ∑_Y g(Y)²` when `g` vanishes above rank `d`: each `Y` arises
from at most `q^{d²}` pairs `(a, b)` with `a ⊕ b = Y` (`mapLE_card_le`). -/
theorem f1_coefficient_energy_le (g : (W →ₗ[K] V) → ℝ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → g Y = 0) :
    letI := Fintype.ofFinite K
    letI : Finite (W →ₗ[K] V) :=
      Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
        intro f g h
        ext w
        exact congrFun h w)
    letI := Fintype.ofFinite (W →ₗ[K] V)
    ∑ p : (W →ₗ[K] V) × (W →ₗ[K] V),
        (f1Coefficient g p.1 p.2) ^ 2 ≤
      (Fintype.card K : ℝ) ^ (d ^ 2) *
        ∑ Y : W →ₗ[K] V, (g Y) ^ 2 := by
  letI := Fintype.ofFinite K
  letI : Finite (W →ₗ[K] V) :=
    Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
      intro f g h
      ext w
      exact congrFun h w)
  letI := Fintype.ofFinite (W →ₗ[K] V)
  classical
  have htranslate (a : W →ₗ[K] V) :
      (∑ b : W →ₗ[K] V, (f1Coefficient g a b) ^ 2) =
        ∑ Y : W →ₗ[K] V,
          if MapLE a Y then (g Y) ^ 2 else 0 := by
    unfold f1Coefficient
    simpa using (Finset.sum_equiv (s := (Finset.univ : Finset (W →ₗ[K] V)))
      (t := (Finset.univ : Finset (W →ₗ[K] V))) (Equiv.addLeft a)
      (fun _ => by simp) (fun i _ => by
        simp [pow_two]))
  have hcount (Y : W →ₗ[K] V) :
      Fintype.card {a : W →ₗ[K] V // MapLE a Y} ≤
        Nat.card K ^ (Module.finrank K (LinearMap.range Y) ^ 2) := by
    simpa only [Nat.card_eq_fintype_card] using (mapLE_card_le (K := K) Y)
  calc
    ∑ p : (W →ₗ[K] V) × (W →ₗ[K] V),
        (f1Coefficient g p.1 p.2) ^ 2 =
      ∑ a : W →ₗ[K] V, ∑ b : W →ₗ[K] V,
        (f1Coefficient g a b) ^ 2 := by
          rw [Fintype.sum_prod_type]
    _ = ∑ a : W →ₗ[K] V, ∑ Y : W →ₗ[K] V,
        if MapLE a Y then (g Y) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          exact htranslate a
    _ = ∑ Y : W →ₗ[K] V,
        (Fintype.card {a : W →ₗ[K] V // MapLE a Y} : ℝ) * (g Y) ^ 2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro Y hY
          rw [← Finset.sum_filter]
          rw [Finset.sum_const]
          simp only [nsmul_eq_mul]
          rw [Fintype.card_subtype]
    _ ≤ (Fintype.card K : ℝ) ^ (d ^ 2) *
        ∑ Y : W →ₗ[K] V, (g Y) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro Y hY
          by_cases hYdeg : d < Module.finrank K (LinearMap.range Y)
          · rw [hdeg Y hYdeg]
            simp
          · have hrank : Module.finrank K (LinearMap.range Y) ≤ d := by omega
            have hpow :
                Nat.card K ^ (Module.finrank K (LinearMap.range Y) ^ 2) ≤
                  Nat.card K ^ (d ^ 2) := by
              apply Nat.pow_le_pow_right
              · exact Nat.card_pos
              · exact Nat.pow_le_pow_left hrank 2
            have hpowR :
                (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y) ^ 2) ≤
                  (Fintype.card K : ℝ) ^ (d ^ 2) := by
              have hk : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
              rw [← hk]
              exact_mod_cast hpow
            have hcR :
                (Fintype.card {a : W →ₗ[K] V // MapLE a Y} : ℝ) ≤
                (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y) ^ 2) := by
              have hk : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
              rw [← hk]
              exact_mod_cast hcount Y
            have hnonneg : 0 ≤ (g Y) ^ 2 := sq_nonneg _
            calc
              (Fintype.card {a : W →ₗ[K] V // MapLE a Y} : ℝ) * (g Y) ^ 2 ≤
                  (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y) ^ 2) *
                    (g Y) ^ 2 := mul_le_mul_of_nonneg_right hcR hnonneg
              _ ≤ (Fintype.card K : ℝ) ^ (d ^ 2) * (g Y) ^ 2 :=
                mul_le_mul_of_nonneg_right hpowR hnonneg

/-- `∑_{(a,b)} f₂(a, b)² ≤ q^{d²} ∑_Y g(Y)²` when `g` vanishes above rank `d`. -/
theorem f2_coefficient_energy_le (g : (W →ₗ[K] V) → ℝ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → g Y = 0) :
    letI := Fintype.ofFinite K
    letI : Finite (W →ₗ[K] V) :=
      Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
        intro f g h
        ext w
        exact congrFun h w)
    letI := Fintype.ofFinite (W →ₗ[K] V)
    ∑ p : (W →ₗ[K] V) × (W →ₗ[K] V),
        (f2Coefficient g p.1 p.2) ^ 2 ≤
      (Fintype.card K : ℝ) ^ (d ^ 2) *
        ∑ Y : W →ₗ[K] V, (g Y) ^ 2 := by
  letI := Fintype.ofFinite K
  letI : Finite (W →ₗ[K] V) :=
    Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
      intro f g h
      ext w
      exact congrFun h w)
  letI := Fintype.ofFinite (W →ₗ[K] V)
  classical
  have htranslate (a : W →ₗ[K] V) :
      (∑ b : W →ₗ[K] V, (f2Coefficient g a b) ^ 2) =
        ∑ Y : W →ₗ[K] V,
          if MapLE a Y then (g Y) ^ 2 else 0 := by
    unfold f2Coefficient
    simpa using (Finset.sum_equiv (s := (Finset.univ : Finset (W →ₗ[K] V)))
      (t := (Finset.univ : Finset (W →ₗ[K] V))) (Equiv.subLeft a)
      (fun _ => by simp) (fun i _ => by
        simp [pow_two]))
  have hcount (Y : W →ₗ[K] V) :
      Fintype.card {a : W →ₗ[K] V // MapLE a Y} ≤
        Nat.card K ^ (Module.finrank K (LinearMap.range Y) ^ 2) := by
    simpa only [Nat.card_eq_fintype_card] using (mapLE_card_le (K := K) Y)
  calc
    ∑ p : (W →ₗ[K] V) × (W →ₗ[K] V),
        (f2Coefficient g p.1 p.2) ^ 2 =
      ∑ a : W →ₗ[K] V, ∑ b : W →ₗ[K] V,
        (f2Coefficient g a b) ^ 2 := by
          rw [Fintype.sum_prod_type]
    _ = ∑ a : W →ₗ[K] V, ∑ Y : W →ₗ[K] V,
        if MapLE a Y then (g Y) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          exact htranslate a
    _ = ∑ Y : W →ₗ[K] V,
        (Fintype.card {a : W →ₗ[K] V // MapLE a Y} : ℝ) * (g Y) ^ 2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro Y hY
          rw [← Finset.sum_filter]
          rw [Finset.sum_const]
          simp only [nsmul_eq_mul]
          rw [Fintype.card_subtype]
    _ ≤ (Fintype.card K : ℝ) ^ (d ^ 2) *
        ∑ Y : W →ₗ[K] V, (g Y) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro Y hY
          by_cases hYdeg : d < Module.finrank K (LinearMap.range Y)
          · rw [hdeg Y hYdeg]
            simp
          · have hrank : Module.finrank K (LinearMap.range Y) ≤ d := by omega
            have hpow :
                Nat.card K ^ (Module.finrank K (LinearMap.range Y) ^ 2) ≤
                  Nat.card K ^ (d ^ 2) := by
              apply Nat.pow_le_pow_right
              · exact Nat.card_pos
              · exact Nat.pow_le_pow_left hrank 2
            have hpowR :
                (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y) ^ 2) ≤
                  (Fintype.card K : ℝ) ^ (d ^ 2) := by
              have hk : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
              rw [← hk]
              exact_mod_cast hpow
            have hcR :
                (Fintype.card {a : W →ₗ[K] V // MapLE a Y} : ℝ) ≤
                  (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y) ^ 2) := by
              have hk : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
              rw [← hk]
              exact_mod_cast hcount Y
            have hnonneg : 0 ≤ (g Y) ^ 2 := sq_nonneg _
            calc
              (Fintype.card {a : W →ₗ[K] V // MapLE a Y} : ℝ) * (g Y) ^ 2 ≤
                  (Fintype.card K : ℝ) ^ (Module.finrank K (LinearMap.range Y) ^ 2) *
                    (g Y) ^ 2 := mul_le_mul_of_nonneg_right hcR hnonneg
              _ ≤ (Fintype.card K : ℝ) ^ (d ^ 2) * (g Y) ^ 2 :=
                mul_le_mul_of_nonneg_right hpowR hnonneg

end ConcreteCoefficients

end Grassmann.EKL

namespace Grassmann.EKL

section ProductGrouping

open scoped symmDiff

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The set `{(a, 0)} ∆ {(c, 0)}`: the symmetric difference of the supports of two tagged monomials
that share their second coordinate (`taggedSupport_symmDiff_same_second`). -/
def firstBlockSupport (a c : L) : Finset (L × Fin 2) :=
  {(a, 0)} ∆ {(c, 0)}

/-- `∑_b A(a, b) B(c, b)`: the contribution to the Fourier coefficient of `Q_A Q_B` at
`firstBlockSupport a c` from pairs of monomials with a common second coordinate `b`. -/
def sharedTagCorrelation (A B : L × L → ℝ) (a c : L) : ℝ :=
  ∑ b, A (a, b) * B (c, b)

lemma taggedSupport_symmDiff_same_second (a c b : L) :
    (taggedSupport a b) ∆ (taggedSupport c b) = firstBlockSupport a c := by
  by_cases hac : a = c
  · subst c
    ext z
    rcases z with ⟨z, t⟩
    fin_cases t
    · by_cases hza : z = a <;>
        simp [taggedSupport, firstBlockSupport, Finset.mem_symmDiff, hza]
    · simp [taggedSupport, firstBlockSupport, Finset.mem_symmDiff]
  · ext z
    rcases z with ⟨z, t⟩
    fin_cases t
    · by_cases hza : z = a <;> by_cases hzc : z = c <;>
        simp [taggedSupport, firstBlockSupport, Finset.mem_symmDiff,
          hza, hzc, hac, ne_comm]
    · simp [taggedSupport, firstBlockSupport, Finset.mem_symmDiff]

lemma taggedSupport_symmDiff_eq_firstBlock_iff (a c b e : L) :
    (taggedSupport a b) ∆ (taggedSupport c e) = firstBlockSupport a c ↔ b = e := by
  constructor
  · intro h
    by_contra hbe
    have hu : (b, (1 : Fin 2)) ∈
        (taggedSupport a b) ∆ (taggedSupport c e) := by
      rw [Finset.mem_symmDiff]
      left
      simp [taggedSupport, hbe]
    rw [h] at hu
    change (b, (1 : Fin 2)) ∈ {(a, 0)} ∆ {(c, 0)} at hu
    rw [Finset.mem_symmDiff] at hu
    simp at hu
  · intro hbe
    subst e
    exact taggedSupport_symmDiff_same_second a c b

/-- Fourier coefficients of a product of two tagged quadratic forms:
`(Q_A Q_B)^(S) = ∑_{p,q} A p B q [supp p ∆ supp q = S]`. -/
theorem taggedProduct_fhat (A B : L × L → ℝ) (S : Finset (L × Fin 2)) :
    Boolean.Cube.fhat (fun x => taggedQuadratic A x * taggedQuadratic B x) S =
      ∑ p, ∑ q, A p * B q *
        (if (taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2) = S then 1 else 0) := by
  have hpoint (x : Boolean.Cube.Ω (L × Fin 2)) :
      taggedQuadratic A x * taggedQuadratic B x =
        ∑ p, ∑ q, A p * B q *
          Boolean.Cube.χ ((taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2)) x := by
    simp only [taggedQuadratic, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have hχ := congrFun (Boolean.Cube.χ_mul (taggedSupport p.1 p.2)
      (taggedSupport q.1 q.2)) x
    rw [← hχ]
    ring
  unfold Boolean.Cube.fhat
  rw [show (fun x => taggedQuadratic A x * taggedQuadratic B x) =
      (fun x => ∑ p, ∑ q, A p * B q *
        Boolean.Cube.χ ((taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2)) x) by
        funext x; exact hpoint x]
  rw [Boolean.Cube.ip_sum_left]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Boolean.Cube.ip_sum_left]
  apply Finset.sum_congr rfl
  intro q hq
  have horth : Boolean.Cube.ip
      (Boolean.Cube.χ ((taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2)))
      (Boolean.Cube.χ S) =
        if (taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2) = S then 1 else 0 := by
    unfold Boolean.Cube.ip Boolean.Cube.avg
    change Boolean.Cube.avg (fun x => Boolean.Cube.χ
      ((taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2)) x * Boolean.Cube.χ S x) = _
    rw [Boolean.Cube.χ_orthonormal]
  rw [show (fun x => A p * B q * Boolean.Cube.χ
      ((taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2)) x) =
      (fun x => (A p * B q) * Boolean.Cube.χ
        ((taggedSupport p.1 p.2) ∆ (taggedSupport q.1 q.2)) x) by
        funext x; ring]
  rw [Boolean.Cube.ip_smul_left, horth]

/-- For nonnegative coefficients, `∑_{a,c} (∑_b A(a,b) B(c,b))² ≤ 𝔼[(Q_A Q_B)²]`, by Parseval
for `Q_A Q_B` restricted to the sets `firstBlockSupport a c`. -/
theorem sharedTagCorrelation_sq_sum_le (A B : L × L → ℝ)
    (hA : ∀ p, 0 ≤ A p) (hB : ∀ p, 0 ≤ B p) :
    (∑ a, ∑ c, (sharedTagCorrelation A B a c)^2) ≤
      Boolean.Cube.avg (fun x => (taggedQuadratic A x * taggedQuadratic B x)^2) := by
  let f : Boolean.Cube.Ω (L × Fin 2) → ℝ :=
    fun x => taggedQuadratic A x * taggedQuadratic B x
  let g : (L × L) → Finset (L × Fin 2) :=
    fun ac => firstBlockSupport ac.1 ac.2
  have hmap : ∀ ac ∈ (Finset.univ : Finset (L × L)), g ac ∈
      (Finset.univ : Finset (Finset (L × Fin 2))) := by
    intro ac hac
    simp
  have hfib :
      (∑ S : Finset (L × Fin 2),
        ∑ ac : (L × L) with g ac = S,
          (sharedTagCorrelation A B ac.1 ac.2)^2) =
        ∑ a, ∑ c, (sharedTagCorrelation A B a c)^2 := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (L × L)))
      (t := (Finset.univ : Finset (Finset (L × Fin 2))))
      (g := g) hmap
      (fun ac => (sharedTagCorrelation A B ac.1 ac.2)^2)
    simpa [g, Fintype.sum_prod_type] using h
  have hcoef_explicit (S : Finset (L × Fin 2)) :
      (∑ a, ∑ c, if firstBlockSupport a c = S then
        sharedTagCorrelation A B a c else 0) ≤ Boolean.Cube.fhat f S := by
    rw [show f = (fun x => taggedQuadratic A x * taggedQuadratic B x) by
      funext x; rfl]
    rw [taggedProduct_fhat]
    simp only [sharedTagCorrelation]
    simp_rw [Fintype.sum_prod_type]
    have hreorder :
        (∑ a, ∑ b, ∑ c, ∑ e,
            A (a, b) * B (c, e) *
              (if taggedSupport a b ∆ taggedSupport c e = S then 1 else 0)) =
          ∑ a, ∑ c, ∑ b, ∑ e,
            A (a, b) * B (c, e) *
              (if taggedSupport a b ∆ taggedSupport c e = S then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    calc
      (∑ a, ∑ c, if firstBlockSupport a c = S then
        ∑ b, A (a, b) * B (c, b) else 0) ≤
        ∑ a, ∑ c, ∑ b, ∑ e,
            A (a, b) * B (c, e) *
              (if taggedSupport a b ∆ taggedSupport c e = S then 1 else 0) := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro c hc
        by_cases hS : firstBlockSupport a c = S
        · simp only [if_pos hS]
          apply Finset.sum_le_sum
          intro b hb
          have hsingle :
              A (a, b) * B (c, b) ≤
                ∑ e, A (a, b) * B (c, e) *
                  (if taggedSupport a b ∆ taggedSupport c e = S then 1 else 0) := by
            have hnonneg : ∀ e : L,
                0 ≤ A (a, b) * B (c, e) *
                  (if taggedSupport a b ∆ taggedSupport c e = S then 1 else 0) := by
              intro e
              by_cases he : taggedSupport a b ∆ taggedSupport c e = S
              · simp only [if_pos he, mul_one]
                exact mul_nonneg (hA _) (hB _)
              · simp only [if_neg he, mul_zero]
                exact le_rfl
            have hh := Finset.single_le_sum (s := (Finset.univ : Finset L))
              (fun e _ => hnonneg e) (Finset.mem_univ b)
            rw [taggedSupport_symmDiff_same_second] at hh
            simp only [if_pos hS] at hh
            simpa using hh
          exact hsingle
        · simp only [if_neg hS]
          apply Finset.sum_nonneg
          intro b hb
          apply Finset.sum_nonneg
          intro e he
          by_cases hterm : taggedSupport a b ∆ taggedSupport c e = S
          · simp only [if_pos hterm, mul_one]
            exact mul_nonneg (hA _) (hB _)
          · simp only [if_neg hterm, mul_zero]
            exact le_rfl
      _ = _ := hreorder.symm
  have hcoef (S : Finset (L × Fin 2)) :
      (∑ ac : (L × L) with g ac = S,
        sharedTagCorrelation A B ac.1 ac.2) ≤ Boolean.Cube.fhat f S := by
    simpa [g, Fintype.sum_prod_type, Finset.sum_filter] using hcoef_explicit S
  have hcorr_nonneg (a c : L) : 0 ≤ sharedTagCorrelation A B a c := by
    unfold sharedTagCorrelation
    apply Finset.sum_nonneg
    intro b hb
    exact mul_nonneg (hA _) (hB _)
  calc
    (∑ a, ∑ c, (sharedTagCorrelation A B a c)^2) =
      ∑ S : Finset (L × Fin 2),
        ∑ ac : (L × L) with g ac = S,
          (sharedTagCorrelation A B ac.1 ac.2)^2 := hfib.symm
    _ ≤ ∑ S : Finset (L × Fin 2),
        (∑ ac : (L × L) with g ac = S,
          sharedTagCorrelation A B ac.1 ac.2)^2 := by
      apply Finset.sum_le_sum
      intro S hS
      exact Finset.sum_sq_le_sq_sum_of_nonneg
        (fun ac hac => hcorr_nonneg ac.1 ac.2)
    _ ≤ ∑ S : Finset (L × Fin 2), (Boolean.Cube.fhat f S)^2 := by
      apply Finset.sum_le_sum
      intro S hS
      have hnonneg :
          0 ≤ ∑ ac : (L × L) with g ac = S,
            sharedTagCorrelation A B ac.1 ac.2 := by
        apply Finset.sum_nonneg
        intro ac hac
        exact hcorr_nonneg ac.1 ac.2
      have hcoefS := hcoef S
      have hfnonneg : 0 ≤ Boolean.Cube.fhat f S := le_trans hnonneg hcoefS
      exact (sq_le_sq₀ hnonneg hfnonneg).2 hcoefS
    _ = Boolean.Cube.ip f f := Boolean.Cube.parseval_coeffs f
    _ = Boolean.Cube.avg (fun x => (taggedQuadratic A x * taggedQuadratic B x)^2) := by
      unfold Boolean.Cube.ip
      apply congrArg Boolean.Cube.avg
      funext x
      dsimp [f]
      ring

/-- For nonnegative coefficients, `∑_{a,c} (∑_b A(a,b) B(c,b))² ≤ 81 (∑ A²)(∑ B²)`: Cauchy–Schwarz
and Bonami's lemma applied to the degree-2 forms `Q_A` and `Q_B`. This is the last display of
the proof of EKL Lemma 5.3. -/
theorem sharedTagCorrelation_sq_sum_le_81 (A B : L × L → ℝ)
    (hA : ∀ p, 0 ≤ A p) (hB : ∀ p, 0 ≤ B p) :
    (∑ a, ∑ c, (sharedTagCorrelation A B a c)^2) ≤
      (81 : ℝ) * (∑ p, (A p)^2) * (∑ p, (B p)^2) := by
  let QA : Boolean.Cube.Ω (L × Fin 2) → ℝ := taggedQuadratic A
  let QB : Boolean.Cube.Ω (L × Fin 2) → ℝ := taggedQuadratic B
  let n : ℝ := Fintype.card (Boolean.Cube.Ω (L × Fin 2))
  let SA : ℝ := ∑ p, (A p)^2
  let SB : ℝ := ∑ p, (B p)^2
  let P : ℝ := ∑ x, QA x ^ 2 * QB x ^ 2
  let XA : ℝ := ∑ x, QA x ^ 4
  let XB : ℝ := ∑ x, QB x ^ 4
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Boolean.Cube.Ω (L × Fin 2)))
  have hSA : 0 ≤ SA := by
    dsimp [SA]
    exact Finset.sum_nonneg (fun p hp => sq_nonneg _)
  have hSB : 0 ≤ SB := by
    dsimp [SB]
    exact Finset.sum_nonneg (fun p hp => sq_nonneg _)
  have hP : 0 ≤ P := by
    dsimp [P]
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hXA : XA ≤ 81 * n * SA^2 := by
    have h := taggedQuadratic_fourth_le A
    have habs : (∑ x : Boolean.Cube.Ω (L × Fin 2), |taggedQuadratic A x| ^ (4 : ℕ)) =
        ∑ x : Boolean.Cube.Ω (L × Fin 2), (taggedQuadratic A x)^4 := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        |taggedQuadratic A x| ^ (4 : ℕ) =
            (|taggedQuadratic A x| ^ 2)^2 := by ring
        _ = ((taggedQuadratic A x)^2)^2 := by rw [sq_abs]
        _ = (taggedQuadratic A x)^4 := by ring
    dsimp [XA]
    rw [← habs]
    unfold Boolean.Cube.avg at h
    have hh := (div_le_iff₀ hn).mp (show
        (∑ x : Boolean.Cube.Ω (L × Fin 2), |taggedQuadratic A x| ^ (4 : ℕ)) / n ≤
        81 * SA^2 by
      simpa [n, SA, div_eq_mul_inv, mul_comm] using h)
    dsimp [n, SA]
    nlinarith
  have hXB : XB ≤ 81 * n * SB^2 := by
    have h := taggedQuadratic_fourth_le B
    have habs : (∑ x : Boolean.Cube.Ω (L × Fin 2), |taggedQuadratic B x| ^ (4 : ℕ)) =
        ∑ x : Boolean.Cube.Ω (L × Fin 2), (taggedQuadratic B x)^4 := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        |taggedQuadratic B x| ^ (4 : ℕ) =
            (|taggedQuadratic B x| ^ 2)^2 := by ring
        _ = ((taggedQuadratic B x)^2)^2 := by rw [sq_abs]
        _ = (taggedQuadratic B x)^4 := by ring
    dsimp [XB]
    rw [← habs]
    unfold Boolean.Cube.avg at h
    have hh := (div_le_iff₀ hn).mp (show
        (∑ x : Boolean.Cube.Ω (L × Fin 2), |taggedQuadratic B x| ^ (4 : ℕ)) / n ≤
        81 * SB^2 by
      simpa [n, SB, div_eq_mul_inv, mul_comm] using h)
    dsimp [n, SB]
    nlinarith
  have hCS : P^2 ≤ XA * XB := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Boolean.Cube.Ω (L × Fin 2)))
        (fun x => QA x ^ 2) (fun x => QB x ^ 2)
    dsimp [P, XA, XB]
    calc
      (∑ x, QA x ^ 2 * QB x ^ 2)^2 ≤
          (∑ x, (QA x ^ 2)^2) * (∑ x, (QB x ^ 2)^2) := by
            simpa using hraw
      _ = (∑ x, QA x ^ 4) * (∑ x, QB x ^ 4) := by
        apply congrArg₂ (· * ·)
        · apply Finset.sum_congr rfl
          intro x hx
          ring
        · apply Finset.sum_congr rfl
          intro x hx
          ring
  have hXY : XA * XB ≤ (81 * n * SA^2) * (81 * n * SB^2) :=
    mul_le_mul hXA hXB (by
      dsimp [XB]
      exact Finset.sum_nonneg (fun x hx => by positivity))
      (by positivity)
  have hP2 : P^2 ≤ (81 * n * SA)^2 * SB^2 := by
    calc
      P^2 ≤ XA * XB := hCS
      _ ≤ (81 * n * SA^2) * (81 * n * SB^2) := hXY
      _ = (81 * n * SA)^2 * SB^2 := by ring
  have hD : 0 ≤ 81 * n * SA * SB := by positivity
  have hPD : P ≤ 81 * n * SA * SB := by
    apply (sq_le_sq₀ hP hD).mp
    nlinarith [hP2]
  have hsumeq : (∑ x : Boolean.Cube.Ω (L × Fin 2), (QA x * QB x)^2) =
      ∑ x : Boolean.Cube.Ω (L × Fin 2), QA x ^ 2 * QB x ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have havg : Boolean.Cube.avg (fun x => (QA x * QB x)^2) = P / n := by
    unfold Boolean.Cube.avg
    dsimp [P, n]
    rw [hsumeq, div_eq_mul_inv]
    ring
  calc
    (∑ a, ∑ c, (sharedTagCorrelation A B a c)^2) ≤
        Boolean.Cube.avg (fun x => (taggedQuadratic A x * taggedQuadratic B x)^2) :=
      sharedTagCorrelation_sq_sum_le A B hA hB
    _ = Boolean.Cube.avg (fun x => (QA x * QB x)^2) := by rfl
    _ = P / n := havg
    _ ≤ 81 * SA * SB := by
      rw [div_le_iff₀ hn]
      nlinarith [hPD]
    _ = 81 * (∑ p, (A p)^2) * (∑ p, (B p)^2) := by rfl

end ProductGrouping

end Grassmann.EKL

namespace Grassmann.EKL

section ConcreteF1

open scoped BigOperators

variable {K V W : Type*} [DivisionRing K] [Finite K]
  [Finite V] [Finite W]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- `(Y, Z) ∈ 𝓕₁(X)` (EKL §5): `Y + Z = X` and there are `a ≤ Y`, `c ≤ Z` (in the order
`MapLE`) with `a + c = X` a direct sum, expressed as `rank X = rank a + rank c`. -/
def F1Predicate (X Y Z : W →ₗ[K] V) : Prop :=
  Y + Z = X ∧ ∃ a c, MapLE a Y ∧ MapLE c Z ∧ a + c = X ∧
    Module.finrank K (LinearMap.range X) =
      Module.finrank K (LinearMap.range a) +
        Module.finrank K (LinearMap.range c)

/-- The finite set `𝓕₁(X)` of pairs `(Y, Z)` satisfying `F1Predicate X Y Z`. -/
def F1Set (X : W →ₗ[K] V) : Finset ((W →ₗ[K] V) × (W →ₗ[K] V)) := by
  letI : Finite (W →ₗ[K] V) :=
    Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
      intro f g h
      ext w
      exact congrFun h w)
  letI := Fintype.ofFinite (W →ₗ[K] V)
  classical exact Finset.univ.filter (fun p => F1Predicate X p.1 p.2)

theorem finrank_range_add_le (Y Z : W →ₗ[K] V) :
    Module.finrank K (LinearMap.range (Y + Z)) ≤
      Module.finrank K (LinearMap.range Y) + Module.finrank K (LinearMap.range Z) := by
  have hmono := Submodule.finrank_mono (LinearMap.range_add_le Y Z)
  have heq := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range Y) (LinearMap.range Z)
  have hsup : Module.finrank K ↥(LinearMap.range Y ⊔ LinearMap.range Z) ≤
      Module.finrank K (LinearMap.range Y) + Module.finrank K (LinearMap.range Z) := by
    rw [← heq]
    exact Nat.le_add_right _ _
  exact hmono.trans hsup

/-- The `𝓕₁(X)` sum is dominated by a sum over decompositions `X = a ⊕ (X - a)`:
`∑_{(Y,Z) ∈ 𝓕₁(X)} |g Y g Z| ≤ ∑_{a ≤ X} ∑_b f₁(a, b) f₂(X - a, b)`, by writing
`Y = a ⊕ b`, `Z = c ⊕ (-b)` as in the proof of EKL Lemma 5.3. -/
theorem f1_pair_lift (g : (W →ₗ[K] V) → ℝ) (X : W →ₗ[K] V) :
    letI := Fintype.ofFinite K
    letI : Finite (W →ₗ[K] V) :=
      Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
        intro f g h
        ext w
        exact congrFun h w)
    letI := Fintype.ofFinite (W →ₗ[K] V)
    letI := Classical.propDecidable
    (∑ p ∈ F1Set X, |g p.1 * g p.2|) ≤
      ∑ a ∈ Finset.univ.filter (fun a : W →ₗ[K] V => MapLE a X),
        ∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b := by
  letI := Fintype.ofFinite K
  letI : Finite (W →ₗ[K] V) :=
    Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
      intro f g h
      ext w
      exact congrFun h w)
  letI := Fintype.ofFinite (W →ₗ[K] V)
  classical
  letI := Classical.propDecidable
  let s : Finset ((W →ₗ[K] V) × (W →ₗ[K] V)) := F1Set X
  let t : Finset ((W →ₗ[K] V) × (W →ₗ[K] V)) :=
    Finset.univ.filter (fun ab => MapLE ab.1 X)
  let aOf (p : (W →ₗ[K] V) × (W →ₗ[K] V)) : W →ₗ[K] V :=
    if hp : F1Predicate X p.1 p.2 then Classical.choose hp.2 else 0
  let cOf (p : (W →ₗ[K] V) × (W →ₗ[K] V)) : W →ₗ[K] V :=
    if hp : F1Predicate X p.1 p.2 then
      Classical.choose (Classical.choose_spec hp.2) else 0
  let φ (p : (W →ₗ[K] V) × (W →ₗ[K] V)) :
      (W →ₗ[K] V) × (W →ₗ[K] V) := (aOf p, p.1 - aOf p)
  let H (ab : (W →ₗ[K] V) × (W →ₗ[K] V)) : ℝ :=
    f1Coefficient g ab.1 ab.2 * f2Coefficient g (X - ab.1) ab.2
  have hmem (p : (W →ₗ[K] V) × (W →ₗ[K] V)) (hp : p ∈ s) :
      F1Predicate X p.1 p.2 := by
    exact (Finset.mem_filter.mp (show p ∈ Finset.univ.filter
      (fun q => F1Predicate X q.1 q.2) from by simpa [s, F1Set] using hp)).2
  have hwit (p : (W →ₗ[K] V) × (W →ₗ[K] V)) (hp : p ∈ s) :
      MapLE (aOf p) p.1 ∧ MapLE (cOf p) p.2 ∧
        aOf p + cOf p = X ∧
        Module.finrank K (LinearMap.range X) =
          Module.finrank K (LinearMap.range (aOf p)) +
            Module.finrank K (LinearMap.range (cOf p)) := by
    have hpred := hmem p hp
    have hex := hpred.2
    have hw := Classical.choose_spec (Classical.choose_spec hex)
    have haOf : aOf p = Classical.choose hex := by simp [aOf, hpred]
    have hcOf : cOf p = Classical.choose (Classical.choose_spec hex) := by
      simp [cOf, hpred]
    rw [haOf, hcOf]
    exact hw
  have haX (p : (W →ₗ[K] V) × (W →ₗ[K] V)) (hp : p ∈ s) :
      MapLE (aOf p) X := by
    rcases hwit p hp with ⟨ha, hc, hac, hrank⟩
    apply (mapLE_iff_rank_add (aOf p) X).2
    have hdiff : X - aOf p = cOf p := by
      rw [← hac]
      abel
    rw [hdiff]
    exact hrank
  have hcoord (p : (W →ₗ[K] V) × (W →ₗ[K] V)) (hp : p ∈ s) :
      p.1 = aOf p + (p.1 - aOf p) := by abel
  have hsecond (p : (W →ₗ[K] V) × (W →ₗ[K] V)) (hp : p ∈ s) :
      (X - aOf p) - (p.1 - aOf p) = p.2 := by
    have h := (hmem p hp).1
    ext w
    have hw := congrArg (fun f => f w) h
    simp only [LinearMap.add_apply, LinearMap.sub_apply] at hw ⊢
    rw [← hw]
    abel
  have hφ_mem (p : (W →ₗ[K] V) × (W →ₗ[K] V)) (hp : p ∈ s) : φ p ∈ t := by
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    exact haX p hp
  have hφ_inj : Set.InjOn φ (↑s : Set _) := by
    intro p hp q hq heq
    have hpa := congrArg Prod.fst heq
    have hpb := congrArg Prod.snd heq
    have hap : aOf p = aOf q := hpa
    have hp1 : p.1 = q.1 := by
      dsimp [φ] at hpb
      rw [hap] at hpb
      exact sub_left_injective hpb
    have hp2 : p.2 = q.2 := by
      have hpq := (hmem p hp).1
      have hqq := (hmem q hq).1
      rw [hp1] at hpq
      exact add_left_cancel (hpq.trans hqq.symm)
    exact Prod.ext hp1 hp2
  have hvalue (p : (W →ₗ[K] V) × (W →ₗ[K] V)) (hp : p ∈ s) :
      |g p.1 * g p.2| = H (φ p) := by
    rcases hwit p hp with ⟨ha, hc, hac, hrank⟩
    have hdiff : X - aOf p = cOf p := by
      rw [← hac]
      ext w
      simp
    have hmapb : MapLE (aOf p) (aOf p + (p.1 - aOf p)) := by
      rw [← hcoord p hp]
      exact ha
    have hmapc : MapLE (X - aOf p) ((X - aOf p) - (p.1 - aOf p)) := by
      rw [hsecond p hp, hdiff]
      exact hc
    dsimp [H, φ]
    change |g p.1 * g p.2| =
      (if MapLE (aOf p) (aOf p + (p.1 - aOf p)) then
          |g (aOf p + (p.1 - aOf p))| else 0) *
        (if MapLE (X - aOf p) ((X - aOf p) - (p.1 - aOf p)) then
          |g ((X - aOf p) - (p.1 - aOf p))| else 0)
    rw [if_pos hmapb, if_pos hmapc]
    rw [← hcoord p hp, hsecond p hp]
    rw [abs_mul]
  have himage :
      (∑ ab ∈ Finset.image φ s, H ab) =
        ∑ p ∈ s, |g p.1 * g p.2| := by
    rw [Finset.sum_image hφ_inj]
    apply Finset.sum_congr rfl
    intro p hp
    exact (hvalue p hp).symm
  have hsub : Finset.image φ s ⊆ t := by
    intro ab hab
    rcases Finset.mem_image.mp hab with ⟨p, hp, rfl⟩
    exact hφ_mem p hp
  have hnonneg : ∀ ab ∈ t, 0 ≤ H ab := by
    intro ab hab
    dsimp [H]
    unfold f1Coefficient f2Coefficient
    split_ifs <;> positivity
  calc
    (∑ p ∈ F1Set X, |g p.1 * g p.2|) =
        ∑ p ∈ s, |g p.1 * g p.2| := by simp [s]
    _ = ∑ ab ∈ Finset.image φ s, H ab := himage.symm
    _ ≤ ∑ ab ∈ t, H ab :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro ab hab hnot
        exact hnonneg ab hab)
    _ = ∑ a ∈ Finset.univ.filter (fun a : W →ₗ[K] V => MapLE a X),
        ∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b := by
      let f : (W →ₗ[K] V) → (W →ₗ[K] V) → ℝ := fun a b =>
        if MapLE a X then f1Coefficient g a b * f2Coefficient g (X - a) b else 0
      have hprod := Finset.sum_product' (Finset.univ : Finset (W →ₗ[K] V))
        (Finset.univ : Finset (W →ₗ[K] V)) (fun a b => f a b)
      simpa [t, H, f, Finset.sum_filter] using hprod

end ConcreteF1

section F1Helper

variable {K V W : Type*} [DivisionRing K] [Finite K]
  [Finite V] [Finite W]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- **EKL Lemma 5.3** (the `𝓕₁` bound): if `g` vanishes on maps of rank greater than `d`, then
`∑_X (∑_{(Y,Z) ∈ 𝓕₁(X)} |g Y g Z|)² ≤ 81 q^{6d²} (∑_Y g(Y)²)²`, where `q = |K|`. In the
application `g = f̂`, and the right side is `81 q^{6d²} ‖f‖₂⁴` by Parseval. -/
theorem f1_helper_bound (g : (W →ₗ[K] V) → ℝ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → g Y = 0) :
    letI := Fintype.ofFinite K
    letI : Finite (W →ₗ[K] V) :=
      Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
        intro f g h
        ext w
        exact congrFun h w)
    letI := Fintype.ofFinite (W →ₗ[K] V)
    letI := Classical.propDecidable
    (∑ X : W →ₗ[K] V,
      (∑ p ∈ F1Set X, |g p.1 * g p.2|) ^ 2) ≤
      81 * (Nat.card K : ℝ) ^ (6 * d ^ 2) *
        (∑ Y : W →ₗ[K] V, (g Y) ^ 2) ^ 2 := by
  letI := Fintype.ofFinite K
  letI : Finite (W →ₗ[K] V) :=
    Finite.of_injective (fun f : W →ₗ[K] V => f.toFun) (by
      intro f g h
      ext w
      exact congrFun h w)
  letI := Fintype.ofFinite (W →ₗ[K] V)
  classical
  letI := Classical.propDecidable
  let q : ℝ := Nat.card K
  let A (a b : W →ₗ[K] V) : ℝ := f1Coefficient g a b
  let B (c b : W →ₗ[K] V) : ℝ := f2Coefficient g c b
  let C (a c : W →ₗ[K] V) : ℝ := ∑ b, A a b * B c b
  let S (X : W →ₗ[K] V) : ℝ := ∑ p ∈ F1Set X, |g p.1 * g p.2|
  let M (X : W →ₗ[K] V) : Finset (W →ₗ[K] V) :=
    Finset.univ.filter (fun a => MapLE a X)
  let D (a X : W →ₗ[K] V) : ℝ := C a (X - a)
  have hAB_nonneg : ∀ a b c, 0 ≤ A a b * B c b := by
    intro a b c
    dsimp [A, B]
    unfold f1Coefficient f2Coefficient
    split_ifs <;> positivity
  have hC_nonneg : ∀ a c, 0 ≤ C a c := by
    intro a c
    dsimp [C]
    exact Finset.sum_nonneg (fun b hb => hAB_nonneg a b c)
  have hsource_zero (X : W →ₗ[K] V)
      (hX : 2 * d < Module.finrank K (LinearMap.range X)) : S X = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpF : F1Predicate X p.1 p.2 := by
      exact (Finset.mem_filter.mp (show p ∈ Finset.univ.filter
        (fun q => F1Predicate X q.1 q.2) from by
          simpa [F1Set] using hp)).2
    have hsum := hpF.1
    have hrank_le : Module.finrank K (LinearMap.range X) ≤
        Module.finrank K (LinearMap.range p.1) +
          Module.finrank K (LinearMap.range p.2) := by
      rw [← hsum]
      exact finrank_range_add_le p.1 p.2
    by_cases hg1 : g p.1 = 0
    · simp [hg1]
    by_cases hg2 : g p.2 = 0
    · simp [hg2]
    have h1 : Module.finrank K (LinearMap.range p.1) ≤ d := by
      by_contra h1
      exact hg1 (hdeg p.1 (Nat.lt_of_not_ge h1))
    have h2 : Module.finrank K (LinearMap.range p.2) ≤ d := by
      by_contra h2
      exact hg2 (hdeg p.2 (Nat.lt_of_not_ge h2))
    exfalso
    have hupper : Module.finrank K (LinearMap.range X) ≤ 2 * d := by
      calc
        Module.finrank K (LinearMap.range X) ≤
            Module.finrank K (LinearMap.range p.1) +
              Module.finrank K (LinearMap.range p.2) := hrank_le
        _ ≤ d + d := Nat.add_le_add h1 h2
        _ = 2 * d := by simp [two_mul]
    exact (Nat.not_lt_of_ge hupper hX).elim
  have hcount (X : W →ₗ[K] V) :
      (M X).card ≤ (Nat.card K) ^
        (Module.finrank K (LinearMap.range X) ^ 2) := by
    have hc := mapLE_card_le (K := K) X
    simpa [M, Fintype.card_subtype, Nat.card_eq_fintype_card] using hc
  have hpoint (X : W →ₗ[K] V) :
      S X ^ 2 ≤ q ^ (4 * d ^ 2) * ∑ a ∈ M X, D a X ^ 2 := by
    by_cases hX : 2 * d < Module.finrank K (LinearMap.range X)
    · rw [hsource_zero X hX]
      dsimp [q, D]
      norm_num
      apply mul_nonneg
      · exact pow_nonneg (by positivity) _
      · exact Finset.sum_nonneg (fun a ha => sq_nonneg _)
    · have hpair := f1_pair_lift (K := K) (V := V) (W := W) g X
      have hpair' : S X ≤ ∑ a ∈ M X,
          ∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b := by
        simpa [S, M] using hpair
      have hT_nonneg : 0 ≤ ∑ a ∈ M X, ∑ b,
          f1Coefficient g a b * f2Coefficient g (X - a) b := by
        exact Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb => by
          simp [f1Coefficient, f2Coefficient]
          split_ifs <;> positivity))
      have hsq : S X ^ 2 ≤
          (∑ a ∈ M X, ∑ b,
            f1Coefficient g a b * f2Coefficient g (X - a) b) ^ 2 := by
        have hS : 0 ≤ S X := by
          dsimp [S]
          positivity
        nlinarith [hpair']
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (M X)
        (fun _ => (1 : ℝ))
        (fun a => ∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b)
      have hcardR : ((M X).card : ℝ) ≤ q ^ (4 * d ^ 2) := by
        have hcR : ((M X).card : ℝ) ≤
            q ^ (Module.finrank K (LinearMap.range X) ^ 2) := by
          dsimp [q]
          exact_mod_cast hcount X
        have hr : Module.finrank K (LinearMap.range X) ≤ 2 * d :=
          Nat.le_of_not_gt hX
        have hp : Module.finrank K (LinearMap.range X) ^ 2 ≤ (2 * d) ^ 2 := by
          exact Nat.pow_le_pow_left hr 2
        have hq : 1 ≤ q := by
          dsimp [q]
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
            (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
        have hpow : q ^ (Module.finrank K (LinearMap.range X) ^ 2) ≤
            q ^ ((2 * d) ^ 2) := by
          exact pow_le_pow_right₀ hq hp
        simpa [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          hcR.trans hpow
      have hcs' :
          (∑ a ∈ M X, ∑ b,
            f1Coefficient g a b * f2Coefficient g (X - a) b) ^ 2 ≤
          ((M X).card : ℝ) * ∑ a ∈ M X,
            (∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b) ^ 2 := by
        simpa using hcs
      have hnonneg_sum : 0 ≤ ∑ a ∈ M X,
          (∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b) ^ 2 := by positivity
      calc
        S X ^ 2 ≤
            (∑ a ∈ M X, ∑ b,
              f1Coefficient g a b * f2Coefficient g (X - a) b) ^ 2 := hsq
        _ ≤ ((M X).card : ℝ) * ∑ a ∈ M X,
            (∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b) ^ 2 := hcs'
        _ ≤ q ^ (4 * d ^ 2) * ∑ a ∈ M X,
            (∑ b, f1Coefficient g a b * f2Coefficient g (X - a) b) ^ 2 :=
          mul_le_mul_of_nonneg_right hcardR hnonneg_sum
  have hA_nonneg : ∀ a b, 0 ≤ A a b := by
    intro a b
    dsimp [A]
    unfold f1Coefficient
    split_ifs <;> positivity
  have hB_nonneg : ∀ a b, 0 ≤ B a b := by
    intro a b
    dsimp [B]
    unfold f2Coefficient
    split_ifs <;> positivity
  have hdrop : (∑ X, ∑ a ∈ M X, D a X ^ 2) ≤
      ∑ X, ∑ a, D a X ^ 2 := by
    apply Finset.sum_le_sum
    intro X hX
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro a ha hnot
    exact sq_nonneg _
  have htrans (a : W →ₗ[K] V) :
      (∑ X : W →ₗ[K] V, D a X ^ 2) =
        ∑ c : W →ₗ[K] V, C a c ^ 2 := by
    dsimp [D]
    simpa [C, pow_two] using
      (Finset.sum_equiv (s := (Finset.univ : Finset (W →ₗ[K] V)))
        (t := (Finset.univ : Finset (W →ₗ[K] V))) (Equiv.subRight a)
        (fun _ => by simp) (fun i _ => by simp [pow_two]))
  have hreindex : (∑ X, ∑ a, D a X ^ 2) =
      ∑ a, ∑ c, C a c ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    exact htrans a
  have hcube : (∑ a, ∑ c, C a c ^ 2) ≤
      81 * (∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), A p.1 p.2 ^ 2) *
        (∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), B p.1 p.2 ^ 2) := by
    simpa [C, A, B, sharedTagCorrelation] using
      (sharedTagCorrelation_sq_sum_le_81 (L := W →ₗ[K] V)
        (fun p : (W →ₗ[K] V) × (W →ₗ[K] V) => A p.1 p.2)
        (fun p : (W →ₗ[K] V) × (W →ₗ[K] V) => B p.1 p.2)
        (by intro p; exact hA_nonneg p.1 p.2)
        (by intro p; exact hB_nonneg p.1 p.2))
  have hE1 : (∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), A p.1 p.2 ^ 2) ≤
      q ^ (d ^ 2) * ∑ Y, g Y ^ 2 := by
    simpa [A, q, Nat.card_eq_fintype_card] using
      (f1_coefficient_energy_le (K := K) (V := V) (W := W) g d hdeg)
  have hE2 : (∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), B p.1 p.2 ^ 2) ≤
      q ^ (d ^ 2) * ∑ Y, g Y ^ 2 := by
    simpa [B, q, Nat.card_eq_fintype_card] using
      (f2_coefficient_energy_le (K := K) (V := V) (W := W) g d hdeg)
  have hsum_point : (∑ X, S X ^ 2) ≤
      q ^ (4 * d ^ 2) * (∑ a, ∑ c, C a c ^ 2) := by
    calc
      (∑ X, S X ^ 2) ≤
          ∑ X, q ^ (4 * d ^ 2) * ∑ a ∈ M X, D a X ^ 2 := by
        apply Finset.sum_le_sum
        intro X hX
        exact hpoint X
      _ = q ^ (4 * d ^ 2) * (∑ X, ∑ a ∈ M X, D a X ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ q ^ (4 * d ^ 2) * (∑ X, ∑ a, D a X ^ 2) := by
        exact mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ = q ^ (4 * d ^ 2) * (∑ a, ∑ c, C a c ^ 2) := by rw [hreindex]
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hSA : 0 ≤ ∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), A p.1 p.2 ^ 2 := by positivity
  have hSB : 0 ≤ ∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), B p.1 p.2 ^ 2 := by positivity
  have hgg : 0 ≤ ∑ Y : W →ₗ[K] V, g Y ^ 2 := by positivity
  have hfinal : (∑ X, S X ^ 2) ≤
      81 * q ^ (6 * d ^ 2) * (∑ Y, g Y ^ 2) ^ 2 := by
    calc
      (∑ X, S X ^ 2) ≤ q ^ (4 * d ^ 2) * (∑ a, ∑ c, C a c ^ 2) := hsum_point
      _ ≤ q ^ (4 * d ^ 2) *
            (81 * (∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), A p.1 p.2 ^ 2) *
              (∑ p : (W →ₗ[K] V) × (W →ₗ[K] V), B p.1 p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ q ^ (4 * d ^ 2) *
            (81 * (q ^ (d ^ 2) * ∑ Y, g Y ^ 2) *
              (q ^ (d ^ 2) * ∑ Y, g Y ^ 2)) := by
        gcongr
      _ = 81 * (q ^ (4 * d ^ 2) * q ^ (d ^ 2) * q ^ (d ^ 2)) *
            (∑ Y, g Y ^ 2) ^ 2 := by ring
      _ = 81 * q ^ (4 * d ^ 2 + d ^ 2 + d ^ 2) *
            (∑ Y, g Y ^ 2) ^ 2 := by
        rw [← pow_add, ← pow_add]
      _ = 81 * q ^ (6 * d ^ 2) * (∑ Y, g Y ^ 2) ^ 2 := by
        congr 2 <;> ring
  simpa [S, q] using hfinal

end F1Helper

end Grassmann.EKL
