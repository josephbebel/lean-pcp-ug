import Mathlib.Algebra.Order.Chebyshev
import Grassmann.BilinearForms.Phase.Stability
import Grassmann.BilinearForms.Phase.FlatIdentity
import Grassmann.BilinearForms.Phase.Polynomial
import Grassmann.BilinearForms.Phase.CocycleGauge

/-!
# Compatible multilinear stability and phase-system rounding

Two rounding theorems from Section 3 of "Dimension-Free Stability of Boolean Degree One on Binary
Bilinear Forms Graphs", both with constants independent of the dimension `q`.

* `compatibleMultilinearCubeStability` (Lemma 3.3): if a family `f_ω`, `ω ∈ F₂^{d+1}`, of
  unit functions nearly satisfies the multilinear cube equation `∏_ω f_ω(x + ω·h) = 1` in
  mean square, there are phase polynomials `ψ_ω` of degree at most `d`, each close to `f_ω`,
  that satisfy it exactly. The proof bounds the cube correlation by the Gowers cube correlation
  of each vertex function (a generalized von Neumann inequality,
  `multilinearCubeCorrelationRe_pow_card_le_gowersCubeCorrelationRe`), applies single-function
  stability to each vertex, and corrects one vertex by a scalar.
* `compatiblePhaseSystemRounding` (Proposition 3.4): a normalized derivative phase system
  `Φ_{u,t}` satisfying the cocycle law whose flat products are all close to one in mean
  square is close in mean square, for every `u, t`, to a system of phase polynomials of degree
  at most `p - 2` satisfying
  normalization, the cocycle law, the flat identities and antisymmetry exactly.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The affine point `x + ω · h` associated to a binary cube vertex. -/
def affineCubePoint {m q : ℕ} (x : Fin q → F2) (hs : Fin m → Fin q → F2)
    (ω : Fin m → F2) : Fin q → F2 :=
  x + ∑ i, ω i • hs i

/-- Additive evaluation map from cube parameters to one affine cube vertex. -/
def affineCubePointHom {m q : ℕ} (ω : Fin m → F2) :
    ((Fin q → F2) × (Fin m → Fin q → F2)) →+ (Fin q → F2) where
  toFun input := affineCubePoint input.1 input.2 ω
  map_zero' := by
    ext j
    simp [affineCubePoint]
  map_add' input input' := by
    ext j
    simp [affineCubePoint, Finset.sum_add_distrib, add_assoc, add_left_comm]

/-- Triangular reindexing that replaces the cube basepoint by one chosen affine vertex. -/
def affineCubeParameterEquiv {m q : ℕ} (ω : Fin m → F2) :
    ((Fin q → F2) × (Fin m → Fin q → F2)) ≃
      ((Fin q → F2) × (Fin m → Fin q → F2)) where
  toFun input := (affineCubePoint input.1 input.2 ω, input.2)
  invFun output := (output.1 - ∑ i, ω i • output.2 i, output.2)
  left_inv input := by
    rcases input with ⟨x, hs⟩
    apply Prod.ext
    · simp [affineCubePoint]
    · rfl
  right_inv output := by
    rcases output with ⟨y, hs⟩
    apply Prod.ext
    · simp [affineCubePoint]
    · rfl

/-- Every affine cube vertex is uniformly distributed when the basepoint is uniform. -/
theorem avg_affineCubePoint {m q : ℕ} (ω : Fin m → F2)
    (F : (Fin q → F2) → ℝ) :
    Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
      F (affineCubePoint input.1 input.2 ω)) = Probability.avg F := by
  calc
    Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
        F (affineCubePoint input.1 input.2 ω)) =
      Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) => F input.1) := by
        exact Probability.avg_equiv (affineCubeParameterEquiv ω) (fun input => F input.1)
    _ = Probability.avg F := Probability.avg_product_right_const F

/-- Product of a family of phases along all affine cube vertices. -/
def multilinearCubeProduct {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle)
    (x : Fin q → F2) (hs : Fin m → Fin q → F2) : Circle :=
  ∏ ω : Fin m → F2, f ω (affineCubePoint x hs ω)

/-- Translation of binary cube vertices by a fixed vertex. -/
def cubeVertexTranslationEquiv {m : ℕ} (σ : Fin m → F2) :
    (Fin m → F2) ≃ (Fin m → F2) where
  toFun ω := ω + σ
  invFun ω := ω + σ
  left_inv ω := by
    ext i
    simp [f2_add_self, add_assoc]
  right_inv ω := by
    ext i
    simp [f2_add_self, add_assoc]

/-- Relabel a cube family so that the vertex `σ` becomes the zero vertex. -/
def translateCubeFamily {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) (σ : Fin m → F2) :
    (Fin m → F2) → (Fin q → F2) → Circle :=
  fun ω x => f (ω + σ) x

/-- Translating the vertex labels is compensated by translating the affine cube basepoint. -/
theorem affineCubePoint_translate_vertex {m q : ℕ}
    (x : Fin q → F2) (hs : Fin m → Fin q → F2) (ω σ : Fin m → F2) :
    affineCubePoint (affineCubePoint x hs σ) hs (ω + σ) = affineCubePoint x hs ω := by
  ext j
  simp only [affineCubePoint, Pi.add_apply, Finset.sum_apply, add_smul,
    Finset.sum_add_distrib]
  let S : F2 := ∑ i, σ i * hs i j
  let W : F2 := ∑ i, ω i * hs i j
  change x j + S + (W + S) = x j + W
  calc
    x j + S + (W + S) = x j + W + (S + S) := by ac_rfl
    _ = x j + W := by rw [f2_add_self]; simp

theorem multilinearCubeProduct_translateCubeFamily {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) (σ : Fin m → F2)
    (x : Fin q → F2) (hs : Fin m → Fin q → F2) :
    multilinearCubeProduct (translateCubeFamily f σ) x hs =
      multilinearCubeProduct f (affineCubePoint x hs σ) hs := by
  unfold multilinearCubeProduct translateCubeFamily
  apply Fintype.prod_equiv (cubeVertexTranslationEquiv σ)
  intro ω
  change f (ω + σ) (affineCubePoint x hs ω) =
    f (ω + σ) (affineCubePoint (affineCubePoint x hs σ) hs (ω + σ))
  rw [affineCubePoint_translate_vertex]

/-- Split a binary `(m+1)`-cube vertex into its first bit and remaining `m` bits. -/
def cubeVertexSuccEquiv (m : ℕ) :
    (Fin (m + 1) → F2) ≃ F2 × (Fin m → F2) where
  toFun ω := (ω 0, fun j => ω j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv ω := by
    ext j
    exact Fin.cases rfl (fun _ => rfl) j
  right_inv p := by
    cases p
    rfl

/-- Split positive-dimensional affine-cube parameters into the tail directions and `(x,h)`. -/
def affineCubeParameterSuccEquiv (m q : ℕ) :
    ((Fin q → F2) × (Fin (m + 1) → Fin q → F2)) ≃
      ((Fin m → Fin q → F2) × ((Fin q → F2) × (Fin q → F2))) where
  toFun input := ((fun j => input.2 j.succ), (input.1, input.2 0))
  invFun output := (output.2.1, Fin.cons output.2.2 output.1)
  left_inv input := by
    apply Prod.ext
    · rfl
    · ext j
      exact Fin.cases rfl (fun _ => rfl) j
  right_inv output := by
    rcases output with ⟨hs, x, h⟩
    rfl

/-- Restrict an `(m+1)`-cube family to vertices with prescribed first bit. -/
def cubeFamilySlice {m q : ℕ}
    (f : (Fin (m + 1) → F2) → (Fin q → F2) → Circle) (b : F2) :
    (Fin m → F2) → (Fin q → F2) → Circle :=
  fun ω => f (Fin.cons b ω)

/-- Apply one multiplicative derivative pointwise to every phase in a cube family. -/
def derivativeCubeFamily {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) (h : Fin q → F2) :
    (Fin m → F2) → (Fin q → F2) → Circle :=
  fun ω => multiplicativeDerivative h (f ω)

theorem affineCubePoint_cons {m q : ℕ}
    (x h : Fin q → F2) (hs : Fin m → Fin q → F2) (b : F2) (ω : Fin m → F2) :
    affineCubePoint x (Fin.cons h hs) (Fin.cons b ω) =
      affineCubePoint (x + b • h) hs ω := by
  ext j
  simp [affineCubePoint, Fin.sum_univ_succ, add_assoc]

theorem affineCubePoint_add_base {m q : ℕ}
    (x h : Fin q → F2) (hs : Fin m → Fin q → F2) (ω : Fin m → F2) :
    affineCubePoint (x + h) hs ω = affineCubePoint x hs ω + h := by
  ext j
  simp [affineCubePoint, add_assoc, add_comm, add_left_comm]

/-- Exact first-coordinate factorization of a positive-dimensional multilinear cube product. -/
theorem multilinearCubeProduct_succ {m q : ℕ}
    (f : (Fin (m + 1) → F2) → (Fin q → F2) → Circle)
    (x h : Fin q → F2) (hs : Fin m → Fin q → F2) :
    multilinearCubeProduct f x (Fin.cons h hs) =
      multilinearCubeProduct (cubeFamilySlice f 0) x hs *
        multilinearCubeProduct (cubeFamilySlice f 1) (x + h) hs := by
  unfold multilinearCubeProduct
  rw [Fintype.prod_equiv (cubeVertexSuccEquiv m)
    (fun ω => f ω (affineCubePoint x (Fin.cons h hs) ω))
    (fun p => f (Fin.cons p.1 p.2)
      (affineCubePoint x (Fin.cons h hs) (Fin.cons p.1 p.2)))
    (fun ω => by
      rw [show Fin.cons ((cubeVertexSuccEquiv m ω).1)
        ((cubeVertexSuccEquiv m ω).2) = ω by
          exact (cubeVertexSuccEquiv m).left_inv ω])]
  rw [show (∏ p : F2 × (Fin m → F2),
      f (Fin.cons p.1 p.2) (affineCubePoint x (Fin.cons h hs) (Fin.cons p.1 p.2))) =
      ∏ b : F2, ∏ ω : Fin m → F2,
        f (Fin.cons b ω) (affineCubePoint x (Fin.cons h hs) (Fin.cons b ω)) by
    exact Finset.prod_product Finset.univ Finset.univ _]
  rw [show (Finset.univ : Finset F2) = {0, 1} by
    ext b
    rcases f2_eq_zero_or_one b with rfl | rfl <;> simp]
  simp only [Finset.prod_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
    Finset.prod_singleton]
  congr 1
  · unfold cubeFamilySlice
    apply Finset.prod_congr rfl
    intro ω hω
    rw [affineCubePoint_cons]
    simp
  · unfold cubeFamilySlice
    apply Finset.prod_congr rfl
    intro ω hω
    rw [affineCubePoint_cons]
    simp

/-- Cube products commute exactly with pointwise multiplicative differentiation. -/
theorem multilinearCubeProduct_derivativeCubeFamily {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle)
    (h x : Fin q → F2) (hs : Fin m → Fin q → F2) :
    multilinearCubeProduct (derivativeCubeFamily f h) x hs =
      multiplicativeDerivative h (fun y => multilinearCubeProduct f y hs) x := by
  unfold multilinearCubeProduct derivativeCubeFamily multiplicativeDerivative
  simp_rw [← affineCubePoint_add_base]
  rw [Finset.prod_mul_distrib]
  rw [Finset.prod_inv_distrib]

/-- The cube product regarded as one phase on the full base-and-directions parameter space. -/
def multilinearCubePhase {m q : ℕ}
    (ψ : (Fin m → F2) → (Fin q → F2) → Circle) :
    ((Fin q → F2) × (Fin m → Fin q → F2)) → Circle :=
  fun input => multilinearCubeProduct ψ input.1 input.2

/-- A cube product of degree-`d` vertex phases has degree at most `d` in all cube parameters. -/
theorem phaseDegreeAtMost_multilinearCubePhase {m q d : ℕ}
    (ψ : (Fin m → F2) → (Fin q → F2) → Circle)
    (hψ : ∀ ω, PhaseDegreeAtMost d (ψ ω)) :
    PhaseDegreeAtMost d (multilinearCubePhase ψ) := by
  rw [show multilinearCubePhase ψ = fun input =>
      ∏ ω : Fin m → F2, pullbackPhase (affineCubePointHom ω) (ψ ω) input by
    funext input
    rfl]
  rw [show (fun input =>
      ∏ ω : Fin m → F2, pullbackPhase (affineCubePointHom ω) (ψ ω) input) =
      fun input => ∏ ω ∈ (Finset.univ : Finset (Fin m → F2)),
        pullbackPhase (affineCubePointHom ω) (ψ ω) input by
    funext input
    simp]
  apply phaseDegreeAtMost_finset_prod Finset.univ
  intro ω hω
  exact (hψ ω).pullback (affineCubePointHom ω)

theorem norm_phase_product_sub_product_le (a b c d : Circle) :
    ‖((a * b : Circle) : ℂ) - ((c * d : Circle) : ℂ)‖ ≤
      ‖(a : ℂ) - (c : ℂ)‖ + ‖(b : ℂ) - (d : ℂ)‖ := by
  calc
    ‖((a * b : Circle) : ℂ) - ((c * d : Circle) : ℂ)‖ ≤
        ‖((a * b : Circle) : ℂ) - ((c * b : Circle) : ℂ)‖ +
          ‖((c * b : Circle) : ℂ) - ((c * d : Circle) : ℂ)‖ :=
      calc
        _ = ‖(((a * b : Circle) : ℂ) - ((c * b : Circle) : ℂ)) +
            (((c * b : Circle) : ℂ) - ((c * d : Circle) : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    _ = ‖(a : ℂ) - (c : ℂ)‖ + ‖(b : ℂ) - (d : ℂ)‖ := by
      change ‖(a : ℂ) * (b : ℂ) - (c : ℂ) * (b : ℂ)‖ +
          ‖(c : ℂ) * (b : ℂ) - (c : ℂ) * (d : ℂ)‖ = _
      rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
      rw [Circle.norm_coe b, Circle.norm_coe c]
      simp

theorem norm_circle_finset_prod_sub_le_sum {ι : Type*}
    (s : Finset ι) (f ψ : ι → Circle) :
    ‖((∏ i ∈ s, f i : Circle) : ℂ) - ((∏ i ∈ s, ψ i : Circle) : ℂ)‖ ≤
      ∑ i ∈ s, ‖(f i : ℂ) - (ψ i : ℂ)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi]
      apply le_trans (norm_phase_product_sub_product_le (f i)
        (∏ j ∈ s, f j) (ψ i) (∏ j ∈ s, ψ j))
      exact add_le_add (le_refl _) ih

/-- Pointwise telescoping bound for two multilinear cube products of unit phases. -/
theorem norm_multilinearCubeProduct_sub_sq_le_card_mul_sum {m q : ℕ}
    (f ψ : (Fin m → F2) → (Fin q → F2) → Circle)
    (x : Fin q → F2) (hs : Fin m → Fin q → F2) :
    ‖((multilinearCubeProduct f x hs : Circle) : ℂ) -
        ((multilinearCubeProduct ψ x hs : Circle) : ℂ)‖ ^ 2 ≤
      (Fintype.card (Fin m → F2) : ℝ) *
        ∑ ω : Fin m → F2,
          ‖(f ω (affineCubePoint x hs ω) : ℂ) -
            (ψ ω (affineCubePoint x hs ω) : ℂ)‖ ^ 2 := by
  let error : (Fin m → F2) → ℝ := fun ω =>
    ‖(f ω (affineCubePoint x hs ω) : ℂ) -
      (ψ ω (affineCubePoint x hs ω) : ℂ)‖
  have hnorm : ‖((multilinearCubeProduct f x hs : Circle) : ℂ) -
      ((multilinearCubeProduct ψ x hs : Circle) : ℂ)‖ ≤
      ∑ ω : Fin m → F2, error ω := by
    unfold multilinearCubeProduct
    exact norm_circle_finset_prod_sub_le_sum Finset.univ
      (fun ω => f ω (affineCubePoint x hs ω))
      (fun ω => ψ ω (affineCubePoint x hs ω))
  have hsumNonneg : 0 ≤ ∑ ω : Fin m → F2, error ω := by
    positivity
  calc
    ‖((multilinearCubeProduct f x hs : Circle) : ℂ) -
        ((multilinearCubeProduct ψ x hs : Circle) : ℂ)‖ ^ 2 ≤
      (∑ ω : Fin m → F2, error ω) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hsumNonneg).2 hnorm
    _ ≤ (Fintype.card (Fin m → F2) : ℝ) *
        ∑ ω : Fin m → F2, error ω ^ 2 := by
      exact sq_sum_le_card_mul_sum_sq
    _ = (Fintype.card (Fin m → F2) : ℝ) *
        ∑ ω : Fin m → F2,
          ‖(f ω (affineCubePoint x hs ω) : ℂ) -
            (ψ ω (affineCubePoint x hs ω) : ℂ)‖ ^ 2 := rfl

/-- Averaged telescoping bound for multilinear cube products. -/
theorem phaseL2DistanceSq_multilinearCubePhase_le {m q : ℕ}
    (f ψ : (Fin m → F2) → (Fin q → F2) → Circle) :
    phaseL2DistanceSq (multilinearCubePhase f) (multilinearCubePhase ψ) ≤
      (Fintype.card (Fin m → F2) : ℝ) *
        ∑ ω : Fin m → F2, phaseL2DistanceSq (f ω) (ψ ω) := by
  unfold phaseL2DistanceSq multilinearCubePhase
  calc
    Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
        ‖((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ) -
          ((multilinearCubeProduct ψ input.1 input.2 : Circle) : ℂ)‖ ^ 2) ≤
      Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
        (Fintype.card (Fin m → F2) : ℝ) *
          ∑ ω : Fin m → F2,
            ‖(f ω (affineCubePoint input.1 input.2 ω) : ℂ) -
              (ψ ω (affineCubePoint input.1 input.2 ω) : ℂ)‖ ^ 2) := by
        apply Probability.avg_le_avg
        intro input
        exact norm_multilinearCubeProduct_sub_sq_le_card_mul_sum
          f ψ input.1 input.2
    _ = (Fintype.card (Fin m → F2) : ℝ) *
        ∑ ω : Fin m → F2,
          Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
            ‖(f ω (affineCubePoint input.1 input.2 ω) : ℂ) -
              (ψ ω (affineCubePoint input.1 input.2 ω) : ℂ)‖ ^ 2) := by
        rw [Probability.avg_mul_left, Probability.avg_sum_comm]
    _ = (Fintype.card (Fin m → F2) : ℝ) *
        ∑ ω : Fin m → F2, phaseL2DistanceSq (f ω) (ψ ω) := by
      apply congrArg (fun x : ℝ => (Fintype.card (Fin m → F2) : ℝ) * x)
      apply Finset.sum_congr rfl
      intro ω hω
      unfold phaseL2DistanceSq
      exact avg_affineCubePoint ω
        (fun y => ‖(f ω y : ℂ) - (ψ ω y : ℂ)‖ ^ 2)

/-- Mean squared failure of a multilinear affine-cube equation. -/
def multilinearCubeDefectSq {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) : ℝ :=
  Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
    ‖((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ) - 1‖ ^ 2)

/-- Real correlation of a multilinear affine-cube product. -/
def multilinearCubeCorrelationRe {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) : ℝ :=
  Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
    ((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ).re)

/-- Uniform average of a complex-valued function on a finite type. -/
def finiteComplexAvg {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (∑ x, f x) / (Fintype.card α : ℂ)

theorem finiteComplexAvg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℂ) :
    finiteComplexAvg (fun x => f (e x)) = finiteComplexAvg f := by
  unfold finiteComplexAvg
  rw [e.sum_comp]
  rw [Fintype.card_congr e]

theorem finiteComplexAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    finiteComplexAvg (fun _ : α => c) = c := by
  classical
  unfold finiteComplexAvg
  have hcard : (Fintype.card α : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

/-- Taking real parts commutes with a nonempty finite complex average. -/
theorem finiteComplexAvg_re {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    (finiteComplexAvg f).re = Probability.avg (fun x => (f x).re) := by
  classical
  unfold finiteComplexAvg Probability.avg
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [div_eq_mul_inv, Complex.mul_re, hcard]

/-- Taking imaginary parts commutes with a nonempty finite complex average. -/
theorem finiteComplexAvg_im {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    (finiteComplexAvg f).im = Probability.avg (fun x => (f x).im) := by
  classical
  unfold finiteComplexAvg Probability.avg
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [div_eq_mul_inv, Complex.mul_im, hcard]

theorem norm_complex_eq_re_of_im_eq_zero_of_nonneg (z : ℂ)
    (himaginary : z.im = 0) (hreal : 0 ≤ z.re) :
    ‖z‖ = z.re := by
  rw [Complex.norm_def, Complex.normSq_apply, himaginary]
  simp only [mul_zero, add_zero]
  rw [← pow_two]
  rw [Real.sqrt_sq_eq_abs]
  exact abs_of_nonneg hreal

/-- Fubini's theorem for finite uniform complex averages. -/
theorem finiteComplexAvg_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℂ) :
    finiteComplexAvg (fun p : α × β => f p.1 p.2) =
      finiteComplexAvg (fun a => finiteComplexAvg (f a)) := by
  classical
  unfold finiteComplexAvg
  rw [show (∑ p : α × β, f p.1 p.2) = ∑ a : α, ∑ b : β, f a b by
    exact Finset.sum_product Finset.univ Finset.univ _]
  rw [Fintype.card_prod]
  push_cast
  simp [div_eq_mul_inv, mul_inv_rev, Finset.sum_mul, Finset.mul_sum, mul_comm,
    mul_left_comm]

theorem finiteComplexAvg_avg_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℂ) :
    finiteComplexAvg (fun a => finiteComplexAvg (f a)) =
      finiteComplexAvg (fun b => finiteComplexAvg (fun a => f a b)) := by
  rw [← finiteComplexAvg_prod]
  rw [← finiteComplexAvg_prod]
  exact finiteComplexAvg_equiv (Equiv.prodComm α β) (fun p => f p.2 p.1)

theorem finiteComplexAvg_star {α : Type*} [Fintype α] (f : α → ℂ) :
    finiteComplexAvg (fun x => star (f x)) = star (finiteComplexAvg f) := by
  classical
  unfold finiteComplexAvg
  simp

theorem finiteComplexAvg_mul_left {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    finiteComplexAvg (fun x => c * f x) = c * finiteComplexAvg f := by
  unfold finiteComplexAvg
  rw [← Finset.mul_sum]
  ring

theorem finiteComplexAvg_mul_right {α : Type*} [Fintype α] (f : α → ℂ) (c : ℂ) :
    finiteComplexAvg (fun x => f x * c) = finiteComplexAvg f * c := by
  rw [show (fun x => f x * c) = fun x => c * f x by
    funext x
    rw [mul_comm]]
  rw [finiteComplexAvg_mul_left]
  exact mul_comm _ _

theorem finiteComplexAvg_prod_mul {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) :
    finiteComplexAvg (fun p : α × β => f p.1 * g p.2) =
      finiteComplexAvg f * finiteComplexAvg g := by
  calc
    finiteComplexAvg (fun p : α × β => f p.1 * g p.2) =
        finiteComplexAvg (fun a => finiteComplexAvg (fun b => f a * g b)) :=
      finiteComplexAvg_prod (fun a b => f a * g b)
    _ = finiteComplexAvg (fun a => f a * finiteComplexAvg g) := by
      congr 1
      funext a
      exact finiteComplexAvg_mul_left (f a) g
    _ = finiteComplexAvg f * finiteComplexAvg g :=
      finiteComplexAvg_mul_right f (finiteComplexAvg g)

/-- Triangular change of variables taking a basepoint and increment to two independent points. -/
def addPairEquiv (G : Type*) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp

/-- Averaging over a basepoint and a uniform increment makes the translated point independent. -/
theorem finiteComplexAvg_mul_add {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    finiteComplexAvg (fun p : G × G => f p.1 * g (p.1 + p.2)) =
      finiteComplexAvg f * finiteComplexAvg g := by
  calc
    finiteComplexAvg (fun p : G × G => f p.1 * g (p.1 + p.2)) =
        finiteComplexAvg (fun p : G × G => f p.1 * g p.2) :=
      finiteComplexAvg_equiv (addPairEquiv G) (fun p : G × G => f p.1 * g p.2)
    _ = finiteComplexAvg f * finiteComplexAvg g := finiteComplexAvg_prod_mul f g

/-- The squared norm of a circle average is the averaged correlation of its derivatives. -/
theorem norm_finiteComplexAvg_circle_sq_eq_avg_derivative
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → Circle) :
    ((‖finiteComplexAvg (fun x => (f x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      finiteComplexAvg (fun h =>
        finiteComplexAvg (fun x => ((multiplicativeDerivative h f x : Circle) : ℂ))) := by
  let z : ℂ := finiteComplexAvg (fun x => (f x : ℂ))
  have hinv : finiteComplexAvg (fun x => ((f x)⁻¹ : ℂ)) = star z := by
    rw [show (fun x => ((f x)⁻¹ : ℂ)) = fun x => star (f x : ℂ) by
      funext x
      exact Circle.coe_inv_eq_conj (f x)]
    exact finiteComplexAvg_star (fun x => (f x : ℂ))
  symm
  calc
    finiteComplexAvg (fun h =>
        finiteComplexAvg (fun x => ((multiplicativeDerivative h f x : Circle) : ℂ))) =
      finiteComplexAvg (fun x =>
        finiteComplexAvg (fun h => ((multiplicativeDerivative h f x : Circle) : ℂ))) :=
      finiteComplexAvg_avg_comm _
    _ = finiteComplexAvg (fun pair : G × G =>
        ((multiplicativeDerivative pair.2 f pair.1 : Circle) : ℂ)) := by
      exact (finiteComplexAvg_prod
        (fun x h => ((multiplicativeDerivative h f x : Circle) : ℂ))).symm
    _ = finiteComplexAvg (fun pair : G × G =>
        ((f pair.1)⁻¹ : ℂ) * (f (pair.1 + pair.2) : ℂ)) := by
      congr 1
      funext pair
      change (f (pair.1 + pair.2) : ℂ) * ((f pair.1)⁻¹ : ℂ) = _
      rw [mul_comm]
    _ = finiteComplexAvg (fun x => ((f x)⁻¹ : ℂ)) *
        finiteComplexAvg (fun x => (f x : ℂ)) :=
      finiteComplexAvg_mul_add (fun x => ((f x)⁻¹ : ℂ)) (fun x => (f x : ℂ))
    _ = star z * z := by rw [hinv]
    _ = (Complex.normSq z : ℂ) := Complex.normSq_eq_conj_mul_self.symm
    _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]

/-- Normalized finite Cauchy--Schwarz for a complex uniform average. -/
theorem norm_finiteComplexAvg_sq_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℂ) :
    ‖finiteComplexAvg f‖ ^ 2 ≤ Probability.avg (fun x => ‖f x‖ ^ 2) := by
  classical
  have hnormSum : ‖∑ x, f x‖ ≤ ∑ x, ‖f x‖ := norm_sum_le _ _
  have hsumNonneg : 0 ≤ ∑ x, ‖f x‖ := by positivity
  have hnormSq : ‖∑ x, f x‖ ^ 2 ≤ (∑ x, ‖f x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hsumNonneg).2 hnormSum
  have hcs : (∑ x, ‖f x‖) ^ 2 ≤
      (Fintype.card α : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
    exact sq_sum_le_card_mul_sum_sq
  have hcard : (0 : ℝ) < Fintype.card α := by positivity
  unfold finiteComplexAvg Probability.avg
  rw [norm_div]
  simp only [norm_natCast]
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hcard) hcard).2
  nlinarith

theorem norm_finiteComplexAvg_le_one_of_norm_le_one
    {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖finiteComplexAvg f‖ ≤ 1 := by
  have hsq := norm_finiteComplexAvg_sq_le f
  have havg : Probability.avg (fun x => ‖f x‖ ^ 2) ≤ 1 := by
    calc
      Probability.avg (fun x => ‖f x‖ ^ 2) ≤ Probability.avg (fun _x : α => 1) := by
        apply Probability.avg_le_avg
        intro x
        nlinarith [norm_nonneg (f x), hf x]
      _ = 1 := Probability.avg_const 1
  nlinarith [norm_nonneg (finiteComplexAvg f)]

/-- Jensen's power inequality for a nonnegative finite uniform average. -/
theorem pow_avg_le_avg_pow {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (hn : 1 ≤ n) :
    Probability.avg f ^ n ≤ Probability.avg (fun x => f x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hcard : (0 : ℝ) < Fintype.card α := by positivity
  have hsum : (∑ x, f x) ^ (k + 1) ≤
      (Fintype.card α : ℝ) ^ k * ∑ x, f x ^ (k + 1) := by
    exact pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun x _ => hf x) k
  unfold Probability.avg
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hcard _) hcard).2
  have hscaled := mul_le_mul_of_nonneg_right hsum hcard.le
  simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hscaled

/-- Complex multilinear affine-cube correlation, before taking its real part. -/
def multilinearCubeCorrelation {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) : ℂ :=
  finiteComplexAvg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
    ((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ))

/-- Basepoint average of one prescribed slice of a positive-dimensional cube family. -/
def cubeSliceAverage {m q : ℕ}
    (f : (Fin (m + 1) → F2) → (Fin q → F2) → Circle)
    (b : F2) (hs : Fin m → Fin q → F2) : ℂ :=
  finiteComplexAvg (fun x : Fin q → F2 =>
    ((multilinearCubeProduct (cubeFamilySlice f b) x hs : Circle) : ℂ))

/-- Multilinear cube correlation averaged over a shared external finite parameter. -/
def parameterizedCubeCorrelation {P : Type*} [Fintype P] {m q : ℕ}
    (f : P → (Fin m → F2) → (Fin q → F2) → Circle) : ℂ :=
  finiteComplexAvg (fun p => multilinearCubeCorrelation (f p))

/-- After one Cauchy--Schwarz step, adjoin the new derivative direction to the parameter. -/
def derivativeLowerParameterFamily {P : Type*} {m q : ℕ}
    (f : P → (Fin (m + 1) → F2) → (Fin q → F2) → Circle)
    (parameter : P × (Fin q → F2)) :
    (Fin m → F2) → (Fin q → F2) → Circle :=
  derivativeCubeFamily (cubeFamilySlice (f parameter.1) 0) parameter.2

/-- Complex-valued form of the shared-parameter lower-slice squared energy. -/
def parameterizedLowerSliceEnergy {P : Type*} [Fintype P] {m q : ℕ}
    (f : P → (Fin (m + 1) → F2) → (Fin q → F2) → Circle) : ℂ :=
  finiteComplexAvg (fun input : P × (Fin m → Fin q → F2) =>
    ((‖cubeSliceAverage (f input.1) 0 input.2‖ ^ 2 : ℝ) : ℂ))

theorem multilinearCubeCorrelation_re {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) :
    (multilinearCubeCorrelation f).re = multilinearCubeCorrelationRe f := by
  exact finiteComplexAvg_re _

/-- Vertex translation preserves the complex multilinear cube correlation. -/
theorem multilinearCubeCorrelation_translateCubeFamily {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) (σ : Fin m → F2) :
    multilinearCubeCorrelation (translateCubeFamily f σ) = multilinearCubeCorrelation f := by
  unfold multilinearCubeCorrelation
  rw [show (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
      ((multilinearCubeProduct (translateCubeFamily f σ) input.1 input.2 : Circle) : ℂ)) =
      fun input => ((multilinearCubeProduct f
        ((affineCubeParameterEquiv σ) input).1
        ((affineCubeParameterEquiv σ) input).2 : Circle) : ℂ) by
    funext input
    rw [multilinearCubeProduct_translateCubeFamily]
    rfl]
  exact finiteComplexAvg_equiv (affineCubeParameterEquiv σ)
    (fun input => ((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ))

/-- Reindexed positive-dimensional cube product with the first direction separated. -/
def succReindexedCubeProduct {m q : ℕ}
    (f : (Fin (m + 1) → F2) → (Fin q → F2) → Circle)
    (hs : Fin m → Fin q → F2) (pair : (Fin q → F2) × (Fin q → F2)) : ℂ :=
  ((multilinearCubeProduct f pair.1 (Fin.cons pair.2 hs) : Circle) : ℂ)

/-- Exact first-coordinate decomposition of a positive-dimensional cube correlation. -/
theorem multilinearCubeCorrelation_succ {m q : ℕ}
    (f : (Fin (m + 1) → F2) → (Fin q → F2) → Circle) :
    multilinearCubeCorrelation f =
      finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
        finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct (cubeFamilySlice f 0) x hs : Circle) : ℂ)) *
        finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct (cubeFamilySlice f 1) x hs : Circle) : ℂ))) := by
  let lower : (Fin m → F2) → (Fin q → F2) → Circle := cubeFamilySlice f 0
  let upper : (Fin m → F2) → (Fin q → F2) → Circle := cubeFamilySlice f 1
  unfold multilinearCubeCorrelation
  calc
    finiteComplexAvg (fun input : (Fin q → F2) × (Fin (m + 1) → Fin q → F2) =>
        ((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ)) =
      finiteComplexAvg (fun input :
          (Fin m → Fin q → F2) × ((Fin q → F2) × (Fin q → F2)) =>
        ((multilinearCubeProduct f input.2.1 (Fin.cons input.2.2 input.1) : Circle) : ℂ)) := by
      rw [show (fun input : (Fin q → F2) × (Fin (m + 1) → Fin q → F2) =>
          ((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ)) =
        fun input => ((multilinearCubeProduct f
          ((affineCubeParameterSuccEquiv m q) input).2.1
          (Fin.cons ((affineCubeParameterSuccEquiv m q) input).2.2
            ((affineCubeParameterSuccEquiv m q) input).1) : Circle) : ℂ) by
        funext input
        congr 2
        ext j
        exact Fin.cases rfl (fun _ => rfl) j]
      exact finiteComplexAvg_equiv (affineCubeParameterSuccEquiv m q)
        (fun input =>
          ((multilinearCubeProduct f input.2.1 (Fin.cons input.2.2 input.1) : Circle) : ℂ))
    _ = finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
        finiteComplexAvg (fun pair : (Fin q → F2) × (Fin q → F2) =>
          ((multilinearCubeProduct lower pair.1 hs : Circle) : ℂ) *
            ((multilinearCubeProduct upper (pair.1 + pair.2) hs : Circle) : ℂ))) := by
      calc
        finiteComplexAvg (fun input :
            (Fin m → Fin q → F2) × ((Fin q → F2) × (Fin q → F2)) =>
          ((multilinearCubeProduct f input.2.1 (Fin.cons input.2.2 input.1) : Circle) : ℂ)) =
            finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
              finiteComplexAvg (fun pair : (Fin q → F2) × (Fin q → F2) =>
                ((multilinearCubeProduct f pair.1 (Fin.cons pair.2 hs) : Circle) : ℂ))) :=
          finiteComplexAvg_prod (succReindexedCubeProduct f)
        _ = finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
            finiteComplexAvg (fun pair : (Fin q → F2) × (Fin q → F2) =>
              ((multilinearCubeProduct lower pair.1 hs : Circle) : ℂ) *
                ((multilinearCubeProduct upper (pair.1 + pair.2) hs : Circle) : ℂ))) := by
          congr 1
          funext hs
          congr 1
          funext pair
          rw [← Circle.coe_mul]
          congr 1
          exact multilinearCubeProduct_succ f pair.1 pair.2 hs
    _ = finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
        finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct lower x hs : Circle) : ℂ)) *
        finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct upper x hs : Circle) : ℂ))) := by
      congr 1
      funext hs
      exact finiteComplexAvg_mul_add
        (fun x => ((multilinearCubeProduct lower x hs : Circle) : ℂ))
        (fun x => ((multilinearCubeProduct upper x hs : Circle) : ℂ))
    _ = finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
        finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct (cubeFamilySlice f 0) x hs : Circle) : ℂ)) *
        finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct (cubeFamilySlice f 1) x hs : Circle) : ℂ))) := by
      rfl

/-- Exact first-coordinate decomposition with a shared external parameter retained. -/
theorem parameterizedCubeCorrelation_succ
    {P : Type*} [Fintype P] {m q : ℕ}
    (f : P → (Fin (m + 1) → F2) → (Fin q → F2) → Circle) :
    parameterizedCubeCorrelation f =
      finiteComplexAvg (fun input : P × (Fin m → Fin q → F2) =>
        cubeSliceAverage (f input.1) 0 input.2 * cubeSliceAverage (f input.1) 1 input.2) := by
  unfold parameterizedCubeCorrelation
  rw [show (fun p => multilinearCubeCorrelation (f p)) =
      fun p => finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
        cubeSliceAverage (f p) 0 hs * cubeSliceAverage (f p) 1 hs) by
    funext p
    rw [multilinearCubeCorrelation_succ]
    rfl]
  exact (finiteComplexAvg_prod (fun p hs =>
    cubeSliceAverage (f p) 0 hs * cubeSliceAverage (f p) 1 hs)).symm

/-- The first Cauchy--Schwarz step discards the unit-bounded upper cube slice. -/
theorem norm_multilinearCubeCorrelation_succ_sq_le_lowerSliceEnergy {m q : ℕ}
    (f : (Fin (m + 1) → F2) → (Fin q → F2) → Circle) :
    ‖multilinearCubeCorrelation f‖ ^ 2 ≤
      Probability.avg (fun hs : Fin m → Fin q → F2 =>
        ‖finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct (cubeFamilySlice f 0) x hs : Circle) : ℂ))‖ ^ 2) := by
  rw [multilinearCubeCorrelation_succ]
  apply le_trans (norm_finiteComplexAvg_sq_le _)
  apply Probability.avg_le_avg
  intro hs
  let lowerAvg : ℂ := finiteComplexAvg (fun x : Fin q → F2 =>
    ((multilinearCubeProduct (cubeFamilySlice f 0) x hs : Circle) : ℂ))
  let upperAvg : ℂ := finiteComplexAvg (fun x : Fin q → F2 =>
    ((multilinearCubeProduct (cubeFamilySlice f 1) x hs : Circle) : ℂ))
  have hupper : ‖upperAvg‖ ≤ 1 := by
    apply norm_finiteComplexAvg_le_one_of_norm_le_one
    intro x
    simpa only [dist_zero_right] using
      (multilinearCubeProduct (cubeFamilySlice f 1) x hs).property.le
  rw [norm_mul, mul_pow]
  have hupperSq : ‖upperAvg‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg upperAvg]
  change ‖lowerAvg‖ ^ 2 * ‖upperAvg‖ ^ 2 ≤ ‖lowerAvg‖ ^ 2
  calc
    ‖lowerAvg‖ ^ 2 * ‖upperAvg‖ ^ 2 ≤ ‖lowerAvg‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hupperSq (sq_nonneg ‖lowerAvg‖)
    _ = ‖lowerAvg‖ ^ 2 := by rw [mul_one]

/-- Lower-slice energy is exactly the average complex correlation of its derivative families. -/
theorem lowerSliceEnergy_complex_eq_avg_derivativeCorrelation {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) :
    finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
      ((‖finiteComplexAvg (fun x : Fin q → F2 =>
        ((multilinearCubeProduct f x hs : Circle) : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      finiteComplexAvg (fun h : Fin q → F2 =>
        multilinearCubeCorrelation (derivativeCubeFamily f h)) := by
  calc
    finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
        ((‖finiteComplexAvg (fun x : Fin q → F2 =>
          ((multilinearCubeProduct f x hs : Circle) : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
        finiteComplexAvg (fun h : Fin q → F2 =>
          finiteComplexAvg (fun x : Fin q → F2 =>
            ((multilinearCubeProduct (derivativeCubeFamily f h) x hs : Circle) : ℂ)))) := by
      congr 1
      funext hs
      calc
        ((‖finiteComplexAvg (fun x : Fin q → F2 =>
            ((multilinearCubeProduct f x hs : Circle) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
          finiteComplexAvg (fun h : Fin q → F2 =>
            finiteComplexAvg (fun x : Fin q → F2 =>
              ((multiplicativeDerivative h
                (fun y => multilinearCubeProduct f y hs) x : Circle) : ℂ))) :=
          norm_finiteComplexAvg_circle_sq_eq_avg_derivative
            (fun x => multilinearCubeProduct f x hs)
        _ = finiteComplexAvg (fun h : Fin q → F2 =>
            finiteComplexAvg (fun x : Fin q → F2 =>
              ((multilinearCubeProduct (derivativeCubeFamily f h) x hs : Circle) : ℂ))) := by
          congr 1
          funext h
          congr 1
          funext x
          rw [multilinearCubeProduct_derivativeCubeFamily]
    _ = finiteComplexAvg (fun h : Fin q → F2 =>
        finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
          finiteComplexAvg (fun x : Fin q → F2 =>
            ((multilinearCubeProduct (derivativeCubeFamily f h) x hs : Circle) : ℂ)))) :=
      finiteComplexAvg_avg_comm _
    _ = finiteComplexAvg (fun h : Fin q → F2 =>
        multilinearCubeCorrelation (derivativeCubeFamily f h)) := by
      congr 1
      funext h
      unfold multilinearCubeCorrelation
      calc
        finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
            finiteComplexAvg (fun x : Fin q → F2 =>
              ((multilinearCubeProduct (derivativeCubeFamily f h) x hs : Circle) : ℂ))) =
          finiteComplexAvg (fun x : Fin q → F2 =>
            finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
              ((multilinearCubeProduct (derivativeCubeFamily f h) x hs : Circle) : ℂ))) :=
          finiteComplexAvg_avg_comm _
        _ = finiteComplexAvg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
            ((multilinearCubeProduct (derivativeCubeFamily f h) input.1 input.2 : Circle) : ℂ)) :=
          (finiteComplexAvg_prod (fun x hs =>
            ((multilinearCubeProduct (derivativeCubeFamily f h) x hs : Circle) : ℂ))).symm

/-- Shared-parameter lower-slice energy is the next parameterized derivative correlation. -/
theorem parameterizedLowerSliceEnergy_eq_derivativeCorrelation
    {P : Type*} [Fintype P] {m q : ℕ}
    (f : P → (Fin (m + 1) → F2) → (Fin q → F2) → Circle) :
    parameterizedLowerSliceEnergy f =
      parameterizedCubeCorrelation (derivativeLowerParameterFamily f) := by
  unfold parameterizedLowerSliceEnergy parameterizedCubeCorrelation
  calc
    finiteComplexAvg (fun input : P × (Fin m → Fin q → F2) =>
        ((‖cubeSliceAverage (f input.1) 0 input.2‖ ^ 2 : ℝ) : ℂ)) =
      finiteComplexAvg (fun p : P =>
        finiteComplexAvg (fun hs : Fin m → Fin q → F2 =>
          ((‖cubeSliceAverage (f p) 0 hs‖ ^ 2 : ℝ) : ℂ))) :=
      finiteComplexAvg_prod (fun p hs =>
        ((‖cubeSliceAverage (f p) 0 hs‖ ^ 2 : ℝ) : ℂ))
    _ = finiteComplexAvg (fun p : P =>
        finiteComplexAvg (fun h : Fin q → F2 =>
          multilinearCubeCorrelation
            (derivativeCubeFamily (cubeFamilySlice (f p) 0) h))) := by
      congr 1
      funext p
      exact lowerSliceEnergy_complex_eq_avg_derivativeCorrelation
        (cubeFamilySlice (f p) 0)
    _ = finiteComplexAvg (fun parameter : P × (Fin q → F2) =>
        multilinearCubeCorrelation (derivativeLowerParameterFamily f parameter)) := by
      rw [← finiteComplexAvg_prod]
      rfl

/--
One Cauchy--Schwarz step with all external derivative parameters retained inside
the shared complex average.  The next correlation is real and nonnegative because it is exactly
a squared lower-slice energy.
-/
theorem parameterizedCubeCorrelation_cauchySchwarzStep
    {P : Type*} [Fintype P] [Nonempty P] {m q : ℕ}
    (f : P → (Fin (m + 1) → F2) → (Fin q → F2) → Circle) :
    ‖parameterizedCubeCorrelation f‖ ^ 2 ≤
        (parameterizedCubeCorrelation (derivativeLowerParameterFamily f)).re ∧
      (parameterizedCubeCorrelation (derivativeLowerParameterFamily f)).im = 0 := by
  have hcs : ‖parameterizedCubeCorrelation f‖ ^ 2 ≤
      Probability.avg (fun input : P × (Fin m → Fin q → F2) =>
        ‖cubeSliceAverage (f input.1) 0 input.2‖ ^ 2) := by
    rw [parameterizedCubeCorrelation_succ]
    apply le_trans (norm_finiteComplexAvg_sq_le _)
    apply Probability.avg_le_avg
    intro input
    have hupper : ‖cubeSliceAverage (f input.1) 1 input.2‖ ≤ 1 := by
      unfold cubeSliceAverage
      apply norm_finiteComplexAvg_le_one_of_norm_le_one
      intro x
      simpa only [dist_zero_right] using
        (multilinearCubeProduct (cubeFamilySlice (f input.1) 1) x input.2).property.le
    rw [norm_mul, mul_pow]
    have hupperSq : ‖cubeSliceAverage (f input.1) 1 input.2‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (cubeSliceAverage (f input.1) 1 input.2)]
    calc
      ‖cubeSliceAverage (f input.1) 0 input.2‖ ^ 2 *
          ‖cubeSliceAverage (f input.1) 1 input.2‖ ^ 2 ≤
        ‖cubeSliceAverage (f input.1) 0 input.2‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hupperSq
            (sq_nonneg ‖cubeSliceAverage (f input.1) 0 input.2‖)
      _ = ‖cubeSliceAverage (f input.1) 0 input.2‖ ^ 2 := by rw [mul_one]
  have henergy := parameterizedLowerSliceEnergy_eq_derivativeCorrelation f
  have hreal := congrArg Complex.re henergy
  unfold parameterizedLowerSliceEnergy at hreal
  rw [finiteComplexAvg_re] at hreal
  change Probability.avg (fun input : P × (Fin m → Fin q → F2) =>
      ‖cubeSliceAverage (f input.1) 0 input.2‖ ^ 2) =
    (parameterizedCubeCorrelation (derivativeLowerParameterFamily f)).re at hreal
  have himaginary := congrArg Complex.im henergy
  unfold parameterizedLowerSliceEnergy at himaginary
  rw [finiteComplexAvg_im] at himaginary
  change Probability.avg (fun _input : P × (Fin m → Fin q → F2) => 0) =
    (parameterizedCubeCorrelation (derivativeLowerParameterFamily f)).im at himaginary
  rw [Probability.avg_const] at himaginary
  exact ⟨hcs.trans_eq hreal, himaginary.symm⟩

/-- Lower-slice energy is bounded by the average norm of derivative-family correlations. -/
theorem lowerSliceEnergy_le_avg_norm_derivativeCorrelation {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) :
    Probability.avg (fun hs : Fin m → Fin q → F2 =>
      ‖finiteComplexAvg (fun x : Fin q → F2 =>
        ((multilinearCubeProduct f x hs : Circle) : ℂ))‖ ^ 2) ≤
      Probability.avg (fun h : Fin q → F2 =>
        ‖multilinearCubeCorrelation (derivativeCubeFamily f h)‖) := by
  have hreal := congrArg Complex.re
    (lowerSliceEnergy_complex_eq_avg_derivativeCorrelation f)
  rw [finiteComplexAvg_re, finiteComplexAvg_re] at hreal
  change Probability.avg (fun hs : Fin m → Fin q → F2 =>
      ‖finiteComplexAvg (fun x : Fin q → F2 =>
        ((multilinearCubeProduct f x hs : Circle) : ℂ))‖ ^ 2) =
    Probability.avg (fun h : Fin q → F2 =>
      (multilinearCubeCorrelation (derivativeCubeFamily f h)).re) at hreal
  rw [hreal]
  apply Probability.avg_le_avg
  intro h
  exact Complex.re_le_norm _

/--
One Cauchy–Schwarz step with pointwise norms in the new direction: `‖Λ(f)‖²` is at most the
average over `h` of the norm of the cube correlation of the derivative in direction `h` of the
lower slice `cubeFamilySlice f 0`. Iterating this bound loses the cancellation in the outer
averages, so the generalized von Neumann inequality is proved with
`parameterizedCubeCorrelation_cauchySchwarzStep` instead.
-/
theorem norm_multilinearCubeCorrelation_succ_sq_le_avg_derivativeCorrelation {m q : ℕ}
    (f : (Fin (m + 1) → F2) → (Fin q → F2) → Circle) :
    ‖multilinearCubeCorrelation f‖ ^ 2 ≤
      Probability.avg (fun h : Fin q → F2 =>
        ‖multilinearCubeCorrelation
          (derivativeCubeFamily (cubeFamilySlice f 0) h)‖) := by
  exact (norm_multilinearCubeCorrelation_succ_sq_le_lowerSliceEnergy f).trans
    (lowerSliceEnergy_le_avg_norm_derivativeCorrelation (cubeFamilySlice f 0))

theorem multilinearCubeDefectSq_eq_two_sub_two_mul_correlation {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) :
    multilinearCubeDefectSq f = 2 - 2 * multilinearCubeCorrelationRe f := by
  unfold multilinearCubeDefectSq multilinearCubeCorrelationRe
  rw [show (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
      ‖((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ) - 1‖ ^ 2) =
      fun input => 2 - 2 *
        ((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ).re by
    funext input
    exact norm_circle_sub_one_sq _]
  rw [Probability.avg_sub]
  rw [Probability.avg_const]
  rw [Probability.avg_mul_left]

theorem one_sub_half_mul_lt_multilinearCubeCorrelationRe_of_defect_lt {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) (δ : ℝ)
    (hdefect : multilinearCubeDefectSq f < δ) :
    1 - δ / 2 < multilinearCubeCorrelationRe f := by
  rw [multilinearCubeDefectSq_eq_two_sub_two_mul_correlation] at hdefect
  linarith

theorem multilinearCubeCorrelationRe_le_one {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) :
    multilinearCubeCorrelationRe f ≤ 1 := by
  unfold multilinearCubeCorrelationRe
  calc
    Probability.avg (fun input : (Fin q → F2) × (Fin m → Fin q → F2) =>
        ((multilinearCubeProduct f input.1 input.2 : Circle) : ℂ).re) ≤
      Probability.avg (fun _input : (Fin q → F2) × (Fin m → Fin q → F2) => 1) := by
        apply Probability.avg_le_avg
        intro input
        apply le_trans (Complex.re_le_norm _)
        simpa only [dist_zero_right] using
          (multilinearCubeProduct f input.1 input.2).property.le
    _ = 1 := Probability.avg_const 1

/-- In dimension zero, the multilinear and single-function cube correlations coincide. -/
theorem multilinearCubeCorrelationRe_zero {q : ℕ}
    (f : (Fin 0 → F2) → (Fin q → F2) → Circle) (ω₀ : Fin 0 → F2) :
    multilinearCubeCorrelationRe f = gowersCubeCorrelationRe 0 q (f ω₀) := by
  unfold multilinearCubeCorrelationRe gowersCubeCorrelationRe multilinearCubeProduct
  apply congrArg Probability.avg
  funext input
  simp [affineCubePoint, affineCubeProduct]
  congr 3
  exact Subsingleton.elim _ _

/-- Gowers cube correlation satisfies the exact multiplicative-derivative recursion. -/
theorem gowersCubeCorrelationRe_succ (k q : ℕ) (f : (Fin q → F2) → Circle) :
    gowersCubeCorrelationRe (k + 1) q f =
      Probability.avg (fun h : Fin q → F2 =>
        gowersCubeCorrelationRe k q (multiplicativeDerivative h f)) := by
  have h := gowersCubeDefectSq_succ k q f
  rw [gowersCubeDefectSq_eq_two_sub_two_mul_correlation] at h
  simp_rw [gowersCubeDefectSq_eq_two_sub_two_mul_correlation] at h
  rw [Probability.avg_sub, Probability.avg_const, Probability.avg_mul_left] at h
  linarith

theorem gowersCubeCorrelationRe_zero (q : ℕ) (f : (Fin q → F2) → Circle) :
    gowersCubeCorrelationRe 0 q f = Probability.avg (fun x => (f x : ℂ).re) := by
  unfold gowersCubeCorrelationRe
  rw [show (fun input : (Fin q → F2) × (Fin 0 → Fin q → F2) =>
      ((affineCubeProduct (List.ofFn input.2) f input.1 : Circle) : ℂ).re) =
    fun input => (f input.1 : ℂ).re by
      funext input
      simp [affineCubeProduct]]
  exact Probability.avg_product_right_const (fun x => (f x : ℂ).re)

/-- Parameterized generalized von Neumann inequality with the real-positive moment invariant. -/
theorem parameterizedCubeCorrelation_norm_pow_card_le_avg_gowers
    {P : Type*} [Fintype P] [Nonempty P] (m q : ℕ)
    (f : P → (Fin m → F2) → (Fin q → F2) → Circle)
    (hbase : m = 0 →
      (parameterizedCubeCorrelation f).im = 0 ∧
        0 ≤ (parameterizedCubeCorrelation f).re) :
    ‖parameterizedCubeCorrelation f‖ ^ Fintype.card (Fin m → F2) ≤
      Probability.avg (fun p => gowersCubeCorrelationRe m q (f p 0)) := by
  induction m generalizing P with
  | zero =>
      obtain ⟨himaginary, hreal⟩ := hbase rfl
      have hnorm : ‖parameterizedCubeCorrelation f‖ =
          (parameterizedCubeCorrelation f).re :=
        norm_complex_eq_re_of_im_eq_zero_of_nonneg _ himaginary hreal
      have hterminal : Probability.avg (fun p => gowersCubeCorrelationRe 0 q (f p 0)) =
          (parameterizedCubeCorrelation f).re := by
        rw [show (fun p => gowersCubeCorrelationRe 0 q (f p 0)) =
            fun p => (multilinearCubeCorrelation (f p)).re by
          funext p
          rw [multilinearCubeCorrelation_re]
          exact (multilinearCubeCorrelationRe_zero (f p) 0).symm]
        exact (finiteComplexAvg_re (fun p => multilinearCubeCorrelation (f p))).symm
      rw [show Fintype.card (Fin 0 → F2) = 1 by simp]
      rw [pow_one, hnorm, hterminal]
  | succ m ih =>
      let nextFamily := derivativeLowerParameterFamily f
      let nextCorrelation := parameterizedCubeCorrelation nextFamily
      have hstep := parameterizedCubeCorrelation_cauchySchwarzStep f
      have hnextImaginary : nextCorrelation.im = 0 := hstep.2
      have hnextReal : 0 ≤ nextCorrelation.re := by
        exact (sq_nonneg ‖parameterizedCubeCorrelation f‖).trans hstep.1
      have hnextNorm : ‖nextCorrelation‖ = nextCorrelation.re :=
        norm_complex_eq_re_of_im_eq_zero_of_nonneg _ hnextImaginary hnextReal
      have hsquare : ‖parameterizedCubeCorrelation f‖ ^ 2 ≤ ‖nextCorrelation‖ := by
        rw [hnextNorm]
        exact hstep.1
      have hinduction := ih nextFamily (fun _ => ⟨hnextImaginary, hnextReal⟩)
      have hpower : (‖parameterizedCubeCorrelation f‖ ^ 2) ^
          Fintype.card (Fin m → F2) ≤
          ‖nextCorrelation‖ ^ Fintype.card (Fin m → F2) :=
        pow_le_pow_left₀ (sq_nonneg _) hsquare _
      have hcard : Fintype.card (Fin (m + 1) → F2) =
          2 * Fintype.card (Fin m → F2) := by
        rw [Fintype.card_congr (cubeVertexSuccEquiv m)]
        simp
      have hterminal :
          Probability.avg (fun parameter : P × (Fin q → F2) =>
            gowersCubeCorrelationRe m q (nextFamily parameter 0)) =
          Probability.avg (fun p : P => gowersCubeCorrelationRe (m + 1) q (f p 0)) := by
        have hnextZero : ∀ p h, nextFamily (p, h) 0 =
            multiplicativeDerivative h (f p 0) := by
          intro p h
          funext x
          change multiplicativeDerivative h (f p (Fin.cons 0 0)) x =
            multiplicativeDerivative h (f p 0) x
          have hzeroVertex :
              (Fin.cons (0 : F2) (0 : Fin m → F2) : Fin (m + 1) → F2) = 0 := by
            funext i
            exact Fin.cases rfl (fun _ => rfl) i
          rw [hzeroVertex]
        calc
          Probability.avg (fun parameter : P × (Fin q → F2) =>
              gowersCubeCorrelationRe m q (nextFamily parameter 0)) =
            Probability.avg (fun parameter : P × (Fin q → F2) =>
              gowersCubeCorrelationRe m q
                (multiplicativeDerivative parameter.2 (f parameter.1 0))) := by
              apply congrArg Probability.avg
              funext parameter
              rw [hnextZero]
          _ = Probability.avg (fun p : P => Probability.avg (fun h : Fin q → F2 =>
              gowersCubeCorrelationRe m q (multiplicativeDerivative h (f p 0)))) :=
            Probability.avg_prod_eq_avg_avg (fun p : P => fun h : Fin q → F2 =>
              gowersCubeCorrelationRe m q (multiplicativeDerivative h (f p 0)))
          _ = Probability.avg (fun p : P => gowersCubeCorrelationRe (m + 1) q (f p 0)) := by
            apply congrArg Probability.avg
            funext p
            rw [gowersCubeCorrelationRe_succ]
      rw [hcard, pow_mul]
      exact hpower.trans (hinduction.trans_eq hterminal)

/--
The generalized von Neumann inequality for the multilinear affine-cube average. If the real cube
correlation of the family `f` is nonnegative, its `2^m`-th power is at most the Gowers cube
correlation of any chosen vertex function `f ω₀`; this is repeated Cauchy–Schwarz in the
basepoint and the `m` direction variables.

The proof first translates `ω₀` to the zero vertex. An induction on parameterized complex
correlations then keeps every derivative direction inside the shared outer average, so that the
final moment is exactly the Gowers correlation recursion.
-/
theorem multilinearCubeCorrelationRe_pow_card_le_gowersCubeCorrelationRe {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) (ω₀ : Fin m → F2)
    (hcorrelation : 0 ≤ multilinearCubeCorrelationRe f) :
    multilinearCubeCorrelationRe f ^ Fintype.card (Fin m → F2) ≤
      gowersCubeCorrelationRe m q (f ω₀) := by
  by_cases hm : m = 0
  · subst m
    rw [multilinearCubeCorrelationRe_zero f ω₀]
    simp
  · let translated := translateCubeFamily f ω₀
    have htranslatedZero : translated 0 = f ω₀ := by
      funext x
      simp [translated, translateCubeFamily]
    have htranslatedCorrelation :
        multilinearCubeCorrelation translated = multilinearCubeCorrelation f :=
      multilinearCubeCorrelation_translateCubeFamily f ω₀
    have hnormGowers : ‖multilinearCubeCorrelation f‖ ^ Fintype.card (Fin m → F2) ≤
        gowersCubeCorrelationRe m q (f ω₀) := by
      rw [← htranslatedCorrelation, ← htranslatedZero]
      let unitFamily : Unit → (Fin m → F2) → (Fin q → F2) → Circle :=
        fun _ => translated
      have hbound := parameterizedCubeCorrelation_norm_pow_card_le_avg_gowers m q unitFamily
        (fun hmzero => (hm hmzero).elim)
      have hparameterCorrelation : parameterizedCubeCorrelation unitFamily =
          multilinearCubeCorrelation translated := by
        unfold parameterizedCubeCorrelation unitFamily
        exact finiteComplexAvg_const _
      have hterminal : Probability.avg (fun u : Unit =>
          gowersCubeCorrelationRe m q (unitFamily u 0)) =
          gowersCubeCorrelationRe m q (translated 0) := by
        change Probability.avg (fun _u : Unit =>
          gowersCubeCorrelationRe m q (translated 0)) = _
        exact Probability.avg_const _
      rw [hparameterCorrelation, hterminal] at hbound
      exact hbound
    have hrealNorm : multilinearCubeCorrelationRe f ≤ ‖multilinearCubeCorrelation f‖ := by
      rw [← multilinearCubeCorrelation_re]
      exact Complex.re_le_norm _
    exact (pow_le_pow_left₀ hcorrelation hrealNorm _).trans hnormGowers

/-- Near-maximal multilinear correlation forces every vertex function to have small Gowers
cube defect, with the sharp elementary loss equal to the number of cube vertices. -/
theorem gowersCubeDefectSq_le_card_mul_multilinearCubeDefectSq {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle)
    (hdefect : multilinearCubeDefectSq f ≤ 2) (ω₀ : Fin m → F2) :
    gowersCubeDefectSq m q (f ω₀) ≤
      (Fintype.card (Fin m → F2) : ℝ) * multilinearCubeDefectSq f := by
  let correlation := multilinearCubeCorrelationRe f
  have hcorrelation : 0 ≤ correlation := by
    rw [multilinearCubeDefectSq_eq_two_sub_two_mul_correlation] at hdefect
    dsimp [correlation]
    linarith
  have hcorrelationLower : (-1 : ℝ) ≤ correlation := by linarith
  have hcs : correlation ^ Fintype.card (Fin m → F2) ≤
      gowersCubeCorrelationRe m q (f ω₀) :=
    multilinearCubeCorrelationRe_pow_card_le_gowersCubeCorrelationRe f ω₀ hcorrelation
  have hbernoulli :
      1 + (Fintype.card (Fin m → F2) : ℝ) * (correlation - 1) ≤
        correlation ^ Fintype.card (Fin m → F2) :=
    one_add_mul_sub_le_pow hcorrelationLower _
  rw [gowersCubeDefectSq_eq_two_sub_two_mul_correlation]
  rw [multilinearCubeDefectSq_eq_two_sub_two_mul_correlation]
  dsimp [correlation] at hcs hbernoulli ⊢
  nlinarith

/-- Individually close degree-`d` models have a scalar multilinear cube product. -/
theorem multilinearCubePhase_eq_const_of_close {m q d : ℕ}
    (f ψ : (Fin m → F2) → (Fin q → F2) → Circle)
    (hdegree : ∀ ω, PhaseDegreeAtMost d (ψ ω))
    (vertexError cubeError : ℝ)
    (hvertex : ∀ ω, phaseL2DistanceSq (f ω) (ψ ω) ≤ vertexError)
    (hcube : multilinearCubeDefectSq f ≤ cubeError)
    (hsmall :
      2 * ((Fintype.card (Fin m → F2) : ℝ) *
        ((Fintype.card (Fin m → F2) : ℝ) * vertexError)) +
          2 * cubeError < phaseSeparationThresholdSq d) :
    ∃ c : Circle, multilinearCubePhase ψ = fun _ => c := by
  have hsum : (∑ ω : Fin m → F2, phaseL2DistanceSq (f ω) (ψ ω)) ≤
      (Fintype.card (Fin m → F2) : ℝ) * vertexError := by
    calc
      (∑ ω : Fin m → F2, phaseL2DistanceSq (f ω) (ψ ω)) ≤
          ∑ _ω : Fin m → F2, vertexError := by
        apply Finset.sum_le_sum
        intro ω hω
        exact hvertex ω
      _ = (Fintype.card (Fin m → F2) : ℝ) * vertexError := by
        simp [nsmul_eq_mul]
  have hmodelDistance :
      phaseL2DistanceSq (multilinearCubePhase f) (multilinearCubePhase ψ) ≤
        (Fintype.card (Fin m → F2) : ℝ) *
          ((Fintype.card (Fin m → F2) : ℝ) * vertexError) := by
    apply le_trans (phaseL2DistanceSq_multilinearCubePhase_le f ψ)
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have honeDistance : phaseL2DistanceSq (multilinearCubePhase f) (fun _ => 1) =
      multilinearCubeDefectSq f := by
    rfl
  have hclose : phaseL2DistanceSq (multilinearCubePhase ψ) (fun _ => 1) <
      phaseSeparationThresholdSq d := by
    apply lt_of_le_of_lt
      (phaseL2DistanceSq_le_two_add_two (multilinearCubePhase ψ)
        (multilinearCubePhase f) (fun _ => 1))
    rw [phaseL2DistanceSq_comm (multilinearCubePhase ψ) (multilinearCubePhase f)]
    rw [honeDistance]
    nlinarith
  exact phaseDegreeAtMost_constant_of_close d (multilinearCubePhase ψ)
    (phaseDegreeAtMost_multilinearCubePhase ψ hdegree) hclose

/-- Multiply one vertex function in a multilinear cube family by a constant phase. -/
def rescaleCubeVertex {m q : ℕ}
    (ψ : (Fin m → F2) → (Fin q → F2) → Circle)
    (ω₀ : Fin m → F2) (c : Circle) :
    (Fin m → F2) → (Fin q → F2) → Circle :=
  fun ω x => if ω₀ = ω then c * ψ ω x else ψ ω x

/-- A one-vertex scalar gauge preserves every common phase-degree bound. -/
theorem phaseDegreeAtMost_rescaleCubeVertex {m q d : ℕ}
    (ψ : (Fin m → F2) → (Fin q → F2) → Circle)
    (hψ : ∀ ω, PhaseDegreeAtMost d (ψ ω))
    (ω₀ : Fin m → F2) (c : Circle) :
    ∀ ω, PhaseDegreeAtMost d (rescaleCubeVertex ψ ω₀ c ω) := by
  intro ω
  by_cases hω : ω₀ = ω
  · subst ω
    have hfun : rescaleCubeVertex ψ ω₀ c ω₀ = fun x => c * ψ ω₀ x := by
      funext x
      simp [rescaleCubeVertex]
    rw [hfun]
    exact phaseDegreeAtMost_const_mul (hψ ω₀) c
  · have hfun : rescaleCubeVertex ψ ω₀ c ω = ψ ω := by
      funext x
      simp [rescaleCubeVertex, hω]
    rw [hfun]
    exact hψ ω

/-- Rescaling one vertex multiplies every multilinear cube product by that scalar. -/
theorem multilinearCubeProduct_rescaleCubeVertex {m q : ℕ}
    (ψ : (Fin m → F2) → (Fin q → F2) → Circle)
    (ω₀ : Fin m → F2) (c : Circle)
    (x : Fin q → F2) (hs : Fin m → Fin q → F2) :
    multilinearCubeProduct (rescaleCubeVertex ψ ω₀ c) x hs =
      c * multilinearCubeProduct ψ x hs := by
  classical
  unfold multilinearCubeProduct
  calc
    ∏ ω, rescaleCubeVertex ψ ω₀ c ω (affineCubePoint x hs ω) =
        ∏ ω, (if ω₀ = ω then c else 1) * ψ ω (affineCubePoint x hs ω) := by
      apply Finset.prod_congr rfl
      intro ω hω
      by_cases h : ω₀ = ω <;> simp [rescaleCubeVertex, h]
    _ = (∏ ω, if ω₀ = ω then c else 1) *
        ∏ ω, ψ ω (affineCubePoint x hs ω) := by
      rw [Finset.prod_mul_distrib]
    _ = c * ∏ ω, ψ ω (affineCubePoint x hs ω) := by
      rw [Fintype.prod_ite_eq]

/-- The distance of a constant cube phase from one is its squared chordal distance. -/
theorem multilinearCubePhase_const_distance {m q : ℕ}
    (ψ : (Fin m → F2) → (Fin q → F2) → Circle) (c : Circle)
    (hc : multilinearCubePhase ψ = fun _ => c) :
    phaseL2DistanceSq (multilinearCubePhase ψ) (fun _ => 1) =
      ‖(c : ℂ) - 1‖ ^ 2 := by
  rw [hc]
  unfold phaseL2DistanceSq
  change Probability.avg (fun _input : (Fin q → F2) × (Fin m → Fin q → F2) =>
    ‖(c : ℂ) - 1‖ ^ 2) = ‖(c : ℂ) - 1‖ ^ 2
  exact Probability.avg_const _

/-- Correct a scalar cube product by rescaling the zero vertex. -/
theorem rescaleCubeVertex_inv_has_exact_product {m q : ℕ}
    (ψ : (Fin m → F2) → (Fin q → F2) → Circle) (c : Circle)
    (hc : multilinearCubePhase ψ = fun _ => c) :
    ∀ x hs, multilinearCubeProduct
      (rescaleCubeVertex ψ 0 c⁻¹) x hs = 1 := by
  intro x hs
  rw [multilinearCubeProduct_rescaleCubeVertex]
  have hvalue := congrFun hc (x, hs)
  change multilinearCubeProduct ψ x hs = c at hvalue
  rw [hvalue]
  simp

/-- Rescaling the zero vertex by the inverse residual scalar has controlled vertex error. -/
theorem phaseL2DistanceSq_rescaleCubeVertex_inv_le {m q : ℕ}
    (f ψ : (Fin m → F2) → (Fin q → F2) → Circle) (c : Circle)
    (vertexError scalarError : ℝ) (hscalarError : 0 ≤ scalarError)
    (hvertex : ∀ ω, phaseL2DistanceSq (f ω) (ψ ω) ≤ vertexError)
    (hc : ‖(c : ℂ) - 1‖ ^ 2 ≤ scalarError) :
    ∀ ω, phaseL2DistanceSq (f ω) (rescaleCubeVertex ψ 0 c⁻¹ ω) ≤
      2 * vertexError + 2 * scalarError := by
  intro ω
  have hcorrection : phaseL2DistanceSq (ψ ω) (rescaleCubeVertex ψ 0 c⁻¹ ω) ≤
      scalarError := by
    by_cases hω : 0 = ω
    · subst ω
      have hinvNorm : ‖((c⁻¹ : Circle) : ℂ) - 1‖ = ‖(c : ℂ) - 1‖ := by
        calc
          ‖((c⁻¹ : Circle) : ℂ) - 1‖ = ‖(1 : ℂ) - (c : ℂ)‖ := by
            simpa using norm_phase_mul_inv_sub_one 1 c
          _ = ‖(c : ℂ) - 1‖ := norm_sub_rev _ _
      rw [show rescaleCubeVertex ψ 0 c⁻¹ 0 = fun x => c⁻¹ * ψ 0 x by
        funext x
        simp [rescaleCubeVertex]]
      rw [phaseL2DistanceSq_comm]
      rw [phaseL2DistanceSq_const_mul_self, hinvNorm]
      exact hc
    · rw [show rescaleCubeVertex ψ 0 c⁻¹ ω = ψ ω by
        funext x
        simp [rescaleCubeVertex, hω]]
      rw [phaseL2DistanceSq_self]
      exact hscalarError
  apply le_trans (phaseL2DistanceSq_le_two_add_two (f ω) (ψ ω)
    (rescaleCubeVertex ψ 0 c⁻¹ ω))
  nlinarith [hvertex ω]

theorem multilinearCubeDefectSq_nonneg {m q : ℕ}
    (f : (Fin m → F2) → (Fin q → F2) → Circle) :
    0 ≤ multilinearCubeDefectSq f := by
  unfold multilinearCubeDefectSq
  apply Probability.avg_nonneg
  intro input
  positivity

/--
**Lemma 3.3** (compatible multilinear cube stability), in `ε`–`δ` form. For every `d` and
`ε > 0` there is `δ > 0` such that, for every `q`, a family `f_ω : F₂^q → S¹` indexed by
`ω ∈ F₂^{d+1}` with multilinear cube defect less than `δ` has models `ψ_ω` of phase degree at
most `d`, each within squared distance `ε` of `f_ω`, whose multilinear cube product is
identically one.

The proof combines `gowersCubeDefectSq_le_card_mul_multilinearCubeDefectSq` (from the
generalized von Neumann inequality), single-function stability (`dimensionFreePhaseStability`),
bounded-degree phase separation (`multilinearCubePhase_eq_const_of_close`), and a scalar
correction of the zero vertex (`rescaleCubeVertex_inv_has_exact_product`).
-/
theorem compatibleMultilinearCubeStability (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℕ) (f : (Fin (d + 1) → F2) → (Fin q → F2) → Circle),
        multilinearCubeDefectSq f < δ →
          ∃ ψ : (Fin (d + 1) → F2) → (Fin q → F2) → Circle,
            (∀ ω, PhaseDegreeAtMost d (ψ ω)) ∧
            (∀ ω, phaseL2DistanceSq (f ω) (ψ ω) < ε) ∧
            (∀ x hs, multilinearCubeProduct ψ x hs = 1) := by
  let N : ℝ := Fintype.card (Fin (d + 1) → F2)
  have hN : 0 < N := by
    dsimp [N]
    positivity
  let τ : ℝ := min (ε / 16) (phaseSeparationThresholdSq d / 16)
  have hτ : 0 < τ := by
    dsimp [τ]
    exact lt_min (div_pos hε (by norm_num))
      (div_pos (phaseSeparationThresholdSq_pos d) (by norm_num))
  have hτEpsilon : τ ≤ ε / 16 := by
    dsimp [τ]
    exact min_le_left _ _
  have hτSeparation : τ ≤ phaseSeparationThresholdSq d / 16 := by
    dsimp [τ]
    exact min_le_right _ _
  let vertexError : ℝ := τ / (N * N + 1)
  have hdenominator : 0 < N * N + 1 := by positivity
  have hvertexError : 0 < vertexError := div_pos hτ hdenominator
  have hvertexErrorLe : vertexError ≤ τ := by
    dsimp [vertexError]
    apply (div_le_iff₀ hdenominator).2
    nlinarith [sq_nonneg N]
  have hscaledVertexError : N * (N * vertexError) ≤ τ := by
    dsimp [vertexError]
    rw [show N * (N * (τ / (N * N + 1))) =
      (N * N * τ) / (N * N + 1) by ring]
    apply (div_le_iff₀ hdenominator).2
    nlinarith [sq_nonneg N]
  obtain ⟨η, hη, hsingle⟩ := dimensionFreePhaseStability d vertexError hvertexError
  let δ : ℝ := min (τ / 4) (η / (2 * N))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (div_pos hτ (by norm_num)) (div_pos hη (mul_pos (by norm_num) hN))
  have hδτ : δ ≤ τ / 4 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδη : δ ≤ η / (2 * N) := by
    dsimp [δ]
    exact min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro q f hf
  have hdefectTwo : multilinearCubeDefectSq f ≤ 2 := by
    have hthreshold := phaseSeparationThresholdSq_le_two d
    nlinarith
  have hgowers : ∀ ω, gowersCubeDefectSq (d + 1) q (f ω) < η := by
    intro ω
    have htransfer := gowersCubeDefectSq_le_card_mul_multilinearCubeDefectSq
      f hdefectTwo ω
    have hbelow : N * multilinearCubeDefectSq f < N * δ := by
      exact mul_lt_mul_of_pos_left hf hN
    have hδscaled : N * δ ≤ η / 2 := by
      have h := (le_div_iff₀ (mul_pos (by norm_num) hN)).mp hδη
      nlinarith
    dsimp [N] at hbelow hδscaled
    exact lt_of_le_of_lt htransfer (by nlinarith)
  have hmodels : ∀ ω, ∃ ψω : (Fin q → F2) → Circle,
      PhaseDegreeAtMost d ψω ∧ phaseL2DistanceSq (f ω) ψω < vertexError := by
    intro ω
    exact hsingle q (f ω) (hgowers ω)
  choose ψ hψDegree hψClose using hmodels
  have hψCloseLe : ∀ ω, phaseL2DistanceSq (f ω) (ψ ω) ≤ vertexError := by
    intro ω
    exact (hψClose ω).le
  have hseparation :
      2 * ((Fintype.card (Fin (d + 1) → F2) : ℝ) *
        ((Fintype.card (Fin (d + 1) → F2) : ℝ) * vertexError)) +
          2 * δ < phaseSeparationThresholdSq d := by
    change 2 * (N * (N * vertexError)) + 2 * δ < phaseSeparationThresholdSq d
    have hthresholdPos := phaseSeparationThresholdSq_pos d
    nlinarith
  obtain ⟨c, hc⟩ := multilinearCubePhase_eq_const_of_close f ψ hψDegree
    vertexError δ hψCloseLe hf.le hseparation
  let scalarError : ℝ := 2 * (N * (N * vertexError)) + 2 * δ
  have hscalarError : 0 ≤ scalarError := by
    dsimp [scalarError]
    positivity
  have hsum : (∑ ω : Fin (d + 1) → F2,
      phaseL2DistanceSq (f ω) (ψ ω)) ≤ N * vertexError := by
    calc
      (∑ ω : Fin (d + 1) → F2, phaseL2DistanceSq (f ω) (ψ ω)) ≤
          ∑ _ω : Fin (d + 1) → F2, vertexError := by
        apply Finset.sum_le_sum
        intro ω hω
        exact hψCloseLe ω
      _ = N * vertexError := by simp [N, nsmul_eq_mul]
  have hmodelDistance :
      phaseL2DistanceSq (multilinearCubePhase f) (multilinearCubePhase ψ) ≤
        N * (N * vertexError) := by
    apply le_trans (phaseL2DistanceSq_multilinearCubePhase_le f ψ)
    change (Fintype.card (Fin (d + 1) → F2) : ℝ) *
      (∑ ω : Fin (d + 1) → F2, phaseL2DistanceSq (f ω) (ψ ω)) ≤
        N * (N * vertexError)
    change N * (∑ ω : Fin (d + 1) → F2,
      phaseL2DistanceSq (f ω) (ψ ω)) ≤ N * (N * vertexError)
    exact mul_le_mul_of_nonneg_left hsum hN.le
  have hconstantDistance :
      phaseL2DistanceSq (multilinearCubePhase ψ) (fun _ => 1) ≤ scalarError := by
    apply le_trans (phaseL2DistanceSq_le_two_add_two (multilinearCubePhase ψ)
      (multilinearCubePhase f) (fun _ => 1))
    rw [phaseL2DistanceSq_comm (multilinearCubePhase ψ) (multilinearCubePhase f)]
    change 2 * phaseL2DistanceSq (multilinearCubePhase f) (multilinearCubePhase ψ) +
      2 * multilinearCubeDefectSq f ≤ scalarError
    dsimp [scalarError]
    nlinarith
  have hcError : ‖(c : ℂ) - 1‖ ^ 2 ≤ scalarError := by
    rw [← multilinearCubePhase_const_distance ψ c hc]
    exact hconstantDistance
  let corrected := rescaleCubeVertex ψ 0 c⁻¹
  have hfinalNumeric : 2 * vertexError + 2 * scalarError < ε := by
    dsimp [scalarError]
    nlinarith
  refine ⟨corrected, phaseDegreeAtMost_rescaleCubeVertex ψ hψDegree 0 c⁻¹, ?_, ?_⟩
  · intro ω
    apply lt_of_le_of_lt
      (phaseL2DistanceSq_rescaleCubeVertex_inv_le f ψ c vertexError scalarError
        hscalarError hψCloseLe hcError ω)
    exact hfinalNumeric
  · exact rescaleCubeVertex_inv_has_exact_product ψ c hc

/-- Coordinate normal selecting the affine hyperplane of vectors whose `i`-th bit is one. -/
def coordinateFlatNormal {n : ℕ} (i : Fin (n + 1)) : NonzeroVector (n + 1) :=
  ⟨Pi.single i 1, by
    intro h
    have hi := congrFun h i
    simp at hi⟩

/-- Insert a fixed one at coordinate `i`, parametrizing the coordinate affine hyperplane. -/
def coordinateFlatVertex {n : ℕ} (i : Fin (n + 1))
    (ω : Fin n → F2) : NonzeroVector (n + 1) :=
  ⟨i.insertNth (1 : F2) ω, by
    intro h
    have hi := congrFun h i
    simp at hi⟩

theorem coordinateFlatVertex_mem_activeRowRulings {n : ℕ}
    (i : Fin (n + 1)) (ω : Fin n → F2) :
    coordinateFlatVertex i ω ∈ activeRowRulings (coordinateFlatNormal i).1 := by
  simp [activeRowRulings, coordinateFlatVertex, coordinateFlatNormal]

/-- The active rulings of a coordinate flat are exactly a binary `(n)`-cube. -/
def coordinateActiveRulingEquiv {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → F2) ≃
      {u : NonzeroVector (n + 1) //
        u ∈ activeRowRulings (coordinateFlatNormal i).1} where
  toFun ω := ⟨coordinateFlatVertex i ω, coordinateFlatVertex_mem_activeRowRulings i ω⟩
  invFun u := i.removeNth u.1.1
  left_inv ω := by simp [coordinateFlatVertex]
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    change i.insertNth 1 (i.removeNth u.1.1) = u.1.1
    have hui : u.1.1 i = 1 := by
      simpa [activeRowRulings, coordinateFlatNormal] using u.2
    rw [← hui]
    exact Fin.insertNth_self_removeNth i u.1.1

/-- Split a matrix into its `i`-th row and all complementary rows. -/
def coordinateMatrixParameterEquiv {n q : ℕ} (i : Fin (n + 1)) :
    MatrixSpace (n + 1) q ≃ ((Fin q → F2) × (Fin n → Fin q → F2)) :=
  (Fin.insertNthEquiv (fun _ => Fin q → F2) i).symm

/-- Coordinate-flat row readouts are precisely affine-cube points. -/
theorem rowReadout_coordinateFlatVertex {n q : ℕ}
    (i : Fin (n + 1)) (ω : Fin n → F2) (T : MatrixSpace (n + 1) q) :
    rowReadout (coordinateFlatVertex i ω).1 T =
      affineCubePoint ((coordinateMatrixParameterEquiv i) T).1
        ((coordinateMatrixParameterEquiv i) T).2 ω := by
  have hparams : (coordinateMatrixParameterEquiv i) T =
      (T i, fun k => T (i.succAbove k)) := by
    exact Fin.insertNthEquiv_symm_apply (fun _ => Fin q → F2) i T
  rw [hparams]
  ext j
  simp only [rowReadout_apply, affineCubePoint, Finset.sum_apply, Pi.add_apply]
  change (∑ k, (@Fin.insertNth n (fun _ : Fin (n + 1) => F2)
      i (1 : F2) ω) k * T k j) = T i j + ∑ k, ω k * T (i.succAbove k) j
  rw [← Fin.sum_insertNth i (T i j) (fun k => ω k * T (i.succAbove k) j)]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hki : k = i
  · subst k
    simp
  · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
    simp

/-- A chosen nonzero coordinate of a nonzero binary vector. -/
noncomputable def nonzeroVectorPivot {p : ℕ} (u : NonzeroVector p) : Fin p :=
  Classical.choose (Function.ne_iff.mp u.2)

theorem nonzeroVectorPivot_ne_zero {p : ℕ} (u : NonzeroVector p) :
    u.1 (nonzeroVectorPivot u) ≠ 0 :=
  Classical.choose_spec (Function.ne_iff.mp u.2)

theorem nonzeroVectorPivot_eq_one {p : ℕ} (u : NonzeroVector p) :
    u.1 (nonzeroVectorPivot u) = 1 := by
  rcases f2_eq_zero_or_one (u.1 (nonzeroVectorPivot u)) with hzero | hone
  · exact (nonzeroVectorPivot_ne_zero u hzero).elim
  · exact hone

/-- Removing the pivot coordinate and reinserting one reconstructs the nonzero vector. -/
theorem coordinateFlatVertex_removePivot {n : ℕ} (u : NonzeroVector (n + 1)) :
    coordinateFlatVertex (nonzeroVectorPivot u)
      ((nonzeroVectorPivot u).removeNth u.1) = u := by
  apply Subtype.ext
  change (nonzeroVectorPivot u).insertNth 1
    ((nonzeroVectorPivot u).removeNth u.1) = u.1
  rw [← nonzeroVectorPivot_eq_one u]
  exact Fin.insertNth_self_removeNth (nonzeroVectorPivot u) u.1

/-- A derivative phase system indexed by nonzero row directions and readout directions. -/
abbrev PhaseSystem (p q : ℕ) :=
  NonzeroVector p → (Fin q → F2) → (Fin q → F2) → Circle

/-- Product appearing in one flat equation of a phase system. -/
def phaseSystemFlatProduct {p q : ℕ} (Φ : PhaseSystem p q)
    (a : NonzeroVector p) (t : Fin q → F2) (T : MatrixSpace p q) : Circle :=
  ∏ u ∈ activeRowRulings a.1, Φ u t (rowReadout u.1 T)

/-- A flat product of degree-`n` phase models is itself a degree-`n` phase. -/
theorem phaseDegreeAtMost_phaseSystemFlatProduct {p q n : ℕ}
    (Ψ : PhaseSystem p q) (hdegree : ∀ u t, PhaseDegreeAtMost n (Ψ u t))
    (a : NonzeroVector p) (t : Fin q → F2) :
    PhaseDegreeAtMost n (phaseSystemFlatProduct Ψ a t) := by
  unfold phaseSystemFlatProduct
  apply phaseDegreeAtMost_finset_prod (activeRowRulings a.1)
    (fun u T => Ψ u t (rowReadout u.1 T))
  intro u hu
  change PhaseDegreeAtMost n
    (pullbackPhase (rowReadoutLinear u.1).toAddMonoidHom (Ψ u t))
  exact (hdegree u t).pullback (rowReadoutLinear u.1).toAddMonoidHom

/-- Squared telescoping for products of two finite families of unit phases. -/
theorem norm_circle_finset_prod_sub_sq_le_card_mul_sum {ι : Type*}
    (s : Finset ι) (f ψ : ι → Circle) :
    ‖((∏ i ∈ s, f i : Circle) : ℂ) - ((∏ i ∈ s, ψ i : Circle) : ℂ)‖ ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, ‖(f i : ℂ) - (ψ i : ℂ)‖ ^ 2 := by
  let error : ι → ℝ := fun i => ‖(f i : ℂ) - (ψ i : ℂ)‖
  have hnorm : ‖((∏ i ∈ s, f i : Circle) : ℂ) -
      ((∏ i ∈ s, ψ i : Circle) : ℂ)‖ ≤ ∑ i ∈ s, error i :=
    norm_circle_finset_prod_sub_le_sum s f ψ
  have hsumNonneg : 0 ≤ ∑ i ∈ s, error i := by positivity
  calc
    ‖((∏ i ∈ s, f i : Circle) : ℂ) - ((∏ i ∈ s, ψ i : Circle) : ℂ)‖ ^ 2 ≤
        (∑ i ∈ s, error i) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hsumNonneg).2 hnorm
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, error i ^ 2 := by
      exact sq_sum_le_card_mul_sum_sq
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖(f i : ℂ) - (ψ i : ℂ)‖ ^ 2 := rfl

/-- A nonzero row readout sends the uniform matrix distribution to the uniform row distribution. -/
theorem avg_comp_rowReadout {p q : ℕ} (u : NonzeroVector p)
    (F : (Fin q → F2) → ℝ) :
    Probability.avg (fun T : MatrixSpace p q => F (rowReadout u.1 T)) = Probability.avg F := by
  change Probability.avg (fun T : MatrixSpace p q => F (rowReadoutLinear u.1 T)) = Probability.avg F
  exact Grassmann.avg_comp_surjective_linearMap (rowReadoutLinear u.1)
    (rowReadoutLinear_surjective u.2) F

/-- Uniform phase error controls the error of every phase-system flat product. -/
theorem phaseL2DistanceSq_phaseSystemFlatProduct_le {p q : ℕ}
    (Φ Ψ : PhaseSystem p q) (a : NonzeroVector p) (t : Fin q → F2) :
    phaseL2DistanceSq (phaseSystemFlatProduct Φ a t) (phaseSystemFlatProduct Ψ a t) ≤
      ((activeRowRulings a.1).card : ℝ) *
        ∑ u ∈ activeRowRulings a.1, phaseL2DistanceSq (Φ u t) (Ψ u t) := by
  classical
  let s := activeRowRulings a.1
  let error : MatrixSpace p q → NonzeroVector p → ℝ := fun T u =>
    ‖(Φ u t (rowReadout u.1 T) : ℂ) - (Ψ u t (rowReadout u.1 T) : ℂ)‖ ^ 2
  have hsumAvg : Probability.avg (fun T : MatrixSpace p q => ∑ u ∈ s, error T u) =
      ∑ u ∈ s, Probability.avg (fun T : MatrixSpace p q => error T u) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact Probability.avg_const 0
    | @insert u s hu ih => simp [hu, Probability.avg_add, ih]
  unfold phaseL2DistanceSq phaseSystemFlatProduct
  calc
    Probability.avg (fun T : MatrixSpace p q =>
        ‖((∏ u ∈ s, Φ u t (rowReadout u.1 T) : Circle) : ℂ) -
          ((∏ u ∈ s, Ψ u t (rowReadout u.1 T) : Circle) : ℂ)‖ ^ 2) ≤
      Probability.avg (fun T : MatrixSpace p q =>
        (s.card : ℝ) * ∑ u ∈ s, error T u) := by
      apply Probability.avg_le_avg
      intro T
      exact norm_circle_finset_prod_sub_sq_le_card_mul_sum s
        (fun u => Φ u t (rowReadout u.1 T)) (fun u => Ψ u t (rowReadout u.1 T))
    _ = (s.card : ℝ) * ∑ u ∈ s,
        Probability.avg (fun T : MatrixSpace p q => error T u) := by
      rw [Probability.avg_mul_left, hsumAvg]
    _ = (s.card : ℝ) * ∑ u ∈ s, phaseL2DistanceSq (Φ u t) (Ψ u t) := by
      apply congrArg (fun x : ℝ => (s.card : ℝ) * x)
      apply Finset.sum_congr rfl
      intro u hu
      unfold error phaseL2DistanceSq
      exact avg_comp_rowReadout u
        (fun z => ‖(Φ u t z : ℂ) - (Ψ u t z : ℂ)‖ ^ 2)

/-- Mean squared defect of one flat equation. -/
def phaseSystemFlatDefectSq {p q : ℕ} (Φ : PhaseSystem p q)
    (a : NonzeroVector p) (t : Fin q → F2) : ℝ :=
  Probability.avg (fun T : MatrixSpace p q =>
    ‖((phaseSystemFlatProduct Φ a t T : Circle) : ℂ) - 1‖ ^ 2)

/-- The cube family obtained by restricting a phase system to one coordinate flat. -/
def coordinateFlatCubeFamily {n q : ℕ} (Φ : PhaseSystem (n + 1) q)
    (i : Fin (n + 1)) (t : Fin q → F2) :
    (Fin n → F2) → (Fin q → F2) → Circle :=
  fun ω => Φ (coordinateFlatVertex i ω) t

theorem phaseSystemFlatProduct_coordinateFlat {n q : ℕ}
    (Φ : PhaseSystem (n + 1) q) (i : Fin (n + 1))
    (t : Fin q → F2) (T : MatrixSpace (n + 1) q) :
    phaseSystemFlatProduct Φ (coordinateFlatNormal i) t T =
      multilinearCubeProduct (coordinateFlatCubeFamily Φ i t)
        ((coordinateMatrixParameterEquiv i) T).1
        ((coordinateMatrixParameterEquiv i) T).2 := by
  unfold phaseSystemFlatProduct multilinearCubeProduct coordinateFlatCubeFamily
  rw [Finset.prod_subtype (activeRowRulings (coordinateFlatNormal i).1)
    (fun _ => Iff.rfl)]
  symm
  apply Fintype.prod_equiv (coordinateActiveRulingEquiv i)
  intro ω
  change Φ (coordinateFlatVertex i ω) t
      (affineCubePoint ((coordinateMatrixParameterEquiv i) T).1
        ((coordinateMatrixParameterEquiv i) T).2 ω) =
    Φ (coordinateFlatVertex i ω) t
      (rowReadout (coordinateFlatVertex i ω).1 T)
  rw [rowReadout_coordinateFlatVertex]

/-- A coordinate-flat phase-system defect is exactly a multilinear affine-cube defect. -/
theorem phaseSystemFlatDefectSq_coordinateFlat {n q : ℕ}
    (Φ : PhaseSystem (n + 1) q) (i : Fin (n + 1)) (t : Fin q → F2) :
    phaseSystemFlatDefectSq Φ (coordinateFlatNormal i) t =
      multilinearCubeDefectSq (coordinateFlatCubeFamily Φ i t) := by
  unfold phaseSystemFlatDefectSq multilinearCubeDefectSq
  rw [show (fun T : MatrixSpace (n + 1) q =>
      ‖((phaseSystemFlatProduct Φ (coordinateFlatNormal i) t T : Circle) : ℂ) - 1‖ ^ 2) =
    fun T => ‖((multilinearCubeProduct (coordinateFlatCubeFamily Φ i t)
      ((coordinateMatrixParameterEquiv i) T).1
      ((coordinateMatrixParameterEquiv i) T).2 : Circle) : ℂ) - 1‖ ^ 2 by
        funext T
        rw [phaseSystemFlatProduct_coordinateFlat]]
  exact Probability.avg_equiv (coordinateMatrixParameterEquiv i)
    (fun input => ‖((multilinearCubeProduct (coordinateFlatCubeFamily Φ i t)
      input.1 input.2 : Circle) : ℂ) - 1‖ ^ 2)

theorem phaseSystemFlatDefectSq_nonneg {p q : ℕ} (Φ : PhaseSystem p q)
    (a : NonzeroVector p) (t : Fin q → F2) :
    0 ≤ phaseSystemFlatDefectSq Φ a t := by
  unfold phaseSystemFlatDefectSq
  apply Probability.avg_nonneg
  intro T
  positivity

/-- A uniform individual phase error gives a quadratic-in-flat-size product error. -/
theorem phaseL2DistanceSq_phaseSystemFlatProduct_le_of_uniform {p q : ℕ}
    (Φ Ψ : PhaseSystem p q) (ρ : ℝ)
    (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) ≤ ρ)
    (a : NonzeroVector p) (t : Fin q → F2) :
    phaseL2DistanceSq (phaseSystemFlatProduct Φ a t) (phaseSystemFlatProduct Ψ a t) ≤
      ((activeRowRulings a.1).card : ℝ) ^ 2 * ρ := by
  let s := activeRowRulings a.1
  have hsum : (∑ u ∈ s, phaseL2DistanceSq (Φ u t) (Ψ u t)) ≤
      (s.card : ℝ) * ρ := by
    calc
      (∑ u ∈ s, phaseL2DistanceSq (Φ u t) (Ψ u t)) ≤ ∑ u ∈ s, ρ := by
        exact Finset.sum_le_sum fun u hu => hclose u t
      _ = (s.card : ℝ) * ρ := by simp [nsmul_eq_mul]
  calc
    phaseL2DistanceSq (phaseSystemFlatProduct Φ a t) (phaseSystemFlatProduct Ψ a t) ≤
        (s.card : ℝ) * ∑ u ∈ s, phaseL2DistanceSq (Φ u t) (Ψ u t) :=
      phaseL2DistanceSq_phaseSystemFlatProduct_le Φ Ψ a t
    _ ≤ (s.card : ℝ) * ((s.card : ℝ) * ρ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (s.card : ℝ) ^ 2 * ρ := by ring

/-- Correcting every individual phase perturbs a flat defect by at most the product error. -/
theorem phaseL2DistanceSq_phaseSystemFlatProduct_one_le {p q : ℕ}
    (Φ Ψ : PhaseSystem p q) (ρ : ℝ)
    (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) ≤ ρ)
    (a : NonzeroVector p) (t : Fin q → F2) :
    phaseL2DistanceSq (phaseSystemFlatProduct Ψ a t) (fun _ => 1) ≤
      2 * ((activeRowRulings a.1).card : ℝ) ^ 2 * ρ +
        2 * phaseSystemFlatDefectSq Φ a t := by
  apply le_trans (phaseL2DistanceSq_le_two_add_two
    (phaseSystemFlatProduct Ψ a t) (phaseSystemFlatProduct Φ a t) (fun _ => 1))
  rw [phaseL2DistanceSq_comm (phaseSystemFlatProduct Ψ a t)
    (phaseSystemFlatProduct Φ a t)]
  have hproduct := phaseL2DistanceSq_phaseSystemFlatProduct_le_of_uniform
    Φ Ψ ρ hclose a t
  have hdefect : phaseL2DistanceSq (phaseSystemFlatProduct Φ a t) (fun _ => 1) =
      phaseSystemFlatDefectSq Φ a t := rfl
  rw [hdefect]
  nlinarith

/-- Uniformly small flat defects give raw bounded-degree models individually. -/
theorem exists_raw_phaseSystem_models_of_flatDefects
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℕ) (Φ : PhaseSystem (n + 2) q),
        (∀ a t, phaseSystemFlatDefectSq Φ a t < δ) →
          ∃ Ψ₀ : PhaseSystem (n + 2) q,
            (∀ u t, PhaseDegreeAtMost n (Ψ₀ u t)) ∧
            (∀ u t, phaseL2DistanceSq (Φ u t) (Ψ₀ u t) < ε) := by
  obtain ⟨δ, hδ, hstable⟩ := compatibleMultilinearCubeStability n ε hε
  refine ⟨δ, hδ, ?_⟩
  intro q Φ hflat
  have hmodel : ∀ (u : NonzeroVector (n + 2)) (t : Fin q → F2),
      ∃ ψ : (Fin q → F2) → Circle,
        PhaseDegreeAtMost n ψ ∧ phaseL2DistanceSq (Φ u t) ψ < ε := by
    intro u t
    let i : Fin (n + 2) := nonzeroVectorPivot u
    let family := coordinateFlatCubeFamily Φ i t
    have hfamilyDefect : multilinearCubeDefectSq family < δ := by
      rw [← phaseSystemFlatDefectSq_coordinateFlat]
      exact hflat (coordinateFlatNormal i) t
    obtain ⟨models, hdegree, hclose, hexact⟩ := hstable q family hfamilyDefect
    let ω : Fin (n + 1) → F2 := i.removeNth u.1
    refine ⟨models ω, hdegree ω, ?_⟩
    have hu : coordinateFlatVertex i ω = u := by
      exact coordinateFlatVertex_removePivot u
    have hω := hclose ω
    change phaseL2DistanceSq (Φ (coordinateFlatVertex i ω) t) (models ω) < ε at hω
    rw [hu] at hω
    exact hω
  choose Ψ₀ hdegree hclose using hmodel
  exact ⟨Ψ₀, hdegree, hclose⟩

/-- Replace the zero-direction raw model by the exactly normalized constant phase. -/
def normalizePhaseSystemAtZero {p q : ℕ} (Ψ₀ : PhaseSystem p q) : PhaseSystem p q :=
  fun u t z => if t = 0 then 1 else Ψ₀ u t z

/-- Raw bounded-degree models from small flat defects, with the normalization `Ψ⁰_{u,0}=1`. -/
theorem exists_normalized_raw_phaseSystem_models_of_flatDefects
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℕ) (Φ : PhaseSystem (n + 2) q),
        (∀ u z, Φ u 0 z = 1) →
        (∀ a t, phaseSystemFlatDefectSq Φ a t < δ) →
          ∃ Ψ₀ : PhaseSystem (n + 2) q,
            (∀ u t, PhaseDegreeAtMost n (Ψ₀ u t)) ∧
            (∀ u t, phaseL2DistanceSq (Φ u t) (Ψ₀ u t) < ε) ∧
            (∀ u z, Ψ₀ u 0 z = 1) := by
  obtain ⟨δ, hδ, hraw⟩ := exists_raw_phaseSystem_models_of_flatDefects n ε hε
  refine ⟨δ, hδ, ?_⟩
  intro q Φ hΦzero hflat
  obtain ⟨raw, hdegree, hclose⟩ := hraw q Φ hflat
  let Ψ₀ := normalizePhaseSystemAtZero raw
  refine ⟨Ψ₀, ?_, ?_, ?_⟩
  · intro u t
    by_cases ht : t = 0
    · subst t
      rw [show Ψ₀ u 0 = fun _ => 1 by
        funext z
        simp [Ψ₀, normalizePhaseSystemAtZero]]
      exact phaseDegreeAtMost_const n 1
    · rw [show Ψ₀ u t = raw u t by
        funext z
        simp [Ψ₀, normalizePhaseSystemAtZero, ht]]
      exact hdegree u t
  · intro u t
    by_cases ht : t = 0
    · subst t
      rw [show Φ u 0 = fun _ => 1 by
        funext z
        exact hΦzero u z]
      rw [show Ψ₀ u 0 = fun _ => 1 by
        funext z
        simp [Ψ₀, normalizePhaseSystemAtZero]]
      rw [phaseL2DistanceSq_self]
      exact hε
    · rw [show Ψ₀ u t = raw u t by
        funext z
        simp [Ψ₀, normalizePhaseSystemAtZero, ht]]
      exact hclose u t
  · intro u z
    simp [Ψ₀, normalizePhaseSystemAtZero]

/-- Scalar-valued obstruction to the exact cocycle law for a raw rounded phase system. -/
def phaseSystemCocycleDefect {p q : ℕ} (Ψ₀ : PhaseSystem p q)
    (u : NonzeroVector p) (s t z : Fin q → F2) : Circle :=
  Ψ₀ u (s + t) z * (Ψ₀ u s (z + t) * Ψ₀ u t z)⁻¹

theorem phaseDegreeAtMost_phaseSystemCocycleDefect {p q n : ℕ}
    (Ψ₀ : PhaseSystem p q) (hdegree : ∀ u t, PhaseDegreeAtMost n (Ψ₀ u t))
    (u : NonzeroVector p) (s t : Fin q → F2) :
    PhaseDegreeAtMost n (phaseSystemCocycleDefect Ψ₀ u s t) := by
  unfold phaseSystemCocycleDefect
  apply (hdegree u (s + t)).mul
  apply PhaseDegreeAtMost.inv
  exact ((hdegree u s).translate t).mul (hdegree u t)

/-- The raw cocycle defect is close to one, quantitatively in squared phase distance. -/
theorem phaseL2DistanceSq_cocycleDefect_one_le {p q : ℕ}
    (Φ Ψ₀ : PhaseSystem p q)
    (hcocycle : ∀ u s t z, Φ u (s + t) z = Φ u s (z + t) * Φ u t z)
    (ρ : ℝ) (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ₀ u t) ≤ ρ)
    (u : NonzeroVector p) (s t : Fin q → F2) :
    phaseL2DistanceSq (phaseSystemCocycleDefect Ψ₀ u s t) (fun _ => 1) ≤
      10 * ρ := by
  unfold phaseSystemCocycleDefect
  rw [phaseL2DistanceSq_mul_inv_one]
  have hproduct : phaseL2DistanceSq
      (fun z => Φ u s (z + t) * Φ u t z)
      (fun z => Ψ₀ u s (z + t) * Ψ₀ u t z) ≤ 4 * ρ := by
    apply le_trans (phaseL2DistanceSq_mul_le
      (translatePhase t (Φ u s)) (Φ u t)
      (translatePhase t (Ψ₀ u s)) (Ψ₀ u t))
    rw [phaseL2DistanceSq_translate]
    nlinarith [hclose u s, hclose u t]
  have hsum : phaseL2DistanceSq
      (fun z => Φ u s (z + t) * Φ u t z) (Ψ₀ u (s + t)) ≤ ρ := by
    rw [← show Φ u (s + t) = fun z => Φ u s (z + t) * Φ u t z by
      funext z
      exact hcocycle u s t z]
    exact hclose u (s + t)
  apply le_trans (phaseL2DistanceSq_le_two_add_two
    (Ψ₀ u (s + t)) (Φ u (s + t))
    (fun z => Ψ₀ u s (z + t) * Ψ₀ u t z))
  rw [show Φ u (s + t) = fun z => Φ u s (z + t) * Φ u t z by
    funext z
    exact hcocycle u s t z]
  rw [phaseL2DistanceSq_comm (Ψ₀ u (s + t))
    (fun z => Φ u s (z + t) * Φ u t z)]
  nlinarith

/-- Small raw cocycle defects are scalar by bounded-degree phase separation. -/
theorem phaseSystemCocycleDefect_eq_const_of_close {p q n : ℕ}
    (Φ Ψ₀ : PhaseSystem p q)
    (hdegree : ∀ u t, PhaseDegreeAtMost n (Ψ₀ u t))
    (hcocycle : ∀ u s t z, Φ u (s + t) z = Φ u s (z + t) * Φ u t z)
    (ρ : ℝ) (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ₀ u t) ≤ ρ)
    (hsmall : 10 * ρ < phaseSeparationThresholdSq n) :
    ∀ u s t, ∃ c : Circle,
      (phaseSystemCocycleDefect Ψ₀ u s t = fun _ => c) ∧
      ‖(c : ℂ) - 1‖ ^ 2 ≤ 10 * ρ := by
  intro u s t
  obtain ⟨c, hc⟩ := phaseDegreeAtMost_constant_of_close n
    (phaseSystemCocycleDefect Ψ₀ u s t)
    (phaseDegreeAtMost_phaseSystemCocycleDefect Ψ₀ hdegree u s t)
    (lt_of_le_of_lt
      (phaseL2DistanceSq_cocycleDefect_one_le Φ Ψ₀ hcocycle ρ hclose u s t) hsmall)
  refine ⟨c, hc, ?_⟩
  have hdistance :=
    phaseL2DistanceSq_cocycleDefect_one_le Φ Ψ₀ hcocycle ρ hclose u s t
  rw [hc] at hdistance
  unfold phaseL2DistanceSq at hdistance
  rw [Probability.avg_const] at hdistance
  exact hdistance

/-- Constancy of raw cocycle defects forces the scalar constants to form a `2`-cocycle. -/
theorem phaseSystem_scalarCocycle_of_defect_eq_const {p q : ℕ}
    (Ψ₀ : PhaseSystem p q) (u : NonzeroVector p)
    (c : (Fin q → F2) → (Fin q → F2) → Circle)
    (hdefect : ∀ s t z, phaseSystemCocycleDefect Ψ₀ u s t z = c s t) :
    ∀ s t r, c s t * c (s + t) r = c t r * c s (t + r) := by
  have hraw : ∀ s t z,
      Ψ₀ u (s + t) z = c s t * (Ψ₀ u s (z + t) * Ψ₀ u t z) := by
    intro s t z
    calc
      Ψ₀ u (s + t) z =
          phaseSystemCocycleDefect Ψ₀ u s t z *
            (Ψ₀ u s (z + t) * Ψ₀ u t z) := by
        unfold phaseSystemCocycleDefect
        group
      _ = c s t * (Ψ₀ u s (z + t) * Ψ₀ u t z) := by rw [hdefect]
  intro s t r
  let common : Circle :=
    Ψ₀ u s ((0 : Fin q → F2) + (t + r)) *
      Ψ₀ u t ((0 : Fin q → F2) + r) * Ψ₀ u r 0
  have hleft : Ψ₀ u ((s + t) + r) 0 = c s t * c (s + t) r * common := by
    calc
      Ψ₀ u ((s + t) + r) 0 =
          c (s + t) r * (Ψ₀ u (s + t) (0 + r) * Ψ₀ u r 0) :=
        hraw (s + t) r 0
      _ = c (s + t) r *
          (c s t * (Ψ₀ u s ((0 + r) + t) * Ψ₀ u t (0 + r)) * Ψ₀ u r 0) := by
        rw [hraw s t (0 + r)]
      _ = c s t * c (s + t) r * common := by
        have hz : ((0 : Fin q → F2) + r) + t = 0 + (t + r) := by ac_rfl
        rw [hz]
        dsimp [common]
        ac_rfl
  have hright : Ψ₀ u (s + (t + r)) 0 = c t r * c s (t + r) * common := by
    calc
      Ψ₀ u (s + (t + r)) 0 =
          c s (t + r) * (Ψ₀ u s (0 + (t + r)) * Ψ₀ u (t + r) 0) :=
        hraw s (t + r) 0
      _ = c s (t + r) *
          (Ψ₀ u s (0 + (t + r)) *
            (c t r * (Ψ₀ u t (0 + r) * Ψ₀ u r 0))) := by
        rw [hraw t r 0]
      _ = c t r * c s (t + r) * common := by
        dsimp [common]
        ac_rfl
  have hproducts : c s t * c (s + t) r * common =
      c t r * c s (t + r) * common := by
    calc
      c s t * c (s + t) r * common = Ψ₀ u ((s + t) + r) 0 := hleft.symm
      _ = Ψ₀ u (s + (t + r)) 0 := by rw [add_assoc]
      _ = c t r * c s (t + r) * common := hright
  exact mul_right_cancel hproducts

/-- Quantitatively gauge raw models to an exact normalized derivative cocycle. -/
theorem exists_exact_cocyclic_phaseSystem_of_raw_models {p q n : ℕ}
    (Φ Ψ₀ : PhaseSystem p q)
    (hdegree : ∀ u t, PhaseDegreeAtMost n (Ψ₀ u t))
    (hzero : ∀ u z, Ψ₀ u 0 z = 1)
    (hΦcocycle : ∀ u s t z, Φ u (s + t) z = Φ u s (z + t) * Φ u t z)
    (ρ : ℝ)
    (hclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ₀ u t) ≤ ρ)
    (hseparation : 10 * ρ < phaseSeparationThresholdSq n)
    (hsemicircle : 10 * ρ < 2) :
    ∃ Ψ : PhaseSystem p q,
      (∀ u t, PhaseDegreeAtMost n (Ψ u t)) ∧
      (∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) ≤
        2 * ρ + 2 * (Real.pi / 2 * √(10 * ρ)) ^ 2) ∧
      (∀ u z, Ψ u 0 z = 1) ∧
      (∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z) := by
  have hcdata := phaseSystemCocycleDefect_eq_const_of_close Φ Ψ₀ hdegree
    hΦcocycle ρ hclose hseparation
  choose c hcdefect hcclose using hcdata
  have hcocycle : ∀ u s t r,
      c u s t * c u (s + t) r = c u t r * c u s (t + r) := by
    intro u
    exact phaseSystem_scalarCocycle_of_defect_eq_const Ψ₀ u (c u)
      (fun s t z => congrFun (hcdefect u s t) z)
  have hgauge : ∀ u, ∃ b : (Fin q → F2) → Circle,
      (∀ s t, c u s t = b s * b t * (b (s + t))⁻¹) ∧
      (∀ t, ‖(b t : ℂ) - 1‖ ≤ Real.pi / 2 * √(10 * ρ)) := by
    intro u
    apply close_circle_twoCocycle_is_coboundary_quantitative (c u) (hcocycle u)
      (√(10 * ρ))
    · intro s t
      exact (hcclose u s t).trans_lt hsemicircle
    · intro s t
      have hsqrt := Real.sqrt_le_sqrt (hcclose u s t)
      simpa [Real.sqrt_sq_eq_abs] using hsqrt
  choose b hbcoboundary hbclose using hgauge
  let Ψ : PhaseSystem p q := fun u t z => b u t * Ψ₀ u t z
  have hraw : ∀ u s t z,
      Ψ₀ u (s + t) z = c u s t * (Ψ₀ u s (z + t) * Ψ₀ u t z) := by
    intro u s t z
    calc
      Ψ₀ u (s + t) z = phaseSystemCocycleDefect Ψ₀ u s t z *
          (Ψ₀ u s (z + t) * Ψ₀ u t z) := by
        unfold phaseSystemCocycleDefect
        group
      _ = c u s t * (Ψ₀ u s (z + t) * Ψ₀ u t z) := by
        rw [congrFun (hcdefect u s t) z]
  have hbzero : ∀ u, b u 0 = 1 := by
    intro u
    have hc00 : c u 0 0 = 1 := by
      have h := congrFun (hcdefect u 0 0) 0
      unfold phaseSystemCocycleDefect at h
      simp [hzero] at h
      exact h.symm
    have hb := hbcoboundary u 0 0
    rw [hc00] at hb
    simpa using hb.symm
  refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
  · intro u t
    exact phaseDegreeAtMost_const_mul (hdegree u t) (b u t)
  · intro u t
    apply le_trans (phaseL2DistanceSq_le_two_add_two
      (Φ u t) (Ψ₀ u t) (Ψ u t))
    have hcorrection : phaseL2DistanceSq (Ψ₀ u t) (Ψ u t) ≤
        (Real.pi / 2 * √(10 * ρ)) ^ 2 := by
      rw [phaseL2DistanceSq_comm]
      change phaseL2DistanceSq (fun z => b u t * Ψ₀ u t z) (Ψ₀ u t) ≤ _
      rw [phaseL2DistanceSq_const_mul_self]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbclose u t) 2
    nlinarith [hclose u t]
  · intro u z
    simp [Ψ, hbzero u, hzero u z]
  · intro u s t z
    dsimp [Ψ]
    rw [hraw]
    rw [hbcoboundary]
    calc
      b u (s + t) * ((b u s * b u t * (b u (s + t))⁻¹) *
          (Ψ₀ u s (z + t) * Ψ₀ u t z)) =
        (b u (s + t) * (b u (s + t))⁻¹) *
          ((b u s * Ψ₀ u s (z + t)) * (b u t * Ψ₀ u t z)) := by
            ac_rfl
      _ = (b u s * Ψ₀ u s (z + t)) * (b u t * Ψ₀ u t z) := by simp

/-- Over `F₂`, normalization and the additive cocycle law force antisymmetry. -/
theorem phaseSystem_antisymmetry_of_normalization_cocycle {p q : ℕ}
    (Φ : PhaseSystem p q)
    (hzero : ∀ u z, Φ u 0 z = 1)
    (hcocycle : ∀ u s t z, Φ u (s + t) z = Φ u s (z + t) * Φ u t z) :
    ∀ u t z, Φ u t (z + t) = (Φ u t z)⁻¹ := by
  intro u t z
  have htt : t + t = 0 := by
    funext i
    exact f2_add_self (t i)
  have h := hcocycle u t t z
  rw [htt, hzero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- If every phase obeys the derivative cocycle law, so does every flat product:
`F_{a,s+t}(T) = F_{a,s}(T + a tᵀ) F_{a,t}(T)`. -/
theorem phaseSystemFlatProduct_add {p q : ℕ} (Ψ : PhaseSystem p q)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (a : NonzeroVector p) (s t : Fin q → F2) (T : MatrixSpace p q) :
    phaseSystemFlatProduct Ψ a (s + t) T =
      phaseSystemFlatProduct Ψ a s (T + outerProduct a.1 t) *
        phaseSystemFlatProduct Ψ a t T := by
  unfold phaseSystemFlatProduct
  calc
    (∏ u ∈ activeRowRulings a.1, Ψ u (s + t) (rowReadout u.1 T)) =
        ∏ u ∈ activeRowRulings a.1,
          (Ψ u s (rowReadout u.1 (T + outerProduct a.1 t)) *
            Ψ u t (rowReadout u.1 T)) := by
      apply Finset.prod_congr rfl
      intro u hu
      rw [hcocycle]
      congr 2
      symm
      rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply,
        rowReadoutLinear_apply, rowReadout_outerProduct]
      have huActive : dotProduct u.1 a.1 = 1 := (Finset.mem_filter.mp hu).2
      ext j
      simp [huActive]
    _ = (∏ u ∈ activeRowRulings a.1,
          Ψ u s (rowReadout u.1 (T + outerProduct a.1 t))) *
        ∏ u ∈ activeRowRulings a.1, Ψ u t (rowReadout u.1 T) := by
      rw [Finset.prod_mul_distrib]

/-- The scalar value represented by a rigid flat product. -/
def phaseSystemFlatScalar {p q : ℕ} (Ψ : PhaseSystem p q)
    (a : NonzeroVector p) (t : Fin q → F2) : Circle :=
  phaseSystemFlatProduct Ψ a t 0

/-- A bounded-degree flat product sufficiently close to one is constant, with controlled scalar. -/
theorem phaseSystemFlatProduct_rigid_of_close {p q n : ℕ}
    (Ψ : PhaseSystem p q) (hdegree : ∀ u t, PhaseDegreeAtMost n (Ψ u t))
    (a : NonzeroVector p) (t : Fin q → F2) (B : ℝ)
    (hbound : phaseL2DistanceSq (phaseSystemFlatProduct Ψ a t) (fun _ => 1) ≤ B)
    (hsmall : B < phaseSeparationThresholdSq n) :
    (phaseSystemFlatProduct Ψ a t = fun _ => phaseSystemFlatScalar Ψ a t) ∧
      ‖(phaseSystemFlatScalar Ψ a t : ℂ) - 1‖ ^ 2 ≤ B := by
  obtain ⟨c, hc⟩ := phaseDegreeAtMost_constant_of_close n
    (phaseSystemFlatProduct Ψ a t)
    (phaseDegreeAtMost_phaseSystemFlatProduct Ψ hdegree a t)
    (hbound.trans_lt hsmall)
  have hscalar : phaseSystemFlatScalar Ψ a t = c := by
    exact congrFun hc 0
  constructor
  · rw [hscalar]
    exact hc
  · rw [hscalar]
    have hdistance := hbound
    rw [hc] at hdistance
    unfold phaseL2DistanceSq at hdistance
    rw [Probability.avg_const] at hdistance
    exact hdistance

/-- Exact cocycle compatibility makes the rigid flat scalars multiplicative in the direction. -/
theorem phaseSystemFlatScalar_add_of_rigid {p q : ℕ} (Ψ : PhaseSystem p q)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (a : NonzeroVector p)
    (hrigid : ∀ t, phaseSystemFlatProduct Ψ a t = fun _ => phaseSystemFlatScalar Ψ a t) :
    ∀ s t, phaseSystemFlatScalar Ψ a (s + t) =
      phaseSystemFlatScalar Ψ a s * phaseSystemFlatScalar Ψ a t := by
  intro s t
  have hproduct := phaseSystemFlatProduct_add Ψ hcocycle a s t 0
  rw [congrFun (hrigid (s + t)) 0, congrFun (hrigid s) (0 + outerProduct a.1 t),
    congrFun (hrigid t) 0] at hproduct
  exact hproduct

/-- Exact phase normalization normalizes every flat scalar at the zero direction. -/
theorem phaseSystemFlatScalar_zero {p q : ℕ} (Ψ : PhaseSystem p q)
    (hzero : ∀ u z, Ψ u 0 z = 1) (a : NonzeroVector p) :
    phaseSystemFlatScalar Ψ a 0 = 1 := by
  unfold phaseSystemFlatScalar phaseSystemFlatProduct
  simp [hzero]

/-- An `F₂`-character uniformly closer than the nontrivial value `-1` is trivial. -/
theorem f2_circleCharacter_eq_one {q : ℕ} (χ : (Fin q → F2) → Circle)
    (hzero : χ 0 = 1) (hadd : ∀ s t, χ (s + t) = χ s * χ t)
    (hclose : ∀ t, ‖(χ t : ℂ) - 1‖ ^ 2 < 2) :
    ∀ t, χ t = 1 := by
  intro t
  have htt : t + t = 0 := by
    funext i
    exact f2_add_self (t i)
  have hsquare : (χ t : ℂ) * (χ t : ℂ) = 1 := by
    have h := hadd t t
    rw [htt, hzero] at h
    have hcoe := congrArg (fun z : Circle => (z : ℂ)) h.symm
    simpa using hcoe
  rcases mul_self_eq_one_iff.mp hsquare with hone | hneg
  · exact Subtype.ext hone
  · have htclose := hclose t
    rw [hneg] at htclose
    norm_num at htclose

/-- Uniformly small corrected flat products are exactly one. -/
theorem phaseSystemFlatProduct_eq_one_of_uniform_close {p q n : ℕ}
    (Ψ : PhaseSystem p q) (hdegree : ∀ u t, PhaseDegreeAtMost n (Ψ u t))
    (hzero : ∀ u z, Ψ u 0 z = 1)
    (hcocycle : ∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z)
    (B : ℝ)
    (hbound : ∀ a t,
      phaseL2DistanceSq (phaseSystemFlatProduct Ψ a t) (fun _ => 1) ≤ B)
    (hseparation : B < phaseSeparationThresholdSq n) (htwo : B < 2) :
    ∀ a t T, phaseSystemFlatProduct Ψ a t T = 1 := by
  have hrigid : ∀ a t,
      phaseSystemFlatProduct Ψ a t = fun _ => phaseSystemFlatScalar Ψ a t := by
    intro a t
    exact (phaseSystemFlatProduct_rigid_of_close Ψ hdegree a t B
      (hbound a t) hseparation).1
  have hscalarClose : ∀ a t, ‖(phaseSystemFlatScalar Ψ a t : ℂ) - 1‖ ^ 2 < 2 := by
    intro a t
    exact (phaseSystemFlatProduct_rigid_of_close Ψ hdegree a t B
      (hbound a t) hseparation).2.trans_lt htwo
  intro a
  have hscalarAdd := phaseSystemFlatScalar_add_of_rigid Ψ hcocycle a (hrigid a)
  have hscalarOne : ∀ t, phaseSystemFlatScalar Ψ a t = 1 :=
    f2_circleCharacter_eq_one (phaseSystemFlatScalar Ψ a)
      (phaseSystemFlatScalar_zero Ψ hzero a) hscalarAdd (hscalarClose a)
  intro t T
  rw [congrFun (hrigid a t) T, hscalarOne t]

/--
**Proposition 3.4** (compatible phase rounding). For `p ≥ 2` and `ε > 0` there is `δ > 0` such
that, for every `q`, a phase system `Φ` with `Φ_{u,0} = 1`, the exact cocycle law, and every
flat defect less than `δ` has a model system `Ψ` of phase degree at most `p - 2` with
`‖Φ_{u,t} - Ψ_{u,t}‖² < ε` for all `u, t`, satisfying normalization, the cocycle law, the flat
identities and antisymmetry exactly.

Raw models come from multilinear cube stability on coordinate flats
(`exists_normalized_raw_phaseSystem_models_of_flatDefects`); their cocycle defects are scalars
by phase separation and are removed by the scalar `2`-cocycle gauge
(`exists_exact_cocyclic_phaseSystem_of_raw_models`); the flat products are then exactly one by
`phaseSystemFlatProduct_eq_one_of_uniform_close`; normalization and the cocycle law give
antisymmetry.
-/
theorem compatiblePhaseSystemRounding (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (q : ℕ) (Φ : PhaseSystem p q),
        (∀ u z, Φ u 0 z = 1) →
        (∀ u s t z, Φ u (s + t) z = Φ u s (z + t) * Φ u t z) →
        (∀ a t, phaseSystemFlatDefectSq Φ a t < δ) →
          ∃ Ψ : PhaseSystem p q,
            (∀ u t, PhaseDegreeAtMost (p - 2) (Ψ u t)) ∧
            (∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) < ε) ∧
            (∀ u z, Ψ u 0 z = 1) ∧
            (∀ u s t z, Ψ u (s + t) z = Ψ u s (z + t) * Ψ u t z) ∧
            (∀ a t T, phaseSystemFlatProduct Ψ a t T = 1) ∧
            (∀ u t z, Ψ u t (z + t) = (Ψ u t z)⁻¹) := by
  obtain ⟨n, hpEq⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm] at hpEq
  subst p
  let N : ℝ := Fintype.card (NonzeroVector (n + 2))
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos_iff.mpr
      ⟨coordinateFlatNormal (n := n + 1) 0⟩
  let τ : ℝ := min ε (min (phaseSeparationThresholdSq n) 2)
  have hτ : 0 < τ := by
    dsimp [τ]
    exact lt_min hε (lt_min (phaseSeparationThresholdSq_pos n) (by norm_num))
  have hτEpsilon : τ ≤ ε := by
    dsimp [τ]
    exact min_le_left _ _
  have hτSeparation : τ ≤ phaseSeparationThresholdSq n := by
    dsimp [τ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hτTwo : τ ≤ 2 := by
    dsimp [τ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  let θ : ℝ := τ / (8 * (N * N + 1))
  have hdenominator : 0 < 8 * (N * N + 1) := by positivity
  have hθ : 0 < θ := div_pos hτ hdenominator
  have hNθ : N * N * θ ≤ τ / 8 := by
    dsimp [θ]
    rw [show N * N * (τ / (8 * (N * N + 1))) =
      (N * N * τ) / (8 * (N * N + 1)) by ring]
    apply (div_le_iff₀ hdenominator).2
    nlinarith [sq_nonneg N]
  let β : ℝ := τ / 8
  have hβ : 0 < β := div_pos hτ (by norm_num)
  let C : ℝ := 2 + 20 * (Real.pi / 2) ^ 2
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let ρ : ℝ := min (θ / (2 * C))
    (min (phaseSeparationThresholdSq n / 20) (1 / 10))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (div_pos hθ (mul_pos (by norm_num) hC))
      (lt_min (div_pos (phaseSeparationThresholdSq_pos n) (by norm_num)) (by norm_num))
  have hρTheta : ρ ≤ θ / (2 * C) := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρSeparation : ρ ≤ phaseSeparationThresholdSq n / 20 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρSemicircle : ρ ≤ 1 / 10 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hrawSeparation : 10 * ρ < phaseSeparationThresholdSq n := by
    have hthreshold := phaseSeparationThresholdSq_pos n
    nlinarith
  have hrawSemicircle : 10 * ρ < 2 := by
    nlinarith
  have hcorrectedNumeric :
      2 * ρ + 2 * (Real.pi / 2 * √(10 * ρ)) ^ 2 ≤ θ / 2 := by
    have hρNonneg : 0 ≤ ρ := hρ.le
    have hsqrt : (√(10 * ρ)) ^ 2 = 10 * ρ := Real.sq_sqrt (by positivity)
    have hformula : 2 * ρ + 2 * (Real.pi / 2 * √(10 * ρ)) ^ 2 = C * ρ := by
      dsimp [C]
      rw [mul_pow, hsqrt]
      ring
    rw [hformula]
    have hscaled := mul_le_mul_of_nonneg_left hρTheta hC.le
    field_simp [ne_of_gt hC] at hscaled
    nlinarith
  obtain ⟨δ₀, hδ₀, hraw⟩ :=
    exists_normalized_raw_phaseSystem_models_of_flatDefects n ρ hρ
  let δ : ℝ := min δ₀ β
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ₀ hβ
  have hδRaw : δ ≤ δ₀ := by
    dsimp [δ]
    exact min_le_left _ _
  have hδBeta : δ ≤ β := by
    dsimp [δ]
    exact min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro q Φ hΦzero hΦcocycle hflat
  have hflatRaw : ∀ a t, phaseSystemFlatDefectSq Φ a t < δ₀ := by
    intro a t
    exact lt_of_lt_of_le (hflat a t) hδRaw
  obtain ⟨Ψ₀, hΨ₀degree, hΨ₀close, hΨ₀zero⟩ :=
    hraw q Φ hΦzero hflatRaw
  have hΨ₀closeLe : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ₀ u t) ≤ ρ := by
    intro u t
    exact (hΨ₀close u t).le
  obtain ⟨Ψ, hΨdegree, hΨcloseRaw, hΨzero, hΨcocycle⟩ :=
    exists_exact_cocyclic_phaseSystem_of_raw_models Φ Ψ₀ hΨ₀degree hΨ₀zero
      hΦcocycle ρ hΨ₀closeLe hrawSeparation hrawSemicircle
  have hΨclose : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) ≤ θ / 2 := by
    intro u t
    exact (hΨcloseRaw u t).trans hcorrectedNumeric
  let B : ℝ := N * N * θ + 2 * β
  have hBτ : B < τ := by
    dsimp [B, β]
    nlinarith
  have hflatBound : ∀ a t,
      phaseL2DistanceSq (phaseSystemFlatProduct Ψ a t) (fun _ => 1) ≤ B := by
    intro a t
    have hproduct := phaseL2DistanceSq_phaseSystemFlatProduct_one_le
      Φ Ψ (θ / 2) hΨclose a t
    have hcardNat : (activeRowRulings a.1).card ≤ Fintype.card (NonzeroVector (n + 2)) :=
      Finset.card_le_card (Finset.subset_univ _)
    have hcard : ((activeRowRulings a.1).card : ℝ) ≤ N := by
      dsimp [N]
      exact_mod_cast hcardNat
    have hdefect : phaseSystemFlatDefectSq Φ a t < β :=
      lt_of_lt_of_le (hflat a t) hδBeta
    have hcardNonneg : 0 ≤ ((activeRowRulings a.1).card : ℝ) := by positivity
    have hcardSq : ((activeRowRulings a.1).card : ℝ) ^ 2 ≤ N * N := by
      nlinarith [hN.le]
    dsimp [B]
    nlinarith [hθ.le]
  have hflatExact : ∀ a t T, phaseSystemFlatProduct Ψ a t T = 1 := by
    apply phaseSystemFlatProduct_eq_one_of_uniform_close Ψ hΨdegree hΨzero hΨcocycle B
      hflatBound
    · exact hBτ.trans_le hτSeparation
    · exact hBτ.trans_le hτTwo
  have hcloseFinal : ∀ u t, phaseL2DistanceSq (Φ u t) (Ψ u t) < ε := by
    intro u t
    have hθEpsilon : θ / 2 < ε := by
      have hθτ : θ < τ := by
        dsimp [θ]
        apply (div_lt_iff₀ hdenominator).2
        nlinarith [sq_nonneg N]
      nlinarith
    exact (hΨclose u t).trans_lt hθEpsilon
  refine ⟨Ψ, ?_, hcloseFinal, hΨzero, hΨcocycle, hflatExact, ?_⟩
  · intro u t
    rw [Nat.add_sub_cancel_right]
    exact hΨdegree u t
  · exact phaseSystem_antisymmetry_of_normalization_cocycle Ψ hΨzero hΨcocycle

end
end Grassmann.BilinearForms
