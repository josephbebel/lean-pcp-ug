import Grassmann.Pseudorandom.Fourier.Parseval
import Grassmann.Pseudorandom.Fourier.Product

/-!
# Fourier coefficients of tuple-coordinate pullbacks

For a linear coefficient map `A : (κ → F₂) → (ι → F₂)` acting on tuples, this file computes the
Fourier coefficients of the pullback `x ↦ F (A · x)`: a source frequency `T` moves to
`dualFrequencyAction A T`, and the coefficient at `S` is the sum of the source coefficients
landing at `S`. It then treats products of two pullbacks `F (A x) * G (C x)`, as they arise in
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006) after expanding products by convolution. When `A` and `C` have complementary
projections `L, R` (`L ∘ A = id`, `L ∘ C = 0`, `R ∘ A = 0`, `R ∘ C = id`), the source-frequency
pairs do not collide, and the `L²` mass of the product is `E[F²] · E[G²]`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u v w

/--
Fourier coefficient formula for a tuple-coordinate pullback: the coefficient of
`x ↦ F (tupleLinearMapAction A x)` at `S` is the sum of `F̂(T)` over the source frequencies `T`
with `dualFrequencyAction A T = S`.
-/
theorem fourierCoeff_tupleLinearMapAction_eq_sum_if
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (F : HVertex κ V → ℝ) (S : ι → V) :
    fourierCoeff B
        (fun x : HVertex ι V => F (tupleLinearMapAction A x)) S =
      ∑ T : κ → V,
        fourierCoeff B F T * (if dualFrequencyAction A T = S then 1 else 0) := by
  classical
  let coeff : (κ → V) → ℝ := fun T => fourierCoeff B F T
  let freq : (κ → V) → ι → V := fun T => dualFrequencyAction A T
  have hpoint :
      (fun x : HVertex ι V => F (tupleLinearMapAction A x)) =
        hCharacterCombination B coeff freq := by
    funext x
    have hinv :
        hCharacterCombination B coeff (fun T : κ → V => T) (tupleLinearMapAction A x) =
          F (tupleLinearMapAction A x) := by
      simpa [coeff] using
        congrFun (hCharacterCombination_fourierCoeff_eq B hB F) (tupleLinearMapAction A x)
    rw [← hinv]
    rw [hCharacterCombination_tupleLinearMapAction B A coeff (fun T : κ → V => T) x]
  rw [hpoint]
  rw [fourierCoeff_hCharacterCombination B hB coeff freq S]

/--
Fourier coefficients of a tuple-coordinate pullback vanish away from the
dual-frequency image of the coefficient map.
-/
theorem fourierCoeff_tupleLinearMapAction_eq_zero_of_not_exists_dualFrequencyAction
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (F : HVertex κ V → ℝ) (S : ι → V)
    (hS : ¬ ∃ T : κ → V, dualFrequencyAction A T = S) :
    fourierCoeff B
        (fun x : HVertex ι V => F (tupleLinearMapAction A x)) S = 0 := by
  classical
  rw [fourierCoeff_tupleLinearMapAction_eq_sum_if B hB A F S]
  apply Finset.sum_eq_zero
  intro T _
  have hne : dualFrequencyAction A T ≠ S := by
    intro h
    exact hS ⟨T, h⟩
  rw [ite_eq_right hne]
  ring

/--
Parseval for the dual-frequency fiber sums of a pullback: the sum over `S` of the squared fiber
sums `∑_{T : dual A T = S} F̂(T)` is the `L²` mass of the pullback along `A`.
-/
theorem sum_sq_dualFrequencyAction_fiberSums_eq_avg_tupleLinearMapAction_sq
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (F : HVertex κ V → ℝ) :
    (∑ S : ι → V,
        (∑ T : κ → V,
          fourierCoeff B F T * (if dualFrequencyAction A T = S then 1 else 0)) ^ 2) =
      Probability.avg (fun x : HVertex ι V => (F (tupleLinearMapAction A x)) ^ 2) := by
  classical
  rw [← sum_fourierCoeff_sq_eq_avg_sq B hB
    (fun x : HVertex ι V => F (tupleLinearMapAction A x))]
  apply Finset.sum_congr rfl
  intro S _
  rw [fourierCoeff_tupleLinearMapAction_eq_sum_if B hB A F S]

/--
Parseval inner-product form for two pullbacks with the same target coordinate cube: the sum of
the products of the two dual-frequency fiber sums is the inner product of the two pulled-back
functions.
-/
theorem sum_dualFrequencyAction_fiberProducts_eq_avg_tupleLinearMapAction_mul
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ) :
    (∑ S : ι → V,
        (∑ T : κ → V,
          fourierCoeff B F T * (if dualFrequencyAction A T = S then 1 else 0)) *
          ∑ U : τ → V,
            fourierCoeff B G U * (if dualFrequencyAction C U = S then 1 else 0)) =
      Probability.avg (fun x : HVertex ι V =>
        F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) := by
  classical
  rw [← sum_fourierCoeff_mul_eq_avg_mul B hB
    (fun x : HVertex ι V => F (tupleLinearMapAction A x))
    (fun x : HVertex ι V => G (tupleLinearMapAction C x))]
  apply Finset.sum_congr rfl
  intro S _
  rw [fourierCoeff_tupleLinearMapAction_eq_sum_if B hB A F S,
    fourierCoeff_tupleLinearMapAction_eq_sum_if B hB C G S]

/-- Full-row-rank coefficient maps act injectively on dual frequency tuples. -/
theorem dualFrequencyAction_fullRowRank_injective
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (A : FullRowRankMap κ ι) :
    Function.Injective
      (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) : (κ → V) → ι → V) := by
  intro S T h
  have hrecover := congrArg
    (dualFrequencyAction (FullRowRankMap.coefficientLeftInverse A) : (ι → V) → κ → V) h
  simpa [dualFrequencyAction_comp, FullRowRankMap.coefficientLeftInverse_comp,
    dualFrequencyAction_id] using hrecover

/-- For a full-row-rank coefficient map, `dual A S = dual A T` if and only if `S = T`. -/
theorem dualFrequencyAction_fullRowRank_eq_iff
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] (A : FullRowRankMap κ ι) (S T : κ → V) :
    dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) S =
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T ↔
      S = T := by
  constructor
  · intro h
    exact dualFrequencyAction_fullRowRank_injective (V := V) A h
  · intro h
    rw [h]

/--
For a full-row-rank pullback, the indicator sum in the exact coefficient
formula collapses to the unique source frequency.
-/
theorem sum_fourierCoeff_mul_if_dualFrequencyAction_fullRowRank_eq
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : FullRowRankMap κ ι) (F : HVertex κ V → ℝ) (T : κ → V) :
    (∑ U : κ → V,
        fourierCoeff B F U *
          (if dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) U =
              dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T
            then 1 else 0)) =
      fourierCoeff B F T := by
  classical
  rw [Finset.sum_eq_single T]
  · rw [ite_eq_left rfl]
    ring
  · intro U _ hU
    have hne :
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) U ≠
          dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T := by
      intro hfreq
      exact hU ((dualFrequencyAction_fullRowRank_eq_iff A U T).mp hfreq)
    rw [ite_eq_right hne]
    ring
  · intro hnot_mem
    exact False.elim (hnot_mem (Finset.mem_univ T))

/-- In an `F₂`-module, `a + b = c + d` is equivalent to `a + c = b + d`. -/
theorem add_add_eq_add_add_swap_iff_of_f2
    {V : Type v} [AddCommGroup V] [Module F2 V] (a b c d : V) :
    a + b = c + d ↔ a + c = b + d := by
  have hforward : ∀ {a b c d : V}, a + b = c + d → a + c = b + d := by
    intro a b c d h
    have h' := congrArg (fun x : V => x + (b + c)) h
    calc
      a + c = (a + b) + (b + c) := by
        rw [add_assoc, ← add_assoc b b c, add_self_eq_zero_of_f2, zero_add]
      _ = (c + d) + (b + c) := h'
      _ = b + d := by
        rw [show (c + d) + (b + c) = b + d + (c + c) by abel]
        rw [add_self_eq_zero_of_f2, add_zero]
  constructor
  · exact hforward
  · intro h
    exact hforward (a := a) (b := c) (c := b) (d := d) h

/-- The dual frequency action is additive in the source frequency tuple. -/
theorem dualFrequencyAction_add
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (S T : κ → V) :
    dualFrequencyAction A (fun k => S k + T k) =
      fun i => dualFrequencyAction A S i + dualFrequencyAction A T i := by
  classical
  ext i
  unfold dualFrequencyAction
  calc
    (∑ k, (A (Pi.single k 1)) i • (fun k => S k + T k) k)
        = ∑ k, ((A (Pi.single k 1)) i • S k + (A (Pi.single k 1)) i • T k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [smul_add]
    _ = (∑ k, (A (Pi.single k 1)) i • S k) +
        ∑ k, (A (Pi.single k 1)) i • T k := by
          rw [Finset.sum_add_distrib]

/-- The zero coefficient map sends every source frequency tuple to zero. -/
theorem dualFrequencyAction_zeroMap
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommMonoid V] [Module F2 V] (T : κ → V) :
    dualFrequencyAction (0 : (κ → F2) →ₗ[F2] (ι → F2)) T = fun _ : ι => 0 := by
  classical
  ext i
  unfold dualFrequencyAction
  simp

/-- The zero source frequency tuple transports to zero through any coefficient map. -/
theorem dualFrequencyAction_zeroSource
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) :
    dualFrequencyAction A (fun _ : κ => (0 : V)) = fun _ : ι => 0 := by
  classical
  ext i
  unfold dualFrequencyAction
  simp

/-- Over an `F₂`-module, a pointwise sum vanishes exactly on the diagonal. -/
theorem source_add_eq_zero_iff_eq_of_f2
    {κ : Type w} {V : Type v} [AddCommGroup V] [Module F2 V]
    (S T : κ → V) :
    (fun k => S k + T k) = (fun _ : κ => 0) ↔ S = T := by
  constructor
  · intro h
    funext k
    have hk := congrFun h k
    calc
      S k = S k + 0 := by
        rw [add_zero]
      _ = S k + (S k + T k) := by
        rw [hk]
      _ = T k := by
        rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
  · intro h
    subst T
    funext k
    exact add_self_eq_zero_of_f2 (S k)

/--
Over an `F₂`-module, `dual A (S + T) = 0` if and only if `dual A S = dual A T`.
-/
theorem dualFrequencyAction_add_eq_zero_iff_eq_of_f2
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (S T : κ → V) :
    dualFrequencyAction A (fun k => S k + T k) = (fun _ : ι => 0) ↔
      dualFrequencyAction A S = dualFrequencyAction A T := by
  rw [dualFrequencyAction_add]
  constructor
  · intro h
    funext i
    exact (add_eq_zero_iff_eq_of_f2
      (dualFrequencyAction A S i) (dualFrequencyAction A T i)).mp (congrFun h i)
  · intro h
    funext i
    rw [congrFun h i]
    exact add_self_eq_zero_of_f2 (dualFrequencyAction A T i)

/--
If a coefficient projection `L` satisfies `L ∘ A = id` and `L ∘ C = 0`, then
`dual A S = dual C T` forces `S = 0`.
-/
theorem left_source_eq_zero_of_dualFrequencyAction_eq_of_projection
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (S : κ → V) (T : τ → V)
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (h : dualFrequencyAction A S = dualFrequencyAction C T) :
    S = fun _ : κ => 0 := by
  calc
    S = dualFrequencyAction (LinearMap.id : (κ → F2) →ₗ[F2] (κ → F2)) S := by
          rw [dualFrequencyAction_id]
    _ = dualFrequencyAction (L.comp A) S := by
          rw [hLA]
    _ = dualFrequencyAction L (dualFrequencyAction A S) := by
          rw [dualFrequencyAction_comp]
    _ = dualFrequencyAction L (dualFrequencyAction C T) := by
          rw [h]
    _ = dualFrequencyAction (L.comp C) T := by
          rw [dualFrequencyAction_comp]
    _ = dualFrequencyAction (0 : (τ → F2) →ₗ[F2] (κ → F2)) T := by
          rw [hLC]
    _ = fun _ : κ => 0 := by
          rw [dualFrequencyAction_zeroMap]

/--
If a coefficient projection `R` satisfies `R ∘ C = id` and `R ∘ A = 0`, then
`dual A S = dual C T` forces `T = 0`.
-/
theorem right_source_eq_zero_of_dualFrequencyAction_eq_of_projection
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (R : (ι → F2) →ₗ[F2] (τ → F2)) (S : κ → V) (T : τ → V)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id)
    (h : dualFrequencyAction A S = dualFrequencyAction C T) :
    T = fun _ : τ => 0 := by
  symm at h
  exact left_source_eq_zero_of_dualFrequencyAction_eq_of_projection
    C A R T S hRC hRA h

/--
With projections `L, R` separating `A` and `C` (`L ∘ A = id`, `L ∘ C = 0`, `R ∘ A = 0`,
`R ∘ C = id`), `dual A S = dual C T` forces `S = 0` and `T = 0`.
-/
theorem sources_eq_zero_of_dualFrequencyAction_eq_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (S : κ → V) (T : τ → V)
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id)
    (h : dualFrequencyAction A S = dualFrequencyAction C T) :
    S = (fun _ : κ => 0) ∧ T = fun _ : τ => 0 := by
  exact ⟨left_source_eq_zero_of_dualFrequencyAction_eq_of_projection A C L S T hLA hLC h,
    right_source_eq_zero_of_dualFrequencyAction_eq_of_projection A C R S T hRA hRC h⟩

/--
With complementary coefficient projections, `dual A S = dual C T` holds if and only if `S = 0`
and `T = 0`.
-/
theorem dualFrequencyAction_eq_iff_sources_eq_zero_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (S : κ → V) (T : τ → V)
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id) :
    dualFrequencyAction A S = dualFrequencyAction C T ↔
      S = (fun _ : κ => 0) ∧ T = fun _ : τ => 0 := by
  constructor
  · exact sources_eq_zero_of_dualFrequencyAction_eq_of_projections
      A C L R S T hLA hLC hRA hRC
  · rintro ⟨hS, hT⟩
    rw [hS, hT, dualFrequencyAction_zeroSource A, dualFrequencyAction_zeroSource C]

/--
With complementary coefficient projections, `dual A (S + S') = dual C (T + T')` holds if and
only if `S = S'` and `T = T'`.
-/
theorem dualFrequencyAction_add_eq_iff_sources_eq_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (S S' : κ → V) (T T' : τ → V)
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id) :
    dualFrequencyAction A (fun k => S k + S' k) =
        dualFrequencyAction C (fun k => T k + T' k) ↔
      S = S' ∧ T = T' := by
  constructor
  · intro h
    have hzero :=
      (dualFrequencyAction_eq_iff_sources_eq_zero_of_projections
        A C L R (fun k => S k + S' k) (fun k => T k + T' k)
        hLA hLC hRA hRC).mp h
    exact ⟨(source_add_eq_zero_iff_eq_of_f2 S S').mp hzero.1,
      (source_add_eq_zero_iff_eq_of_f2 T T').mp hzero.2⟩
  · rintro ⟨hS, hT⟩
    subst S'
    subst T'
    rw [source_add_eq_zero_iff_eq_of_f2 S S |>.mpr rfl,
      source_add_eq_zero_iff_eq_of_f2 T T |>.mpr rfl,
      dualFrequencyAction_zeroSource A, dualFrequencyAction_zeroSource C]

/-- The coefficient `F̂(S) · Ĝ(T)` of a source-frequency pair `(S, T)` in the product
`F (A x) * G (C x)`. -/
def transportedPairCoeff
    {κ : Type w} {τ : Type*} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ)
    (p : (κ → V) × (τ → V)) : ℝ :=
  fourierCoeff B F p.1 * fourierCoeff B G p.2

/-- The frequency `dual A S + dual C T` to which a source-frequency pair `(S, T)` contributes in
the product `F (A x) * G (C x)`. -/
def transportedPairFrequency
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [AddCommMonoid V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (p : (κ → V) × (τ → V)) : ι → V :=
  fun i => dualFrequencyAction A p.1 i + dualFrequencyAction C p.2 i

/--
For source-frequency pairs `p, q`,
`transportedPairFrequency A C p = transportedPairFrequency A C q` if and only if `dual A (p.1 + q.1) = dual C (p.2 + q.2)`.
-/
theorem transportedPairFrequency_eq_iff_dualFrequencyAction_add_eq
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (p q : (κ → V) × (τ → V)) :
    transportedPairFrequency A C p = transportedPairFrequency A C q ↔
      dualFrequencyAction A (fun k => p.1 k + q.1 k) =
        dualFrequencyAction C (fun k => p.2 k + q.2 k) := by
  rw [dualFrequencyAction_add A p.1 q.1]
  rw [dualFrequencyAction_add C p.2 q.2]
  constructor
  · intro h
    ext i
    exact (add_add_eq_add_add_swap_iff_of_f2
      (dualFrequencyAction A p.1 i) (dualFrequencyAction C p.2 i)
      (dualFrequencyAction A q.1 i) (dualFrequencyAction C q.2 i)).mp
      (congrFun h i)
  · intro h
    ext i
    exact (add_add_eq_add_add_swap_iff_of_f2
      (dualFrequencyAction A p.1 i) (dualFrequencyAction C p.2 i)
      (dualFrequencyAction A q.1 i) (dualFrequencyAction C q.2 i)).mpr
      (congrFun h i)

/--
Complementary coefficient projections make the transported pair-frequency map
injective.
-/
theorem transportedPairFrequency_injective_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id) :
    Function.Injective
      (transportedPairFrequency A C : ((κ → V) × (τ → V)) → ι → V) := by
  intro p q hpq
  have hadd :=
    (transportedPairFrequency_eq_iff_dualFrequencyAction_add_eq A C p q).mp hpq
  have hsources :=
    (dualFrequencyAction_add_eq_iff_sources_eq_of_projections
      A C L R p.1 q.1 p.2 q.2 hLA hLC hRA hRC).mp hadd
  exact Prod.ext hsources.1 hsources.2

/--
Under complementary coefficient projections, equality of transported pair
frequencies is exactly equality of source-frequency pairs.
-/
theorem transportedPairFrequency_eq_iff_pair_eq_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (p q : (κ → V) × (τ → V))
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id) :
    transportedPairFrequency A C p = transportedPairFrequency A C q ↔ p = q := by
  constructor
  · intro h
    exact transportedPairFrequency_injective_of_projections (V := V)
      A C L R hLA hLC hRA hRC h
  · intro h
    rw [h]

/--
With complementary coefficient projections, the double sum of
`transportedPairCoeff q₁ · transportedPairCoeff q₂` over pairs with the same transported frequency
keeps only the diagonal `q₁ = q₂`, giving `∑_p transportedPairCoeff p ^ 2`.
-/
theorem sum_transportedPairCoeff_if_sameFrequency_eq_sum_sq_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id) :
    (∑ q : ((κ → V) × (τ → V)) × ((κ → V) × (τ → V)),
        transportedPairCoeff B F G q.1 * transportedPairCoeff B F G q.2 *
          (if transportedPairFrequency A C q.1 = transportedPairFrequency A C q.2
            then 1 else 0)) =
      ∑ p : (κ → V) × (τ → V), (transportedPairCoeff B F G p) ^ 2 := by
  exact sum_prod_mul_if_eq_of_injective
    (transportedPairCoeff B F G) (transportedPairFrequency A C)
    (transportedPairFrequency_injective_of_projections (V := V)
      A C L R hLA hLC hRA hRC)

/--
The diagonal source-pair coefficient square sum factors as the product of the
two individual Fourier square masses.
-/
theorem sum_transportedPairCoeff_sq_eq_sum_fourierCoeff_sq_mul_sum_fourierCoeff_sq
    {κ : Type w} {τ : Type*} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ) :
    (∑ p : (κ → V) × (τ → V), (transportedPairCoeff B F G p) ^ 2) =
      (∑ S : κ → V, (fourierCoeff B F S) ^ 2) *
        ∑ T : τ → V, (fourierCoeff B G T) ^ 2 := by
  classical
  unfold transportedPairCoeff
  rw [Fintype.sum_prod_type]
  calc
    (∑ S : κ → V, ∑ T : τ → V,
        (fourierCoeff B F S * fourierCoeff B G T) ^ 2)
        = ∑ S : κ → V, ∑ T : τ → V,
            (fourierCoeff B F S) ^ 2 * (fourierCoeff B G T) ^ 2 := by
          apply Finset.sum_congr rfl
          intro S _
          apply Finset.sum_congr rfl
          intro T _
          ring
    _ = ∑ S : κ → V,
        (fourierCoeff B F S) ^ 2 *
          ∑ T : τ → V, (fourierCoeff B G T) ^ 2 := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.mul_sum]
    _ = (∑ S : κ → V, (fourierCoeff B F S) ^ 2) *
        ∑ T : τ → V, (fourierCoeff B G T) ^ 2 := by
          rw [Finset.sum_mul]

/--
Parseval form of the diagonal sum: `∑_p transportedPairCoeff p ^ 2 = E[F²] · E[G²]`.
-/
theorem sum_transportedPairCoeff_sq_eq_avg_sq_mul_avg_sq
    {κ : Type w} {τ : Type*} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ) :
    (∑ p : (κ → V) × (τ → V), (transportedPairCoeff B F G p) ^ 2) =
      Probability.avg (fun x : HVertex κ V => F x ^ 2) *
        Probability.avg (fun y : HVertex τ V => G y ^ 2) := by
  rw [sum_transportedPairCoeff_sq_eq_sum_fourierCoeff_sq_mul_sum_fourierCoeff_sq B F G,
    sum_fourierCoeff_sq_eq_avg_sq B hB F, sum_fourierCoeff_sq_eq_avg_sq B hB G]

/--
The squared fiber sums `∑_a (∑_{s : freq s = a} coeff s)²` equal the double sum of
`coeff s · coeff s'` over pairs in the same fiber.
-/
theorem sum_sq_fiberSums_eq_sum_pair_if_eq
    {σ α : Type*} [Fintype σ] [Fintype α] [DecidableEq α]
    (coeff : σ → ℝ) (freq : σ → α) :
    (∑ a : α, (∑ s : σ, coeff s * (if freq s = a then 1 else 0)) ^ 2) =
      ∑ p : σ × σ,
        coeff p.1 * coeff p.2 * (if freq p.1 = freq p.2 then 1 else 0) := by
  classical
  have hindicator : ∀ x y : α,
      (∑ a : α, ((if x = a then 1 else 0) * (if y = a then 1 else 0) : ℝ)) =
        if x = y then 1 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        rw [ite_eq_right (Ne.symm hax)]
        ring
      · intro hx
        exact False.elim (hx (Finset.mem_univ x))
    · rw [ite_eq_right hxy]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hxa : x = a
      · have hya : y ≠ a := by
          intro h
          exact hxy (hxa.trans h.symm)
        rw [ite_eq_left hxa, ite_eq_right hya]
        ring
      · rw [ite_eq_right hxa]
        ring
  calc
    (∑ a : α, (∑ s : σ, coeff s * (if freq s = a then 1 else 0)) ^ 2)
        = ∑ a : α, ∑ p : σ × σ,
            coeff p.1 * coeff p.2 *
              ((if freq p.1 = a then 1 else 0) *
                (if freq p.2 = a then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [pow_two, Finset.sum_mul_sum]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          ring
    _ = ∑ p : σ × σ, ∑ a : α,
            coeff p.1 * coeff p.2 *
              ((if freq p.1 = a then 1 else 0) *
                (if freq p.2 = a then 1 else 0)) := by
          rw [Finset.sum_comm]
    _ = ∑ p : σ × σ,
        coeff p.1 * coeff p.2 * (if freq p.1 = freq p.2 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.mul_sum]
          rw [hindicator (freq p.1) (freq p.2)]

/--
Filtered form of `sum_sq_fiberSums_eq_sum_pair_if_eq`: the sum of `coeff s · coeff s'` over the
pairs with `freq s = freq s'` equals the sum of the squared fiber sums.
-/
theorem sum_pair_filter_eq_sum_sq_fiberSums
    {σ α : Type*} [Fintype σ] [Fintype α] [DecidableEq α]
    (coeff : σ → ℝ) (freq : σ → α) :
    (∑ p ∈ (Finset.univ : Finset (σ × σ)).filter
        (fun p => freq p.1 = freq p.2),
        coeff p.1 * coeff p.2) =
      ∑ a : α, (∑ s : σ, coeff s * (if freq s = a then 1 else 0)) ^ 2 := by
  classical
  calc
    (∑ p ∈ (Finset.univ : Finset (σ × σ)).filter
        (fun p => freq p.1 = freq p.2),
        coeff p.1 * coeff p.2)
        = ∑ p : σ × σ,
            coeff p.1 * coeff p.2 *
              (if freq p.1 = freq p.2 then 1 else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : freq p.1 = freq p.2
          · simp [hp]
          · simp [hp]
    _ = ∑ a : α, (∑ s : σ, coeff s * (if freq s = a then 1 else 0)) ^ 2 :=
          (sum_sq_fiberSums_eq_sum_pair_if_eq coeff freq).symm

/--
Fourier coefficient formula for the product of two tuple-coordinate pullbacks: the coefficient
of `F (A x) * G (C x)` at `T` is the sum of `transportedPairCoeff p` over the source-frequency
pairs `p` with `transportedPairFrequency A C p = T`.
-/
theorem fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ) (T : ι → V) :
    fourierCoeff B
        (fun x : HVertex ι V =>
          F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) T =
      ∑ p : (κ → V) × (τ → V),
        transportedPairCoeff B F G p *
          (if transportedPairFrequency A C p = T then 1 else 0) := by
  classical
  let coeffF : (κ → V) → ℝ := fun S => fourierCoeff B F S
  let coeffG : (τ → V) → ℝ := fun U => fourierCoeff B G U
  let coeffPair : ((κ → V) × (τ → V)) → ℝ := fun p => coeffF p.1 * coeffG p.2
  let freqPair : ((κ → V) × (τ → V)) → ι → V := fun p i =>
    dualFrequencyAction A p.1 i + dualFrequencyAction C p.2 i
  have hpoint :
      (fun x : HVertex ι V =>
          F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) =
        hCharacterCombination B coeffPair freqPair := by
    funext x
    have hF :
        hCharacterCombination B coeffF (fun S : κ → V => dualFrequencyAction A S) x =
          F (tupleLinearMapAction A x) := by
      have hinv :
          hCharacterCombination B coeffF (fun S : κ → V => S) (tupleLinearMapAction A x) =
            F (tupleLinearMapAction A x) := by
        simpa [coeffF] using
          congrFun (hCharacterCombination_fourierCoeff_eq B hB F) (tupleLinearMapAction A x)
      calc
        hCharacterCombination B coeffF (fun S : κ → V => dualFrequencyAction A S) x =
            hCharacterCombination B coeffF (fun S : κ → V => S)
              (tupleLinearMapAction A x) := by
              rw [hCharacterCombination_tupleLinearMapAction B A coeffF
                (fun S : κ → V => S) x]
        _ = F (tupleLinearMapAction A x) := hinv
    have hG :
        hCharacterCombination B coeffG (fun U : τ → V => dualFrequencyAction C U) x =
          G (tupleLinearMapAction C x) := by
      have hinv :
          hCharacterCombination B coeffG (fun U : τ → V => U) (tupleLinearMapAction C x) =
            G (tupleLinearMapAction C x) := by
        simpa [coeffG] using
          congrFun (hCharacterCombination_fourierCoeff_eq B hB G) (tupleLinearMapAction C x)
      calc
        hCharacterCombination B coeffG (fun U : τ → V => dualFrequencyAction C U) x =
            hCharacterCombination B coeffG (fun U : τ → V => U)
              (tupleLinearMapAction C x) := by
              rw [hCharacterCombination_tupleLinearMapAction B C coeffG
                (fun U : τ → V => U) x]
        _ = G (tupleLinearMapAction C x) := hinv
    rw [← hF, ← hG]
    rw [hCharacterCombination_mul B coeffF coeffG
      (fun S : κ → V => dualFrequencyAction A S)
      (fun U : τ → V => dualFrequencyAction C U) x]
    rfl
  rw [hpoint]
  rw [fourierCoeff_hCharacterCombination B hB coeffPair freqPair T]
  apply Finset.sum_congr rfl
  intro p _
  rfl

/--
Shifted pair-fiber regrouping for one pullback `F ∘ A`: the sum of `Ĝ(S) Ĝ(U)` over frequency
pairs with `S + U = shift`, where `G = F ∘ A`, equals the sum of `F̂(T₂) F̂(T₄)` over source pairs
with `dual A (T₂ + T₄) = shift`.
-/
theorem sum_pair_fourierCoeff_tupleLinearMapAction_shift_eq_sum_source_pair_if
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (F : HVertex κ V → ℝ)
    (shift : ι → V) :
    (∑ p : (ι → V) × (ι → V),
        fourierCoeff B (fun x : HVertex ι V => F (tupleLinearMapAction A x)) p.1 *
          fourierCoeff B (fun x : HVertex ι V => F (tupleLinearMapAction A x)) p.2 *
          (if (fun i => p.1 i + p.2 i) = shift then 1 else 0)) =
      ∑ T2 : κ → V, ∑ T4 : κ → V,
        fourierCoeff B F T2 * fourierCoeff B F T4 *
          (if dualFrequencyAction A (fun k => T2 k + T4 k) = shift then 1 else 0) := by
  classical
  let G : HVertex ι V → ℝ := fun x => F (tupleLinearMapAction A x)
  let pullCoeff : (ι → V) → ℝ := fun S => fourierCoeff B G S
  calc
    (∑ p : (ι → V) × (ι → V),
        fourierCoeff B (fun x : HVertex ι V => F (tupleLinearMapAction A x)) p.1 *
          fourierCoeff B (fun x : HVertex ι V => F (tupleLinearMapAction A x)) p.2 *
          (if (fun i => p.1 i + p.2 i) = shift then 1 else 0))
        = ∑ S : ι → V, pullCoeff S * pullCoeff (fun i => shift i + S i) := by
          exact sum_pair_frequency_add_eq_convolution pullCoeff pullCoeff shift
    _ = fourierCoeff B (fun x : HVertex ι V => G x * G x) shift := by
          rw [fourierCoeff_mul_eq_sum_fourierCoeff_mul_fourierCoeff_add B hB G G shift]
    _ = ∑ p : (κ → V) × (κ → V),
          transportedPairCoeff B F F p *
            (if transportedPairFrequency A A p = shift then 1 else 0) := by
          exact fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if B hB A A F F shift
    _ = ∑ T2 : κ → V, ∑ T4 : κ → V,
          fourierCoeff B F T2 * fourierCoeff B F T4 *
            (if dualFrequencyAction A (fun k => T2 k + T4 k) = shift then 1 else 0) := by
          unfold transportedPairCoeff transportedPairFrequency
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro T2 _
          apply Finset.sum_congr rfl
          intro T4 _
          rw [dualFrequencyAction_add A T2 T4]

/--
Fourier coefficients under reindexing of the tuple coordinates by `e : ι ≃ κ`: the coefficient
of `w ↦ G (w ∘ e)` at `U` is the coefficient of `G` at `U ∘ e`. This is the frequency-side
counterpart of `avg_comp_equiv`.
-/
theorem fourierCoeff_comp_domainEquiv
    {ι κ : Type*} {V : Type u}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex ι V → ℝ) (e : ι ≃ κ) (U : κ → V) :
    fourierCoeff B (fun w : HVertex κ V => G (fun i => w (e i))) U =
      fourierCoeff B G (fun i => U (e i)) := by
  classical
  unfold fourierCoeff
  rw [← avg_comp_equiv (Equiv.arrowCongr e (Equiv.refl V))
    (fun w : HVertex κ V => G (fun i => w (e i)) * hCharacter B U w)]
  apply Probability.avg_eq_of_const
  intro v
  have hval : ∀ i : ι, (Equiv.arrowCongr e (Equiv.refl V)) v (e i) = v i := by
    intro i
    simp [Equiv.arrowCongr_apply]
  have hchar :
      hCharacter B U ((Equiv.arrowCongr e (Equiv.refl V)) v) =
        hCharacter B (fun i => U (e i)) v := by
    unfold hCharacter
    rw [← Equiv.prod_comp e
      (fun j => walsh B (U j) ((Equiv.arrowCongr e (Equiv.refl V)) v j))]
    apply Finset.prod_congr rfl
    intro i _
    rw [hval i]
  simp only [hval]
  rw [hchar]

/--
Split-index version of
`sum_pair_fourierCoeff_tupleLinearMapAction_shift_eq_sum_source_pair_if`. After reindexing the
pullback coordinates through `e : ι ≃ S ⊕ L`, the source-frequency pair sum filtered by
`dual A (T₂ + T₄) = (Sum.elim staticShift liveShift) ∘ e` equals the frequency-pair convolution
of the pulled-back function at the split shift `Sum.elim staticShift liveShift`. That
convolution (the left side of the Lean statement) is the input of
`sum_pair_fourierCoeff_split_shift_eq_sum_avg_fourierCoeff_restrict_fixedStatic_sum_shifted_mul`
in Lemmas 7.2 and 7.3 of TR18-006.
-/
theorem sum_pair_fourierCoeff_tupleLinearMapAction_split_shift_eq_sum_source_pair_if
    {κ : Type w} {ι S L : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (e : ι ≃ S ⊕ L)
    (F : HVertex κ V → ℝ) (staticShift : S → V) (liveShift : L → V) :
    (∑ p : (S ⊕ L → V) × (S ⊕ L → V),
        fourierCoeff B
            (fun y : HVertex (S ⊕ L) V =>
              F (tupleLinearMapAction A (fun i => y (e i)))) p.1 *
          fourierCoeff B
            (fun y : HVertex (S ⊕ L) V =>
              F (tupleLinearMapAction A (fun i => y (e i)))) p.2 *
          (if (fun x => p.1 x + p.2 x) = Sum.elim staticShift liveShift then
            1 else 0)) =
      ∑ T2 : κ → V, ∑ T4 : κ → V,
        fourierCoeff B F T2 * fourierCoeff B F T4 *
          (if dualFrequencyAction A (fun k => T2 k + T4 k) =
              fun i => Sum.elim staticShift liveShift (e i) then
            1 else 0) := by
  classical
  let Gfin : HVertex ι V → ℝ := fun x => F (tupleLinearMapAction A x)
  let Gsplit : HVertex (S ⊕ L) V → ℝ := fun y => Gfin (fun i => y (e i))
  let freqEquiv : (ι → V) ≃ (S ⊕ L → V) := Equiv.arrowCongr e (Equiv.refl V)
  let pairEquiv :
      ((ι → V) × (ι → V)) ≃ ((S ⊕ L → V) × (S ⊕ L → V)) :=
    Equiv.prodCongr freqEquiv freqEquiv
  have hcoeff : ∀ U : ι → V,
      fourierCoeff B Gsplit (freqEquiv U) = fourierCoeff B Gfin U := by
    intro U
    have hrel := fourierCoeff_comp_domainEquiv B Gfin e (freqEquiv U)
    have hfreq : (fun i : ι => freqEquiv U (e i)) = U := by
      funext i
      simp [freqEquiv, Equiv.arrowCongr_apply]
    rw [hrel, hfreq]
  have hguard : ∀ p : (ι → V) × (ι → V),
      ((fun x : S ⊕ L => freqEquiv p.1 x + freqEquiv p.2 x) =
          Sum.elim staticShift liveShift) ↔
        ((fun i : ι => p.1 i + p.2 i) =
          fun i => Sum.elim staticShift liveShift (e i)) := by
    intro p
    constructor
    · intro h
      funext i
      have hx := congrFun h (e i)
      simpa [freqEquiv, Equiv.arrowCongr_apply] using hx
    · intro h
      funext x
      have hx := congrFun h (e.symm x)
      have hex : e (e.symm x) = x := e.apply_symm_apply x
      simpa [freqEquiv, Equiv.arrowCongr_apply, hex] using hx
  calc
    (∑ p : (S ⊕ L → V) × (S ⊕ L → V),
        fourierCoeff B
            (fun y : HVertex (S ⊕ L) V =>
              F (tupleLinearMapAction A (fun i => y (e i)))) p.1 *
          fourierCoeff B
            (fun y : HVertex (S ⊕ L) V =>
              F (tupleLinearMapAction A (fun i => y (e i)))) p.2 *
          (if (fun x => p.1 x + p.2 x) = Sum.elim staticShift liveShift then
            1 else 0))
        = ∑ p : (S ⊕ L → V) × (S ⊕ L → V),
            fourierCoeff B Gsplit p.1 * fourierCoeff B Gsplit p.2 *
              (if (fun x => p.1 x + p.2 x) = Sum.elim staticShift liveShift then
                1 else 0) := by
          rfl
    _ = ∑ p : (ι → V) × (ι → V),
          fourierCoeff B Gsplit (freqEquiv p.1) *
            fourierCoeff B Gsplit (freqEquiv p.2) *
            (if (fun x => freqEquiv p.1 x + freqEquiv p.2 x) =
                Sum.elim staticShift liveShift then
              1 else 0) := by
          exact (Equiv.sum_comp pairEquiv
            (fun p : (S ⊕ L → V) × (S ⊕ L → V) =>
              fourierCoeff B Gsplit p.1 * fourierCoeff B Gsplit p.2 *
                (if (fun x => p.1 x + p.2 x) = Sum.elim staticShift liveShift then
                  1 else 0))).symm
    _ = ∑ p : (ι → V) × (ι → V),
          fourierCoeff B Gfin p.1 * fourierCoeff B Gfin p.2 *
            (if (fun i => p.1 i + p.2 i) =
                fun i => Sum.elim staticShift liveShift (e i) then
              1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [hcoeff p.1, hcoeff p.2]
          by_cases h :
              (fun x : S ⊕ L => freqEquiv p.1 x + freqEquiv p.2 x) =
                Sum.elim staticShift liveShift
          · rw [ite_eq_left h, ite_eq_left ((hguard p).mp h)]
          · have hnot :
                (fun i : ι => p.1 i + p.2 i) ≠
                  fun i => Sum.elim staticShift liveShift (e i) := by
              intro h'
              exact h ((hguard p).mpr h')
            rw [ite_eq_right h, ite_eq_right hnot]
    _ = ∑ T2 : κ → V, ∑ T4 : κ → V,
        fourierCoeff B F T2 * fourierCoeff B F T4 *
          (if dualFrequencyAction A (fun k => T2 k + T4 k) =
              fun i => Sum.elim staticShift liveShift (e i) then
            1 else 0) := by
          exact sum_pair_fourierCoeff_tupleLinearMapAction_shift_eq_sum_source_pair_if
            B hB A F (fun i => Sum.elim staticShift liveShift (e i))

/--
Parseval for the product of two pullbacks: `E[(F (A x) G (C x))²]` is the sum over `T` of the
squared sums of `transportedPairCoeff p` over the pairs `p` with
`dual A p.1 + dual C p.2 = T`.
-/
theorem avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_sq
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        (F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) ^ 2) =
      ∑ T : ι → V,
        (∑ p : (κ → V) × (τ → V),
          transportedPairCoeff B F G p *
            (if transportedPairFrequency A C p = T then 1 else 0)) ^ 2 := by
  rw [← sum_fourierCoeff_sq_eq_avg_sq B hB
    (fun x : HVertex ι V =>
      F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x))]
  apply Finset.sum_congr rfl
  intro T _
  rw [fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if B hB A C F G T]

/--
The product-pullback square mass as a double sum over source-frequency pairs `q₁, q₂`, restricted
to pairs with equal transported frequency.
-/
theorem avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_same_frequency
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        (F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) ^ 2) =
      ∑ q : ((κ → V) × (τ → V)) × ((κ → V) × (τ → V)),
        transportedPairCoeff B F G q.1 * transportedPairCoeff B F G q.2 *
          (if transportedPairFrequency A C q.1 = transportedPairFrequency A C q.2
            then 1 else 0) := by
  rw [avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_sq B hB A C F G]
  exact sum_sq_fiberSums_eq_sum_pair_if_eq
    (transportedPairCoeff B F G) (transportedPairFrequency A C)

/--
If the two coefficient maps have complementary projections, the product-pullback square mass is
the diagonal sum `∑_p transportedPairCoeff p ^ 2`.
-/
theorem avg_mul_tupleLinearMapAction_sq_eq_sum_transportedPairCoeff_sq_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ)
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id) :
    Probability.avg (fun x : HVertex ι V =>
        (F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) ^ 2) =
      ∑ p : (κ → V) × (τ → V), (transportedPairCoeff B F G p) ^ 2 := by
  rw [avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_same_frequency B hB A C F G]
  exact sum_transportedPairCoeff_if_sameFrequency_eq_sum_sq_of_projections
    B F G A C L R hLA hLC hRA hRC

/--
If the two coefficient maps have complementary projections, then
`E[(F (A x) G (C x))²] = E[F²] · E[G²]`.
-/
theorem avg_mul_tupleLinearMapAction_sq_eq_avg_sq_mul_avg_sq_of_projections
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (L : (ι → F2) →ₗ[F2] (κ → F2)) (R : (ι → F2) →ₗ[F2] (τ → F2))
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ)
    (hLA : L.comp A = LinearMap.id) (hLC : L.comp C = 0)
    (hRA : R.comp A = 0) (hRC : R.comp C = LinearMap.id) :
    Probability.avg (fun x : HVertex ι V =>
        (F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) ^ 2) =
      Probability.avg (fun x : HVertex κ V => F x ^ 2) *
        Probability.avg (fun y : HVertex τ V => G y ^ 2) := by
  rw [avg_mul_tupleLinearMapAction_sq_eq_sum_transportedPairCoeff_sq_of_projections
    B hB A C L R F G hLA hLC hRA hRC]
  exact sum_transportedPairCoeff_sq_eq_avg_sq_mul_avg_sq B hB F G

/--
The product-pullback square mass as a double sum over source-frequency pairs
`q₁ = (S, U)`, `q₂ = (S', U')`, restricted to `dual A (S + S') = dual C (U + U')`.
-/
theorem avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_transport_add_eq
    {κ : Type w} {τ : Type*} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (τ → F2) →ₗ[F2] (ι → F2))
    (F : HVertex κ V → ℝ) (G : HVertex τ V → ℝ) :
    Probability.avg (fun x : HVertex ι V =>
        (F (tupleLinearMapAction A x) * G (tupleLinearMapAction C x)) ^ 2) =
      ∑ q : ((κ → V) × (τ → V)) × ((κ → V) × (τ → V)),
        transportedPairCoeff B F G q.1 * transportedPairCoeff B F G q.2 *
          (if dualFrequencyAction A (fun k => q.1.1 k + q.2.1 k) =
              dualFrequencyAction C (fun k => q.1.2 k + q.2.2 k)
            then 1 else 0) := by
  rw [avg_mul_tupleLinearMapAction_sq_eq_sum_pair_if_same_frequency B hB A C F G]
  apply Finset.sum_congr rfl
  intro q _
  have hiff := transportedPairFrequency_eq_iff_dualFrequencyAction_add_eq A C q.1 q.2
  by_cases hfreq : transportedPairFrequency A C q.1 = transportedPairFrequency A C q.2
  · have hadd := hiff.mp hfreq
    rw [ite_eq_left hfreq, ite_eq_left hadd]
  · have hadd_ne :
        dualFrequencyAction A (fun k => q.1.1 k + q.2.1 k) ≠
          dualFrequencyAction C (fun k => q.1.2 k + q.2.2 k) := by
      intro hadd
      exact hfreq (hiff.mpr hadd)
    rw [ite_eq_right hfreq, ite_eq_right hadd_ne]

end Grassmann.Pseudorandom
