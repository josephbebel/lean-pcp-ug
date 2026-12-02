import Boolean.FiniteGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic
import Probability.Average.Lemmas

/-!
# The rank-one walk on tuple space

The auxiliary graph `H_{k,l}` of Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), Definition 2.1.  The vertices are tuples of vectors
(`HVertex`), and one step adds the same ambient vector to an arbitrary subset of the coordinates
(`rankOneStep`, `HOperator`).

The main results are the character calculation of Lemma 2.10: a tuple character `hCharacter B T`
(Definition 2.9), for a pairing `B` with orthogonal Walsh characters (`PairingOrthogonal`), is an
eigenfunction of `HOperator` whose eigenvalue is the mass of coefficient choices `b` with
`∑ i, b_i T_i = 0` (`HOperator_hCharacter`), and that mass is
`2^{-dim Span(T_i)}` (`frequencyZeroMass_eq_inv_pow_frequencyRank`,
`HOperator_hCharacter_explicitEigenvalue`).  Combinations of characters of one level are
eigenfunctions with the level's eigenvalue (`HOperator_hCharacterCombination_sameLevel`).
-/

noncomputable section

open scoped BigOperators

namespace Grassmann

open Boolean

universe u v

/-- Vertices of the `H` graph: tuples of ambient vectors. -/
abbrev HVertex (ι : Type u) (V : Type v) := ι → V

/-- The neighbor operation `x_i ↦ x_i + b_i • y` from TR18-006, Definition 2.1. -/
def rankOneStep {ι : Type u} {V : Type v} [Add V] [SMul F2 V]
    (x : HVertex ι V) (y : V) (b : ι → F2) : HVertex ι V :=
  fun i => x i + b i • y

/-- The transition operator of the rank-one tuple walk: `(H f)(x)` is the average of
`f (fun i => x i + b i • y)` over uniform coefficients `b : ι → F₂` and uniform `y : V`. -/
def HOperator {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι] [Fintype V]
    [Add V] [SMul F2 V] (f : HVertex ι V → ℝ) (x : HVertex ι V) : ℝ :=
  Probability.avg (fun b : ι → F2 => Probability.avg (fun y : V => f (rankOneStep x y b)))

/-- The `H` transition operator preserves finite sums. -/
theorem HOperator_sum {σ : Type*} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype V] [Add V] [SMul F2 V]
    (f : σ → HVertex ι V → ℝ) (x : HVertex ι V) :
    HOperator (fun z => ∑ s, f s z) x = ∑ s, HOperator (f s) x := by
  classical
  unfold HOperator
  calc
    Probability.avg (fun b : ι → F2 =>
        Probability.avg (fun y : V => ∑ s, f s (rankOneStep x y b)))
        = Probability.avg (fun b : ι → F2 =>
            ∑ s, Probability.avg (fun y : V => f s (rankOneStep x y b))) := by
          congr 1
          funext b
          rw [Probability.avg_sum_comm]
    _ = ∑ s, Probability.avg (fun b : ι → F2 =>
        Probability.avg (fun y : V => f s (rankOneStep x y b))) := by
          rw [Probability.avg_sum_comm]

/-- Constants pull through the `H` transition operator. -/
theorem HOperator_const_mul {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Add V] [SMul F2 V]
    (c : ℝ) (f : HVertex ι V → ℝ) (x : HVertex ι V) :
    HOperator (fun z => c * f z) x = c * HOperator f x := by
  unfold HOperator
  calc
    Probability.avg (fun b : ι → F2 =>
        Probability.avg (fun y : V => c * f (rankOneStep x y b)))
        = Probability.avg (fun b : ι → F2 =>
            c * Probability.avg (fun y : V => f (rankOneStep x y b))) := by
          congr 1
          funext b
          rw [Probability.avg_mul_left]
    _ = c * Probability.avg (fun b : ι → F2 =>
        Probability.avg (fun y : V => f (rankOneStep x y b))) := by
          rw [Probability.avg_mul_left]

/-- The `{±1}` sign associated to an element of `F₂`. -/
def f2Sign (a : F2) : ℝ :=
  if a = 0 then 1 else -1

@[simp] theorem f2Sign_zero : f2Sign 0 = 1 := by
  simp [f2Sign]

@[simp] theorem f2Sign_one : f2Sign 1 = -1 := by
  norm_num [f2Sign]

/-- The character law for the additive group of `F₂`. -/
theorem f2Sign_add (a b : F2) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  by_cases ha : a = 0
  · subst a
    simp [f2Sign]
  · by_cases hb : b = 0
    · subst b
      simp [f2Sign]
    · have ha1 : a = 1 := by
        fin_cases a
        · exact False.elim (ha rfl)
        · rfl
      have hb1 : b = 1 := by
        fin_cases b
        · exact False.elim (hb rfl)
        · rfl
      subst a
      subst b
      have h : (1 : F2) + 1 = 0 := by decide
      rw [h]
      simp [f2Sign]

@[simp] theorem f2Sign_sq (a : F2) : f2Sign a ^ 2 = 1 := by
  fin_cases a <;> norm_num [f2Sign]

/-- The sign of a finite sum is the product of the signs. -/
theorem f2Sign_sum_finset {α : Type*} (s : Finset α) (f : α → F2) :
    f2Sign (s.sum f) = s.prod (fun a => f2Sign (f a)) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp
  · intro a s has ih
    rw [Finset.sum_insert has, Finset.prod_insert has, f2Sign_add, ih]

/-- The sign of an indexed sum over a finite type is the product of the signs. -/
theorem f2Sign_sum {α : Type*} [Fintype α] (f : α → F2) :
    f2Sign (∑ a, f a) = ∏ a, f2Sign (f a) := by
  classical
  exact f2Sign_sum_finset Finset.univ f

/-- Walsh character associated to a bilinear pairing. -/
def walsh {V : Type v} [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (r x : V) : ℝ :=
  f2Sign (B r x)

/-- Walsh characters are additive in the point argument. -/
theorem walsh_add_right {V : Type v} [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (r x y : V) :
    walsh B r (x + y) = walsh B r x * walsh B r y := by
  unfold walsh
  rw [map_add]
  exact f2Sign_add _ _

/-- Walsh characters are additive in the frequency argument. -/
theorem walsh_add_left {V : Type v} [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (r s x : V) :
    walsh B (r + s) x = walsh B r x * walsh B s x := by
  unfold walsh
  rw [map_add]
  exact f2Sign_add _ _

@[simp] theorem walsh_sq {V : Type v} [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (r x : V) :
    walsh B r x ^ 2 = 1 := by
  unfold walsh
  exact f2Sign_sq _

/-- Tuple character `χ_{T_1,...,T_l}` from TR18-006, Definition 2.9. -/
def hCharacter {ι : Type u} {V : Type v} [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (T : ι → V) (x : HVertex ι V) : ℝ :=
  ∏ i, walsh B (T i) (x i)

@[simp] theorem hCharacter_sq {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V)
    (x : HVertex ι V) :
    hCharacter B T x ^ 2 = 1 := by
  classical
  unfold hCharacter
  rw [sq]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (by
    intro i _
    rw [← sq]
    exact walsh_sq B (T i) (x i))

/-- Tuple characters multiply by adding their frequency tuples. -/
theorem hCharacter_add {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (S T : ι → V)
    (x : HVertex ι V) :
    hCharacter B (fun i => S i + T i) x = hCharacter B S x * hCharacter B T x := by
  classical
  unfold hCharacter
  calc
    (∏ i, walsh B (S i + T i) (x i))
        = ∏ i, (walsh B (S i) (x i) * walsh B (T i) (x i)) := by
          apply Finset.prod_congr rfl
          intro i _
          exact walsh_add_left B (S i) (T i) (x i)
    _ = (∏ i, walsh B (S i) (x i)) * ∏ i, walsh B (T i) (x i) := by
          rw [Finset.prod_mul_distrib]

/-- A finite linear combination of tuple characters. -/
def hCharacterCombination {σ : Type*} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (coeff : σ → ℝ) (T : σ → ι → V) (x : HVertex ι V) : ℝ :=
  ∑ s, coeff s * hCharacter B (T s) x

/-- The product of two finite character combinations expands over pairwise frequency sums. -/
theorem hCharacterCombination_mul {σ τ : Type*} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype τ] [Fintype ι] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (coeffS : σ → ℝ) (coeffT : τ → ℝ)
    (S : σ → ι → V) (T : τ → ι → V) (x : HVertex ι V) :
    hCharacterCombination B coeffS S x * hCharacterCombination B coeffT T x =
      ∑ p : σ × τ, coeffS p.1 * coeffT p.2 *
        hCharacter B (fun i => S p.1 i + T p.2 i) x := by
  classical
  unfold hCharacterCombination
  rw [Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [hCharacter_add]
  ring

/-- The linear combination `b ↦ ∑ i, b_i T_i` of tuple frequencies. -/
def frequencyCombination {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommMonoid V] [Module F2 V] (T : ι → V) : (ι → F2) →ₗ[F2] V :=
  Fintype.linearCombination F2 T

/-- The range of frequency-combinations is exactly the span of the tuple frequencies. -/
theorem range_frequencyCombination {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommMonoid V] [Module F2 V] (T : ι → V) :
    LinearMap.range (frequencyCombination T) = Submodule.span F2 (Set.range T) := by
  exact Fintype.range_linearCombination F2 T

/-- The Fourier level/rank of a frequency tuple: `dim Span(T_1,...,T_l)`. -/
def frequencyRank {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (T : ι → V) : ℕ :=
  Module.finrank F2 (Submodule.span F2 (Set.range T))

/-- The frequency rank can be computed as the rank of the frequency-combination map. -/
theorem frequencyRank_eq_finrank_range {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (T : ι → V) :
    frequencyRank T = Module.finrank F2 (LinearMap.range (frequencyCombination T)) := by
  unfold frequencyRank
  rw [range_frequencyCombination]

/-- A linearly independent frequency tuple has rank equal to the number of coordinates. -/
theorem frequencyRank_eq_card_of_linearIndependent {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] {T : ι → V} (hT : LinearIndependent F2 T) :
    frequencyRank T = Fintype.card ι := by
  unfold frequencyRank
  exact finrank_span_eq_card hT

/-- A finite `F₂`-vector space has cardinality `2 ^ finrank`. -/
theorem fintypeCard_f2VectorSpace (W : Type*) [AddCommGroup W] [Module F2 W] [Fintype W] :
    Fintype.card W = 2 ^ Module.finrank F2 W := by
  classical
  have : Module.Finite F2 W :=
    (Module.finite_iff_finite (R := F2) (M := W)).mpr inferInstance
  let e : W ≃ₗ[F2] (Fin (Module.finrank F2 W) → F2) :=
    LinearEquiv.ofFinrankEq W (Fin (Module.finrank F2 W) → F2) (by
      simp)
  calc
    Fintype.card W = Fintype.card (Fin (Module.finrank F2 W) → F2) :=
      Fintype.card_congr e.toEquiv
    _ = 2 ^ Module.finrank F2 W := by
      simp [F2]

/-- Real-valued cardinality form for finite `F₂`-vector spaces. -/
theorem realCard_f2VectorSpace (W : Type*) [AddCommGroup W] [Module F2 W] [Fintype W] :
    (Fintype.card W : ℝ) = (2 : ℝ) ^ Module.finrank F2 W := by
  rw [fintypeCard_f2VectorSpace W]
  norm_num

/-- Mass of coefficient choices for which the induced frequency is zero. -/
def frequencyZeroMass {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module F2 V] [DecidableEq V] (T : ι → V) : ℝ :=
  Probability.avg (fun b : ι → F2 => if frequencyCombination T b = 0 then 1 else 0)

/-- `frequencyZeroMass` is the density of the zero fiber of `frequencyCombination`. -/
theorem frequencyZeroMass_eq_card_zeroFiber {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [AddCommMonoid V] [Module F2 V] [DecidableEq V]
    (T : ι → V) :
    frequencyZeroMass T =
      (Fintype.card {b : ι → F2 // frequencyCombination T b = 0} : ℝ) /
        (Fintype.card (ι → F2) : ℝ) := by
  unfold frequencyZeroMass
  rw [Probability.avg_dite_indicator]
  rw [Fintype.card_subtype]

/--
The zero-combination mass is exactly `2^{-rank}`.

This is the cardinality part of TR18-006 Lemma 2.10: a uniformly random coefficient
vector `b` lands in the kernel of `b ↦ ∑ i, b_i T_i` with probability inverse to the
size of its range, i.e. inverse to `2 ^ dim Span(T_i)`.
-/
theorem frequencyZeroMass_eq_inv_pow_frequencyRank {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V] [DecidableEq V]
    (T : ι → V) :
    frequencyZeroMass T = ((2 : ℝ) ^ frequencyRank T)⁻¹ := by
  classical
  let f : (ι → F2) →ₗ[F2] V := frequencyCombination T
  rw [frequencyZeroMass_eq_card_zeroFiber]
  let : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  let e : {b : ι → F2 // f b = 0} ≃ LinearMap.ker f :=
    { toFun := fun b => ⟨b.1, b.2⟩
      invFun := fun b => ⟨b.1, b.2⟩
      left_inv := by
        intro b
        rfl
      right_inv := by
        intro b
        rfl }
  have hzeroFiber :
      (Fintype.card {b : ι → F2 // frequencyCombination T b = 0} : ℝ) =
        (Fintype.card (LinearMap.ker f) : ℝ) := by
    change (Fintype.card {b : ι → F2 // f b = 0} : ℝ) =
      (Fintype.card (LinearMap.ker f) : ℝ)
    rw [Fintype.card_congr e]
  rw [hzeroFiber]
  rw [realCard_f2VectorSpace (LinearMap.ker f), realCard_f2VectorSpace (ι → F2)]
  have hrank : Module.finrank F2 (ι → F2) =
      Module.finrank F2 (LinearMap.range f) + Module.finrank F2 (LinearMap.ker f) := by
    exact (LinearMap.finrank_range_add_finrank_ker f).symm
  rw [hrank, pow_add]
  have hker : (2 : ℝ) ^ Module.finrank F2 (LinearMap.ker f) ≠ 0 := by
    positivity
  field_simp [hker]
  rw [frequencyRank_eq_finrank_range]

/-- The pairing `B` has orthogonal Walsh characters: the average of `walsh B r` over `V` is `1`
for `r = 0` and `0` for every `r ≠ 0`. -/
def PairingOrthogonal {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) : Prop :=
  ∀ r : V, Probability.avg (fun y : V => walsh B r y) = if r = 0 then 1 else 0

/-- Perturbing each coordinate by `b_i • y` contributes the combined frequency. -/
theorem walsh_rankOne_perturbation {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V) (y : V)
    (b : ι → F2) :
    (∏ i, walsh B (T i) (b i • y)) = walsh B (frequencyCombination T b) y := by
  classical
  unfold walsh frequencyCombination
  rw [← f2Sign_sum]
  congr 1
  rw [Fintype.linearCombination_apply]
  calc
    (∑ i, B (T i) (b i • y))
        = ∑ i, B (b i • T i) y := by
          apply Finset.sum_congr rfl
          intro i _
          simp [map_smul]
    _ = B (∑ i, b i • T i) y := by
          simp

/-- Formula for a tuple character after one rank-one perturbation. -/
theorem hCharacter_rankOneStep {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V)
    (x : HVertex ι V) (y : V) (b : ι → F2) :
    hCharacter B T (rankOneStep x y b) =
      hCharacter B T x * walsh B (frequencyCombination T b) y := by
  classical
  unfold hCharacter rankOneStep
  calc
    (∏ i, walsh B (T i) (x i + b i • y))
        = ∏ i, (walsh B (T i) (x i) * walsh B (T i) (b i • y)) := by
          apply Finset.prod_congr rfl
          intro i _
          exact walsh_add_right B (T i) (x i) (b i • y)
    _ = (∏ i, walsh B (T i) (x i)) *
        (∏ i, walsh B (T i) (b i • y)) := by
          rw [Finset.prod_mul_distrib]
    _ = (∏ i, walsh B (T i) (x i)) *
        walsh B (frequencyCombination T b) y := by
          rw [walsh_rankOne_perturbation]

/--
For a pairing `B` with orthogonal Walsh characters, the `H` transition operator multiplies the
tuple character `hCharacter B T` by `frequencyZeroMass T`, the probability that a uniform `b`
satisfies `∑ i, b_i T_i = 0`.

This is TR18-006 Lemma 2.10 except for the count identifying `frequencyZeroMass T` with
`2^{-dim Span(T_i)}` (`frequencyZeroMass_eq_inv_pow_frequencyRank`).
-/
theorem HOperator_hCharacter {ι : Type u} {V : Type v} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (hB : PairingOrthogonal B) (T : ι → V) (x : HVertex ι V) :
    HOperator (hCharacter B T) x = hCharacter B T x * frequencyZeroMass T := by
  classical
  unfold HOperator frequencyZeroMass
  calc
    Probability.avg (fun b : ι → F2 =>
        Probability.avg (fun y : V => hCharacter B T (rankOneStep x y b)))
        = Probability.avg (fun b : ι → F2 =>
            Probability.avg (fun y : V =>
              hCharacter B T x * walsh B (frequencyCombination T b) y)) := by
          congr 1
          funext b
          congr 1
          funext y
          rw [hCharacter_rankOneStep]
    _ = Probability.avg (fun b : ι → F2 =>
        hCharacter B T x * Probability.avg (fun y : V =>
          walsh B (frequencyCombination T b) y)) := by
          congr 1
          funext b
          rw [Probability.avg_mul_left]
    _ = Probability.avg (fun b : ι → F2 =>
        hCharacter B T x * (if frequencyCombination T b = 0 then 1 else 0)) := by
          congr 1
          funext b
          rw [hB]
    _ = hCharacter B T x *
        Probability.avg (fun b : ι → F2 =>
          if frequencyCombination T b = 0 then 1 else 0) := by
          rw [Probability.avg_mul_left]

/-- Pointwise eigenfunction form of the exact character calculation. -/
theorem HOperator_hCharacter_eigenfunction {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B) (T : ι → V) :
    HOperator (hCharacter B T) = fun x => frequencyZeroMass T * hCharacter B T x := by
  funext x
  rw [HOperator_hCharacter B hB T x]
  ring

/--
TR18-006 Lemma 2.10 for the `H` walk, stated in terms of the frequency rank:
tuple characters are eigenfunctions with eigenvalue `2^{-dim Span(T_i)}`.
-/
theorem HOperator_hCharacter_explicitEigenvalue {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B) (T : ι → V) :
    HOperator (hCharacter B T) =
      fun x => ((2 : ℝ) ^ frequencyRank T)⁻¹ * hCharacter B T x := by
  funext x
  rw [HOperator_hCharacter B hB T x, frequencyZeroMass_eq_inv_pow_frequencyRank]
  ring

/--
Finite sums of tuple characters from one Fourier level are eigenfunctions with
the corresponding level eigenvalue.

This is the finite-linear-combination form of Definition 2.11: once every retained
frequency tuple has rank `i`, the `H` operator scales their sum by `2^{-i}`.
-/
theorem HOperator_hCharacterCombination_sameLevel {σ : Type*} {ι : Type u}
    {V : Type v} [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (hB : PairingOrthogonal B) (coeff : σ → ℝ) (T : σ → ι → V) (i : ℕ)
    (hRank : ∀ s, frequencyRank (T s) = i) :
    HOperator (hCharacterCombination B coeff T) =
      fun x => ((2 : ℝ) ^ i)⁻¹ * hCharacterCombination B coeff T x := by
  classical
  funext x
  unfold hCharacterCombination
  rw [HOperator_sum]
  calc
    ∑ s, HOperator (fun z => coeff s * hCharacter B (T s) z) x
        = ∑ s, coeff s * HOperator (hCharacter B (T s)) x := by
          apply Finset.sum_congr rfl
          intro s _
          rw [HOperator_const_mul]
    _ = ∑ s, coeff s * (((2 : ℝ) ^ i)⁻¹ * hCharacter B (T s) x) := by
          apply Finset.sum_congr rfl
          intro s _
          have hs := congr_fun (HOperator_hCharacter_explicitEigenvalue B hB (T s)) x
          rw [hs, hRank s]
    _ = ((2 : ℝ) ^ i)⁻¹ * ∑ s, coeff s * hCharacter B (T s) x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring

/--
Finite sums of tuple characters are eigenfunctions when every nonzero
coefficient is supported on one Fourier level.
-/
theorem HOperator_hCharacterCombination_level_of_coeff_ne_zero {σ : Type*}
    {ι : Type u} {V : Type v} [Fintype σ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B) (coeff : σ → ℝ)
    (T : σ → ι → V) (i : ℕ) (hRank : ∀ s, coeff s ≠ 0 → frequencyRank (T s) = i) :
    HOperator (hCharacterCombination B coeff T) =
      fun x => ((2 : ℝ) ^ i)⁻¹ * hCharacterCombination B coeff T x := by
  classical
  funext x
  unfold hCharacterCombination
  rw [HOperator_sum]
  calc
    ∑ s, HOperator (fun z => coeff s * hCharacter B (T s) z) x
        = ∑ s, coeff s * HOperator (hCharacter B (T s)) x := by
          apply Finset.sum_congr rfl
          intro s _
          rw [HOperator_const_mul]
    _ = ∑ s, coeff s * (((2 : ℝ) ^ i)⁻¹ * hCharacter B (T s) x) := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : coeff s = 0
          · rw [hs]
            ring
          · have hchar := congr_fun (HOperator_hCharacter_explicitEigenvalue B hB (T s)) x
            rw [hchar, hRank s hs]
    _ = ((2 : ℝ) ^ i)⁻¹ * ∑ s, coeff s * hCharacter B (T s) x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring

end Grassmann
