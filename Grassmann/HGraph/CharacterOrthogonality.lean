import Grassmann.HGraph.BasisInvariant

/-!
# Orthogonality of tuple characters

Orthogonality of the tuple characters `hCharacter B T` of Khot, Minzer and Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), Definition 2.9, under the
uniform average over tuples, assuming the pairing `B` has orthogonal Walsh characters
(`PairingOrthogonal`).  A character has average `1` if all its frequencies vanish and `0`
otherwise (`avg_hCharacter_eq_if_forall_eq_zero`); the proof isolates one nonzero frequency
coordinate and averages over that tuple coordinate.  Consequences: characters are orthonormal
(`avg_hCharacter_mul_eq_if_eq`), a product of characters averages to `1` or `0` according as the
frequencies sum to zero (with the three- and four-factor cases spelled out), and character
combinations with disjoint frequency sets, possibly after a coordinate change, are orthogonal.
-/

noncomputable section

namespace Grassmann


open scoped BigOperators
open Boolean

universe u v w

/-- Every vector in an `F₂`-module is self-inverse. -/
theorem add_self_eq_zero_of_f2 {V : Type v} [AddCommGroup V] [Module F2 V] (x : V) :
    x + x = 0 := by
  have h2 : (2 : F2) = 0 := by
    decide
  have h : (2 : F2) • x = (0 : F2) • x := congrArg (fun a : F2 => a • x) h2
  simpa [two_smul] using h

/-- In an `F₂`-module, `x + y = 0` is the same as `x = y`. -/
theorem add_eq_zero_iff_eq_of_f2 {V : Type v} [AddCommGroup V] [Module F2 V]
    (x y : V) :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + 0 := by rw [add_zero]
      _ = x + (y + y) := by rw [add_self_eq_zero_of_f2 y]
      _ = (x + y) + y := by abel
      _ = y := by rw [h, zero_add]
  · intro h
    rw [h]
    exact add_self_eq_zero_of_f2 y

/-- Split a tuple into one distinguished coordinate and all remaining coordinates. -/
def hVertexSplitEquiv {ι : Type u} {V : Type v} [DecidableEq ι] (i : ι) :
    HVertex ι V ≃ V × HVertex {j // j ≠ i} V where
  toFun x := (x i, fun j => x j.1)
  invFun p := fun j => if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.2]

@[simp] theorem hVertexSplitEquiv_symm_apply_self {ι : Type u} {V : Type v}
    [DecidableEq ι] (i : ι) (p : V × HVertex {j // j ≠ i} V) :
    (hVertexSplitEquiv (V := V) i).symm p i = p.1 := by
  simp [hVertexSplitEquiv]

@[simp] theorem hVertexSplitEquiv_symm_apply_ne {ι : Type u} {V : Type v}
    [DecidableEq ι] (i j : ι) (hji : j ≠ i) (p : V × HVertex {j // j ≠ i} V) :
    (hVertexSplitEquiv (V := V) i).symm p j = p.2 ⟨j, hji⟩ := by
  simp [hVertexSplitEquiv, hji]

/--
If one coordinate frequency is nonzero, the corresponding tuple character has
zero average.
-/
theorem avg_hCharacter_eq_zero_of_ne_zero_coordinate {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (T : ι → V) {i : ι} (hi : T i ≠ 0) :
    Probability.avg (fun x : HVertex ι V => hCharacter B T x) = 0 := by
  classical
  let Rest := HVertex {j // j ≠ i} V
  have : Nonempty V := ⟨0⟩
  have : Nonempty Rest := ⟨fun _ => 0⟩
  have hsplit := avg_comp_equiv (hVertexSplitEquiv (V := V) i).symm
    (fun x : HVertex ι V => hCharacter B T x)
  rw [← hsplit]
  let restFactor : Rest → ℝ := fun r =>
    ∏ j : {j // j ≠ i}, walsh B (T j.1) (r j)
  have hpoint : ∀ p : V × Rest,
      hCharacter B T ((hVertexSplitEquiv (V := V) i).symm p) =
        walsh B (T i) p.1 * restFactor p.2 := by
    intro p
    unfold hCharacter restFactor
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i (fun j =>
      walsh B (T j) (((hVertexSplitEquiv (V := V) i).symm p) j))]
    · congr 1
      · simp
      · rw [Finset.prod_subtype
          (s := Finset.univ \ {i}) (p := fun x => x ≠ i)
          (f := fun j => walsh B (T j) (((hVertexSplitEquiv (V := V) i).symm p) j))
          (h := by
            intro x
            simp)]
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := by
          intro h
          exact j.2 h
        simp [hji]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  calc
    Probability.avg (fun p : V × Rest =>
        hCharacter B T ((hVertexSplitEquiv (V := V) i).symm p))
        = Probability.avg (fun p : V × Rest => walsh B (T i) p.1 * restFactor p.2) := by
          apply Probability.avg_eq_of_const
          intro p
          rw [hpoint p]
    _ = Probability.avg (fun v : V => ∑ r : Rest, walsh B (T i) v * restFactor r) /
        (Fintype.card Rest : ℝ) := by
          exact Probability.avg_product_right_eq_avg_sum_div
            (fun v : V => fun r : Rest => walsh B (T i) v * restFactor r)
    _ = Probability.avg (fun v : V => walsh B (T i) v * ∑ r : Rest, restFactor r) /
        (Fintype.card Rest : ℝ) := by
          congr 1
          apply Probability.avg_eq_of_const
          intro v
          rw [Finset.mul_sum]
    _ = ((∑ r : Rest, restFactor r) * Probability.avg (fun v : V => walsh B (T i) v)) /
        (Fintype.card Rest : ℝ) := by
          congr 1
          calc
            Probability.avg (fun v : V => walsh B (T i) v * ∑ r : Rest, restFactor r)
                = Probability.avg (fun v : V => (∑ r : Rest, restFactor r) * walsh B (T i) v) := by
                  apply Probability.avg_eq_of_const
                  intro v
                  ring
            _ = (∑ r : Rest, restFactor r) * Probability.avg (fun v : V => walsh B (T i) v) := by
                  rw [Probability.avg_mul_left]
    _ = 0 := by
          rw [hB (T i), ite_eq_right hi]
          simp

/-- A tuple character has average `1` when every frequency `T i` is zero and `0` otherwise. -/
theorem avg_hCharacter_eq_if_forall_eq_zero {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (T : ι → V) :
    Probability.avg (fun x : HVertex ι V => hCharacter B T x) =
      if ∀ i, T i = 0 then 1 else 0 := by
  classical
  by_cases hzero : ∀ i, T i = 0
  · rw [ite_eq_left hzero]
    have : Nonempty (HVertex ι V) := ⟨fun _ => 0⟩
    calc
      Probability.avg (fun x : HVertex ι V => hCharacter B T x)
          = Probability.avg (fun _ : HVertex ι V => 1) := by
            apply Probability.avg_eq_of_const
            intro x
            unfold hCharacter
            apply Finset.prod_eq_one
            intro i _
            rw [hzero i]
            simp [walsh]
      _ = 1 := Probability.avg_const 1
  · rw [ite_eq_right hzero]
    push Not at hzero
    rcases hzero with ⟨i, hi⟩
    exact avg_hCharacter_eq_zero_of_ne_zero_coordinate B hB T hi

/-- Tuple characters are orthonormal under the finite uniform inner product. -/
theorem avg_hCharacter_mul_eq_if_eq {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (S T : ι → V) :
    Probability.avg (fun x : HVertex ι V => hCharacter B S x * hCharacter B T x) =
      if S = T then 1 else 0 := by
  classical
  calc
    Probability.avg (fun x : HVertex ι V => hCharacter B S x * hCharacter B T x)
        = Probability.avg (fun x : HVertex ι V => hCharacter B (fun i => S i + T i) x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hCharacter_add]
    _ = if ∀ i, S i + T i = 0 then 1 else 0 :=
          avg_hCharacter_eq_if_forall_eq_zero B hB (fun i => S i + T i)
    _ = if S = T then 1 else 0 := by
          by_cases hST : S = T
          · rw [ite_eq_left hST, ite_eq_left]
            intro i
            rw [hST]
            exact add_self_eq_zero_of_f2 (T i)
          · rw [ite_eq_right hST, ite_eq_right]
            intro hzero
            apply hST
            funext i
            exact (add_eq_zero_iff_eq_of_f2 (S i) (T i)).mp (hzero i)

/-- Constant-multiple form of tuple-character pair orthogonality. -/
theorem avg_const_mul_hCharacter_mul_eq_if_eq {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (S T : ι → V) :
    Probability.avg (fun x : HVertex ι V => c * (hCharacter B S x * hCharacter B T x)) =
      c * if S = T then 1 else 0 := by
  rw [Probability.avg_mul_left]
  rw [avg_hCharacter_mul_eq_if_eq B hB]

/-- A product of tuple characters is the character of the summed frequency tuple. -/
theorem hCharacter_sum_finset {σ : Type w} {ι : Type u} {V : Type v}
    [Fintype ι] [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (s : Finset σ) (T : σ → ι → V) (x : HVertex ι V) :
    hCharacter B (fun i => ∑ a ∈ s, T a i) x =
      ∏ a ∈ s, hCharacter B (T a) x := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [hCharacter, walsh]
  · intro a s has ih
    simp [Finset.sum_insert has, Finset.prod_insert has]
    rw [hCharacter_add]
    rw [ih]

/--
Finite-product character orthogonality: a product of tuple characters has average `1` when the
frequencies sum to zero in every coordinate, and `0` otherwise.
-/
theorem avg_hCharacter_prod_eq_if_sum_eq_zero {σ : Type w} {ι : Type u}
    {V : Type v} [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (hB : PairingOrthogonal B) (T : σ → ι → V) :
    Probability.avg (fun x : HVertex ι V => ∏ a : σ, hCharacter B (T a) x) =
      if (∀ i, (∑ a : σ, T a i) = 0) then 1 else 0 := by
  calc
    Probability.avg (fun x : HVertex ι V => ∏ a : σ, hCharacter B (T a) x)
        = Probability.avg (fun x : HVertex ι V =>
            hCharacter B (fun i => ∑ a : σ, T a i) x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hCharacter_sum_finset B Finset.univ T x]
    _ = if (∀ i, (∑ a : σ, T a i) = 0) then 1 else 0 :=
          avg_hCharacter_eq_if_forall_eq_zero B hB (fun i => ∑ a : σ, T a i)

/--
Constant-multiple form of finite-product character orthogonality.  This is the
form used when all other factors in a larger Fourier product are held fixed.
-/
theorem avg_const_mul_hCharacter_prod_eq_if_sum_eq_zero {σ : Type w} {ι : Type u}
    {V : Type v} [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (hB : PairingOrthogonal B) (c : ℝ) (T : σ → ι → V) :
    Probability.avg (fun x : HVertex ι V => c * ∏ a : σ, hCharacter B (T a) x) =
      c * if (∀ i, (∑ a : σ, T a i) = 0) then 1 else 0 := by
  rw [Probability.avg_mul_left]
  rw [avg_hCharacter_prod_eq_if_sum_eq_zero B hB T]

/-- Three-character orthogonality in the expanded product notation. -/
theorem avg_hCharacter_three_mul_eq_if_sum_eq_zero {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (T₁ T₂ T₃ : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
        hCharacter B T₁ x * hCharacter B T₂ x * hCharacter B T₃ x) =
      if (∀ i, T₁ i + T₂ i + T₃ i = 0) then 1 else 0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        hCharacter B T₁ x * hCharacter B T₂ x * hCharacter B T₃ x)
        = Probability.avg (fun x : HVertex ι V =>
            hCharacter B (fun i => T₁ i + T₂ i + T₃ i) x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [← hCharacter_add B T₁ T₂ x]
          rw [← hCharacter_add B (fun i => T₁ i + T₂ i) T₃ x]
    _ = if (∀ i, T₁ i + T₂ i + T₃ i = 0) then 1 else 0 :=
          avg_hCharacter_eq_if_forall_eq_zero B hB
            (fun i => T₁ i + T₂ i + T₃ i)

/-- Constant-multiple three-character orthogonality in expanded product notation. -/
theorem avg_const_mul_hCharacter_three_mul_eq_if_sum_eq_zero {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (T₁ T₂ T₃ : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
        c * (hCharacter B T₁ x * hCharacter B T₂ x * hCharacter B T₃ x)) =
      c * if (∀ i, T₁ i + T₂ i + T₃ i = 0) then 1 else 0 := by
  rw [Probability.avg_mul_left]
  rw [avg_hCharacter_three_mul_eq_if_sum_eq_zero B hB]

/-- Four-character orthogonality in the expanded product notation. -/
theorem avg_hCharacter_four_mul_eq_if_sum_eq_zero {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (T₁ T₂ T₃ T₄ : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
        hCharacter B T₁ x * hCharacter B T₂ x *
          hCharacter B T₃ x * hCharacter B T₄ x) =
      if (∀ i, T₁ i + T₂ i + T₃ i + T₄ i = 0) then 1 else 0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
        hCharacter B T₁ x * hCharacter B T₂ x *
          hCharacter B T₃ x * hCharacter B T₄ x)
        = Probability.avg (fun x : HVertex ι V =>
            hCharacter B (fun i => T₁ i + T₂ i + T₃ i + T₄ i) x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [← hCharacter_add B T₁ T₂ x]
          rw [← hCharacter_add B (fun i => T₁ i + T₂ i) T₃ x]
          rw [← hCharacter_add B (fun i => T₁ i + T₂ i + T₃ i) T₄ x]
    _ = if (∀ i, T₁ i + T₂ i + T₃ i + T₄ i = 0) then 1 else 0 :=
          avg_hCharacter_eq_if_forall_eq_zero B hB
            (fun i => T₁ i + T₂ i + T₃ i + T₄ i)

/-- Constant-multiple four-character orthogonality in expanded product notation. -/
theorem avg_const_mul_hCharacter_four_mul_eq_if_sum_eq_zero {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (c : ℝ) (T₁ T₂ T₃ T₄ : ι → V) :
    Probability.avg (fun x : HVertex ι V =>
        c * (hCharacter B T₁ x * hCharacter B T₂ x *
          hCharacter B T₃ x * hCharacter B T₄ x)) =
      c * if (∀ i, T₁ i + T₂ i + T₃ i + T₄ i = 0) then 1 else 0 := by
  rw [Probability.avg_mul_left]
  rw [avg_hCharacter_four_mul_eq_if_sum_eq_zero B hB]

/--
Inner products of finite tuple-character combinations reduce to the matching
frequency pairs.
-/
theorem avg_hCharacterCombination_mul {σ τ : Type*} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype τ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (coeffS : σ → ℝ) (coeffT : τ → ℝ) (S : σ → ι → V) (T : τ → ι → V) :
    Probability.avg (fun x : HVertex ι V =>
      hCharacterCombination B coeffS S x * hCharacterCombination B coeffT T x) =
        ∑ p : σ × τ, coeffS p.1 * coeffT p.2 *
          (if S p.1 = T p.2 then 1 else 0) := by
  classical
  calc
    Probability.avg (fun x : HVertex ι V =>
      hCharacterCombination B coeffS S x * hCharacterCombination B coeffT T x)
        = Probability.avg (fun x : HVertex ι V =>
            ∑ p : σ × τ, coeffS p.1 * coeffT p.2 *
              (hCharacter B (S p.1) x * hCharacter B (T p.2) x)) := by
          apply Probability.avg_eq_of_const
          intro x
          unfold hCharacterCombination
          rw [Finset.sum_mul_sum]
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          ring
    _ = ∑ p : σ × τ, Probability.avg (fun x : HVertex ι V =>
        coeffS p.1 * coeffT p.2 *
          (hCharacter B (S p.1) x * hCharacter B (T p.2) x)) := by
          rw [Probability.avg_sum_comm]
    _ = ∑ p : σ × τ, coeffS p.1 * coeffT p.2 *
        Probability.avg (fun x : HVertex ι V =>
          hCharacter B (S p.1) x * hCharacter B (T p.2) x) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Probability.avg_mul_left]
    _ = ∑ p : σ × τ, coeffS p.1 * coeffT p.2 *
        (if S p.1 = T p.2 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [avg_hCharacter_mul_eq_if_eq B hB]

/-- Character combinations whose frequency tuples are pairwise distinct (`S s ≠ T t` for all
`s`, `t`) have zero inner product. -/
theorem avg_hCharacterCombination_mul_eq_zero_of_ne {σ τ : Type*} {ι : Type u}
    {V : Type v} [Fintype σ] [Fintype τ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (coeffS : σ → ℝ) (coeffT : τ → ℝ) (S : σ → ι → V) (T : τ → ι → V)
    (hdis : ∀ s t, S s ≠ T t) :
    Probability.avg (fun x : HVertex ι V =>
      hCharacterCombination B coeffS S x * hCharacterCombination B coeffT T x) = 0 := by
  rw [avg_hCharacterCombination_mul B hB coeffS coeffT S T]
  apply Finset.sum_eq_zero
  intro p _
  rw [ite_eq_right (hdis p.1 p.2)]
  ring

/--
Transported character combinations have zero correlation when the transported frequency tuples
are pairwise distinct (`dualFrequencyAction A (S s) ≠ dualFrequencyAction C (T t)`).
-/
theorem avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_ne
    {σ τ : Type*} {κ lam : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype τ] [Fintype κ] [DecidableEq κ]
    [Fintype lam] [DecidableEq lam] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (A : (κ → F2) →ₗ[F2] (ι → F2)) (C : (lam → F2) →ₗ[F2] (ι → F2))
    (coeffS : σ → ℝ) (coeffT : τ → ℝ) (S : σ → κ → V) (T : τ → lam → V)
    (hdis : ∀ s t, dualFrequencyAction A (S s) ≠ dualFrequencyAction C (T t)) :
    Probability.avg (fun x : HVertex ι V =>
      hCharacterCombination B coeffS S (tupleLinearMapAction A x) *
        hCharacterCombination B coeffT T (tupleLinearMapAction C x)) = 0 := by
  calc
    Probability.avg (fun x : HVertex ι V =>
      hCharacterCombination B coeffS S (tupleLinearMapAction A x) *
        hCharacterCombination B coeffT T (tupleLinearMapAction C x))
        = Probability.avg (fun x : HVertex ι V =>
            hCharacterCombination B coeffS (fun s => dualFrequencyAction A (S s)) x *
              hCharacterCombination B coeffT (fun t => dualFrequencyAction C (T t)) x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hCharacterCombination_tupleLinearMapAction]
          rw [hCharacterCombination_tupleLinearMapAction]
    _ = 0 := avg_hCharacterCombination_mul_eq_zero_of_ne B hB coeffS coeffT
          (fun s => dualFrequencyAction A (S s)) (fun t => dualFrequencyAction C (T t)) hdis

end Grassmann
