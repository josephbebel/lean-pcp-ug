import Slice.BKM.Gap.Triangle
import Slice.BKM.Gap.TheoremBHalf

/-!
# The transposition Dirichlet form, and the two halves of Theorem B

Theorem B (`walkOp_ge_of_perp_degreeOne`, in `Slice.BKM.Gap.MainTheorem`) asserts a spectral gap
for `T_n` on `(1 ⊕ L₁)^⊥` with a constant independent of `n`.  The notes (§7) prove it by
splitting the level decomposition of `(1 ⊕ L₁)^⊥` at a threshold `δN`:

* **high levels** `k ≥ δN` are handled by the Section 4 class-sum comparison
  (`innerProd_walkOp_add_half_ge_disjointTranspositionOp`) together with the Jucys--Murphy
  content computation of the `(2,2)` class-sum eigenvalue;
* **low levels** `2 ≤ k ≤ δN` are handled by the two-coordinate contraction lemma
  (`twoCoordContraction_norm_le`, Section 5) transported to the multislice through the
  junta filtration (Section 6).

This module expresses the estimates needed to combine the two in terms of the
transposition Dirichlet form

`D(h) = ⟨h, (I - τ̄)h⟩ = E_{i,j} (1/2)‖h - h^{(ij)}‖²`,

where `τ̄` is the lazy transposition-average operator `transAvgOp` and `N = 6n`.

## Main results

* `innerProd_disjointTranspositionOp_ge_dirichlet` bounds the disjoint-transposition
  form below by `‖(I-τ̄)h‖² - 10·D(h)/N`. The §4 comparison in `Slice.BKM.Gap.MainTheorem`
  transfers this to `⟨h,(T+I/2)h⟩` with factor `1/24`.
* `walkOp_ge_sub_dirichlet` gives `⟨h,Th⟩ ≥ -β‖h‖² - C·D(h)` for `h ⊥ 1 ⊕ L₁`,
  with absolute `β < 1/2` and `C > 0`. It transports `walkE_ge_sub_dirichlet` from
  `Slice.BKM.Gap.TheoremBHalf`, whose proof uses the junta-filtration split and the §6 level
  contraction, to the normalized inner product.
* `exists_triangleForm_gap` gives, for each fixed `n ≥ 2`, a positive (`n`-dependent) gap of
  `⟨h,(T+I/2)h⟩` on `L₁^⊥`, by compactness and the triangle-form kernel characterization
  `triangleForm_pos_of_perp`.

The scalar lemma `walkOp_gap_of_dirichlet_bounds` combines a large-Dirichlet-form bound
and a small-Dirichlet-form bound using `D² ≤ Q·S` and a split at `D ≤ θS`; it does not
include the `O(D/N)` correction.  The uniform-gap theorem `walkOp_ge_of_perp_degreeOne` uses
the Dirichlet estimates above for large `n` and `exists_triangleForm_gap` for the finitely many
smaller `n`.

The disjointness correction is proved in the order `avg_indepPair_secondDifference_sq` (an
exact identity), then `pairEnergy_le` and `card_badFiber_le`, then
`innerProd_disjointTranspositionOp_ge_dirichlet`.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators InnerProductSpace

/-! ## Cauchy--Schwarz for the normalized inner product -/

/-- Cauchy--Schwarz for a uniform average on a finite type. -/
lemma avg_mul_sq_le {α : Type*} [Fintype α] (f g : α → ℝ) :
    (Probability.avg (fun x => f x * g x)) ^ 2
      ≤ Probability.avg (fun x => f x ^ 2) * Probability.avg (fun x => g x ^ 2) := by
  classical
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hc | hc
  · have : (Fintype.card α : ℝ) = 0 := by exact_mod_cast hc
    simp [Probability.avg, this]
  · have hcR : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hc
    have hL : (Probability.avg (fun x => f x * g x)) ^ 2
        = (∑ x : α, f x * g x) ^ 2 / (Fintype.card α : ℝ) ^ 2 := by
      simp [Probability.avg, div_pow]
    have hR : Probability.avg (fun x => f x ^ 2) * Probability.avg (fun x => g x ^ 2)
        = ((∑ x : α, f x ^ 2) * ∑ x : α, g x ^ 2) / (Fintype.card α : ℝ) ^ 2 := by
      simp [Probability.avg, div_mul_div_comm, sq]
    rw [hL, hR, div_le_div_iff_of_pos_right (by positivity)]
    exact hCS

/-- **Cauchy--Schwarz on `V_n`**: `⟨f,g⟩² ≤ ⟨f,f⟩⟨g,g⟩`. -/
lemma innerProd_sq_le (n : ℕ) (f g : MultiSlice n → ℝ) :
    (innerProd n f g) ^ 2 ≤ innerProd n f f * innerProd n g g := by
  simpa [innerProd, sq] using avg_mul_sq_le (α := MultiSlice n) f g

/-- The normalized inner product is positive semidefinite. -/
lemma innerProd_self_nonneg (n : ℕ) (f : MultiSlice n → ℝ) :
    0 ≤ innerProd n f f := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card (MultiSlice n)) with hc | hc
  · have : (Fintype.card (MultiSlice n) : ℝ) = 0 := by exact_mod_cast hc
    simp [innerProd, Probability.avg, this]
  · have : Nonempty (MultiSlice n) := Fintype.card_pos_iff.mp hc
    exact Probability.avg_nonneg (fun x => mul_self_nonneg (f x))

/-! ## The transposition average and its Dirichlet form -/

/-- **The (lazy) transposition-average operator `τ̄`** on `V_n`: the average of the
coordinate-swap action over *all* ordered pairs of coordinates.  Including the diagonal pairs
`i = j` (where `Equiv.swap i i = 1`) only makes `τ̄` lazy; it changes no constant that matters
below, and keeps the index type a plain product. -/
def transAvgOp (n : ℕ) (h : MultiSlice n → ℝ) : MultiSlice n → ℝ :=
  fun x => Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
    actOnFun n (Equiv.swap p.1 p.2) h x)

/-- **The transposition difference operator `I - τ̄`.** -/
def transDiff (n : ℕ) (h : MultiSlice n → ℝ) : MultiSlice n → ℝ :=
  h - transAvgOp n h

/-- The pairing with `τ̄` is the average of the pairings with the individual swaps. -/
lemma innerProd_transAvgOp (n : ℕ) (f h : MultiSlice n → ℝ) :
    innerProd n f (transAvgOp n h) =
      Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
        innerProd n f (actOnFun n (Equiv.swap p.1 p.2) h)) := by
  classical
  have hpoint : ∀ x : MultiSlice n,
      f x * transAvgOp n h x =
        Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
          f x * actOnFun n (Equiv.swap p.1 p.2) h x) := by
    intro x
    rw [transAvgOp]
    exact (Probability.avg_mul_left (f x) _).symm
  calc
    innerProd n f (transAvgOp n h)
        = Probability.avg (fun x : MultiSlice n =>
            Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
              f x * actOnFun n (Equiv.swap p.1 p.2) h x)) := by
          unfold innerProd
          exact congrArg Probability.avg (funext hpoint)
    _ = Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
          Probability.avg (fun x : MultiSlice n =>
            f x * actOnFun n (Equiv.swap p.1 p.2) h x)) :=
          avg_avg_comm_any _
    _ = Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
          innerProd n f (actOnFun n (Equiv.swap p.1 p.2) h)) := rfl

/-- The one-swap Dirichlet identity: `⟨h, (I-σ)h⟩ = (1/2)‖(I-σ)h‖²` for a swap `σ`. -/
lemma innerProd_diffAct_self_eq_half (n : ℕ) (i j : Fin (6 * n))
    (h : MultiSlice n → ℝ) :
    innerProd n h (diffAct n (Equiv.swap i j) h) =
      (1 / 2) * innerProd n (diffAct n (Equiv.swap i j) h)
        (diffAct n (Equiv.swap i j) h) := by
  have hsq := diffAct_square n (Equiv.swap i j)
    (fun f => actOnFun_swap_involutive n i j f) h
  have hadj := diffAct_selfadjoint n i j h (diffAct n (Equiv.swap i j) h)
  have hstep :
      innerProd n (diffAct n (Equiv.swap i j) h) (diffAct n (Equiv.swap i j) h) =
        innerProd n h (diffAct n (Equiv.swap i j) h) +
          innerProd n h (diffAct n (Equiv.swap i j) h) := by
    have := hadj
    rw [hsq] at this
    have hsplit :
        innerProd n h (diffAct n (Equiv.swap i j) h +
            diffAct n (Equiv.swap i j) h) =
          innerProd n h (diffAct n (Equiv.swap i j) h) +
            innerProd n h (diffAct n (Equiv.swap i j) h) :=
      innerProd_add_right n h (diffAct n (Equiv.swap i j) h)
        (diffAct n (Equiv.swap i j) h)
    calc
      innerProd n (diffAct n (Equiv.swap i j) h) (diffAct n (Equiv.swap i j) h)
          = innerProd n h (diffAct n (Equiv.swap i j) h +
              diffAct n (Equiv.swap i j) h) := this
      _ = _ := hsplit
  linarith [hstep]

/-- **The Dirichlet identity.** `D(h) = ⟨h,(I-τ̄)h⟩` is the average over coordinate pairs of the
half-squared swap difference; in particular `D(h) ≥ 0`. -/
lemma innerProd_transDiff_eq_avg_half_sq (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ) :
    innerProd n h (transDiff n h) =
      Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
        (1 / 2) * innerProd n (diffAct n (Equiv.swap p.1 p.2) h)
          (diffAct n (Equiv.swap p.1 p.2) h)) := by
  classical
  have hdiff : innerProd n h (transDiff n h)
      = innerProd n h h - innerProd n h (transAvgOp n h) := by
    unfold transDiff
    exact innerProd_sub_right n h h (transAvgOp n h)
  rw [hdiff, innerProd_transAvgOp]
  have hpoint : ∀ p : Fin (6 * n) × Fin (6 * n),
      (1 / 2) * innerProd n (diffAct n (Equiv.swap p.1 p.2) h)
          (diffAct n (Equiv.swap p.1 p.2) h)
        = innerProd n h h - innerProd n h (actOnFun n (Equiv.swap p.1 p.2) h) := by
    intro p
    have h1 := innerProd_diffAct_self_eq_half n p.1 p.2 h
    have h2 : innerProd n h (diffAct n (Equiv.swap p.1 p.2) h)
        = innerProd n h h - innerProd n h (actOnFun n (Equiv.swap p.1 p.2) h) := by
      unfold diffAct
      exact innerProd_sub_right n h h (actOnFun n (Equiv.swap p.1 p.2) h)
    linarith [h1, h2]
  rw [show (fun p : Fin (6 * n) × Fin (6 * n) =>
        (1 / 2) * innerProd n (diffAct n (Equiv.swap p.1 p.2) h)
          (diffAct n (Equiv.swap p.1 p.2) h))
      = (fun p : Fin (6 * n) × Fin (6 * n) =>
        innerProd n h h - innerProd n h (actOnFun n (Equiv.swap p.1 p.2) h)) from
    funext hpoint]
  have hpos : 0 < 6 * n := by omega
  have : Nonempty (Fin (6 * n) × Fin (6 * n)) := ⟨⟨⟨0, hpos⟩, ⟨0, hpos⟩⟩⟩
  rw [Probability.avg_sub, Probability.avg_const]

/-- The transposition Dirichlet form is nonnegative. -/
lemma innerProd_transDiff_nonneg (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ) :
    0 ≤ innerProd n h (transDiff n h) := by
  rw [innerProd_transDiff_eq_avg_half_sq n hn]
  have hpos : 0 < 6 * n := by omega
  have : Nonempty (Fin (6 * n) × Fin (6 * n)) := ⟨⟨⟨0, hpos⟩, ⟨0, hpos⟩⟩⟩
  refine Probability.avg_nonneg (fun p => ?_)
  have := innerProd_self_nonneg n (diffAct n (Equiv.swap p.1 p.2) h)
  linarith

/-! ## Centrality of `τ̄`, and the independent-pair second-difference identity -/

/-- The single-swap analogue of `actOnFun_mixedDifference_pairMap`: pulling a swap difference
through a coordinate permutation conjugates the swap. -/
lemma actOnFun_diffAct_swapMap (n : ℕ) (ρ : Equiv.Perm (Fin (6 * n)))
    (i j : Fin (6 * n)) (h : MultiSlice n → ℝ) :
    actOnFun n ρ (diffAct n (Equiv.swap i j) h) =
      diffAct n (Equiv.swap (ρ⁻¹ i) (ρ⁻¹ j)) (actOnFun n ρ h) := by
  funext x
  have htr : coordAct n ρ (coordAct n (Equiv.swap (ρ⁻¹ i) (ρ⁻¹ j)) x) =
      coordAct n (Equiv.swap i j) (coordAct n ρ x) :=
    coordAct_swap_transport n ρ x (ρ⁻¹ i) (ρ⁻¹ j) i j (by simp) (by simp)
  change h (coordAct n ρ x) - h (coordAct n (Equiv.swap i j) (coordAct n ρ x)) =
    h (coordAct n ρ x) - h (coordAct n ρ (coordAct n (Equiv.swap (ρ⁻¹ i) (ρ⁻¹ j)) x))
  rw [htr]

/-- **`τ̄` is central**: it commutes with every coordinate permutation.  (It is an average over a
conjugation-invariant set of swaps.) -/
lemma actOnFun_transAvgOp_comm (n : ℕ) (ρ : Equiv.Perm (Fin (6 * n)))
    (h : MultiSlice n → ℝ) :
    actOnFun n ρ (transAvgOp n h) = transAvgOp n (actOnFun n ρ h) := by
  classical
  funext x
  have hpoint : ∀ p : Fin (6 * n) × Fin (6 * n),
      actOnFun n (Equiv.swap p.1 p.2) h (coordAct n ρ x) =
        actOnFun n (Equiv.swap (ρ⁻¹ p.1) (ρ⁻¹ p.2)) (actOnFun n ρ h) x := by
    intro p
    have htr : coordAct n ρ (coordAct n (Equiv.swap (ρ⁻¹ p.1) (ρ⁻¹ p.2)) x) =
        coordAct n (Equiv.swap p.1 p.2) (coordAct n ρ x) :=
      coordAct_swap_transport n ρ x (ρ⁻¹ p.1) (ρ⁻¹ p.2) p.1 p.2 (by simp) (by simp)
    change h (coordAct n (Equiv.swap p.1 p.2) (coordAct n ρ x)) =
      h (coordAct n ρ (coordAct n (Equiv.swap (ρ⁻¹ p.1) (ρ⁻¹ p.2)) x))
    rw [htr]
  have hstep :
      Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
          actOnFun n (Equiv.swap p.1 p.2) h (coordAct n ρ x)) =
        Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
          actOnFun n (Equiv.swap (ρ⁻¹ p.1) (ρ⁻¹ p.2)) (actOnFun n ρ h) x) := by
    exact Probability.avg_eq_of_const (fun p => hpoint p)
  have havg := Probability.avg_equiv
    (Equiv.prodCongr (ρ⁻¹ : Equiv.Perm (Fin (6 * n))) (ρ⁻¹ : Equiv.Perm (Fin (6 * n))))
    (fun p : Fin (6 * n) × Fin (6 * n) =>
      actOnFun n (Equiv.swap p.1 p.2) (actOnFun n ρ h) x)
  change Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
      actOnFun n (Equiv.swap p.1 p.2) h (coordAct n ρ x)) = _
  rw [hstep]
  exact havg

/-- `τ̄` is additive on differences. -/
lemma transAvgOp_sub (n : ℕ) (f g : MultiSlice n → ℝ) :
    transAvgOp n (f - g) = transAvgOp n f - transAvgOp n g := by
  funext x
  have : ∀ p : Fin (6 * n) × Fin (6 * n),
      actOnFun n (Equiv.swap p.1 p.2) (f - g) x =
        actOnFun n (Equiv.swap p.1 p.2) f x - actOnFun n (Equiv.swap p.1 p.2) g x := by
    intro p; rfl
  change Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
      actOnFun n (Equiv.swap p.1 p.2) (f - g) x) = _
  rw [Probability.avg_eq_of_const (g := fun p : Fin (6 * n) × Fin (6 * n) =>
      actOnFun n (Equiv.swap p.1 p.2) f x - actOnFun n (Equiv.swap p.1 p.2) g x)
    (fun p => this p)]
  exact Probability.avg_sub _ _

/-- `I - τ̄` commutes with every coordinate permutation. -/
lemma actOnFun_transDiff_comm (n : ℕ) (ρ : Equiv.Perm (Fin (6 * n)))
    (h : MultiSlice n → ℝ) :
    actOnFun n ρ (transDiff n h) = transDiff n (actOnFun n ρ h) := by
  unfold transDiff
  rw [actOnFun_sub, actOnFun_transAvgOp_comm]

/-- `I - τ̄` commutes with every swap difference `I - σ`. -/
lemma diffAct_transDiff_comm (n : ℕ) (i j : Fin (6 * n)) (h : MultiSlice n → ℝ) :
    transDiff n (diffAct n (Equiv.swap i j) h) =
      diffAct n (Equiv.swap i j) (transDiff n h) := by
  unfold diffAct transDiff
  rw [transAvgOp_sub, actOnFun_sub, actOnFun_transAvgOp_comm]
  funext x
  dsimp
  ring

/-- The normalized inner product is symmetric. -/
lemma innerProd_comm (n : ℕ) (f g : MultiSlice n → ℝ) :
    innerProd n f g = innerProd n g f := by
  unfold innerProd
  exact congrArg Probability.avg (funext fun x => mul_comm (f x) (g x))

/-- `τ̄` is self-adjoint for the normalized inner product. -/
lemma innerProd_transAvgOp_selfadjoint (n : ℕ) (f g : MultiSlice n → ℝ) :
    innerProd n f (transAvgOp n g) = innerProd n (transAvgOp n f) g := by
  rw [innerProd_transAvgOp, innerProd_comm n (transAvgOp n f) g, innerProd_transAvgOp]
  refine Probability.avg_eq_of_const (fun p => ?_)
  rw [innerProd_swap_selfadjoint, innerProd_comm]

/-- `I - τ̄` is self-adjoint for the normalized inner product. -/
lemma innerProd_transDiff_selfadjoint (n : ℕ) (f g : MultiSlice n → ℝ) :
    innerProd n f (transDiff n g) = innerProd n (transDiff n f) g := by
  unfold transDiff
  rw [innerProd_sub_right, innerProd_sub_left, innerProd_transAvgOp_selfadjoint]

/-- Averaging a swap difference against a fixed function reproduces `I - τ̄`. -/
lemma avg_innerProd_diffAct (n : ℕ) (hn : 1 ≤ n) (f g : MultiSlice n → ℝ) :
    Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
        innerProd n f (diffAct n (Equiv.swap p.1 p.2) g)) =
      innerProd n f (transDiff n g) := by
  have hpoint : ∀ p : Fin (6 * n) × Fin (6 * n),
      innerProd n f (diffAct n (Equiv.swap p.1 p.2) g) =
        innerProd n f g - innerProd n f (actOnFun n (Equiv.swap p.1 p.2) g) := by
    intro p
    unfold diffAct
    exact innerProd_sub_right n f g (actOnFun n (Equiv.swap p.1 p.2) g)
  rw [Probability.avg_eq_of_const (g := fun p : Fin (6 * n) × Fin (6 * n) =>
      innerProd n f g - innerProd n f (actOnFun n (Equiv.swap p.1 p.2) g)) (fun p => hpoint p)]
  unfold transDiff
  rw [innerProd_sub_right, innerProd_transAvgOp]
  have hpos : 0 < 6 * n := by omega
  have : Nonempty (Fin (6 * n) × Fin (6 * n)) := ⟨⟨⟨0, hpos⟩, ⟨0, hpos⟩⟩⟩
  rw [Probability.avg_sub, Probability.avg_const]

/-- **The independent-pair second-difference identity.**

`E_{p,q}‖(I-p)(I-q)h‖² = 4‖(I-τ̄)h‖²` exactly, where `p,q` range *independently* over ordered
coordinate pairs.  Both sides are visible in the paper's §4: the left side is the
disjoint-derivative energy once the non-disjoint pairs are removed, and the right side is the
`‖(I-τ̄)h‖²` of the §4 half.  So this identity is the elementary half of
that comparison; the other half is the *disjointness correction*, i.e. an upper bound for the
`O(1/N)`-weighted contribution of the pairs that share a coordinate (a `3`-cycle average) or
coincide.  See `innerProd_disjointTranspositionOp_ge_dirichlet`.

The proof uses only: `(I-σ)² = 2(I-σ)` for a swap `σ`, self-adjointness of the swap action, and
centrality of `τ̄` (`actOnFun_transAvgOp_comm`). -/
theorem avg_indepPair_secondDifference_sq (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ) :
    Probability.avg (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
        innerProd n
          (diffAct n (Equiv.swap pq.1.1 pq.1.2)
            (diffAct n (Equiv.swap pq.2.1 pq.2.2) h))
          (diffAct n (Equiv.swap pq.1.1 pq.1.2)
            (diffAct n (Equiv.swap pq.2.1 pq.2.2) h))) =
      4 * innerProd n (transDiff n h) (transDiff n h) := by
  classical
  have hpos : 0 < 6 * n := by omega
  have hne : Nonempty (Fin (6 * n) × Fin (6 * n)) := ⟨⟨⟨0, hpos⟩, ⟨0, hpos⟩⟩⟩
  -- Fubini: average over `q` of the inner average over `p`.
  rw [show Probability.avg (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
        innerProd n
          (diffAct n (Equiv.swap pq.1.1 pq.1.2)
            (diffAct n (Equiv.swap pq.2.1 pq.2.2) h))
          (diffAct n (Equiv.swap pq.1.1 pq.1.2)
            (diffAct n (Equiv.swap pq.2.1 pq.2.2) h)))
      = Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
          Probability.avg (fun q : Fin (6 * n) × Fin (6 * n) =>
            innerProd n
              (diffAct n (Equiv.swap p.1 p.2) (diffAct n (Equiv.swap q.1 q.2) h))
              (diffAct n (Equiv.swap p.1 p.2) (diffAct n (Equiv.swap q.1 q.2) h)))) from
    Probability.avg_prod_eq_avg_avg
      (fun p q : Fin (6 * n) × Fin (6 * n) =>
        innerProd n
          (diffAct n (Equiv.swap p.1 p.2) (diffAct n (Equiv.swap q.1 q.2) h))
          (diffAct n (Equiv.swap p.1 p.2) (diffAct n (Equiv.swap q.1 q.2) h)))]
  rw [avg_avg_comm_any]
  -- For each fixed `q`, the inner average over `p` is `2⟨g,(I-τ̄)g⟩` with `g = (I-q)h`.
  have hinner : ∀ q : Fin (6 * n) × Fin (6 * n),
      Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
          innerProd n
            (diffAct n (Equiv.swap p.1 p.2) (diffAct n (Equiv.swap q.1 q.2) h))
            (diffAct n (Equiv.swap p.1 p.2) (diffAct n (Equiv.swap q.1 q.2) h)))
        = 4 * innerProd n h (diffAct n (Equiv.swap q.1 q.2) (transDiff n h)) := by
    intro q
    set g : MultiSlice n → ℝ := diffAct n (Equiv.swap q.1 q.2) h with hg
    have hhalf := innerProd_transDiff_eq_avg_half_sq n hn g
    have hscale :
        Probability.avg (fun p : Fin (6 * n) × Fin (6 * n) =>
            innerProd n (diffAct n (Equiv.swap p.1 p.2) g)
              (diffAct n (Equiv.swap p.1 p.2) g))
          = 2 * innerProd n g (transDiff n g) := by
      rw [hhalf, ← Probability.avg_mul_left]
      exact (Probability.avg_eq_of_const (fun p => by ring)).symm
    rw [hscale]
    -- `⟨g,(I-τ̄)g⟩ = 2⟨h,(I-q)(I-τ̄)h⟩`.
    have hcomm : transDiff n g = diffAct n (Equiv.swap q.1 q.2) (transDiff n h) := by
      rw [hg]; exact diffAct_transDiff_comm n q.1 q.2 h
    have hadj : innerProd n g (transDiff n g)
        = innerProd n h (diffAct n (Equiv.swap q.1 q.2)
            (diffAct n (Equiv.swap q.1 q.2) (transDiff n h))) := by
      rw [hcomm, hg]
      exact diffAct_selfadjoint n q.1 q.2 h
        (diffAct n (Equiv.swap q.1 q.2) (transDiff n h))
    have hsq := diffAct_square n (Equiv.swap q.1 q.2)
      (fun f => actOnFun_swap_involutive n q.1 q.2 f) (transDiff n h)
    rw [hadj, hsq, innerProd_add_right]
    ring
  rw [Probability.avg_eq_of_const hinner, Probability.avg_mul_left, avg_innerProd_diffAct n hn,
    innerProd_transDiff_selfadjoint]

/-! ## Norm bounds for the disjointness correction

The coordinate action is an isometry, so a swap difference has quadratic form
at most `2‖g‖²`, and a second swap difference has squared norm at most `4`
times the first. These are the pointwise inputs to the §4 disjointness estimate. -/

/-- The coordinate action is an isometry for the normalized inner product. -/
lemma innerProd_actOnFun_self (n : ℕ) (σ : Equiv.Perm (Fin (6 * n)))
    (f : MultiSlice n → ℝ) :
    innerProd n (actOnFun n σ f) (actOnFun n σ f) = innerProd n f f := by
  unfold innerProd actOnFun
  exact Probability.avg_equiv (coordActAverageEquiv n σ) (fun x : MultiSlice n => f x * f x)

/-- A swap difference has quadratic form at most `2‖g‖²`. -/
lemma innerProd_diffAct_le_two (n : ℕ) (i j : Fin (6 * n)) (g : MultiSlice n → ℝ) :
    innerProd n g (diffAct n (Equiv.swap i j) g) ≤ 2 * innerProd n g g := by
  have hsplit : innerProd n g (diffAct n (Equiv.swap i j) g)
      = innerProd n g g - innerProd n g (actOnFun n (Equiv.swap i j) g) :=
    innerProd_sub_right n g g (actOnFun n (Equiv.swap i j) g)
  have hiso := innerProd_actOnFun_self n (Equiv.swap i j) g
  have hCS := innerProd_sq_le n g (actOnFun n (Equiv.swap i j) g)
  rw [hiso] at hCS
  have hS : 0 ≤ innerProd n g g := innerProd_self_nonneg n g
  nlinarith [hCS, hS, hsplit]

/-- A second swap difference costs at most a factor `4` in squared norm. -/
lemma innerProd_diffAct_diffAct_le (n : ℕ) (i j k l : Fin (6 * n))
    (h : MultiSlice n → ℝ) :
    innerProd n (diffAct n (Equiv.swap i j) (diffAct n (Equiv.swap k l) h))
        (diffAct n (Equiv.swap i j) (diffAct n (Equiv.swap k l) h))
      ≤ 4 * innerProd n (diffAct n (Equiv.swap k l) h)
          (diffAct n (Equiv.swap k l) h) := by
  set g : MultiSlice n → ℝ := diffAct n (Equiv.swap k l) h with hg
  have hhalf := innerProd_diffAct_self_eq_half n i j g
  have hbound := innerProd_diffAct_le_two n i j g
  linarith [hhalf, hbound]

/-! ## The disjointness correction

The pairs that fail to be disjoint are an `O(1/N)`
fraction, and each contributes at most `4‖(I-q)h‖²`, so they cost at most `O(D/N)`. -/

/-- The `DisjointTransPair` predicate, read on a pair of ordered coordinate pairs. -/
def IsDisjPair {N : ℕ} (pq : (Fin N × Fin N) × (Fin N × Fin N)) : Prop :=
  pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2 ∧ pq.1.1 ≠ pq.2.1 ∧ pq.1.1 ≠ pq.2.2 ∧
    pq.1.2 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2

instance instDecidableIsDisjPair {N : ℕ}
    (pq : (Fin N × Fin N) × (Fin N × Fin N)) : Decidable (IsDisjPair pq) := by
  unfold IsDisjPair
  infer_instance

/-- The energy of a single ordered pair of swaps. -/
def pairEnergy (n : ℕ) (h : MultiSlice n → ℝ)
    (pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n))) : ℝ :=
  innerProd n
    (diffAct n (Equiv.swap pq.1.1 pq.1.2) (diffAct n (Equiv.swap pq.2.1 pq.2.2) h))
    (diffAct n (Equiv.swap pq.1.1 pq.1.2) (diffAct n (Equiv.swap pq.2.1 pq.2.2) h))

/-- The energy of a single swap. -/
def swapEnergy (n : ℕ) (h : MultiSlice n → ℝ) (q : Fin (6 * n) × Fin (6 * n)) : ℝ :=
  innerProd n (diffAct n (Equiv.swap q.1 q.2) h) (diffAct n (Equiv.swap q.1 q.2) h)

lemma pairEnergy_nonneg (n : ℕ) (h : MultiSlice n → ℝ) (pq) : 0 ≤ pairEnergy n h pq :=
  innerProd_self_nonneg n _

lemma swapEnergy_nonneg (n : ℕ) (h : MultiSlice n → ℝ) (q) : 0 ≤ swapEnergy n h q :=
  innerProd_self_nonneg n _

lemma pairEnergy_le (n : ℕ) (h : MultiSlice n → ℝ) (pq) :
    pairEnergy n h pq ≤ 4 * swapEnergy n h pq.2 :=
  innerProd_diffAct_diffAct_le n pq.1.1 pq.1.2 pq.2.1 pq.2.2 h

/-- A degenerate swap has no energy. -/
lemma swapEnergy_diag (n : ℕ) (h : MultiSlice n → ℝ) {q : Fin (6 * n) × Fin (6 * n)}
    (hq : q.1 = q.2) : swapEnergy n h q = 0 := by
  have hswap : Equiv.swap q.1 q.2 = Equiv.refl _ := by
    rw [hq, Equiv.swap_self]
  have hzero : diffAct n (Equiv.swap q.1 q.2) h = 0 := by
    rw [hswap]
    funext x
    have hx : coordAct n (Equiv.refl (Fin (6 * n))) x = x := by
      apply Subtype.ext
      funext i
      rfl
    show h x - h (coordAct n (Equiv.refl (Fin (6 * n))) x) = 0
    rw [hx]
    ring
  rw [swapEnergy, hzero]
  simp [innerProd, Probability.avg]

/-! ### The fiber count -/

lemma card_filter_fst_eq {N : ℕ} (a : Fin N) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = a)).card = N := by
  classical
  have hset : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = a))
      = ({a} : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [hset, Finset.card_product]
  simp

lemma card_filter_snd_eq {N : ℕ} (a : Fin N) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.2 = a)).card = N := by
  classical
  have hset : (Finset.univ.filter (fun p : Fin N × Fin N => p.2 = a))
      = (Finset.univ : Finset (Fin N)) ×ˢ ({a} : Finset (Fin N)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, true_and]
  rw [hset, Finset.card_product]
  simp

lemma card_filter_diag {N : ℕ} :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)).card = N := by
  classical
  have hset : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2))
      = (Finset.univ : Finset (Fin N)).image (fun a => (a, a)) := by
    ext ⟨a, b⟩
    simp [Prod.ext_iff, eq_comm]
  rw [hset, Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab)]
  simp

/-- For a non-degenerate `q`, at most `5N` of the `N²` ordered pairs `p` fail to be disjoint
from it. -/
lemma card_badFiber_le {N : ℕ} (q : Fin N × Fin N) (hq : q.1 ≠ q.2) :
    (Finset.univ.filter (fun p : Fin N × Fin N => ¬ IsDisjPair (p, q))).card ≤ 5 * N := by
  classical
  have hsub :
      (Finset.univ.filter (fun p : Fin N × Fin N => ¬ IsDisjPair (p, q))) ⊆
        (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)) ∪
        ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 = q.1)) ∪
        ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 = q.2)) ∪
        ((Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.1)) ∪
        (Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.2))))) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcon
    exact hp ⟨h1, hq, h2, h3, h4, h5⟩
  calc
    (Finset.univ.filter (fun p : Fin N × Fin N => ¬ IsDisjPair (p, q))).card
        ≤ _ := Finset.card_le_card hsub
    _ ≤ 5 * N := by
        refine le_trans (Finset.card_union_le _ _) ?_
        have h1 := card_filter_diag (N := N)
        have h2 := card_filter_fst_eq (N := N) q.1
        have h3 := card_filter_fst_eq (N := N) q.2
        have h4 := card_filter_snd_eq (N := N) q.1
        have h5 := card_filter_snd_eq (N := N) q.2
        have hu2 := Finset.card_union_le
          (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = q.1))
          ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 = q.2)) ∪
            ((Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.1)) ∪
            (Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.2))))
        have hu3 := Finset.card_union_le
          (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = q.2))
          ((Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.1)) ∪
            (Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.2)))
        have hu4 := Finset.card_union_le
          (Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.1))
          (Finset.univ.filter (fun p : Fin N × Fin N => p.2 = q.2))
        omega

/-- The non-disjoint pairs carry at most `20N·Σ_q ‖(I-q)h‖²` of the energy. -/
lemma sum_pairEnergy_bad_le (n : ℕ) (h : MultiSlice n → ℝ) :
    ∑ pq ∈ Finset.univ.filter
        (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
          ¬ IsDisjPair pq), pairEnergy n h pq
      ≤ 20 * ((6 * n : ℕ) : ℝ) * ∑ q : Fin (6 * n) × Fin (6 * n), swapEnergy n h q := by
  classical
  have hstep1 :
      ∑ pq ∈ Finset.univ.filter
          (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
            ¬ IsDisjPair pq), pairEnergy n h pq
        ≤ ∑ pq ∈ Finset.univ.filter
            (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
              ¬ IsDisjPair pq), 4 * swapEnergy n h pq.2 := by
    refine Finset.sum_le_sum (fun pq _ => pairEnergy_le n h pq)
  have hstep2 :
      ∑ pq ∈ Finset.univ.filter
          (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
            ¬ IsDisjPair pq), 4 * swapEnergy n h pq.2
        = ∑ q : Fin (6 * n) × Fin (6 * n),
            ((Finset.univ.filter
              (fun p : Fin (6 * n) × Fin (6 * n) => ¬ IsDisjPair (p, q))).card : ℝ) *
              (4 * swapEnergy n h q) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hstep3 : ∀ q : Fin (6 * n) × Fin (6 * n),
      ((Finset.univ.filter
          (fun p : Fin (6 * n) × Fin (6 * n) => ¬ IsDisjPair (p, q))).card : ℝ) *
          (4 * swapEnergy n h q)
        ≤ 20 * ((6 * n : ℕ) : ℝ) * swapEnergy n h q := by
    intro q
    by_cases hq : q.1 = q.2
    · rw [swapEnergy_diag n h hq]
      ring_nf
      simp
    · have hcard := card_badFiber_le q hq
      have hcardR :
          ((Finset.univ.filter
            (fun p : Fin (6 * n) × Fin (6 * n) => ¬ IsDisjPair (p, q))).card : ℝ)
            ≤ 5 * ((6 * n : ℕ) : ℝ) := by
        exact_mod_cast hcard
      have hE := swapEnergy_nonneg n h q
      nlinarith [hcardR, hE]
  calc
    ∑ pq ∈ Finset.univ.filter
        (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
          ¬ IsDisjPair pq), pairEnergy n h pq
        ≤ _ := hstep1
    _ = _ := hstep2
    _ ≤ ∑ q : Fin (6 * n) × Fin (6 * n), 20 * ((6 * n : ℕ) : ℝ) * swapEnergy n h q :=
        Finset.sum_le_sum (fun q _ => hstep3 q)
    _ = 20 * ((6 * n : ℕ) : ℝ) * ∑ q : Fin (6 * n) × Fin (6 * n), swapEnergy n h q := by
        rw [Finset.mul_sum]

/-- The disjoint pairs, indexed by `DisjointTransPair`, are exactly the good pairs of the lazy
index set. -/
lemma sum_disjointTransPair_pairEnergy (n : ℕ) (h : MultiSlice n → ℝ) :
    ∑ q : DisjointTransPair (6 * n),
        pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))
      = ∑ pq ∈ Finset.univ.filter
          (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
            IsDisjPair pq), pairEnergy n h pq := by
  classical
  set P : Fin (6 * n) × Fin (6 * n) × Fin (6 * n) × Fin (6 * n) → Prop :=
    fun p => p.1 ≠ p.2.1 ∧ p.2.2.1 ≠ p.2.2.2 ∧
      p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 with hP
  set G : Fin (6 * n) × Fin (6 * n) × Fin (6 * n) × Fin (6 * n) → ℝ :=
    fun x => pairEnergy n h ((x.1, x.2.1), (x.2.2.1, x.2.2.2)) with hG
  have hsubtype :
      ∑ x ∈ Finset.univ.filter P, G x = ∑ q : DisjointTransPair (6 * n), G q.1 :=
    Finset.sum_subtype _ (by intro x; simp [hP]) G
  rw [← hsubtype]
  refine (Finset.sum_equiv
    (⟨fun pq => (pq.1.1, pq.1.2, pq.2.1, pq.2.2),
      fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)),
      fun _ => rfl, fun _ => rfl⟩ :
      ((Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n))) ≃
        (Fin (6 * n) × Fin (6 * n) × Fin (6 * n) × Fin (6 * n)))
    (fun pq => ?_) (fun pq _ => rfl)).symm
  constructor
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

/-- **The disjointness correction.**  `⟨h,A₂h⟩ ≥ ‖(I-τ̄)h‖² - 10·D(h)/N`, where `A₂` is the
disjoint-transposition operator `disjointTranspositionOp` and `N = 6n`.

The independent-pair energy is exactly `4‖(I-τ̄)h‖²` (`avg_indepPair_secondDifference_sq`), each
non-disjoint pair costs at most `4‖(I-q)h‖²` (`pairEnergy_le`), and only `O(N)` of the `N²`
pairs `p` are non-disjoint from a given non-degenerate `q` (`card_badFiber_le`). -/
theorem innerProd_disjointTranspositionOp_ge_dirichlet (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ) :
    innerProd n (transDiff n h) (transDiff n h)
        - 10 * innerProd n h (transDiff n h) / ((6 * n : ℕ) : ℝ)
      ≤ innerProd n h (disjointTranspositionOp n h) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hNpos : 0 < 6 * n := by omega
  have hNr : (0 : ℝ) < ((6 * n : ℕ) : ℝ) := by exact_mod_cast hNpos
  set Nr : ℝ := ((6 * n : ℕ) : ℝ) with hNrdef
  set Q : ℝ := innerProd n (transDiff n h) (transDiff n h) with hQdef
  set D : ℝ := innerProd n h (transDiff n h) with hDdef
  have hDnn : 0 ≤ D := innerProd_transDiff_nonneg n hn1 h
  -- cardinalities
  have hcardPair : (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) = Nr ^ 2 := by
    simp [Fintype.card_prod, hNrdef]
    ring
  have hcardLazy :
      (Fintype.card ((Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n))) : ℝ)
        = Nr ^ 4 := by
    simp [Fintype.card_prod, hNrdef]
    ring
  -- the swap-energy sum
  have hswap : ∑ q : Fin (6 * n) × Fin (6 * n), swapEnergy n h q = Nr ^ 2 * (2 * D) := by
    have havg := innerProd_transDiff_eq_avg_half_sq n hn1 h
    have h2 : D = (1 / 2 : ℝ) * Probability.avg (fun q : Fin (6 * n) × Fin (6 * n) =>
        swapEnergy n h q) := by
      rw [hDdef, havg, ← Probability.avg_mul_left]
      rfl
    have hcardne : (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) ≠ 0 := by
      rw [hcardPair]; positivity
    have h3 : Probability.avg (fun q : Fin (6 * n) × Fin (6 * n) => swapEnergy n h q)
        = (∑ q : Fin (6 * n) × Fin (6 * n), swapEnergy n h q) /
          (Fintype.card (Fin (6 * n) × Fin (6 * n)) : ℝ) := rfl
    rw [h3, hcardPair] at h2
    field_simp at h2
    linarith [h2]
  -- the full second-difference sum
  have hall : ∑ pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)),
      pairEnergy n h pq = Nr ^ 4 * (4 * Q) := by
    have hid := avg_indepPair_secondDifference_sq n hn1 h
    have h3 : Probability.avg (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
          pairEnergy n h pq)
        = (∑ pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)),
            pairEnergy n h pq) /
          (Fintype.card ((Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n))) : ℝ) := rfl
    have hid' : (∑ pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)),
        pairEnergy n h pq) / Nr ^ 4 = 4 * Q := by
      rw [← hcardLazy, ← h3]
      exact hid
    field_simp at hid'
    linarith [hid']
  -- split off the bad pairs
  have hsplit :
      (∑ pq ∈ Finset.univ.filter
          (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
            IsDisjPair pq), pairEnergy n h pq) +
        (∑ pq ∈ Finset.univ.filter
          (fun pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)) =>
            ¬ IsDisjPair pq), pairEnergy n h pq)
        = ∑ pq : (Fin (6 * n) × Fin (6 * n)) × (Fin (6 * n) × Fin (6 * n)),
            pairEnergy n h pq :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hbad := sum_pairEnergy_bad_le n h
  rw [hswap] at hbad
  have hgood : Nr ^ 4 * (4 * Q) - 20 * Nr * (Nr ^ 2 * (2 * D)) ≤
      ∑ q : DisjointTransPair (6 * n),
        pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2)) := by
    rw [sum_disjointTransPair_pairEnergy]
    linarith [hsplit, hbad, hall]
  -- convert to the average over `DisjointTransPair`
  have hDTPpos : 0 < (Fintype.card (DisjointTransPair (6 * n)) : ℝ) := by
    have : Nonempty (DisjointTransPair (6 * n)) := by
      refine ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩), ?_⟩⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.ext_iff]
    have hpos := Fintype.card_pos_iff.mpr this
    exact_mod_cast hpos
  have hDTPle : (Fintype.card (DisjointTransPair (6 * n)) : ℝ) ≤ Nr ^ 4 := by
    have hle := Fintype.card_subtype_le
      (fun p : Fin (6 * n) × Fin (6 * n) × Fin (6 * n) × Fin (6 * n) =>
        p.1 ≠ p.2.1 ∧ p.2.2.1 ≠ p.2.2.2 ∧
        p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2)
    have hcard4 : (Fintype.card
        (Fin (6 * n) × Fin (6 * n) × Fin (6 * n) × Fin (6 * n)) : ℝ) = Nr ^ 4 := by
      simp [Fintype.card_prod, hNrdef]
      ring
    have hleR : (Fintype.card (DisjointTransPair (6 * n)) : ℝ) ≤
        (Fintype.card (Fin (6 * n) × Fin (6 * n) × Fin (6 * n) × Fin (6 * n)) : ℝ) := by
      exact_mod_cast hle
    linarith [hleR, hcard4]
  have hsumnn : 0 ≤ ∑ q : DisjointTransPair (6 * n),
      pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2)) :=
    Finset.sum_nonneg (fun q _ => pairEnergy_nonneg n h _)
  have havgDTP : 4 * Q - 40 * (D / Nr) ≤
      Probability.avg (fun q : DisjointTransPair (6 * n) =>
        pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))) := by
    have hdef : Probability.avg (fun q : DisjointTransPair (6 * n) =>
          pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2)))
        = (∑ q : DisjointTransPair (6 * n),
            pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))) /
          (Fintype.card (DisjointTransPair (6 * n)) : ℝ) := rfl
    rw [hdef]
    by_cases hA : (Nr ^ 4 * (4 * Q) - 20 * Nr * (Nr ^ 2 * (2 * D))) ≤ 0
    · have h1 : 4 * Q - 40 * (D / Nr) ≤ 0 := by
        have hmul : (4 * Q * Nr) * Nr ^ 3 ≤ (40 * D) * Nr ^ 3 := by nlinarith [hA]
        have h4 := le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < Nr ^ 3)
        have h5 : 4 * Q ≤ 40 * D / Nr := (le_div_iff₀ hNr).mpr h4
        have h6 : 40 * D / Nr = 40 * (D / Nr) := by ring
        rw [h6] at h5
        linarith [h5]
      have h2 : 0 ≤ (∑ q : DisjointTransPair (6 * n),
          pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))) /
          (Fintype.card (DisjointTransPair (6 * n)) : ℝ) :=
        div_nonneg hsumnn (le_of_lt hDTPpos)
      linarith [h1, h2]
    · replace hA : 0 < Nr ^ 4 * (4 * Q) - 20 * Nr * (Nr ^ 2 * (2 * D)) := not_le.mp hA
      have hstep : (Nr ^ 4 * (4 * Q) - 20 * Nr * (Nr ^ 2 * (2 * D))) / Nr ^ 4 ≤
          (∑ q : DisjointTransPair (6 * n),
            pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))) /
          (Fintype.card (DisjointTransPair (6 * n)) : ℝ) := by
        refine le_trans (div_le_div_of_nonneg_left (le_of_lt hA) hDTPpos hDTPle) ?_
        exact div_le_div_of_nonneg_right hgood hDTPpos.le
      have hval : (Nr ^ 4 * (4 * Q) - 20 * Nr * (Nr ^ 2 * (2 * D))) / Nr ^ 4
          = 4 * Q - 40 * (D / Nr) := by
        field_simp
        ring
      linarith [hstep, hval.symm.le, hval.le]
  have hquarter := innerProd_disjointTranspositionOp_eq_quarter_avg_sq n h
  have hEq : Probability.avg (fun p : DisjointTransPair (6 * n) =>
        Probability.avg (fun x : MultiSlice n =>
          (mixedDifference n (Equiv.swap p.1.1 p.1.2.1)
            (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x) ^ 2))
      = Probability.avg (fun q : DisjointTransPair (6 * n) =>
        pairEnergy n h ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))) := by
    refine congrArg Probability.avg (funext fun p => ?_)
    rw [pairEnergy, innerProd, mixedDifference_eq_diffAct n
      (Equiv.swap p.1.1 p.1.2.1) (Equiv.swap p.1.2.2.1 p.1.2.2.2) h]
    exact congrArg Probability.avg (funext fun x => pow_two _)
  rw [hquarter, hEq]
  have hgoal : 10 * D / Nr = 10 * (D / Nr) := by ring
  rw [hgoal]
  linarith [havgDTP]

/-! ## Per-`n` positivity of the triangle form

For each fixed `n ≥ 2` the form `⟨h,(T+I/2)h⟩` is positive definite on `L₁^⊥`, with an
`n`-dependent constant.  This is *not* Theorem B (the constant is not uniform), but it is what
covers the finitely many `n` below the threshold at which the disjointness correction bites. -/

lemma innerProd_self_le_sq_norm (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ) :
    innerProd n h h ≤ ‖h‖ ^ 2 := by
  have : Nonempty (MultiSlice n) := ⟨balancedWord n hn⟩
  have hbound : ∀ x : MultiSlice n, h x * h x ≤ ‖h‖ ^ 2 := by
    intro x
    have hx : |h x| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm h x
    nlinarith [hx, abs_nonneg (h x), sq_abs (h x), norm_nonneg h]
  calc
    innerProd n h h = Probability.avg (fun x : MultiSlice n => h x * h x) := rfl
    _ ≤ Probability.avg (fun _ : MultiSlice n => ‖h‖ ^ 2) := Probability.avg_le_avg hbound
    _ = ‖h‖ ^ 2 := Probability.avg_const _

lemma triangleForm_smul (n : ℕ) (c : ℝ) (h : MultiSlice n → ℝ) :
    innerProd n (c • h) (walkOp n (c • h)) + (1 / 2) * innerProd n (c • h) (c • h)
      = c ^ 2 * (innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h) := by
  have hw : walkOp n (c • h) = c • walkOp n h := by
    funext x
    show Probability.avgOn (neighbors n x) (c • h) = c * Probability.avgOn (neighbors n x) h
    unfold Probability.avgOn
    by_cases hc : (neighbors n x).card = 0
    · rw [dite_eq_left hc, dite_eq_left hc, mul_zero]
    · rw [dite_eq_right hc, dite_eq_right hc]
      have hsum : (neighbors n x).sum (c • h) = c * (neighbors n x).sum h := by
        show ∑ y ∈ neighbors n x, c * h y = c * ∑ y ∈ neighbors n x, h y
        rw [Finset.mul_sum]
      rw [hsum]
      ring
  rw [hw]
  unfold innerProd
  have h1 : (fun x : MultiSlice n => (c • h) x * (c • walkOp n h) x)
      = fun x => c ^ 2 * (h x * walkOp n h x) := by
    funext x; simp [Pi.smul_apply]; ring
  have h2 : (fun x : MultiSlice n => (c • h) x * (c • h) x)
      = fun x => c ^ 2 * (h x * h x) := by
    funext x; simp [Pi.smul_apply]; ring
  rw [h1, h2, Probability.avg_mul_left, Probability.avg_mul_left]
  ring

lemma continuous_triangleForm (n : ℕ) :
    Continuous (fun h : MultiSlice n → ℝ =>
      innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h) := by
  classical
  have hwalk : ∀ x : MultiSlice n,
      Continuous (fun h : MultiSlice n → ℝ => walkOp n h x) := by
    intro x
    unfold walkOp Probability.avgOn
    by_cases hc : (neighbors n x).card = 0
    · simp only [hc, dite_eq_left]
      exact continuous_const
    · simp only [hc, dite_eq_right, not_false_iff]
      exact (continuous_finsetSum _ (fun y _ => continuous_apply y)).div_const _
  have h1 : Continuous (fun h : MultiSlice n → ℝ =>
      ∑ x : MultiSlice n, h x * walkOp n h x) :=
    continuous_finsetSum _ (fun x _ => (continuous_apply x).mul (hwalk x))
  have h2 : Continuous (fun h : MultiSlice n → ℝ =>
      ∑ x : MultiSlice n, h x * h x) :=
    continuous_finsetSum _ (fun x _ => (continuous_apply x).mul (continuous_apply x))
  have hform : (fun h : MultiSlice n → ℝ =>
      innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h)
      = fun h : MultiSlice n → ℝ =>
        (∑ x : MultiSlice n, h x * walkOp n h x) / (Fintype.card (MultiSlice n) : ℝ)
          + (1 / 2) * ((∑ x : MultiSlice n, h x * h x) /
            (Fintype.card (MultiSlice n) : ℝ)) := rfl
  rw [hform]
  exact (h1.div_const _).add (continuous_const.mul (h2.div_const _))

/-- For `n ≥ 2` the triangle form `⟨h,(T+I/2)h⟩` is positive on every nonzero `h ⊥ L₁`. -/
lemma triangleForm_pos_of_perp (n : ℕ) (hn : 2 ≤ n) (h : MultiSlice n → ℝ)
    (hperp : ∀ f ∈ degreeOneSpace n, innerProd n h f = 0) (hne : h ≠ 0) :
    0 < innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h := by
  classical
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (MultiSlice n) := ⟨balancedWord n hn1⟩
  have : Nonempty (Triangle n) := by
    have hcard : 0 < Fintype.card (Triangle n) := by
      have := triangle_card_pos n hn1
      exact this
    exact Fintype.card_pos_iff.mp hcard
  have hid := triangleIdentity n hn1 h
  have hnn : 0 ≤ Probability.avg (fun C : Triangle n => (triangleIncidence n h C) ^ 2) :=
    Probability.avg_nonneg (fun C => sq_nonneg _)
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · rw [hid]; linarith
  · exfalso
    have hall : ∀ C : Triangle n, (triangleIncidence n h C) ^ 2 = 0 :=
      (Probability.avg_eq_zero_iff_of_nonneg (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
        (fun C => sq_nonneg _)).mp hzero.symm
    have hker : ∀ C : Triangle n, triangleIncidence n h C = 0 := by
      intro C
      have := hall C
      nlinarith [this]
    have hmem : h ∈ degreeOneSpace n := by
      have hset := kernel_triangleIncidence_eq_degreeOneSpace n hn
      have : h ∈ {h : MultiSlice n → ℝ | ∀ C : Triangle n, triangleIncidence n h C = 0} := hker
      rw [hset] at this
      exact this
    have hself : innerProd n h h = 0 := hperp h hmem
    have hzero' : ∀ x : MultiSlice n, h x * h x = 0 :=
      (Probability.avg_eq_zero_iff_of_nonneg (fun x : MultiSlice n => h x * h x)
        (fun x => mul_self_nonneg (h x))).mp hself
    refine hne (funext fun x => ?_)
    have hx := hzero' x
    show h x = 0
    nlinarith [hx]

/-- **Per-`n` positivity.**  For each fixed `n ≥ 2` there is a positive `γ` (depending on `n`)
with `⟨h,(T+I/2)h⟩ ≥ γ‖h‖²` for every `h ⊥ L₁`. -/
theorem exists_triangleForm_gap (n : ℕ) (hn : 2 ≤ n) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h : MultiSlice n → ℝ,
      (∀ f ∈ degreeOneSpace n, innerProd n h f = 0) →
      γ * innerProd n h h
        ≤ innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h := by
  classical
  have hn1 : 1 ≤ n := by omega
  set F : (MultiSlice n → ℝ) → ℝ := fun h =>
    innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h
  set W : Set (MultiSlice n → ℝ) :=
    {h | ∀ f ∈ degreeOneSpace n, innerProd n h f = 0} with hW
  have hWclosed : IsClosed W := by
    have : W = ⋂ f ∈ degreeOneSpace n, {h : MultiSlice n → ℝ | innerProd n h f = 0} := by
      ext h; simp [hW, Set.mem_iInter]
    rw [this]
    refine isClosed_biInter (fun f _ => ?_)
    have hcont : Continuous (fun h : MultiSlice n → ℝ => innerProd n h f) := by
      have : (fun h : MultiSlice n → ℝ => innerProd n h f)
          = fun h => (∑ x : MultiSlice n, h x * f x) /
            (Fintype.card (MultiSlice n) : ℝ) := rfl
      rw [this]
      exact (continuous_finsetSum _
        (fun x _ => (continuous_apply x).mul continuous_const)).div_const _
    exact isClosed_eq hcont continuous_const
  set K : Set (MultiSlice n → ℝ) := W ∩ Metric.sphere 0 1 with hK
  have hKcompact : IsCompact K := (isCompact_sphere 0 1).inter_left hWclosed
  by_cases hKne : K.Nonempty
  · obtain ⟨u, huK, hmin⟩ := hKcompact.exists_isMinOn hKne
      (continuous_triangleForm n).continuousOn
    have huW : u ∈ W := huK.1
    have huS : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huK.2
    have hune : u ≠ 0 := by
      intro h0
      rw [h0] at huS
      simp at huS
    refine ⟨F u, triangleForm_pos_of_perp n hn u huW hune, ?_⟩
    intro h hh
    by_cases h0 : h = 0
    · subst h0
      simp [innerProd, Probability.avg]
    · have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr h0
      set v : MultiSlice n → ℝ := ‖h‖⁻¹ • h with hv
      have hvW : v ∈ W := by
        intro f hf
        have := hh f hf
        have hlin : innerProd n v f = ‖h‖⁻¹ * innerProd n h f := by
          unfold innerProd
          rw [← Probability.avg_mul_left]
          exact congrArg Probability.avg (funext fun x => by simp [hv, Pi.smul_apply]; ring)
        rw [hlin, this, mul_zero]
      have hvS : ‖v‖ = 1 := by
        rw [hv, norm_smul]
        simp [inv_mul_cancel₀ (ne_of_gt hnorm)]
      have hvK : v ∈ K := ⟨hvW, by simpa [Metric.mem_sphere] using hvS⟩
      have hFv : F u ≤ F v := hmin hvK
      have hhv : ‖h‖ • v = h := by
        rw [hv, smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm), one_smul]
      have hscale : innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h
          = ‖h‖ ^ 2 * F v := by
        calc innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h
            = innerProd n (‖h‖ • v) (walkOp n (‖h‖ • v))
              + (1 / 2) * innerProd n (‖h‖ • v) (‖h‖ • v) := by rw [hhv]
          _ = ‖h‖ ^ 2 * F v := triangleForm_smul n ‖h‖ v
      have hself := innerProd_self_le_sq_norm n hn1 h
      have hFu_nonneg : 0 ≤ F u :=
        le_of_lt (triangleForm_pos_of_perp n hn u huW hune)
      have hA : ‖h‖ ^ 2 * F u ≤ ‖h‖ ^ 2 * F v :=
        mul_le_mul_of_nonneg_left hFv (sq_nonneg _)
      have hB : F u * innerProd n h h ≤ ‖h‖ ^ 2 * F u := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hself hFu_nonneg
      linarith [hA, hB, hscale]
  · refine ⟨1, one_pos, ?_⟩
    intro h hh
    have h0 : h = 0 := by
      by_contra hne
      have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hne
      refine hKne ⟨‖h‖⁻¹ • h, ?_, ?_⟩
      · intro f hf
        have hlin : innerProd n (‖h‖⁻¹ • h) f = ‖h‖⁻¹ * innerProd n h f := by
          unfold innerProd
          rw [← Probability.avg_mul_left]
          exact congrArg Probability.avg (funext fun x => by simp [Pi.smul_apply]; ring)
        rw [hlin, hh f hf, mul_zero]
      · simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hnorm)]
    subst h0
    simp [innerProd, Probability.avg]

/-! ## The two halves of Theorem B -/

/-! ### The Section 4 half and its finite-size correction

`innerProd_disjointTranspositionOp_ge_dirichlet` proves the §4 comparison
`⟨h,(T+I/2)h⟩ ≥ c₀‖(I-τ̄)h‖²` with an `O(D/N)` correction.  Because of the correction, the proof
of Theorem B also uses `exists_triangleForm_gap` for the finitely many `n` below the resulting
threshold.

The appendix's per-partition estimate
`Slice.BKM.Exact.disjointTranspositionContentScalar_ge_dirichlet_sq` bounds a quarter of
the squared transposition Dirichlet multiplier by the disjoint-transposition content scalar.
The correction-free route requires the Young decomposition of the balanced multislice and
transport along `bkmToFkn` identifying `transAvgOp` with `Slice.FKN.transpositionAverage`. -/


/-- **The Section 6 half, in Dirichlet form.**

`⟨h,T_n h⟩ ≥ -β‖h‖² - C·D(h)` for `h ⊥ 1 ⊕ L₁`, with absolute constants `0 ≤ β < 1/2` and
`C > 0`.

This is the Dirichlet-form version of the §6 low-level bound `|λ_k| ≤ β` for `2 ≤ k ≤ δN`.  It
follows from that bound by summing over the level decomposition: on levels `k ≤ δN` the term
`-C·D` is not needed, and on levels `k ≥ δN` one has `D(h)/‖h‖² = 1 - r_λ ≥ 2δ/3` (using
`N - k + 1 ≥ N/3`, since only partitions with at most three rows occur on the balanced
multislice), so `C ≥ 3(1/2-β)/(2δ)` makes the inequality automatic there from the unconditional
`λ ≥ -1/2` supplied by `triangleIdentity`.  With `C = 0` the statement would already be
Theorem B; the Dirichlet term is what restricts this half to low levels.

The proof is `walkE_ge_sub_dirichlet` (in `Slice.BKM.Gap.TheoremBHalf`), from three ingredients:

* §6 itself -- `Slice.BKM.Gap.exists_level_contraction`: there are `eps0 > 0` and
  `beta < 1/2`, Section 5's constants, with `|<h, T_n h>| <= beta * ||h||^2` on every level
  `k >= 2` whose exposure is small relative to `n`.  Its steps are the compression lemma of
  Braverman–Khot–Lifshitz–Minzer (`walkE_levelE_bound`), the `k`-draws model
  (`Slice.BKM.Gap.EdgeWord`, `Slice.BKM.Gap.FillCount`, `Slice.BKM.Gap.KDraws`), and the
  transport of §5's contraction (`Slice.BKM.Gap.FiberBound`, `Slice.BKM.Gap.EdgePairing`);
* the isoperimetric comparison -- `Slice.BKM.Gap.dirichlet_ge_of_perp_lowDegE`:
  orthogonality to every `m`-junta forces `D(h) >= 2(m+1)(2n+1)/(6n)^2 * ||h||^2`.  This ties the
  combinatorial junta filtration to the transposition spectrum, and it is proved by counting
  rather than by representation theory: for a completely degenerate `k`-junta `g` and `i` in
  `J`, the sum of `g` over the words obtained from `x` by swapping `i` with any coordinate
  outside `J` minus `i` is exactly `0`, because those swapped words sample the fibre of `x` over
  `J` minus `i` with the fibre's own colour frequencies.  Splitting the transposition average by
  whether each coordinate lies in `J` then gives the sharp `2k(N-k+1)/N^2`, and compression
  (applied to `tau-bar + I`) plus a downward induction along the filtration extends it to the
  whole orthogonal complement.  The induction terminates because `(lowDegE n (4n))^perp` is
  trivial: a vertex is determined by its restriction to the complement of its own colour-`0`
  set, which is the combinatorial form of "only partitions with at most three rows occur";
* the combination: split `h` at junta degree `floor(eps0 * n)`, bound the low part by iterating
  the level bound up the filtration, and let the Dirichlet term pay for `T_n >= -1/2` on the
  high part. -/
theorem walkOp_ge_sub_dirichlet :
    ∃ β C : ℝ, 0 ≤ β ∧ β < 1 / 2 ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ h : MultiSlice n → ℝ,
      Probability.avg h = 0 → (∀ f ∈ degreeOneSpace n, innerProd n h f = 0) →
      innerProd n h (walkOp n h)
        ≥ -β * innerProd n h h - C * innerProd n h (transDiff n h) := by
  classical
  obtain ⟨β, C, hβ0, hβ2, hC, hmain⟩ := walkE_ge_sub_dirichlet
  refine ⟨β, C, hβ0, hβ2, hC, ?_⟩
  intro n hn h havg hperp
  have hn1 : 1 ≤ n := by omega
  set v : FnSpace n := WithLp.toLp 2 h with hv
  have hcard : (0 : ℝ) < (Fintype.card (MultiSlice n) : ℝ) := by
    exact_mod_cast card_multiSlice_pos n hn1
  have hmem := toLp_mem_orthogonal_lowDegE_one n hn1 h havg hperp
  have hkey := hmain n hn v hmem
  rw [ge_iff_le] at hkey
  have e1 : innerProd n h (walkOp n h)
      = ⟪v, walkE n v⟫_ℝ / (Fintype.card (MultiSlice n) : ℝ) :=
    innerProd_eq_inner_div n v (walkE n v)
  have e2 : innerProd n h h = ‖v‖ ^ 2 / (Fintype.card (MultiSlice n) : ℝ) := by
    rw [innerProd_eq_inner_div n v v, real_inner_self_eq_norm_sq]
  have etrans : innerProd n h (transAvgOp n h)
      = ⟪v, transE n v⟫_ℝ / (Fintype.card (MultiSlice n) : ℝ) :=
    innerProd_eq_inner_div n v (transE n v)
  have e3 : innerProd n h (transDiff n h)
      = (‖v‖ ^ 2 - ⟪v, transE n v⟫_ℝ) / (Fintype.card (MultiSlice n) : ℝ) := by
    rw [transDiff, innerProd_sub_right, e2, etrans]
    ring
  have hexp : -β * (‖v‖ ^ 2 / (Fintype.card (MultiSlice n) : ℝ))
      - C * ((‖v‖ ^ 2 - ⟪v, transE n v⟫_ℝ) / (Fintype.card (MultiSlice n) : ℝ))
      = (-β * ‖v‖ ^ 2 - C * (‖v‖ ^ 2 - ⟪v, transE n v⟫_ℝ))
          / (Fintype.card (MultiSlice n) : ℝ) := by
    field_simp
  rw [ge_iff_le, e1, e2, e3, hexp, div_le_div_iff_of_pos_right hcard]
  exact hkey

/-! ## Combining the two halves -/

/-- **The Dirichlet split.**  A scalar inequality combining the two halves, with no level
decomposition, spectral projection or threshold `δ`.

Given a "large Dirichlet form" bound `c₀ Q ≤ W + S/2` and a "small Dirichlet form" bound
`-βS - CD ≤ W`, Cauchy--Schwarz `D² ≤ Q·S` closes the gap between them: either `D ≤ θS`, and the
second bound gives `W ≥ (-(1/2) + (1/2-β)/2)S`, or `D > θS`, and then `Q ≥ D²/S > θ²S`, so the
first gives `W ≥ (-(1/2) + c₀θ²)S`.  Taking `θ = (1/2-β)/(2C)` balances the two. -/
lemma walkOp_gap_of_dirichlet_bounds
    {W S Q D c₀ β C : ℝ}
    (hc₀ : 0 < c₀) (hβ : β < 1 / 2) (hC : 0 < C)
    (hS : 0 ≤ S) (hCS : D ^ 2 ≤ Q * S)
    (h4 : W + (1 / 2) * S ≥ c₀ * Q)
    (h6 : W ≥ -β * S - C * D) :
    W ≥ (-(1 / 2) + min ((1 / 2 - β) / 2) (c₀ * ((1 / 2 - β) / (2 * C)) ^ 2)) * S := by
  set θ : ℝ := (1 / 2 - β) / (2 * C) with hθdef
  have hθpos : 0 < θ := by
    apply div_pos (by linarith) (by linarith)
  set c : ℝ := min ((1 / 2 - β) / 2) (c₀ * θ ^ 2) with hcdef
  have hc1 : c ≤ (1 / 2 - β) / 2 := min_le_left _ _
  have hc2 : c ≤ c₀ * θ ^ 2 := min_le_right _ _
  rcases le_or_gt D (θ * S) with hsmall | hbig
  · have hCD : C * D ≤ C * (θ * S) := by
      exact mul_le_mul_of_nonneg_left hsmall (le_of_lt hC)
    have hCθ : C * θ = (1 / 2 - β) / 2 := by
      rw [hθdef]
      field_simp
    nlinarith [hS, hc1, h6, hCD]
  · have hSpos : 0 < S := by
      rcases lt_or_eq_of_le hS with hpos | hzero
      · exact hpos
      · exfalso
        have hD0 : D ^ 2 ≤ 0 := by
          rw [← hzero] at hCS
          simpa using hCS
        have : D = 0 := by nlinarith [sq_nonneg D]
        rw [this, ← hzero] at hbig
        simp at hbig
    have hQ : Q * S ≥ θ ^ 2 * S ^ 2 := by
      have hpos : 0 ≤ θ * S := le_of_lt (mul_pos hθpos hSpos)
      nlinarith [hCS, hbig, hpos]
    have hQS : Q ≥ θ ^ 2 * S := by
      refine le_of_mul_le_mul_right ?_ hSpos
      nlinarith [hQ]
    nlinarith [h4, hQS, hc2, hS, hc₀.le, sq_nonneg θ]

end Slice.BKM.Gap
