import Grassmann.Affine.Graph.Adjacency

/-!
# Grassmann graph degree formula

The degree of the Grassmann graph on `h`-dimensional subspaces. By
`LinFlat.neighborEquivPredCoreExtension`, a neighbour `H` of `W` is determined by the hyperplane
`W ⊓ H` of `W` and the subspace `H ≠ W` through it. Since the number of such `H` does not depend
on the hyperplane, the degree is (number of hyperplanes of `W`) × (number of `h`-dimensional
subspaces other than `W` through a fixed hyperplane), which
`LinFlat.card_neighbor_eq_gaussianBinom_mul_quotient_sub_one` writes as a product of Gaussian
binomials.
-/

namespace Grassmann.Affine

noncomputable section

namespace LinFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The number of `h`-dimensional subspaces containing `C` other than `W`. -/
def aboveExceptCard [Fintype V] {t h : ℕ} (C : LinFlat K V t) (W : Above C h) : ℕ :=
  @Fintype.card (AboveExcept C W) (instFintypeAboveExcept C W)

/--
`PredCoreExtension W` is equivalent to the sigma type over `(h-1)`-dimensional subspaces `C ≤ W`
of the `h`-dimensional subspaces through `C` other than `W`.
-/
def predCoreExtensionEquivSigma {h : ℕ} (W : LinFlat K V h) :
    PredCoreExtension W ≃
      Σ C : Below W (h - 1), AboveExcept C.1 ⟨W, C.2⟩ where
  toFun P :=
    ⟨⟨P.1.1, P.2.1⟩,
      ⟨⟨P.1.2, P.2.2.1⟩, by
        intro hEq
        exact P.2.2.2 (congrArg Subtype.val hEq)⟩⟩
  invFun P :=
    ⟨(P.1.1, P.2.1.1), P.1.2, P.2.1.2, by
      intro hEq
      exact P.2.2 (Subtype.ext hEq)⟩
  left_inv P := by
    rcases P with ⟨⟨C, H⟩, hC_W, hC_H, hH_ne_W⟩
    rfl
  right_inv P := by
    rcases P with ⟨⟨C, hC_W⟩, ⟨⟨H, hC_H⟩, hH_ne_W⟩⟩
    rfl

omit [FiniteDimensional K V] in
/-- Cardinality form of `predCoreExtensionEquivSigma`. -/
theorem card_predCoreExtension_eq_sum_aboveExcept [Fintype V] {h : ℕ}
    (W : LinFlat K V h) :
    Fintype.card (PredCoreExtension W) =
      ∑ C : Below W (h - 1), aboveExceptCard C.1 ⟨W, C.2⟩ := by
  classical
  let (C : Below W (h - 1)) : Fintype (AboveExcept C.1 ⟨W, C.2⟩) :=
    instFintypeAboveExcept C.1 ⟨W, C.2⟩
  unfold aboveExceptCard
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (predCoreExtensionEquivSigma W)

/--
The number of `h`-dimensional subspaces other than `W` through an `(h-1)`-dimensional subspace
`C ≤ W` is the same for every such `C`.
-/
theorem card_aboveExcept_pred_core_eq_base [Fintype V] {h : ℕ}
    (W : LinFlat K V h) (C C₀ : Below W (h - 1)) :
    aboveExceptCard C.1 ⟨W, C.2⟩ =
      aboveExceptCard C₀.1 ⟨W, C₀.2⟩ := by
  unfold aboveExceptCard
  rw [card_aboveExcept_pred_core C.1 ⟨W, C.2⟩,
    card_aboveExcept_pred_core C₀.1 ⟨W, C₀.2⟩]
  rw [gaussianBinom_quotient_eq_of_same_finrank C.1 C₀.1]

/--
For `0 < h`, the degree of `W` in the Grassmann graph is

`(number of (h-1)-dimensional subspaces of W) * (number of h-dimensional subspaces ≠ W through C₀)`

for any fixed `(h-1)`-dimensional subspace `C₀ ≤ W`.
-/
theorem card_neighbor_eq_below_mul_aboveExcept [Fintype V] {h : ℕ}
    (hh : 0 < h) (W : LinFlat K V h) (C₀ : Below W (h - 1)) :
    Fintype.card (Neighbor W) =
      Fintype.card (Below W (h - 1)) *
        aboveExceptCard C₀.1 ⟨W, C₀.2⟩ := by
  classical
  calc
    Fintype.card (Neighbor W) =
        Fintype.card (PredCoreExtension W) :=
      card_neighbor_eq_predCoreExtension hh W
    _ = ∑ C : Below W (h - 1),
        aboveExceptCard C.1 ⟨W, C.2⟩ :=
      card_predCoreExtension_eq_sum_aboveExcept W
    _ = ∑ _C : Below W (h - 1),
        aboveExceptCard C₀.1 ⟨W, C₀.2⟩ := by
      apply Finset.sum_congr rfl
      intro C _hC
      exact card_aboveExcept_pred_core_eq_base W C C₀
    _ = Fintype.card (Below W (h - 1)) *
        aboveExceptCard C₀.1 ⟨W, C₀.2⟩ := by
      simp [Finset.sum_const]

/--
The Grassmann degree formula in Gaussian-binomial form: for `0 < h`, the degree of `W` is the
number of `(h-1)`-dimensional subspaces of `W` times (the number of `1`-dimensional subspaces of
`V ⧸ C₀`, minus one), where `C₀` is any hyperplane of `W`.
-/
theorem card_neighbor_eq_gaussianBinom_mul_quotient_sub_one [Fintype V] {h : ℕ}
    (hh : 0 < h) (W : LinFlat K V h) (C₀ : Below W (h - 1)) :
    Fintype.card (Neighbor W) =
      gaussianBinom K W.carrier (h - 1) *
        (gaussianBinom K (V ⧸ C₀.1.carrier) (h - (h - 1)) - 1) := by
  rw [card_neighbor_eq_below_mul_aboveExcept hh W C₀]
  rw [card_pred_cores_below_eq_gaussianBinom W]
  unfold aboveExceptCard
  rw [card_aboveExcept_pred_core C₀.1 ⟨W, C₀.2⟩]

end LinFlat

end

end Grassmann.Affine
