import Slice.SymmetricGroup.Gram.ConditionalMeans
import Slice.SymmetricGroup.BilinearGram

/-!
# Exact-intersection components of the pairing with one monomial

Fix a monomial on `S_n` indexed by the extensions `(R ∘ I, V ∘ J)` of a prefix pair `(R, V)` and
pair it with a normalized coefficient representation `a` of degree `s + t`, keeping only those
terms `(U, W)` whose matching support meets that of the monomial in exactly the support of
`(R, V)`. `normalized_monomial_intersection_prefix` evaluates this component as
`(s+t)! · ((n-s) - 2t)!` times a sum, over permutations `σ` of the `t` tail positions, of the
restricted coefficients `coefficientRestriction a R V I (J ∘ σ)`. Only one coefficient pair is
reindexed, so the factorial `(s+t)!` appears once, not squared. The counting step is
`sum_orderedTuple_image_fibers`: the orderings of a tuple's support are its reindexings by
`S_t`.

These are individual components of the conditional-mean operator; summing them and inverting
the operator are done elsewhere.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
noncomputable section

/-- The orderings of the support of an injective tuple `I` are exactly its reindexings `I ∘ σ`, one
for each permutation `σ` of `Fin t`. -/
def orderedTupleImageFiberEquiv {t n : ℕ} (I : OrderedTuple t n) :
    Equiv.Perm (Fin t) ≃ {U : OrderedTuple t n // ∀ i, U.val i ∈ univ.image I.val} := by
  let f : Equiv.Perm (Fin t) →
      {U : OrderedTuple t n // ∀ i, U.val i ∈ univ.image I.val} :=
    fun σ => ⟨orderedTupleReindex σ I, fun i => mem_image.mpr ⟨σ i, mem_univ _, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro σ τ h
    apply Equiv.ext
    intro i
    apply I.property
    exact congrArg (fun U => U.val.val i) h
  have hsurj : Function.Surjective f := by
    intro U
    have hex : ∀ i, ∃ j, I.val j = U.val.val i := by
      intro i
      obtain ⟨j, hj, hji⟩ := mem_image.mp (U.property i)
      exact ⟨j, hji⟩
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro i j hij
      apply U.val.property
      rw [← hg i, ← hg j, hij]
    let σ := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact hg i
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

/-- For a coordinate-symmetric array `a`, the double sum of `a U W` over all orderings `U` of the
support of `I` and `W` of the support of `J` equals `t!` times the sum of `a I (J ∘ σ)` over
permutations `σ` of the positions. -/
theorem sum_orderedTuple_image_fibers {t n : ℕ}
    (a : CoefficientArray t n) (ha : IsCoordinateSymmetric a)
    (I J : OrderedTuple t n) :
    (∑ U : {U : OrderedTuple t n // ∀ i, U.val i ∈ univ.image I.val},
      ∑ W : {W : OrderedTuple t n // ∀ i, W.val i ∈ univ.image J.val}, a U.val W.val) =
      (Nat.factorial t : ℝ) * ∑ σ : Equiv.Perm (Fin t), a I (orderedTupleReindex σ J) := by
  classical
  have hequiv :
      (∑ U : {U : OrderedTuple t n // ∀ i, U.val i ∈ univ.image I.val},
        ∑ W : {W : OrderedTuple t n // ∀ i, W.val i ∈ univ.image J.val}, a U.val W.val) =
      ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
        a (orderedTupleReindex σ I) (orderedTupleReindex τ J) := by
    rw [← (orderedTupleImageFiberEquiv I).sum_comp
      (fun U => ∑ W : {W : OrderedTuple t n // ∀ i, W.val i ∈ univ.image J.val}, a U.val W.val)]
    apply sum_congr rfl
    intro σ hσ
    change (∑ W : {W : OrderedTuple t n // ∀ i, W.val i ∈ univ.image J.val},
      a (orderedTupleReindex σ I) W.val) = _
    exact ((orderedTupleImageFiberEquiv J).sum_comp
      (fun W => a (orderedTupleReindex σ I) W.val)).symm
  rw [hequiv]
  have hsum (σ : Equiv.Perm (Fin t)) :
      (∑ τ : Equiv.Perm (Fin t), a (orderedTupleReindex σ I) (orderedTupleReindex τ J)) =
        ∑ τ : Equiv.Perm (Fin t), a I (orderedTupleReindex τ J) := by
    rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun τ =>
      a (orderedTupleReindex σ I) (orderedTupleReindex τ J))]
    apply sum_congr rfl
    intro τ hτ
    have heq : orderedTupleReindex (τ * σ) J=
        orderedTupleReindex σ (orderedTupleReindex τ J) := by
      apply Subtype.ext
      funext i
      rfl
    change a (orderedTupleReindex σ I) (orderedTupleReindex (τ * σ) J) =
      a I (orderedTupleReindex τ J)
    rw [heq]
    exact ha σ I (orderedTupleReindex τ J)
  simp_rw [hsum]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]

/-- For a normalized array `a` of degree `s + t`, the part of the pairing of `a` with the monomial
at `(R ∘ I, V ∘ J)` coming from index pairs `(U, W)` whose support meets the monomial's support in
exactly the support of `(R, V)` equals `(s+t)! · ((n-s) - 2t)!` times the sum over `σ ∈ S_t` of
`coefficientRestriction a R V I (J ∘ σ)`. -/
theorem normalized_monomial_intersection_prefix {s t n : ℕ}
    (a : CoefficientArray (s + t) n) (ha : IsNormalizedArray (s + t) a)
    (R V : OrderedTuple s n) (I J : OrderedTuple t (n - s)) :
    (∑ U : OrderedTuple (s + t) n, ∑ W : OrderedTuple (s + t) n,
      a U W *
        (if orderedTuplePairSupport (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) ∩
            orderedTuplePairSupport U W = orderedTuplePairSupport R V then
          ∑ π : Equiv.Perm (Fin n),
            permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
              permMonomial U W π else 0)) =
      (Nat.factorial (s + t) : ℝ) * (Nat.factorial ((n - s) - (t + t)) : ℝ) *
        ∑ σ : Equiv.Perm (Fin t),
          coefficientRestriction a R V I (orderedTupleReindex σ J) := by
  classical
  let G : CoefficientArray (s + t) n := fun U W =>
    a U W *
      (if orderedTuplePairSupport (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) ∩
          orderedTuplePairSupport U W = orderedTuplePairSupport R V then
        ∑ π : Equiv.Perm (Fin n),
          permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
            permMonomial U W π else 0)
  have hsym := isCoordinateSymmetric_of_isNormalizedArray a ha
  have hG : IsCoordinateSymmetric G := by
    intro σ U W
    dsimp only [G]
    rw [hsym σ U W, orderedTuplePairSupport_reindex, permMonomial_reindex σ U W]
  have hin (U W : OrderedTuple (s + t) n) :
      G U W = (if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G U W else 0) := by
    by_cases h : orderedTuplePairSupport (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) ∩
        orderedTuplePairSupport U W = orderedTuplePairSupport R V
    · have hsub : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W := by
        rw [← h]
        exact inter_subset_right
      rw [ite_eq_left hsub]
    · simp only [G, ite_eq_right h, mul_zero, ite_self]
  have hcut :
      (∑ U : OrderedTuple (s + t) n, ∑ W : OrderedTuple (s + t) n, G U W) =
        ((s + t).descFactorial s : ℝ) *
          ∑ U : OrderedTuple t (n - s), ∑ W : OrderedTuple t (n - s),
            G (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) := by
    calc
      _ = ∑ U : OrderedTuple (s + t) n, ∑ W : OrderedTuple (s + t) n,
          if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G U W else 0 := by
        apply sum_congr rfl
        intro U hU
        exact sum_congr rfl (fun W hW => hin U W)
      _ = _ := sum_pairSupport_subset_eq_descFactorial_restriction G hG R V
  change (∑ U : OrderedTuple (s + t) n, ∑ W : OrderedTuple (s + t) n, G U W)=_
  rw [hcut]
  dsimp only [G]
  simp_rw [sum_permMonomial_inter_prefix]
  let b := coefficientRestriction a R V
  have hsub :
      (∑ U : OrderedTuple t (n - s), ∑ W : OrderedTuple t (n - s), b U W *
        (if ∀ i, U.val i∉univ.image I.val then
          ∑ ρ : Equiv.Perm (Fin (n - s)), permMonomial I J ρ * permMonomial U W ρ else 0)) =
        ∑ U : {U : OrderedTuple t (n - s) // ∀ i, U.val i∉univ.image I.val},
          ∑ W : OrderedTuple t (n - s), b U.val W *
            ∑ ρ : Equiv.Perm (Fin (n - s)), permMonomial I J ρ * permMonomial U.val W ρ := by
    have hs :
        (∑ U ∈ univ.filter (fun U : OrderedTuple t (n - s) => ∀ i, U.val i∉univ.image I.val),
          ∑ W : OrderedTuple t (n - s), b U W *
            ∑ ρ : Equiv.Perm (Fin (n - s)), permMonomial I J ρ * permMonomial U W ρ) =
          ∑ U : {U : OrderedTuple t (n - s) // ∀ i, U.val i∉univ.image I.val},
            ∑ W : OrderedTuple t (n - s), b U.val W *
              ∑ ρ : Equiv.Perm (Fin (n - s)), permMonomial I J ρ * permMonomial U.val W ρ :=
      sum_subtype
        (p := fun U : OrderedTuple t (n - s) => ∀ i, U.val i∉univ.image I.val)
        (univ.filter (fun U : OrderedTuple t (n - s) => ∀ i, U.val i∉univ.image I.val))
        (by intro U; simp) _
    rw [← hs, sum_filter]
    apply sum_congr rfl
    intro U hU
    by_cases h : ∀ i, U.val i∉univ.image I.val
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, mul_zero, sum_const_zero]
  change ((s + t).descFactorial s : ℝ) *
    (∑ U : OrderedTuple t (n - s), ∑ W : OrderedTuple t (n - s), b U W *
      (if ∀ i, U.val i∉univ.image I.val then
        ∑ ρ : Equiv.Perm (Fin (n - s)), permMonomial I J ρ * permMonomial U W ρ else 0)) = _
  rw [hsub]
  have htarget :
      (∑ U : {U : OrderedTuple t (n - s) // ∀ i, U.val i∉univ.image I.val},
        ∑ W : OrderedTuple t (n - s), b U.val W *
          ∑ ρ : Equiv.Perm (Fin (n - s)), permMonomial I J ρ * permMonomial U.val W ρ) =
      (Nat.factorial ((n - s) - (t + t)) : ℝ) *
        ∑ U : {U : OrderedTuple t (n - s) // ∀ i, U.val i∉univ.image I.val},
          ∑ W : {W : OrderedTuple t (n - s) // ∀ i, W.val i∉univ.image J.val}, b U.val W.val := by
    rw [mul_sum]
    apply sum_congr rfl
    intro U hU
    exact sum_disjoint_target_gram b I J U.val U.property
  rw [htarget, normalized_outside_pair_sum_eq_inside b
    (isNormalizedArray_coefficientRestriction a ha R V)
    (fun x => x ∈ univ.image I.val) (fun x => x ∈ univ.image J.val)]
  rw [sum_orderedTuple_image_fibers b
    (isCoordinateSymmetric_of_isNormalizedArray b (isNormalizedArray_coefficientRestriction a ha R V)) I J]
  have hfac : (Nat.factorial t : ℝ) * ((s + t).descFactorial s : ℝ) =
      (Nat.factorial (s + t) : ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      Nat.factorial_mul_descFactorial (Nat.le_add_right s t))
  change ((s + t).descFactorial s : ℝ) *
    ((Nat.factorial ((n - s) - (t + t)) : ℝ) *
      ((Nat.factorial t : ℝ)*∑ σ : Equiv.Perm (Fin t), b I (orderedTupleReindex σ J))) =
    (Nat.factorial (s + t) : ℝ) * (Nat.factorial ((n - s) - (t + t)) : ℝ) *
      ∑ σ : Equiv.Perm (Fin t), b I (orderedTupleReindex σ J)
  rw [← hfac]
  ring

end

end Slice.SymmetricGroup
