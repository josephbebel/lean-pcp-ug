import Slice.SymmetricGroup.Gram.Frame
import Slice.SymmetricGroup.ConditionalDecomposition
import Slice.SymmetricGroup.OrthogonalLayers

/-!
# Top components of singleton restrictions

Fix one source/target pair `(R, V)` and restrict a function on `S_n` to the permutations sending
`R` to `V`, viewed as a function on `S_{n-1}` through `prefixExtendPermutation`. When
`4(k+1) ≤ n - 1`, the restriction of a normalized degree-`(k+1)` layer is a normalized
degree-`(k+1)` representation plus a function of degree at most `k`, and the top part has mean
square at most four times that of the original layer (`exists_singleton_restriction_top_le`);
the same holds for any function of degree at most `k+1` (`exists_singleton_layered_top_le`).
The file also shows that a restricted degree-`d` layer is orthogonal to every function of degree
below `d - s` (`normalized_restriction_pairing_eq_zero`), so that a singleton restriction of a
layer has only its own degree and the next lower one
(`exists_singleton_restriction_adjacent_layers`). These results only control the top component;
they do not bound the whole restricted function.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- Avoiding the fixed prefix preserves simultaneous coordinate symmetry. -/
theorem isCoordinateSymmetric_coefficientAvoidance {s d n : ℕ}
    (a : CoefficientArray d n) (ha : IsCoordinateSymmetric a)
    (R V : OrderedTuple s n) : IsCoordinateSymmetric (coefficientAvoidance a R V) := by
  intro σ I J
  have hmap (P : OrderedTuple s n) (U : OrderedTuple d (n - s)) :
      (coefficientRestrictionTailEquiv P (orderedTupleReindex σ U)).val =
        orderedTupleReindex σ (coefficientRestrictionTailEquiv P U).val := by
    apply Subtype.ext
    funext i
    rfl
  change a (coefficientRestrictionTailEquiv R (orderedTupleReindex σ I)).val
    (coefficientRestrictionTailEquiv V (orderedTupleReindex σ J)).val =
      a (coefficientRestrictionTailEquiv R I).val (coefficientRestrictionTailEquiv V J).val
  rw [hmap, hmap]
  exact ha σ _ _

/-- The squared mass of the avoiding coefficients `coefficientAvoidance a R V` is at most that of
`a`, since the complement chart embeds the avoiding index pairs injectively into the original
ones. -/
theorem coefficientAvoidance_mass_le {s d n : ℕ}
    (a : CoefficientArray d n) (R V : OrderedTuple s n) :
    (∑ I : OrderedTuple d (n - s), ∑ J : OrderedTuple d (n - s),
      coefficientAvoidance a R V I J ^ 2) ≤
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T ^ 2 := by
  classical
  let X := OrderedTuple d (n - s) × OrderedTuple d (n - s)
  let Y := OrderedTuple d n × OrderedTuple d n
  let f : X → Y := fun IJ =>
    ((coefficientRestrictionTailEquiv R IJ.1).val, (coefficientRestrictionTailEquiv V IJ.2).val)
  have hinj : Function.Injective f := by
    intro IJ KL h
    apply Prod.ext
    · apply (coefficientRestrictionTailEquiv R).injective
      apply Subtype.ext
      exact congrArg Prod.fst h
    · apply (coefficientRestrictionTailEquiv V).injective
      apply Subtype.ext
      exact congrArg Prod.snd h
  have hsum : (∑ x : X, (a (f x).1 (f x).2) ^ 2) =
      ∑ y ∈ (univ : Finset X).image f, (a y.1 y.2) ^ 2 := by
    rw [sum_image]
    intro x hx y hy hxy
    exact hinj hxy
  have hbound :
      (∑ x : X, (a (f x).1 (f x).2) ^ 2) ≤ ∑ y : Y, (a y.1 y.2) ^ 2 := by
    rw [hsum]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro y hy hnot
    exact sq_nonneg _
  simpa only [X, Y, f, coefficientAvoidance, Fintype.sum_prod_type] using hbound

/-- If `4(k+1) ≤ n - 1`, the restriction of a normalized degree-`(k+1)` layer `a` to the
permutations sending the singleton `R` to `V` equals `coefficientRepresentation b + G` on
`S_{n-1}`, with `b` normalized of degree `k+1`, `G` of degree at most `k`, and the mean square of
`coefficientRepresentation b` at most four times the mean square of the original layer. -/
theorem exists_singleton_restriction_top_le {k n : ℕ} (hn : 4 * (1 + k) ≤ n - 1)
    (a : CoefficientArray (1 + k) n) (ha : IsNormalizedArray (1 + k) a)
    (R V : OrderedTuple 1 n) :
    ∃ (b : CoefficientArray (1 + k) (n - 1)) (G : Equiv.Perm (Fin (n - 1)) → ℝ),
      IsNormalizedArray (1 + k) b ∧ G ∈ permDegreeLE (n - 1) k ∧
        (∀ ρ, coefficientRepresentation a (prefixExtendPermutation R V ρ)=
          coefficientRepresentation b ρ + G ρ) ∧
        (∑ ρ : Equiv.Perm (Fin (n - 1)), coefficientRepresentation b ρ ^ 2) /
            (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) ≤
          4 * ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  have hsym := isCoordinateSymmetric_of_isNormalizedArray a ha
  have htop :
      ∀ A : CoefficientArray (1 + k) (n - 1), IsCoordinateSymmetric A →
        ∃ (b : CoefficientArray (1 + k) (n - 1)) (G : Equiv.Perm (Fin (n - 1)) → ℝ),
          IsNormalizedArray (1 + k) b ∧ G ∈ permDegreeLE (n - 1) k ∧
            coefficientRepresentation A = coefficientRepresentation b + G ∧
            (∑ ρ : Equiv.Perm (Fin (n - 1)), coefficientRepresentation b ρ ^ 2) ≤
              2 * (Nat.factorial (1 + k) : ℝ) * (Nat.factorial (n - 1 - (1 + k)) : ℝ) *
                ∑ I : OrderedTuple (1 + k) (n - 1), ∑ J : OrderedTuple (1 + k) (n - 1), A I J ^ 2 := by
    rw [Nat.add_comm 1 k]
    intro A hA
    exact exists_normalized_top_component_le
      (by simpa only [Nat.add_comm 1 k] using hn) A hA
  obtain ⟨b, G0, hb, hG0, hrep, hbudget⟩ := htop (coefficientAvoidance a R V)
    (isCoordinateSymmetric_coefficientAvoidance a hsym R V)
  let H : Equiv.Perm (Fin (n - 1)) → ℝ :=
    ((1 + k : ℕ) : ℝ) • coefficientRepresentation (coefficientRestriction a R V)
  have hH : H ∈ permDegreeLE (n - 1) k :=
    (permDegreeLE (n - 1) k).smul_mem _ (coefficientRepresentation_mem_permDegreeLE _)
  refine ⟨b, G0 + H, hb, (permDegreeLE (n - 1) k).add_mem hG0 hH, ?_, ?_⟩
  · intro ρ
    rw [coefficientRepresentation_singleton_restriction a hsym R V ρ]
    have hp := congrFun hrep ρ
    simp only [Pi.add_apply] at hp
    rw [hp]
    simp only [Pi.add_apply, H, Pi.smul_apply, smul_eq_mul]
    ring
  · let Nb : ℝ := ∑ ρ : Equiv.Perm (Fin (n - 1)), coefficientRepresentation b ρ ^ 2
    let Na : ℝ := ∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2
    let M : ℝ := ∑ S : OrderedTuple (1 + k) n, ∑ T : OrderedTuple (1 + k) n, a S T ^ 2
    have hraw : Nb ≤ 2 * (Nat.factorial (1 + k) : ℝ)*
        (Nat.factorial (n - 1 - (1 + k)) : ℝ) * M := by
      exact hbudget.trans (mul_le_mul_of_nonneg_left (coefficientAvoidance_mass_le a R V) (by positivity))
    have hlow : (Nat.factorial (1 + k) : ℝ)*
        (Nat.factorial (n - (1 + k)) : ℝ) * M ≤ Na := coefficient_gram_lower_bound a ha
    have hdim : n - (1 + k) = (n - 1 - (1 + k)) + 1 := by omega
    have hfac : (Nat.factorial (n - (1 + k)) : ℝ)=
        ((n - (1 + k) : ℕ) : ℝ) * (Nat.factorial (n - 1 - (1 + k)) : ℝ) := by
      exact_mod_cast (by rw [hdim, Nat.factorial_succ] :
        Nat.factorial (n - (1 + k)) = (n - (1 + k)) * Nat.factorial (n - 1 - (1 + k)))
    have hD : ((n - (1 + k) : ℕ) : ℝ) * Nb ≤ 2 * Na := by
      calc
        _ ≤ ((n - (1 + k) : ℕ) : ℝ)*
            (2 * (Nat.factorial (1 + k) : ℝ) * (Nat.factorial (n - 1 - (1 + k)) : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hraw (by positivity)
        _ = 2 * ((Nat.factorial (1 + k) : ℝ) * (Nat.factorial (n - (1 + k)) : ℝ) * M) := by
          rw [hfac]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by norm_num)
    have hnum : (n : ℝ) ≤ 2 * ((n - (1 + k) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - (1 + k)))
    have hNb : 0 ≤ Nb := by dsimp [Nb]; positivity
    have hN : (n : ℝ) * Nb ≤ 4 * Na := by
      calc
        _ ≤ (2 * ((n - (1 + k) : ℕ) : ℝ)) * Nb := mul_le_mul_of_nonneg_right hnum hNb
        _ = 2 * (((n - (1 + k) : ℕ) : ℝ) * Nb) := by ring
        _ ≤ 2 * (2 * Na) := mul_le_mul_of_nonneg_left hD (by norm_num)
        _ = _ := by ring
    have hnfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      have heq : n = (n - 1) + 1 := by omega
      exact_mod_cast (by conv_lhs => rw [heq, Nat.factorial_succ]; rw [← heq] :
        n.factorial = n * (n - 1).factorial)
    have hnpos : (0 : ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have hmpos : (0 : ℝ)<(n - 1).factorial := by positivity
    change Nb/(Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) ≤
      4 * (Na/(Fintype.card (Equiv.Perm (Fin n)) : ℝ))
    simp only [Fintype.card_perm, Fintype.card_fin]
    rw [hnfac, ← mul_div_assoc]
    apply (div_le_div_iff₀ hmpos (mul_pos hnpos hmpos)).mpr
    calc
      _ = ((n : ℝ) * Nb) * ((n - 1).factorial : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN hmpos.le

/-- The analogue of `exists_singleton_restriction_top_le` for an arbitrary `F` of degree at most
`k+1`: its singleton restriction is a normalized degree-`(k+1)` representation plus a function of
degree at most `k`, and the top part has mean square at most `4·E[F²]`. The top part comes from
the top layer of the layered normalized representation of `F`, whose mean square is at most
`E[F²]` by orthogonality of the layers; the lower layers restrict into the degree-`k` part. -/
theorem exists_singleton_layered_top_le {k n : ℕ} (hn : 4 * (1 + k) ≤ n - 1)
    (F : Equiv.Perm (Fin n) → ℝ) (hF : F ∈ permDegreeLE n (1 + k))
    (R V : OrderedTuple 1 n) :
    ∃ (b : CoefficientArray (1 + k) (n - 1)) (G : Equiv.Perm (Fin (n - 1)) → ℝ),
      IsNormalizedArray (1 + k) b ∧ G ∈ permDegreeLE (n - 1) k ∧
        (∀ ρ, F (prefixExtendPermutation R V ρ) = coefficientRepresentation b ρ + G ρ) ∧
        (∑ ρ : Equiv.Perm (Fin (n - 1)), coefficientRepresentation b ρ ^ 2) /
            (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) ≤
          4 * ((∑ π : Equiv.Perm (Fin n), F π ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  obtain ⟨a, hrep⟩ := exists_isLayeredNormalizedRepresentation (1 + k) F hF
  obtain ⟨b, G0, hb, hG0, hpoint, hbudget⟩ :=
    exists_singleton_restriction_top_le hn (a (1 + k)) (hrep.1 (1 + k)) R V
  let A (m : ℕ) : Equiv.Perm (Fin (n - 1)) → ℝ :=
    coefficientRepresentation (coefficientAvoidance (a m) R V)
  let C (m : ℕ) : Equiv.Perm (Fin (n - 1)) → ℝ :=
    ((1 + m : ℕ) : ℝ) • coefficientRepresentation (coefficientRestriction (a (1 + m)) R V)
  let L : Equiv.Perm (Fin (n - 1)) → ℝ :=
    (∑ m ∈ range (1 + k), A m) + (∑ m ∈ range k, C m)
  have hmono {m : ℕ} (hm : m ≤ k) : permDegreeLE (n - 1) m ≤ permDegreeLE (n - 1) k := by
    apply Submodule.span_mono
    rintro G ⟨j, hj, S, T, rfl⟩
    exact ⟨j, hj.trans hm, S, T, rfl⟩
  have hA (m : ℕ) (hm : m ∈ range (1 + k)) : A m ∈ permDegreeLE (n - 1) k :=
    hmono (by have h := mem_range.mp hm; omega) (coefficientRepresentation_mem_permDegreeLE _)
  have hC (m : ℕ) (hm : m ∈ range k) : C m ∈ permDegreeLE (n - 1) k :=
    (permDegreeLE (n - 1) k).smul_mem _ (hmono (by have h := mem_range.mp hm; omega)
      (coefficientRepresentation_mem_permDegreeLE _))
  have hL : L ∈ permDegreeLE (n - 1) k :=
    (permDegreeLE (n - 1) k).add_mem
      ((permDegreeLE (n - 1) k).sum_mem hA) ((permDegreeLE (n - 1) k).sum_mem hC)
  refine ⟨b, G0 + L, hb, (permDegreeLE (n - 1) k).add_mem hG0 hL, ?_, ?_⟩
  · intro ρ
    have hfull := layered_singleton_restriction_eq F a hrep R V ρ
    change F (prefixExtendPermutation R V ρ) =
      (∑ m ∈ range ((1 + k) + 1), A m ρ) + (∑ m ∈ range (1 + k), C m ρ) at hfull
    have hsumA : (∑ m ∈ range ((1 + k) + 1), A m ρ)=
        (∑ m ∈ range (1 + k), A m ρ) + A (1 + k) ρ := sum_range_succ _ _
    have hsumC : (∑ m ∈ range (1 + k), C m ρ)=
        (∑ m ∈ range k, C m ρ) + C k ρ := by
      rw [Nat.add_comm 1 k]
      exact sum_range_succ _ _
    rw [hsumA, hsumC] at hfull
    have hhom := coefficientRepresentation_singleton_restriction (a (1 + k))
      (isCoordinateSymmetric_of_isNormalizedArray _ (hrep.1 (1 + k))) R V ρ
    change coefficientRepresentation (a (1 + k)) (prefixExtendPermutation R V ρ)=
      A (1 + k) ρ + C k ρ at hhom
    have htop := hpoint ρ
    rw [hhom] at htop
    change F (prefixExtendPermutation R V ρ) = coefficientRepresentation b ρ+
      (G0 ρ + ((∑ m ∈ range (1 + k), A m) + (∑ m ∈ range k, C m)) ρ)
    simp only [Pi.add_apply, Finset.sum_apply]
    linarith only [hfull, htop]
  · have hnorm := layer_secondMoment_le (le_refl (1 + k)) F a hrep
    have hmean := div_le_div_of_nonneg_right hnorm
      (by positivity : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)))
    exact hbudget.trans (mul_le_mul_of_nonneg_left hmean (by norm_num))

/-- Summing a monomial `permMonomial I J` on `S_{n-s}` against the restriction of `F` to the
fiber of permutations sending `R` to `V` equals summing the extended monomial against `F` over
all of `S_n`. -/
theorem sum_prefix_extension_monomial_mul {s t n : ℕ}
    (R V : OrderedTuple s n) (I J : OrderedTuple t (n - s))
    (F : Equiv.Perm (Fin n) → ℝ) :
    (∑ ρ : Equiv.Perm (Fin (n - s)),
      permMonomial I J ρ * F (prefixExtendPermutation R V ρ)) =
      ∑ π : Equiv.Perm (Fin n),
        permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π * F π := by
  classical
  have hfull :
      (∑ π : permConstraintFiber R V,
        permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π.val *
          F π.val) =
        ∑ π : Equiv.Perm (Fin n),
          permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
            F π := by
    apply Fintype.sum_of_injective (fun π => π.val) Subtype.val_injective
    · intro π hπ
      have hprefix : ¬(∀ i, π (R.val i) = V.val i) := by
        intro h
        exact hπ ⟨⟨π, h⟩, rfl⟩
      have hnot : ¬(∀ r, π ((coefficientRestrictionTuple R I).val r) =
          (coefficientRestrictionTuple V J).val r) := by
        intro h
        apply hprefix
        intro i
        simpa only [coefficientRestrictionTuple, orderedTupleAppend, Fin.append_left] using
          h (Fin.castAdd t i)
      simp only [permMonomial, ite_eq_right hnot, zero_mul]
    · intro π
      rfl
  rw [← hfull, sum_prefixPermutationEquiv R V (fun π =>
    permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π * F π)]
  simp only [permMonomial_prefix_complement]

/-- If `s + k < d`, the restriction of a normalized degree-`d` layer to a prefix pair `(R, V)` of
length `s` is orthogonal to every function of degree at most `k` on `S_{n-s}`. -/
theorem normalized_restriction_pairing_eq_zero {s k d n : ℕ} (hkd : s + k < d)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a)
    (R V : OrderedTuple s n) (G : Equiv.Perm (Fin (n - s)) → ℝ)
    (hG : G ∈ permDegreeLE (n - s) k) :
    (∑ ρ : Equiv.Perm (Fin (n - s)),
      G ρ * coefficientRepresentation a (prefixExtendPermutation R V ρ)) = 0 := by
  classical
  let L : (Equiv.Perm (Fin (n - s)) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun G => ∑ ρ : Equiv.Perm (Fin (n - s)),
        G ρ * coefficientRepresentation a (prefixExtendPermutation R V ρ)
      map_add' := by intro G H; simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro c G
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum] }
  have hspan : permDegreeLE (n - s) k ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro G ⟨j, hjk, I, J, rfl⟩
    change (∑ ρ : Equiv.Perm (Fin (n - s)),
      permMonomial I J ρ * coefficientRepresentation a (prefixExtendPermutation R V ρ)) = 0
    rw [sum_prefix_extension_monomial_mul R V I J]
    exact normalized_representation_orthogonal_lower (by omega : s + j < d) a ha
      (permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J))
      (Submodule.subset_span ⟨s + j, le_rfl, _, _, rfl⟩)
  exact hspan hG

/-- If `4(k+1) ≤ n - 1`, the singleton restriction of a normalized degree-`(k+1)` layer is the sum
of a normalized degree-`(k+1)` representation `b` and a normalized degree-`k` representation `c`,
with the mean square of `coefficientRepresentation b` at most four times that of the original
layer. -/
theorem exists_singleton_restriction_adjacent_layers {k n : ℕ}
    (hn : 4 * (1 + k) ≤ n - 1)
    (a : CoefficientArray (1 + k) n) (ha : IsNormalizedArray (1 + k) a)
    (R V : OrderedTuple 1 n) :
    ∃ (b : CoefficientArray (1 + k) (n - 1)) (c : CoefficientArray k (n - 1)),
      IsNormalizedArray (1 + k) b ∧ IsNormalizedArray k c ∧
        (∀ ρ, coefficientRepresentation a (prefixExtendPermutation R V ρ) =
          coefficientRepresentation b ρ + coefficientRepresentation c ρ) ∧
        (∑ ρ : Equiv.Perm (Fin (n - 1)), coefficientRepresentation b ρ ^ 2) /
            (Fintype.card (Equiv.Perm (Fin (n - 1))) : ℝ) ≤
          4 * ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  obtain ⟨b, G, hb, hG, hpoint, hbudget⟩ :=
    exists_singleton_restriction_top_le hn a ha R V
  cases k with
  | zero =>
    obtain ⟨c, hc⟩ := exists_isLayeredNormalizedRepresentation 0 G hG
    have hconst (ρ : Equiv.Perm (Fin (n - 1))) :
        G ρ = coefficientRepresentation (c 0) ρ := by
      have h := congrFun hc.2 ρ
      simpa only [Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using h
    refine ⟨b, c 0, hb, hc.1 0, ?_, hbudget⟩
    intro ρ
    rw [hpoint ρ, hconst ρ]
  | succ k =>
    obtain ⟨c, H, hc, hcan, hH, hGH⟩ := normalized_rep_exists G hG
    have hres := normalized_restriction_pairing_eq_zero
      (by omega : 1 + k < 1 + (k + 1)) a ha R V H hH
    have htop := normalized_representation_orthogonal_lower
      (by omega : k < 1 + (k + 1)) b hb H hH
    have hlow := normalized_representation_orthogonal_lower
      (by omega : k < k + 1) c hc H hH
    have hsplit (ρ : Equiv.Perm (Fin (n - 1))) :
        coefficientRepresentation a (prefixExtendPermutation R V ρ) =
          coefficientRepresentation b ρ + coefficientRepresentation c ρ + H ρ := by
      rw [hpoint ρ]
      have h := congrFun hGH ρ
      simp only [Pi.add_apply] at h
      rw [h]
      ring
    have hnorm : (∑ ρ : Equiv.Perm (Fin (n - 1)), H ρ ^ 2) = 0 := by
      have hsum :
          (∑ ρ : Equiv.Perm (Fin (n - 1)),
            H ρ * coefficientRepresentation a (prefixExtendPermutation R V ρ)) =
            (∑ ρ : Equiv.Perm (Fin (n - 1)), H ρ * coefficientRepresentation b ρ) +
            (∑ ρ : Equiv.Perm (Fin (n - 1)), H ρ * coefficientRepresentation c ρ) +
            (∑ ρ : Equiv.Perm (Fin (n - 1)), H ρ ^ 2) := by
        simp_rw [hsplit, mul_add]
        simp only [sum_add_distrib, pow_two]
      linarith only [hsum, hres, htop, hlow]
    have hzero (ρ : Equiv.Perm (Fin (n - 1))) : H ρ = 0 := by
      have hle : H ρ ^ 2 ≤ ∑ τ : Equiv.Perm (Fin (n - 1)), H τ ^ 2 :=
        single_le_sum (fun τ _ => sq_nonneg (H τ)) (mem_univ ρ)
      rw [hnorm] at hle
      nlinarith [sq_nonneg (H ρ)]
    refine ⟨b, c, hb, hc, ?_, hbudget⟩
    intro ρ
    rw [hsplit ρ, hzero ρ, add_zero]

end

end Slice.SymmetricGroup
