import Slice.SymmetricGroup.Gram.Inverse
import Slice.SymmetricGroup.AnalyticContraction
/-!
# Analytic influences of a layer from conditional second moments

For a normalized layer `a` of degree `k` with representation `f = coefficientRepresentation a`,
let `Y = permConditionalMeanArray k n f` be its array of conditional means. Each coefficient
satisfies `(k!)² a(S, T)² ≤ 4 ∑_σ Y(S, σ T)² / n^{|supp σ|}`, the sum over coordinate
permutations `σ ∈ S_k`. Restricting to tuples that start with a prefix pair `R, V` of size `s`,
the term for `σ` is bounded by the same sum with the target unpermuted, over the shorter prefix
of the `u ≥ s - |supp σ|` coordinates of `R, V` that `σ` fixes (`exists_fixed_prefix_embedding`,
`sum_reindexed_prefix_sq_le`, `exists_retained_prefix_sq_le`); the lost prefix pairs are paid for by
the weight `n^{-|supp σ|}`. On the other hand, the mass of `Y` at a prefix of size `s` is at most
`2 k! n^(k-s) permCondSq f R V` (`normalized_conditional_mean_prefix_energy_le`). Together these
bound the analytic influence of `a` at `R, V` by `8 k!` times a sum of conditional second moments
of `f` at shorter prefixes (`exists_coefficient_prefix_energy_le`).
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section

theorem sum_reindexed_prefix_sq_le {u s k n : ℕ} (hus : u ≤ s) (hsk : s ≤ k)
    (Y : CoefficientArray k n) (hY : IsCoordinateSymmetric Y)
    (R V : OrderedTuple s n) (σ : Equiv.Perm (Fin k)) (e : Fin u ↪ Fin s)
    (hfix : ∀ i, σ (Fin.castLE hsk (e i)) = Fin.castLE hsk (e i)) :
    let RP : OrderedTuple u n := ⟨R.val ∘ e, R.property.comp e.injective⟩
    let VP : OrderedTuple u n := ⟨V.val ∘ e, V.property.comp e.injective⟩
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
      if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V
      then Y S (orderedTupleReindex σ T)^2 else 0) ≤
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePrefixPart (hus.trans hsk) S = RP ∧
          orderedTuplePrefixPart (hus.trans hsk) T = VP
        then Y S T^2 else 0 := by
  classical
  let RP : OrderedTuple u n := ⟨R.val ∘ e, R.property.comp e.injective⟩
  let VP : OrderedTuple u n := ⟨V.val ∘ e, V.property.comp e.injective⟩
  let ep : Fin u ↪ Fin k :=
    ⟨fun i => Fin.castLE hsk (e i), (Fin.castLE_injective hsk).comp e.injective⟩
  let δ := orderedTupleEmbeddingExtendPerm (hus.trans hsk) ep
  have hδ (i : Fin u) : δ (Fin.castLE (hus.trans hsk) i) = Fin.castLE hsk (e i) := by
    have hx : finCongr (Nat.add_sub_of_le (hus.trans hsk)) (Fin.castAdd (k-u) i) =
        Fin.castLE (hus.trans hsk) i := by apply Fin.ext; rfl
    have h := orderedTupleEmbeddingExtendPerm_apply (hus.trans hsk) ep (Fin.castAdd (k-u) i)
    rw [hx, Fin.append_left] at h
    exact h
  let E : (OrderedTuple k n × OrderedTuple k n) ≃ (OrderedTuple k n × OrderedTuple k n) :=
    (orderedTupleReindexEquiv δ).prodCongr (orderedTupleReindexEquiv (σ*δ))
  let G : OrderedTuple k n × OrderedTuple k n → ℝ := fun ST =>
    if orderedTuplePrefixPart (hus.trans hsk) ST.1 = RP ∧
      orderedTuplePrefixPart (hus.trans hsk) ST.2 = VP then Y ST.1 ST.2^2 else 0
  have hpoint (ST : OrderedTuple k n × OrderedTuple k n) :
      (if orderedTuplePrefixPart hsk ST.1 = R ∧ orderedTuplePrefixPart hsk ST.2 = V
        then Y ST.1 (orderedTupleReindex σ ST.2)^2 else 0) ≤ G (E ST) := by
    by_cases h : orderedTuplePrefixPart hsk ST.1 = R ∧ orderedTuplePrefixPart hsk ST.2 = V
    · have hp : orderedTuplePrefixPart (hus.trans hsk) (E ST).1 = RP := by
        apply Subtype.ext
        funext i
        change ST.1.val (δ (Fin.castLE (hus.trans hsk) i)) = R.val (e i)
        rw [hδ]
        exact congrArg (fun A : OrderedTuple s n => A.val (e i)) h.1
      have hq : orderedTuplePrefixPart (hus.trans hsk) (E ST).2 = VP := by
        apply Subtype.ext
        funext i
        change ST.2.val (σ (δ (Fin.castLE (hus.trans hsk) i))) = V.val (e i)
        rw [hδ, hfix]
        exact congrArg (fun A : OrderedTuple s n => A.val (e i)) h.2
      have hv : Y (E ST).1 (E ST).2 = Y ST.1 (orderedTupleReindex σ ST.2) :=
        hY δ ST.1 (orderedTupleReindex σ ST.2)
      rw [ite_eq_left h]
      dsimp only [G]
      rw [ite_eq_left (And.intro hp hq), hv]
    · rw [ite_eq_right h]
      dsimp only [G]
      split_ifs <;> positivity
  calc
    _ = ∑ ST : OrderedTuple k n × OrderedTuple k n,
        if orderedTuplePrefixPart hsk ST.1 = R ∧ orderedTuplePrefixPart hsk ST.2 = V
        then Y ST.1 (orderedTupleReindex σ ST.2)^2 else 0 := by
      rw [Fintype.sum_prod_type]
    _ ≤ ∑ ST : OrderedTuple k n × OrderedTuple k n, G (E ST) := sum_le_sum (fun ST hST => hpoint ST)
    _ = ∑ ST : OrderedTuple k n × OrderedTuple k n, G ST := Equiv.sum_comp E G
    _ = _ := by rw [Fintype.sum_prod_type]

/-- For `σ ∈ S_k` and `s ≤ k`, there is an embedding `e : Fin u ↪ Fin s` onto coordinates of the
first `s` that `σ` fixes, with `s ≤ u + |supp σ|`. -/
theorem exists_fixed_prefix_embedding {s k : ℕ} (hsk : s ≤ k) (σ : Equiv.Perm (Fin k)) :
    ∃ u : ℕ, ∃ _ : u ≤ s, ∃ e : Fin u ↪ Fin s,
      s ≤ u+σ.support.card ∧ ∀ i, σ (Fin.castLE hsk (e i)) = Fin.castLE hsk (e i) := by
  classical
  let P : Finset (Fin s) := univ.filter (fun i => σ (Fin.castLE hsk i) = Fin.castLE hsk i)
  let C : Finset (Fin s) := univ.filter (fun i => σ (Fin.castLE hsk i) ≠ Fin.castLE hsk i)
  let u := P.card
  have hus : u ≤ s := by exact (card_le_univ P).trans_eq (Fintype.card_fin s)
  let e : Fin u ↪ Fin s := (P.orderEmbOfFin rfl).toEmbedding
  have hfix (i : Fin u) : σ (Fin.castLE hsk (e i)) = Fin.castLE hsk (e i) :=
    (mem_filter.mp (P.orderEmbOfFin_mem rfl i)).2
  have hcount : P.card+C.card = s := by
    simpa only [P, C, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin s)))
        (fun i => σ (Fin.castLE hsk i) = Fin.castLE hsk i)
  have hsub : C.image (Fin.castLE hsk) ⊆ σ.support := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact Equiv.Perm.mem_support.mpr (mem_filter.mp hi).2
  have hc : C.card ≤ σ.support.card := by
    have h := card_le_card hsub
    rwa [card_image_of_injective _ (Fin.castLE_injective hsk)] at h
  refine ⟨u, hus, e, ?_, hfix⟩
  calc
    s = P.card+C.card := hcount.symm
    _ ≤ P.card+σ.support.card := Nat.add_le_add_left hc _

/-- For coordinate-symmetric `Y` and `σ ∈ S_k`, the mass `∑ Y(S, σ T)²` over tuples beginning with
`R, V` is at most the mass `∑ Y(S, T)²` over tuples beginning with some prefix pair `RP, VP` of size
`u`, where `s ≤ u + |supp σ|`. The proof takes `RP, VP` to be the restrictions of `R, V` to the
coordinates fixed by `σ`. -/
theorem exists_retained_prefix_sq_le {s k n : ℕ} (hsk : s ≤ k)
    (Y : CoefficientArray k n) (hY : IsCoordinateSymmetric Y)
    (R V : OrderedTuple s n) (σ : Equiv.Perm (Fin k)) :
    ∃ u : ℕ, ∃ hus : u ≤ s, ∃ RP VP : OrderedTuple u n,
      s ≤ u+σ.support.card ∧
      (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V
        then Y S (orderedTupleReindex σ T)^2 else 0) ≤
      ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
        if orderedTuplePrefixPart (hus.trans hsk) S = RP ∧
          orderedTuplePrefixPart (hus.trans hsk) T = VP then Y S T^2 else 0 := by
  classical
  obtain ⟨u, hus, e, hcount, hfix⟩ := exists_fixed_prefix_embedding hsk σ
  exact ⟨u, hus, ⟨R.val ∘ e, R.property.comp e.injective⟩,
    ⟨V.val ∘ e, V.property.comp e.injective⟩, hcount,
    sum_reindexed_prefix_sq_le hus hsk Y hY R V σ e hfix⟩


/-- For normalized `a` of degree `k`, `s ≤ k`, `0 < n` and `4k ≤ n`, the mass of the
conditional-mean array of `f = coefficientRepresentation a` on tuples beginning with `R, V`, divided
by `n^(k-s)`, is at most `2 k! permCondSq f R V`. -/
theorem normalized_conditional_mean_prefix_energy_le {s k n : ℕ}
    (hsk : s ≤ k) (hnpos : 0 < n) (hn : 4*k ≤ n)
    (a : CoefficientArray k n) (ha : IsNormalizedArray k a) (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
      if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V
      then permConditionalMeanArray k n (coefficientRepresentation a) S T^2 else 0) /
      (n : ℝ)^(k-s) ≤
        2*(Nat.factorial k : ℝ)*permCondSq (coefficientRepresentation a) R V := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hsk
  let Y := permConditionalMeanArray (s+t) n (coefficientRepresentation a)
  let M : ℝ := ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
    if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V then Y S T^2 else 0
  let L : ℝ := ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
    Y (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J)^2
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hC : (0 : ℝ) < (Nat.factorial (s+t) : ℝ)^2/(n : ℝ)^t := by positivity
  have hmass : M = L := by
    apply mul_left_cancel₀ hC.ne'
    have hfull := AnalyticContraction.influence_eq_prefix_sum hsk Y R V
    have htail := permAnalyticInfluenceLayer_coefficientRestriction_sum Y R V
    simpa only [Nat.add_sub_cancel_left, coefficientRestriction] using hfull.symm.trans htail
  have hbound : L ≤
      2*(Nat.factorial t : ℝ)*((n-s).descFactorial t : ℝ)*
        permCondSq (coefficientRepresentation a) R V :=
    normalized_restriction_conditional_mean_mass_le (by omega : 4*t ≤ n-s) a ha R V
  have hfac : (Nat.factorial t : ℝ) ≤ Nat.factorial (s+t) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_left t s)
  have hdesc : ((n-s).descFactorial t : ℝ) ≤ (n : ℝ)^t := by
    exact_mod_cast (Nat.descFactorial_le_pow (n-s) t).trans
      (Nat.pow_le_pow_left (Nat.sub_le n s) t)
  have hE : 0 ≤ permCondSq (coefficientRepresentation a) R V := by
    unfold permCondSq
    positivity
  change M/(n : ℝ)^(s+t-s) ≤ _
  rw [Nat.add_sub_cancel_left, hmass]
  apply (div_le_iff₀ (pow_pos hnp t)).mpr
  calc
    L ≤ 2*(Nat.factorial t : ℝ)*((n-s).descFactorial t : ℝ)*
        permCondSq (coefficientRepresentation a) R V := hbound
    _ ≤ 2*(Nat.factorial (s+t) : ℝ)*(n : ℝ)^t*
        permCondSq (coefficientRepresentation a) R V := by
      gcongr
    _ = _ := by ring


/-- For normalized `a` of degree `k ≥ 1`, `s ≤ k` and `n > 2^(19k)`, there are, for each `σ ∈ S_k`,
prefix pairs `RP σ, VP σ` of size `u σ ≤ s` with `s ≤ u σ + |supp σ|` such that
`permAnalyticInfluenceLayer a R V` is at most
`8 k! ∑_σ permCondSq (coefficientRepresentation a) (RP σ) (VP σ)`. The proof takes `RP σ, VP σ` to
be restrictions of `R, V`, but the statement does not record this. -/
theorem exists_coefficient_prefix_energy_le {s k n : ℕ}
    (hsk : s ≤ k) (hk : 1 ≤ k) (hn : 2^(19*k) < n)
    (a : CoefficientArray k n) (ha : IsNormalizedArray k a) (R V : OrderedTuple s n) :
    ∃ u : Equiv.Perm (Fin k) → ℕ, ∃ _ : ∀ σ, u σ ≤ s,
      ∃ RP VP : ∀ σ, OrderedTuple (u σ) n,
        (∀ σ, s ≤ u σ+σ.support.card) ∧
        permAnalyticInfluenceLayer hsk a R V ≤
          8*(Nat.factorial k : ℝ)*
            ∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation a) (RP σ) (VP σ) := by
  classical
  let Y := permConditionalMeanArray k n (coefficientRepresentation a)
  let A : ℝ := ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
    if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V then a S T^2 else 0
  let G : Equiv.Perm (Fin k) → OrderedTuple k n → OrderedTuple k n → ℝ := fun σ S T =>
    if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V
    then Y S (orderedTupleReindex σ T)^2 else 0
  let Z : Equiv.Perm (Fin k) → ℝ := fun σ => ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, G σ S T
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2^(19*k)) hn.le
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hfour : 4*k ≤ n := by
    calc
      _ ≤ 4*2^k := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(k+2) := by ring
      _ ≤ 2^(19*k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n := hn.le
  choose u hus RP VP hsize hmass using
    (fun σ : Equiv.Perm (Fin k) =>
      exists_retained_prefix_sq_le hsk Y (isCoordinateSymmetric_permConditionalMeanArray _) R V σ)
  refine ⟨u, hus, RP, VP, hsize, ?_⟩
  have hcomm (H : Equiv.Perm (Fin k) → OrderedTuple k n → OrderedTuple k n → ℝ) :
      (∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, ∑ σ : Equiv.Perm (Fin k), H σ S T) =
        ∑ σ : Equiv.Perm (Fin k), ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n, H σ S T := by
    calc
      _ = ∑ S : OrderedTuple k n, ∑ σ : Equiv.Perm (Fin k), ∑ T : OrderedTuple k n, H σ S T :=
        sum_congr rfl (fun S hS => sum_comm)
      _ = _ := sum_comm
  have hinverse : (Nat.factorial k : ℝ)^2*A ≤
      4*∑ σ : Equiv.Perm (Fin k), Z σ/(n : ℝ)^σ.support.card := by
    have hpoint (S T : OrderedTuple k n) :
        (Nat.factorial k : ℝ)^2*
          (if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V then a S T^2 else 0) ≤
          4*∑ σ : Equiv.Perm (Fin k), G σ S T/(n : ℝ)^σ.support.card := by
      by_cases h : orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V
      · simp only [G, ite_eq_left h]
        exact normalized_coefficient_le_moved_conditional_means hk hn a ha S T
      · simp only [G, ite_eq_right h, mul_zero, zero_div, sum_const_zero]
        exact le_rfl
    calc
      _ = ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          (Nat.factorial k : ℝ)^2*
            (if orderedTuplePrefixPart hsk S = R ∧ orderedTuplePrefixPart hsk T = V then a S T^2 else 0) := by
        simp only [A, mul_sum]
      _ ≤ ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          4*∑ σ : Equiv.Perm (Fin k), G σ S T/(n : ℝ)^σ.support.card :=
        sum_le_sum (fun S hS => sum_le_sum (fun T hT => hpoint S T))
      _ = 4*(∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          ∑ σ : Equiv.Perm (Fin k), G σ S T/(n : ℝ)^σ.support.card) := by
        simp only [mul_sum]
      _ = _ := by rw [hcomm]; simp only [Z, sum_div]
  have hterm (σ : Equiv.Perm (Fin k)) :
      Z σ/(n : ℝ)^(k-s+σ.support.card) ≤
        2*(Nat.factorial k : ℝ)*permCondSq (coefficientRepresentation a) (RP σ) (VP σ) := by
    have hbudget := normalized_conditional_mean_prefix_energy_le ((hus σ).trans hsk)
      hnpos hfour a ha (RP σ) (VP σ)
    have hnonneg : 0 ≤ permCondSq (coefficientRepresentation a) (RP σ) (VP σ) := by
      unfold permCondSq
      positivity
    have hexp : k-u σ ≤ k-s+σ.support.card := by have h := hsize σ; omega
    have hpow : (n : ℝ)^(k-u σ) ≤ (n : ℝ)^(k-s+σ.support.card) :=
      pow_le_pow_right₀ hn1 hexp
    have hB := (div_le_iff₀ (pow_pos hnp (k-u σ))).mp hbudget
    apply (div_le_iff₀ (pow_pos hnp (k-s+σ.support.card))).mpr
    calc
      Z σ ≤ ∑ S : OrderedTuple k n, ∑ T : OrderedTuple k n,
          if orderedTuplePrefixPart ((hus σ).trans hsk) S = RP σ ∧
            orderedTuplePrefixPart ((hus σ).trans hsk) T = VP σ then Y S T^2 else 0 := hmass σ
      _ ≤ 2*(Nat.factorial k : ℝ)*permCondSq (coefficientRepresentation a) (RP σ) (VP σ)*
          (n : ℝ)^(k-u σ) := hB
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  calc
    permAnalyticInfluenceLayer hsk a R V = ((Nat.factorial k : ℝ)^2*A)/(n : ℝ)^(k-s) := by
      rw [AnalyticContraction.influence_eq_prefix_sum]
      dsimp only [A]
      ring
    _ ≤ (4*∑ σ : Equiv.Perm (Fin k), Z σ/(n : ℝ)^σ.support.card)/(n : ℝ)^(k-s) :=
      div_le_div_of_nonneg_right hinverse (pow_nonneg hnp.le _)
    _ = 4*∑ σ : Equiv.Perm (Fin k), Z σ/(n : ℝ)^(k-s+σ.support.card) := by
      rw [mul_div_assoc, sum_div]
      congr 1
      apply sum_congr rfl
      intro σ hσ
      rw [pow_add]
      ring
    _ ≤ 4*∑ σ : Equiv.Perm (Fin k),
        2*(Nat.factorial k : ℝ)*permCondSq (coefficientRepresentation a) (RP σ) (VP σ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun σ hσ => hterm σ)) (by norm_num)
    _ = _ := by rw [← mul_sum]; ring

end
end Slice.SymmetricGroup
