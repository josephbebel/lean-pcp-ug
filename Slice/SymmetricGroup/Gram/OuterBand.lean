import Slice.SymmetricGroup.Gram.Restriction
/-!
# The top restriction and the outermost signed conditional band

Restricting a monomial `permMonomial S T` to the permutations extending a fixed prefix `R ↦ V`
gives either zero or a monomial of degree at most `k` on the remaining `n - s` points, of degree
strictly less than `k` when `S` meets `R` or `T` meets `V`
(`restricted_monomial_eq_zero_or_native`). Hence the restriction of a degree-`(k+1)` layer is the
representation of its avoiding coefficients plus a function of degree at most `k`
(`exists_restriction_avoiding_remainder`). From the avoiding coefficients we build a normalized top
component whose second moment is at most `2^(s+1)` times that of the original layer
(`exists_prefix_restriction_top_le`), using the Gram estimate
`exists_normalized_top_component_le` and the factorial ratio `descFactorial_shift_le`.

After fixing `s` pairs, the layers of degrees `j` and `j + s` pair only through this top
component. Young's inequality bounds their signed conditional pairing from below
(`prefix_outer_pairing_lower_bound`), and summing over `j` bounds the whole outermost band of the
conditional Gram matrix of a layered function (`prefix_outer_band_lower_bound`). Pairings between
layers whose degrees differ by `0 < t < s` are not treated here.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section

/-- The restriction of `permMonomial S T` to the permutations extending the prefix `R ↦ V` is
either zero or a monomial `permMonomial I J` of degree `m ≤ k` on `n - s` points, with `m < k`
unless `S` avoids `R` and `T` avoids `V`. -/
theorem restricted_monomial_eq_zero_or_native {s k n : ℕ}
    (R V : OrderedTuple s n) (S T : OrderedTuple k n) :
    (fun ρ : Equiv.Perm (Fin (n-s)) => permMonomial S T (prefixExtendPermutation R V ρ)) = 0 ∨
      ∃ m : ℕ, ∃ I J : OrderedTuple m (n-s),
        m ≤ k ∧
        (¬((∀ i j, R.val i ≠ S.val j) ∧ (∀ i j, V.val i ≠ T.val j)) → m < k) ∧
        (fun ρ : Equiv.Perm (Fin (n-s)) => permMonomial S T (prefixExtendPermutation R V ρ)) =
          permMonomial I J := by
  classical
  by_cases hex : ∃ ρ : Equiv.Perm (Fin (n-s)),
      ∀ j, prefixExtendPermutation R V ρ (S.val j)=T.val j
  · obtain ⟨ρ0,h0⟩ := hex
    let A : Finset (Fin k) := univ.filter (fun j => S.val j ∉ univ.image R.val)
    let m := A.card
    let e : Fin m ↪ Fin k := (A.orderEmbOfFin rfl).toEmbedding
    let z : Fin m → {x : Fin n // x ∉ univ.image R.val} := fun i =>
      ⟨S.val (e i), (mem_filter.mp (A.orderEmbOfFin_mem rfl i)).2⟩
    have hz : Function.Injective z := by
      intro i j h
      exact e.injective (S.property (congrArg Subtype.val h))
    let I : OrderedTuple m (n-s) :=
      ⟨fun i => (orderedTupleComplementEquiv R).symm (z i),
        (orderedTupleComplementEquiv R).symm.injective.comp hz⟩
    let J : OrderedTuple m (n-s) := ⟨fun i => ρ0 (I.val i), ρ0.injective.comp I.property⟩
    have hI (i : Fin m) :
        orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i) = S.val (e i) :=
      congrArg Subtype.val ((orderedTupleComplementEquiv R).apply_symm_apply (z i))
    have hJ (i : Fin m) :
        orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (J.val i) = T.val (e i) := by
      calc
        _ = prefixExtendPermutation R V ρ0
            (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i)) :=
          (prefixExtendPermutation_complement R V ρ0 (I.val i)).symm
        _ = prefixExtendPermutation R V ρ0 (S.val (e i)) := congrArg _ (hI i)
        _ = _ := h0 (e i)
    have hm : m ≤ k := (card_le_univ A).trans_eq (Fintype.card_fin k)
    have hsmall (hbad : ¬((∀ i j, R.val i ≠ S.val j) ∧ (∀ i j, V.val i ≠ T.val j))) : m < k := by
      by_contra hlt
      have heq : A.card=k := Nat.le_antisymm hm (Nat.le_of_not_gt hlt)
      have hA : A=univ := eq_univ_of_card A (heq.trans (Fintype.card_fin k).symm)
      have hs (i : Fin s) (j : Fin k) : R.val i ≠ S.val j := by
        have hj : j ∈ A := hA ▸ mem_univ j
        exact fun h => (mem_filter.mp hj).2 (mem_image.mpr ⟨i,mem_univ _,h⟩)
      apply hbad
      refine ⟨hs, ?_⟩
      intro i j hij
      have hh : prefixExtendPermutation R V ρ0 (R.val i) =
          prefixExtendPermutation R V ρ0 (S.val j) :=
        (prefixExtendPermutation_prefix R V ρ0 i).trans (hij.trans (h0 j).symm)
      exact hs i j ((prefixExtendPermutation R V ρ0).injective hh)
    refine Or.inr ⟨m,I,J,hm,hsmall,?_⟩
    funext ρ
    have hiff :
        (∀ j, prefixExtendPermutation R V ρ (S.val j)=T.val j) ↔
          ∀ i, ρ (I.val i)=J.val i := by
      constructor
      · intro h i
        apply (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective
        calc
          _ = prefixExtendPermutation R V ρ
              (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i)) :=
            (prefixExtendPermutation_complement R V ρ (I.val i)).symm
          _ = prefixExtendPermutation R V ρ (S.val (e i)) := congrArg _ (hI i)
          _ = T.val (e i) := h (e i)
          _ = _ := (hJ i).symm
      · intro h j
        by_cases hj : S.val j ∈ univ.image R.val
        · obtain ⟨i,hi,hij⟩ := mem_image.mp hj
          calc
            _ = V.val i := by rw [← hij,prefixExtendPermutation_prefix]
            _ = prefixExtendPermutation R V ρ0 (S.val j) := by
              rw [← hij,prefixExtendPermutation_prefix]
            _ = _ := h0 j
        · have hjA : j ∈ A := mem_filter.mpr ⟨mem_univ _,hj⟩
          have hr : j ∈ Set.range (A.orderEmbOfFin rfl) := by
            rw [range_orderEmbOfFin]
            exact hjA
          obtain ⟨i,rfl⟩ := hr
          calc
            _ = prefixExtendPermutation R V ρ
                (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i)) := congrArg _ (hI i).symm
            _ = orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (ρ (I.val i)) :=
              prefixExtendPermutation_complement R V ρ (I.val i)
            _ = orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (J.val i) := congrArg _ (h i)
            _ = _ := hJ i
    simp only [permMonomial,hiff]
  · left
    funext ρ
    have hnot : ¬∀ j, prefixExtendPermutation R V ρ (S.val j)=T.val j := fun h => hex ⟨ρ,h⟩
    simp only [permMonomial,ite_eq_right hnot,Pi.zero_apply]


/-- The restriction of a degree-`(k+1)` coefficient representation to the extensions of the
prefix `R ↦ V` equals the representation of its avoiding coefficients `coefficientAvoidance a R V`
plus a function of degree at most `k`. -/
theorem exists_restriction_avoiding_remainder {s k n : ℕ}
    (a : CoefficientArray (k+1) n) (R V : OrderedTuple s n) :
    ∃ G : Equiv.Perm (Fin (n-s)) → ℝ, G ∈ permDegreeLE (n-s) k ∧
      ∀ ρ, coefficientRepresentation a (prefixExtendPermutation R V ρ) =
        coefficientRepresentation (coefficientAvoidance a R V) ρ+G ρ := by
  classical
  let G : Equiv.Perm (Fin (n-s)) → ℝ :=
    ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n,
      if (∀ i j, R.val i≠S.val j) ∧ (∀ i j, V.val i≠T.val j) then 0
      else (a S T) • (fun ρ => permMonomial S T (prefixExtendPermutation R V ρ))
  have hG : G ∈ permDegreeLE (n-s) k := by
    apply (permDegreeLE (n-s) k).sum_mem
    intro S hS
    apply (permDegreeLE (n-s) k).sum_mem
    intro T hT
    by_cases havoid : (∀ i j, R.val i≠S.val j) ∧ (∀ i j, V.val i≠T.val j)
    · rw [ite_eq_left havoid]
      exact (permDegreeLE (n-s) k).zero_mem
    · rw [ite_eq_right havoid]
      apply (permDegreeLE (n-s) k).smul_mem
      rcases restricted_monomial_eq_zero_or_native R V S T with hz|⟨m,I,J,hm,hsmall,hmono⟩
      · rw [hz]
        exact (permDegreeLE (n-s) k).zero_mem
      · rw [hmono]
        exact Submodule.subset_span ⟨m,Nat.le_of_lt_succ (hsmall havoid),I,J,rfl⟩
  refine ⟨G,hG,?_⟩
  intro ρ
  rw [coefficientAvoidance_representation_eq]
  dsimp only [G]
  simp only [coefficientRepresentation, Finset.sum_apply, ite_apply, Pi.zero_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T hT
  split_ifs <;> ring

/-- `n^{(s)} ≤ 2^s (n-j)^{(s)}` for falling factorials, when `2j + s ≤ n`. -/
theorem descFactorial_shift_le {s j n : ℕ} (hn : 2*j+s ≤ n) :
    n.descFactorial s ≤ 2^s*(n-j).descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hbase := ih (by omega : 2*j+s ≤ n)
    have hterm : n-s ≤ 2*(n-j-s) := by omega
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
    calc
      _ ≤ (2*(n-j-s))*(2^s*(n-j).descFactorial s) := Nat.mul_le_mul hterm hbase
      _ = _ := by ring


/-- For a normalized degree-`(k+1)` array `a` and `4(k+1) ≤ n - s`, the restriction of
`coefficientRepresentation a` to the extensions of `R ↦ V` is the representation of a normalized
array `b` on `n - s` points plus a function of degree at most `k`, and the second moment of
`coefficientRepresentation b` is at most `2^(s+1)` times that of `coefficientRepresentation a`. -/
theorem exists_prefix_restriction_top_le {s k n : ℕ} (hn : 4*(k+1) ≤ n-s)
    (a : CoefficientArray (k+1) n) (ha : IsNormalizedArray (k+1) a)
    (R V : OrderedTuple s n) :
    ∃ (b : CoefficientArray (k+1) (n-s)) (G : Equiv.Perm (Fin (n-s)) → ℝ),
      IsNormalizedArray (k+1) b ∧ G ∈ permDegreeLE (n-s) k ∧
      (∀ ρ, coefficientRepresentation a (prefixExtendPermutation R V ρ) =
        coefficientRepresentation b ρ+G ρ) ∧
      (∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation b ρ^2) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
          2^(s+1)*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  obtain ⟨b,G0,hb,hG0,hrep,hbudget⟩ := exists_normalized_top_component_le hn
    (coefficientAvoidance a R V)
    (isCoordinateSymmetric_coefficientAvoidance a (isCoordinateSymmetric_of_isNormalizedArray a ha) R V)
  obtain ⟨L,hL,hpoint⟩ := exists_restriction_avoiding_remainder a R V
  refine ⟨b,G0+L,hb,(permDegreeLE (n-s) k).add_mem hG0 hL,?_,?_⟩
  · intro ρ
    rw [hpoint ρ]
    have h := congrFun hrep ρ
    simp only [Pi.add_apply] at h ⊢
    rw [h]
    ring
  · let B : ℝ := ∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation b ρ^2
    let E : ℝ := ∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2
    let M : ℝ := ∑ S : OrderedTuple (k+1) n, ∑ T : OrderedTuple (k+1) n, a S T^2
    let D : ℝ := ((n-(k+1)).descFactorial s : ℝ)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hraw : B ≤ 2*(Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-s-(k+1)) : ℝ)*M :=
      hbudget.trans (mul_le_mul_of_nonneg_left (coefficientAvoidance_mass_le a R V) (by positivity))
    have hdiag : (Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-(k+1)) : ℝ)*M ≤ E :=
      coefficient_gram_lower_bound a ha
    have hdim : n-(k+1)-s = n-s-(k+1) := by omega
    have hfac : (Nat.factorial (n-s-(k+1)) : ℝ)*D = Nat.factorial (n-(k+1)) := by
      dsimp only [D]
      have h := Nat.factorial_mul_descFactorial (by omega : s ≤ n-(k+1))
      rw [hdim] at h
      exact_mod_cast h
    have hDB : D*B ≤ 2*E := by
      calc
        _ ≤ D*(2*(Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-s-(k+1)) : ℝ)*M) :=
          mul_le_mul_of_nonneg_left hraw (by dsimp [D]; positivity)
        _ = 2*((Nat.factorial (k+1) : ℝ)*(Nat.factorial (n-(k+1)) : ℝ)*M) := by
          rw [← hfac]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (by norm_num)
    have hratio : (n.descFactorial s : ℝ) ≤ (2 : ℝ)^s*D := by
      dsimp only [D]
      exact_mod_cast descFactorial_shift_le (by omega : 2*(k+1)+s ≤ n)
    have hscaled : (n.descFactorial s : ℝ)*B ≤ (2 : ℝ)^(s+1)*E := by
      calc
        _ ≤ ((2 : ℝ)^s*D)*B := mul_le_mul_of_nonneg_right hratio hB
        _ = (2 : ℝ)^s*(D*B) := by ring
        _ ≤ (2 : ℝ)^s*(2*E) := mul_le_mul_of_nonneg_left hDB (by positivity)
        _ = _ := by rw [pow_succ]; ring
    have hN : (Nat.factorial (n-s) : ℝ)*(n.descFactorial s : ℝ) = Nat.factorial n := by
      exact_mod_cast Nat.factorial_mul_descFactorial (by omega : s ≤ n)
    change B/(Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
      2^(s+1)*(E/(Fintype.card (Equiv.Perm (Fin n)) : ℝ))
    simp only [Fintype.card_perm,Fintype.card_fin]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [← hN]
    convert mul_le_mul_of_nonneg_right hscaled
      (by positivity : (0 : ℝ) ≤ Nat.factorial (n-s)) using 1
    ring

/-- Lower bound for one entry of the outermost band: for normalized arrays `a` of degree `j` and
`b` of degree `j + s`, a prefix pair of size `s` and `4j ≤ n - s`, twice the conditional pairing
of `f_a = coefficientRepresentation a` and `f_b = coefficientRepresentation b` is at least
`-2^(s+2) E[f_a²] - (1/2) permCondSq f_b R V`. -/
theorem prefix_outer_pairing_lower_bound {s j n : ℕ} (hn : 4*j ≤ n-s)
    (a : CoefficientArray j n) (ha : IsNormalizedArray j a)
    (b : CoefficientArray (j+s) n) (hb : IsNormalizedArray (j+s) b)
    (R V : OrderedTuple s n) :
    -(2 : ℝ)^(s+2)*((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) -
      (1/2)*permCondSq (coefficientRepresentation b) R V ≤
      2*((∑ ρ : Equiv.Perm (Fin (n-s)),
        coefficientRepresentation a (prefixExtendPermutation R V ρ)*
          coefficientRepresentation b (prefixExtendPermutation R V ρ)) /
            (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ)) := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-s)))
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let X : Equiv.Perm (Fin (n-s)) → ℝ :=
    fun ρ => coefficientRepresentation a (prefixExtendPermutation R V ρ)
  let Y : Equiv.Perm (Fin (n-s)) → ℝ :=
    fun ρ => coefficientRepresentation b (prefixExtendPermutation R V ρ)
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2)/N
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hex : ∃ U : Equiv.Perm (Fin (n-s)) → ℝ,
      (∑ ρ : Equiv.Perm (Fin (n-s)), U ρ^2)/M ≤ (2 : ℝ)^(s+1)*E ∧
      (∑ ρ : Equiv.Perm (Fin (n-s)), X ρ*Y ρ) =
        ∑ ρ : Equiv.Perm (Fin (n-s)), U ρ*Y ρ := by
    cases j with
    | zero =>
      refine ⟨X,?_,rfl⟩
      let c := coefficientRepresentation a (Equiv.refl (Fin n))
      have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation a π=c := by
        simp [c,coefficientRepresentation,permMonomial]
      have hX (ρ : Equiv.Perm (Fin (n-s))) : X ρ=c := hc _
      have hE : E=c^2 := by
        dsimp only [E]
        simp only [hc,sum_const,card_univ,nsmul_eq_mul]
        change N*c^2/N=c^2
        field_simp
      rw [hE]
      simp only [hX,sum_const,card_univ,nsmul_eq_mul]
      have hmean : M*c^2/M=c^2 := by field_simp
      change M*c^2/M ≤ (2 : ℝ)^(s+1)*c^2
      rw [hmean]
      have hp : (1 : ℝ) ≤ 2^(s+1) := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg c)]
    | succ k =>
      obtain ⟨u,G,hu,hG,hrep,hbudget⟩ := exists_prefix_restriction_top_le hn a ha R V
      refine ⟨coefficientRepresentation u,hbudget,?_⟩
      have horth := normalized_restriction_pairing_eq_zero
        (by omega : s+k < k+1+s) b hb R V G hG
      change (∑ ρ : Equiv.Perm (Fin (n-s)),
        coefficientRepresentation a (prefixExtendPermutation R V ρ)*Y ρ) = _
      simp_rw [hrep,add_mul]
      rw [sum_add_distrib]
      simp only [Y,horth,add_zero]
  obtain ⟨U,hU,hpair⟩ := hex
  have hyoung :
      (∑ ρ : Equiv.Perm (Fin (n-s)), (-2*U ρ^2-(1/2)*Y ρ^2)) ≤
        ∑ ρ : Equiv.Perm (Fin (n-s)), 2*(U ρ*Y ρ) := by
    apply sum_le_sum
    intro ρ hρ
    nlinarith [sq_nonneg (2*U ρ+Y ρ)]
  simp only [sum_sub_distrib,← mul_sum] at hyoung
  have hmean := div_le_div_of_nonneg_right hyoung hM.le
  have hmean' :
      -2*((∑ ρ : Equiv.Perm (Fin (n-s)), U ρ^2)/M) -
        (1/2)*((∑ ρ : Equiv.Perm (Fin (n-s)), Y ρ^2)/M) ≤
          2*((∑ ρ : Equiv.Perm (Fin (n-s)), X ρ*Y ρ)/M) := by
    rw [hpair]
    convert hmean using 1 <;> ring
  rw [permCondSq_eq_prefix_complement_mean]
  change -(2 : ℝ)^(s+2)*E -
    (1/2)*((∑ ρ : Equiv.Perm (Fin (n-s)), Y ρ^2)/M) ≤
      2*((∑ ρ : Equiv.Perm (Fin (n-s)), X ρ*Y ρ)/M)
  have hpow : (2 : ℝ)^(s+2) = 2*(2 : ℝ)^(s+1) := by rw [show s+2=(s+1)+1 by omega,pow_succ]; ring
  rw [hpow]
  linarith only [hU,hmean']

/-- The outermost band of the conditional Gram matrix of a layered function `F`: for a prefix
pair of size `s ≤ d` and `4d ≤ n - s`, twice the sum over `j` of the conditional pairings of the
layers `j` and `j + s` is at least `-2^(s+2) E[F²] - (1/2) ∑_k permCondSq (layer k) R V`. -/
theorem prefix_outer_band_lower_bound {s d n : ℕ} (hsd : s ≤ d) (hn : 4*d ≤ n-s)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation d F a) (R V : OrderedTuple s n) :
    -(2 : ℝ)^(s+2)*((∑ π : Equiv.Perm (Fin n), F π^2) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) -
      (1/2)*(∑ k ∈ range (d+1), permCondSq (coefficientRepresentation (a k)) R V) ≤
      2*∑ j ∈ range (d+1-s),
        ((∑ ρ : Equiv.Perm (Fin (n-s)),
          coefficientRepresentation (a j) (prefixExtendPermutation R V ρ)*
            coefficientRepresentation (a (j+s)) (prefixExtendPermutation R V ρ)) /
              (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ)) := by
  classical
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let A (j : ℕ) : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a j) π^2)/N
  let B (j : ℕ) : ℝ := permCondSq (coefficientRepresentation (a j)) R V
  let C (j : ℕ) : ℝ :=
    (∑ ρ : Equiv.Perm (Fin (n-s)),
      coefficientRepresentation (a j) (prefixExtendPermutation R V ρ)*
        coefficientRepresentation (a (j+s)) (prefixExtendPermutation R V ρ))/
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ)
  have hA (j : ℕ) : 0 ≤ A j := by dsimp [A]; positivity
  have hB (j : ℕ) : 0 ≤ B j := by dsimp [B,permCondSq]; positivity
  have hpoint (j : ℕ) (hj : j ∈ range (d+1-s)) :
      -(2 : ℝ)^(s+2)*A j-(1/2)*B (j+s) ≤ 2*C j := by
    have hjd : j ≤ d := by have h := mem_range.mp hj; omega
    exact prefix_outer_pairing_lower_bound (by omega : 4*j ≤ n-s)
      (a j) (hrep.1 j) (a (j+s)) (hrep.1 (j+s)) R V
  have hsum := sum_le_sum hpoint
  simp only [sum_sub_distrib,← mul_sum] at hsum
  have hpyth : (∑ j ∈ range (d+1), A j) =
      (∑ π : Equiv.Perm (Fin n), F π^2)/N := by
    dsimp only [A]
    rw [← sum_div,← layered_representation_secondMoment_eq F a hrep]
  have hglobal : (∑ j ∈ range (d+1-s), A j) ≤
      (∑ π : Equiv.Perm (Fin n), F π^2)/N := by
    rw [← hpyth]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun j hj hnot => hA j)
  have hshift : (∑ j ∈ range (d+1-s), B (j+s)) ≤ ∑ j ∈ range (d+1), B j := by
    have hsub : (range (d+1-s)).image (fun j => j+s) ⊆ range (d+1) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      apply mem_range.mpr
      have h := mem_range.mp hj
      omega
    calc
      _ = ∑ j ∈ (range (d+1-s)).image (fun j => j+s), B j := by
        rw [sum_image]
        intro i hi j hj hij
        exact Nat.add_right_cancel hij
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun j hj hnot => hB j)
  have hscaled := mul_le_mul_of_nonneg_left hglobal
    (by positivity : (0 : ℝ) ≤ (2 : ℝ)^(s+2))
  change -(2 : ℝ)^(s+2)*((∑ π : Equiv.Perm (Fin n), F π^2)/N) -
    (1/2)*(∑ j ∈ range (d+1), B j) ≤ 2*∑ j ∈ range (d+1-s), C j
  linarith only [hsum,hscaled,hshift]

end
end Slice.SymmetricGroup
