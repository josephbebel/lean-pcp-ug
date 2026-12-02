import Slice.SymmetricGroup.DegreeOne.Bridge
import Slice.SymmetricGroup.RestrictionAmplification
/-!
# Degree-two conditional means and analytic globalness

Exact conditional means of a normalized degree-two layer on one- and two-edge fibres
(`degreeTwo_conditional_mean`), the Gram identity for the layer, and a one-coordinate projection
inequality on a one-edge fibre. Together they give the degree-two comparison of
pseudo-randomness and analytic globalness: every layered normalized representation of an
`ε`-pseudo-random function on `S_n` (`n ≥ 4`) of degree at most two is `18ε`-analytically global
(`analyticallyGlobal_degree_two_of_pseudoRandom`). It is used in the proof of
`hypercontractivity_symmetricGroup_degree_two`.
-/
open Finset
open scoped BigOperators
namespace Slice.SymmetricGroup.DegreeTwo
noncomputable section

/-- The sum of `g` over the permutations with `π i = j`. -/
def rowFiberSum {n : ℕ} (g : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) : ℝ :=
  ∑ π : Equiv.Perm (Fin n), if π i = j then g π else 0

lemma rowFiberSum_row {n : ℕ} (g : Equiv.Perm (Fin n) → ℝ) (i : Fin n) :
    ∑ j, rowFiberSum g i j = ∑ π, g π := by
  classical
  unfold rowFiberSum
  rw [Finset.sum_comm]
  simp

lemma rowFiberSum_col {n : ℕ} (g : Equiv.Perm (Fin n) → ℝ) (j : Fin n) :
    ∑ i, rowFiberSum g i j = ∑ π, g π := by
  classical
  unfold rowFiberSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  have heq (i : Fin n) : π i = j ↔ i = π.symm j := by
    exact π.eq_symm_apply.symm
  simp only [heq]
  simp

lemma rowFiberSum_pairing {n : ℕ} (g : Equiv.Perm (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ) :
    ∑ π, g π * (∑ i, A i (π i)) =
      ∑ i, ∑ j, rowFiberSum g i j * A i j := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowFiberSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  simp

lemma rowFiberSum_energy_le {n : ℕ} (hn : 2 ≤ n)
    (g : Equiv.Perm (Fin n) → ℝ) (hg : ∑ π, g π = 0) :
    ∑ i, ∑ j, rowFiberSum g i j ^ 2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((n - 1 : ℕ) : ℝ) *
        ∑ π, g π ^ 2 := by
  classical
  let A := rowFiberSum g
  let L : Equiv.Perm (Fin n) → ℝ := fun π => ∑ i, A i (π i)
  let S : ℝ := ∑ i, ∑ j, A i j ^ 2
  let C : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let b : ℝ := (n - 1 : ℕ)
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast (by omega : 0 < n - 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hrow (i : Fin n) : ∑ j, A i j = 0 := by
    exact (rowFiberSum_row g i).trans hg
  have hcol (j : Fin n) : ∑ i, A i j = 0 := by
    exact (rowFiberSum_col g j).trans hg
  have hmoment := Slice.SymmetricGroup.DegreeOneBridge.degreeOne_global_sq_formula hn L 0 A
    (fun π => by simp [L]) hrow hcol
  have hmoment' : (∑ π, L π ^ 2) = (C / b) * S := by
    change (∑ π, L π ^ 2) / C = 0 ^ 2 + (1 / b) * S at hmoment
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hmoment
    apply (div_eq_iff (ne_of_gt hC)).mp at hmoment
    rw [hmoment]
    ring
  have hpair : ∑ π, g π * L π = S := by
    have h := rowFiberSum_pairing g A
    simpa only [L, A, S, pow_two] using h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) g L
  rw [hpair, hmoment'] at hcs
  have hS : 0 ≤ S := by dsimp [S]; positivity
  change S ≤ C / b * ∑ π, g π ^ 2
  by_cases hzero : S = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      S * S = S ^ 2 := by ring
      _ ≤ (∑ π, g π ^ 2) * (C / b * S) := hcs
      _ = S * (C / b * ∑ π, g π ^ 2) := by ring
open UniqueGames.RichGames Slice.SymmetricGroup.AnalyticContraction

/-- For a source-normalized degree-two array, the sum of raw coefficients over source pairs
outside a set `s` equals the sum over source pairs inside `s`. This is the degree-two source-side
case of Claim 6.4 of Filmus–Kindler–Lifshitz–Minzer. -/
theorem degreeTwo_source_outside_sum
    {n : ℕ} (a : CoefficientArray 2 n) (ha : IsSourceNormalized a)
    (T : Fin 2 → Fin n) (s : Finset (Fin n)) :
    (∑ i ∈ sᶜ, ∑ j ∈ sᶜ, rawCoefficient a ![i,j] T) =
      ∑ i ∈ s, ∑ j ∈ s, rawCoefficient a ![i,j] T := by
  classical
  have hfirst (j : Fin n) : (∑ i, rawCoefficient a ![i,j] T) = 0 := by
    have h := sum_rawCoefficient_source_update a ha 0 ![j,j] T
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext r
    fin_cases r <;> simp
  have hsecond (i : Fin n) : (∑ j, rawCoefficient a ![i,j] T) = 0 := by
    have h := sum_rawCoefficient_source_update a ha 1 ![i,i] T
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext r
    fin_cases r <;> simp
  have hrow (i : Fin n) :
      (∑ j ∈ sᶜ, rawCoefficient a ![i,j] T) =
        -(∑ j ∈ s, rawCoefficient a ![i,j] T) := by
    have h := Finset.sum_compl_add_sum s (fun j => rawCoefficient a ![i,j] T)
    rw [hsecond] at h
    linarith
  have hcol (j : Fin n) :
      (∑ i ∈ sᶜ, rawCoefficient a ![i,j] T) =
        -(∑ i ∈ s, rawCoefficient a ![i,j] T) := by
    have h := Finset.sum_compl_add_sum s (fun i => rawCoefficient a ![i,j] T)
    rw [hfirst] at h
    linarith
  simp_rw [hrow]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  simp_rw [hcol]
  rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]

/-- Counting step for source pairs disjoint from the conditioned sources: for four distinct
sources `I`, the sum over permutations with `π (I 0) = v`, `π (I 1) = w` of the raw coefficient at
sources `(I 2, I 3)` and targets `(π (I 2), π (I 3))` is `(n - 4)!` times the same sum over
injective target `4`-tuples starting with `(v, w)`. -/
theorem degreeTwo_disjoint_conditional_count {n : ℕ}
    (a : CoefficientArray 2 n) (I : Fin 4 → Fin n)
    (hI : Function.Injective I) (v w : Fin n) :
    (∑ π : Equiv.Perm (Fin n),
      if π (I 0) = v ∧ π (I 1) = w then
        rawCoefficient a ![I 2,I 3] ![π (I 2),π (I 3)] else 0) =
      (Nat.factorial (n-4) : ℝ) *
        ∑ J : InjectiveTuple 4 n,
          if J.1 0 = v ∧ J.1 1 = w then
            rawCoefficient a ![I 2,I 3] ![J.1 2,J.1 3] else 0 := by
  classical
  let G : InjectiveTuple 4 n → ℝ := fun J =>
    if J.1 0 = v ∧ J.1 1 = w then
      rawCoefficient a ![I 2,I 3] ![J.1 2,J.1 3] else 0
  have hcomp : Nat.card (Set.compl (Set.range I)) = n-4 := by
    have h := Set.ncard_compl (Set.range I)
    rw [Set.ncard_range_of_injective hI] at h
    have hsets : Set.compl (Set.range I) = (Set.range I)ᶜ := rfl
    rw [hsets, Nat.card_coe_set_eq]
    simpa only [Nat.card_fin] using h
  have hmaps : ∀ π ∈ (univ : Finset (Equiv.Perm (Fin n))),
      permRestriction I hI π ∈ (univ : Finset (InjectiveTuple 4 n)) :=
    fun π _ => mem_univ _
  change (∑ π, G (permRestriction I hI π)) = _ * ∑ J, G J
  calc
    _ = ∑ J : InjectiveTuple 4 n,
        ∑ π ∈ (univ.filter (fun π : Equiv.Perm (Fin n) =>
          permRestriction I hI π = J)), G J := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps
        (fun π => G (permRestriction I hI π))]
      apply Finset.sum_congr rfl
      intro J _
      apply Finset.sum_congr rfl
      intro π hπ
      rw [(Finset.mem_filter.mp hπ).2]
    _ = ∑ J : InjectiveTuple 4 n, (Nat.factorial (n-4) : ℝ) * G J := by
      apply Finset.sum_congr rfl
      intro J _
      have hcard :
          (univ.filter (fun π : Equiv.Perm (Fin n) =>
            permRestriction I hI π = J)).card =
              Nat.card {π : Equiv.Perm (Fin n) // permRestriction I hI π = J} := by
        rw [Nat.card_eq_fintype_card]
        symm
        exact Fintype.card_subtype _
      rw [Finset.sum_const, nsmul_eq_mul, hcard,
        card_permRestriction_fiber I hI J, hcomp]
    _ = _ := by rw [Finset.mul_sum]


/-- For `v ≠ w`, the sum over injective target `4`-tuples starting with `(v, w)` of the raw
coefficient at targets `(J 2, J 3)` equals the sum over all target pairs `(u, z)` avoiding
`{v, w}`; pairs with `u = z` contribute zero because the raw coefficient vanishes there. -/
theorem degreeTwo_disjoint_target_sum {n : ℕ} (a : CoefficientArray 2 n)
    (S : Fin 2 → Fin n) (v w : Fin n) (hvw : v ≠ w) :
    (∑ J : InjectiveTuple 4 n,
      if J.1 0 = v ∧ J.1 1 = w then
        rawCoefficient a S ![J.1 2,J.1 3] else 0) =
      ∑ u : Fin n, ∑ z : Fin n,
        if v ≠ u ∧ v ≠ z ∧ w ≠ u ∧ w ≠ z then
          rawCoefficient a S ![u,z] else 0 := by
  classical
  let P := fun p : Fin n × (Fin n × (Fin n × Fin n)) =>
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2
  let f := fun p : Fin n × (Fin n × (Fin n × Fin n)) =>
    if p.1 = v ∧ p.2.1 = w then rawCoefficient a S ![p.2.2.1,p.2.2.2] else 0
  have hsub :
      (∑ J : InjectiveTuple 4 n,
        if J.1 0 = v ∧ J.1 1 = w then rawCoefficient a S ![J.1 2,J.1 3] else 0) =
      ∑ p : {p // P p}, f p.1 := by
    exact Fintype.sum_equiv injectiveFourEquiv _ _ (by intro J; rfl)
  rw [hsub, ← Finset.sum_subtype
    (s := (univ : Finset (Fin n × (Fin n × (Fin n × Fin n)))).filter P)
    (by simp) f, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  have hpoint (i j u z : Fin n) :
      (if P (i,j,u,z) then f (i,j,u,z) else 0) =
        if i = v then if j = w then
          if v ≠ u ∧ v ≠ z ∧ w ≠ u ∧ w ≠ z ∧ u ≠ z then
            rawCoefficient a S ![u,z] else 0 else 0 else 0 := by
    by_cases hi : i = v <;> by_cases hj : j = w <;>
      simp [P, f, hi, hj, hvw]
  simp only [P] at hpoint
  simp_rw [hpoint]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro z _
  by_cases huz : u = z
  · subst z
    have hz : ¬ Function.Injective (![u,u] : Fin 2 → Fin n) := by
      intro h
      have hbad := h (show (![u,u] : Fin 2 → Fin n) 0 = ![u,u] 1 by rfl)
      norm_num at hbad
    simp [hz, rawCoefficient]
  · simp [huz]



/-- For a normalized degree-two array, `r ≠ s` and `v ≠ w`, the sum of raw coefficients over
source pairs outside `{r, s}` and target pairs outside `{v, w}` is
`2 a(rs, vw) + 2 a(rs, wv)`. -/
theorem degreeTwo_outside_block_sum {n : ℕ} (a : CoefficientArray 2 n)
    (ha : IsNormalizedRepresentation a)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ u ∈ ({v,w} : Finset (Fin n))ᶜ,
      ∑ z ∈ ({v,w} : Finset (Fin n))ᶜ,
        ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
          ∑ j ∈ ({r,s} : Finset (Fin n))ᶜ,
            rawCoefficient a ![i,j] ![u,z]) =
      2 * rawCoefficient a ![r,s] ![v,w] +
        2 * rawCoefficient a ![r,s] ![w,v] := by
  classical
  have htrans (S T : Fin 2 → Fin n) :
      rawCoefficient (fun U V => a V U) T S = rawCoefficient a S T := by
    by_cases hS : Function.Injective S <;>
      by_cases hT : Function.Injective T <;> simp [rawCoefficient, hS, hT]
  have ht (S : Fin 2 → Fin n) :
      (∑ u ∈ ({v,w} : Finset (Fin n))ᶜ,
        ∑ z ∈ ({v,w} : Finset (Fin n))ᶜ, rawCoefficient a S ![u,z]) =
      ∑ u ∈ ({v,w} : Finset (Fin n)),
        ∑ z ∈ ({v,w} : Finset (Fin n)), rawCoefficient a S ![u,z] := by
    have h := degreeTwo_source_outside_sum (fun U V => a V U)
      (fun q U V => ha.target q V U) S ({v,w} : Finset (Fin n))
    simp_rw [htrans] at h
    exact h
  simp_rw [degreeTwo_source_outside_sum a ha.source]
  have hswap := Finset.sum_comm
    (s := ({v,w} : Finset (Fin n))ᶜ ×ˢ ({v,w} : Finset (Fin n))ᶜ)
    (t := ({r,s} : Finset (Fin n)) ×ˢ ({r,s} : Finset (Fin n)))
    (f := fun q p => rawCoefficient a ![p.1,p.2] ![q.1,q.2])
  simp only [Finset.sum_product] at hswap
  rw [hswap]
  simp_rw [ht]
  have hdup (i : Fin n) : ¬ Function.Injective (![i,i] : Fin 2 → Fin n) := by
    intro h
    have hbad := h (show (![i,i] : Fin 2 → Fin n) 0 = ![i,i] 1 by rfl)
    norm_num at hbad
  have hzS (i : Fin n) (T : Fin 2 → Fin n) :
      rawCoefficient a ![i,i] T = 0 := by simp [rawCoefficient, hdup]
  have hzT (S : Fin 2 → Fin n) (i : Fin n) :
      rawCoefficient a S ![i,i] = 0 := by simp [rawCoefficient, hdup]
  have hflip (i j u z : Fin n) :
      rawCoefficient a ![j,i] ![z,u] = rawCoefficient a ![i,j] ![u,z] := by
    have h := rawCoefficient_reindex a ha.coordinateSymmetric
      (Equiv.swap (0 : Fin 2) 1) ![i,j] ![u,z]
    convert h using 1
    congr 1 <;> funext q <;> fin_cases q <;> simp
  simp only [Finset.sum_pair hrs, Finset.sum_pair hvw, hzS, hzT, zero_add, add_zero]
  rw [hflip s r v w, hflip s r w v]
  ring

/-- The contribution of source pairs disjoint from `{r, s}` to the two-edge conditional numerator
on `π r = v, π s = w`: it is `(n - 4)! · (2 a(rs, vw) + 2 a(rs, wv))`. -/
theorem degreeTwo_disjoint_contribution {n : ℕ} (a : CoefficientArray 2 n)
    (ha : IsNormalizedRepresentation a)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
      ∑ j ∈ ({r,s} : Finset (Fin n))ᶜ,
        ∑ π : Equiv.Perm (Fin n),
          if π r = v ∧ π s = w then
            rawCoefficient a ![i,j] ![π i,π j] else 0) =
      (Nat.factorial (n-4) : ℝ) *
        (2 * rawCoefficient a ![r,s] ![v,w] +
          2 * rawCoefficient a ![r,s] ![w,v]) := by
  classical
  have htgt (S : Fin 2 → Fin n) :
      (∑ u, ∑ z, if v ≠ u ∧ v ≠ z ∧ w ≠ u ∧ w ≠ z then
        rawCoefficient a S ![u,z] else 0) =
      ∑ u ∈ ({v,w} : Finset (Fin n))ᶜ,
        ∑ z ∈ ({v,w} : Finset (Fin n))ᶜ, rawCoefficient a S ![u,z] := by
    have hp (u z : Fin n) :
        (if v ≠ u ∧ v ≠ z ∧ w ≠ u ∧ w ≠ z then rawCoefficient a S ![u,z] else 0) =
        if u ∈ ({v,w} : Finset (Fin n))ᶜ then
          if z ∈ ({v,w} : Finset (Fin n))ᶜ then rawCoefficient a S ![u,z] else 0 else 0 := by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases huv : v = u <;> by_cases huz : v = z <;>
        by_cases huw : w = u <;> by_cases hwz : w = z <;> simp_all [eq_comm]
    simp_rw [hp, Finset.sum_ite_irrel]
    simp only [Finset.sum_const_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hc (i : Fin n) (hi : i ∈ ({r,s} : Finset (Fin n))ᶜ)
      (j : Fin n) (hj : j ∈ ({r,s} : Finset (Fin n))ᶜ) :
      (∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then
        rawCoefficient a ![i,j] ![π i,π j] else 0) =
      (Nat.factorial (n-4) : ℝ) *
        ∑ u ∈ ({v,w} : Finset (Fin n))ᶜ,
          ∑ z ∈ ({v,w} : Finset (Fin n))ᶜ, rawCoefficient a ![i,j] ![u,z] := by
    by_cases hij : i = j
    · subst j
      have hz : ¬ Function.Injective (![i,i] : Fin 2 → Fin n) := by
        intro h
        have hh := h (show (![i,i] : Fin 2 → Fin n) 0 = ![i,i] 1 by rfl)
        norm_num at hh
      simp [rawCoefficient, hz]
    · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
      have hI := injectiveFour_vector hrs (Ne.symm hi.1) (Ne.symm hj.1) (Ne.symm hi.2) (Ne.symm hj.2) hij
      have h := degreeTwo_disjoint_conditional_count a ![r,s,i,j] hI v w
      change (∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then rawCoefficient a ![i,j] ![π i,π j] else 0) =
        (Nat.factorial (n-4) : ℝ) *
          ∑ J : InjectiveTuple 4 n, if J.1 0 = v ∧ J.1 1 = w then
            rawCoefficient a ![i,j] ![J.1 2,J.1 3] else 0 at h
      rw [degreeTwo_disjoint_target_sum a ![i,j] v w hvw, htgt] at h
      exact h
  calc
    _ = ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
        ∑ j ∈ ({r,s} : Finset (Fin n))ᶜ,
          (Nat.factorial (n-4) : ℝ) *
            ∑ u ∈ ({v,w} : Finset (Fin n))ᶜ,
              ∑ z ∈ ({v,w} : Finset (Fin n))ᶜ,
                rawCoefficient a ![i,j] ![u,z] := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hc i hi j hj
    _ = (Nat.factorial (n-4) : ℝ) *
        (∑ u ∈ ({v,w} : Finset (Fin n))ᶜ,
          ∑ z ∈ ({v,w} : Finset (Fin n))ᶜ,
            ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
              ∑ j ∈ ({r,s} : Finset (Fin n))ᶜ,
                rawCoefficient a ![i,j] ![u,z]) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hswap := Finset.sum_comm
        (s := ({r,s} : Finset (Fin n))ᶜ ×ˢ ({r,s} : Finset (Fin n))ᶜ)
        (t := ({v,w} : Finset (Fin n))ᶜ ×ˢ ({v,w} : Finset (Fin n))ᶜ)
        (f := fun p q => rawCoefficient a ![p.1,p.2] ![q.1,q.2])
      simp only [Finset.sum_product] at hswap
      exact hswap
    _ = _ := by rw [degreeTwo_outside_block_sum a ha r s v w hrs hvw]


/-- The contribution of the source pairs `(r, i)`, `i ∉ {r, s}`, to the two-edge conditional
numerator on `π r = v, π s = w`: it is `(n - 3)! · a(rs, vw)`. -/
theorem degreeTwo_single_overlap_contribution {n : ℕ} (a : CoefficientArray 2 n)
    (ha : IsNormalizedRepresentation a)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
      ∑ π : Equiv.Perm (Fin n),
        if π r = v ∧ π s = w then
          rawCoefficient a ![r,i] ![π r,π i] else 0) =
      (Nat.factorial (n-3) : ℝ) * rawCoefficient a ![r,s] ![v,w] := by
  classical
  have hcount (i : Fin n) (hi : i ∈ ({r,s} : Finset (Fin n))ᶜ) :
      (∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then
        rawCoefficient a ![r,i] ![π r,π i] else 0) =
      (Nat.factorial (n-3) : ℝ) *
        ∑ z ∈ (univ.erase v).erase w, rawCoefficient a ![r,i] ![v,z] := by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    let f : Fin n → ℝ := fun z => if z = v then 1 else 0
    let g : Fin n → ℝ := fun z => if z = w then 1 else 0
    let b : Fin n → ℝ := fun z => rawCoefficient a ![r,i] ![v,z]
    have h := sum_perm_prod_of_injective_row ![r,s,i]
      (injectiveThree_vector hrs (Ne.symm hi.1) (Ne.symm hi.2)) ![f,g,b]
    rw [card_compl_range_injective_three hrs (Ne.symm hi.1) (Ne.symm hi.2)] at h
    simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.prod_univ_zero, mul_one, ← mul_assoc] at h
    change (∑ π : Equiv.Perm (Fin n), f (π r) * g (π s) * b (π i)) =
      (Nat.factorial (n-3) : ℝ) *
        ∑ J : InjectiveTuple 3 n, f (J.1 0) * g (J.1 1) * b (J.1 2) at h
    rw [sum_injective_three] at h
    have hp (π : Equiv.Perm (Fin n)) :
        f (π r) * g (π s) * b (π i) =
        if π r = v ∧ π s = w then rawCoefficient a ![r,i] ![π r,π i] else 0 := by
      by_cases hr : π r = v <;> by_cases hs : π s = w <;> simp [f,g,b,hr,hs]
    simp_rw [hp] at h
    simp only [f, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simp only [g, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_erase,
      Finset.mem_univ, b] at h
    rw [ite_eq_left ⟨Ne.symm hvw, trivial⟩, one_mul, one_mul] at h
    exact h

  have hdup (i : Fin n) : ¬ Function.Injective (![i,i] : Fin 2 → Fin n) := by
    intro h
    have hh := h (show (![i,i] : Fin 2 → Fin n) 0 = ![i,i] 1 by rfl)
    norm_num at hh
  have hzS (T : Fin 2 → Fin n) : rawCoefficient a ![r,r] T = 0 := by
    simp [rawCoefficient, hdup]
  have hzT (S : Fin 2 → Fin n) : rawCoefficient a S ![v,v] = 0 := by
    simp [rawCoefficient, hdup]
  have hsrc (T : Fin 2 → Fin n) : (∑ i, rawCoefficient a ![r,i] T) = 0 := by
    have h := sum_rawCoefficient_source_update a ha.source 1 ![r,r] T
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext q
    fin_cases q <;> simp
  have htgt (S : Fin 2 → Fin n) : (∑ z, rawCoefficient a S ![v,z]) = 0 := by
    have h := sum_rawCoefficient_target_update a ha.target 1 S ![v,v]
    convert h using 1
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    funext q
    fin_cases q <;> simp
  have hsrcOut (z : Fin n) :
      (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, rawCoefficient a ![r,i] ![v,z]) =
        -rawCoefficient a ![r,s] ![v,z] := by
    have h := Finset.sum_compl_add_sum ({r,s} : Finset (Fin n))
      (fun i => rawCoefficient a ![r,i] ![v,z])
    rw [hsrc, Finset.sum_pair hrs, hzS, zero_add] at h
    linarith
  have htgtOut :
      (∑ z ∈ (univ.erase v).erase w, rawCoefficient a ![r,s] ![v,z]) =
        -rawCoefficient a ![r,s] ![v,w] := by
    rw [Finset.sum_erase_eq_sub (by simp [Ne.symm hvw]),
      Finset.sum_erase_eq_sub (Finset.mem_univ v), htgt, hzT]
    ring
  calc
    _ = ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
        (Nat.factorial (n-3) : ℝ) *
          ∑ z ∈ (univ.erase v).erase w, rawCoefficient a ![r,i] ![v,z] := by
      exact Finset.sum_congr rfl hcount
    _ = (Nat.factorial (n-3) : ℝ) *
        (∑ z ∈ (univ.erase v).erase w,
          ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, rawCoefficient a ![r,i] ![v,z]) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      simp_rw [hsrcOut]
      rw [Finset.sum_neg_distrib, htgtOut, neg_neg]



/-- The term of the source pair `(r, s)` in the two-edge conditional numerator on
`π r = v, π s = w`: it is `(n - 2)! · a(rs, vw)`. -/
theorem degreeTwo_full_overlap_contribution {n : ℕ} (a : CoefficientArray 2 n)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ π : Equiv.Perm (Fin n),
      if π r = v ∧ π s = w then rawCoefficient a ![r,s] ![π r,π s] else 0) =
      (Nat.factorial (n-2) : ℝ) * rawCoefficient a ![r,s] ![v,w] := by
  classical
  let I : Fin 2 → Fin n := ![r,s]
  have hI : Function.Injective I := injectiveTwo_vector hrs
  let J : InjectiveTuple 2 n := ⟨![v,w], injectiveTwo_vector hvw⟩
  have heq (π : Equiv.Perm (Fin n)) :
      permRestriction I hI π = J ↔ π r = v ∧ π s = w := by
    constructor
    · intro h
      constructor
      · exact congrArg (fun K : InjectiveTuple 2 n => K.1 0) h
      · exact congrArg (fun K : InjectiveTuple 2 n => K.1 1) h
    · intro h
      apply Subtype.ext
      funext q
      fin_cases q
      · exact h.1
      · exact h.2
  have hcard :
      (univ.filter (fun π : Equiv.Perm (Fin n) => permRestriction I hI π = J)).card =
        Nat.factorial (n-2) := by
    have h := card_permRestriction_fiber I hI J
    rw [show Nat.card (Set.compl (Set.range I)) = n-2 from
      card_compl_range_injective_two hrs] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  have hp (π : Equiv.Perm (Fin n)) :
      (if π r = v ∧ π s = w then rawCoefficient a ![r,s] ![π r,π s] else 0) =
        if permRestriction I hI π = J then rawCoefficient a ![r,s] ![v,w] else 0 := by
    rw [heq]
    by_cases h : π r = v ∧ π s = w
    · simp only [h.1, h.2]
    · simp only [ite_eq_right h]
  simp_rw [hp]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]



/-- The two-edge conditional numerator of a normalized degree-two layer, summed over all source
pairs: `(2(n-2)! + 4(n-3)! + 2(n-4)!) · a(rs, vw) + 2(n-4)! · a(rs, wv)`. -/
theorem degreeTwo_raw_conditional_numerator {n : ℕ} (a : CoefficientArray 2 n)
    (ha : IsNormalizedRepresentation a)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ π : Equiv.Perm (Fin n),
      if π r = v ∧ π s = w then rawCoefficient a ![i,j] ![π i,π j] else 0) =
      (2 * (Nat.factorial (n-2) : ℝ) + 4 * (Nat.factorial (n-3) : ℝ) +
        2 * (Nat.factorial (n-4) : ℝ)) * rawCoefficient a ![r,s] ![v,w] +
      2 * (Nat.factorial (n-4) : ℝ) * rawCoefficient a ![r,s] ![w,v] := by
  classical
  let q : Fin n → Fin n → ℝ := fun i j =>
    ∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then
      rawCoefficient a ![i,j] ![π i,π j] else 0
  have hflip (i j u z : Fin n) :
      rawCoefficient a ![j,i] ![z,u] = rawCoefficient a ![i,j] ![u,z] := by
    have h := rawCoefficient_reindex a ha.coordinateSymmetric
      (Equiv.swap (0 : Fin 2) 1) ![i,j] ![u,z]
    convert h using 1
    congr 1 <;> funext t <;> fin_cases t <;> simp
  have hsym (i j : Fin n) : q j i = q i j := by
    dsimp [q]
    apply Finset.sum_congr rfl
    intro π _
    split_ifs
    · exact hflip i j (π i) (π j)
    · rfl
  have hzero (i : Fin n) : q i i = 0 := by
    simp [q, rawCoefficient]
  have hsplit (f : Fin n → ℝ) :
      (∑ i, f i) = f r + f s + ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, f i := by
    have h := Finset.sum_add_sum_compl ({r,s} : Finset (Fin n)) f
    rw [Finset.sum_pair hrs] at h
    exact h.symm
  have hpartition :
      (∑ i, ∑ j, q i j) =
        2 * q r s + 2 * (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, q r i) +
        2 * (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, q s i) +
        ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
          ∑ j ∈ ({r,s} : Finset (Fin n))ᶜ, q i j := by
    rw [hsplit (fun i => ∑ j, q i j), hsplit (q r), hsplit (q s)]
    have hi (i : Fin n) : (∑ j, q i j) =
        q i r + q i s + ∑ j ∈ ({r,s} : Finset (Fin n))ᶜ, q i j := hsplit (q i)
    simp_rw [hi]
    simp only [Finset.sum_add_distrib, hzero, hsym s r, zero_add, add_zero]
    have hr (i : Fin n) : q i r = q r i := hsym r i
    have hs (i : Fin n) : q i s = q s i := hsym s i
    simp_rw [hr, hs]
    ring
  have hfull : q r s =
      (Nat.factorial (n-2) : ℝ) * rawCoefficient a ![r,s] ![v,w] :=
    degreeTwo_full_overlap_contribution a r s v w hrs hvw
  have honeR :
      (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, q r i) =
        (Nat.factorial (n-3) : ℝ) * rawCoefficient a ![r,s] ![v,w] :=
    degreeTwo_single_overlap_contribution a ha r s v w hrs hvw
  have honeS :
      (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, q s i) =
        (Nat.factorial (n-3) : ℝ) * rawCoefficient a ![r,s] ![v,w] := by
    have h := degreeTwo_single_overlap_contribution a ha s r w v (Ne.symm hrs) (Ne.symm hvw)
    rw [Finset.pair_comm s r, hflip r s v w] at h
    have heq (i : Fin n) :
        (∑ π : Equiv.Perm (Fin n), if π s = w ∧ π r = v then
          rawCoefficient a ![s,i] ![π s,π i] else 0) = q s i := by
      simp only [q, and_comm]
    simp_rw [heq] at h
    exact h
  have hdisj :
      (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
        ∑ j ∈ ({r,s} : Finset (Fin n))ᶜ, q i j) =
      (Nat.factorial (n-4) : ℝ) *
        (2 * rawCoefficient a ![r,s] ![v,w] +
          2 * rawCoefficient a ![r,s] ![w,v]) :=
    degreeTwo_disjoint_contribution a ha r s v w hrs hvw
  change (∑ i, ∑ j, q i j) = _
  rw [hpartition, hfull, honeR, honeS, hdisj]
  ring

/-- The degree-two coefficient representation as the sum over all source pairs `(i, j)` of the
raw coefficient at targets `(π i, π j)`. -/
theorem degreeTwo_representation_raw_sum {n : ℕ} (a : CoefficientArray 2 n)
    (π : Equiv.Perm (Fin n)) :
    coefficientRepresentation a π =
      ∑ i : Fin n, ∑ j : Fin n, rawCoefficient a ![i,j] ![π i,π j] := by
  classical
  have ht (S : OrderedTuple 2 n) :
      (∑ T : OrderedTuple 2 n, a S T * permMonomial S T π) =
        rawCoefficient a S.1 (fun q => π (S.1 q)) := by
    let Q : OrderedTuple 2 n := ⟨fun q => π (S.1 q), π.injective.comp S.2⟩
    have heq (T : OrderedTuple 2 n) :
        (∀ q, π (S.1 q) = T.1 q) ↔ T = Q := by
      constructor
      · intro h
        apply Subtype.ext
        funext q
        exact (h q).symm
      · intro h
        subst T
        intro q
        rfl
    have hQ : Function.Injective (fun q => π (S.1 q)) := π.injective.comp S.2
    simp only [permMonomial, heq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [rawCoefficient, dite_eq_left S.2, dite_eq_left hQ]
    rfl
  unfold coefficientRepresentation
  simp_rw [ht]
  have hs :
      (∑ S : OrderedTuple 2 n, rawCoefficient a S.1 (fun q => π (S.1 q))) =
        ∑ S : Fin 2 → Fin n, rawCoefficient a S (fun q => π (S q)) := by
    change (∑ S : {S : Fin 2 → Fin n // Function.Injective S},
      rawCoefficient a S.1 (fun q => π (S.1 q))) = _
    rw [← Finset.sum_subtype
      (s := (univ : Finset (Fin 2 → Fin n)).filter Function.Injective)
      (by simp) (fun S => rawCoefficient a S (fun q => π (S q))), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : Function.Injective S
    · simp [hS]
    · simp [rawCoefficient, hS]
  rw [hs, ← Fintype.sum_prod_type (fun p : Fin n × Fin n =>
    rawCoefficient a ![p.1,p.2] ![π p.1,π p.2])]
  symm
  apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n)).symm
  intro p
  congr 1
  funext q
  fin_cases q <;> rfl

/-- Exact two-edge conditional mean of a normalized degree-two layer: for `n ≥ 4`, `r ≠ s` and
`v ≠ w`, the mean of `f` on `π r = v, π s = w` is
`(2 + 4/(n-2) + 2/((n-2)(n-3))) · a(rs, vw) + 2/((n-2)(n-3)) · a(rs, wv)`. -/
theorem degreeTwo_conditional_mean {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ π : Equiv.Perm (Fin n),
      if π r = v ∧ π s = w then coefficientRepresentation a π else 0) /
        (Nat.factorial (n-2) : ℝ) =
      (2 + 4 / ((n-2 : ℕ) : ℝ) +
        2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))) *
          rawCoefficient a ![r,s] ![v,w] +
      (2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))) *
        rawCoefficient a ![r,s] ![w,v] := by
  classical
  have hnum :
      (∑ π : Equiv.Perm (Fin n),
        if π r = v ∧ π s = w then coefficientRepresentation a π else 0) =
      (2 * (Nat.factorial (n-2) : ℝ) + 4 * (Nat.factorial (n-3) : ℝ) +
        2 * (Nat.factorial (n-4) : ℝ)) * rawCoefficient a ![r,s] ![v,w] +
      2 * (Nat.factorial (n-4) : ℝ) * rawCoefficient a ![r,s] ![w,v] := by
    calc
      _ = ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
          if π r = v ∧ π s = w then rawCoefficient a ![i,j] ![π i,π j] else 0 := by
        apply Finset.sum_congr rfl
        intro π _
        rw [degreeTwo_representation_raw_sum]
        split_ifs <;> simp_all
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ π : Equiv.Perm (Fin n),
          if π r = v ∧ π s = w then rawCoefficient a ![i,j] ![π i,π j] else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := degreeTwo_raw_conditional_numerator a ha r s v w hrs hvw
  have hfac3 : (Nat.factorial (n-3) : ℝ) =
      ((n-3 : ℕ) : ℝ) * (Nat.factorial (n-4) : ℝ) := by
    have h := Nat.factorial_succ (n-4)
    rw [show n-4+1 = n-3 by omega] at h
    exact_mod_cast h
  have hfac2 : (Nat.factorial (n-2) : ℝ) =
      ((n-2 : ℕ) : ℝ) * (Nat.factorial (n-3) : ℝ) := by
    have h := Nat.factorial_succ (n-3)
    rw [show n-3+1 = n-2 by omega] at h
    exact_mod_cast h
  have h2 : ((n-2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n-2 ≠ 0)
  have h3 : ((n-3 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n-3 ≠ 0)
  have h4 : (Nat.factorial (n-4) : ℝ) ≠ 0 := by positivity
  rw [hnum, hfac2, hfac3]
  field_simp [h2, h3, h4]


/-- A normalized degree-two layer has zero sum on every one-edge restriction fibre. -/
theorem degreeTwo_one_edge_sum_zero {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a) (r v : Fin n) :
    (∑ π : Equiv.Perm (Fin n), if π r = v then coefficientRepresentation a π else 0) = 0 := by
  classical
  obtain ⟨s, hrs⟩ : ∃ s : Fin n, r ≠ s := by
    by_cases h : r = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro hh
      have hh' := congrArg Fin.val (h.symm.trans hh)
      norm_num at hh'
    · exact ⟨⟨0, by omega⟩, h⟩
  let alpha : ℝ := 2 + 4 / ((n-2 : ℕ) : ℝ) +
    2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))
  let beta : ℝ := 2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))
  have hmean (w : Fin n) :
      (∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then
        coefficientRepresentation a π else 0) / (Nat.factorial (n-2) : ℝ) =
      alpha * rawCoefficient a ![r,s] ![v,w] +
        beta * rawCoefficient a ![r,s] ![w,v] := by
    by_cases hvw : v = w
    · subst w
      have hbad (π : Equiv.Perm (Fin n)) : ¬ (π r = v ∧ π s = v) := by
        intro h
        exact hrs (π.injective (h.1.trans h.2.symm))
      simp [hbad, rawCoefficient]
    · exact degreeTwo_conditional_mean hn a ha r s v w hrs hvw
  have hfirst : (∑ w : Fin n, rawCoefficient a ![r,s] ![v,w]) = 0 := by
    have h := sum_rawCoefficient_target_update a ha.target 1 ![r,s] ![v,v]
    convert h using 1
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    funext q
    fin_cases q <;> simp
  have hsecond : (∑ w : Fin n, rawCoefficient a ![r,s] ![w,v]) = 0 := by
    have h := sum_rawCoefficient_target_update a ha.target 0 ![r,s] ![v,v]
    convert h using 1
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    funext q
    fin_cases q <;> simp
  have hzero :
      (∑ π : Equiv.Perm (Fin n), if π r = v then coefficientRepresentation a π else 0) /
        (Nat.factorial (n-2) : ℝ) = 0 := by
    calc
      _ = ∑ w : Fin n,
          (∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then
            coefficientRepresentation a π else 0) / (Nat.factorial (n-2) : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro π _
        by_cases h : π r = v <;> simp [h]
      _ = ∑ w : Fin n, (alpha * rawCoefficient a ![r,s] ![v,w] +
          beta * rawCoefficient a ![r,s] ![w,v]) := Finset.sum_congr rfl (fun w _ => hmean w)
      _ = 0 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfirst, hsecond]
        ring
  exact (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
/-- A normalized degree-two layer is orthogonal to every constant-plus-linear function
`c + ∑_i A i (π i)`, so the square sum of their sum splits. -/
theorem degreeTwo_layer_square_decomposition {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin n → Fin n → ℝ) :
    (∑ π : Equiv.Perm (Fin n),
      (c + (∑ i : Fin n, A i (π i)) + coefficientRepresentation a π)^2) =
    (∑ π : Equiv.Perm (Fin n), (c + ∑ i : Fin n, A i (π i))^2) +
      ∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2 := by
  classical
  let P := coefficientRepresentation a
  let L : Equiv.Perm (Fin n) → ℝ := fun π => c + ∑ i, A i (π i)
  have h0 (i j : Fin n) : rowFiberSum P i j = 0 :=
    degreeTwo_one_edge_sum_zero hn a ha i j
  have hmean : (∑ π, P π) = 0 := by
    have h := rowFiberSum_row P (⟨0, by omega⟩ : Fin n)
    simp_rw [h0] at h
    simpa using h.symm
  have hmix : (∑ π, P π * L π) = 0 := by
    dsimp [L]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmean,
      rowFiberSum_pairing]
    simp [h0]
  have hp (π : Equiv.Perm (Fin n)) :
      (L π + P π)^2 = L π ^ 2 + 2 * (P π * L π) + P π ^ 2 := by ring
  change (∑ π, (L π + P π)^2) = (∑ π, L π ^ 2) + ∑ π, P π ^ 2
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hmix]
  ring


/-- Gram identity for a normalized degree-two layer: `∑_π f(π)² / (n-2)!` equals
`(2 + 4/(n-2) + 2/((n-2)(n-3))) ∑ a² + 2/((n-2)(n-3)) ∑ a(S, T) a(S, T∘swap)`, where the
last sum pairs each coefficient with the one at the transposed target. -/
theorem degreeTwo_gram_identity {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) /
      (Nat.factorial (n-2) : ℝ) =
    (2 + 4 / ((n-2 : ℕ) : ℝ) + 2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))) *
      (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T ^ 2) +
    (2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))) *
      (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
        a S T * a S (orderedTupleReindex (Equiv.swap (0 : Fin 2) 1) T)) := by
  classical
  let alpha : ℝ := 2 + 4 / ((n-2 : ℕ) : ℝ) +
    2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))
  let beta : ℝ := 2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))
  let flip := Equiv.swap (0 : Fin 2) 1
  have hm (S T : OrderedTuple 2 n) :
      (∑ π : Equiv.Perm (Fin n), permMonomial S T π * coefficientRepresentation a π) /
        (Nat.factorial (n-2) : ℝ) =
      alpha * a S T + beta * a S (orderedTupleReindex flip T) := by
    have hs : S.1 0 ≠ S.1 1 := by
      intro h
      have hh : (0 : Fin 2) = 1 := S.2 h
      omega
    have ht : T.1 0 ≠ T.1 1 := by
      intro h
      have hh : (0 : Fin 2) = 1 := T.2 h
      omega
    have hS : ![S.1 0,S.1 1] = S.1 := by funext q; fin_cases q <;> rfl
    have hT : ![T.1 0,T.1 1] = T.1 := by funext q; fin_cases q <;> rfl
    have hX : ![T.1 1,T.1 0] = (orderedTupleReindex flip T).1 := by
      funext q
      fin_cases q <;> simp [orderedTupleReindex, flip]
    have h := degreeTwo_conditional_mean hn a ha (S.1 0) (S.1 1) (T.1 0) (T.1 1) hs ht
    rw [hS, hT, hX] at h
    simp only [rawCoefficient, dite_eq_left S.2, dite_eq_left T.2,
      dite_eq_left (orderedTupleReindex flip T).2] at h
    change _ = alpha * a S T + beta * a S (orderedTupleReindex flip T) at h
    simp only [permMonomial, Fin.forall_fin_two, ite_mul, one_mul, zero_mul]
    exact h
  have hp (π : Equiv.Perm (Fin n)) :
      coefficientRepresentation a π ^ 2 =
        ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
          a S T * (permMonomial S T π * coefficientRepresentation a π) := by
    calc
      _ = coefficientRepresentation a π * coefficientRepresentation a π := pow_two _
      _ = (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T * permMonomial S T π) *
          coefficientRepresentation a π := rfl
      _ = _ := by simp only [Finset.sum_mul, mul_assoc]
  have hpair :
      (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) =
        ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
          a S T * ∑ π : Equiv.Perm (Fin n),
            permMonomial S T π * coefficientRepresentation a π := by
    simp_rw [hp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.mul_sum]
  rw [hpair]
  simp_rw [Finset.sum_div, mul_div_assoc, hm]
  change (∑ S, ∑ T, a S T * (alpha * a S T + beta * a S (orderedTupleReindex flip T))) = _
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hx (S T : OrderedTuple 2 n) : a S T * (alpha * a S T) = alpha * a S T ^ 2 := by ring
  have hy (S T : OrderedTuple 2 n) :
      a S T * (beta * a S (orderedTupleReindex flip T)) =
        beta * (a S T * a S (orderedTupleReindex flip T)) := by ring
  simp_rw [hx, hy, ← Finset.mul_sum]
  rfl
/-- Lower bound from the Gram identity: `(2 + 4/(n-2)) ∑ a² ≤ ∑_π f(π)² / (n-2)!`. The signed
cross term satisfies `∑ a(S, T) a(S, T∘swap) ≥ -∑ a²`, by expanding
`∑ (a(S, T) + a(S, T∘swap))² ≥ 0`. -/
theorem degreeTwo_gram_lower_bound {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a) :
    (2 + 4 / ((n-2 : ℕ) : ℝ)) *
      (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T ^ 2) ≤
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) /
      (Nat.factorial (n-2) : ℝ) := by
  classical
  let flip := Equiv.swap (0 : Fin 2) 1
  let M : ℝ := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T ^ 2
  let C : ℝ := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
    a S T * a S (orderedTupleReindex flip T)
  let beta : ℝ := 2 / (((n-2 : ℕ) : ℝ) * ((n-3 : ℕ) : ℝ))
  have hflip (S : OrderedTuple 2 n) :
      (∑ T : OrderedTuple 2 n, a S (orderedTupleReindex flip T)^2) =
        ∑ T : OrderedTuple 2 n, a S T ^ 2 :=
    Fintype.sum_equiv (orderedTupleReindexEquiv flip) _ _ (by intro T; rfl)
  have hpos : 0 ≤ ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
      (a S T + a S (orderedTupleReindex flip T))^2 := by positivity
  have hexpand :
      (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n,
        (a S T + a S (orderedTupleReindex flip T))^2) = 2*M+2*C := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hflip]
    change M + 2*C + M = 2*M+2*C
    ring
  rw [hexpand] at hpos
  have hcross : 0 ≤ M+C := by linarith
  have hbeta : 0 ≤ beta := by dsimp [beta]; positivity
  have herr := mul_nonneg hbeta hcross
  rw [degreeTwo_gram_identity hn a ha]
  change (2 + 4 / ((n-2 : ℕ) : ℝ))*M ≤
    (2 + 4 / ((n-2 : ℕ) : ℝ) + beta)*M + beta*C
  nlinarith

/-- The coefficient mass of a normalized degree-two layer is at most `(n-1)(n-2)/2` times its
second moment `E_π[f(π)²]`. -/
theorem degreeTwo_coefficient_mass_le {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a) :
    (∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T ^ 2) ≤
      (((n-1 : ℕ) : ℝ) * ((n-2 : ℕ) : ℝ) / 2) *
        ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (by omega : 0 < n-1)
  have h2 : (0 : ℝ) < (n-2 : ℕ) := by exact_mod_cast (by omega : 0 < n-2)
  have hf : (0 : ℝ) < Nat.factorial (n-2) := by positivity
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (n : ℝ) * ((n-1 : ℕ) : ℝ) * (Nat.factorial (n-2) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    have hf1 := Nat.factorial_succ (n-1)
    rw [show n-1+1=n by omega] at hf1
    have hf2 := Nat.factorial_succ (n-2)
    rw [show n-2+1=n-1 by omega] at hf2
    have hnat : n.factorial = n*(n-1)*(n-2).factorial := by
      rw [hf1, hf2]
      ring
    exact_mod_cast hnat
  have hcoeff : 2 + 4 / ((n-2 : ℕ) : ℝ) = 2*(n : ℝ)/((n-2 : ℕ) : ℝ) := by
    have hcast : ((n-2 : ℕ) : ℝ) = (n : ℝ)-2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num
    field_simp
    rw [hcast]
    ring
  have hlow := degreeTwo_gram_lower_bound hn a ha
  rw [hcoeff] at hlow
  rw [hcard]
  have hpositive : 0 < 2*(n : ℝ)/((n-2 : ℕ) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hpositive).mp
  calc
    _ ≤ (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2) /
        (Nat.factorial (n-2) : ℝ) := hlow
    _ = _ := by
      field_simp [ne_of_gt hnR, ne_of_gt h1, ne_of_gt h2, ne_of_gt hf]


/-- One-coordinate projection inequality on the fibre `π r = v` of `S_{n+1}`: if `G` has zero
sum on the fibre, the sum over the other source/target pairs of the squared sums of `G` on
`π r = v, π i' = j'` is at most `n!/(n-1)` times the sum of `G²` on the fibre. The other points
are enumerated as `swap 0 r (i.succ)` and `swap 0 v (j.succ)`. -/
theorem one_edge_projection_energy_le {n : ℕ} (hn : 2 ≤ n)
    (G : Equiv.Perm (Fin (n+1)) → ℝ) (r v : Fin (n+1))
    (hmean : (∑ π : Equiv.Perm (Fin (n+1)), if π r = v then G π else 0) = 0) :
    (∑ i : Fin n, ∑ j : Fin n,
      (∑ π : Equiv.Perm (Fin (n+1)),
        if π r = v ∧ π (Equiv.swap 0 r i.succ) = Equiv.swap 0 v j.succ
        then G π else 0)^2) ≤
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((n-1 : ℕ) : ℝ) *
      (∑ π : Equiv.Perm (Fin (n+1)), if π r = v then G π ^ 2 else 0) := by
  classical
  let E : (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) :=
    Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight (Equiv.swap 0 r))
  have hfix (w : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : E (w,σ) r = w := by
    simp [E, Equiv.Perm.mul_apply]
  have hfree (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      E (v,σ) (Equiv.swap 0 r i.succ) = Equiv.swap 0 v (σ i).succ := by
    simp [E, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
  have htransport (H : Equiv.Perm (Fin (n+1)) → ℝ) :
      (∑ π : Equiv.Perm (Fin (n+1)), if π r = v then H π else 0) =
        ∑ σ : Equiv.Perm (Fin n), H (E (v,σ)) := by
    rw [← E.sum_comp (fun π => if π r = v then H π else 0), Fintype.sum_prod_type]
    simp_rw [hfix, Finset.sum_ite_irrel]
    simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let g : Equiv.Perm (Fin n) → ℝ := fun σ => G (E (v,σ))
  have hg : (∑ σ, g σ) = 0 := by
    rw [htransport G] at hmean
    exact hmean
  have hpair (i j : Fin n) :
      (∑ π : Equiv.Perm (Fin (n+1)),
        if π r = v ∧ π (Equiv.swap 0 r i.succ) = Equiv.swap 0 v j.succ
        then G π else 0) = rowFiberSum g i j := by
    simp only [ite_and]
    rw [htransport]
    unfold rowFiberSum
    apply Finset.sum_congr rfl
    intro σ _
    have heq : E (v,σ) (Equiv.swap 0 r i.succ) = Equiv.swap 0 v j.succ ↔ σ i = j := by
      rw [hfree, (Equiv.swap 0 v).injective.eq_iff]
      exact Fin.succ_inj
    simp only [heq]
    rfl
  simp_rw [hpair]
  have h := rowFiberSum_energy_le hn g hg
  rw [htransport (fun π => G π ^ 2)]
  exact h

/-- Variance bound for a linear permutation statistic: the variance of `∑_i A i (π i)` under a
uniform `π` is at most `(1/(n-1)) ∑ A²`. Proved by centring `A` in rows and columns. -/
theorem linear_permutation_centered_square_le {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → Fin n → ℝ) :
    (∑ π : Equiv.Perm (Fin n),
      ((∑ i : Fin n, A i (π i)) -
        (∑ i : Fin n, ∑ j : Fin n, A i j)/(n : ℝ))^2) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
    (1 / ((n-1 : ℕ) : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hcenter (f : Fin n → ℝ) :
      (∑ i, (f i - (∑ j, f j)/(n : ℝ))^2) ≤ ∑ i, f i ^ 2 := by
    let m : ℝ := (∑ j, f j)/(n : ℝ)
    have hm : (n : ℝ)*m = ∑ j, f j := by dsimp [m]; field_simp
    have heq : (∑ i, (f i-m)^2) =
        (∑ i, f i ^ 2) - 2*m*(∑ i, f i) + (n : ℝ)*m^2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hx (i : Fin n) : 2 * f i * m = (2*m)*f i := by ring
      simp_rw [hx, ← Finset.mul_sum]
      simp [nsmul_eq_mul]
    change (∑ i, (f i-m)^2) ≤ _
    rw [heq, ← hm]
    nlinarith [mul_nonneg (le_of_lt hnR) (sq_nonneg m)]
  let R : Fin n → ℝ := fun i => (∑ j, A i j)/(n : ℝ)
  let B : Fin n → Fin n → ℝ := fun i j => A i j - R i
  have hrowB (i : Fin n) : (∑ j, B i j) = 0 := by
    simp only [B, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [R]
    field_simp
    ring
  let C : Fin n → ℝ := fun j => (∑ i, B i j)/(n : ℝ)
  let D : Fin n → Fin n → ℝ := fun i j => B i j - C j
  have hsumC : (∑ j, C j) = 0 := by
    dsimp [C]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hrowB]
    simp
  have hrowD (i : Fin n) : (∑ j, D i j) = 0 := by
    simp only [D, Finset.sum_sub_distrib, hrowB, hsumC, sub_self]
  have hcolD (j : Fin n) : (∑ i, D i j) = 0 := by
    simp only [D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [C]
    field_simp
    ring
  have hnormB : (∑ i, ∑ j, B i j ^ 2) ≤ ∑ i, ∑ j, A i j ^ 2 := by
    exact Finset.sum_le_sum (fun i _ => hcenter (A i))
  have hnormD : (∑ i, ∑ j, D i j ^ 2) ≤ ∑ i, ∑ j, B i j ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => B i j ^ 2)]
    exact Finset.sum_le_sum (fun j _ => hcenter (fun i => B i j))
  have heval (π : Equiv.Perm (Fin n)) :
      (∑ i, A i (π i)) - (∑ i, ∑ j, A i j)/(n : ℝ) =
        ∑ i, D i (π i) := by
    simp only [D, B, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp π C, hsumC]
    simp only [sub_zero]
    rw [show (∑ i, R i) = (∑ i, ∑ j, A i j)/(n : ℝ) from
      (Finset.sum_div _ _ _).symm]
  simp_rw [heval]
  have hmoment := Slice.SymmetricGroup.DegreeOneBridge.degreeOne_global_sq_formula
    hn (fun π => ∑ i, D i (π i)) 0 D (fun π => by simp) hrowD hcolD
  rw [hmoment]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
  exact mul_le_mul_of_nonneg_left (hnormD.trans hnormB) (by positivity)
/-- The variance bound of `linear_permutation_centered_square_le` on the fibre `π r = v` of
`S_{n+1}`, centred at the explicit fibre mean `c + A r v + (1/n) ∑ A` over the other entries. -/
theorem one_edge_linear_centered_square_le {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n+1) → Fin (n+1) → ℝ) (c : ℝ) (r v : Fin (n+1)) :
    (∑ π : Equiv.Perm (Fin (n+1)),
      if π r = v then
        (c + (∑ i : Fin (n+1), A i (π i)) -
          (c + A r v + (∑ i : Fin n, ∑ j : Fin n,
            A (Equiv.swap 0 r i.succ) (Equiv.swap 0 v j.succ))/(n : ℝ)))^2
      else 0) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
    (1 / ((n-1 : ℕ) : ℝ)) *
      ∑ i : Fin (n+1), ∑ j : Fin (n+1), A i j ^ 2 := by
  classical
  let E : (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) :=
    Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight (Equiv.swap 0 r))
  have hfix (w : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : E (w,σ) r = w := by
    simp [E, Equiv.Perm.mul_apply]
  have hfree (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      E (v,σ) (Equiv.swap 0 r i.succ) = Equiv.swap 0 v (σ i).succ := by
    simp [E, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
  have htransport (H : Equiv.Perm (Fin (n+1)) → ℝ) :
      (∑ π : Equiv.Perm (Fin (n+1)), if π r = v then H π else 0) =
        ∑ σ : Equiv.Perm (Fin n), H (E (v,σ)) := by
    rw [← E.sum_comp (fun π => if π r = v then H π else 0), Fintype.sum_prod_type]
    simp_rw [hfix, Finset.sum_ite_irrel]
    simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let B : Fin n → Fin n → ℝ := fun i j =>
    A (Equiv.swap 0 r i.succ) (Equiv.swap 0 v j.succ)
  have heval (σ : Equiv.Perm (Fin n)) :
      (∑ i : Fin (n+1), A i (E (v,σ) i)) = A r v + ∑ i : Fin n, B i (σ i) := by
    rw [← Equiv.sum_comp (Equiv.swap (0 : Fin (n+1)) r)
      (fun i => A i (E (v,σ) i)), Fin.sum_univ_succ]
    simp only [Equiv.swap_apply_left, hfix, hfree]
    rfl
  have hrestrict (f : Fin (n+1) → ℝ) (hf : ∀ i, 0 ≤ f i) (t : Fin (n+1)) :
      (∑ i : Fin n, f (Equiv.swap 0 t i.succ)) ≤ ∑ i : Fin (n+1), f i := by
    have h := Equiv.sum_comp (Equiv.swap (0 : Fin (n+1)) t) f
    rw [Fin.sum_univ_succ] at h
    simp only [Equiv.swap_apply_left] at h
    linarith [hf t]
  have hmass : (∑ i : Fin n, ∑ j : Fin n, B i j ^ 2) ≤
      ∑ i : Fin (n+1), ∑ j : Fin (n+1), A i j ^ 2 := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin (n+1), A (Equiv.swap 0 r i.succ) j ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact hrestrict (fun j => A (Equiv.swap 0 r i.succ) j ^ 2)
          (fun j => sq_nonneg _) v
      _ ≤ _ := hrestrict (fun i => ∑ j : Fin (n+1), A i j ^ 2) (by intro i; positivity) r
  rw [htransport]
  have hpoint (σ : Equiv.Perm (Fin n)) :
      (c + (∑ i : Fin (n+1), A i (E (v,σ) i)) -
        (c + A r v + (∑ i : Fin n, ∑ j : Fin n, B i j)/(n : ℝ)))^2 =
      ((∑ i : Fin n, B i (σ i)) -
        (∑ i : Fin n, ∑ j : Fin n, B i j)/(n : ℝ))^2 := by
    rw [heval]
    ring
  change (∑ σ, (c + (∑ i, A i (E (v,σ) i)) -
    (c + A r v + (∑ i, ∑ j, B i j)/(n : ℝ)))^2) / _ ≤ _
  simp_rw [hpoint]
  exact (linear_permutation_centered_square_le hn B).trans
    (mul_le_mul_of_nonneg_left hmass (by positivity))


/-- If `F = c + ∑_i A i (π i) + f`, with `A` doubly normalized and `f` a normalized degree-two
layer, has global and one-edge conditional second moments at most `ε`, then the conditional
second moment of `f` on `π r = v` is at most `5ε`. -/
theorem degreeTwo_conditional_square_le_five {n : ℕ} (hn : 3 ≤ n)
    (a : CoefficientArray 2 (n+1)) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin (n+1) → Fin (n+1) → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (r v : Fin (n+1)) {epsilon : ℝ}
    (hglobal :
      (∑ π : Equiv.Perm (Fin (n+1)),
        (c + (∑ i, A i (π i)) + coefficientRepresentation a π)^2) /
        (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) ≤ epsilon)
    (hlocal :
      (∑ π : Equiv.Perm (Fin (n+1)),
        if π r = v then (c + (∑ i, A i (π i)) + coefficientRepresentation a π)^2 else 0) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ epsilon) :
    (∑ π : Equiv.Perm (Fin (n+1)),
      if π r = v then coefficientRepresentation a π ^ 2 else 0) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 5*epsilon := by
  classical
  let g := coefficientRepresentation a
  let L : Equiv.Perm (Fin (n+1)) → ℝ := fun π => c + ∑ i, A i (π i)
  let F : Equiv.Perm (Fin (n+1)) → ℝ := fun π => L π + g π
  let mu : ℝ := c + A r v +
    (∑ i : Fin n, ∑ j : Fin n, A (Equiv.swap 0 r i.succ) (Equiv.swap 0 v j.succ))/(n : ℝ)
  let U : Finset (Equiv.Perm (Fin (n+1))) := univ.filter (fun π => π r = v)
  let K : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hK : 0 < K := by dsimp [K]; positivity
  have heps : 0 ≤ epsilon := (by positivity : 0 ≤
    (∑ π : Equiv.Perm (Fin (n+1)),
      (c + (∑ i, A i (π i)) + coefficientRepresentation a π)^2) /
      (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ)).trans hglobal
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpR : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (by omega : 0 < n-1)
  have hLglobal :
      (∑ π, L π ^ 2) / (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) ≤ epsilon := by
    apply le_trans _ hglobal
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [degreeTwo_layer_square_decomposition (by omega) a ha]
    change (∑ π, L π ^ 2) ≤ (∑ π, L π ^ 2) + ∑ π, g π ^ 2
    exact le_add_of_nonneg_right (by positivity)
  have hM : (∑ i, ∑ j, A i j ^ 2) ≤ (n : ℝ)*epsilon := by
    have h := Slice.SymmetricGroup.DegreeOneBridge.degreeOne_global_sq_formula
      (by omega : 2 ≤ n+1) L c A (fun π => rfl) hrow hcol
    rw [h] at hLglobal
    simp only [Nat.add_sub_cancel] at hLglobal
    have hh : (∑ i, ∑ j, A i j ^ 2)/(n : ℝ) ≤ epsilon := by
      have heq : (1/(n : ℝ))*(∑ i, ∑ j, A i j ^ 2) =
          (∑ i, ∑ j, A i j ^ 2)/(n : ℝ) := by ring
      rw [heq] at hLglobal
      nlinarith only [hLglobal, sq_nonneg c]
    have hmul := (div_le_iff₀ hnR).mp hh
    nlinarith only [hmul]
  have hratio : (n : ℝ)/((n-1 : ℕ) : ℝ) ≤ 3/2 := by
    apply (div_le_iff₀ hpR).mpr
    have hcast : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n))
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hcast, hn3]
  have hLlocal : (∑ π ∈ U, (L π-mu)^2)/K ≤ (3/2)*epsilon := by
    have h := one_edge_linear_centered_square_le (by omega : 2 ≤ n) A c r v
    change (∑ π, if π r = v then (L π-mu)^2 else 0)/K ≤
      (1/((n-1 : ℕ) : ℝ))*(∑ i, ∑ j, A i j ^ 2) at h
    change (∑ π ∈ univ.filter (fun π => π r = v), (L π-mu)^2)/K ≤ _
    rw [Finset.sum_filter]
    apply h.trans
    calc
      _ ≤ (1/((n-1 : ℕ) : ℝ))*((n : ℝ)*epsilon) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = ((n : ℝ)/((n-1 : ℕ) : ℝ))*epsilon := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio heps
  have hF : (∑ π ∈ U, F π ^ 2)/K ≤ epsilon := by
    change (∑ π ∈ univ.filter (fun π => π r = v), F π ^ 2)/K ≤ _
    rw [Finset.sum_filter]
    exact hlocal
  have hzero : (∑ π ∈ U, g π) = 0 := by
    change (∑ π ∈ univ.filter (fun π => π r = v), g π) = 0
    rw [Finset.sum_filter]
    exact degreeTwo_one_edge_sum_zero (by omega) a ha r v
  have hshift : (∑ π ∈ U, g π ^ 2) ≤ ∑ π ∈ U, (g π+mu)^2 := by
    have heq (π : Equiv.Perm (Fin (n+1))) :
        (g π+mu)^2 = g π ^ 2 + (2*mu)*g π + mu^2 := by ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hzero]
    have hp : 0 ≤ ∑ _π ∈ U, mu^2 := by positivity
    linarith only [hp]
  have hpoint (π : Equiv.Perm (Fin (n+1))) :
      (g π+mu)^2 ≤ 2*(F π)^2 + 2*(L π-mu)^2 := by
    have heq : F π = L π + g π := rfl
    nlinarith only [heq, sq_nonneg (F π+(L π-mu))]
  have hsum : (∑ π ∈ U, g π ^ 2) ≤
      2*(∑ π ∈ U, F π ^ 2) + 2*(∑ π ∈ U, (L π-mu)^2) := by
    apply hshift.trans
    have h := Finset.sum_le_sum (fun π (_ : π ∈ U) => hpoint π)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h
  have havg := div_le_div_of_nonneg_right hsum (le_of_lt hK)
  have heq : (2*(∑ π ∈ U, F π ^ 2) + 2*(∑ π ∈ U, (L π-mu)^2))/K =
      2*((∑ π ∈ U, F π ^ 2)/K) + 2*((∑ π ∈ U, (L π-mu)^2)/K) := by ring
  rw [heq] at havg
  change (∑ π, if π r = v then g π ^ 2 else 0)/K ≤ _
  rw [← Finset.sum_filter]
  change (∑ π ∈ U, g π ^ 2)/K ≤ _
  linarith only [havg, hF, hLlocal]

/-- The crossed tail `∑_{i,j} a(r i', j' v)²` over the other points is at most the total
coefficient mass, since it selects distinct coefficients. -/
theorem degreeTwo_crossed_tail_mass_le {n : ℕ}
    (a : CoefficientArray 2 (n+1)) (r v : Fin (n+1)) :
    (∑ i : Fin n, ∑ j : Fin n,
      rawCoefficient a ![r,Equiv.swap 0 r i.succ] ![Equiv.swap 0 v j.succ,v] ^ 2) ≤
      ∑ S : OrderedTuple 2 (n+1), ∑ T : OrderedTuple 2 (n+1), a S T ^ 2 := by
  classical
  have hne (t : Fin (n+1)) (i : Fin n) : t ≠ Equiv.swap 0 t i.succ := by
    intro h
    have h' := congrArg (Equiv.swap 0 t) h
    simp only [Equiv.swap_apply_right, Equiv.swap_apply_self] at h'
    exact Fin.succ_ne_zero i h'.symm
  let S : Fin n → OrderedTuple 2 (n+1) := fun i =>
    ⟨![r,Equiv.swap 0 r i.succ], injectiveTwo_vector (hne r i)⟩
  let T : Fin n → OrderedTuple 2 (n+1) := fun j =>
    ⟨![Equiv.swap 0 v j.succ,v], injectiveTwo_vector (Ne.symm (hne v j))⟩
  have hS : Function.Injective S := by
    intro i j h
    have hh := congrArg (fun U : OrderedTuple 2 (n+1) => U.1 1) h
    exact Fin.succ_injective n ((Equiv.swap 0 r).injective hh)
  have hT : Function.Injective T := by
    intro i j h
    have hh := congrArg (fun U : OrderedTuple 2 (n+1) => U.1 0) h
    exact Fin.succ_injective n ((Equiv.swap 0 v).injective hh)
  have heval (i j : Fin n) :
      rawCoefficient a ![r,Equiv.swap 0 r i.succ] ![Equiv.swap 0 v j.succ,v] = a (S i) (T j) := by
    change rawCoefficient a (S i).1 (T j).1 = _
    simp only [rawCoefficient, dite_eq_left (S i).2, dite_eq_left (T j).2]
    rfl
  simp_rw [heval]
  calc
    _ ≤ ∑ i : Fin n, ∑ U : OrderedTuple 2 (n+1), a (S i) U ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_injOn T hT.injOn (Finset.subset_univ _)
        (fun j _ => le_rfl) (fun U _ _ => sq_nonneg _)
    _ ≤ _ :=
      Finset.sum_le_sum_of_injOn S hS.injOn (Finset.subset_univ _)
        (fun i _ => le_rfl) (by intro U _ _; positivity)
/-- If `f` has conditional second moment at most `5ε` on `π r = v`, the sum over the other
source/target pairs of the squared two-edge conditional means of `f` is at most `6(n+1)ε`. -/
theorem degreeTwo_joint_means_sq_le {n : ℕ} (hn : 3 ≤ n)
    (a : CoefficientArray 2 (n+1)) (ha : IsNormalizedRepresentation a)
    (r v : Fin (n+1)) {epsilon : ℝ}
    (hlocal :
      (∑ π : Equiv.Perm (Fin (n+1)),
        if π r = v then coefficientRepresentation a π ^ 2 else 0) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 5*epsilon) :
    (∑ i : Fin n, ∑ j : Fin n,
      ((∑ π : Equiv.Perm (Fin (n+1)),
        if π r = v ∧ π (Equiv.swap 0 r i.succ) = Equiv.swap 0 v j.succ
        then coefficientRepresentation a π else 0)/(Nat.factorial (n-1) : ℝ))^2) ≤
      6*(n+1 : ℝ)*epsilon := by
  classical
  let K : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let Q : ℝ := Nat.factorial (n-1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hp : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (by omega : 0 < n-1)
  have hKeq : K = (n : ℝ)*Q := by
    dsimp [K,Q]
    rw [Fintype.card_perm, Fintype.card_fin]
    have h := Nat.factorial_succ (n-1)
    rw [show n-1+1=n by omega] at h
    exact_mod_cast h
  have heps : 0 ≤ epsilon := by
    have hnonneg : 0 ≤
        (∑ π : Equiv.Perm (Fin (n+1)),
          if π r = v then coefficientRepresentation a π ^ 2 else 0)/K := by positivity
    change _ / K ≤ _ at hlocal
    linarith only [hnonneg,hlocal]
  have hproj := one_edge_projection_energy_le (by omega : 2 ≤ n)
    (coefficientRepresentation a) r v (degreeTwo_one_edge_sum_zero (by omega) a ha r v)
  have hsum := (div_le_iff₀ hK).mp hlocal
  have hbound := hproj.trans (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ K/((n-1 : ℕ) : ℝ)))
  simp_rw [div_pow, ← Finset.sum_div]
  have hdiv := div_le_div_of_nonneg_right hbound (by positivity : 0 ≤ Q^2)
  change _ / Q^2 ≤ _
  apply hdiv.trans
  have hnorm : (K/((n-1 : ℕ) : ℝ)*(5*epsilon*K))/Q^2 =
      (5*(n : ℝ)^2/((n-1 : ℕ) : ℝ))*epsilon := by
    rw [hKeq]
    field_simp
  rw [hnorm]
  apply mul_le_mul_of_nonneg_right _ heps
  apply (div_le_iff₀ hp).mpr
  have hcast : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n))
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [hcast,hn3,sq_nonneg ((n : ℝ)-3)]

/-- The singleton tail `(4/(n+1)) ∑_{i,j} a(r i', v j')²` over the other points is at most
`14ε`, given the global second-moment bound `ε` and the one-edge bound `5ε` for `f`. -/
theorem degreeTwo_prefix_tail_le_fourteen {n : ℕ} (hn : 3 ≤ n)
    (a : CoefficientArray 2 (n+1)) (ha : IsNormalizedRepresentation a)
    (r v : Fin (n+1)) {epsilon : ℝ}
    (hglobal : (∑ π : Equiv.Perm (Fin (n+1)), coefficientRepresentation a π ^ 2) /
      (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) ≤ epsilon)
    (hlocal : (∑ π : Equiv.Perm (Fin (n+1)),
      if π r = v then coefficientRepresentation a π ^ 2 else 0) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 5*epsilon) :
    (4/(n+1 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n,
      rawCoefficient a ![r,Equiv.swap 0 r i.succ] ![v,Equiv.swap 0 v j.succ] ^ 2) ≤
      14*epsilon := by
  classical
  let B : Fin n → Fin n → ℝ := fun i j =>
    rawCoefficient a ![r,Equiv.swap 0 r i.succ] ![v,Equiv.swap 0 v j.succ]
  let D : Fin n → Fin n → ℝ := fun i j =>
    rawCoefficient a ![r,Equiv.swap 0 r i.succ] ![Equiv.swap 0 v j.succ,v]
  let H : Fin n → Fin n → ℝ := fun i j =>
    (∑ π : Equiv.Perm (Fin (n+1)),
      if π r = v ∧ π (Equiv.swap 0 r i.succ) = Equiv.swap 0 v j.succ
      then coefficientRepresentation a π else 0)/(Nat.factorial (n-1) : ℝ)
  let p : ℝ := (n-1 : ℕ)
  let q : ℝ := (n-2 : ℕ)
  let beta : ℝ := 2/(p*q)
  let alpha : ℝ := 2+4/p+beta
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast (by omega : 2 ≤ n-1)
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (by omega : 1 ≤ n-2)
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hq]
  have ha2 : 2 ≤ alpha := by
    have hb : 0 ≤ beta := by dsimp [beta]; positivity
    have h4 : 0 ≤ (4:ℝ)/p := by positivity
    dsimp [alpha]
    linarith only [hb,h4]
  have heps : 0 ≤ epsilon := (by positivity : 0 ≤
    (∑ π : Equiv.Perm (Fin (n+1)), coefficientRepresentation a π ^ 2) /
      (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ)).trans hglobal
  have hne (t : Fin (n+1)) (i : Fin n) : t ≠ Equiv.swap 0 t i.succ := by
    intro h
    have hh := congrArg (Equiv.swap 0 t) h
    simp only [Equiv.swap_apply_right,Equiv.swap_apply_self] at hh
    exact Fin.succ_ne_zero i hh.symm
  have hformula (i j : Fin n) : H i j = alpha*B i j+beta*D i j := by
    have h := degreeTwo_conditional_mean (by omega) a ha r
      (Equiv.swap 0 r i.succ) v (Equiv.swap 0 v j.succ) (hne r i) (hne v j)
    simpa only [show n+1-2=n-1 by omega, show n+1-3=n-2 by omega] using h
  have hH : (∑ i, ∑ j, H i j ^ 2) ≤ 6*(n+1 : ℝ)*epsilon :=
    degreeTwo_joint_means_sq_le hn a ha r v hlocal
  have hD : (∑ i, ∑ j, D i j ^ 2) ≤ ((n : ℝ)*p/2)*epsilon := by
    have h := degreeTwo_coefficient_mass_le (by omega) a ha
    simp only [Nat.add_sub_cancel, show n+1-2=n-1 by omega] at h
    exact (degreeTwo_crossed_tail_mass_le a r v).trans
      (h.trans (mul_le_mul_of_nonneg_left hglobal (by positivity)))
  have hpoint (i j : Fin n) : B i j ^ 2 ≤ (H i j ^ 2+beta^2*D i j ^ 2)/2 := by
    have heq : alpha*B i j = H i j-beta*D i j := by linarith only [hformula i j]
    have hsq := congrArg (fun x : ℝ => x^2) heq
    have ha4 : 4 ≤ alpha^2 := by nlinarith only [ha2]
    have hm := mul_le_mul_of_nonneg_right ha4 (sq_nonneg (B i j))
    nlinarith only [hsq,hm,sq_nonneg (H i j+beta*D i j)]
  have hsum : (∑ i, ∑ j, B i j ^ 2) ≤
      ((∑ i, ∑ j, H i j ^ 2)+beta^2*(∑ i, ∑ j, D i j ^ 2))/2 := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) => hpoint i j))
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have htotal : (∑ i, ∑ j, B i j ^ 2) ≤
      (6*(n+1 : ℝ)*epsilon+beta^2*(((n : ℝ)*p/2)*epsilon))/2 := by
    apply hsum.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add hH (mul_le_mul_of_nonneg_left hD (sq_nonneg beta))
  have hbudget : beta^2*(n : ℝ)*p/(n+1 : ℝ) ≤ 2 := by
    have hq2 : 1 ≤ q^2 := by nlinarith only [hq]
    have hden : 2 ≤ p*q^2 := by
      calc
        2 ≤ p := hp
        _ = p*1 := by ring
        _ ≤ p*q^2 := mul_le_mul_of_nonneg_left hq2 (le_of_lt hp0)
    have hfac : 4/(p*q^2) ≤ 2 := by
      apply (div_le_iff₀ (by positivity : 0 < p*q^2)).mpr
      linarith only [hden]
    have hrat : (n : ℝ)/(n+1 : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n+1 : ℝ))).mpr
      linarith
    have heq : beta^2*(n : ℝ)*p/(n+1 : ℝ) =
        (4/(p*q^2))*((n : ℝ)/(n+1 : ℝ)) := by
      dsimp [beta]
      field_simp
      norm_num
    rw [heq]
    calc
      _ ≤ 2*((n : ℝ)/(n+1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      _ ≤ 2*1 := mul_le_mul_of_nonneg_left hrat (by norm_num)
      _ = 2 := by ring
  change (4/(n+1 : ℝ))*(∑ i, ∑ j, B i j ^ 2) ≤ _
  apply (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 4/(n+1 : ℝ))).trans
  have heq : (4/(n+1 : ℝ)) *
      ((6*(n+1 : ℝ)*epsilon+beta^2*(((n : ℝ)*p/2)*epsilon))/2) =
      12*epsilon+(beta^2*(n : ℝ)*p/(n+1 : ℝ))*epsilon := by
    field_simp
    ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_right hbudget heps
  linarith only [h]


open Slice.SymmetricGroup

/-- The degree-two layer of the analytic influence at the singleton pair `((r), (v))` equals the
tail `(4/(n+1)) ∑_{i,j} a(r i', v j')²` over the other points. -/
theorem degreeTwo_singleton_influence_eq_raw_tail {n : ℕ}
    (a : CoefficientArray 2 (n+1)) (r v : Fin (n+1)) :
    permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
      (orderedTupleSingleton r) (orderedTupleSingleton v) =
    (4/(n+1 : ℝ))*(∑ i : Fin n, ∑ j : Fin n,
      rawCoefficient a ![r,Equiv.swap 0 r i.succ] ![v,Equiv.swap 0 v j.succ] ^ 2) := by
  classical
  have hne (t : Fin (n+1)) (i : Fin n) : t ≠ Equiv.swap 0 t i.succ := by
    intro h
    have hh := congrArg (Equiv.swap 0 t) h
    simp only [Equiv.swap_apply_right,Equiv.swap_apply_self] at hh
    exact Fin.succ_ne_zero i hh.symm
  let S : Fin (n+1) → Fin n → OrderedTuple 2 (n+1) := fun t i =>
    ⟨![t,Equiv.swap 0 t i.succ],injectiveTwo_vector (hne t i)⟩
  have hS (t : Fin (n+1)) : Function.Injective (S t) := by
    intro i j h
    have hh := congrArg (fun U : OrderedTuple 2 (n+1) => U.1 1) h
    exact Fin.succ_injective n ((Equiv.swap 0 t).injective hh)
  have hp (t : Fin (n+1)) (U : OrderedTuple 2 (n+1)) :
      orderedTuplePrefixPart (by decide : 1 ≤ 2) U = orderedTupleSingleton t ↔ U.1 0 = t := by
    constructor
    · intro h
      exact congrArg (fun R : OrderedTuple 1 (n+1) => R.1 0) h
    · intro h
      apply Subtype.ext
      funext q
      fin_cases q
      exact h
  have hsurj (t : Fin (n+1)) (U : OrderedTuple 2 (n+1)) (hU : U.1 0 = t) :
      ∃ i : Fin n, S t i = U := by
    rcases Fin.eq_zero_or_eq_succ (Equiv.swap 0 t (U.1 1)) with hzero | ⟨i,hi⟩
    · have hz := congrArg (Equiv.swap 0 t) hzero
      simp only [Equiv.swap_apply_self,Equiv.swap_apply_left] at hz
      have hh : (0 : Fin 2) = 1 := U.2 (hU.trans hz.symm)
      omega
    · refine ⟨i, ?_⟩
      apply Subtype.ext
      funext q
      fin_cases q
      · exact hU.symm
      · have hh := congrArg (Equiv.swap 0 t) hi
        simp only [Equiv.swap_apply_self] at hh
        exact hh.symm
  let e : (Fin n × Fin n) → (OrderedTuple 2 (n+1) × OrderedTuple 2 (n+1)) :=
    fun p => (S r p.1,S v p.2)
  have he : Function.Injective e := by
    intro p q h
    exact Prod.ext (hS r (congrArg Prod.fst h)) (hS v (congrArg Prod.snd h))
  have hsum :
      (∑ p : Fin n × Fin n, a (S r p.1) (S v p.2)^2) =
      ∑ P : OrderedTuple 2 (n+1) × OrderedTuple 2 (n+1),
        if orderedTuplePrefixPart (by decide : 1 ≤ 2) P.1 = orderedTupleSingleton r ∧
          orderedTuplePrefixPart (by decide : 1 ≤ 2) P.2 = orderedTupleSingleton v
        then a P.1 P.2 ^ 2 else 0 := by
    apply Fintype.sum_of_injective e he
    · intro P hP
      by_cases h : orderedTuplePrefixPart (by decide : 1 ≤ 2) P.1 = orderedTupleSingleton r ∧
          orderedTuplePrefixPart (by decide : 1 ≤ 2) P.2 = orderedTupleSingleton v
      · obtain ⟨i,hi⟩ := hsurj r P.1 ((hp r P.1).mp h.1)
        obtain ⟨j,hj⟩ := hsurj v P.2 ((hp v P.2).mp h.2)
        exact (hP ⟨(i,j),Prod.ext hi hj⟩).elim
      · simp only [ite_eq_right h]
    · intro p
      have hr : orderedTuplePrefixPart (by decide : 1 ≤ 2) (S r p.1) = orderedTupleSingleton r :=
        (hp r (S r p.1)).mpr rfl
      have hv : orderedTuplePrefixPart (by decide : 1 ≤ 2) (S v p.2) = orderedTupleSingleton v :=
        (hp v (S v p.2)).mpr rfl
      simp only [e,hr,hv,and_self,ite_true]
  have hraw (i j : Fin n) :
      rawCoefficient a ![r,Equiv.swap 0 r i.succ] ![v,Equiv.swap 0 v j.succ] =
        a (S r i) (S v j) := by
    change rawCoefficient a (S r i).1 (S v j).1 = _
    simp only [rawCoefficient,dite_eq_left (S r i).2,dite_eq_left (S v j).2]
    rfl
  rw [influence_eq_prefix_sum]
  norm_num only [Nat.factorial, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
    pow_one, Nat.cast_add, Nat.cast_one]
  simp_rw [hraw]
  simp only [Fintype.sum_prod_type] at hsum
  congr 1
  exact hsum.symm

/-- The degree-two layer of the analytic influence at a singleton pair is at most `14ε` when
`F = c + ∑_i A i (π i) + f` has global and one-edge conditional second moments at most `ε`. -/
theorem degreeTwo_singleton_influence_le_fourteen {n : ℕ} (hn : 3 ≤ n)
    (a : CoefficientArray 2 (n+1)) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin (n+1) → Fin (n+1) → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (r v : Fin (n+1)) {epsilon : ℝ}
    (hglobal :
      (∑ π : Equiv.Perm (Fin (n+1)),
        (c + (∑ i, A i (π i)) + coefficientRepresentation a π)^2) /
        (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) ≤ epsilon)
    (hlocal :
      (∑ π : Equiv.Perm (Fin (n+1)),
        if π r = v then (c + (∑ i, A i (π i)) + coefficientRepresentation a π)^2 else 0) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ epsilon) :
    permAnalyticInfluenceLayer (by decide : 1 ≤ 2) a
      (orderedTupleSingleton r) (orderedTupleSingleton v) ≤ 14*epsilon := by
  classical
  have henergy :
      (∑ π : Equiv.Perm (Fin (n+1)), coefficientRepresentation a π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) ≤ epsilon := by
    apply le_trans _ hglobal
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [degreeTwo_layer_square_decomposition (by omega) a ha c A]
    exact le_add_of_nonneg_left (by positivity)
  rw [degreeTwo_singleton_influence_eq_raw_tail]
  exact degreeTwo_prefix_tail_le_fourteen hn a ha r v henergy
    (degreeTwo_conditional_square_le_five hn a ha c A hrow hcol r v hglobal hlocal)


open Slice.SymmetricGroup.DegreeOneBridge

/-- If `F = c + ∑_i A i (π i) + f`, with `A` doubly normalized and `f` a normalized degree-two
layer, is `ε`-pseudo-random at degree one, then `A i j² ≤ 4ε`. -/
theorem degreeTwo_linear_entry_sq_le_four {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    {epsilon : ℝ}
    (hpr : IsPseudoRandomPerm 1 epsilon
      (fun π => c + (∑ i, A i (π i)) + coefficientRepresentation a π))
    (i j : Fin n) : A i j ^ 2 ≤ 4*epsilon := by
  classical
  let L : Equiv.Perm (Fin n) → ℝ := fun π => c + ∑ i, A i (π i)
  let F : Equiv.Perm (Fin n) → ℝ := fun π => L π + coefficientRepresentation a π
  let U : Finset (Equiv.Perm (Fin n)) := univ.filter (fun π => π i = j)
  let C : ℝ := U.card
  let B : ℝ := (univ.erase j).card
  have hBpos : 0 < B := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : 0 < n-1)
  have hUnonempty : U.Nonempty := by
    refine ⟨Equiv.swap i j, ?_⟩
    simp [U]
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast Finset.card_pos.mpr hUnonempty
  have hcond : (∑ π ∈ U, F π ^ 2)/C ≤ epsilon := by
    have h := hpr (orderedTupleSingleton i) (orderedTupleSingleton j)
    simpa [permCondSq, U, C, orderedTupleSingleton, F, L] using h
  have hcs : (∑ π ∈ U, F π)^2 ≤ C * ∑ π ∈ U, F π ^ 2 := by
    simpa [C] using (sq_sum_le_card_mul_sum_sq (s := U) (f := F))
  have hmean_sq : ((∑ π ∈ U, F π)/C)^2 ≤ epsilon := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hCpos)).mpr
    have hs := (div_le_iff₀ hCpos).mp hcond
    have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hCpos)
    nlinarith only [hcs,hm]
  have hglobal := degreeOne_global_sq_le_of_pseudoRandom (by omega) F hpr
  have hL : (∑ π, L π ^ 2)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ epsilon := by
    apply le_trans _ hglobal
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (∑ π : Equiv.Perm (Fin n), (c+∑ i, A i (π i))^2) ≤
      ∑ π : Equiv.Perm (Fin n), (c+(∑ i, A i (π i))+coefficientRepresentation a π)^2
    rw [degreeTwo_layer_square_decomposition hn a ha c A]
    exact le_add_of_nonneg_right (by positivity)
  have hc : c^2 ≤ epsilon := by
    rw [degreeOne_global_sq_formula (by omega) L c A (fun _ => rfl) hrow hcol] at hL
    exact (le_add_of_nonneg_right (by positivity)).trans hL
  have hzero : (∑ π ∈ U, coefficientRepresentation a π) = 0 := by
    rw [Finset.sum_filter]
    exact degreeTwo_one_edge_sum_zero hn a ha i j
  have hformula : (∑ π ∈ U, F π)/C = c+((B+1)/B)*A i j := by
    have h := degreeOne_conditional_mean (by omega) c A i j hrow hcol
    change (∑ π ∈ U, L π)/C = _ at h
    dsimp [F]
    rw [Finset.sum_add_distrib, hzero, add_zero]
    exact h
  have hlam : 1 ≤ (B+1)/B := by
    apply (le_div_iff₀ hBpos).mpr
    linarith only
  have hlam2 : 1 ≤ ((B+1)/B)^2 := by nlinarith only [hlam]
  have hscaled := mul_le_mul_of_nonneg_right hlam2 (sq_nonneg (A i j))
  rw [hformula] at hmean_sq
  nlinarith only [hscaled, hmean_sq, hc, sq_nonneg (2*c+((B+1)/B)*A i j)]

/-- The analytic influence at the empty pair, `c² + (1/n) ∑ A² + I^A_{∅,∅}[f]`, is at most twice
the second moment of `F = c + ∑_i A i (π i) + f`. -/
theorem degreeTwo_empty_energy_le_twice {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0) :
    c^2 + (1/(n : ℝ))*(∑ i, ∑ j, A i j ^ 2) +
      permAnalyticInfluenceLayer (by decide : 0 ≤ 2) a emptyTuple emptyTuple ≤
    2*((∑ π : Equiv.Perm (Fin n),
      (c+(∑ i, A i (π i))+coefficientRepresentation a π)^2)/
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  classical
  let M : ℝ := ∑ S : OrderedTuple 2 n, ∑ T : OrderedTuple 2 n, a S T ^ 2
  let Q : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π ^ 2)/
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let P : ℝ := ∑ i, ∑ j, A i j ^ 2
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  have hcast1 : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hcast2 : ((n-2 : ℕ) : ℝ) = (n : ℝ)-2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hprefix (S : OrderedTuple 2 n) :
      orderedTuplePrefixPart (by decide : 0 ≤ 2) S = emptyTuple := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  have hI : permAnalyticInfluenceLayer (by decide : 0 ≤ 2) a emptyTuple emptyTuple =
      (4/(n : ℝ)^2)*M := by
    rw [influence_eq_prefix_sum]
    simp only [hprefix, and_self, ite_true]
    norm_num [Nat.factorial, M]
  have hmass : M ≤ (((n-1 : ℕ) : ℝ)*((n-2 : ℕ) : ℝ)/2)*Q :=
    degreeTwo_coefficient_mass_le hn a ha
  have hfac : (4/(n : ℝ)^2)*(((n-1 : ℕ) : ℝ)*((n-2 : ℕ) : ℝ)/2) ≤ 2 := by
    rw [hcast1,hcast2]
    have heq : (4/(n : ℝ)^2)*(((n : ℝ)-1)*((n : ℝ)-2)/2) =
        (2*((n : ℝ)-1)*((n : ℝ)-2))/(n : ℝ)^2 := by ring
    rw [heq]
    apply (div_le_iff₀ (sq_pos_of_pos hn0)).mpr
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hn4]
  have hIbound : permAnalyticInfluenceLayer (by decide : 0 ≤ 2) a emptyTuple emptyTuple ≤ 2*Q := by
    rw [hI]
    calc
      _ ≤ (4/(n : ℝ)^2)*((((n-1 : ℕ) : ℝ)*((n-2 : ℕ) : ℝ)/2)*Q) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = ((4/(n : ℝ)^2)*(((n-1 : ℕ) : ℝ)*((n-2 : ℕ) : ℝ)/2))*Q := by ring
      _ ≤ 2*Q := mul_le_mul_of_nonneg_right hfac (by dsimp [Q]; positivity)
  have hlin : (1/(n : ℝ))*P ≤ (1/((n-1 : ℕ) : ℝ))*P := by
    apply mul_le_mul_of_nonneg_right _ (by dsimp [P]; positivity)
    apply one_div_le_one_div_of_le hp0
    rw [hcast1]
    linarith only
  rw [degreeTwo_layer_square_decomposition hn a ha c A, add_div]
  rw [degreeOne_global_sq_formula (by omega)
    (fun π => c+∑ i, A i (π i)) c A (fun _ => rfl) hrow hcol]
  change c^2+(1/(n : ℝ))*P+_ ≤ 2*(c^2+(1/((n-1 : ℕ) : ℝ))*P+Q)
  have hpos : 0 ≤ (1/((n-1 : ℕ) : ℝ))*P := by dsimp [P]; positivity
  linarith only [hlin,hIbound,hpos,sq_nonneg c]

/-- For a doubly normalized `A`, the contribution of the rows `i ∉ {r, s}` to the sum of
`A i (π i)` over `π r = v, π s = w` is `(n-3)! (A r v + A r w + A s v + A s w)`. -/
theorem linear_two_edge_free_sum {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
      ∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then A i (π i) else 0) =
    (Nat.factorial (n-3) : ℝ)*(A r v+A r w+A s v+A s w) := by
  classical
  have hcount (i : Fin n) (hi : i ∈ ({r,s} : Finset (Fin n))ᶜ) :
      (∑ π : Equiv.Perm (Fin n), if π r = v ∧ π s = w then A i (π i) else 0) =
      (Nat.factorial (n-3) : ℝ) * ∑ z ∈ (univ.erase v).erase w, A i z := by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    let f : Fin n → ℝ := fun z => if z = v then 1 else 0
    let g : Fin n → ℝ := fun z => if z = w then 1 else 0
    have h := sum_perm_prod_of_injective_row ![r,s,i]
      (injectiveThree_vector hrs (Ne.symm hi.1) (Ne.symm hi.2)) ![f,g,A i]
    rw [card_compl_range_injective_three hrs (Ne.symm hi.1) (Ne.symm hi.2)] at h
    simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.prod_univ_zero, mul_one, ← mul_assoc] at h
    change (∑ π : Equiv.Perm (Fin n), f (π r)*g (π s)*A i (π i)) =
      (Nat.factorial (n-3) : ℝ)*
        ∑ J : InjectiveTuple 3 n, f (J.1 0)*g (J.1 1)*A i (J.1 2) at h
    rw [sum_injective_three] at h
    have hp (π : Equiv.Perm (Fin n)) :
        f (π r)*g (π s)*A i (π i) =
        if π r = v ∧ π s = w then A i (π i) else 0 := by
      by_cases hr : π r = v <;> by_cases hs : π s = w <;> simp [f,g,hr,hs]
    simp_rw [hp] at h
    simp only [f, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simp only [g, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_erase,
      Finset.mem_univ] at h
    rw [ite_eq_left ⟨Ne.symm hvw, trivial⟩, one_mul, one_mul] at h
    exact h
  have htarget (i : Fin n) : (∑ z ∈ (univ.erase v).erase w, A i z) = -A i v-A i w := by
    rw [Finset.sum_erase_eq_sub (by simp [Ne.symm hvw]),
      Finset.sum_erase_eq_sub (Finset.mem_univ v), hrow]
    ring
  have hsource (z : Fin n) : (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, A i z) = -A r z-A s z := by
    have h := Finset.sum_compl_add_sum ({r,s} : Finset (Fin n)) (fun i => A i z)
    rw [hcol, Finset.sum_pair hrs] at h
    linarith only [h]
  calc
    _ = ∑ i ∈ ({r,s} : Finset (Fin n))ᶜ,
        (Nat.factorial (n-3) : ℝ)*(∑ z ∈ (univ.erase v).erase w, A i z) :=
      Finset.sum_congr rfl hcount
    _ = _ := by
      simp_rw [htarget]
      rw [← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsource]
      ring

/-- Two-edge conditional mean of a doubly normalized linear statistic: on `π r = v, π s = w` the
mean of `∑_i A i (π i)` is `A r v + A s w + (A r v + A r w + A s v + A s w)/(n-2)`. -/
theorem linear_two_edge_conditional_mean {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    (∑ π : Equiv.Perm (Fin n),
      if π r = v ∧ π s = w then (∑ i, A i (π i)) else 0) /
      (Nat.factorial (n-2) : ℝ) =
    A r v+A s w+(A r v+A r w+A s v+A s w)/((n-2 : ℕ) : ℝ) := by
  classical
  let I : Fin 2 → Fin n := ![r,s]
  have hI : Function.Injective I := injectiveTwo_vector hrs
  let J : InjectiveTuple 2 n := ⟨![v,w], injectiveTwo_vector hvw⟩
  have heq (π : Equiv.Perm (Fin n)) :
      permRestriction I hI π = J ↔ π r = v ∧ π s = w := by
    constructor
    · intro h
      exact ⟨congrArg (fun K : InjectiveTuple 2 n => K.1 0) h,
        congrArg (fun K : InjectiveTuple 2 n => K.1 1) h⟩
    · intro h
      apply Subtype.ext
      funext q
      fin_cases q
      · exact h.1
      · exact h.2
  have hcard : (univ.filter (fun π : Equiv.Perm (Fin n) => π r = v ∧ π s = w)).card =
      Nat.factorial (n-2) := by
    have h := card_permRestriction_fiber I hI J
    rw [show Nat.card (Set.compl (Set.range I)) = n-2 from
      card_compl_range_injective_two hrs] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    simpa only [heq] using h
  let Q : Fin n → ℝ := fun i => ∑ π : Equiv.Perm (Fin n),
    if π r = v ∧ π s = w then A i (π i) else 0
  have hfixed (i z : Fin n) (hi : ∀ π : Equiv.Perm (Fin n), π r = v ∧ π s = w → π i = z) :
      Q i = (Nat.factorial (n-2) : ℝ)*A i z := by
    dsimp [Q]
    have hp (π : Equiv.Perm (Fin n)) :
        (if π r = v ∧ π s = w then A i (π i) else 0) =
        if π r = v ∧ π s = w then A i z else 0 := by
      by_cases h : π r = v ∧ π s = w
      · simp [h,hi π h]
      · simp [h]
    simp_rw [hp]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  have hsum :
      (∑ π : Equiv.Perm (Fin n),
        if π r = v ∧ π s = w then (∑ i, A i (π i)) else 0) = ∑ i, Q i := by
    simp only [Q, ← Finset.sum_comm, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hsplit := Finset.sum_compl_add_sum ({r,s} : Finset (Fin n)) Q
  rw [Finset.sum_pair hrs, hfixed r v (fun _ h => h.1),
    hfixed s w (fun _ h => h.2)] at hsplit
  have hfree := linear_two_edge_free_sum A hrow hcol r s v w hrs hvw
  change (∑ i ∈ ({r,s} : Finset (Fin n))ᶜ, Q i) = _ at hfree
  rw [hfree] at hsplit
  rw [hsum, ← hsplit]
  have hp : 0 < ((n-2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-2)
  have hf : (Nat.factorial (n-2) : ℝ) =
      ((n-2 : ℕ) : ℝ)*(Nat.factorial (n-3) : ℝ) := by
    have h := Nat.factorial_succ (n-3)
    rw [show n-3+1=n-2 by omega] at h
    exact_mod_cast h
  rw [hf]
  field_simp
  ring


/-- If both two-edge conditional means of `f`, on `π r = v, π s = w` and on `π r = w, π s = v`,
are at most `H` in absolute value, then `(2 + 4/(n-2)) |a(rs, vw)| ≤ H`. -/
theorem degreeTwo_entry_le_of_two_conditional_means {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) {H : ℝ}
    (hdiag : |(∑ π : Equiv.Perm (Fin n),
      if π r = v ∧ π s = w then coefficientRepresentation a π else 0) /
      (Nat.factorial (n-2) : ℝ)| ≤ H)
    (hcross : |(∑ π : Equiv.Perm (Fin n),
      if π r = w ∧ π s = v then coefficientRepresentation a π else 0) /
      (Nat.factorial (n-2) : ℝ)| ≤ H) :
    (2+4/((n-2 : ℕ) : ℝ))*|rawCoefficient a ![r,s] ![v,w]| ≤ H := by
  classical
  let x := rawCoefficient a ![r,s] ![v,w]
  let y := rawCoefficient a ![r,s] ![w,v]
  let beta : ℝ := 2/(((n-2 : ℕ) : ℝ)*((n-3 : ℕ) : ℝ))
  let alpha : ℝ := 2+4/((n-2 : ℕ) : ℝ)+beta
  have hb : 0 ≤ beta := by dsimp [beta]; positivity
  have ha0 : 0 ≤ alpha := by dsimp [alpha]; positivity
  have hab : 0 < alpha+beta := by dsimp [alpha]; positivity
  have hgap : 0 ≤ alpha-beta := by
    change 0 ≤ 2+4/((n-2 : ℕ) : ℝ)+beta-beta
    have h : 0 ≤ 4/((n-2 : ℕ) : ℝ) := by positivity
    linarith only [h]
  rw [degreeTwo_conditional_mean hn a ha r s v w hrs hvw] at hdiag
  rw [degreeTwo_conditional_mean hn a ha r s w v hrs (Ne.symm hvw)] at hcross
  change |alpha*x+beta*y| ≤ H at hdiag
  change |alpha*y+beta*x| ≤ H at hcross
  have hid : (alpha+beta)*(alpha-beta)*x =
      alpha*(alpha*x+beta*y)-beta*(alpha*y+beta*x) := by ring
  have hbound : (alpha+beta)*((alpha-beta)*|x|) ≤ (alpha+beta)*H := by
    calc
      _ = |(alpha+beta)*(alpha-beta)*x| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (le_of_lt hab),abs_of_nonneg hgap]
        ring
      _ = |alpha*(alpha*x+beta*y)-beta*(alpha*y+beta*x)| := by rw [hid]
      _ ≤ |alpha*(alpha*x+beta*y)|+|beta*(alpha*y+beta*x)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (alpha*(alpha*x+beta*y)) 0 (beta*(alpha*y+beta*x)))
      _ = alpha*|alpha*x+beta*y|+beta*|alpha*y+beta*x| := by
        rw [abs_mul,abs_mul,abs_of_nonneg ha0,abs_of_nonneg hb]
      _ ≤ alpha*H+beta*H :=
        add_le_add (mul_le_mul_of_nonneg_left hdiag ha0)
          (mul_le_mul_of_nonneg_left hcross hb)
      _ = _ := by ring
  have h := (mul_le_mul_iff_right₀ hab).mp hbound
  change (2+4/((n-2 : ℕ) : ℝ))*|x| ≤ H
  dsimp [alpha] at h
  have heq : 2+4/((n-2 : ℕ) : ℝ)+beta-beta = 2+4/((n-2 : ℕ) : ℝ) := by ring
  rw [heq] at h
  exact h

/-- With both two-edge conditional means bounded by `(4(n-1)/(n-2)) √ε`, the coefficient satisfies
`4 a(rs, vw)² ≤ 16ε`. -/
theorem degreeTwo_full_entry_sq_le_sixteen {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) {epsilon : ℝ}
    (heps : 0 ≤ epsilon)
    (hdiag : |(∑ π : Equiv.Perm (Fin n),
      if π r = v ∧ π s = w then coefficientRepresentation a π else 0) /
      (Nat.factorial (n-2) : ℝ)| ≤
      (4*((n-1 : ℕ) : ℝ)/((n-2 : ℕ) : ℝ))*Real.sqrt epsilon)
    (hcross : |(∑ π : Equiv.Perm (Fin n),
      if π r = w ∧ π s = v then coefficientRepresentation a π else 0) /
      (Nat.factorial (n-2) : ℝ)| ≤
      (4*((n-1 : ℕ) : ℝ)/((n-2 : ℕ) : ℝ))*Real.sqrt epsilon) :
    4*rawCoefficient a ![r,s] ![v,w] ^ 2 ≤ 16*epsilon := by
  have h := degreeTwo_entry_le_of_two_conditional_means hn a ha r s v w hrs hvw hdiag hcross
  let p : ℝ := (n-2 : ℕ)
  have hp : 0 < p := by dsimp [p]; exact_mod_cast (by omega : 0 < n-2)
  have hpred : ((n-1 : ℕ) : ℝ) = p+1 := by
    dsimp [p]
    exact_mod_cast (by omega : n-1=(n-2)+1)
  rw [hpred] at h
  have hfac : (4*(p+1)/p)*Real.sqrt epsilon ≤
      (2+4/p)*(2*Real.sqrt epsilon) := by
    have hdiff : (2+4/p)*(2*Real.sqrt epsilon)-(4*(p+1)/p)*Real.sqrt epsilon =
        (4/p)*Real.sqrt epsilon := by
      field_simp
      ring
    have hpos : 0 ≤ (4/p)*Real.sqrt epsilon := by positivity
    linarith only [hdiff,hpos]
  have habs : |rawCoefficient a ![r,s] ![v,w]| ≤ 2*Real.sqrt epsilon :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < 2+4/p)).mp (h.trans hfac)
  have hsq := mul_self_le_mul_self (abs_nonneg (rawCoefficient a ![r,s] ![v,w])) habs
  rw [← sq, sq_abs] at hsq
  have hsqrt := Real.sq_sqrt heps
  nlinarith only [hsq,hsqrt]


/-- Degree-one pseudo-randomness of `F = c + ∑_i A i (π i) + f` bounds the conditional means of
its lower part: `c² ≤ ε` and `(c + (n/(n-1)) A i j)² ≤ ε`, using that `f` has zero mean on every
one-edge fibre. -/
theorem degreeTwo_lower_conditional_moments_sq_le {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    {epsilon : ℝ}
    (hpr : IsPseudoRandomPerm 1 epsilon
      (fun π => c + (∑ i, A i (π i)) + coefficientRepresentation a π))
    (i j : Fin n) : c^2 ≤ epsilon ∧
      (c+((n : ℝ)/((n-1 : ℕ) : ℝ))*A i j)^2 ≤ epsilon := by
  classical
  let L : Equiv.Perm (Fin n) → ℝ := fun π => c + ∑ i, A i (π i)
  let F : Equiv.Perm (Fin n) → ℝ := fun π => L π + coefficientRepresentation a π
  let U : Finset (Equiv.Perm (Fin n)) := univ.filter (fun π => π i = j)
  let C : ℝ := U.card
  let B : ℝ := (univ.erase j).card
  have hBpos : 0 < B := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : 0 < n-1)
  have hUnonempty : U.Nonempty := by
    refine ⟨Equiv.swap i j, ?_⟩
    simp [U]
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast Finset.card_pos.mpr hUnonempty
  have hcond : (∑ π ∈ U, F π ^ 2)/C ≤ epsilon := by
    have h := hpr (orderedTupleSingleton i) (orderedTupleSingleton j)
    simpa [permCondSq, U, C, orderedTupleSingleton, F, L] using h
  have hcs : (∑ π ∈ U, F π)^2 ≤ C * ∑ π ∈ U, F π ^ 2 := by
    simpa [C] using (sq_sum_le_card_mul_sum_sq (s := U) (f := F))
  have hmean_sq : ((∑ π ∈ U, F π)/C)^2 ≤ epsilon := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hCpos)).mpr
    have hs := (div_le_iff₀ hCpos).mp hcond
    have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hCpos)
    nlinarith only [hcs,hm]
  have hglobal := degreeOne_global_sq_le_of_pseudoRandom (by omega) F hpr
  have hL : (∑ π, L π ^ 2)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ epsilon := by
    apply le_trans _ hglobal
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (∑ π : Equiv.Perm (Fin n), (c+∑ i, A i (π i))^2) ≤
      ∑ π : Equiv.Perm (Fin n), (c+(∑ i, A i (π i))+coefficientRepresentation a π)^2
    rw [degreeTwo_layer_square_decomposition hn a ha c A]
    exact le_add_of_nonneg_right (by positivity)
  have hc : c^2 ≤ epsilon := by
    rw [degreeOne_global_sq_formula (by omega) L c A (fun _ => rfl) hrow hcol] at hL
    exact (le_add_of_nonneg_right (by positivity)).trans hL
  have hzero : (∑ π ∈ U, coefficientRepresentation a π) = 0 := by
    rw [Finset.sum_filter]
    exact degreeTwo_one_edge_sum_zero hn a ha i j
  have hformula : (∑ π ∈ U, F π)/C = c+((B+1)/B)*A i j := by
    have h := degreeOne_conditional_mean (by omega) c A i j hrow hcol
    change (∑ π ∈ U, L π)/C = _ at h
    dsimp [F]
    rw [Finset.sum_add_distrib, hzero, add_zero]
    exact h
  rw [hformula] at hmean_sq
  have hB : B = ((n-1 : ℕ) : ℝ) := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  rw [hB] at hmean_sq
  have hncast : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by
    exact_mod_cast (by omega : n-1+1=n)
  rw [hncast] at hmean_sq
  exact ⟨hc,hmean_sq⟩

/-- Let `F = c + ∑_i A i (π i) + f`, with `A` doubly normalized and `f` a normalized degree-two
layer, be `ε`-pseudo-random at degree one. If `|m| ≤ √ε`, subtracting from `m` the two-edge
conditional mean `c + A r v + A s w + (A r v + A r w + A s v + A s w)/(n-2)` of the lower part
`c + ∑_i A i (π i)` leaves at most `(4(n-1)/(n-2)) √ε`. -/
theorem degreeTwo_lower_subtraction_abs_le {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    {epsilon : ℝ}
    (hpr : IsPseudoRandomPerm 1 epsilon
      (fun π => c+(∑ i, A i (π i))+coefficientRepresentation a π))
    (r s v w : Fin n) (m : ℝ) (hm : |m| ≤ Real.sqrt epsilon) :
    |m-c-(A r v+A s w+(A r v+A r w+A s v+A s w)/((n-2 : ℕ) : ℝ))| ≤
      (4*((n-1 : ℕ) : ℝ)/((n-2 : ℕ) : ℝ))*Real.sqrt epsilon := by
  let p : ℝ := (n-2 : ℕ)
  let q : ℝ := ((n-1 : ℕ) : ℝ)/(n : ℝ)
  let t := Real.sqrt epsilon
  let M : Fin n → Fin n → ℝ := fun i j => c+((n : ℝ)/((n-1 : ℕ) : ℝ))*A i j
  let gamma : ℝ := -1+2*q+4*q/p
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < p := by dsimp [p]; exact_mod_cast (by omega : 0 < n-2)
  have hp1 : ((n-1 : ℕ) : ℝ) = p+1 := by
    dsimp [p]; exact_mod_cast (by omega : n-1=n-2+1)
  have hnp : (n : ℝ) = p+2 := by
    dsimp [p]; exact_mod_cast (by omega : n=n-2+2)
  have hpred : 0 < ((n-1 : ℕ) : ℝ) := by rw [hp1]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqhalf : (1:ℝ)/2 ≤ q := by
    dsimp [q]
    rw [hp1,hnp]
    apply (le_div_iff₀ (by positivity : 0 < p+2)).mpr
    linarith only [hp]
  have hgamma : 0 ≤ gamma := by
    have hpos : 0 ≤ 4*q/p := by positivity
    dsimp [gamma]
    linarith only [hqhalf,hpos]
  have heps : 0 ≤ epsilon :=
    (sq_nonneg c).trans (degreeTwo_lower_conditional_moments_sq_le hn a ha c A hrow hcol hpr r v).1
  have ht : t^2=epsilon := Real.sq_sqrt heps
  have habs (z : ℝ) (hz : z^2 ≤ epsilon) : |z| ≤ t := by
    have ht0 : 0 ≤ t := Real.sqrt_nonneg epsilon
    have hzabs := sq_abs z
    nlinarith only [hz,ht,ht0,hzabs,abs_nonneg z]
  have hc : |c| ≤ t :=
    habs c (degreeTwo_lower_conditional_moments_sq_le hn a ha c A hrow hcol hpr r v).1
  have hM (i j : Fin n) : |M i j| ≤ t :=
    habs _ (degreeTwo_lower_conditional_moments_sq_le hn a ha c A hrow hcol hpr i j).2
  have htwo : |M r v+M s w| ≤ 2*t :=
    (abs_add_le _ _).trans (by linarith only [hM r v,hM s w])
  have hfour : |M r v+M r w+M s v+M s w| ≤ 4*t := by
    calc
      _ ≤ |M r v+M r w+M s v|+|M s w| := abs_add_le _ _
      _ ≤ (|M r v+M r w|+|M s v|)+|M s w| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|M r v|+|M r w|)+|M s v|)+|M s w| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := by linarith only [hM r v,hM r w,hM s v,hM s w]
  have hident :
      m-c-(A r v+A s w+(A r v+A r w+A s v+A s w)/p) =
      (m + (-q)*(M r v+M s w)) +
        (-(q/p))*(M r v+M r w+M s v+M s w)+gamma*c := by
    dsimp [M,gamma,q]
    field_simp
    ring
  change |m-c-(A r v+A s w+(A r v+A r w+A s v+A s w)/p)| ≤ _
  rw [hident]
  have htri :
      |(m+(-q)*(M r v+M s w))+(-(q/p))*(M r v+M r w+M s v+M s w)+gamma*c| ≤
      t+q*(2*t)+(q/p)*(4*t)+gamma*t := by
    calc
      _ ≤ |m+(-q)*(M r v+M s w)+(-(q/p))*(M r v+M r w+M s v+M s w)|+|gamma*c| :=
        abs_add_le _ _
      _ ≤ (|m+(-q)*(M r v+M s w)|+|(-(q/p))*(M r v+M r w+M s v+M s w)|)+|gamma*c| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|m|+|(-q)*(M r v+M s w)|)+|(-(q/p))*(M r v+M r w+M s v+M s w)|)+|gamma*c| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = |m|+q*|M r v+M s w|+(q/p)*|M r v+M r w+M s v+M s w|+gamma*|c| := by
        simp only [abs_mul,abs_neg,abs_of_nonneg hq,abs_of_nonneg hgamma,
          abs_of_nonneg (by positivity : 0 ≤ q/p)]
      _ ≤ _ := add_le_add
        (add_le_add (add_le_add hm (mul_le_mul_of_nonneg_left htwo hq))
          (mul_le_mul_of_nonneg_left hfour (by positivity)))
        (mul_le_mul_of_nonneg_left hc hgamma)
  apply htri.trans_eq
  change t+q*(2*t)+(q/p)*(4*t)+gamma*t = (4*((n-1 : ℕ) : ℝ)/p)*t
  dsimp [gamma,q,t]
  rw [hp1,hnp]
  field_simp
  ring


/-- If `F = c + ∑_i A i (π i) + f` is `ε`-pseudo-random at degree two, every two-edge conditional
mean of the degree-two layer `f` is at most `(4(n-1)/(n-2)) √ε` in absolute value. -/
theorem degreeTwo_conditional_mean_abs_le_of_pseudoRandom {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    {epsilon : ℝ}
    (hpr : IsPseudoRandomPerm 2 epsilon
      (fun π => c+(∑ i, A i (π i))+coefficientRepresentation a π))
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    |(∑ π : Equiv.Perm (Fin n),
      if π r = v ∧ π s = w then coefficientRepresentation a π else 0) /
      (Nat.factorial (n-2) : ℝ)| ≤
      (4*((n-1 : ℕ) : ℝ)/((n-2 : ℕ) : ℝ))*Real.sqrt epsilon := by
  classical
  let I : Fin 2 → Fin n := ![r,s]
  have hI : Function.Injective I := injectiveTwo_vector hrs
  let J : InjectiveTuple 2 n := ⟨![v,w], injectiveTwo_vector hvw⟩
  have heq (π : Equiv.Perm (Fin n)) :
      permRestriction I hI π = J ↔ π r = v ∧ π s = w := by
    constructor
    · intro h
      exact ⟨congrArg (fun K : InjectiveTuple 2 n => K.1 0) h,
        congrArg (fun K : InjectiveTuple 2 n => K.1 1) h⟩
    · intro h
      apply Subtype.ext
      funext q
      fin_cases q
      · exact h.1
      · exact h.2
  have hcard : (univ.filter (fun π : Equiv.Perm (Fin n) => π r = v ∧ π s = w)).card =
      Nat.factorial (n-2) := by
    have h := card_permRestriction_fiber I hI J
    rw [show Nat.card (Set.compl (Set.range I)) = n-2 from
      card_compl_range_injective_two hrs] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    simpa only [heq] using h

  let F : Equiv.Perm (Fin n) → ℝ :=
    fun π => c+(∑ i, A i (π i))+coefficientRepresentation a π
  let U := univ.filter (fun π : Equiv.Perm (Fin n) => π r = v ∧ π s = w)
  let K : ℝ := Nat.factorial (n-2)
  let m : ℝ := (∑ π ∈ U, F π)/K
  have hK : 0 < K := by dsimp [K]; positivity
  have hcond : (∑ π ∈ U, F π ^ 2)/K ≤ epsilon := by
    have h := hpr ⟨![r,s], injectiveTwo_vector hrs⟩ ⟨![v,w], injectiveTwo_vector hvw⟩
    simpa only [permCondSq, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hcard] using h
  have hcs : (∑ π ∈ U, F π)^2 ≤ K*(∑ π ∈ U, F π ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := U) (f := F)
    change _ ≤ (U.card : ℝ)*_ at h
    change U.card = Nat.factorial (n-2) at hcard
    rw [hcard] at h
    exact h
  have hmsq : m^2 ≤ epsilon := by
    dsimp [m]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hK)).mpr
    have hs := (div_le_iff₀ hK).mp hcond
    have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hK)
    nlinarith only [hcs,hm]
  have heps : 0 ≤ epsilon := (sq_nonneg m).trans hmsq
  have hmabs : |m| ≤ Real.sqrt epsilon := by
    have ht := Real.sq_sqrt heps
    have ht0 := Real.sqrt_nonneg epsilon
    have hm2 := sq_abs m
    nlinarith only [hmsq,ht,ht0,hm2,abs_nonneg m]
  have hpr1 : IsPseudoRandomPerm 1 epsilon F := by
    intro S T
    exact permCondSq_le_of_pseudoRandomPerm (by decide : 1 ≤ 2) (by omega) hpr S T
  have hbound := degreeTwo_lower_subtraction_abs_le hn a ha c A hrow hcol hpr1 r s v w m hmabs
  have hlinear := linear_two_edge_conditional_mean (by omega) A hrow hcol r s v w hrs hvw
  rw [← Finset.sum_filter] at hlinear
  have hmean :
      m = c+((∑ π ∈ U, ∑ i, A i (π i))/K)+
        ((∑ π ∈ U, coefficientRepresentation a π)/K) := by
    dsimp [m,F]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,hcard,nsmul_eq_mul]
    dsimp [K]
    field_simp
  have hres :
      (∑ π ∈ U, coefficientRepresentation a π)/K =
      m-c-(A r v+A s w+(A r v+A r w+A s v+A s w)/((n-2 : ℕ) : ℝ)) := by
    change (∑ π ∈ U, ∑ i, A i (π i))/K = _ at hlinear
    rw [hlinear] at hmean
    linarith only [hmean]
  rw [← Finset.sum_filter]
  change |(∑ π ∈ U, coefficientRepresentation a π)/K| ≤ _
  rw [hres]
  exact hbound

/-- If `F = c + ∑_i A i (π i) + f` is `ε`-pseudo-random at degree two, every degree-two
coefficient satisfies `4 a(rs, vw)² ≤ 16ε`. -/
theorem degreeTwo_full_entry_sq_le_of_pseudoRandom {n : ℕ} (hn : 4 ≤ n)
    (a : CoefficientArray 2 n) (ha : IsNormalizedRepresentation a)
    (c : ℝ) (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    {epsilon : ℝ}
    (hpr : IsPseudoRandomPerm 2 epsilon
      (fun π => c+(∑ i, A i (π i))+coefficientRepresentation a π))
    (r s v w : Fin n) (hrs : r ≠ s) (hvw : v ≠ w) :
    4*Slice.SymmetricGroup.AnalyticContraction.rawCoefficient a ![r,s] ![v,w] ^ 2 ≤ 16*epsilon := by
  have heps : 0 ≤ epsilon :=
    (DegreeOneBridge.permCondSq_nonneg
      (fun π => c+(∑ i, A i (π i))+coefficientRepresentation a π)
      ⟨![r,s], injectiveTwo_vector hrs⟩ ⟨![v,w], injectiveTwo_vector hvw⟩).trans
      (hpr ⟨![r,s], injectiveTwo_vector hrs⟩ ⟨![v,w], injectiveTwo_vector hvw⟩)
  exact degreeTwo_full_entry_sq_le_sixteen hn a ha r s v w hrs hvw heps
    (degreeTwo_conditional_mean_abs_le_of_pseudoRandom hn a ha c A hrow hcol hpr r s v w hrs hvw)
    (degreeTwo_conditional_mean_abs_le_of_pseudoRandom hn a ha c A hrow hcol hpr r s w v hrs (Ne.symm hvw))


/-- The analytic influence of the layered representation at a pair of `2`-tuples is at most
`16ε` for an `ε`-pseudo-random `F` of degree at most two. -/
theorem degreeTwo_layered_full_influence_le {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ)
    (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation 2 F a)
    {epsilon : ℝ} (hpr : IsPseudoRandomPerm 2 epsilon F)
    (R V : OrderedTuple 2 n) :
    permAnalyticInfluence 2 a R V ≤ 16*epsilon := by
  classical
  obtain ⟨c,hc⟩ := coefficientRepresentation_zero_eq_constant (a 0)
  let A := degreeOneMatrix (a 1)
  have hrow : ∀ i, ∑ j, A i j = 0 := target_sum_zero_degreeOne (a 1) (hrep.1 1)
  have hcol : ∀ j, ∑ i, A i j = 0 := source_sum_zero_degreeOne (a 1) (hrep.1 1)
  have hf : F = fun π => c+(∑ i, A i (π i))+coefficientRepresentation (a 2) π := by
    funext π
    have h := congrFun hrep.2 π
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Pi.add_apply,Pi.zero_apply] at h
    rw [hc,Slice.SymmetricGroup.coefficientRepresentation_degreeOne] at h
    simpa [A,degreeOneMatrix] using h
  have hpr' : IsPseudoRandomPerm 2 epsilon
      (fun π => c+(∑ i, A i (π i))+coefficientRepresentation (a 2) π) := by
    rw [← hf]
    exact hpr
  have hrs : R.1 0 ≠ R.1 1 := fun h => by have hh := R.2 h; norm_num at hh
  have hvw : V.1 0 ≠ V.1 1 := fun h => by have hh := V.2 h; norm_num at hh
  have h := degreeTwo_full_entry_sq_le_of_pseudoRandom hn (a 2) (hrep.1 2) c A hrow hcol
    hpr' (R.1 0) (R.1 1) (V.1 0) (V.1 1) hrs hvw
  have hvec (S : OrderedTuple 2 n) : (![S.1 0,S.1 1] : Fin 2 → Fin n) = S.1 := by
    funext i
    fin_cases i <;> rfl
  rw [hvec R,hvec V] at h
  have hraw : rawCoefficient (a 2) R.1 V.1 = a 2 R V := by
    simp only [rawCoefficient,dite_eq_left R.2,dite_eq_left V.2]
    rfl
  rw [hraw] at h
  have hp (S : OrderedTuple 2 n) : orderedTuplePrefixPart (le_refl 2) S = S := by
    apply Subtype.ext
    funext i
    rfl
  unfold permAnalyticInfluence
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num only [show ¬ (2:ℕ) ≤ 0 by omega, show ¬ (2:ℕ) ≤ 1 by omega,
    show (2:ℕ) ≤ 2 by omega, dite_false, dite_true, zero_add]
  rw [influence_eq_prefix_sum]
  simp only [hp,Nat.sub_self,pow_zero,div_one,ite_and]
  simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
  norm_num only [Nat.factorial, Nat.reduceAdd,Nat.cast_ofNat]
  exact h
/-- The analytic influence at the empty pair is at most `2ε` for an `ε`-pseudo-random `F` of
degree at most two. -/
theorem degreeTwo_layered_empty_influence_le {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation 2 F a)
    {epsilon : ℝ} (hpr : IsPseudoRandomPerm 2 epsilon F) :
    permAnalyticInfluence 2 a emptyTuple emptyTuple ≤ 2*epsilon := by
  classical
  let c := a 0 emptyTuple emptyTuple
  let A := degreeOneMatrix (a 1)
  have hrow : ∀ i, ∑ j, A i j = 0 := target_sum_zero_degreeOne (a 1) (hrep.1 1)
  have hcol : ∀ j, ∑ i, A i j = 0 := source_sum_zero_degreeOne (a 1) (hrep.1 1)
  have hE (S : OrderedTuple 0 n) : S = emptyTuple := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  let : Unique (OrderedTuple 0 n) := ⟨⟨emptyTuple⟩,hE⟩
  have hc : coefficientRepresentation (a 0) = fun _ => c := by
    funext π
    simp [coefficientRepresentation,hE,permMonomial,c]
  have hf : F = fun π => c+(∑ i, A i (π i))+coefficientRepresentation (a 2) π := by
    funext π
    have h := congrFun hrep.2 π
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Pi.add_apply,Pi.zero_apply] at h
    rw [hc,Slice.SymmetricGroup.coefficientRepresentation_degreeOne] at h
    simpa [A,degreeOneMatrix] using h
  have hpr1 : IsPseudoRandomPerm 1 epsilon F := by
    intro S T
    exact permCondSq_le_of_pseudoRandomPerm (by decide : 1 ≤ 2) (by omega) hpr S T
  have hg := degreeOne_global_sq_le_of_pseudoRandom (by omega) F hpr1
  rw [hf] at hg
  have h := degreeTwo_empty_energy_le_twice hn (a 2) (hrep.1 2) c A hrow hcol
  have hbound := h.trans (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
  have hsplit : permAnalyticInfluence 2 a emptyTuple emptyTuple =
      permAnalyticInfluence 1 a emptyTuple emptyTuple+
      permAnalyticInfluenceLayer (by decide : 0 ≤ 2) (a 2) emptyTuple emptyTuple := by
    unfold permAnalyticInfluence
    rw [Finset.sum_range_succ]
    rfl
  rw [hsplit,degreeOne_analytic_empty_formula]
  exact hbound

/-- The analytic influence at a singleton pair is at most `18ε` for an `ε`-pseudo-random `F` of
degree at most two. -/
theorem degreeTwo_layered_singleton_influence_le {n : ℕ} (hn : 3 ≤ n)
    (F : Equiv.Perm (Fin (n+1)) → ℝ) (a : ∀ k, CoefficientArray k (n+1))
    (hrep : IsLayeredNormalizedRepresentation 2 F a)
    {epsilon : ℝ} (hpr : IsPseudoRandomPerm 2 epsilon F) (r v : Fin (n+1)) :
    permAnalyticInfluence 2 a (orderedTupleSingleton r) (orderedTupleSingleton v) ≤
      18*epsilon := by
  classical
  obtain ⟨c,hc⟩ := coefficientRepresentation_zero_eq_constant (a 0)
  let A := degreeOneMatrix (a 1)
  have hrow : ∀ i, ∑ j, A i j = 0 := target_sum_zero_degreeOne (a 1) (hrep.1 1)
  have hcol : ∀ j, ∑ i, A i j = 0 := source_sum_zero_degreeOne (a 1) (hrep.1 1)
  have hf : F = fun π => c+(∑ i, A i (π i))+coefficientRepresentation (a 2) π := by
    funext π
    have h := congrFun hrep.2 π
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Pi.add_apply,Pi.zero_apply] at h
    rw [hc,Slice.SymmetricGroup.coefficientRepresentation_degreeOne] at h
    simpa [A,degreeOneMatrix] using h
  have hpr' : IsPseudoRandomPerm 2 epsilon
      (fun π => c+(∑ i, A i (π i))+coefficientRepresentation (a 2) π) := by
    rw [← hf]
    exact hpr

  have hpr1 : IsPseudoRandomPerm 1 epsilon
      (fun π => c+(∑ i, A i (π i))+coefficientRepresentation (a 2) π) := by
    intro S T
    exact permCondSq_le_of_pseudoRandomPerm (by decide : 1 ≤ 2) (by omega) hpr' S T
  have hg := degreeOne_global_sq_le_of_pseudoRandom (by omega) _ hpr1
  have hc1 := hpr1 (orderedTupleSingleton r) (orderedTupleSingleton v)
  have hcard := card_permConstraintFiber (orderedTupleSingleton r) (orderedTupleSingleton v)
  simp only [permConstraintFiber,Fintype.card_subtype,orderedTupleSingleton,
    Fin.forall_fin_one,Nat.add_sub_cancel] at hcard
  have hlocal :
      (∑ π : Equiv.Perm (Fin (n+1)), if π r = v then
        (c+(∑ i, A i (π i))+coefficientRepresentation (a 2) π)^2 else 0)/
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ epsilon := by
    simp only [permCondSq,orderedTupleSingleton,Fin.forall_fin_one,hcard] at hc1
    rw [Fintype.card_perm,Fintype.card_fin,← Finset.sum_filter]
    exact hc1
  have hquad := degreeTwo_singleton_influence_le_fourteen hn (a 2) (hrep.1 2)
    c A hrow hcol r v hg hlocal
  have hlin := degreeTwo_linear_entry_sq_le_four (by omega) (a 2) (hrep.1 2)
    c A hrow hcol hpr1 r v
  have hsplit : permAnalyticInfluence 2 a (orderedTupleSingleton r) (orderedTupleSingleton v) =
      permAnalyticInfluence 1 a (orderedTupleSingleton r) (orderedTupleSingleton v)+
      permAnalyticInfluenceLayer (by decide : 1 ≤ 2) (a 2)
        (orderedTupleSingleton r) (orderedTupleSingleton v) := by
    unfold permAnalyticInfluence
    rw [Finset.sum_range_succ]
    rfl
  rw [hsplit,degreeOne_analytic_singleton_eq_entry_sq]
  change A r v ^ 2+_ ≤ _
  linarith only [hlin,hquad]

/-- Degree-two comparison of pseudo-randomness and analytic globalness: every layered normalized
representation of an `ε`-pseudo-random function on `S_n`, `n ≥ 4`, of degree at most two is
`18ε`-analytically global. -/
theorem analyticallyGlobal_degree_two_of_pseudoRandom {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ k, CoefficientArray k n)
    (hrep : IsLayeredNormalizedRepresentation 2 F a)
    {epsilon : ℝ} (hpr : IsPseudoRandomPerm 2 epsilon F) :
    IsAnalyticallyGlobal 2 (18*epsilon) a := by
  classical
  have hpr1 : IsPseudoRandomPerm 1 epsilon F := by
    intro S T
    exact permCondSq_le_of_pseudoRandomPerm (by decide : 1 ≤ 2) (by omega) hpr S T
  let r : Fin n := ⟨0,by omega⟩
  have heps : 0 ≤ epsilon :=
    (permCondSq_nonneg F (orderedTupleSingleton r) (orderedTupleSingleton r)).trans
      (hpr1 (orderedTupleSingleton r) (orderedTupleSingleton r))
  intro s R V
  by_cases hs : s ≤ 2
  · interval_cases s
    · have hE (S : OrderedTuple 0 n) : S = emptyTuple := by
        apply Subtype.ext
        funext i
        exact Fin.elim0 i
      rw [hE R,hE V]
      have h := degreeTwo_layered_empty_influence_le hn F a hrep hpr
      linarith only [h,heps]
    · have hS (S : OrderedTuple 1 n) : S = orderedTupleSingleton (S.1 0) := by
        apply Subtype.ext
        funext i
        fin_cases i
        rfl
      rw [hS R,hS V]
      cases n with
      | zero => omega
      | succ n =>
        exact degreeTwo_layered_singleton_influence_le (by omega) F a hrep hpr (R.1 0) (V.1 0)
    · have h := degreeTwo_layered_full_influence_le hn F a hrep hpr R V
      linarith only [h,heps]
  · have hz : permAnalyticInfluence 2 a R V = 0 := by
      unfold permAnalyticInfluence
      apply Finset.sum_eq_zero
      intro k hk
      have hk2 : k ≤ 2 := by simp only [Finset.mem_range] at hk; omega
      simp only [dite_eq_right (by omega : ¬ s ≤ k)]
    rw [hz]
    positivity


end
end Slice.SymmetricGroup.DegreeTwo
