import Slice.LowDegreeTest.ARS02Restriction
import Slice.LowDegreeTest.Section4.Proposition41

/-!
# TR26-152 Claim 8.3: restricted polynomials and local coefficient polynomials

Claim 8.3 of TR26-152 compares, for two carriers `U₁ = S₁ ∪ D` and `U₂ = S₂ ∪ D`, agreement of
the local coefficient polynomials on the common retained carrier `W` with equality of the
restrictions of the source polynomials `p₁`, `p₂` to `W`. The main result is the equivalence
`claim83_physical_restrictedPolynomial_eq_iff_localEval_eq`.

* `claim83_physical_restrictedPolynomial_ne_of_localEval_ne`: equal restrictions force agreeing
  local polynomials, in contrapositive form. A mismatch of local evaluations gives a differing
  Boolean-cube coefficient, which survives the deleted-prefix restriction of the
  Anstee–Rónyai–Sali (ARS02) basis by Lemma 6.8.
* `claim83_physical_restrictedPolynomial_eq_of_localEval_eq`: the other direction. It regroups
  both source expansions by outer support and compares them term by term.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-! ### Boolean-cube coefficient extraction for Claim 8.3

The local coefficient polynomials in TR26-152 are ordinary Boolean-cube
polynomials on the fixed `D`-carrier.  A function mismatch therefore exposes
a differing monomial coefficient before the ARS02 restriction step is used.
-/

lemma exists_groupPolynomial_coeff_ne_of_eval_ne
    {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (p q : GroupPolynomial ι G) (y : ι → Bool)
    (hneq :
      GroupPolynomial.eval p (fun z i => z i) y ≠
        GroupPolynomial.eval q (fun z i => z i) y) :
    ∃ A : Finset ι, GroupPolynomial.coeff p A ≠
      GroupPolynomial.coeff q A := by
  classical
  by_contra h
  have hcoeff : ∀ A : Finset ι,
      GroupPolynomial.coeff p A = GroupPolynomial.coeff q A := by
    intro A
    by_contra hA
    exact h ⟨A, hA⟩
  let T : Finset ι := Finset.univ.filter (fun i => y i = true)
  have hy : y = indicatorCoordinate T := by
    funext i
    by_cases hi : y i = true
    · simp [indicatorCoordinate, T, hi]
    · have hi' : y i = false := by
        cases hbool : y i <;> simp_all
      simp [indicatorCoordinate, T, hi']
  have hEval :
      GroupPolynomial.eval p (fun z i => z i) y =
        GroupPolynomial.eval q (fun z i => z i) y := by
    rw [hy]
    have hp :
        GroupPolynomial.eval p (fun z i => z i) (indicatorCoordinate T) =
          GroupPolynomial.eval p (fun _ i => indicatorCoordinate T i) T := by
      rfl
    have hq :
        GroupPolynomial.eval q (fun z i => z i) (indicatorCoordinate T) =
          GroupPolynomial.eval q (fun _ i => indicatorCoordinate T i) T := by
      rfl
    rw [hp, hq,
      eval_indicatorCoordinate_eq_sum_coeff_subset,
      eval_indicatorCoordinate_eq_sum_coeff_subset]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases hAT : A ⊆ T
    · simp [hAT, hcoeff A]
    · simp [hAT]
  exact hneq hEval

/-! ### Grouping ARS02 terms by an outer support and the common D-carrier

The local coefficient polynomial is formed by retaining source supports in
`S ∪ embed(D)` whose outer part is exactly `C`, then pulling their D-part back
through the common embedding.  The read-off lemma is the finite uniqueness
step needed to lift a differing local coefficient to a source ARS02 support.
-/

/-- The preimage of a support `T ⊆ n` under an embedding `ι ↪ n`, as a finset of `ι`. -/
noncomputable def supportPreimage
    {ι n : Type*} [DecidableEq ι] [DecidableEq n]
    (embed : ι ↪ n) (T : Finset n) : Finset ι :=
  T.preimage embed embed.injective.injOn

lemma mem_supportPreimage
    {ι n : Type*} [DecidableEq ι] [DecidableEq n]
    (embed : ι ↪ n) (T : Finset n) (i : ι) :
    i ∈ supportPreimage embed T ↔ embed i ∈ T := by
  simp [supportPreimage]

lemma claim83_support_subset_iff_inter_subset_and_preimage
    {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (hcarrier : S ∪ Finset.univ.image embed = Finset.univ)
    (T z : Finset (Fin n)) :
    T ⊆ z ↔
      T ∩ S ⊆ z ∧ ∀ i ∈ supportPreimage embed T, embed i ∈ z := by
  constructor
  · intro hT
    constructor
    · exact fun i hi => hT (Finset.mem_inter.mp hi).1
    · intro i hi
      apply hT
      rw [mem_supportPreimage] at hi
      exact hi
  · rintro ⟨hS, hD⟩ v hv
    have hvCarrier : v ∈ S ∪ Finset.univ.image embed := by
      rw [hcarrier]
      exact Finset.mem_univ v
    rcases Finset.mem_union.mp hvCarrier with hvS | hvD
    · exact hS (Finset.mem_inter.mpr ⟨hv, hvS⟩)
    · rcases Finset.mem_image.mp hvD with ⟨i, hi, hvi⟩
      have hiT : i ∈ supportPreimage embed T := by
        rw [mem_supportPreimage]
        exact hvi ▸ hv
      exact hvi ▸ hD i hiT

/-- The source support with outer part `C` and `D`-part the image of `B` under the carrier
embedding: `C ∪ embed(B)`. -/
noncomputable def canonicalSourceSupport
    {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (embed : ι ↪ Fin n) (C : Finset (Fin n)) (B : Finset ι) :
    Finset (Fin n) :=
  C ∪ B.image embed

lemma canonicalSourceSupport_subset
    {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (embed : ι ↪ Fin n) (S C : Finset (Fin n)) (B : Finset ι)
    (hC : C ⊆ S) :
    canonicalSourceSupport embed C B ⊆
      S ∪ Finset.univ.image embed := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvC | hvB
  · exact Finset.mem_union.mpr (Or.inl (hC hvC))
  · rcases Finset.mem_image.mp hvB with ⟨i, hiB, hvi⟩
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hvi⟩))

lemma canonicalSourceSupport_inter
    {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (embed : ι ↪ Fin n) (S C : Finset (Fin n)) (B : Finset ι)
    (hC : C ⊆ S)
    (hSD : Disjoint S (Finset.univ.image embed)) :
    canonicalSourceSupport embed C B ∩ S = C := by
  apply Finset.Subset.antisymm
  · intro v hv
    have hvS := (Finset.mem_inter.mp hv).2
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with hvC | hvB
    · exact hvC
    · exfalso
      rcases Finset.mem_image.mp hvB with ⟨i, hiB, hvi⟩
      have hvi' : v ∈ Finset.univ.image embed := by
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hvi⟩
      exact (Finset.disjoint_left.mp hSD) hvS hvi'
  · intro v hvC
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_union.mpr (Or.inl hvC), hC hvC⟩

lemma canonicalSourceSupport_preimage
    {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (embed : ι ↪ Fin n) (C : Finset (Fin n)) (B : Finset ι)
    (hCD : Disjoint C (Finset.univ.image embed)) :
    supportPreimage embed (canonicalSourceSupport embed C B) = B := by
  ext i
  rw [mem_supportPreimage]
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with hiC | hiB
    · have hiD : embed i ∈ Finset.univ.image embed := by
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact (Finset.disjoint_left.mp hCD) hiC hiD |>.elim
    · rcases Finset.mem_image.mp hiB with ⟨j, hjB, hjeq⟩
      exact (embed.injective hjeq).symm ▸ hjB
  · intro hiB
    exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨i, hiB, rfl⟩))

lemma reindexSupport_eq_of_orderEmbedding_images
    {α : Type*} [LinearOrder α] [DecidableEq α]
    {n₁ n₂ m : ℕ}
    (e₁ : Fin n₁ ↪o α) (e₂ : Fin n₂ ↪o α)
    (R₁ : Finset (Fin n₁)) (R₂ : Finset (Fin n₂))
    (hR₁ : R₁.card = m) (hR₂ : R₂.card = m)
    (hR : R₁.image e₁ = R₂.image e₂)
    (T₁ : Finset (Fin n₁)) (T₂ : Finset (Fin n₂))
    (hT : T₁.image e₁ = T₂.image e₂) :
    reindexSupport R₁ T₁ hR₁ = reindexSupport R₂ T₂ hR₂ := by
  ext i
  have hRcard : (R₁.image e₁).card = m := by
    rw [Finset.card_image_of_injective _ e₁.injective, hR₁]
  have hRmem₁ :
      ∀ j : Fin m, e₁ (R₁.orderEmbOfFin hR₁ j) ∈ R₁.image e₁ := by
    intro j
    exact Finset.mem_image.mpr
      ⟨R₁.orderEmbOfFin hR₁ j, Finset.orderEmbOfFin_mem R₁ hR₁ j, rfl⟩
  have hRmem₂ :
      ∀ j : Fin m, e₂ (R₂.orderEmbOfFin hR₂ j) ∈ R₁.image e₁ := by
    intro j
    rw [hR]
    exact Finset.mem_image.mpr
      ⟨R₂.orderEmbOfFin hR₂ j, Finset.orderEmbOfFin_mem R₂ hR₂ j, rfl⟩
  have hseq₁ :
      (fun j : Fin m => e₁ (R₁.orderEmbOfFin hR₁ j)) =
        (R₁.image e₁).orderEmbOfFin hRcard := by
    apply Finset.orderEmbOfFin_unique
    · exact hRmem₁
    · exact e₁.strictMono.comp (R₁.orderEmbOfFin hR₁).strictMono
  have hseq₂ :
      (fun j : Fin m => e₂ (R₂.orderEmbOfFin hR₂ j)) =
        (R₁.image e₁).orderEmbOfFin hRcard := by
    apply Finset.orderEmbOfFin_unique
    · exact hRmem₂
    · exact e₂.strictMono.comp (R₂.orderEmbOfFin hR₂).strictMono
  have hphys :
      ∀ j : Fin m,
        e₁ (R₁.orderEmbOfFin hR₁ j) =
          e₂ (R₂.orderEmbOfFin hR₂ j) := by
    intro j
    exact (congrFun hseq₁ j).trans (congrFun hseq₂ j).symm
  constructor
  · intro hi
    rw [mem_reindexSupport] at hi ⊢
    have hmem : e₁ (R₁.orderEmbOfFin hR₁ i) ∈ T₁.image e₁ :=
      Finset.mem_image.mpr
        ⟨R₁.orderEmbOfFin hR₁ i, hi, rfl⟩
    rw [hT] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hji :
        e₂ j = e₂ (R₂.orderEmbOfFin hR₂ i) := by
      rw [hjeq, hphys i]
    exact (e₂.injective hji).symm ▸ hj
  · intro hi
    rw [mem_reindexSupport] at hi ⊢
    have hmem : e₂ (R₂.orderEmbOfFin hR₂ i) ∈ T₂.image e₂ :=
      Finset.mem_image.mpr
        ⟨R₂.orderEmbOfFin hR₂ i, hi, rfl⟩
    rw [← hT] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    have hji :
        e₁ j = e₁ (R₁.orderEmbOfFin hR₁ i) := by
      rw [hjeq, ← hphys i]
    exact (e₁.injective hji).symm ▸ hj

lemma canonicalSourceSupport_image_eq_of_parts
    {α : Type*} [LinearOrder α]
    {ι : Type*} {n₁ n₂ : ℕ}
    [Fintype ι] [DecidableEq ι]
    (e₁ : Fin n₁ ↪o α) (e₂ : Fin n₂ ↪o α)
    (embed₁ : ι ↪ Fin n₁) (embed₂ : ι ↪ Fin n₂)
    (C₁ : Finset (Fin n₁)) (C₂ : Finset (Fin n₂)) (B : Finset ι)
    (hC : C₁.image e₁ = C₂.image e₂)
    (hB :
      (B.image embed₁).image e₁ =
        (B.image embed₂).image e₂) :
    (canonicalSourceSupport embed₁ C₁ B).image e₁ =
      (canonicalSourceSupport embed₂ C₂ B).image e₂ := by
  unfold canonicalSourceSupport
  rw [Finset.image_union, Finset.image_union, hC, hB]

/-- The local coefficient polynomial of outer support `C`: the Boolean-cube polynomial on the
`D`-carrier `ι` with one term `a T · x^{embed⁻¹(T)}` for each ARS02 support `T` contained in
`S ∪ embed(ι)` whose outer part `T ∩ S` is exactly `C`. -/
noncomputable def ars02LocalCoeffPolynomial
    {ι : Type*} {n k : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (a : ars02Supports n k → G)
    (C : Finset (Fin n)) : GroupPolynomial ι G :=
  ⟨((Finset.univ : Finset (ars02Supports n k)).filter
      (fun T => T.1 ⊆ S ∪ Finset.univ.image embed ∧ T.1 ∩ S = C)).toList.map
    (fun T => (a T, supportPreimage embed T.1))⟩

lemma ars02LocalCoeffPolynomial_eval_eq_grouped_support_sum
    {ι : Type*} {n k : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (a : ars02Supports n k → G) (C : Finset (Fin n))
    (y : ι → Bool) :
    GroupPolynomial.eval
        (ars02LocalCoeffPolynomial embed S a C)
        (fun z i => z i) y =
      ∑ T ∈ (Finset.univ.filter
        (fun T : ars02Supports n k =>
          T.1 ⊆ S ∪ Finset.univ.image embed ∧ T.1 ∩ S = C)),
        if ∀ i ∈ supportPreimage embed T.1, y i = true then
          a T
        else 0 := by
  classical
  unfold ars02LocalCoeffPolynomial GroupPolynomial.eval
  simp only [List.map_map, Function.comp_def]
  let carrier := (Finset.univ : Finset (ars02Supports n k)).filter
    (fun T => T.1 ⊆ S ∪ Finset.univ.image embed ∧ T.1 ∩ S = C)
  rw [← List.sum_toFinset
    (f := fun T : ars02Supports n k =>
      GroupPolynomial.monomialEval (fun z i => z i)
        (a T) (supportPreimage embed T.1) y)
    (Finset.nodup_toList carrier)]
  simp only [Finset.toList_toFinset, carrier]
  apply Finset.sum_congr rfl
  intro T hT
  simp [GroupPolynomial.monomialEval]

lemma claim83_sourcePolynomial_eval_eq_complete_local_grouping
    {ι : Type*} {n k : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n)
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (hcarrier : S ∪ Finset.univ.image embed = Finset.univ)
    (p : GroupPolynomial (Fin n) G) (z : Slice n k) :
    GroupPolynomial.eval p sliceCoordinate z =
      ∑ C ∈ S.powerset,
        if C ⊆ z.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed S
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
            (fun w i => w i)
            (fun i => sliceCoordinate z (embed i))
        else 0 := by
  classical
  let a : ars02Supports n k → G :=
    ars02Coefficient hkn
      (fun x => GroupPolynomial.eval p sliceCoordinate x)
  calc
    GroupPolynomial.eval p sliceCoordinate z =
        ars02EvaluationHom a z := by
      exact (congrFun
        (ars02EvaluationHom_ars02Coefficient hkn
          (fun x => GroupPolynomial.eval p sliceCoordinate x)) z).symm
    _ = ∑ T : ars02Supports n k,
        if T.1 ⊆ z.1 then a T else 0 := rfl
    _ = ∑ C ∈ S.powerset,
        if C ⊆ z.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed S a C)
            (fun w i => w i)
            (fun i => sliceCoordinate z (embed i))
        else 0 := by
      simp_rw [ars02LocalCoeffPolynomial_eval_eq_grouped_support_sum]
      have hsub : ∀ T : ars02Supports n k,
          T.1 ⊆ S ∪ Finset.univ.image embed := by
        intro T
        rw [hcarrier]
        exact Finset.subset_univ _
      simp_rw [Finset.sum_filter]
      simp_rw [hsub]
      simp_rw [true_and]
      have hsplit : ∀ T : ars02Supports n k,
          T.1 ⊆ z.1 ↔
            T.1 ∩ S ⊆ z.1 ∧
              ∀ i ∈ supportPreimage embed T.1, embed i ∈ z.1 := by
        intro T
        exact claim83_support_subset_iff_inter_subset_and_preimage
          embed S hcarrier T.1 z.1
      have hguard (C : Finset (Fin n)) :
          (if C ⊆ z.1 then
              ∑ T : ars02Supports n k,
                if T.1 ∩ S = C then
                  if ∀ i ∈ supportPreimage embed T.1,
                      sliceCoordinate z (embed i) = true then a T else 0
                else 0
            else 0) =
          ∑ T : ars02Supports n k,
            if C ⊆ z.1 then
              if T.1 ∩ S = C then
                if ∀ i ∈ supportPreimage embed T.1,
                    sliceCoordinate z (embed i) = true then a T else 0
              else 0
            else 0 := by
        by_cases hCz : C ⊆ z.1 <;> simp [hCz]
      symm
      calc
        (∑ C ∈ S.powerset,
            if C ⊆ z.1 then
              ∑ T : ars02Supports n k,
                if T.1 ∩ S = C then
                  if ∀ i ∈ supportPreimage embed T.1,
                      sliceCoordinate z (embed i) = true then a T else 0
                else 0
            else 0) =
            ∑ C ∈ S.powerset, ∑ T : ars02Supports n k,
              if C ⊆ z.1 then
                if T.1 ∩ S = C then
                  if ∀ i ∈ supportPreimage embed T.1,
                      sliceCoordinate z (embed i) = true then a T else 0
                else 0
              else 0 := by
          apply Finset.sum_congr rfl
          intro C hC
          exact hguard C
        _ = ∑ T : ars02Supports n k, ∑ C ∈ S.powerset,
              if C ⊆ z.1 then
                if T.1 ∩ S = C then
                  if ∀ i ∈ supportPreimage embed T.1,
                      sliceCoordinate z (embed i) = true then a T else 0
                else 0
              else 0 := by
          exact Finset.sum_comm
        _ = ∑ T : ars02Supports n k,
              if T.1 ⊆ z.1 then a T else 0 := by
          apply Finset.sum_congr rfl
          intro T hT
          let C₀ : Finset (Fin n) := T.1 ∩ S
          let f : Finset (Fin n) → G := fun C =>
            if C ⊆ z.1 then
              if T.1 ∩ S = C then
                if ∀ i ∈ supportPreimage embed T.1,
                    sliceCoordinate z (embed i) = true then a T else 0
              else 0
            else 0
          have hC₀ : C₀ ∈ S.powerset := by
            exact Finset.mem_powerset.mpr (by
              intro i hi
              exact (Finset.mem_inter.mp hi).2)
          have hsum :
              (∑ C ∈ S.powerset, f C) = f C₀ := by
            apply Finset.sum_eq_single_of_mem C₀ hC₀
            intro C hC hne
            simp [f, C₀, hne.symm]
          change (∑ C ∈ S.powerset, f C) = _
          rw [hsum]
          have hD :
              (∀ i ∈ supportPreimage embed T.1,
                sliceCoordinate z (embed i) = true) ↔
                ∀ i ∈ supportPreimage embed T.1, embed i ∈ z.1 := by
            simp [sliceCoordinate]
          dsimp [f, C₀]
          simp only [hD]
          by_cases hTz : T.1 ⊆ z.1
          · rw [ite_eq_left hTz]
            rcases (hsplit T).mp hTz with ⟨hS, hD⟩
            rw [ite_eq_left hS, ite_eq_left True.intro, ite_eq_left hD]
          · rw [ite_eq_right hTz]
            by_cases hS : T.1 ∩ S ⊆ z.1
            · have hD : ¬(∀ i ∈ supportPreimage embed T.1, embed i ∈ z.1) := by
                intro hD
                exact hTz ((hsplit T).mpr ⟨hS, hD⟩)
              rw [ite_eq_left hS, ite_eq_left True.intro, ite_eq_right hD]
            · rw [ite_eq_right hS]

lemma claim83_localCoeffPolynomial_eval_eq_zero_of_outer_card_gt
    {ι : Type*} {n k d : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n)
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d)
    (C : Finset (Fin n)) (hCd : d < C.card)
    (y : ι → Bool) :
    GroupPolynomial.eval
        (ars02LocalCoeffPolynomial embed S
          (ars02Coefficient hkn
            (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
        (fun w i => w i) y = 0 := by
  let a : ars02Supports n k → G :=
    ars02Coefficient hkn
      (fun x => GroupPolynomial.eval p sliceCoordinate x)
  have ha : ∀ T : ars02Supports n k, d < T.1.card → a T = 0 := by
    intro T hTd
    exact ars02Coefficient_supported_of_groupPolynomial hkn p hp T hTd
  rw [ars02LocalCoeffPolynomial_eval_eq_grouped_support_sum]
  apply Finset.sum_eq_zero
  intro T hT
  have hTC : T.1 ∩ S = C := (Finset.mem_filter.mp hT).2.2
  have hCsubT : C ⊆ T.1 := by
    intro v hv
    have hv' : v ∈ T.1 ∩ S := hTC.symm ▸ hv
    exact (Finset.mem_inter.mp hv').1
  have hcard : C.card ≤ T.1.card := Finset.card_le_card hCsubT
  have hTd : d < T.1.card := lt_of_lt_of_le hCd hcard
  by_cases hD : ∀ i ∈ supportPreimage embed T.1, y i = true
  · rw [ite_eq_left hD]
    exact ha T hTd
  · rw [ite_eq_right hD]

lemma claim83_sourcePolynomial_eval_eq_degree_cutoff_grouping
    {ι : Type*} {n k d : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n)
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (hcarrier : S ∪ Finset.univ.image embed = Finset.univ)
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d)
    (z : Slice n k) :
    GroupPolynomial.eval p sliceCoordinate z =
      ∑ C ∈ S.powerset.filter (fun C => C.card ≤ d),
        if C ⊆ z.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed S
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
            (fun w i => w i)
            (fun i => sliceCoordinate z (embed i))
        else 0 := by
  rw [claim83_sourcePolynomial_eval_eq_complete_local_grouping
    hkn embed S hcarrier p z]
  let f : Finset (Fin n) → G := fun C =>
    if C ⊆ z.1 then
      GroupPolynomial.eval
        (ars02LocalCoeffPolynomial embed S
          (ars02Coefficient hkn
            (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
        (fun w i => w i)
        (fun i => sliceCoordinate z (embed i))
    else 0
  change (∑ C ∈ S.powerset, f C) = _
  rw [← Finset.sum_filter_add_sum_filter_not
    S.powerset (fun C => C.card ≤ d) f]
  have hzero :
      (∑ C ∈ S.powerset.filter (fun C => ¬ C.card ≤ d), f C) = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    have hCd : d < C.card := Nat.lt_of_not_ge
      (Finset.mem_filter.mp hC).2
    by_cases hCz : C ⊆ z.1
    · dsimp [f]
      rw [ite_eq_left hCz]
      exact claim83_localCoeffPolynomial_eval_eq_zero_of_outer_card_gt
        hkn embed S p hp C hCd (fun i => sliceCoordinate z (embed i))
    · dsimp [f]
      rw [ite_eq_right hCz]
  rw [hzero, add_zero]

lemma claim83_sourcePolynomial_eval_eq_degree_cutoff_grouping_restrict
    {ι : Type*} {n k d : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n)
    (embed : ι ↪ Fin n) (S V : Finset (Fin n))
    (hcarrier : S ∪ Finset.univ.image embed = Finset.univ)
    (hV : V ⊆ S)
    (hSD : Disjoint S (Finset.univ.image embed))
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d)
    (z : Slice n k)
    (hz : z.1 ⊆ V ∪ Finset.univ.image embed) :
    GroupPolynomial.eval p sliceCoordinate z =
      ∑ C ∈ V.powerset.filter (fun C => C.card ≤ d),
        if C ⊆ z.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed S
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
            (fun w i => w i)
            (fun i => sliceCoordinate z (embed i))
        else 0 := by
  rw [claim83_sourcePolynomial_eval_eq_degree_cutoff_grouping
    hkn embed S hcarrier p hp z]
  let f : Finset (Fin n) → G := fun C =>
    if C ⊆ z.1 then
      GroupPolynomial.eval
        (ars02LocalCoeffPolynomial embed S
          (ars02Coefficient hkn
            (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
        (fun w i => w i)
        (fun i => sliceCoordinate z (embed i))
    else 0
  change (∑ C ∈ S.powerset.filter (fun C => C.card ≤ d), f C) = _
  symm
  apply Finset.sum_subset
  · intro C hC
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1).trans hV),
      (Finset.mem_filter.mp hC).2⟩
  · intro C hC hCV
    have hCsubS : C ⊆ S :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    by_cases hCz : C ⊆ z.1
    · have hCV' : C ⊆ V := by
        intro v hv
        have hvz := hz (hCz hv)
        rcases Finset.mem_union.mp hvz with hvV | hvD
        · exact hvV
        · rcases Finset.mem_image.mp hvD with ⟨i, hi, hvi⟩
          exact (Finset.disjoint_left.mp hSD (hCsubS hv) hvD).elim
      exact (hCV (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hCV', (Finset.mem_filter.mp hC).2⟩)).elim
    · dsimp [f]
      rw [ite_eq_right hCz]

lemma localSupport_eq_of_data
    {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (embed : ι ↪ Fin n) (S C : Finset (Fin n)) (B : Finset ι)
    (T T₀ : Finset (Fin n))
    (hTsub : T ⊆ S ∪ Finset.univ.image embed)
    (hT₀sub : T₀ ⊆ S ∪ Finset.univ.image embed)
    (hTint : T ∩ S = C) (hT₀int : T₀ ∩ S = C)
    (hTpre : supportPreimage embed T = B)
    (hT₀pre : supportPreimage embed T₀ = B) :
    T = T₀ := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases Finset.mem_union.mp (hTsub hv) with hvS | hvD
    · have hvC : v ∈ C := by
        rw [← hTint]
        exact Finset.mem_inter.mpr ⟨hv, hvS⟩
      have hvT₀S : v ∈ T₀ ∩ S := by
        rw [hT₀int]
        exact hvC
      exact (Finset.mem_inter.mp hvT₀S).1
    · rcases Finset.mem_image.mp hvD with ⟨i, hi, rfl⟩
      have hiB : i ∈ supportPreimage embed T := by
        rw [mem_supportPreimage]
        exact hv
      rw [hTpre] at hiB
      have hiT₀pre : i ∈ supportPreimage embed T₀ := by
        rw [hT₀pre]
        exact hiB
      rw [mem_supportPreimage] at hiT₀pre
      exact hiT₀pre
  · intro v hv
    rcases Finset.mem_union.mp (hT₀sub hv) with hvS | hvD
    · have hvC : v ∈ C := by
        rw [← hT₀int]
        exact Finset.mem_inter.mpr ⟨hv, hvS⟩
      have hvTS : v ∈ T ∩ S := by
        rw [hTint]
        exact hvC
      exact (Finset.mem_inter.mp hvTS).1
    · rcases Finset.mem_image.mp hvD with ⟨i, hi, rfl⟩
      have hiB : i ∈ supportPreimage embed T₀ := by
        rw [mem_supportPreimage]
        exact hv
      rw [hT₀pre] at hiB
      have hiTpre : i ∈ supportPreimage embed T := by
        rw [hTpre]
        exact hiB
      rw [mem_supportPreimage] at hiTpre
      exact hiTpre

lemma ars02LocalCoeffPolynomial_coeff_apply
    {ι : Type*} {n k : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (a : ars02Supports n k → G)
    (C : Finset (Fin n)) (B : Finset ι)
    (T : Finset (Fin n)) (hTsupport : T ∈ ars02Supports n k)
    (hTsub : T ⊆ S ∪ Finset.univ.image embed)
    (hTint : T ∩ S = C)
    (hTpre : supportPreimage embed T = B) :
    GroupPolynomial.coeff
        (ars02LocalCoeffPolynomial embed S a C) B =
      a ⟨T, hTsupport⟩ := by
  classical
  unfold ars02LocalCoeffPolynomial GroupPolynomial.coeff
  simp only [List.map_map, Function.comp_def]
  let carrier := (Finset.univ : Finset (ars02Supports n k)).filter
    (fun U => U.1 ⊆ S ∪ Finset.univ.image embed ∧ U.1 ∩ S = C)
  rw [← List.sum_toFinset
    (f := fun U : ars02Supports n k =>
      (fun t : G × Finset ι =>
        if t.2 = B then t.1 else 0)
        (a U, supportPreimage embed U.1))
    (Finset.nodup_toList carrier)]
  simp only [Finset.toList_toFinset]
  have hTmem : ⟨T, hTsupport⟩ ∈ carrier := by
    simp [carrier, hTsub, hTint]
  have hsum :
      (∑ U ∈ carrier,
        if supportPreimage embed U.1 = B then a U else 0) =
        a ⟨T, hTsupport⟩ := by
    have hsum' :
        (∑ U ∈ carrier,
          if U = ⟨T, hTsupport⟩ then a U else 0) =
          a ⟨T, hTsupport⟩ := by
      rw [Finset.sum_ite_eq' carrier ⟨T, hTsupport⟩, ite_eq_left hTmem]
    calc
      (∑ U ∈ carrier,
          if supportPreimage embed U.1 = B then a U else 0) =
          ∑ U ∈ carrier,
            if U = ⟨T, hTsupport⟩ then a U else 0 := by
              apply Finset.sum_congr rfl
              intro U hU
              by_cases hUT : U = ⟨T, hTsupport⟩
              · simp [hUT, hTpre]
              · have hUdata := (Finset.mem_filter.mp hU).2
                have hneq : ¬supportPreimage embed U.1 = B := by
                  intro hUB
                  apply hUT
                  apply Subtype.ext
                  exact localSupport_eq_of_data embed S C B
                    U.1 T hUdata.1 hTsub hUdata.2 hTint hUB hTpre
                simp [hUT, hneq]
      _ = a ⟨T, hTsupport⟩ := hsum'
  exact hsum

lemma ars02LocalCoeffPolynomial_coeff_eq_zero_of_not_supported
    {ι : Type*} {n k : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (a : ars02Supports n k → G)
    (C : Finset (Fin n)) (B : Finset ι)
    (hC : C ⊆ S)
    (hSD : Disjoint S (Finset.univ.image embed))
    (hT : canonicalSourceSupport embed C B ∉ ars02Supports n k) :
    GroupPolynomial.coeff
        (ars02LocalCoeffPolynomial embed S a C) B = 0 := by
  classical
  have hTsub : canonicalSourceSupport embed C B ⊆
      S ∪ Finset.univ.image embed := by
    exact canonicalSourceSupport_subset embed S C B hC
  have hTint : canonicalSourceSupport embed C B ∩ S = C := by
    exact canonicalSourceSupport_inter embed S C B hC hSD
  have hCDisjoint : Disjoint C (Finset.univ.image embed) := by
    apply Finset.disjoint_left.mpr
    intro v hvC hvD
    exact (Finset.disjoint_left.mp hSD) (hC hvC) hvD
  have hTpre : supportPreimage embed
      (canonicalSourceSupport embed C B) = B := by
    exact canonicalSourceSupport_preimage embed C B hCDisjoint
  unfold ars02LocalCoeffPolynomial GroupPolynomial.coeff
  simp only [List.map_map, Function.comp_def]
  let carrier := (Finset.univ : Finset (ars02Supports n k)).filter
    (fun U => U.1 ⊆ S ∪ Finset.univ.image embed ∧ U.1 ∩ S = C)
  rw [← List.sum_toFinset
    (f := fun U : ars02Supports n k =>
      (fun t : G × Finset ι =>
        if t.2 = B then t.1 else 0)
        (a U, supportPreimage embed U.1))
    (Finset.nodup_toList carrier)]
  simp only [Finset.toList_toFinset]
  have hsum :
      (∑ U ∈ carrier,
        if supportPreimage embed U.1 = B then a U else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    have hUdata := (Finset.mem_filter.mp hU).2
    by_cases hUB : supportPreimage embed U.1 = B
    · have hEq : U.1 = canonicalSourceSupport embed C B :=
        localSupport_eq_of_data embed S C B
          U.1 (canonicalSourceSupport embed C B)
          hUdata.1 hTsub hUdata.2 hTint hUB hTpre
      have hTmem : canonicalSourceSupport embed C B ∈
          ars02Supports n k := by
        rw [← hEq]
        exact U.property
      exact (hT hTmem).elim
    · simp [hUB]
  exact hsum

lemma ars02LocalCoeffPolynomial_coeff_eq_canonical
    {ι : Type*} {n k : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (a : ars02Supports n k → G)
    (C : Finset (Fin n)) (B : Finset ι)
    (hC : C ⊆ S)
    (hSD : Disjoint S (Finset.univ.image embed)) :
    GroupPolynomial.coeff
        (ars02LocalCoeffPolynomial embed S a C) B =
      if hT : canonicalSourceSupport embed C B ∈ ars02Supports n k then
        a ⟨canonicalSourceSupport embed C B, hT⟩
      else 0 := by
  classical
  by_cases hT : canonicalSourceSupport embed C B ∈ ars02Supports n k
  · simp only [dite_eq_left hT]
    apply ars02LocalCoeffPolynomial_coeff_apply embed S a C B
      (canonicalSourceSupport embed C B) hT
    · exact canonicalSourceSupport_subset embed S C B hC
    · exact canonicalSourceSupport_inter embed S C B hC hSD
    · have hCDisjoint : Disjoint C (Finset.univ.image embed) := by
        apply Finset.disjoint_left.mpr
        intro v hvC hvD
        exact (Finset.disjoint_left.mp hSD) (hC hvC) hvD
      exact canonicalSourceSupport_preimage embed C B hCDisjoint
  · simp only [dite_eq_right hT]
    exact ars02LocalCoeffPolynomial_coeff_eq_zero_of_not_supported
      embed S a C B hC hSD hT

lemma carrierRestrictCoeff_apply_eq_zero_of_not_canonical
    {n m k d : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m)
    (a : ars02Supports n k → G)
    (T : Finset (Fin n)) (A : ars02Supports m k)
    (hA : A.1 = reindexSupport R T hR)
    (hTR : T ⊆ R)
    (hnot : ¬ (T ∈ ars02Supports n k ∧ T.card ≤ d)) :
    carrierRestrictCoeff (d := d) R hR a A = 0 := by
  classical
  unfold carrierRestrictCoeff
  apply Fintype.sum_eq_zero
  intro S
  by_cases hSd : S.1.card ≤ d
  · by_cases hSR : S.1 ⊆ R
    · by_cases hSA : reindexSupport R S.1 hR = A.1
      · have hST : S.1 = T := by
          apply reindexSupport_injective_of_subset R S.1 T hR hSR hTR
          exact hSA.trans hA
        have hcond : T ∈ ars02Supports n k ∧ T.card ≤ d := by
          constructor
          · rw [← hST]
            exact S.property
          · rw [← hST]
            exact hSd
        exact (hnot hcond).elim
      · simp [hSd, hSR, hSA]
    · simp [hSR]
  · simp [hSd]

lemma carrierRestrictCoeff_apply_eq_localCoeff
    {ι : Type*} {n m k d : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (embed : ι ↪ Fin n) (S : Finset (Fin n))
    (a : ars02Supports n k → G)
    (C : Finset (Fin n)) (B : Finset ι)
    (R : Finset (Fin n)) (hR : R.card = m)
    (A : ars02Supports m k)
    (hC : C ⊆ S)
    (hSD : Disjoint S (Finset.univ.image embed))
    (hTR : canonicalSourceSupport embed C B ⊆ R)
    (hA : A.1 =
      reindexSupport R (canonicalSourceSupport embed C B) hR)
    (hdegree : ∀ T : ars02Supports n k, d < T.1.card → a T = 0) :
    carrierRestrictCoeff (d := d) R hR a A =
      GroupPolynomial.coeff
        (ars02LocalCoeffPolynomial embed S a C) B := by
  classical
  have hlocal := ars02LocalCoeffPolynomial_coeff_eq_canonical
    embed S a C B hC hSD
  by_cases hTsupport :
      canonicalSourceSupport embed C B ∈ ars02Supports n k
  · by_cases hTd : (canonicalSourceSupport embed C B).card ≤ d
    · have htarget := carrierRestrictCoeff_apply R hR a
        ⟨canonicalSourceSupport embed C B, hTsupport⟩ A hA hTd hTR
      have hlocal' :
          GroupPolynomial.coeff
              (ars02LocalCoeffPolynomial embed S a C) B =
            a ⟨canonicalSourceSupport embed C B, hTsupport⟩ := by
        simpa only [dite_eq_left hTsupport] using hlocal
      exact htarget.trans hlocal'.symm
    · have hzero :
          a ⟨canonicalSourceSupport embed C B, hTsupport⟩ = 0 :=
        hdegree ⟨canonicalSourceSupport embed C B, hTsupport⟩
          (Nat.lt_of_not_ge hTd)
      have htarget :
          carrierRestrictCoeff (d := d) R hR a A = 0 :=
        carrierRestrictCoeff_apply_eq_zero_of_not_canonical
          R hR a (canonicalSourceSupport embed C B) A hA hTR (by
            intro hcond
            exact hTd hcond.2)
      have hlocal' :
          GroupPolynomial.coeff
              (ars02LocalCoeffPolynomial embed S a C) B =
            a ⟨canonicalSourceSupport embed C B, hTsupport⟩ := by
        simpa only [dite_eq_left hTsupport] using hlocal
      exact htarget.trans (hzero ▸ hlocal'.symm)
  · have htarget :
        carrierRestrictCoeff (d := d) R hR a A = 0 :=
      carrierRestrictCoeff_apply_eq_zero_of_not_canonical
        R hR a (canonicalSourceSupport embed C B) A hA hTR (by
          intro hcond
          exact hTsupport hcond.1)
    have hlocal' :
        GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed S a C) B = 0 := by
      simpa only [dite_eq_right hTsupport] using hlocal
    exact htarget.trans hlocal'.symm

/-! ### Increasing source coordinates for Claim 8.3

For a physical carrier `U`, `orderEmbOfFin` is its increasing enumeration.
The following maps a physical subset `D` back into the coordinates of `U` and
records the image and disjointness identities used by the paper's source
expansions.
-/

/-- For `D ⊆ U`, the embedding of `D` into the coordinates `Fin U.card` given by the increasing
enumeration of `U`. -/
noncomputable def claim83_subsetEmbedding
    {α : Type*} [LinearOrder α]
    (U D : Finset α) (hD : D ⊆ U) :
    (↥D) ↪ Fin U.card where
  toFun d := (U.orderIsoOfFin rfl).symm ⟨d.1, hD d.2⟩
  inj' := by
    intro a b hab
    have hab' :
        (⟨a.1, hD a.2⟩ : (↥U)) =
          ⟨b.1, hD b.2⟩ :=
      (U.orderIsoOfFin rfl).symm.injective hab
    exact Subtype.ext (congrArg (fun z : (↥U) => z.1) hab')

lemma claim83_subsetEmbedding_apply
    {α : Type*} [LinearOrder α]
    (U D : Finset α) (hD : D ⊆ U) (x : D) :
    U.orderEmbOfFin rfl (claim83_subsetEmbedding U D hD x) = x.1 := by
  change U.orderEmbOfFin rfl
      ((U.orderIsoOfFin rfl).symm ⟨x.1, hD x.2⟩) = x.1
  exact congrArg Subtype.val
    ((U.orderIsoOfFin rfl).apply_symm_apply ⟨x.1, hD x.2⟩)

lemma claim83_image_subsetEmbedding
    {α : Type*} [LinearOrder α] [DecidableEq α]
    (U D : Finset α) (hD : D ⊆ U) (B : Finset (↥D)) :
    (B.image (claim83_subsetEmbedding U D hD)).image
        (U.orderEmbOfFin rfl) =
      B.image (fun x : ↥D => x.1) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact claim83_subsetEmbedding_apply U D hD x

lemma claim83_image_orderEmbOfFin_preimage
    {α : Type*} [LinearOrder α] [DecidableEq α]
    (U W : Finset α) (hWU : W ⊆ U) :
    (W.preimage (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn).image
        (U.orderEmbOfFin rfl) = W := by
  rw [Finset.image_preimage]
  ext x
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).1
  · intro hx
    apply Finset.mem_filter.mpr
    constructor
    · exact hx
    · have hxU : x ∈ U := hWU hx
      let i : Fin U.card :=
        (U.orderIsoOfFin rfl).symm ⟨x, hxU⟩
      refine ⟨i, ?_⟩
      exact congrArg Subtype.val
        ((U.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxU⟩)

lemma claim83_card_orderEmbOfFin_preimage
    {α : Type*} [LinearOrder α] [DecidableEq α]
    (U W : Finset α) (hWU : W ⊆ U) :
    (W.preimage (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn).card = W.card := by
  rw [Finset.card_preimage]
  have hfilter :
      W.filter (fun x => x ∈ Set.range (U.orderEmbOfFin rfl)) = W := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      apply Finset.mem_filter.mpr
      constructor
      · exact hx
      · have hxU : x ∈ U := hWU hx
        let i : Fin U.card :=
          (U.orderIsoOfFin rfl).symm ⟨x, hxU⟩
        refine ⟨i, ?_⟩
        exact congrArg Subtype.val
          ((U.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxU⟩)
  rw [hfilter]

lemma claim83_sourceOuter_disjoint
    {α : Type*} [LinearOrder α] [DecidableEq α]
    (U D : Finset α) (hD : D ⊆ U) :
    Disjoint
      ((U \ D).preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn)
      ((Finset.univ : Finset (↥D)).image
        (claim83_subsetEmbedding U D hD)) := by
  apply Finset.disjoint_left.mpr
  intro i hiOuter hiD
  rcases Finset.mem_image.mp hiD with ⟨x, hx, rfl⟩
  have hiOuter' :
      U.orderEmbOfFin rfl
          (claim83_subsetEmbedding U D hD x) ∈ U \ D := by
    simpa only [Finset.mem_preimage] using hiOuter
  rw [claim83_subsetEmbedding_apply U D hD x] at hiOuter'
  exact (Finset.mem_sdiff.mp hiOuter').2 x.2

/-! ### Claim 8.3 target comparison

This section compares the two source expansions on the common retained
carrier.  A differing local coefficient is either supported and within the
degree cutoff on one side, or it is zero on that side.  The nonzero side is
transported through Lemma 6.8, while the other source is compared at the same
target support using the physical common-carrier reindex.
-/

lemma claim83_targetEvaluation_ne_of_localCoeff_ne
    {α ι G : Type*} [LinearOrder α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι]
    [AddCommGroup G]
    {n₁ n₂ m k d : ℕ}
    (hkm : k ≤ m)
    (e₁ : Fin n₁ ↪o α) (e₂ : Fin n₂ ↪o α)
    (embed₁ : ι ↪ Fin n₁) (embed₂ : ι ↪ Fin n₂)
    (S₁ : Finset (Fin n₁)) (S₂ : Finset (Fin n₂))
    (C₁ : Finset (Fin n₁)) (C₂ : Finset (Fin n₂)) (B : Finset ι)
    (R₁ : Finset (Fin n₁)) (R₂ : Finset (Fin n₂))
    (hR₁ : R₁.card = m) (hR₂ : R₂.card = m)
    (h2d₁ : 2 * d ≤ n₁) (h2d₂ : 2 * d ≤ n₂)
    (hdel₁ : ∀ i ∈ R₁ᶜ, i.val < n₁ - 2 * d)
    (hdel₂ : ∀ i ∈ R₂ᶜ, i.val < n₂ - 2 * d)
    (hdK : d ≤ k) (hdRk : d ≤ m - k)
    (hC₁ : C₁ ⊆ S₁) (hC₂ : C₂ ⊆ S₂)
    (hSD₁ : Disjoint S₁ (Finset.univ.image embed₁))
    (hSD₂ : Disjoint S₂ (Finset.univ.image embed₂))
    (hC₁R : C₁ ⊆ R₁) (hC₂R : C₂ ⊆ R₂)
    (hB₁R : B.image embed₁ ⊆ R₁) (hB₂R : B.image embed₂ ⊆ R₂)
    (hCimage : C₁.image e₁ = C₂.image e₂)
    (hBimage :
      (B.image embed₁).image e₁ =
        (B.image embed₂).image e₂)
    (hRimage : R₁.image e₁ = R₂.image e₂)
    (a₁ : ars02Supports n₁ k → G) (a₂ : ars02Supports n₂ k → G)
    (hdegree₁ : ∀ T : ars02Supports n₁ k, d < T.1.card → a₁ T = 0)
    (hdegree₂ : ∀ T : ars02Supports n₂ k, d < T.1.card → a₂ T = 0)
    (hlocal :
      GroupPolynomial.coeff
          (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C₁) B ≠
        GroupPolynomial.coeff
          (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C₂) B) :
    ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R₁ hR₁ a₁) ≠
      ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R₂ hR₂ a₂) := by
  let T₁ := canonicalSourceSupport embed₁ C₁ B
  let T₂ := canonicalSourceSupport embed₂ C₂ B
  have hCimage' : C₁.image e₁ = C₂.image e₂ := by
    ext v
    exact Iff.of_eq (congrArg (fun T => v ∈ T) hCimage) |>.trans (by
      simp only [Finset.mem_image])
  have hBimage' :
      (B.image embed₁).image e₁ =
        (B.image embed₂).image e₂ := by
    ext v
    exact Iff.of_eq (congrArg (fun T => v ∈ T) hBimage) |>.trans (by
      simp only [Finset.mem_image])
  have hRimage' : R₁.image e₁ = R₂.image e₂ := by
    ext v
    exact Iff.of_eq (congrArg (fun T => v ∈ T) hRimage) |>.trans (by
      simp only [Finset.mem_image])
  have hT₁sub : T₁ ⊆ R₁ := by
    intro v hv
    rcases Finset.mem_union.mp (show v ∈ C₁ ∪ B.image embed₁ from hv) with hvC | hvB
    · exact hC₁R hvC
    · exact hB₁R hvB
  have hT₂sub : T₂ ⊆ R₂ := by
    intro v hv
    rcases Finset.mem_union.mp (show v ∈ C₂ ∪ B.image embed₂ from hv) with hvC | hvB
    · exact hC₂R hvC
    · exact hB₂R hvB
  have hTimage' : T₁.image e₁ = T₂.image e₂ := by
    unfold T₁ T₂ canonicalSourceSupport
    rw [Finset.image_union, Finset.image_union, hCimage', hBimage']
  have hcanon₁ :
      GroupPolynomial.coeff
          (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C₁) B =
        if hT : T₁ ∈ ars02Supports n₁ k then a₁ ⟨T₁, hT⟩ else 0 := by
    simpa [T₁] using
      (ars02LocalCoeffPolynomial_coeff_eq_canonical
        embed₁ S₁ a₁ C₁ B hC₁ hSD₁)
  have hcanon₂ :
      GroupPolynomial.coeff
          (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C₂) B =
        if hT : T₂ ∈ ars02Supports n₂ k then a₂ ⟨T₂, hT⟩ else 0 := by
    simpa [T₂] using
      (ars02LocalCoeffPolynomial_coeff_eq_canonical
        embed₂ S₂ a₂ C₂ B hC₂ hSD₂)
  have hzero₁ :
      ¬ (T₁ ∈ ars02Supports n₁ k ∧ T₁.card ≤ d) →
        GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C₁) B = 0 := by
    intro hnot
    rw [hcanon₁]
    by_cases hT : T₁ ∈ ars02Supports n₁ k
    · simp only [dite_eq_left hT]
      by_cases hTd : T₁.card ≤ d
      · exact (hnot ⟨hT, hTd⟩).elim
      · exact hdegree₁ ⟨T₁, hT⟩ (Nat.lt_of_not_ge hTd)
    · simp [hT]
  have hzero₂ :
      ¬ (T₂ ∈ ars02Supports n₂ k ∧ T₂.card ≤ d) →
        GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C₂) B = 0 := by
    intro hnot
    rw [hcanon₂]
    by_cases hT : T₂ ∈ ars02Supports n₂ k
    · simp only [dite_eq_left hT]
      by_cases hTd : T₂.card ≤ d
      · exact (hnot ⟨hT, hTd⟩).elim
      · exact hdegree₂ ⟨T₂, hT⟩ (Nat.lt_of_not_ge hTd)
    · simp [hT]
  have hside₁ :
      T₁ ∈ ars02Supports n₁ k → T₁.card ≤ d →
      ars02EvaluationHom
          (carrierRestrictCoeff (d := d) R₁ hR₁ a₁) ≠
        ars02EvaluationHom
          (carrierRestrictCoeff (d := d) R₂ hR₂ a₂) := by
    intro hT₁ hT₁d
    have hT₁ballot : suffixBallotCondition T₁ :=
      (mem_ars02Supports_iff T₁).mp hT₁ |>.2
    have hA₁support :
        ars02Support (n := m) (k := k)
          (reindexSupport R₁ T₁ hR₁) :=
      ars02Support_restrict_to_compl R₁ T₁ hR₁ h2d₁ hdel₁
        hT₁sub hT₁d hT₁ballot hdK hdRk
    let A : ars02Supports m k :=
      ⟨reindexSupport R₁ T₁ hR₁,
        (mem_ars02Supports_iff _).mpr hA₁support⟩
    have hA₁ : A.1 = reindexSupport R₁ T₁ hR₁ := by
      rfl
    have hreindex :
        reindexSupport R₁ T₁ hR₁ =
          reindexSupport R₂ T₂ hR₂ :=
      reindexSupport_eq_of_orderEmbedding_images
        e₁ e₂ R₁ R₂ hR₁ hR₂ hRimage' T₁ T₂ hTimage'
    have hA₂ : A.1 = reindexSupport R₂ T₂ hR₂ := by
      exact hA₁.trans hreindex
    have hbridge₁ :
        carrierRestrictCoeff (d := d) R₁ hR₁ a₁ A =
          GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C₁) B := by
      simpa [T₁] using
        (carrierRestrictCoeff_apply_eq_localCoeff
          embed₁ S₁ a₁ C₁ B R₁ hR₁ A hC₁ hSD₁ hT₁sub hA₁
            hdegree₁)
    have hbridge₂ :
        carrierRestrictCoeff (d := d) R₂ hR₂ a₂ A =
          GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C₂) B := by
      simpa [T₂] using
        (carrierRestrictCoeff_apply_eq_localCoeff
          embed₂ S₂ a₂ C₂ B R₂ hR₂ A hC₂ hSD₂ hT₂sub hA₂
            hdegree₂)
    intro heval
    apply hlocal
    exact hbridge₁.symm.trans
      ((congrFun ((ars02EvaluationHom_bijective hkm).1 heval) A).trans
        hbridge₂)
  have hside₂ :
      T₂ ∈ ars02Supports n₂ k → T₂.card ≤ d →
      ars02EvaluationHom
          (carrierRestrictCoeff (d := d) R₁ hR₁ a₁) ≠
        ars02EvaluationHom
          (carrierRestrictCoeff (d := d) R₂ hR₂ a₂) := by
    intro hT₂ hT₂d
    have hT₂ballot : suffixBallotCondition T₂ :=
      (mem_ars02Supports_iff T₂).mp hT₂ |>.2
    have hA₂support :
        ars02Support (n := m) (k := k)
          (reindexSupport R₂ T₂ hR₂) :=
      ars02Support_restrict_to_compl R₂ T₂ hR₂ h2d₂ hdel₂
        hT₂sub hT₂d hT₂ballot hdK hdRk
    let A : ars02Supports m k :=
      ⟨reindexSupport R₂ T₂ hR₂,
        (mem_ars02Supports_iff _).mpr hA₂support⟩
    have hA₂ : A.1 = reindexSupport R₂ T₂ hR₂ := by
      rfl
    have hreindex :
        reindexSupport R₁ T₁ hR₁ =
          reindexSupport R₂ T₂ hR₂ :=
      reindexSupport_eq_of_orderEmbedding_images
        e₁ e₂ R₁ R₂ hR₁ hR₂ hRimage' T₁ T₂ hTimage'
    have hA₁ : A.1 = reindexSupport R₁ T₁ hR₁ := by
      exact hA₂.trans hreindex.symm
    have hbridge₁ :
        carrierRestrictCoeff (d := d) R₁ hR₁ a₁ A =
          GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C₁) B := by
      simpa [T₁] using
        (carrierRestrictCoeff_apply_eq_localCoeff
          embed₁ S₁ a₁ C₁ B R₁ hR₁ A hC₁ hSD₁ hT₁sub hA₁
            hdegree₁)
    have hbridge₂ :
        carrierRestrictCoeff (d := d) R₂ hR₂ a₂ A =
          GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C₂) B := by
      simpa [T₂] using
        (carrierRestrictCoeff_apply_eq_localCoeff
          embed₂ S₂ a₂ C₂ B R₂ hR₂ A hC₂ hSD₂ hT₂sub hA₂
            hdegree₂)
    intro heval
    apply hlocal
    exact hbridge₁.symm.trans
      ((congrFun ((ars02EvaluationHom_bijective hkm).1 heval) A).trans
        hbridge₂)
  classical
  by_cases hzero : GroupPolynomial.coeff
      (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C₁) B = 0
  · have hne₂ :
        GroupPolynomial.coeff
            (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C₂) B ≠ 0 := by
      intro hzero₂'
      exact hlocal (hzero₂' ▸ hzero)
    have hvalid₂ : T₂ ∈ ars02Supports n₂ k ∧ T₂.card ≤ d := by
      by_contra hnot
      exact hne₂ (hzero₂ hnot)
    exact hside₂ hvalid₂.1 hvalid₂.2
  · have hvalid₁ : T₁ ∈ ars02Supports n₁ k ∧ T₁.card ≤ d := by
      by_contra hnot
      exact hzero (hzero₁ hnot)
    exact hside₁ hvalid₁.1 hvalid₁.2

/-! ### Restricted polynomial evaluation through the surviving ARS02 family

This is the evaluation identity for source polynomials used in the physical Claim 8.3
instantiation.  The degree bound first removes source coefficients above `d`,
then Lemma 6.8 supplies the target ballot support for every retained source
term, after which the filtered coefficient evaluation is exactly the
re-enumerated polynomial restriction.
-/

lemma claim83_carrierRestrictPolynomial_eval_eq_of_groupPolynomial
    {n m k d : ℕ} {G : Type*} [AddCommGroup G]
    (hkn : k ≤ n)
    (R : Finset (Fin n)) (hR : R.card = m)
    (h2d : 2 * d ≤ n)
    (hdel : ∀ i ∈ Rᶜ, i.val < n - 2 * d)
    (hdK : d ≤ k) (hdRk : d ≤ m - k)
    (hm : 0 < m)
    (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d)
    (x : Slice m k) :
    GroupPolynomial.eval (carrierRestrictPolynomial R hR p)
        sliceCoordinate x =
      ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R hR
          (ars02Coefficient hkn
            (fun y => GroupPolynomial.eval p sliceCoordinate y))) x := by
  let a : ars02Supports n k → G :=
    ars02Coefficient hkn
      (fun y => GroupPolynomial.eval p sliceCoordinate y)
  have ha : ∀ S : ars02Supports n k, d < S.1.card → a S = 0 := by
    intro S hSd
    exact ars02Coefficient_supported_of_groupPolynomial hkn p hp S hSd
  have hSurvive :
      ∀ S : ars02Supports n k, S.1.card ≤ d → S.1 ⊆ R →
        ars02Support (n := m) (k := k)
          (reindexSupport R S.1 hR) := by
    intro S hSd hSR
    exact ars02Support_restrict_to_compl R S hR h2d hdel hSR hSd
      ((mem_ars02Supports_iff S.1).mp S.2).2 hdK hdRk
  have hcoeff :
      ars02EvaluationHom
          (carrierRestrictCoeff (d := d) R hR a) x =
        ars02EvaluationHom a (carrierLiftSlice R hR x) :=
    carrierRestrictCoeff_eval_eq R hR a ha hSurvive x
  calc
    GroupPolynomial.eval (carrierRestrictPolynomial R hR p)
        sliceCoordinate x =
        GroupPolynomial.eval p sliceCoordinate
          (carrierLiftSlice R hR x) :=
      carrierRestrictPolynomial_eval_eq R hR hm p x
    _ = ars02EvaluationHom a (carrierLiftSlice R hR x) := by
      exact (congrFun
        (ars02EvaluationHom_ars02Coefficient hkn
          (fun y => GroupPolynomial.eval p sliceCoordinate y))
        (carrierLiftSlice R hR x)).symm
    _ = ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R hR a) x :=
      hcoeff.symm

/-! ### Physical-carrier instantiation of Claim 8.3

Here `W` is the common retained carrier (the paper's `V ∪ D`), `C` is a
common outer support, and `p₁`, `p₂` are the two source polynomials on the
physical carriers `U₁`, `U₂`.  The local coefficient polynomials are formed
from the ARS02 coefficients of `p₁` and `p₂`.  The hypotheses `hdel₁` and `hdel₂` say that
every coordinate of `Uᵢ` outside `W` lies in the deleted prefix of length `|Uᵢ| - 2d`, as
Lemma 6.8 requires.
-/

/-- One direction of Claim 8.3 (equal restrictions force agreeing local polynomials), in
contrapositive form: if the local coefficient polynomials
of `p₁` and `p₂` at a common outer support `C ⊆ W \ D` (with `C` inside both carriers) differ at
some point `y`, then the restrictions of `p₁` and `p₂` to the slice on `W` are different
functions. -/
lemma claim83_physical_restrictedPolynomial_ne_of_localEval_ne
    {N k d : ℕ} {G : Type*} [AddCommGroup G]
    (U₁ U₂ D W C : Finset (Fin N))
    (hD₁ : D ⊆ U₁) (hD₂ : D ⊆ U₂)
    (hW₁ : W ⊆ U₁) (hW₂ : W ⊆ U₂)
    (hD_W : D ⊆ W) (hC_W : C ⊆ W)
    (hCdiff₁ : C ⊆ U₁ \ D) (hCdiff₂ : C ⊆ U₂ \ D)
    (hkn₁ : k ≤ U₁.card) (hkn₂ : k ≤ U₂.card)
    (hkm : k ≤ W.card)
    (h2d₁ : 2 * d ≤ U₁.card) (h2d₂ : 2 * d ≤ U₂.card)
    (hdel₁ :
      ∀ i ∈
        (W.preimage (U₁.orderEmbOfFin rfl)
          (U₁.orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < U₁.card - 2 * d)
    (hdel₂ :
      ∀ i ∈
        (W.preimage (U₂.orderEmbOfFin rfl)
          (U₂.orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < U₂.card - 2 * d)
    (hdK : d ≤ k) (hdRk : d ≤ W.card - k)
    (hm : 0 < W.card)
    (p₁ : GroupPolynomial (Fin U₁.card) G)
    (p₂ : GroupPolynomial (Fin U₂.card) G)
    (hp₁ : p₁.HasDegreeAtMost d) (hp₂ : p₂.HasDegreeAtMost d)
    (y : (↥D) → Bool)
    (hlocal :
      GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U₁ D hD₁)
            ((U₁ \ D).preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn)
            (ars02Coefficient hkn₁
              (fun z => GroupPolynomial.eval p₁ sliceCoordinate z))
            (C.preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y ≠
        GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U₂ D hD₂)
            ((U₂ \ D).preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn)
            (ars02Coefficient hkn₂
              (fun z => GroupPolynomial.eval p₂ sliceCoordinate z))
            (C.preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y) :
    (fun x : Slice W.card k =>
        GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₁ W hW₁)
            p₁)
          sliceCoordinate x) ≠
      (fun x : Slice W.card k =>
        GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₂ W hW₂)
            p₂)
          sliceCoordinate x) := by
  let e₁ : Fin U₁.card ↪o Fin N := U₁.orderEmbOfFin rfl
  let e₂ : Fin U₂.card ↪o Fin N := U₂.orderEmbOfFin rfl
  let embed₁ : (↥D) ↪ Fin U₁.card :=
    claim83_subsetEmbedding U₁ D hD₁
  let embed₂ : (↥D) ↪ Fin U₂.card :=
    claim83_subsetEmbedding U₂ D hD₂
  let S₁ : Finset (Fin U₁.card) :=
    (U₁ \ D).preimage e₁ e₁.injective.injOn
  let S₂ : Finset (Fin U₂.card) :=
    (U₂ \ D).preimage e₂ e₂.injective.injOn
  let C₁ : Finset (Fin U₁.card) :=
    C.preimage e₁ e₁.injective.injOn
  let C₂ : Finset (Fin U₂.card) :=
    C.preimage e₂ e₂.injective.injOn
  let R₁ : Finset (Fin U₁.card) :=
    W.preimage e₁ e₁.injective.injOn
  let R₂ : Finset (Fin U₂.card) :=
    W.preimage e₂ e₂.injective.injOn
  let a₁ : ars02Supports U₁.card k → G :=
    ars02Coefficient hkn₁
      (fun z => GroupPolynomial.eval p₁ sliceCoordinate z)
  let a₂ : ars02Supports U₂.card k → G :=
    ars02Coefficient hkn₂
      (fun z => GroupPolynomial.eval p₂ sliceCoordinate z)
  have hC₁ : C₁ ⊆ S₁ := by
    intro i hi
    have hiC : e₁ i ∈ C := Finset.mem_preimage.mp hi
    have hiDiff : e₁ i ∈ U₁ \ D := hCdiff₁ hiC
    exact Finset.mem_preimage.mpr hiDiff
  have hC₂ : C₂ ⊆ S₂ := by
    intro i hi
    have hiC : e₂ i ∈ C := Finset.mem_preimage.mp hi
    have hiDiff : e₂ i ∈ U₂ \ D := hCdiff₂ hiC
    exact Finset.mem_preimage.mpr hiDiff
  have hSD₁ : Disjoint S₁ (Finset.univ.image embed₁) := by
    simpa [S₁, e₁, embed₁] using
      (claim83_sourceOuter_disjoint U₁ D hD₁)
  have hSD₂ : Disjoint S₂ (Finset.univ.image embed₂) := by
    simpa [S₂, e₂, embed₂] using
      (claim83_sourceOuter_disjoint U₂ D hD₂)
  have hC₁R : C₁ ⊆ R₁ := by
    intro i hi
    have hiC : e₁ i ∈ C := Finset.mem_preimage.mp hi
    exact Finset.mem_preimage.mpr (hC_W hiC)
  have hC₂R : C₂ ⊆ R₂ := by
    intro i hi
    have hiC : e₂ i ∈ C := Finset.mem_preimage.mp hi
    exact Finset.mem_preimage.mpr (hC_W hiC)
  have hR₁ : R₁.card = W.card := by
    simpa [R₁, e₁] using
      (claim83_card_orderEmbOfFin_preimage U₁ W hW₁)
  have hR₂ : R₂.card = W.card := by
    simpa [R₂, e₂] using
      (claim83_card_orderEmbOfFin_preimage U₂ W hW₂)
  rcases exists_groupPolynomial_coeff_ne_of_eval_ne
      (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C₁)
      (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C₂) y hlocal with ⟨B, hB⟩
  have hB₁R : B.image embed₁ ⊆ R₁ := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    have hiD : e₁ (embed₁ v) = v.1 := by
      simpa [e₁, embed₁] using
        claim83_subsetEmbedding_apply U₁ D hD₁ v
    have hiW : e₁ (embed₁ v) ∈ W := by
      rw [hiD]
      exact hD_W v.2
    have hiR : embed₁ v ∈ W.preimage e₁ e₁.injective.injOn :=
      Finset.mem_preimage.mpr hiW
    simpa [R₁] using hiR
  have hB₂R : B.image embed₂ ⊆ R₂ := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    have hiD : e₂ (embed₂ v) = v.1 := by
      simpa [e₂, embed₂] using
        claim83_subsetEmbedding_apply U₂ D hD₂ v
    have hiW : e₂ (embed₂ v) ∈ W := by
      rw [hiD]
      exact hD_W v.2
    have hiR : embed₂ v ∈ W.preimage e₂ e₂.injective.injOn :=
      Finset.mem_preimage.mpr hiW
    simpa [R₂] using hiR
  have hCimage : C₁.image e₁ = C₂.image e₂ := by
    have h₁ : C₁.image e₁ = C := by
      simpa [C₁, e₁] using
        claim83_image_orderEmbOfFin_preimage U₁ C
          (fun v hv => (Finset.mem_sdiff.mp (hCdiff₁ hv)).1)
    have h₂ : C₂.image e₂ = C := by
      simpa [C₂, e₂] using
        claim83_image_orderEmbOfFin_preimage U₂ C
          (fun v hv => (Finset.mem_sdiff.mp (hCdiff₂ hv)).1)
    exact h₁.trans h₂.symm
  have hBimage :
      (B.image embed₁).image e₁ =
        (B.image embed₂).image e₂ := by
    have h₁ := claim83_image_subsetEmbedding U₁ D hD₁ B
    have h₂ := claim83_image_subsetEmbedding U₂ D hD₂ B
    simpa [e₁, embed₁, e₂, embed₂] using h₁.trans h₂.symm
  have hRimage : R₁.image e₁ = R₂.image e₂ := by
    have h₁ : R₁.image e₁ = W := by
      simpa [R₁, e₁] using
        claim83_image_orderEmbOfFin_preimage U₁ W hW₁
    have h₂ : R₂.image e₂ = W := by
      simpa [R₂, e₂] using
        claim83_image_orderEmbOfFin_preimage U₂ W hW₂
    exact h₁.trans h₂.symm
  have hdegree₁ :
      ∀ T : ars02Supports U₁.card k, d < T.1.card → a₁ T = 0 := by
    intro T hTd
    exact ars02Coefficient_supported_of_groupPolynomial hkn₁ p₁ hp₁ T hTd
  have hdegree₂ :
      ∀ T : ars02Supports U₂.card k, d < T.1.card → a₂ T = 0 := by
    intro T hTd
    exact ars02Coefficient_supported_of_groupPolynomial hkn₂ p₂ hp₂ T hTd
  have htarget :
      ars02EvaluationHom (carrierRestrictCoeff (d := d) R₁ hR₁ a₁) ≠
        ars02EvaluationHom (carrierRestrictCoeff (d := d) R₂ hR₂ a₂) :=
    claim83_targetEvaluation_ne_of_localCoeff_ne
      hkm e₁ e₂ embed₁ embed₂ S₁ S₂ C₁ C₂ B R₁ R₂ hR₁ hR₂
      h2d₁ h2d₂ (by simpa [R₁, e₁] using hdel₁)
      (by simpa [R₂, e₂] using hdel₂)
      hdK hdRk hC₁ hC₂ hSD₁ hSD₂ hC₁R hC₂R hB₁R hB₂R
      hCimage hBimage hRimage a₁ a₂ hdegree₁ hdegree₂ hB
  intro heq
  apply htarget
  funext x
  have h₁ :=
    claim83_carrierRestrictPolynomial_eval_eq_of_groupPolynomial
      hkn₁ R₁ hR₁ h2d₁ (by simpa [R₁, e₁] using hdel₁)
      hdK hdRk hm p₁ hp₁ x
  have h₂ :=
    claim83_carrierRestrictPolynomial_eval_eq_of_groupPolynomial
      hkn₂ R₂ hR₂ h2d₂ (by simpa [R₂, e₂] using hdel₂)
      hdK hdRk hm p₂ hp₂ x
  exact h₁.symm.trans ((congrFun heq x).trans h₂)

lemma claim83_retained_preimage_eq_outer_union_D
    {α : Type*} [LinearOrder α] [DecidableEq α]
    (U W D : Finset α) (hD : D ⊆ W) (hDU : D ⊆ U) :
    W.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn =
      (W \ D).preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn ∪
        (Finset.univ.image (claim83_subsetEmbedding U D hDU)) := by
  ext i
  constructor
  · intro hi
    have hiW : U.orderEmbOfFin rfl i ∈ W := by
      exact Finset.mem_preimage.mp hi
    by_cases hiD : U.orderEmbOfFin rfl i ∈ D
    · let v : D := ⟨U.orderEmbOfFin rfl i, hiD⟩
      apply Finset.mem_union.mpr
      refine Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩)
      apply (U.orderEmbOfFin rfl).injective
      rw [claim83_subsetEmbedding_apply U D hDU v]
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_preimage.mpr
      exact Finset.mem_sdiff.mpr ⟨hiW, hiD⟩
  · intro hi
    rcases Finset.mem_union.mp hi with hiOuter | hiD
    · exact Finset.mem_preimage.mpr (Finset.mem_sdiff.mp
        (Finset.mem_preimage.mp hiOuter)).1
    · rcases Finset.mem_image.mp hiD with ⟨v, hv, hvi⟩
      apply Finset.mem_preimage.mpr
      rw [← hvi]
      rw [claim83_subsetEmbedding_apply U D hDU v]
      exact hD v.2

lemma claim83_sum_preimage_powerset
    {α : Type*} [LinearOrder α] [DecidableEq α]
    {G : Type*} [AddCommGroup G]
    (U Q : Finset α) (hQ : Q ⊆ U)
    (f : Finset (Fin U.card) → G) :
    (∑ C ∈
        (Q.preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn).powerset,
        f C) =
      ∑ C ∈ Q.powerset,
        f (C.preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn) := by
  let e : Fin U.card ↪o α := U.orderEmbOfFin rfl
  let R : Finset (Fin U.card) :=
    Q.preimage e e.injective.injOn
  have hRimage : R.image e = Q := by
    simpa [R, e] using claim83_image_orderEmbOfFin_preimage U Q hQ
  apply Finset.sum_bij (fun C _ => C.image e)
  · intro C hC
    rw [← hRimage]
    exact Finset.mem_powerset.mpr (by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_powerset.mp hC hj, rfl⟩)
  · intro C₁ hC₁ C₂ hC₂ hEq
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have hi' : e i ∈ C₁.image e :=
        Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [hEq] at hi'
      rcases Finset.mem_image.mp hi' with ⟨j, hj, hji⟩
      have : j = i := e.injective hji
      simpa [this] using hj
    · intro hi
      have hi' : e i ∈ C₂.image e :=
        Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [← hEq] at hi'
      rcases Finset.mem_image.mp hi' with ⟨j, hj, hji⟩
      have : j = i := e.injective hji
      simpa [this] using hj
  · intro C hC
    refine ⟨C.preimage e e.injective.injOn, ?_, ?_⟩
    · exact Finset.mem_powerset.mpr (fun i hi =>
        Finset.mem_preimage.mpr
          (Finset.mem_powerset.mp hC (Finset.mem_preimage.mp hi)))
    · simpa [e] using
        claim83_image_orderEmbOfFin_preimage U C
          (fun i hi => hQ (Finset.mem_powerset.mp hC hi))
  · intro C hC
    have hpre :
        (C.image e).preimage e e.injective.injOn = C := by
      apply Finset.ext
      intro i
      constructor
      · intro hi
        rcases Finset.mem_preimage.mp hi with hi'
        rcases Finset.mem_image.mp hi' with ⟨j, hj, hji⟩
        have : j = i := e.injective hji
        simpa [this] using hj
      · intro hi
        exact Finset.mem_preimage.mpr
          (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    rw [hpre]

lemma claim83_restricted_coord_eq_of_common
    {N k : ℕ}
    (U W D : Finset (Fin N))
    (hW : W ⊆ U) (hD_W : D ⊆ W) (hD_U : D ⊆ U)
    (hR :
      (W.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn).card = W.card)
    (hm : 0 < W.card) (x : Slice W.card k) (d : D) :
    sliceCoordinate
        (carrierLiftSlice
          (W.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn)
          hR x)
        (claim83_subsetEmbedding U D hD_U d) =
      sliceCoordinate x (claim83_subsetEmbedding W D hD_W d) := by
  let eU : Fin U.card ↪o Fin N := U.orderEmbOfFin rfl
  let R : Finset (Fin U.card) :=
    W.preimage eU eU.injective.injOn
  have hR' : R.card = W.card := by
    simpa [R, eU] using hR
  let embedU : (↥D) ↪ Fin U.card :=
    claim83_subsetEmbedding U D hD_U
  let embedW : (↥D) ↪ Fin W.card :=
    claim83_subsetEmbedding W D hD_W
  have hRimage : R.image eU = W := by
    simpa [R, eU] using claim83_image_orderEmbOfFin_preimage U W hW
  have horder :
      (R.orderEmbOfFin hR').trans eU = W.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique'
    intro i
    change eU (R.orderEmbOfFin hR' i) ∈ W
    have hi : eU (R.orderEmbOfFin hR' i) ∈ R.image eU :=
      Finset.mem_image.mpr
        ⟨R.orderEmbOfFin hR' i, Finset.orderEmbOfFin_mem R hR' i, rfl⟩
    simpa only [hRimage] using hi
  have hRmem :
      embedU d ∈ R := by
    apply Finset.mem_preimage.mpr
    rw [show eU (embedU d) = d.1 by
      simpa [eU, embedU] using claim83_subsetEmbedding_apply U D hD_U d]
    exact hD_W d.2
  have hcoord :
      R.orderEmbOfFin hR' (embedW d) = embedU d := by
    apply eU.injective
    calc
      eU (R.orderEmbOfFin hR' (embedW d)) =
          W.orderEmbOfFin rfl (embedW d) := by
            exact congrArg
              (fun f : Fin W.card ↪o Fin N => f (embedW d)) horder
      _ = d.1 := by
        simpa [embedW] using claim83_subsetEmbedding_apply W D hD_W d
      _ = eU (embedU d) := by
        symm
        simpa [eU, embedU] using claim83_subsetEmbedding_apply U D hD_U d
  have hmap :
      carrierCoordMap R hR' hm (embedU d) = embedW d := by
    apply (R.orderEmbOfFin hR').injective
    rw [carrierCoordMap_apply_of_mem R hR' hm hRmem]
    exact hcoord.symm
  change sliceCoordinate (carrierLiftSlice R hR' x) (embedU d) =
    sliceCoordinate x (embedW d)
  rw [carrierLift_coord_eq_of_mem R hR' hm x hRmem, hmap]

lemma claim83_sum_preimage_powerset_filter
    {α : Type*} [LinearOrder α] [DecidableEq α]
    {G : Type*} [AddCommGroup G]
    (U Q : Finset α) (hQ : Q ⊆ U) (d : ℕ)
    (f : Finset (Fin U.card) → G) :
    (∑ C ∈
        (Q.preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn).powerset.filter
            (fun C => C.card ≤ d),
        f C) =
      ∑ C ∈ Q.powerset.filter (fun C => C.card ≤ d),
        f (C.preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn) := by
  let e : Fin U.card ↪o α := U.orderEmbOfFin rfl
  let R : Finset (Fin U.card) :=
    Q.preimage e e.injective.injOn
  have h :=
    claim83_sum_preimage_powerset U Q hQ
      (fun C => if C.card ≤ d then f C else 0)
  have hcard :
      ∀ C ∈ Q.powerset,
        (C.preimage e e.injective.injOn).card = C.card := by
    intro C hC
    have hCU : C ⊆ U :=
      (Finset.mem_powerset.mp hC).trans hQ
    simpa [e] using
      claim83_card_orderEmbOfFin_preimage U C
        hCU
  have h' :
      (∑ C ∈ R.powerset, if C.card ≤ d then f C else 0) =
        ∑ C ∈ Q.powerset,
          if C.card ≤ d then
            f (C.preimage e e.injective.injOn)
          else 0 := by
    calc
      (∑ C ∈ R.powerset, if C.card ≤ d then f C else 0) =
          ∑ C ∈ Q.powerset,
            if (C.preimage e e.injective.injOn).card ≤ d then
              f (C.preimage e e.injective.injOn)
            else 0 := by
              simpa [R] using h
      _ = ∑ C ∈ Q.powerset,
            if C.card ≤ d then
              f (C.preimage e e.injective.injOn)
            else 0 := by
              apply Finset.sum_congr rfl
              intro C hC
              rw [hcard C hC]
  calc
    (∑ C ∈ R.powerset.filter (fun C => C.card ≤ d), f C) =
        ∑ C ∈ R.powerset, if C.card ≤ d then f C else 0 := by
          simpa using
            (Finset.sum_filter (s := R.powerset)
              (p := fun C => C.card ≤ d) (f := f))
    _ = ∑ C ∈ Q.powerset,
        if C.card ≤ d then f (C.preimage e e.injective.injOn) else 0 := h'
    _ = ∑ C ∈ Q.powerset.filter (fun C => C.card ≤ d),
        f (C.preimage e e.injective.injOn) := by
          symm
          simpa using
            (Finset.sum_filter (s := Q.powerset)
              (p := fun C => C.card ≤ d)
              (f := fun C =>
                f (C.preimage e e.injective.injOn)))

lemma claim83_preimage_subset_lift_iff_common
    {N k : ℕ}
    (U W Q : Finset (Fin N))
    (hW : W ⊆ U) (hQW : Q ⊆ W)
    (hR :
      (W.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn).card = W.card)
    (x : Slice W.card k) :
    Q.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn ⊆
        (carrierLiftSlice
          (W.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn)
          hR x).1 ↔
      Q ⊆ x.1.image (W.orderEmbOfFin rfl) := by
  let eU : Fin U.card ↪o Fin N := U.orderEmbOfFin rfl
  let R : Finset (Fin U.card) :=
    W.preimage eU eU.injective.injOn
  have hR' : R.card = W.card := by
    simpa [R, eU] using hR
  have hRimage : R.image eU = W := by
    simpa [R, eU] using claim83_image_orderEmbOfFin_preimage U W hW
  have horder :
      (R.orderEmbOfFin hR').trans eU = W.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique'
    intro i
    change eU (R.orderEmbOfFin hR' i) ∈ W
    have hi : eU (R.orderEmbOfFin hR' i) ∈ R.image eU :=
      Finset.mem_image.mpr
        ⟨R.orderEmbOfFin hR' i, Finset.orderEmbOfFin_mem R hR' i, rfl⟩
    simpa only [hRimage] using hi
  have hQpre :
      Q.preimage eU eU.injective.injOn ⊆
        (carrierLiftSlice R hR' x).1 ↔
      Q ⊆ x.1.image (W.orderEmbOfFin rfl) := by
    constructor
    · intro hQpre q hq
      let j : Fin W.card :=
        (W.orderIsoOfFin rfl).symm ⟨q, hQW hq⟩
      have hjq : W.orderEmbOfFin rfl j = q := by
        exact congrArg Subtype.val
          ((W.orderIsoOfFin rfl).apply_symm_apply ⟨q, hQW hq⟩)
      have hUj :
          eU (R.orderEmbOfFin hR' j) = q := by
        calc
          eU (R.orderEmbOfFin hR' j) =
              W.orderEmbOfFin rfl j := by
                exact congrArg
                  (fun f : Fin W.card ↪o Fin N => f j) horder
          _ = q := hjq
      have hpre :
          R.orderEmbOfFin hR' j ∈ Q.preimage eU eU.injective.injOn := by
        apply Finset.mem_preimage.mpr
        rw [hUj]
        exact hq
      rcases Finset.mem_image.mp (hQpre hpre) with ⟨l, hl, hlj⟩
      have hlj' : l = j :=
        (R.orderEmbOfFin hR').injective hlj
      apply Finset.mem_image.mpr
      exact ⟨j, by simpa [hlj'] using hl, hjq⟩
    · intro hQx i hi
      have hiQ : eU i ∈ Q := Finset.mem_preimage.mp hi
      have hiW : eU i ∈ W := hQW hiQ
      let j : Fin W.card :=
        (W.orderIsoOfFin rfl).symm ⟨eU i, hiW⟩
      have hji : W.orderEmbOfFin rfl j = eU i := by
        exact congrArg Subtype.val
          ((W.orderIsoOfFin rfl).apply_symm_apply ⟨eU i, hiW⟩)
      rcases Finset.mem_image.mp (hQx hiQ) with ⟨l, hl, hli⟩
      have hlj : l = j :=
        (W.orderEmbOfFin rfl).injective (hli.trans hji.symm)
      have hjx : j ∈ x.1 := by
        simpa [hlj] using hl
      have hcoord :
          R.orderEmbOfFin hR' j = i := by
        apply eU.injective
        calc
          eU (R.orderEmbOfFin hR' j) =
              W.orderEmbOfFin rfl j := by
                exact congrArg
                  (fun f : Fin W.card ↪o Fin N => f j) horder
          _ = eU i := hji
      exact Finset.mem_image.mpr ⟨j, hjx, hcoord⟩
  simpa [R, eU] using hQpre

lemma claim83_physical_grouped_eval_eq_of_localEval_eq
    {N k d : ℕ} {G : Type*} [AddCommGroup G]
    (U₁ U₂ D W : Finset (Fin N))
    (hD₁ : D ⊆ U₁) (hD₂ : D ⊆ U₂)
    (hW₁ : W ⊆ U₁) (hW₂ : W ⊆ U₂)
    (hD_W : D ⊆ W)
    (hkn₁ : k ≤ U₁.card) (hkn₂ : k ≤ U₂.card)
    (hm : 0 < W.card)
    (p₁ : GroupPolynomial (Fin U₁.card) G)
    (p₂ : GroupPolynomial (Fin U₂.card) G)
    (hp₁ : p₁.HasDegreeAtMost d) (hp₂ : p₂.HasDegreeAtMost d)
    (hlocal :
      ∀ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
        ∀ y : (↥D) → Bool,
        GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U₁ D hD₁)
              ((U₁ \ D).preimage (U₁.orderEmbOfFin rfl)
                (U₁.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn₁
                (fun z => GroupPolynomial.eval p₁ sliceCoordinate z))
              (C.preimage (U₁.orderEmbOfFin rfl)
                (U₁.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U₂ D hD₂)
              ((U₂ \ D).preimage (U₂.orderEmbOfFin rfl)
                (U₂.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn₂
                (fun z => GroupPolynomial.eval p₂ sliceCoordinate z))
              (C.preimage (U₂.orderEmbOfFin rfl)
                (U₂.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y) :
    ∀ x : Slice W.card k,
      GroupPolynomial.eval p₁ sliceCoordinate
          (carrierLiftSlice
            (W.preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₁ W hW₁) x) =
        GroupPolynomial.eval p₂ sliceCoordinate
          (carrierLiftSlice
            (W.preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₂ W hW₂) x) := by
  let e₁ : Fin U₁.card ↪o Fin N := U₁.orderEmbOfFin rfl
  let e₂ : Fin U₂.card ↪o Fin N := U₂.orderEmbOfFin rfl
  let embed₁ : (↥D) ↪ Fin U₁.card :=
    claim83_subsetEmbedding U₁ D hD₁
  let embed₂ : (↥D) ↪ Fin U₂.card :=
    claim83_subsetEmbedding U₂ D hD₂
  let S₁ : Finset (Fin U₁.card) :=
    (U₁ \ D).preimage e₁ e₁.injective.injOn
  let S₂ : Finset (Fin U₂.card) :=
    (U₂ \ D).preimage e₂ e₂.injective.injOn
  let V₁ : Finset (Fin U₁.card) :=
    (W \ D).preimage e₁ e₁.injective.injOn
  let V₂ : Finset (Fin U₂.card) :=
    (W \ D).preimage e₂ e₂.injective.injOn
  let R₁ : Finset (Fin U₁.card) :=
    W.preimage e₁ e₁.injective.injOn
  let R₂ : Finset (Fin U₂.card) :=
    W.preimage e₂ e₂.injective.injOn
  let a₁ : ars02Supports U₁.card k → G :=
    ars02Coefficient hkn₁
      (fun z => GroupPolynomial.eval p₁ sliceCoordinate z)
  let a₂ : ars02Supports U₂.card k → G :=
    ars02Coefficient hkn₂
      (fun z => GroupPolynomial.eval p₂ sliceCoordinate z)
  have hR₁orig :
      (W.preimage (U₁.orderEmbOfFin rfl)
        (U₁.orderEmbOfFin rfl).injective.injOn).card = W.card :=
    claim83_card_orderEmbOfFin_preimage U₁ W hW₁
  have hR₂orig :
      (W.preimage (U₂.orderEmbOfFin rfl)
        (U₂.orderEmbOfFin rfl).injective.injOn).card = W.card :=
    claim83_card_orderEmbOfFin_preimage U₂ W hW₂
  have hR₁ : R₁.card = W.card := by
    simpa [R₁, e₁] using hR₁orig
  have hR₂ : R₂.card = W.card := by
    simpa [R₂, e₂] using hR₂orig
  have hcarrier₁ :
      S₁ ∪ Finset.univ.image embed₁ = Finset.univ := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_univ _
    · intro hi
      apply Finset.mem_union.mpr
      by_cases hiD : e₁ i ∈ D
      · right
        let v : D := ⟨e₁ i, hiD⟩
        refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
        apply e₁.injective
        rw [claim83_subsetEmbedding_apply U₁ D hD₁ v]
      · left
        apply Finset.mem_preimage.mpr
        exact Finset.mem_sdiff.mpr
          ⟨Finset.orderEmbOfFin_mem (s := U₁) (h := rfl) i, hiD⟩
  have hcarrier₂ :
      S₂ ∪ Finset.univ.image embed₂ = Finset.univ := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_univ _
    · intro hi
      apply Finset.mem_union.mpr
      by_cases hiD : e₂ i ∈ D
      · right
        let v : D := ⟨e₂ i, hiD⟩
        refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
        apply e₂.injective
        rw [claim83_subsetEmbedding_apply U₂ D hD₂ v]
      · left
        apply Finset.mem_preimage.mpr
        exact Finset.mem_sdiff.mpr
          ⟨Finset.orderEmbOfFin_mem (s := U₂) (h := rfl) i, hiD⟩
  have hV₁ : V₁ ⊆ S₁ := by
    intro i hi
    change i ∈ (W \ D).preimage e₁ e₁.injective.injOn at hi
    have hi' := Finset.mem_sdiff.mp (Finset.mem_preimage.mp hi)
    change i ∈ (U₁ \ D).preimage e₁ e₁.injective.injOn
    apply Finset.mem_preimage.mpr
    exact Finset.mem_sdiff.mpr ⟨hW₁ hi'.1, hi'.2⟩
  have hV₂ : V₂ ⊆ S₂ := by
    intro i hi
    change i ∈ (W \ D).preimage e₂ e₂.injective.injOn at hi
    have hi' := Finset.mem_sdiff.mp (Finset.mem_preimage.mp hi)
    change i ∈ (U₂ \ D).preimage e₂ e₂.injective.injOn
    apply Finset.mem_preimage.mpr
    exact Finset.mem_sdiff.mpr ⟨hW₂ hi'.1, hi'.2⟩
  have hSD₁ : Disjoint S₁ (Finset.univ.image embed₁) := by
    simpa [S₁, e₁, embed₁] using
      claim83_sourceOuter_disjoint U₁ D hD₁
  have hSD₂ : Disjoint S₂ (Finset.univ.image embed₂) := by
    simpa [S₂, e₂, embed₂] using
      claim83_sourceOuter_disjoint U₂ D hD₂
  have hret₁ : R₁ = V₁ ∪ Finset.univ.image embed₁ := by
    simpa [R₁, V₁, e₁, embed₁] using
      claim83_retained_preimage_eq_outer_union_D
        U₁ W D hD_W hD₁
  have hret₂ : R₂ = V₂ ∪ Finset.univ.image embed₂ := by
    simpa [R₂, V₂, e₂, embed₂] using
      claim83_retained_preimage_eq_outer_union_D
        U₂ W D hD_W hD₂
  have hQ₁ : W \ D ⊆ U₁ := fun v hv =>
    hW₁ (Finset.mem_sdiff.mp hv).1
  have hQ₂ : W \ D ⊆ U₂ := fun v hv =>
    hW₂ (Finset.mem_sdiff.mp hv).1
  intro x
  let y : (↥D) → Bool :=
    fun v => sliceCoordinate x (claim83_subsetEmbedding W D hD_W v)
  let z₁ : Slice U₁.card k := carrierLiftSlice R₁ hR₁ x
  let z₂ : Slice U₂.card k := carrierLiftSlice R₂ hR₂ x
  have hz₁ : z₁.1 ⊆ V₁ ∪ Finset.univ.image embed₁ := by
    change (carrierLiftSlice R₁ hR₁ x).1 ⊆
      V₁ ∪ Finset.univ.image embed₁
    rw [← hret₁]
    exact carrierLiftSlice_subset R₁ hR₁ x
  have hz₂ : z₂.1 ⊆ V₂ ∪ Finset.univ.image embed₂ := by
    change (carrierLiftSlice R₂ hR₂ x).1 ⊆
      V₂ ∪ Finset.univ.image embed₂
    rw [← hret₂]
    exact carrierLiftSlice_subset R₂ hR₂ x
  have hy₁ :
      (fun v : (↥D) => sliceCoordinate z₁ (embed₁ v)) = y := by
    funext v
    simpa [z₁, R₁, e₁, embed₁, y] using
      claim83_restricted_coord_eq_of_common
        U₁ W D hW₁ hD_W hD₁ hR₁orig hm x v
  have hy₂ :
      (fun v : (↥D) => sliceCoordinate z₂ (embed₂ v)) = y := by
    funext v
    simpa [z₂, R₂, e₂, embed₂, y] using
      claim83_restricted_coord_eq_of_common
        U₂ W D hW₂ hD_W hD₂ hR₂orig hm x v
  have heval₁ :
      GroupPolynomial.eval p₁ sliceCoordinate z₁ =
        ∑ C ∈ V₁.powerset.filter (fun C => C.card ≤ d),
          if C ⊆ z₁.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C)
              (fun z i => z i) y
          else 0 := by
    have h :=
      claim83_sourcePolynomial_eval_eq_degree_cutoff_grouping_restrict
        hkn₁ embed₁ S₁ V₁ hcarrier₁ hV₁ hSD₁ p₁ hp₁
        z₁ hz₁
    simpa [a₁, hy₁] using h
  have heval₂ :
      GroupPolynomial.eval p₂ sliceCoordinate z₂ =
        ∑ C ∈ V₂.powerset.filter (fun C => C.card ≤ d),
          if C ⊆ z₂.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C)
              (fun z i => z i) y
          else 0 := by
    have h :=
      claim83_sourcePolynomial_eval_eq_degree_cutoff_grouping_restrict
        hkn₂ embed₂ S₂ V₂ hcarrier₂ hV₂ hSD₂ p₂ hp₂
        z₂ hz₂
    simpa [a₂, hy₂] using h
  have hsum₁ :
      (∑ C ∈ V₁.powerset.filter (fun C => C.card ≤ d),
          if C ⊆ z₁.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C)
              (fun z i => z i) y
          else 0) =
        ∑ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
          if C.preimage e₁ e₁.injective.injOn ⊆ z₁.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₁ S₁ a₁
                (C.preimage e₁ e₁.injective.injOn))
              (fun z i => z i) y
          else 0 := by
    simpa [V₁, e₁] using
      claim83_sum_preimage_powerset_filter
        U₁ (W \ D) hQ₁ d
        (fun C => if C ⊆ z₁.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C)
            (fun z i => z i) y
        else 0)
  have hsum₂ :
      (∑ C ∈ V₂.powerset.filter (fun C => C.card ≤ d),
          if C ⊆ z₂.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C)
              (fun z i => z i) y
          else 0) =
        ∑ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
          if C.preimage e₂ e₂.injective.injOn ⊆ z₂.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₂ S₂ a₂
                (C.preimage e₂ e₂.injective.injOn))
              (fun z i => z i) y
          else 0 := by
    simpa [V₂, e₂] using
      claim83_sum_preimage_powerset_filter
        U₂ (W \ D) hQ₂ d
        (fun C => if C ⊆ z₂.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C)
            (fun z i => z i) y
        else 0)
  have hguard₁ (C : Finset (Fin N)) (hC : C ⊆ W \ D) :
      C.preimage e₁ e₁.injective.injOn ⊆ z₁.1 ↔
        C ⊆ x.1.image (W.orderEmbOfFin rfl) := by
    have hCW : C ⊆ W := fun v hv =>
      (Finset.mem_sdiff.mp (hC hv)).1
    simpa [z₁, R₁, e₁] using
      claim83_preimage_subset_lift_iff_common
        U₁ W C hW₁ hCW hR₁orig x
  have hguard₂ (C : Finset (Fin N)) (hC : C ⊆ W \ D) :
      C.preimage e₂ e₂.injective.injOn ⊆ z₂.1 ↔
        C ⊆ x.1.image (W.orderEmbOfFin rfl) := by
    have hCW : C ⊆ W := fun v hv =>
      (Finset.mem_sdiff.mp (hC hv)).1
    simpa [z₂, R₂, e₂] using
      claim83_preimage_subset_lift_iff_common
        U₂ W C hW₂ hCW hR₂orig x
  have hterm (C : Finset (Fin N))
      (hC : C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d)) :
      (if C.preimage e₁ e₁.injective.injOn ⊆ z₁.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed₁ S₁ a₁
              (C.preimage e₁ e₁.injective.injOn))
            (fun z i => z i) y
        else 0) =
      (if C.preimage e₂ e₂.injective.injOn ⊆ z₂.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed₂ S₂ a₂
              (C.preimage e₂ e₂.injective.injOn))
            (fun z i => z i) y
        else 0) := by
    have hCsub : C ⊆ W \ D :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    by_cases hCx : C ⊆ x.1.image (W.orderEmbOfFin rfl)
    · rw [ite_eq_left ((hguard₁ C hCsub).mpr hCx),
        ite_eq_left ((hguard₂ C hCsub).mpr hCx)]
      simpa [a₁, a₂, S₁, S₂, e₁, e₂, embed₁, embed₂] using
        hlocal C hC y
    · rw [ite_eq_right (fun h => hCx ((hguard₁ C hCsub).mp h)),
        ite_eq_right (fun h => hCx ((hguard₂ C hCsub).mp h))]
  have hsum :
      (∑ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
          if C.preimage e₁ e₁.injective.injOn ⊆ z₁.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₁ S₁ a₁
                (C.preimage e₁ e₁.injective.injOn))
              (fun z i => z i) y
          else 0) =
        ∑ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
          if C.preimage e₂ e₂.injective.injOn ⊆ z₂.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial embed₂ S₂ a₂
                (C.preimage e₂ e₂.injective.injOn))
              (fun z i => z i) y
          else 0 := by
    apply Finset.sum_congr rfl
    intro C hC
    exact hterm C hC
  have hpoly : GroupPolynomial.eval p₁ sliceCoordinate z₁ =
      GroupPolynomial.eval p₂ sliceCoordinate z₂ := by
    calc
      GroupPolynomial.eval p₁ sliceCoordinate z₁ =
          ∑ C ∈ V₁.powerset.filter (fun C => C.card ≤ d),
            if C ⊆ z₁.1 then
              GroupPolynomial.eval
                (ars02LocalCoeffPolynomial embed₁ S₁ a₁ C)
                (fun z i => z i) y
            else 0 := heval₁
      _ = ∑ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
            if C.preimage e₁ e₁.injective.injOn ⊆ z₁.1 then
              GroupPolynomial.eval
                (ars02LocalCoeffPolynomial embed₁ S₁ a₁
                  (C.preimage e₁ e₁.injective.injOn))
                (fun z i => z i) y
            else 0 := hsum₁
      _ = ∑ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
            if C.preimage e₂ e₂.injective.injOn ⊆ z₂.1 then
              GroupPolynomial.eval
                (ars02LocalCoeffPolynomial embed₂ S₂ a₂
                  (C.preimage e₂ e₂.injective.injOn))
                (fun z i => z i) y
            else 0 := hsum
      _ = ∑ C ∈ V₂.powerset.filter (fun C => C.card ≤ d),
            if C ⊆ z₂.1 then
              GroupPolynomial.eval
                (ars02LocalCoeffPolynomial embed₂ S₂ a₂ C)
                (fun z i => z i) y
            else 0 := hsum₂.symm
      _ = GroupPolynomial.eval p₂ sliceCoordinate z₂ := heval₂.symm
  simpa [z₁, R₁, e₁, z₂, R₂, e₂] using hpoly

end

/-- The other direction of Claim 8.3: if the local coefficient polynomials of `p₁` and `p₂` agree
at every outer support `C ⊆ W \ D` with `|C| ≤ d`, then `p₁` and `p₂` restrict to the same
function on the slice on `W`. -/
lemma claim83_physical_restrictedPolynomial_eq_of_localEval_eq
    {N k d : ℕ} {G : Type*} [AddCommGroup G]
    (U₁ U₂ D W : Finset (Fin N))
    (hD₁ : D ⊆ U₁) (hD₂ : D ⊆ U₂)
    (hW₁ : W ⊆ U₁) (hW₂ : W ⊆ U₂)
    (hD_W : D ⊆ W)
    (hkn₁ : k ≤ U₁.card) (hkn₂ : k ≤ U₂.card)
    (hm : 0 < W.card)
    (p₁ : GroupPolynomial (Fin U₁.card) G)
    (p₂ : GroupPolynomial (Fin U₂.card) G)
    (hp₁ : p₁.HasDegreeAtMost d) (hp₂ : p₂.HasDegreeAtMost d)
    (hlocal :
      ∀ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
        ∀ y : (↥D) → Bool,
        GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U₁ D hD₁)
              ((U₁ \ D).preimage (U₁.orderEmbOfFin rfl)
                (U₁.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn₁
                (fun z => GroupPolynomial.eval p₁ sliceCoordinate z))
              (C.preimage (U₁.orderEmbOfFin rfl)
                (U₁.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U₂ D hD₂)
              ((U₂ \ D).preimage (U₂.orderEmbOfFin rfl)
                (U₂.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn₂
                (fun z => GroupPolynomial.eval p₂ sliceCoordinate z))
              (C.preimage (U₂.orderEmbOfFin rfl)
                (U₂.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y) :
    (fun x : Slice W.card k =>
        GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₁ W hW₁)
            p₁)
          sliceCoordinate x) =
      (fun x : Slice W.card k =>
        GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₂ W hW₂)
            p₂)
          sliceCoordinate x) := by
  funext x
  have hgroup :=
    claim83_physical_grouped_eval_eq_of_localEval_eq
      U₁ U₂ D W hD₁ hD₂ hW₁ hW₂ hD_W hkn₁ hkn₂ hm p₁ p₂ hp₁ hp₂
      hlocal x
  have hR₁ :=
    claim83_card_orderEmbOfFin_preimage U₁ W hW₁
  have hR₂ :=
    claim83_card_orderEmbOfFin_preimage U₂ W hW₂
  calc
    GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn)
            hR₁ p₁)
          sliceCoordinate x =
        GroupPolynomial.eval p₁ sliceCoordinate
          (carrierLiftSlice
            (W.preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn)
            hR₁ x) := by
          simpa using
            carrierRestrictPolynomial_eval_eq
              (W.preimage (U₁.orderEmbOfFin rfl)
                (U₁.orderEmbOfFin rfl).injective.injOn)
              hR₁ hm p₁ x
    _ = GroupPolynomial.eval p₂ sliceCoordinate
          (carrierLiftSlice
            (W.preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn)
            hR₂ x) := hgroup
    _ = GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn)
            hR₂ p₂)
          sliceCoordinate x := by
          symm
          simpa using
            carrierRestrictPolynomial_eval_eq
              (W.preimage (U₂.orderEmbOfFin rfl)
                (U₂.orderEmbOfFin rfl).injective.injOn)
              hR₂ hm p₂ x
/-- Claim 8.3 of TR26-152: two degree-`d` source polynomials on carriers `U₁ ⊇ W` and `U₂ ⊇ W`
restrict to the same function on the slice on `W` if and only if their local coefficient
polynomials agree at every outer support `C ⊆ W \ D` with `|C| ≤ d`, under the deleted-prefix
hypotheses `hdel₁`, `hdel₂` of Lemma 6.8. -/
lemma claim83_physical_restrictedPolynomial_eq_iff_localEval_eq
    {N k d : ℕ} {G : Type*} [AddCommGroup G]
    (U₁ U₂ D W : Finset (Fin N))
    (hD₁ : D ⊆ U₁) (hD₂ : D ⊆ U₂)
    (hW₁ : W ⊆ U₁) (hW₂ : W ⊆ U₂)
    (hD_W : D ⊆ W)
    (hkn₁ : k ≤ U₁.card) (hkn₂ : k ≤ U₂.card)
    (hkm : k ≤ W.card)
    (h2d₁ : 2 * d ≤ U₁.card) (h2d₂ : 2 * d ≤ U₂.card)
    (hdel₁ :
      ∀ i ∈
        (W.preimage (U₁.orderEmbOfFin rfl)
          (U₁.orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < U₁.card - 2 * d)
    (hdel₂ :
      ∀ i ∈
        (W.preimage (U₂.orderEmbOfFin rfl)
          (U₂.orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < U₂.card - 2 * d)
    (hdK : d ≤ k) (hdRk : d ≤ W.card - k)
    (hm : 0 < W.card)
    (p₁ : GroupPolynomial (Fin U₁.card) G)
    (p₂ : GroupPolynomial (Fin U₂.card) G)
    (hp₁ : p₁.HasDegreeAtMost d) (hp₂ : p₂.HasDegreeAtMost d) :
    (fun x : Slice W.card k =>
        GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₁.orderEmbOfFin rfl)
              (U₁.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₁ W hW₁)
            p₁)
          sliceCoordinate x) =
      (fun x : Slice W.card k =>
        GroupPolynomial.eval
          (carrierRestrictPolynomial
            (W.preimage (U₂.orderEmbOfFin rfl)
              (U₂.orderEmbOfFin rfl).injective.injOn)
            (claim83_card_orderEmbOfFin_preimage U₂ W hW₂)
            p₂)
          sliceCoordinate x) ↔
      ∀ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
        ∀ y : (↥D) → Bool,
        GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U₁ D hD₁)
              ((U₁ \ D).preimage (U₁.orderEmbOfFin rfl)
                (U₁.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn₁
                (fun z => GroupPolynomial.eval p₁ sliceCoordinate z))
              (C.preimage (U₁.orderEmbOfFin rfl)
                (U₁.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U₂ D hD₂)
              ((U₂ \ D).preimage (U₂.orderEmbOfFin rfl)
                (U₂.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn₂
                (fun z => GroupPolynomial.eval p₂ sliceCoordinate z))
              (C.preimage (U₂.orderEmbOfFin rfl)
                (U₂.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y := by
  classical
  constructor
  · intro heq C hC y
    by_contra hne
    have hCsub : C ⊆ W \ D :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hC_W : C ⊆ W := fun v hv =>
      (Finset.mem_sdiff.mp (hCsub hv)).1
    have hCdiff₁ : C ⊆ U₁ \ D := by
      intro v hv
      exact Finset.mem_sdiff.mpr
        ⟨hW₁ (hC_W hv), (Finset.mem_sdiff.mp (hCsub hv)).2⟩
    have hCdiff₂ : C ⊆ U₂ \ D := by
      intro v hv
      exact Finset.mem_sdiff.mpr
        ⟨hW₂ (hC_W hv), (Finset.mem_sdiff.mp (hCsub hv)).2⟩
    exact
      (claim83_physical_restrictedPolynomial_ne_of_localEval_ne
        U₁ U₂ D W C hD₁ hD₂ hW₁ hW₂ hD_W hC_W hCdiff₁ hCdiff₂
        hkn₁ hkn₂ hkm h2d₁ h2d₂ hdel₁ hdel₂ hdK hdRk hm p₁ p₂ hp₁ hp₂
        y hne) heq
  · intro hlocal
    exact claim83_physical_restrictedPolynomial_eq_of_localEval_eq
      U₁ U₂ D W hD₁ hD₂ hW₁ hW₂ hD_W hkn₁ hkn₂ hm p₁ p₂ hp₁ hp₂
      hlocal

end Slice.LowDegreeTest
