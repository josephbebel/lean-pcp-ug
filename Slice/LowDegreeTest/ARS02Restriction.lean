import Slice.LowDegreeTest.ARS02Graded

/-!
# ARS02 monomials under restriction to a carrier

TR26-152 Lemma 6.8. Restricting a polynomial to the slice points supported in a set `R` of
retained coordinates keeps the monomials supported in `R` and re-enumerates them through the
order embedding of `R` (`carrierRestrictPolynomial`). On coefficients (`carrierRestrictCoeff`):
if two ARS02 coefficient families differ at a support `S ⊆ R` of size at most `d`, their
restrictions to `R` still evaluate differently.
-/

namespace Slice.LowDegreeTest

open Gaussian
open Slice.TopSetBallot
open Slice.YoungBasis

noncomputable section

/-! ### ARS02 monomial survival under a deleted-prefix restriction

This is the finite-carrier form of TR26-152 Lemma 6.8.  A support is
re-enumerated through the retained coordinates.
-/

/-- The support `T`, re-enumerated through the increasing enumeration `Fin m ≃ R` of the retained
coordinates (elements of `T` outside `R` are dropped). -/
noncomputable def reindexSupport {n m : ℕ}
    (R T : Finset (Fin n)) (hR : R.card = m) : Finset (Fin m) :=
  T.preimage (R.orderEmbOfFin hR) (R.orderEmbOfFin hR).injective.injOn

lemma mem_reindexSupport {n m : ℕ}
    (R T : Finset (Fin n)) (hR : R.card = m) (i : Fin m) :
    i ∈ reindexSupport R T hR ↔ R.orderEmbOfFin hR i ∈ T := by
  simp [reindexSupport]

lemma card_reindexSupport_of_subset {n m : ℕ}
    (R T : Finset (Fin n)) (hR : R.card = m) (hT : T ⊆ R) :
    (reindexSupport R T hR).card = T.card := by
  change (T.preimage (R.orderEmbOfFin hR)
      (R.orderEmbOfFin hR).injective.injOn).card = T.card
  rw [Finset.card_preimage]
  have hfilter :
      T.filter (fun x => x ∈ Set.range (R.orderEmbOfFin hR)) = T := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      apply Finset.mem_filter.mpr
      refine ⟨hx, ?_⟩
      have hxR : x ∈ R := hT hx
      let y : Fin m := (R.orderIsoOfFin hR).symm ⟨x, hxR⟩
      refine ⟨y, ?_⟩
      exact congrArg Subtype.val
        ((R.orderIsoOfFin hR).apply_symm_apply ⟨x, hxR⟩)
  rw [hfilter]

lemma card_filter_reindexSupport_lt {n m : ℕ}
    (R T : Finset (Fin n)) (hR : R.card = m) (hT : T ⊆ R)
    (i : Fin m) :
    ((reindexSupport R T hR).filter (fun j => j.val < i.val)).card =
      (T.filter (fun x => x < R.orderEmbOfFin hR i)).card := by
  apply Finset.card_bij (s :=
    (reindexSupport R T hR).filter (fun j => j.val < i.val))
    (t := T.filter (fun x => x < R.orderEmbOfFin hR i))
    (fun a _ => R.orderEmbOfFin hR a)
  · intro a ha
    have haT : R.orderEmbOfFin hR a ∈ T :=
      (mem_reindexSupport R T hR a).mp (Finset.mem_filter.mp ha).1
    have hai : a.val < i.val := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr
      ⟨haT, (R.orderEmbOfFin hR).strictMono hai⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    exact (R.orderEmbOfFin hR).injective heq
  · intro b hb
    have hbT : b ∈ T := (Finset.mem_filter.mp hb).1
    have hbR : b ∈ R := hT hbT
    let a : Fin m := (R.orderIsoOfFin hR).symm ⟨b, hbR⟩
    have hae : R.orderEmbOfFin hR a = b := by
      exact congrArg Subtype.val
        ((R.orderIsoOfFin hR).apply_symm_apply ⟨b, hbR⟩)
    have hai : a.val < i.val := by
      by_contra hnot
      have hge : i.val ≤ a.val := Nat.le_of_not_gt hnot
      have hge' : R.orderEmbOfFin hR i ≤ R.orderEmbOfFin hR a :=
        (R.orderEmbOfFin hR).monotone hge
      have hlt : b < R.orderEmbOfFin hR i := (Finset.mem_filter.mp hb).2
      rw [hae] at hge'
      exact (Nat.not_le_of_lt hlt) hge'
    refine ⟨a, Finset.mem_filter.mpr
      ⟨(mem_reindexSupport R T hR a).mpr ?_, hai⟩, hae⟩
    rw [hae]
    exact hbT

lemma orderEmbOfFin_eq_prefix_of_prefix_subset
    {n m q : ℕ} (R : Finset (Fin n)) (hR : R.card = m)
    (hq : q ≤ m) (hqn : q ≤ n)
    (hp : prefixSet n q ⊆ R) (i : Fin q) :
    R.orderEmbOfFin hR (Fin.castLE hq i) =
      (⟨i.val, lt_of_lt_of_le i.isLt hqn⟩ : Fin n) := by
  let x : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hqn⟩
  have hpi : prefixSet n i.val ⊆ R :=
    (prefixSet_mono (n := n) (j := i.val) (k := q)
      (Nat.le_of_lt i.isLt)).trans hp
  have hxR : x ∈ R := hp (by
    simp only [mem_prefixSet]
    exact i.isLt)
  let j : Fin m := (R.orderIsoOfFin hR).symm ⟨x, hxR⟩
  have hjx : R.orderEmbOfFin hR j = x := by
    exact congrArg Subtype.val
      ((R.orderIsoOfFin hR).apply_symm_apply ⟨x, hxR⟩)
  have hfilter :
      R.filter (fun z => z < x) = prefixSet n i.val := by
    ext z
    constructor
    · intro hz
      have hzlt := (Finset.mem_filter.mp hz).2
      change z.val < i.val at hzlt
      simpa [prefixSet] using hzlt
    · intro hz
      have hzlt := (Finset.mem_filter.mp hz).2
      change z.val < i.val at hzlt
      exact Finset.mem_filter.mpr
        ⟨hpi hz, by change z.val < i.val; exact hzlt⟩
  have hcardx : (R.filter (fun z => z < x)).card = i.val := by
    rw [hfilter]
    exact card_prefixSet (n := n) (k := i.val)
      (Nat.le_of_lt (lt_of_lt_of_le i.isLt hqn))
  have hcardj :
      (R.filter (fun z => z < R.orderEmbOfFin hR j)).card = j.val := by
    exact card_filter_lt_orderEmbOfFin R hR j
  rw [hjx] at hcardj
  have hjval : j.val = i.val := by
    omega
  have hji : j = Fin.castLE hq i := by
    apply Fin.ext
    exact hjval
  simpa [hji] using hjx

lemma prefixSet_subset_reverseFinset_compl_of_mem_lt
    {n d : ℕ} (S : Finset (Fin n))
    (h2d : 2 * d ≤ n)
    (hS : ∀ i ∈ S, i.val < n - 2 * d) :
    prefixSet n (2 * d) ⊆ reverseFinset Sᶜ := by
  intro v hv
  rw [mem_reverseFinset]
  apply Finset.mem_compl.mpr
  intro hvS
  have hlt := hS v.rev hvS
  have hvlt : v.val < 2 * d := by
    simpa [prefixSet] using hv
  simp only [Fin.val_rev] at hlt
  omega

lemma reverse_reindexSupport {n m : ℕ}
    (R T : Finset (Fin n)) (hR : R.card = m) :
    reindexSupport (reverseFinset R) (reverseFinset T)
        ((card_reverseFinset R).trans hR) =
      reverseFinset (reindexSupport R T hR) := by
  ext i
  rw [mem_reindexSupport, mem_reverseFinset,
    reverseFinset_orderEmbOfFin R hR ((card_reverseFinset R).trans hR) i]
  rw [mem_reverseFinset, mem_reindexSupport]
  simp

/-- Survival of ARS02 supports under restriction: if every deleted coordinate (in `Rᶜ`) is
below `n - 2d`, then a suffix-ballot support `T ⊆ R` of size at most `d`, re-enumerated through
`R`, is an ARS02 support for `Slice m k` whenever `d ≤ k` and `d ≤ m - k`. This is the form used
in Claim 8.3 of TR26-152. -/
lemma ars02Support_restrict_to_compl
    {n m k d : ℕ} (R T : Finset (Fin n)) (hR : R.card = m)
    (h2d : 2 * d ≤ n)
    (hS : ∀ i ∈ Rᶜ, i.val < n - 2 * d)
    (hTsub : T ⊆ R) (hTcard : T.card ≤ d)
    (hTballot : suffixBallotCondition T)
    (hdK : d ≤ k) (hdRk : d ≤ m - k) :
    ars02Support (n := m) (k := k) (reindexSupport R T hR) := by
  have hprefix :
      prefixSet n (2 * d) ⊆ reverseFinset R := by
    simpa using
      (prefixSet_subset_reverseFinset_compl_of_mem_lt (Rᶜ)
        h2d hS)
  have h2dm : 2 * d ≤ m := by
    have hcard := Finset.card_le_card hprefix
    simpa [card_prefixSet (n := n) (k := 2 * d) h2d,
      card_reverseFinset, hR] using hcard
  have hTcard' : (reindexSupport R T hR).card = T.card := by
    exact card_reindexSupport_of_subset R T hR hTsub
  refine ⟨?_, ?_⟩
  · apply le_min_iff.mpr
    constructor
    · exact hTcard'.symm ▸ hTcard.trans hdK
    · exact hTcard'.symm ▸ hTcard.trans hdRk
  · unfold suffixBallotCondition ballotCondition
    rw [← reverse_reindexSupport R T hR]
    intro q hq
    by_cases hsmall : q < 2 * d
    · have hqm : q < m := lt_of_lt_of_le hsmall h2dm
      let i : Fin m := ⟨q, hqm⟩
      have hprefixq' : prefixSet n (q + 1) ⊆ reverseFinset R :=
        (prefixSet_mono (n := n) (j := q + 1) (k := 2 * d)
          (by omega)).trans hprefix
      have hqn : q ≤ n := le_trans (Nat.le_of_lt hsmall) h2d
      have hq_lt_n : q < n := lt_of_lt_of_le hsmall h2d
      let i' : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
      have hiorder' := orderEmbOfFin_eq_prefix_of_prefix_subset
        (q := q + 1)
        (reverseFinset R) ((card_reverseFinset R).trans hR)
        (by omega) (by omega) hprefixq' i'
      have hiorder :
          (reverseFinset R).orderEmbOfFin
              ((card_reverseFinset R).trans hR) i =
            (⟨q, hq_lt_n⟩ : Fin n) := by
        simpa [i, i'] using hiorder'
      have hcount := card_filter_reindexSupport_lt
        (reverseFinset R) (reverseFinset T)
        ((card_reverseFinset R).trans hR)
        (by
          intro x hx
          rw [mem_reverseFinset] at hx ⊢
          exact hTsub hx) i
      change 2 * ((reindexSupport (reverseFinset R) (reverseFinset T)
        ((card_reverseFinset R).trans hR)).filter
          (fun j => j.val < q)).card ≤ q
      rw [hcount, hiorder]
      have hfilterEq :
          (reverseFinset T).filter
              (fun x => x < (⟨q, hq_lt_n⟩ : Fin n)) =
            (reverseFinset T).filter (fun x => x.val < q) := by
        ext x
        constructor
        · intro hx
          have hmem := (Finset.mem_filter.mp hx).2
          change x.val < q at hmem
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, hmem⟩
        · intro hx
          have hmem := (Finset.mem_filter.mp hx).2
          change x.val < q at hmem
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, hmem⟩
      rw [hfilterEq]
      simpa [prefixCount] using hTballot q hqn
    · have hq2d : 2 * d ≤ q := Nat.le_of_not_gt hsmall
      have hprefix_le :
          prefixCount
            (reindexSupport (reverseFinset R) (reverseFinset T)
              ((card_reverseFinset R).trans hR)) q ≤
            (reindexSupport (reverseFinset R) (reverseFinset T)
              ((card_reverseFinset R).trans hR)).card := by
        unfold prefixCount
        exact Finset.card_filter_le _ _
      have hcardrev :
          (reindexSupport (reverseFinset R) (reverseFinset T)
            ((card_reverseFinset R).trans hR)).card =
            T.card := by
        calc
          _ = (reverseFinset T).card :=
            card_reindexSupport_of_subset (reverseFinset R)
              (reverseFinset T) ((card_reverseFinset R).trans hR) (by
                intro x hx
                rw [mem_reverseFinset] at hx ⊢
                exact hTsub hx)
          _ = T.card := card_reverseFinset T
      omega

/-! ### Coordinate-reindexed polynomial restriction

The next lemmas formalize the termwise and complete-sum restriction operation
used after Lemma 6.8.  Terms supported outside the retained carrier vanish on
the lifted slice; surviving supports are re-enumerated through the carrier.
-/

/-- A point of `Slice m k`, placed on the retained coordinates `R` as a point of `Slice n k`. -/
noncomputable def carrierLiftSlice {n m k : ℕ}
    (R : Finset (Fin n)) (hR : R.card = m) (x : Slice m k) : Slice n k :=
  ⟨x.1.image (R.orderEmbOfFin hR), by
    rw [Finset.card_image_of_injective _ (R.orderEmbOfFin hR).injective]
    exact x.2⟩

/-- The position of a coordinate `v ∈ R` in the increasing enumeration of `R`; coordinates
outside `R` are sent to `0`. -/
noncomputable def carrierCoordMap {n m : ℕ}
    (R : Finset (Fin n)) (hR : R.card = m) (hm : 0 < m) : Fin n → Fin m :=
  fun v => if hv : v ∈ R then
      (R.orderIsoOfFin hR).symm ⟨v, hv⟩ else ⟨0, hm⟩

lemma carrierCoordMap_apply_of_mem {n m : ℕ}
    (R : Finset (Fin n)) (hR : R.card = m) (hm : 0 < m)
    {v : Fin n} (hv : v ∈ R) :
    R.orderEmbOfFin hR (carrierCoordMap R hR hm v) = v := by
  simp only [carrierCoordMap, dite_eq_left hv]
  exact congrArg Subtype.val
    ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hv⟩)

lemma carrierCoordMap_apply_orderEmb {n m : ℕ}
    (R : Finset (Fin n)) (hR : R.card = m) (hm : 0 < m) (j : Fin m) :
    carrierCoordMap R hR hm (R.orderEmbOfFin hR j) = j := by
  apply (R.orderEmbOfFin hR).injective
  rw [carrierCoordMap_apply_of_mem R hR hm
    (Finset.orderEmbOfFin_mem (s := R) (h := hR) j)]

lemma image_carrierCoordMap_eq_reindexSupport {n m : ℕ}
    (R T : Finset (Fin n)) (hR : R.card = m) (hm : 0 < m)
    (hT : T ⊆ R) :
    T.image (carrierCoordMap R hR hm) = reindexSupport R T hR := by
  ext j
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨v, hvT, hvj⟩
    rw [mem_reindexSupport]
    rw [← hvj]
    rw [carrierCoordMap_apply_of_mem R hR hm (hT hvT)]
    exact hvT
  · intro hj
    rw [mem_reindexSupport] at hj
    refine Finset.mem_image.mpr ⟨R.orderEmbOfFin hR j, hj, ?_⟩
    exact carrierCoordMap_apply_orderEmb R hR hm j

lemma carrierLift_coord_eq_of_mem {n m k : ℕ}
    (R : Finset (Fin n)) (hR : R.card = m) (hm : 0 < m) (x : Slice m k)
    {v : Fin n} (hv : v ∈ R) :
    sliceCoordinate (carrierLiftSlice R hR x) v =
      sliceCoordinate x (carrierCoordMap R hR hm v) := by
  have hmem :
      v ∈ x.1.image (R.orderEmbOfFin hR) ↔
        carrierCoordMap R hR hm v ∈ x.1 := by
    constructor
    · intro hvx
      rcases Finset.mem_image.mp hvx with ⟨j, hj, hjeq⟩
      have hmap : carrierCoordMap R hR hm v = j := by
        apply (R.orderEmbOfFin hR).injective
        rw [carrierCoordMap_apply_of_mem R hR hm hv, hjeq]
      rw [hmap]
      exact hj
    · intro hvx
      refine Finset.mem_image.mpr
        ⟨carrierCoordMap R hR hm v, hvx, ?_⟩
      exact carrierCoordMap_apply_of_mem R hR hm hv
  by_cases hvx : v ∈ x.1.image (R.orderEmbOfFin hR)
  · have hmv : carrierCoordMap R hR hm v ∈ x.1 := hmem.mp hvx
    simp [sliceCoordinate, carrierLiftSlice, hvx, hmv]
  · have hmv : carrierCoordMap R hR hm v ∉ x.1 := by
      intro h
      exact hvx (hmem.mpr h)
    simp [sliceCoordinate, carrierLiftSlice, hvx, hmv]

lemma carrierRestriction_monomialEval_eq
    {n m k : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m) (hm : 0 < m) (x : Slice m k)
    (c : G) (T : Finset (Fin n)) (hT : T ⊆ R) :
    GroupPolynomial.monomialEval sliceCoordinate c
        (reindexSupport R T hR) x =
      GroupPolynomial.monomialEval sliceCoordinate c T
        (carrierLiftSlice R hR x) := by
  rw [← image_carrierCoordMap_eq_reindexSupport R T hR hm hT]
  apply monomialEval_image_of_coord_eq
  intro v hv
  exact carrierLift_coord_eq_of_mem R hR hm x (hT hv)

lemma carrierLiftSlice_subset {n m k : ℕ}
    (R : Finset (Fin n)) (hR : R.card = m) (x : Slice m k) :
    (carrierLiftSlice R hR x).1 ⊆ R := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨j, hj, hjeq⟩
  rw [← hjeq]
  exact Finset.orderEmbOfFin_mem (s := R) (h := hR) j

/-! ### Coefficient restriction on the re-enumerated carrier

The next identity is the coefficient-level form of the same restriction
operation.  It connects the surviving ARS02 monomials to the
fixed-carrier evaluation bijection.
-/

/-- The ARS02 coefficients restricted to the carrier `R`: the coefficient at a support `A` for
`Slice m k` is the sum of `a S` over the supports `S ⊆ R` of size at most `d` that re-enumerate
to `A`. -/
noncomputable def carrierRestrictCoeff
    {n m k d : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m)
    (a : ars02Supports n k → G) :
    ars02Supports m k → G :=
  fun A => ∑ S : ars02Supports n k,
    if S.1.card ≤ d ∧ S.1 ⊆ R ∧
        reindexSupport R S.1 hR = A.1 then a S else 0

lemma reindexSupport_subset_iff_carrierLift
    {n m k : ℕ} (R T : Finset (Fin n)) (hR : R.card = m)
    (hT : T ⊆ R) (x : Slice m k) :
    reindexSupport R T hR ⊆ x.1 ↔
      T ⊆ (carrierLiftSlice R hR x).1 := by
  constructor
  · intro hT' v hv
    have hvR : v ∈ R := hT hv
    let i : Fin m := (R.orderIsoOfFin hR).symm ⟨v, hvR⟩
    have hi : i ∈ reindexSupport R T hR := by
      rw [mem_reindexSupport]
      have heq : R.orderEmbOfFin hR i = v := by
        exact congrArg Subtype.val
          ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hvR⟩)
      rw [heq]
      exact hv
    have hix : i ∈ x.1 := hT' hi
    exact Finset.mem_image.mpr ⟨i, hix, by
      exact congrArg Subtype.val
        ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hvR⟩)⟩
  · intro hT' i hi
    rw [mem_reindexSupport] at hi
    rcases Finset.mem_image.mp (hT' hi) with ⟨j, hj, hji⟩
    have heq : R.orderEmbOfFin hR j = R.orderEmbOfFin hR i := hji
    exact (R.orderEmbOfFin hR).injective heq ▸ hj

lemma carrierRestrictCoeff_term_eval_eq
    {n m k : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m)
    (a : ars02Supports n k → G) (S : ars02Supports n k)
    (hSR : S.1 ⊆ R)
    (hSsupport :
      ars02Support (n := m) (k := k)
        (reindexSupport R S.1 hR))
    (x : Slice m k) :
    (∑ A : ars02Supports m k,
      if A.1 ⊆ x.1 ∧ reindexSupport R S.1 hR = A.1
        then a S else 0) =
      if S.1 ⊆ (carrierLiftSlice R hR x).1 then a S else 0 := by
  classical
  let A₀ : ars02Supports m k :=
    ⟨reindexSupport R S.1 hR, by
      simpa only [mem_ars02Supports_iff] using hSsupport⟩
  have hA₀ : A₀.1 = reindexSupport R S.1 hR := rfl
  have hiff := reindexSupport_subset_iff_carrierLift
    R S.1 hR hSR x
  by_cases hsubset : S.1 ⊆ (carrierLiftSlice R hR x).1
  · have hreindex : reindexSupport R S.1 hR ⊆ x.1 :=
      hiff.mpr hsubset
    change (Finset.univ.sum (fun A : ars02Supports m k =>
      if A.1 ⊆ x.1 ∧ reindexSupport R S.1 hR = A.1
        then a S else 0)) = _
    rw [Fintype.sum_eq_single A₀]
    · simp [hA₀, hreindex, hsubset]
    · intro A hne
      have hneq : ¬reindexSupport R S.1 hR = A.1 := by
        intro heq
        apply hne
        exact Subtype.ext (heq.symm.trans hA₀.symm)
      simp [hneq]
  · have hreindex : ¬reindexSupport R S.1 hR ⊆ x.1 := by
      intro h
      exact hsubset (hiff.mp h)
    change (Finset.univ.sum (fun A : ars02Supports m k =>
      if A.1 ⊆ x.1 ∧ reindexSupport R S.1 hR = A.1
        then a S else 0)) = _
    rw [Fintype.sum_eq_single A₀]
    · simp [hA₀, hreindex, hsubset]
    · intro A hne
      have hneq : ¬reindexSupport R S.1 hR = A.1 := by
        intro heq
        apply hne
        exact Subtype.ext (heq.symm.trans hA₀.symm)
      simp [hneq]

lemma carrierRestrictCoeff_eval_eq
    {n m k d : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m)
    (a : ars02Supports n k → G)
    (ha : ∀ S : ars02Supports n k, d < S.1.card → a S = 0)
    (hSurvive :
      ∀ S : ars02Supports n k, S.1.card ≤ d → S.1 ⊆ R →
        ars02Support (n := m) (k := k)
          (reindexSupport R S.1 hR))
    (x : Slice m k) :
    ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R hR a) x =
      ars02EvaluationHom a (carrierLiftSlice R hR x) := by
  classical
  rw [ars02EvaluationHom_apply, ars02EvaluationHom_apply]
  simp only [carrierRestrictCoeff]
  change (∑ A : ars02Supports m k,
    if A.1 ⊆ x.1 then
      ∑ S : ars02Supports n k,
        if S.1.card ≤ d ∧ S.1 ⊆ R ∧
            reindexSupport R S.1 hR = A.1 then a S else 0
      else 0) = _
  calc
    (∑ A : ars02Supports m k,
        if A.1 ⊆ x.1 then
          ∑ S : ars02Supports n k,
            if S.1.card ≤ d ∧ S.1 ⊆ R ∧
                reindexSupport R S.1 hR = A.1 then a S else 0
          else 0) =
        ∑ A : ars02Supports m k, ∑ S : ars02Supports n k,
          if A.1 ⊆ x.1 then
            (if S.1.card ≤ d ∧ S.1 ⊆ R ∧
                reindexSupport R S.1 hR = A.1 then a S else 0)
          else 0 := by
            apply Fintype.sum_congr
            intro A
            by_cases hAx : A.1 ⊆ x.1 <;> simp [hAx]
    _ = ∑ S : ars02Supports n k, ∑ A : ars02Supports m k,
          if A.1 ⊆ x.1 then
            (if S.1.card ≤ d ∧ S.1 ⊆ R ∧
                reindexSupport R S.1 hR = A.1 then a S else 0)
          else 0 := by
            exact Finset.sum_comm
    _ = ∑ S : ars02Supports n k,
          if S.1 ⊆ (carrierLiftSlice R hR x).1 then a S else 0 := by
      apply Fintype.sum_congr
      intro S
      by_cases hSd : S.1.card ≤ d
      · by_cases hSR : S.1 ⊆ R
        · have hsupport := hSurvive S hSd hSR
          have hterm := carrierRestrictCoeff_term_eval_eq
            R hR a S hSR hsupport x
          calc
            (∑ A : ars02Supports m k,
                if A.1 ⊆ x.1 then
                  (if S.1.card ≤ d ∧ S.1 ⊆ R ∧
                      reindexSupport R S.1 hR = A.1 then a S else 0)
                else 0) =
              ∑ A : ars02Supports m k,
                if A.1 ⊆ x.1 ∧ reindexSupport R S.1 hR = A.1
                  then a S else 0 := by
                    apply Fintype.sum_congr
                    intro A
                    by_cases hAx : A.1 ⊆ x.1 <;>
                      by_cases hAe : reindexSupport R S.1 hR = A.1 <;>
                      simp [hAx, hAe, hSd, hSR]
            _ = if S.1 ⊆ (carrierLiftSlice R hR x).1 then a S else 0 :=
              hterm
        · have hnotlift : ¬S.1 ⊆ (carrierLiftSlice R hR x).1 := by
            intro h
            exact hSR (h.trans (carrierLiftSlice_subset R hR x))
          simp [hSR, hnotlift]
      · have hz : a S = 0 := ha S (Nat.lt_of_not_ge hSd)
        simp [hz, hSd]

lemma reindexSupport_injective_of_subset
    {n m : ℕ} (R T₁ T₂ : Finset (Fin n)) (hR : R.card = m)
    (hT₁ : T₁ ⊆ R) (hT₂ : T₂ ⊆ R)
    (hEq : reindexSupport R T₁ hR = reindexSupport R T₂ hR) :
    T₁ = T₂ := by
  apply Finset.Subset.antisymm
  · intro v hv₁
    have hvR : v ∈ R := hT₁ hv₁
    let i : Fin m := (R.orderIsoOfFin hR).symm ⟨v, hvR⟩
    have hi₁ : i ∈ reindexSupport R T₁ hR := by
      rw [mem_reindexSupport]
      have heq : R.orderEmbOfFin hR i = v := by
        exact congrArg Subtype.val
          ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hvR⟩)
      rw [heq]
      exact hv₁
    have hi₂ : i ∈ reindexSupport R T₂ hR := hEq ▸ hi₁
    have hv₂ : R.orderEmbOfFin hR i ∈ T₂ :=
      (mem_reindexSupport R T₂ hR i).mp hi₂
    have heq : R.orderEmbOfFin hR i = v := by
      exact congrArg Subtype.val
        ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hvR⟩)
    rw [heq] at hv₂
    exact hv₂
  · intro v hv₂
    have hvR : v ∈ R := hT₂ hv₂
    let i : Fin m := (R.orderIsoOfFin hR).symm ⟨v, hvR⟩
    have hi₂ : i ∈ reindexSupport R T₂ hR := by
      rw [mem_reindexSupport]
      have heq : R.orderEmbOfFin hR i = v := by
        exact congrArg Subtype.val
          ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hvR⟩)
      rw [heq]
      exact hv₂
    have hi₁ : i ∈ reindexSupport R T₁ hR := hEq.symm ▸ hi₂
    have hv₁ : R.orderEmbOfFin hR i ∈ T₁ :=
      (mem_reindexSupport R T₁ hR i).mp hi₁
    have heq : R.orderEmbOfFin hR i = v := by
      exact congrArg Subtype.val
        ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hvR⟩)
    rw [heq] at hv₁
    exact hv₁

lemma carrierRestrictCoeff_apply
    {n m k d : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m)
    (a : ars02Supports n k → G)
    (S : ars02Supports n k) (A : ars02Supports m k)
    (hA : A.1 = reindexSupport R S.1 hR)
    (hSd : S.1.card ≤ d) (hSR : S.1 ⊆ R) :
    carrierRestrictCoeff (d := d) R hR a A = a S := by
  classical
  unfold carrierRestrictCoeff
  rw [Fintype.sum_eq_single S]
  · simp [hA, hSd, hSR]
  · intro T hTne
    by_cases hTd : T.1.card ≤ d
    · by_cases hTR : T.1 ⊆ R
      · have hneq : ¬reindexSupport R T.1 hR = A.1 := by
          intro hTA
          apply hTne
          apply Subtype.ext
          exact reindexSupport_injective_of_subset
            R T.1 S.1 hR hTR hSR (hTA.trans hA)
        simp [hneq, hTd, hTR]
      · simp [hTR]
    · simp [hTd]

lemma carrierRestrictCoeff_eval_ne_of_apply_ne
    {n m k d : ℕ} {G : Type*} [AddCommGroup G]
    (hkm : k ≤ m)
    (R : Finset (Fin n)) (hR : R.card = m)
    (a b : ars02Supports n k → G)
    (S : ars02Supports n k) (A : ars02Supports m k)
    (hA : A.1 = reindexSupport R S.1 hR)
    (hSd : S.1.card ≤ d) (hSR : S.1 ⊆ R)
    (hcoeff : a S ≠ b S) :
    ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R hR a) ≠
      ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R hR b) := by
  intro heval
  have hcoeff' :
      carrierRestrictCoeff (d := d) R hR a A =
        carrierRestrictCoeff (d := d) R hR b A :=
    congrFun ((ars02EvaluationHom_bijective hkm).1 heval) A
  rw [carrierRestrictCoeff_apply R hR a S A hA hSd hSR,
    carrierRestrictCoeff_apply R hR b S A hA hSd hSR] at hcoeff'
  exact hcoeff hcoeff'

lemma carrierRestrictCoeff_eval_ne_of_two_apply_ne
    {n₁ n₂ m k d : ℕ} {G : Type*} [AddCommGroup G]
    (hkm : k ≤ m)
    (R₁ : Finset (Fin n₁)) (hR₁ : R₁.card = m)
    (R₂ : Finset (Fin n₂)) (hR₂ : R₂.card = m)
    (a₁ : ars02Supports n₁ k → G) (a₂ : ars02Supports n₂ k → G)
    (S₁ : ars02Supports n₁ k) (S₂ : ars02Supports n₂ k)
    (A : ars02Supports m k)
    (hA₁ : A.1 = reindexSupport R₁ S₁.1 hR₁)
    (hA₂ : A.1 = reindexSupport R₂ S₂.1 hR₂)
    (hS₁d : S₁.1.card ≤ d) (hS₁R : S₁.1 ⊆ R₁)
    (hS₂d : S₂.1.card ≤ d) (hS₂R : S₂.1 ⊆ R₂)
    (hcoeff : a₁ S₁ ≠ a₂ S₂) :
    ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R₁ hR₁ a₁) ≠
      ars02EvaluationHom
        (carrierRestrictCoeff (d := d) R₂ hR₂ a₂) := by
  intro heval
  have hcoeff' :
      carrierRestrictCoeff (d := d) R₁ hR₁ a₁ A =
        carrierRestrictCoeff (d := d) R₂ hR₂ a₂ A :=
    congrFun ((ars02EvaluationHom_bijective hkm).1 heval) A
  rw [carrierRestrictCoeff_apply R₁ hR₁ a₁ S₁ A hA₁ hS₁d hS₁R,
    carrierRestrictCoeff_apply R₂ hR₂ a₂ S₂ A hA₂ hS₂d hS₂R] at hcoeff'
  exact hcoeff hcoeff'

/-- The restriction of a polynomial to the carrier `R`: monomials not supported in `R` are
dropped and the others are re-enumerated through `R`. -/
noncomputable def carrierRestrictPolynomial
    {n m : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m)
    (p : GroupPolynomial (Fin n) G) : GroupPolynomial (Fin m) G :=
  ⟨p.terms.filter (fun t => t.2 ⊆ R) |>.map
    (fun t => (t.1, reindexSupport R t.2 hR))⟩

lemma carrierRestrictPolynomial_eval_eq
    {n m k : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m) (hm : 0 < m)
    (p : GroupPolynomial (Fin n) G) (x : Slice m k) :
    GroupPolynomial.eval (carrierRestrictPolynomial R hR p)
        sliceCoordinate x =
      GroupPolynomial.eval p sliceCoordinate
        (carrierLiftSlice R hR x) := by
  have hfilter : ∀ (terms : List (G × Finset (Fin n))),
      (List.map
          (fun t => GroupPolynomial.monomialEval sliceCoordinate t.1
            (reindexSupport R t.2 hR) x)
          (terms.filter (fun t => t.2 ⊆ R))).sum =
        (List.map
          (fun t => GroupPolynomial.monomialEval sliceCoordinate t.1 t.2
            (carrierLiftSlice R hR x)) terms).sum := by
    intro terms
    induction terms with
    | nil => simp
    | cons t ts ih =>
        rcases t with ⟨c, T⟩
        by_cases hT : T ⊆ R
        · simp [hT, carrierRestriction_monomialEval_eq R hR hm x c T hT, ih]
        · have hnot :
              ¬∀ v ∈ T,
                sliceCoordinate (carrierLiftSlice R hR x) v = true := by
            intro hall
            obtain ⟨v, hvT, hvR⟩ := Finset.not_subset.mp hT
            have hvx : v ∈ (carrierLiftSlice R hR x).1 := by
              simpa [sliceCoordinate] using hall v hvT
            exact hvR (carrierLiftSlice_subset R hR x hvx)
          have hzero :
              GroupPolynomial.monomialEval sliceCoordinate c T
                (carrierLiftSlice R hR x) = 0 := by
            simp [GroupPolynomial.monomialEval, hnot]
          simp [hT, hzero, ih]
  cases p with
  | mk terms =>
      simp only [carrierRestrictPolynomial, GroupPolynomial.eval,
        List.map_map, Function.comp_def]
      exact hfilter terms

end
end Slice.LowDegreeTest
