import Slice.LowDegreeTest.Section8.Lemma81Distance
import Slice.LowDegreeTest.ARS02Restriction
import Slice.LowDegreeTest.Section8.Claim83Converse
import Slice.LowDegreeTest.Section8.Claim84Distribution
import Slice.LowDegreeTest.Section8.HighDimAgreement
import Slice.LowDegreeTest.Section8.Lemma81OverlapDistance

/-!
# TR26-152 Lemma 8.1: global from local on imbalanced slices

Lemma 8.1: let `n ≥ 2k ≥ 8d` and `f` a function on `Slice n k`. If the average over carriers
`U` of size `2k` of the distance `δ_d(f^(U))` of the restriction to the balanced slice of `U` is at
most `η`, then `δ_d(f) ≤ K d · η` (`claim81_globalFromLocal`). The proof chooses closest local
polynomials, expresses them in the monomial basis of Anstee, Rónyai and Sali (ARS02) on a
common slack set `D`, applies the agreement theorem of Dinur, Filmus and Harsha
(DFH25; Theorem 8.2 of TR26-152) to their coefficient polynomials using Claims 8.3–8.5, and
assembles the global polynomial of equation (32).

## References

* Amireddy, Behera, Srinivasan, Sudan, Willumsgaard, *Low-Degree Testing Over Boolean Slices*,
  ECCC TR26-152.
* [DFH25]: Irit Dinur, Yuval Filmus, Prahladh Harsha, *Agreement Tests on Graphs and
  Hypergraphs*.
-/

namespace Slice.LowDegreeTest

open Gaussian
open scoped BigOperators

noncomputable section

/-! ### The restricted function `f^(U)` of TR26-152 Lemma 8.1

The restriction below is the paper's `f^(U)`: a local `k`-slice is lifted
through the ordered carrier `U`, while all coordinates outside `U` are zero.
-/

/-- The restriction `f^(U)` of `f` to the carrier `U` of size `2k`: a point of the local
`k`-slice on `Fin |U|` is lifted to `Fin n` through the ordered enumeration of `U`, with all
coordinates outside `U` set to zero. -/
def claim81RestrictedFunction
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G)
    (U : claim82Carrier n (2 * k)) : Slice U.1.card k → G :=
  fun x =>
    f (carrierLiftSlice U.1 rfl x)

/-- The bijection `Slice m k ≃ Slice n k` induced by a coordinate bijection `Fin m ≃ Fin n`.
The local coordinate systems of a carrier and of its permuted image need not have
definitionally equal cardinality, so the local part of Eq. (31) is reindexed through this
map. -/
noncomputable def claim81SliceEquiv
    {m n k : ℕ} (e : Fin m ≃ Fin n) : Slice m k ≃ Slice n k :=
  { toFun := fun x =>
      ⟨x.1.image e, by
        rw [Finset.card_image_of_injective _ e.injective]
        exact x.2⟩
    invFun := fun y =>
      ⟨y.1.image e.symm, by
        rw [Finset.card_image_of_injective _ e.symm.injective]
        exact y.2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      simp [Finset.image_image]
    right_inv := by
      intro y
      apply Subtype.ext
      simp [Finset.image_image] }

/-- Renaming the variables of a group polynomial along a coordinate bijection
`Fin m ≃ Fin n`: each monomial support is mapped by `e`. -/
noncomputable def claim81MapPolynomial
    {m n : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ≃ Fin n) (p : GroupPolynomial (Fin m) G) :
    GroupPolynomial (Fin n) G :=
  ⟨p.terms.map (fun t => (t.1, t.2.image e))⟩

lemma claim81_sliceCoordinate_equiv
    {m n k : ℕ} (e : Fin m ≃ Fin n) (x : Slice m k) (i : Fin m) :
    sliceCoordinate (claim81SliceEquiv e x) (e i) =
      sliceCoordinate x i := by
  simp [claim81SliceEquiv, sliceCoordinate]

lemma claim81MapPolynomial_eval
    {m n k : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ≃ Fin n) (p : GroupPolynomial (Fin m) G)
    (x : Slice m k) :
    GroupPolynomial.eval (claim81MapPolynomial e p) sliceCoordinate
        (claim81SliceEquiv e x) =
      GroupPolynomial.eval p sliceCoordinate x := by
  unfold claim81MapPolynomial GroupPolynomial.eval
  induction p.terms with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [monomialEval_image_of_coord_eq]
      · exact congrArg (fun z => GroupPolynomial.monomialEval sliceCoordinate t.1
          t.2 x + z) ih
      · intro i hi
        exact (claim81_sliceCoordinate_equiv e x i).symm

lemma claim81MapPolynomial_hasDegreeAtMost
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ≃ Fin n) (p : GroupPolynomial (Fin m) G)
    (hp : p.HasDegreeAtMost d) :
    (claim81MapPolynomial e p).HasDegreeAtMost d := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact (Finset.card_image_of_injective _ e.injective).symm ▸ hp u hu

lemma claim81MapPolynomial_inverse
    {m n : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ≃ Fin n) (p : GroupPolynomial (Fin m) G) :
    claim81MapPolynomial e.symm (claim81MapPolynomial e p) = p := by
  cases p with
  | mk terms =>
    have hmap :
        List.map (fun u => (u.1, Finset.image e.symm u.2))
            (List.map (fun u => (u.1, Finset.image e u.2)) terms) = terms := by
      induction terms with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons]
        have hset :
            Finset.image e.symm (Finset.image e t.2) = t.2 := by
          rw [Finset.image_image]
          simp
        rw [hset, ih]
    simpa [claim81MapPolynomial, List.map_map, Function.comp_def] using
      congrArg (fun l : List (G × Finset (Fin m)) =>
        (⟨l⟩ : GroupPolynomial (Fin m) G)) hmap

lemma claim81SliceMismatchCount_equiv
    {m n k : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ≃ Fin n) (f : Slice n k → G)
    (p : GroupPolynomial (Fin n) G) :
    claim81SliceMismatchCount
        (fun x => f (claim81SliceEquiv e x))
        (claim81MapPolynomial e.symm p) =
      claim81SliceMismatchCount f p := by
  classical
  let sourceGood : Slice m k → Prop := fun x =>
    f (claim81SliceEquiv e x) ≠
      GroupPolynomial.eval (claim81MapPolynomial e.symm p)
        sliceCoordinate x
  let targetGood : Slice n k → Prop := fun y =>
    f y ≠ GroupPolynomial.eval p sliceCoordinate y
  let sourceSet : Finset (Slice m k) := Finset.univ.filter sourceGood
  let targetSet : Finset (Slice n k) := Finset.univ.filter targetGood
  have hsource :
      ∀ x ∈ sourceSet, claim81SliceEquiv e x ∈ targetSet := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · change f (claim81SliceEquiv e x) ≠
        GroupPolynomial.eval p sliceCoordinate (claim81SliceEquiv e x)
      have hEval := claim81MapPolynomial_eval e.symm p
        (claim81SliceEquiv e x)
      have hback : claim81SliceEquiv e.symm (claim81SliceEquiv e x) = x :=
        (claim81SliceEquiv e).symm_apply_apply x
      rw [hback] at hEval
      change f (claim81SliceEquiv e x) ≠
        GroupPolynomial.eval (claim81MapPolynomial e.symm p)
          sliceCoordinate x at hx'
      rw [← hEval]
      exact hx'
  have htarget :
      ∀ y ∈ targetSet, claim81SliceEquiv e.symm y ∈ sourceSet := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · change f (claim81SliceEquiv e (claim81SliceEquiv e.symm y)) ≠
        GroupPolynomial.eval (claim81MapPolynomial e.symm p)
          sliceCoordinate (claim81SliceEquiv e.symm y)
      have hEval := claim81MapPolynomial_eval e.symm p y
      have hback : claim81SliceEquiv e (claim81SliceEquiv e.symm y) = y := by
        have heq :
            @claim81SliceEquiv n m k e.symm =
              (@claim81SliceEquiv m n k e).symm := by
          apply Equiv.ext
          intro z
          rfl
        rw [heq]
        exact (claim81SliceEquiv e).apply_symm_apply y
      rw [hback, hEval]
      exact hy'
  have hleft :
      ∀ (x : Slice m k) (hx : x ∈ sourceSet),
        claim81SliceEquiv e.symm (claim81SliceEquiv e x) = x := by
    intro x hx
    have heq :
        @claim81SliceEquiv n m k e.symm =
          (@claim81SliceEquiv m n k e).symm := by
      apply Equiv.ext
      intro z
      rfl
    rw [heq]
    exact (claim81SliceEquiv e).symm_apply_apply x
  have hright :
      ∀ (y : Slice n k) (hy : y ∈ targetSet),
        claim81SliceEquiv e (claim81SliceEquiv e.symm y) = y := by
    intro y hy
    have heq :
        @claim81SliceEquiv n m k e.symm =
          (@claim81SliceEquiv m n k e).symm := by
      apply Equiv.ext
      intro z
      rfl
    rw [heq]
    exact (claim81SliceEquiv e).apply_symm_apply y
  change sourceSet.card = targetSet.card
  exact Finset.card_bij'
    (fun x _ => claim81SliceEquiv e x)
    (fun y _ => claim81SliceEquiv e.symm y)
    hsource htarget hleft hright

lemma claim81SliceDistanceCounts_equiv
    {m n k d : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ≃ Fin n) (f : Slice n k → G) :
    claim81SliceDistanceCounts d
        (fun x => f (claim81SliceEquiv e x)) =
      claim81SliceDistanceCounts d f := by
  classical
  have hcard : Fintype.card (Slice m k) = Fintype.card (Slice n k) := by
    exact Fintype.card_congr (claim81SliceEquiv e)
  ext q
  constructor
  · intro hq
    rcases Finset.mem_filter.mp hq with ⟨hqrange, p, hp, hcount⟩
    have hqrange' : q ∈ Finset.range (Fintype.card (Slice n k) + 1) := by
      simpa [hcard] using hqrange
    refine Finset.mem_filter.mpr ⟨hqrange', ?_⟩
    refine ⟨claim81MapPolynomial e p,
      claim81MapPolynomial_hasDegreeAtMost e p hp, ?_⟩
    have hcount' := claim81SliceMismatchCount_equiv e.symm
      (fun x : Slice m k => f (claim81SliceEquiv e x)) p
    have heq :
        @claim81SliceEquiv n m k e.symm =
          (@claim81SliceEquiv m n k e).symm := by
      apply Equiv.ext
      intro x
      rfl
    have hfun :
        (fun x : Slice n k =>
          f (claim81SliceEquiv e (claim81SliceEquiv e.symm x))) = f := by
      funext x
      rw [heq, (claim81SliceEquiv e).apply_symm_apply]
    rw [hfun] at hcount'
    have hcount'' :
        claim81SliceMismatchCount f (claim81MapPolynomial e p) =
          claim81SliceMismatchCount
            (fun x => f (claim81SliceEquiv e x)) p := by
      simpa only [Equiv.symm_symm] using hcount'
    exact hcount''.trans hcount
  · intro hq
    rcases Finset.mem_filter.mp hq with ⟨hqrange, p, hp, hcount⟩
    have hqrange' : q ∈ Finset.range (Fintype.card (Slice m k) + 1) := by
      simpa [hcard] using hqrange
    refine Finset.mem_filter.mpr ⟨hqrange', ?_⟩
    refine ⟨claim81MapPolynomial e.symm p,
      claim81MapPolynomial_hasDegreeAtMost e.symm p hp, ?_⟩
    exact (claim81SliceMismatchCount_equiv e f p).trans hcount

lemma claim81SliceDegreeDistance_equiv
    {m n k d : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ≃ Fin n) (f : Slice n k → G) :
    claim81SliceDegreeDistance (d := d)
        (fun x => f (claim81SliceEquiv e x)) =
      claim81SliceDegreeDistance (d := d) f := by
  unfold claim81SliceDegreeDistance
  let Cleft := claim81SliceDistanceCounts d
    (fun x => f (claim81SliceEquiv e x))
  let Cright := claim81SliceDistanceCounts d f
  let hleft : Cleft.Nonempty := by
    exact claim81SliceDistanceCounts_nonempty _
  let hright : Cright.Nonempty := by
    exact claim81SliceDistanceCounts_nonempty _
  have hC : Cleft = Cright := by
    exact claim81SliceDistanceCounts_equiv e f
  have hmin : Cleft.min' hleft = Cright.min' hright := by
    apply le_antisymm
    · have hm : Cright.min' hright ∈ Cleft := by
        rw [hC]
        exact Finset.min'_mem Cright hright
      exact Finset.min'_le Cleft _ hm
    · have hm : Cleft.min' hleft ∈ Cright := by
        rw [← hC]
        exact Finset.min'_mem Cleft hleft
      exact Finset.min'_le Cright _ hm
  change ((Cleft.min' _ : ℝ) /
      (Fintype.card (Slice m k) : ℝ)) =
    ((Cright.min' _ : ℝ) /
      (Fintype.card (Slice n k) : ℝ))
  have hcard : Fintype.card (Slice m k) = Fintype.card (Slice n k) := by
    exact Fintype.card_congr (claim81SliceEquiv e)
  rw [hcard]
  simpa only using congrArg (fun q : ℕ => (q : ℝ) /
    (Fintype.card (Slice n k) : ℝ)) hmin

/-- The ordered coordinate bijection between a carrier `U` and its image `σ(U)`: it sends the
`i`-th element of `U` to the `i`-th element of `σ(U)`, and on each local coordinate it
agrees with the permutation `σ` up to reordering (`claim81CarrierCoordinateEquiv_orderEmb`). -/
noncomputable def claim81CarrierCoordinateEquiv
    {n ell : ℕ} (σ : Equiv.Perm (Fin n))
    (U : claim82Carrier n ell) :
    Fin U.1.card ≃
      Fin (claim82CarrierPermImage σ U).1.card := by
  let V := claim82CarrierPermImage σ U
  let eSub : (↥U.1) ≃ (↥V.1) :=
    { toFun := fun x =>
        ⟨σ x.1, by
          exact Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨σ.symm y.1, by
          rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
          simpa [← hxy] using hx⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        intro y
        apply Subtype.ext
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
        simp [← hxy] }
  exact
    (U.1.orderIsoOfFin rfl).toEquiv.trans
      (eSub.trans (V.1.orderIsoOfFin rfl).toEquiv.symm)

lemma claim81CarrierCoordinateEquiv_orderEmb
    {n ell : ℕ} (σ : Equiv.Perm (Fin n))
    (U : claim82Carrier n ell) (i : Fin U.1.card) :
    (claim82CarrierPermImage σ U).1.orderEmbOfFin rfl
        (claim81CarrierCoordinateEquiv σ U i) =
      σ (U.1.orderEmbOfFin rfl i) := by
  let V := claim82CarrierPermImage σ U
  let eSub : (↥U.1) ≃ (↥V.1) :=
    { toFun := fun x =>
        ⟨σ x.1, by
          exact Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨σ.symm y.1, by
          rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
          simpa [← hxy] using hx⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        intro y
        apply Subtype.ext
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
        simp [← hxy] }
  change V.1.orderEmbOfFin rfl
      (claim81CarrierCoordinateEquiv σ U i) =
    σ (U.1.orderEmbOfFin rfl i)
  let y : V.1 := ⟨σ (U.1.orderEmbOfFin rfl i), by
    exact Finset.mem_image.mpr ⟨U.1.orderEmbOfFin rfl i,
      Finset.orderEmbOfFin_mem (s := U.1) (h := rfl) i, rfl⟩⟩
  have hy := (V.1.orderIsoOfFin rfl).apply_symm_apply y
  have hyval := congrArg Subtype.val hy
  change V.1.orderEmbOfFin rfl ((V.1.orderIsoOfFin rfl).symm y) = y.1 at hyval
  have hei :
      claim81CarrierCoordinateEquiv σ U i =
        (V.1.orderIsoOfFin rfl).symm y := by
    simp [claim81CarrierCoordinateEquiv, V, y,
      Finset.coe_orderIsoOfFin_apply]
  rw [hei]
  exact hyval

lemma claim81CarrierLiftSlice_perm
    {n ell k : ℕ} (σ : Equiv.Perm (Fin n))
    (U : claim82Carrier n ell) (x : Slice U.1.card k) :
    permOnSlice σ (carrierLiftSlice U.1 rfl x) =
      carrierLiftSlice (claim82CarrierPermImage σ U).1 rfl
        (claim81SliceEquiv (claim81CarrierCoordinateEquiv σ U) x) := by
  apply Subtype.ext
  change (x.1.image (U.1.orderEmbOfFin rfl)).image σ =
    (x.1.image (claim81CarrierCoordinateEquiv σ U)).image
      ((claim82CarrierPermImage σ U).1.orderEmbOfFin rfl)
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro i hi
  simpa [Function.comp_def] using
    (claim81CarrierCoordinateEquiv_orderEmb σ U i).symm

/-- The action of a coordinate permutation on a group polynomial: each monomial support is
mapped by `σ`. It is used to normalize Eq. (31) so that the slack carrier is a suffix. -/
noncomputable def claim81PermutePolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (p : GroupPolynomial (Fin n) G) :
    GroupPolynomial (Fin n) G :=
  ⟨p.terms.map (fun t => (t.1, t.2.image σ))⟩

lemma claim81_sliceCoordinate_perm
    {n k : ℕ} (σ : Equiv.Perm (Fin n)) (x : Slice n k) (i : Fin n) :
    sliceCoordinate (permOnSlice σ x) (σ i) =
      sliceCoordinate x i := by
  simp [sliceCoordinate, permOnSlice_mem]

lemma claim81PermutePolynomial_eval
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (p : GroupPolynomial (Fin n) G)
    (x : Slice n k) :
    GroupPolynomial.eval (claim81PermutePolynomial σ p) sliceCoordinate
        (permOnSlice σ x) =
      GroupPolynomial.eval p sliceCoordinate x := by
  unfold claim81PermutePolynomial GroupPolynomial.eval
  induction p.terms with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [monomialEval_image_of_coord_eq]
      · exact congrArg (fun z => GroupPolynomial.monomialEval sliceCoordinate t.1
          t.2 x + z) ih
      · intro i hi
        exact (claim81_sliceCoordinate_perm σ x i).symm

lemma claim81PermutePolynomial_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d) :
    (claim81PermutePolynomial σ p).HasDegreeAtMost d := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact (Finset.card_image_of_injective _ σ.injective).symm ▸ hp u hu

/-- The action of a coordinate permutation on a slice function: precomposition with the
inverse permutation, so that source and target coordinates line up. -/
def claim81PermutedFunction
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G) : Slice n k → G :=
  fun x => f (permOnSlice σ.symm x)

lemma claim81RestrictedFunction_perm
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G)
    (U : claim82Carrier n (2 * k)) (x : Slice U.1.card k) :
    claim81RestrictedFunction (claim81PermutedFunction σ f)
        (claim82CarrierPermImage σ U)
        (claim81SliceEquiv (claim81CarrierCoordinateEquiv σ U) x) =
      claim81RestrictedFunction f U x := by
  change f (permOnSlice σ.symm
      (carrierLiftSlice (claim82CarrierPermImage σ U).1 rfl
        (claim81SliceEquiv (claim81CarrierCoordinateEquiv σ U) x))) =
    f (carrierLiftSlice U.1 rfl x)
  rw [← claim81CarrierLiftSlice_perm σ U x]
  exact congrArg f (permOnSlice_inv σ (carrierLiftSlice U.1 rfl x))

/-- The local coordinate map transports a polynomial and preserves its mismatch count against
the correspondingly transported restriction. -/
lemma claim81SliceMismatchCount_carrierPerm
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G)
    (U : claim82Carrier n (2 * k))
    (p : GroupPolynomial (Fin U.1.card) G) :
    claim81SliceMismatchCount
        (claim81RestrictedFunction (claim81PermutedFunction σ f)
          (claim82CarrierPermImage σ U))
        (claim81MapPolynomial (claim81CarrierCoordinateEquiv σ U) p) =
      claim81SliceMismatchCount (claim81RestrictedFunction f U) p := by
  let V := claim82CarrierPermImage σ U
  let e := claim81CarrierCoordinateEquiv σ U
  let rV : Slice V.1.card k → G :=
    claim81RestrictedFunction (claim81PermutedFunction σ f) V
  let rU : Slice U.1.card k → G :=
    claim81RestrictedFunction f U
  have hcount :=
    claim81SliceMismatchCount_equiv e rV (claim81MapPolynomial e p)
  have hfunction :
      (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x)) = rU := by
    funext x
    exact claim81RestrictedFunction_perm σ f U x
  have hpoly :
      claim81MapPolynomial e.symm (claim81MapPolynomial e p) = p :=
    claim81MapPolynomial_inverse e p
  have hcount' :
      claim81SliceMismatchCount rV (claim81MapPolynomial e p) =
        claim81SliceMismatchCount
          (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x)) p := by
    calc
      claim81SliceMismatchCount rV (claim81MapPolynomial e p) =
          claim81SliceMismatchCount
            (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x))
            (claim81MapPolynomial e.symm (claim81MapPolynomial e p)) :=
        hcount.symm
      _ = claim81SliceMismatchCount
          (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x)) p :=
        congrArg
          (fun q : GroupPolynomial (Fin U.1.card) G =>
            claim81SliceMismatchCount
              (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x)) q)
          hpoly
  have hcount'' :
      claim81SliceMismatchCount rV (claim81MapPolynomial e p) =
        claim81SliceMismatchCount rU p :=
    hcount'.trans
      (congrArg
        (fun g : Slice U.1.card k → G =>
          claim81SliceMismatchCount g p) hfunction)
  simpa only [V, e, rV, rU] using hcount''

/-- The coordinate transport carries a closest degree-`d` polynomial for a restriction to a
closest polynomial for the permuted restriction. -/
lemma claim81ClosestPolynomial_carrierPerm
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G)
    (U : claim82Carrier n (2 * k))
    (p : GroupPolynomial (Fin U.1.card) G)
    (hp : p.HasDegreeAtMost d)
    (hmin :
      claim81SliceMismatchCount (claim81RestrictedFunction f U) p =
        (claim81SliceDistanceCounts d
          (claim81RestrictedFunction f U)).min'
          (claim81SliceDistanceCounts_nonempty
            (claim81RestrictedFunction f U))) :
    (claim81MapPolynomial (claim81CarrierCoordinateEquiv σ U) p).HasDegreeAtMost d ∧
      claim81SliceMismatchCount
          (claim81RestrictedFunction (claim81PermutedFunction σ f)
            (claim82CarrierPermImage σ U))
          (claim81MapPolynomial (claim81CarrierCoordinateEquiv σ U) p) =
        (claim81SliceDistanceCounts d
          (claim81RestrictedFunction (claim81PermutedFunction σ f)
            (claim82CarrierPermImage σ U))).min'
          (claim81SliceDistanceCounts_nonempty
            (claim81RestrictedFunction (claim81PermutedFunction σ f)
              (claim82CarrierPermImage σ U))) := by
  constructor
  · exact claim81MapPolynomial_hasDegreeAtMost
      (claim81CarrierCoordinateEquiv σ U) p hp
  · let V := claim82CarrierPermImage σ U
    let e := claim81CarrierCoordinateEquiv σ U
    let rV : Slice V.1.card k → G :=
      claim81RestrictedFunction (claim81PermutedFunction σ f) V
    let rU : Slice U.1.card k → G :=
      claim81RestrictedFunction f U
    have hfunction :
        (fun x : Slice U.1.card k =>
          rV (claim81SliceEquiv e x)) = rU := by
      funext x
      exact claim81RestrictedFunction_perm σ f U x
    have hcounts :
        claim81SliceDistanceCounts d rU =
          claim81SliceDistanceCounts d rV := by
      calc
        claim81SliceDistanceCounts d rU =
            claim81SliceDistanceCounts d
              (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x)) :=
          congrArg (claim81SliceDistanceCounts d) hfunction.symm
        _ = claim81SliceDistanceCounts d rV :=
          claim81SliceDistanceCounts_equiv e rV
    let Cleft := claim81SliceDistanceCounts d rU
    let Cright := claim81SliceDistanceCounts d rV
    let hleft : Cleft.Nonempty := by
      exact claim81SliceDistanceCounts_nonempty rU
    let hright : Cright.Nonempty := by
      exact claim81SliceDistanceCounts_nonempty rV
    have hminCounts : Cleft.min' hleft = Cright.min' hright := by
      apply le_antisymm
      · have hm : Cright.min' hright ∈ Cleft := by
          change Cright.min' hright ∈ claim81SliceDistanceCounts d rU
          rw [hcounts]
          exact Finset.min'_mem Cright hright
        exact Finset.min'_le Cleft _ hm
      · have hm : Cleft.min' hleft ∈ Cright := by
          change Cleft.min' hleft ∈ claim81SliceDistanceCounts d rV
          rw [← hcounts]
          exact Finset.min'_mem Cleft hleft
        exact Finset.min'_le Cright _ hm
    have hcount := claim81SliceMismatchCount_carrierPerm σ f U p
    calc
      claim81SliceMismatchCount rV
          (claim81MapPolynomial e p) =
          claim81SliceMismatchCount rU p := by
        exact hcount
      _ = Cleft.min' hleft := by
        simpa [Cleft, rU] using hmin
      _ = Cright.min' hright := hminCounts
      _ = (claim81SliceDistanceCounts d rV).min'
          (claim81SliceDistanceCounts_nonempty rV) := by
        rfl

/-- Permuting the source coordinates by `σ` together with the local coordinates preserves the
local degree distance on each carrier. -/
lemma claim81SliceDegreeDistance_carrierPerm
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G) :
    ∀ U : claim82Carrier n (2 * k),
      claim81SliceDegreeDistance (d := d)
        (claim81RestrictedFunction (claim81PermutedFunction σ f)
          (claim82CarrierPermImage σ U)) =
        claim81SliceDegreeDistance (d := d)
          (claim81RestrictedFunction f U) := by
  classical
  intro U
  let q : claim82Carrier n (2 * k) → ℝ := fun V =>
    claim81SliceDegreeDistance (d := d)
      (claim81RestrictedFunction (claim81PermutedFunction σ f) V)
  change q (claim82CarrierPermImage σ U) =
    claim81SliceDegreeDistance (d := d)
      (claim81RestrictedFunction f U)
  dsimp [q]
  let ecoord := claim81CarrierCoordinateEquiv σ U
  have hdistance := claim81SliceDegreeDistance_equiv (d := d)
    (e := ecoord)
    (f := claim81RestrictedFunction (claim81PermutedFunction σ f)
      (claim82CarrierPermImage σ U))
  have hfunction :
      (fun x : Slice U.1.card k =>
        claim81RestrictedFunction (claim81PermutedFunction σ f)
          (claim82CarrierPermImage σ U)
          (claim81SliceEquiv ecoord x)) =
        claim81RestrictedFunction f U := by
    funext x
    exact claim81RestrictedFunction_perm σ f U x
  exact hdistance.symm.trans
    (congrArg (claim81SliceDegreeDistance (d := d)) hfunction)

/-- The average of the local degree distances over all carriers (the left side of Eq. (31)) is
invariant under a coordinate permutation. -/
lemma claim81SliceDegreeDistance_avg_perm
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G) :
    Probability.avg (fun U : claim82Carrier n (2 * k) =>
      claim81SliceDegreeDistance (d := d)
        (claim81RestrictedFunction (claim81PermutedFunction σ f)
          (claim82CarrierPermImage σ U))) =
      Probability.avg (fun U : claim82Carrier n (2 * k) =>
        claim81SliceDegreeDistance (d := d)
          (claim81RestrictedFunction f U)) := by
  apply Probability.avg_eq_of_const
  intro U
  exact claim81SliceDegreeDistance_carrierPerm σ f U

/-- The conditional average of the local degree distances over carriers containing a fixed
slack set is invariant under a coordinate permutation applied to the function and the slack
set. -/
lemma claim81ConditionalDistanceAvg_perm
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G)
    (D D' : claim82Carrier n (2 * d))
    (hD : D.1.image σ = D'.1) :
    Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D'.1 ⊆ V.1} =>
      claim81SliceDegreeDistance (d := d)
        (claim81RestrictedFunction (claim81PermutedFunction σ f) V.1)) =
      Probability.avg (fun U : {U : claim82Carrier n (2 * k) // D.1 ⊆ U.1} =>
        claim81SliceDegreeDistance (d := d)
          (claim81RestrictedFunction f U.1)) := by
  classical
  let FiberD :=
    {U : claim82Carrier n (2 * k) // D.1 ⊆ U.1}
  let FiberD' :=
    {V : claim82Carrier n (2 * k) // D'.1 ⊆ V.1}
  let eFiber : FiberD ≃ FiberD' :=
    { toFun := fun U =>
        ⟨claim82CarrierPermImage σ U.1, by
          intro x hx
          rw [← hD] at hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
          exact Finset.mem_image.mpr ⟨y, U.2 hy, hxy⟩⟩
      invFun := fun V =>
        ⟨claim82CarrierPermImage σ.symm V.1, by
          intro x hx
          have hx' : σ x ∈ D'.1 := by
            rw [← hD]
            exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
          have hV := V.2 hx'
          exact Finset.mem_image.mpr ⟨σ x, hV, by simp⟩⟩
      left_inv := by
        intro U
        apply Subtype.ext
        exact claim82CarrierPermImage_symm σ U.1
      right_inv := by
        intro V
        apply Subtype.ext
        exact claim82CarrierPermImage_symm σ.symm V.1 }
  let gT : FiberD' → ℝ := fun V =>
    claim81SliceDegreeDistance (d := d)
      (claim81RestrictedFunction (claim81PermutedFunction σ f) V.1)
  let gS : FiberD → ℝ := fun U =>
    claim81SliceDegreeDistance (d := d)
      (claim81RestrictedFunction f U.1)
  have hpoint : ∀ U : FiberD, gT (eFiber U) = gS U := by
    intro U
    dsimp [gT, gS, eFiber]
    exact claim81SliceDegreeDistance_carrierPerm σ f U.1
  have hpointAvg :
      Probability.avg (fun U : FiberD => gT (eFiber U)) =
        Probability.avg gS := by
    apply Probability.avg_eq_of_const
    intro U
    exact hpoint U
  have havg := Probability.avg_equiv eFiber gT
  calc
    Probability.avg gT =
        Probability.avg (fun U : FiberD => gT (eFiber U)) :=
      havg.symm
    _ = Probability.avg gS := hpointAvg

/-- Some coordinate permutation maps a given `2d`-carrier onto the suffix `{n - 2d, …, n - 1}`,
so the paper's convention that the slack carrier is a suffix can be imposed. -/
lemma claim81_exists_suffixPermutation
    {n d : ℕ} (hdpos : 0 < d) (h2dn : 2 * d ≤ n)
    (D : claim82Carrier n (2 * d)) :
    ∃ σ : Equiv.Perm (Fin n),
      D.1.image σ =
        Finset.Icc
          (⟨n - 2 * d, by omega⟩ : Fin n)
          (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  let a : Fin n := ⟨n - 2 * d, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hDcard : D.1.card = 2 * d :=
    (Finset.mem_powersetCard.mp D.2).2
  have hsuffix_card : (Finset.Icc a b).card = 2 * d := by
    rw [Fin.card_Icc]
    dsimp [a, b]
    omega
  obtain ⟨σ, hσ⟩ :=
    Slice.SliceKernel.exists_perm_image_eq_of_card_eq D.1 (Finset.Icc a b)
      (hDcard.trans hsuffix_card.symm)
  refine ⟨σ, ?_⟩
  simpa [a, b] using hσ

lemma claim81PermutedFunction_apply
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G) (x : Slice n k) :
    claim81PermutedFunction σ f (permOnSlice σ x) = f x := by
  change f (permOnSlice σ.symm (permOnSlice σ x)) = f x
  exact congrArg f (permOnSlice_inv σ x)

lemma claim81SliceMismatchCount_perm
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G)
    (p : GroupPolynomial (Fin n) G) :
    claim81SliceMismatchCount (claim81PermutedFunction σ f)
        (claim81PermutePolynomial σ p) =
      claim81SliceMismatchCount f p := by
  classical
  let good : Slice n k → Prop := fun x =>
    f x ≠ GroupPolynomial.eval p sliceCoordinate x
  let bad : Slice n k → Prop := fun x =>
    claim81PermutedFunction σ f x ≠
      GroupPolynomial.eval (claim81PermutePolynomial σ p)
        sliceCoordinate x
  let badSet : Finset (Slice n k) := Finset.univ.filter bad
  let goodSet : Finset (Slice n k) := Finset.univ.filter good
  have hbad :
      ∀ x ∈ badSet, permOnSlice σ.symm x ∈ goodSet := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have heval :
        GroupPolynomial.eval (claim81PermutePolynomial σ p) sliceCoordinate x =
          GroupPolynomial.eval p sliceCoordinate (permOnSlice σ.symm x) := by
      have h := claim81PermutePolynomial_eval σ p
        (permOnSlice σ.symm x)
      have he : permOnSlice σ (permOnSlice σ.symm x) = x :=
        permOnSlice_inv' σ x
      rw [he] at h
      exact h
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · change f (permOnSlice σ.symm x) ≠
        GroupPolynomial.eval p sliceCoordinate (permOnSlice σ.symm x)
      change f (permOnSlice σ.symm x) ≠
        GroupPolynomial.eval (claim81PermutePolynomial σ p)
          sliceCoordinate x at hx'
      rw [← heval]
      exact hx'
  have hgood :
      ∀ x ∈ goodSet, permOnSlice σ x ∈ badSet := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ _
    · change claim81PermutedFunction σ f (permOnSlice σ x) ≠
        GroupPolynomial.eval (claim81PermutePolynomial σ p)
          sliceCoordinate (permOnSlice σ x)
      rw [claim81PermutedFunction_apply, claim81PermutePolynomial_eval]
      exact hx'
  have hleft :
      ∀ (x : Slice n k) (hx : x ∈ badSet),
        permOnSlice σ (permOnSlice σ.symm x) = x := by
    intro x hx
    exact permOnSlice_inv' σ x
  have hright :
      ∀ (x : Slice n k) (hx : x ∈ goodSet),
        permOnSlice σ.symm (permOnSlice σ x) = x := by
    intro x hx
    exact permOnSlice_inv σ x
  change badSet.card = goodSet.card
  exact Finset.card_bij'
    (fun x _ => permOnSlice σ.symm x)
    (fun x _ => permOnSlice σ x)
    hbad hgood hleft hright

lemma claim81PermutedFunction_inverse
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G) :
    claim81PermutedFunction σ.symm (claim81PermutedFunction σ f) = f := by
  funext x
  change f (permOnSlice σ.symm (permOnSlice σ x)) = f x
  exact congrArg f (permOnSlice_inv σ x)

lemma claim81PermutePolynomial_inverse
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (p : GroupPolynomial (Fin n) G) :
    claim81PermutePolynomial σ.symm (claim81PermutePolynomial σ p) = p := by
  cases p with
  | mk terms =>
    have hmap :
        List.map (fun u => (u.1, Finset.image σ.symm u.2))
            (List.map (fun u => (u.1, Finset.image σ u.2)) terms) = terms := by
      induction terms with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons]
        have hset :
            Finset.image σ.symm (Finset.image σ t.2) = t.2 := by
          rw [Finset.image_image]
          simp
        rw [hset, ih]
    simpa [claim81PermutePolynomial, List.map_map, Function.comp_def] using
      congrArg (fun l : List (G × Finset (Fin n)) =>
        (⟨l⟩ : GroupPolynomial (Fin n) G)) hmap

lemma claim81SliceDistanceCounts_perm
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G) :
    claim81SliceDistanceCounts d (claim81PermutedFunction σ f) =
      claim81SliceDistanceCounts d f := by
  classical
  ext q
  constructor
  · intro hq
    rcases Finset.mem_filter.mp hq with ⟨hqrange, p, hp, hcount⟩
    refine Finset.mem_filter.mpr ⟨hqrange, ?_⟩
    refine ⟨claim81PermutePolynomial σ.symm p,
      claim81PermutePolynomial_hasDegreeAtMost σ.symm p hp, ?_⟩
    have htransport := claim81SliceMismatchCount_perm σ.symm
      (claim81PermutedFunction σ f) p
    rw [claim81PermutedFunction_inverse σ f] at htransport
    rw [← hcount]
    exact htransport
  · intro hq
    rcases Finset.mem_filter.mp hq with ⟨hqrange, p, hp, hcount⟩
    refine Finset.mem_filter.mpr ⟨hqrange, ?_⟩
    refine ⟨claim81PermutePolynomial σ p,
      claim81PermutePolynomial_hasDegreeAtMost σ p hp, ?_⟩
    exact (claim81SliceMismatchCount_perm σ f p).trans hcount

lemma claim81SliceDegreeDistance_perm
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (σ : Equiv.Perm (Fin n)) (f : Slice n k → G) :
    claim81SliceDegreeDistance (d := d) (claim81PermutedFunction σ f) =
      claim81SliceDegreeDistance (d := d) f := by
  unfold claim81SliceDegreeDistance
  let Cleft := claim81SliceDistanceCounts d (claim81PermutedFunction σ f)
  let Cright := claim81SliceDistanceCounts d f
  let hleft : Cleft.Nonempty := by
    exact claim81SliceDistanceCounts_nonempty _
  let hright : Cright.Nonempty := by
    exact claim81SliceDistanceCounts_nonempty _
  have hC : Cleft = Cright := by
    exact claim81SliceDistanceCounts_perm (d := d) σ f
  have hmin : Cleft.min' hleft = Cright.min' hright := by
    apply le_antisymm
    · have hm : Cright.min' hright ∈ Cleft := by
        rw [hC]
        exact Finset.min'_mem Cright hright
      exact Finset.min'_le Cleft _ hm
    · have hm : Cleft.min' hleft ∈ Cright := by
        rw [← hC]
        exact Finset.min'_mem Cleft hleft
      exact Finset.min'_le Cright _ hm
  change ((Cleft.min' _ : ℝ) / (Fintype.card (Slice n k) : ℝ)) =
    ((Cright.min' _ : ℝ) / (Fintype.card (Slice n k) : ℝ))
  simpa only using congrArg (fun q : ℕ => (q : ℝ) /
    (Fintype.card (Slice n k) : ℝ)) hmin

/-- The first step of the proof of Lemma 8.1: a choice of one closest degree-`d` polynomial for
the restriction `f^(U)` on every carrier `U`, as a function of `U`. -/
lemma claim81_exists_closestPolynomial_family
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G) :
    ∃ pFamily : ((U : claim82Carrier n (2 * k)) →
        GroupPolynomial (Fin U.1.card) G),
      ∀ U,
        (pFamily U).HasDegreeAtMost d ∧
        claim81SliceMismatchCount (claim81RestrictedFunction f U) (pFamily U) =
          (claim81SliceDistanceCounts d
            (claim81RestrictedFunction f U)).min'
            (claim81SliceDistanceCounts_nonempty
              (claim81RestrictedFunction f U)) := by
  classical
  choose pFamily hpFamily using fun U : claim82Carrier n (2 * k) =>
    claim81Slice_exists_closestPolynomial
      (claim81RestrictedFunction f U)
  exact ⟨pFamily, hpFamily⟩

/-- The uniform average of a constant over a nonempty finite type is that constant. -/
lemma claim81_avg_const_of_card_pos {α : Type*} [Fintype α]
    (hα : 0 < Fintype.card α) (c : ℝ) :
    Probability.avg (fun _ : α => c) = c :=
  @Probability.avg_const α inferInstance (Fintype.card_pos_iff.mp hα) c

/-- Eq. (31) of TR26-152: if the average of `g` over `2k`-carriers is at most `η`, some
`2d`-carrier `D` has conditional average at most `η` over the `2k`-carriers containing it.
The incidence relation between `2d`- and `2k`-carriers has fibers of constant size in both
directions, so the joint uniform average is the same either way. -/
lemma claim81_exists_good_slackCarrier
    {n k d : ℕ}
    (h2kn : 2 * k ≤ n) (h2dk : 2 * d ≤ 2 * k)
    (g : claim82Carrier n (2 * k) → ℝ) (η : ℝ)
    (havg : Probability.avg g ≤ η) :
    ∃ D : claim82Carrier n (2 * d),
      Probability.avg (fun U : {U : claim82Carrier n (2 * k) // D.1 ⊆ U.1} =>
        g U.1) ≤ η := by
  classical
  let A := claim82Carrier n (2 * k)
  let B := claim82Carrier n (2 * d)
  let Fiber : B → Type := fun D => {U : A // D.1 ⊆ U.1}
  let RevFiber : A → Type := fun U => {D : B // D.1 ⊆ U.1}
  have hAcard : ∀ U : A, U.1.card = 2 * k := by
    intro U
    simpa [A] using (Finset.mem_powersetCard.mp U.2).2
  have hBcard : ∀ D : B, D.1.card = 2 * d := by
    intro D
    simpa [B] using (Finset.mem_powersetCard.mp D.2).2
  have hAcardTotal : Fintype.card A = Nat.choose n (2 * k) := by
    simp [A, claim82Carrier]
  have hBcardTotal : Fintype.card B = Nat.choose n (2 * d) := by
    simp [B, claim82Carrier]
  have hApos : 0 < Nat.choose n (2 * k) := Nat.choose_pos (by omega)
  have hBpos : 0 < Nat.choose n (2 * d) := Nat.choose_pos (by omega)
  have hFiberCard : ∀ D : B,
      Fintype.card (Fiber D) =
        Nat.choose (n - 2 * d) (2 * k - 2 * d) := by
    intro D
    dsimp [Fiber]
    have h := claim82_carrierContaining_subtype_card
      (ell := 2 * k) D.1 (by rw [hBcard D]; omega)
    simpa [hBcard D] using h
  have hFiberPos : 0 < Nat.choose (n - 2 * d) (2 * k - 2 * d) :=
    Nat.choose_pos (by omega)
  have hAcardPos : 0 < Fintype.card A := by
    rw [hAcardTotal]
    exact hApos
  have hBcardPos : 0 < Fintype.card B := by
    rw [hBcardTotal]
    exact hBpos
  have hRevCard : ∀ U : A,
      Fintype.card (RevFiber U) = Nat.choose (2 * k) (2 * d) := by
    intro U
    let raw : Finset (Finset (Fin n)) := U.1.powersetCard (2 * d)
    let rawFintype : Fintype raw := Fintype.subtype raw (fun C => by simp)
    let e : RevFiber U ≃ raw :=
      { toFun := fun D =>
          ⟨D.1, Finset.mem_powersetCard.mpr
            ⟨D.2, hBcard D⟩⟩
        invFun := fun C =>
          ⟨⟨C.1, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp C.2).2⟩⟩,
            (Finset.mem_powersetCard.mp C.2).1⟩
        left_inv := by
          intro D
          apply Subtype.ext
          rfl
        right_inv := by
          intro C
          apply Subtype.ext
          rfl }
    calc
      Fintype.card (RevFiber U) = Fintype.card raw :=
        @Fintype.card_congr (RevFiber U) raw inferInstance rawFintype e
      _ = raw.card := @Fintype.card_coe (Finset (Fin n)) raw rawFintype
      _ = Nat.choose (2 * k) (2 * d) := by
        rw [Finset.card_powersetCard]
        simp [hAcard U]
  have hRevPos : 0 < Nat.choose (2 * k) (2 * d) :=
    Nat.choose_pos (by omega)
  let hSigmaEquiv :
      (Σ D : B, Fiber D) ≃ (Σ U : A, RevFiber U) :=
    { toFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      invFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  have hForward :
      Probability.avg (fun z : Σ D : B, Fiber D => g z.2.1) =
        Probability.avg (fun D : B =>
          Probability.avg (fun U : Fiber D => g U.1)) := by
    exact @Probability.avg_sigma_eq_avg_avg_of_card_eq B inferInstance
      (Fintype.card_pos_iff.mp hBcardPos) Fiber inferInstance
      (Nat.choose (n - 2 * d) (2 * k - 2 * d))
      hFiberCard hFiberPos
      (fun D U => g U.1)
  have hReindex :
      Probability.avg (fun z : Σ D : B, Fiber D => g z.2.1) =
        Probability.avg (fun z : Σ U : A, RevFiber U => g z.1) := by
    have h := Probability.avg_equiv hSigmaEquiv
      (fun z : Σ U : A, RevFiber U => g z.1)
    simpa [hSigmaEquiv] using h
  have hReverse :
      Probability.avg (fun z : Σ U : A, RevFiber U => g z.1) =
        Probability.avg (fun U : A =>
          Probability.avg (fun D : RevFiber U => g U)) := by
    exact @Probability.avg_sigma_eq_avg_avg_of_card_eq A inferInstance
      (Fintype.card_pos_iff.mp hAcardPos) RevFiber inferInstance
      (Nat.choose (2 * k) (2 * d))
      hRevCard hRevPos
      (fun U D => g U)
  have hInner : ∀ U : A,
      Probability.avg (fun D : RevFiber U => g U) = g U := by
    intro U
    exact claim81_avg_const_of_card_pos
      (by rw [hRevCard U]; exact hRevPos) (g U)
  have hAverage :
      Probability.avg (fun D : B =>
        Probability.avg (fun U : Fiber D => g U.1)) = Probability.avg g := by
    calc
      Probability.avg (fun D : B =>
          Probability.avg (fun U : Fiber D => g U.1)) =
          Probability.avg (fun z : Σ D : B, Fiber D => g z.2.1) :=
        hForward.symm
      _ = Probability.avg (fun z : Σ U : A, RevFiber U => g z.1) := hReindex
      _ = Probability.avg (fun U : A =>
          Probability.avg (fun D : RevFiber U => g U)) := hReverse
      _ = Probability.avg g := by
        apply Probability.avg_eq_of_const
        intro U
        exact hInner U
  by_contra hnone
  push Not at hnone
  have hlt := @Probability.avg_lt_of_forall_lt B inferInstance
    (Fintype.card_pos_iff.mp hBcardPos)
    (fun D : B => η - Probability.avg (fun U : Fiber D => g U.1)) 0 (by
        intro D
        linarith [hnone D])
  rw [Probability.avg_sub, claim81_avg_const_of_card_pos hBcardPos] at hlt
  have hstrict : η <
      Probability.avg (fun D : B =>
        Probability.avg (fun U : Fiber D => g U.1)) := by
    linarith
  rw [hAverage] at hstrict
  linarith [havg, hstrict]

/-- Eq. (32) of TR26-152, in the ordered coordinates of an arbitrary carrier `U`: a polynomial
on the slice of `U` is expanded as a sum over supports outside `D` of a monomial times a
coefficient polynomial in the `D` coordinates. The `D` coordinates are kept through
`claim83_subsetEmbedding`, and the complementary coordinates are re-enumerated as the outer
support carrier. -/
lemma claim81_eq32_localExpansion
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (U D : Finset (Fin n)) (hD : D ⊆ U) (hkn : k ≤ U.card)
    (p : GroupPolynomial (Fin U.card) G)
    (hp : p.HasDegreeAtMost d) (z : Slice U.card k) :
    GroupPolynomial.eval p sliceCoordinate z =
      ∑ C ∈ ((U \ D).preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn).powerset.filter
          (fun C => C.card ≤ d),
        if C ⊆ z.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U D hD)
              ((U \ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
            (fun w i => w i)
            (fun i => sliceCoordinate z
              ((claim83_subsetEmbedding U D hD) i))
        else 0 := by
  have hcarrier :
      (U \ D).preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn ∪
        (Finset.univ : Finset (↥D)).image
          (claim83_subsetEmbedding U D hD) =
        (Finset.univ : Finset (Fin U.card)) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_univ x
    · intro hx
      have hxU : U.orderEmbOfFin rfl x ∈ U :=
        Finset.orderEmbOfFin_mem U (h := rfl) x
      by_cases hxd : U.orderEmbOfFin rfl x ∈ D
      · let zD : D := ⟨U.orderEmbOfFin rfl x, hxd⟩
        apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr ⟨zD, Finset.mem_univ zD, ?_⟩
        exact (U.orderEmbOfFin rfl).injective (by
          simpa [zD] using (claim83_subsetEmbedding_apply U D hD zD))
      · have hxSD : U.orderEmbOfFin rfl x ∈ U \ D :=
          Finset.mem_sdiff.mpr ⟨hxU, hxd⟩
        have hpre := claim83_image_orderEmbOfFin_preimage U (U \ D)
          (Finset.sdiff_subset)
        have hmem : U.orderEmbOfFin rfl x ∈
            ((U \ D).preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn).image
              (U.orderEmbOfFin rfl) := by
          rw [hpre]
          exact hxSD
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hxy⟩
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_preimage.mpr
        rw [← hxy]
        exact Finset.mem_preimage.mp hy
  exact claim83_sourcePolynomial_eval_eq_degree_cutoff_grouping
    hkn (claim83_subsetEmbedding U D hD)
      ((U \ D).preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn)
      hcarrier p hp z

/-- The grouped expression in Eq. (32) contains zero terms for source supports above degree
`d`. This cutoff version removes them, which gives the paper's degree bound `d - |C|` for each
coefficient polynomial while preserving every evaluation of the grouping. -/
lemma claim81_exists_degreeBoundedLocalCoeff
    {ι : Type*} {n k d : ℕ} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (embed : ι ↪ Fin n) (S C : Finset (Fin n))
    (a : ars02Supports n k → G)
    (hC : C ⊆ S)
    (hSD : Disjoint S (Finset.univ.image embed))
    (hdegree : ∀ T : ars02Supports n k, d < T.1.card → a T = 0) :
    ∃ q : GroupPolynomial ι G,
      q.HasDegreeAtMost (d - C.card) ∧
      ∀ y : ι → Bool,
        GroupPolynomial.eval q (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed S a C)
            (fun z i => z i) y := by
  classical
  let base : Finset (ars02Supports n k) :=
    (Finset.univ : Finset (ars02Supports n k)).filter
      (fun T => T.1 ⊆ S ∪ Finset.univ.image embed ∧ T.1 ∩ S = C)
  let q : GroupPolynomial ι G :=
    ⟨(base.filter (fun T => T.1.card ≤ d)).toList.map
      (fun T => (a T, supportPreimage embed T.1))⟩
  refine ⟨q, ?_, ?_⟩
  · dsimp [q]
    intro t ht
    change t ∈
      (base.filter (fun T => T.1.card ≤ d)).toList.map
        (fun T => (a T, supportPreimage embed T.1)) at ht
    rcases List.mem_map.mp ht with ⟨T, hT, rfl⟩
    have hTdata := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
    have hTcard : T.1.card ≤ d := hTdata.2
    have hTbase := Finset.mem_filter.mp hTdata.1
    have hTsub : T.1 ⊆ S ∪ Finset.univ.image embed := hTbase.2.1
    have hTint : T.1 ∩ S = C := hTbase.2.2
    have hCsubT : C ⊆ T.1 := by
      intro v hv
      have hv' : v ∈ T.1 ∩ S := hTint.symm ▸ hv
      exact (Finset.mem_inter.mp hv').1
    let B : Finset ι := supportPreimage embed T.1
    have hT0sub : canonicalSourceSupport embed C B ⊆
        S ∪ Finset.univ.image embed :=
      canonicalSourceSupport_subset embed S C B hC
    have hT0int : canonicalSourceSupport embed C B ∩ S = C :=
      canonicalSourceSupport_inter embed S C B hC hSD
    have hCDisjoint : Disjoint C (Finset.univ.image embed) := by
      apply Finset.disjoint_left.mpr
      intro v hvC hvD
      exact (Finset.disjoint_left.mp hSD) (hC hvC) hvD
    have hT0pre : supportPreimage embed
        (canonicalSourceSupport embed C B) = B :=
      canonicalSourceSupport_preimage embed C B hCDisjoint
    have hEq : T.1 = canonicalSourceSupport embed C B :=
      localSupport_eq_of_data embed S C B T.1
        (canonicalSourceSupport embed C B)
        hTsub hT0sub hTint hT0int (by rfl) hT0pre
    have hdisj : Disjoint C (B.image embed) := by
      apply Finset.disjoint_left.mpr
      intro v hvC hvB
      rcases Finset.mem_image.mp hvB with ⟨i, hi, rfl⟩
      apply (Finset.disjoint_left.mp hSD) (hC hvC)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hcard : T.1.card = C.card + B.card := by
      rw [hEq, canonicalSourceSupport, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ embed.injective]
    change B.card ≤ d - C.card
    omega
  · intro y
    let fEval : ars02Supports n k → G := fun T =>
      if ∀ i ∈ supportPreimage embed T.1, y i = true then a T else 0
    have hqeval :
        GroupPolynomial.eval q (fun z i => z i) y =
          ∑ T ∈ base.filter (fun T => T.1.card ≤ d), fEval T := by
      unfold q GroupPolynomial.eval
      simp only [List.map_map, Function.comp_def]
      rw [← List.sum_toFinset
        (f := fun T : ars02Supports n k =>
          GroupPolynomial.monomialEval (fun z i => z i)
            (a T) (supportPreimage embed T.1) y)
        (Finset.nodup_toList (base.filter (fun T => T.1.card ≤ d)))]
      simp only [Finset.toList_toFinset]
      apply Finset.sum_congr rfl
      intro T hT
      simp [fEval, GroupPolynomial.monomialEval]
    have hraw := ars02LocalCoeffPolynomial_eval_eq_grouped_support_sum
      embed S a C y
    have hraw' :
        GroupPolynomial.eval
            (ars02LocalCoeffPolynomial embed S a C)
            (fun z i => z i) y =
          ∑ T ∈ base, fEval T := by
      simpa [base, fEval] using hraw
    have hsplit :
        (∑ T ∈ base, fEval T) =
          ∑ T ∈ base.filter (fun T => T.1.card ≤ d), fEval T := by
      rw [← Finset.sum_filter_add_sum_filter_not
        base (fun T => T.1.card ≤ d) fEval]
      have hzero :
          (∑ T ∈ base.filter (fun T => ¬ T.1.card ≤ d), fEval T) = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        have hTnot := (Finset.mem_filter.mp hT).2
        have hTgt : d < T.1.card := Nat.lt_of_not_ge hTnot
        dsimp [fEval]
        by_cases hy : ∀ i ∈ supportPreimage embed T.1, y i = true
        · simp [hdegree T hTgt]
        · simp [hy]
      rw [hzero, add_zero]
    rw [hqeval, ← hsplit, ← hraw']

/-- Eq. (32) as a family of coefficient polynomials, indexed by the supports in the ordered
coordinates of `U`. -/
lemma claim81_eq32_localCoefficientFamily
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (U D : Finset (Fin n)) (hD : D ⊆ U) (hkn : k ≤ U.card)
    (p : GroupPolynomial (Fin U.card) G)
    (hp : p.HasDegreeAtMost d) :
    ∃ q :
        {C : Finset (Fin U.card) //
          C ⊆ (U \ D).preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn} →
          GroupPolynomial D G,
      ∀ C,
        (q C).HasDegreeAtMost (d - C.1.card) ∧
        ∀ y : D → Bool,
          GroupPolynomial.eval (q C) (fun z i => z i) y =
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial
                (claim83_subsetEmbedding U D hD)
                ((U \ D).preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn)
                (ars02Coefficient hkn
                  (fun x => GroupPolynomial.eval p sliceCoordinate x))
                C.1)
              (fun z i => z i) y := by
  let outer : Finset (Fin U.card) :=
    (U \ D).preimage (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn
  let embed : (↥D) ↪ Fin U.card :=
    claim83_subsetEmbedding U D hD
  let a : ars02Supports U.card k → G :=
    ars02Coefficient hkn
      (fun x => GroupPolynomial.eval p sliceCoordinate x)
  have hdegree : ∀ T : ars02Supports U.card k, d < T.1.card → a T = 0 := by
    intro T hT
    exact ars02Coefficient_supported_of_groupPolynomial hkn p hp T hT
  have hSD : Disjoint outer (Finset.univ.image embed) := by
    exact claim83_sourceOuter_disjoint U D hD
  have hbound :
      ∀ C : {C : Finset (Fin U.card) // C ⊆ outer},
        ∃ q : GroupPolynomial D G,
          q.HasDegreeAtMost (d - C.1.card) ∧
          ∀ y : D → Bool,
            GroupPolynomial.eval q (fun z i => z i) y =
              GroupPolynomial.eval
                (ars02LocalCoeffPolynomial embed outer a C.1)
                (fun z i => z i) y := by
    intro C
    exact claim81_exists_degreeBoundedLocalCoeff
      embed outer C.1 a C.2 hSD hdegree
  choose q hq using hbound
  refine ⟨q, ?_⟩
  intro C
  have h := hq C
  simpa [outer, embed, a] using h

/-- In the suffix normalization, a support in the prefix coordinates is lifted to `Fin n` and
then re-enumerated inside the whole carrier; this lemma computes the cardinalities and
containments of that reindexing. -/
lemma claim81_suffixSupportReindex
    {n k d : ℕ} (hdpos : 0 < d) (h2kn : 2 * k ≤ n)
    (h8d : 8 * d ≤ 2 * k)
    (S : claim82Carrier (n - 2 * d) (2 * k - 2 * d)) :
    let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
    let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
    let a : Fin n := ⟨n - 2 * d, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let D : Finset (Fin n) := Finset.Icc a b
    let Sphys : Finset (Fin n) := S.1.image embed
    let U : Finset (Fin n) := Sphys ∪ D
    U.card = 2 * k ∧
      D ⊆ U ∧
      Sphys ⊆ U \ D ∧
      ∀ C : claim82LocalSupport S.1 d,
        let Cphys : Finset (Fin n) := C.1.image embed
        let Ccoord : Finset (Fin U.card) :=
          Cphys.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn
        Ccoord ⊆
            (U \ D).preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn ∧
          Ccoord.card = C.1.card := by
  classical
  let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
  let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
  let a : Fin n := ⟨n - 2 * d, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let D : Finset (Fin n) := Finset.Icc a b
  let Sphys : Finset (Fin n) := S.1.image embed
  let U : Finset (Fin n) := Sphys ∪ D
  have hEmbedInPrefix : ∀ i : Fin (n - 2 * d), embed i < a := by
    intro i
    change i.val < n - 2 * d
    exact i.isLt
  have hinj : Function.Injective embed := by
    intro i j hij
    apply Fin.ext
    simpa [embed] using congrArg Fin.val hij
  have hS_card : S.1.card = 2 * k - 2 * d :=
    (Finset.mem_powersetCard.mp S.2).2
  have hSphys_card : Sphys.card = 2 * k - 2 * d := by
    dsimp [Sphys]
    rw [Finset.card_image_of_injective _ hinj]
    exact hS_card
  have hdis : Disjoint Sphys D := by
    rw [Finset.disjoint_left]
    intro x hxS hxD
    rcases Finset.mem_image.mp hxS with ⟨i, hi, rfl⟩
    exact (not_lt_of_ge (Finset.mem_Icc.mp hxD).1) (hEmbedInPrefix i)
  have hD_card : D.card = 2 * d := by
    rw [Fin.card_Icc]
    dsimp [a, b]
    omega
  have hU_card : U.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdis, hSphys_card, hD_card]
    omega
  have hDsub : D ⊆ U := Finset.subset_union_right
  have hSphysSub : Sphys ⊆ U \ D := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx,
      Finset.disjoint_left.mp hdis hx⟩
  refine ⟨hU_card, hDsub, hSphysSub, ?_⟩
  intro C
  let Cphys : Finset (Fin n) := C.1.image embed
  let Ccoord : Finset (Fin U.card) :=
    Cphys.preimage (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn
  have hCsub : C.1 ⊆ S.1 :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp C.2).1
  have hCphysSub : Cphys ⊆ Sphys := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨y, hCsub hy, rfl⟩
  have hCphysU : Cphys ⊆ U := hCphysSub.trans (Finset.subset_union_left)
  have hCcoordCard : Ccoord.card = Cphys.card := by
    dsimp [Ccoord]
    exact claim83_card_orderEmbOfFin_preimage U Cphys hCphysU
  have hCcoordSub :
      Ccoord ⊆ (U \ D).preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn := by
    intro i hi
    have hiC : U.orderEmbOfFin rfl i ∈ Cphys := by
      exact (Finset.mem_preimage.mp hi)
    have hiUD : U.orderEmbOfFin rfl i ∈ U \ D :=
      hSphysSub (hCphysSub hiC)
    exact Finset.mem_preimage.mpr hiUD
  refine ⟨hCcoordSub, ?_⟩
  rw [hCcoordCard, Finset.card_image_of_injective _ hinj]

/-- The suffix-normalized form of Eq. (32): each prefix support receives the coefficient
polynomial chosen at its preimage in the ordered coordinates of `U`. -/
lemma claim81_suffixCoefficientFamily
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hdpos : 0 < d) (h2kn : 2 * k ≤ n)
    (h8d : 8 * d ≤ 2 * k)
    (S : claim82Carrier (n - 2 * d) (2 * k - 2 * d)) :
    let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
    let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
    let a : Fin n := ⟨n - 2 * d, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let D : Finset (Fin n) := Finset.Icc a b
    let Sphys : Finset (Fin n) := S.1.image embed
    let U : Finset (Fin n) := Sphys ∪ D
    ∃ hkn : k ≤ U.card,
      ∀ p : GroupPolynomial (Fin U.card) G,
        p.HasDegreeAtMost d →
        ∃ L : claim82LocalSupport S.1 d → GroupPolynomial D G,
          ∀ C,
            (L C).HasDegreeAtMost (d - C.1.card) ∧
            ∀ y : D → Bool,
              GroupPolynomial.eval (L C) (fun z i => z i) y =
                GroupPolynomial.eval
                  (ars02LocalCoeffPolynomial
                    (claim83_subsetEmbedding U D (by
                      exact Finset.subset_union_right))
                    ((U \ D).preimage (U.orderEmbOfFin rfl)
                      (U.orderEmbOfFin rfl).injective.injOn)
                    (ars02Coefficient hkn
                      (fun x => GroupPolynomial.eval p sliceCoordinate x))
                    ((C.1.image embed).preimage (U.orderEmbOfFin rfl)
                      (U.orderEmbOfFin rfl).injective.injOn))
                  (fun z i => z i) y := by
  classical
  dsimp
  let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
  let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
  let a : Fin n := ⟨n - 2 * d, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let D : Finset (Fin n) := Finset.Icc a b
  let Sphys : Finset (Fin n) := S.1.image embed
  let U : Finset (Fin n) := Sphys ∪ D
  have hgeom := claim81_suffixSupportReindex hdpos h2kn h8d S
  dsimp [hmn, embed, a, b, D, Sphys, U] at hgeom ⊢
  rcases hgeom with ⟨hUcard, hDsub, hSphysSub, hsupport⟩
  have hkU : k ≤ U.card := by
    rw [hUcard]
    omega
  refine ⟨hkU, ?_⟩
  intro p hp
  let outer : Finset (Fin U.card) :=
    (U \ D).preimage (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn
  let embedD : (↥D) ↪ Fin U.card :=
    claim83_subsetEmbedding U D hDsub
  let aCoeff : ars02Supports U.card k → G :=
    ars02Coefficient hkU
      (fun x => GroupPolynomial.eval p sliceCoordinate x)
  obtain ⟨q, hq⟩ :=
    claim81_eq32_localCoefficientFamily U D hDsub hkU p hp
  let L : claim82LocalSupport S.1 d → GroupPolynomial D G :=
    fun C => q ⟨(C.1.image embed).preimage
      (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn,
      hsupport C |>.1⟩
  refine ⟨L, ?_⟩
  intro C
  have hC := hsupport C
  have hqC := hq ⟨(C.1.image embed).preimage
      (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn,
      hC.1⟩
  have hcard :
      ((C.1.image embed).preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn).card = C.1.card :=
    hC.2
  constructor
  · simpa [L, hcard] using hqC.1
  · intro y
    exact hqC.2 y

/-- The choices for the individual prefix carriers assemble into one local family
`claim82LocalFamily`, the input of Theorem 8.2. -/
lemma claim81_assemble_suffixLocalFamily
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hdpos : 0 < d) (h2kn : 2 * k ≤ n)
    (h8d : 8 * d ≤ 2 * k) :
    let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
    let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
    let a : Fin n := ⟨n - 2 * d, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let D : Finset (Fin n) := Finset.Icc a b
    ∀ pFamily : ((U : claim82Carrier n (2 * k)) →
        GroupPolynomial (Fin U.1.card) G),
      (∀ U, (pFamily U).HasDegreeAtMost d) →
      ∃ L : claim82LocalFamily (n - 2 * d) (2 * k - 2 * d) d
          (GroupPolynomial D G),
        ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
          let Sphys : Finset (Fin n) := S.1.image embed
          let U : Finset (Fin n) := Sphys ∪ D
          ∃ hU : U ∈ claim82Carrier n (2 * k),
            ∃ hkn : k ≤ U.card,
              ∀ C : claim82LocalSupport S.1 d,
                (L S C).HasDegreeAtMost (d - C.1.card) ∧
                ∀ y : D → Bool,
                  GroupPolynomial.eval (L S C) (fun z i => z i) y =
                    GroupPolynomial.eval
                      (ars02LocalCoeffPolynomial
                        (claim83_subsetEmbedding U D (by
                          exact Finset.subset_union_right))
                        (((U \ D).preimage (U.orderEmbOfFin rfl)
                          (U.orderEmbOfFin rfl).injective.injOn))
                        (ars02Coefficient hkn
                          (fun x => GroupPolynomial.eval
                            (pFamily ⟨U, hU⟩) sliceCoordinate x))
                        ((C.1.image embed).preimage
                          (U.orderEmbOfFin rfl)
                          (U.orderEmbOfFin rfl).injective.injOn))
                      (fun z i => z i) y := by
  classical
  dsimp
  intro pFamily hpFamily
  let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
  let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
  let a : Fin n := ⟨n - 2 * d, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let D : Finset (Fin n) := Finset.Icc a b
  have hlocal :
      ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
        ∃ LS : claim82LocalSupport S.1 d → GroupPolynomial D G,
          ∃ hU : S.1.image embed ∪ D ∈ claim82Carrier n (2 * k),
            ∃ hkn : k ≤ (S.1.image embed ∪ D).card,
              ∀ C : claim82LocalSupport S.1 d,
                (LS C).HasDegreeAtMost (d - C.1.card) ∧
                ∀ y : D → Bool,
                  GroupPolynomial.eval (LS C) (fun z i => z i) y =
                    GroupPolynomial.eval
                      (ars02LocalCoeffPolynomial
                        (claim83_subsetEmbedding
                          (S.1.image embed ∪ D) D (by
                            exact Finset.subset_union_right))
                        (((S.1.image embed ∪ D) \ D).preimage
                          ((S.1.image embed ∪ D).orderEmbOfFin rfl)
                          ((S.1.image embed ∪ D).orderEmbOfFin rfl).injective.injOn)
                        (ars02Coefficient hkn
                          (fun x => GroupPolynomial.eval
                            (pFamily ⟨S.1.image embed ∪ D, hU⟩)
                              sliceCoordinate x))
                        ((C.1.image embed).preimage
                          ((S.1.image embed ∪ D).orderEmbOfFin rfl)
                          ((S.1.image embed ∪ D).orderEmbOfFin rfl).injective.injOn))
                      (fun z i => z i) y := by
    intro S
    have hgeom := claim81_suffixSupportReindex hdpos h2kn h8d S
    dsimp [hmn, embed, a, b, D] at hgeom
    rcases hgeom with ⟨hUcard, hDsub, hSphysSub, hsupport⟩
    have hU : S.1.image embed ∪ D ∈ claim82Carrier n (2 * k) := by
      rw [claim82Carrier]
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hUcard⟩
    have hkn : k ≤ (S.1.image embed ∪ D).card := by
      have hUcard' := (Finset.mem_powersetCard.mp hU).2
      rw [hUcard']
      omega
    have hcoeff := claim81_suffixCoefficientFamily (G := G)
      hdpos h2kn h8d S
    dsimp [hmn, embed, a, b, D] at hcoeff
    obtain ⟨_, hcoeff⟩ := hcoeff
    let Ucarrier : claim82Carrier n (2 * k) :=
      ⟨S.1.image embed ∪ D, hU⟩
    have hp : (pFamily Ucarrier).HasDegreeAtMost d :=
      hpFamily Ucarrier
    obtain ⟨LS, hLS⟩ :=
      hcoeff (pFamily Ucarrier) hp
    refine ⟨LS, hU, hkn, ?_⟩
    intro C
    have h := hLS C
    simpa [Ucarrier] using h
  choose LS hLS using hlocal
  refine ⟨fun S C => LS S C, ?_⟩
  intro S
  simpa [hmn, embed, a, b, D] using hLS S

/-- A support of `Fin n` inside the image of an embedding `e : Fin m ↪ Fin n` has a unique
preimage support in `Fin m` of the same size. Claim 8.3 quantifies over supports in `Fin n`,
and this is the inverse map to the prefix supports. -/
lemma claim81_prefixSupport_reindex
    {m n : ℕ} (e : Fin m ↪ Fin n)
    (T : Finset (Fin m)) (C : Finset (Fin n))
    (hC : C ⊆ T.image e) :
    let Cpre : Finset (Fin m) := C.preimage e e.injective.injOn
    Cpre ⊆ T ∧ Cpre.image e = C ∧ Cpre.card = C.card := by
  classical
  let Cpre : Finset (Fin m) := C.preimage e e.injective.injOn
  have hsub : Cpre ⊆ T := by
    intro i hi
    have hiC : e i ∈ C := Finset.mem_preimage.mp hi
    rcases Finset.mem_image.mp (hC hiC) with ⟨j, hj, hji⟩
    have hji' : i = j := (e.injective hji).symm
    simpa [hji'] using hj
  have himage : Cpre.image e = C := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_preimage.mp hi
    · intro x hx
      rcases Finset.mem_image.mp (hC hx) with ⟨i, hi, hix⟩
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_preimage.mpr ?_, hix⟩
      simpa [hix] using hx
  have hcard : Cpre.card = C.card := by
    calc
      Cpre.card = (Cpre.image e).card :=
        (Finset.card_image_of_injective _ e.injective).symm
      _ = C.card := congrArg Finset.card himage
  exact ⟨hsub, himage, hcard⟩

/-- Agreement of the assembled prefix family transfers to the coefficient evaluations on
supports of `Fin n` that appear in Claim 8.3. -/
lemma claim81_physicalCoeffAgreement
    {m n k d : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ↪ Fin n)
    (D U1 U2 W : Finset (Fin n))
    (S1 S2 T : Finset (Fin m))
    (hD1 : D ⊆ U1) (hD2 : D ⊆ U2)
    (hT1 : T ⊆ S1) (hT2 : T ⊆ S2)
    (hW : W = T.image e ∪ D)
    (a1 : ars02Supports U1.card k → G)
    (a2 : ars02Supports U2.card k → G)
    (L1 : claim82LocalSupport S1 d → GroupPolynomial D G)
    (L2 : claim82LocalSupport S2 d → GroupPolynomial D G)
    (hEval1 :
      ∀ C : claim82LocalSupport S1 d, ∀ y : D → Bool,
        GroupPolynomial.eval (L1 C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U1 D hD1)
              ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              a1
              ((C.1.image e).preimage
                (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y)
    (hEval2 :
      ∀ C : claim82LocalSupport S2 d, ∀ y : D → Bool,
        GroupPolynomial.eval (L2 C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U2 D hD2)
              ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn)
              a2
              ((C.1.image e).preimage
                (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y)
    (hEq :
      ∀ C (hC : C ∈ T.powerset.filter (fun C => C.card ≤ d)),
        ∀ y : D → Bool,
          GroupPolynomial.eval
              (L1 ⟨C, claim82_supportLift hT1 hC⟩)
              (fun z i => z i) y =
            GroupPolynomial.eval
              (L2 ⟨C, claim82_supportLift hT2 hC⟩)
              (fun z i => z i) y) :
    ∀ C ∈ (W \ D).powerset.filter (fun C => C.card ≤ d),
      ∀ y : D → Bool,
        GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U1 D hD1)
              ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              a1
              (C.preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U2 D hD2)
              ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn)
              a2
              (C.preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y := by
  classical
  intro C hC y
  have hCdiff : C ⊆ W \ D :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  have hC_W : C ⊆ W := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hCdiff hx)).1
  have hC_notD : ∀ x ∈ C, x ∉ D := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hCdiff hx)).2
  have hCprefix : C ⊆ T.image e := by
    intro x hx
    rw [hW] at hC_W
    rcases Finset.mem_union.mp (hC_W hx) with hxT | hxD
    · exact hxT
    · exact False.elim (hC_notD x hx hxD)
  obtain ⟨hCpreSub, hCpreImage, hCpreCard⟩ :=
    claim81_prefixSupport_reindex e T C hCprefix
  have hCbound : C.card ≤ d :=
    (Finset.mem_filter.mp hC).2
  have hCpreMem : C.preimage e e.injective.injOn ∈
      T.powerset.filter (fun C => C.card ≤ d) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr hCpreSub,
      by simpa [hCpreCard] using hCbound⟩
  have hEq' := hEq (C.preimage e e.injective.injOn) hCpreMem
  let C1 : claim82LocalSupport S1 d :=
    ⟨C.preimage e e.injective.injOn,
      claim82_supportLift hT1 hCpreMem⟩
  let C2 : claim82LocalSupport S2 d :=
    ⟨C.preimage e e.injective.injOn,
      claim82_supportLift hT2 hCpreMem⟩
  have h1 := hEval1 C1 y
  have h2 := hEval2 C2 y
  have h1' :
      GroupPolynomial.eval (L1 C1) (fun z i => z i) y =
        GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U1 D hD1)
            ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
              (U1.orderEmbOfFin rfl).injective.injOn)
            a1
            (C.preimage (U1.orderEmbOfFin rfl)
              (U1.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y := by
    simpa [C1, hCpreImage] using h1
  have h2' :
      GroupPolynomial.eval (L2 C2) (fun z i => z i) y =
        GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U2 D hD2)
            ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
              (U2.orderEmbOfFin rfl).injective.injOn)
            a2
            (C.preimage (U2.orderEmbOfFin rfl)
              (U2.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y := by
    simpa [C2, hCpreImage] using h2
  calc
    GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U1 D hD1)
            ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
              (U1.orderEmbOfFin rfl).injective.injOn)
            a1
            (C.preimage (U1.orderEmbOfFin rfl)
              (U1.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y =
        GroupPolynomial.eval (L1 C1) (fun z i => z i) y := h1'.symm
    _ = GroupPolynomial.eval (L2 C2) (fun z i => z i) y := by
      simpa [C1, C2] using hEq' y
    _ = GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U2 D hD2)
            ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
              (U2.orderEmbOfFin rfl).injective.injOn)
            a2
            (C.preimage (U2.orderEmbOfFin rfl)
              (U2.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y := h2'

/-- In a suffix-normalized carrier `U`, every local coordinate of `U` not retained by `W ⊇ D`
comes before the deleted suffix `D`: its index is less than `|U| - |D|`. This is the
order condition in the hypotheses of Claim 8.3. -/
lemma claim81_suffixDeletedCoordinateBound
    {n q : ℕ}
    (U W D : Finset (Fin n))
    (a b : Fin n)
    (hD : D = Finset.Icc a b)
    (hDcard : D.card = q)
    (hDU : D ⊆ U)
    (hDW : D ⊆ W)
    (hlast : ∀ x : Fin n, x ≤ b) :
    ∀ i ∈
        (W.preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn)ᶜ,
      i.val < U.card - q := by
  classical
  have hfilterSub :
      U.filter (fun x => x < a) ⊆ U \ D := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    constructor
    · exact (Finset.mem_filter.mp hx).1
    · intro hxD
      rw [hD] at hxD
      exact (not_lt_of_ge (Finset.mem_Icc.mp hxD).1)
        (Finset.mem_filter.mp hx).2
  have hcardFilter :
      (U.filter (fun x => x < a)).card ≤ U.card - q := by
    calc
      (U.filter (fun x => x < a)).card ≤ (U \ D).card :=
        Finset.card_le_card hfilterSub
      _ = U.card - q := by
        rw [Finset.card_sdiff_of_subset hDU, hDcard]
  intro i hi
  have hiNot :
      i ∉ W.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn :=
    Finset.mem_compl.mp hi
  let x : Fin n := U.orderEmbOfFin rfl i
  have hxNotD : x ∉ D := by
    intro hxD
    apply hiNot
    apply Finset.mem_preimage.mpr
    exact hDW hxD
  have hxa : x < a := by
    by_contra hxa
    have hax : a ≤ x := le_of_not_gt hxa
    have hxb : x ≤ b := hlast x
    apply hxNotD
    rw [hD]
    exact Finset.mem_Icc.mpr ⟨hax, hxb⟩
  have hfilterLtSub :
      U.filter (fun z => z < x) ⊆ U.filter (fun z => z < a) := by
    intro z hz
    apply Finset.mem_filter.mpr
    exact ⟨(Finset.mem_filter.mp hz).1,
      lt_trans (Finset.mem_filter.mp hz).2 hxa⟩
  have hxFilter :
      x ∈ U.filter (fun z => z < a) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.orderEmbOfFin_mem U rfl i, hxa⟩
  have hinsert :
      insert x (U.filter (fun z => z < x)) ⊆
        U.filter (fun z => z < a) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxFilter
    · exact hfilterLtSub hz
  have hxNotFilter : x ∉ U.filter (fun z => z < x) := by
    simp
  have hcardInsert :
      (insert x (U.filter (fun z => z < x))).card =
        (U.filter (fun z => z < x)).card + 1 :=
    Finset.card_insert_of_notMem hxNotFilter
  have hcardLt :
      (U.filter (fun z => z < x)).card = i.val := by
    simpa [x] using
      Slice.YoungBasis.card_filter_lt_orderEmbOfFin U rfl i
  have hineq := Finset.card_le_card hinsert
  rw [hcardInsert, hcardLt] at hineq
  omega

/-- The cardinality of a suffix carrier obtained by adjoining the deleted suffix to the image
of a prefix support. -/
lemma claim81_suffixUnionCard
    {n m r d : ℕ}
    (T : Finset (Fin m))
    (embed : Fin m → Fin n)
    (a b : Fin n)
    (hinj : Function.Injective embed)
    (hbelow : ∀ i : Fin m, embed i < a)
    (hTcard : T.card = r)
    (hDcard : (Finset.Icc a b : Finset (Fin n)).card = 2 * d) :
    (T.image embed ∪ Finset.Icc a b).card = r + 2 * d := by
  have hdis : Disjoint (T.image embed) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]
    intro x hxT hxD
    rcases Finset.mem_image.mp hxT with ⟨i, hi, rfl⟩
    exact (not_lt_of_ge (Finset.mem_Icc.mp hxD).1) (hbelow i)
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ hinj, hTcard, hDcard]

/-- The containment, cardinality and order conditions needed to apply Claim 8.3 to a sample
of the agreement test in the suffix normalization. -/
lemma claim81_suffixClaim83SideConditions
    {n k d : ℕ} (hdpos : 0 < d) (h2kn : 2 * k ≤ n)
    (h8d : 8 * d ≤ 2 * k)
    (q : claim82AgreementSample (n - 2 * d) (2 * k - 2 * d)
      (3 * (2 * k - 2 * d) / 4)) :
    let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
    let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
    let a : Fin n := ⟨n - 2 * d, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let D : Finset (Fin n) := Finset.Icc a b
    let T : Finset (Fin (n - 2 * d)) := q.1.1.1
    let S1 : Finset (Fin (n - 2 * d)) := q.1.2.1.1
    let S2 : Finset (Fin (n - 2 * d)) := q.1.2.2.1
    let W : Finset (Fin n) := T.image embed ∪ D
    let U1 : Finset (Fin n) := S1.image embed ∪ D
    let U2 : Finset (Fin n) := S2.image embed ∪ D
    D ⊆ U1 ∧ D ⊆ U2 ∧ W ⊆ U1 ∧ W ⊆ U2 ∧ D ⊆ W ∧
      U1.card = 2 * k ∧ U2.card = 2 * k ∧
      W.card = 3 * (2 * k - 2 * d) / 4 + 2 * d ∧
      k ≤ W.card ∧ d ≤ W.card - k ∧ d ≤ k ∧
      2 * d ≤ U1.card ∧ 2 * d ≤ U2.card ∧ 0 < W.card ∧
      (∀ i ∈ (W.preimage (U1.orderEmbOfFin rfl)
          (U1.orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < U1.card - 2 * d) ∧
      (∀ i ∈ (W.preimage (U2.orderEmbOfFin rfl)
          (U2.orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < U2.card - 2 * d) := by
  classical
  let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
  let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
  let a : Fin n := ⟨n - 2 * d, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let D : Finset (Fin n) := Finset.Icc a b
  let T : Finset (Fin (n - 2 * d)) := q.1.1.1
  let S1 : Finset (Fin (n - 2 * d)) := q.1.2.1.1
  let S2 : Finset (Fin (n - 2 * d)) := q.1.2.2.1
  let W : Finset (Fin n) := T.image embed ∪ D
  let U1 : Finset (Fin n) := S1.image embed ∪ D
  let U2 : Finset (Fin n) := S2.image embed ∪ D
  have hTcard : T.card = 3 * (2 * k - 2 * d) / 4 := by
    exact (Finset.mem_powersetCard.mp q.1.1.2).2
  have hT1 : T ⊆ S1 := (Finset.mem_filter.mp q.2).2.1
  have hT2 : T ⊆ S2 := (Finset.mem_filter.mp q.2).2.2
  have hbelow : ∀ i : Fin (n - 2 * d), embed i < a := by
    intro i
    change i.val < n - 2 * d
    exact i.isLt
  have hinj : Function.Injective embed := by
    intro i j hij
    apply Fin.ext
    simpa [embed] using congrArg Fin.val hij
  have hDcard : D.card = 2 * d := by
    rw [show D = Finset.Icc a b by rfl, Fin.card_Icc]
    dsimp [a, b]
    omega
  have hS1geo := claim81_suffixSupportReindex hdpos h2kn h8d q.1.2.1
  have hS2geo := claim81_suffixSupportReindex hdpos h2kn h8d q.1.2.2
  dsimp [hmn, embed, a, b, D] at hS1geo hS2geo
  have hU1card : U1.card = 2 * k := by
    simpa [U1, S1, D, a, b, embed, hmn] using hS1geo.1
  have hU2card : U2.card = 2 * k := by
    simpa [U2, S2, D, a, b, embed, hmn] using hS2geo.1
  have hD1 : D ⊆ U1 := by
    simp [U1, S1, D, a, b, embed]
  have hD2 : D ⊆ U2 := by
    simp [U2, S2, D, a, b, embed]
  have hWcard :
      W.card = 3 * (2 * k - 2 * d) / 4 + 2 * d := by
    simpa [W, D] using
      claim81_suffixUnionCard T embed a b hinj hbelow hTcard hDcard
  have hW1 : W ⊆ U1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxT | hxD
    · apply Finset.mem_union.mpr
      left
      rcases Finset.mem_image.mp hxT with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, hT1 hi, rfl⟩
    · exact Finset.mem_union.mpr (Or.inr hxD)
  have hW2 : W ⊆ U2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxT | hxD
    · apply Finset.mem_union.mpr
      left
      rcases Finset.mem_image.mp hxT with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, hT2 hi, rfl⟩
    · exact Finset.mem_union.mpr (Or.inr hxD)
  have hDW : D ⊆ W := Finset.subset_union_right
  have hdel1 := claim81_suffixDeletedCoordinateBound U1 W D a b
    (by rfl) hDcard hD1 hDW (fun x => by
      change x.val ≤ n - 1
      omega)
  have hdel2 := claim81_suffixDeletedCoordinateBound U2 W D a b
    (by rfl) hDcard hD2 hDW (fun x => by
      change x.val ≤ n - 1
      omega)
  have hkd : 4 * d ≤ k := by omega
  have haux : k - 2 * d ≤ 3 * (2 * k - 2 * d) / 4 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hkm : k ≤ W.card := by
    rw [hWcard]
    omega
  have hdrk : d ≤ W.card - k := by
    rw [hWcard]
    omega
  have hdk : d ≤ k := by omega
  have h2d1 : 2 * d ≤ U1.card := by rw [hU1card]; omega
  have h2d2 : 2 * d ≤ U2.card := by rw [hU2card]; omega
  have hm : 0 < W.card := by rw [hWcard]; omega
  exact ⟨hD1, hD2, hW1, hW2, hDW, hU1card, hU2card, hWcard,
    hkm, hdrk, hdk, h2d1, h2d2, hm, hdel1, hdel2⟩

/-- Majority agreement on a common prefix support gives equality of the two local polynomials
restricted to the corresponding carrier of `Fin n` (one direction of Claim 8.3). -/
lemma claim81_claim83MajorityBridge
    {m n k d ell t : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ↪ Fin n)
    (D : Finset (Fin n))
    (q : claim82AgreementSample m ell t)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (hpFamily : ∀ U, (pFamily U).HasDegreeAtMost d)
    (L : claim82LocalFamily m ell d (GroupPolynomial D G))
    (hL :
      ∀ S : claim82Carrier m ell,
        ∃ hU : S.1.image e ∪ D ∈ claim82Carrier n (2 * k),
          ∃ hkn : k ≤ (S.1.image e ∪ D).card,
            ∀ C : claim82LocalSupport S.1 d,
              (L S C).HasDegreeAtMost (d - C.1.card) ∧
              ∀ y : D → Bool,
                GroupPolynomial.eval (L S C) (fun z i => z i) y =
                  GroupPolynomial.eval
                    (ars02LocalCoeffPolynomial
                      (claim83_subsetEmbedding
                        (S.1.image e ∪ D) D
                        (Finset.subset_union_right))
                      (((S.1.image e ∪ D) \ D).preimage
                        ((S.1.image e ∪ D).orderEmbOfFin rfl)
                        ((S.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)
                      (ars02Coefficient hkn
                        (fun x => GroupPolynomial.eval
                          (pFamily ⟨S.1.image e ∪ D, hU⟩)
                          sliceCoordinate x))
                      ((C.1.image e).preimage
                        ((S.1.image e ∪ D).orderEmbOfFin rfl)
                        ((S.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn))
                    (fun z i => z i) y)
    (M : claim82Majority m d (GroupPolynomial D G))
    (hgood1 : claim82RestrictionAgreeMajority L q.1.2.1 M)
    (hgood2 : claim82RestrictionAgreeMajority L q.1.2.2 M)
    (hD1 : D ⊆ q.1.2.1.1.image e ∪ D)
    (hD2 : D ⊆ q.1.2.2.1.image e ∪ D)
    (hW1 : q.1.1.1.image e ∪ D ⊆ q.1.2.1.1.image e ∪ D)
    (hW2 : q.1.1.1.image e ∪ D ⊆ q.1.2.2.1.image e ∪ D)
    (hD_W : D ⊆ q.1.1.1.image e ∪ D)
    (hkm : k ≤ (q.1.1.1.image e ∪ D).card)
    (h2d1 : 2 * d ≤ (q.1.2.1.1.image e ∪ D).card)
    (h2d2 : 2 * d ≤ (q.1.2.2.1.image e ∪ D).card)
    (hdel1 :
      ∀ i ∈
        ((q.1.1.1.image e ∪ D).preimage
          ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl)
          ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < (q.1.2.1.1.image e ∪ D).card - 2 * d)
    (hdel2 :
      ∀ i ∈
        ((q.1.1.1.image e ∪ D).preimage
          ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl)
          ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < (q.1.2.2.1.image e ∪ D).card - 2 * d)
    (hdK : d ≤ k) (hdRk : d ≤ (q.1.1.1.image e ∪ D).card - k)
    (hm : 0 < (q.1.1.1.image e ∪ D).card) :
    ∃ hU1 : q.1.2.1.1.image e ∪ D ∈ claim82Carrier n (2 * k),
      ∃ hU2 : q.1.2.2.1.image e ∪ D ∈ claim82Carrier n (2 * k),
        (fun x : Slice (q.1.1.1.image e ∪ D).card k =>
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              ((q.1.1.1.image e ∪ D).preimage
                ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl)
                ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)
              (claim83_card_orderEmbOfFin_preimage
                (q.1.2.1.1.image e ∪ D)
                (q.1.1.1.image e ∪ D) hW1)
              (pFamily ⟨q.1.2.1.1.image e ∪ D, hU1⟩))
            sliceCoordinate x) =
        (fun x : Slice (q.1.1.1.image e ∪ D).card k =>
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              ((q.1.1.1.image e ∪ D).preimage
                ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl)
                ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)
              (claim83_card_orderEmbOfFin_preimage
                (q.1.2.2.1.image e ∪ D)
                (q.1.1.1.image e ∪ D) hW2)
              (pFamily ⟨q.1.2.2.1.image e ∪ D, hU2⟩))
            sliceCoordinate x) := by
  classical
  have hT1 : q.1.1.1 ⊆ q.1.2.1.1 :=
    (Finset.mem_filter.mp q.2).2.1
  have hT2 : q.1.1.1 ⊆ q.1.2.2.1 :=
    (Finset.mem_filter.mp q.2).2.2
  unfold claim82RestrictionAgreeMajority at hgood1 hgood2
  obtain ⟨hU1, hkn1, hLS1⟩ := hL q.1.2.1
  obtain ⟨hU2, hkn2, hLS2⟩ := hL q.1.2.2
  let U1 : Finset (Fin n) := q.1.2.1.1.image e ∪ D
  let U2 : Finset (Fin n) := q.1.2.2.1.image e ∪ D
  let W : Finset (Fin n) := q.1.1.1.image e ∪ D
  have hEval1 :
      ∀ C : claim82LocalSupport q.1.2.1.1 d, ∀ y : D → Bool,
        GroupPolynomial.eval (L q.1.2.1 C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U1 D hD1)
              ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn1
                (fun x => GroupPolynomial.eval
                  (pFamily ⟨U1, hU1⟩) sliceCoordinate x))
              ((C.1.image e).preimage
                (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y := by
    intro C y
    simpa [U1] using (hLS1 C).2 y
  have hEval2 :
      ∀ C : claim82LocalSupport q.1.2.2.1 d, ∀ y : D → Bool,
        GroupPolynomial.eval (L q.1.2.2 C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U2 D hD2)
              ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn2
                (fun x => GroupPolynomial.eval
                  (pFamily ⟨U2, hU2⟩) sliceCoordinate x))
              ((C.1.image e).preimage
                (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y := by
    intro C y
    simpa [U2] using (hLS2 C).2 y
  have hEq :
      ∀ C (hC : C ∈ q.1.1.1.powerset.filter (fun C => C.card ≤ d)),
        ∀ y : D → Bool,
          GroupPolynomial.eval
              (L q.1.2.1 ⟨C, claim82_supportLift hT1 hC⟩)
              (fun z i => z i) y =
            GroupPolynomial.eval
              (L q.1.2.2 ⟨C, claim82_supportLift hT2 hC⟩)
              (fun z i => z i) y := by
    intro C hC y
    calc
      GroupPolynomial.eval
            (L q.1.2.1 ⟨C, claim82_supportLift hT1 hC⟩)
            (fun z i => z i) y =
          GroupPolynomial.eval
            (M ⟨C, (Finset.mem_filter.mp hC).2⟩)
            (fun z i => z i) y := by
              rw [hgood1 C (claim82_supportLift hT1 hC)]
      _ = GroupPolynomial.eval
            (L q.1.2.2 ⟨C, claim82_supportLift hT2 hC⟩)
            (fun z i => z i) y := by
              rw [hgood2 C (claim82_supportLift hT2 hC)]
  have hlocal := claim81_physicalCoeffAgreement e D U1 U2 W
    q.1.2.1.1 q.1.2.2.1 q.1.1.1 hD1 hD2 hT1 hT2
    (by rfl)
    (ars02Coefficient hkn1
      (fun x => GroupPolynomial.eval
        (pFamily ⟨U1, hU1⟩) sliceCoordinate x))
    (ars02Coefficient hkn2
      (fun x => GroupPolynomial.eval
        (pFamily ⟨U2, hU2⟩) sliceCoordinate x))
    (L q.1.2.1) (L q.1.2.2) hEval1 hEval2 hEq
  have hp1 : (pFamily ⟨U1, hU1⟩).HasDegreeAtMost d :=
    hpFamily ⟨U1, hU1⟩
  have hp2 : (pFamily ⟨U2, hU2⟩).HasDegreeAtMost d :=
    hpFamily ⟨U2, hU2⟩
  have hphysical :=
    claim83_physical_restrictedPolynomial_eq_iff_localEval_eq
      U1 U2 D W hD1 hD2 hW1 hW2 hD_W hkn1 hkn2 hkm h2d1 h2d2
      hdel1 hdel2 hdK hdRk hm
      (pFamily ⟨U1, hU1⟩) (pFamily ⟨U2, hU2⟩) hp1 hp2
  refine ⟨hU1, hU2, ?_⟩
  exact hphysical.mpr hlocal

/-- The converse direction of Claim 8.3 for coefficients viewed as functions: a mismatch of
coefficient functions is witnessed by a mismatch of the restricted local polynomials. -/
lemma claim81_claim83SemanticDisagreementBridge
    {m n k d ell t : ℕ} {G : Type*} [AddCommGroup G]
    (e : Fin m ↪ Fin n)
    (D : Finset (Fin n))
    (q : claim82AgreementSample m ell t)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (hpFamily : ∀ U, (pFamily U).HasDegreeAtMost d)
    (Lraw : claim82LocalFamily m ell d (GroupPolynomial D G))
    (Lfun : claim82LocalFamily m ell d (((↥D → Bool) → G)))
    (hLfun : ∀ (S : claim82Carrier m ell) (C : claim82LocalSupport S.1 d),
      ∀ y : D → Bool,
        Lfun S C y = GroupPolynomial.eval (Lraw S C) (fun z i => z i) y)
    (hL :
      ∀ S : claim82Carrier m ell,
        ∃ hU : S.1.image e ∪ D ∈ claim82Carrier n (2 * k),
          ∃ hkn : k ≤ (S.1.image e ∪ D).card,
            ∀ C : claim82LocalSupport S.1 d,
              (Lraw S C).HasDegreeAtMost (d - C.1.card) ∧
              ∀ y : D → Bool,
                GroupPolynomial.eval (Lraw S C) (fun z i => z i) y =
                  GroupPolynomial.eval
                    (ars02LocalCoeffPolynomial
                      (claim83_subsetEmbedding
                        (S.1.image e ∪ D) D
                        (Finset.subset_union_right))
                      (((S.1.image e ∪ D) \ D).preimage
                        ((S.1.image e ∪ D).orderEmbOfFin rfl)
                        ((S.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)
                      (ars02Coefficient hkn
                        (fun x => GroupPolynomial.eval
                          (pFamily ⟨S.1.image e ∪ D, hU⟩)
                          sliceCoordinate x))
                      ((C.1.image e).preimage
                        ((S.1.image e ∪ D).orderEmbOfFin rfl)
                        ((S.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn))
                    (fun z i => z i) y)
    (hS1diff : q.1.2.1.1.image e ⊆
      (q.1.2.1.1.image e ∪ D) \ D)
    (hS2diff : q.1.2.2.1.image e ⊆
      (q.1.2.2.1.image e ∪ D) \ D)
    (hD1 : D ⊆ q.1.2.1.1.image e ∪ D)
    (hD2 : D ⊆ q.1.2.2.1.image e ∪ D)
    (hW1 : q.1.1.1.image e ∪ D ⊆ q.1.2.1.1.image e ∪ D)
    (hW2 : q.1.1.1.image e ∪ D ⊆ q.1.2.2.1.image e ∪ D)
    (hD_W : D ⊆ q.1.1.1.image e ∪ D)
    (hkm : k ≤ (q.1.1.1.image e ∪ D).card)
    (h2d1 : 2 * d ≤ (q.1.2.1.1.image e ∪ D).card)
    (h2d2 : 2 * d ≤ (q.1.2.2.1.image e ∪ D).card)
    (hdel1 :
      ∀ i ∈
        ((q.1.1.1.image e ∪ D).preimage
          ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl)
          ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < (q.1.2.1.1.image e ∪ D).card - 2 * d)
    (hdel2 :
      ∀ i ∈
        ((q.1.1.1.image e ∪ D).preimage
          ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl)
          ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)ᶜ,
        i.val < (q.1.2.2.1.image e ∪ D).card - 2 * d)
    (hdK : d ≤ k) (hdRk : d ≤ (q.1.1.1.image e ∪ D).card - k)
    (hm : 0 < (q.1.1.1.image e ∪ D).card) :
    claim82Disagreement Lfun q →
    ∃ hU1 : q.1.2.1.1.image e ∪ D ∈ claim82Carrier n (2 * k),
      ∃ hU2 : q.1.2.2.1.image e ∪ D ∈ claim82Carrier n (2 * k),
        (fun x : Slice (q.1.1.1.image e ∪ D).card k =>
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              ((q.1.1.1.image e ∪ D).preimage
                ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl)
                ((q.1.2.1.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)
              (claim83_card_orderEmbOfFin_preimage
                (q.1.2.1.1.image e ∪ D)
                (q.1.1.1.image e ∪ D) hW1)
              (pFamily ⟨q.1.2.1.1.image e ∪ D, hU1⟩))
            sliceCoordinate x) ≠
        (fun x : Slice (q.1.1.1.image e ∪ D).card k =>
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              ((q.1.1.1.image e ∪ D).preimage
                ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl)
                ((q.1.2.2.1.image e ∪ D).orderEmbOfFin rfl).injective.injOn)
              (claim83_card_orderEmbOfFin_preimage
                (q.1.2.2.1.image e ∪ D)
                (q.1.1.1.image e ∪ D) hW2)
              (pFamily ⟨q.1.2.2.1.image e ∪ D, hU2⟩))
            sliceCoordinate x) := by
  classical
  intro hdis
  have hT1 : q.1.1.1 ⊆ q.1.2.1.1 :=
    (Finset.mem_filter.mp q.2).2.1
  have hT2 : q.1.1.1 ⊆ q.1.2.2.1 :=
    (Finset.mem_filter.mp q.2).2.2
  unfold claim82Disagreement at hdis
  have hCneq : ∃ (C : Finset (Fin m)), ∃ hC : C ∈ q.1.1.1.powerset.filter
      (fun C => C.card ≤ d),
      Lfun q.1.2.1 ⟨C, claim82_supportLift hT1 hC⟩ ≠
        Lfun q.1.2.2 ⟨C, claim82_supportLift hT2 hC⟩ := by
    by_contra hnone
    apply hdis
    intro C hC
    by_contra hne
    apply hnone
    exact ⟨C, hC, hne⟩
  obtain ⟨hU1, hkn1, hLS1⟩ := hL q.1.2.1
  obtain ⟨hU2, hkn2, hLS2⟩ := hL q.1.2.2
  let U1 : Finset (Fin n) := q.1.2.1.1.image e ∪ D
  let U2 : Finset (Fin n) := q.1.2.2.1.image e ∪ D
  let W : Finset (Fin n) := q.1.1.1.image e ∪ D
  have hEval1 :
      ∀ C : claim82LocalSupport q.1.2.1.1 d, ∀ y : D → Bool,
        GroupPolynomial.eval (Lraw q.1.2.1 C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U1 D hD1)
              ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn1
                (fun x => GroupPolynomial.eval
                  (pFamily ⟨U1, hU1⟩) sliceCoordinate x))
              ((C.1.image e).preimage
                (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y := by
    intro C y
    simpa [U1] using (hLS1 C).2 y
  have hEval2 :
      ∀ C : claim82LocalSupport q.1.2.2.1 d, ∀ y : D → Bool,
        GroupPolynomial.eval (Lraw q.1.2.2 C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U2 D hD2)
              ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn2
                (fun x => GroupPolynomial.eval
                  (pFamily ⟨U2, hU2⟩) sliceCoordinate x))
              ((C.1.image e).preimage
                (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y := by
    intro C y
    simpa [U2] using (hLS2 C).2 y
  rcases hCneq with ⟨C, hC, hCneq⟩
  let C1 : claim82LocalSupport q.1.2.1.1 d :=
    ⟨C, claim82_supportLift hT1 hC⟩
  let C2 : claim82LocalSupport q.1.2.2.1 d :=
    ⟨C, claim82_supportLift hT2 hC⟩
  have hcoeffNe : ∃ y : D → Bool,
      GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U1 D hD1)
            ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
              (U1.orderEmbOfFin rfl).injective.injOn)
            (ars02Coefficient hkn1
              (fun x => GroupPolynomial.eval
                (pFamily ⟨U1, hU1⟩) sliceCoordinate x))
            ((C.image e).preimage
              (U1.orderEmbOfFin rfl)
              (U1.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y ≠
        GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U2 D hD2)
            ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
              (U2.orderEmbOfFin rfl).injective.injOn)
            (ars02Coefficient hkn2
              (fun x => GroupPolynomial.eval
                (pFamily ⟨U2, hU2⟩) sliceCoordinate x))
            ((C.image e).preimage
              (U2.orderEmbOfFin rfl)
              (U2.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i) y := by
    by_contra hnone
    apply hCneq
    funext y
    have heq :
        GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U1 D hD1)
              ((U1 \ D).preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn1
                (fun x => GroupPolynomial.eval
                  (pFamily ⟨U1, hU1⟩) sliceCoordinate x))
              ((C.image e).preimage
                (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U2 D hD2)
              ((U2 \ D).preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn2
                (fun x => GroupPolynomial.eval
                  (pFamily ⟨U2, hU2⟩) sliceCoordinate x))
              ((C.image e).preimage
                (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y := by
      by_contra hne
      exact hnone ⟨y, hne⟩
    calc
      Lfun q.1.2.1 C1 y =
          GroupPolynomial.eval (Lraw q.1.2.1 C1)
            (fun z i => z i) y := hLfun q.1.2.1 C1 y
      _ = _ := hEval1 C1 y
      _ = _ := heq
      _ = GroupPolynomial.eval (Lraw q.1.2.2 C2)
            (fun z i => z i) y := (hEval2 C2 y).symm
      _ = Lfun q.1.2.2 C2 y := (hLfun q.1.2.2 C2 y).symm
  rcases hcoeffNe with ⟨y, hy⟩
  have hCsub : C ⊆ q.1.1.1 :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  have hC_W : C.image e ⊆ W := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨i, hCsub hi, rfl⟩))
  have hCdiff1 : C.image e ⊆ U1 \ D := by
    change C.image e ⊆ (q.1.2.1.1.image e ∪ D) \ D
    intro x hx
    apply hS1diff
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, hT1 (hCsub hi), rfl⟩
  have hCdiff2 : C.image e ⊆ U2 \ D := by
    change C.image e ⊆ (q.1.2.2.1.image e ∪ D) \ D
    intro x hx
    apply hS2diff
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨i, hT2 (hCsub hi), rfl⟩
  have hphysical :=
    claim83_physical_restrictedPolynomial_ne_of_localEval_ne
      U1 U2 D W (C.image e) hD1 hD2 hW1 hW2 hD_W hC_W
      hCdiff1 hCdiff2 hkn1 hkn2 hkm h2d1 h2d2 hdel1 hdel2 hdK hdRk hm
      (pFamily ⟨U1, hU1⟩) (pFamily ⟨U2, hU2⟩)
      (hpFamily ⟨U1, hU1⟩) (hpFamily ⟨U2, hU2⟩) y hy
  exact ⟨hU1, hU2, by simpa [U1, U2, W] using hphysical⟩

/-- Theorem 8.2 (the DFH25 agreement theorem) for an arbitrary coefficient group `G`.
Theorem 8.2 is stated for a finite alphabet; the values of one fixed finite local family form
a finite set, so the theorem applies to it without a finiteness hypothesis on `G` in
Lemma 8.1. -/
lemma claim81_highDimAgreement_finiteImage
    :
    ∃ K : ℕ → ℝ,
      ∀ (m ell d : ℕ) (G : Type*) [AddCommGroup G],
        0 < m → 0 < ell → 0 < d →
        d ≤ 3 * ell / 4 → 3 * ell / 4 < ell → ell ≤ m →
        (gamma : ℝ) → 0 < gamma →
        (L : claim82LocalFamily m ell d G) →
        Probability.eventProb
            (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
              claim82Disagreement L q) ≤ gamma →
        ∃ M : claim82Majority m d G,
          claim82IsPopular L M ∧
          Probability.eventProb (fun S : claim82Carrier m ell =>
            ¬ claim82RestrictionAgreeMajority L S M) ≤ K d * gamma := by
  classical
  obtain ⟨K, hK⟩ := claim82_highDimAgreement
  refine ⟨K, ?_⟩
  intro m ell d G _inst hm hell hdpos hd htell hellm gamma hgamma L hInput
  let supportFintype :
      ∀ S : claim82Carrier m ell, Fintype (claim82LocalSupport S.1 d) :=
    fun S => Fintype.subtype
      (S.1.powerset.filter (fun C => C.card ≤ d))
      (fun C => by simp)
  let : ∀ S : claim82Carrier m ell,
      Fintype (claim82LocalSupport S.1 d) := supportFintype
  let Index :=
    Σ S : claim82Carrier m ell, claim82LocalSupport S.1 d
  let : Fintype Index := by
    dsimp [Index]
    infer_instance
  let value : Index → G := fun z => L z.1 z.2
  let Range := {a : G // a ∈ Set.range value}
  let : Finite Range :=
    Finite.of_surjective
      (fun z : Index => (⟨value z, ⟨z, rfl⟩⟩ : Range))
      (by
        intro a
        rcases a.2 with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply Subtype.ext
        exact hz)
  let : Fintype Range := Fintype.ofFinite Range
  let L' : claim82LocalFamily m ell d Range :=
    fun S C => ⟨L S C, ⟨⟨S, C⟩, rfl⟩⟩
  have hAgree :
      ∀ q : claim82AgreementSample m ell (3 * ell / 4),
        claim82RestrictionAgree L' q.1.1 q.1.2.1 q.1.2.2
          (Finset.mem_filter.mp q.2).2.1
          (Finset.mem_filter.mp q.2).2.2 ↔
        claim82RestrictionAgree L q.1.1 q.1.2.1 q.1.2.2
          (Finset.mem_filter.mp q.2).2.1
          (Finset.mem_filter.mp q.2).2.2 := by
    intro q
    unfold claim82RestrictionAgree
    constructor
    · intro h C hC
      exact congrArg Subtype.val (h C hC)
    · intro h C hC
      apply Subtype.ext
      exact h C hC
  have hInput' : Probability.eventProb
        (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
          claim82Disagreement L' q) ≤ gamma := by
    have hevent :
        (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
          claim82Disagreement L' q) =
        (fun q : claim82AgreementSample m ell (3 * ell / 4) =>
          claim82Disagreement L q) := by
      funext q
      simp only [claim82Disagreement]
      exact propext (not_congr (hAgree q))
    rw [hevent]
    exact hInput
  obtain ⟨M', hM', hbad'⟩ :=
    hK m ell d gamma Range hm hell hdpos hd htell hellm hgamma L' hInput'
  let M : claim82Majority m d G := fun A => (M' A).1
  have hcount :
      ∀ (A : {A : Finset (Fin m) // A.card ≤ d}) (vr : Range),
        claim82ValueCount L' A.1 A.2 vr =
          claim82ValueCount L A.1 A.2 (vr : G) := by
    intro A vr
    unfold claim82ValueCount
    apply congrArg Finset.card
    apply Finset.ext
    intro S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hAS, heq⟩
      exact ⟨hAS, Subtype.ext_iff.mp heq⟩
    · rintro ⟨hAS, heq⟩
      exact ⟨hAS, Subtype.ext_iff.mpr heq⟩
  have hPopular : claim82IsPopular L M := by
    intro A v
    by_cases hv : claim82ValueCount L A.1 A.2 v = 0
    · rw [hv]
      exact Nat.zero_le _
    · have hvpos : 0 < claim82ValueCount L A.1 A.2 v :=
        Nat.pos_of_ne_zero hv
      have hmem : ∃ S : claim82Carrier m ell, ∃ hAS : A.1 ⊆ S.1,
          L S ⟨A.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hAS, A.2⟩⟩ = v := by
        have hcardpos :
            0 < (Finset.univ.filter (fun S : claim82Carrier m ell =>
              ∃ hAS : A.1 ⊆ S.1,
                L S ⟨A.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr hAS, A.2⟩⟩ = v)).card := by
          simpa [claim82ValueCount] using hvpos
        rcases Finset.card_pos.mp hcardpos with ⟨S, hS⟩
        exact ⟨S, Finset.mem_filter.mp hS |>.2⟩
      rcases hmem with ⟨S, hS⟩
      let C : claim82LocalSupport S.1 d :=
        ⟨A.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hS.1, A.2⟩⟩
      let vr : Range := ⟨v, ⟨⟨S, C⟩, by
        dsimp [value, C]
        exact hS.2⟩⟩
      have hpop := hM' A vr
      simpa [M, vr, hcount] using hpop
  have hAgreeMajority :
      ∀ S : claim82Carrier m ell,
        claim82RestrictionAgreeMajority L' S M' ↔
          claim82RestrictionAgreeMajority L S M := by
    intro S
    unfold claim82RestrictionAgreeMajority
    constructor
    · intro h C hC
      exact congrArg Subtype.val (h C hC)
    · intro h C hC
      apply Subtype.ext
      exact h C hC
  have hbad :
      Probability.eventProb (fun S : claim82Carrier m ell =>
          ¬ claim82RestrictionAgreeMajority L S M) ≤ K d * gamma := by
    have hevent :
        (fun S : claim82Carrier m ell =>
          ¬ claim82RestrictionAgreeMajority L' S M') =
        (fun S : claim82Carrier m ell =>
          ¬ claim82RestrictionAgreeMajority L S M) := by
      funext S
      apply propext
      exact not_congr (hAgreeMajority S)
    rw [← hevent]
    exact hbad'
  exact ⟨M, hPopular, hbad⟩

/-- A popular value of the function-valued local family is attained by some coefficient
polynomial of the raw local family. This turns the majority output of Theorem 8.2 back into
coefficient polynomials, as in (37). -/
lemma claim81_majority_raw_representative
    {m ell d : ℕ} {α G : Type*} [AddCommGroup G]
    [DecidableEq α]
    (D : Finset α)
    (hdell : d ≤ ell) (hellm : ell ≤ m)
    (Lraw : claim82LocalFamily m ell d (GroupPolynomial D G))
    (Lfun : claim82LocalFamily m ell d (((↥D → Bool) → G)))
    (hLfun : ∀ (S : claim82Carrier m ell) (C : claim82LocalSupport S.1 d),
      ∀ y : D → Bool,
        Lfun S C y = GroupPolynomial.eval (Lraw S C) (fun z i => z i) y)
    (M : claim82Majority m d (((↥D → Bool) → G)))
    (hPopular : claim82IsPopular Lfun M)
    (A : {A : Finset (Fin m) // A.card ≤ d}) :
    ∃ (S : claim82Carrier m ell) (C : claim82LocalSupport S.1 d),
      C.1 = A.1 ∧
      ∀ y : D → Bool,
        GroupPolynomial.eval (Lraw S C) (fun z i => z i) y = M A y := by
  classical
  have hAell : A.1.card ≤ ell := A.2.trans hdell
  obtain ⟨S, hAS, hScard⟩ :=
    Finset.exists_superset_card_eq (s := A.1) hAell (by simpa using hellm)
  have hS : S ∈ claim82Carrier m ell :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
  let S' : claim82Carrier m ell := ⟨S, hS⟩
  let C : claim82LocalSupport S'.1 d :=
    ⟨A.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hAS, A.2⟩⟩
  let pS : claim82Carrier m ell → Prop := fun T =>
    ∃ hAT : A.1 ⊆ T.1,
      Lfun T ⟨A.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hAT, A.2⟩⟩ = Lfun S' C
  let dpS : DecidablePred pS := fun T => by
    dsimp [pS]
    exact @exists_prop_decidable _
      (fun hAT => Lfun T ⟨A.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hAT, A.2⟩⟩ = Lfun S' C)
      inferInstance (fun _ => Classical.propDecidable _)
  have hvpos : 0 < claim82ValueCount Lfun A.1 A.2 (Lfun S' C) := by
    unfold claim82ValueCount
    change 0 < (@Finset.filter _ pS dpS Finset.univ).card
    rw [Finset.card_pos]
    refine ⟨S', ?_⟩
    exact (@Finset.mem_filter _ pS dpS Finset.univ S').2
      ⟨Finset.mem_univ _, ⟨hAS, rfl⟩⟩
  have hMpos : 0 < claim82ValueCount Lfun A.1 A.2 (M A) :=
    lt_of_lt_of_le hvpos (hPopular A (Lfun S' C))
  unfold claim82ValueCount at hMpos
  rw [Finset.card_pos] at hMpos
  rcases hMpos with ⟨S'', hS''⟩
  let pM : claim82Carrier m ell → Prop := fun T =>
    ∃ hAT : A.1 ⊆ T.1,
      Lfun T ⟨A.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hAT, A.2⟩⟩ = M A
  let dpM : DecidablePred pM := fun T => by
    dsimp [pM]
    exact @exists_prop_decidable _
      (fun hAT => Lfun T ⟨A.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hAT, A.2⟩⟩ = M A)
      inferInstance (fun _ => Classical.propDecidable _)
  have hS''spec :=
    (@Finset.mem_filter _ pM dpM Finset.univ S'').mp hS''
  rcases hS''spec.2 with ⟨hAS'', hval⟩
  let C'' : claim82LocalSupport S''.1 d :=
    ⟨A.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hAS'', A.2⟩⟩
  refine ⟨S'', C'', rfl, ?_⟩
  intro y
  calc
    GroupPolynomial.eval (Lraw S'' C'') (fun z i => z i) y =
        Lfun S'' C'' y := (hLfun S'' C'' y).symm
    _ = M A y := congrFun hval y

/-- A popular coefficient is attained by a local coefficient, so it inherits the degree bound
`d - |A|` of the local family. -/
lemma claim81_majorityCoefficient_hasDegreeAtMost
    {m ell d : ℕ} {α G : Type*} [AddCommGroup G]
    (D : Finset α)
    (hdell : d ≤ ell) (hellm : ell ≤ m)
    (L : claim82LocalFamily m ell d (GroupPolynomial D G))
    (M : claim82Majority m d (GroupPolynomial D G))
    (hPopular : claim82IsPopular L M)
    (hdegree :
      ∀ (S : claim82Carrier m ell) (C : claim82LocalSupport S.1 d),
        (L S C).HasDegreeAtMost (d - C.1.card)) :
    ∀ A : {A : Finset (Fin m) // A.card ≤ d},
      (M A).HasDegreeAtMost (d - A.1.card) := by
  classical
  intro A
  have hAell : A.1.card ≤ ell := A.2.trans hdell
  obtain ⟨S, hAS, hScard⟩ :=
    Finset.exists_superset_card_eq (s := A.1) hAell (by simpa using hellm)
  have hS : S ∈ claim82Carrier m ell :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
  let S' : claim82Carrier m ell := ⟨S, hS⟩
  let hA' : A.1 ∈ S'.1.powerset.filter (fun C => C.card ≤ d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAS, A.2⟩
  let v : GroupPolynomial D G := L S' ⟨A.1, hA'⟩
  have hvpos : 0 < claim82ValueCount L A.1 A.2 v := by
    unfold claim82ValueCount
    rw [Finset.card_pos]
    refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨hAS, ?_⟩
    rfl
  have hMpos : 0 < claim82ValueCount L A.1 A.2 (M A) :=
    lt_of_lt_of_le hvpos (hPopular A v)
  have hMmem :
      ∃ S' : claim82Carrier m ell,
        ∃ hAS' : A.1 ⊆ S'.1,
          L S' ⟨A.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hAS', A.2⟩⟩ = M A := by
    unfold claim82ValueCount at hMpos
    rw [Finset.card_pos] at hMpos
    rcases hMpos with ⟨S', hS'⟩
    rcases (Finset.mem_filter.mp hS').2 with ⟨hAS', hval⟩
    exact ⟨S', hAS', hval⟩
  rcases hMmem with ⟨S', hAS', hval⟩
  let C : claim82LocalSupport S'.1 d :=
    ⟨A.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hAS', A.2⟩⟩
  rw [← hval]
  exact hdegree S' C

/-- A coordinate `i : Fin n` as an element of `Finset.univ`. -/
def claim81LiftFin {n : ℕ} (i : Fin n) :
    (Finset.univ : Finset (Fin n)) :=
  ⟨i, Finset.mem_univ _⟩

/-- The majority coefficient polynomial at a support `C` of `Fin n`: the majority value
`M` at the preimage of `C` under `e` when `C` lies in the image of `e` and `|C| ≤ d`, and the
zero polynomial otherwise. -/
def claim81MajorityCoefficient
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (D : Finset (Fin n))
    (e : Fin m ↪ Fin n)
    (M : claim82Majority m d (GroupPolynomial D G))
    (C : Finset (Fin n)) : GroupPolynomial D G :=
  if hCS : C ⊆ (Finset.univ : Finset (Fin m)).image e then
    if hCd : C.card ≤ d then
      M ⟨C.preimage e e.injective.injOn, by
        have hpre := claim81_prefixSupport_reindex e
          (Finset.univ : Finset (Fin m)) C hCS
        rw [hpre.2.2]
        exact hCd⟩
    else ⟨[]⟩
  else ⟨[]⟩

lemma claim81_majorityTerm_eval
    {n k : ℕ} {G : Type*} [AddCommGroup G]
    (D : Finset (Fin n)) (C : Finset (Fin n)) (u : G × Finset D)
    (x : Slice n k) :
    GroupPolynomial.monomialEval
        (fun y (i : (Finset.univ : Finset (Fin n))) =>
          sliceCoordinate y i.1)
        u.1
        (C.image claim81LiftFin ∪
          u.2.image (fun z : D => claim81LiftFin z.1)) x =
      if ∀ i ∈ C, sliceCoordinate x i = true then
        GroupPolynomial.monomialEval (fun z v => z v) u.1 u.2
          (fun v : D => sliceCoordinate x v.1)
      else 0 := by
  classical
  let B : Finset (Fin n) := u.2.image (fun z : D => z.1)
  have himage :
      C.image claim81LiftFin ∪
          u.2.image (fun z : D => claim81LiftFin z.1) =
        (C ∪ B).image claim81LiftFin := by
    rw [Finset.image_union, Finset.image_image]
    rfl
  rw [himage]
  have hcoord :
      ∀ v ∈ C ∪ B,
        sliceCoordinate x v =
          (fun y (i : (Finset.univ : Finset (Fin n))) =>
            sliceCoordinate y i.1) x (claim81LiftFin v) := by
    intro v hv
    rfl
  rw [monomialEval_image_of_coord_eq
    sliceCoordinate
    (fun y (i : (Finset.univ : Finset (Fin n))) => sliceCoordinate y i.1)
    claim81LiftFin u.1 (C ∪ B) x x hcoord]
  rw [monomialEval_sliceCoordinate]
  by_cases hC : C ⊆ x.1
  · have hCg : ∀ i ∈ C, sliceCoordinate x i = true := by
      intro i hi
      change (if i ∈ x.1 then true else false) = true
      simp [hC hi]
    by_cases hB : B ⊆ x.1
    · have hBg : ∀ i ∈ u.2, sliceCoordinate x i.1 = true := by
        intro i hi
        change (if i.1 ∈ x.1 then true else false) = true
        simp [hB (Finset.mem_image.mpr ⟨i, hi, rfl⟩)]
      have hUnion : C ∪ B ⊆ x.1 := Finset.union_subset hC hB
      have hinner :
          GroupPolynomial.monomialEval (fun z v => z v) u.1 u.2
              (fun v : D => sliceCoordinate x v.1) = u.1 := by
        unfold GroupPolynomial.monomialEval
        rw [ite_eq_left]
        exact hBg
      rw [hinner, ite_eq_left hUnion, ite_eq_left hCg]
    · have hnotBguard :
          ¬ (∀ i ∈ u.2, sliceCoordinate x i.1 = true) := by
        intro h
        apply hB
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
        have hz' := h v hv
        change (if v.1 ∈ x.1 then true else false) = true at hz'
        by_cases hvx : v.1 ∈ x.1
        · exact hvx
        · simp [hvx] at hz'
      have hinner :
          GroupPolynomial.monomialEval (fun z v => z v) u.1 u.2
              (fun v : D => sliceCoordinate x v.1) = 0 := by
        unfold GroupPolynomial.monomialEval
        rw [ite_eq_right]
        exact hnotBguard
      have hnotUnion : ¬ C ∪ B ⊆ x.1 := by
        intro h
        exact hB (Finset.subset_union_right.trans h)
      rw [hinner, ite_eq_right hnotUnion, ite_eq_left hCg]
  · have hnotOuter : ¬ (∀ i ∈ C, sliceCoordinate x i = true) := by
      intro h
      apply hC
      intro i hi
      have hi' := h i hi
      change (if i ∈ x.1 then true else false) = true at hi'
      by_cases hxi : i ∈ x.1
      · exact hxi
      · simp [hxi] at hi'
    have hnotUnion : ¬ C ∪ B ⊆ x.1 := by
      intro h
      exact hC (Finset.subset_union_left.trans h)
    rw [ite_eq_right hnotUnion, ite_eq_right hnotOuter]

/-- The global polynomial assembled from the majority coefficients:
`∑_C x_C · M_C(x_D)`, summed over the supports `C` of size at most `d` in the image of `e`,
where `M_C = claim81MajorityCoefficient D e M C` is a polynomial in the `D` coordinates. -/
def claim81MajorityPolynomial
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (D : Finset (Fin n))
    (e : Fin m ↪ Fin n)
    (M : claim82Majority m d (GroupPolynomial D G)) :
    GroupPolynomial (Finset.univ : Finset (Fin n)) G :=
  let S := (Finset.univ : Finset (Fin m)).image e
  let A := S.powerset.filter (fun C => C.card ≤ d)
  ⟨A.toList.flatMap (fun C =>
    (claim81MajorityCoefficient D e M C).terms.map (fun t =>
      (t.1, C.image claim81LiftFin ∪
        t.2.image (fun z : D => claim81LiftFin z.1))))⟩

lemma claim81_majorityPolynomial_hasDegreeAtMost
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (D : Finset (Fin n))
    (e : Fin m ↪ Fin n)
    (M : claim82Majority m d (GroupPolynomial D G))
    (hdisjoint :
      Disjoint ((Finset.univ : Finset (Fin m)).image e) D)
    (hMdegree :
      ∀ A : {A : Finset (Fin m) // A.card ≤ d},
        (M A).HasDegreeAtMost (d - A.1.card)) :
    (claim81MajorityPolynomial D e M).HasDegreeAtMost d := by
  classical
  let S : Finset (Fin n) :=
    (Finset.univ : Finset (Fin m)).image e
  let A : Finset (Finset (Fin n)) :=
    S.powerset.filter (fun C => C.card ≤ d)
  have hlift : Function.Injective (claim81LiftFin : Fin n →
      (Finset.univ : Finset (Fin n))) := by
    intro i j hij
    simpa [claim81LiftFin] using congrArg Subtype.val hij
  intro t ht
  unfold claim81MajorityPolynomial at ht
  dsimp at ht
  rcases List.mem_flatMap.mp ht with ⟨C, hC, hterm⟩
  rcases List.mem_map.mp hterm with ⟨u, hu, rfl⟩
  have hCmem : C ∈ A := by
    simpa [A] using hC
  have hCS : C ⊆ S :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hCmem).1
  have hCd : C.card ≤ d := Finset.mem_filter.mp hCmem |>.2
  have hpre := claim81_prefixSupport_reindex e
    (Finset.univ : Finset (Fin m)) C hCS
  let Apre : {A : Finset (Fin m) // A.card ≤ d} :=
    ⟨C.preimage e e.injective.injOn, by
      rw [hpre.2.2]
      exact hCd⟩
  have hcoeff :
      claim81MajorityCoefficient D e M C = M Apre := by
    simp [claim81MajorityCoefficient, S, Apre, hCS, hCd]
  rw [hcoeff] at hu
  have huDegree : u.2.card ≤ d - C.card := by
    simpa [Apre, hpre.2.2] using hMdegree Apre u hu
  have hdisjointLift :
      Disjoint (C.image claim81LiftFin)
        (u.2.image (fun z : D => claim81LiftFin z.1)) := by
    rw [Finset.disjoint_left]
    intro i hiC hiB
    rcases Finset.mem_image.mp hiC with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hiB with ⟨z, hz, hEq⟩
    have hjz : j = z.1 := by
      simpa [claim81LiftFin] using (congrArg Subtype.val hEq).symm
    have hjD : j ∈ D := by
      rw [hjz]
      exact z.2
    exact Finset.disjoint_left.mp hdisjoint (hCS hj) hjD
  change (C.image claim81LiftFin ∪
      u.2.image (fun z : D => claim81LiftFin z.1)).card ≤ d
  calc
    (C.image claim81LiftFin ∪
        u.2.image (fun z : D => claim81LiftFin z.1)).card =
        (C.image claim81LiftFin).card +
          (u.2.image (fun z : D => claim81LiftFin z.1)).card :=
      Finset.card_union_of_disjoint hdisjointLift
    _ = C.card + u.2.card := by
      rw [Finset.card_image_of_injective C hlift]
      have hliftD : Function.Injective (fun z : D => claim81LiftFin z.1) := by
        intro z z' hzz'
        apply Subtype.ext
        simpa [claim81LiftFin] using congrArg Subtype.val hzz'
      rw [Finset.card_image_of_injective u.2 hliftD]
    _ ≤ C.card + (d - C.card) := Nat.add_le_add_left huDegree _
    _ ≤ d := by omega

lemma claim81_majorityPolynomial_eval
    {m n d k : ℕ} {G : Type*} [AddCommGroup G]
    (D : Finset (Fin n))
    (e : Fin m ↪ Fin n)
    (M : claim82Majority m d (GroupPolynomial D G))
    (x : Slice n k) :
    GroupPolynomial.eval (claim81MajorityPolynomial D e M)
        (fun y (i : (Finset.univ : Finset (Fin n))) =>
          sliceCoordinate y i.1) x =
      claim85_nestedEval D
        (((Finset.univ : Finset (Fin m)).image e).powerset.filter
          (fun C => C.card ≤ d))
        (claim81MajorityCoefficient D e M)
        (fun i => sliceCoordinate x i) := by
  classical
  unfold claim81MajorityPolynomial
  unfold GroupPolynomial.eval claim85_nestedEval
  dsimp
  have hsum_toList :
      ∀ (s : Finset (Finset (Fin n))) (f : Finset (Fin n) → G),
        (s.toList.map f).sum = ∑ a ∈ s, f a := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hperm := (Finset.toList_insert ha).map f
        calc
          ((insert a s).toList.map f).sum =
              ((a :: s.toList).map f).sum := hperm.sum_eq
          _ = f a + (s.toList.map f).sum := by simp
          _ = f a + ∑ z ∈ s, f z := by rw [ih]
          _ = ∑ z ∈ insert a s, f z := (Finset.sum_insert ha).symm
  have hflatmap :
      ∀ (l : List (Finset (Fin n))) (f : Finset (Fin n) → List G),
        (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
    intro xs fn
    induction xs with
    | nil => rfl
    | cons a xs ih =>
        simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
        rw [ih]
  rw [List.map_flatMap, hflatmap]
  simp only [List.map_map]
  rw [hsum_toList]
  apply Finset.sum_congr rfl
  intro C hC
  by_cases hCg : ∀ i ∈ C, sliceCoordinate x i = true
  · rw [ite_eq_left hCg]
    apply congrArg (fun z : List G => z.sum)
    apply List.map_congr_left
    intro u hu
    simpa only [Function.comp_apply, ite_eq_left hCg] using
      claim81_majorityTerm_eval D C u x
  · rw [ite_eq_right hCg]
    apply List.sum_eq_zero
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    simpa only [Function.comp_apply, ite_eq_right hCg] using
      claim81_majorityTerm_eval D C u x

/-- In the suffix normalization, the carriers of the prefix coordinates correspond to the
carriers of `Fin n` containing the fixed slack set. This reindexes both the average of the
local distances and the sampled restrictions. -/
lemma claim81_suffixCarrierAvg_reindex
    {n k d : ℕ}
    (hdpos : 0 < d) (h2kn : 2 * k ≤ n)
    (h8d : 8 * d ≤ 2 * k)
    (H : Finset (Fin n) → ℝ) :
    let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
    let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
    let a : Fin n := ⟨n - 2 * d, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    let D : Finset (Fin n) := Finset.Icc a b
    Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
      H (S.1.image embed ∪ D)) =
      Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} => H V.1) := by
  classical
  dsimp
  let hmn : n - 2 * d ≤ n := Nat.sub_le _ _
  let embed : Fin (n - 2 * d) → Fin n := Fin.castLE hmn
  let a : Fin n := ⟨n - 2 * d, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let D : Finset (Fin n) := Finset.Icc a b
  have hinj : Function.Injective embed := by
    intro i j hij
    apply Fin.ext
    simpa [embed] using congrArg Fin.val hij
  have hbelow : ∀ i : Fin (n - 2 * d), embed i < a := by
    intro i
    apply Fin.lt_def.mpr
    change i.val < n - 2 * d
    exact i.isLt
  have hDcard : D.card = 2 * d := by
    rw [Fin.card_Icc]
    dsimp [a, b]
    omega
  have hsource_card : ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
      S.1.card = 2 * k - 2 * d := by
    intro S
    exact (Finset.mem_powersetCard.mp S.2).2
  have hto_card :
      ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
        (S.1.image embed ∪ D).card = 2 * k := by
    intro S
    have hcard := claim81_suffixUnionCard S.1 embed a b hinj hbelow
      (hsource_card S) hDcard
    exact hcard.trans (by omega)
  let Source := claim82Carrier (n - 2 * d) (2 * k - 2 * d)
  let Target := {V : claim82Carrier n (2 * k) // D ⊆ V.1}
  let toFun : Source → Target := fun S =>
    ⟨⟨S.1.image embed ∪ D, by
      rw [claim82Carrier]
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hto_card S⟩⟩,
      Finset.subset_union_right⟩
  have hprefix :
      ∀ C : Finset (Fin n), (∀ x ∈ C, x ∉ D) →
        C ⊆ (Finset.univ : Finset (Fin (n - 2 * d))).image embed := by
    intro C hCD x hx
    have hxD : x ∉ D := hCD x hx
    have hxlt : x < a := by
      by_contra hxa
      have hax : a ≤ x := le_of_not_gt hxa
      have hxb : x ≤ b := by
        change x.val ≤ n - 1
        omega
      exact hxD (Finset.mem_Icc.mpr ⟨hax, hxb⟩)
    apply Finset.mem_image.mpr
    refine ⟨⟨x.val, ?_⟩, Finset.mem_univ _, ?_⟩
    · exact Fin.lt_def.mp hxlt
    · apply Fin.ext
      rfl
  let hfrom : ∀ V : Target, Source := by
    intro V
    let C : Finset (Fin n) := (V.1 : Finset (Fin n)) \ D
    have hC : C ⊆ (Finset.univ : Finset (Fin (n - 2 * d))).image embed := by
      intro x hx
      exact (hprefix C (fun y hy => (Finset.mem_sdiff.mp hy).2)) hx
    have hpre := claim81_prefixSupport_reindex
      ⟨embed, hinj⟩ (Finset.univ : Finset (Fin (n - 2 * d))) C hC
    refine ⟨C.preimage embed hinj.injOn, ?_⟩
    change C.preimage embed hinj.injOn ∈
      claim82Carrier (n - 2 * d) (2 * k - 2 * d)
    apply Finset.mem_powersetCard.mpr
    constructor
    · exact Finset.subset_univ _
    · have hcardC : C.card = 2 * k - 2 * d := by
        rw [Finset.card_sdiff_of_subset V.2,
          (Finset.mem_powersetCard.mp V.1.2).2, hDcard]
      exact hpre.2.2.trans hcardC
  have hleft : Function.LeftInverse hfrom toFun := by
    intro S
    apply Subtype.ext
    dsimp [hfrom, toFun]
    have hsdiff : (S.1.image embed ∪ D) \ D = S.1.image embed := by
      apply Finset.Subset.antisymm
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxunion, hxD⟩
        rcases Finset.mem_union.mp hxunion with hxS | hxD'
        · exact hxS
        · exact (hxD hxD').elim
      · intro x hxS
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_union.mpr (Or.inl hxS), by
          intro hxD
          rcases Finset.mem_image.mp hxS with ⟨i, hi, rfl⟩
          exact (not_lt_of_ge (Finset.mem_Icc.mp hxD).1) (hbelow i)⟩
    rw [hsdiff]
    apply Finset.ext
    intro i
    constructor
    · intro hi
      have hi' := Finset.mem_preimage.mp hi
      rcases Finset.mem_image.mp hi' with ⟨j, hj, hji⟩
      exact hinj hji ▸ hj
    · intro hi
      apply Finset.mem_preimage.mpr
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hright : Function.RightInverse hfrom toFun := by
    intro V
    apply Subtype.ext
    dsimp [toFun]
    apply Subtype.ext
    let C : Finset (Fin n) := (V.1 : Finset (Fin n)) \ D
    have hC := hprefix C (fun y hy => (Finset.mem_sdiff.mp hy).2)
    have hpre := claim81_prefixSupport_reindex
      ⟨embed, hinj⟩ (Finset.univ : Finset (Fin (n - 2 * d))) C hC
    change (hfrom V).1.image embed ∪ D = (V.1 : Finset (Fin n))
    rw [show (hfrom V).1 = C.preimage embed hinj.injOn by rfl]
    have himage : (C.preimage embed hinj.injOn).image embed = C := by
      simpa using hpre.2.1
    rw [himage]
    exact Finset.sdiff_union_of_subset V.2
  let e : Source ≃ Target :=
    Equiv.ofBijective toFun ⟨hleft.injective, hright.surjective⟩
  have havg := Probability.avg_equiv e (fun V : Target => H V.1)
  calc
    Probability.avg (fun S : Source => H (S.1.image embed ∪ D)) =
        Probability.avg (fun S : Source => H (e S).1) := by
      apply Probability.avg_eq_of_const
      intro S
      rfl
    _ = Probability.avg (fun V : Target => H V.1) := havg
    _ = Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
        H V.1) := by rfl

/-- Averaging a function of the first two components `(T, S₁)` of a sample of the agreement
test equals averaging over `S₁` and then over the `t`-subsets `T ⊆ S₁`; the second carrier
`S₂` is averaged out. This isolates the first marginal of equation (36). -/
lemma claim81_agreementSample_firstProjection_avg_reindex
    {m ell t : ℕ} (htell : t ≤ ell) (hellm : ell ≤ m)
    (H : claim82Carrier m t → claim82Carrier m ell → ℝ) :
    Probability.avg (fun q : claim82AgreementSample m ell t =>
      H q.1.1 q.1.2.1) =
      Probability.avg (fun S : claim82Carrier m ell =>
        Probability.avg (fun T : {T : claim82Carrier m t // T.1 ⊆ S.1} =>
          H T.1 S)) := by
  classical
  have hExtS : ∀ T : claim82Carrier m t,
      Fintype.card {S : claim82Carrier m ell // T.1 ⊆ S.1} =
        Nat.choose (m - t) (ell - t) := by
    intro T
    have hTcard : T.1.card = t :=
      (Finset.mem_powersetCard.mp T.2).2
    simpa [hTcard] using
      (claim82_carrierContaining_subtype_card (ell := ell) T.1 (by omega))
  have hExtT : ∀ S : claim82Carrier m ell,
      Fintype.card {T : claim82Carrier m t // T.1 ⊆ S.1} =
        Nat.choose ell t := by
    intro S
    let raw : Finset (Finset (Fin m)) := S.1.powersetCard t
    let : Fintype raw := Fintype.subtype raw (fun X => by simp)
    let e : {T : claim82Carrier m t // T.1 ⊆ S.1} ≃ raw :=
      { toFun := fun T => ⟨T.1.1, by
          rw [Finset.mem_powersetCard]
          exact ⟨T.2, (Finset.mem_powersetCard.mp T.1.2).2⟩⟩
        invFun := fun T => ⟨⟨T.1, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp T.2).2⟩⟩,
          (Finset.mem_powersetCard.mp T.2).1⟩
        left_inv := by intro T; rfl
        right_inv := by intro T; rfl }
    rw [Fintype.card_congr e, Fintype.card_coe,
      Finset.card_powersetCard]
    rw [(Finset.mem_powersetCard.mp S.2).2]
  have hSpos : 0 < Nat.choose (m - t) (ell - t) := by
    apply Nat.choose_pos
    omega
  have hTpos : 0 < Nat.choose ell t := by
    apply Nat.choose_pos
    omega
  have hCarrierT : Nonempty (claim82Carrier m t) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m t) := hCarrierT
  have hCarrierEll : Nonempty (claim82Carrier m ell) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    simp [claim82Carrier]
    exact Nat.choose_pos (by omega)
  let : Nonempty (claim82Carrier m ell) := hCarrierEll
  let : ∀ T : claim82Carrier m t,
      Nonempty {S : claim82Carrier m ell // T.1 ⊆ S.1} := fun T =>
    Fintype.card_pos_iff.mp (by rw [hExtS T]; exact hSpos)
  let : ∀ S : claim82Carrier m ell,
      Nonempty {T : claim82Carrier m t // T.1 ⊆ S.1} := fun S =>
    Fintype.card_pos_iff.mp (by rw [hExtT S]; exact hTpos)
  let e :
      (Σ T : claim82Carrier m t,
        {S : claim82Carrier m ell // T.1 ⊆ S.1}) ≃
      (Σ S : claim82Carrier m ell,
        {T : claim82Carrier m t // T.1 ⊆ S.1}) :=
    { toFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      invFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  have hnest := claim82_agreementSample_avg_eq_nested htell hellm
    (fun q : claim82AgreementSample m ell t => H q.1.1 q.1.2.1)
  have hcollapse :
      Probability.avg (fun T : claim82Carrier m t =>
        Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
          Probability.avg (fun V : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
            H T U.1))) =
      Probability.avg (fun T : claim82Carrier m t =>
        Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
          H T U.1)) := by
    apply Probability.avg_eq_of_const
    intro T
    apply Probability.avg_eq_of_const
    intro U
    exact Probability.avg_const (H T U.1)
  have hSigma1 :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (α := claim82Carrier m t)
      (β := fun T : claim82Carrier m t =>
        {S : claim82Carrier m ell // T.1 ⊆ S.1})
      (Nat.choose (m - t) (ell - t)) hExtS hSpos
      (fun T S => H T S.1)
  have hSigma2 :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq
      (α := claim82Carrier m ell)
      (β := fun S : claim82Carrier m ell =>
        {T : claim82Carrier m t // T.1 ⊆ S.1})
      (Nat.choose ell t) hExtT hTpos
      (fun S T => H T.1 S)
  have heq := Probability.avg_equiv e
    (fun z :
      Σ S : claim82Carrier m ell,
        {T : claim82Carrier m t // T.1 ⊆ S.1} =>
      H z.2.1 z.1)
  calc
    Probability.avg (fun q : claim82AgreementSample m ell t =>
        H q.1.1 q.1.2.1) =
        Probability.avg (fun T : claim82Carrier m t =>
          Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
            Probability.avg (fun V : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
              H T U.1))) := hnest
    _ = Probability.avg (fun T : claim82Carrier m t =>
          Probability.avg (fun U : {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
            H T U.1)) := hcollapse
    _ = Probability.avg (fun z :
        Σ T : claim82Carrier m t,
          {S : claim82Carrier m ell // T.1 ⊆ S.1} =>
        H z.1 z.2.1) := hSigma1.symm
    _ = Probability.avg (fun z :
        Σ S : claim82Carrier m ell,
          {T : claim82Carrier m t // T.1 ⊆ S.1} =>
        H z.2.1 z.1) := by
          simpa [e] using heq
    _ = Probability.avg (fun S : claim82Carrier m ell =>
          Probability.avg (fun T : {T : claim82Carrier m t // T.1 ⊆ S.1} =>
            H T.1 S)) := hSigma2

/-- For a closest polynomial `p`, the probability that `f` differs from `p` equals the
normalized slice distance `claim81SliceDegreeDistance f`. -/
lemma claim81_closestPolynomial_eventProb_eq_distance
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G) (p : GroupPolynomial (Fin n) G)
    (hmin : claim81SliceMismatchCount f p =
      (claim81SliceDistanceCounts d f).min'
        (claim81SliceDistanceCounts_nonempty f)) :
    Probability.eventProb (fun x : Slice n k =>
      f x ≠ GroupPolynomial.eval p sliceCoordinate x) =
      claim81SliceDegreeDistance (d := d) f := by
  unfold claim81SliceDegreeDistance
  dsimp
  rw [Probability.eventProb_eq_filter_card_div]
  have hcard (i : Fintype (Slice n k)) :
      (@Finset.filter (Slice n k)
          (fun x => f x ≠ GroupPolynomial.eval p sliceCoordinate x)
          (Classical.decPred _)
          (@Finset.univ (Slice n k) i)).card =
        claim81SliceMismatchCount f p := by
    unfold claim81SliceMismatchCount
    apply congrArg Finset.card
    ext x
    simp
  have hcardR :
      ((@Finset.filter (Slice n k)
          (fun x => f x ≠ GroupPolynomial.eval p sliceCoordinate x)
          (Classical.decPred _)
          (@Finset.univ (Slice n k) _)).card : ℝ) =
        (claim81SliceMismatchCount f p : ℝ) := by
    exact_mod_cast hcard _
  calc
    _ = (claim81SliceMismatchCount f p : ℝ) /
          (Fintype.card (Slice n k) : ℝ) := by
      exact congrArg (fun x : ℝ =>
        x / (Fintype.card (Slice n k) : ℝ)) hcardR
    _ = ((claim81SliceDistanceCounts d f).min'
          (claim81SliceDistanceCounts_nonempty f) : ℝ) /
          (Fintype.card (Slice n k) : ℝ) := by
      exact congrArg (fun q : ℕ => (q : ℝ) /
        (Fintype.card (Slice n k) : ℝ)) hmin

/-- The `k`-subsets of a carrier `R` of size `m`, as a subset of `Fin n`, correspond to the
points of the coordinate slice `Slice m k` through the ordered enumeration of `R`. Claim 8.4
compares its two-stage distribution with a coordinate slice through this map. -/
noncomputable def claim81_carrierSliceEquiv
    {n m k : ℕ} (R : Finset (Fin n)) (hR : R.card = m) :
    Slice m k ≃ R.powersetCard k :=
  { toFun := fun x =>
      ⟨(carrierLiftSlice R hR x).1, by
        apply Finset.mem_powersetCard.mpr
        constructor
        · exact carrierLiftSlice_subset R hR x
        · change (x.1.image (R.orderEmbOfFin hR)).card = k
          rw [Finset.card_image_of_injective _
            (R.orderEmbOfFin hR).injective]
          exact x.2⟩
    invFun := fun X =>
      ⟨X.1.preimage (R.orderEmbOfFin hR)
          (R.orderEmbOfFin hR).injective.injOn, by
        have hsub : X.1 ⊆ R := (Finset.mem_powersetCard.mp X.2).1
        have himage :
            (X.1.preimage (R.orderEmbOfFin hR)
              (R.orderEmbOfFin hR).injective.injOn).image
                (R.orderEmbOfFin hR) = X.1 := by
          apply Finset.ext
          intro v
          constructor
          · intro hv
            rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
            exact Finset.mem_preimage.mp hi
          · intro hv
            let i : Fin m :=
              (R.orderIsoOfFin hR).symm ⟨v, hsub hv⟩
            have hiEq : (R.orderEmbOfFin hR) i = v := by
              exact congrArg Subtype.val
                ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hsub hv⟩)
            apply Finset.mem_image.mpr
            refine ⟨i, Finset.mem_preimage.mpr ?_, hiEq⟩
            rw [hiEq]
            exact hv
        have hcard :
            (X.1.preimage (R.orderEmbOfFin hR)
              (R.orderEmbOfFin hR).injective.injOn).card = X.1.card := by
          calc
            _ = ((X.1.preimage (R.orderEmbOfFin hR)
              (R.orderEmbOfFin hR).injective.injOn).image
                (R.orderEmbOfFin hR)).card :=
              (Finset.card_image_of_injective _
                (R.orderEmbOfFin hR).injective).symm
            _ = X.1.card := congrArg Finset.card himage
        exact hcard.trans (Finset.mem_powersetCard.mp X.2).2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      apply Finset.ext
      intro i
      simp [carrierLiftSlice]
    right_inv := by
      intro X
      apply Subtype.ext
      change (X.1.preimage (R.orderEmbOfFin hR)
        (R.orderEmbOfFin hR).injective.injOn).image
          (R.orderEmbOfFin hR) = X.1
      apply Finset.ext
      intro v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact Finset.mem_preimage.mp hi
      · intro hv
        have hsub : v ∈ R := (Finset.mem_powersetCard.mp X.2).1 hv
        let i : Fin m :=
          (R.orderIsoOfFin hR).symm ⟨v, hsub⟩
        have hiEq : (R.orderEmbOfFin hR) i = v := by
          exact congrArg Subtype.val
            ((R.orderIsoOfFin hR).apply_symm_apply ⟨v, hsub⟩)
        apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_preimage.mpr ?_, hiEq⟩
        rw [hiEq]
        exact hv }

/-- The `t`-carriers contained in a prefix carrier `S` correspond to the `t`-subsets of its
image under `e`. This reindexing precedes the fixed-carrier bound of Claim 8.4. -/
noncomputable def claim81_containedCarrierEquiv
    {m n ell t : ℕ} (e : Fin m ↪ Fin n)
    (S : claim82Carrier m ell) :
    {T : claim82Carrier m t // T.1 ⊆ S.1} ≃
      (S.1.image e).powersetCard t :=
  { toFun := fun T =>
      ⟨T.1.1.image e, by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_image.mpr ⟨i, T.2 hi, rfl⟩
        · rw [Finset.card_image_of_injective _ e.injective]
          exact (Finset.mem_powersetCard.mp T.1.2).2⟩
    invFun := fun X =>
      let hC : X.1 ⊆ S.1.image e :=
        (Finset.mem_powersetCard.mp X.2).1
      let hpre := claim81_prefixSupport_reindex e S.1 X.1 hC
      ⟨⟨X.1.preimage e e.injective.injOn, by
          apply Finset.mem_powersetCard.mpr
          exact ⟨Finset.subset_univ _, hpre.2.2.trans
            (Finset.mem_powersetCard.mp X.2).2⟩⟩,
        hpre.1⟩
    left_inv := by
      intro T
      apply Subtype.ext
      apply Subtype.ext
      apply Finset.ext
      intro i
      simp
    right_inv := by
      intro X
      apply Subtype.ext
      change (X.1.preimage e e.injective.injOn).image e = X.1
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_preimage.mp hi
      · intro hx
        have hsub : x ∈ S.1.image e :=
          (Finset.mem_powersetCard.mp X.2).1 hx
        rcases Finset.mem_image.mp hsub with ⟨i, hi, hix⟩
        apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_preimage.mpr ?_, hix⟩
        rw [hix]
        exact hx }

/-- Lifting through a carrier `W ⊆ U` and then through `U` is the same as lifting through `W`
directly. This transports evaluations in the first marginal of equation (36). -/
lemma claim81_carrierLiftSlice_nested
    {N k : ℕ}
    (U W : Finset (Fin N)) (hW : W ⊆ U)
    (hR :
      (W.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn).card = W.card)
    (x : Slice W.card k) :
    carrierLiftSlice U rfl
        (carrierLiftSlice
          (W.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn)
          hR x) =
      carrierLiftSlice W rfl x := by
  classical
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
  have hcomp :
      (eU ∘ (R.orderEmbOfFin hR' : Fin W.card → Fin U.card)) =
        (W.orderEmbOfFin rfl : Fin W.card → Fin N) := by
    funext i
    exact congrArg (fun f : Fin W.card ↪o Fin N => f i) horder
  apply Subtype.ext
  change (x.1.image (R.orderEmbOfFin hR')).image eU =
    x.1.image (W.orderEmbOfFin rfl)
  rw [Finset.image_image, hcomp]

/-- A polynomial restricted to a carrier `W ⊆ U` evaluates on a point of the local slice of `W`
as the original polynomial on the corresponding point of the slice of `U`. -/
lemma claim81_carrierRestrictPolynomial_eval_eq_physical
    {N k : ℕ} {G : Type*} [AddCommGroup G]
    (U W : Finset (Fin N)) (hW : W ⊆ U) (hm : 0 < W.card)
    (hR :
      (W.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn).card = W.card)
    (p : GroupPolynomial (Fin U.card) G) (x : Slice W.card k) :
    GroupPolynomial.eval
        (carrierRestrictPolynomial
          (W.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn)
          hR p) sliceCoordinate x =
      GroupPolynomial.eval p sliceCoordinate
        ((claim81_carrierSliceEquiv U rfl).symm
          ⟨(carrierLiftSlice W rfl x).1, by
            apply Finset.mem_powersetCard.mpr
            exact ⟨(carrierLiftSlice_subset W rfl x).trans hW,
              (carrierLiftSlice W rfl x).2⟩⟩) := by
  have hWsub : (carrierLiftSlice W rfl x).1 ⊆ U :=
    (carrierLiftSlice_subset W rfl x).trans hW
  let XU : U.powersetCard k :=
    ⟨(carrierLiftSlice W rfl x).1, by
      apply Finset.mem_powersetCard.mpr
      exact ⟨hWsub, (carrierLiftSlice W rfl x).2⟩⟩
  have hlift := claim81_carrierLiftSlice_nested U W hW hR x
  have hphys :
      (claim81_carrierSliceEquiv U rfl)
          (carrierLiftSlice
            (W.preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn)
            hR x) = XU := by
    apply Subtype.ext
    change (carrierLiftSlice U rfl
      (carrierLiftSlice
        (W.preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn)
        hR x)).1 =
      (carrierLiftSlice W rfl x).1
    exact congrArg Subtype.val hlift
  have hcoord :
      (claim81_carrierSliceEquiv U rfl).symm XU =
        carrierLiftSlice
          (W.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn)
          hR x := by
    apply (claim81_carrierSliceEquiv U rfl).injective
    calc
      (claim81_carrierSliceEquiv U rfl)
          ((claim81_carrierSliceEquiv U rfl).symm XU) = XU :=
        (claim81_carrierSliceEquiv U rfl).apply_symm_apply XU
      _ = (claim81_carrierSliceEquiv U rfl)
          (carrierLiftSlice
            (W.preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn)
            hR x) := hphys.symm
  have heval := carrierRestrictPolynomial_eval_eq
    (W.preimage (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn) hR hm p x
  rw [heval, hcoord]

/-- Claim 8.4 with the inner sample in coordinates: averaging the probability of `bad` over
`t`-subsets `S ⊆ U \ D` and points of the slice of `S ∪ D` gives at most `9 ^ d` times the
probability of `bad` on the `k`-subsets of `U`. Only the inner `k`-slice of each fiber is
reindexed through its ordered enumeration. -/
lemma claim81_coordinateTwoStage_eventProb_le
    {n t k d : ℕ}
    (U D : Finset (Fin n)) (hDU : D ⊆ U)
    (hU : U.card = 2 * k) (hD : D.card = 2 * d)
    (hdk : 4 * d ≤ k)
    (houter : t ≤ (U \ D).card)
    (hinner : k ≤ t + D.card)
    (bad : Finset (Fin n) → Prop) :
    Probability.avg (fun S : (U \ D).powersetCard t =>
      Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
        bad ((claim81_carrierSliceEquiv (S.1 ∪ D) rfl) x))) ≤
      (9 : ℝ) ^ d *
        Probability.eventProb (fun X : U.powersetCard k => bad X.1) := by
  classical
  let outer := (U \ D).powersetCard t
  let inner : outer → Type := fun S => Slice (S.1 ∪ D).card k
  let coordSigma := Σ S : outer, inner S
  let physSigma := Σ S : outer, (S.1 ∪ D).powersetCard k
  have houterpos : 0 < Fintype.card outer := by
    dsimp [outer]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    exact Nat.choose_pos houter
  let : Nonempty outer := Fintype.card_pos_iff.mp houterpos
  have hcard : ∀ S : outer,
      Fintype.card (inner S) = (t + D.card).choose k := by
    intro S
    dsimp [inner]
    rw [slice_card_eq_choose]
    have hS := (Finset.mem_powersetCard.mp S.2).2
    have hSD : Disjoint S.1 D := by
      rw [Finset.disjoint_left]
      intro x hxS hxD
      exact (Finset.mem_sdiff.mp
        ((Finset.mem_powersetCard.mp S.2).1 hxS)).2 hxD
    rw [Finset.card_union_of_disjoint hSD, hS]
  have hcardpos : 0 < (t + D.card).choose k := Nat.choose_pos hinner
  let esigma : coordSigma ≃ physSigma :=
    { toFun := fun z => ⟨z.1,
        (claim81_carrierSliceEquiv (z.1.1 ∪ D) rfl) z.2⟩
      invFun := fun z => ⟨z.1,
        (claim81_carrierSliceEquiv (z.1.1 ∪ D) rfl).symm z.2⟩
      left_inv := by
        intro z
        cases z with
        | mk S x =>
          simp
      right_inv := by
        intro z
        cases z with
        | mk S x =>
          simp }
  have hsource :
      Probability.eventProb
          (fun z : coordSigma =>
            bad ((claim81_carrierSliceEquiv (z.1.1 ∪ D) rfl) z.2)) =
        Probability.avg (fun S : outer =>
          Probability.eventProb (fun x : inner S =>
            bad ((claim81_carrierSliceEquiv (S.1 ∪ D) rfl) x))) := by
    change Probability.avg
        (fun z : coordSigma =>
          if bad ((claim81_carrierSliceEquiv (z.1.1 ∪ D) rfl) z.2)
          then (1 : ℝ) else 0) =
      Probability.avg (fun S : outer =>
        Probability.avg (fun x : inner S =>
          if bad ((claim81_carrierSliceEquiv (S.1 ∪ D) rfl) x)
          then (1 : ℝ) else 0))
    exact Probability.avg_sigma_eq_avg_avg_of_card_eq
      ((t + D.card).choose k) hcard hcardpos
      (fun S x =>
        if bad ((claim81_carrierSliceEquiv (S.1 ∪ D) rfl) x)
        then (1 : ℝ) else 0)
  have htransport :
      Probability.eventProb
          (fun z : coordSigma =>
            bad ((claim81_carrierSliceEquiv (z.1.1 ∪ D) rfl) z.2)) =
        Probability.eventProb
          (fun z : physSigma => bad z.2.1) := by
    apply Probability.eventProb_equiv esigma
    intro z
    rfl
  have h84 :=
    claim84_two_stage_eventProb_le U D t k d hDU hU hD hdk
      houter hinner bad
  rw [← hsource, htransport]
  exact h84

/-- Claim 8.4 for the disagreement event of `f` with a polynomial `p` on the slice of `U`:
the average disagreement of `f` with the restrictions of `p` to the carriers `S ∪ D` is at most
`9 ^ d` times the disagreement of `f` with `p` on `U`. -/
lemma claim81_twoStage_restricted_eventProb_le
    {n t k d : ℕ} {G : Type*} [AddCommGroup G]
    (U D : Finset (Fin n)) (hDU : D ⊆ U)
    (hU : U.card = 2 * k) (hD : D.card = 2 * d)
    (hkp : 0 < k) (hdk : 4 * d ≤ k)
    (houter : t ≤ (U \ D).card)
    (hinner : k ≤ t + D.card)
    (f : Slice n k → G) (p : GroupPolynomial (Fin U.card) G) :
    Probability.avg (fun S : (U \ D).powersetCard t =>
      Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
        f (carrierLiftSlice (S.1 ∪ D) rfl x) ≠
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              ((S.1 ∪ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (claim83_card_orderEmbOfFin_preimage U (S.1 ∪ D)
                (Finset.union_subset
                  ((Finset.mem_powersetCard.mp S.2).1.trans
                    Finset.sdiff_subset)
                  hDU))
            p) sliceCoordinate x)) ≤
      (9 : ℝ) ^ d *
        Probability.eventProb (fun x : Slice U.card k =>
          f (carrierLiftSlice U rfl x) ≠
            GroupPolynomial.eval p sliceCoordinate x) := by
  classical
  let bad : Finset (Fin n) → Prop := fun X =>
    ∃ hXU : X ⊆ U, ∃ hXk : X.card = k,
      f ⟨X, hXk⟩ ≠
        GroupPolynomial.eval p sliceCoordinate
          ((claim81_carrierSliceEquiv U rfl).symm
            ⟨X, Finset.mem_powersetCard.mpr ⟨hXU, hXk⟩⟩)
  have hinner_eq :
      ∀ S : (U \ D).powersetCard t,
        Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
          f (carrierLiftSlice (S.1 ∪ D) rfl x) ≠
            GroupPolynomial.eval
              (carrierRestrictPolynomial
                ((S.1 ∪ D).preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn)
                (claim83_card_orderEmbOfFin_preimage U (S.1 ∪ D)
                  (Finset.union_subset
                    ((Finset.mem_powersetCard.mp S.2).1.trans
                      Finset.sdiff_subset)
                    hDU))
              p) sliceCoordinate x) =
        Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
          bad ((claim81_carrierSliceEquiv (S.1 ∪ D) rfl) x)) := by
    intro S
    have hSsub : S.1 ⊆ U \ D :=
      (Finset.mem_powersetCard.mp S.2).1
    have hSDU : S.1 ∪ D ⊆ U :=
      Finset.union_subset (hSsub.trans Finset.sdiff_subset) hDU
    have hdis : Disjoint S.1 D := by
      rw [Finset.disjoint_left]
      intro z hzS hzD
      exact (Finset.mem_sdiff.mp (hSsub hzS)).2 hzD
    have hScard : S.1.card = t :=
      (Finset.mem_powersetCard.mp S.2).2
    have hWcard : (S.1 ∪ D).card = t + D.card := by
      rw [Finset.card_union_of_disjoint hdis, hScard]
    have hWpos : 0 < (S.1 ∪ D).card := by
      rw [hWcard]
      omega
    have hR :
        ((S.1 ∪ D).preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn).card =
            (S.1 ∪ D).card :=
      claim83_card_orderEmbOfFin_preimage U (S.1 ∪ D) hSDU
    apply Probability.eventProb_equiv (Equiv.refl _)
    intro x
    have hWsub : (carrierLiftSlice (S.1 ∪ D) rfl x).1 ⊆ U :=
      (carrierLiftSlice_subset (S.1 ∪ D) rfl x).trans hSDU
    have hXcard : (carrierLiftSlice (S.1 ∪ D) rfl x).1.card = k :=
      (carrierLiftSlice (S.1 ∪ D) rfl x).2
    let XU : U.powersetCard k :=
      ⟨(carrierLiftSlice (S.1 ∪ D) rfl x).1, by
        apply Finset.mem_powersetCard.mpr
        exact ⟨hWsub, hXcard⟩⟩
    have heval := claim81_carrierRestrictPolynomial_eval_eq_physical
      U (S.1 ∪ D) hSDU hWpos hR p x
    unfold bad
    change
      (f (carrierLiftSlice (S.1 ∪ D) rfl x) ≠
        GroupPolynomial.eval
          (carrierRestrictPolynomial
            ((S.1 ∪ D).preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn)
            hR p) sliceCoordinate x) ↔
        ∃ hXU : (carrierLiftSlice (S.1 ∪ D) rfl x).1 ⊆ U,
          ∃ hXk : (carrierLiftSlice (S.1 ∪ D) rfl x).1.card = k,
            f ⟨(carrierLiftSlice (S.1 ∪ D) rfl x).1, hXk⟩ ≠
              GroupPolynomial.eval p sliceCoordinate
                ((claim81_carrierSliceEquiv U rfl).symm
                  ⟨(carrierLiftSlice (S.1 ∪ D) rfl x).1,
                    Finset.mem_powersetCard.mpr ⟨hXU, hXk⟩⟩)
    constructor
    · intro hlocal
      refine ⟨hWsub, hXcard, ?_⟩
      have hslice :
          (⟨(carrierLiftSlice (S.1 ∪ D) rfl x).1,
            hXcard⟩ : Slice n k) =
            carrierLiftSlice (S.1 ∪ D) rfl x := by
        apply Subtype.ext
        rfl
      have hXeq :
          (⟨(carrierLiftSlice (S.1 ∪ D) rfl x).1,
            Finset.mem_powersetCard.mpr ⟨hWsub, hXcard⟩⟩ :
              U.powersetCard k) = XU := by
        apply Subtype.ext
        rfl
      rw [hslice, hXeq, ← heval]
      exact hlocal
    · rintro ⟨hXU', hXk', hbad⟩
      have hslice :
          (⟨(carrierLiftSlice (S.1 ∪ D) rfl x).1,
            hXk'⟩ : Slice n k) =
            carrierLiftSlice (S.1 ∪ D) rfl x := by
        apply Subtype.ext
        rfl
      have hXeq :
          (⟨(carrierLiftSlice (S.1 ∪ D) rfl x).1,
            Finset.mem_powersetCard.mpr ⟨hXU', hXk'⟩⟩ :
              U.powersetCard k) = XU := by
        apply Subtype.ext
        rfl
      rw [hslice, hXeq, ← heval] at hbad
      exact hbad
  have hsource :
      Probability.avg (fun S : (U \ D).powersetCard t =>
        Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
          f (carrierLiftSlice (S.1 ∪ D) rfl x) ≠
            GroupPolynomial.eval
              (carrierRestrictPolynomial
                ((S.1 ∪ D).preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn)
                (claim83_card_orderEmbOfFin_preimage U (S.1 ∪ D)
                  (Finset.union_subset
                    ((Finset.mem_powersetCard.mp S.2).1.trans
                      Finset.sdiff_subset)
                    hDU))
              p) sliceCoordinate x)) =
        Probability.avg (fun S : (U \ D).powersetCard t =>
          Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
            bad ((claim81_carrierSliceEquiv (S.1 ∪ D) rfl) x))) := by
    apply congrArg Probability.avg
    funext S
    exact hinner_eq S
  have h84 := claim81_coordinateTwoStage_eventProb_le U D hDU hU hD
    hdk houter hinner bad
  have hfull :
      Probability.eventProb (fun X : U.powersetCard k => bad X.1) =
        Probability.eventProb (fun x : Slice U.card k =>
          f (carrierLiftSlice U rfl x) ≠
            GroupPolynomial.eval p sliceCoordinate x) := by
    apply Probability.eventProb_equiv (claim81_carrierSliceEquiv U rfl).symm
    intro X
    unfold bad
    have hXsub : X.1 ⊆ U :=
      (Finset.mem_powersetCard.mp X.2).1
    have hXcard : X.1.card = k :=
      (Finset.mem_powersetCard.mp X.2).2
    have hslice :
        (⟨X.1, hXcard⟩ : Slice n k) =
          carrierLiftSlice U rfl
            ((claim81_carrierSliceEquiv U rfl).symm X) := by
      apply Subtype.ext
      exact (congrArg Subtype.val
        ((claim81_carrierSliceEquiv U rfl).apply_symm_apply X)).symm
    constructor
    · rintro ⟨hXU, hXk, hne⟩
      have hXeq :
          (⟨X.1, Finset.mem_powersetCard.mpr ⟨hXU, hXk⟩⟩ :
            U.powersetCard k) = X := by
        apply Subtype.ext
        rfl
      rw [hslice, hXeq] at hne
      exact hne
    · intro hne
      refine ⟨hXsub, hXcard, ?_⟩
      have hXeq :
          (⟨X.1, Finset.mem_powersetCard.mpr ⟨hXsub, hXcard⟩⟩ :
            U.powersetCard k) = X := by
        apply Subtype.ext
        rfl
      rw [hslice, hXeq]
      exact hne
  calc
    Probability.avg (fun S : (U \ D).powersetCard t =>
        Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
          f (carrierLiftSlice (S.1 ∪ D) rfl x) ≠
            GroupPolynomial.eval
              (carrierRestrictPolynomial
                ((S.1 ∪ D).preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn)
                (claim83_card_orderEmbOfFin_preimage U (S.1 ∪ D)
                  (Finset.union_subset
                    ((Finset.mem_powersetCard.mp S.2).1.trans
                      Finset.sdiff_subset)
                    hDU))
              p) sliceCoordinate x)) =
        Probability.avg (fun S : (U \ D).powersetCard t =>
          Probability.eventProb (fun x : Slice (S.1 ∪ D).card k =>
            bad ((claim81_carrierSliceEquiv (S.1 ∪ D) rfl) x))) := hsource
    _ ≤ (9 : ℝ) ^ d *
        Probability.eventProb (fun X : U.powersetCard k => bad X.1) := h84
    _ = (9 : ℝ) ^ d *
        Probability.eventProb (fun x : Slice U.card k =>
          f (carrierLiftSlice U rfl x) ≠
            GroupPolynomial.eval p sliceCoordinate x) := by rw [hfull]

/-- The embedding of the prefix coordinates `Fin (n - 2d)` into `Fin n` used in the
fixed-slack normalization. -/
noncomputable def claim81_suffixEmbedding
    {n d : ℕ} : Fin (n - 2 * d) → Fin n :=
  Fin.castLE (Nat.sub_le _ _)

/-- The deleted carrier: the suffix `{n - 2d, …, n - 1}` of `Fin n`, which plays the role of
the slack set `D` after normalization. -/
noncomputable def claim81_suffixDeletedCarrier
    {n d : ℕ} (hnpos : 0 < n) (hdpos : 0 < d) : Finset (Fin n) :=
  Finset.Icc ⟨n - 2 * d, by omega⟩ ⟨n - 1, by omega⟩

/-- The carrier of `Fin n` of size `2k` determined by a `(2k - 2d)`-carrier `S` of the prefix
coordinates: the image of `S` together with the deleted suffix. -/
noncomputable def claim81_suffixPhysicalCarrier
    {n k d : ℕ} (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (S : claim82Carrier (n - 2 * d) (2 * k - 2 * d)) :
    claim82Carrier n (2 * k) := by
  let e := claim81_suffixEmbedding (n := n) (d := d)
  let D := claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos
  have hgeom := claim81_suffixSupportReindex hdpos h2kn h8d S
  dsimp [claim81_suffixEmbedding, claim81_suffixDeletedCarrier] at hgeom
  refine ⟨S.1.image e ∪ D, ?_⟩
  rw [claim82Carrier]
  apply Finset.mem_powersetCard.mpr
  exact ⟨Finset.subset_univ _, by
    simpa [e, D, claim81_suffixEmbedding, claim81_suffixDeletedCarrier] using hgeom.1⟩

/-- The disagreement probability in equation (36) after suffix normalization: for `T ⊆ S`,
the probability that `f` differs, on the slice of `W = T ∪ D`, from the restriction to `W` of
the chosen polynomial on the carrier `S ∪ D`. The containment `W ⊆ S ∪ D` is constructed
explicitly because the restricted polynomial is re-enumerated inside the larger carrier. -/
noncomputable def claim81_suffixRestrictedEventProb
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (f : Slice n k → G)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (T : claim82Carrier (n - 2 * d)
      (3 * (2 * k - 2 * d) / 4))
    (S : claim82Carrier (n - 2 * d) (2 * k - 2 * d))
    (hTS : T.1 ⊆ S.1) :
    ℝ := by
  let e := claim81_suffixEmbedding (n := n) (d := d)
  let D := claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos
  let U := (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S).1
  let W := T.1.image e ∪ D
  have hWsub : W ⊆ U := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzT | hzD
    · apply Finset.mem_union.mpr
      left
      rcases Finset.mem_image.mp hzT with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, hTS hi, rfl⟩
    · exact Finset.mem_union.mpr (Or.inr hzD)
  let hR := claim83_card_orderEmbOfFin_preimage U W hWsub
  exact Probability.eventProb (fun x : Slice W.card k =>
    f (carrierLiftSlice W rfl x) ≠
      GroupPolynomial.eval
        (carrierRestrictPolynomial
          (W.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn)
          hR
          (pFamily (claim81_suffixPhysicalCarrier
            hnpos hdpos h2kn h8d S)))
        sliceCoordinate x)

/-- The first marginal of equation (36): the average over samples `(T, S₁, S₂)` of the
agreement test of `claim81_suffixRestrictedEventProb` at `(T, S₁)` is at most `9 ^ d` times
the average local distance over the carriers containing the slack set. -/
lemma claim81_firstPhysicalPolynomialMarginal_le
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (f : Slice n k → G)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (hminFamily : ∀ U,
      claim81SliceMismatchCount (claim81RestrictedFunction f U) (pFamily U) =
        (claim81SliceDistanceCounts d
          (claim81RestrictedFunction f U)).min'
          (claim81SliceDistanceCounts_nonempty
            (claim81RestrictedFunction f U))) :
    Probability.avg
        (fun q : claim82AgreementSample (n - 2 * d)
            (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
          claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
            q.1.1 q.1.2.1
            ((Finset.mem_filter.mp q.2).2.1)) ≤
      (9 : ℝ) ^ d *
        Probability.avg
          (fun V : {V : claim82Carrier n (2 * k) //
              claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f V.1)) := by
  classical
  have hkpos : 0 < k := by omega
  have hdk : 4 * d ≤ k := by omega
  have htell : 3 * (2 * k - 2 * d) / 4 ≤ 2 * k - 2 * d := by
    omega
  have hellm : 2 * k - 2 * d ≤ n - 2 * d := by omega
  let H : claim82Carrier (n - 2 * d)
      (3 * (2 * k - 2 * d) / 4) →
      claim82Carrier (n - 2 * d) (2 * k - 2 * d) → ℝ :=
    fun T S => if hTS : T.1 ⊆ S.1 then
      claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
        T S hTS
    else 0
  have hsource :
      Probability.avg
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
              q.1.1 q.1.2.1
              ((Finset.mem_filter.mp q.2).2.1)) =
        Probability.avg
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            H q.1.1 q.1.2.1) := by
    apply congrArg Probability.avg
    funext q
    dsimp [H]
    rw [dite_eq_left ((Finset.mem_filter.mp q.2).2.1)]
  have hproj := claim81_agreementSample_firstProjection_avg_reindex
    (m := n - 2 * d) (ell := 2 * k - 2 * d)
    (t := 3 * (2 * k - 2 * d) / 4) htell hellm H
  have hSbound :
      ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
        Probability.avg (fun T : {T : claim82Carrier (n - 2 * d)
            (3 * (2 * k - 2 * d) / 4) // T.1 ⊆ S.1} =>
          H T.1 S) ≤
        (9 : ℝ) ^ d *
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f
              (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S)) := by
    intro S
    let e := claim81_suffixEmbedding (n := n) (d := d)
    let D := claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos
    let Ucarrier := claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S
    let U := Ucarrier.1
    have hUeq : U = S.1.image e ∪ D := by
      rfl
    have hUcard : U.card = 2 * k := by
      exact (Finset.mem_powersetCard.mp Ucarrier.2).2
    have hDsub : D ⊆ U := by
      rw [hUeq]
      exact Finset.subset_union_right
    have hDcard : D.card = 2 * d := by
      let a : Fin n := ⟨n - 2 * d, by omega⟩
      let b : Fin n := ⟨n - 1, by omega⟩
      have hD : D = Finset.Icc a b := by
        rfl
      rw [hD, Fin.card_Icc]
      dsimp [a, b]
      omega
    have hinj : Function.Injective e := by
      intro i j hij
      apply Fin.ext
      have hij' : (e i).val = (e j).val := congrArg Fin.val hij
      change i.val = j.val at hij'
      exact hij'
    have hSphyscard : (S.1.image e).card = 2 * k - 2 * d := by
      rw [Finset.card_image_of_injective _ hinj]
      exact (Finset.mem_powersetCard.mp S.2).2
    have hbelow : ∀ i : Fin (n - 2 * d),
        e i < (⟨n - 2 * d, by omega⟩ : Fin n) := by
      intro i
      change i.val < n - 2 * d
      exact i.isLt
    have hdis : Disjoint (S.1.image e) D := by
      rw [Finset.disjoint_left]
      intro z hzS hzD
      rcases Finset.mem_image.mp hzS with ⟨i, hi, rfl⟩
      exact (not_lt_of_ge (Finset.mem_Icc.mp hzD).1) (hbelow i)
    have hdiff : U \ D = S.1.image e := by
      rw [hUeq]
      apply Finset.Subset.antisymm
      · intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzU, hzD⟩
        rcases Finset.mem_union.mp hzU with hzS | hzD'
        · exact hzS
        · exact (hzD hzD').elim
      · intro z hzS
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_union.mpr (Or.inl hzS),
          Finset.disjoint_left.mp hdis hzS⟩
    have houter : 3 * (2 * k - 2 * d) / 4 ≤ (U \ D).card := by
      rw [hdiff, Finset.card_image_of_injective _ hinj]
      rw [(Finset.mem_powersetCard.mp S.2).2]
      exact htell
    have hinner : k ≤ 3 * (2 * k - 2 * d) / 4 + D.card := by
      rw [hDcard]
      omega
    have h84 := claim81_twoStage_restricted_eventProb_le
      U D hDsub hUcard hDcard hkpos hdk houter hinner f
        (pFamily Ucarrier)
    let ee : Fin (n - 2 * d) ↪ Fin n := ⟨e, hinj⟩
    let F : (S.1.image e).powersetCard
        (3 * (2 * k - 2 * d) / 4) → ℝ := fun X =>
      Probability.eventProb (fun x : Slice (X.1 ∪ D).card k =>
        f (carrierLiftSlice (X.1 ∪ D) rfl x) ≠
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              ((X.1 ∪ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (claim83_card_orderEmbOfFin_preimage U (X.1 ∪ D)
                (Finset.union_subset
                  ((Finset.mem_powersetCard.mp X.2).1.trans
                    (by rw [hUeq]; exact Finset.subset_union_left))
                  hDsub))
              (pFamily Ucarrier))
          sliceCoordinate x)
    have htransport :
        Probability.avg (fun T : {T : claim82Carrier (n - 2 * d)
            (3 * (2 * k - 2 * d) / 4) // T.1 ⊆ S.1} =>
          H T.1 S) = Probability.avg F := by
      have hpoint : ∀ T : {T : claim82Carrier (n - 2 * d)
            (3 * (2 * k - 2 * d) / 4) // T.1 ⊆ S.1},
          H T.1 S = F ((claim81_containedCarrierEquiv ee S) T) := by
        intro T
        dsimp [H]
        rw [dite_eq_left T.2]
        rfl
      rw [show (fun T : {T : claim82Carrier (n - 2 * d)
              (3 * (2 * k - 2 * d) / 4) // T.1 ⊆ S.1} => H T.1 S) =
          (fun T => F ((claim81_containedCarrierEquiv ee S) T)) by
            funext T
            exact hpoint T]
      exact Probability.avg_equiv (claim81_containedCarrierEquiv ee S) F
    have h84F : Probability.avg F ≤
        (9 : ℝ) ^ d *
          Probability.eventProb (fun x : Slice U.card k =>
            f (carrierLiftSlice U rfl x) ≠
              GroupPolynomial.eval (pFamily Ucarrier) sliceCoordinate x) := by
      let E : Finset (Fin n) → ℝ := fun X =>
        if hX : X ⊆ U \ D then
          Probability.eventProb (fun x : Slice (X ∪ D).card k =>
            f (carrierLiftSlice (X ∪ D) rfl x) ≠
              GroupPolynomial.eval
                (carrierRestrictPolynomial
                  ((X ∪ D).preimage (U.orderEmbOfFin rfl)
                    (U.orderEmbOfFin rfl).injective.injOn)
                  (claim83_card_orderEmbOfFin_preimage U (X ∪ D)
                    (Finset.union_subset
                      (hX.trans (Finset.sdiff_subset : U \ D ⊆ U))
                      hDsub))
                (pFamily Ucarrier))
              sliceCoordinate x)
        else 0
      have hE84 :
          Probability.avg (fun X : (U \ D).powersetCard
              (3 * (2 * k - 2 * d) / 4) => E X.1) =
            Probability.avg (fun X : (U \ D).powersetCard
              (3 * (2 * k - 2 * d) / 4) =>
                Probability.eventProb (fun x : Slice (X.1 ∪ D).card k =>
                  f (carrierLiftSlice (X.1 ∪ D) rfl x) ≠
                    GroupPolynomial.eval
                      (carrierRestrictPolynomial
                        ((X.1 ∪ D).preimage (U.orderEmbOfFin rfl)
                          (U.orderEmbOfFin rfl).injective.injOn)
                        (claim83_card_orderEmbOfFin_preimage U (X.1 ∪ D)
                          (Finset.union_subset
                            ((Finset.mem_powersetCard.mp X.2).1.trans
                              (Finset.sdiff_subset : U \ D ⊆ U))
                            hDsub))
                      (pFamily Ucarrier))
                    sliceCoordinate x)) := by
        apply congrArg Probability.avg
        funext X
        dsimp [E]
        rw [dite_eq_left ((Finset.mem_powersetCard.mp X.2).1)]
      have hEF :
          Probability.avg F =
            Probability.avg (fun X : (S.1.image e).powersetCard
              (3 * (2 * k - 2 * d) / 4) => E X.1) := by
        apply congrArg Probability.avg
        funext X
        dsimp [F, E]
        have hX : X.1 ⊆ U \ D := by
          rw [hdiff]
          exact (Finset.mem_powersetCard.mp X.2).1
        rw [dite_eq_left hX]
      have hcarrierAvg :
          ∀ (A B : Finset (Fin n)) (hAB : A = B)
            (g : Finset (Fin n) → ℝ),
            Probability.avg (fun X : A.powersetCard
                (3 * (2 * k - 2 * d) / 4) => g X.1) =
              Probability.avg (fun X : B.powersetCard
                (3 * (2 * k - 2 * d) / 4) => g X.1) := by
        intro A B hAB g
        cases hAB
        rfl
      calc
        Probability.avg F =
            Probability.avg (fun X : (S.1.image e).powersetCard
              (3 * (2 * k - 2 * d) / 4) => E X.1) := hEF
        _ = Probability.avg (fun X : (U \ D).powersetCard
              (3 * (2 * k - 2 * d) / 4) => E X.1) := by
          exact (hcarrierAvg (U \ D) (S.1.image e) hdiff E).symm
        _ ≤ (9 : ℝ) ^ d *
            Probability.eventProb (fun x : Slice U.card k =>
              f (carrierLiftSlice U rfl x) ≠
                GroupPolynomial.eval (pFamily Ucarrier) sliceCoordinate x) := by
          rw [hE84]
          exact h84
    have hfull := claim81_closestPolynomial_eventProb_eq_distance
      (claim81RestrictedFunction f Ucarrier) (pFamily Ucarrier)
      (hminFamily Ucarrier)
    have hfull' :
        Probability.eventProb (fun x : Slice U.card k =>
          f (carrierLiftSlice U rfl x) ≠
            GroupPolynomial.eval (pFamily Ucarrier) sliceCoordinate x) =
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f Ucarrier) := by
      simpa [claim81RestrictedFunction] using hfull
    calc
      Probability.avg (fun T : {T : claim82Carrier (n - 2 * d)
          (3 * (2 * k - 2 * d) / 4) // T.1 ⊆ S.1} => H T.1 S) =
          Probability.avg F := htransport
      _ ≤ (9 : ℝ) ^ d *
          Probability.eventProb (fun x : Slice U.card k =>
            f (carrierLiftSlice U rfl x) ≠
              GroupPolynomial.eval (pFamily Ucarrier) sliceCoordinate x) := h84F
      _ = (9 : ℝ) ^ d *
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f Ucarrier) := by rw [hfull']
  have havg := Probability.avg_le_avg hSbound
  let Hdist : Finset (Fin n) → ℝ := fun V =>
    if hV : V ∈ claim82Carrier n (2 * k) then
      claim81SliceDegreeDistance (d := d)
        (claim81RestrictedFunction f ⟨V, hV⟩)
    else 0
  have hreindex := claim81_suffixCarrierAvg_reindex hdpos h2kn h8d Hdist
  dsimp at hreindex
  have hdist : ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
      Hdist (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S).1 =
        claim81SliceDegreeDistance (d := d)
          (claim81RestrictedFunction f
            (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S)) := by
    intro S
    dsimp [Hdist]
    simp [(claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S).2]
  have htarget :
      Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
          claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
        Hdist V.1) =
        Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
            claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f V.1)) := by
    apply congrArg Probability.avg
    funext V
    dsimp [Hdist]
    simp [V.1.2]
  calc
    Probability.avg
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
              q.1.1 q.1.2.1
              ((Finset.mem_filter.mp q.2).2.1)) =
        Probability.avg (fun q : claim82AgreementSample (n - 2 * d)
            (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) => H q.1.1 q.1.2.1) := hsource
    _ = Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
          Probability.avg (fun T : {T : claim82Carrier (n - 2 * d)
              (3 * (2 * k - 2 * d) / 4) // T.1 ⊆ S.1} => H T.1 S)) := hproj
    _ ≤ Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
          (9 : ℝ) ^ d *
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f
                (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))) := havg
    _ = (9 : ℝ) ^ d *
        Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f
              (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))) := by
      rw [Probability.avg_mul_left]
    _ = (9 : ℝ) ^ d *
        Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
            claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f V.1)) := by
      calc
        (9 : ℝ) ^ d *
              Probability.avg (fun S : claim82Carrier (n - 2 * d)
                  (2 * k - 2 * d) =>
                claim81SliceDegreeDistance (d := d)
                  (claim81RestrictedFunction f
                    (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))) =
            (9 : ℝ) ^ d *
              Probability.avg (fun S : claim82Carrier (n - 2 * d)
                  (2 * k - 2 * d) =>
                Hdist (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S).1) := by
          apply congrArg (fun z : ℝ => (9 : ℝ) ^ d * z)
          apply congrArg Probability.avg
          funext S
          exact (hdist S).symm
        _ = (9 : ℝ) ^ d *
              Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
                  claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
                  claim81SliceDegreeDistance (d := d)
                  (claim81RestrictedFunction f V.1)) := by
          rw [← htarget]
          have hz :
              Probability.avg (fun S : claim82Carrier (n - 2 * d)
                  (2 * k - 2 * d) =>
                Hdist (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S).1) =
                Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
                  claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
                  Hdist V.1) := by
            convert hreindex using 1
            · apply congrArg Probability.avg
              funext S
              simp [claim81_suffixPhysicalCarrier, claim81_suffixEmbedding,
                claim81_suffixDeletedCarrier]
            · rfl
          exact congrArg (fun z : ℝ => (9 : ℝ) ^ d * z) hz

/-- The second marginal of equation (36), obtained from the first by swapping the two
independent carriers `S₁` and `S₂` of the agreement sample. -/
lemma claim81_secondPhysicalPolynomialMarginal_le
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (f : Slice n k → G)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (hminFamily : ∀ U,
      claim81SliceMismatchCount (claim81RestrictedFunction f U) (pFamily U) =
        (claim81SliceDistanceCounts d
          (claim81RestrictedFunction f U)).min'
          (claim81SliceDistanceCounts_nonempty
            (claim81RestrictedFunction f U))) :
    Probability.avg
        (fun q : claim82AgreementSample (n - 2 * d)
            (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
          claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
            q.1.1 q.1.2.2
            ((Finset.mem_filter.mp q.2).2.2)) ≤
      (9 : ℝ) ^ d *
        Probability.avg
          (fun V : {V : claim82Carrier n (2 * k) //
              claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f V.1)) := by
  classical
  let swap : claim82AgreementSample (n - 2 * d)
      (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) ≃
      claim82AgreementSample (n - 2 * d)
        (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) :=
    { toFun := fun q =>
        ⟨(q.1.1, q.1.2.2, q.1.2.1), by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp q.2).2.2,
            (Finset.mem_filter.mp q.2).2.1⟩⟩
      invFun := fun q =>
        ⟨(q.1.1, q.1.2.2, q.1.2.1), by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp q.2).2.2,
            (Finset.mem_filter.mp q.2).2.1⟩⟩
      left_inv := by intro q; rfl
      right_inv := by intro q; rfl }
  have hswap :
      Probability.avg
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
              q.1.1 q.1.2.2
              ((Finset.mem_filter.mp q.2).2.2)) =
        Probability.avg
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
              q.1.1 q.1.2.1
              ((Finset.mem_filter.mp q.2).2.1)) := by
    have h := Probability.avg_equiv swap
      (fun q : claim82AgreementSample (n - 2 * d)
          (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
        claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
          q.1.1 q.1.2.1
          ((Finset.mem_filter.mp q.2).2.1))
    simpa [swap] using h
  have hfirst := claim81_firstPhysicalPolynomialMarginal_le
    hnpos hdpos h2kn h8d f pFamily hminFamily
  calc
    Probability.avg
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
              q.1.1 q.1.2.2
              ((Finset.mem_filter.mp q.2).2.2)) =
        Probability.avg
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
              q.1.1 q.1.2.1
              ((Finset.mem_filter.mp q.2).2.1)) := hswap
    _ ≤ (9 : ℝ) ^ d *
        Probability.avg
          (fun V : {V : claim82Carrier n (2 * k) //
              claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f V.1)) := hfirst

/-- The disagreement event in equation (36): at a point of the slice of `W = T ∪ D`, the
restrictions to `W` of the chosen polynomials on `S₁ ∪ D` and on `S₂ ∪ D` differ. -/
noncomputable def claim81_suffixPhysicalDisagreementEvent
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (T : claim82Carrier (n - 2 * d)
      (3 * (2 * k - 2 * d) / 4))
    (S1 S2 : claim82Carrier (n - 2 * d) (2 * k - 2 * d))
    (hT1 : T.1 ⊆ S1.1) (hT2 : T.1 ⊆ S2.1) :
    Slice ((T.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
      claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos).card) k → Prop := by
  let e := claim81_suffixEmbedding (n := n) (d := d)
  let D := claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos
  let U1 : Finset (Fin n) := S1.1.image e ∪ D
  let U2 : Finset (Fin n) := S2.1.image e ∪ D
  let W := T.1.image e ∪ D
  have hU1 : U1 ∈ claim82Carrier n (2 * k) := by
    simpa [U1, e, D, claim81_suffixPhysicalCarrier,
      claim81_suffixEmbedding, claim81_suffixDeletedCarrier] using
      (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S1).2
  have hU2 : U2 ∈ claim82Carrier n (2 * k) := by
    simpa [U2, e, D, claim81_suffixPhysicalCarrier,
      claim81_suffixEmbedding, claim81_suffixDeletedCarrier] using
      (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S2).2
  have hW1 : W ⊆ U1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzT | hzD
    · apply Finset.mem_union.mpr
      left
      rcases Finset.mem_image.mp hzT with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, hT1 hi, rfl⟩
    · exact Finset.mem_union.mpr (Or.inr hzD)
  have hW2 : W ⊆ U2 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzT | hzD
    · apply Finset.mem_union.mpr
      left
      rcases Finset.mem_image.mp hzT with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, hT2 hi, rfl⟩
    · exact Finset.mem_union.mpr (Or.inr hzD)
  let hR1 := claim83_card_orderEmbOfFin_preimage U1 W hW1
  let hR2 := claim83_card_orderEmbOfFin_preimage U2 W hW2
  exact fun x : Slice W.card k =>
    GroupPolynomial.eval
        (carrierRestrictPolynomial
          (W.preimage (U1.orderEmbOfFin rfl)
            (U1.orderEmbOfFin rfl).injective.injOn)
          hR1 (pFamily ⟨U1, hU1⟩))
        sliceCoordinate x ≠
      GroupPolynomial.eval
        (carrierRestrictPolynomial
          (W.preimage (U2.orderEmbOfFin rfl)
            (U2.orderEmbOfFin rfl).injective.injOn)
          hR2 (pFamily ⟨U2, hU2⟩))
        sliceCoordinate x

/-- The probability of `claim81_suffixPhysicalDisagreementEvent` on the slice of `T ∪ D`. -/
noncomputable def claim81_suffixPhysicalDisagreementEventProb
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (T : claim82Carrier (n - 2 * d)
      (3 * (2 * k - 2 * d) / 4))
    (S1 S2 : claim82Carrier (n - 2 * d) (2 * k - 2 * d))
    (hT1 : T.1 ⊆ S1.1) (hT2 : T.1 ⊆ S2.1) : ℝ :=
  Probability.eventProb (claim81_suffixPhysicalDisagreementEvent hnpos hdpos h2kn h8d
    pFamily T S1 S2 hT1 hT2)

/-- The upper half of equation (36): the disagreement event is contained in the union of the
two events where `f` differs from one of the restricted polynomials. -/
lemma claim81_suffixPhysicalDisagreementAvg_le
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (f : Slice n k → G)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (hminFamily : ∀ U,
      claim81SliceMismatchCount (claim81RestrictedFunction f U) (pFamily U) =
        (claim81SliceDistanceCounts d
          (claim81RestrictedFunction f U)).min'
          (claim81SliceDistanceCounts_nonempty
            (claim81RestrictedFunction f U))) :
    Probability.avg
        (fun q : claim82AgreementSample (n - 2 * d)
            (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
          claim81_suffixPhysicalDisagreementEventProb hnpos hdpos h2kn h8d
            pFamily q.1.1 q.1.2.1 q.1.2.2
            ((Finset.mem_filter.mp q.2).2.1)
            ((Finset.mem_filter.mp q.2).2.2)) ≤
      2 * (9 : ℝ) ^ d *
        Probability.avg
          (fun V : {V : claim82Carrier n (2 * k) //
              claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f V.1)) := by
  classical
  let A : claim82AgreementSample (n - 2 * d)
      (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) → ℝ := fun q =>
    claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
      q.1.1 q.1.2.1 ((Finset.mem_filter.mp q.2).2.1)
  let B : claim82AgreementSample (n - 2 * d)
      (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) → ℝ := fun q =>
    claim81_suffixRestrictedEventProb hnpos hdpos h2kn h8d f pFamily
      q.1.1 q.1.2.2 ((Finset.mem_filter.mp q.2).2.2)
  let C : claim82AgreementSample (n - 2 * d)
      (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) → ℝ := fun q =>
    claim81_suffixPhysicalDisagreementEventProb hnpos hdpos h2kn h8d
      pFamily q.1.1 q.1.2.1 q.1.2.2
      ((Finset.mem_filter.mp q.2).2.1)
      ((Finset.mem_filter.mp q.2).2.2)
  have hpoint : ∀ q, C q ≤ A q + B q := by
    intro q
    let e := claim81_suffixEmbedding (n := n) (d := d)
    let D := claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos
    let U1 : Finset (Fin n) := q.1.2.1.1.image e ∪ D
    let U2 : Finset (Fin n) := q.1.2.2.1.image e ∪ D
    let W := q.1.1.1.image e ∪ D
    have hU1 : U1 ∈ claim82Carrier n (2 * k) := by
      simpa [U1, e, D, claim81_suffixPhysicalCarrier,
        claim81_suffixEmbedding, claim81_suffixDeletedCarrier] using
        (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d q.1.2.1).2
    have hU2 : U2 ∈ claim82Carrier n (2 * k) := by
      simpa [U2, e, D, claim81_suffixPhysicalCarrier,
        claim81_suffixEmbedding, claim81_suffixDeletedCarrier] using
        (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d q.1.2.2).2
    have hW1 : W ⊆ U1 := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzT | hzD
      · apply Finset.mem_union.mpr
        left
        rcases Finset.mem_image.mp hzT with ⟨i, hi, rfl⟩
        exact Finset.mem_image.mpr ⟨i,
          (Finset.mem_filter.mp q.2).2.1 hi, rfl⟩
      · exact Finset.mem_union.mpr (Or.inr hzD)
    have hW2 : W ⊆ U2 := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzT | hzD
      · apply Finset.mem_union.mpr
        left
        rcases Finset.mem_image.mp hzT with ⟨i, hi, rfl⟩
        exact Finset.mem_image.mpr ⟨i,
          (Finset.mem_filter.mp q.2).2.2 hi, rfl⟩
      · exact Finset.mem_union.mpr (Or.inr hzD)
    let hR1 := claim83_card_orderEmbOfFin_preimage U1 W hW1
    let hR2 := claim83_card_orderEmbOfFin_preimage U2 W hW2
    have hmono : C q ≤
        Probability.eventProb (fun x : Slice W.card k =>
          (f (carrierLiftSlice W rfl x) ≠
            GroupPolynomial.eval
              (carrierRestrictPolynomial
                (W.preimage (U1.orderEmbOfFin rfl)
                  (U1.orderEmbOfFin rfl).injective.injOn)
                hR1 (pFamily ⟨U1, hU1⟩))
              sliceCoordinate x) ∨
          (f (carrierLiftSlice W rfl x) ≠
            GroupPolynomial.eval
              (carrierRestrictPolynomial
                (W.preimage (U2.orderEmbOfFin rfl)
                  (U2.orderEmbOfFin rfl).injective.injOn)
                hR2 (pFamily ⟨U2, hU2⟩))
              sliceCoordinate x)) := by
      apply Probability.eventProb_mono
      intro x hx
      change
        GroupPolynomial.eval
            (carrierRestrictPolynomial
              (W.preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              hR1 (pFamily ⟨U1, hU1⟩))
            sliceCoordinate x ≠
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              (W.preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn)
              hR2 (pFamily ⟨U2, hU2⟩))
            sliceCoordinate x at hx
      by_cases hfx1 : f (carrierLiftSlice W rfl x) ≠
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              (W.preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              hR1 (pFamily ⟨U1, hU1⟩))
            sliceCoordinate x
      · exact Or.inl hfx1
      · right
        have hfx1' : f (carrierLiftSlice W rfl x) =
            GroupPolynomial.eval
              (carrierRestrictPolynomial
                (W.preimage (U1.orderEmbOfFin rfl)
                  (U1.orderEmbOfFin rfl).injective.injOn)
                hR1 (pFamily ⟨U1, hU1⟩))
              sliceCoordinate x := by
          exact not_ne_iff.mp hfx1
        intro hfx2
        apply hx
        exact hfx1'.symm.trans hfx2
    have hor := Probability.eventProb_or_le
      (fun x : Slice W.card k =>
        f (carrierLiftSlice W rfl x) ≠
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              (W.preimage (U1.orderEmbOfFin rfl)
                (U1.orderEmbOfFin rfl).injective.injOn)
              hR1 (pFamily ⟨U1, hU1⟩))
            sliceCoordinate x)
      (fun x : Slice W.card k =>
        f (carrierLiftSlice W rfl x) ≠
          GroupPolynomial.eval
            (carrierRestrictPolynomial
              (W.preimage (U2.orderEmbOfFin rfl)
                (U2.orderEmbOfFin rfl).injective.injOn)
              hR2 (pFamily ⟨U2, hU2⟩))
            sliceCoordinate x)
    exact hmono.trans hor
  have havg := Probability.avg_le_avg hpoint
  have hfirst := claim81_firstPhysicalPolynomialMarginal_le
    hnpos hdpos h2kn h8d f pFamily hminFamily
  have hsecond := claim81_secondPhysicalPolynomialMarginal_le
    hnpos hdpos h2kn h8d f pFamily hminFamily
  have hA : Probability.avg A ≤ (9 : ℝ) ^ d *
      Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
        claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f V.1)) := by
    exact hfirst
  have hB : Probability.avg B ≤ (9 : ℝ) ^ d *
      Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
        claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction f V.1)) := by
    exact hsecond
  change Probability.avg C ≤ _
  calc
    Probability.avg C ≤ Probability.avg (fun q => A q + B q) := havg
    _ = Probability.avg A + Probability.avg B := Probability.avg_add A B
    _ ≤ (9 : ℝ) ^ d *
          Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
            claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f V.1)) +
        (9 : ℝ) ^ d *
          Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
            claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f V.1)) := add_le_add hA hB
    _ = 2 * (9 : ℝ) ^ d *
          Probability.avg (fun V : {V : claim82Carrier n (2 * k) //
            claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ⊆ V.1} =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction f V.1)) := by ring

/-- Restricting a polynomial to a carrier only reindexes the surviving supports, so it
preserves the degree bound. -/
lemma claim81_carrierRestrictPolynomial_hasDegreeAtMost
    {n m d : ℕ} {G : Type*} [AddCommGroup G]
    (R : Finset (Fin n)) (hR : R.card = m)
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d) :
    (carrierRestrictPolynomial R hR p).HasDegreeAtMost d := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  rcases List.mem_filter.mp hu with ⟨hu, hsub⟩
  have hsub' : u.2 ⊆ R := of_decide_eq_true hsub
  exact (card_reindexSupport_of_subset R u.2 hR hsub').symm ▸ hp u hu

/-- The lower half of equation (36): a disagreement of coefficients forces the restricted
polynomials to disagree on a positive fraction of the common slice. -/
lemma claim81_suffixPhysicalDisagreementAvg_ge
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (hnpos : 0 < n) (hdpos : 0 < d)
    (h2kn : 2 * k ≤ n) (h8d : 8 * d ≤ 2 * k)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (hpFamily : ∀ U, (pFamily U).HasDegreeAtMost d)
    (Lraw : claim82LocalFamily (n - 2 * d) (2 * k - 2 * d)
      d
      (GroupPolynomial (claim81_suffixDeletedCarrier
        (n := n) (d := d) hnpos hdpos) G))
    (Lfun : claim82LocalFamily (n - 2 * d) (2 * k - 2 * d)
      d
      (((↥(claim81_suffixDeletedCarrier
        (n := n) (d := d) hnpos hdpos) → Bool) → G)))
    (hLfun : ∀ (S : claim82Carrier (n - 2 * d) (2 * k - 2 * d))
      (C : claim82LocalSupport S.1 d),
      ∀ y : claim81_suffixDeletedCarrier
          (n := n) (d := d) hnpos hdpos → Bool,
        Lfun S C y = GroupPolynomial.eval (Lraw S C) (fun z i => z i) y)
    (hL : ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
      ∃ hU : S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
          claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos ∈
            claim82Carrier n (2 * k),
        ∃ hkn : k ≤
            (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
              claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos).card,
          ∀ C : claim82LocalSupport S.1 d,
            (Lraw S C).HasDegreeAtMost (d - C.1.card) ∧
            ∀ y : claim81_suffixDeletedCarrier
                (n := n) (d := d) hnpos hdpos → Bool,
              GroupPolynomial.eval (Lraw S C) (fun z i => z i) y =
                GroupPolynomial.eval
                  (ars02LocalCoeffPolynomial
                    (claim83_subsetEmbedding
                      (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
                        claim81_suffixDeletedCarrier
                          (n := n) (d := d) hnpos hdpos)
                      (claim81_suffixDeletedCarrier
                        (n := n) (d := d) hnpos hdpos)
                      (Finset.subset_union_right))
                    (((S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
                        claim81_suffixDeletedCarrier
                          (n := n) (d := d) hnpos hdpos) \
                      claim81_suffixDeletedCarrier
                        (n := n) (d := d) hnpos hdpos).preimage
                      ((S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
                        claim81_suffixDeletedCarrier
                          (n := n) (d := d) hnpos hdpos).orderEmbOfFin rfl)
                      ((S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
                        claim81_suffixDeletedCarrier
                          (n := n) (d := d) hnpos hdpos).orderEmbOfFin rfl).injective.injOn)
                    (ars02Coefficient hkn
                      (fun x => GroupPolynomial.eval
                        (pFamily ⟨
                          S.1.image (claim81_suffixEmbedding
                            (n := n) (d := d)) ∪
                            claim81_suffixDeletedCarrier
                              (n := n) (d := d) hnpos hdpos, hU⟩)
                        sliceCoordinate x))
                    ((C.1.image (claim81_suffixEmbedding (n := n) (d := d))).preimage
                      ((S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
                        claim81_suffixDeletedCarrier
                          (n := n) (d := d) hnpos hdpos).orderEmbOfFin rfl)
                      ((S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪
                        claim81_suffixDeletedCarrier
                          (n := n) (d := d) hnpos hdpos).orderEmbOfFin rfl).injective.injOn))
                  (fun z i => z i) y) :
    ((1 : ℝ) / 8) ^ (2 * d) *
        Probability.eventProb
          (fun q : claim82AgreementSample (n - 2 * d)
              (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
            claim82Disagreement Lfun q) ≤
      Probability.avg
        (fun q : claim82AgreementSample (n - 2 * d)
            (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
          claim81_suffixPhysicalDisagreementEventProb hnpos hdpos h2kn h8d
            pFamily q.1.1 q.1.2.1 q.1.2.2
            ((Finset.mem_filter.mp q.2).2.1)
            ((Finset.mem_filter.mp q.2).2.2)) := by
  classical
  have hinj : Function.Injective
      (claim81_suffixEmbedding (n := n) (d := d)) := by
    intro i j hij
    apply Fin.ext
    simpa [claim81_suffixEmbedding] using congrArg Fin.val hij
  let e : Fin (n - 2 * d) ↪ Fin n :=
    ⟨claim81_suffixEmbedding (n := n) (d := d), hinj⟩
  let D : Finset (Fin n) :=
    claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos
  have hpoint : ∀ q, claim82Disagreement Lfun q →
      ((1 : ℝ) / 8) ^ (2 * d) ≤
        claim81_suffixPhysicalDisagreementEventProb hnpos hdpos h2kn h8d
          pFamily q.1.1 q.1.2.1 q.1.2.2
          ((Finset.mem_filter.mp q.2).2.1)
          ((Finset.mem_filter.mp q.2).2.2) := by
    intro q hdis
    have hside := claim81_suffixClaim83SideConditions hdpos h2kn h8d q
    dsimp [claim81_suffixEmbedding, claim81_suffixDeletedCarrier] at hside
    obtain ⟨hD1, hD2, hW1, hW2, hD_W, hU1card, hU2card, hWcard,
      hkm, hdRk, hdk, h2d1, h2d2, hm, hdel1, hdel2⟩ := hside
    have hS1diff : q.1.2.1.1.image e ⊆
        (q.1.2.1.1.image e ∪ D) \ D := by
      intro x hx
      apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_union.mpr (Or.inl hx)
      · intro hxD
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hi' : claim81_suffixEmbedding (n := n) (d := d) i <
            (⟨n - 2 * d, by omega⟩ : Fin n) := by
          change i.val < n - 2 * d
          exact i.isLt
        exact (not_lt_of_ge (Finset.mem_Icc.mp (by
          simpa [e, D, claim81_suffixEmbedding, claim81_suffixDeletedCarrier]
            using hxD)).1) hi'
    have hS2diff : q.1.2.2.1.image e ⊆
        (q.1.2.2.1.image e ∪ D) \ D := by
      intro x hx
      apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_union.mpr (Or.inl hx)
      · intro hxD
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hi' : claim81_suffixEmbedding (n := n) (d := d) i <
            (⟨n - 2 * d, by omega⟩ : Fin n) := by
          change i.val < n - 2 * d
          exact i.isLt
        exact (not_lt_of_ge (Finset.mem_Icc.mp (by
          simpa [e, D, claim81_suffixEmbedding, claim81_suffixDeletedCarrier]
            using hxD)).1) hi'
    rcases claim81_claim83SemanticDisagreementBridge e D q pFamily hpFamily
      Lraw Lfun hLfun hL hS1diff hS2diff hD1 hD2 hW1 hW2 hD_W hkm h2d1
      h2d2 hdel1 hdel2 (by omega) hdRk hm hdis with
      ⟨hU1, hU2, hneq⟩
    let U1 : Finset (Fin n) := q.1.2.1.1.image e ∪ D
    let U2 : Finset (Fin n) := q.1.2.2.1.image e ∪ D
    let W : Finset (Fin n) := q.1.1.1.image e ∪ D
    let R1 := W.preimage (U1.orderEmbOfFin rfl)
      (U1.orderEmbOfFin rfl).injective.injOn
    let R2 := W.preimage (U2.orderEmbOfFin rfl)
      (U2.orderEmbOfFin rfl).injective.injOn
    let p1 : GroupPolynomial (Fin W.card) G :=
      carrierRestrictPolynomial R1
        (claim83_card_orderEmbOfFin_preimage U1 W hW1)
        (pFamily ⟨U1, hU1⟩)
    let p2 : GroupPolynomial (Fin W.card) G :=
      carrierRestrictPolynomial R2
        (claim83_card_orderEmbOfFin_preimage U2 W hW2)
        (pFamily ⟨U2, hU2⟩)
    have hneq' :
        (fun x : Slice W.card k =>
          GroupPolynomial.eval p1 sliceCoordinate x) ≠
        (fun x : Slice W.card k =>
          GroupPolynomial.eval p2 sliceCoordinate x) := by
      simpa [p1, p2, R1, R2, U1, U2, W, e, D] using hneq
    have hne : ∃ x : Slice W.card k,
        GroupPolynomial.eval p1 sliceCoordinate x ≠
          GroupPolynomial.eval p2 sliceCoordinate x := by
      by_contra hnone
      apply hneq'
      funext x
      by_contra hne'
      exact hnone ⟨x, hne'⟩
    have hp1 : p1.HasDegreeAtMost d := by
      dsimp [p1]
      exact claim81_carrierRestrictPolynomial_hasDegreeAtMost _ _ _
        (hpFamily ⟨U1, hU1⟩)
    have hp2 : p2.HasDegreeAtMost d := by
      dsimp [p2]
      exact claim81_carrierRestrictPolynomial_hasDegreeAtMost _ _ _
        (hpFamily ⟨U2, hU2⟩)
    have hWcard' : W.card =
        3 * (2 * k - 2 * d) / 4 + 2 * d := by
      simpa [W, e, D, claim81_suffixEmbedding,
        claim81_suffixDeletedCarrier] using hWcard
    have hprob := claim81_slice_disagreement_eventProb_ge_eighth
      (N := W.card) (k := k) (d := d)
      (by omega) (by simpa [W, e, D, claim81_suffixEmbedding,
        claim81_suffixDeletedCarrier] using hkm) (by omega)
      (by rw [hWcard']; omega) (by rw [hWcard']; omega)
      p1 p2 hp1 hp2 hne
    unfold claim81_suffixPhysicalDisagreementEventProb
    simp only [claim81_suffixPhysicalDisagreementEvent]
    simpa [p1, p2, R1, R2, U1, U2, W, e, D] using hprob
  simpa [claim81_suffixPhysicalDisagreementEventProb] using
    (claim81_avg_dependentEventProb_ge_mul
      (Bad := fun q : claim82AgreementSample (n - 2 * d)
        (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
          claim82Disagreement Lfun q)
      (E := fun q : claim82AgreementSample (n - 2 * d)
        (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
        claim81_suffixPhysicalDisagreementEvent hnpos hdpos h2kn h8d
        pFamily q.1.1 q.1.2.1 q.1.2.2
          ((Finset.mem_filter.mp q.2).2.1)
          ((Finset.mem_filter.mp q.2).2.2))
      (((1 : ℝ) / 8) ^ (2 * d)) hpoint)

/-- A sum over supports is invariant under reindexing through an ordered carrier. This is the
change of variables used to compare the majority polynomial with an Eq. (32) expansion. -/
lemma claim81_sum_preimage_powerset_filter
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
  let R : Finset (Fin U.card) := Q.preimage e e.injective.injOn
  have hRimage : R.image e = Q := by
    simpa [R, e] using claim83_image_orderEmbOfFin_preimage U Q hQ
  have hsum :
      (∑ C ∈ R.powerset,
          if C.card ≤ d then f C else 0) =
        ∑ C ∈ Q.powerset,
          if (C.preimage e e.injective.injOn).card ≤ d then
            f (C.preimage e e.injective.injOn)
          else 0 := by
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
  have hcard :
      ∀ C ∈ Q.powerset,
        (C.preimage e e.injective.injOn).card = C.card := by
    intro C hC
    simpa [e] using
      claim83_card_orderEmbOfFin_preimage U C
        (fun i hi => hQ (Finset.mem_powerset.mp hC hi))
  calc
    (∑ C ∈ R.powerset.filter (fun C => C.card ≤ d), f C) =
        ∑ C ∈ R.powerset, if C.card ≤ d then f C else 0 := by
          simpa using
            (Finset.sum_filter (s := R.powerset)
              (p := fun C => C.card ≤ d) (f := f))
    _ = ∑ C ∈ Q.powerset,
        if C.card ≤ d then f (C.preimage e e.injective.injOn) else 0 := by
          rw [hsum]
          apply Finset.sum_congr rfl
          intro C hC
          rw [hcard C hC]
    _ = ∑ C ∈ Q.powerset.filter (fun C => C.card ≤ d),
        f (C.preimage e e.injective.injOn) := by
          symm
          simpa using
            (Finset.sum_filter (s := Q.powerset)
              (p := fun C => C.card ≤ d)
              (f := fun C => f (C.preimage e e.injective.injOn)))

/-- The supports of `Fin n` of a fixed Eq. (32) family inherit the majority agreement of their
unique prefix supports. The second conjunct records the evaluation transport used below. -/
lemma claim81_claim85_localAgreement
    {m n d ell : ℕ} {G : Type*} [AddCommGroup G]
    (D : Finset (Fin n)) (e : Fin m ↪ Fin n)
    (T : claim82Carrier m ell)
    (Lraw : claim82LocalFamily m ell d (GroupPolynomial D G))
    (Lfun : claim82LocalFamily m ell d (((↥D → Bool) → G)))
    (hLfun : ∀ (S : claim82Carrier m ell)
      (C : claim82LocalSupport S.1 d),
      ∀ y : D → Bool,
        Lfun S C y = GroupPolynomial.eval (Lraw S C) (fun z i => z i) y)
    (Mfun : claim82Majority m d (((↥D → Bool) → G)))
    (Mraw : claim82Majority m d (GroupPolynomial D G))
    (hMraw : ∀ (A : {A : Finset (Fin m) // A.card ≤ d})
      (y : D → Bool),
      GroupPolynomial.eval (Mraw A) (fun z i => z i) y = Mfun A y)
    (hgood : claim82RestrictionAgreeMajority Lfun T Mfun) :
    ∃ Lphys : Finset (Fin n) → GroupPolynomial D G,
      claim85_localAgreement D (T.1.image e) d
          (claim81MajorityCoefficient D e Mraw) Lphys ∧
        ∀ C, C ⊆ T.1.image e → C.card ≤ d →
          ∃ Cpre : claim82LocalSupport T.1 d,
            Cpre.1 = C.preimage e e.injective.injOn ∧
              ∀ y : D → Bool,
                GroupPolynomial.eval (Lphys C) (fun z i => z i) y =
                  GroupPolynomial.eval (Lraw T Cpre) (fun z i => z i) y := by
  classical
  let Sphys : Finset (Fin n) := T.1.image e
  have hpre : ∀ (C : Finset (Fin n)), C ⊆ Sphys → C.card ≤ d →
      C.preimage e e.injective.injOn ∈
        T.1.powerset.filter (fun C => C.card ≤ d) := by
    intro C hCsub hCd
    have hpreSub : C.preimage e e.injective.injOn ⊆ T.1 := by
      intro i hi
      have hiC : e i ∈ C := Finset.mem_preimage.mp hi
      have hiS : e i ∈ Sphys := hCsub hiC
      rcases Finset.mem_image.mp hiS with ⟨j, hj, hji⟩
      exact e.injective hji ▸ hj
    have hpreAll : C ⊆
        (Finset.univ : Finset (Fin m)).image e := by
      exact hCsub.trans (by
        change T.1.image e ⊆ (Finset.univ : Finset (Fin m)).image e
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hpreCard : (C.preimage e e.injective.injOn).card = C.card := by
      exact (claim81_prefixSupport_reindex e
        (Finset.univ : Finset (Fin m)) C hpreAll).2.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hpreSub, by
        rw [hpreCard]
        exact hCd⟩
  let Lphys : Finset (Fin n) → GroupPolynomial D G := fun C =>
    if hC : C ⊆ Sphys ∧ C.card ≤ d then
      Lraw T ⟨C.preimage e e.injective.injOn, hpre C hC.1 hC.2⟩
    else ⟨[]⟩
  have hlocal :
      claim85_localAgreement D Sphys d
        (claim81MajorityCoefficient D e Mraw) Lphys := by
    intro C hC y
    have hCsub : C ⊆ Sphys :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hCd := (Finset.mem_filter.mp hC).2
    have hCpre := hpre C hCsub hCd
    let Cpre : claim82LocalSupport T.1 d :=
      ⟨C.preimage e e.injective.injOn, hCpre⟩
    have hCAll : C ⊆
        (Finset.univ : Finset (Fin m)).image e := by
      exact hCsub.trans (by
        change T.1.image e ⊆ (Finset.univ : Finset (Fin m)).image e
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hM :
        claim81MajorityCoefficient D e Mraw C =
          Mraw ⟨Cpre.1, (Finset.mem_filter.mp hCpre).2⟩ := by
      simp [claim81MajorityCoefficient, hCAll, hCd, Cpre]
    rw [hM]
    have hg := hgood Cpre.1 hCpre
    have hlf := hLfun T Cpre y
    have hMr := hMraw ⟨Cpre.1, (Finset.mem_filter.mp hCpre).2⟩ y
    calc
      GroupPolynomial.eval (Mraw ⟨Cpre.1, (Finset.mem_filter.mp hCpre).2⟩)
          (fun z i => z i) y = Mfun ⟨Cpre.1,
            (Finset.mem_filter.mp hCpre).2⟩ y := hMr
      _ = Lfun T Cpre y := (congrFun hg y).symm
      _ = GroupPolynomial.eval (Lraw T Cpre)
          (fun z i => z i) y := hlf
      _ = GroupPolynomial.eval (Lphys C) (fun z i => z i) y := by
        have hLphys : Lphys C = Lraw T Cpre := by
          simp [Lphys, hCsub, hCd, Cpre]
        rw [hLphys]
  refine ⟨Lphys, hlocal, ?_⟩
  intro C hCsub hCd
  let Cpre : claim82LocalSupport T.1 d :=
    ⟨C.preimage e e.injective.injOn, hpre C hCsub hCd⟩
  refine ⟨Cpre, rfl, ?_⟩
  have hSphys : C ⊆ Sphys := by
    simpa [Sphys] using hCsub
  simp [Lphys, hSphys, hCd, Cpre]

/-- Equation (32) as a reindexing of evaluations: the Eq. (32) expansion on `U` equals the
nested evaluation of the local family. This is the realization step in Claim 8.5. -/
lemma claim81_claim85_eq32_nestedEval
    {m n k d ell : ℕ} {G : Type*} [AddCommGroup G]
    (D U : Finset (Fin n)) (e : Fin m ↪ Fin n)
    (T : claim82Carrier m ell) (hD : D ⊆ U)
    (hdis : Disjoint ((Finset.univ : Finset (Fin m)).image e) D)
    (hU : T.1.image e ∪ D = U) (hkn : k ≤ U.card)
    (hukpos : 0 < U.card)
    (p : GroupPolynomial (Fin U.card) G) (hp : p.HasDegreeAtMost d)
    (Lraw : claim82LocalFamily m ell d (GroupPolynomial D G))
    (hcoeff : ∀ C : claim82LocalSupport T.1 d,
      (Lraw T C).HasDegreeAtMost (d - C.1.card) ∧
      ∀ y : D → Bool,
        GroupPolynomial.eval (Lraw T C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U D hD)
              ((U \ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x))
              ((C.1.image e).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y)
    (Mraw : claim82Majority m d (GroupPolynomial D G))
    (Lphys : Finset (Fin n) → GroupPolynomial D G)
    (hlocal :
      claim85_localAgreement D (T.1.image e) d
        (claim81MajorityCoefficient D e Mraw) Lphys)
    (htransport : ∀ C, C ⊆ T.1.image e → C.card ≤ d →
      ∃ Cpre : claim82LocalSupport T.1 d,
        Cpre.1 = C.preimage e e.injective.injOn ∧
          ∀ y : D → Bool,
            GroupPolynomial.eval (Lphys C) (fun z i => z i) y =
              GroupPolynomial.eval (Lraw T Cpre) (fun z i => z i) y) :
    ∀ x : Slice U.card k,
      GroupPolynomial.eval p sliceCoordinate x =
        claim85_nestedEval D
          ((T.1.image e).powerset.filter (fun C => C.card ≤ d)) Lphys
          (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) := by
  classical
  let outer : Finset (Fin U.card) :=
    (U \ D).preimage (U.orderEmbOfFin rfl)
      (U.orderEmbOfFin rfl).injective.injOn
  let Sphys : Finset (Fin n) := T.1.image e
  have hSphys : Sphys ⊆ U \ D := by
    intro i hi
    apply Finset.mem_sdiff.mpr
    constructor
    · rw [← hU]
      exact Finset.mem_union_left _ hi
    · apply Finset.disjoint_left.mp hdis
      rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hji⟩
  intro x
  have hpExpand := claim81_eq32_localExpansion U D hD hkn p hp x
  have hsubset : ∀ C : Finset (Fin n), C ⊆ U \ D →
      (C.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn ⊆ x.1 ↔
        C ⊆ (carrierLiftSlice U rfl x).1) := by
    intro C hCU
    constructor
    · intro hpre i hi
      let j : Fin U.card :=
        (U.orderIsoOfFin rfl).symm ⟨i,
          (Finset.mem_sdiff.mp (hCU hi)).1⟩
      have hji : U.orderEmbOfFin rfl j = i := by
        exact congrArg Subtype.val
          ((U.orderIsoOfFin rfl).apply_symm_apply
            ⟨i, (Finset.mem_sdiff.mp (hCU hi)).1⟩)
      refine Finset.mem_image.mpr ⟨j, hpre ?_, hji⟩
      apply Finset.mem_preimage.mpr
      simpa [hji] using hi
    · intro himage j hj
      have hC : U.orderEmbOfFin rfl j ∈ C := by
        exact Finset.mem_preimage.mp hj
      have hphys := himage hC
      change U.orderEmbOfFin rfl j ∈
        x.1.image (U.orderEmbOfFin rfl) at hphys
      rcases Finset.mem_image.mp hphys with ⟨j', hj', hEq⟩
      have hEq' : j' = j := (U.orderEmbOfFin rfl).injective hEq
      simpa [hEq'] using hj'
  have hguard : ∀ C : Finset (Fin n), C ⊆ U \ D →
      (C.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn ⊆ x.1 ↔
        ∀ i ∈ C, sliceCoordinate (carrierLiftSlice U rfl x) i = true) := by
    intro C hCU
    rw [hsubset C hCU]
    constructor
    · intro h i hi
      change (if i ∈ (carrierLiftSlice U rfl x).1 then true else false) = true
      simp [h hi]
    · intro h i hi
      have hi' := h i hi
      change (if i ∈ (carrierLiftSlice U rfl x).1 then true else false) = true at hi'
      simpa using hi'
  have hterm : ∀ C ∈ (U \ D).powerset.filter (fun C => C.card ≤ d),
      (if C.preimage (U.orderEmbOfFin rfl)
          (U.orderEmbOfFin rfl).injective.injOn ⊆ x.1 then
        GroupPolynomial.eval
          (ars02LocalCoeffPolynomial
            (claim83_subsetEmbedding U D hD)
            ((U \ D).preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn)
            (ars02Coefficient hkn
              (fun x => GroupPolynomial.eval p sliceCoordinate x))
            (C.preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn))
          (fun z i => z i)
          (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i))
      else 0) =
      (if ∀ i ∈ C, sliceCoordinate (carrierLiftSlice U rfl x) i = true then
        GroupPolynomial.eval (Lphys C) (fun z i => z i)
          (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1)
      else 0) := by
    intro C hCmem
    have hCU : C ⊆ U \ D :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hCmem).1
    have hCd : C.card ≤ d := (Finset.mem_filter.mp hCmem).2
    by_cases hprex : C.preimage (U.orderEmbOfFin rfl)
        (U.orderEmbOfFin rfl).injective.injOn ⊆ x.1
    · have hguardx := (hguard C hCU).mp hprex
      have hCsubS : C ⊆ Sphys := by
        intro i hi
        have hiU : i ∈ U := (Finset.mem_sdiff.mp (hCU hi)).1
        rw [← hU] at hiU
        rcases Finset.mem_union.mp hiU with hiS | hiD
        · exact hiS
        · exact False.elim ((Finset.mem_sdiff.mp (hCU hi)).2 hiD)
      obtain ⟨CpreT, hCpre, hLphys⟩ :=
        htransport C hCsubS hCd
      let Apre : {A : Finset (Fin m) // A.card ≤ d} :=
        ⟨CpreT.1, (Finset.mem_filter.mp CpreT.2).2⟩
      have hCAll : C ⊆
          (Finset.univ : Finset (Fin m)).image e := by
        have hCimage : C ⊆ T.1.image e := by
          simpa [Sphys] using hCsubS
        exact hCimage.trans (by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hji⟩)
      have hpreCard : (C.preimage e e.injective.injOn).card ≤ d := by
        rw [← hCpre]
        exact (Finset.mem_filter.mp CpreT.2).2
      let Apre' : {A : Finset (Fin m) // A.card ≤ d} :=
        ⟨C.preimage e e.injective.injOn, hpreCard⟩
      have hM0 :
          claim81MajorityCoefficient D e Mraw C = Mraw Apre' := by
        simp [claim81MajorityCoefficient, hCAll, hCd, Apre']
      have hM : claim81MajorityCoefficient D e Mraw C = Mraw Apre := by
        calc
          claim81MajorityCoefficient D e Mraw C = Mraw Apre' := hM0
          _ = Mraw Apre := by
            congr 1
            apply Subtype.ext
            exact hCpre.symm
      have hMtoRaw :
          GroupPolynomial.eval (Mraw Apre) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) =
            GroupPolynomial.eval (Lraw T CpreT) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) := by
        calc
          GroupPolynomial.eval (Mraw Apre) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) =
              GroupPolynomial.eval (claim81MajorityCoefficient D e Mraw C)
                (fun z i => z i)
                (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) := by
            rw [hM]
          _ = GroupPolynomial.eval (Lphys C) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) :=
            hlocal C (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr hCsubS, hCd⟩) _
          _ = GroupPolynomial.eval (Lraw T CpreT) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) :=
            hLphys _
      have hCimage : CpreT.1.image e = C := by
        rw [hCpre]
        exact (claim81_prefixSupport_reindex e T.1 C hCsubS).2.1
      have hcoordD : ∀ v : D,
          sliceCoordinate (carrierLiftSlice U rfl x) v.1 =
            sliceCoordinate x (claim83_subsetEmbedding U D hD v) := by
        intro v
        have hmap : carrierCoordMap U rfl hukpos v.1 =
            claim83_subsetEmbedding U D hD v := by
          apply (U.orderEmbOfFin rfl).injective
          rw [carrierCoordMap_apply_of_mem U rfl hukpos (hD v.2)]
          exact (claim83_subsetEmbedding_apply U D hD v).symm
        have hcoord := carrierLift_coord_eq_of_mem U rfl hukpos x (hD v.2)
        rw [hmap] at hcoord
        exact hcoord
      have hy :
          (fun i : D => sliceCoordinate x (claim83_subsetEmbedding U D hD i)) =
            (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) := by
        funext v
        exact (hcoordD v).symm
      have hcoeffEval := (hcoeff CpreT).2
        (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1)
      rw [hCimage] at hcoeffEval
      rw [ite_eq_left hprex, ite_eq_left hguardx]
      calc
        GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U D hD)
              ((U \ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x))
              (C.preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i)
              (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i)) =
            GroupPolynomial.eval (Lraw T CpreT) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) := by
          rw [hy]
          exact hcoeffEval.symm
        _ = GroupPolynomial.eval (Mraw Apre) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) :=
          hMtoRaw.symm
        _ = GroupPolynomial.eval (claim81MajorityCoefficient D e Mraw C)
              (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) := by
          rw [hM]
        _ = GroupPolynomial.eval (Lphys C) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1) :=
          hlocal C (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hCsubS, hCd⟩) _
    · have hnotguard : ¬ ∀ i ∈ C,
          sliceCoordinate (carrierLiftSlice U rfl x) i = true := by
        intro h'
        exact hprex ((hguard C hCU).mpr h')
      rw [ite_eq_right hprex, ite_eq_right hnotguard]
  have hsum_reindex :
      (∑ C ∈ outer.powerset.filter (fun C => C.card ≤ d),
        if C ⊆ x.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U D hD)
              ((U \ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
            (fun z i => z i)
            (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i))
        else 0) =
      ∑ C ∈ (U \ D).powerset.filter (fun C => C.card ≤ d),
        if C.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn ⊆ x.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U D hD)
              ((U \ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x))
              (C.preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i)
            (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i))
        else 0 := by
    simpa [outer] using
      (claim81_sum_preimage_powerset_filter U (U \ D)
        Finset.sdiff_subset d (fun C =>
          if C ⊆ x.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial
                (claim83_subsetEmbedding U D hD)
                ((U \ D).preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn)
                (ars02Coefficient hkn
                  (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
              (fun z i => z i)
              (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i))
          else 0))
  have hsum_terms :
      (∑ C ∈ (U \ D).powerset.filter (fun C => C.card ≤ d),
        if C.preimage (U.orderEmbOfFin rfl)
            (U.orderEmbOfFin rfl).injective.injOn ⊆ x.1 then
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U D hD)
              ((U \ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x))
              (C.preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i)
            (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i))
        else 0) =
      ∑ C ∈ (U \ D).powerset.filter (fun C => C.card ≤ d),
        if ∀ i ∈ C, sliceCoordinate (carrierLiftSlice U rfl x) i = true then
          GroupPolynomial.eval (Lphys C) (fun z i => z i)
            (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1)
        else 0 := by
    apply Finset.sum_congr rfl
    intro C hC
    exact hterm C hC
  have hsum_physical :
      (∑ C ∈ (U \ D).powerset.filter (fun C => C.card ≤ d),
        if ∀ i ∈ C, sliceCoordinate (carrierLiftSlice U rfl x) i = true then
          GroupPolynomial.eval (Lphys C) (fun z i => z i)
            (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1)
        else 0) =
      claim85_nestedEval D
        (Sphys.powerset.filter (fun C => C.card ≤ d)) Lphys
        (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) := by
    simp only [claim85_nestedEval]
    symm
    apply Finset.sum_subset
    · intro C hC
      have hCS : C ⊆ Sphys :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hCS.trans hSphys),
          (Finset.mem_filter.mp hC).2⟩
    · intro C hC hCnot
      have hnotguard : ¬ ∀ i ∈ C,
          sliceCoordinate (carrierLiftSlice U rfl x) i = true := by
        intro hCguard
        apply hCnot
        have hCU : C ⊆ U \ D :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
        have hCS : C ⊆ Sphys := by
          intro i hi
          have hiU : i ∈ U := (Finset.mem_sdiff.mp (hCU hi)).1
          rw [← hU] at hiU
          rcases Finset.mem_union.mp hiU with hiS | hiD
          · exact hiS
          · exact False.elim ((Finset.mem_sdiff.mp (hCU hi)).2 hiD)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hCS, (Finset.mem_filter.mp hC).2⟩
      rw [ite_eq_right hnotguard]
  calc
    GroupPolynomial.eval p sliceCoordinate x =
        ∑ C ∈ outer.powerset.filter (fun C => C.card ≤ d),
          if C ⊆ x.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial
                (claim83_subsetEmbedding U D hD)
                ((U \ D).preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn)
                (ars02Coefficient hkn
                  (fun x => GroupPolynomial.eval p sliceCoordinate x)) C)
              (fun z i => z i)
              (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i))
          else 0 := hpExpand
    _ = ∑ C ∈ (U \ D).powerset.filter (fun C => C.card ≤ d),
          if C.preimage (U.orderEmbOfFin rfl)
              (U.orderEmbOfFin rfl).injective.injOn ⊆ x.1 then
            GroupPolynomial.eval
              (ars02LocalCoeffPolynomial
                (claim83_subsetEmbedding U D hD)
                ((U \ D).preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn)
                (ars02Coefficient hkn
                  (fun x => GroupPolynomial.eval p sliceCoordinate x))
                (C.preimage (U.orderEmbOfFin rfl)
                  (U.orderEmbOfFin rfl).injective.injOn))
              (fun z i => z i)
              (fun i => sliceCoordinate x (claim83_subsetEmbedding U D hD i))
          else 0 := hsum_reindex
    _ = ∑ C ∈ (U \ D).powerset.filter (fun C => C.card ≤ d),
          if ∀ i ∈ C, sliceCoordinate (carrierLiftSlice U rfl x) i = true then
            GroupPolynomial.eval (Lphys C) (fun z i => z i)
              (fun v : D => sliceCoordinate (carrierLiftSlice U rfl x) v.1)
          else 0 := hsum_terms
    _ = claim85_nestedEval D
          (Sphys.powerset.filter (fun C => C.card ≤ d)) Lphys
          (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) := hsum_physical

/-- On the lifted slice of a carrier, the majority polynomial receives no contribution from a
support outside the image of the prefix. -/
lemma claim81_claim85_majority_support_restriction
    {m n k d ell : ℕ} {G : Type*} [AddCommGroup G]
    (D U : Finset (Fin n)) (e : Fin m ↪ Fin n)
    (T : claim82Carrier m ell)
    (hdis : Disjoint ((Finset.univ : Finset (Fin m)).image e) D)
    (hU : T.1.image e ∪ D = U)
    (M : Finset (Fin n) → GroupPolynomial D G) :
    ∀ x : Slice U.card k,
      claim85_nestedEval D
          (((Finset.univ : Finset (Fin m)).image e).powerset.filter
            (fun C => C.card ≤ d)) M
          (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) =
        claim85_nestedEval D
          ((T.1.image e).powerset.filter (fun C => C.card ≤ d)) M
          (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) := by
  classical
  let Sphys : Finset (Fin n) := T.1.image e
  intro x
  simp only [claim85_nestedEval]
  symm
  apply Finset.sum_subset
  · intro C hC
    have hCS : C ⊆ Sphys :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hCS.trans (by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hji⟩)),
        (Finset.mem_filter.mp hC).2⟩
  · intro C hC hCnot
    have hnotguard : ¬ ∀ i ∈ C,
        sliceCoordinate (carrierLiftSlice U rfl x) i = true := by
      intro hCguard
      apply hCnot
      have hCS : C ⊆ Sphys := by
        intro i hi
        have hiX := hCguard i hi
        change (if i ∈ (carrierLiftSlice U rfl x).1 then true else false) = true at hiX
        have hiLift : i ∈ (carrierLiftSlice U rfl x).1 := by
          simpa using hiX
        have hiU : i ∈ U := carrierLiftSlice_subset U rfl x hiLift
        rw [← hU] at hiU
        rcases Finset.mem_union.mp hiU with hiS | hiD
        · exact hiS
        · have hiE : i ∈
              (Finset.univ : Finset (Fin m)).image e := by
            exact Finset.mem_powerset.mp
              (Finset.mem_filter.mp hC).1 hi
          exact False.elim (Finset.disjoint_left.mp hdis hiE hiD)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hCS, (Finset.mem_filter.mp hC).2⟩
    rw [ite_eq_right hnotguard]

/-- Claim 8.5 on one carrier `U = e(T) ∪ D`: if the local family on `T` agrees with the
majority, and its coefficients are the Eq. (32) coefficients of the degree-`d` polynomial `p`,
then `p` agrees with the majority polynomial on the lifted slice of `U`. It combines
`claim81_claim85_eq32_nestedEval`, `claim81_claim85_localAgreement` and
`claim81_claim85_majority_support_restriction`. -/
lemma claim81_claim85_majority_agrees_on_carrier
    {m n k d ell : ℕ} {G : Type*} [AddCommGroup G]
    (D U : Finset (Fin n)) (e : Fin m ↪ Fin n)
    (T : claim82Carrier m ell) (hD : D ⊆ U)
    (hdis : Disjoint ((Finset.univ : Finset (Fin m)).image e) D)
    (hU : T.1.image e ∪ D = U) (hkn : k ≤ U.card)
    (hukpos : 0 < U.card)
    (p : GroupPolynomial (Fin U.card) G) (hp : p.HasDegreeAtMost d)
    (Lraw : claim82LocalFamily m ell d (GroupPolynomial D G))
    (Lfun : claim82LocalFamily m ell d (((↥D → Bool) → G)))
    (hLfun : ∀ (S : claim82Carrier m ell)
      (C : claim82LocalSupport S.1 d),
      ∀ y : D → Bool,
        Lfun S C y = GroupPolynomial.eval (Lraw S C) (fun z i => z i) y)
    (hcoeff : ∀ C : claim82LocalSupport T.1 d,
      (Lraw T C).HasDegreeAtMost (d - C.1.card) ∧
      ∀ y : D → Bool,
        GroupPolynomial.eval (Lraw T C) (fun z i => z i) y =
          GroupPolynomial.eval
            (ars02LocalCoeffPolynomial
              (claim83_subsetEmbedding U D hD)
              ((U \ D).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn)
              (ars02Coefficient hkn
                (fun x => GroupPolynomial.eval p sliceCoordinate x))
              ((C.1.image e).preimage (U.orderEmbOfFin rfl)
                (U.orderEmbOfFin rfl).injective.injOn))
            (fun z i => z i) y)
    (Mfun : claim82Majority m d (((↥D → Bool) → G)))
    (Mraw : claim82Majority m d (GroupPolynomial D G))
    (hMraw : ∀ (A : {A : Finset (Fin m) // A.card ≤ d})
      (y : D → Bool),
      GroupPolynomial.eval (Mraw A) (fun z i => z i) y = Mfun A y)
    (hgood : claim82RestrictionAgreeMajority Lfun T Mfun) :
    ∀ x : Slice U.card k,
      GroupPolynomial.eval p sliceCoordinate x =
        GroupPolynomial.eval (claim81MajorityPolynomial D e Mraw)
          (fun y (i : (Finset.univ : Finset (Fin n))) =>
            sliceCoordinate y i.1)
          (carrierLiftSlice U rfl x) := by
  classical
  obtain ⟨Lphys, hlocal, htransport⟩ :=
    claim81_claim85_localAgreement D e T Lraw Lfun hLfun Mfun Mraw
      hMraw hgood
  intro x
  have hreindex := claim81_claim85_eq32_nestedEval D U e T hD hdis hU hkn
    hukpos p hp Lraw hcoeff Mraw Lphys hlocal htransport x
  have hrestrict := claim85_restrictionAgreement_of_localAgreement
    D (T.1.image e) d (claim81MajorityCoefficient D e Mraw) Lphys hlocal
      (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i)
  have hsupport := claim81_claim85_majority_support_restriction (d := d)
    D U e T hdis hU (claim81MajorityCoefficient D e Mraw) x
  have hmajor := claim81_majorityPolynomial_eval D e Mraw
    (carrierLiftSlice U rfl x)
  calc
    GroupPolynomial.eval p sliceCoordinate x =
        claim85_nestedEval D
          ((T.1.image e).powerset.filter (fun C => C.card ≤ d)) Lphys
          (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) := hreindex
    _ = claim85_nestedEval D
          ((T.1.image e).powerset.filter (fun C => C.card ≤ d))
          (claim81MajorityCoefficient D e Mraw)
          (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) :=
      hrestrict.symm
    _ = claim85_nestedEval D
          (((Finset.univ : Finset (Fin m)).image e).powerset.filter
            (fun C => C.card ≤ d))
          (claim81MajorityCoefficient D e Mraw)
          (fun i => sliceCoordinate (carrierLiftSlice U rfl x) i) :=
      hsupport.symm
    _ = GroupPolynomial.eval (claim81MajorityPolynomial D e Mraw)
          (fun y (i : (Finset.univ : Finset (Fin n))) =>
            sliceCoordinate y i.1)
          (carrierLiftSlice U rfl x) := hmajor.symm

/-- A coordinate permutation carries the chosen family of closest polynomials to a family of
closest polynomials for the permuted function. -/
lemma claim81_permutedClosestPolynomial_family
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G)
    (pFamily : (U : claim82Carrier n (2 * k)) →
      GroupPolynomial (Fin U.1.card) G)
    (hFamily : ∀ U,
      (pFamily U).HasDegreeAtMost d ∧
      claim81SliceMismatchCount (claim81RestrictedFunction f U) (pFamily U) =
        (claim81SliceDistanceCounts d
          (claim81RestrictedFunction f U)).min'
          (claim81SliceDistanceCounts_nonempty
            (claim81RestrictedFunction f U)))
    (σ : Equiv.Perm (Fin n)) :
    ∃ pFamily' : (V : claim82Carrier n (2 * k)) →
        GroupPolynomial (Fin V.1.card) G,
      ∀ V,
        (pFamily' V).HasDegreeAtMost d ∧
        claim81SliceMismatchCount
            (claim81RestrictedFunction (claim81PermutedFunction σ f) V)
            (pFamily' V) =
          (claim81SliceDistanceCounts d
            (claim81RestrictedFunction (claim81PermutedFunction σ f) V)).min'
            (claim81SliceDistanceCounts_nonempty
              (claim81RestrictedFunction (claim81PermutedFunction σ f) V)) := by
  classical
  have hpoint : ∀ V : claim82Carrier n (2 * k),
      ∃ p : GroupPolynomial (Fin V.1.card) G,
        p.HasDegreeAtMost d ∧
        claim81SliceMismatchCount
            (claim81RestrictedFunction (claim81PermutedFunction σ f) V) p =
          (claim81SliceDistanceCounts d
            (claim81RestrictedFunction (claim81PermutedFunction σ f) V)).min'
            (claim81SliceDistanceCounts_nonempty
              (claim81RestrictedFunction (claim81PermutedFunction σ f) V)) := by
    intro V
    set U : claim82Carrier n (2 * k) :=
      claim82CarrierPermImage σ.symm V with hU
    let e : Fin U.1.card ≃ Fin V.1.card :=
      (claim81CarrierCoordinateEquiv σ.symm V).symm
    let rV : Slice V.1.card k → G :=
      claim81RestrictedFunction (claim81PermutedFunction σ f) V
    let rU : Slice U.1.card k → G :=
      claim81RestrictedFunction f U
    have hfun :
        (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x)) = rU := by
      funext x
      change f (permOnSlice σ.symm
          (carrierLiftSlice V.1 rfl (claim81SliceEquiv e x))) =
        f (carrierLiftSlice U.1 rfl x)
      have hcoord : ∀ i : Fin U.1.card,
          σ (U.1.orderEmbOfFin rfl i) =
            V.1.orderEmbOfFin rfl (e i) := by
        intro i
        have hcoord0 :=
          claim81CarrierCoordinateEquiv_orderEmb σ.symm V (e i)
        rw [Equiv.apply_symm_apply] at hcoord0
        have hcoord1 :
            U.1.orderEmbOfFin rfl i =
              σ.symm (V.1.orderEmbOfFin rfl (e i)) := by
          simpa [U, e] using hcoord0
        rw [hcoord1]
        simp
      have hset :
          permOnSlice σ (carrierLiftSlice U.1 rfl x) =
            carrierLiftSlice V.1 rfl (claim81SliceEquiv e x) := by
        apply Subtype.ext
        change (x.1.image (U.1.orderEmbOfFin rfl)).image σ =
          (x.1.image e).image (V.1.orderEmbOfFin rfl)
        rw [Finset.image_image, Finset.image_image]
        apply Finset.image_congr
        intro i hi
        exact hcoord i
      rw [← hset]
      exact congrArg f (permOnSlice_inv σ (carrierLiftSlice U.1 rfl x))
    have hcounts :
        claim81SliceDistanceCounts d rU =
          claim81SliceDistanceCounts d rV := by
      calc
        claim81SliceDistanceCounts d rU =
            claim81SliceDistanceCounts d
              (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x)) :=
          congrArg (claim81SliceDistanceCounts d) hfun.symm
        _ = claim81SliceDistanceCounts d rV :=
          claim81SliceDistanceCounts_equiv e rV
    let Cleft := claim81SliceDistanceCounts d rU
    let Cright := claim81SliceDistanceCounts d rV
    let hleft : Cleft.Nonempty := claim81SliceDistanceCounts_nonempty rU
    let hright : Cright.Nonempty := claim81SliceDistanceCounts_nonempty rV
    have hminCounts : Cleft.min' hleft = Cright.min' hright := by
      apply le_antisymm
      · have hm : Cright.min' hright ∈ Cleft := by
          change Cright.min' hright ∈ claim81SliceDistanceCounts d rU
          rw [hcounts]
          exact Finset.min'_mem Cright hright
        exact Finset.min'_le Cleft _ hm
      · have hm : Cleft.min' hleft ∈ Cright := by
          change Cleft.min' hleft ∈ claim81SliceDistanceCounts d rV
          rw [← hcounts]
          exact Finset.min'_mem Cleft hleft
        exact Finset.min'_le Cright _ hm
    let p : GroupPolynomial (Fin V.1.card) G :=
      claim81MapPolynomial e (pFamily U)
    have hmismatch :
        claim81SliceMismatchCount rV p =
          claim81SliceMismatchCount rU (pFamily U) := by
      dsimp [p]
      have hcount := claim81SliceMismatchCount_equiv e rV
        (claim81MapPolynomial e (pFamily U))
      have hpoly := claim81MapPolynomial_inverse e (pFamily U)
      calc
        claim81SliceMismatchCount rV
            (claim81MapPolynomial e (pFamily U)) =
            claim81SliceMismatchCount
              (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x))
              (claim81MapPolynomial e.symm
                (claim81MapPolynomial e (pFamily U))) := hcount.symm
        _ = claim81SliceMismatchCount
              (fun x : Slice U.1.card k => rV (claim81SliceEquiv e x))
              (pFamily U) := congrArg _ hpoly
        _ = claim81SliceMismatchCount rU (pFamily U) :=
          congrArg (fun g => claim81SliceMismatchCount g (pFamily U)) hfun
    have hmin :
        claim81SliceMismatchCount rV p =
          (claim81SliceDistanceCounts d rV).min'
            (claim81SliceDistanceCounts_nonempty rV) := by
      calc
        claim81SliceMismatchCount rV p =
            claim81SliceMismatchCount rU (pFamily U) := hmismatch
        _ = Cleft.min' hleft := by
          simpa [Cleft, rU] using (hFamily U).2
        _ = Cright.min' hright := hminCounts
        _ = (claim81SliceDistanceCounts d rV).min'
            (claim81SliceDistanceCounts_nonempty rV) := by rfl
    refine ⟨p, claim81MapPolynomial_hasDegreeAtMost e (pFamily U)
      (hFamily U).1, ?_⟩
    simpa [rV, rU] using hmin
  choose pFamily' hFamily' using hpoint
  exact ⟨pFamily', hFamily'⟩

/-- The disagreement probability of `f` with any degree-`d` polynomial is at least the
normalized distance `claim81SliceDegreeDistance f`. -/
lemma claim81SliceDegreeDistance_le_eventProb_of_degree
    {n k d : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice n k → G) (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d) :
    claim81SliceDegreeDistance (d := d) f ≤
      Probability.eventProb (fun x : Slice n k =>
        f x ≠ GroupPolynomial.eval p sliceCoordinate x) := by
  classical
  have hqle :
      (claim81SliceDistanceCounts d f).min'
        (claim81SliceDistanceCounts_nonempty f) ≤
      claim81SliceMismatchCount f p := by
    apply Finset.min'_le
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by
        simpa [claim81SliceMismatchCount] using
          (Finset.card_filter_le
            (s := (Finset.univ : Finset (Slice n k)))
            (p := fun x : Slice n k =>
              f x ≠ GroupPolynomial.eval p sliceCoordinate x)))
    · exact ⟨p, hp, rfl⟩
  unfold claim81SliceDegreeDistance
  dsimp
  rw [Probability.eventProb_eq_filter_card_div]
  have hcard :
      (@Finset.filter (Slice n k)
          (fun x => f x ≠ GroupPolynomial.eval p sliceCoordinate x)
          (Classical.decPred _)
          (@Finset.univ (Slice n k) _)).card =
        claim81SliceMismatchCount f p := by
    unfold claim81SliceMismatchCount
    apply congrArg Finset.card
    ext x
    simp
  have hcardR :
      ((@Finset.filter (Slice n k)
          (fun x => f x ≠ GroupPolynomial.eval p sliceCoordinate x)
          (Classical.decPred _)
          (@Finset.univ (Slice n k) _)).card : ℝ) =
        (claim81SliceMismatchCount f p : ℝ) := by
    exact_mod_cast hcard
  calc
    _ = ((claim81SliceDistanceCounts d f).min'
          (claim81SliceDistanceCounts_nonempty f) : ℝ) /
          (Fintype.card (Slice n k) : ℝ) := by rfl
    _ ≤ (claim81SliceMismatchCount f p : ℝ) /
          (Fintype.card (Slice n k) : ℝ) := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast hqle
      · positivity
    _ = _ := by
      exact congrArg (fun x => x / (Fintype.card (Slice n k) : ℝ)) hcardR.symm

/-- The `(2k - 2d)`-subsets `S` of the complement of `D` correspond to the `2k`-carriers
containing `D` under `S ↦ S ∪ D`. -/
lemma claim81_globalCarrierAvg_reindex
    {n k d : ℕ} (D : Finset (Fin n))
    (hD : D.card = 2 * d) (h2dk : 2 * d ≤ k)
    (H : Finset (Fin n) → ℝ) :
    Probability.avg (fun S : ((Finset.univ : Finset (Fin n)) \ D).powersetCard
        (2 * k - 2 * d) => H (S.1 ∪ D)) =
      Probability.avg (fun U : {U : (Finset.univ : Finset (Fin n)).powersetCard
          (2 * k) // D ⊆ U.1} => H U.1.1) := by
  classical
  let N := (Finset.univ : Finset (Fin n))
  let i := 2 * k - 2 * d
  let outer := (N \ D).powersetCard i
  let Fiber := {U : N.powersetCard (2 * k) // D ⊆ U.1}
  let e : outer ≃ Fiber :=
    { toFun := fun S =>
        ⟨⟨S.1 ∪ D, by
            apply Finset.mem_powersetCard.mpr
            constructor
            · intro x hx
              exact Finset.mem_univ x
            · have hSdisj : Disjoint S.1 D := by
                rw [Finset.disjoint_left]
                intro x hxS hxD
                exact (Finset.mem_sdiff.mp
                  ((Finset.mem_powersetCard.mp S.2).1 hxS)).2 hxD
              rw [Finset.card_union_of_disjoint hSdisj,
                (Finset.mem_powersetCard.mp S.2).2, hD]
              omega⟩,
          Finset.subset_union_right⟩
      invFun := fun U =>
        ⟨U.1.1 \ D, by
          apply Finset.mem_powersetCard.mpr
          constructor
          · intro x hx
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
          · have hUcard := (Finset.mem_powersetCard.mp U.1.2).2
            rw [Finset.card_sdiff_of_subset U.2, hD]
            dsimp [i]
            omega⟩
      left_inv := by
        intro S
        apply Subtype.ext
        have hSdisj : Disjoint S.1 D := by
          rw [Finset.disjoint_left]
          intro x hxS hxD
          exact (Finset.mem_sdiff.mp
            ((Finset.mem_powersetCard.mp S.2).1 hxS)).2 hxD
        exact Finset.union_sdiff_cancel_right hSdisj
      right_inv := by
        intro U
        apply Subtype.ext
        apply Subtype.ext
        change (U.1.1 \ D) ∪ D = U.1.1
        exact Finset.sdiff_union_of_subset U.2 }
  have he := Probability.avg_equiv e (fun U : Fiber => H U.1.1)
  have hpoint : ∀ S : outer, H (e S).1.1 = H (S.1 ∪ D) := by
    intro S
    rfl
  calc
    Probability.avg (fun S : outer => H (S.1 ∪ D)) =
        Probability.avg (fun S : outer => H (e S).1.1) := by
      apply Probability.avg_eq_of_const
      intro S
      exact (hpoint S).symm
    _ = Probability.avg (fun U : Fiber => H U.1.1) := he
    _ = _ := by rfl

/-- For a fixed intersection `D' = X ∩ D`, the two-stage carrier sample is uniform on the
corresponding stratum of the global slice, and the denominator estimate of Claim 8.4 bounds
that stratum by the fixed-carrier event. -/
lemma claim81_globalStratum_eventProb_le_fixedCarrierAvg
    {n k d : ℕ} (D D' : Finset (Fin n))
    (hD : D.card = 2 * d) (hD'D : D' ⊆ D)
    (hD'k : D'.card ≤ k) (hdk : 4 * d ≤ k)
    (h2kn : 2 * k ≤ n) (bad : Finset (Fin n) → Prop) :
    let N := (Finset.univ : Finset (Fin n))
    let Fiber := {U : N.powersetCard (2 * k) // D ⊆ U.1}
    Probability.eventProb
        (fun X : {X : N.powersetCard k // X.1 ∩ D = D'} =>
          bad X.1) ≤
      (3 : ℝ) ^ (2 * d) *
        Probability.avg (fun U : Fiber =>
          Probability.eventProb (fun X : U.1.1.powersetCard k => bad X.1)) := by
  classical
  dsimp
  let N := (Finset.univ : Finset (Fin n))
  let i := 2 * k - 2 * d
  let Fiber := {U : N.powersetCard (2 * k) // D ⊆ U.1}
  have hDsub : D ⊆ N := Finset.subset_univ _
  have hdiff : (N \ D).card = n - 2 * d := by
    rw [Finset.card_sdiff_of_subset hDsub, hD]
    simp [N]
  have hi : i ≤ (N \ D).card := by
    dsimp [i]
    rw [hdiff]
    omega
  have hres : k - D'.card ≤ i := by
    have hD'2d : D'.card ≤ 2 * d := by
      calc
        D'.card ≤ D.card := Finset.card_le_card hD'D
        _ = 2 * d := hD
    dsimp [i]
    omega
  have hinner : k ≤ i + D.card := by
    dsimp [i]
    rw [hD]
    omega
  let outer := (N \ D).powersetCard i
  let inner : outer → Type _ := fun S => (S.1 ∪ D).powersetCard k
  let innerStratum : outer → Type _ := fun S =>
    {X : inner S // X.1 ∩ D = D'}
  let OmegaStr := {z : Sigma inner // z.2.1 ∩ D = D'}
  have houterpos : 0 < Fintype.card outer := by
    dsimp [outer]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    exact Nat.choose_pos hi
  let : Nonempty outer := Fintype.card_pos_iff.mp houterpos
  have hinnercard : ∀ S : outer,
      Fintype.card (innerStratum S) = i.choose (k - D'.card) := by
    intro S
    have hSsub : S.1 ⊆ N \ D :=
      (Finset.mem_powersetCard.mp S.2).1
    have hSD : Disjoint S.1 D := by
      rw [Finset.disjoint_left]
      intro x hxS hxD
      exact (Finset.mem_sdiff.mp (hSsub hxS)).2 hxD
    have hSU : D ⊆ S.1 ∪ D := Finset.subset_union_right
    have hstrcard :
        Fintype.card {X : (S.1 ∪ D).powersetCard k // X.1 ∩ D = D'} =
          (((S.1 ∪ D).powersetCard k).filter
            (fun X : Finset (Fin n) => X ∩ D = D')).card := by
      rw [Fintype.card_subtype]
      apply Finset.card_bij (i := fun X _ => X.1)
      · intro X hX
        have hXmem := Finset.mem_filter.mp hX
        exact Finset.mem_filter.mpr ⟨X.2, hXmem.2⟩
      · intro X₁ hX₁ X₂ hX₂ hEq
        exact Subtype.ext hEq
      · intro Y hY
        have hYmem := Finset.mem_filter.mp hY
        refine ⟨⟨Y, hYmem.1⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYmem.2⟩
        · rfl
    have hstr := claim84_stratum_card (S.1 ∪ D) D D' hSU
      hD'D k hD'k
    have hdiffS : ((S.1 ∪ D) \ D).card = i := by
      rw [Finset.union_sdiff_cancel_right hSD]
      exact (Finset.mem_powersetCard.mp S.2).2
    rw [hstrcard, hstr, hdiffS]
  have hinnerpos : 0 < i.choose (k - D'.card) :=
    Nat.choose_pos hres
  let : ∀ S : outer, Nonempty (innerStratum S) := fun S =>
    Fintype.card_pos_iff.mp (by rw [hinnercard S]; exact hinnerpos)
  let innerStratumSigma := Sigma innerStratum
  let e : OmegaStr ≃ innerStratumSigma :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  have hstravg :
      Probability.eventProb (fun z : OmegaStr => bad z.1.2.1) =
        Probability.avg (fun S : outer =>
          Probability.eventProb (fun X : innerStratum S => bad X.1.1)) := by
    calc
      Probability.eventProb (fun z : OmegaStr => bad z.1.2.1) =
          Probability.eventProb (fun z : innerStratumSigma => bad z.2.1.1) := by
        apply Probability.eventProb_equiv e
        intro z
        rfl
      _ = Probability.avg (fun S : outer =>
          Probability.eventProb (fun X : innerStratum S => bad X.1.1)) := by
        unfold Probability.eventProb
        simpa [innerStratumSigma] using
          (Probability.avg_sigma_eq_avg_avg_of_card_eq
            (i.choose (k - D'.card)) hinnercard hinnerpos
            (fun S X => if bad X.1.1 then (1 : ℝ) else 0))
  have hpoint : ∀ S : outer,
      Probability.eventProb (fun X : innerStratum S => bad X.1.1) ≤
        (3 : ℝ) ^ (2 * d) *
          Probability.eventProb (fun X : inner S => bad X.1) := by
    intro S
    have hSsub : S.1 ⊆ N \ D :=
      (Finset.mem_powersetCard.mp S.2).1
    have hSD : Disjoint S.1 D := by
      rw [Finset.disjoint_left]
      intro x hxS hxD
      exact (Finset.mem_sdiff.mp (hSsub hxS)).2 hxD
    have hSU : D ⊆ S.1 ∪ D := Finset.subset_union_right
    have hUcard : (S.1 ∪ D).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hSD,
        (Finset.mem_powersetCard.mp S.2).2, hD]
      omega
    have hdiffS : ((S.1 ∪ D) \ D).card = i := by
      rw [Finset.union_sdiff_cancel_right hSD]
      exact (Finset.mem_powersetCard.mp S.2).2
    have houterS : k - D'.card ≤ ((S.1 ∪ D) \ D).card := by
      rw [hdiffS]
      exact hres
    exact claim84_uniform_stratum_eventProb_le
      (S.1 ∪ D) D D' k d hSU hD'D hUcard hD hdk hD'k houterS bad
  have havgpoint :
      Probability.avg (fun S : outer =>
          Probability.eventProb (fun X : innerStratum S => bad X.1.1)) ≤
        Probability.avg (fun S : outer =>
          (3 : ℝ) ^ (2 * d) *
            Probability.eventProb (fun X : inner S => bad X.1)) :=
    Probability.avg_le_avg hpoint
  have havgpoint' :
      Probability.avg (fun S : outer =>
          (3 : ℝ) ^ (2 * d) *
            Probability.eventProb (fun X : inner S => bad X.1)) =
        (3 : ℝ) ^ (2 * d) *
          Probability.avg (fun S : outer =>
            Probability.eventProb (fun X : inner S => bad X.1)) := by
    rw [Probability.avg_mul_left]
  have hpairall :
      Probability.eventProb
          (fun z : Sigma (fun S : (N \ D).powersetCard i =>
            (S.1 ∪ D).powersetCard k) => bad z.2.1) =
        Probability.avg (fun S : outer =>
          Probability.eventProb (fun X : inner S => bad X.1)) := by
    simpa [outer, inner] using
      (claim84_two_stage_eventProb_eq_avg N D i k hi hinner bad)
  have hpairstr :
      Probability.eventProb
          (fun z : OmegaStr => bad z.1.2.1) =
        Probability.eventProb
          (fun X : {X : N.powersetCard k // X.1 ∩ D = D'} =>
            bad X.1) := by
    simpa [OmegaStr, inner, outer] using
      (claim84_stratum_conditional_uniform N D D' hDsub i k hi hres bad)
  have houterfiber :
      Probability.avg (fun S : outer =>
          Probability.eventProb (fun X : inner S => bad X.1)) =
        Probability.avg (fun U : Fiber =>
          Probability.eventProb (fun X : U.1.1.powersetCard k => bad X.1)) := by
    simpa [outer, inner, Fiber] using
      (claim81_globalCarrierAvg_reindex D hD (by omega)
        (fun V => Probability.eventProb
          (fun X : V.powersetCard k => bad X.1)))
  calc
    Probability.eventProb
          (fun X : {X : N.powersetCard k // X.1 ∩ D = D'} =>
            bad X.1) =
        Probability.eventProb (fun z : OmegaStr => bad z.1.2.1) := hpairstr.symm
    _ = Probability.avg (fun S : outer =>
          Probability.eventProb (fun X : innerStratum S => bad X.1.1)) := hstravg
    _ ≤ Probability.avg (fun S : outer =>
          (3 : ℝ) ^ (2 * d) *
            Probability.eventProb (fun X : inner S => bad X.1)) := havgpoint
    _ = (3 : ℝ) ^ (2 * d) *
          Probability.avg (fun S : outer =>
            Probability.eventProb (fun X : inner S => bad X.1)) := havgpoint'
    _ = (3 : ℝ) ^ (2 * d) *
          Probability.avg (fun U : Fiber =>
            Probability.eventProb (fun X : U.1.1.powersetCard k => bad X.1)) := by
      rw [houterfiber]

/-- The probability of `bad` on the global `k`-slice is at most `3 ^ (2d)` times its average
probability on the `k`-subsets of the `2k`-carriers containing `D`. The proof partitions the
slice by `D' = X ∩ D`. -/
lemma claim81_globalEventProb_le_fixedCarrierAvg
    {n k d : ℕ} (D : Finset (Fin n))
    (hD : D.card = 2 * d) (hdk : 4 * d ≤ k)
    (h2kn : 2 * k ≤ n) (bad : Finset (Fin n) → Prop) :
    Probability.eventProb
        (fun X : (Finset.univ : Finset (Fin n)).powersetCard k => bad X.1) ≤
      (3 : ℝ) ^ (2 * d) *
        Probability.avg (fun U : {U : (Finset.univ : Finset (Fin n)).powersetCard
            (2 * k) // D ⊆ U.1} =>
          Probability.eventProb (fun X : U.1.1.powersetCard k => bad X.1)) := by
  classical
  let N := (Finset.univ : Finset (Fin n))
  let Fiber := {U : N.powersetCard (2 * k) // D ⊆ U.1}
  have hDsub : D ⊆ N := Finset.subset_univ _
  have hdiff : (N \ D).card = n - 2 * d := by
    rw [Finset.card_sdiff_of_subset hDsub, hD]
    simp [N]
  have hi : 2 * k - 2 * d ≤ (N \ D).card := by
    rw [hdiff]
    omega
  obtain ⟨S, hSsub, hScard⟩ :=
    Finset.exists_subset_card_eq (s := N \ D) hi
  have hS : S ∈ (N \ D).powersetCard (2 * k - 2 * d) :=
    Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩
  have hSD : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro x hxS hxD
    exact (Finset.mem_sdiff.mp (hSsub hxS)).2 hxD
  have hUcard : (S ∪ D).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hSD, hScard, hD]
    have h2dk : 2 * d ≤ k := by omega
    omega
  have hU : S ∪ D ∈ N.powersetCard (2 * k) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩
  let : Nonempty Fiber :=
    ⟨⟨⟨S ∪ D, hU⟩, Finset.subset_union_right⟩⟩
  let δ : ℝ := (3 : ℝ) ^ (2 * d) *
    Probability.avg (fun U : Fiber =>
      Probability.eventProb (fun X : U.1.1.powersetCard k => bad X.1))
  let stratum : N.powersetCard k → Finset (Fin n) :=
    fun X => X.1 ∩ D
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact mul_nonneg (by positivity)
      (Probability.avg_nonneg (fun U => Probability.eventProb_nonneg _))
  have hbound :
      Probability.eventProb (fun X : N.powersetCard k => bad X.1) ≤ δ := by
    refine Probability.eventProb_le_of_fiber_card_bound stratum
      (fun X : N.powersetCard k => bad X.1) hδ ?_
    intro b
    let Str := {X : N.powersetCard k // stratum X = b}
    let BadStr := {X : Str // bad X.1.1}
    let AllFiber := {X : N.powersetCard k // stratum X = b}
    let BadFiber := {X : N.powersetCard k //
      stratum X = b ∧ bad X.1}
    let eAll : AllFiber ≃ Str :=
      { toFun := fun X => ⟨X.1, X.2⟩
        invFun := fun X => ⟨X.1, X.2⟩
        left_inv := by intro X; rfl
        right_inv := by intro X; rfl }
    let eBad : BadFiber ≃ BadStr :=
      { toFun := fun X => ⟨⟨X.1, X.2.1⟩, X.2.2⟩
        invFun := fun X => ⟨X.1.1, ⟨X.1.2, X.2⟩⟩
        left_inv := by intro X; rfl
        right_inv := by intro X; rfl }
    have hAllCard : Fintype.card AllFiber = Fintype.card Str :=
      Fintype.card_congr eAll
    have hBadCard : Fintype.card BadFiber = Fintype.card BadStr :=
      Fintype.card_congr eBad
    by_cases hzero : Fintype.card Str = 0
    · have hEmpty : IsEmpty Str := Fintype.card_eq_zero_iff.mp hzero
      have hBadZero : Fintype.card BadStr = 0 := by
        apply Fintype.card_eq_zero_iff.mpr
        exact ⟨fun x => isEmptyElim x.1⟩
      rw [show Fintype.card BadFiber = 0 by rw [hBadCard, hBadZero],
        show Fintype.card AllFiber = 0 by rw [hAllCard, hzero]]
      simp
    · have hpos : 0 < Fintype.card Str := Nat.pos_of_ne_zero hzero
      have hnonempty : Nonempty Str := Fintype.card_pos_iff.mp hpos
      let X0 : Str := Classical.choice hnonempty
      have hDb : b ⊆ D := by
        intro x hx
        have hbEq : X0.1.1 ∩ D = b := by
          simpa [Str, stratum] using X0.2
        have hxinter : x ∈ X0.1.1 ∩ D := by
          rw [hbEq]
          exact hx
        exact (Finset.mem_inter.mp hxinter).2
      have hbk : b.card ≤ k := by
        have hbEq : X0.1.1 ∩ D = b := by
          simpa [Str, stratum] using X0.2
        calc
          b.card = (X0.1.1 ∩ D).card := by rw [hbEq]
          _ ≤ X0.1.1.card :=
            Finset.card_le_card Finset.inter_subset_left
          _ = k := (Finset.mem_powersetCard.mp X0.1.2).2
      have hstr := claim81_globalStratum_eventProb_le_fixedCarrierAvg
        D b hD hDb hbk hdk h2kn bad
      have hprobcard :
          Probability.eventProb (fun X : Str => bad X.1.1) =
            (Fintype.card BadStr : ℝ) / Fintype.card Str := by
        have hdef :
            Fintype.card BadStr =
              ((Finset.univ : Finset Str).filter
                (fun X : Str => bad X.1.1)).card := by
          rw [Fintype.card_subtype]
        rw [Probability.eventProb_eq_filter_card_div, ← hdef]
      have hprob : Probability.eventProb (fun X : Str => bad X.1.1) ≤ δ := by
        simpa [Str, stratum, Fiber, δ] using hstr
      have hposR : (0 : ℝ) < Fintype.card Str := by
        exact_mod_cast hpos
      have hfrac :
          (Fintype.card BadStr : ℝ) / Fintype.card Str ≤ δ := by
        calc
          _ = Probability.eventProb (fun X : Str => bad X.1.1) :=
            hprobcard.symm
          _ ≤ δ := hprob
      have hraw :
          (Fintype.card BadStr : ℝ) ≤ δ * Fintype.card Str :=
        (div_le_iff₀ hposR).mp hfrac
      rw [hBadCard, hAllCard]
      exact hraw
  simpa [δ, Fiber, N] using hbound

set_option maxHeartbeats 1000000 in
/-- **TR26-152 Lemma 8.1 (global from local).** There is `K : ℕ → ℝ` with `K d > 0` such that
for `0 < d`, `0 < k`, `2k ≤ n` and `8d ≤ 2k`: if `f : Slice n k → G` satisfies
`E_U[δ_d(f^(U))] ≤ η` (the average over `2k`-carriers `U`, with `0 < η`), then
`δ_d(f) ≤ K d · η`. The distance `δ_d` is the normalized `claim81SliceDegreeDistance`. -/
theorem claim81_globalFromLocal :
    ∃ K : ℕ → ℝ,
      (∀ d, 0 < K d) ∧
      ∀ (n k d : ℕ) (G : Type*) [AddCommGroup G],
        0 < n → 0 < k → 0 < d → 2 * k ≤ n → 8 * d ≤ 2 * k →
        (f : Slice n k → G) → (η : ℝ) → 0 < η →
        Probability.avg (fun U : claim82Carrier n (2 * k) =>
          claim81SliceDegreeDistance (d := d) (claim81RestrictedFunction f U)) ≤ η →
        claim81SliceDegreeDistance (d := d) f ≤ K d * η := by
  obtain ⟨K2, hK2⟩ := claim81_highDimAgreement_finiteImage
  let K : ℕ → ℝ := fun d =>
    (3 : ℝ) ^ (2 * d) *
      (1 + |K2 d| *
        (2 * (9 : ℝ) ^ d / (((1 : ℝ) / 8) ^ (2 * d))))
  refine ⟨K, ?_, ?_⟩
  · intro d
    dsimp [K]
    positivity
  · intro n k d G _inst hnpos hkpos hdpos h2kn h8d f η hη havg
    have h2dk : 2 * d ≤ k := by omega
    have h2dle : 2 * d ≤ 2 * k := by omega
    have h2dn : 2 * d ≤ n := by omega
    obtain ⟨pFamily, hFamily⟩ := claim81_exists_closestPolynomial_family f
    let g : claim82Carrier n (2 * k) → ℝ := fun U =>
      claim81SliceDegreeDistance (d := d)
        (claim81RestrictedFunction f U)
    have havg_g : Probability.avg g ≤ η := by
      simpa [g] using havg
    obtain ⟨D0, hDgood⟩ :=
      claim81_exists_good_slackCarrier h2kn h2dle g η havg_g
    obtain ⟨σ, hσ⟩ := claim81_exists_suffixPermutation hdpos h2dn D0
    obtain ⟨pFamilyσ, hFamilyσ⟩ :=
      claim81_permutedClosestPolynomial_family f pFamily hFamily σ
    let fσ : Slice n k → G := claim81PermutedFunction σ f
    let D : Finset (Fin n) :=
      claim81_suffixDeletedCarrier (n := n) (d := d) hnpos hdpos
    have hDcard : D.card = 2 * d := by
      dsimp [D, claim81_suffixDeletedCarrier]
      rw [Fin.card_Icc]
      simp
      omega
    have hσD : D0.1.image σ = D := by
      simpa [D, claim81_suffixDeletedCarrier] using hσ
    let Dstd : claim82Carrier n (2 * d) :=
      ⟨D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDcard⟩⟩
    have hσDstd : D0.1.image σ = Dstd.1 := by
      simpa [Dstd] using hσD
    have hDgoodσ :
        Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction fσ V.1)) ≤ η := by
      rw [claim81ConditionalDistanceAvg_perm σ f D0 Dstd hσDstd]
      exact hDgood
    obtain ⟨Lraw, hL⟩ :=
      claim81_assemble_suffixLocalFamily hdpos h2kn h8d pFamilyσ
        (fun U => (hFamilyσ U).1)
    let Lfun : claim82LocalFamily (n - 2 * d) (2 * k - 2 * d) d
        (((↥D → Bool) → G)) :=
      fun S C y => GroupPolynomial.eval (Lraw S C) (fun z i => z i) y
    have hupper := claim81_suffixPhysicalDisagreementAvg_le
      hnpos hdpos h2kn h8d fσ pFamilyσ
      (fun U => (hFamilyσ U).2)
    have hlower := claim81_suffixPhysicalDisagreementAvg_ge
      hnpos hdpos h2kn h8d pFamilyσ
      (fun U => (hFamilyσ U).1) Lraw Lfun (by
        intro S C y
        rfl) hL
    have hphysical :
        Probability.avg
            (fun q : claim82AgreementSample (n - 2 * d)
                (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
              claim81_suffixPhysicalDisagreementEventProb hnpos hdpos h2kn h8d
                pFamilyσ q.1.1 q.1.2.1 q.1.2.2
                ((Finset.mem_filter.mp q.2).2.1)
                ((Finset.mem_filter.mp q.2).2.2)) ≤
          2 * (9 : ℝ) ^ d * η := by
      calc
        _ ≤ 2 * (9 : ℝ) ^ d *
            Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction fσ V.1)) := by
          simpa [D] using hupper
        _ ≤ 2 * (9 : ℝ) ^ d * η :=
          mul_le_mul_of_nonneg_left hDgoodσ (by positivity)
    let c : ℝ := ((1 : ℝ) / 8) ^ (2 * d)
    let gamma : ℝ := 2 * (9 : ℝ) ^ d * η / c
    have hc : 0 < c := by
      dsimp [c]
      positivity
    have hbad :
        Probability.eventProb
            (fun q : claim82AgreementSample (n - 2 * d)
                (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
              claim82Disagreement Lfun q) ≤ gamma := by
      have htmp :
          Probability.eventProb
              (fun q : claim82AgreementSample (n - 2 * d)
                  (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
                claim82Disagreement Lfun q) ≤
            2 * (9 : ℝ) ^ d * η / c := by
        apply (le_div_iff₀ hc).2
        calc
          _ = c * Probability.eventProb
              (fun q : claim82AgreementSample (n - 2 * d)
                  (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
                claim82Disagreement Lfun q) := by ring
          _ ≤ Probability.avg
              (fun q : claim82AgreementSample (n - 2 * d)
                  (2 * k - 2 * d) (3 * (2 * k - 2 * d) / 4) =>
                claim81_suffixPhysicalDisagreementEventProb hnpos hdpos
                  h2kn h8d pFamilyσ q.1.1 q.1.2.1 q.1.2.2
                  ((Finset.mem_filter.mp q.2).2.1)
                  ((Finset.mem_filter.mp q.2).2.2)) := by
            simpa [c] using hlower
          _ ≤ 2 * (9 : ℝ) ^ d * η := hphysical
      simpa [gamma] using htmp
    have hgamma : 0 < gamma := by
      dsimp [gamma]
      positivity
    have hm : 0 < n - 2 * d := by omega
    have hell : 0 < 2 * k - 2 * d := by omega
    have hdell : d ≤ 3 * (2 * k - 2 * d) / 4 := by omega
    have htell : 3 * (2 * k - 2 * d) / 4 < 2 * k - 2 * d := by omega
    have hellm : 2 * k - 2 * d ≤ n - 2 * d := by omega
    obtain ⟨Mfun, hPopular, hbadM⟩ :=
      hK2 (n - 2 * d) (2 * k - 2 * d) d (((↥D → Bool) → G)) hm hell hdpos
        hdell htell hellm gamma hgamma Lfun hbad
    have hrep : ∀ A : {A : Finset (Fin (n - 2 * d)) // A.card ≤ d},
        ∃ p : GroupPolynomial D G,
          p.HasDegreeAtMost (d - A.1.card) ∧
          ∀ y : D → Bool,
            GroupPolynomial.eval p (fun z i => z i) y = Mfun A y := by
      intro A
      obtain ⟨S, C, hSC⟩ := claim81_majority_raw_representative
        (m := n - 2 * d) (ell := 2 * k - 2 * d) (d := d)
        D (by omega) hellm
        Lraw Lfun (by
          intro S C y
          rfl) Mfun hPopular A
      rcases hSC with ⟨hC, hSC⟩
      rcases hL S with ⟨hU, hkn, hcoeff⟩
      exact ⟨Lraw S C,
        by simpa [D, claim81_suffixDeletedCarrier, hC] using (hcoeff C).1, hSC⟩
    choose Mraw hMdegree hMraw using hrep
    have heinj : Function.Injective (claim81_suffixEmbedding (n := n) (d := d)) := by
      intro i j hij
      apply Fin.ext
      simpa [claim81_suffixEmbedding] using congrArg Fin.val hij
    let e : Fin (n - 2 * d) ↪ Fin n :=
      ⟨claim81_suffixEmbedding (n := n) (d := d), heinj⟩
    have hdisjoint :
        Disjoint ((Finset.univ : Finset (Fin (n - 2 * d))).image e) D := by
      rw [Finset.disjoint_left]
      intro x hxE hxD
      rcases Finset.mem_image.mp hxE with ⟨i, hi, rfl⟩
      have hbelow : claim81_suffixEmbedding (n := n) (d := d) i <
          (⟨n - 2 * d, by omega⟩ : Fin n) := by
        change i.val < n - 2 * d
        exact i.isLt
      have hxD' : claim81_suffixEmbedding (n := n) (d := d) i ∈ D := by
        simpa [e] using hxD
      exact (not_lt_of_ge (Finset.mem_Icc.mp (by
        simpa [D, claim81_suffixDeletedCarrier] using hxD')).1) hbelow
    let Mpoly := claim81MajorityPolynomial D e Mraw
    have hMpolyDegree : Mpoly.HasDegreeAtMost d := by
      dsimp [Mpoly]
      exact claim81_majorityPolynomial_hasDegreeAtMost D e Mraw
        hdisjoint hMdegree
    let eUniv : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
      Equiv.ofBijective (fun i : (Finset.univ : Finset (Fin n)) => i.1)
        ⟨(by
          intro i j hij
          apply Subtype.ext
          exact hij),
         (by
          intro i
          exact ⟨⟨i, Finset.mem_univ _⟩, rfl⟩)⟩
    let pMajority : GroupPolynomial (Fin n) G :=
      ⟨Mpoly.terms.map (fun t => (t.1, t.2.image eUniv))⟩
    have hPdegree : pMajority.HasDegreeAtMost d := by
      dsimp [pMajority]
      intro t ht
      rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
      exact (Finset.card_image_of_injective _ eUniv.injective).symm ▸
        hMpolyDegree u hu
    have heUniv : ∀ i : (Finset.univ : Finset (Fin n)), eUniv i = i.1 := by
      intro i
      rfl
    have hP_eval : ∀ x : Slice n k,
            GroupPolynomial.eval pMajority sliceCoordinate x =
              GroupPolynomial.eval Mpoly
            (fun y (i : (Finset.univ : Finset (Fin n))) =>
              sliceCoordinate y i.1) x := by
      intro x
      dsimp [pMajority]
      unfold GroupPolynomial.eval
      induction Mpoly.terms with
      | nil => rfl
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [monomialEval_image_of_coord_eq]
          · exact congrArg (fun z : G =>
              GroupPolynomial.monomialEval
                  (fun y (i : (Finset.univ : Finset (Fin n))) =>
                    sliceCoordinate y i.1) t.1 t.2 x + z) ih
          · intro i hi
            rw [heUniv]
    let bad : Finset (Fin n) → Prop := fun X =>
      if hX : X.card = k then
        fσ ⟨X, hX⟩ ≠ GroupPolynomial.eval pMajority sliceCoordinate ⟨X, hX⟩
      else False
    have hcarrierEvent : ∀ (U : Finset (Fin n)) (hU : U.card = 2 * k),
        Probability.eventProb (fun X : U.powersetCard k => bad X.1) =
          Probability.eventProb (fun x : Slice U.card k =>
            fσ (carrierLiftSlice U rfl x) ≠
              GroupPolynomial.eval pMajority sliceCoordinate
                (carrierLiftSlice U rfl x)) := by
      intro U hU
      let e := claim81_carrierSliceEquiv (k := k) U rfl
      have he := Probability.eventProb_equiv e
        (fun x : Slice U.card k =>
          fσ (carrierLiftSlice U rfl x) ≠
            GroupPolynomial.eval pMajority sliceCoordinate
              (carrierLiftSlice U rfl x))
        (fun X : U.powersetCard k => bad X.1)
        (by
          intro x
          simp [e, bad, claim81_carrierSliceEquiv])
      exact he.symm
    let Hbad : Finset (Fin n) → ℝ := fun U =>
      if hU : U.card = 2 * k then
        Probability.eventProb (fun X : U.powersetCard k => bad X.1)
      else 0
    have hpoint : ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
        Hbad (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D) ≤
          if claim82RestrictionAgreeMajority Lfun S Mfun then
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction fσ
                (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))
          else 1 := by
      intro S
      by_cases hgoodS : claim82RestrictionAgreeMajority Lfun S Mfun
      · rw [ite_eq_left hgoodS]
        rcases hL S with ⟨hU, hkn, hcoeff⟩
        let Uset := S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D
        let Ucar : claim82Carrier n (2 * k) := ⟨Uset, hU⟩
        have hUcard : Uset.card = 2 * k :=
          (Finset.mem_powersetCard.mp hU).2
        have hbridge := hcarrierEvent Uset hUcard
        have hagree := claim81_claim85_majority_agrees_on_carrier
          D Uset e S (by exact Finset.subset_union_right)
          hdisjoint (by rfl) hkn (by omega) (pFamilyσ Ucar)
          (hFamilyσ Ucar).1 Lraw Lfun
            (by
              intro S C y
              rfl)
          hcoeff Mfun Mraw hMraw hgoodS
        have hclosest := claim81_closestPolynomial_eventProb_eq_distance
          (claim81RestrictedFunction fσ Ucar) (pFamilyσ Ucar)
          (hFamilyσ Ucar).2
        have hmono : Hbad Uset ≤
            Probability.eventProb (fun x : Slice Uset.card k =>
              fσ (carrierLiftSlice Uset rfl x) ≠
                GroupPolynomial.eval (pFamilyσ Ucar) sliceCoordinate x) := by
          rw [show Hbad Uset =
              Probability.eventProb (fun X : Uset.powersetCard k => bad X.1) by
                simp [Hbad, hUcard]]
          rw [hbridge]
          apply Probability.eventProb_mono
          intro x hx heq
          apply hx
          have hMaj := hagree x
          have hMaj' :
              GroupPolynomial.eval (pFamilyσ Ucar) sliceCoordinate x =
                GroupPolynomial.eval pMajority sliceCoordinate
                  (carrierLiftSlice Uset rfl x) := by
            exact hMaj.trans (hP_eval (carrierLiftSlice Uset rfl x)).symm
          exact heq.trans hMaj'
        have hclosest' :
            Probability.eventProb (fun x : Slice Uset.card k =>
              fσ (carrierLiftSlice Uset rfl x) ≠
                GroupPolynomial.eval (pFamilyσ Ucar) sliceCoordinate x) =
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction fσ Ucar) := by
          simpa [claim81RestrictedFunction, Ucar] using hclosest
        have hdistU :
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction fσ Ucar) =
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction fσ
                (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S)) := by
          congr 2
        calc
          Hbad Uset ≤
              Probability.eventProb (fun x : Slice Uset.card k =>
                fσ (carrierLiftSlice Uset rfl x) ≠
                  GroupPolynomial.eval (pFamilyσ Ucar) sliceCoordinate x) := hmono
          _ = claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction fσ Ucar) := hclosest'
          _ = claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction fσ
                (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S)) := hdistU
      · rw [ite_eq_right hgoodS]
        have hUcard :
            (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D).card =
              2 * k := by
          simpa [D, claim81_suffixPhysicalCarrier,
            claim81_suffixEmbedding, claim81_suffixDeletedCarrier] using
            (Finset.mem_powersetCard.mp
              (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S).2).2
        rw [show Hbad
            (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D) =
              Probability.eventProb (fun X :
                (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D).powersetCard k =>
                bad X.1) by simp [Hbad, hUcard]]
        exact Probability.eventProb_le_one _
    have hfixed :
        Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
          Probability.eventProb (fun X : V.1.1.powersetCard k => bad X.1)) ≤
        η + |K2 d| * gamma := by
      have hreindex := claim81_suffixCarrierAvg_reindex hdpos h2kn h8d Hbad
      dsimp [D] at hreindex
      have havgpoint := Probability.avg_le_avg hpoint
      let Hdist : Finset (Fin n) → ℝ := fun V =>
        if hV : V.card = 2 * k then
          claim81SliceDegreeDistance (d := d)
            (claim81RestrictedFunction fσ
              ⟨V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hV⟩⟩)
        else 0
      have hreindexDist := claim81_suffixCarrierAvg_reindex hdpos h2kn h8d Hdist
      dsimp [D] at hreindexDist
      have hdistavg :
          Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
            claim81SliceDegreeDistance (d := d)
              (claim81RestrictedFunction fσ
                (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))) ≤ η := by
        have hleft :
            Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction fσ
                  (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))) =
            Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
              Hdist (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D)) := by
          apply congrArg Probability.avg
          funext S
          have hUcard :
              (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D).card =
                2 * k := by
            simpa [D, claim81_suffixPhysicalCarrier,
              claim81_suffixEmbedding, claim81_suffixDeletedCarrier] using
              (Finset.mem_powersetCard.mp
                (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S).2).2
          simp [Hdist, hUcard, claim81_suffixPhysicalCarrier, D]
        have hright :
            Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
              Hdist V.1) =
            Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction fσ V.1)) := by
          apply congrArg Probability.avg
          funext V
          simp [Hdist, (Finset.mem_powersetCard.mp V.1.2).2]
        calc
          _ = Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
                Hdist (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D)) := hleft
          _ = Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
                Hdist V.1) := hreindexDist
          _ = Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
                claim81SliceDegreeDistance (d := d)
                  (claim81RestrictedFunction fσ V.1)) := hright
          _ ≤ η := hDgoodσ
      have hbadM' :
          Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
            if claim82RestrictionAgreeMajority Lfun S Mfun then 0 else 1) ≤
            |K2 d| * gamma := by
        have hprob := hbadM.trans
          (mul_le_mul_of_nonneg_right (le_abs_self (K2 d)) (le_of_lt hgamma))
        have hif :
            Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
              if claim82RestrictionAgreeMajority Lfun S Mfun then 0 else 1) =
              Probability.eventProb (fun S => ¬ claim82RestrictionAgreeMajority Lfun S Mfun) := by
          unfold Probability.eventProb
          apply congrArg Probability.avg
          funext S
          by_cases hS : claim82RestrictionAgreeMajority Lfun S Mfun <;>
            simp [hS]
        calc
          _ = Probability.eventProb
              (fun S => ¬ claim82RestrictionAgreeMajority Lfun S Mfun) := hif
          _ ≤ _ := hprob
      have hsum :
          Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
            (if claim82RestrictionAgreeMajority Lfun S Mfun then
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction fσ
                  (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))
             else 1)) ≤ η + |K2 d| * gamma := by
        have hpt : ∀ S : claim82Carrier (n - 2 * d) (2 * k - 2 * d),
            (if claim82RestrictionAgreeMajority Lfun S Mfun then
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction fσ
                  (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))
             else 1) ≤
              claim81SliceDegreeDistance (d := d)
                (claim81RestrictedFunction fσ
                  (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S)) +
                (if claim82RestrictionAgreeMajority Lfun S Mfun then 0 else 1) := by
          intro S
          by_cases hS : claim82RestrictionAgreeMajority Lfun S Mfun
          · simp [hS]
          · simp [hS]
            have hnonneg :
                0 ≤ claim81SliceDegreeDistance (d := d)
                  (claim81RestrictedFunction fσ
                    (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S)) := by
              unfold claim81SliceDegreeDistance
              positivity
            linarith
        have := Probability.avg_le_avg hpt
        rw [Probability.avg_add] at this
        exact this.trans (add_le_add hdistavg hbadM')
      have hfiberHbad :
          Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
            Probability.eventProb (fun X : V.1.1.powersetCard k => bad X.1)) =
          Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
            Hbad V.1) := by
        apply congrArg Probability.avg
        funext V
        simp [Hbad, (Finset.mem_powersetCard.mp V.1.2).2]
      calc
        _ = Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
              Hbad V.1) := hfiberHbad
        _ = Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
              Hbad (S.1.image (claim81_suffixEmbedding (n := n) (d := d)) ∪ D)) :=
          hreindex.symm
        _ ≤ Probability.avg (fun S : claim82Carrier (n - 2 * d) (2 * k - 2 * d) =>
              if claim82RestrictionAgreeMajority Lfun S Mfun then
                claim81SliceDegreeDistance (d := d)
                  (claim81RestrictedFunction fσ
                    (claim81_suffixPhysicalCarrier hnpos hdpos h2kn h8d S))
              else 1) := havgpoint
        _ ≤ η + |K2 d| * gamma := hsum
    let N := (Finset.univ : Finset (Fin n))
    have hglobal := claim81_globalEventProb_le_fixedCarrierAvg D hDcard
      (by omega) h2kn bad
    have hglobal' :
        Probability.eventProb (fun x : Slice n k =>
          fσ x ≠ GroupPolynomial.eval pMajority sliceCoordinate x) ≤
          (3 : ℝ) ^ (2 * d) * (η + |K2 d| * gamma) := by
      calc
        _ = Probability.eventProb
            (fun X : N.powersetCard k => bad X.1) := by
          let eGlobal : Slice n k ≃ N.powersetCard k :=
            { toFun := fun x =>
                ⟨x.1, Finset.mem_powersetCard.mpr
                  ⟨Finset.subset_univ _, x.2⟩⟩
              invFun := fun X =>
                ⟨X.1, (Finset.mem_powersetCard.mp X.2).2⟩
              left_inv := by intro x; rfl
              right_inv := by intro X; rfl }
          have he := Probability.eventProb_equiv eGlobal
            (fun x : Slice n k =>
              fσ x ≠ GroupPolynomial.eval pMajority sliceCoordinate x)
            (fun X : N.powersetCard k => bad X.1)
            (by
              intro x
              simp [eGlobal, bad])
          exact he
        _ ≤ (3 : ℝ) ^ (2 * d) *
            Probability.avg (fun V : {V : claim82Carrier n (2 * k) // D ⊆ V.1} =>
              Probability.eventProb (fun X : V.1.1.powersetCard k => bad X.1)) := hglobal
        _ ≤ (3 : ℝ) ^ (2 * d) * (η + |K2 d| * gamma) :=
          mul_le_mul_of_nonneg_left hfixed (by positivity)
    have hdistσ := claim81SliceDegreeDistance_le_eventProb_of_degree
      fσ pMajority hPdegree
    have hdist : claim81SliceDegreeDistance (d := d) f ≤
        (3 : ℝ) ^ (2 * d) * (η + |K2 d| * gamma) := by
      rw [← claim81SliceDegreeDistance_perm σ f]
      exact hdistσ.trans hglobal'
    dsimp [K, gamma, c] at hdist ⊢
    calc
      claim81SliceDegreeDistance (d := d) f ≤
          (3 : ℝ) ^ (2 * d) *
            (η + |K2 d| *
              (2 * (9 : ℝ) ^ d * η / (((1 : ℝ) / 8) ^ (2 * d)))) := by
        simpa [mul_div_assoc] using hdist
      _ = K d * η := by
        dsimp [K]
        ring

end
end Slice.LowDegreeTest
