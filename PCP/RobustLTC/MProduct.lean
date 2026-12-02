import PCP.RobustLTC.Product
import PCP.RobustLTC.Proximity
import PCP.RobustLTC.SelfImprove

/-!
# The m-Product Tester

This file proves Theorem 2.6 (the m-Product Tester) of Ben-Sasson–Sudan, *Robust Locally Testable
Codes and Products of Codes*: for `m = k + 1 ≥ 3`, the axis-parallel product tester
`Product.axisProductGraph n k` with local code the `k`-wise tensor code of `M` is
`2^{-14} ((d-1)/n)^{2m}`-robust (`mProduct_soundness`).

The local views of `axisProductGraph` are words on `Fin (n^k)`, while the proximity argument of
`PCP.RobustLTC.Proximity` works with plane views indexed by the axes other than a fixed axis `b`.
Most of the file relates the two indexings: the local tensor code `axisLocalTensorCode M`,
distances to it, threshold errors and closest codewords all agree after reindexing. It also shows
that the Tanner code of the tester is the `m`-wise tensor code
(`mem_axisProductTesterCode_iff_tensorCode`).
-/

namespace PCP.RobustLTC
section
namespace MProduct

open Product
open Proximity
open NTensor
open SelfImprove

noncomputable section

/-- The bijection from the `k` free coordinates of an axis-parallel view with fixed axis `b` to
the axes other than `b`, along `finSuccAboveEquiv b`. -/
def axisPlaneCoordinateEquiv {n k : ℕ} (b : Fin (k + 1)) :
    (Fin k → Fin n) ≃ (∀ _j : {j // j ≠ b}, Fin n) :=
  Equiv.piCongrLeft (fun _ : {j // j ≠ b} => Fin n) (finSuccAboveEquiv b)

/-- A word on `Fin (n^k)` (a local view of the product tester) read as a function on `k`-tuples
via `tupleIndexEquiv`. -/
def axisLocalWord {F : Type*} {n k : ℕ}
    (x : Fin (n ^ k) → F) : (Fin k → Fin n) → F :=
  fun z => x ((tupleIndexEquiv n k).symm z)

/-- A local view of the product tester at fixed axis `b`, read as a word on the axes other than
`b` (the plane view indexing of `PCP.RobustLTC.Proximity`). -/
def axisPlaneWord {F : Type*} {n k : ℕ} (b : Fin (k + 1))
    (x : Fin (n ^ k) → F) : PlaneWord (F := F) (k + 1) n b :=
  fun z => axisLocalWord x (fun a => z (finSuccAboveEquiv b a))

/-- Reindex a word along a finite equivalence of coordinate domains. -/
def reindexWord {A B F : Type*} (e : A ≃ B) (x : A → F) : B → F :=
  fun y => x (e.symm y)

/-- The bijection from `Fin (n^k)` to the coordinate tuples on the axes other than `b`. -/
def axisPlaneDomainEquiv {n k : ℕ} (b : Fin (k + 1)) :
    Fin (n ^ k) ≃ (∀ _j : {j // j ≠ b}, Fin n) :=
  (tupleIndexEquiv n k).trans (axisPlaneCoordinateEquiv b)

theorem axisPlaneWord_eq_reindexWord {F : Type*} {n k : ℕ}
    (b : Fin (k + 1)) (x : Fin (n ^ k) → F) :
    axisPlaneWord b x = reindexWord (axisPlaneDomainEquiv b) x := by
  rfl

/-- Distance to a nonempty finite code is invariant under reindexing both the
word and the code along a coordinate equivalence. -/
theorem distanceToCode_reindex_eq
    {A B F : Type*} [Fintype A] [Fintype B] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq F]
    (e : A ≃ B) (C : Set (B → F)) (hC : C.Nonempty) (x : A → F) :
    distanceToCode {y : A → F | reindexWord e y ∈ C} x =
      distanceToCode C (reindexWord e x) := by
  classical
  have hpre : ({y : A → F | reindexWord e y ∈ C}).Nonempty := by
    rcases hC with ⟨y, hy⟩
    refine ⟨reindexWord e.symm y, ?_⟩
    change (fun z => y (e (e.symm z))) ∈ C
    simpa using hy
  obtain ⟨y, hy, hxmin⟩ := exists_closest_word hpre
  have hxy :
      relativeDistance (reindexWord e x) (reindexWord e y) =
        relativeDistance x y := by
    change relativeDistance (fun z => x (e.symm z))
        (fun z => y (e.symm z)) = relativeDistance x y
    exact relativeDistance_comp_equiv e.symm x y
  have hyC : reindexWord e y ∈ C := hy
  have hle₁ : distanceToCode C (reindexWord e x) ≤
      distanceToCode {y : A → F | reindexWord e y ∈ C} x := by
    calc
      distanceToCode C (reindexWord e x) ≤
          relativeDistance (reindexWord e x) (reindexWord e y) :=
        distanceToCode_le hyC
      _ = relativeDistance x y := hxy
      _ = distanceToCode {y : A → F | reindexWord e y ∈ C} x := hxmin.symm
  obtain ⟨z, hz, hmin⟩ := exists_closest_word hC
  let zpre : A → F := reindexWord e.symm z
  have hzpre : zpre ∈ {y : A → F | reindexWord e y ∈ C} := by
    change reindexWord e zpre ∈ C
    change (fun q => z (e (e.symm q))) ∈ C
    simpa using hz
  have hxz :
      relativeDistance x zpre =
        relativeDistance (reindexWord e x) z := by
    have hxcomp :
        (fun q => reindexWord e x (e q)) = x := by
      funext q
      simp [reindexWord]
    calc
      relativeDistance x (fun q => z (e q)) =
          relativeDistance (fun q => reindexWord e x (e q))
            (fun q => z (e q)) := by rw [hxcomp]
      _ = relativeDistance (reindexWord e x) z :=
        relativeDistance_comp_equiv e (reindexWord e x) z
  have hle₂ : distanceToCode {y : A → F | reindexWord e y ∈ C} x ≤
      distanceToCode C (reindexWord e x) := by
    calc
      distanceToCode {y : A → F | reindexWord e y ∈ C} x ≤
          relativeDistance x zpre := distanceToCode_le hzpre
      _ = relativeDistance (reindexWord e x) z := hxz
      _ = distanceToCode C (reindexWord e x) := hmin.symm
  exact le_antisymm hle₂ hle₁

/-- The `k`-wise tensor code of `M`, as a code on `Fin (n^k)`: the words that, read as functions on
`k`-tuples, lie in the tensor code. -/
def axisLocalTensorCode {F K : Type*} [Field F] [Fintype K]
    {n k : ℕ} (M : Matrix K (Fin n) F) :
    Set (Fin (n ^ k) → F) :=
  {x | axisLocalWord x ∈ NTensor.tensorCode (fun _ : Fin k => M)}

/-- If `M` has full row rank and distinct codewords of its code are at distance at least `d`, then
distinct words of `axisLocalTensorCode M` on `Fin (n^k)` are at distance at least `d^k`. -/
theorem axisLocalTensorCode_minDistance
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n k d : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    {x y : Word (Fin (n ^ k)) F}
    (hx : x ∈ axisLocalTensorCode M) (hy : y ∈ axisLocalTensorCode M)
    (hxy : x ≠ y) :
    d ^ k ≤ hammingDistance x y := by
  change axisLocalWord x ∈ NTensor.tensorCode (fun _ : Fin k => M) at hx
  change axisLocalWord y ∈ NTensor.tensorCode (fun _ : Fin k => M) at hy
  have hxy' : axisLocalWord x ≠ axisLocalWord y := by
    intro h
    apply hxy
    funext q
    have hq := congrFun h (tupleIndexEquiv n k q)
    simpa [axisLocalWord] using hq
  have hprod := tensorCode_hammingDistance_ge_prod
    (fun _ : Fin k => M) (fun _ => hM) (fun _ : Fin k => d)
    (fun _ {u v} hu hv huv => hd hu hv huv) hx hy hxy'
  have hdist := hammingDistance_comp_equiv (tupleIndexEquiv n k)
    (axisLocalWord x) (axisLocalWord y)
  have hxyx :
      (fun q => axisLocalWord x ((tupleIndexEquiv n k) q)) = x := by
    funext q
    simp [axisLocalWord]
  have hxyy :
      (fun q => axisLocalWord y ((tupleIndexEquiv n k) q)) = y := by
    funext q
    simp [axisLocalWord]
  have hdist' :
      hammingDistance x y = hammingDistance (axisLocalWord x) (axisLocalWord y) := by
    simpa only [hxyx, hxyy] using hdist
  calc
    d ^ k = ∏ _ : Fin k, d := by simp [Finset.prod_const]
    _ ≤ hammingDistance (axisLocalWord x) (axisLocalWord y) := hprod
    _ = hammingDistance x y := hdist'.symm


/-- For every fixed axis `b`, a word on `Fin (n^k)` lies in `axisLocalTensorCode M` iff its plane
reading `axisPlaneWord b x` lies in the plane code `planeCode M b`. -/
theorem axisLocalTensorCode_mem_iff_plane
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K]
    {n k : ℕ} (M : Matrix K (Fin n) F) (b : Fin (k + 1))
    (x : Fin (n ^ k) → F) :
    x ∈ axisLocalTensorCode M ↔ axisPlaneWord b x ∈ planeCode M b := by
  classical
  unfold axisLocalTensorCode axisPlaneWord axisLocalWord planeCode
  constructor
  · intro hx
    change axisLocalWord x ∈ NTensor.tensorCode (fun _ : Fin k => M) at hx
    simpa [axisPlaneWord, axisLocalWord] using
      (tensorCode_comp_axisEquiv (K := K) (N := Fin n)
        (A := Fin k) (B := {j // j ≠ b}) M
        (finSuccAboveEquiv b) hx)
  · intro hx
    change axisPlaneWord b x ∈
      NTensor.tensorCode (fun _ : {j // j ≠ b} => M) at hx
    have h := tensorCode_comp_axisEquiv (K := K) (N := Fin n)
      (A := {j // j ≠ b}) (B := Fin k) M
      (finSuccAboveEquiv b).symm hx
    simpa [axisPlaneWord, axisLocalWord] using h

/-- The slice of `r` at axis `b` and value `i`, read as a plane word, is the plane view
`planeView b i r`. -/
theorem axisPlaneWord_axisProductSlice_eq_planeView
    {F : Type*} {n k : ℕ} (r : AxisLeft n k → F)
    (b : Fin (k + 1)) (i : Fin n) :
    axisPlaneWord b (axisProductSlice n k r b i) =
      planeView b i r := by
  funext z
  change r (axisInsertion b i
      ((tupleIndexEquiv n k)
        ((tupleIndexEquiv n k).symm (fun a => z (finSuccAboveEquiv b a))))) =
    r ((Equiv.piSplitAt b (fun _ : Fin (k + 1) => Fin n)).symm (i, z))
  rw [Equiv.apply_symm_apply]
  congr 1
  funext j
  by_cases hj : j = b
  · subst j
    simp [axisInsertion, Equiv.piSplitAt_symm_apply]
  · let a := (finSuccAboveEquiv b).symm ⟨j, hj⟩
    have he : finSuccAboveEquiv b a = ⟨j, hj⟩ := by
      exact (finSuccAboveEquiv b).apply_symm_apply ⟨j, hj⟩
    have ha : b.succAbove a = j := by
      have hv := congrArg Subtype.val he
      simpa only [finSuccAboveEquiv_apply] using hv
    calc
      axisInsertion b i (fun a => z (finSuccAboveEquiv b a)) j =
          axisInsertion b i (fun a => z (finSuccAboveEquiv b a))
            (b.succAbove a) := by rw [ha]
      _ = z (finSuccAboveEquiv b a) := by simp [axisInsertion]
      _ = z ⟨j, hj⟩ := by rw [he]
      _ = ((Equiv.piSplitAt b (fun _ : Fin (k + 1) => Fin n)).symm
          (i, z)) j := by simp [Equiv.piSplitAt_symm_apply, hj]

/-- The distance of the tester's local view at `(b, i)` from `axisLocalTensorCode M` equals the
distance of the plane view `planeView b i r` from `planeCode M b`. -/
theorem axisLocalDistance_eq_planeDistance
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K]
    {n k : ℕ} (M : Matrix K (Fin n) F)
    (r : AxisLeft n k → F) (b : Fin (k + 1)) (i : Fin n) :
    distanceToCode (axisLocalTensorCode M)
        (axisProductSlice n k r b i) =
      distanceToCode (planeCode M b) (planeView b i r) := by
  let e := axisPlaneDomainEquiv (n := n) (k := k) b
  have hcode :
      {y : Word (Fin (n ^ k)) F | reindexWord e y ∈ planeCode M b} =
        axisLocalTensorCode M := by
    ext y
    constructor
    · intro hy
      apply (axisLocalTensorCode_mem_iff_plane M b y).2
      rw [axisPlaneWord_eq_reindexWord]
      exact hy
    · intro hy
      have hy' := (axisLocalTensorCode_mem_iff_plane M b y).1 hy
      rw [axisPlaneWord_eq_reindexWord] at hy'
      exact hy'
  have hdist := distanceToCode_reindex_eq e (planeCode M b)
    ⟨0, zero_mem_planeCode M b⟩ (axisProductSlice n k r b i)
  calc
    distanceToCode (axisLocalTensorCode M)
        (axisProductSlice n k r b i) =
        distanceToCode {y : Word (Fin (n ^ k)) F |
          reindexWord e y ∈ planeCode M b}
          (axisProductSlice n k r b i) := by rw [hcode]
    _ = distanceToCode (planeCode M b)
        (reindexWord e (axisProductSlice n k r b i)) := hdist
    _ = distanceToCode (planeCode M b) (planeView b i r) := by
      rw [← axisPlaneWord_eq_reindexWord]
      rw [axisPlaneWord_axisProductSlice_eq_planeView]

/-- The threshold error (the fraction of right vertices whose local distance exceeds `τ`) is the
same for the product tester's local views and for the plane views. -/
theorem thresholdError_axisLocal_eq_plane
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K]
    {n k : ℕ} (M : Matrix K (Fin n) F)
    (r : AxisLeft n k → F) (τ : ℝ) :
    thresholdError
        (fun v : AxisRight n k =>
          distanceToCode (axisLocalTensorCode M)
            (OrderedBipartiteGraph.view (axisProductGraph n k) r v)) τ =
      thresholdError
        (fun v : PlaneVertex (k + 1) n =>
          distanceToCode (planeCode M v.1)
            (planeView v.1 v.2 r)) τ := by
  unfold thresholdError
  congr 1
  funext v
  rcases v with ⟨b, i⟩
  change (if τ < distanceToCode (axisLocalTensorCode M)
      (axisProductSlice n k r b i) then (1 : ℝ) else 0) =
    if τ < distanceToCode (planeCode M b) (planeView b i r) then 1 else 0
  rw [axisLocalDistance_eq_planeDistance]

/-- Every local view of the product tester has a closest codeword in `axisLocalTensorCode M`: there
is an assignment `c'` of codewords to right vertices whose distance to each view equals the
view's distance to the code. -/
theorem exists_axisLocal_closest_assignment
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K]
    {n k : ℕ} (M : Matrix K (Fin n) F) (r : AxisLeft n k → F) :
    ∃ c' : AxisRight n k → Word (Fin (n ^ k)) F,
      (∀ v, c' v ∈ axisLocalTensorCode M) ∧
      (∀ v, distanceToCode (axisLocalTensorCode M)
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) =
        relativeDistance
          (OrderedBipartiteGraph.view (axisProductGraph n k) r v) (c' v)) := by
  classical
  obtain ⟨c, hc⟩ := exists_closest_plane_assignment M r
  let c' : AxisRight n k → Word (Fin (n ^ k)) F :=
    fun v => reindexWord (axisPlaneDomainEquiv v.1).symm (c v.1 v.2)
  refine ⟨c', ?_, ?_⟩
  · intro v
    rcases v with ⟨b, i⟩
    apply (axisLocalTensorCode_mem_iff_plane M b
      (c' (b, i))).2
    rw [axisPlaneWord_eq_reindexWord]
    change (fun z => c b i
      ((axisPlaneDomainEquiv b) ((axisPlaneDomainEquiv b).symm z))) ∈
        planeCode M b
    simpa using (hc b i).1
  · intro v
    rcases v with ⟨b, i⟩
    let e := axisPlaneDomainEquiv (n := n) (k := k) b
    have hcode :
        {y : Word (Fin (n ^ k)) F | reindexWord e y ∈ planeCode M b} =
          axisLocalTensorCode M := by
      ext y
      constructor
      · intro hy
        apply (axisLocalTensorCode_mem_iff_plane M b y).2
        rw [axisPlaneWord_eq_reindexWord]
        exact hy
      · intro hy
        have hy' := (axisLocalTensorCode_mem_iff_plane M b y).1 hy
        rw [axisPlaneWord_eq_reindexWord] at hy'
        exact hy'
    have hdist := distanceToCode_reindex_eq e (planeCode M b)
      ⟨0, zero_mem_planeCode M b⟩ (axisProductSlice n k r b i)
    have hrel := relativeDistance_comp_equiv e
      (reindexWord e (axisProductSlice n k r b i)) (c b i)
    change distanceToCode (axisLocalTensorCode M)
        (axisProductSlice n k r b i) =
      relativeDistance (axisProductSlice n k r b i) (c' (b, i))
    calc
      distanceToCode (axisLocalTensorCode M)
          (axisProductSlice n k r b i) =
          distanceToCode {y : Word (Fin (n ^ k)) F |
            reindexWord e y ∈ planeCode M b}
            (axisProductSlice n k r b i) := by rw [hcode]
      _ = distanceToCode (planeCode M b)
          (reindexWord e (axisProductSlice n k r b i)) := hdist
      _ = distanceToCode (planeCode M b)
          (planeView b i r) := by
        rw [← axisPlaneWord_eq_reindexWord]
        rw [axisPlaneWord_axisProductSlice_eq_planeView]
      _ = relativeDistance (planeView b i r) (c b i) := (hc b i).2
      _ = relativeDistance (axisProductSlice n k r b i) (c' (b, i)) := by
        rw [← axisPlaneWord_axisProductSlice_eq_planeView]
        rw [axisPlaneWord_eq_reindexWord]
        change relativeDistance (reindexWord e
            (axisProductSlice n k r b i)) (c b i) =
          relativeDistance (axisProductSlice n k r b i)
            (reindexWord e.symm (c b i))
        calc
          relativeDistance (reindexWord e
              (axisProductSlice n k r b i)) (c b i) =
              relativeDistance
                (fun q => reindexWord e
                  (axisProductSlice n k r b i) (e q))
                (fun q => c b i (e q)) := hrel.symm
          _ = relativeDistance (axisProductSlice n k r b i)
              (reindexWord e.symm (c b i)) := by
            congr 1
            · funext q
              simp [reindexWord]

/-- The coordinate assignment for a line in the plane with fixed axis `b`. -/
def planeFixedCoord {m n : ℕ} {a b : Fin m} (hab : a ≠ b)
    (z : ∀ _j : {j // j ≠ a}, Fin n) : Fin n :=
  z ⟨b, fun hba => hab hba.symm⟩

/-- The remaining coordinates for that line inside the `b`-plane. -/
def planeAxisCoords {m n : ℕ} {a b : Fin m} (hab : a ≠ b)
    (z : ∀ _j : {j // j ≠ a}, Fin n) :
    (∀ _j : {j : {j // j ≠ b} // j ≠ ⟨a, hab⟩}, Fin n) :=
  fun j => z ⟨j.1.1, fun hja => j.2 (Subtype.ext hja)⟩

/-- A line of a plane view is the same line as the corresponding global
axis-parallel slice. -/
theorem planeAxisSlice_eq_axisSlice
    {F : Type*} {m n : ℕ} (r : (Fin m → Fin n) → F)
    (a b : Fin m) (hab : a ≠ b)
    (z : ∀ _j : {j // j ≠ a}, Fin n) :
    NTensor.axisSlice ⟨a, hab⟩ (planeAxisCoords hab z)
        (planeView b (planeFixedCoord hab z) r) =
      NTensor.axisSlice a z r := by
  funext x
  change r ((Equiv.piSplitAt b (fun _ : Fin m => Fin n)).symm
      (planeFixedCoord hab z,
        (Equiv.piSplitAt ⟨a, hab⟩
          (fun _ : {j // j ≠ b} => Fin n)).symm (x, planeAxisCoords hab z))) =
    r ((Equiv.piSplitAt a (fun _ : Fin m => Fin n)).symm (x, z))
  congr 1
  funext j
  by_cases hjb : j = b
  · subst j
    simp [planeFixedCoord,
      Equiv.piSplitAt_symm_apply, Ne.symm hab]
  · by_cases hja : j = a
    · subst j
      simp [planeFixedCoord,
        Equiv.piSplitAt_symm_apply, hab]
    · have hj : (⟨j, hjb⟩ : {j // j ≠ b}) ≠ ⟨a, hab⟩ := by
        intro heq
        exact hja (congrArg Subtype.val heq)
      simp [planeFixedCoord, planeAxisCoords,
        Equiv.piSplitAt_symm_apply, hjb, hja, hj]

/-- For `k ≥ 1` and `M` of full row rank, the Tanner code of the `(k+1)`-axis product tester with
local code `axisLocalTensorCode M` is the `(k+1)`-wise tensor code of `M`. -/
theorem mem_axisProductTesterCode_iff_tensorCode
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n k : ℕ} (hk : 1 ≤ k) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (r : Word (Fin (k + 1) → Fin n) F) :
    r ∈ axisProductTesterCode n k (axisLocalTensorCode M) ↔
      r ∈ NTensor.tensorCode (fun _ : Fin (k + 1) => M) := by
  constructor
  · intro hr
    rw [mem_axisProductTesterCode_iff] at hr
    apply (NTensor.tensorCode_iff_axisSlices
      (M := fun _ : Fin (k + 1) => M)
      (hM := fun _ => hM)).2
    intro a z
    have hne : ∃ b : Fin (k + 1), a ≠ b := by
      by_cases ha : a = 0
      · refine ⟨⟨1, Nat.lt_succ_of_le hk⟩, ?_⟩
        intro h
        have hv : (0 : ℕ) = 1 := by
          simpa using congrArg Fin.val (ha.symm.trans h)
        exact Nat.zero_ne_one hv
      · exact ⟨0, ha⟩
    obtain ⟨b, hab⟩ := hne
    have hplane := (axisLocalTensorCode_mem_iff_plane M b
      (axisProductSlice n k r b (planeFixedCoord hab z))).mp
      (hr b (planeFixedCoord hab z))
    rw [axisPlaneWord_axisProductSlice_eq_planeView] at hplane
    change planeView b (planeFixedCoord hab z) r ∈
      NTensor.tensorCode (fun _ : {j // j ≠ b} => M) at hplane
    have hline :
        NTensor.axisSlice ⟨a, hab⟩ (planeAxisCoords hab z)
            (planeView b (planeFixedCoord hab z) r) ∈
          Tensor.generatorCode M := by
      exact NTensor.axisSlice_mem_generatorCode
        ⟨a, hab⟩ (planeAxisCoords hab z)
        (fun _ : {j // j ≠ b} => M) hplane
    rw [planeAxisSlice_eq_axisSlice r a b hab z] at hline
    exact hline
  · intro hr
    rw [mem_axisProductTesterCode_iff]
    intro b i
    apply (axisLocalTensorCode_mem_iff_plane M b
      (axisProductSlice n k r b i)).2
    rw [axisPlaneWord_axisProductSlice_eq_planeView]
    exact pointSlice_mem_tensorCode
      (fun _ : Fin (k + 1) => M) (fun _ => hM) hr b i

set_option maxHeartbeats 1000000 in
/-- Theorem 2.6 (the m-Product Tester) of Ben-Sasson–Sudan, for `m = k + 1`. Let `M` have full row
rank, distinct codewords of its code be at distance at least `d`, `k ≥ 2`, `2 ≤ n`, `1 < d ≤ n`,
and `7/8 ≤ d^k / n^k`. Then with `α = 2^{-14} ((d-1)/n)^{2(k+1)}`, `0 ≤ α` and every word `r`
satisfies `α · δ(r, C^{k+1}) ≤ ρ`, where `ρ` is its expected local distance under
`axisProductGraph n k`.

If `α ≤ ρ` the bound is immediate. Otherwise at most a `√ρ` fraction of the local views are
farther than `√ρ` from the local code (`soundnessError_le_sqrt_of_expectedRobustness`), the
tensor proximity lemma (Lemma 3.2) gives a tensor codeword close to `r`, and the counting step of
Lemma 3.4 (`relativeDistance_le_eight_expectedRobustness`) bounds its distance by `8ρ`. -/
theorem mProduct_soundness
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n k d : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hk : 2 ≤ k) (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hdegree : (7 : ℝ) / 8 ≤
      ((d ^ k : ℕ) : ℝ) / ((n ^ k : ℕ) : ℝ)) :
    let α : ℝ :=
      (2 : ℝ)⁻¹ ^ 14 *
        (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * (k + 1))
    0 ≤ α ∧
      ∀ r : Word (AxisLeft n k) F,
        α * distanceToCode
          (tannerProduct (axisProductGraph n k)
            (axisLocalTensorCode M)) r ≤
          expectedRobustness (axisProductGraph n k)
            (axisLocalTensorCode M) r := by
  dsimp
  let q : ℝ := ((d - 1 : ℕ) : ℝ) / (n : ℝ)
  let α : ℝ := (2 : ℝ)⁻¹ ^ 14 * q ^ (2 * (k + 1))
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  let : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let : Nonempty (Fin (n ^ k)) := ⟨⟨0, by positivity⟩⟩
  let : Nonempty (AxisRight n k) :=
    ⟨(⟨0, Nat.zero_lt_succ k⟩, ⟨0, hn0⟩)⟩
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_le_one : q ≤ 1 := by
    apply (div_le_iff₀ hnR).2
    norm_num
    exact_mod_cast (show d ≤ n + 1 by omega)
  have hqpow : 0 ≤ q ^ (k + 1) := by
    exact pow_nonneg hq0 _
  have hpow_le_one : q ^ (2 * (k + 1)) ≤ 1 := by
    exact pow_le_one₀ hq0 hq_le_one
  have hα : 0 ≤ α := by
    dsimp [α]
    exact mul_nonneg (by positivity) (pow_nonneg hq0 _)
  have h8α : 8 * α ≤ 1 := by
    dsimp [α]
    have hpow_nonneg : 0 ≤ q ^ (2 * (k + 1)) := pow_nonneg hq0 _
    have hconst : (8 : ℝ) * (2 : ℝ)⁻¹ ^ 14 ≤ 1 := by norm_num
    calc
      8 * ((2 : ℝ)⁻¹ ^ 14 * q ^ (2 * (k + 1))) =
          (8 * (2 : ℝ)⁻¹ ^ 14) * q ^ (2 * (k + 1)) := by ring
      _ ≤ 1 * q ^ (2 * (k + 1)) :=
        mul_le_mul_of_nonneg_right hconst hpow_nonneg
      _ ≤ 1 := by simpa using hpow_le_one
  have hzeroLocal : (0 : Word (Fin (n ^ k)) F) ∈ axisLocalTensorCode M := by
    change axisLocalWord (0 : Word (Fin (n ^ k)) F) ∈
      NTensor.tensorCode (fun _ : Fin k => M)
    refine ⟨0, ?_⟩
    funext q'
    simp [NTensor.tensorEval, axisLocalWord]
  refine ⟨hα, ?_⟩
  intro r
  let ρ : ℝ := expectedRobustness
    (axisProductGraph n k) (axisLocalTensorCode M) r
  have hρ : 0 ≤ ρ := by
    dsimp [ρ, expectedRobustness]
    exact Probability.avg_nonneg (fun v => distanceToCode_nonneg _ _)
  have hρ_le_one : ρ ≤ 1 := by
    dsimp [ρ, expectedRobustness]
    calc
      Probability.avg (fun v : AxisRight n k =>
          distanceToCode (axisLocalTensorCode M)
            (OrderedBipartiteGraph.view (axisProductGraph n k) r v)) ≤
          Probability.avg (fun _ : AxisRight n k => (1 : ℝ)) :=
        Probability.avg_le_avg (fun v =>
          calc
            distanceToCode (axisLocalTensorCode M)
                (OrderedBipartiteGraph.view (axisProductGraph n k) r v) ≤
              relativeDistance
                (OrderedBipartiteGraph.view (axisProductGraph n k) r v) 0 :=
              distanceToCode_le hzeroLocal
            _ ≤ 1 := relativeDistance_le_one_of_nonempty _ 0)
      _ = 1 := Probability.avg_const 1
  by_cases hhigh : α ≤ ρ
  · let zeroGlobal : Word (AxisLeft n k) F := 0
    have hzeroGlobal : zeroGlobal ∈
        axisProductTesterCode n k (axisLocalTensorCode M) := by
      rw [mem_axisProductTesterCode_iff]
      intro b i
      have hzslice :
          axisProductSlice n k zeroGlobal b i =
            (0 : Word (Fin (n ^ k)) F) := by
        funext z
        simp [zeroGlobal, axisProductSlice, axisInsertion]
      rw [hzslice]
      exact hzeroLocal
    have hdist_le_one :
        distanceToCode
            (axisProductTesterCode n k (axisLocalTensorCode M)) r ≤ 1 := by
      calc
        distanceToCode
            (axisProductTesterCode n k (axisLocalTensorCode M)) r ≤
            relativeDistance r zeroGlobal := distanceToCode_le hzeroGlobal
        _ ≤ 1 := relativeDistance_le_one_of_nonempty r zeroGlobal
    calc
      α * distanceToCode
          (axisProductTesterCode n k (axisLocalTensorCode M)) r ≤
          α * 1 := mul_le_mul_of_nonneg_left hdist_le_one hα
      _ = α := by ring
      _ ≤ ρ := hhigh
      _ = expectedRobustness
          (axisProductGraph n k) (axisLocalTensorCode M) r := by rfl
  · have hρ_ltα : ρ < α := lt_of_not_ge hhigh
    have hρa : ρ ≤ α := le_of_lt hρ_ltα
    have hsqrtρ_le_sqrtα :
        Real.sqrt ρ ≤ Real.sqrt α := Real.sqrt_le_sqrt hρa
    have hsqrtα :
        Real.sqrt α = (1 / 128 : ℝ) * q ^ (k + 1) := by
      have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα
      have htarget :
          ((1 / 128 : ℝ) * q ^ (k + 1)) ^ 2 = α := by
        dsimp [α]
        rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega,
          pow_add]
        norm_num
        ring
      have hsqrt_nonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg _
      have htarget_nonneg :
          0 ≤ (1 / 128 : ℝ) * q ^ (k + 1) := by positivity
      nlinarith
    have hsqrtρ_le_q :
        Real.sqrt ρ ≤ (1 / 128 : ℝ) * q ^ (k + 1) := by
      rw [← hsqrtα]
      exact hsqrtρ_le_sqrtα
    have hsmall :
        Real.sqrt ρ + 2 * Real.sqrt ρ ≤
          (1 / 12 : ℝ) *
            (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k + 1) := by
      calc
        Real.sqrt ρ + 2 * Real.sqrt ρ = 3 * Real.sqrt ρ := by ring
        _ ≤ 3 * ((1 / 128 : ℝ) * q ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hsqrtρ_le_q (by norm_num)
        _ ≤ (1 / 12 : ℝ) * q ^ (k + 1) := by nlinarith
        _ = (1 / 12 : ℝ) *
            (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k + 1) := by rfl
    obtain ⟨cplane, hcplane⟩ :=
      exists_closest_plane_assignment M r
    have hc : ∀ j i, cplane j i ∈ planeCode M j :=
      fun j i => (hcplane j i).1
    have hclosest : ∀ j i,
        distanceToCode (planeCode M j) (planeView j i r) =
          relativeDistance (planeView j i r) (cplane j i) :=
      fun j i => (hcplane j i).2
    have hthreshold :
        thresholdError
            (fun v : PlaneVertex (k + 1) n =>
              distanceToCode (planeCode M v.1)
                (planeView v.1 v.2 r)) (Real.sqrt ρ) ≤
          Real.sqrt ρ := by
      rw [← thresholdError_axisLocal_eq_plane M r (Real.sqrt ρ)]
      simpa [soundnessError, ρ] using
        (soundnessError_le_sqrt_of_expectedRobustness
          (axisProductGraph n k) (axisLocalTensorCode M) r)
    have hτle : Real.sqrt ρ ≤ 1 := by
      have hsqrtρ_sq : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt hρ
      have hsqrtρ_nonneg : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
      nlinarith
    obtain ⟨s, hs, hrel⟩ :=
      exists_tensorCodeword_close_of_thresholdError_le_final
        M d hM hd r (Real.sqrt ρ) (Real.sqrt ρ)
        cplane hc hclosest (by omega) hn0 hd1 hdn
        (Real.sqrt_nonneg ρ) hτle (Real.sqrt_nonneg ρ) hthreshold hsmall
    obtain ⟨c', hc', hclosest'⟩ :=
      exists_axisLocal_closest_assignment M r
    have hk1 : 1 ≤ k := by omega
    have hsprod :
        s ∈ axisProductTesterCode n k (axisLocalTensorCode M) := by
      apply (mem_axisProductTesterCode_iff_tensorCode hk1 M hM s).2
      exact hs
    have hsC :
        s ∈ tannerProduct (axisProductGraph n k)
          (axisLocalTensorCode M) := by
      simpa [axisProductTesterCode, tannerProduct] using hsprod
    have hmin :
        ∀ x y : Word (Fin (n ^ k)) F,
          x ∈ axisLocalTensorCode M → y ∈ axisLocalTensorCode M →
          x ≠ y → d ^ k ≤ hammingDistance x y := by
      intro x y hx hy hxy
      exact axisLocalTensorCode_minDistance M hM hd hx hy hxy
    have hq_le_ratio : q ≤ (d : ℝ) / (n : ℝ) := by
      dsimp [q]
      apply div_le_div_of_nonneg_right
      · exact_mod_cast (Nat.sub_le d 1)
      · positivity
    have hqpow_ratio :
        q ^ k ≤ ((d : ℝ) / (n : ℝ)) ^ k := by gcongr
    have hab :
        ((n : ℝ) / (d : ℝ)) * ((d : ℝ) / (n : ℝ)) = 1 := by
      field_simp [ne_of_gt hdR, ne_of_gt hnR]
    have hprod :
        ((n : ℝ) / (d : ℝ)) ^ k * q ^ k ≤ 1 := by
      calc
        ((n : ℝ) / (d : ℝ)) ^ k * q ^ k ≤
            ((n : ℝ) / (d : ℝ)) ^ k *
              ((d : ℝ) / (n : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hqpow_ratio (by positivity)
        _ = 1 := by rw [← mul_pow, hab, one_pow]
    have hmain :
        ((n : ℝ) / (d : ℝ)) ^ k * q ^ (k + 1) ≤ 1 := by
      rw [pow_succ]
      calc
        ((n : ℝ) / (d : ℝ)) ^ k * (q ^ k * q) =
            (((n : ℝ) / (d : ℝ)) ^ k * q ^ k) * q := by ring
        _ ≤ 1 * q := mul_le_mul_of_nonneg_right hprod hq0
        _ ≤ 1 := by simpa using hq_le_one
    have hδbound :
        16 * ((n : ℝ) / (d : ℝ)) ^ k *
            (Real.sqrt ρ + Real.sqrt ρ) ≤ (1 / 4 : ℝ) := by
      have hstep :
          ((n : ℝ) / (d : ℝ)) ^ k * Real.sqrt ρ ≤
            ((n : ℝ) / (d : ℝ)) ^ k *
              ((1 / 128 : ℝ) * q ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hsqrtρ_le_q (by positivity)
      calc
        16 * ((n : ℝ) / (d : ℝ)) ^ k *
              (Real.sqrt ρ + Real.sqrt ρ) =
            32 * (((n : ℝ) / (d : ℝ)) ^ k * Real.sqrt ρ) := by ring
        _ ≤ 32 * (((n : ℝ) / (d : ℝ)) ^ k *
              ((1 / 128 : ℝ) * q ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = (1 / 4 : ℝ) *
              (((n : ℝ) / (d : ℝ)) ^ k * q ^ (k + 1)) := by ring
        _ ≤ (1 / 4 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hmain (by norm_num)
        _ = 1 / 4 := by ring
    have hδ : relativeDistance r s ≤ 1 / 4 := by
      calc
        relativeDistance r s ≤
            16 * ((n : ℝ) / (d : ℝ)) ^ k *
              (Real.sqrt ρ + Real.sqrt ρ) := hrel
        _ ≤ 1 / 4 := hδbound
    have hself :=
      relativeDistance_le_eight_expectedRobustness
        r s c' hk hn hdn hdegree hsC hc' hclosest' hmin hδ
    have hdist :
        distanceToCode
            (axisProductTesterCode n k (axisLocalTensorCode M)) r ≤
          relativeDistance r s := distanceToCode_le hsprod
    have h8ρ : 8 * α * ρ ≤ ρ := by
      calc
        8 * α * ρ ≤ 1 * ρ :=
          mul_le_mul_of_nonneg_right h8α hρ
        _ = ρ := by ring
    calc
      α * distanceToCode
          (axisProductTesterCode n k (axisLocalTensorCode M)) r ≤
          α * relativeDistance r s :=
        mul_le_mul_of_nonneg_left hdist hα
      _ ≤ α * (8 * ρ) :=
        mul_le_mul_of_nonneg_left hself hα
      _ = 8 * α * ρ := by ring
      _ ≤ ρ := h8ρ
      _ = expectedRobustness
          (axisProductGraph n k) (axisLocalTensorCode M) r := by rfl

end
end MProduct
end
end PCP.RobustLTC
