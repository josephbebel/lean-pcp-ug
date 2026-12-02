import UniqueGames.KMS.Encoding.Enumeration

/-!
# KMS: concrete finite scans

This file gives finite, executable forms of several pieces of the computational representation of
the KMS reduction.  Regularity bounds the ambient variable count by the equation count, so the
explicit source table is polynomial-sized.  Linear algebra over `F₂` on local subspaces is done by
exhaustive scans over explicit generator sets: a greedy independent subfamily, coordinates on it,
and coefficient tables of functionals with prescribed restrictions.  On top of these, the 1-to-1
and 2-to-2 constraint maps of the global-block game are computed by scanning the finite joint spans
(`globalBlockGameConstraintCodeFromScan`), and are shown equal to the canonical constraints.  The
Biased Long Code (BLC) cloud predicate is an exhaustive finite scan over two cloud coordinates.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

noncomputable section

open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open OuterPoints
open PCP.BGHSV05
open SourceEncoding
open UniqueGames.KMS.TransitiveGame Boolean Grassmann

/-! ## Regular source-table width -/

/-- A regular `3`-Lin source has no more variables than equations. -/
theorem bundledThreeLin_variableCount_le_equationCount
    (I : BundledThreeLin) : I.n ≤ I.m := by
  have hcard : ∀ e : Fin I.m,
      (I.inst.vars e).card =
        ∑ i : Fin I.n, if i ∈ I.inst.vars e then 1 else 0 := by
    intro e
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp
  have hkey :
      ∑ _e : Fin I.m, 3 = ∑ _i : Fin I.n, 5 := by
    calc
      ∑ _e : Fin I.m, 3 = ∑ e : Fin I.m, (I.inst.vars e).card :=
        Finset.sum_congr rfl (fun e _ => (I.inst.card_vars e).symm)
      _ = ∑ e : Fin I.m, ∑ i : Fin I.n,
          (if i ∈ I.inst.vars e then 1 else 0) :=
        Finset.sum_congr rfl (fun e _ => hcard e)
      _ = ∑ i : Fin I.n, ∑ e : Fin I.m,
          (if i ∈ I.inst.vars e then 1 else 0) := Finset.sum_comm
      _ = ∑ i : Fin I.n,
          (Finset.univ.filter fun e : Fin I.m => i ∈ I.inst.vars e).card :=
        Finset.sum_congr rfl (fun i _ => (Finset.card_filter _ _).symm)
      _ = ∑ _i : Fin I.n, 5 :=
        Finset.sum_congr rfl (fun i _ => I.regular.degree i)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hkey
  omega

theorem bundledThreeLin_sourceBitCount_le_quadratic
    (I : BundledThreeLin) :
    threeLinTableBitCount I.n I.m ≤ I.m * (I.m + 1) := by
  unfold threeLinTableBitCount
  exact Nat.mul_le_mul_left I.m
    (Nat.add_le_add_right (bundledThreeLin_variableCount_le_equationCount I) 1)

/-! ## Local-characteristic generator scan -/

/-- The local vectors whose entries in the local characteristic table `bits` are true.  The span of
this set is the decoded local subspace; no basis is chosen. -/
def localSubspaceDecodedVectors
    (k : ℕ) (bits : LocalSubspaceBitString k) :
    Finset (Fin (3 * k) → F2) := by
  exact (Finset.univ : Finset (Fin (3 * k) → F2)).filter
    (fun x => bits (vectorEncode (3 * k) x) = true)

theorem subspaceDecode_eq_span_localSubspaceDecodedVectors
    (k : ℕ) (bits : LocalSubspaceBitString k) :
    subspaceDecode bits =
      Submodule.span F2 (localSubspaceDecodedVectors k bits : Set (Fin (3 * k) → F2)) := by
  unfold subspaceDecode
  congr 1
  ext x
  simp [localSubspaceDecodedVectors]

theorem localSubspaceDecodedVectors_card_le
    (k : ℕ) (bits : LocalSubspaceBitString k) :
    (localSubspaceDecodedVectors k bits).card ≤ 2 ^ (3 * k) := by
  unfold localSubspaceDecodedVectors
  calc
    ((Finset.univ : Finset (Fin (3 * k) → F2)).filter
        (fun x => bits (vectorEncode (3 * k) x) = true)).card ≤
        (Finset.univ : Finset (Fin (3 * k) → F2)).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ (3 * k) := by
      simp

/-- The images in `Fin I.n → F2` of the local vectors of `bits`, under the embedding of the local
coordinates of the tuple `U`; they span the decoded ambient subspace. -/
def localSubspaceAmbientGenerators
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k) :
    Finset (Fin I.n → F2) :=
  (localSubspaceDecodedVectors k bits).image
    (fun x => localSubspaceToAmbientLinearMap I hU x)

theorem localSubspaceAmbientGenerators_card_le
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k) :
    (localSubspaceAmbientGenerators I hU bits).card ≤ 2 ^ (3 * k) := by
  unfold localSubspaceAmbientGenerators
  exact le_trans Finset.card_image_le
    (localSubspaceDecodedVectors_card_le k bits)

theorem localSubspaceDecodeToAmbient_eq_span_generators
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k) :
    localSubspaceDecodeToAmbient I hU bits =
      Submodule.span F2
        (localSubspaceAmbientGenerators I hU bits : Set (Fin I.n → F2)) := by
  unfold localSubspaceDecodeToAmbient
  rw [subspaceDecode_eq_span_localSubspaceDecodedVectors, Submodule.map_span]
  congr 1
  ext y
  simp [localSubspaceAmbientGenerators]

/-! ## Finite rank from a generator table -/

/-- Decide linear independence by enumerating all coefficient functions over `F₂`. -/
def generatorFamilyIndependent?
    {n : ℕ} (s : Finset (Fin n → F2)) : Bool :=
  decide (∀ c : s → F2,
    (∑ v : s, c v • (v : Fin n → F2)) = 0 → ∀ v : s, c v = 0)

theorem generatorFamilyIndependent?_iff
    {n : ℕ} (s : Finset (Fin n → F2)) :
    generatorFamilyIndependent? s = true ↔
      LinearIndependent F2 (fun v : s => (v : Fin n → F2)) := by
  classical
  simpa [generatorFamilyIndependent?] using
    (Fintype.linearIndependent_iff (R := F2)
      (v := fun v : s => (v : Fin n → F2))).symm

/-- The maximum cardinality of an independent subfamily of a finite generator set. -/
def generatorSpanRank
    {n : ℕ} (s : Finset (Fin n → F2)) : ℕ :=
  (s.powerset.filter (fun t => generatorFamilyIndependent? t = true)).sup Finset.card

theorem generatorSpanRank_eq_finrank_span
    {n : ℕ} (s : Finset (Fin n → F2)) :
    generatorSpanRank s =
      Module.finrank F2 (Submodule.span F2 (s : Set (Fin n → F2))) := by
  apply Nat.le_antisymm
  · unfold generatorSpanRank
    apply Finset.sup_le
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have ht_subset : t ⊆ s := Finset.mem_powerset.mp ht'.1
    have ht_independent :
        LinearIndependent F2 (fun v : t => (v : Fin n → F2)) :=
      generatorFamilyIndependent?_iff t |>.1 ht'.2
    let b : t → Submodule.span F2 (s : Set (Fin n → F2)) :=
      fun v => ⟨(v : Fin n → F2), Submodule.subset_span (ht_subset v.property)⟩
    have hb_independent : LinearIndependent F2 b := by
      apply LinearIndependent.of_comp (Submodule.span F2 (s : Set (Fin n → F2))).subtype
      simpa [b, Function.comp_def] using ht_independent
    simpa only [Fintype.card_coe] using hb_independent.fintype_card_le_finrank
  · obtain ⟨b, hb_subset, hb_span, hb_independent⟩ :=
      exists_linearIndependent F2 (s : Set (Fin n → F2))
    let hb_finite : b.Finite :=
      (Set.toFinite (s : Set (Fin n → F2))).subset hb_subset
    let t : Finset (Fin n → F2) := hb_finite.toFinset
    let _ : Fintype b := hb_finite.fintype
    have ht_subset : t ⊆ s := by
      intro v hv
      exact hb_subset (hb_finite.mem_toFinset.mp hv)
    have ht_independent :
        LinearIndependent F2 (fun v : t => (v : Fin n → F2)) := by
      let f : t → b := fun v => ⟨v, hb_finite.mem_toFinset.mp v.property⟩
      have hf : Function.Injective f := by
        intro v w h
        have hvw : (v : Fin n → F2) = (w : Fin n → F2) :=
          congrArg (fun z : b => (z : Fin n → F2)) h
        exact Subtype.ext hvw
      have hcomp := hb_independent.comp f hf
      simpa [f, Function.comp_def] using hcomp
    have ht_mem : t ∈
        s.powerset.filter (fun u => generatorFamilyIndependent? u = true) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr ht_subset,
        generatorFamilyIndependent?_iff t |>.2 ht_independent⟩
    have ht_card : t.card =
        Module.finrank F2 (Submodule.span F2 (s : Set (Fin n → F2))) := by
      calc
        t.card = Fintype.card b := by
          dsimp [t]
          exact hb_finite.card_toFinset
        _ = Module.finrank F2 (Submodule.span F2 b) := by
          symm
          have hrange : Set.range (fun v : b => (v : Fin n → F2)) = b := by
            ext v
            constructor
            · rintro ⟨w, rfl⟩
              exact w.property
            · intro hv
              exact ⟨⟨v, hv⟩, rfl⟩
          have hfin := finrank_span_eq_card hb_independent
          rw [hrange] at hfin
          simpa only [Set.fintypeCard_eq_ncard] using hfin
        _ = Module.finrank F2 (Submodule.span F2 (s : Set (Fin n → F2))) := by
          rw [hb_span]
    rw [← ht_card]
    exact Finset.le_sup ht_mem

/-! ## Explicit greedy independent subfamilies -/

/-- The finite coordinate used to order local generators without enumerating ambient vectors. -/
def generatorVectorCode {n : ℕ} (v : Fin n → F2) : Fin (2 ^ n) :=
  vectorEncode n v

/-- The total order on vectors by their code `generatorVectorCode`. -/
def generatorVectorLE {n : ℕ} (v w : Fin n → F2) : Prop :=
  generatorVectorCode v ≤ generatorVectorCode w

theorem generatorVectorLE_antisymm
    {n : ℕ} : Std.Antisymm (@generatorVectorLE n) := by
  exact ⟨fun v w hvw hwv => by
    have hcode : generatorVectorCode v = generatorVectorCode w := le_antisymm hvw hwv
    apply_fun vectorDecode n at hcode
    simpa [generatorVectorCode] using hcode⟩

theorem generatorVectorLE_trans
    {n : ℕ} : IsTrans (Fin n → F2) (@generatorVectorLE n) := by
  exact ⟨fun _ _ _ hvw hwz => le_trans hvw hwz⟩

theorem generatorVectorLE_total
    {n : ℕ} : Std.Total (@generatorVectorLE n) := by
  exact ⟨fun v w => le_total (generatorVectorCode v) (generatorVectorCode w)⟩

/-- Sort a finite generator set by its explicit mixed-radix vector code. -/
def orderedGeneratorList
    {n : ℕ} (s : Finset (Fin n → F2)) : List (Fin n → F2) := by
  let _ : DecidableRel (@generatorVectorLE n) := fun v w => by
    change Decidable (generatorVectorCode v ≤ generatorVectorCode w)
    infer_instance
  let _ : IsTrans (Fin n → F2) (@generatorVectorLE n) := generatorVectorLE_trans
  let _ : Std.Antisymm (@generatorVectorLE n) := generatorVectorLE_antisymm
  let _ : Std.Total (@generatorVectorLE n) := generatorVectorLE_total
  exact s.sort generatorVectorLE

theorem orderedGeneratorList_toFinset
    {n : ℕ} (s : Finset (Fin n → F2)) :
    (orderedGeneratorList s).toFinset = s := by
  unfold orderedGeneratorList
  let _ : DecidableRel (@generatorVectorLE n) := fun v w => by
    change Decidable (generatorVectorCode v ≤ generatorVectorCode w)
    infer_instance
  let _ : IsTrans (Fin n → F2) (@generatorVectorLE n) := generatorVectorLE_trans
  let _ : Std.Antisymm (@generatorVectorLE n) := generatorVectorLE_antisymm
  let _ : Std.Total (@generatorVectorLE n) := generatorVectorLE_total
  exact Finset.sort_toFinset s generatorVectorLE

/-- Greedily retain a generator exactly when it preserves linear independence. -/
def greedyIndependentGeneratorSet
    {n : ℕ} (s : Finset (Fin n → F2)) : Finset (Fin n → F2) :=
  List.foldl
    (fun acc v =>
      if generatorFamilyIndependent? (insert v acc) = true then insert v acc else acc)
    ∅ (orderedGeneratorList s)

theorem greedyIndependentGeneratorSet_linearIndependent
    {n : ℕ} (s : Finset (Fin n → F2)) :
    LinearIndependent F2
      (fun v : greedyIndependentGeneratorSet s => (v : Fin n → F2)) := by
  classical
  let step : Finset (Fin n → F2) → (Fin n → F2) → Finset (Fin n → F2) :=
    fun acc v =>
      if generatorFamilyIndependent? (insert v acc) = true then insert v acc else acc
  have hfold : ∀ (xs : List (Fin n → F2)) (acc : Finset (Fin n → F2)),
        LinearIndependent F2 (fun v : acc => (v : Fin n → F2)) →
        LinearIndependent F2
          (fun v : (List.foldl step acc xs : Finset (Fin n → F2)) =>
            (v : Fin n → F2)) := by
    intro xs
    induction xs with
    | nil =>
        intro acc hacc
        simpa [List.foldl] using hacc
    | cons v xs ih =>
        intro acc hacc
        change LinearIndependent F2
          (fun w : (List.foldl step (step acc v) xs : Finset (Fin n → F2)) =>
            (w : Fin n → F2))
        by_cases hv : generatorFamilyIndependent? (insert v acc) = true
        · have hinsert : LinearIndependent F2
              (fun w : (insert v acc : Finset (Fin n → F2)) =>
                (w : Fin n → F2)) :=
            generatorFamilyIndependent?_iff (insert v acc) |>.1 hv
          have hstep : step acc v = insert v acc := by
            simp [step, hv]
          rw [hstep]
          exact ih (insert v acc) hinsert
        · have hstep : step acc v = acc := by
            simp [step, hv]
          rw [hstep]
          exact ih acc hacc
  have hempty : LinearIndependent F2
      (fun v : (∅ : Finset (Fin n → F2)) => (v : Fin n → F2)) :=
    linearIndependent_empty_type
  simpa [greedyIndependentGeneratorSet, step] using
    hfold (orderedGeneratorList s) ∅ hempty

theorem greedyIndependentGeneratorSet_span_eq
    {n : ℕ} (s : Finset (Fin n → F2)) :
    Submodule.span F2 (greedyIndependentGeneratorSet s : Set (Fin n → F2)) =
      Submodule.span F2 (s : Set (Fin n → F2)) := by
  classical
  let step : Finset (Fin n → F2) → (Fin n → F2) → Finset (Fin n → F2) :=
    fun acc v =>
      if generatorFamilyIndependent? (insert v acc) = true then insert v acc else acc
  have hfold : ∀ (xs : List (Fin n → F2)) (acc : Finset (Fin n → F2)),
      LinearIndependent F2 (fun v : acc => (v : Fin n → F2)) →
        LinearIndependent F2
          (fun v : (List.foldl step acc xs : Finset (Fin n → F2)) =>
            (v : Fin n → F2)) ∧
        Submodule.span F2
            ((List.foldl step acc xs : Finset (Fin n → F2)) : Set (Fin n → F2)) =
          Submodule.span F2 ((acc ∪ xs.toFinset : Finset (Fin n → F2)) : Set (Fin n → F2)) := by
    intro xs
    induction xs with
    | nil =>
        intro acc hacc
        have hLI : LinearIndependent F2
            (fun w : (List.foldl step acc [] : Finset (Fin n → F2)) =>
              (w : Fin n → F2)) := by
          simpa [List.foldl] using hacc
        have hspan : Submodule.span F2
              ((List.foldl step acc [] : Finset (Fin n → F2)) : Set (Fin n → F2)) =
            Submodule.span F2
              ((acc ∪ ([] : List (Fin n → F2)).toFinset : Finset (Fin n → F2)) :
                Set (Fin n → F2)) := by
          simp [List.foldl]
        exact ⟨hLI, hspan⟩
    | cons v xs ih =>
        intro acc hacc
        change
          (LinearIndependent F2
              (fun w : (List.foldl step (step acc v) xs : Finset (Fin n → F2)) =>
                (w : Fin n → F2)) ∧
            Submodule.span F2
                ((List.foldl step (step acc v) xs : Finset (Fin n → F2)) :
                  Set (Fin n → F2)) =
              Submodule.span F2
                ((acc ∪ (v :: xs).toFinset : Finset (Fin n → F2)) :
                  Set (Fin n → F2)))
        by_cases hv : generatorFamilyIndependent? (insert v acc) = true
        · have hinsert : LinearIndependent F2
              (fun w : (insert v acc : Finset (Fin n → F2)) =>
                (w : Fin n → F2)) :=
            generatorFamilyIndependent?_iff (insert v acc) |>.1 hv
          obtain ⟨hLI, hspan⟩ := ih (insert v acc) hinsert
          have hstep : step acc v = insert v acc := by
            simp [step, hv]
          have hsets :
              insert v acc ∪ xs.toFinset = acc ∪ (v :: xs).toFinset := by
            ext w
            simp
          rw [hstep]
          refine ⟨hLI, ?_⟩
          rw [← hsets]
          exact hspan
        · have haccOn : LinearIndepOn F2 id (acc : Set (Fin n → F2)) := by
            change LinearIndependent F2 (fun w : (acc : Set (Fin n → F2)) => (w : Fin n → F2))
            exact (linearIndependent_equiv' (R := F2) acc.equivToSet
              (f := fun w : (acc : Set (Fin n → F2)) => (w : Fin n → F2))
              (g := fun w : acc => (w : Fin n → F2)) (by rfl)).1 hacc
          have hv_mem : v ∈ Submodule.span F2 (acc : Set (Fin n → F2)) := by
            by_contra hv_not_mem
            apply hv
            have hinsertOn :
                LinearIndepOn F2 id (insert v (acc : Set (Fin n → F2))) := by
              apply (linearIndepOn_id_insert_iff (K := F2)
                (a := v) (s := (acc : Set (Fin n → F2)))).2
              exact ⟨haccOn, fun hv_acc => False.elim (hv_not_mem hv_acc)⟩
            have hinsertOn' : LinearIndepOn F2 id
                ((insert v acc : Finset (Fin n → F2)) : Set (Fin n → F2)) := by
              have hset :
                  ((insert v acc : Finset (Fin n → F2)) : Set (Fin n → F2)) =
                    insert v (acc : Set (Fin n → F2)) := by
                ext w
                simp
              rw [hset]
              exact hinsertOn
            change LinearIndependent F2
                (fun w : ((insert v acc : Finset (Fin n → F2)) : Set (Fin n → F2)) =>
                  (w : Fin n → F2)) at hinsertOn'
            have hinsert : LinearIndependent F2
                (fun w : (insert v acc : Finset (Fin n → F2)) =>
                  (w : Fin n → F2)) :=
              (linearIndependent_equiv' (R := F2) (insert v acc).equivToSet
                (f := fun w : ((insert v acc : Finset (Fin n → F2)) : Set (Fin n → F2)) =>
                  (w : Fin n → F2))
                (g := fun w : (insert v acc : Finset (Fin n → F2)) =>
                  (w : Fin n → F2)) (by rfl)).2 hinsertOn'
            exact generatorFamilyIndependent?_iff (insert v acc) |>.2 hinsert
          obtain ⟨hLI, hspan⟩ := ih acc hacc
          have hstep : step acc v = acc := by
            simp [step, hv]
          have hv_mem' : v ∈
              Submodule.span F2 ((acc ∪ xs.toFinset : Finset (Fin n → F2)) :
                Set (Fin n → F2)) :=
            (Submodule.span_mono (by
              intro w hw
              exact Finset.mem_union_left _ hw)) hv_mem
          have hspan_insert :
              Submodule.span F2
                  ((insert v (acc ∪ xs.toFinset) : Finset (Fin n → F2)) :
                    Set (Fin n → F2)) =
                Submodule.span F2
                  ((acc ∪ xs.toFinset : Finset (Fin n → F2)) : Set (Fin n → F2)) := by
            rw [show ((insert v (acc ∪ xs.toFinset) : Finset (Fin n → F2)) : Set (Fin n → F2)) =
                insert v ((acc ∪ xs.toFinset : Finset (Fin n → F2)) : Set (Fin n → F2)) by
                  simp]
            exact Submodule.span_insert_eq_span hv_mem'
          have hsets :
              acc ∪ (v :: xs).toFinset = insert v (acc ∪ xs.toFinset) := by
            ext w
            simp
          rw [hstep]
          refine ⟨hLI, ?_⟩
          calc
            Submodule.span F2
                ((List.foldl step acc xs : Finset (Fin n → F2)) : Set (Fin n → F2)) =
                Submodule.span F2
                  ((acc ∪ xs.toFinset : Finset (Fin n → F2)) : Set (Fin n → F2)) := hspan
            _ = Submodule.span F2
                ((insert v (acc ∪ xs.toFinset) : Finset (Fin n → F2)) :
                  Set (Fin n → F2)) := hspan_insert.symm
            _ = Submodule.span F2
                ((acc ∪ (v :: xs).toFinset : Finset (Fin n → F2)) :
                  Set (Fin n → F2)) := by rw [hsets]
  have hempty : LinearIndependent F2
      (fun v : (∅ : Finset (Fin n → F2)) => (v : Fin n → F2)) :=
    linearIndependent_empty_type
  have hfinal := hfold (orderedGeneratorList s) ∅ hempty
  rw [orderedGeneratorList_toFinset] at hfinal
  simpa [greedyIndependentGeneratorSet, step] using hfinal.2

/-! ## Coordinate evaluation on the extracted basis -/

/-- Evaluate a finite coefficient function on an extracted independent generator family. -/
def generatorCombinationLinearMap
    {n : ℕ} (b : Finset (Fin n → F2)) :
    (b → F2) →ₗ[F2] (Fin n → F2) :=
  Fintype.linearCombination F2 (fun v : b => (v : Fin n → F2))

theorem generatorCombinationLinearMap_injective
    {n : ℕ} (b : Finset (Fin n → F2))
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2))) :
    Function.Injective (generatorCombinationLinearMap b) := by
  exact hb.fintypeLinearCombination_injective

theorem generatorCombinationLinearMap_range
    {n : ℕ} (b : Finset (Fin n → F2)) :
    LinearMap.range (generatorCombinationLinearMap b) =
      Submodule.span F2 (b : Set (Fin n → F2)) := by
  have hrange : Set.range (fun v : b => (v : Fin n → F2)) =
      (b : Set (Fin n → F2)) := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact w.property
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  rw [show generatorCombinationLinearMap b =
      Fintype.linearCombination F2 (fun v : b => (v : Fin n → F2)) by rfl]
  rw [Fintype.range_linearCombination, hrange]

theorem greedyGeneratorCombinationLinearMap_range
    {n : ℕ} (s : Finset (Fin n → F2)) :
    LinearMap.range
        (generatorCombinationLinearMap (greedyIndependentGeneratorSet s)) =
      Submodule.span F2 (s : Set (Fin n → F2)) := by
  rw [generatorCombinationLinearMap_range]
  exact greedyIndependentGeneratorSet_span_eq s

/-! ## Exhaustive coordinate lookup -/

/-- Compare a finite generator combination with a target vector coordinate by coordinate. -/
def generatorCombinationCoordinateCheck?
    {n : ℕ} (b : Finset (Fin n → F2)) (c : b → F2) (x : Fin n → F2) : Bool :=
  decide (∀ i : Fin n, (generatorCombinationLinearMap b c) i = x i)

theorem generatorCombinationCoordinateCheck?_iff
    {n : ℕ} (b : Finset (Fin n → F2)) (c : b → F2) (x : Fin n → F2) :
    generatorCombinationCoordinateCheck? b c x = true ↔
      generatorCombinationLinearMap b c = x := by
  simp only [generatorCombinationCoordinateCheck?, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    rw [h]

/-- Coefficient functions whose finite combination evaluates to a prescribed vector. -/
def generatorCombinationCandidates
    {n : ℕ} (b : Finset (Fin n → F2)) (x : Fin n → F2) :
    Finset (b → F2) :=
  (Finset.univ : Finset (b → F2)).filter
    (fun c => generatorCombinationCoordinateCheck? b c x = true)

/-- Select the first coefficient function surviving the finite combination scan.

The default value is used only for vectors outside the generated span. -/
def generatorCombinationCoordinates
    {n : ℕ} (b : Finset (Fin n → F2)) (x : Fin n → F2) : b → F2 :=
  (generatorCombinationCandidates b x).toList.head!

theorem generatorCombinationCandidates_card_le
    {n : ℕ} (b : Finset (Fin n → F2)) (x : Fin n → F2) :
    (generatorCombinationCandidates b x).card ≤ 2 ^ b.card := by
  unfold generatorCombinationCandidates
  calc
    ((Finset.univ : Finset (b → F2)).filter
        (fun c => generatorCombinationCoordinateCheck? b c x = true)).card ≤
        (Finset.univ : Finset (b → F2)).card := Finset.card_filter_le _ _
    _ = Fintype.card (b → F2) := by simp
    _ = 2 ^ b.card := by simp

theorem generatorCombinationCoordinates_mem_candidates
    {n : ℕ} (b : Finset (Fin n → F2)) (x : Fin n → F2)
    (hx : x ∈ LinearMap.range (generatorCombinationLinearMap b)) :
    generatorCombinationCoordinates b x ∈ generatorCombinationCandidates b x := by
  classical
  have hnonempty : (generatorCombinationCandidates b x).Nonempty := by
    rcases hx with ⟨c, rfl⟩
    apply Finset.filter_nonempty_iff.mpr
    exact ⟨c, Finset.mem_univ _, by simp [generatorCombinationCoordinateCheck?]⟩
  change (generatorCombinationCandidates b x).toList.head! ∈
    generatorCombinationCandidates b x
  exact Finset.mem_toList.mp (List.head!_mem_self hnonempty.toList_ne_nil)

theorem generatorCombinationCoordinates_eval_of_mem_range
    {n : ℕ} (b : Finset (Fin n → F2)) (x : Fin n → F2)
    (hx : x ∈ LinearMap.range (generatorCombinationLinearMap b)) :
    generatorCombinationLinearMap b (generatorCombinationCoordinates b x) = x := by
  exact (generatorCombinationCoordinateCheck?_iff b
    (generatorCombinationCoordinates b x) x).1
    (Finset.mem_filter.mp
      (generatorCombinationCoordinates_mem_candidates b x hx)).2

theorem generatorCombinationCoordinates_eq_of_eval
    {n : ℕ} (b : Finset (Fin n → F2))
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    {x : Fin n → F2} {c : b → F2}
    (hc : generatorCombinationLinearMap b c = x) :
    generatorCombinationCoordinates b x = c := by
  apply generatorCombinationLinearMap_injective b hb
  rw [generatorCombinationCoordinates_eval_of_mem_range b x ⟨c, hc⟩]
  exact hc.symm

theorem greedyGeneratorCombinationCoordinates_eval_of_mem_span
    {n : ℕ} (s : Finset (Fin n → F2)) {x : Fin n → F2}
    (hx : x ∈ Submodule.span F2 (s : Set (Fin n → F2))) :
    generatorCombinationLinearMap (greedyIndependentGeneratorSet s)
        (generatorCombinationCoordinates (greedyIndependentGeneratorSet s) x) = x := by
  apply generatorCombinationCoordinates_eval_of_mem_range
  rw [greedyGeneratorCombinationLinearMap_range]
  exact hx

/-- The exhaustive lookup is a linear coordinate map on the generated subspace. -/
def generatorCoordinatesLinearMap
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2))) :
    W →ₗ[F2] (b → F2) := by
  let hcoord : ∀ x : W,
      generatorCombinationLinearMap b (generatorCombinationCoordinates b x.1) = x.1 := by
    intro x
    apply generatorCombinationCoordinates_eval_of_mem_range
    rw [generatorCombinationLinearMap_range, hspan]
    exact x.2
  exact
    { toFun := fun x => generatorCombinationCoordinates b x.1
      map_add' := by
        intro x y
        apply generatorCombinationLinearMap_injective b hb
        rw [hcoord (x + y), map_add, hcoord x, hcoord y]
        change (x : Fin n → F2) + (y : Fin n → F2) =
          (x : Fin n → F2) + (y : Fin n → F2)
        rfl
      map_smul' := by
        intro a x
        apply generatorCombinationLinearMap_injective b hb
        rw [hcoord (a • x), map_smul, hcoord x]
        change (a : F2) • (x : Fin n → F2) = (a : F2) • (x : Fin n → F2)
        rfl }

@[simp] theorem generatorCoordinatesLinearMap_apply
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (x : W) :
    generatorCoordinatesLinearMap b W hspan hb x =
      generatorCombinationCoordinates b x.1 := by
  rfl

theorem generatorCoordinatesLinearMap_leftInverse
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (c : b → F2) :
    generatorCoordinatesLinearMap b W hspan hb
        ⟨generatorCombinationLinearMap b c, by
          rw [← hspan]
          exact (generatorCombinationLinearMap_range b).le ⟨c, rfl⟩⟩ = c := by
  apply generatorCombinationLinearMap_injective b hb
  rw [generatorCoordinatesLinearMap_apply]
  exact generatorCombinationCoordinates_eval_of_mem_range b _ ⟨c, rfl⟩

/-- Reconstructing a vector in `W` from its finite coordinates recovers the original vector. -/
theorem generatorCoordinatesLinearMap_combination
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (x : W) :
    generatorCombinationLinearMap b (generatorCoordinatesLinearMap b W hspan hb x) = x.1 := by
  rw [generatorCoordinatesLinearMap_apply]
  apply generatorCombinationCoordinates_eval_of_mem_range
  rw [generatorCombinationLinearMap_range, hspan]
  exact x.2

/-- The corestriction of the finite combination map to the generated subspace `W`. -/
def generatorCombinationLinearMapRestrict
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W) :
    (b → F2) →ₗ[F2] W :=
  LinearMap.codRestrict W (generatorCombinationLinearMap b)
    (fun c => by
      rw [← hspan]
      exact (generatorCombinationLinearMap_range b).le ⟨c, rfl⟩)

@[simp] theorem generatorCombinationLinearMapRestrict_apply_coe
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (c : b → F2) :
    (generatorCombinationLinearMapRestrict b W hspan c : Fin n → F2) =
      generatorCombinationLinearMap b c := rfl

/-- The finite coordinate lookup is a linear isomorphism between the generated subspace and
the coefficient space on the extracted basis: the paper's coordinate equivalence. -/
def generatorCoordinateEquiv
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2))) :
    W ≃ₗ[F2] (b → F2) :=
  LinearEquiv.ofLinearMap
    (generatorCoordinatesLinearMap b W hspan hb)
    (generatorCombinationLinearMapRestrict b W hspan)
    (by
      apply LinearMap.ext
      intro c
      show generatorCoordinatesLinearMap b W hspan hb
          (generatorCombinationLinearMapRestrict b W hspan c) = c
      rw [generatorCoordinatesLinearMap_apply,
        generatorCombinationLinearMapRestrict_apply_coe]
      exact generatorCombinationCoordinates_eq_of_eval b hb rfl)
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      show generatorCombinationLinearMap b (generatorCoordinatesLinearMap b W hspan hb x) = x.1
      exact generatorCoordinatesLinearMap_combination b W hspan hb x)

/-- The greedy-basis specialization of the coordinate equivalence, indexed directly by the
original generator set `s`. -/
def greedyGeneratorCoordinateEquiv
    {n : ℕ} (s : Finset (Fin n → F2)) :
    (Submodule.span F2 (s : Set (Fin n → F2))) ≃ₗ[F2]
      (greedyIndependentGeneratorSet s → F2) :=
  generatorCoordinateEquiv (greedyIndependentGeneratorSet s)
    (Submodule.span F2 (s : Set (Fin n → F2)))
    (greedyIndependentGeneratorSet_span_eq s)
    (greedyIndependentGeneratorSet_linearIndependent s)

/-! ## Coordinate evaluation of local functionals -/

/-- Evaluate a local functional from its values on the extracted generators. -/
def generatorFunctionalLinearMap
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (d : b → F2) : W →ₗ[F2] F2 :=
  (Fintype.linearCombination F2 d).comp
    (generatorCoordinatesLinearMap b W hspan hb)

theorem generatorFunctionalLinearMap_apply_combination
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (d c : b → F2) :
    generatorFunctionalLinearMap b W hspan hb d
        ⟨generatorCombinationLinearMap b c, by
          rw [← hspan]
          exact (generatorCombinationLinearMap_range b).le ⟨c, rfl⟩⟩ =
      ∑ v : b, c v • d v := by
  have hcoords : generatorCombinationCoordinates b
      (generatorCombinationLinearMap b c) = c :=
    generatorCombinationCoordinates_eq_of_eval b hb rfl
  simp [generatorFunctionalLinearMap, Fintype.linearCombination_apply, hcoords]

/-- Read the coefficients of a local functional on the extracted generators. -/
def generatorFunctionalCoordinates
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (f : W →ₗ[F2] F2) : b → F2 :=
  fun v => f ⟨(v : Fin n → F2), by
    rw [← hspan]
    exact Submodule.subset_span v.property⟩

theorem generatorFunctionalLinearMap_coordinates
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (f : W →ₗ[F2] F2) :
    generatorFunctionalLinearMap b W hspan hb
        (generatorFunctionalCoordinates b W hspan f) = f := by
  apply LinearMap.ext
  intro x
  let c : b → F2 := generatorCombinationCoordinates b x.1
  let y : W :=
    ⟨generatorCombinationLinearMap b c, by
      rw [← hspan]
      exact (generatorCombinationLinearMap_range b).le ⟨c, rfl⟩⟩
  have hy : y = x := by
    apply Subtype.ext
    dsimp [y, c]
    apply generatorCombinationCoordinates_eval_of_mem_range
    rw [generatorCombinationLinearMap_range, hspan]
    exact x.2
  let vW : b → W := fun v =>
    ⟨(v : Fin n → F2), by
      rw [← hspan]
      exact Submodule.subset_span v.property⟩
  have hy_sum : y = ∑ v : b, c v • vW v := by
    apply Subtype.ext
    simp [y, generatorCombinationLinearMap, Fintype.linearCombination_apply, vW]
  calc
    generatorFunctionalLinearMap b W hspan hb
        (generatorFunctionalCoordinates b W hspan f) x =
      ∑ v : b, c v • f (vW v) := by
          simp [generatorFunctionalLinearMap, generatorFunctionalCoordinates,
            Fintype.linearCombination_apply, c, vW]
    _ = f (∑ v : b, c v • vW v) := by
      simp only [map_sum, map_smul]
    _ = f y := by rw [hy_sum]
    _ = f x := by rw [hy]

theorem generatorFunctionalLinearMap_apply_generator
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (d : b → F2) (v : b) :
    generatorFunctionalLinearMap b W hspan hb d
        ⟨(v : Fin n → F2), by
          rw [← hspan]
          exact Submodule.subset_span v.property⟩ = d v := by
  have hcoord : generatorCombinationCoordinates b (v : Fin n → F2) =
      Pi.single v 1 := by
    apply generatorCombinationCoordinates_eq_of_eval b hb
    simp [generatorCombinationLinearMap]
  change (Fintype.linearCombination F2 d)
      (generatorCombinationCoordinates b (v : Fin n → F2)) = d v
  rw [hcoord]
  simp

theorem generatorFunctionalLinearMap_injective
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2))) :
    Function.Injective (generatorFunctionalLinearMap b W hspan hb) := by
  intro d e h
  funext v
  have hv := congrArg (fun f : W →ₗ[F2] F2 =>
      f ⟨(v : Fin n → F2), by
        rw [← hspan]
        exact Submodule.subset_span v.property⟩) h
  rw [generatorFunctionalLinearMap_apply_generator b W hspan hb d v,
    generatorFunctionalLinearMap_apply_generator b W hspan hb e v] at hv
  exact hv

theorem generatorFunctionalCoordinates_generatorFunctionalLinearMap
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (d : b → F2) :
    generatorFunctionalCoordinates b W hspan
        (generatorFunctionalLinearMap b W hspan hb d) = d := by
  apply generatorFunctionalLinearMap_injective b W hspan hb
  rw [generatorFunctionalLinearMap_coordinates]

/-- Explicit finite coordinates for all linear functionals on a generated span. -/
def generatorFunctionalEquiv
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2))) :
    (b → F2) ≃ (W →ₗ[F2] F2) where
  toFun := generatorFunctionalLinearMap b W hspan hb
  invFun := generatorFunctionalCoordinates b W hspan
  left_inv := generatorFunctionalCoordinates_generatorFunctionalLinearMap b W hspan hb
  right_inv := generatorFunctionalLinearMap_coordinates b W hspan hb

/-- Coefficient tables whose reconstructed functionals satisfy a prescribed side condition. -/
def generatorFunctionalSideCodes
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H : Submodule F2 (Fin n → F2)) (hH : H ≤ W)
    (side : H →ₗ[F2] F2) : Finset (b → F2) :=
  by
    classical
    exact (Finset.univ : Finset (b → F2)).filter
      (fun d => resLE hH (generatorFunctionalLinearMap b W hspan hb d) = side)

/-- The finite coefficient scan is exactly the side-respecting local-function alphabet. -/
def generatorFunctionalSideCodeEquiv
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H : Submodule F2 (Fin n → F2)) (hH : H ≤ W)
    (side : H →ₗ[F2] F2) :
    (generatorFunctionalSideCodes b W hspan hb H hH side : Type) ≃
      {f : W →ₗ[F2] F2 // resLE hH f = side} := by
  classical
  exact
    { toFun := fun d =>
        ⟨generatorFunctionalLinearMap b W hspan hb d.1, by
          have hmem : d.1 ∈ generatorFunctionalSideCodes b W hspan hb H hH side := d.2
          simpa [generatorFunctionalSideCodes] using (Finset.mem_filter.mp hmem).2⟩
      invFun := fun f =>
        ⟨generatorFunctionalCoordinates b W hspan f.1, by
          change generatorFunctionalCoordinates b W hspan f.1 ∈
            (Finset.univ : Finset (b → F2)).filter _
          apply Finset.mem_filter.mpr
          constructor
          · exact Finset.mem_univ _
          · rw [generatorFunctionalLinearMap_coordinates]
            exact f.2⟩
      left_inv := by
        intro d
        apply Subtype.ext
        exact generatorFunctionalCoordinates_generatorFunctionalLinearMap b W hspan hb d.1
      right_inv := by
        intro f
        apply Subtype.ext
        exact generatorFunctionalLinearMap_coordinates b W hspan hb f.1 }

/-! ## Finite scans with two restriction equations -/

/-- Coefficient tables for a functional satisfying two prescribed restrictions. -/
def generatorFunctionalRestrictionCodes
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) :
    Finset (b → F2) := by
  classical
  exact (Finset.univ : Finset (b → F2)).filter
    (fun d =>
      resLE hH₁ (generatorFunctionalLinearMap b W hspan hb d) = side₁ ∧
      resLE hH₂ (generatorFunctionalLinearMap b W hspan hb d) = side₂)

/-- The two-equation coefficient scan is exactly the corresponding functional subtype. -/
def generatorFunctionalRestrictionCodeEquiv
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) :
    (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂ : Type) ≃
      {f : W →ₗ[F2] F2 //
        resLE hH₁ f = side₁ ∧ resLE hH₂ f = side₂} := by
  classical
  exact
    { toFun := fun d =>
        ⟨generatorFunctionalLinearMap b W hspan hb d.1, by
          have hmem := d.2
          simpa [generatorFunctionalRestrictionCodes] using
            (Finset.mem_filter.mp hmem).2⟩
      invFun := fun f =>
        ⟨generatorFunctionalCoordinates b W hspan f.1, by
          change generatorFunctionalCoordinates b W hspan f.1 ∈
            (Finset.univ : Finset (b → F2)).filter _
          apply Finset.mem_filter.mpr
          constructor
          · exact Finset.mem_univ _
          · rw [generatorFunctionalLinearMap_coordinates]
            exact f.2⟩
      left_inv := by
        intro d
        apply Subtype.ext
        exact generatorFunctionalCoordinates_generatorFunctionalLinearMap b W hspan hb d.1
      right_inv := by
        intro f
        apply Subtype.ext
        exact generatorFunctionalLinearMap_coordinates b W hspan hb f.1 }

/-- Select the first coefficient table satisfying two restriction equations.

The default is used only when the two-equation fiber is empty; on valid KMS edges the fiber is
nonempty. -/
def generatorFunctionalRestrictionCoordinates
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) : b → F2 :=
  by
    classical
    exact (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂).toList.head!

theorem generatorFunctionalRestrictionCoordinates_mem
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2)
    (hnonempty :
      (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂).Nonempty) :
    generatorFunctionalRestrictionCoordinates b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂ ∈
      generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂ := by
  classical
  change (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂).toList.head! ∈
    generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂
  exact Finset.mem_toList.mp (List.head!_mem_self hnonempty.toList_ne_nil)

theorem generatorFunctionalRestrictionCoordinates_spec
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2)
    (hnonempty :
      (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂).Nonempty) :
    resLE hH₁
        (generatorFunctionalLinearMap b W hspan hb
          (generatorFunctionalRestrictionCoordinates b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂)) =
        side₁ ∧
      resLE hH₂
        (generatorFunctionalLinearMap b W hspan hb
          (generatorFunctionalRestrictionCoordinates b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂)) =
        side₂ := by
  classical
  exact Finset.mem_filter.mp
    (generatorFunctionalRestrictionCoordinates_mem b W hspan hb H₁ H₂ hH₁ hH₂
      side₁ side₂ hnonempty) |>.2

/-! ## Explicit generator-coordinate restriction scans -/

/-- A generator `v ∈ bH`, viewed as an element of the submodule `H` that `bH` spans. -/
def generatorSubmoduleElement
    {n : ℕ} (bH : Finset (Fin n → F2))
    (H : Submodule F2 (Fin n → F2))
    (hspanH : Submodule.span F2 (bH : Set (Fin n → F2)) = H)
    (v : bH) : H :=
  ⟨(v : Fin n → F2), by
    rw [← hspanH]
    exact Submodule.subset_span v.property⟩

/-- Check that the functional with coefficient table `d` on the basis `b` of `W` restricts to
`side₁` on `H₁` and to `side₂` on `H₂`, by testing the two restrictions on the explicit generating
sets `b₁` and `b₂`.  This replaces an equality test between two linear maps by finitely many
evaluations. -/
def generatorFunctionalRestrictionCoordinatesCheck?
    {n : ℕ} (b b₁ b₂ : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hspan₁ : Submodule.span F2 (b₁ : Set (Fin n → F2)) = H₁)
    (hspan₂ : Submodule.span F2 (b₂ : Set (Fin n → F2)) = H₂)
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2)
    (d : b → F2) : Bool :=
  decide (
    (∀ v : b₁,
      generatorFunctionalLinearMap b W hspan hb d
          ⟨(generatorSubmoduleElement b₁ H₁ hspan₁ v : Fin n → F2),
            hH₁ (generatorSubmoduleElement b₁ H₁ hspan₁ v).property⟩ =
        side₁ (generatorSubmoduleElement b₁ H₁ hspan₁ v)) ∧
    (∀ v : b₂,
      generatorFunctionalLinearMap b W hspan hb d
          ⟨(generatorSubmoduleElement b₂ H₂ hspan₂ v : Fin n → F2),
            hH₂ (generatorSubmoduleElement b₂ H₂ hspan₂ v).property⟩ =
        side₂ (generatorSubmoduleElement b₂ H₂ hspan₂ v))
  )

theorem generatorFunctionalRestrictionCoordinatesCheck?_iff
    {n : ℕ} (b b₁ b₂ : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hspan₁ : Submodule.span F2 (b₁ : Set (Fin n → F2)) = H₁)
    (hspan₂ : Submodule.span F2 (b₂ : Set (Fin n → F2)) = H₂)
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2)
    (d : b → F2) :
    generatorFunctionalRestrictionCoordinatesCheck? b b₁ b₂ W hspan hb H₁ H₂
        hspan₁ hspan₂ hH₁ hH₂ side₁ side₂ d = true ↔
      resLE hH₁ (generatorFunctionalLinearMap b W hspan hb d) = side₁ ∧
      resLE hH₂ (generatorFunctionalLinearMap b W hspan hb d) = side₂ := by
  classical
  simp only [generatorFunctionalRestrictionCoordinatesCheck?, decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (Submodule.linearMap_eq_iff_of_eq_span
        (resLE hH₁ (generatorFunctionalLinearMap b W hspan hb d)) side₁
        hspan₁.symm).2
      intro v
      simpa [resLE_apply, generatorSubmoduleElement] using h₁ ⟨v.1, v.2⟩
    · apply (Submodule.linearMap_eq_iff_of_eq_span
        (resLE hH₂ (generatorFunctionalLinearMap b W hspan hb d)) side₂
        hspan₂.symm).2
      intro v
      simpa [resLE_apply, generatorSubmoduleElement] using h₂ ⟨v.1, v.2⟩
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro v
      have hv := congrArg (fun g : H₁ →ₗ[F2] F2 =>
          g (generatorSubmoduleElement b₁ H₁ hspan₁ v)) h₁
      simpa [resLE_apply] using hv
    · intro v
      have hv := congrArg (fun g : H₂ →ₗ[F2] F2 =>
          g (generatorSubmoduleElement b₂ H₂ hspan₂ v)) h₂
      simpa [resLE_apply] using hv

/-- The coefficient tables passing `generatorFunctionalRestrictionCoordinatesCheck?`; they are
the tables of `generatorFunctionalRestrictionCodes`
(`generatorFunctionalRestrictionCodesByGenerators_eq`). -/
def generatorFunctionalRestrictionCodesByGenerators
    {n : ℕ} (b b₁ b₂ : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hspan₁ : Submodule.span F2 (b₁ : Set (Fin n → F2)) = H₁)
    (hspan₂ : Submodule.span F2 (b₂ : Set (Fin n → F2)) = H₂)
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) :
    Finset (b → F2) :=
  (Finset.univ : Finset (b → F2)).filter
    (fun d => generatorFunctionalRestrictionCoordinatesCheck? b b₁ b₂ W hspan hb H₁ H₂
      hspan₁ hspan₂ hH₁ hH₂ side₁ side₂ d = true)

theorem generatorFunctionalRestrictionCodesByGenerators_eq
    {n : ℕ} (b b₁ b₂ : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hspan₁ : Submodule.span F2 (b₁ : Set (Fin n → F2)) = H₁)
    (hspan₂ : Submodule.span F2 (b₂ : Set (Fin n → F2)) = H₂)
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) :
    generatorFunctionalRestrictionCodesByGenerators b b₁ b₂ W hspan hb H₁ H₂
        hspan₁ hspan₂ hH₁ hH₂ side₁ side₂ =
      generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂ := by
  classical
  unfold generatorFunctionalRestrictionCodesByGenerators generatorFunctionalRestrictionCodes
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    generatorFunctionalRestrictionCoordinatesCheck?_iff]

/-- The first coefficient table found by the generator-based restriction scan; it agrees with
`generatorFunctionalRestrictionCoordinates`. -/
def generatorFunctionalRestrictionCoordinatesByGenerators
    {n : ℕ} (b b₁ b₂ : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hspan₁ : Submodule.span F2 (b₁ : Set (Fin n → F2)) = H₁)
    (hspan₂ : Submodule.span F2 (b₂ : Set (Fin n → F2)) = H₂)
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) : b → F2 :=
  (generatorFunctionalRestrictionCodesByGenerators b b₁ b₂ W hspan hb H₁ H₂
    hspan₁ hspan₂ hH₁ hH₂ side₁ side₂).toList.head!

theorem generatorFunctionalRestrictionCoordinatesByGenerators_eq_old
    {n : ℕ} (b b₁ b₂ : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hspan₁ : Submodule.span F2 (b₁ : Set (Fin n → F2)) = H₁)
    (hspan₂ : Submodule.span F2 (b₂ : Set (Fin n → F2)) = H₂)
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2) :
    generatorFunctionalRestrictionCoordinatesByGenerators b b₁ b₂ W hspan hb H₁ H₂
        hspan₁ hspan₂ hH₁ hH₂ side₁ side₂ =
      generatorFunctionalRestrictionCoordinates b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂ := by
  rw [generatorFunctionalRestrictionCoordinatesByGenerators,
    generatorFunctionalRestrictionCodesByGenerators_eq]
  rfl

theorem generatorFunctionalRestrictionCoordinatesByGenerators_spec
    {n : ℕ} (b b₁ b₂ : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hspan₁ : Submodule.span F2 (b₁ : Set (Fin n → F2)) = H₁)
    (hspan₂ : Submodule.span F2 (b₂ : Set (Fin n → F2)) = H₂)
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (side₁ : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2)
    (hnonempty :
      (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ side₁ side₂).Nonempty) :
    resLE hH₁
        (generatorFunctionalLinearMap b W hspan hb
          (generatorFunctionalRestrictionCoordinatesByGenerators b b₁ b₂ W hspan hb H₁ H₂
            hspan₁ hspan₂ hH₁ hH₂ side₁ side₂)) = side₁ ∧
      resLE hH₂
        (generatorFunctionalLinearMap b W hspan hb
          (generatorFunctionalRestrictionCoordinatesByGenerators b b₁ b₂ W hspan hb H₁ H₂
            hspan₁ hspan₂ hH₁ hH₂ side₁ side₂)) = side₂ := by
  have heq := generatorFunctionalRestrictionCoordinatesByGenerators_eq_old
    b b₁ b₂ W hspan hb H₁ H₂ hspan₁ hspan₂ hH₁ hH₂ side₁ side₂
  rw [heq]
  exact generatorFunctionalRestrictionCoordinates_spec b W hspan hb H₁ H₂ hH₁ hH₂
    side₁ side₂ hnonempty

/-- Pass a source functional through a finite joint-space scan and read its target coordinates.

The scan keeps the source restriction and the target side condition simultaneously.  It is the
finite operation used by the paper's 1-to-1 map construction; the same definition also supports
common-space restrictions when the target span is replaced by the intersection. -/
def generatorFunctionalExtensionTargetCoordinates
    {n : ℕ}
    (bSource bJoint bTarget : Finset (Fin n → F2))
    (WSource WJoint WTarget : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (hTargetSpan : Submodule.span F2 (bTarget : Set (Fin n → F2)) = WTarget)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (hTargetJoint : WTarget ≤ WJoint)
    (HTarget : Submodule F2 (Fin n → F2)) (hHTarget : HTarget ≤ WJoint)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2) : bTarget → F2 :=
  generatorFunctionalCoordinates bTarget WTarget hTargetSpan
    (resLE hTargetJoint
      (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
        (generatorFunctionalRestrictionCoordinates bJoint WJoint hJointSpan hbJoint
          WSource HTarget hSourceJoint hHTarget
          (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
          sideTarget)))

theorem generatorFunctionalExtensionTargetCoordinates_eval
    {n : ℕ}
    (bSource bJoint bTarget : Finset (Fin n → F2))
    (WSource WJoint WTarget : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (hTargetSpan : Submodule.span F2 (bTarget : Set (Fin n → F2)) = WTarget)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hbTarget : LinearIndependent F2 (fun v : bTarget => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (hTargetJoint : WTarget ≤ WJoint)
    (HTarget : Submodule F2 (Fin n → F2)) (hHTarget : HTarget ≤ WJoint)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2) :
    generatorFunctionalLinearMap bTarget WTarget hTargetSpan hbTarget
      (generatorFunctionalExtensionTargetCoordinates bSource bJoint bTarget
        WSource WJoint WTarget hSourceSpan hJointSpan hTargetSpan hbSource hbJoint
        hSourceJoint hTargetJoint HTarget hHTarget source sideTarget) =
      resLE hTargetJoint
        (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
          (generatorFunctionalRestrictionCoordinates bJoint WJoint hJointSpan hbJoint
            WSource HTarget hSourceJoint hHTarget
            (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
            sideTarget)) := by
  unfold generatorFunctionalExtensionTargetCoordinates
  exact generatorFunctionalLinearMap_coordinates bTarget WTarget hTargetSpan hbTarget _

theorem generatorFunctionalExtensionTargetCoordinates_joint_spec
    {n : ℕ}
    (bSource bJoint : Finset (Fin n → F2))
    (WSource WJoint : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (HTarget : Submodule F2 (Fin n → F2)) (hHTarget : HTarget ≤ WJoint)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2)
    (hnonempty :
      (generatorFunctionalRestrictionCodes bJoint WJoint hJointSpan hbJoint
        WSource HTarget hSourceJoint hHTarget
        (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
        sideTarget).Nonempty) :
    resLE hSourceJoint
        (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
          (generatorFunctionalRestrictionCoordinates bJoint WJoint hJointSpan hbJoint
            WSource HTarget hSourceJoint hHTarget
            (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
            sideTarget)) =
        generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source ∧
      resLE hHTarget
        (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
          (generatorFunctionalRestrictionCoordinates bJoint WJoint hJointSpan hbJoint
            WSource HTarget hSourceJoint hHTarget
            (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
            sideTarget)) = sideTarget := by
  exact generatorFunctionalRestrictionCoordinates_spec bJoint WJoint hJointSpan hbJoint
    WSource HTarget hSourceJoint hHTarget
    (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
    sideTarget hnonempty

theorem generatorFunctionalExtensionTargetCoordinates_target_side
    {n : ℕ}
    (bSource bJoint bTarget : Finset (Fin n → F2))
    (WSource WJoint WTarget : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (hTargetSpan : Submodule.span F2 (bTarget : Set (Fin n → F2)) = WTarget)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hbTarget : LinearIndependent F2 (fun v : bTarget => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (hTargetJoint : WTarget ≤ WJoint)
    (HTarget : Submodule F2 (Fin n → F2)) (hHTarget : HTarget ≤ WJoint)
    (hTargetSide : HTarget ≤ WTarget)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2)
    (hnonempty :
      (generatorFunctionalRestrictionCodes bJoint WJoint hJointSpan hbJoint
        WSource HTarget hSourceJoint hHTarget
        (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
        sideTarget).Nonempty) :
    resLE hTargetSide
        (generatorFunctionalLinearMap bTarget WTarget hTargetSpan hbTarget
          (generatorFunctionalExtensionTargetCoordinates bSource bJoint bTarget
            WSource WJoint WTarget hSourceSpan hJointSpan hTargetSpan hbSource hbJoint
            hSourceJoint hTargetJoint HTarget hHTarget source sideTarget)) = sideTarget := by
  rw [generatorFunctionalExtensionTargetCoordinates_eval
    bSource bJoint bTarget WSource WJoint WTarget hSourceSpan hJointSpan hTargetSpan
    hbSource hbJoint hbTarget hSourceJoint hTargetJoint HTarget hHTarget source sideTarget]
  rw [resLE_trans]
  exact (generatorFunctionalExtensionTargetCoordinates_joint_spec
    bSource bJoint WSource WJoint hSourceSpan hJointSpan hbSource hbJoint hSourceJoint
    HTarget hHTarget source sideTarget hnonempty).2

/-! ## Generator-coordinate extension for the executable evaluator -/

/-- `generatorFunctionalExtensionTargetCoordinates` with the two-restriction scan replaced by its
generator-based form `generatorFunctionalRestrictionCoordinatesByGenerators`, the target side
condition being tested on the generating set `bSide` of `HTarget`. -/

def generatorFunctionalExtensionTargetCoordinatesByGenerators
    {n : ℕ}
    (bSource bJoint bTarget bSide : Finset (Fin n → F2))
    (WSource WJoint WTarget : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (hTargetSpan : Submodule.span F2 (bTarget : Set (Fin n → F2)) = WTarget)
    (HTarget : Submodule F2 (Fin n → F2))
    (hSideSpan : Submodule.span F2 (bSide : Set (Fin n → F2)) = HTarget)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (hTargetJoint : WTarget ≤ WJoint)
    (hHTarget : HTarget ≤ WJoint)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2) : bTarget → F2 :=
  generatorFunctionalCoordinates bTarget WTarget hTargetSpan
    (resLE hTargetJoint
      (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
        (generatorFunctionalRestrictionCoordinatesByGenerators bJoint bSource bSide WJoint
          hJointSpan hbJoint WSource HTarget hSourceSpan hSideSpan hSourceJoint hHTarget
          (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
          sideTarget)))

theorem generatorFunctionalExtensionTargetCoordinatesByGenerators_eval
    {n : ℕ}
    (bSource bJoint bTarget bSide : Finset (Fin n → F2))
    (WSource WJoint WTarget : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (hTargetSpan : Submodule.span F2 (bTarget : Set (Fin n → F2)) = WTarget)
    (HTarget : Submodule F2 (Fin n → F2))
    (hSideSpan : Submodule.span F2 (bSide : Set (Fin n → F2)) = HTarget)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hbTarget : LinearIndependent F2 (fun v : bTarget => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (hTargetJoint : WTarget ≤ WJoint)
    (hHTarget : HTarget ≤ WJoint)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2) :
    generatorFunctionalLinearMap bTarget WTarget hTargetSpan hbTarget
      (generatorFunctionalExtensionTargetCoordinatesByGenerators bSource bJoint bTarget bSide
        WSource WJoint WTarget hSourceSpan hJointSpan hTargetSpan HTarget hSideSpan hbSource hbJoint
        hSourceJoint hTargetJoint hHTarget source sideTarget) =
      resLE hTargetJoint
        (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
          (generatorFunctionalRestrictionCoordinatesByGenerators bJoint bSource bSide WJoint
            hJointSpan hbJoint WSource HTarget hSourceSpan hSideSpan hSourceJoint hHTarget
            (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
            sideTarget)) := by
  unfold generatorFunctionalExtensionTargetCoordinatesByGenerators
  exact generatorFunctionalLinearMap_coordinates bTarget WTarget hTargetSpan hbTarget _

theorem generatorFunctionalExtensionTargetCoordinatesByGenerators_joint_spec
    {n : ℕ}
    (bSource bJoint bSide : Finset (Fin n → F2))
    (WSource WJoint : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (HTarget : Submodule F2 (Fin n → F2))
    (hSideSpan : Submodule.span F2 (bSide : Set (Fin n → F2)) = HTarget)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (hHTarget : HTarget ≤ WJoint)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2)
    (hnonempty :
      (generatorFunctionalRestrictionCodes bJoint WJoint hJointSpan hbJoint
        WSource HTarget hSourceJoint hHTarget
        (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
        sideTarget).Nonempty) :
    resLE hSourceJoint
        (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
          (generatorFunctionalRestrictionCoordinatesByGenerators bJoint bSource bSide WJoint
            hJointSpan hbJoint WSource HTarget hSourceSpan hSideSpan hSourceJoint hHTarget
            (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
            sideTarget)) =
        generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source ∧
      resLE hHTarget
        (generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
          (generatorFunctionalRestrictionCoordinatesByGenerators bJoint bSource bSide WJoint
            hJointSpan hbJoint WSource HTarget hSourceSpan hSideSpan hSourceJoint hHTarget
            (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
            sideTarget)) = sideTarget := by
  exact generatorFunctionalRestrictionCoordinatesByGenerators_spec
    bJoint bSource bSide WJoint hJointSpan hbJoint WSource HTarget hSourceSpan hSideSpan
    hSourceJoint hHTarget (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
    sideTarget hnonempty

theorem generatorFunctionalExtensionTargetCoordinatesByGenerators_target_side
    {n : ℕ}
    (bSource bJoint bTarget bSide : Finset (Fin n → F2))
    (WSource WJoint WTarget : Submodule F2 (Fin n → F2))
    (hSourceSpan : Submodule.span F2 (bSource : Set (Fin n → F2)) = WSource)
    (hJointSpan : Submodule.span F2 (bJoint : Set (Fin n → F2)) = WJoint)
    (hTargetSpan : Submodule.span F2 (bTarget : Set (Fin n → F2)) = WTarget)
    (HTarget : Submodule F2 (Fin n → F2))
    (hSideSpan : Submodule.span F2 (bSide : Set (Fin n → F2)) = HTarget)
    (hbSource : LinearIndependent F2 (fun v : bSource => (v : Fin n → F2)))
    (hbJoint : LinearIndependent F2 (fun v : bJoint => (v : Fin n → F2)))
    (hbTarget : LinearIndependent F2 (fun v : bTarget => (v : Fin n → F2)))
    (hSourceJoint : WSource ≤ WJoint)
    (hTargetJoint : WTarget ≤ WJoint)
    (hHTarget : HTarget ≤ WJoint)
    (hTargetSide : HTarget ≤ WTarget)
    (source : bSource → F2) (sideTarget : HTarget →ₗ[F2] F2)
    (hnonempty :
      (generatorFunctionalRestrictionCodes bJoint WJoint hJointSpan hbJoint
        WSource HTarget hSourceJoint hHTarget
        (generatorFunctionalLinearMap bSource WSource hSourceSpan hbSource source)
        sideTarget).Nonempty) :
    resLE hTargetSide
        (generatorFunctionalLinearMap bTarget WTarget hTargetSpan hbTarget
          (generatorFunctionalExtensionTargetCoordinatesByGenerators bSource bJoint bTarget bSide
            WSource WJoint WTarget hSourceSpan hJointSpan hTargetSpan HTarget hSideSpan hbSource hbJoint
            hSourceJoint hTargetJoint hHTarget source sideTarget)) = sideTarget := by
  rw [generatorFunctionalExtensionTargetCoordinatesByGenerators_eval
    bSource bJoint bTarget bSide WSource WJoint WTarget hSourceSpan hJointSpan hTargetSpan
    HTarget hSideSpan hbSource hbJoint hbTarget hSourceJoint hTargetJoint hHTarget source
    sideTarget]
  rw [resLE_trans]
  exact (generatorFunctionalExtensionTargetCoordinatesByGenerators_joint_spec
    bSource bJoint bSide WSource WJoint hSourceSpan hJointSpan HTarget hSideSpan hbSource hbJoint
    hSourceJoint hHTarget source sideTarget hnonempty).2

theorem generatorFunctionalRestrictionCodes_nonempty_of_extension
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H₁ H₂ : Submodule F2 (Fin n → F2))
    (hH₁ : H₁ ≤ W) (hH₂ : H₂ ≤ W)
    (source : H₁ →ₗ[F2] F2) (side₂ : H₂ →ₗ[F2] F2)
    (joint : W →ₗ[F2] F2)
    (hsource : resLE hH₁ joint = source)
    (hside : resLE hH₂ joint = side₂) :
    (generatorFunctionalRestrictionCodes b W hspan hb H₁ H₂ hH₁ hH₂ source side₂).Nonempty := by
  classical
  let d := generatorFunctionalCoordinates b W hspan joint
  have hd : generatorFunctionalLinearMap b W hspan hb d = joint := by
    dsimp [d]
    exact generatorFunctionalLinearMap_coordinates b W hspan hb joint
  refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [hd]
  exact ⟨hsource, hside⟩

/-! ## Cardinality of the finite side-color scan -/

/-- The fiber of a dual restriction map has the expected power-of-two cardinality.

This is the finite counting step behind the paper's fixed color alphabet.  The coefficient
scan below is identified with this fiber, so the count does not depend on a chosen ambient basis.
-/
theorem card_resLE_fiber_pow
    {n : ℕ} {H W : Submodule F2 (Fin n → F2)}
    (hH : H ≤ W) (side : H →ₗ[F2] F2) :
    Nat.card {f : W →ₗ[F2] F2 // resLE hH f = side} =
      2 ^ (Module.finrank F2 W - Module.finrank F2 H) := by
  classical
  rw [← Nat.card_congr (DKKMS.fiberEquivKer hH side)]
  have hker :
      Module.finrank F2 (LinearMap.ker (DKKMS.resMap hH)) =
        Module.finrank F2 W - Module.finrank F2 H := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (DKKMS.resMap hH)
    have hrange : LinearMap.range (DKKMS.resMap hH) = ⊤ :=
      LinearMap.range_eq_top.2 (DKKMS.resMap_surjective hH)
    rw [hrange, finrank_top] at hrank
    have hdualH : Module.finrank F2 (H →ₗ[F2] F2) = Module.finrank F2 H :=
      Subspace.dual_finrank_eq
    have hdualW : Module.finrank F2 (W →ₗ[F2] F2) = Module.finrank F2 W :=
      Subspace.dual_finrank_eq
    rw [hdualH, hdualW] at hrank
    omega
  have hcard :
      Nat.card (LinearMap.ker (DKKMS.resMap hH)) =
        Nat.card F2 ^ Module.finrank F2 (LinearMap.ker (DKKMS.resMap hH)) := by
    let _ : Fintype (LinearMap.ker (DKKMS.resMap hH)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
      (K := F2) (V := LinearMap.ker (DKKMS.resMap hH))
  rw [hcard, hker]
  norm_num

theorem generatorFunctionalSideCodes_card
    {n : ℕ} (b : Finset (Fin n → F2))
    (W : Submodule F2 (Fin n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin n → F2)) = W)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin n → F2)))
    (H : Submodule F2 (Fin n → F2)) (hH : H ≤ W)
    (side : H →ₗ[F2] F2) :
    (generatorFunctionalSideCodes b W hspan hb H hH side).card =
      2 ^ (Module.finrank F2 W - Module.finrank F2 H) := by
  classical
  calc
    (generatorFunctionalSideCodes b W hspan hb H hH side).card =
        Fintype.card (generatorFunctionalSideCodes b W hspan hb H hH side : Type) := by
      simp only [Fintype.card_coe]
    _ = Fintype.card {f : W →ₗ[F2] F2 // resLE hH f = side} :=
      Fintype.card_congr
        (generatorFunctionalSideCodeEquiv b W hspan hb H hH side)
    _ = Nat.card {f : W →ₗ[F2] F2 // resLE hH f = side} := by
      symm
      exact Nat.card_eq_fintype_card
    _ = 2 ^ (Module.finrank F2 W - Module.finrank F2 H) :=
      card_resLE_fiber_pow hH side

/-- The equation-space generators attached to a finite equation tuple. -/
def equationSpaceGenerators
    (I : BundledThreeLin) (U : Finset (Fin I.m)) : Finset (Fin I.n → F2) :=
  U.image (fun e => I.inst.eqVec e)

theorem equationSpace_eq_span_generators
    (I : BundledThreeLin) (U : Finset (Fin I.m)) :
    I.inst.eqSpace U =
      Submodule.span F2 (equationSpaceGenerators I U : Set (Fin I.n → F2)) := by
  rw [I.inst.eqSpace_eq_span_range]
  congr 1
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

theorem equationSpaceGreedyGeneratorSet_span
    (I : BundledThreeLin) (U : Finset (Fin I.m)) :
    Submodule.span F2
        (greedyIndependentGeneratorSet (equationSpaceGenerators I U) :
          Set (Fin I.n → F2)) =
      I.inst.eqSpace U := by
  rw [greedyIndependentGeneratorSet_span_eq, equationSpace_eq_span_generators]

/-- Generators for the span of a decoded local table together with an equation space. -/
def blockSpanGenerators
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (U' : Finset (Fin I.m)) : Finset (Fin I.n → F2) :=
  localSubspaceAmbientGenerators I hU bits ∪ equationSpaceGenerators I U'

theorem localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (U' : Finset (Fin I.m)) :
    localSubspaceDecodeToAmbient I hU bits ⊔ I.inst.eqSpace U' =
      Submodule.span F2 (blockSpanGenerators I hU bits U' : Set (Fin I.n → F2)) := by
  rw [localSubspaceDecodeToAmbient_eq_span_generators,
    equationSpace_eq_span_generators]
  rw [← Submodule.span_union]
  simp [blockSpanGenerators]

theorem blockSpanGeneratorRank_eq_finrank_sup_eqSpace
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (U' : Finset (Fin I.m)) :
    generatorSpanRank (blockSpanGenerators I hU bits U') =
      Module.finrank F2
        (localSubspaceDecodeToAmbient I hU bits ⊔
          (I.inst.eqSpace U' : Submodule F2 (Fin I.n → F2)) :
            Submodule F2 (Fin I.n → F2)) := by
  rw [localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators]
  exact generatorSpanRank_eq_finrank_span
    (blockSpanGenerators I hU bits U')

theorem blockSpanGenerators_card_le
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    {U' : Finset (Fin I.m)} (hU' : U' ∈ legitTuples I.inst k) :
    (blockSpanGenerators I hU bits U').card ≤ 2 ^ (3 * k) + k := by
  unfold blockSpanGenerators equationSpaceGenerators
  calc
    (localSubspaceAmbientGenerators I hU bits ∪
        U'.image (fun e => I.inst.eqVec e)).card ≤
        (localSubspaceAmbientGenerators I hU bits).card +
          (U'.image (fun e => I.inst.eqVec e)).card := Finset.card_union_le _ _
    _ ≤ 2 ^ (3 * k) + U'.card := by
      exact Nat.add_le_add
        (localSubspaceAmbientGenerators_card_le I hU bits)
        Finset.card_image_le
    _ = 2 ^ (3 * k) + k := by
      rw [card_of_mem_legitTuples hU']

theorem blockSpanGreedyGeneratorSet_span
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (U' : Finset (Fin I.m)) :
    Submodule.span F2
        (greedyIndependentGeneratorSet (blockSpanGenerators I hU bits U') :
          Set (Fin I.n → F2)) =
      localSubspaceDecodeToAmbient I hU bits ⊔
        (I.inst.eqSpace U' : Submodule F2 (Fin I.n → F2)) := by
  rw [greedyIndependentGeneratorSet_span_eq,
    localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators]

/-! ## The finite side-color alphabet attached to a local characteristic span -/

/-- Coefficient tables for the side-respecting colors on a decoded local block span. -/
def blockSpanSideCodes
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k) :
    Finset
      ((greedyIndependentGeneratorSet
        (blockSpanGenerators I hU bits U)) → F2) := by
  let b := greedyIndependentGeneratorSet (blockSpanGenerators I hU bits U)
  let W := localSubspaceDecodeToAmbient I hU bits ⊔
    (I.inst.eqSpace U : Submodule F2 (Fin I.n → F2))
  have hspan : Submodule.span F2 (b : Set (Fin I.n → F2)) = W := by
    dsimp [b, W]
    exact (greedyIndependentGeneratorSet_span_eq
      (blockSpanGenerators I hU bits U)).trans
      (localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators I hU bits U).symm
  have hb : LinearIndependent F2 (fun v : b => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent
      (blockSpanGenerators I hU bits U)
  exact generatorFunctionalSideCodes b W hspan hb (I.inst.eqSpace U) le_sup_right
    (I.inst.eqFun U)

theorem blockSpanSideCodes_card
    (I : BundledThreeLin) {ell k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hWrank : Module.finrank F2
        (localSubspaceDecodeToAmbient I hU bits ⊔
          (I.inst.eqSpace U : Submodule F2 (Fin I.n → F2)) :
            Submodule F2 (Fin I.n → F2)) = ell + k) :
    (blockSpanSideCodes I hU bits).card = 2 ^ ell := by
  let b := greedyIndependentGeneratorSet (blockSpanGenerators I hU bits U)
  let W := localSubspaceDecodeToAmbient I hU bits ⊔
    (I.inst.eqSpace U : Submodule F2 (Fin I.n → F2))
  have hspan : Submodule.span F2 (b : Set (Fin I.n → F2)) = W := by
    dsimp [b, W]
    exact (greedyIndependentGeneratorSet_span_eq
      (blockSpanGenerators I hU bits U)).trans
      (localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators I hU bits U).symm
  have hb : LinearIndependent F2 (fun v : b => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent
      (blockSpanGenerators I hU bits U)
  have hHrank : Module.finrank F2 (I.inst.eqSpace U) = k := by
    rw [finrank_eqSpace (legit_of_mem_legitTuples hU), card_of_mem_legitTuples hU]
  change (generatorFunctionalSideCodes b W hspan hb
      (I.inst.eqSpace U) le_sup_right (I.inst.eqFun U)).card = 2 ^ ell
  rw [generatorFunctionalSideCodes_card b W hspan hb
    (I.inst.eqSpace U) le_sup_right (I.inst.eqFun U), hWrank, hHrank]
  have hsub : ell + k - k = ell := by omega
  rw [hsub]

/-- Canonically enumerate the finite side-color coefficient tables by their paper alphabet. -/
def blockSpanSideCodeEquivFin
    (I : BundledThreeLin) {ell k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hWrank : Module.finrank F2
        (localSubspaceDecodeToAmbient I hU bits ⊔
          (I.inst.eqSpace U : Submodule F2 (Fin I.n → F2)) :
            Submodule F2 (Fin I.n → F2)) = ell + k) :
    (blockSpanSideCodes I hU bits : Type) ≃ Fin (2 ^ ell) := by
  apply Finite.equivFinOfCardEq
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe] using blockSpanSideCodes_card I hU bits hWrank

theorem blockSpanSideCode_functional_side
    (I : BundledThreeLin) {k : ℕ} {U : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (c : blockSpanSideCodes I hU bits) :
    resLE (le_sup_right : I.inst.eqSpace U ≤
      localSubspaceDecodeToAmbient I hU bits ⊔
        (I.inst.eqSpace U : Submodule F2 (Fin I.n → F2)))
      (generatorFunctionalLinearMap
        (greedyIndependentGeneratorSet (blockSpanGenerators I hU bits U))
        (localSubspaceDecodeToAmbient I hU bits ⊔
          (I.inst.eqSpace U : Submodule F2 (Fin I.n → F2)))
        (by
          exact (greedyIndependentGeneratorSet_span_eq
            (blockSpanGenerators I hU bits U)).trans
            (localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators
              I hU bits U).symm)
        (greedyIndependentGeneratorSet_linearIndependent
          (blockSpanGenerators I hU bits U)) c.1) = I.inst.eqFun U := by
  classical
  let b := greedyIndependentGeneratorSet (blockSpanGenerators I hU bits U)
  let W := localSubspaceDecodeToAmbient I hU bits ⊔
    (I.inst.eqSpace U : Submodule F2 (Fin I.n → F2))
  have hspan : Submodule.span F2 (b : Set (Fin I.n → F2)) = W := by
    dsimp [b, W]
    exact (greedyIndependentGeneratorSet_span_eq
      (blockSpanGenerators I hU bits U)).trans
      (localSubspaceDecodeToAmbient_sup_eq_span_blockSpanGenerators I hU bits U).symm
  have hb : LinearIndependent F2 (fun v : b => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent
      (blockSpanGenerators I hU bits U)
  change resLE (le_sup_right : I.inst.eqSpace U ≤ W)
      (generatorFunctionalLinearMap b W hspan hb c.1) = I.inst.eqFun U
  exact (Finset.mem_filter.mp c.2).2

theorem aVertexJointRestrictionCodes_nonempty
    (I : BundledThreeLin) {ell : ℕ}
    (hthin : I.inst.PairwiseThin) (a : AVertex I.inst k ell)
    {U' : Finset (Fin I.m)} (hU' : I.inst.Legit U') (hUB' : I.inst.LegitB U')
    (b : Finset (Fin I.n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin I.n → F2)) =
      aVertexJointSpace a U')
    (hb : LinearIndependent F2 (fun v : b => (v : Fin I.n → F2)))
    (f : aVertexSideColor a) :
    (generatorFunctionalRestrictionCodes b (aVertexJointSpace a U') hspan hb
      a.span (I.inst.eqSpace U')
      (by
        change a.L ⊔ I.inst.eqSpace a.U ≤ aVertexJointSpace a U'
        exact sup_le le_sup_left (le_trans le_sup_left le_sup_right))
      (by
        change I.inst.eqSpace U' ≤ a.L ⊔
          (I.inst.eqSpace a.U ⊔ I.inst.eqSpace U')
        exact le_trans le_sup_right le_sup_right)
      f.1 (I.inst.eqFun U')).Nonempty := by
  let hSourceJoint : a.span ≤ aVertexJointSpace a U' := by
    change a.L ⊔ I.inst.eqSpace a.U ≤ aVertexJointSpace a U'
    exact sup_le le_sup_left (le_trans le_sup_left le_sup_right)
  let hTargetJoint : I.inst.eqSpace U' ≤ aVertexJointSpace a U' := by
    change I.inst.eqSpace U' ≤ a.L ⊔
      (I.inst.eqSpace a.U ⊔ I.inst.eqSpace U')
    exact le_trans le_sup_right le_sup_right
  obtain ⟨φ, hφ⟩ := aVertex_jointColorExtension_exists
    (inst := I.inst) hthin a hU' hUB' f
  have hsource : resLE hSourceJoint φ = f.1 := by
    exact hφ.2
  have hside : resLE hTargetJoint φ = I.inst.eqFun U' := by
    exact hφ.1
  exact generatorFunctionalRestrictionCodes_nonempty_of_extension b
    (aVertexJointSpace a U') hspan hb a.span (I.inst.eqSpace U')
    hSourceJoint hTargetJoint f.1 (I.inst.eqFun U') φ hsource hside

theorem globalBlockJointRestrictionCodes_nonempty
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (b : Finset (Fin I.n → F2))
    (hspan : Submodule.span F2 (b : Set (Fin I.n → F2)) =
      x.2.1 ⊔ I.inst.eqSpace y.1.1)
    (hb : LinearIndependent F2 (fun v : b => (v : Fin I.n → F2)))
    (f : GlobalBlockColor x) :
    (generatorFunctionalRestrictionCodes b
      (x.2.1 ⊔ I.inst.eqSpace y.1.1) hspan hb
      x.2.1 (I.inst.eqSpace y.1.1) le_sup_left le_sup_right f.1
      (I.inst.eqFun y.1.1)).Nonempty := by
  let a := globalBlockWitness x
  let c := globalBlockWitness y
  have ha := globalBlockWitness_spec x
  have hc := globalBlockWitness_spec y
  let fA : aVertexSideColor a := globalBlockWitnessColorEquiv x f
  obtain ⟨φ, hφ⟩ := aVertex_jointColorExtension_exists
    (inst := I.inst) hthin a c.legit c.legitB fA
  let hSpaceC := aVertex_jointSpace_eq_witnessBlockJointSpace a x.2 ha.2 c.U
  let jointC : LocalFun (x.2.1 ⊔ I.inst.eqSpace c.U) :=
    Equiv.cast (congrArg
      (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hSpaceC) φ
  have hBlockExtension :
      aVertexJointExtension (U' := c.U) a fA
        (Equiv.cast (congrArg
          (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hSpaceC).symm jointC) := by
    simpa [jointC, hSpaceC] using hφ
  have hBlock := (aVertex_blockJointExtension_iff a x.2 ha.2 fA jointC).2
    hBlockExtension
  have hcastA :
      Equiv.cast (congrArg
        (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) ha.2) fA.1 = f.1 :=
    blockColor_witness_val_cast x.2 a ha.1 ha.2 f
  have hsourceC : resLE (le_sup_left : x.2.1 ≤
      x.2.1 ⊔ I.inst.eqSpace c.U) jointC = f.1 := by
    rw [hcastA] at hBlock
    simpa using hBlock.2
  have hsideC : resLE (le_sup_right : I.inst.eqSpace c.U ≤
      x.2.1 ⊔ I.inst.eqSpace c.U) jointC = I.inst.eqFun c.U := by
    change resLE _ jointC = I.inst.eqFun c.U
    exact hBlock.1
  have hCtoY :
      (x.2.1 ⊔ I.inst.eqSpace c.U : Submodule F2 (Fin I.n → F2)) =
        x.2.1 ⊔ I.inst.eqSpace y.1.1 :=
    congrArg (fun U₀ : Finset (Fin I.m) =>
      x.2.1 ⊔ I.inst.eqSpace U₀) hc.1
  let joint : LocalFun (x.2.1 ⊔ I.inst.eqSpace y.1.1) :=
    Equiv.cast (congrArg
      (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hCtoY) jointC
  have hsource : resLE (le_sup_left : x.2.1 ≤
      x.2.1 ⊔ I.inst.eqSpace y.1.1) joint = f.1 := by
    calc
      resLE (le_sup_left : x.2.1 ≤
          x.2.1 ⊔ I.inst.eqSpace y.1.1) joint =
          resLE (le_sup_left : x.2.1 ≤
            x.2.1 ⊔ I.inst.eqSpace c.U) jointC := by
        symm
        simpa [joint] using
          resLE_equivCast hCtoY
            (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace c.U)
            (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1) joint
      _ = f.1 := hsourceC
  have hside : resLE (le_sup_right : I.inst.eqSpace y.1.1 ≤
      x.2.1 ⊔ I.inst.eqSpace y.1.1) joint = I.inst.eqFun y.1.1 := by
    let hI : (I.inst.eqSpace c.U : Submodule F2 (Fin I.n → F2)) =
        I.inst.eqSpace y.1.1 :=
      congrArg I.inst.eqSpace hc.1
    have htransport :
        Equiv.cast (congrArg
            (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hI)
          (resLE (le_sup_right : I.inst.eqSpace c.U ≤
            x.2.1 ⊔ I.inst.eqSpace c.U)
            (Equiv.cast (congrArg
              (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hCtoY).symm joint)) =
          resLE (le_sup_right : I.inst.eqSpace y.1.1 ≤
            x.2.1 ⊔ I.inst.eqSpace y.1.1) joint :=
      resLE_equivCast_both hI hCtoY
        (le_sup_right : I.inst.eqSpace c.U ≤
          x.2.1 ⊔ I.inst.eqSpace c.U)
        (le_sup_right : I.inst.eqSpace y.1.1 ≤
          x.2.1 ⊔ I.inst.eqSpace y.1.1) joint
    have hEqFun :
        Equiv.cast (congrArg
            (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hI)
          (I.inst.eqFun c.U) = I.inst.eqFun y.1.1 := by
      have hEqFun_transport :
          ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
            Equiv.cast (congrArg
                (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                (congrArg I.inst.eqSpace h))
              (I.inst.eqFun U) = I.inst.eqFun U' := by
        intro U U' h
        cases h
        rfl
      exact hEqFun_transport hc.1
    calc
      resLE (le_sup_right : I.inst.eqSpace y.1.1 ≤
          x.2.1 ⊔ I.inst.eqSpace y.1.1) joint =
          Equiv.cast (congrArg
            (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hI)
            (resLE (le_sup_right : I.inst.eqSpace c.U ≤
              x.2.1 ⊔ I.inst.eqSpace c.U) jointC) := by
        symm
        simpa [joint] using htransport
      _ = Equiv.cast (congrArg
          (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hI)
          (I.inst.eqFun c.U) := by rw [hsideC]
      _ = I.inst.eqFun y.1.1 := hEqFun
  exact generatorFunctionalRestrictionCodes_nonempty_of_extension b
    (x.2.1 ⊔ I.inst.eqSpace y.1.1) hspan hb x.2.1
    (I.inst.eqSpace y.1.1) le_sup_left le_sup_right f.1
    (I.inst.eqFun y.1.1) joint hsource hside

/-- Generators for the span of two decoded local tables. -/
def localSpanPairGenerators
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (bits' : LocalSubspaceBitString k) :
    Finset (Fin I.n → F2) :=
  localSubspaceAmbientGenerators I hU bits ∪
    localSubspaceAmbientGenerators I hU' bits'

theorem localSubspaceDecodeToAmbient_sup_eq_span_localSpanPairGenerators
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (bits' : LocalSubspaceBitString k) :
    localSubspaceDecodeToAmbient I hU bits ⊔
        localSubspaceDecodeToAmbient I hU' bits' =
      Submodule.span F2
        (localSpanPairGenerators I hU bits hU' bits' : Set (Fin I.n → F2)) := by
  rw [localSubspaceDecodeToAmbient_eq_span_generators,
    localSubspaceDecodeToAmbient_eq_span_generators]
  rw [← Submodule.span_union]
  simp [localSpanPairGenerators]

theorem localSpanPairGeneratorRank_eq_finrank_sup
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (bits' : LocalSubspaceBitString k) :
    generatorSpanRank (localSpanPairGenerators I hU bits hU' bits') =
      Module.finrank F2
        (localSubspaceDecodeToAmbient I hU bits ⊔
          (localSubspaceDecodeToAmbient I hU' bits' : Submodule F2 (Fin I.n → F2)) :
            Submodule F2 (Fin I.n → F2)) := by
  rw [localSubspaceDecodeToAmbient_sup_eq_span_localSpanPairGenerators]
  exact generatorSpanRank_eq_finrank_span
    (localSpanPairGenerators I hU bits hU' bits')

theorem localSpanPairGenerators_card_le
    (I : BundledThreeLin) {k : ℕ}
    {U U' : Finset (Fin I.m)}
    (hU : U ∈ legitTuples I.inst k) (bits : LocalSubspaceBitString k)
    (hU' : U' ∈ legitTuples I.inst k) (bits' : LocalSubspaceBitString k) :
    (localSpanPairGenerators I hU bits hU' bits').card ≤ 2 * 2 ^ (3 * k) := by
  unfold localSpanPairGenerators
  calc
    (localSubspaceAmbientGenerators I hU bits ∪
        localSubspaceAmbientGenerators I hU' bits').card ≤
        (localSubspaceAmbientGenerators I hU bits).card +
          (localSubspaceAmbientGenerators I hU' bits').card := Finset.card_union_le _ _
    _ ≤ 2 ^ (3 * k) + 2 ^ (3 * k) := Nat.add_le_add
      (localSubspaceAmbientGenerators_card_le I hU bits)
      (localSubspaceAmbientGenerators_card_le I hU' bits')
    _ = 2 * 2 ^ (3 * k) := by ring

theorem globalBlockLocalGeneratorRank_equalities
    (I : BundledThreeLin) {ell k : ℕ}
    (x y : GlobalBlockVertex I.inst ell k) :
    generatorSpanRank (blockSpanGenerators I x.1.2
        (localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1) y.1.1) =
        Module.finrank F2
          (x.2.1 ⊔ I.inst.eqSpace y.1.1 : Submodule F2 (Fin I.n → F2)) ∧
      generatorSpanRank (blockSpanGenerators I y.1.2
        (localSubspaceEncodeOfBlockSpan I y.1.2 y.2.1) x.1.1) =
        Module.finrank F2
          (y.2.1 ⊔ I.inst.eqSpace x.1.1 : Submodule F2 (Fin I.n → F2)) ∧
      generatorSpanRank (localSpanPairGenerators I x.1.2
        (localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1)
        y.1.2 (localSubspaceEncodeOfBlockSpan I y.1.2 y.2.1)) =
        Module.finrank F2
          (x.2.1 ⊔ y.2.1 : Submodule F2 (Fin I.n → F2)) := by
  have hxle : x.2.1 ≤ coordSpace (x.1.1.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace x.1.1]
    exact blockVertex_le_varSpace x.2
  have hyle : y.2.1 ≤ coordSpace (y.1.1.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace y.1.1]
    exact blockVertex_le_varSpace y.2
  let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
  let bitsY := localSubspaceEncodeOfBlockSpan I y.1.2 y.2.1
  have hxdecode : localSubspaceDecodeToAmbient I x.1.2 bitsX = x.2.1 := by
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I x.1.2 x.2.1 hxle
  have hydecode : localSubspaceDecodeToAmbient I y.1.2 bitsY = y.2.1 := by
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I y.1.2 y.2.1 hyle
  have hxyRank :
      generatorSpanRank (blockSpanGenerators I x.1.2 bitsX y.1.1) =
        Module.finrank F2
          (x.2.1 ⊔ I.inst.eqSpace y.1.1 : Submodule F2 (Fin I.n → F2)) := by
    rw [blockSpanGeneratorRank_eq_finrank_sup_eqSpace]
    rw [hxdecode]
  have hyxRank :
      generatorSpanRank (blockSpanGenerators I y.1.2 bitsY x.1.1) =
        Module.finrank F2
          (y.2.1 ⊔ I.inst.eqSpace x.1.1 : Submodule F2 (Fin I.n → F2)) := by
    rw [blockSpanGeneratorRank_eq_finrank_sup_eqSpace]
    rw [hydecode]
  have hxyPairRank :
      generatorSpanRank (localSpanPairGenerators I x.1.2 bitsX y.1.2 bitsY) =
        Module.finrank F2
          (x.2.1 ⊔ y.2.1 : Submodule F2 (Fin I.n → F2)) := by
    rw [localSpanPairGeneratorRank_eq_finrank_sup]
    rw [hxdecode, hydecode]
  simpa [bitsX, bitsY] using ⟨hxyRank, hyxRank, hxyPairRank⟩

/-- The computable rank test for a 1-to-1 edge between two local-characteristic vertex codes. -/
def localCharacteristicOneToOneRankTest
    (I : BundledThreeLin) (k : ℕ)
    (a b : LocalCharacteristicGlobalBlockVertexCode I k) : Bool :=
  if hU : bitsFinset a.1 ∈ legitTuples I.inst k then
    if hU' : bitsFinset b.1 ∈ legitTuples I.inst k then
      decide (
        generatorSpanRank (blockSpanGenerators I hU a.2 (bitsFinset b.1)) =
            generatorSpanRank (blockSpanGenerators I hU' b.2 (bitsFinset a.1)) ∧
          generatorSpanRank (blockSpanGenerators I hU a.2 (bitsFinset b.1)) =
            generatorSpanRank (localSpanPairGenerators I hU a.2 hU' b.2))
    else false
  else false

theorem localCharacteristicOneToOneRankTest_encode_iff
    (I : BundledThreeLin) {ell k : ℕ}
    (x y : GlobalBlockVertex I.inst ell k) :
    localCharacteristicOneToOneRankTest I k
        (localCharacteristicGlobalBlockVertexEncode I x)
        (localCharacteristicGlobalBlockVertexEncode I y) = true ↔
      blockOneToOne x.2 y.2 := by
  have hranks := globalBlockLocalGeneratorRank_equalities I x y
  dsimp [localCharacteristicOneToOneRankTest,
    localCharacteristicGlobalBlockVertexEncode]
  rw [bitsFinset_finsetBits, bitsFinset_finsetBits]
  simp only [dite_eq_left x.1.2, dite_eq_left y.1.2]
  rw [hranks.1, hranks.2.1, hranks.2.2]
  simp only [decide_eq_true_eq]
  rfl

/-- The computable rank test for a 2-to-2 edge between two local-characteristic vertex codes. -/
def localCharacteristicTwoToTwoRankTest
    (I : BundledThreeLin) (k : ℕ)
    (a b : LocalCharacteristicGlobalBlockVertexCode I k) : Bool :=
  if hU : bitsFinset a.1 ∈ legitTuples I.inst k then
    if hU' : bitsFinset b.1 ∈ legitTuples I.inst k then
      decide (
        generatorSpanRank (blockSpanGenerators I hU a.2 (bitsFinset b.1)) =
            generatorSpanRank (blockSpanGenerators I hU' b.2 (bitsFinset a.1)) ∧
          generatorSpanRank (blockSpanGenerators I hU a.2 (bitsFinset b.1)) + 1 =
            generatorSpanRank (localSpanPairGenerators I hU a.2 hU' b.2))
    else false
  else false

theorem localCharacteristicTwoToTwoRankTest_encode_iff
    (I : BundledThreeLin) {ell k : ℕ}
    (x y : GlobalBlockVertex I.inst ell k) :
    localCharacteristicTwoToTwoRankTest I k
        (localCharacteristicGlobalBlockVertexEncode I x)
        (localCharacteristicGlobalBlockVertexEncode I y) = true ↔
      blockTwoToTwo x.2 y.2 := by
  have hranks := globalBlockLocalGeneratorRank_equalities I x y
  dsimp [localCharacteristicTwoToTwoRankTest,
    localCharacteristicGlobalBlockVertexEncode]
  rw [bitsFinset_finsetBits, bitsFinset_finsetBits]
  simp only [dite_eq_left x.1.2, dite_eq_left y.1.2]
  rw [hranks.1, hranks.2.1, hranks.2.2]
  simp only [decide_eq_true_eq]
  rfl

/-! ## Finite joint coefficient scan -/

/-- The exhaustive joint-space scan used by both 2-to-2 projection coordinates.

The returned subtype keeps the two paper restrictions in its type: the source color on the
first block span and the equation-side functional on the second tuple.  The two restrictions
are therefore available to the common-space transport without re-expanding the edge relation.
-/
def globalBlockJointScan
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (i : Fin (2 ^ ell)) :
    {φ : LocalFun (x.2.1 ⊔ I.inst.eqSpace y.1.1) //
      resLE (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1) φ =
          ((globalBlockColorEquivFin x).symm i).1 ∧
      resLE (le_sup_right : I.inst.eqSpace y.1.1 ≤
          x.2.1 ⊔ I.inst.eqSpace y.1.1) φ = I.inst.eqFun y.1.1} := by
  let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
  have hxle : x.2.1 ≤ coordSpace (x.1.1.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace x.1.1]
    exact blockVertex_le_varSpace x.2
  have hxdecode : localSubspaceDecodeToAmbient I x.1.2 bitsX = x.2.1 := by
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I x.1.2 x.2.1 hxle
  let bX := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX x.1.1)
  let bJoint := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX y.1.1)
  let bEquation := greedyIndependentGeneratorSet (equationSpaceGenerators I y.1.1)
  let WJoint : Submodule F2 (Fin I.n → F2) :=
    x.2.1 ⊔ I.inst.eqSpace y.1.1
  have hXSpan : Submodule.span F2 (bX : Set (Fin I.n → F2)) = x.2.1 := by
    calc
      Submodule.span F2 (bX : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I x.1.2 bitsX ⊔
            (I.inst.eqSpace x.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I x.1.2 bitsX x.1.1
      _ = x.2.1 := by
        rw [hxdecode]
        exact sup_eq_left.mpr (blockVertex_side_le x.2)
  have hJointSpan : Submodule.span F2 (bJoint : Set (Fin I.n → F2)) = WJoint := by
    calc
      Submodule.span F2 (bJoint : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I x.1.2 bitsX ⊔
            (I.inst.eqSpace y.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I x.1.2 bitsX y.1.1
      _ = WJoint := by rw [hxdecode]
  have hEquationSpan : Submodule.span F2 (bEquation : Set (Fin I.n → F2)) =
      I.inst.eqSpace y.1.1 := by
    exact equationSpaceGreedyGeneratorSet_span I y.1.1
  have hbX : LinearIndependent F2 (fun v : bX => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hbJoint : LinearIndependent F2
      (fun v : bJoint => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hXJoint : x.2.1 ≤ WJoint := le_sup_left
  have hTargetSide : I.inst.eqSpace y.1.1 ≤ WJoint := le_sup_right
  let f : GlobalBlockColor x := (globalBlockColorEquivFin x).symm i
  let source : bX → F2 :=
    generatorFunctionalCoordinates bX x.2.1 hXSpan f.1
  have hsource_eval :
      generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source = f.1 := by
    dsimp [source]
    exact generatorFunctionalLinearMap_coordinates bX x.2.1 hXSpan hbX f.1
  have hnonempty :
      (generatorFunctionalRestrictionCodes bJoint WJoint hJointSpan hbJoint
        x.2.1 (I.inst.eqSpace y.1.1) hXJoint hTargetSide
        (generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source)
        (I.inst.eqFun y.1.1)).Nonempty := by
    rw [hsource_eval]
    exact globalBlockJointRestrictionCodes_nonempty I hthin bJoint hJointSpan hbJoint f
  refine ⟨generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
    (generatorFunctionalRestrictionCoordinatesByGenerators bJoint bX bEquation
      WJoint hJointSpan hbJoint x.2.1 (I.inst.eqSpace y.1.1)
      hXSpan hEquationSpan hXJoint hTargetSide
      (generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source)
      (I.inst.eqFun y.1.1)), ?_⟩
  have hspec := generatorFunctionalRestrictionCoordinatesByGenerators_spec
    bJoint bX bEquation WJoint hJointSpan hbJoint x.2.1 (I.inst.eqSpace y.1.1)
    hXSpan hEquationSpan hXJoint hTargetSide
    (generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source)
    (I.inst.eqFun y.1.1) hnonempty
  exact ⟨hspec.1.trans hsource_eval, hspec.2⟩

attribute [irreducible] globalBlockJointScan

 theorem globalBlockTwoToTwoCommonSideLeft_le
    (I : BundledThreeLin) {ell k : ℕ}
    {x y : GlobalBlockVertex I.inst ell k} :
    I.inst.eqSpace x.1.1 ≤
      (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
        (y.2.1 ⊔ I.inst.eqSpace x.1.1) := by
  exact le_inf
    (le_trans (blockVertex_side_le x.2) le_sup_left)
    le_sup_right

theorem globalBlockTwoToTwoCommonSideRight_le
    (I : BundledThreeLin) {ell k : ℕ}
    {x y : GlobalBlockVertex I.inst ell k} :
    I.inst.eqSpace y.1.1 ≤
      (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
        (y.2.1 ⊔ I.inst.eqSpace x.1.1) := by
  exact le_inf
    le_sup_right
    (le_trans (blockVertex_side_le y.2) le_sup_left)

/-- For a 2-to-2 edge `(x, y)`: the joint-scan extension of the `i`-th color of `x` to
`W_x ⊔ H_{U_y}`, restricted to the common space `(W_x ⊔ H_{U_y}) ⊓ (W_y ⊔ H_{U_x})`. -/
def globalBlockTwoToTwoScanCommonFunctionLeft
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} :
    Fin (2 ^ ell) →
      LocalFun ((x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
        (y.2.1 ⊔ I.inst.eqSpace x.1.1)) :=
  fun i => resLE (inf_le_left :
    (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
      (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
        x.2.1 ⊔ I.inst.eqSpace y.1.1)
    (globalBlockJointScan I hthin i).1

/-- For a 2-to-2 edge `(x, y)`: the joint-scan extension of the `j`-th color of `y` to
`W_y ⊔ H_{U_x}`, restricted to the common space, written with the common space in the order
`(W_x ⊔ H_{U_y}) ⊓ (W_y ⊔ H_{U_x})`. -/
def globalBlockTwoToTwoScanCommonFunctionRightWithSide
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    : Fin (2 ^ ell) →
      LocalFun ((x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
        (y.2.1 ⊔ I.inst.eqSpace x.1.1)) :=
  fun j => resLE (inf_le_right :
    (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
      (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
        y.2.1 ⊔ I.inst.eqSpace x.1.1)
    (globalBlockJointScan I hthin (x := y) (y := x) j).1

theorem globalBlockTwoToTwoCommonSpace_swap
    (I : BundledThreeLin) {ell k : ℕ}
    {x y : GlobalBlockVertex I.inst ell k} :
    ((y.2.1 ⊔ I.inst.eqSpace x.1.1) ⊓
      (x.2.1 ⊔ I.inst.eqSpace y.1.1)) =
      ((x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
        (y.2.1 ⊔ I.inst.eqSpace x.1.1)) := by
  exact inf_comm
    (y.2.1 ⊔ I.inst.eqSpace x.1.1)
    (x.2.1 ⊔ I.inst.eqSpace y.1.1)

/-- For a 2-to-2 edge `(x, y)`: the common-space function of the `j`-th color of `y`, obtained from
`globalBlockTwoToTwoScanCommonFunctionLeft` for `(y, x)` by casting along
`globalBlockTwoToTwoCommonSpace_swap`. -/
def globalBlockTwoToTwoScanCommonFunctionRight
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    :
    Fin (2 ^ ell) →
      LocalFun ((x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
        (y.2.1 ⊔ I.inst.eqSpace x.1.1)) :=
  fun j => Equiv.cast
    (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
      (globalBlockTwoToTwoCommonSpace_swap I (x := x) (y := y)))
    (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := y) (y := x) j)

theorem globalBlockTwoToTwoScanCommonFunctionLeft_side
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} (i : Fin (2 ^ ell)) :
    resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i) =
        I.inst.eqFun x.1.1 ∧
    resLE (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i) =
        I.inst.eqFun y.1.1 := by
  let φ := globalBlockJointScan I hthin (x := x) (y := y) i
  have hφx := φ.2.1
  have hφy := φ.2.2
  have hXeq : I.inst.eqSpace x.1.1 ≤ x.2.1 := blockVertex_side_le x.2
  have hYeq : I.inst.eqSpace y.1.1 ≤ y.2.1 := blockVertex_side_le y.2
  constructor
  · change resLE (le_inf
      (le_trans hXeq le_sup_left)
      le_sup_right)
        (resLE (inf_le_left :
          (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
            (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
              x.2.1 ⊔ I.inst.eqSpace y.1.1) φ.1) =
      I.inst.eqFun x.1.1
    let f : GlobalBlockColor x := (globalBlockColorEquivFin x).symm i
    calc
      resLE (le_inf
          (le_trans hXeq le_sup_left)
          le_sup_right)
          (resLE (inf_le_left :
            (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
              (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
                x.2.1 ⊔ I.inst.eqSpace y.1.1) φ.1) =
          resLE hXeq
            (resLE (le_sup_left : x.2.1 ≤
              x.2.1 ⊔ I.inst.eqSpace y.1.1) φ.1) := by
        rw [resLE_trans, resLE_trans]
      _ = resLE hXeq f.1 := by rw [hφx]
      _ = I.inst.eqFun x.1.1 := by
        change resLE (blockVertex_side_le x.2) f.1 =
          (I.inst.sideCondition x.1.1).h
        exact f.2
  · change resLE (le_inf le_sup_right
      (le_trans hYeq le_sup_left))
        (resLE (inf_le_left :
          (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
            (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
              x.2.1 ⊔ I.inst.eqSpace y.1.1) φ.1) =
      I.inst.eqFun y.1.1
    calc
      resLE (le_inf le_sup_right
          (le_trans hYeq le_sup_left))
          (resLE (inf_le_left :
            (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
              (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
                x.2.1 ⊔ I.inst.eqSpace y.1.1) φ.1) =
          resLE (le_sup_right : I.inst.eqSpace y.1.1 ≤
            x.2.1 ⊔ I.inst.eqSpace y.1.1) φ.1 := by
        rfl
      _ = I.inst.eqFun y.1.1 := hφy

theorem globalBlockTwoToTwoScanCommonFunctionRight_side
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (j : Fin (2 ^ ell)) :
    resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j) =
        I.inst.eqFun x.1.1 ∧
    resLE (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j) =
        I.inst.eqFun y.1.1 := by
  let hInf := globalBlockTwoToTwoCommonSpace_swap I (x := x) (y := y)
  have hswap := globalBlockTwoToTwoScanCommonFunctionLeft_side I hthin
    (x := y) (y := x) j
  unfold globalBlockTwoToTwoScanCommonFunctionRight
  constructor
  · calc
      resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
          (Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInf)
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin
              (x := y) (y := x) j)) =
          resLE (globalBlockTwoToTwoCommonSideRight_le I (x := y) (y := x))
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin
              (x := y) (y := x) j) := by
        exact resLE_equivCast hInf.symm
          (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
          (globalBlockTwoToTwoCommonSideRight_le I (x := y) (y := x)) _
      _ = I.inst.eqFun x.1.1 := hswap.2
  · calc
      resLE (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
          (Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInf)
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin
              (x := y) (y := x) j)) =
          resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := y) (y := x))
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin
              (x := y) (y := x) j) := by
        exact resLE_equivCast hInf.symm
          (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
          (globalBlockTwoToTwoCommonSideLeft_le I (x := y) (y := x)) _
      _ = I.inst.eqFun y.1.1 := hswap.1

theorem globalBlockTwoToTwoWitnessJointSpaceLeft_eq
    (I : BundledThreeLin) {ell k : ℕ}
    {x y : GlobalBlockVertex I.inst ell k} :
    aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U =
      x.2.1 ⊔ I.inst.eqSpace y.1.1 := by
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  calc
    aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U =
        x.2.1 ⊔ I.inst.eqSpace (globalBlockWitness y).U :=
      aVertex_jointSpace_eq_witnessBlockJointSpace (globalBlockWitness x) x.2
        ha.2 (globalBlockWitness y).U
    _ = x.2.1 ⊔ I.inst.eqSpace y.1.1 := by
      exact congrArg (fun U : Finset (Fin I.m) =>
        x.2.1 ⊔ I.inst.eqSpace U) hb.1

theorem globalBlockTwoToTwoWitnessJointSpaceRight_eq
    (I : BundledThreeLin) {ell k : ℕ}
    {x y : GlobalBlockVertex I.inst ell k} :
    aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U =
      y.2.1 ⊔ I.inst.eqSpace x.1.1 := by
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  calc
    aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U =
        y.2.1 ⊔ I.inst.eqSpace (globalBlockWitness x).U :=
      aVertex_jointSpace_eq_witnessBlockJointSpace (globalBlockWitness y) y.2
        hb.2 (globalBlockWitness x).U
    _ = y.2.1 ⊔ I.inst.eqSpace x.1.1 := by
      exact congrArg (fun U : Finset (Fin I.m) =>
        y.2.1 ⊔ I.inst.eqSpace U) ha.1

theorem globalBlockTwoToTwoWitnessCommonSpace_eq
    (I : BundledThreeLin) {ell k : ℕ}
    {x y : GlobalBlockVertex I.inst ell k} :
    (aVertexJointSpace (globalBlockWitness x) (globalBlockWitness y).U ⊓
      aVertexJointSpace (globalBlockWitness y) (globalBlockWitness x).U) =
      ((x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
        (y.2.1 ⊔ I.inst.eqSpace x.1.1)) := by
  rw [globalBlockTwoToTwoWitnessJointSpaceLeft_eq,
    globalBlockTwoToTwoWitnessJointSpaceRight_eq]

theorem globalBlockTwoToTwoScanCommonFunctionLeft_eq_witness
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} (i : Fin (2 ^ ell)) :
    globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i =
      Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)))
        ((aVertexCommonSideColor_left hthin (globalBlockWitness x)
          (globalBlockWitness y)
          (globalBlockWitnessColorEquiv x ((globalBlockColorEquivFin x).symm i))).1) := by
  classical
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let f : GlobalBlockColor x := (globalBlockColorEquivFin x).symm i
  let fA : aVertexSideColor a := globalBlockWitnessColorEquiv x f
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  let hSpaceA := aVertex_jointSpace_eq_witnessBlockJointSpace a x.2 ha.2 b.U
  let hCtoY :
      (x.2.1 ⊔ I.inst.eqSpace b.U : Submodule F2 (Fin I.n → F2)) =
        x.2.1 ⊔ I.inst.eqSpace y.1.1 :=
    congrArg (fun U : Finset (Fin I.m) => x.2.1 ⊔ I.inst.eqSpace U) hb.1
  let jointC : LocalFun (x.2.1 ⊔ I.inst.eqSpace b.U) :=
    Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hCtoY).symm
      (globalBlockJointScan I hthin (x := x) (y := y) i).1
  have hsourceC :
      resLE (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace b.U) jointC =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) ha.2)
          fA.1 := by
    have hcastA :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) ha.2)
            fA.1 = f.1 := by
      exact blockColor_witness_val_cast x.2 a ha.1 ha.2 f
    calc
      resLE (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace b.U) jointC =
          resLE (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1)
            (globalBlockJointScan I hthin (x := x) (y := y) i).1 := by
        exact resLE_equivCast hCtoY
          (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace b.U)
          (le_sup_left : x.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1) _
      _ = f.1 := (globalBlockJointScan I hthin (x := x) (y := y) i).2.1
      _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) ha.2)
          fA.1 := hcastA.symm
  have hBspace :
      (I.inst.eqSpace b.U : Submodule F2 (Fin I.n → F2)) =
        I.inst.eqSpace y.1.1 :=
    congrArg I.inst.eqSpace hb.1
  have hsideC :
      resLE (le_sup_right : I.inst.eqSpace b.U ≤
        x.2.1 ⊔ I.inst.eqSpace b.U) jointC = I.inst.eqFun b.U := by
    have htransport :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (resLE (le_sup_right : I.inst.eqSpace b.U ≤
            x.2.1 ⊔ I.inst.eqSpace b.U) jointC) =
        resLE (le_sup_right : I.inst.eqSpace y.1.1 ≤
          x.2.1 ⊔ I.inst.eqSpace y.1.1)
          (globalBlockJointScan I hthin (x := x) (y := y) i).1 :=
      resLE_equivCast_both hBspace hCtoY
        (le_sup_right : I.inst.eqSpace b.U ≤ x.2.1 ⊔ I.inst.eqSpace b.U)
        (le_sup_right : I.inst.eqSpace y.1.1 ≤
          x.2.1 ⊔ I.inst.eqSpace y.1.1) _
    have hEqFun :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (I.inst.eqFun b.U) = I.inst.eqFun y.1.1 := by
      have hEqFunTransport :
          ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
            Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                  (congrArg I.inst.eqSpace h))
              (I.inst.eqFun U) = I.inst.eqFun U' := by
        intro U U' h
        cases h
        rfl
      exact hEqFunTransport hb.1
    apply (Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)).injective
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (resLE (le_sup_right : I.inst.eqSpace b.U ≤
            x.2.1 ⊔ I.inst.eqSpace b.U) jointC) =
          resLE (le_sup_right : I.inst.eqSpace y.1.1 ≤
            x.2.1 ⊔ I.inst.eqSpace y.1.1)
            (globalBlockJointScan I hthin (x := x) (y := y) i).1 := htransport
      _ = I.inst.eqFun y.1.1 :=
        (globalBlockJointScan I hthin (x := x) (y := y) i).2.2
      _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (I.inst.eqFun b.U) := hEqFun.symm
  have hBlock :
      aVertexJointExtension (U' := b.U) a fA
        (Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hSpaceA).symm
          jointC) := by
    exact (aVertex_blockJointExtension_iff a x.2 ha.2 fA jointC).1
      ⟨hsideC, hsourceC⟩
  have hCanonical :
      aVertexJointExtension (U' := b.U) a fA
        (aVertex_jointSideColorEquiv hthin a b.legit b.legitB fA).1 :=
    aVertex_jointSideColorEquiv_extension hthin a b.legit b.legitB fA
  let φA : LocalFun (aVertexJointSpace a b.U) :=
    Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hSpaceA).symm
      jointC
  have hUnique :
      φA = (aVertex_jointSideColorEquiv hthin a b.legit b.legitB fA).1 := by
    exact aVertex_jointColorExtension_unique hthin a b.legit b.legitB fA
      (by simpa [φA] using hBlock) hCanonical
  let hInter := globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  let hSpaceA' := hSpaceA.trans hCtoY
  have hφAeq :
      φA =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hSpaceA').symm
          (globalBlockJointScan I hthin (x := x) (y := y) i).1 := by
    dsimp [φA, jointC, hSpaceA']
    change
      ((Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hCtoY).symm).trans
        (Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hSpaceA).symm))
          (globalBlockJointScan I hthin (x := x) (y := y) i).1 =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (hSpaceA.trans hCtoY)).symm
          (globalBlockJointScan I hthin (x := x) (y := y) i).1
    rw [← Equiv.cast_trans]
  have hCommon :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter).symm
        (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i) =
      resLE (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
          aVertexJointSpace a b.U) φA := by
    have htransport := resLE_equivCast_both hInter hSpaceA'
      (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
          aVertexJointSpace a b.U)
      (inf_le_left :
        (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
          (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
          x.2.1 ⊔ I.inst.eqSpace y.1.1)
      (globalBlockJointScan I hthin (x := x) (y := y) i).1
    apply (Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter)).injective
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter)
          (Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter).symm
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin
              (x := x) (y := y) i)) =
          globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i := by
        simp
      _ = resLE (inf_le_left :
          (x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
            (y.2.1 ⊔ I.inst.eqSpace x.1.1) ≤
            x.2.1 ⊔ I.inst.eqSpace y.1.1)
          (globalBlockJointScan I hthin (x := x) (y := y) i).1 := by
        rfl
      _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter)
          (resLE (inf_le_left :
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
              aVertexJointSpace a b.U) φA) := by
        rw [hφAeq]
        exact htransport.symm
  have hCommonCanonical :
      resLE (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
          aVertexJointSpace a b.U) φA =
        (aVertexCommonSideColor_left hthin a b fA).1 := by
    change resLE (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
          aVertexJointSpace a b.U) φA =
      resLE (inf_le_left :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
          aVertexJointSpace a b.U)
        (aVertex_jointSideColorEquiv hthin a b.legit b.legitB fA).1
    rw [hUnique]
  calc
    globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter)
          (Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter).symm
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i)) := by
      simp
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter)
          (resLE (inf_le_left :
            (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
              aVertexJointSpace a b.U) φA) := by
      rw [hCommon]
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter)
          ((aVertexCommonSideColor_left hthin a b fA).1) := by
      rw [hCommonCanonical]
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)))
          ((aVertexCommonSideColor_left hthin (globalBlockWitness x)
            (globalBlockWitness y)
            (globalBlockWitnessColorEquiv x ((globalBlockColorEquivFin x).symm i))).1) := by
      rfl

/-- `globalBlockTwoToTwoScanCommonFunctionLeft` as an element of the common side-color type
`aVertexCommonSideColor` of the witness vertices, with both equation-side conditions proved. -/
def globalBlockTwoToTwoScanCommonColorLeft
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} (i : Fin (2 ^ ell)) :
    aVertexCommonSideColor (globalBlockWitness x) (globalBlockWitness y) := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let hInter := globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  let u : LocalFun (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) :=
    Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter).symm
      (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i)
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  have hAspace :
      (I.inst.eqSpace a.U : Submodule F2 (Fin I.n → F2)) =
        I.inst.eqSpace x.1.1 := congrArg I.inst.eqSpace ha.1
  have hBspace :
      (I.inst.eqSpace b.U : Submodule F2 (Fin I.n → F2)) =
        I.inst.eqSpace y.1.1 := congrArg I.inst.eqSpace hb.1
  let hIA : I.inst.eqSpace a.U ≤
      aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :=
    le_inf (le_trans le_sup_left le_sup_right)
      (le_trans le_sup_right le_sup_right)
  let hIB : I.inst.eqSpace b.U ≤
      aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :=
    le_inf (le_trans le_sup_right le_sup_right)
      (le_trans le_sup_left le_sup_right)
  have hscan := globalBlockTwoToTwoScanCommonFunctionLeft_side I hthin
    (x := x) (y := y) i
  refine ⟨u, ?_⟩
  constructor
  · change resLE hIA u = I.inst.eqFun a.U
    have htransport :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (resLE hIA u) =
        resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
          (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i) := by
      simpa [u] using resLE_equivCast_both hAspace hInter hIA
        (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i)
    have hEqFun :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (I.inst.eqFun a.U) = I.inst.eqFun x.1.1 := by
      have hEqFunTransport :
          ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
            Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                  (congrArg I.inst.eqSpace h))
              (I.inst.eqFun U) = I.inst.eqFun U' := by
        intro U U' h
        cases h
        rfl
      exact hEqFunTransport ha.1
    apply (Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)).injective
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (resLE hIA u) =
          resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin
              (x := x) (y := y) i) := htransport
      _ = I.inst.eqFun x.1.1 := hscan.1
      _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (I.inst.eqFun a.U) := hEqFun.symm
  · change resLE hIB u = I.inst.eqFun b.U
    have htransport :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (resLE hIB u) =
        resLE (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
          (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i) := by
      simpa [u] using resLE_equivCast_both hBspace hInter hIB
        (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := x) (y := y) i)
    have hEqFun :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (I.inst.eqFun b.U) = I.inst.eqFun y.1.1 := by
      have hEqFunTransport :
          ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
            Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                  (congrArg I.inst.eqSpace h))
              (I.inst.eqFun U) = I.inst.eqFun U' := by
        intro U U' h
        cases h
        rfl
      exact hEqFunTransport hb.1
    apply (Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)).injective
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (resLE hIB u) =
          resLE (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
            (globalBlockTwoToTwoScanCommonFunctionLeft I hthin
              (x := x) (y := y) i) := htransport
      _ = I.inst.eqFun y.1.1 := hscan.2
      _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (I.inst.eqFun b.U) := hEqFun.symm

/-- `globalBlockTwoToTwoScanCommonFunctionRight` as an element of the common side-color type
`aVertexCommonSideColor`. -/
def globalBlockTwoToTwoScanCommonColorRight
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} (j : Fin (2 ^ ell)) :
    aVertexCommonSideColor (globalBlockWitness x) (globalBlockWitness y) := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let hInter := globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  let u : LocalFun (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) :=
    Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hInter).symm
      (globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j)
  have ha := globalBlockWitness_spec x
  have hb := globalBlockWitness_spec y
  have hAspace :
      (I.inst.eqSpace a.U : Submodule F2 (Fin I.n → F2)) =
        I.inst.eqSpace x.1.1 := congrArg I.inst.eqSpace ha.1
  have hBspace :
      (I.inst.eqSpace b.U : Submodule F2 (Fin I.n → F2)) =
        I.inst.eqSpace y.1.1 := congrArg I.inst.eqSpace hb.1
  let hIA : I.inst.eqSpace a.U ≤
      aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :=
    le_inf (le_trans le_sup_left le_sup_right)
      (le_trans le_sup_right le_sup_right)
  let hIB : I.inst.eqSpace b.U ≤
      aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U :=
    le_inf (le_trans le_sup_right le_sup_right)
      (le_trans le_sup_left le_sup_right)
  have hscan := globalBlockTwoToTwoScanCommonFunctionRight_side I hthin
    (x := x) (y := y) j
  refine ⟨u, ?_⟩
  constructor
  · change resLE hIA u = I.inst.eqFun a.U
    have htransport :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (resLE hIA u) =
        resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
          (globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j) := by
      simpa [u] using resLE_equivCast_both hAspace hInter hIA
        (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j)
    have hEqFun :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (I.inst.eqFun a.U) = I.inst.eqFun x.1.1 := by
      have hEqFunTransport :
          ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
            Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                  (congrArg I.inst.eqSpace h))
              (I.inst.eqFun U) = I.inst.eqFun U' := by
        intro U U' h
        cases h
        rfl
      exact hEqFunTransport ha.1
    apply (Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)).injective
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (resLE hIA u) =
          resLE (globalBlockTwoToTwoCommonSideLeft_le I (x := x) (y := y))
            (globalBlockTwoToTwoScanCommonFunctionRight I hthin
              (x := x) (y := y) j) := htransport
      _ = I.inst.eqFun x.1.1 := hscan.1
      _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hAspace)
          (I.inst.eqFun a.U) := hEqFun.symm
  · change resLE hIB u = I.inst.eqFun b.U
    have htransport :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (resLE hIB u) =
        resLE (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
          (globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j) := by
      simpa [u] using resLE_equivCast_both hBspace hInter hIB
        (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
        (globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j)
    have hEqFun :
        Equiv.cast
            (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (I.inst.eqFun b.U) = I.inst.eqFun y.1.1 := by
      have hEqFunTransport :
          ∀ {U U' : Finset (Fin I.m)} (h : U = U'),
            Equiv.cast
                (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
                  (congrArg I.inst.eqSpace h))
              (I.inst.eqFun U) = I.inst.eqFun U' := by
        intro U U' h
        cases h
        rfl
      exact hEqFunTransport hb.1
    apply (Equiv.cast
      (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)).injective
    calc
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (resLE hIB u) =
          resLE (globalBlockTwoToTwoCommonSideRight_le I (x := x) (y := y))
            (globalBlockTwoToTwoScanCommonFunctionRight I hthin
              (x := x) (y := y) j) := htransport
      _ = I.inst.eqFun y.1.1 := hscan.2
      _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hBspace)
          (I.inst.eqFun b.U) := hEqFun.symm

theorem globalBlockTwoToTwoScanCommonColorLeft_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} (i : Fin (2 ^ ell)) :
    globalBlockTwoToTwoScanCommonColorLeft I hthin (x := x) (y := y) i =
      aVertexCommonSideColor_left hthin (globalBlockWitness x)
        (globalBlockWitness y)
        (globalBlockWitnessColorEquiv x ((globalBlockColorEquivFin x).symm i)) := by
  apply Subtype.ext
  dsimp [globalBlockTwoToTwoScanCommonColorLeft]
  rw [globalBlockTwoToTwoScanCommonFunctionLeft_eq_witness]
  simp

theorem globalBlockTwoToTwoWitnessCommonLeftSwap_eq_right
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (g : aVertexSideColor (globalBlockWitness y)) :
    Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoCommonSpace_swap I (x := x) (y := y)))
      (Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := y) (y := x)))
        ((aVertexCommonSideColor_left hthin (globalBlockWitness y)
          (globalBlockWitness x) g).1)) =
      Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)))
        ((aVertexCommonSideColor_right hthin (globalBlockWitness x)
          (globalBlockWitness y) g).1) := by
  let a := globalBlockWitness x
  let b := globalBlockWitness y
  let hWitnessSwap :
      (aVertexJointSpace b a.U ⊓ aVertexJointSpace a b.U) =
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) := by
    exact inf_comm (aVertexJointSpace b a.U) (aVertexJointSpace a b.U)
  let hLeft := globalBlockTwoToTwoWitnessCommonSpace_eq I (x := y) (y := x)
  let hRight := globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)
  let hRawSwap := globalBlockTwoToTwoCommonSpace_swap I (x := x) (y := y)
  have hColorSwap :
      Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            hWitnessSwap)
        ((aVertexCommonSideColor_left hthin b a g).1) =
      (aVertexCommonSideColor_right hthin a b g).1 := by
    change Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            hWitnessSwap)
        (resLE (inf_le_left :
          (aVertexJointSpace b a.U ⊓ aVertexJointSpace a b.U) ≤
            aVertexJointSpace b a.U)
          (aVertex_jointSideColorEquiv hthin b a.legit a.legitB g).1) =
      resLE (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
          aVertexJointSpace b a.U)
        (aVertex_jointSideColorEquiv hthin b a.legit a.legitB g).1
    exact resLE_equivCast_both hWitnessSwap rfl
      (inf_le_left :
        (aVertexJointSpace b a.U ⊓ aVertexJointSpace a b.U) ≤
          aVertexJointSpace b a.U)
      (inf_le_right :
        (aVertexJointSpace a b.U ⊓ aVertexJointSpace b a.U) ≤
          aVertexJointSpace b a.U)
      (aVertex_jointSideColorEquiv hthin b a.legit a.legitB g).1
  have hPath : hLeft.trans hRawSwap = hWitnessSwap.trans hRight :=
    Subsingleton.elim _ _
  calc
    Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hRawSwap)
      (Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hLeft)
        ((aVertexCommonSideColor_left hthin b a g).1)) =
        Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (hLeft.trans hRawSwap))
          ((aVertexCommonSideColor_left hthin b a g).1) := by
      exact congrArg
        (fun e :
            LocalFun (aVertexJointSpace b a.U ⊓ aVertexJointSpace a b.U) ≃
              LocalFun ((x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
                (y.2.1 ⊔ I.inst.eqSpace x.1.1)) =>
          e ((aVertexCommonSideColor_left hthin b a g).1))
        (Equiv.cast_trans
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hLeft)
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hRawSwap)).symm
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (hWitnessSwap.trans hRight))
          ((aVertexCommonSideColor_left hthin b a g).1) := by
      rw [hPath]
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hRight)
        (Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            hWitnessSwap)
          ((aVertexCommonSideColor_left hthin b a g).1)) := by
      exact congrArg
        (fun e :
            LocalFun (aVertexJointSpace b a.U ⊓ aVertexJointSpace a b.U) ≃
              LocalFun ((x.2.1 ⊔ I.inst.eqSpace y.1.1) ⊓
                (y.2.1 ⊔ I.inst.eqSpace x.1.1)) =>
          e ((aVertexCommonSideColor_left hthin b a g).1))
        (Equiv.cast_trans
          (congrArg
            (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hWitnessSwap)
          (congrArg
            (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hRight))
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S) hRight)
        ((aVertexCommonSideColor_right hthin a b g).1) := by
      rw [hColorSwap]

theorem globalBlockTwoToTwoScanCommonFunctionRight_eq_witness
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} (j : Fin (2 ^ ell)) :
    globalBlockTwoToTwoScanCommonFunctionRight I hthin (x := x) (y := y) j =
      Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)))
        ((aVertexCommonSideColor_right hthin (globalBlockWitness x)
          (globalBlockWitness y)
          (globalBlockWitnessColorEquiv y ((globalBlockColorEquivFin y).symm j))).1) := by
  let g : aVertexSideColor (globalBlockWitness y) :=
    globalBlockWitnessColorEquiv y ((globalBlockColorEquivFin y).symm j)
  have hscan := globalBlockTwoToTwoScanCommonFunctionLeft_eq_witness I hthin
    (x := y) (y := x) j
  have hswap := globalBlockTwoToTwoWitnessCommonLeftSwap_eq_right I hthin
    (x := x) (y := y) g
  unfold globalBlockTwoToTwoScanCommonFunctionRight
  calc
    Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoCommonSpace_swap I (x := x) (y := y)))
        (globalBlockTwoToTwoScanCommonFunctionLeft I hthin (x := y) (y := x) j) =
      Equiv.cast
        (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoCommonSpace_swap I (x := x) (y := y)))
        (Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
          (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := y) (y := x)))
          ((aVertexCommonSideColor_left hthin (globalBlockWitness y)
            (globalBlockWitness x) g).1)) := by
      rw [hscan]
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)))
        ((aVertexCommonSideColor_right hthin (globalBlockWitness x)
          (globalBlockWitness y) g).1) := hswap
    _ = Equiv.cast
          (congrArg (fun S : Submodule F2 (Fin I.n → F2) => LocalFun S)
            (globalBlockTwoToTwoWitnessCommonSpace_eq I (x := x) (y := y)))
        ((aVertexCommonSideColor_right hthin (globalBlockWitness x)
          (globalBlockWitness y)
          (globalBlockWitnessColorEquiv y ((globalBlockColorEquivFin y).symm j))).1) := by
      rfl

theorem globalBlockTwoToTwoScanCommonColorRight_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k} (j : Fin (2 ^ ell)) :
    globalBlockTwoToTwoScanCommonColorRight I hthin (x := x) (y := y) j =
      aVertexCommonSideColor_right hthin (globalBlockWitness x)
        (globalBlockWitness y)
        (globalBlockWitnessColorEquiv y ((globalBlockColorEquivFin y).symm j)) := by
  apply Subtype.ext
  dsimp [globalBlockTwoToTwoScanCommonColorRight]
  rw [globalBlockTwoToTwoScanCommonFunctionRight_eq_witness]
  simp

/-- The left map `Fin (2 ^ ell) → Fin (2 ^ (ell - 1))` of a 2-to-2 edge, computed by the scan; it
equals the canonical projection `globalBlockTwoToTwoProjectionLeft`. -/
def globalBlockTwoToTwoScanFunctionLeft
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex I.inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
  fun i =>
    aVertexCommonSideColorEquivFin hthin (globalBlockWitness x)
      (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo)
      (globalBlockTwoToTwoScanCommonColorLeft I hthin (x := x) (y := y) i)

/-- The right map of a 2-to-2 edge, computed by the scan; it equals
`globalBlockTwoToTwoProjectionRight`. -/
def globalBlockTwoToTwoScanFunctionRight
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex I.inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    Fin (2 ^ ell) → Fin (2 ^ (ell - 1)) :=
  fun j =>
    aVertexCommonSideColorEquivFin hthin (globalBlockWitness x)
      (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo)
      (globalBlockTwoToTwoScanCommonColorRight I hthin (x := x) (y := y) j)

theorem globalBlockTwoToTwoScanFunctionLeft_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex I.inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    globalBlockTwoToTwoScanFunctionLeft I hthin hell hTwo =
      globalBlockTwoToTwoProjectionLeft hthin hell hTwo := by
  funext i
  dsimp [globalBlockTwoToTwoScanFunctionLeft,
    globalBlockTwoToTwoProjectionLeft, aVertexTwoToTwoProjectionLeft]
  rw [globalBlockTwoToTwoScanCommonColorLeft_eq_canonical]
  simp [globalBlockWitnessFinEquiv]

theorem globalBlockTwoToTwoScanFunctionRight_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex I.inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    globalBlockTwoToTwoScanFunctionRight I hthin hell hTwo =
      globalBlockTwoToTwoProjectionRight hthin hell hTwo := by
  funext j
  dsimp [globalBlockTwoToTwoScanFunctionRight,
    globalBlockTwoToTwoProjectionRight, aVertexTwoToTwoProjectionRight]
  rw [globalBlockTwoToTwoScanCommonColorRight_eq_canonical]
  simp [globalBlockWitnessFinEquiv]

/-- The constraint code of a 2-to-2 edge built from the two scanned maps; it equals the encoding of
`globalBlockTwoToTwoConstraint`. -/
def globalBlockTwoToTwoConstraintCodeFromScan
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex I.inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    ConstraintCode (2 ^ ell) (2 ^ (ell - 1)) :=
  .inr
    (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1))
      (globalBlockTwoToTwoScanFunctionLeft I hthin hell hTwo),
      finFunctionEncode (2 ^ ell) (2 ^ (ell - 1))
        (globalBlockTwoToTwoScanFunctionRight I hthin hell hTwo))

theorem globalBlockTwoToTwoConstraintCodeFromScan_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) {x y : GlobalBlockVertex I.inst ell k}
    (hTwo : blockTwoToTwo x.2 y.2) :
    globalBlockTwoToTwoConstraintCodeFromScan I hthin hell hTwo =
      constraintEncode (globalBlockTwoToTwoConstraint hthin hell hTwo) := by
  unfold globalBlockTwoToTwoConstraintCodeFromScan
  rw [globalBlockTwoToTwoScanFunctionLeft_eq_canonical,
    globalBlockTwoToTwoScanFunctionRight_eq_canonical]
  rfl

/-! ## Finite 1-to-1 map table -/

/-- The target color obtained by scanning the finite joint span of a 1-to-1 edge.

The source color is read in the canonical global alphabet, reconstructed on the greedy
generators of `W_x`, and then extended by the two-equation scan on `W_x ⊔ H_{U_y}`.  The
target restriction is read in the greedy generators of `W_y`.  The side condition is proved as part
of the definition, so the result is always a color of `y`. -/
def globalBlockOneToOneScanColor
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 y.2) : Fin (2 ^ ell) → GlobalBlockColor y := by
  let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
  let bitsY := localSubspaceEncodeOfBlockSpan I y.1.2 y.2.1
  have hxle : x.2.1 ≤ coordSpace (x.1.1.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace x.1.1]
    exact blockVertex_le_varSpace x.2
  have hyle : y.2.1 ≤ coordSpace (y.1.1.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace y.1.1]
    exact blockVertex_le_varSpace y.2
  have hxdecode : localSubspaceDecodeToAmbient I x.1.2 bitsX = x.2.1 := by
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I x.1.2 x.2.1 hxle
  have hydecode : localSubspaceDecodeToAmbient I y.1.2 bitsY = y.2.1 := by
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I y.1.2 y.2.1 hyle
  let bX := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX x.1.1)
  let bY := greedyIndependentGeneratorSet
    (blockSpanGenerators I y.1.2 bitsY y.1.1)
  let bJoint := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX y.1.1)
  let bEquation := greedyIndependentGeneratorSet (equationSpaceGenerators I y.1.1)
  let WJoint : Submodule F2 (Fin I.n → F2) :=
    x.2.1 ⊔ I.inst.eqSpace y.1.1
  have hXSpan : Submodule.span F2 (bX : Set (Fin I.n → F2)) = x.2.1 := by
    calc
      Submodule.span F2 (bX : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I x.1.2 bitsX ⊔
            (I.inst.eqSpace x.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I x.1.2 bitsX x.1.1
      _ = x.2.1 := by
        rw [hxdecode]
        exact sup_eq_left.mpr (blockVertex_side_le x.2)
  have hYSpan : Submodule.span F2 (bY : Set (Fin I.n → F2)) = y.2.1 := by
    calc
      Submodule.span F2 (bY : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I y.1.2 bitsY ⊔
            (I.inst.eqSpace y.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I y.1.2 bitsY y.1.1
      _ = y.2.1 := by
        rw [hydecode]
        exact sup_eq_left.mpr (blockVertex_side_le y.2)
  have hJointSpan : Submodule.span F2 (bJoint : Set (Fin I.n → F2)) = WJoint := by
    calc
      Submodule.span F2 (bJoint : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I x.1.2 bitsX ⊔
            (I.inst.eqSpace y.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I x.1.2 bitsX y.1.1
      _ = WJoint := by rw [hxdecode]
  have hEquationSpan : Submodule.span F2 (bEquation : Set (Fin I.n → F2)) =
      I.inst.eqSpace y.1.1 := by
    exact equationSpaceGreedyGeneratorSet_span I y.1.1
  have hbX : LinearIndependent F2 (fun v : bX => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hbY : LinearIndependent F2 (fun v : bY => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hbJoint : LinearIndependent F2
      (fun v : bJoint => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hXJoint : x.2.1 ≤ WJoint := le_sup_left
  have hYJoint : y.2.1 ≤ WJoint := by
    change y.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1
    rw [(blockOneToOne_spans_eq hOne).1]
    exact le_sup_right
  have hYSide : I.inst.eqSpace y.1.1 ≤ y.2.1 := blockVertex_side_le y.2
  have hTargetSide : I.inst.eqSpace y.1.1 ≤ WJoint := le_sup_right
  exact fun i => by
    let f : GlobalBlockColor x := (globalBlockColorEquivFin x).symm i
    let source : bX → F2 :=
      generatorFunctionalCoordinates bX x.2.1 hXSpan f.1
    have hsource_eval :
        generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source = f.1 := by
      dsimp [source]
      exact generatorFunctionalLinearMap_coordinates bX x.2.1 hXSpan hbX f.1
    have hnonempty :
        (generatorFunctionalRestrictionCodes bJoint WJoint hJointSpan hbJoint
          x.2.1 (I.inst.eqSpace y.1.1) hXJoint hTargetSide
          (generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source)
          (I.inst.eqFun y.1.1)).Nonempty := by
      rw [hsource_eval]
      exact globalBlockJointRestrictionCodes_nonempty I hthin bJoint hJointSpan hbJoint f
    let target : bY → F2 :=
      generatorFunctionalExtensionTargetCoordinatesByGenerators bX bJoint bY bEquation
        x.2.1 WJoint y.2.1 hXSpan hJointSpan hYSpan (I.inst.eqSpace y.1.1)
        hEquationSpan hbX hbJoint hXJoint hYJoint hTargetSide source
        (I.inst.eqFun y.1.1)
    have hside :
        resLE hYSide
          (generatorFunctionalLinearMap bY y.2.1 hYSpan hbY target) =
          I.inst.eqFun y.1.1 := by
      exact generatorFunctionalExtensionTargetCoordinatesByGenerators_target_side
        bX bJoint bY bEquation x.2.1 WJoint y.2.1 hXSpan hJointSpan hYSpan
        (I.inst.eqSpace y.1.1) hEquationSpan hbX hbJoint hbY
        hXJoint hYJoint hTargetSide hYSide source
        (I.inst.eqFun y.1.1) hnonempty
    let g : GlobalBlockColor y :=
      ⟨generatorFunctionalLinearMap bY y.2.1 hYSpan hbY target, hside⟩
    exact g

/-- Read the scanned target colors in the common finite alphabet. -/
def globalBlockOneToOneScanFunction
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 y.2) : Fin (2 ^ ell) → Fin (2 ^ ell) :=
  fun i => globalBlockColorEquivFin y (globalBlockOneToOneScanColor I hthin hOne i)

theorem globalBlockOneToOneScanColor_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 y.2) (i : Fin (2 ^ ell)) :
    globalBlockOneToOneScanColor I hthin hOne i =
      globalBlockOneToOneColorEquivCanonical hthin hOne
        ((globalBlockColorEquivFin x).symm i) := by
  classical
  let bitsX := localSubspaceEncodeOfBlockSpan I x.1.2 x.2.1
  let bitsY := localSubspaceEncodeOfBlockSpan I y.1.2 y.2.1
  have hxle : x.2.1 ≤ coordSpace (x.1.1.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace x.1.1]
    exact blockVertex_le_varSpace x.2
  have hyle : y.2.1 ≤ coordSpace (y.1.1.biUnion I.inst.vars) := by
    rw [← I.inst.varSpace_eq_coordSpace y.1.1]
    exact blockVertex_le_varSpace y.2
  have hxdecode : localSubspaceDecodeToAmbient I x.1.2 bitsX = x.2.1 := by
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I x.1.2 x.2.1 hxle
  have hydecode : localSubspaceDecodeToAmbient I y.1.2 bitsY = y.2.1 := by
    exact localSubspaceDecodeToAmbient_encodeOfBlockSpan I y.1.2 y.2.1 hyle
  let bX := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX x.1.1)
  let bY := greedyIndependentGeneratorSet
    (blockSpanGenerators I y.1.2 bitsY y.1.1)
  let bJoint := greedyIndependentGeneratorSet
    (blockSpanGenerators I x.1.2 bitsX y.1.1)
  let bEquation := greedyIndependentGeneratorSet (equationSpaceGenerators I y.1.1)
  let WJoint : Submodule F2 (Fin I.n → F2) :=
    x.2.1 ⊔ I.inst.eqSpace y.1.1
  have hXSpan : Submodule.span F2 (bX : Set (Fin I.n → F2)) = x.2.1 := by
    calc
      Submodule.span F2 (bX : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I x.1.2 bitsX ⊔
            (I.inst.eqSpace x.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I x.1.2 bitsX x.1.1
      _ = x.2.1 := by
        rw [hxdecode]
        exact sup_eq_left.mpr (blockVertex_side_le x.2)
  have hYSpan : Submodule.span F2 (bY : Set (Fin I.n → F2)) = y.2.1 := by
    calc
      Submodule.span F2 (bY : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I y.1.2 bitsY ⊔
            (I.inst.eqSpace y.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I y.1.2 bitsY y.1.1
      _ = y.2.1 := by
        rw [hydecode]
        exact sup_eq_left.mpr (blockVertex_side_le y.2)
  have hJointSpan : Submodule.span F2 (bJoint : Set (Fin I.n → F2)) = WJoint := by
    calc
      Submodule.span F2 (bJoint : Set (Fin I.n → F2)) =
          localSubspaceDecodeToAmbient I x.1.2 bitsX ⊔
            (I.inst.eqSpace y.1.1 : Submodule F2 (Fin I.n → F2)) := by
        exact blockSpanGreedyGeneratorSet_span I x.1.2 bitsX y.1.1
      _ = WJoint := by rw [hxdecode]
  have hEquationSpan : Submodule.span F2 (bEquation : Set (Fin I.n → F2)) =
      I.inst.eqSpace y.1.1 := by
    exact equationSpaceGreedyGeneratorSet_span I y.1.1
  have hbX : LinearIndependent F2 (fun v : bX => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hbY : LinearIndependent F2 (fun v : bY => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hbJoint : LinearIndependent F2
      (fun v : bJoint => (v : Fin I.n → F2)) := by
    exact greedyIndependentGeneratorSet_linearIndependent _
  have hXJoint : x.2.1 ≤ WJoint := le_sup_left
  have hYJoint : y.2.1 ≤ WJoint := by
    change y.2.1 ≤ x.2.1 ⊔ I.inst.eqSpace y.1.1
    rw [(blockOneToOne_spans_eq hOne).1]
    exact le_sup_right
  have hYSide : I.inst.eqSpace y.1.1 ≤ y.2.1 := blockVertex_side_le y.2
  have hTargetSide : I.inst.eqSpace y.1.1 ≤ WJoint := le_sup_right
  let f : GlobalBlockColor x := (globalBlockColorEquivFin x).symm i
  let source : bX → F2 :=
    generatorFunctionalCoordinates bX x.2.1 hXSpan f.1
  have hsource_eval :
      generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source = f.1 := by
    dsimp [source]
    exact generatorFunctionalLinearMap_coordinates bX x.2.1 hXSpan hbX f.1
  have hnonempty :
      (generatorFunctionalRestrictionCodes bJoint WJoint hJointSpan hbJoint
        x.2.1 (I.inst.eqSpace y.1.1) hXJoint hTargetSide
        (generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source)
        (I.inst.eqFun y.1.1)).Nonempty := by
    rw [hsource_eval]
    exact globalBlockJointRestrictionCodes_nonempty I hthin bJoint hJointSpan hbJoint f
  let target : bY → F2 :=
    generatorFunctionalExtensionTargetCoordinatesByGenerators bX bJoint bY bEquation
      x.2.1 WJoint y.2.1 hXSpan hJointSpan hYSpan (I.inst.eqSpace y.1.1)
      hEquationSpan hbX hbJoint hXJoint hYJoint hTargetSide source
      (I.inst.eqFun y.1.1)
  have hside :
      resLE hYSide
        (generatorFunctionalLinearMap bY y.2.1 hYSpan hbY target) =
        I.inst.eqFun y.1.1 := by
    exact generatorFunctionalExtensionTargetCoordinatesByGenerators_target_side
      bX bJoint bY bEquation x.2.1 WJoint y.2.1 hXSpan hJointSpan hYSpan
      (I.inst.eqSpace y.1.1) hEquationSpan hbX hbJoint hbY
      hXJoint hYJoint hTargetSide hYSide source
      (I.inst.eqFun y.1.1) hnonempty
  let g : GlobalBlockColor y :=
    ⟨generatorFunctionalLinearMap bY y.2.1 hYSpan hbY target, hside⟩
  have hscan : globalBlockOneToOneScanColor I hthin hOne i = g := by
    unfold globalBlockOneToOneScanColor
    change g = g
    rfl
  let hφ : LocalFun WJoint :=
    generatorFunctionalLinearMap bJoint WJoint hJointSpan hbJoint
      (generatorFunctionalRestrictionCoordinatesByGenerators bJoint bX bEquation WJoint
        hJointSpan hbJoint x.2.1 (I.inst.eqSpace y.1.1) hXSpan hEquationSpan hXJoint
        hTargetSide (generatorFunctionalLinearMap bX x.2.1 hXSpan hbX source)
        (I.inst.eqFun y.1.1))
  have hφsource : resLE hXJoint hφ = f.1 := by
    dsimp [hφ]
    exact (generatorFunctionalExtensionTargetCoordinatesByGenerators_joint_spec
      bX bJoint bEquation x.2.1 WJoint hXSpan hJointSpan (I.inst.eqSpace y.1.1)
      hEquationSpan hbX hbJoint hXJoint hTargetSide source (I.inst.eqFun y.1.1)
      hnonempty).1.trans
      hsource_eval
  have hφside : resLE hTargetSide hφ = I.inst.eqFun y.1.1 := by
    dsimp [hφ]
    exact (generatorFunctionalExtensionTargetCoordinatesByGenerators_joint_spec
      bX bJoint bEquation x.2.1 WJoint hXSpan hJointSpan (I.inst.eqSpace y.1.1)
      hEquationSpan hbX hbJoint hXJoint hTargetSide source (I.inst.eqFun y.1.1)
      hnonempty).2
  have hφtarget : g.1 = resLE hYJoint hφ := by
    dsimp [g, hφ, target]
    exact (generatorFunctionalExtensionTargetCoordinatesByGenerators_eval
      bX bJoint bY bEquation x.2.1 WJoint y.2.1 hXSpan hJointSpan hYSpan
      (I.inst.eqSpace y.1.1) hEquationSpan hbX hbJoint hbY hXJoint hYJoint hTargetSide
      source (I.inst.eqFun y.1.1))
  obtain ⟨G, hG⟩ := hφ.exists_extend
  obtain ⟨z, hz⟩ := exists_blockAnswer_vector G
  have hφG : globalRes (dotFun z) WJoint = hφ := by
    rw [globalRes, hz]
    exact hG
  have hfG : f.1 = globalRes (dotFun z) x.2.1 := by
    calc
      f.1 = resLE hXJoint hφ := hφsource.symm
      _ = resLE hXJoint (globalRes (dotFun z) WJoint) := by rw [hφG]
      _ = globalRes (dotFun z) x.2.1 := by rw [resLE_globalRes]
  have hgG : g.1 = globalRes (dotFun z) y.2.1 := by
    calc
      g.1 = resLE hYJoint hφ := hφtarget
      _ = resLE hYJoint (globalRes (dotFun z) WJoint) := by rw [hφG]
      _ = globalRes (dotFun z) y.2.1 := by rw [resLE_globalRes]
  have hXSideGlobal : (I.inst.sideCondition x.1.1).H ≤ x.2.1 :=
    blockVertex_side_le x.2
  have hYSideGlobal : (I.inst.sideCondition y.1.1).H ≤ y.2.1 :=
    blockVertex_side_le y.2
  have hGsideX : blockGlobalRespects (inst := I.inst) x.1.1 (dotFun z) := by
    unfold blockGlobalRespects
    change resLE (le_top : (I.inst.sideCondition x.1.1).H ≤
        (⊤ : Submodule F2 (Fin I.n → F2)))
        (globalRes (dotFun z) (⊤ : Submodule F2 (Fin I.n → F2))) =
      (I.inst.sideCondition x.1.1).h
    rw [resLE_globalRes]
    calc
      globalRes (dotFun z) (I.inst.sideCondition x.1.1).H =
          resLE hXSideGlobal
            (globalRes (dotFun z) x.2.1) := by
        exact (resLE_globalRes hXSideGlobal (dotFun z)).symm
      _ = resLE hXSideGlobal f.1 := by rw [hfG]
      _ = (I.inst.sideCondition x.1.1).h := f.2
  have hGsideY : blockGlobalRespects (inst := I.inst) y.1.1 (dotFun z) := by
    unfold blockGlobalRespects
    change resLE (le_top : (I.inst.sideCondition y.1.1).H ≤
        (⊤ : Submodule F2 (Fin I.n → F2)))
        (globalRes (dotFun z) (⊤ : Submodule F2 (Fin I.n → F2))) =
      (I.inst.sideCondition y.1.1).h
    rw [resLE_globalRes]
    calc
      globalRes (dotFun z) (I.inst.sideCondition y.1.1).H =
          resLE hYSideGlobal (globalRes (dotFun z) y.2.1) := by
        exact (resLE_globalRes hYSideGlobal (dotFun z)).symm
      _ = resLE hYSideGlobal g.1 := by
        exact congrArg (fun q : LocalFun y.2.1 => resLE hYSideGlobal q) hgG.symm
      _ = (I.inst.sideCondition y.1.1).h := g.2
  have hmap : blockOneToOneColorEquiv hthin hOne f = g :=
    blockOneToOneColorEquiv_globalRes hthin hOne z hGsideX hGsideY hfG hgG
  have hcanonical :
      globalBlockOneToOneColorEquivCanonical hthin hOne f = g := by
    rw [globalBlockOneToOneColorEquivCanonical_eq_blockOneToOneColorEquiv
      hthin hOne]
    exact hmap
  calc
    globalBlockOneToOneScanColor I hthin hOne i = g := hscan
    _ = globalBlockOneToOneColorEquivCanonical hthin hOne f := hcanonical.symm

theorem globalBlockOneToOneScanFunction_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    globalBlockOneToOneScanFunction I hthin hOne =
      globalBlockOneToOnePermCanonical hthin hOne := by
  funext i
  dsimp [globalBlockOneToOneScanFunction]
  rw [globalBlockOneToOneScanColor_eq_canonical]
  unfold globalBlockOneToOnePermCanonical
  simp only [Equiv.trans_apply]

/-- The constraint code of a 1-to-1 edge built from the scanned permutation; it equals the encoding
of `globalBlockOneToOneConstraint`. -/
def globalBlockOneToOneConstraintCodeFromScan
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    ConstraintCode (2 ^ ell) (2 ^ (ell - 1)) :=
  .inl (finFunctionEncode (2 ^ ell) (2 ^ ell)
    (globalBlockOneToOneScanFunction I hthin hOne))

theorem globalBlockOneToOneConstraintCodeFromScan_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    {x y : GlobalBlockVertex I.inst ell k}
    (hOne : blockOneToOne x.2 y.2) :
    globalBlockOneToOneConstraintCodeFromScan I hthin hOne =
      constraintEncode (globalBlockOneToOneConstraint hthin hOne) := by
  unfold globalBlockOneToOneConstraintCodeFromScan
  rw [globalBlockOneToOneScanFunction_eq_canonical]
  rfl

/-! ## Unified finite constraint scan -/

/-- The complete finite edge evaluator, including the diagonal and absent-edge cases.

The 1-to-1 and 2-to-2 cases use the exhaustive joint-span scans above, so the constraint code is
computed by the finite scans rather than taken from the canonical semantic constraint. -/
def globalBlockGameConstraintCodeFromScan
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (x y : GlobalBlockVertex I.inst ell k) :
    Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) := by
  classical
  exact if hxy : x = y then
    some (constraintEncode
      (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) 1))
  else if hOne : blockOneToOne x.2 y.2 then
    some (globalBlockOneToOneConstraintCodeFromScan I hthin hOne)
  else if hTwo : blockTwoToTwo x.2 y.2 then
    some (globalBlockTwoToTwoConstraintCodeFromScan I hthin hell hTwo)
  else none

theorem globalBlockGameConstraintCodeFromScan_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (x y : GlobalBlockVertex I.inst ell k) :
    globalBlockGameConstraintCodeFromScan I hthin hell x y =
      globalBlockGameConstraintCode hthin hell x y := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [globalBlockGameConstraintCodeFromScan, globalBlockGameConstraintCode,
      globalBlockGameConstraint]
  · by_cases hOne : blockOneToOne x.2 y.2
    · have hEdge : globalBlockEdge x y := ⟨hxy, Or.inl hOne⟩
      simp [globalBlockGameConstraintCodeFromScan, globalBlockGameConstraintCode,
        globalBlockGameConstraint, globalBlockEdgeConstraint, hxy, hEdge, hOne,
        globalBlockOneToOneConstraintCodeFromScan_eq_canonical I hthin hOne]
    · by_cases hTwo : blockTwoToTwo x.2 y.2
      · have hEdge : globalBlockEdge x y := ⟨hxy, Or.inr hTwo⟩
        simp [globalBlockGameConstraintCodeFromScan, globalBlockGameConstraintCode,
          globalBlockGameConstraint, globalBlockEdgeConstraint, hxy, hEdge, hOne, hTwo,
          globalBlockTwoToTwoConstraintCodeFromScan_eq_canonical I hthin hell hTwo]
      · have hNoEdge : ¬ globalBlockEdge x y := by
          intro hEdge
          rcases hEdge.2 with hOne' | hTwo'
          · exact hOne hOne'
          · exact hTwo hTwo'
        have hConstraintNone : globalBlockEdgeConstraint hthin hell x y = none :=
          (globalBlockEdgeConstraint_eq_none_iff hthin hell x y).2 hNoEdge
        simp [globalBlockGameConstraintCodeFromScan, globalBlockGameConstraintCode,
          globalBlockGameConstraint, hxy, hConstraintNone, hOne, hTwo]

theorem localCharacteristicGlobalBlockGameConstraintCode?_eq_scan
    {I : BundledThreeLin} {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (a b : LocalCharacteristicGlobalBlockVertexCode I k) :
    localCharacteristicGlobalBlockGameConstraintCode? hthin hell a b =
      match localCharacteristicGlobalBlockVertexDecode? I ell k a,
        localCharacteristicGlobalBlockVertexDecode? I ell k b with
      | some x, some y => globalBlockGameConstraintCodeFromScan I hthin hell x y
      | _, _ => none := by
  classical
  cases ha : localCharacteristicGlobalBlockVertexDecode? I ell k a with
  | none =>
      cases hb : localCharacteristicGlobalBlockVertexDecode? I ell k b with
      | none => simp [localCharacteristicGlobalBlockGameConstraintCode?, ha, hb]
      | some y => simp [localCharacteristicGlobalBlockGameConstraintCode?, ha, hb]
  | some x =>
      cases hb : localCharacteristicGlobalBlockVertexDecode? I ell k b with
      | none => simp [localCharacteristicGlobalBlockGameConstraintCode?, ha, hb]
      | some y =>
          simp [localCharacteristicGlobalBlockGameConstraintCode?, ha, hb,
            globalBlockGameConstraintCodeFromScan_eq_canonical]

/-! ## Scan-backed BLC relation table -/

/-- Evaluate a local-characteristic edge code using the finite joint-span scans. -/
def localCharacteristicGlobalBlockGameConstraintCodeFromScan?
    {I : BundledThreeLin} {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (a b : LocalCharacteristicGlobalBlockVertexCode I k) :
    Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) :=
  match localCharacteristicGlobalBlockVertexDecode? I ell k a,
      localCharacteristicGlobalBlockVertexDecode? I ell k b with
  | some x, some y => globalBlockGameConstraintCodeFromScan I hthin hell x y
  | _, _ => none

theorem localCharacteristicGlobalBlockGameConstraintCodeFromScan?_eq_canonical
    {I : BundledThreeLin} {ell k : ℕ}
    (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (a b : LocalCharacteristicGlobalBlockVertexCode I k) :
    localCharacteristicGlobalBlockGameConstraintCodeFromScan? hthin hell a b =
      localCharacteristicGlobalBlockGameConstraintCode? hthin hell a b := by
  unfold localCharacteristicGlobalBlockGameConstraintCodeFromScan?
  exact (localCharacteristicGlobalBlockGameConstraintCode?_eq_scan hthin hell a b).symm

/-- The BLC conflict test after decoding a constraint code produced by the scan. -/
def localCharacteristicBLCConflictFromScan?
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (a b : LocalCharacteristicBLCVertexCode I ell k) : Prop :=
  match localCharacteristicGlobalBlockGameConstraintCodeFromScan? hthin hell a.1 b.1 with
  | some code =>
      match constraintDecode? code with
      | some c => ¬ TransitiveFamily.cloudCompatible c a.2 b.2
      | none => False
  | none => False

theorem localCharacteristicBLCConflictFromScan?_iff
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell)
    (a b : LocalCharacteristicBLCVertexCode I ell k) :
    localCharacteristicBLCConflictFromScan? hthin hell a b ↔
      localCharacteristicBLCConflict? hthin hell a b := by
  classical
  cases ha : localCharacteristicGlobalBlockVertexDecode? I ell k a.1 with
  | none => simp [localCharacteristicBLCConflictFromScan?,
      localCharacteristicBLCConflict?, localCharacteristicGlobalBlockGameConstraintCodeFromScan?,
      ha]
  | some x =>
      cases hb : localCharacteristicGlobalBlockVertexDecode? I ell k b.1 with
      | none => simp [localCharacteristicBLCConflictFromScan?,
          localCharacteristicBLCConflict?, localCharacteristicGlobalBlockGameConstraintCodeFromScan?,
          ha, hb]
      | some y =>
          cases hgame : globalBlockGameConstraint hthin hell x y with
          | none =>
              simp [localCharacteristicBLCConflictFromScan?,
                localCharacteristicBLCConflict?,
                localCharacteristicGlobalBlockGameConstraintCodeFromScan?, ha, hb,
                globalBlockGameConstraintCodeFromScan_eq_canonical, globalBlockGameConstraintCode,
                hgame]
          | some c =>
              simp [localCharacteristicBLCConflictFromScan?,
                localCharacteristicBLCConflict?,
                localCharacteristicGlobalBlockGameConstraintCodeFromScan?, ha, hb,
                globalBlockGameConstraintCodeFromScan_eq_canonical, globalBlockGameConstraintCode,
                hgame]

/-- The finite BLC conflict table emitted from the scan-backed edge evaluator. -/
def localCharacteristicBLCRelationTableFromScan
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    Finset
      (LocalCharacteristicBLCVertexCode I ell k ×
        LocalCharacteristicBLCVertexCode I ell k) := by
  classical
  exact (localCharacteristicBLCVertexCodeImage I ell k).product
      (localCharacteristicBLCVertexCodeImage I ell k) |>.filter
    (fun z => localCharacteristicBLCConflictFromScan? hthin hell z.1 z.2)

theorem localCharacteristicBLCRelationTableFromScan_eq_canonical
    {I : BundledThreeLin} {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    localCharacteristicBLCRelationTableFromScan (I := I) (k := k) hthin hell =
      localCharacteristicBLCRelationTable (I := I) (k := k) hthin hell := by
  classical
  ext z
  simp only [localCharacteristicBLCRelationTableFromScan,
    localCharacteristicBLCRelationTable, Finset.mem_filter]
  rw [localCharacteristicBLCConflictFromScan?_iff]

/-- The BLC conflict table of `localCharacteristicBLCRelationTableFromScan`, each ordered pair
written in its fixed-width bit encoding. -/
def encodedLocalCharacteristicBLCRelationTableFromScan
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool) := by
  classical
  exact (localCharacteristicBLCRelationTableFromScan (I := I) (k := k) hthin hell).image
    (canonicalLocalCharacteristicBLCOrderedPairEncoding I ell k).encode

theorem encodedLocalCharacteristicBLCRelationTableFromScan_eq_canonical
    (I : BundledThreeLin) {ell k : ℕ} (hthin : I.inst.PairwiseThin)
    (hell : 1 ≤ ell) :
    encodedLocalCharacteristicBLCRelationTableFromScan (k := k) I hthin hell =
      encodedLocalCharacteristicBLCRelationTable (k := k) I hthin hell := by
  unfold encodedLocalCharacteristicBLCRelationTableFromScan
  unfold encodedLocalCharacteristicBLCRelationTable
  rw [localCharacteristicBLCRelationTableFromScan_eq_canonical]

/-! ## Source-bit candidate enumeration -/

/-- Decode a source bitstring and enumerate its finite local-characteristic vertex candidates.

The result is dependent because the decoded source cardinalities determine the candidate-code
type.  Invalid equation tables or nonregular sources return `none`; no source promise is hidden
inside the candidate stream.
-/
def localCharacteristicGlobalBlockVertexCandidateCodesFromBits
    (n m k : ℕ)
    (bits : Fin (threeLinTableBitCount n m) → Bool) :
    Option (Σ I : BundledThreeLin,
      Finset (LocalCharacteristicGlobalBlockVertexCode I k)) := by
  exact match decodeBundledThreeLinBits n m bits with
  | some I => some ⟨I, localCharacteristicGlobalBlockVertexCandidateCodes I k⟩
  | none => none

theorem localCharacteristicGlobalBlockVertexCandidateCodesFromBits_encode
    (I : BundledThreeLin) (k : ℕ) :
    localCharacteristicGlobalBlockVertexCandidateCodesFromBits I.n I.m k
        (encodeBundledThreeLinBits I) =
      some ⟨I, localCharacteristicGlobalBlockVertexCandidateCodes I k⟩ := by
  simp [localCharacteristicGlobalBlockVertexCandidateCodesFromBits,
    decodeBundledThreeLinBits_encode]

/-- Decode a source bitstring and emit its scan-backed fixed-width relation table. -/
def encodedLocalCharacteristicBLCRelationTableFromBits
    (n m ell k : ℕ) (hell : 1 ≤ ell)
    (bits : Fin (threeLinTableBitCount n m) → Bool) :
    Option (Σ I : BundledThreeLin,
      Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)) := by
  exact match decodeBundledThreeLinBits n m bits with
  | some I =>
      some ⟨I,
        encodedLocalCharacteristicBLCRelationTableFromScan
          (I := I) I.regular.thin hell⟩
  | none => none

theorem encodedLocalCharacteristicBLCRelationTableFromBits_encode
    (I : BundledThreeLin) (ell k : ℕ) (hell : 1 ≤ ell) :
    encodedLocalCharacteristicBLCRelationTableFromBits I.n I.m ell k hell
        (encodeBundledThreeLinBits I) =
      some ⟨I,
        encodedLocalCharacteristicBLCRelationTableFromScan
          (I := I) I.regular.thin hell⟩ := by
  simp [encodedLocalCharacteristicBLCRelationTableFromBits,
    decodeBundledThreeLinBits_encode]

/-! ## Fixed-width constraint output -/

/-- The width needed to encode either an absent constraint or a complete constraint code, in one
canonical bit word. -/
def constraintCodeBitWidth (n t : ℕ) : ℕ :=
  Nat.clog 2 (max 1 (Fintype.card (Option (ConstraintCode n t))))

theorem optionConstraintCode_card_le_pow (n t : ℕ) :
    Fintype.card (Option (ConstraintCode n t)) ≤ 2 ^ constraintCodeBitWidth n t := by
  unfold constraintCodeBitWidth
  exact (Nat.le_max_right 1 _).trans (Nat.le_pow_clog (by norm_num) _)

/-- The total binary representation for the optional output of the KMS edge evaluator. -/
def canonicalConstraintCodeEncoding (n t : ℕ) :
    CanonicalBitEncoding (Option (ConstraintCode n t)) where
  bits := constraintCodeBitWidth n t
  fits := optionConstraintCode_card_le_pow n t
  default := none

@[simp] theorem canonicalConstraintCodeEncoding_decode_encode
    (n t : ℕ) (code : Option (ConstraintCode n t)) :
    (canonicalConstraintCodeEncoding n t).decode
        ((canonicalConstraintCodeEncoding n t).encode code) = code :=
  CanonicalBitEncoding.decode_encode _ _

/-- Encode a semantic constraint in the fixed-width output alphabet. -/
def constraintOutputEncode {n t : ℕ} (c : Constraint n t) :
    Fin (constraintCodeBitWidth n t) → Bool :=
  (canonicalConstraintCodeEncoding n t).encode (some (constraintEncode c))

@[simp] theorem canonicalConstraintCodeEncoding_decode_constraintOutputEncode
    {n t : ℕ} (c : Constraint n t) :
    (canonicalConstraintCodeEncoding n t).decode (constraintOutputEncode c) =
      some (constraintEncode c) := by
  exact canonicalConstraintCodeEncoding_decode_encode n t (some (constraintEncode c))

/-! ## Exhaustive cloud compatibility scan -/

/-- The finite pair stream searched by the BLC cloud predicate. -/
def cloudCompatibilityPairs {n t : ℕ} (c : Constraint n t)
    (A B : Boolean.BooleanCube n) : Finset (Fin n × Fin n) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).product
      (Finset.univ : Finset (Fin n))).filter
    (fun p => A p.1 = true ∧ B p.2 = true ∧ accepts c p.1 p.2)

theorem cloudCompatible_iff_cloudCompatibilityPairs_nonempty
    {n t : ℕ} (c : Constraint n t)
    (A B : Boolean.BooleanCube n) :
    TransitiveFamily.cloudCompatible c A B ↔
      (cloudCompatibilityPairs c A B).Nonempty := by
  classical
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · exact ⟨ha, hb, hab⟩
  · rintro ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hp⟩
    rcases p with ⟨a, b⟩
    exact ⟨a, hp.1, b, hp.2.1, hp.2.2⟩

theorem cloudCompatibilityPairs_card_le
    {n t : ℕ} (c : Constraint n t)
    (A B : Boolean.BooleanCube n) :
    (cloudCompatibilityPairs c A B).card ≤ n ^ 2 := by
  classical
  unfold cloudCompatibilityPairs
  calc
    (((Finset.univ : Finset (Fin n)).product
      (Finset.univ : Finset (Fin n))).filter
        (fun p => A p.1 = true ∧ B p.2 = true ∧ accepts c p.1 p.2)).card ≤
        ((Finset.univ : Finset (Fin n)).product
          (Finset.univ : Finset (Fin n))).card :=
      Finset.card_filter_le _ _
    _ = n ^ 2 := by
      simp [Finset.product_eq_sprod, pow_two]

end
end ComputationalEncoding
end UniqueGames.KMS
