import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.AffineOuter
import Mathlib.Data.Fintype.EquivFin
import Probability.Average.Lemmas

/-!
# UniqueGames.ConstantRegime.CompressedQary.AffineProjection.AffineOuterListSoundness

Bounded-list soundness interface for affine outer instances.

This file defines the value of bounded-list assignments and relates it to ordinary single-label
value. It also constructs right lists from left lists under a right-degree bound and bounds
list value using ordinary soundness.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Embed a finset with cardinality at most `N` into `Fin N`. -/
noncomputable def finsetPadArrayEmbedding {α : Type*} [Inhabited α]
    (s : Finset α) (N : ℕ) (h : s.card ≤ N) : { x // x ∈ s } ↪ Fin N := by
  classical
  have hcard : Fintype.card { x // x ∈ s } ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact h
  exact Classical.choice (Function.Embedding.nonempty_of_card_le hcard)

/-- Pad a finset of size at most `N` to an array indexed by `Fin N`. -/
noncomputable def finsetPadArray {α : Type*} [Inhabited α]
    (s : Finset α) (N : ℕ) (h : s.card ≤ N) : Fin N → α := by
  classical
  let e := finsetPadArrayEmbedding s N h
  exact fun i =>
    if hi : ∃ x : { x // x ∈ s }, e x = i then (Classical.choose hi).1 else default

/-- Every member of a bounded finset appears in its padded array. -/
theorem mem_finsetPadArray {α : Type*} [Inhabited α]
    (s : Finset α) {N : ℕ} (h : s.card ≤ N) {a : α} (ha : a ∈ s) :
    ∃ i : Fin N, finsetPadArray s N h i = a := by
  classical
  let e := finsetPadArrayEmbedding s N h
  let x : { x // x ∈ s } := ⟨a, ha⟩
  refine ⟨e x, ?_⟩
  unfold finsetPadArray
  let hix : ∃ y : { x // x ∈ s }, e y = e x := ⟨x, rfl⟩
  change
    (if hi : ∃ y : { x // x ∈ s }, e y = e x then (Classical.choose hi).1 else default) =
      a
  rw [dite_eq_left hix]
  have hchoose : e (Classical.choose hix) = e x := Classical.choose_spec hix
  have hxy : Classical.choose hix = x := e.injective hchoose
  change (Classical.choose hix).1 = a
  rw [hxy]

namespace AffineLongCodeOuter

variable {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D)

/-- A bounded-list assignment satisfies edge `(u,k)` if a listed left label maps to a listed
right label under the affine edge constraint. -/
def listSatisfied
    (LU : G.U → Finset (AffineLabelSpace q m))
    (LV : G.V → Finset (AffineLabelSpace q m))
    (u : G.U) (k : Fin D) : Prop :=
  ∃ lamU ∈ LU u,
  ∃ lamV ∈ LV (G.edgeVertex u k),
    (G.edgeAffine u k).toMap.eval lamU = lamV

/-- Uniform satisfied-edge fraction for bounded-list affine outer labelings. -/
def listValue
    (LU : G.U → Finset (AffineLabelSpace q m))
    (LV : G.V → Finset (AffineLabelSpace q m)) : ℝ := by
  classical
  exact Probability.avg fun uk : G.U × Fin D =>
    if G.listSatisfied LU LV uk.1 uk.2 then 1 else 0

/-- `G` has `(NU,NV)` bounded-list soundness at value `ν`. -/
def ListSound (NU NV : ℕ) (ν : ℝ) : Prop :=
  ∀ LU LV,
    (∀ u, (LU u).card ≤ NU) →
    (∀ v, (LV v).card ≤ NV) →
      G.listValue LU LV ≤ ν

/-- Singleton list satisfaction is exactly ordinary affine edge satisfaction. -/
theorem listSatisfied_singleton_iff
    (labU : G.LeftLabeling) (labV : G.RightLabeling)
    (u : G.U) (k : Fin D) :
    G.listSatisfied (fun u => {labU u}) (fun v => {labV v}) u k ↔
      (G.edgeAffine u k).toMap.eval (labU u) = labV (G.edgeVertex u k) := by
  classical
  constructor
  · rintro ⟨lamU, hlamU, lamV, hlamV, hmap⟩
    simp at hlamU hlamV
    rw [hlamU, hlamV] at hmap
    exact hmap
  · intro h
    refine ⟨labU u, by simp, labV (G.edgeVertex u k), by simp, h⟩

@[simp]
theorem listValue_singletons_eq_value
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    G.listValue (fun u => {labU u}) (fun v => {labV v}) = G.value labU labV := by
  classical
  apply Probability.avg_eq_of_const
  intro uk
  simp [edgeSatisfied, listSatisfied_singleton_iff]

/-- Bounded-list soundness with list sizes at least one implies ordinary soundness. -/
theorem ListSound.to_ordinary_soundness
    {NU NV : ℕ} {ν : ℝ} (hlist : G.ListSound NU NV ν)
    (hNU : 1 ≤ NU) (hNV : 1 ≤ NV)
    (labU : G.LeftLabeling) (labV : G.RightLabeling) :
    G.value labU labV ≤ ν := by
  rw [← G.listValue_singletons_eq_value labU labV]
  exact hlist (fun u => {labU u}) (fun v => {labV v})
    (fun _ => by simp [hNU]) (fun _ => by simp [hNV])

/-- Incidences `(u,k)` entering a fixed right vertex `v`. -/
def rightIncidences (v : G.V) : Finset (G.U × Fin D) := by
  classical
  exact Finset.univ.filter (fun uk : G.U × Fin D => G.edgeVertex uk.1 uk.2 = v)

/-- A right-degree bound for the affine outer incidence graph. -/
def RightDegreeBound (B : ℕ) : Prop :=
  ∀ v : G.V, (G.rightIncidences v).card ≤ B

/--
Right lists induced from left lists by applying all affine edge maps entering each right vertex.
-/
def rightListsFromLeft
    (LU : G.U → Finset (AffineLabelSpace q m)) (v : G.V) :
    Finset (AffineLabelSpace q m) := by
  classical
  exact (G.rightIncidences v).biUnion fun uk =>
    (LU uk.1).image (G.edgeAffine uk.1 uk.2).toMap.eval

@[simp]
theorem mem_rightIncidences_iff (v : G.V) (uk : G.U × Fin D) :
    uk ∈ G.rightIncidences v ↔ G.edgeVertex uk.1 uk.2 = v := by
  classical
  simp [rightIncidences]

/-- Right lists induced from `N`-bounded left lists have size at most `B * N`. -/
theorem rightListsFromLeft_card_le
    (LU : G.U → Finset (AffineLabelSpace q m)) {N B : ℕ}
    (hLU : ∀ u, (LU u).card ≤ N)
    (hright : G.RightDegreeBound B)
    (v : G.V) :
    (G.rightListsFromLeft LU v).card ≤ B * N := by
  classical
  calc
    (G.rightListsFromLeft LU v).card
        ≤ (G.rightIncidences v).sum (fun uk =>
            ((LU uk.1).image (G.edgeAffine uk.1 uk.2).toMap.eval).card) := by
          unfold rightListsFromLeft
          exact Finset.card_biUnion_le
    _ ≤ (G.rightIncidences v).sum (fun _uk => N) := by
          apply Finset.sum_le_sum
          intro uk _
          exact le_trans Finset.card_image_le (hLU uk.1)
    _ = (G.rightIncidences v).card * N := by
          simp [Nat.mul_comm]
    _ ≤ B * N := by
          exact Nat.mul_le_mul_right N (hright v)

/--
If a left label is listed at `u`, then the induced right lists make edge `(u,k)` list-satisfied.
-/
theorem listSatisfied_rightListsFromLeft_of_mem
    (LU : G.U → Finset (AffineLabelSpace q m))
    {u : G.U} {k : Fin D} {lam : AffineLabelSpace q m}
    (hlam : lam ∈ LU u) :
    G.listSatisfied LU (G.rightListsFromLeft LU) u k := by
  classical
  refine ⟨lam, hlam, (G.edgeAffine u k).toMap.eval lam, ?_, rfl⟩
  unfold rightListsFromLeft
  rw [Finset.mem_biUnion]
  refine ⟨(u, k), ?_, ?_⟩
  · rw [G.mem_rightIncidences_iff]
  · exact Finset.mem_image.mpr ⟨lam, hlam, rfl⟩

/-- A padded bounded-list assignment satisfies edge `(u,k)` if some array entries satisfy the
affine constraint. -/
def arrayListSatisfied (NU NV : ℕ)
    (LU : G.U → Fin NU → AffineLabelSpace q m)
    (LV : G.V → Fin NV → AffineLabelSpace q m)
    (u : G.U) (k : Fin D) : Prop :=
  ∃ i : Fin NU, ∃ j : Fin NV,
    (G.edgeAffine u k).toMap.eval (LU u i) = LV (G.edgeVertex u k) j

/-- Indicator of padded bounded-list satisfaction for a single edge. -/
def arrayListIndicator (NU NV : ℕ)
    (LU : G.U → Fin NU → AffineLabelSpace q m)
    (LV : G.V → Fin NV → AffineLabelSpace q m)
    (u : G.U) (k : Fin D) : ℝ := by
  classical
  exact if G.arrayListSatisfied NU NV LU LV u k then 1 else 0

/-- Uniform satisfied-edge fraction for padded bounded-list affine outer labelings. -/
def arrayListValue (NU NV : ℕ)
    (LU : G.U → Fin NU → AffineLabelSpace q m)
    (LV : G.V → Fin NV → AffineLabelSpace q m) : ℝ :=
  Probability.avg fun uk : G.U × Fin D => G.arrayListIndicator NU NV LU LV uk.1 uk.2

theorem edgeSatisfied_nonneg
    (labU : G.LeftLabeling) (labV : G.RightLabeling) (u : G.U) (k : Fin D) :
    0 ≤ G.edgeSatisfied labU labV u k := by
  classical
  by_cases h : (G.edgeAffine u k).toMap.eval (labU u) = labV (G.edgeVertex u k)
  · simp [edgeSatisfied, h]
  · simp [edgeSatisfied, h]

theorem arrayListIndicator_nonneg (NU NV : ℕ)
    (LU : G.U → Fin NU → AffineLabelSpace q m)
    (LV : G.V → Fin NV → AffineLabelSpace q m)
    (u : G.U) (k : Fin D) :
    0 ≤ G.arrayListIndicator NU NV LU LV u k := by
  classical
  by_cases h : G.arrayListSatisfied NU NV LU LV u k
  · simp [arrayListIndicator, h]
  · simp [arrayListIndicator, h]

/--
Array-list satisfaction is dominated by the sum of the ordinary edge indicators over all
selector pairs.
-/
theorem arrayListIndicator_le_sum_edgeSatisfied
    (NU NV : ℕ)
    (LU : G.U → Fin NU → AffineLabelSpace q m)
    (LV : G.V → Fin NV → AffineLabelSpace q m)
    (u : G.U) (k : Fin D) :
    G.arrayListIndicator NU NV LU LV u k ≤
      ∑ i : Fin NU, ∑ j : Fin NV,
        G.edgeSatisfied (fun u => LU u i) (fun v => LV v j) u k := by
  classical
  unfold arrayListIndicator
  by_cases hsat : G.arrayListSatisfied NU NV LU LV u k
  · rcases hsat with ⟨i, j, hij⟩
    have hsat' : G.arrayListSatisfied NU NV LU LV u k := ⟨i, j, hij⟩
    have hterm :
        G.edgeSatisfied (fun u => LU u i) (fun v => LV v j) u k = 1 := by
      simp [edgeSatisfied, hij]
    have hinner_nonneg :
        ∀ j' ∈ (Finset.univ : Finset (Fin NV)),
          0 ≤ G.edgeSatisfied (fun u => LU u i) (fun v => LV v j') u k := by
      intro j' _
      exact G.edgeSatisfied_nonneg _ _ u k
    have hinner_ge :
        (1 : ℝ) ≤
          ∑ j' : Fin NV,
            G.edgeSatisfied (fun u => LU u i) (fun v => LV v j') u k := by
      rw [← hterm]
      exact Finset.single_le_sum hinner_nonneg (Finset.mem_univ j)
    have houter_nonneg :
        ∀ i' ∈ (Finset.univ : Finset (Fin NU)),
          0 ≤
            ∑ j' : Fin NV,
              G.edgeSatisfied (fun u => LU u i') (fun v => LV v j') u k := by
      intro i' _
      apply Finset.sum_nonneg
      intro j' _
      exact G.edgeSatisfied_nonneg _ _ u k
    have houter_ge :
        (∑ j' : Fin NV,
            G.edgeSatisfied (fun u => LU u i) (fun v => LV v j') u k) ≤
          ∑ i' : Fin NU, ∑ j' : Fin NV,
            G.edgeSatisfied (fun u => LU u i') (fun v => LV v j') u k := by
      exact Finset.single_le_sum houter_nonneg (Finset.mem_univ i)
    rw [ite_eq_left hsat']
    exact le_trans hinner_ge houter_ge
  · have hsum_nonneg :
        0 ≤
          ∑ i : Fin NU, ∑ j : Fin NV,
            G.edgeSatisfied (fun u => LU u i) (fun v => LV v j) u k := by
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      exact G.edgeSatisfied_nonneg _ _ u k
    rw [ite_eq_right hsat]
    exact hsum_nonneg

/--
Padded bounded-list value is at most `NU * NV` times the ordinary soundness bound.
-/
theorem arrayListValue_le_mul_ordinarySound
    (NU NV : ℕ) {s : ℝ}
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (LU : G.U → Fin NU → AffineLabelSpace q m)
    (LV : G.V → Fin NV → AffineLabelSpace q m) :
    G.arrayListValue NU NV LU LV ≤ (NU : ℝ) * (NV : ℝ) * s := by
  classical
  calc
    G.arrayListValue NU NV LU LV ≤
        Probability.avg (fun uk : G.U × Fin D =>
          ∑ i : Fin NU, ∑ j : Fin NV,
            G.edgeSatisfied (fun u => LU u i) (fun v => LV v j) uk.1 uk.2) := by
      unfold arrayListValue
      exact Probability.avg_le_avg
        (fun uk => G.arrayListIndicator_le_sum_edgeSatisfied NU NV LU LV uk.1 uk.2)
    _ = ∑ i : Fin NU, ∑ j : Fin NV,
          G.value (fun u => LU u i) (fun v => LV v j) := by
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Probability.avg_sum_comm]
      simp [value]
    _ ≤ ∑ i : Fin NU, ∑ _j : Fin NV, s := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hSound (fun u => LU u i) (fun v => LV v j)
    _ = (NU : ℝ) * (NV : ℝ) * s := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- If the padded arrays cover each finset list, then finset-list satisfaction implies
array-list satisfaction. -/
theorem listSatisfied_imp_arrayListSatisfied_of_mem
    (NU NV : ℕ)
    (LU : G.U → Finset (AffineLabelSpace q m))
    (LV : G.V → Finset (AffineLabelSpace q m))
    (AU : G.U → Fin NU → AffineLabelSpace q m)
    (AV : G.V → Fin NV → AffineLabelSpace q m)
    (hLU : ∀ u a, a ∈ LU u → ∃ i, AU u i = a)
    (hLV : ∀ v a, a ∈ LV v → ∃ j, AV v j = a)
    {u : G.U} {k : Fin D}
    (hsat : G.listSatisfied LU LV u k) :
    G.arrayListSatisfied NU NV AU AV u k := by
  rcases hsat with ⟨lamU, hlamU, lamV, hlamV, hmap⟩
  rcases hLU u lamU hlamU with ⟨i, hi⟩
  rcases hLV (G.edgeVertex u k) lamV hlamV with ⟨j, hj⟩
  refine ⟨i, j, ?_⟩
  rw [hi, hj]
  exact hmap

/-- Finset-list value is bounded by array-list value when the arrays contain the finset lists. -/
theorem listValue_le_arrayListValue_of_mem
    (NU NV : ℕ)
    (LU : G.U → Finset (AffineLabelSpace q m))
    (LV : G.V → Finset (AffineLabelSpace q m))
    (AU : G.U → Fin NU → AffineLabelSpace q m)
    (AV : G.V → Fin NV → AffineLabelSpace q m)
    (hLU : ∀ u a, a ∈ LU u → ∃ i, AU u i = a)
    (hLV : ∀ v a, a ∈ LV v → ∃ j, AV v j = a) :
    G.listValue LU LV ≤ G.arrayListValue NU NV AU AV := by
  classical
  unfold listValue arrayListValue
  apply Probability.avg_le_avg
  intro uk
  by_cases hsat : G.listSatisfied LU LV uk.1 uk.2
  · have harr : G.arrayListSatisfied NU NV AU AV uk.1 uk.2 :=
      G.listSatisfied_imp_arrayListSatisfied_of_mem NU NV LU LV AU AV hLU hLV hsat
    simp [arrayListIndicator, hsat, harr]
  · have hnonneg := G.arrayListIndicator_nonneg NU NV AU AV uk.1 uk.2
    simp [hsat]
    exact hnonneg

/--
Ordinary affine outer soundness implies bounded-list soundness with the expected `NU * NV`
loss.
-/
theorem ListSound.of_ordinarySound
    (NU NV : ℕ) {s ν : ℝ}
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hbudget : (NU : ℝ) * (NV : ℝ) * s ≤ ν) :
    G.ListSound NU NV ν := by
  classical
  intro LU LV hLUcard hLVcard
  let AU : G.U → Fin NU → AffineLabelSpace q m :=
    fun u => finsetPadArray (LU u) NU (hLUcard u)
  let AV : G.V → Fin NV → AffineLabelSpace q m :=
    fun v => finsetPadArray (LV v) NV (hLVcard v)
  have hLUmem : ∀ u a, a ∈ LU u → ∃ i, AU u i = a := by
    intro u a ha
    exact mem_finsetPadArray (LU u) (hLUcard u) ha
  have hLVmem : ∀ v a, a ∈ LV v → ∃ j, AV v j = a := by
    intro v a ha
    exact mem_finsetPadArray (LV v) (hLVcard v) ha
  calc
    G.listValue LU LV ≤ G.arrayListValue NU NV AU AV :=
      G.listValue_le_arrayListValue_of_mem NU NV LU LV AU AV hLUmem hLVmem
    _ ≤ (NU : ℝ) * (NV : ℝ) * s :=
      G.arrayListValue_le_mul_ordinarySound NU NV hSound AU AV
    _ ≤ ν := hbudget

/--
Ordinary soundness and a right-degree bound control the list value obtained by propagating
bounded left lists across incoming affine constraints.
-/
theorem listValue_rightListsFromLeft_le_of_ordinarySound
    (LU : G.U → Finset (AffineLabelSpace q m)) {N B : ℕ} {s ν : ℝ}
    (hLU : ∀ u, (LU u).card ≤ N)
    (hright : G.RightDegreeBound B)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s)
    (hbudget : (N : ℝ) * ((B * N : ℕ) : ℝ) * s ≤ ν) :
    G.listValue LU (G.rightListsFromLeft LU) ≤ ν := by
  exact (ListSound.of_ordinarySound (G := G) N (B * N) hSound hbudget)
    LU (G.rightListsFromLeft LU) hLU (fun v => G.rightListsFromLeft_card_le LU hLU hright v)

end AffineLongCodeOuter

/-- A bounded-list assignment satisfies edge `(u,k)` if a listed left label maps to a listed
right label under the affine edge constraint. -/
abbrev affineOuterListSatisfied
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D)
    (LU : G.U → Finset (AffineLabelSpace q m))
    (LV : G.V → Finset (AffineLabelSpace q m))
    (u : G.U) (k : Fin D) : Prop :=
  G.listSatisfied LU LV u k

/-- Uniform satisfied-edge fraction for bounded-list affine outer labelings. -/
abbrev affineOuterListValue
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D)
    (LU : G.U → Finset (AffineLabelSpace q m))
    (LV : G.V → Finset (AffineLabelSpace q m)) : ℝ :=
  G.listValue LU LV

/-- `(NU,NV)` bounded-list soundness for an affine outer instance. -/
abbrev AffineOuterListSound
    {q m D : ℕ} [NeZero q] (G : AffineLongCodeOuter q m D)
    (NU NV : ℕ) (ν : ℝ) : Prop :=
  G.ListSound NU NV ν

end

end UniqueGames.ConstantRegime
