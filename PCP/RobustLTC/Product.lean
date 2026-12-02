import PCP.RobustLTC.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The axis-parallel graph for the m-Product Tester

Section 3 of Ben-Sasson–Sudan ("Robust locally testable codes and products of codes",
arXiv:cs/0408066) labels the left vertices by tuples in `[n]^m` and the right vertices by a
coordinate `(b, i)`. The neighborhood of `(b, i)` is the ordered list of all tuples whose `b`-th
coordinate is `i`. This file gives that graph a finite Lean presentation. The graph is indexed by
`k`, so its left tuples have dimension `m = k + 1` and each local view has dimension `k`; this
avoids the truncated subtraction `m - 1`.

The file also proves the expansion estimate of Lemma 3.3 for this graph
(`axisProductExpansion`). Identifying the resulting Tanner product with the algebraically
defined tensor-product code is Proposition 2.5 (module `PCP.RobustLTC.Tensor` for two factors,
`mem_axisProductTesterCode_iff_tensorCode` in `PCP.RobustLTC.MProduct` for this graph).
-/

namespace PCP.RobustLTC
section
namespace Product

noncomputable section

/-- Enumerate `k`-tuples over `Fin n` by `Fin (n^k)`. -/
def tupleIndexEquiv (n k : ℕ) : Fin (n ^ k) ≃ (Fin k → Fin n) :=
  (finCongr (by simp)).trans
    (Fintype.equivFin (Fin k → Fin n)).symm

@[simp]
theorem tupleIndexEquiv_card (n k : ℕ) :
    Fintype.card (Fin k → Fin n) = n ^ k := by
  simp

/-- Insert a fixed axis coordinate into a tuple of the remaining coordinates. -/
def axisInsertion {k n : ℕ} (b : Fin (k + 1)) (i : Fin n)
    (q : Fin k → Fin n) : Fin (k + 1) → Fin n :=
  Fin.insertNth b i q

@[simp]
theorem axisInsertion_at (k n : ℕ) (b : Fin (k + 1)) (i : Fin n)
    (q : Fin k → Fin n) :
    axisInsertion b i q b = i := by
  simp [axisInsertion]

@[simp]
theorem axisInsertion_off (k n : ℕ) (b : Fin (k + 1)) (i : Fin n)
    (q : Fin k → Fin n) (j : Fin k) :
    axisInsertion b i q (b.succAbove j) = q j := by
  simp [axisInsertion]

/-- The ordered graph whose right vertex `(b,i)` selects the `b`-th coordinate. -/
def axisProductGraph (n k : ℕ) :
    OrderedBipartiteGraph (Fin (k + 1) → Fin n)
      (Fin (k + 1) × Fin n) (n ^ k) :=
  ⟨fun bi q => axisInsertion bi.1 bi.2 (tupleIndexEquiv n k q)⟩

/-- The `q`-th coordinate of the paper's axis-parallel view. -/
def axisProductSlice {Alphabet : Type*} (n k : ℕ)
    (r : Word (Fin (k + 1) → Fin n) Alphabet)
    (b : Fin (k + 1)) (i : Fin n) : Word (Fin (n ^ k)) Alphabet :=
  fun q => r (axisInsertion b i (tupleIndexEquiv n k q))

@[simp]
theorem axisProductGraph_view {Alphabet : Type*} (n k : ℕ)
    (r : Word (Fin (k + 1) → Fin n) Alphabet)
    (b : Fin (k + 1)) (i : Fin n) :
    OrderedBipartiteGraph.view (axisProductGraph n k) r (b, i) =
      axisProductSlice n k r b i := by
  rfl

@[simp]
theorem axisProductGraph_neighborhood_at (n k : ℕ)
    (b : Fin (k + 1)) (i : Fin n) (q : Fin (n ^ k)) :
    (axisProductGraph n k).neighborhood (b, i) q b = i := by
  simp [axisProductGraph, axisInsertion]

@[simp]
theorem axisProductGraph_neighborhood_off (n k : ℕ)
    (b : Fin (k + 1)) (i : Fin n) (q : Fin (n ^ k)) (j : Fin k) :
    (axisProductGraph n k).neighborhood (b, i) q (b.succAbove j) =
      (tupleIndexEquiv n k q) j := by
  simp [axisProductGraph, axisInsertion]

/-- The code tested by the axis-parallel `k+1`-Product Tester. -/
def axisProductTesterCode {Alphabet : Type*} (n k : ℕ)
    (C : Set (Word (Fin (n ^ k)) Alphabet)) :
    Set (Word (Fin (k + 1) → Fin n) Alphabet) :=
  tannerProduct (axisProductGraph n k) C

theorem mem_axisProductTesterCode_iff {Alphabet : Type*} (n k : ℕ)
    (C : Set (Word (Fin (n ^ k)) Alphabet))
    (r : Word (Fin (k + 1) → Fin n) Alphabet) :
    r ∈ axisProductTesterCode n k C ↔
      ∀ b i, axisProductSlice n k r b i ∈ C := by
  unfold axisProductTesterCode tannerProduct
  constructor
  · intro h b i
    change (fun q => r (axisInsertion b i (tupleIndexEquiv n k q))) ∈ C
    have h' := h (b, i)
    change (fun q => r (axisInsertion b i (tupleIndexEquiv n k q))) ∈ C at h'
    exact h'
  · intro h bi
    rcases bi with ⟨b, i⟩
    change (fun q => r (axisInsertion b i (tupleIndexEquiv n k q))) ∈ C
    exact h b i

/-! The carrier and counting steps of the product-test expansion lemma (Lemma 3.3). -/

/-- The left vertices of `G^n_(k+1)`: tuples in `[n]^(k+1)`. -/
abbrev AxisLeft (n k : ℕ) := Fin (k + 1) → Fin n

/-- The right vertices of `G^n_(k+1)`: pairs `(b, i)` of an axis `b` and a value `i`. -/
abbrev AxisRight (n k : ℕ) := Fin (k + 1) × Fin n

/-- Each graph edge is represented once by its right endpoint and its ordered
neighborhood index. -/
abbrev AxisIncidence (n k : ℕ) := AxisRight n k × Fin (n ^ k)

/-- The left endpoint of an ordered product-test edge. -/
def incidenceLeft (n k : ℕ) (e : AxisIncidence n k) : AxisLeft n k :=
  (axisProductGraph n k).neighborhood e.1 e.2

@[simp]
theorem incidenceLeft_at (n k : ℕ) (e : AxisIncidence n k) :
    incidenceLeft n k e e.1.1 = e.1.2 := by
  rcases e with ⟨⟨b, i⟩, q⟩
  simp [incidenceLeft, axisProductGraph, axisInsertion]

/-- All ordered incidences whose left endpoint lies in `S`. -/
abbrev leftIncidenceType (n k : ℕ) (S : Finset (AxisLeft n k)) :=
  {e : AxisIncidence n k // incidenceLeft n k e ∈ S}

/-- An incidence with left endpoint in `S` is determined by that endpoint and
its axis. -/
def leftIncidenceMap (n k : ℕ) (S : Finset (AxisLeft n k)) :
    leftIncidenceType n k S → S × Fin (k + 1) :=
  fun e => (⟨incidenceLeft n k e.1, e.2⟩, e.1.1.1)

theorem leftIncidenceMap_injective (n k : ℕ) (S : Finset (AxisLeft n k)) :
    Function.Injective (leftIncidenceMap n k S) := by
  intro e₁ e₂ h
  have hleft : incidenceLeft n k e₁.1 = incidenceLeft n k e₂.1 :=
    congrArg Subtype.val (congrArg Prod.fst h)
  have haxis : e₁.1.1.1 = e₂.1.1.1 := congrArg Prod.snd h
  have hval : e₁.1.1.2 = e₂.1.1.2 := by
    calc
      e₁.1.1.2 = incidenceLeft n k e₁.1 e₁.1.1.1 :=
        (incidenceLeft_at n k e₁.1).symm
      _ = incidenceLeft n k e₂.1 e₂.1.1.1 := by rw [hleft, haxis]
      _ = e₂.1.1.2 := incidenceLeft_at n k e₂.1
  have hq : e₁.1.2 = e₂.1.2 := by
    have htuple :
        tupleIndexEquiv n k e₁.1.2 = tupleIndexEquiv n k e₂.1.2 := by
      have hremove := congrArg (Fin.removeNth e₁.1.1.1) hleft
      simpa [incidenceLeft, axisProductGraph, axisInsertion, haxis, hval] using hremove
    exact (tupleIndexEquiv n k).injective htuple
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext haxis hval
  · exact hq

theorem leftIncidence_card_le (n k : ℕ) (S : Finset (AxisLeft n k)) :
    Fintype.card (leftIncidenceType n k S) ≤ (k + 1) * S.card := by
  exact le_trans
    (Fintype.card_le_of_injective (leftIncidenceMap n k S)
      (leftIncidenceMap_injective n k S))
    (by simp [Nat.mul_comm])

/-- All ordered incidences whose right endpoint lies in `T`. -/
abbrev rightIncidenceType (n k : ℕ) (T : Finset (AxisRight n k)) :=
  {e : AxisIncidence n k // e.1 ∈ T}

/-- Incidences with right endpoint in `T` are pairs of a vertex of `T` and a neighborhood index. -/
def rightIncidenceEquiv (n k : ℕ) (T : Finset (AxisRight n k)) :
    T × Fin (n ^ k) ≃ rightIncidenceType n k T :=
  { toFun := fun e => ⟨(e.1, e.2), e.1.2⟩
    invFun := fun e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩
    left_inv := by intro e; rfl
    right_inv := by intro e; apply Subtype.ext; rfl }

theorem rightIncidence_card (n k : ℕ) (T : Finset (AxisRight n k)) :
    Fintype.card (rightIncidenceType n k T) = T.card * n ^ k := by
  rw [← Fintype.card_congr (rightIncidenceEquiv n k T)]
  simp [Nat.mul_comm]

/-- Right incidences whose left endpoint is outside `S`. -/
abbrev rightNotLeftType (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :=
  {e : rightIncidenceType n k T // incidenceLeft n k e.1 ∉ S}

/-- Right incidences whose left endpoint is in `S`. -/
abbrev rightLeftType (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :=
  {e : rightIncidenceType n k T // incidenceLeft n k e.1 ∈ S}

theorem rightNotLeft_card (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :
    Fintype.card (rightNotLeftType n k S T) =
      Fintype.card (rightIncidenceType n k T) -
        Fintype.card (rightLeftType n k S T) := by
  exact Fintype.card_subtype_compl
    (fun e : rightIncidenceType n k T => incidenceLeft n k e.1 ∈ S)

/-- A right incidence with left endpoint in `S`, viewed as a left incidence at `S`. -/
def rightLeftMap (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :
    rightLeftType n k S T → leftIncidenceType n k S :=
  fun e => ⟨e.1.1, e.2⟩

theorem rightLeftMap_injective (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :
    Function.Injective (rightLeftMap n k S T) := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : leftIncidenceType n k S => z.1) h

/-- The cut `Γ(S ∪ T)` in the incidence presentation of `G^n_(k+1)`: edges with exactly one
endpoint in `S ∪ T`. -/
abbrev axisProductBoundaryType (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :=
  {e : AxisIncidence n k //
      (incidenceLeft n k e ∈ S ∧ e.1 ∉ T) ∨
      (incidenceLeft n k e ∉ S ∧ e.1 ∈ T)}

/-- A right incidence at `T` whose left endpoint is outside `S` is a cut edge. -/
def rightNotLeftMap (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :
    rightNotLeftType n k S T → axisProductBoundaryType n k S T :=
  fun e => ⟨e.1.1, Or.inr ⟨e.2, e.1.2⟩⟩

theorem rightNotLeftMap_injective (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :
    Function.Injective (rightNotLeftMap n k S T) := by
  intro e₁ e₂ h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : axisProductBoundaryType n k S T => z.1) h

/-- Counting edges at `T`: `|T| n^k ≤ |Γ(S ∪ T)| + (k+1)|S|`, since every edge at `T` either
leaves `S ∪ T` or ends in `S`. This is the count used in the large-`T` case of Lemma 3.3. -/
theorem axisProductBoundary_card_add_left_ge_right (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    T.card * n ^ k ≤
      Fintype.card (axisProductBoundaryType n k S T) + (k + 1) * S.card := by
  have hrightleft :
      Fintype.card (rightLeftType n k S T) ≤
        Fintype.card (leftIncidenceType n k S) :=
    Fintype.card_le_of_injective (rightLeftMap n k S T)
      (rightLeftMap_injective n k S T)
  have hleft := leftIncidence_card_le n k S
  have hrightnot :
      Fintype.card (rightNotLeftType n k S T) ≤
        Fintype.card (axisProductBoundaryType n k S T) :=
    Fintype.card_le_of_injective (rightNotLeftMap n k S T)
      (rightNotLeftMap_injective n k S T)
  have hcard := rightNotLeft_card n k S T
  have hright := rightIncidence_card n k T
  omega

/-- The large-`T` case of Lemma 3.3: if `4|S| ≤ n^(k+1)` and `(k+1) n ≤ 2|T|`, then
`(k+1)/8 · |S| + n^k/8 · |T| ≤ |Γ(S ∪ T)|`. -/
theorem axisProductExpansion_largeRight (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (hS : 4 * S.card ≤ n ^ (k + 1))
    (hT : (k + 1) * n ≤ 2 * T.card) :
    ((k + 1 : ℝ) / 8) * (S.card : ℝ) +
        ((n ^ k : ℕ) : ℝ) / 8 * (T.card : ℝ) ≤
      Fintype.card (axisProductBoundaryType n k S T) := by
  have hboundNat := axisProductBoundary_card_add_left_ge_right n k S T
  have hbound : (T.card : ℝ) * (n ^ k : ℕ) + 0 ≤
      Fintype.card (axisProductBoundaryType n k S T) +
        ((k + 1 : ℕ) : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hboundNat
  have hS' : (4 : ℝ) * (S.card : ℝ) ≤ (n ^ (k + 1) : ℕ) := by
    exact_mod_cast hS
  have hT' : ((k + 1 : ℕ) : ℝ) * (n : ℝ) ≤ 2 * (T.card : ℝ) := by
    exact_mod_cast hT
  have hpow : ((n ^ (k + 1) : ℕ) : ℝ) =
      ((n ^ k : ℕ) : ℝ) * (n : ℝ) := by
    rw [pow_succ]
    norm_num [Nat.cast_mul]
  rw [hpow] at hS'
  have hTN := mul_le_mul_of_nonneg_left hT' (by positivity : (0 : ℝ) ≤ n ^ k)
  have hSM := mul_le_mul_of_nonneg_left hS'
    (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))
  have hpowk : ((n ^ k : ℕ) : ℝ) = (n : ℝ) ^ k := by
    norm_num [Nat.cast_pow]
  rw [hpowk] at hbound hS'
  rw [← hpowk] at hTN
  rw [hpowk]
  norm_num [Nat.cast_add, Nat.cast_one] at hbound hS' hT' hTN hSM ⊢
  nlinarith

/-! Canonical paths for the small-`T` case of Lemma 3.3. -/

/-- The incidence of a left word with a specified right axis and value. -/
def incidenceFromLeftRight (n k : ℕ)
    (u : AxisLeft n k) (bi : AxisRight n k) : AxisIncidence n k :=
  (bi, (tupleIndexEquiv n k).symm (Fin.removeNth bi.1 u))

theorem incidenceLeft_fromLeftRight (n k : ℕ)
    (u : AxisLeft n k) (b : Fin (k + 1)) :
    incidenceLeft n k (incidenceFromLeftRight n k u (b, u b)) = u := by
  apply funext
  intro j
  by_cases h : j = b
  · subst h
    simp [incidenceFromLeftRight, incidenceLeft, axisProductGraph, axisInsertion]
  · have hj : ∃ q : Fin k, b.succAbove q = j := by
      exact Fin.exists_succAbove_eq h
    rcases hj with ⟨q, rfl⟩
    simp [incidenceFromLeftRight, incidenceLeft, axisProductGraph, axisInsertion,
      Fin.removeNth_apply]

/-- A path datum `p = (u, (v, j))` runs from the left vertex `u` to the right vertex
`v = (b, i)`. Its intermediate left vertex is `u` with coordinate `b` set to `i`. -/
def pathMiddle (p : AxisLeft n k × (AxisRight n k × Fin k)) : AxisLeft n k :=
  Function.update p.1 p.2.1.1 p.2.1.2

/-- The axis of the first two path edges: the `j`-th axis different from the final axis `b`. -/
def pathAxis (p : AxisLeft n k × (AxisRight n k × Fin k)) : Fin (k + 1) :=
  p.2.1.1.succAbove p.2.2

theorem pathMiddle_at (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    pathMiddle p p.2.1.1 = p.2.1.2 := by
  simp [pathMiddle]

theorem pathMiddle_pathAxis (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    pathMiddle p (pathAxis p) = p.1 (pathAxis p) := by
  simp [pathMiddle, pathAxis]

/-- The three ordered incidences along the canonical path: `u` to `(a, u a)`, then `(a, u a)` to
the intermediate vertex, then the intermediate vertex to `v`, where `a = pathAxis p`. -/
def pathEdge (p : AxisLeft n k × (AxisRight n k × Fin k)) (j : Fin 3) :
    AxisIncidence n k :=
  Fin.cases
    (incidenceFromLeftRight n k p.1
      (pathAxis p, p.1 (pathAxis p)))
    (Fin.cases
      (incidenceFromLeftRight n k (pathMiddle p)
        (pathAxis p, pathMiddle p (pathAxis p)))
      (Fin.cases
        (incidenceFromLeftRight n k (pathMiddle p) p.2.1)
        (fun z => Fin.elim0 z)))
    j

@[simp]
theorem pathEdge_zero_left (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    incidenceLeft n k (pathEdge p 0) = p.1 := by
  rw [show pathEdge p 0 = incidenceFromLeftRight n k p.1
      (pathAxis p, p.1 (pathAxis p)) by rfl]
  exact incidenceLeft_fromLeftRight n k p.1 (pathAxis p)

@[simp]
theorem pathEdge_one_left (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    incidenceLeft n k (pathEdge p 1) = pathMiddle p := by
  rw [show pathEdge p 1 = incidenceFromLeftRight n k (pathMiddle p)
      (pathAxis p, pathMiddle p (pathAxis p)) by rfl]
  exact incidenceLeft_fromLeftRight n k (pathMiddle p) (pathAxis p)

@[simp]
theorem pathEdge_two_left (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    incidenceLeft n k (pathEdge p 2) = pathMiddle p := by
  rw [show pathEdge p 2 = incidenceFromLeftRight n k (pathMiddle p) p.2.1 by rfl]
  simpa [pathMiddle_at p] using
    (incidenceLeft_fromLeftRight n k (pathMiddle p) p.2.1.1)

@[simp]
theorem pathEdge_zero_right (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    (pathEdge p 0).1 = (pathAxis p, p.1 (pathAxis p)) := by
  rfl

@[simp]
theorem pathEdge_one_right (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    (pathEdge p 1).1 = (pathAxis p, pathMiddle p (pathAxis p)) := by
  rfl

@[simp]
theorem pathEdge_two_right (p : AxisLeft n k × (AxisRight n k × Fin k)) :
    (pathEdge p 2).1 = p.2.1 := by
  rfl

/-- A finite code that reconstructs a path from one of its edge occurrences. -/
def pathCode (p : AxisLeft n k × (AxisRight n k × Fin k)) (j : Fin 3) :
    AxisRight n k :=
  Fin.cases
    p.2.1
    (Fin.cases
      (p.2.1.1, p.1 p.2.1.1)
      (Fin.cases
        (pathAxis p, p.1 p.2.1.1)
        (fun z => Fin.elim0 z)))
    j

/-- Record an edge occurrence together with the position and reconstruction
code used to bound the load of the canonical paths. -/
def pathOccurrenceMap
    (z : (AxisLeft n k × (AxisRight n k × Fin k)) × Fin 3) :
    AxisIncidence n k × (Fin 3 × AxisRight n k) :=
  (pathEdge z.1 z.2, (z.2, pathCode z.1 z.2))

theorem pathOccurrenceMap_injective :
    Function.Injective
      (pathOccurrenceMap (n := n) (k := k)) := by
  intro z₁ z₂ h
  rcases z₁ with ⟨p₁, j₁⟩
  rcases z₂ with ⟨p₂, j₂⟩
  have hj : j₁ = j₂ := congrArg (fun z => z.2.1) h
  subst j₂
  fin_cases j₁
  · have hedge : pathEdge p₁ 0 = pathEdge p₂ 0 :=
      congrArg Prod.fst h
    have hleft : p₁.1 = p₂.1 := by
      calc
        p₁.1 = incidenceLeft n k (pathEdge p₁ 0) :=
          (pathEdge_zero_left p₁).symm
        _ = incidenceLeft n k (pathEdge p₂ 0) :=
          congrArg (incidenceLeft n k) hedge
        _ = p₂.1 := pathEdge_zero_left p₂
    have hpathAxis : pathAxis p₁ = pathAxis p₂ := by
      have hr := congrArg (fun e => e.1.1) hedge
      rw [pathEdge_zero_right, pathEdge_zero_right] at hr
      exact hr
    have hcode : p₁.2.1 = p₂.2.1 :=
      congrArg (fun z => z.2.2) h
    have ha : p₁.2.2 = p₂.2.2 := by
      have hpathAxis' :
          p₁.2.1.1.succAbove p₁.2.2 =
            p₁.2.1.1.succAbove p₂.2.2 := by
        simpa [pathAxis, hcode] using hpathAxis
      exact Fin.succAbove_right_injective hpathAxis'
    have hp : p₁ = p₂ := by
      apply Prod.ext hleft
      apply Prod.ext hcode ha
    exact Prod.ext hp rfl












  · have hedge : pathEdge p₁ 1 = pathEdge p₂ 1 :=
      congrArg Prod.fst h
    have hleft : pathMiddle p₁ = pathMiddle p₂ := by
      calc
        pathMiddle p₁ = incidenceLeft n k (pathEdge p₁ 1) :=
          (pathEdge_one_left p₁).symm
        _ = incidenceLeft n k (pathEdge p₂ 1) :=
          congrArg (incidenceLeft n k) hedge
        _ = pathMiddle p₂ := pathEdge_one_left p₂
    have hpathAxis : pathAxis p₁ = pathAxis p₂ := by
      have hr := congrArg (fun e => e.1.1) hedge
      rw [pathEdge_one_right, pathEdge_one_right] at hr
      exact hr
    have hcode : p₁.2.1.1 = p₂.2.1.1 :=
      congrArg (fun z => (z.2.2).1) h
    have hcodeVal : p₁.1 p₁.2.1.1 = p₂.1 p₂.2.1.1 :=
      congrArg (fun z => (z.2.2).2) h
    have hu : p₁.1 = p₂.1 := by
      funext j
      by_cases hj' : j = p₁.2.1.1
      · subst hj'
        have hcodeVal' : p₁.1 p₁.2.1.1 = p₂.1 p₁.2.1.1 := by
          simpa [hcode] using hcodeVal
        simpa [pathMiddle] using hcodeVal'
      · have hj'' : j ≠ p₂.2.1.1 := by
          intro hjeq
          apply hj'
          simpa [hcode] using hjeq
        have hm := congrFun hleft j
        simp [pathMiddle, hj'', hcode] at hm
        exact hm
    have hv : p₁.2.1 = p₂.2.1 := by
      apply Prod.ext hcode
      calc
        p₁.2.1.2 = pathMiddle p₁ p₁.2.1.1 :=
          (pathMiddle_at p₁).symm
        _ = pathMiddle p₂ p₂.2.1.1 := by rw [hleft, hcode]
        _ = p₂.2.1.2 := pathMiddle_at p₂
    have ha : p₁.2.2 = p₂.2.2 := by
      have hpathAxis' :
          p₁.2.1.1.succAbove p₁.2.2 =
            p₁.2.1.1.succAbove p₂.2.2 := by
        simpa [pathAxis, hcode] using hpathAxis
      exact Fin.succAbove_right_injective hpathAxis'
    have hp : p₁ = p₂ := by
      apply Prod.ext hu
      apply Prod.ext hv ha
    exact Prod.ext hp rfl
  · have hedge : pathEdge p₁ 2 = pathEdge p₂ 2 :=
      congrArg Prod.fst h
    have hleft : pathMiddle p₁ = pathMiddle p₂ := by
      calc
        pathMiddle p₁ = incidenceLeft n k (pathEdge p₁ 2) :=
          (pathEdge_two_left p₁).symm
        _ = incidenceLeft n k (pathEdge p₂ 2) :=
          congrArg (incidenceLeft n k) hedge
        _ = pathMiddle p₂ := pathEdge_two_left p₂
    have hv : p₁.2.1 = p₂.2.1 := by
      have hr := congrArg (fun e => e.1) hedge
      rw [pathEdge_two_right, pathEdge_two_right] at hr
      exact hr
    have hpathAxis : pathAxis p₁ = pathAxis p₂ :=
      congrArg (fun z => (z.2.2).1) h
    have hcodeVal : p₁.1 p₁.2.1.1 = p₂.1 p₂.2.1.1 :=
      congrArg (fun z => (z.2.2).2) h
    have hu : p₁.1 = p₂.1 := by
      funext j
      by_cases hj' : j = p₁.2.1.1
      · subst hj'
        have hcodeVal' : p₁.1 p₁.2.1.1 = p₂.1 p₁.2.1.1 := by
          simpa [hv] using hcodeVal
        simpa [pathMiddle] using hcodeVal'
      · have hj'' : j ≠ p₂.2.1.1 := by
          intro hjeq
          apply hj'
          simpa [hv] using hjeq
        have hm := congrFun hleft j
        simp [pathMiddle, hj'', hv] at hm
        exact hm
    have ha : p₁.2.2 = p₂.2.2 := by
      have hpathAxis' :
          p₁.2.1.1.succAbove p₁.2.2 =
            p₁.2.1.1.succAbove p₂.2.2 := by
        simpa [pathAxis, hv] using hpathAxis
      exact Fin.succAbove_right_injective hpathAxis'
    have hp : p₁ = p₂ := by
      apply Prod.ext hu
      apply Prod.ext hv ha
    exact Prod.ext hp rfl

/-! Paths whose endpoints are separated by the cut, as used in the small-`T` case. -/

/-- A canonical path datum: a left start `u`, a right end `v`, and the index of the
intermediate axis among the axes other than `v`'s axis. -/
abbrev AxisPath (n k : ℕ) := AxisLeft n k × (AxisRight n k × Fin k)

/-- The pair `(u, v)` is separated by `S ∪ T`: exactly one of `u ∈ S`, `v ∈ T` holds. -/
abbrev cutPair (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (u : AxisLeft n k) (v : AxisRight n k) : Prop :=
  (u ∈ S ∧ v ∉ T) ∨ (u ∉ S ∧ v ∈ T)

/-- Canonical paths whose two endpoints are separated by `S ∪ T`. -/
abbrev AxisCrossPath (n k : ℕ) (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) :=
  {p : AxisPath n k // cutPair S T p.1 p.2.1}

/-- The `j`-th edge of path `z.1` (with `j = z.2`) lies in the cut `Γ(S ∪ T)`. -/
abbrev pathEdgeCut (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (z : AxisPath n k × Fin 3) : Prop :=
  cutPair S T (incidenceLeft n k (pathEdge z.1 z.2)) (pathEdge z.1 z.2).1

theorem pathEdgeCut_zero_iff (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) (p : AxisPath n k) :
    pathEdgeCut S T (p, 0) ↔
      (p.1 ∈ S ∧ (pathAxis p, p.1 (pathAxis p)) ∉ T) ∨
      (p.1 ∉ S ∧ (pathAxis p, p.1 (pathAxis p)) ∈ T) := by
  simp [pathEdgeCut, cutPair, pathEdge_zero_left, pathEdge_zero_right]

theorem pathEdgeCut_one_iff (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) (p : AxisPath n k) :
    pathEdgeCut S T (p, 1) ↔
      (pathMiddle p ∈ S ∧ (pathAxis p, pathMiddle p (pathAxis p)) ∉ T) ∨
      (pathMiddle p ∉ S ∧ (pathAxis p, pathMiddle p (pathAxis p)) ∈ T) := by
  simp [pathEdgeCut, cutPair, pathEdge_one_left, pathEdge_one_right]

theorem pathEdgeCut_two_iff (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) (p : AxisPath n k) :
    pathEdgeCut S T (p, 2) ↔
      (pathMiddle p ∈ S ∧ p.2.1 ∉ T) ∨
      (pathMiddle p ∉ S ∧ p.2.1 ∈ T) := by
  simp [pathEdgeCut, cutPair, pathEdge_two_left, pathEdge_two_right]

theorem not_cutPair_iff (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) (u : AxisLeft n k) (v : AxisRight n k) :
    ¬cutPair S T u v ↔ (u ∈ S ↔ v ∈ T) := by
  constructor
  · intro h
    constructor
    · intro hu
      by_contra hv
      exact h (Or.inl ⟨hu, hv⟩)
    · intro hv
      by_contra hu
      exact h (Or.inr ⟨hu, hv⟩)
  · intro h hc
    rcases hc with hleft | hright
    · exact hleft.2 (h.mp hleft.1)
    · exact hright.1 (h.mpr hright.2)

theorem exists_pathEdgeCut (S : Finset (AxisLeft n k))
    (T : Finset (AxisRight n k)) (p : AxisCrossPath n k S T) :
    ∃ j : Fin 3, pathEdgeCut S T (p.1, j) := by
  by_contra hnone
  have h0none : ¬pathEdgeCut S T (p.1, 0) := by
    intro h0
    exact hnone ⟨0, h0⟩
  have h1none : ¬pathEdgeCut S T (p.1, 1) := by
    intro h1
    exact hnone ⟨1, h1⟩
  have h2none : ¬pathEdgeCut S T (p.1, 2) := by
    intro h2
    exact hnone ⟨2, h2⟩
  have h0 := (not_cutPair_iff S T
      (incidenceLeft n k (pathEdge p.1 0)) (pathEdge p.1 0).1).mp
    (by simpa [pathEdgeCut] using h0none)
  have h1 := (not_cutPair_iff S T
      (incidenceLeft n k (pathEdge p.1 1)) (pathEdge p.1 1).1).mp
    (by simpa [pathEdgeCut] using h1none)
  have h2 := (not_cutPair_iff S T
      (incidenceLeft n k (pathEdge p.1 2)) (pathEdge p.1 2).1).mp
    (by simpa [pathEdgeCut] using h2none)
  have h01 : (pathEdge p.1 0).1 = (pathEdge p.1 1).1 := by
    rw [pathEdge_zero_right, pathEdge_one_right, pathMiddle_pathAxis]
  have h0' : p.1.1 ∈ S ↔ (pathEdge p.1 0).1 ∈ T := by
    simpa using h0
  have h1' : pathMiddle p.1 ∈ S ↔ (pathEdge p.1 1).1 ∈ T := by
    simpa using h1
  have h2' : pathMiddle p.1 ∈ S ↔ (pathEdge p.1 2).1 ∈ T := by
    simpa using h2
  have hend : p.1.1 ∈ S ↔ p.1.2.1 ∈ T := by
    calc
      p.1.1 ∈ S ↔ (pathEdge p.1 0).1 ∈ T := h0'
      _ ↔ (pathEdge p.1 1).1 ∈ T := by rw [h01]
      _ ↔ pathMiddle p.1 ∈ S := h1'.symm
      _ ↔ (pathEdge p.1 2).1 ∈ T := h2'
      _ ↔ p.1.2.1 ∈ T := by rw [pathEdge_two_right]
  rcases p.2 with hcross | hcross
  · exact hcross.2 (hend.mp hcross.1)
  · exact hcross.1 (hend.mpr hcross.2)

theorem pathCode_ne_edgeAxis
    (p : AxisPath n k) (j : Fin 3) :
    (pathCode p j).1 ≠ (pathEdge p j).1.1 := by
  fin_cases j
  · change p.2.1.1 ≠ pathAxis p
    exact Fin.ne_succAbove _ _
  · change p.2.1.1 ≠ pathAxis p
    exact Fin.ne_succAbove _ _
  · change pathAxis p ≠ p.2.1.1
    exact Fin.succAbove_ne _ _

/-- The reconstruction code of a path edge, as a right vertex whose axis differs from the edge's
axis. -/
def pathCodeExceptAxis
    (p : AxisPath n k) (j : Fin 3) :
    {v : AxisRight n k // v.1 ≠ (pathEdge p j).1.1} :=
  ⟨pathCode p j, pathCode_ne_edgeAxis p j⟩

/-- Edge occurrences with a position in `Fin 3` and a right vertex off the edge's axis: the
codomain of the refined occurrence map. -/
abbrev AxisPathOccurrenceTarget (n k : ℕ) :=
  Sigma (fun e : AxisIncidence n k =>
    Fin 3 × {v : AxisRight n k // v.1 ≠ e.1.1})

/-- `pathOccurrenceMap` with its code restricted to right vertices off the edge's axis. -/
def pathOccurrenceMapRefined
    (z : AxisPath n k × Fin 3) : AxisPathOccurrenceTarget n k :=
  ⟨pathEdge z.1 z.2, z.2, pathCodeExceptAxis z.1 z.2⟩

/-- Forget the axis restriction on the code of a refined occurrence. -/
def pathOccurrenceMapRefinedForget
    (z : AxisPathOccurrenceTarget n k) :
    AxisIncidence n k × (Fin 3 × AxisRight n k) :=
  (z.1, (z.2.1, z.2.2.1))

theorem pathOccurrenceMapRefinedForget_map
    (z : AxisPath n k × Fin 3) :
    pathOccurrenceMapRefinedForget (pathOccurrenceMapRefined z) =
      pathOccurrenceMap z := by
  rfl

theorem pathOccurrenceMapRefined_injective :
    Function.Injective
      (pathOccurrenceMapRefined (n := n) (k := k)) := by
  intro z₁ z₂ h
  apply pathOccurrenceMap_injective
  exact congrArg pathOccurrenceMapRefinedForget h

/-- Right vertices whose axis is not `b` are pairs of an axis `a ≠ b` and a value. -/
def axisRightExceptEquiv (n k : ℕ) (b : Fin (k + 1)) :
    {v : AxisRight n k // v.1 ≠ b} ≃
      {a : Fin (k + 1) // a ≠ b} × Fin n :=
  { toFun := fun v => (⟨v.1.1, v.2⟩, v.1.2)
    invFun := fun a => ⟨(a.1, a.2), a.1.2⟩
    left_inv := by intro v; rfl
    right_inv := by intro v; rfl }

theorem axisRightExceptEquiv_card (n k : ℕ) (b : Fin (k + 1)) :
    Fintype.card {v : AxisRight n k // v.1 ≠ b} = k * n := by
  rw [Fintype.card_congr (axisRightExceptEquiv n k b)]
  simp [Fintype.card_subtype_compl]

/-- Explicit separated path data: `u ∈ S` with `v ∉ T`, or `u ∉ S` with `v ∈ T`, each with an
intermediate-axis index in `Fin k`. -/
abbrev AxisCrossPathSource (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :=
  (S × (((Tᶜ : Finset (AxisRight n k))) × Fin k)) ⊕
    (((Sᶜ : Finset (AxisLeft n k))) × (T × Fin k))

theorem axisCrossPathSource_card (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    Fintype.card (AxisCrossPathSource n k S T) =
      k * (S.card * ((k + 1) * n - T.card) +
        (n ^ (k + 1) - S.card) * T.card) := by
  simp only [AxisCrossPathSource, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, pow_succ]
  ring

/-- Explicit separated path data are separated canonical paths. -/
def axisCrossPathSourceMap (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    AxisCrossPathSource n k S T → AxisCrossPath n k S T := by
  intro z
  rcases z with z | z
  · refine ⟨((z.1 : AxisLeft n k), ((z.2.1 : AxisRight n k), z.2.2)), ?_⟩
    exact Or.inl ⟨z.1.2, by
      simpa only [Finset.mem_compl] using z.2.1.2⟩
  · refine ⟨((z.1 : AxisLeft n k), ((z.2.1 : AxisRight n k), z.2.2)), ?_⟩
    have hleft : (z.1 : AxisLeft n k) ∉ S := by
      simpa only [Finset.mem_compl] using z.1.2
    exact Or.inr ⟨hleft, z.2.1.2⟩

theorem axisCrossPathSourceMap_injective (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    Function.Injective (axisCrossPathSourceMap n k S T) := by
  intro z₁ z₂ h
  rcases z₁ with z₁ | z₁
  · rcases z₂ with z₂ | z₂
    · have hp :
          ((z₁.1 : AxisLeft n k), ((z₁.2.1 : AxisRight n k), z₁.2.2)) =
            ((z₂.1 : AxisLeft n k), ((z₂.2.1 : AxisRight n k), z₂.2.2)) := by
        simpa only [axisCrossPathSourceMap] using congrArg Subtype.val h
      have hu : (z₁.1 : AxisLeft n k) = (z₂.1 : AxisLeft n k) :=
        congrArg Prod.fst hp
      have hv : (z₁.2.1 : AxisRight n k) = (z₂.2.1 : AxisRight n k) :=
        congrArg (fun q => q.2.1) hp
      have ha : z₁.2.2 = z₂.2.2 := congrArg (fun q => q.2.2) hp
      have hsource : z₁ = z₂ := by
        apply Prod.ext
        · exact Subtype.ext hu
        · apply Prod.ext
          · exact Subtype.ext hv
          · exact ha
      exact congrArg Sum.inl hsource
    · have hp :
          ((z₁.1 : AxisLeft n k), ((z₁.2.1 : AxisRight n k), z₁.2.2)) =
            ((z₂.1 : AxisLeft n k), ((z₂.2.1 : AxisRight n k), z₂.2.2)) := by
        simpa only [axisCrossPathSourceMap] using congrArg Subtype.val h
      have hu : (z₁.1 : AxisLeft n k) = (z₂.1 : AxisLeft n k) :=
        congrArg Prod.fst hp
      have hnot : (z₂.1 : AxisLeft n k) ∉ S := by
        simpa only [Finset.mem_compl] using z₂.1.2
      exact False.elim (hnot (hu ▸ z₁.1.2))
  · rcases z₂ with z₂ | z₂
    · have hp :
          ((z₁.1 : AxisLeft n k), ((z₁.2.1 : AxisRight n k), z₁.2.2)) =
            ((z₂.1 : AxisLeft n k), ((z₂.2.1 : AxisRight n k), z₂.2.2)) := by
        simpa only [axisCrossPathSourceMap] using congrArg Subtype.val h
      have hu : (z₁.1 : AxisLeft n k) = (z₂.1 : AxisLeft n k) :=
        congrArg Prod.fst hp
      have hnot : (z₁.1 : AxisLeft n k) ∉ S := by
        simpa only [Finset.mem_compl] using z₁.1.2
      exact False.elim (hnot (hu.symm ▸ z₂.1.2))
    · have hp :
          ((z₁.1 : AxisLeft n k), ((z₁.2.1 : AxisRight n k), z₁.2.2)) =
            ((z₂.1 : AxisLeft n k), ((z₂.2.1 : AxisRight n k), z₂.2.2)) := by
        simpa only [axisCrossPathSourceMap] using congrArg Subtype.val h
      have hu : (z₁.1 : AxisLeft n k) = (z₂.1 : AxisLeft n k) :=
        congrArg Prod.fst hp
      have hv : (z₁.2.1 : AxisRight n k) = (z₂.2.1 : AxisRight n k) :=
        congrArg (fun q => q.2.1) hp
      have ha : z₁.2.2 = z₂.2.2 := congrArg (fun q => q.2.2) hp
      have hsource : z₁ = z₂ := by
        apply Prod.ext
        · exact Subtype.ext hu
        · apply Prod.ext
          · exact Subtype.ext hv
          · exact ha
      exact congrArg Sum.inr hsource

/-- Choose, for a separated path, one of its three edges that lies in the cut (one exists by
`exists_pathEdgeCut`). -/
noncomputable def crossPathToBoundaryOccurrence
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    AxisCrossPath n k S T → {z : AxisPath n k × Fin 3 // pathEdgeCut S T z} := by
  intro p
  let h := exists_pathEdgeCut S T p
  exact ⟨(p.1, Classical.choose h), Classical.choose_spec h⟩

theorem crossPathToBoundaryOccurrence_injective
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    Function.Injective (crossPathToBoundaryOccurrence S T) := by
  intro p₁ p₂ h
  apply Subtype.ext
  exact congrArg Prod.fst (congrArg Subtype.val h)

/-- Pairs of a canonical path and the position of one of its edges that lies in the cut. -/
abbrev AxisBoundaryOccurrence (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :=
  {z : AxisPath n k × Fin 3 // pathEdgeCut S T z}

/-- Cut edges with a position in `Fin 3` and a right vertex off the edge's axis; there are
`3 k n` such labels per cut edge. -/
abbrev AxisBoundaryOccurrenceTarget (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :=
  Sigma (fun e : axisProductBoundaryType n k S T =>
    Fin 3 × {v : AxisRight n k // v.1 ≠ e.1.1.1})

/-- Send a path with a cut edge to that cut edge, its position and its reconstruction code. -/
def pathBoundaryOccurrenceMap
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (z : AxisBoundaryOccurrence n k S T) :
    AxisBoundaryOccurrenceTarget n k S T :=
  ⟨⟨pathEdge z.1.1 z.1.2, z.2⟩, z.1.2, pathCodeExceptAxis z.1.1 z.1.2⟩

/-- Forget that the edge of a labelled cut edge lies in the cut. -/
def pathBoundaryOccurrenceMapToPath
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (z : AxisBoundaryOccurrenceTarget n k S T) :
    AxisPathOccurrenceTarget n k :=
  ⟨z.1.1, z.2.1, z.2.2⟩

theorem pathBoundaryOccurrenceMapToPath_map
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (z : AxisBoundaryOccurrence n k S T) :
    pathBoundaryOccurrenceMapToPath S T (pathBoundaryOccurrenceMap S T z) =
      pathOccurrenceMapRefined z.1 := by
  rfl

theorem pathBoundaryOccurrenceMap_injective
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    Function.Injective (pathBoundaryOccurrenceMap S T) := by
  intro z₁ z₂ h
  have hpath :
      pathOccurrenceMapRefined z₁.1 = pathOccurrenceMapRefined z₂.1 := by
    exact congrArg (pathBoundaryOccurrenceMapToPath S T) h
  have hz : z₁.1 = z₂.1 :=
    pathOccurrenceMapRefined_injective hpath
  apply Subtype.ext
  exact hz

theorem axisBoundaryOccurrenceTarget_card (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    Fintype.card (AxisBoundaryOccurrenceTarget n k S T) =
      Fintype.card (axisProductBoundaryType n k S T) * (3 * k * n) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod]
  have hcard (e : axisProductBoundaryType n k S T) :
      Fintype.card {v : AxisRight n k // v.1 ≠ e.1.1.1} = k * n :=
    axisRightExceptEquiv_card n k e.1.1.1
  simp_rw [hcard]
  simp [Finset.sum_const, Fintype.card_fin, mul_assoc, mul_comm]

theorem axisBoundaryOccurrence_card_le
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    Fintype.card (AxisBoundaryOccurrence n k S T) ≤
      Fintype.card (axisProductBoundaryType n k S T) * (3 * k * n) := by
  exact (Fintype.card_le_of_injective (pathBoundaryOccurrenceMap S T)
    (pathBoundaryOccurrenceMap_injective S T)).trans_eq
    (axisBoundaryOccurrenceTarget_card n k S T)

theorem axisCrossPath_card_lower
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    k * (S.card * ((k + 1) * n - T.card) +
      (n ^ (k + 1) - S.card) * T.card) ≤
      Fintype.card (AxisCrossPath n k S T) := by
  rw [← axisCrossPathSource_card n k S T]
  exact Fintype.card_le_of_injective
    (axisCrossPathSourceMap n k S T)
    (axisCrossPathSourceMap_injective n k S T)

theorem axisCrossPath_card_le_boundary_mul_load
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    Fintype.card (AxisCrossPath n k S T) ≤
      Fintype.card (axisProductBoundaryType n k S T) * (3 * k * n) := by
  exact (Fintype.card_le_of_injective (crossPathToBoundaryOccurrence S T)
    (crossPathToBoundaryOccurrence_injective S T)).trans
    (axisBoundaryOccurrence_card_le n k S T)

theorem axisProductBoundary_card_mul_load_ge_crossPath
    (n k : ℕ) (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k)) :
    k * (S.card * ((k + 1) * n - T.card) +
      (n ^ (k + 1) - S.card) * T.card) ≤
      Fintype.card (axisProductBoundaryType n k S T) * (3 * k * n) :=
  (axisCrossPath_card_lower n k S T).trans
    (axisCrossPath_card_le_boundary_mul_load n k S T)

/-- The small-`T` case of Lemma 3.3: for `k, n ≥ 2`, `4|S| ≤ n^(k+1)` and `2|T| ≤ (k+1) n`,
`(k+1)/8 · |S| + n^k/8 · |T| ≤ |Γ(S ∪ T)|`.

The proof counts canonical paths whose endpoints are separated by `S ∪ T`, with one choice of
intermediate axis. Each such path has an edge in the cut, and each cut edge carries at most
`3 * k * n` path occurrences: three path positions and the `k * n` right codes whose axis is
different from the edge's axis. -/
theorem axisProductExpansion_smallRight (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hS : 4 * S.card ≤ n ^ (k + 1))
    (hT : 2 * T.card ≤ (k + 1) * n) :
    ((k + 1 : ℝ) / 8) * (S.card : ℝ) +
        ((n ^ k : ℕ) : ℝ) / 8 * (T.card : ℝ) ≤
      Fintype.card (axisProductBoundaryType n k S T) := by
  have hk' : (0 : ℝ) < k := by
    exact_mod_cast (show 0 < k by omega)
  have hS' : (4 : ℝ) * (S.card : ℝ) ≤ (n ^ (k + 1) : ℕ) := by
    exact_mod_cast hS
  have hT' : (2 : ℝ) * (T.card : ℝ) ≤
      ((k + 1 : ℕ) * n : ℕ) := by
    exact_mod_cast hT
  norm_num [Nat.cast_add, Nat.cast_one] at hT'
  have hpow : (n : ℝ) ^ (k + 1) = (n : ℝ) * (n : ℝ) ^ k := by
    rw [pow_succ]
    ring
  have hScard : S.card ≤ n ^ (k + 1) := by
    simpa [Fintype.card_pi] using S.card_le_univ
  have hTcard : T.card ≤ (k + 1) * n := by
    simpa [Fintype.card_prod] using T.card_le_univ
  have hload := axisProductBoundary_card_mul_load_ge_crossPath n k S T
  have hloadR0 :
      (k : ℝ) * ((S.card : ℝ) *
          (((k + 1) * n - T.card : ℕ) : ℝ) +
        (((n ^ (k + 1) - S.card : ℕ) : ℝ) * (T.card : ℝ))) ≤
        ((Fintype.card (axisProductBoundaryType n k S T) *
            (3 * k * n) : ℕ) : ℝ) := by
    exact_mod_cast hload
  have hloadR := hloadR0
  rw [Nat.cast_sub hTcard, Nat.cast_sub hScard,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hloadR
  norm_num [Nat.cast_add, Nat.cast_one] at hloadR
  norm_num [Nat.cast_pow] at hS' hloadR ⊢
  rw [hpow] at hS' hloadR
  have hTlower :
      ((k : ℝ) + 1) * (n : ℝ) / 2 ≤
        ((k : ℝ) + 1) * (n : ℝ) - (T.card : ℝ) := by
    nlinarith [hT']
  have hSlower :
      (3 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ k) ≤
        (n : ℝ) * (n : ℝ) ^ k - (S.card : ℝ) := by
    nlinarith [hS']
  have hfirst := mul_le_mul_of_nonneg_left hTlower
    (by positivity : (0 : ℝ) ≤ (S.card : ℝ))
  have hsecond := mul_le_mul_of_nonneg_right hSlower
    (by positivity : (0 : ℝ) ≤ (T.card : ℝ))
  have hA := add_le_add hfirst hsecond
  have hAk := mul_le_mul_of_nonneg_left hA (le_of_lt hk')
  have hcombined :
      (k : ℝ) * ((S.card : ℝ) *
          (((k : ℝ) + 1) * (n : ℝ) / 2) +
        (3 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ k) * (T.card : ℝ)) ≤
        (Fintype.card (axisProductBoundaryType n k S T) : ℝ) *
          (3 * (k : ℝ) * (n : ℝ)) := by
    calc
      _ ≤ (k : ℝ) * ((S.card : ℝ) *
            (((k : ℝ) + 1) * (n : ℝ) - (T.card : ℝ)) +
          ((n : ℝ) * (n : ℝ) ^ k - (S.card : ℝ)) * (T.card : ℝ)) := hAk
      _ ≤ _ := hloadR
  have hcombined' :
      (k : ℝ) * ((S.card : ℝ) *
          (((k : ℝ) + 1) * (n : ℝ) / 2) +
        (3 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ k) * (T.card : ℝ)) ≤
        (k : ℝ) *
          ((Fintype.card (axisProductBoundaryType n k S T) : ℝ) *
            (3 * (n : ℝ))) := by
    calc
      _ ≤ _ := hcombined
      _ = _ := by ring
  have hcancel :
      (S.card : ℝ) * (((k : ℝ) + 1) * (n : ℝ) / 2) +
          (3 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ k) * (T.card : ℝ) ≤
        (Fintype.card (axisProductBoundaryType n k S T) : ℝ) *
          (3 * (n : ℝ)) :=
    le_of_mul_le_mul_left hcombined' hk'
  have hnonneg1 :
      0 ≤ (n : ℝ) * ((k : ℝ) + 1) * (S.card : ℝ) := by positivity
  have hnonneg2 :
      0 ≤ (n : ℝ) * (n : ℝ) ^ k * (T.card : ℝ) := by positivity
  have hscaled :
      ((((k : ℝ) + 1) / 8) * (S.card : ℝ) +
          ((n : ℝ) ^ k / 8) * (T.card : ℝ)) *
            (3 * (n : ℝ)) ≤
        (Fintype.card (axisProductBoundaryType n k S T) : ℝ) *
          (3 * (n : ℝ)) := by
    nlinarith [hcancel, hnonneg1, hnonneg2]
  have hpositive : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  exact le_of_mul_le_mul_right hscaled hpositive

/-- The expansion estimate of Lemma 3.3 for `G^n_(k+1)`: for `k, n ≥ 2` and `4|S| ≤ n^(k+1)`,
the cut satisfies `(k+1)/8 · |S| + n^k/8 · |T| ≤ |Γ(S ∪ T)|`. -/
theorem axisProductExpansion (n k : ℕ)
    (S : Finset (AxisLeft n k)) (T : Finset (AxisRight n k))
    (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hS : 4 * S.card ≤ n ^ (k + 1)) :
    ((k + 1 : ℝ) / 8) * (S.card : ℝ) +
        ((n ^ k : ℕ) : ℝ) / 8 * (T.card : ℝ) ≤
      Fintype.card (axisProductBoundaryType n k S T) := by
  by_cases hT : (k + 1) * n ≤ 2 * T.card
  · exact axisProductExpansion_largeRight n k S T hS hT
  · have hTsmall : 2 * T.card ≤ (k + 1) * n := by omega
    exact axisProductExpansion_smallRight n k S T hk hn hS hTsmall







end
end Product
end
end PCP.RobustLTC
