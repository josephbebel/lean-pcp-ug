import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Sign

import Slice.BKM.Gap.Basic
import Slice.BKM.Gap.SpectralGap
import Slice.BKM.Exact.N1ExactCover
import Std.Tactic.BVDecide

/-!
# The triangle incidence operator on the balanced multislice

Unique triangles through edges, the kernel of the triangle incidence operator, and the sharp one-third independence bound. The exact-size-one verification also identifies the dictator maximizers in that size.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- **A BKM triangle**: a `3`-element subset of `V_n` that is pairwise BKM-adjacent.

The notes construct, for every edge `x ~ y`, the forced third vertex
`z_i = thirdColor(x_i, y_i)` and shows every edge lies in a unique such triangle
(Section 1). That existence/uniqueness fact is proved below as
`exists_unique_triangle_of_isBKMEdge`; `Triangle n` itself needs no such fact to be
well-defined. -/
def Triangle (n : ℕ) : Type :=
  { C : Finset (MultiSlice n) //
      C.card = 3 ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → IsBKMEdge n x.1 y.1 }

namespace Triangle

instance instFintype {n : ℕ} : Fintype (Triangle n) := by
  classical
  exact Subtype.fintype _

end Triangle

/-- **The triangle-incidence operator `B`.**

`(Bh)(C) = Σ_{x ∈ C} h(x)`. -/
def triangleIncidence (n : ℕ) (h : MultiSlice n → ℝ) (C : Triangle n) : ℝ :=
  ∑ x ∈ C.1, h x

/-- **The intersection count `m_C = |A ∩ C|`** of a subset `A ⊆ V_n` with a triangle `C`. -/
def triangleCount (n : ℕ) (A : Finset (MultiSlice n)) (C : Triangle n) : ℕ :=
  (A ∩ C.1).card

/-- **The maximum independent-set density `α(G_n)`.**

A finite maximum (not merely a supremum): `Finset (MultiSlice n)` is itself a `Fintype`,
so the family of independent sets is finite and nonempty (it contains `∅`), and `Finset.sup'`
picks out the largest value of `measure` it attains. -/
def indepDensity (n : ℕ) : ℝ := by
  classical
  exact (Finset.univ.filter (fun A : Finset (MultiSlice n) => isIndependent n A)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIndependent_empty n⟩⟩
    (fun A => measure n A)

/-! ## Section 1: existence of the triangle decomposition -/

lemma thirdColor_eq_of_ne {a b c : Fin 3} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) : thirdColor a b = c := by
  have hcard : ((Finset.univ : Finset (Fin 3)) \ ({a, b} : Finset (Fin 3))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (by simp)]
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab]
  have hsingle := Finset.card_eq_one.mp hcard
  have htc := thirdColor_mem a b
  have hcc : c ∈ (Finset.univ : Finset (Fin 3)) \ ({a, b} : Finset (Fin 3)) := by
    simp [hca, hcb]
  rcases hsingle with ⟨u, hu⟩
  have hcu : c = u := Finset.eq_of_mem_singleton (hu ▸ hcc)
  have htu : thirdColor a b = u := Finset.eq_of_mem_singleton (hu ▸ htc)
  exact htu.trans hcu.symm

lemma thirdColor_eq_iff_of_ne {a b c : Fin 3} (hab : a ≠ b) :
    thirdColor a b = c ↔ c ≠ a ∧ c ≠ b := by
  constructor
  · intro h
    constructor
    · intro hca
      exact thirdColor_ne_left a b (h.trans hca)
    · intro hcb
      exact thirdColor_ne_right a b (h.trans hcb)
  · intro h
    exact thirdColor_eq_of_ne hab h.1 h.2

lemma thirdColor_involutive {a b : Fin 3} (hab : a ≠ b) :
    thirdColor a (thirdColor a b) = b := by
  exact thirdColor_eq_of_ne (thirdColor_ne_left a b).symm
    hab.symm (thirdColor_ne_right a b).symm

/-- **Every edge lies in a unique triangle.**

For `x ~ y`, the word `z_i := thirdColor(x_i, y_i)` is balanced, `x ~ z`, `y ~ z`, and `z` is the
*only* vertex completing `{x,y}` to a BKM triangle. -/
theorem exists_unique_triangle_of_isBKMEdge (n : ℕ) (hn : 1 ≤ n)
    (x y : MultiSlice n) (hxy : x ≠ y) (he : IsBKMEdge n x.1 y.1) :
    ∃! C : Triangle n, x ∈ C.1 ∧ y ∈ C.1 := by
  classical
  let zfun : Fin (6 * n) → Fin 3 := fun i => thirdColor (x.1 i) (y.1 i)
  have hzero :
      (Finset.univ.filter (fun i : Fin (6*n) => zfun i = (0 : Fin 3))).card = 2 * n := by
    have hfilter :
        (Finset.univ.filter (fun i : Fin (6*n) => zfun i = (0 : Fin 3))) =
          (Finset.univ.filter (fun i : Fin (6*n) =>
            x.1 i = 1 ∧ y.1 i = 2)) ∪
          (Finset.univ.filter (fun i : Fin (6*n) =>
            x.1 i = 2 ∧ y.1 i = 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      have hne := isBKMEdge_ne_coord he i
      have hiff := thirdColor_eq_iff_of_ne (c := (0 : Fin 3)) hne
      rw [hiff]
      generalize hxi : x.1 i = a
      generalize hyi : y.1 i = b
      fin_cases a <;> fin_cases b <;> simp_all
    rw [hfilter, Finset.card_union_of_disjoint]
    · rw [he 1 2 (by decide), he 2 1 (by decide)]
      ring
    · rw [Finset.disjoint_left]
      intro i hi hother
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hother
      simp_all
  have hone :
      (Finset.univ.filter (fun i : Fin (6*n) => zfun i = (1 : Fin 3))).card = 2 * n := by
    have hfilter :
        (Finset.univ.filter (fun i : Fin (6*n) => zfun i = (1 : Fin 3))) =
          (Finset.univ.filter (fun i : Fin (6*n) =>
            x.1 i = 0 ∧ y.1 i = 2)) ∪
          (Finset.univ.filter (fun i : Fin (6*n) =>
            x.1 i = 2 ∧ y.1 i = 0)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      have hne := isBKMEdge_ne_coord he i
      have hiff := thirdColor_eq_iff_of_ne (c := (1 : Fin 3)) hne
      rw [hiff]
      generalize hxi : x.1 i = a
      generalize hyi : y.1 i = b
      fin_cases a <;> fin_cases b <;> simp_all
    rw [hfilter, Finset.card_union_of_disjoint]
    · rw [he 0 2 (by decide), he 2 0 (by decide)]
      ring
    · rw [Finset.disjoint_left]
      intro i hi hother
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hother
      simp_all
  have htwo :
      (Finset.univ.filter (fun i : Fin (6*n) => zfun i = (2 : Fin 3))).card = 2 * n := by
    have hfilter :
        (Finset.univ.filter (fun i : Fin (6*n) => zfun i = (2 : Fin 3))) =
          (Finset.univ.filter (fun i : Fin (6*n) =>
            x.1 i = 0 ∧ y.1 i = 1)) ∪
          (Finset.univ.filter (fun i : Fin (6*n) =>
            x.1 i = 1 ∧ y.1 i = 0)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      have hne := isBKMEdge_ne_coord he i
      have hiff := thirdColor_eq_iff_of_ne (c := (2 : Fin 3)) hne
      rw [hiff]
      generalize hxi : x.1 i = a
      generalize hyi : y.1 i = b
      fin_cases a <;> fin_cases b <;> simp_all
    rw [hfilter, Finset.card_union_of_disjoint]
    · rw [he 0 1 (by decide), he 1 0 (by decide)]
      ring
    · rw [Finset.disjoint_left]
      intro i hi hother
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hother
      simp_all
  let z : MultiSlice n := ⟨zfun, by
    intro c
    fin_cases c
    · exact hzero
    · exact hone
    · exact htwo⟩
  have hxz_filter {a b : Fin 3} (hab : a ≠ b) :
      (Finset.univ.filter (fun i : Fin (6*n) =>
        x.1 i = a ∧ zfun i = b)) =
      (Finset.univ.filter (fun i : Fin (6*n) =>
        x.1 i = a ∧ y.1 i = thirdColor a b)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxa, hzb⟩
      have hne := isBKMEdge_ne_coord he i
      have hiff := thirdColor_eq_iff_of_ne (c := b) hne
      change thirdColor (x.1 i) (y.1 i) = b at hzb
      have hby := (hiff.mp hzb).2
      have hya : y.1 i ≠ a := by
        intro hya
        apply hne
        rw [hxa, hya]
      have hyb : y.1 i ≠ b := by
        intro hyb
        exact hby hyb.symm
      exact ⟨hxa, (thirdColor_eq_of_ne hab hya hyb).symm⟩
    · rintro ⟨hxa, hya⟩
      refine ⟨hxa, ?_⟩
      have hz := thirdColor_involutive hab
      change thirdColor (x.1 i) (y.1 i) = b
      rw [hxa, hya]
      exact hz
  have hyz_filter {a b : Fin 3} (hab : a ≠ b) :
      (Finset.univ.filter (fun i : Fin (6*n) =>
        y.1 i = a ∧ zfun i = b)) =
      (Finset.univ.filter (fun i : Fin (6*n) =>
        y.1 i = a ∧ x.1 i = thirdColor a b)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hya, hzb⟩
      have hne := isBKMEdge_ne_coord he i
      have hiff := thirdColor_eq_iff_of_ne (c := b) hne
      change thirdColor (x.1 i) (y.1 i) = b at hzb
      have hbx := (hiff.mp hzb).1
      have hxa : x.1 i ≠ a := by
        intro hxa
        apply hne
        rw [hxa, hya]
      have hxb : x.1 i ≠ b := by
        intro hxb
        exact hbx hxb.symm
      exact ⟨hya, (thirdColor_eq_of_ne hab hxa hxb).symm⟩
    · rintro ⟨hya, hxa⟩
      refine ⟨hya, ?_⟩
      have hz := thirdColor_eq_of_ne (thirdColor_ne_left a b)
        (thirdColor_ne_right a b).symm hab.symm
      change thirdColor (x.1 i) (y.1 i) = b
      rw [hxa, hya]
      exact hz
  have hxz : IsBKMEdge n x.1 z.1 := by
    intro a b hab
    change (Finset.univ.filter (fun i : Fin (6*n) =>
      x.1 i = a ∧ zfun i = b)).card = n
    rw [hxz_filter hab]
    exact he a (thirdColor a b) (thirdColor_ne_left a b).symm
  have hyz : IsBKMEdge n y.1 z.1 := by
    intro a b hab
    change (Finset.univ.filter (fun i : Fin (6*n) =>
      y.1 i = a ∧ zfun i = b)).card = n
    rw [hyz_filter hab]
    simpa [and_comm] using he (thirdColor a b) a (thirdColor_ne_left a b)
  have hxz_ne : x ≠ z := by
    intro h
    have hloop : IsBKMEdge n x.1 x.1 := by simpa [h] using hxz
    exact (isBKMEdge_irrefl hn x.1) hloop
  have hyz_ne : y ≠ z := by
    intro h
    have hloop : IsBKMEdge n y.1 y.1 := by simpa [h] using hyz
    exact (isBKMEdge_irrefl hn y.1) hloop
  let Cset : Finset (MultiSlice n) := {x, y, z}
  have hCcard : Cset.card = 3 := by
    dsimp [Cset]
    simp [hxy, hxz_ne, hyz_ne]
  have hCpair : ∀ u ∈ Cset, ∀ v ∈ Cset, u ≠ v → IsBKMEdge n u.1 v.1 := by
    intro u hu v hv huv
    simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hyx := isBKMEdge_symm he
    have hzx := isBKMEdge_symm hxz
    have hzy := isBKMEdge_symm hyz
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · exfalso
      apply huv
      exact hu.trans hv.symm
    · simpa [hu, hv] using he
    · simpa [hu, hv] using hxz
    · simpa [hu, hv] using hyx
    · exfalso
      apply huv
      exact hu.trans hv.symm
    · simpa [hu, hv] using hyz
    · simpa [hu, hv] using hzx
    · simpa [hu, hv] using hzy
    · exfalso
      apply huv
      exact hu.trans hv.symm
  let C : Triangle n := ⟨Cset, hCcard, hCpair⟩
  refine ⟨C, ?_, ?_⟩
  · exact ⟨by simp [C, Cset], by simp [C, Cset]⟩
  · intro D hD
    have hforced (u : MultiSlice n) (hu : u ∈ D.1)
        (hux : u ≠ x) (huy : u ≠ y) : u = z := by
      apply Subtype.ext
      funext i
      have huxedge := D.2.2 u hu x hD.1 hux
      have huyedge := D.2.2 u hu y hD.2 huy
      have hxy_i := isBKMEdge_ne_coord he i
      have hux_i := isBKMEdge_ne_coord huxedge i
      have huy_i := isBKMEdge_ne_coord huyedge i
      change u.1 i = zfun i
      exact (thirdColor_eq_of_ne hxy_i hux_i huy_i).symm
    have hzmem : z ∈ D.1 := by
      have hlt : ({x, y} : Finset (MultiSlice n)).card < D.1.card := by
        rw [Finset.card_pair hxy, D.2.1]
        omega
      obtain ⟨u, hu, hunot⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card hlt
      have hux : u ≠ x := by
        intro h
        exact hunot (by simp [h])
      have huy : u ≠ y := by
        intro h
        exact hunot (by simp [h])
      exact (hforced u hu hux huy) ▸ hu
    have hDC : D.1 ⊆ Cset := by
      intro u hu
      by_cases hux : u = x
      · simp [Cset, hux]
      by_cases huy : u = y
      · simp [Cset, huy]
      · have huz := hforced u hu hux huy
        simp [Cset, huz]
    have hCD : Cset ⊆ D.1 := by
      intro u hu
      simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · simpa [hu] using hD.1
      · simpa [hu] using hD.2
      · simpa [hu] using hzmem
    have hsets : D.1 = Cset := Finset.Subset.antisymm hDC hCD
    exact Subtype.ext hsets

section TrianglePairIncidence

local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- For distinct vertices `x ≠ y`, exactly one triangle contains both if `x ~ y`, and none
otherwise: the unique-triangle decomposition as a count. This gives the off-diagonal part of
the triangle identity `triangleIdentity`. -/
lemma trianglePairIncident_card (n : ℕ) (hn : 1 ≤ n) (x y : MultiSlice n) (hxy : x ≠ y) :
    (Finset.univ.filter (fun C : Triangle n => x ∈ C.1 ∧ y ∈ C.1)).card =
      if IsBKMEdge n x.1 y.1 then 1 else 0 := by
  by_cases he : IsBKMEdge n x.1 y.1
  · rw [ite_eq_left he]
    obtain ⟨C₀, hC₀, huniq⟩ :=
      exists_unique_triangle_of_isBKMEdge n hn x y hxy he
    rw [Finset.card_eq_one_iff_existsUnique]
    refine ⟨C₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hC₀
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      exact huniq C hC
  · rw [ite_eq_right he]
    have hfilter :
        Finset.univ.filter (fun C : Triangle n => x ∈ C.1 ∧ y ∈ C.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro C hC
      simp only [Finset.mem_univ] at hC
      intro hCpair
      exact he (C.2.2 x hCpair.1 y hCpair.2 hxy)
    rw [hfilter]
    simp

set_option maxHeartbeats 1000000 in
/-- The off-diagonal part of `Σ_C (Bh)(C)²`: summing `h x * h y` over ordered pairs of distinct
vertices of each triangle equals summing it over ordered BKM edges `(x, y)`. This is the edge
step in the notes' expansion of the triangle square. -/
lemma triangleOffDiagonal_reindex (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ) :
    (∑ C : Triangle n, ∑ x ∈ C.1, ∑ y ∈ C.1,
      if x ≠ y then (h x * h y) else 0) =
      (∑ x : MultiSlice n, ∑ y : MultiSlice n,
        if IsBKMEdge n x.1 y.1 then (h x * h y) else 0) := by
  have hsum_mem (s : Finset (MultiSlice n)) (f : MultiSlice n → ℝ) :
      (∑ x ∈ s, f x) = ∑ x : MultiSlice n, if x ∈ s then f x else 0 := by
    have hset : s = (Finset.univ : Finset (MultiSlice n)).filter (fun x => x ∈ s) := by
      ext x
      simp
    calc
      (∑ x ∈ s, f x) =
          ∑ x ∈ (Finset.univ : Finset (MultiSlice n)).filter (fun x => x ∈ s), f x := by
            nth_rewrite 1 [hset]
            rfl
      _ = ∑ x : MultiSlice n, if x ∈ s then f x else 0 := by
        rw [Finset.sum_filter]
  have hpair_inner (x y : MultiSlice n) (q : ℝ) :
      (∑ C : Triangle n, if x ∈ C.1 then if y ∈ C.1 then q else 0 else 0) =
        q * (Finset.univ.filter
          (fun C : Triangle n => x ∈ C.1 ∧ y ∈ C.1)).card := by
    calc
      (∑ C : Triangle n, if x ∈ C.1 then if y ∈ C.1 then q else 0 else 0) =
          ∑ C : Triangle n, if x ∈ C.1 ∧ y ∈ C.1 then q else 0 := by
        apply Finset.sum_congr rfl
        intro C hC
        by_cases hx : x ∈ C.1 <;> by_cases hy : y ∈ C.1 <;> simp [hx, hy]
      _ = q * ∑ C : Triangle n, if x ∈ C.1 ∧ y ∈ C.1 then 1 else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro C hC
        by_cases hxy : x ∈ C.1 ∧ y ∈ C.1 <;> simp [hxy]
      _ = q * (Finset.univ.filter
          (fun C : Triangle n => x ∈ C.1 ∧ y ∈ C.1)).card := by
        congr 1
        rw [Finset.card_filter]
        simp
  calc
    (∑ C : Triangle n, ∑ x ∈ C.1, ∑ y ∈ C.1,
        if x ≠ y then (h x * h y) else 0) =
        ∑ C : Triangle n, ∑ x : MultiSlice n,
          if x ∈ C.1 then (∑ y ∈ C.1,
            if x ≠ y then (h x * h y) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro C hC
      exact hsum_mem C.1 (fun x => ∑ y ∈ C.1,
        if x ≠ y then (h x * h y) else 0)
    _ = ∑ C : Triangle n, ∑ x : MultiSlice n,
          if x ∈ C.1 then
            (∑ y : MultiSlice n,
              if y ∈ C.1 then (if x ≠ y then (h x * h y) else 0) else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro C hC
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxC : x ∈ C.1
      · simp only [ite_eq_left hxC]
        exact hsum_mem C.1 (fun y => if x ≠ y then (h x * h y) else 0)
      · simp only [ite_eq_right hxC]
    _ = ∑ C : Triangle n, ∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if x ∈ C.1 then if y ∈ C.1 then (if x ≠ y then (h x * h y) else 0)
            else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro C hC
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxC : x ∈ C.1
      · simp only [ite_eq_left hxC]
      · simp [hxC]
    _ = ∑ x : MultiSlice n, ∑ C : Triangle n, ∑ y : MultiSlice n,
          if x ∈ C.1 then if y ∈ C.1 then (if x ≠ y then (h x * h y) else 0)
            else 0 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ x : MultiSlice n, ∑ y : MultiSlice n, ∑ C : Triangle n,
          if x ∈ C.1 then if y ∈ C.1 then (if x ≠ y then (h x * h y) else 0)
            else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ x : MultiSlice n, ∑ y : MultiSlice n,
          (if x ≠ y then (h x * h y) else 0) *
            (Finset.univ.filter
              (fun C : Triangle n => x ∈ C.1 ∧ y ∈ C.1)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hpair_inner x y (if x ≠ y then (h x * h y) else 0)
    _ = ∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if IsBKMEdge n x.1 y.1 then (h x * h y) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hxy : x = y
      · subst y
        have hloop : ¬ IsBKMEdge n x.1 x.1 := isBKMEdge_irrefl hn x.1
        simp [hloop]
      · rw [trianglePairIncident_card n hn x y hxy]
        by_cases he : IsBKMEdge n x.1 y.1 <;> simp [he, hxy]

end TrianglePairIncidence

/-! ### The first explicit kernel trade (Section 2.1)

The first 12-coordinate trade of the notes uses the same-color-pair swaps
`P=010100112222`, `Q=100100112222`, `R=011000112222`, and
`S=101000112222`.  The four auxiliary words are `A`, `B`, `D`, and `E` from
the displayed identity in Section 2.1.  We record the concrete triangles and
their signed incidence-vector identity before the padding step.
-/

/-- The word `P` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeP : MultiSlice 2 :=
  ⟨![0, 1, 0, 1, 0, 0, 1, 1, 2, 2, 2, 2], by decide⟩

/-- The word `Q` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeQ : MultiSlice 2 :=
  ⟨![1, 0, 0, 1, 0, 0, 1, 1, 2, 2, 2, 2], by decide⟩

/-- The word `R` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeR : MultiSlice 2 :=
  ⟨![0, 1, 1, 0, 0, 0, 1, 1, 2, 2, 2, 2], by decide⟩

/-- The word `S` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeS : MultiSlice 2 :=
  ⟨![1, 0, 1, 0, 0, 0, 1, 1, 2, 2, 2, 2], by decide⟩

/-- The auxiliary word `A` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeA : MultiSlice 2 :=
  ⟨![1, 0, 2, 2, 1, 2, 2, 0, 1, 0, 0, 1], by decide⟩

/-- The auxiliary word `B` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeB : MultiSlice 2 :=
  ⟨![2, 2, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0], by decide⟩

/-- The auxiliary word `D` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeD : MultiSlice 2 :=
  ⟨![0, 1, 2, 2, 1, 2, 2, 0, 1, 0, 0, 1], by decide⟩

/-- The auxiliary word `E` of the same-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeE : MultiSlice 2 :=
  ⟨![2, 2, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0], by decide⟩

lemma kernelTrade_edge_PA : IsBKMEdge 2 kernelTradeP.1 kernelTradeA.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_PB : IsBKMEdge 2 kernelTradeP.1 kernelTradeB.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_AB : IsBKMEdge 2 kernelTradeA.1 kernelTradeB.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_DS : IsBKMEdge 2 kernelTradeD.1 kernelTradeS.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_DE : IsBKMEdge 2 kernelTradeD.1 kernelTradeE.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_SE : IsBKMEdge 2 kernelTradeS.1 kernelTradeE.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_RA : IsBKMEdge 2 kernelTradeR.1 kernelTradeA.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_RE : IsBKMEdge 2 kernelTradeR.1 kernelTradeE.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_AE : IsBKMEdge 2 kernelTradeA.1 kernelTradeE.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_DQ : IsBKMEdge 2 kernelTradeD.1 kernelTradeQ.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_DB : IsBKMEdge 2 kernelTradeD.1 kernelTradeB.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTrade_edge_QB : IsBKMEdge 2 kernelTradeQ.1 kernelTradeB.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

/-- The triangle `{P, A, B}` of the same-color-pair trade on `V_2`. -/
def kernelTradeTrianglePAB : Triangle 2 := by
  classical
  have hPA : kernelTradeP ≠ kernelTradeA := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_PA ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hPB : kernelTradeP ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_PB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hAB : kernelTradeA ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_AB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeP, kernelTradeA, kernelTradeB}, ?_, ?_⟩
  · simp [hPA, hPB, hAB]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_PA
    · exact kernelTrade_edge_PB
    · exact isBKMEdge_symm kernelTrade_edge_PA
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_AB
    · exact isBKMEdge_symm kernelTrade_edge_PB
    · exact isBKMEdge_symm kernelTrade_edge_AB
    · exact (hxy rfl).elim

/-- The triangle `{D, S, E}` of the same-color-pair trade on `V_2`. -/
def kernelTradeTriangleDSE : Triangle 2 := by
  classical
  have hDS : kernelTradeD ≠ kernelTradeS := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DS ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hDE : kernelTradeD ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hSE : kernelTradeS ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_SE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeD, kernelTradeS, kernelTradeE}, ?_, ?_⟩
  · simp [hDS, hDE, hSE]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_DS
    · exact kernelTrade_edge_DE
    · exact isBKMEdge_symm kernelTrade_edge_DS
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_SE
    · exact isBKMEdge_symm kernelTrade_edge_DE
    · exact isBKMEdge_symm kernelTrade_edge_SE
    · exact (hxy rfl).elim

/-- The triangle `{R, A, E}` of the same-color-pair trade on `V_2`. -/
def kernelTradeTriangleRAE : Triangle 2 := by
  classical
  have hRA : kernelTradeR ≠ kernelTradeA := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_RA ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hRE : kernelTradeR ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_RE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hAE : kernelTradeA ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_AE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeR, kernelTradeA, kernelTradeE}, ?_, ?_⟩
  · simp [hRA, hRE, hAE]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_RA
    · exact kernelTrade_edge_RE
    · exact isBKMEdge_symm kernelTrade_edge_RA
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_AE
    · exact isBKMEdge_symm kernelTrade_edge_RE
    · exact isBKMEdge_symm kernelTrade_edge_AE
    · exact (hxy rfl).elim

/-- The triangle `{D, Q, B}` of the same-color-pair trade on `V_2`. -/
def kernelTradeTriangleDQB : Triangle 2 := by
  classical
  have hDQ : kernelTradeD ≠ kernelTradeQ := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DQ ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hDB : kernelTradeD ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hQB : kernelTradeQ ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_QB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeD, kernelTradeQ, kernelTradeB}, ?_, ?_⟩
  · simp [hDQ, hDB, hQB]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_DQ
    · exact kernelTrade_edge_DB
    · exact isBKMEdge_symm kernelTrade_edge_DQ
    · exact (hxy rfl).elim
    · exact kernelTrade_edge_QB
    · exact isBKMEdge_symm kernelTrade_edge_DB
    · exact isBKMEdge_symm kernelTrade_edge_QB
    · exact (hxy rfl).elim

/-- The incidence vector `Σ_{x ∈ C} e_x` of a triangle `C`, as a finitely supported
`ℤ`-valued function on `V_n`. -/
def kernelTradeTriangleVector {n : ℕ} (C : Triangle n) : MultiSlice n →₀ ℤ :=
  C.1.sum (fun x => Finsupp.single x 1)

/-- The same-color-pair trade on `V_2` (Section 2.1): the signed sum of the incidence vectors of
the triangles `PAB + DSE - RAE - DQB` is `e_P - e_Q - e_R + e_S`. -/
theorem kernelTrade_sameColorPair :
    kernelTradeTriangleVector kernelTradeTrianglePAB +
        kernelTradeTriangleVector kernelTradeTriangleDSE -
        kernelTradeTriangleVector kernelTradeTriangleRAE -
        kernelTradeTriangleVector kernelTradeTriangleDQB =
      Finsupp.single kernelTradeP 1 - Finsupp.single kernelTradeQ 1 -
        Finsupp.single kernelTradeR 1 + Finsupp.single kernelTradeS 1 := by
  classical
  have hPA : kernelTradeP ≠ kernelTradeA := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_PA ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hPB : kernelTradeP ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_PB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hAB : kernelTradeA ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_AB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hDS : kernelTradeD ≠ kernelTradeS := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DS ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hDE : kernelTradeD ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hSE : kernelTradeS ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_SE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hRA : kernelTradeR ≠ kernelTradeA := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_RA ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hRE : kernelTradeR ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_RE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hAE : kernelTradeA ≠ kernelTradeE := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_AE ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hDQ : kernelTradeD ≠ kernelTradeQ := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DQ ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hDB : kernelTradeD ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_DB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hQB : kernelTradeQ ≠ kernelTradeB := by
    intro h
    exact (isBKMEdge_ne_coord kernelTrade_edge_QB ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  change
    ({kernelTradeP, kernelTradeA, kernelTradeB} : Finset (MultiSlice 2)).sum
          (fun x => Finsupp.single x 1) +
        ({kernelTradeD, kernelTradeS, kernelTradeE} : Finset (MultiSlice 2)).sum
          (fun x => Finsupp.single x 1) -
        ({kernelTradeR, kernelTradeA, kernelTradeE} : Finset (MultiSlice 2)).sum
          (fun x => Finsupp.single x 1) -
        ({kernelTradeD, kernelTradeQ, kernelTradeB} : Finset (MultiSlice 2)).sum
          (fun x => Finsupp.single x 1) =
      Finsupp.single kernelTradeP 1 - Finsupp.single kernelTradeQ 1 -
        Finsupp.single kernelTradeR 1 + Finsupp.single kernelTradeS 1
  simp [hPA, hPB, hAB, hDS, hDE, hSE, hRA, hRE, hAE, hDQ, hDB, hQB]
  abel

/-! The second Section 2.1 gadget uses the different-color-pair swaps. -/

/-- The word `P` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentP : MultiSlice 2 :=
  ⟨![0, 1, 0, 2, 0, 0, 1, 1, 1, 2, 2, 2], by decide⟩

/-- The word `Q` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentQ : MultiSlice 2 :=
  ⟨![1, 0, 0, 2, 0, 0, 1, 1, 1, 2, 2, 2], by decide⟩

/-- The word `R` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentR : MultiSlice 2 :=
  ⟨![0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 2, 2], by decide⟩

/-- The word `S` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentS : MultiSlice 2 :=
  ⟨![1, 0, 2, 0, 0, 0, 1, 1, 1, 2, 2, 2], by decide⟩

/-- The auxiliary word `U` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentU : MultiSlice 2 :=
  ⟨![0, 1, 1, 1, 2, 2, 0, 2, 2, 0, 0, 1], by decide⟩

/-- The auxiliary word `V` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentV : MultiSlice 2 :=
  ⟨![2, 2, 2, 0, 1, 1, 2, 0, 0, 1, 1, 0], by decide⟩

/-- The auxiliary word `X` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentX : MultiSlice 2 :=
  ⟨![1, 0, 1, 1, 2, 2, 0, 2, 2, 0, 0, 1], by decide⟩

/-- The auxiliary word `Y` of the different-color-pair trade on `V_2` (Section 2.1). -/
def kernelTradeDifferentY : MultiSlice 2 :=
  ⟨![2, 2, 0, 2, 1, 1, 2, 0, 0, 1, 1, 0], by decide⟩

lemma kernelTradeDifferent_edge_US :
    IsBKMEdge 2 kernelTradeDifferentU.1 kernelTradeDifferentS.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_UY :
    IsBKMEdge 2 kernelTradeDifferentU.1 kernelTradeDifferentY.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_SY :
    IsBKMEdge 2 kernelTradeDifferentS.1 kernelTradeDifferentY.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_PX :
    IsBKMEdge 2 kernelTradeDifferentP.1 kernelTradeDifferentX.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_PV :
    IsBKMEdge 2 kernelTradeDifferentP.1 kernelTradeDifferentV.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_XV :
    IsBKMEdge 2 kernelTradeDifferentX.1 kernelTradeDifferentV.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_UQ :
    IsBKMEdge 2 kernelTradeDifferentU.1 kernelTradeDifferentQ.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_UV :
    IsBKMEdge 2 kernelTradeDifferentU.1 kernelTradeDifferentV.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_QV :
    IsBKMEdge 2 kernelTradeDifferentQ.1 kernelTradeDifferentV.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_RX :
    IsBKMEdge 2 kernelTradeDifferentR.1 kernelTradeDifferentX.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_RY :
    IsBKMEdge 2 kernelTradeDifferentR.1 kernelTradeDifferentY.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

lemma kernelTradeDifferent_edge_XY :
    IsBKMEdge 2 kernelTradeDifferentX.1 kernelTradeDifferentY.1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

/-- The triangle `{U, S, Y}` of the different-color-pair trade on `V_2`. -/
def kernelTradeDifferentTriangleUSY : Triangle 2 := by
  classical
  have hUS : kernelTradeDifferentU ≠ kernelTradeDifferentS := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_US ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hUY : kernelTradeDifferentU ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_UY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hSY : kernelTradeDifferentS ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_SY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeDifferentU, kernelTradeDifferentS, kernelTradeDifferentY}, ?_, ?_⟩
  · simp [hUS, hUY, hSY]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_US
    · exact kernelTradeDifferent_edge_UY
    · exact isBKMEdge_symm kernelTradeDifferent_edge_US
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_SY
    · exact isBKMEdge_symm kernelTradeDifferent_edge_UY
    · exact isBKMEdge_symm kernelTradeDifferent_edge_SY
    · exact (hxy rfl).elim

/-- The triangle `{P, X, V}` of the different-color-pair trade on `V_2`. -/
def kernelTradeDifferentTrianglePXV : Triangle 2 := by
  classical
  have hPX : kernelTradeDifferentP ≠ kernelTradeDifferentX := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_PX ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hPV : kernelTradeDifferentP ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_PV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hXV : kernelTradeDifferentX ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_XV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeDifferentP, kernelTradeDifferentX, kernelTradeDifferentV}, ?_, ?_⟩
  · simp [hPX, hPV, hXV]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_PX
    · exact kernelTradeDifferent_edge_PV
    · exact isBKMEdge_symm kernelTradeDifferent_edge_PX
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_XV
    · exact isBKMEdge_symm kernelTradeDifferent_edge_PV
    · exact isBKMEdge_symm kernelTradeDifferent_edge_XV
    · exact (hxy rfl).elim

/-- The triangle `{U, Q, V}` of the different-color-pair trade on `V_2`. -/
def kernelTradeDifferentTriangleUQV : Triangle 2 := by
  classical
  have hUQ : kernelTradeDifferentU ≠ kernelTradeDifferentQ := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_UQ ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hUV : kernelTradeDifferentU ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_UV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hQV : kernelTradeDifferentQ ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_QV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeDifferentU, kernelTradeDifferentQ, kernelTradeDifferentV}, ?_, ?_⟩
  · simp [hUQ, hUV, hQV]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_UQ
    · exact kernelTradeDifferent_edge_UV
    · exact isBKMEdge_symm kernelTradeDifferent_edge_UQ
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_QV
    · exact isBKMEdge_symm kernelTradeDifferent_edge_UV
    · exact isBKMEdge_symm kernelTradeDifferent_edge_QV
    · exact (hxy rfl).elim

/-- The triangle `{R, X, Y}` of the different-color-pair trade on `V_2`. -/
def kernelTradeDifferentTriangleRXY : Triangle 2 := by
  classical
  have hRX : kernelTradeDifferentR ≠ kernelTradeDifferentX := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_RX ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hRY : kernelTradeDifferentR ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_RY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hXY : kernelTradeDifferentX ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_XY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  refine ⟨{kernelTradeDifferentR, kernelTradeDifferentX, kernelTradeDifferentY}, ?_, ?_⟩
  · simp [hRX, hRY, hXY]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_RX
    · exact kernelTradeDifferent_edge_RY
    · exact isBKMEdge_symm kernelTradeDifferent_edge_RX
    · exact (hxy rfl).elim
    · exact kernelTradeDifferent_edge_XY
    · exact isBKMEdge_symm kernelTradeDifferent_edge_RY
    · exact isBKMEdge_symm kernelTradeDifferent_edge_XY
    · exact (hxy rfl).elim

/-- The different-color-pair trade on `V_2` (Section 2.1): the signed sum of the incidence vectors
of the triangles `USY + PXV - UQV - RXY` is `e_P - e_Q - e_R + e_S`. -/
theorem kernelTrade_differentColorPair :
    kernelTradeTriangleVector kernelTradeDifferentTriangleUSY +
        kernelTradeTriangleVector kernelTradeDifferentTrianglePXV -
        kernelTradeTriangleVector kernelTradeDifferentTriangleUQV -
        kernelTradeTriangleVector kernelTradeDifferentTriangleRXY =
      Finsupp.single kernelTradeDifferentP 1 -
        Finsupp.single kernelTradeDifferentQ 1 -
        Finsupp.single kernelTradeDifferentR 1 +
        Finsupp.single kernelTradeDifferentS 1 := by
  classical
  have hUS : kernelTradeDifferentU ≠ kernelTradeDifferentS := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_US ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hUY : kernelTradeDifferentU ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_UY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hSY : kernelTradeDifferentS ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_SY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hPX : kernelTradeDifferentP ≠ kernelTradeDifferentX := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_PX ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hPV : kernelTradeDifferentP ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_PV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hXV : kernelTradeDifferentX ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_XV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hUQ : kernelTradeDifferentU ≠ kernelTradeDifferentQ := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_UQ ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hUV : kernelTradeDifferentU ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_UV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hQV : kernelTradeDifferentQ ≠ kernelTradeDifferentV := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_QV ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hRX : kernelTradeDifferentR ≠ kernelTradeDifferentX := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_RX ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hRY : kernelTradeDifferentR ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_RY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  have hXY : kernelTradeDifferentX ≠ kernelTradeDifferentY := by
    intro h
    exact (isBKMEdge_ne_coord kernelTradeDifferent_edge_XY ⟨0, by decide⟩)
      (congrArg (fun x : MultiSlice 2 => x.1 ⟨0, by decide⟩) h)
  change
    ({kernelTradeDifferentU, kernelTradeDifferentS, kernelTradeDifferentY} :
        Finset (MultiSlice 2)).sum (fun x => Finsupp.single x 1) +
        ({kernelTradeDifferentP, kernelTradeDifferentX, kernelTradeDifferentV} :
          Finset (MultiSlice 2)).sum (fun x => Finsupp.single x 1) -
        ({kernelTradeDifferentU, kernelTradeDifferentQ, kernelTradeDifferentV} :
          Finset (MultiSlice 2)).sum (fun x => Finsupp.single x 1) -
        ({kernelTradeDifferentR, kernelTradeDifferentX, kernelTradeDifferentY} :
          Finset (MultiSlice 2)).sum (fun x => Finsupp.single x 1) =
      Finsupp.single kernelTradeDifferentP 1 -
        Finsupp.single kernelTradeDifferentQ 1 -
        Finsupp.single kernelTradeDifferentR 1 +
        Finsupp.single kernelTradeDifferentS 1
  simp [hUS, hUY, hSY, hPX, hPV, hXV, hUQ, hUV, hQV, hRX, hRY, hXY]
  abel

/-! ### The finite padding transport (Section 2.2)

The next lemmas keep the 12-coordinate gadget and the filler coordinates separate.  They are
the finite reindexing step of the notes: `Fin.append` splits the coordinates into the
gadget and filler blocks, and every color or ordered color-pair count is the sum of the two
block counts.
-/

lemma kernelPad_fin_univ_split (m k : ℕ) :
    (Finset.univ : Finset (Fin (m + k))) =
      (Finset.univ.map (Fin.castAddEmb k)).disjUnion
        (Finset.univ.map (Fin.natAddEmb m)) (by
          rw [Finset.disjoint_left]
          intro i hi hj
          simp only [Finset.mem_map, Finset.mem_univ, true_and] at hi hj
          obtain ⟨i, rfl⟩ := hi
          obtain ⟨j, hj⟩ := hj
          have hv : i.val = m + j.val := by
            simpa using (congrArg Fin.val hj).symm
          omega
        ) := by
  ext i
  simp only [Finset.mem_univ, true_iff, Finset.mem_disjUnion, Finset.mem_map,
    Finset.mem_univ, true_and]
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact Or.inl ⟨j, rfl⟩
  · intro j
    exact Or.inr ⟨j, rfl⟩

lemma kernelPad_card_filter_append (m k : ℕ) (f : Fin m → Fin 3) (g : Fin k → Fin 3)
    (c : Fin 3) :
    (Finset.univ.filter (fun i : Fin (m + k) => Fin.append f g i = c)).card =
      (Finset.univ.filter (fun i : Fin m => f i = c)).card +
        (Finset.univ.filter (fun i : Fin k => g i = c)).card := by
  classical
  rw [kernelPad_fin_univ_split]
  rw [Finset.filter_disjUnion]
  rw [Finset.card_disjUnion]
  · have hleft :
        (Finset.filter (fun i : Fin (m + k) => Fin.append f g i = c)
          (Finset.univ.map (Fin.castAddEmb k))).card =
          (Finset.univ.filter (fun i : Fin m => f i = c)).card := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      change Fin.append f g (Fin.castLE (by omega) i) = c ↔ f i = c
      rw [Fin.append_left']
    have hright :
        (Finset.filter (fun i : Fin (m + k) => Fin.append f g i = c)
          (Finset.univ.map (Fin.natAddEmb m))).card =
          (Finset.univ.filter (fun i : Fin k => g i = c)).card := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      change Fin.append f g (Fin.natAdd m i) = c ↔ g i = c
      rw [Fin.append_right]
    rw [hleft, hright]

lemma kernelPad_card_filter_append_pair (m k : ℕ)
    (f₁ f₂ : Fin m → Fin 3) (g₁ g₂ : Fin k → Fin 3) (a b : Fin 3) :
    (Finset.univ.filter
        (fun i : Fin (m + k) => Fin.append f₁ g₁ i = a ∧ Fin.append f₂ g₂ i = b)).card =
      (Finset.univ.filter (fun i : Fin m => f₁ i = a ∧ f₂ i = b)).card +
        (Finset.univ.filter (fun i : Fin k => g₁ i = a ∧ g₂ i = b)).card := by
  classical
  rw [kernelPad_fin_univ_split]
  rw [Finset.filter_disjUnion]
  rw [Finset.card_disjUnion]
  · have hleft :
        (Finset.filter
            (fun i : Fin (m + k) =>
              Fin.append f₁ g₁ i = a ∧ Fin.append f₂ g₂ i = b)
          (Finset.univ.map (Fin.castAddEmb k))).card =
          (Finset.univ.filter (fun i : Fin m => f₁ i = a ∧ f₂ i = b)).card := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      change
        (Fin.append f₁ g₁ (Fin.castLE (by omega) i) = a ∧
          Fin.append f₂ g₂ (Fin.castLE (by omega) i) = b) ↔
            f₁ i = a ∧ f₂ i = b
      rw [Fin.append_left', Fin.append_left']
    have hright :
        (Finset.filter
            (fun i : Fin (m + k) =>
              Fin.append f₁ g₁ i = a ∧ Fin.append f₂ g₂ i = b)
          (Finset.univ.map (Fin.natAddEmb m))).card =
          (Finset.univ.filter (fun i : Fin k => g₁ i = a ∧ g₂ i = b)).card := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      change
        (Fin.append f₁ g₁ (Fin.natAdd m i) = a ∧
          Fin.append f₂ g₂ (Fin.natAdd m i) = b) ↔
            g₁ i = a ∧ g₂ i = b
      rw [Fin.append_right, Fin.append_right]
    rw [hleft, hright]

lemma kernelPad_card_filter_cast {m l : ℕ} (h : m = l) (p : Fin l → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin m => p (Fin.cast h i))).card =
      (Finset.univ.filter p).card := by
  subst l
  rfl

/-- The length-`6n` word obtained by appending a filler word `w` of length `6(n-2)` to a
word `x ∈ V_2`. -/
def kernelPadRaw (n : ℕ) (hn : 2 ≤ n) (x : MultiSlice 2)
    (w : Fin (6 * (n - 2)) → Fin 3) : Fin (6 * n) → Fin 3 :=
  Fin.append x.1 w ∘ Fin.cast (by omega)

lemma kernelPadRaw_balanced (n : ℕ) (hn : 2 ≤ n) (x : MultiSlice 2)
    (w : Fin (6 * (n - 2)) → Fin 3)
    (hw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i => w i = c)).card = 2 * (n - 2)) :
    ∀ c : Fin 3,
      (Finset.univ.filter (fun i => kernelPadRaw n hn x w i = c)).card = 2 * n := by
  intro c
  unfold kernelPadRaw
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * n) => (Fin.append x.1 w ∘ Fin.cast (by omega)) i = c)).card =
        (Finset.univ.filter
          (fun i : Fin (6 * 2 + 6 * (n - 2)) => Fin.append x.1 w i = c)).card := by
      exact kernelPad_card_filter_cast (by omega) (fun i => Fin.append x.1 w i = c)
    _ = (Finset.univ.filter (fun i : Fin (6 * 2) => x.1 i = c)).card +
          (Finset.univ.filter (fun i : Fin (6 * (n - 2)) => w i = c)).card :=
      kernelPad_card_filter_append (6 * 2) (6 * (n - 2)) x.1 w c
    _ = 2 * n := by rw [x.2 c, hw c]; omega

/-- `kernelPadRaw n hn x w` as a vertex of `V_n`, for a filler `w` using each color `2(n-2)`
times. -/
def kernelPadWord (n : ℕ) (hn : 2 ≤ n) (x : MultiSlice 2)
    (w : Fin (6 * (n - 2)) → Fin 3)
    (hw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i => w i = c)).card = 2 * (n - 2)) : MultiSlice n :=
  ⟨kernelPadRaw n hn x w, kernelPadRaw_balanced n hn x w hw⟩

lemma kernelPad_isBKMEdge (n : ℕ) (hn : 2 ≤ n) (x y : MultiSlice 2)
    (w z : Fin (6 * (n - 2)) → Fin 3)
    (hxy : IsBKMEdge 2 x.1 y.1)
    (hwz : ∀ a b : Fin 3, a ≠ b →
      (Finset.univ.filter (fun i => w i = a ∧ z i = b)).card = n - 2) :
    IsBKMEdge n (kernelPadRaw n hn x w) (kernelPadRaw n hn y z) := by
  intro a b hab
  unfold kernelPadRaw
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * n) =>
          (Fin.append x.1 w ∘ Fin.cast (by omega)) i = a ∧
            (Fin.append y.1 z ∘ Fin.cast (by omega)) i = b)).card =
        (Finset.univ.filter
          (fun i : Fin (6 * 2 + 6 * (n - 2)) =>
            Fin.append x.1 w i = a ∧ Fin.append y.1 z i = b)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append x.1 w i = a ∧ Fin.append y.1 z i = b)
    _ = (Finset.univ.filter (fun i : Fin (6 * 2) => x.1 i = a ∧ y.1 i = b)).card +
          (Finset.univ.filter
            (fun i : Fin (6 * (n - 2)) => w i = a ∧ z i = b)).card := by
      exact kernelPad_card_filter_append_pair (6 * 2) (6 * (n - 2))
        x.1 y.1 w z a b
    _ = n := by rw [hxy a b hab, hwz a b hab]; omega

/-! ### Section 2.2: the common three-role filler

For `m = n - 2`, the three filler words use six constant blocks of length `m`.  The
three displayed roles are
`W = (0, 0, 1, 1, 2, 2)`, `A = (1, 2, 0, 2, 0, 1)`, and
`B = (2, 1, 2, 0, 1, 0)`.  The lemmas below record the exact color and ordered-pair
counts needed by `kernelPad_isBKMEdge`.
-/

/-- The word `c^m d^m` of length `2m`: `m` copies of color `c` followed by `m` copies of `d`. -/
def kernelFillerBlock (m : ℕ) (c d : Fin 3) : Fin (2 * m) → Fin 3 :=
  Fin.append (fun _ : Fin m => c) (fun _ : Fin m => d) ∘ Fin.cast (by omega)

lemma kernelFillerBlock_colorCount (m : ℕ) (c d e : Fin 3) :
    (Finset.univ.filter (fun i => kernelFillerBlock m c d i = e)).card =
      (if c = e then m else 0) + (if d = e then m else 0) := by
  unfold kernelFillerBlock
  calc
    (Finset.univ.filter
        (fun i : Fin (2 * m) =>
          (Fin.append (fun _ : Fin m => c) (fun _ : Fin m => d) ∘ Fin.cast (by omega)) i = e)).card =
        (Finset.univ.filter
          (fun i : Fin (m + m) =>
            Fin.append (fun _ : Fin m => c) (fun _ : Fin m => d) i = e)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (fun _ : Fin m => c) (fun _ : Fin m => d) i = e)
    _ = (Finset.univ.filter (fun i : Fin m => c = e)).card +
          (Finset.univ.filter (fun i : Fin m => d = e)).card := by
      exact kernelPad_card_filter_append m m (fun _ : Fin m => c) (fun _ : Fin m => d) e
    _ = (if c = e then m else 0) + (if d = e then m else 0) := by
      by_cases hce : c = e <;> by_cases hde : d = e <;> simp [hce, hde]

lemma kernelFillerBlock_pairCount (m : ℕ) (c d e a b : Fin 3) :
    (Finset.univ.filter
        (fun i : Fin (2 * m) => c = a ∧ kernelFillerBlock m d e i = b)).card =
      if c = a then (if d = b then m else 0) + (if e = b then m else 0) else 0 := by
  by_cases hca : c = a
  · subst a
    simpa using (kernelFillerBlock_colorCount m d e b)
  · simp [hca]

lemma kernelFillerBlock_pairPairCount (m : ℕ) (c d e f a b : Fin 3) :
    (Finset.univ.filter
        (fun i => kernelFillerBlock m c d i = a ∧ kernelFillerBlock m e f i = b)).card =
      (if c = a ∧ e = b then m else 0) +
        (if d = a ∧ f = b then m else 0) := by
  unfold kernelFillerBlock
  calc
    (Finset.univ.filter
        (fun i : Fin (2 * m) =>
          (Fin.append (fun _ : Fin m => c) (fun _ : Fin m => d) ∘ Fin.cast (by omega)) i = a ∧
            (Fin.append (fun _ : Fin m => e) (fun _ : Fin m => f) ∘ Fin.cast (by omega)) i = b)).card =
        (Finset.univ.filter
          (fun i : Fin (m + m) =>
            Fin.append (fun _ : Fin m => c) (fun _ : Fin m => d) i = a ∧
              Fin.append (fun _ : Fin m => e) (fun _ : Fin m => f) i = b)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (fun _ : Fin m => c) (fun _ : Fin m => d) i = a ∧
          Fin.append (fun _ : Fin m => e) (fun _ : Fin m => f) i = b)
    _ = (Finset.univ.filter (fun _ : Fin m => c = a ∧ e = b)).card +
          (Finset.univ.filter (fun _ : Fin m => d = a ∧ f = b)).card := by
      exact kernelPad_card_filter_append_pair m m
        (fun _ : Fin m => c) (fun _ : Fin m => e)
        (fun _ : Fin m => d) (fun _ : Fin m => f) a b
    _ = (if c = a ∧ e = b then m else 0) +
          (if d = a ∧ f = b then m else 0) := by
      by_cases h₁ : c = a <;> by_cases h₂ : e = b <;>
        by_cases h₃ : d = a <;> by_cases h₄ : f = b <;>
        simp [h₁, h₂, h₃, h₄]

/-- The filler word `W = 0^{2m} 1^{2m} 2^{2m}` of length `6m`, with block pattern
`(0, 0, 1, 1, 2, 2)`. -/
def kernelFillerW (m : ℕ) : Fin (6 * m) → Fin 3 :=
  Fin.append (fun _ : Fin (2 * m) => 0)
    (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) ∘
      Fin.cast (by omega)

/-- The filler word `A` of length `6m`, with block pattern `(1, 2, 0, 2, 0, 1)` in blocks of
length `m`. -/
def kernelFillerA (m : ℕ) : Fin (6 * m) → Fin 3 :=
  Fin.append (kernelFillerBlock m 1 2)
    (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) ∘
      Fin.cast (by omega)

/-- The filler word `B` of length `6m`, with block pattern `(2, 1, 2, 0, 1, 0)` in blocks of
length `m`. -/
def kernelFillerB (m : ℕ) : Fin (6 * m) → Fin 3 :=
  Fin.append (kernelFillerBlock m 2 1)
    (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) ∘
      Fin.cast (by omega)

lemma kernelFillerW_colorCount (m : ℕ) (e : Fin 3) :
    (Finset.univ.filter (fun i => kernelFillerW m i = e)).card = 2 * m := by
  unfold kernelFillerW
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * m) =>
          (Fin.append (fun _ : Fin (2 * m) => 0)
            (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) ∘
              Fin.cast (by omega)) i = e)).card =
        (Finset.univ.filter
          (fun i : Fin (2 * m + (2 * m + 2 * m)) =>
            Fin.append (fun _ : Fin (2 * m) => 0)
              (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) i = e)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (fun _ : Fin (2 * m) => 0)
          (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) i = e)
    _ = (Finset.univ.filter (fun i : Fin (2 * m) => (0 : Fin 3) = e)).card +
          (Finset.univ.filter
            (fun i : Fin (2 * m + 2 * m) =>
              Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2) i = e)).card := by
      exact kernelPad_card_filter_append (2 * m) (2 * m + 2 * m)
        (fun _ : Fin (2 * m) => 0)
        (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) e
    _ = (Finset.univ.filter (fun i : Fin (2 * m) => (0 : Fin 3) = e)).card +
          ((Finset.univ.filter (fun i : Fin (2 * m) => (1 : Fin 3) = e)).card +
          (Finset.univ.filter (fun i : Fin (2 * m) => (2 : Fin 3) = e)).card) := by
      rw [kernelPad_card_filter_append (2 * m) (2 * m)
        (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2) e]
    _ = 2 * m := by
      fin_cases e <;> simp [two_mul]

lemma kernelFillerA_colorCount (m : ℕ) (e : Fin 3) :
    (Finset.univ.filter (fun i => kernelFillerA m i = e)).card = 2 * m := by
  unfold kernelFillerA
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * m) =>
          (Fin.append (kernelFillerBlock m 1 2)
            (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) ∘
              Fin.cast (by omega)) i = e)).card =
        (Finset.univ.filter
          (fun i : Fin (2 * m + (2 * m + 2 * m)) =>
            Fin.append (kernelFillerBlock m 1 2)
              (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) i = e)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (kernelFillerBlock m 1 2)
          (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) i = e)
    _ = (Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 1 2 i = e)).card +
          (Finset.univ.filter
            (fun i : Fin (2 * m + 2 * m) =>
              Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1) i = e)).card := by
      exact kernelPad_card_filter_append (2 * m) (2 * m + 2 * m)
        (kernelFillerBlock m 1 2)
        (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) e
    _ = (Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 1 2 i = e)).card +
          ((Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 0 2 i = e)).card +
          (Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 0 1 i = e)).card) := by
      rw [kernelPad_card_filter_append (2 * m) (2 * m)
        (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1) e]
    _ = 2 * m := by
      rw [kernelFillerBlock_colorCount, kernelFillerBlock_colorCount,
        kernelFillerBlock_colorCount]
      fin_cases e <;> simp [two_mul]

lemma kernelFillerB_colorCount (m : ℕ) (e : Fin 3) :
    (Finset.univ.filter (fun i => kernelFillerB m i = e)).card = 2 * m := by
  unfold kernelFillerB
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * m) =>
          (Fin.append (kernelFillerBlock m 2 1)
            (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) ∘
              Fin.cast (by omega)) i = e)).card =
        (Finset.univ.filter
          (fun i : Fin (2 * m + (2 * m + 2 * m)) =>
            Fin.append (kernelFillerBlock m 2 1)
              (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) i = e)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (kernelFillerBlock m 2 1)
          (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) i = e)
    _ = (Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 2 1 i = e)).card +
          (Finset.univ.filter
            (fun i : Fin (2 * m + 2 * m) =>
              Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0) i = e)).card := by
      exact kernelPad_card_filter_append (2 * m) (2 * m + 2 * m)
        (kernelFillerBlock m 2 1)
        (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) e
    _ = (Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 2 1 i = e)).card +
          ((Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 2 0 i = e)).card +
          (Finset.univ.filter (fun i : Fin (2 * m) => kernelFillerBlock m 1 0 i = e)).card) := by
      rw [kernelPad_card_filter_append (2 * m) (2 * m)
        (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0) e]
    _ = 2 * m := by
      rw [kernelFillerBlock_colorCount, kernelFillerBlock_colorCount,
        kernelFillerBlock_colorCount]
      fin_cases e <;> simp [two_mul]

lemma kernelFillerWA_pairCount (m : ℕ) (a b : Fin 3) (hab : a ≠ b) :
    (Finset.univ.filter (fun i => kernelFillerW m i = a ∧ kernelFillerA m i = b)).card = m := by
  unfold kernelFillerW kernelFillerA
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * m) =>
          (Fin.append (fun _ : Fin (2 * m) => 0)
            (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) ∘
              Fin.cast (by omega)) i = a ∧
            (Fin.append (kernelFillerBlock m 1 2)
              (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) ∘
                Fin.cast (by omega)) i = b)).card =
        (Finset.univ.filter
          (fun i : Fin (2 * m + (2 * m + 2 * m)) =>
            Fin.append (fun _ : Fin (2 * m) => 0)
              (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) i = a ∧
            Fin.append (kernelFillerBlock m 1 2)
              (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) i = b)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (fun _ : Fin (2 * m) => 0)
          (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) i = a ∧
          Fin.append (kernelFillerBlock m 1 2)
            (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) i = b)
    _ = (Finset.univ.filter
          (fun i : Fin (2 * m) =>
            (fun _ : Fin (2 * m) => 0) i = a ∧ kernelFillerBlock m 1 2 i = b)).card +
          (Finset.univ.filter
            (fun i : Fin (2 * m + 2 * m) =>
              Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2) i = a ∧
                Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1) i = b)).card := by
      exact kernelPad_card_filter_append_pair (2 * m) (2 * m + 2 * m)
        (fun _ : Fin (2 * m) => 0) (kernelFillerBlock m 1 2)
        (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2))
        (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) a b
    _ = (Finset.univ.filter
          (fun i : Fin (2 * m) =>
            (fun _ : Fin (2 * m) => 0) i = a ∧ kernelFillerBlock m 1 2 i = b)).card +
          ((Finset.univ.filter
            (fun i : Fin (2 * m) =>
              (fun _ : Fin (2 * m) => 1) i = a ∧ kernelFillerBlock m 0 2 i = b)).card +
            (Finset.univ.filter
              (fun i : Fin (2 * m) =>
                (fun _ : Fin (2 * m) => 2) i = a ∧ kernelFillerBlock m 0 1 i = b)).card) := by
      rw [kernelPad_card_filter_append_pair (2 * m) (2 * m)
        (fun _ : Fin (2 * m) => 1) (kernelFillerBlock m 0 2)
        (fun _ : Fin (2 * m) => 2) (kernelFillerBlock m 0 1) a b]
    _ = m := by
      rw [kernelFillerBlock_pairCount, kernelFillerBlock_pairCount,
        kernelFillerBlock_pairCount]
      fin_cases a <;> fin_cases b <;> simp_all

lemma kernelFillerWB_pairCount (m : ℕ) (a b : Fin 3) (hab : a ≠ b) :
    (Finset.univ.filter (fun i => kernelFillerW m i = a ∧ kernelFillerB m i = b)).card = m := by
  unfold kernelFillerW kernelFillerB
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * m) =>
          (Fin.append (fun _ : Fin (2 * m) => 0)
            (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) ∘
              Fin.cast (by omega)) i = a ∧
            (Fin.append (kernelFillerBlock m 2 1)
              (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) ∘
                Fin.cast (by omega)) i = b)).card =
        (Finset.univ.filter
          (fun i : Fin (2 * m + (2 * m + 2 * m)) =>
            Fin.append (fun _ : Fin (2 * m) => 0)
              (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) i = a ∧
            Fin.append (kernelFillerBlock m 2 1)
              (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) i = b)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (fun _ : Fin (2 * m) => 0)
          (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2)) i = a ∧
          Fin.append (kernelFillerBlock m 2 1)
            (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) i = b)
    _ = (Finset.univ.filter
          (fun i : Fin (2 * m) =>
            (fun _ : Fin (2 * m) => 0) i = a ∧ kernelFillerBlock m 2 1 i = b)).card +
          (Finset.univ.filter
            (fun i : Fin (2 * m + 2 * m) =>
              Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2) i = a ∧
                Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0) i = b)).card := by
      exact kernelPad_card_filter_append_pair (2 * m) (2 * m + 2 * m)
        (fun _ : Fin (2 * m) => 0) (kernelFillerBlock m 2 1)
        (Fin.append (fun _ : Fin (2 * m) => 1) (fun _ : Fin (2 * m) => 2))
        (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) a b
    _ = (Finset.univ.filter
          (fun i : Fin (2 * m) =>
            (fun _ : Fin (2 * m) => 0) i = a ∧ kernelFillerBlock m 2 1 i = b)).card +
          ((Finset.univ.filter
            (fun i : Fin (2 * m) =>
              (fun _ : Fin (2 * m) => 1) i = a ∧ kernelFillerBlock m 2 0 i = b)).card +
            (Finset.univ.filter
              (fun i : Fin (2 * m) =>
                (fun _ : Fin (2 * m) => 2) i = a ∧ kernelFillerBlock m 1 0 i = b)).card) := by
      rw [kernelPad_card_filter_append_pair (2 * m) (2 * m)
        (fun _ : Fin (2 * m) => 1) (kernelFillerBlock m 2 0)
        (fun _ : Fin (2 * m) => 2) (kernelFillerBlock m 1 0) a b]
    _ = m := by
      rw [kernelFillerBlock_pairCount, kernelFillerBlock_pairCount,
        kernelFillerBlock_pairCount]
      fin_cases a <;> fin_cases b <;> simp_all

lemma kernelFillerAB_pairCount (m : ℕ) (a b : Fin 3) (hab : a ≠ b) :
    (Finset.univ.filter (fun i => kernelFillerA m i = a ∧ kernelFillerB m i = b)).card = m := by
  unfold kernelFillerA kernelFillerB
  calc
    (Finset.univ.filter
        (fun i : Fin (6 * m) =>
          (Fin.append (kernelFillerBlock m 1 2)
            (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) ∘ Fin.cast (by omega)) i = a ∧
            (Fin.append (kernelFillerBlock m 2 1)
              (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) ∘
                Fin.cast (by omega)) i = b)).card =
        (Finset.univ.filter
          (fun i : Fin (2 * m + (2 * m + 2 * m)) =>
            Fin.append (kernelFillerBlock m 1 2)
              (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) i = a ∧
            Fin.append (kernelFillerBlock m 2 1)
              (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) i = b)).card := by
      exact kernelPad_card_filter_cast (by omega)
        (fun i => Fin.append (kernelFillerBlock m 1 2)
          (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1)) i = a ∧
          Fin.append (kernelFillerBlock m 2 1)
            (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) i = b)
    _ = (Finset.univ.filter
          (fun i : Fin (2 * m) =>
            kernelFillerBlock m 1 2 i = a ∧ kernelFillerBlock m 2 1 i = b)).card +
          (Finset.univ.filter
            (fun i : Fin (2 * m + 2 * m) =>
              Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1) i = a ∧
                Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0) i = b)).card := by
      exact kernelPad_card_filter_append_pair (2 * m) (2 * m + 2 * m)
        (kernelFillerBlock m 1 2) (kernelFillerBlock m 2 1)
        (Fin.append (kernelFillerBlock m 0 2) (kernelFillerBlock m 0 1))
        (Fin.append (kernelFillerBlock m 2 0) (kernelFillerBlock m 1 0)) a b
    _ = (Finset.univ.filter
          (fun i : Fin (2 * m) =>
            kernelFillerBlock m 1 2 i = a ∧ kernelFillerBlock m 2 1 i = b)).card +
          ((Finset.univ.filter
            (fun i : Fin (2 * m) =>
              kernelFillerBlock m 0 2 i = a ∧ kernelFillerBlock m 2 0 i = b)).card +
            (Finset.univ.filter
              (fun i : Fin (2 * m) =>
                kernelFillerBlock m 0 1 i = a ∧ kernelFillerBlock m 1 0 i = b)).card) := by
      rw [kernelPad_card_filter_append_pair (2 * m) (2 * m)
        (kernelFillerBlock m 0 2) (kernelFillerBlock m 2 0)
        (kernelFillerBlock m 0 1) (kernelFillerBlock m 1 0) a b]
    _ = m := by
      rw [kernelFillerBlock_pairPairCount, kernelFillerBlock_pairPairCount,
        kernelFillerBlock_pairPairCount]
      fin_cases a <;> fin_cases b <;> simp_all

/-- The padded word `kernelTradeP` followed by the filler `kernelFillerW (n - 2)`, in `V_n`. -/
def kernelPaddedP (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeP (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The padded word `kernelTradeQ` followed by the filler `kernelFillerW (n - 2)`, in `V_n`. -/
def kernelPaddedQ (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeQ (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The padded word `kernelTradeR` followed by the filler `kernelFillerW (n - 2)`, in `V_n`. -/
def kernelPaddedR (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeR (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The padded word `kernelTradeS` followed by the filler `kernelFillerW (n - 2)`, in `V_n`. -/
def kernelPaddedS (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeS (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The padded word `kernelTradeA` followed by the filler `kernelFillerA (n - 2)`, in `V_n`. -/
def kernelPaddedA (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeA (kernelFillerA (n - 2)) (by
    intro c
    exact kernelFillerA_colorCount (n - 2) c)

/-- The padded word `kernelTradeD` followed by the filler `kernelFillerA (n - 2)`, in `V_n`. -/
def kernelPaddedD (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeD (kernelFillerA (n - 2)) (by
    intro c
    exact kernelFillerA_colorCount (n - 2) c)

/-- The padded word `kernelTradeB` followed by the filler `kernelFillerB (n - 2)`, in `V_n`. -/
def kernelPaddedB (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeB (kernelFillerB (n - 2)) (by
    intro c
    exact kernelFillerB_colorCount (n - 2) c)

/-- The padded word `kernelTradeE` followed by the filler `kernelFillerB (n - 2)`, in `V_n`. -/
def kernelPaddedE (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeE (kernelFillerB (n - 2)) (by
    intro c
    exact kernelFillerB_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentU` followed by the filler `kernelFillerA (n - 2)`, in
`V_n`. -/
def kernelPaddedU (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentU (kernelFillerA (n - 2)) (by
    intro c
    exact kernelFillerA_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentV` followed by the filler `kernelFillerB (n - 2)`, in
`V_n`. -/
def kernelPaddedV (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentV (kernelFillerB (n - 2)) (by
    intro c
    exact kernelFillerB_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentX` followed by the filler `kernelFillerA (n - 2)`, in
`V_n`. -/
def kernelPaddedX (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentX (kernelFillerA (n - 2)) (by
    intro c
    exact kernelFillerA_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentY` followed by the filler `kernelFillerB (n - 2)`, in
`V_n`. -/
def kernelPaddedY (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentY (kernelFillerB (n - 2)) (by
    intro c
    exact kernelFillerB_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentP` followed by the filler `kernelFillerW (n - 2)`, in
`V_n`. -/
def kernelPaddedDifferentP (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentP (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentQ` followed by the filler `kernelFillerW (n - 2)`, in
`V_n`. -/
def kernelPaddedDifferentQ (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentQ (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentR` followed by the filler `kernelFillerW (n - 2)`, in
`V_n`. -/
def kernelPaddedDifferentR (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentR (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The padded word `kernelTradeDifferentS` followed by the filler `kernelFillerW (n - 2)`, in
`V_n`. -/
def kernelPaddedDifferentS (n : ℕ) (hn : 2 ≤ n) : MultiSlice n :=
  kernelPadWord n hn kernelTradeDifferentS (kernelFillerW (n - 2)) (by
    intro c
    exact kernelFillerW_colorCount (n - 2) c)

/-- The triangle `{P, A, B}` of padded words in `V_n` (`n ≥ 2`), from the same-color-pair
trade. -/
def kernelPaddedTrianglePAB (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let P := kernelPaddedP n hn
  let A := kernelPaddedA n hn
  let B := kernelPaddedB n hn
  have hPAe : IsBKMEdge n P.1 A.1 := by
    dsimp [P, A]
    exact kernelPad_isBKMEdge n hn kernelTradeP kernelTradeA
      (kernelFillerW (n - 2)) (kernelFillerA (n - 2))
      kernelTrade_edge_PA (by
        intro a b hab
        exact kernelFillerWA_pairCount (n - 2) a b hab)
  have hPBe : IsBKMEdge n P.1 B.1 := by
    dsimp [P, B]
    exact kernelPad_isBKMEdge n hn kernelTradeP kernelTradeB
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_PB (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hABe : IsBKMEdge n A.1 B.1 := by
    dsimp [A, B]
    exact kernelPad_isBKMEdge n hn kernelTradeA kernelTradeB
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_AB (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hPA : P ≠ A := by
    intro h
    exact (isBKMEdge_ne_coord hPAe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hPB : P ≠ B := by
    intro h
    exact (isBKMEdge_ne_coord hPBe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hAB : A ≠ B := by
    intro h
    exact (isBKMEdge_ne_coord hABe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{P, A, B}, ?_, ?_⟩
  · simp [hPA, hPB, hAB]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hPAe
    · exact hPBe
    · exact isBKMEdge_symm hPAe
    · exact (hxy rfl).elim
    · exact hABe
    · exact isBKMEdge_symm hPBe
    · exact isBKMEdge_symm hABe
    · exact (hxy rfl).elim

/-- The triangle `{D, S, E}` of padded words in `V_n` (`n ≥ 2`), from the same-color-pair
trade. -/
def kernelPaddedTriangleDSE (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let D := kernelPaddedD n hn
  let S := kernelPaddedS n hn
  let E := kernelPaddedE n hn
  have hDSe : IsBKMEdge n D.1 S.1 := by
    dsimp [D, S, kernelPaddedD, kernelPaddedS]
    exact kernelPad_isBKMEdge n hn kernelTradeD kernelTradeS
      (kernelFillerA (n - 2)) (kernelFillerW (n - 2))
      kernelTrade_edge_DS (by
        intro a b hab
        simpa [and_comm] using kernelFillerWA_pairCount (n - 2) b a hab.symm)
  have hDEe : IsBKMEdge n D.1 E.1 := by
    dsimp [D, E]
    exact kernelPad_isBKMEdge n hn kernelTradeD kernelTradeE
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_DE (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hSEe : IsBKMEdge n S.1 E.1 := by
    dsimp [S, E, kernelPaddedS, kernelPaddedE]
    exact kernelPad_isBKMEdge n hn kernelTradeS kernelTradeE
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_SE (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hDS : D ≠ S := by
    intro h
    exact (isBKMEdge_ne_coord hDSe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hDE : D ≠ E := by
    intro h
    exact (isBKMEdge_ne_coord hDEe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hSE : S ≠ E := by
    intro h
    exact (isBKMEdge_ne_coord hSEe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{D, S, E}, ?_, ?_⟩
  · simp [hDS, hDE, hSE]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hDSe
    · exact hDEe
    · exact isBKMEdge_symm hDSe
    · exact (hxy rfl).elim
    · exact hSEe
    · exact isBKMEdge_symm hDEe
    · exact isBKMEdge_symm hSEe
    · exact (hxy rfl).elim

/-- The triangle `{R, A, E}` of padded words in `V_n` (`n ≥ 2`), from the same-color-pair
trade. -/
def kernelPaddedTriangleRAE (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let R := kernelPaddedR n hn
  let A := kernelPaddedA n hn
  let E := kernelPaddedE n hn
  have hRAe : IsBKMEdge n R.1 A.1 := by
    dsimp [R, A]
    exact kernelPad_isBKMEdge n hn kernelTradeR kernelTradeA
      (kernelFillerW (n - 2)) (kernelFillerA (n - 2))
      kernelTrade_edge_RA (by
        intro a b hab
        exact kernelFillerWA_pairCount (n - 2) a b hab)
  have hREe : IsBKMEdge n R.1 E.1 := by
    dsimp [R, E]
    exact kernelPad_isBKMEdge n hn kernelTradeR kernelTradeE
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_RE (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hAEe : IsBKMEdge n A.1 E.1 := by
    dsimp [A, E]
    exact kernelPad_isBKMEdge n hn kernelTradeA kernelTradeE
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_AE (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hRA : R ≠ A := by
    intro h
    exact (isBKMEdge_ne_coord hRAe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hRE : R ≠ E := by
    intro h
    exact (isBKMEdge_ne_coord hREe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hAE : A ≠ E := by
    intro h
    exact (isBKMEdge_ne_coord hAEe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{R, A, E}, ?_, ?_⟩
  · simp [hRA, hRE, hAE]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hRAe
    · exact hREe
    · exact isBKMEdge_symm hRAe
    · exact (hxy rfl).elim
    · exact hAEe
    · exact isBKMEdge_symm hREe
    · exact isBKMEdge_symm hAEe
    · exact (hxy rfl).elim

/-- The triangle `{D, Q, B}` of padded words in `V_n` (`n ≥ 2`), from the same-color-pair
trade. -/
def kernelPaddedTriangleDQB (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let D := kernelPaddedD n hn
  let Q := kernelPaddedQ n hn
  let B := kernelPaddedB n hn
  have hDQe : IsBKMEdge n D.1 Q.1 := by
    dsimp [D, Q]
    exact kernelPad_isBKMEdge n hn kernelTradeD kernelTradeQ
      (kernelFillerA (n - 2)) (kernelFillerW (n - 2))
      kernelTrade_edge_DQ (by
        intro a b hab
        simpa [and_comm] using kernelFillerWA_pairCount (n - 2) b a hab.symm)
  have hDBe : IsBKMEdge n D.1 B.1 := by
    dsimp [D, B]
    exact kernelPad_isBKMEdge n hn kernelTradeD kernelTradeB
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_DB (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hQBe : IsBKMEdge n Q.1 B.1 := by
    dsimp [Q, B]
    exact kernelPad_isBKMEdge n hn kernelTradeQ kernelTradeB
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTrade_edge_QB (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hDQ : D ≠ Q := by
    intro h
    exact (isBKMEdge_ne_coord hDQe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hDB : D ≠ B := by
    intro h
    exact (isBKMEdge_ne_coord hDBe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hQB : Q ≠ B := by
    intro h
    exact (isBKMEdge_ne_coord hQBe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{D, Q, B}, ?_, ?_⟩
  · simp [hDQ, hDB, hQB]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hDQe
    · exact hDBe
    · exact isBKMEdge_symm hDQe
    · exact (hxy rfl).elim
    · exact hQBe
    · exact isBKMEdge_symm hDBe
    · exact isBKMEdge_symm hQBe
    · exact (hxy rfl).elim

/-- The triangle `{U, S, Y}` of padded words in `V_n` (`n ≥ 2`), from the
different-color-pair trade. -/
def kernelPaddedTriangleDifferentUSY (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let U := kernelPaddedU n hn
  let S := kernelPaddedDifferentS n hn
  let Y := kernelPaddedY n hn
  have hUSe : IsBKMEdge n U.1 S.1 := by
    dsimp [U, S, kernelPaddedU, kernelPaddedDifferentS]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentU kernelTradeDifferentS
      (kernelFillerA (n - 2)) (kernelFillerW (n - 2))
      kernelTradeDifferent_edge_US (by
        intro a b hab
        simpa [and_comm] using kernelFillerWA_pairCount (n - 2) b a hab.symm)
  have hUYe : IsBKMEdge n U.1 Y.1 := by
    dsimp [U, Y, kernelPaddedU, kernelPaddedY]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentU kernelTradeDifferentY
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_UY (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hSYe : IsBKMEdge n S.1 Y.1 := by
    dsimp [S, Y, kernelPaddedDifferentS, kernelPaddedY]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentS kernelTradeDifferentY
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_SY (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hUS : U ≠ S := by
    intro h
    exact (isBKMEdge_ne_coord hUSe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hUY : U ≠ Y := by
    intro h
    exact (isBKMEdge_ne_coord hUYe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hSY : S ≠ Y := by
    intro h
    exact (isBKMEdge_ne_coord hSYe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{U, S, Y}, ?_, ?_⟩
  · simp [hUS, hUY, hSY]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hUSe
    · exact hUYe
    · exact isBKMEdge_symm hUSe
    · exact (hxy rfl).elim
    · exact hSYe
    · exact isBKMEdge_symm hUYe
    · exact isBKMEdge_symm hSYe
    · exact (hxy rfl).elim

/-- The triangle `{P, X, V}` of padded words in `V_n` (`n ≥ 2`), from the
different-color-pair trade. -/
def kernelPaddedTriangleDifferentPXV (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let P := kernelPaddedDifferentP n hn
  let X := kernelPaddedX n hn
  let V := kernelPaddedV n hn
  have hPXe : IsBKMEdge n P.1 X.1 := by
    dsimp [P, X, kernelPaddedDifferentP, kernelPaddedX]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentP kernelTradeDifferentX
      (kernelFillerW (n - 2)) (kernelFillerA (n - 2))
      kernelTradeDifferent_edge_PX (by
        intro a b hab
        exact kernelFillerWA_pairCount (n - 2) a b hab)
  have hPVe : IsBKMEdge n P.1 V.1 := by
    dsimp [P, V, kernelPaddedDifferentP, kernelPaddedV]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentP kernelTradeDifferentV
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_PV (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hXVe : IsBKMEdge n X.1 V.1 := by
    dsimp [X, V, kernelPaddedX, kernelPaddedV]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentX kernelTradeDifferentV
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_XV (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hPX : P ≠ X := by
    intro h
    exact (isBKMEdge_ne_coord hPXe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hPV : P ≠ V := by
    intro h
    exact (isBKMEdge_ne_coord hPVe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hXV : X ≠ V := by
    intro h
    exact (isBKMEdge_ne_coord hXVe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{P, X, V}, ?_, ?_⟩
  · simp [hPX, hPV, hXV]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hPXe
    · exact hPVe
    · exact isBKMEdge_symm hPXe
    · exact (hxy rfl).elim
    · exact hXVe
    · exact isBKMEdge_symm hPVe
    · exact isBKMEdge_symm hXVe
    · exact (hxy rfl).elim

/-- The triangle `{U, Q, V}` of padded words in `V_n` (`n ≥ 2`), from the
different-color-pair trade. -/
def kernelPaddedTriangleDifferentUQV (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let U := kernelPaddedU n hn
  let Q := kernelPaddedDifferentQ n hn
  let V := kernelPaddedV n hn
  have hUQe : IsBKMEdge n U.1 Q.1 := by
    dsimp [U, Q, kernelPaddedU, kernelPaddedDifferentQ]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentU kernelTradeDifferentQ
      (kernelFillerA (n - 2)) (kernelFillerW (n - 2))
      kernelTradeDifferent_edge_UQ (by
        intro a b hab
        simpa [and_comm] using kernelFillerWA_pairCount (n - 2) b a hab.symm)
  have hUVe : IsBKMEdge n U.1 V.1 := by
    dsimp [U, V, kernelPaddedU, kernelPaddedV]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentU kernelTradeDifferentV
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_UV (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hQVe : IsBKMEdge n Q.1 V.1 := by
    dsimp [Q, V, kernelPaddedDifferentQ, kernelPaddedV]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentQ kernelTradeDifferentV
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_QV (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hUQ : U ≠ Q := by
    intro h
    exact (isBKMEdge_ne_coord hUQe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hUV : U ≠ V := by
    intro h
    exact (isBKMEdge_ne_coord hUVe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hQV : Q ≠ V := by
    intro h
    exact (isBKMEdge_ne_coord hQVe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{U, Q, V}, ?_, ?_⟩
  · simp [hUQ, hUV, hQV]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hUQe
    · exact hUVe
    · exact isBKMEdge_symm hUQe
    · exact (hxy rfl).elim
    · exact hQVe
    · exact isBKMEdge_symm hUVe
    · exact isBKMEdge_symm hQVe
    · exact (hxy rfl).elim

/-- The triangle `{R, X, Y}` of padded words in `V_n` (`n ≥ 2`), from the
different-color-pair trade. -/
def kernelPaddedTriangleDifferentRXY (n : ℕ) (hn : 2 ≤ n) : Triangle n := by
  classical
  let R := kernelPaddedDifferentR n hn
  let X := kernelPaddedX n hn
  let Y := kernelPaddedY n hn
  have hRXe : IsBKMEdge n R.1 X.1 := by
    dsimp [R, X, kernelPaddedDifferentR, kernelPaddedX]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentR kernelTradeDifferentX
      (kernelFillerW (n - 2)) (kernelFillerA (n - 2))
      kernelTradeDifferent_edge_RX (by
        intro a b hab
        exact kernelFillerWA_pairCount (n - 2) a b hab)
  have hRYe : IsBKMEdge n R.1 Y.1 := by
    dsimp [R, Y, kernelPaddedDifferentR, kernelPaddedY]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentR kernelTradeDifferentY
      (kernelFillerW (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_RY (by
        intro a b hab
        exact kernelFillerWB_pairCount (n - 2) a b hab)
  have hXYe : IsBKMEdge n X.1 Y.1 := by
    dsimp [X, Y, kernelPaddedX, kernelPaddedY]
    exact kernelPad_isBKMEdge n hn kernelTradeDifferentX kernelTradeDifferentY
      (kernelFillerA (n - 2)) (kernelFillerB (n - 2))
      kernelTradeDifferent_edge_XY (by
        intro a b hab
        exact kernelFillerAB_pairCount (n - 2) a b hab)
  have hRX : R ≠ X := by
    intro h
    exact (isBKMEdge_ne_coord hRXe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hRY : R ≠ Y := by
    intro h
    exact (isBKMEdge_ne_coord hRYe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  have hXY : X ≠ Y := by
    intro h
    exact (isBKMEdge_ne_coord hXYe ⟨0, by omega⟩)
      (congrArg (fun x : MultiSlice n => x.1 ⟨0, by omega⟩) h)
  refine ⟨{R, X, Y}, ?_, ?_⟩
  · simp [hRX, hRY, hXY]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hRXe
    · exact hRYe
    · exact isBKMEdge_symm hRXe
    · exact (hxy rfl).elim
    · exact hXYe
    · exact isBKMEdge_symm hRYe
    · exact isBKMEdge_symm hXYe
    · exact (hxy rfl).elim

lemma kernelThreeDistinct_of_card {α : Type} [DecidableEq α] {x y z : α}
    (hcard : ({x, y, z} : Finset α).card = 3) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hxy : x ≠ y := by
    intro h
    rw [h] at hcard
    simp at hcard
    have hle := Finset.card_le_two (a := y) (b := z)
    omega
  have hxz : x ≠ z := by
    intro h
    rw [h] at hcard
    simp at hcard
    have hle := Finset.card_le_two (a := y) (b := z)
    omega
  have hyz : y ≠ z := by
    intro h
    rw [h] at hcard
    simp at hcard
    have hle := Finset.card_le_two (a := x) (b := z)
    omega
  exact ⟨hxy, hxz, hyz⟩

/-- The padded same-color-pair trade on `V_n`, `n ≥ 2` (Section 2.2): the incidence vectors of
the padded triangles satisfy `PAB + DSE - RAE - DQB = e_P - e_Q - e_R + e_S`. -/
theorem kernelPadded_sameColorPair (n : ℕ) (hn : 2 ≤ n) :
    kernelTradeTriangleVector (kernelPaddedTrianglePAB n hn) +
        kernelTradeTriangleVector (kernelPaddedTriangleDSE n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleRAE n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleDQB n hn) =
      Finsupp.single (kernelPaddedP n hn) 1 -
        Finsupp.single (kernelPaddedQ n hn) 1 -
        Finsupp.single (kernelPaddedR n hn) 1 +
        Finsupp.single (kernelPaddedS n hn) 1 := by
  classical
  have hPABcard : ({kernelPaddedP n hn, kernelPaddedA n hn, kernelPaddedB n hn} :
      Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTrianglePAB] using (kernelPaddedTrianglePAB n hn).2.1
  have hDSEcard : ({kernelPaddedD n hn, kernelPaddedS n hn, kernelPaddedE n hn} :
      Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTriangleDSE] using (kernelPaddedTriangleDSE n hn).2.1
  have hRAEcard : ({kernelPaddedR n hn, kernelPaddedA n hn, kernelPaddedE n hn} :
      Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTriangleRAE] using (kernelPaddedTriangleRAE n hn).2.1
  have hDQBcard : ({kernelPaddedD n hn, kernelPaddedQ n hn, kernelPaddedB n hn} :
      Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTriangleDQB] using (kernelPaddedTriangleDQB n hn).2.1
  have hPAB := kernelThreeDistinct_of_card hPABcard
  have hDSE := kernelThreeDistinct_of_card hDSEcard
  have hRAE := kernelThreeDistinct_of_card hRAEcard
  have hDQB := kernelThreeDistinct_of_card hDQBcard
  change
    ({kernelPaddedP n hn, kernelPaddedA n hn, kernelPaddedB n hn} :
        Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) +
        ({kernelPaddedD n hn, kernelPaddedS n hn, kernelPaddedE n hn} :
          Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) -
        ({kernelPaddedR n hn, kernelPaddedA n hn, kernelPaddedE n hn} :
          Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) -
        ({kernelPaddedD n hn, kernelPaddedQ n hn, kernelPaddedB n hn} :
          Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) =
      Finsupp.single (kernelPaddedP n hn) 1 -
        Finsupp.single (kernelPaddedQ n hn) 1 -
        Finsupp.single (kernelPaddedR n hn) 1 +
        Finsupp.single (kernelPaddedS n hn) 1
  simp [hPAB.1, hPAB.2.1, hPAB.2.2,
    hDSE.1, hDSE.2.1, hDSE.2.2,
    hRAE.1, hRAE.2.1, hRAE.2.2,
    hDQB.1, hDQB.2.1, hDQB.2.2]
  abel

/-- The padded different-color-pair trade on `V_n`, `n ≥ 2` (Section 2.2): the incidence vectors
of the padded triangles satisfy `USY + PXV - UQV - RXY = e_P - e_Q - e_R + e_S`. -/
theorem kernelPadded_differentColorPair (n : ℕ) (hn : 2 ≤ n) :
    kernelTradeTriangleVector (kernelPaddedTriangleDifferentUSY n hn) +
        kernelTradeTriangleVector (kernelPaddedTriangleDifferentPXV n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleDifferentUQV n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleDifferentRXY n hn) =
      Finsupp.single (kernelPaddedDifferentP n hn) 1 -
        Finsupp.single (kernelPaddedDifferentQ n hn) 1 -
        Finsupp.single (kernelPaddedDifferentR n hn) 1 +
        Finsupp.single (kernelPaddedDifferentS n hn) 1 := by
  classical
  have hUSYcard :
      ({kernelPaddedU n hn, kernelPaddedDifferentS n hn, kernelPaddedY n hn} :
        Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTriangleDifferentUSY] using
      (kernelPaddedTriangleDifferentUSY n hn).2.1
  have hPXVcard :
      ({kernelPaddedDifferentP n hn, kernelPaddedX n hn, kernelPaddedV n hn} :
        Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTriangleDifferentPXV] using
      (kernelPaddedTriangleDifferentPXV n hn).2.1
  have hUQVcard :
      ({kernelPaddedU n hn, kernelPaddedDifferentQ n hn, kernelPaddedV n hn} :
        Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTriangleDifferentUQV] using
      (kernelPaddedTriangleDifferentUQV n hn).2.1
  have hRXYcard :
      ({kernelPaddedDifferentR n hn, kernelPaddedX n hn, kernelPaddedY n hn} :
        Finset (MultiSlice n)).card = 3 := by
    simpa [kernelPaddedTriangleDifferentRXY] using
      (kernelPaddedTriangleDifferentRXY n hn).2.1
  have hUSY := kernelThreeDistinct_of_card hUSYcard
  have hPXV := kernelThreeDistinct_of_card hPXVcard
  have hUQV := kernelThreeDistinct_of_card hUQVcard
  have hRXY := kernelThreeDistinct_of_card hRXYcard
  change
    ({kernelPaddedU n hn, kernelPaddedDifferentS n hn, kernelPaddedY n hn} :
        Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) +
        ({kernelPaddedDifferentP n hn, kernelPaddedX n hn, kernelPaddedV n hn} :
          Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) -
        ({kernelPaddedU n hn, kernelPaddedDifferentQ n hn, kernelPaddedV n hn} :
          Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) -
        ({kernelPaddedDifferentR n hn, kernelPaddedX n hn, kernelPaddedY n hn} :
          Finset (MultiSlice n)).sum (fun x => Finsupp.single x 1) =
      Finsupp.single (kernelPaddedDifferentP n hn) 1 -
        Finsupp.single (kernelPaddedDifferentQ n hn) 1 -
        Finsupp.single (kernelPaddedDifferentR n hn) 1 +
        Finsupp.single (kernelPaddedDifferentS n hn) 1
  simp [hUSY.1, hUSY.2.1, hUSY.2.2,
    hPXV.1, hPXV.2.1, hPXV.2.2,
    hUQV.1, hUQV.2.1, hUQV.2.2,
    hRXY.1, hRXY.2.1, hRXY.2.2]
  abel

/-- Evaluation of the same-color padded trade gives the signed sum of its four triangle
incidences.  This is the arbitrary-function form of the local trade used later in the Section 4
comparison; `kernelPadded_sameColorPair` is its zero-incidence specialization. -/
lemma kernelPadded_sameColorPair_eval (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ) :
    h (kernelPaddedP n hn) - h (kernelPaddedQ n hn) -
        h (kernelPaddedR n hn) + h (kernelPaddedS n hn) =
      triangleIncidence n h (kernelPaddedTrianglePAB n hn) +
        triangleIncidence n h (kernelPaddedTriangleDSE n hn) -
        triangleIncidence n h (kernelPaddedTriangleRAE n hn) -
        triangleIncidence n h (kernelPaddedTriangleDQB n hn) := by
  let eval : (MultiSlice n →₀ ℤ) →+ ℝ :=
    { toFun := fun f => f.sum (fun x z => (z : ℝ) * h x)
      map_zero' := by simp
      map_add' := by
        intro f g
        rw [Finsupp.sum_add_index]
        · simp
        · intro a ha b₁ b₂
          rw [Int.cast_add, add_mul]
    }
  have heval (f : MultiSlice n →₀ ℤ) :
      eval f = f.sum (fun x z => (z : ℝ) * h x) := rfl
  have hsingle (x : MultiSlice n) (z : ℤ) :
      eval (Finsupp.single x z) = (z : ℝ) * h x := by
    rw [heval, Finsupp.sum_single_index]
    simp
  have htriangle (C : Triangle n) :
      eval (kernelTradeTriangleVector C) = triangleIncidence n h C := by
    unfold kernelTradeTriangleVector
    rw [map_sum]
    simp_rw [hsingle]
    simp [triangleIncidence]
  have hPAB := htriangle (kernelPaddedTrianglePAB n hn)
  have hDSE := htriangle (kernelPaddedTriangleDSE n hn)
  have hRAE := htriangle (kernelPaddedTriangleRAE n hn)
  have hDQB := htriangle (kernelPaddedTriangleDQB n hn)
  have htrade := congrArg eval (kernelPadded_sameColorPair n hn)
  rw [map_sub, map_sub, map_add, hPAB, hDSE, hRAE, hDQB] at htrade
  simpa [map_sub, map_add, hsingle, Int.cast_one] using htrade.symm

/-- Evaluation of the different-color padded trade gives the signed sum of its four triangle
incidences. -/
lemma kernelPadded_differentColorPair_eval (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ) :
    h (kernelPaddedDifferentP n hn) - h (kernelPaddedDifferentQ n hn) -
        h (kernelPaddedDifferentR n hn) + h (kernelPaddedDifferentS n hn) =
      triangleIncidence n h (kernelPaddedTriangleDifferentUSY n hn) +
        triangleIncidence n h (kernelPaddedTriangleDifferentPXV n hn) -
        triangleIncidence n h (kernelPaddedTriangleDifferentUQV n hn) -
        triangleIncidence n h (kernelPaddedTriangleDifferentRXY n hn) := by
  let eval : (MultiSlice n →₀ ℤ) →+ ℝ :=
    { toFun := fun f => f.sum (fun x z => (z : ℝ) * h x)
      map_zero' := by simp
      map_add' := by
        intro f g
        rw [Finsupp.sum_add_index]
        · simp
        · intro a ha b₁ b₂
          rw [Int.cast_add, add_mul]
    }
  have heval (f : MultiSlice n →₀ ℤ) :
      eval f = f.sum (fun x z => (z : ℝ) * h x) := rfl
  have hsingle (x : MultiSlice n) (z : ℤ) :
      eval (Finsupp.single x z) = (z : ℝ) * h x := by
    rw [heval, Finsupp.sum_single_index]
    simp
  have htriangle (C : Triangle n) :
      eval (kernelTradeTriangleVector C) = triangleIncidence n h C := by
    unfold kernelTradeTriangleVector
    rw [map_sum]
    simp_rw [hsingle]
    simp [triangleIncidence]
  have hUSY := htriangle (kernelPaddedTriangleDifferentUSY n hn)
  have hPXV := htriangle (kernelPaddedTriangleDifferentPXV n hn)
  have hUQV := htriangle (kernelPaddedTriangleDifferentUQV n hn)
  have hRXY := htriangle (kernelPaddedTriangleDifferentRXY n hn)
  have htrade := congrArg eval (kernelPadded_differentColorPair n hn)
  rw [map_sub, map_sub, map_add, hUSY, hPXV, hUQV, hRXY] at htrade
  simpa [map_sub, map_add, hsingle, Int.cast_one] using htrade.symm

lemma kernel_triangleIncidence_coordIndicator_eq_zero (n : ℕ) (i : Fin (6 * n))
    (a : Fin 3) (C : Triangle n) :
    triangleIncidence n (coordIndicator n i a) C = 0 := by
  classical
  let f : MultiSlice n → Fin 3 := fun x => x.1 i
  have hinj : Set.InjOn f (↑C.1) := by
    intro x hx y hy hxy
    by_contra hne
    exact (isBKMEdge_ne_coord (C.2.2 x hx y hy hne) i) hxy
  have himage : Finset.image f C.1 = (Finset.univ : Finset (Fin 3)) := by
    apply Finset.eq_univ_of_card
    calc
      (Finset.image f C.1).card = C.1.card := Finset.card_image_iff.mpr hinj
      _ = 3 := C.2.1
      _ = Fintype.card (Fin 3) := by simp
  have ha_image : a ∈ Finset.image f C.1 := by
    rw [himage]
    simp
  obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha_image
  have hfilter : C.1.filter (fun y => y.1 i = a) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hya⟩
      have hxy : y = x := hinj hy hx (hya.trans hxa.symm)
      simp [hxy]
    · intro hy
      subst y
      exact ⟨hx, hxa⟩
  have hcount :
      (∑ y ∈ C.1, if y.1 i = a then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_boole, hfilter]
    simp
  unfold triangleIncidence coordIndicator
  rw [Finset.sum_sub_distrib, hcount]
  simp [C.2.1]

lemma degreeOneSpace_subset_kernel_triangleIncidence (n : ℕ) :
    { h : MultiSlice n → ℝ | h ∈ degreeOneSpace n } ⊆
      { h : MultiSlice n → ℝ | ∀ C : Triangle n, triangleIncidence n h C = 0 } := by
  intro h hh
  change ∀ C : Triangle n, triangleIncidence n h C = 0
  refine Submodule.span_induction
    (p := fun f _ => ∀ C : Triangle n, triangleIncidence n f C = 0) ?_ ?_ ?_ ?_ hh
  · rintro f ⟨p, rfl⟩ C
    rcases p with ⟨i, a⟩
    exact kernel_triangleIncidence_coordIndicator_eq_zero n i a C
  · intro C
    simp [triangleIncidence]
  · intro f g hf hg hF hG C
    simpa [triangleIncidence, Finset.sum_add_distrib] using
      congrArg₂ (· + ·) (hF C) (hG C)
  · intro r f hf hF C
    simpa [triangleIncidence, Finset.mul_sum] using
      congrArg (fun t : ℝ => r * t) (hF C)

lemma kernelPadded_sameColorPair_kernel_equation (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (hker : ∀ C : Triangle n, triangleIncidence n h C = 0) :
    h (kernelPaddedP n hn) - h (kernelPaddedQ n hn) -
        h (kernelPaddedR n hn) + h (kernelPaddedS n hn) = 0 := by
  let eval : (MultiSlice n →₀ ℤ) →+ ℝ :=
    { toFun := fun f => f.sum (fun x z => (z : ℝ) * h x)
      map_zero' := by simp
      map_add' := by
        intro f g
        rw [Finsupp.sum_add_index]
        · simp
        · intro a ha b₁ b₂
          rw [Int.cast_add, add_mul]
    }
  have heval (f : MultiSlice n →₀ ℤ) :
      eval f = f.sum (fun x z => (z : ℝ) * h x) := rfl
  have hsingle (x : MultiSlice n) (z : ℤ) :
      eval (Finsupp.single x z) = (z : ℝ) * h x := by
    rw [heval, Finsupp.sum_single_index]
    simp
  have htriangle (C : Triangle n) :
      eval (kernelTradeTriangleVector C) = triangleIncidence n h C := by
    unfold kernelTradeTriangleVector
    rw [map_sum]
    simp_rw [hsingle]
    simp [triangleIncidence]
  have hPAB := htriangle (kernelPaddedTrianglePAB n hn)
  have hDSE := htriangle (kernelPaddedTriangleDSE n hn)
  have hRAE := htriangle (kernelPaddedTriangleRAE n hn)
  have hDQB := htriangle (kernelPaddedTriangleDQB n hn)
  have hleft :
      eval (kernelTradeTriangleVector (kernelPaddedTrianglePAB n hn) +
        kernelTradeTriangleVector (kernelPaddedTriangleDSE n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleRAE n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleDQB n hn)) = 0 := by
    rw [map_sub, map_sub, map_add, hPAB, hDSE, hRAE, hDQB]
    simp [hker]
  have htrade := congrArg eval (kernelPadded_sameColorPair n hn)
  rw [hleft] at htrade
  simpa [map_sub, map_add, hsingle, Int.cast_one] using htrade.symm

lemma kernelPadded_differentColorPair_kernel_equation (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (hker : ∀ C : Triangle n, triangleIncidence n h C = 0) :
    h (kernelPaddedDifferentP n hn) - h (kernelPaddedDifferentQ n hn) -
        h (kernelPaddedDifferentR n hn) + h (kernelPaddedDifferentS n hn) = 0 := by
  let eval : (MultiSlice n →₀ ℤ) →+ ℝ :=
    { toFun := fun f => f.sum (fun x z => (z : ℝ) * h x)
      map_zero' := by simp
      map_add' := by
        intro f g
        rw [Finsupp.sum_add_index]
        · simp
        · intro a ha b₁ b₂
          rw [Int.cast_add, add_mul]
    }
  have heval (f : MultiSlice n →₀ ℤ) :
      eval f = f.sum (fun x z => (z : ℝ) * h x) := rfl
  have hsingle (x : MultiSlice n) (z : ℤ) :
      eval (Finsupp.single x z) = (z : ℝ) * h x := by
    rw [heval, Finsupp.sum_single_index]
    simp
  have htriangle (C : Triangle n) :
      eval (kernelTradeTriangleVector C) = triangleIncidence n h C := by
    unfold kernelTradeTriangleVector
    rw [map_sum]
    simp_rw [hsingle]
    simp [triangleIncidence]
  have hUSY := htriangle (kernelPaddedTriangleDifferentUSY n hn)
  have hPXV := htriangle (kernelPaddedTriangleDifferentPXV n hn)
  have hUQV := htriangle (kernelPaddedTriangleDifferentUQV n hn)
  have hRXY := htriangle (kernelPaddedTriangleDifferentRXY n hn)
  have hleft :
      eval (kernelTradeTriangleVector (kernelPaddedTriangleDifferentUSY n hn) +
        kernelTradeTriangleVector (kernelPaddedTriangleDifferentPXV n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleDifferentUQV n hn) -
        kernelTradeTriangleVector (kernelPaddedTriangleDifferentRXY n hn)) = 0 := by
    rw [map_sub, map_sub, map_add, hUSY, hPXV, hUQV, hRXY]
    simp [hker]
  have htrade := congrArg eval (kernelPadded_differentColorPair n hn)
  rw [hleft] at htrade
  simpa [map_sub, map_add, hsingle, Int.cast_one] using htrade.symm

/-! ## Section 1: counting identities and Theorem A -/

/-- **A dictator color class is a BKM-independent set.**

Two distinct vertices with the same color at coordinate `i` cannot be BKM-adjacent, since a BKM
edge forces every coordinate to change color. -/
theorem isIndependent_dictator (n : ℕ) (_hn : 1 ≤ n) (i : Fin (6 * n)) (a : Fin 3) :
    isIndependent n (dictator n i a) := by
  intro x hx y hy _ he
  have hxi : x.1 i = a := (Finset.mem_filter.mp hx).2
  have hyi : y.1 i = a := (Finset.mem_filter.mp hy).2
  exact isBKMEdge_ne_coord he i (by rw [hxi, hyi])

/-! ### Color relabelling

A permutation of the three colors acts on `V_n` and on triangles, preserves BKM adjacency, and
maps dictator classes to dictator classes. In particular all dictator classes at a coordinate have
the same size (`card_dictator_eq`), the color-symmetry step of the dictator-counting argument. -/

/-- The bijection of `V_n` that relabels colors by `p`: `(p · x)_i = p(x_i)`. -/
def colorRelabel (n : ℕ) (p : Equiv.Perm (Fin 3)) : MultiSlice n ≃ MultiSlice n :=
  { toFun := fun x =>
      ⟨fun i => p (x.1 i), by
        intro a
        have hfilter :
            (Finset.univ.filter (fun i : Fin (6 * n) => p (x.1 i) = a)) =
              (Finset.univ.filter (fun i : Fin (6 * n) => x.1 i = p.symm a)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact p.eq_symm_apply.symm
        rw [hfilter]
        exact x.2 (p.symm a)⟩
    invFun := fun x =>
      ⟨fun i => p.symm (x.1 i), by
        intro a
        have hfilter :
            (Finset.univ.filter (fun i : Fin (6 * n) => p.symm (x.1 i) = a)) =
              (Finset.univ.filter (fun i : Fin (6 * n) => x.1 i = p a)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact p.symm_apply_eq
        rw [hfilter]
        exact x.2 (p a)⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      change p.symm (p (x.1 i)) = x.1 i
      exact p.symm_apply_apply _
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      change p (p.symm (x.1 i)) = x.1 i
      exact p.apply_symm_apply _ }

lemma card_pair_filter_colorRelabel (n : ℕ) (p : Equiv.Perm (Fin 3))
    (x y : MultiSlice n) (a b : Fin 3) :
    (Finset.univ.filter
      (fun i => (colorRelabel n p x).1 i = a ∧ (colorRelabel n p y).1 i = b)).card =
      (Finset.univ.filter
        (fun i => x.1 i = p.symm a ∧ y.1 i = p.symm b)).card := by
  change (Finset.univ.filter
      (fun i => p (x.1 i) = a ∧ p (y.1 i) = b)).card =
      (Finset.univ.filter
        (fun i => x.1 i = p.symm a ∧ y.1 i = p.symm b)).card
  congr 1
  ext i
  simp [p.eq_symm_apply]

lemma isBKMEdge_colorRelabel_iff (n : ℕ) (p : Equiv.Perm (Fin 3))
    (x y : MultiSlice n) :
    IsBKMEdge n (colorRelabel n p x).1 (colorRelabel n p y).1 ↔
      IsBKMEdge n x.1 y.1 := by
  constructor
  · intro h a b hab
    have hp := h (p a) (p b) (by
      intro heq
      exact hab (p.injective heq))
    have hcard := card_pair_filter_colorRelabel n p x y (p a) (p b)
    simpa only [p.symm_apply_apply] using hcard.symm.trans hp
  · intro h a b hab
    have hp := h (p.symm a) (p.symm b) (by
      intro heq
      exact hab (p.symm.injective heq))
    have hcard := card_pair_filter_colorRelabel n p x y a b
    change (Finset.univ.filter
      (fun i => p (x.1 i) = a ∧ p (y.1 i) = b)).card = n
    exact hcard.trans hp

/-- The image of a triangle under the color relabelling `colorRelabel n p`. -/
def colorRelabelTriangle (n : ℕ) (p : Equiv.Perm (Fin 3))
    (C : Triangle n) : Triangle n := by
  refine ⟨C.1.image (colorRelabel n p), ?_⟩
  constructor
  · rw [Finset.card_image_of_injective _ (colorRelabel n p).injective]
    exact C.2.1
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := by
      intro huv
      subst v
      exact hxy rfl
    exact (isBKMEdge_colorRelabel_iff n p u v).2 (C.2.2 u hu v hv huv)

lemma triangleIncidence_colorRelabel (n : ℕ) (p : Equiv.Perm (Fin 3))
    (h : MultiSlice n → ℝ) (C : Triangle n) :
    triangleIncidence n (fun x => h (colorRelabel n p x))
      C = triangleIncidence n h (colorRelabelTriangle n p C) := by
  unfold triangleIncidence colorRelabelTriangle
  rw [Finset.sum_image]
  intro x hx y hy hxy
  exact (colorRelabel n p).injective hxy

lemma colorRelabel_maps_dictator (n : ℕ) (p : Equiv.Perm (Fin 3))
    (i : Fin (6 * n)) (x : MultiSlice n) (a : Fin 3) :
    x ∈ dictator n i a → colorRelabel n p x ∈ dictator n i (p a) := by
  intro hx
  have hxi : x.1 i = a := (Finset.mem_filter.mp hx).2
  simp only [dictator, Finset.mem_filter, Finset.mem_univ, true_and]
  change p (x.1 i) = p a
  rw [hxi]

lemma card_dictator_eq (n : ℕ) (i : Fin (6 * n)) (a b : Fin 3) :
    (dictator n i a).card = (dictator n i b).card := by
  classical
  let p : Equiv.Perm (Fin 3) := Equiv.swap a b
  apply Finset.card_bij (fun x _ => colorRelabel n p x)
  · intro x hx
    have hmap := colorRelabel_maps_dictator n p i x a hx
    simpa [p] using hmap
  · intro x₁ hx₁ x₂ hx₂ heq
    exact (colorRelabel n p).injective heq
  · intro y hy
    refine ⟨colorRelabel n p.symm y, ?_, ?_⟩
    · have hmap := colorRelabel_maps_dictator n p.symm i y b hy
      simpa [p] using hmap
    · apply Subtype.ext
      funext j
      change p (p.symm (y.1 j)) = y.1 j
      exact p.apply_symm_apply _

/-- The word `0^{2n} 1^{2n} 2^{2n}` of length `6n`. -/
def balancedBase (n : ℕ) : Fin (6 * n) → Fin 3 :=
  let m := 2 * n
  let hprod : 3 * m = 6 * n := by omega
  let e : Fin (6 * n) ≃ Fin 3 × Fin m :=
    (finCongr hprod.symm).trans (finProdFinEquiv (m := 3) (n := m)).symm
  fun i => (e i).1

lemma balancedBase_card (n : ℕ) (hn : 1 ≤ n) (a : Fin 3) :
    (Finset.univ.filter (fun i : Fin (6 * n) => balancedBase n i = a)).card = 2 * n := by
  let m := 2 * n
  let hprod : 3 * m = 6 * n := by omega
  let e : Fin (6 * n) ≃ Fin 3 × Fin m :=
    (finCongr hprod.symm).trans (finProdFinEquiv (m := 3) (n := m)).symm
  have hm : 0 < m := by omega
  let fiberEquiv : Fin m ≃ {i : Fin (6 * n) // balancedBase n i = a} :=
    { toFun := fun j =>
        ⟨e.symm (a, j), by
          apply Fin.ext
          change (↑j + m * ↑a) / m = ↑a
          rw [Nat.add_mul_div_left _ _ hm]
          rw [Nat.div_eq_of_lt j.isLt, zero_add]⟩
      invFun := fun i => (e i.1).2
      left_inv := by
        intro j
        simp
      right_inv := by
        intro i
        apply Subtype.ext
        apply e.injective
        dsimp
        rw [e.apply_symm_apply]
        have hfirst : (e i.1).1 = a := by
          change balancedBase n i.1 = a
          exact i.2
        exact Prod.ext hfirst.symm rfl }
  have hcard_subtype :
      Fintype.card {i : Fin (6 * n) // balancedBase n i = a} = m :=
    (Fintype.card_congr fiberEquiv).symm.trans (Fintype.card_fin m)
  have hcard_of_finset :
      Fintype.card {i : Fin (6 * n) // balancedBase n i = a} =
        (Finset.univ.filter (fun i : Fin (6 * n) => balancedBase n i = a)).card :=
    Fintype.card_ofFinset
      (p := {i : Fin (6 * n) | balancedBase n i = a})
      (Finset.univ.filter (fun i : Fin (6 * n) => balancedBase n i = a))
      (by intro i; simp)
  calc
    (Finset.univ.filter (fun i : Fin (6 * n) => balancedBase n i = a)).card =
        Fintype.card {i : Fin (6 * n) // balancedBase n i = a} := hcard_of_finset.symm
    _ = m := hcard_subtype
    _ = 2 * n := rfl

/-- The balanced word `0^{2n} 1^{2n} 2^{2n}` as a vertex of `V_n`. -/
def balancedWord (n : ℕ) (hn : 1 ≤ n) : MultiSlice n :=
  ⟨balancedBase n, balancedBase_card n hn⟩

/-! ### An explicit triangle and coordinate transitivity

The Section 1 counting identity uses one explicit triangle and the transitivity of coordinate
permutations on vertices.  `balancedBlockEquiv` exposes the `3` color blocks of size `2n` of
`balancedWord`; `canonicalNeighbor` sends the two halves of each block around the color 3-cycle
`cycle3` in opposite directions.  This gives one explicit BKM neighbor and, through the
unique-completion theorem `exists_unique_triangle_of_isBKMEdge`, one explicit triangle
`canonicalTriangle`. -/

/-- The splitting of the coordinates `Fin (6n)` into three blocks of length `2n`; the first
component is the color of `balancedBase` at that coordinate. -/
def balancedBlockEquiv (n : ℕ) : Fin (6 * n) ≃ Fin 3 × Fin (2 * n) :=
  let m := 2 * n
  let hprod : 3 * m = 6 * n := by omega
  (finCongr hprod.symm).trans (finProdFinEquiv (m := 3) (n := m)).symm

/-- The cyclic permutation `0 ↦ 2 ↦ 1 ↦ 0` of the three colors. -/
def cycle3 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)

/-- The word that applies `cycle3` to the color of `balancedBase` on the first half of each color
block and `cycle3⁻¹` on the second half. -/
def canonicalNeighborRaw (n : ℕ) (i : Fin (6 * n)) : Fin 3 :=
  if (balancedBlockEquiv n i).2.1 < n then
    cycle3 (balancedBlockEquiv n i).1
  else cycle3.symm (balancedBlockEquiv n i).1

lemma balancedBase_eq_block_color (n : ℕ) (i : Fin (6 * n)) :
    balancedBase n i = (balancedBlockEquiv n i).1 := by
  rfl

lemma cycle3_cases (a b : Fin 3) (hab : a ≠ b) :
    cycle3 a = b ∨ cycle3.symm a = b := by
  fin_cases a <;> fin_cases b <;>
    simp_all [cycle3, Equiv.swap_apply_def]

lemma cycle3_ne_symm (a : Fin 3) : cycle3 a ≠ cycle3.symm a := by
  fin_cases a <;> simp [cycle3, Equiv.swap_apply_def]

lemma canonicalNeighborFiber_card (n : ℕ) (b : Fin 3) :
    (Finset.univ.filter (fun i : Fin (6 * n) => canonicalNeighborRaw n i = b)).card = 2 * n := by
  classical
  let T := Finset.univ.filter (fun i : Fin (6 * n) => canonicalNeighborRaw n i = b)
  have hcard : (Finset.univ : Finset (Fin n ⊕ Fin n)).card = T.card := by
    apply Finset.card_bij (s := (Finset.univ : Finset (Fin n ⊕ Fin n))) (t := T)
      (fun j _ => match j with
        | Sum.inl j => (balancedBlockEquiv n).symm
            (cycle3.symm b, Fin.castLE (by omega : n ≤ 2 * n) j)
        | Sum.inr j => (balancedBlockEquiv n).symm
            (cycle3 b, ⟨n + j, by omega⟩))
    · intro j hj
      cases j with
      | inl j =>
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have hj' : (balancedBlockEquiv n ((balancedBlockEquiv n).symm
              (cycle3.symm b, Fin.castLE (by omega : n ≤ 2 * n) j))).2.1 < n := by
            simp only [(balancedBlockEquiv n).apply_symm_apply]
            simp
          simp only [canonicalNeighborRaw, (balancedBlockEquiv n).apply_symm_apply] at hj' ⊢
          simp only [hj', ite_true, cycle3.apply_symm_apply]
      | inr j =>
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have hj' : ¬ (balancedBlockEquiv n ((balancedBlockEquiv n).symm
              (cycle3 b, ⟨n + j, by omega⟩))).2.1 < n := by
            simp only [(balancedBlockEquiv n).apply_symm_apply]
            omega
          simp only [canonicalNeighborRaw, (balancedBlockEquiv n).apply_symm_apply] at hj' ⊢
          simp only [hj', ite_false, cycle3.symm_apply_apply]
    · intro u hu v hv h
      cases u with
      | inl j₁ =>
          cases v with
          | inl j₂ =>
              have heq := (balancedBlockEquiv n).symm.injective h
              have hs := congrArg Prod.snd heq
              have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hs)
              exact congrArg Sum.inl hj
          | inr j₂ =>
              have heq := (balancedBlockEquiv n).symm.injective h
              have hs := congrArg Prod.snd heq
              exfalso
              have hvv := congrArg Fin.val hs
              dsimp at hvv
              omega
      | inr j₁ =>
          cases v with
          | inl j₂ =>
              have heq := (balancedBlockEquiv n).symm.injective h
              have hs := congrArg Prod.snd heq
              exfalso
              have hvv := congrArg Fin.val hs
              dsimp at hvv
              omega
          | inr j₂ =>
              have heq := (balancedBlockEquiv n).symm.injective h
              have hs := congrArg Prod.snd heq
              have hj : j₁ = j₂ := Fin.ext (by
                have hvv := congrArg Fin.val hs
                dsimp at hvv
                omega)
              exact congrArg Sum.inr hj
    · intro i hi
      have hy := (Finset.mem_filter.mp hi).2
      by_cases hlt : (balancedBlockEquiv n i).2.1 < n
      · have hraw : cycle3 (balancedBlockEquiv n i).1 = b := by
          simpa [canonicalNeighborRaw, hlt] using hy
        have hcolor : (balancedBlockEquiv n i).1 = cycle3.symm b := by
          apply cycle3.injective
          rw [cycle3.apply_symm_apply]
          exact hraw
        refine ⟨Sum.inl ⟨(balancedBlockEquiv n i).2.1, hlt⟩, Finset.mem_univ _, ?_⟩
        apply (balancedBlockEquiv n).injective
        rw [(balancedBlockEquiv n).apply_symm_apply]
        apply Prod.ext hcolor.symm
        apply Fin.ext
        rfl
      · have hraw : cycle3.symm (balancedBlockEquiv n i).1 = b := by
          simpa [canonicalNeighborRaw, hlt] using hy
        have hcolor : (balancedBlockEquiv n i).1 = cycle3 b := by
          apply cycle3.symm.injective
          rw [cycle3.symm_apply_apply]
          exact hraw
        refine ⟨Sum.inr ⟨(balancedBlockEquiv n i).2.1 - n, by omega⟩, Finset.mem_univ _, ?_⟩
        apply (balancedBlockEquiv n).injective
        rw [(balancedBlockEquiv n).apply_symm_apply]
        apply Prod.ext hcolor.symm
        apply Fin.ext
        dsimp
        omega
  have hT : T.card = 2 * n := by
    calc
      T.card = (Finset.univ : Finset (Fin n ⊕ Fin n)).card := hcard.symm
      _ = 2 * n := by
        simp [Fintype.card_sum]
        omega
  simpa [T] using hT

lemma canonicalPairFirst_card (n : ℕ) (a b : Fin 3) (hab : cycle3 a = b) :
    (Finset.univ.filter (fun i : Fin (6 * n) =>
      balancedBase n i = a ∧ canonicalNeighborRaw n i = b)).card = n := by
  classical
  let T := Finset.univ.filter (fun i : Fin (6 * n) =>
    balancedBase n i = a ∧ canonicalNeighborRaw n i = b)
  have hcard : (Finset.univ : Finset (Fin n)).card = T.card := by
    apply Finset.card_bij (s := (Finset.univ : Finset (Fin n))) (t := T)
      (fun j _ => (balancedBlockEquiv n).symm
        (a, Fin.castLE (by omega : n ≤ 2 * n) j))
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [balancedBase_eq_block_color, (balancedBlockEquiv n).apply_symm_apply]
      · have hj' : (balancedBlockEquiv n ((balancedBlockEquiv n).symm
            (a, Fin.castLE (by omega : n ≤ 2 * n) j))).2.1 < n := by
          simp only [(balancedBlockEquiv n).apply_symm_apply]
          simp
        simp only [canonicalNeighborRaw, (balancedBlockEquiv n).apply_symm_apply] at hj' ⊢
        simp only [hj', ite_true, hab]
    · intro j₁ hj₁ j₂ hj₂ h
      have heq := (balancedBlockEquiv n).symm.injective h
      have hs := congrArg Prod.snd heq
      have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hs)
      cases hj
      rfl
    · intro i hi
      have hbase : (balancedBlockEquiv n i).1 = a := by
        rw [← balancedBase_eq_block_color]
        exact (Finset.mem_filter.mp hi).2.1
      have hraw := (Finset.mem_filter.mp hi).2.2
      by_cases hlt : (balancedBlockEquiv n i).2.1 < n
      · refine ⟨⟨(balancedBlockEquiv n i).2.1, hlt⟩, Finset.mem_univ _, ?_⟩
        apply (balancedBlockEquiv n).injective
        rw [(balancedBlockEquiv n).apply_symm_apply]
        apply Prod.ext hbase.symm
        apply Fin.ext
        rfl
      · have hraw' : cycle3.symm (balancedBlockEquiv n i).1 = b := by
          simpa [canonicalNeighborRaw, hlt] using hraw
        have hcontra : cycle3 a = cycle3.symm a := by
          rw [hbase] at hraw'
          exact hab.trans hraw'.symm
        exact False.elim ((cycle3_ne_symm a) hcontra)
  have hT : T.card = n := by
    calc
      T.card = (Finset.univ : Finset (Fin n)).card := hcard.symm
      _ = n := by simp
  simpa [T] using hT

lemma canonicalPairSecond_card (n : ℕ) (a b : Fin 3) (hab : cycle3.symm a = b) :
    (Finset.univ.filter (fun i : Fin (6 * n) =>
      balancedBase n i = a ∧ canonicalNeighborRaw n i = b)).card = n := by
  classical
  let T := Finset.univ.filter (fun i : Fin (6 * n) =>
    balancedBase n i = a ∧ canonicalNeighborRaw n i = b)
  have hcard : (Finset.univ : Finset (Fin n)).card = T.card := by
    apply Finset.card_bij (s := (Finset.univ : Finset (Fin n))) (t := T)
      (fun j _ => (balancedBlockEquiv n).symm (a, ⟨n + j, by omega⟩))
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [balancedBase_eq_block_color, (balancedBlockEquiv n).apply_symm_apply]
      · have hj' : ¬ (balancedBlockEquiv n ((balancedBlockEquiv n).symm
            (a, ⟨n + j, by omega⟩))).2.1 < n := by
          simp only [(balancedBlockEquiv n).apply_symm_apply]
          omega
        simp only [canonicalNeighborRaw, (balancedBlockEquiv n).apply_symm_apply] at hj' ⊢
        simp only [hj', ite_false, hab]
    · intro j₁ hj₁ j₂ hj₂ h
      have heq := (balancedBlockEquiv n).symm.injective h
      have hs := congrArg Prod.snd heq
      have hj : j₁ = j₂ := Fin.ext (by
        have hvv := congrArg Fin.val hs
        dsimp at hvv
        omega)
      cases hj
      rfl
    · intro i hi
      have hbase : (balancedBlockEquiv n i).1 = a := by
        rw [← balancedBase_eq_block_color]
        exact (Finset.mem_filter.mp hi).2.1
      have hraw := (Finset.mem_filter.mp hi).2.2
      by_cases hlt : (balancedBlockEquiv n i).2.1 < n
      · have hraw' : cycle3 (balancedBlockEquiv n i).1 = b := by
          simpa [canonicalNeighborRaw, hlt] using hraw
        have hcontra : cycle3 a = cycle3.symm a := by
          rw [hbase] at hraw'
          exact hraw'.trans hab.symm
        exact False.elim ((cycle3_ne_symm a) hcontra)
      · refine ⟨⟨(balancedBlockEquiv n i).2.1 - n, by omega⟩, Finset.mem_univ _, ?_⟩
        apply (balancedBlockEquiv n).injective
        rw [(balancedBlockEquiv n).apply_symm_apply]
        apply Prod.ext hbase.symm
        apply Fin.ext
        dsimp
        omega
  have hT : T.card = n := by
    calc
      T.card = (Finset.univ : Finset (Fin n)).card := hcard.symm
      _ = n := by simp
  simpa [T] using hT

/-- `canonicalNeighborRaw` as a vertex of `V_n`; it is a BKM neighbor of `balancedWord`
(`balancedWord_canonicalNeighbor_edge`). -/
def canonicalNeighbor (n : ℕ) (_hn : 1 ≤ n) : MultiSlice n :=
  ⟨canonicalNeighborRaw n, by
    intro b
    exact canonicalNeighborFiber_card n b⟩

lemma balancedWord_canonicalNeighbor_edge (n : ℕ) (hn : 1 ≤ n) :
    IsBKMEdge n (balancedWord n hn).1 (canonicalNeighbor n hn).1 := by
  intro a b hab
  by_cases hfirst : cycle3 a = b
  · change (Finset.univ.filter (fun i : Fin (6 * n) =>
      balancedBase n i = a ∧ canonicalNeighborRaw n i = b)).card = n
    exact canonicalPairFirst_card n a b hfirst
  · have hcases := cycle3_cases a b hab
    have hsecond : cycle3.symm a = b := hcases.resolve_left hfirst
    change (Finset.univ.filter (fun i : Fin (6 * n) =>
      balancedBase n i = a ∧ canonicalNeighborRaw n i = b)).card = n
    exact canonicalPairSecond_card n a b hsecond

lemma balancedWord_ne_canonicalNeighbor (n : ℕ) (hn : 1 ≤ n) :
    balancedWord n hn ≠ canonicalNeighbor n hn := by
  intro h
  have hedge := balancedWord_canonicalNeighbor_edge n hn
  rw [← h] at hedge
  exact (isBKMEdge_irrefl hn (balancedWord n hn).1) hedge

/-- The unique triangle containing the edge from `balancedWord` to `canonicalNeighbor`. -/
def canonicalTriangle (n : ℕ) (hn : 1 ≤ n) : Triangle n :=
  Classical.choose (exists_unique_triangle_of_isBKMEdge n hn
    (balancedWord n hn) (canonicalNeighbor n hn)
    (balancedWord_ne_canonicalNeighbor n hn)
    (balancedWord_canonicalNeighbor_edge n hn))

lemma canonicalTriangle_mem (n : ℕ) (hn : 1 ≤ n) :
    balancedWord n hn ∈ (canonicalTriangle n hn).1 ∧
      canonicalNeighbor n hn ∈ (canonicalTriangle n hn).1 := by
  unfold canonicalTriangle
  exact (Classical.choose_spec (exists_unique_triangle_of_isBKMEdge n hn
    (balancedWord n hn) (canonicalNeighbor n hn)
    (balancedWord_ne_canonicalNeighbor n hn)
    (balancedWord_canonicalNeighbor_edge n hn))).1

lemma triangle_card_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Fintype.card (Triangle n) := by
  rw [← Finset.card_univ]
  exact Finset.card_pos.mpr ⟨canonicalTriangle n hn, Finset.mem_univ _⟩

/-- The coordinates at which `x` has color `a`. -/
def coordinateFiber (n : ℕ) (x : MultiSlice n) (a : Fin 3) :=
  {i : Fin (6 * n) // x.1 i = a}

namespace coordinateFiber
instance instFintype {n : ℕ} {x : MultiSlice n} {a : Fin 3} :
    Fintype (coordinateFiber n x a) := by
  classical
  exact Subtype.fintype _
end coordinateFiber

lemma coordinateFiber_card (n : ℕ) (x : MultiSlice n) (a : Fin 3) :
    Fintype.card (coordinateFiber n x a) = 2 * n := by
  let S := Finset.univ.filter (fun i : Fin (6 * n) => x.1 i = a)
  have hcard : Fintype.card (coordinateFiber n x a) = S.card :=
    Fintype.card_ofFinset
      (p := {i : Fin (6 * n) | x.1 i = a}) S
      (by intro i; simp [S])
  calc
    Fintype.card (coordinateFiber n x a) = S.card := hcard
    _ = 2 * n := by simp [S, x.2 a]

/-- The coordinates `Fin (6n)` as the disjoint union of the color fibers of `x`. -/
def coordinateSigmaEquiv (n : ℕ) (x : MultiSlice n) :
    (Σ a : Fin 3, coordinateFiber n x a) ≃ Fin (6 * n) :=
  { toFun := fun q => q.2.1
    invFun := fun i => ⟨x.1 i, ⟨i, rfl⟩⟩
    left_inv := by
      rintro ⟨a, ⟨i, hi⟩⟩
      apply Sigma.ext hi
      cases hi
      rfl
    right_inv := by
      intro i
      rfl }

/-- A bijection between the color fibers of `x` and of `y`, fiber by fiber (all fibers have size
`2n`). -/
def coordinateTransport (n : ℕ) (x y : MultiSlice n) :
    (Σ a : Fin 3, coordinateFiber n x a) ≃
      (Σ a : Fin 3, coordinateFiber n y a) :=
  Equiv.sigmaCongrRight (fun a =>
    Fintype.equivOfCardEq
      ((coordinateFiber_card n x a).trans (coordinateFiber_card n y a).symm))

/-- The coordinates at which `x` has color `a` and `y` has color `b`. -/
def coordinatePairFiber (n : ℕ) (x y : MultiSlice n) (a b : Fin 3) :=
  {i : Fin (6 * n) // x.1 i = a ∧ y.1 i = b}

namespace coordinatePairFiber

instance instFintype {n : ℕ} {x y : MultiSlice n} {a b : Fin 3} :
    Fintype (coordinatePairFiber n x y a b) := by
  classical
  exact Subtype.fintype _

end coordinatePairFiber

lemma coordinatePairFiber_card (n : ℕ) (x y : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1) (a b : Fin 3) :
    Fintype.card (coordinatePairFiber n x y a b) = if a = b then 0 else n := by
  classical
  have hcard :
      Fintype.card (coordinatePairFiber n x y a b) =
        (Finset.univ.filter (fun i : Fin (6 * n) =>
          x.1 i = a ∧ y.1 i = b)).card := by
    exact Fintype.card_ofFinset
      (p := {i : Fin (6 * n) | x.1 i = a ∧ y.1 i = b})
      (Finset.univ.filter (fun i : Fin (6 * n) =>
        x.1 i = a ∧ y.1 i = b)) (by intro i; simp)
  by_cases hab : a = b
  · have hfilter :
        (Finset.univ.filter (fun i : Fin (6 * n) =>
          x.1 i = a ∧ y.1 i = b)) = ∅ := by
      ext i
      constructor
      · intro hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ((isBKMEdge_ne_coord hxy i)
          (hi.1.trans (hi.2.trans hab.symm).symm)).elim
      · intro hi
        simp at hi
    rw [hcard, hfilter, hab]
    simp
  · rw [hcard, ite_eq_right hab]
    exact hxy a b hab

/-- The coordinates `Fin (6n)` as the disjoint union of the color-pair fibers of `(x, y)`. -/
def coordinatePairSigmaEquiv (n : ℕ) (x y : MultiSlice n) :
    (Σ q : Fin 3 × Fin 3, coordinatePairFiber n x y q.1 q.2) ≃ Fin (6 * n) :=
  { toFun := fun q => q.2.1
    invFun := fun i => ⟨(x.1 i, y.1 i), ⟨i, rfl, rfl⟩⟩
    left_inv := by
      rintro ⟨⟨a, b⟩, ⟨i, hxi, hyi⟩⟩
      apply Sigma.ext
      · change (x.1 i, y.1 i) = (a, b)
        exact Prod.ext hxi hyi
      · cases hxi
        cases hyi
        rfl
    right_inv := by
      intro i
      rfl }

/-- For BKM edges `(x, y)` and `(x', y')`, a bijection between their color-pair fibers, fiber by
fiber (each has size `0` on the diagonal and `n` off it). -/
def coordinatePairTransport (n : ℕ)
    (x y x' y' : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1)
    (hxy' : IsBKMEdge n x'.1 y'.1) :
    (Σ q : Fin 3 × Fin 3, coordinatePairFiber n x y q.1 q.2) ≃
      (Σ q : Fin 3 × Fin 3, coordinatePairFiber n x' y' q.1 q.2) :=
  Equiv.sigmaCongrRight (fun q =>
    Fintype.equivOfCardEq
      ((coordinatePairFiber_card n x y hxy q.1 q.2).trans
        (coordinatePairFiber_card n x' y' hxy' q.1 q.2).symm))

/-- A coordinate permutation `τ` with `τ · x = y` (`coordAct_coordinatePerm`), built from
`coordinateTransport`. -/
def coordinatePerm (n : ℕ) (x y : MultiSlice n) : Equiv.Perm (Fin (6 * n)) :=
  (coordinateSigmaEquiv n x).symm.trans (coordinateTransport n x y) |>.trans
    (coordinateSigmaEquiv n y)

/-- For BKM edges `(x, y)` and `(x', y')`, a coordinate permutation carrying `x` to `x'` and `y` to
`y'` simultaneously, built from `coordinatePairTransport`. -/
def coordinatePairPerm (n : ℕ)
    (x y x' y' : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1)
    (hxy' : IsBKMEdge n x'.1 y'.1) : Equiv.Perm (Fin (6 * n)) :=
  (coordinatePairSigmaEquiv n x y).symm.trans
      (coordinatePairTransport n x y x' y' hxy hxy') |>.trans
    (coordinatePairSigmaEquiv n x' y')

lemma coordinatePerm_color (n : ℕ) (x y : MultiSlice n) (i : Fin (6 * n)) :
    x.1 ((coordinatePerm n x y).symm i) = y.1 i := by
  let Ey := coordinateSigmaEquiv n y
  let E := coordinateTransport n x y
  have hq := (E.symm (Ey.symm i)).2.2
  dsimp [coordinatePerm, coordinateSigmaEquiv] at hq ⊢
  exact hq

lemma coordinatePairPerm_left_color (n : ℕ)
    (x y x' y' : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1)
    (hxy' : IsBKMEdge n x'.1 y'.1)
    (i : Fin (6 * n)) :
    x.1 ((coordinatePairPerm n x y x' y' hxy hxy').symm i) = x'.1 i := by
  let E := coordinatePairTransport n x y x' y' hxy hxy'
  let Ey := coordinatePairSigmaEquiv n x' y'
  have hq := (E.symm (Ey.symm i)).2.2
  dsimp [coordinatePairPerm, coordinatePairSigmaEquiv] at hq ⊢
  exact hq.1

lemma coordinatePairPerm_right_color (n : ℕ)
    (x y x' y' : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1)
    (hxy' : IsBKMEdge n x'.1 y'.1)
    (i : Fin (6 * n)) :
    y.1 ((coordinatePairPerm n x y x' y' hxy hxy').symm i) = y'.1 i := by
  let E := coordinatePairTransport n x y x' y' hxy hxy'
  let Ey := coordinatePairSigmaEquiv n x' y'
  have hq := (E.symm (Ey.symm i)).2.2
  dsimp [coordinatePairPerm, coordinatePairSigmaEquiv] at hq ⊢
  exact hq.2

/-- The permutation `swap s₁ t₁` followed by the swap of the image of `s₂` with `t₂`. When
`s₁ ≠ s₂` and `t₁ ≠ t₂` it sends `s₁ ↦ t₁` and `s₂ ↦ t₂`, and it fixes every point other than
these four. -/
def fixTwoRaw {α : Type} [DecidableEq α]
    (s₁ s₂ t₁ t₂ : α) : Equiv.Perm α :=
  (Equiv.swap s₁ t₁).trans
    (Equiv.swap ((Equiv.swap s₁ t₁) s₂) t₂)

lemma fixTwoRaw_first {α : Type} [DecidableEq α]
    (s₁ s₂ t₁ t₂ : α) (hs : s₁ ≠ s₂) (ht : t₁ ≠ t₂) :
    fixTwoRaw s₁ s₂ t₁ t₂ s₁ = t₁ := by
  have hanchor : (Equiv.swap s₁ t₁) s₂ ≠ t₁ := by
    intro h
    have heq : s₂ = s₁ := (Equiv.swap s₁ t₁).injective
      (h.trans (Equiv.swap_apply_left s₁ t₁).symm)
    exact hs.symm heq
  rw [fixTwoRaw, Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hanchor.symm ht

lemma fixTwoRaw_second {α : Type} [DecidableEq α]
    (s₁ s₂ t₁ t₂ : α) :
    fixTwoRaw s₁ s₂ t₁ t₂ s₂ = t₂ := by
  rw [fixTwoRaw, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

lemma fixTwoRaw_fixed {α : Type} [DecidableEq α]
    (s₁ s₂ t₁ t₂ x : α)
    (hxs₁ : x ≠ s₁) (hxt₁ : x ≠ t₁)
    (hxs₂ : x ≠ s₂) (hxt₂ : x ≠ t₂) :
    fixTwoRaw s₁ s₂ t₁ t₂ x = x := by
  have hfx : (Equiv.swap s₁ t₁) x = x :=
    Equiv.swap_apply_of_ne_of_ne hxs₁ hxt₁
  have hanchor : (Equiv.swap s₁ t₁) s₂ ≠ x := by
    intro h
    have heq : s₂ = x := (Equiv.swap s₁ t₁).injective
      (h.trans hfx.symm)
    exact hxs₂.symm heq
  rw [fixTwoRaw, Equiv.trans_apply, hfx]
  exact Equiv.swap_apply_of_ne_of_ne hanchor.symm hxt₂

lemma swap_preserves_color {α : Type} [DecidableEq α]
    (v : α → Fin 3) (a b : α) (hab : v a = v b) (i : α) :
    v ((Equiv.swap a b) i) = v i := by
  by_cases hia : i = a
  · subst i
    simpa using hab.symm
  · by_cases hib : i = b
    · subst i
      simpa using hab
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]

lemma fixTwoRaw_color {α : Type} [DecidableEq α]
    (v : α → Fin 3) (s₁ s₂ t₁ t₂ : α)
    (h₁ : v s₁ = v t₁) (h₂ : v s₂ = v t₂) (i : α) :
    v (fixTwoRaw s₁ s₂ t₁ t₂ i) = v i := by
  rw [fixTwoRaw, Equiv.trans_apply]
  have hfirst : v ((Equiv.swap s₁ t₁) s₂) = v s₂ :=
    swap_preserves_color v s₁ t₁ h₁ s₂
  calc
    v ((Equiv.swap ((Equiv.swap s₁ t₁) s₂) t₂)
        ((Equiv.swap s₁ t₁) i)) =
        v ((Equiv.swap s₁ t₁) i) :=
      swap_preserves_color v ((Equiv.swap s₁ t₁) s₂) t₂
        (hfirst.trans h₂) _
    _ = v i := swap_preserves_color v s₁ t₁ h₁ i

lemma coordAct_postcomp_color
    {α : Type} [DecidableEq α] {β : Type}
    (u v : α → β) (τ₀ ρ : Equiv.Perm α)
    (hbase : ∀ q, u (τ₀.symm q) = v q)
    (hρ : ∀ q, v (ρ.symm q) = v q) :
    ∀ q, u ((τ₀.trans ρ).symm q) = v q := by
  intro q
  rw [Equiv.symm_trans_apply]
  rw [hbase]
  exact hρ q

/-- A coordinate permutation carrying `u` to `v` and `s_k ↦ t_k` for `k = 0, 1, 2, 3`: start from
`coordinatePerm n u v` and correct it with two color-preserving `fixTwoRaw` steps (see
`markedCoordinatePerm_spec` for the hypotheses). -/
def markedCoordinatePerm (n : ℕ)
    (u v : MultiSlice n)
    (s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : Fin (6 * n)) : Equiv.Perm (Fin (6 * n)) :=
  let τ₀ := coordinatePerm n u v
  let ρ₁ := fixTwoRaw (τ₀ s₀) (τ₀ s₂) t₀ t₂
  let τ₁ := τ₀.trans ρ₁
  let ρ₂ := fixTwoRaw (τ₁ s₁) (τ₁ s₃) t₁ t₃
  τ₁.trans ρ₂

lemma markedCoordinatePerm_spec (n : ℕ)
    (u v : MultiSlice n)
    (s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : Fin (6 * n))
    (hs₀₁ : s₀ ≠ s₁) (hs₀₂ : s₀ ≠ s₂) (hs₀₃ : s₀ ≠ s₃)
    (hs₁₂ : s₁ ≠ s₂) (hs₁₃ : s₁ ≠ s₃) (hs₂₃ : s₂ ≠ s₃)
    (ht₀₁ : t₀ ≠ t₁) (ht₀₂ : t₀ ≠ t₂) (ht₀₃ : t₀ ≠ t₃)
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (h₀ : u.1 s₀ = v.1 t₀) (h₁ : u.1 s₁ = v.1 t₁)
    (h₂ : u.1 s₂ = v.1 t₂) (h₃ : u.1 s₃ = v.1 t₃) :
    coordAct n (markedCoordinatePerm n u v s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃) u = v ∧
      (markedCoordinatePerm n u v s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃) s₀ = t₀ ∧
      (markedCoordinatePerm n u v s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃) s₁ = t₁ ∧
      (markedCoordinatePerm n u v s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃) s₂ = t₂ ∧
      (markedCoordinatePerm n u v s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃) s₃ = t₃ := by
  let τ₀ := coordinatePerm n u v
  let ρ₁ := fixTwoRaw (τ₀ s₀) (τ₀ s₂) t₀ t₂
  let τ₁ := τ₀.trans ρ₁
  let ρ₂ := fixTwoRaw (τ₁ s₁) (τ₁ s₃) t₁ t₃
  let τ := τ₁.trans ρ₂
  have hbase : ∀ q, u.1 (τ₀.symm q) = v.1 q :=
    coordinatePerm_color n u v
  have hτ₀ (s : Fin (6 * n)) : v.1 (τ₀ s) = u.1 s := by
    have h := hbase (τ₀ s)
    simpa using h.symm
  have hρ₁ : ∀ q, v.1 (ρ₁ q) = v.1 q := by
    intro q
    exact fixTwoRaw_color v.1 (τ₀ s₀) (τ₀ s₂) t₀ t₂
      ((hτ₀ s₀).trans h₀) ((hτ₀ s₂).trans h₂) q
  have hτ₁ (s : Fin (6 * n)) : v.1 (τ₁ s) = u.1 s := by
    change v.1 (ρ₁ (τ₀ s)) = u.1 s
    exact (hρ₁ (τ₀ s)).trans (hτ₀ s)
  have hτ₁s₀ : τ₁ s₀ = t₀ := by
    change ρ₁ (τ₀ s₀) = t₀
    exact fixTwoRaw_first _ _ _ _ (τ₀.injective.ne hs₀₂) ht₀₂
  have hτ₁s₂ : τ₁ s₂ = t₂ := by
    change ρ₁ (τ₀ s₂) = t₂
    exact fixTwoRaw_second _ _ _ _
  have hρ₂ : ∀ q, v.1 (ρ₂ q) = v.1 q := by
    intro q
    exact fixTwoRaw_color v.1 (τ₁ s₁) (τ₁ s₃) t₁ t₃
      ((hτ₁ s₁).trans h₁) ((hτ₁ s₃).trans h₃) q
  have hρ₂s₀ : ρ₂ (τ₁ s₀) = τ₁ s₀ := by
    apply fixTwoRaw_fixed
    · exact τ₁.injective.ne hs₀₁
    · intro h
      rw [hτ₁s₀] at h
      exact ht₀₁ h
    · exact τ₁.injective.ne hs₀₃
    · intro h
      rw [hτ₁s₀] at h
      exact ht₀₃ h
  have hρ₂s₂ : ρ₂ (τ₁ s₂) = τ₁ s₂ := by
    apply fixTwoRaw_fixed
    · exact τ₁.injective.ne hs₁₂.symm
    · intro h
      rw [hτ₁s₂] at h
      exact ht₁₂ h.symm
    · exact τ₁.injective.ne hs₂₃
    · intro h
      rw [hτ₁s₂] at h
      exact ht₂₃ h
  have hτs₀ : τ s₀ = t₀ := by
    change ρ₂ (τ₁ s₀) = t₀
    rw [hρ₂s₀, hτ₁s₀]
  have hτs₂ : τ s₂ = t₂ := by
    change ρ₂ (τ₁ s₂) = t₂
    rw [hρ₂s₂, hτ₁s₂]
  have hτs₁ : τ s₁ = t₁ := by
    change ρ₂ (τ₁ s₁) = t₁
    exact fixTwoRaw_first _ _ _ _ (τ₁.injective.ne hs₁₃) ht₁₃
  have hτs₃ : τ s₃ = t₃ := by
    change ρ₂ (τ₁ s₃) = t₃
    exact fixTwoRaw_second _ _ _ _
  have hρ₁symm : ∀ q, v.1 (ρ₁.symm q) = v.1 q := by
    intro q
    have h := hρ₁ (ρ₁.symm q)
    simpa using h.symm
  have hρ₂symm : ∀ q, v.1 (ρ₂.symm q) = v.1 q := by
    intro q
    have h := hρ₂ (ρ₂.symm q)
    simpa using h.symm
  have hact : ∀ q, u.1 (τ.symm q) = v.1 q := by
    exact coordAct_postcomp_color u.1 v.1 τ₁ ρ₂
      (coordAct_postcomp_color u.1 v.1 τ₀ ρ₁ hbase hρ₁symm)
      hρ₂symm
  refine ⟨?_, hτs₀, hτs₁, hτs₂, hτs₃⟩
  apply Subtype.ext
  funext q
  exact hact q

lemma fixedTwoCoordinatePerm (n : ℕ)
    (x y : MultiSlice n) (i j : Fin (6 * n)) (hij : i ≠ j)
    (hxi : x.1 i = y.1 i) (hxj : x.1 j = y.1 j) :
    ∃ τ : Equiv.Perm (Fin (6 * n)),
      coordAct n τ x = y ∧ τ i = i ∧ τ j = j := by
  let τ₀ := coordinatePerm n x y
  let ρ := fixTwoRaw (τ₀ i) (τ₀ j) i j
  let τ := τ₀.trans ρ
  have hbase : ∀ q, x.1 (τ₀.symm q) = y.1 q :=
    coordinatePerm_color n x y
  have hτ₀ (s : Fin (6 * n)) : y.1 (τ₀ s) = x.1 s := by
    have hq := hbase (τ₀ s)
    simpa using hq.symm
  have hρ : ∀ q, y.1 (ρ q) = y.1 q := by
    intro q
    exact fixTwoRaw_color y.1 (τ₀ i) (τ₀ j) i j
      ((hτ₀ i).trans hxi) ((hτ₀ j).trans hxj) q
  have hρsymm : ∀ q, y.1 (ρ.symm q) = y.1 q := by
    intro q
    have hq := hρ (ρ.symm q)
    simpa using hq.symm
  have hact : ∀ q, x.1 (τ.symm q) = y.1 q := by
    exact coordAct_postcomp_color x.1 y.1 τ₀ ρ hbase hρsymm
  have hτi : τ i = i := by
    change ρ (τ₀ i) = i
    exact fixTwoRaw_first _ _ _ _ (τ₀.injective.ne hij) hij
  have hτj : τ j = j := by
    change ρ (τ₀ j) = j
    exact fixTwoRaw_second _ _ _ _
  refine ⟨τ, ?_, hτi, hτj⟩
  apply Subtype.ext
  funext q
  exact hact q

lemma equiv_swap_apply {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b x : α) :
    e ((Equiv.swap a b) x) = (Equiv.swap (e a) (e b)) (e x) := by
  by_cases hxa : x = a
  · subst x
    simp [Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · subst x
      simp [Equiv.swap_apply_right]
    · have hxea : e x ≠ e a := by
        intro h
        apply hxa
        exact e.injective h
      have hxeb : e x ≠ e b := by
        intro h
        apply hxb
        exact e.injective h
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
        Equiv.swap_apply_of_ne_of_ne hxea hxeb]

lemma append_swap_left {α : Type} [DecidableEq α]
    {L m : ℕ} (f : Fin L → α) (w : Fin m → α)
    (r s q : Fin L) (hS : L ≤ L + m) :
    Fin.append f w
        ((Equiv.swap (Fin.castLE hS r) (Fin.castLE hS s))
          (Fin.castLE hS q)) =
      f ((Equiv.swap r s) q) := by
  by_cases hqr : q = r
  · subst q
    rw [Equiv.swap_apply_left, Fin.append_left', Equiv.swap_apply_left]
  · by_cases hqs : q = s
    · subst q
      rw [Equiv.swap_apply_right, Fin.append_left', Equiv.swap_apply_right]
    · have hqr' : Fin.castLE hS q ≠ Fin.castLE hS r := by
        intro h
        exact hqr ((Fin.castLE_injective hS) h)
      have hqs' : Fin.castLE hS q ≠ Fin.castLE hS s := by
        intro h
        exact hqs ((Fin.castLE_injective hS) h)
      rw [Equiv.swap_apply_of_ne_of_ne hqr' hqs', Fin.append_left',
        Equiv.swap_apply_of_ne_of_ne hqr hqs]

lemma append_swap_right {α : Type} [DecidableEq α]
    {L m : ℕ} (f : Fin L → α) (w : Fin m → α)
    (r s : Fin L) (z : Fin m) (hS : L ≤ L + m) :
    Fin.append f w
        ((Equiv.swap (Fin.castLE hS r) (Fin.castLE hS s))
          (Fin.natAdd L z)) =
      w z := by
  have hzr : Fin.natAdd L z ≠ Fin.castLE hS r := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [Fin.natAdd, Fin.castLE] at hv
    omega
  have hzs : Fin.natAdd L z ≠ Fin.castLE hS s := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [Fin.natAdd, Fin.castLE] at hv
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hzr hzs, Fin.append_right]

lemma kernelPadRaw_coordAct (n : ℕ) (hn : 2 ≤ n)
    (x y : MultiSlice 2) (w : Fin (6 * (n - 2)) → Fin 3)
    (hw : ∀ c : Fin 3,
      (Finset.univ.filter (fun i => w i = c)).card = 2 * (n - 2))
    (r s : Fin (6 * 2))
    (hxy : coordAct 2 (Equiv.swap r s) x = y) :
    coordAct n
        (Equiv.swap
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) r)
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) s))
        (kernelPadWord n hn x w hw) =
      kernelPadWord n hn y w hw := by
  let L := 6 * 2
  let m := 6 * (n - 2)
  let hN : L ≤ 6 * n := by dsimp [L]; omega
  let hS : L ≤ L + m := by dsimp [L, m]; omega
  let hcast : 6 * n = L + m := by dsimp [L, m]; omega
  let rN : Fin (6 * n) := Fin.castLE hN r
  let sN : Fin (6 * n) := Fin.castLE hN s
  let e : Fin (6 * n) ≃ Fin (L + m) := finCongr hcast
  let rS : Fin (L + m) := Fin.castLE hS r
  let sS : Fin (L + m) := Fin.castLE hS s
  have er : e rN = rS := by
    apply Fin.ext
    rfl
  have es : e sN = sS := by
    apply Fin.ext
    rfl
  have hxy' (q : Fin (6 * 2)) :
      x.1 ((Equiv.swap r s) q) = y.1 q := by
    have h := congrArg (fun z : MultiSlice 2 => z.1 q) hxy
    simpa [coordAct] using h
  apply Subtype.ext
  funext i
  change Fin.append x.1 w (e ((Equiv.swap rN sN) i)) =
    Fin.append y.1 w (e i)
  rw [equiv_swap_apply e rN sN i, er, es]
  refine Fin.addCases ?_ ?_ (e i)
  · intro q
    have hleft :
        (Fin.castAdd m q : Fin (L + m)) = Fin.castLE hS q := by
      apply Fin.ext
      rfl
    rw [hleft, append_swap_left, Fin.append_left']
    exact hxy' q
  · intro z
    rw [append_swap_right, Fin.append_right]

lemma kernelPadRaw_left (n : ℕ) (hn : 2 ≤ n) (x : MultiSlice 2)
    (w : Fin (6 * (n - 2)) → Fin 3) (i : Fin (6 * 2)) :
    kernelPadRaw n hn x w (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) i) = x.1 i := by
  unfold kernelPadRaw
  let hN : 6 * 2 ≤ 6 * n := by omega
  let hS : 6 * 2 ≤ 6 * 2 + 6 * (n - 2) := by omega
  change Fin.append x.1 w
      (Fin.cast (by omega : 6 * n = 6 * 2 + 6 * (n - 2))
        (Fin.castLE hN i)) = x.1 i
  have hidx :
      Fin.cast (by omega : 6 * n = 6 * 2 + 6 * (n - 2))
          (Fin.castLE hN i) =
        (Fin.castLE hS i : Fin (6 * 2 + 6 * (n - 2))) := by
    apply Fin.ext
    rfl
  rw [hidx, Fin.append_left']

lemma kernelPaddedP_coordAct_swap01 (n : ℕ) (hn : 2 ≤ n) :
    coordAct n
        (Equiv.swap
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (0 : Fin (6 * 2)))
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (1 : Fin (6 * 2))))
        (kernelPaddedP n hn) = kernelPaddedQ n hn := by
  have hxy : coordAct 2 (Equiv.swap (0 : Fin (6 * 2)) 1) kernelTradeP =
      kernelTradeQ := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have h := kernelPadRaw_coordAct n hn kernelTradeP kernelTradeQ
    (kernelFillerW (n - 2))
    (by intro c; exact kernelFillerW_colorCount (n - 2) c)
    (0 : Fin (6 * 2)) 1 hxy
  simpa [kernelPaddedP, kernelPaddedQ] using h

lemma kernelPaddedP_coordAct_swap23 (n : ℕ) (hn : 2 ≤ n) :
    coordAct n
        (Equiv.swap
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2)))
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))))
        (kernelPaddedP n hn) = kernelPaddedR n hn := by
  have hxy : coordAct 2 (Equiv.swap (2 : Fin (6 * 2)) 3) kernelTradeP =
      kernelTradeR := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have h := kernelPadRaw_coordAct n hn kernelTradeP kernelTradeR
    (kernelFillerW (n - 2))
    (by intro c; exact kernelFillerW_colorCount (n - 2) c)
    (2 : Fin (6 * 2)) 3 hxy
  simpa [kernelPaddedP, kernelPaddedR] using h

lemma kernelPaddedQ_coordAct_swap23 (n : ℕ) (hn : 2 ≤ n) :
    coordAct n
        (Equiv.swap
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2)))
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))))
        (kernelPaddedQ n hn) = kernelPaddedS n hn := by
  have hxy : coordAct 2 (Equiv.swap (2 : Fin (6 * 2)) 3) kernelTradeQ =
      kernelTradeS := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have h := kernelPadRaw_coordAct n hn kernelTradeQ kernelTradeS
    (kernelFillerW (n - 2))
    (by intro c; exact kernelFillerW_colorCount (n - 2) c)
    (2 : Fin (6 * 2)) 3 hxy
  simpa [kernelPaddedQ, kernelPaddedS] using h

lemma kernelPaddedDifferentP_coordAct_swap01 (n : ℕ) (hn : 2 ≤ n) :
    coordAct n
        (Equiv.swap
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (0 : Fin (6 * 2)))
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (1 : Fin (6 * 2))))
        (kernelPaddedDifferentP n hn) = kernelPaddedDifferentQ n hn := by
  have hxy : coordAct 2 (Equiv.swap (0 : Fin (6 * 2)) 1) kernelTradeDifferentP =
      kernelTradeDifferentQ := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have h := kernelPadRaw_coordAct n hn kernelTradeDifferentP kernelTradeDifferentQ
    (kernelFillerW (n - 2))
    (by intro c; exact kernelFillerW_colorCount (n - 2) c)
    (0 : Fin (6 * 2)) 1 hxy
  simpa [kernelPaddedDifferentP, kernelPaddedDifferentQ] using h

lemma kernelPaddedDifferentP_coordAct_swap23 (n : ℕ) (hn : 2 ≤ n) :
    coordAct n
        (Equiv.swap
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2)))
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))))
        (kernelPaddedDifferentP n hn) = kernelPaddedDifferentR n hn := by
  have hxy : coordAct 2 (Equiv.swap (2 : Fin (6 * 2)) 3) kernelTradeDifferentP =
      kernelTradeDifferentR := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have h := kernelPadRaw_coordAct n hn kernelTradeDifferentP kernelTradeDifferentR
    (kernelFillerW (n - 2))
    (by intro c; exact kernelFillerW_colorCount (n - 2) c)
    (2 : Fin (6 * 2)) 3 hxy
  simpa [kernelPaddedDifferentP, kernelPaddedDifferentR] using h

lemma kernelPaddedDifferentQ_coordAct_swap23 (n : ℕ) (hn : 2 ≤ n) :
    coordAct n
        (Equiv.swap
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2)))
          (Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))))
        (kernelPaddedDifferentQ n hn) = kernelPaddedDifferentS n hn := by
  have hxy : coordAct 2 (Equiv.swap (2 : Fin (6 * 2)) 3) kernelTradeDifferentQ =
      kernelTradeDifferentS := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  have h := kernelPadRaw_coordAct n hn kernelTradeDifferentQ kernelTradeDifferentS
    (kernelFillerW (n - 2))
    (by intro c; exact kernelFillerW_colorCount (n - 2) c)
    (2 : Fin (6 * 2)) 3 hxy
  simpa [kernelPaddedDifferentQ, kernelPaddedDifferentS] using h

lemma card_pair_filter_eq_symm (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (x y : Fin (6 * n) → Fin 3) (a b : Fin 3) :
    (Finset.univ.filter (fun i => x (τ.symm i) = a ∧ y (τ.symm i) = b)).card =
      (Finset.univ.filter (fun i => x i = a ∧ y i = b)).card := by
  classical
  have himg :
      (Finset.univ.filter (fun i => x (τ.symm i) = a ∧ y (τ.symm i) = b)) =
        Finset.image τ (Finset.univ.filter (fun j => x j = a ∧ y j = b)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨τ.symm i, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  rw [himg, Finset.card_image_of_injective _ τ.injective]

lemma card_pair_filter_coordAct (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (x y : MultiSlice n) (a b : Fin 3) :
    (Finset.univ.filter
      (fun i => (coordAct n τ x).1 i = a ∧ (coordAct n τ y).1 i = b)).card =
      (Finset.univ.filter (fun i => x.1 i = a ∧ y.1 i = b)).card := by
  change (Finset.univ.filter
      (fun i => x.1 (τ.symm i) = a ∧ y.1 (τ.symm i) = b)).card =
      (Finset.univ.filter (fun i => x.1 i = a ∧ y.1 i = b)).card
  exact card_pair_filter_eq_symm n τ x.1 y.1 a b

lemma isBKMEdge_coordAct_iff (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (x y : MultiSlice n) :
    IsBKMEdge n (coordAct n τ x).1 (coordAct n τ y).1 ↔ IsBKMEdge n x.1 y.1 := by
  constructor <;> intro h a b hab
  · rw [← card_pair_filter_coordAct n τ x y a b]
    exact h a b hab
  · rw [card_pair_filter_coordAct n τ x y a b]
    exact h a b hab

/-- The coordinate action `coordAct n τ` as a bijection of `V_n`. -/
def coordActEquiv (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) :
    MultiSlice n ≃ MultiSlice n :=
  { toFun := coordAct n τ
    invFun := coordAct n τ.symm
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      simp [coordAct]
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      simp [coordAct] }

/-- The image `τ · C` of a triangle under the coordinate permutation `τ`. -/
def triangleMap (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) (C : Triangle n) : Triangle n := by
  refine ⟨C.1.image (coordActEquiv n τ), ?_⟩
  constructor
  · rw [Finset.card_image_of_injective _ (coordActEquiv n τ).injective]
    exact C.2.1
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := by
      intro huv
      subst v
      exact hxy rfl
    change IsBKMEdge n (coordAct n τ u).1 (coordAct n τ v).1
    exact (isBKMEdge_coordAct_iff n τ u v).2 (C.2.2 u hu v hv huv)

lemma triangleMap_left_inverse (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) (C : Triangle n) :
    Finset.image (coordActEquiv n τ.symm)
      (Finset.image (coordActEquiv n τ) C.1) = C.1 := by
  rw [Finset.image_image]
  have hcomp :
      (⇑(coordActEquiv n τ.symm) ∘ ⇑(coordActEquiv n τ)) = id := by
    funext u
    change coordAct n τ.symm (coordAct n τ u) = u
    apply Subtype.ext
    funext i
    dsimp [coordAct]
    simp
  rw [hcomp]
  simp

/-- `triangleMap n τ` as a bijection of the triangles, with inverse `triangleMap n τ⁻¹`. -/
def triangleEquiv (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) : Triangle n ≃ Triangle n :=
  { toFun := triangleMap n τ
    invFun := triangleMap n τ.symm
    left_inv := by
      intro C
      apply Subtype.ext
      exact triangleMap_left_inverse n τ C
    right_inv := by
      intro C
      apply Subtype.ext
      exact triangleMap_left_inverse n τ.symm C }

/-! Coordinate permutations are transitive on ordered BKM edges, hence on triangles. -/

lemma coordAct_coordinatePairPerm_left (n : ℕ)
    (x y x' y' : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1)
    (hxy' : IsBKMEdge n x'.1 y'.1) :
    coordAct n (coordinatePairPerm n x y x' y' hxy hxy') x = x' := by
  apply Subtype.ext
  funext i
  change x.1 ((coordinatePairPerm n x y x' y' hxy hxy').symm i) = x'.1 i
  exact coordinatePairPerm_left_color n x y x' y' hxy hxy' i

lemma coordAct_coordinatePairPerm_right (n : ℕ)
    (x y x' y' : MultiSlice n)
    (hxy : IsBKMEdge n x.1 y.1)
    (hxy' : IsBKMEdge n x'.1 y'.1) :
    coordAct n (coordinatePairPerm n x y x' y' hxy hxy') y = y' := by
  apply Subtype.ext
  funext i
  change y.1 ((coordinatePairPerm n x y x' y' hxy hxy').symm i) = y'.1 i
  exact coordinatePairPerm_right_color n x y x' y' hxy hxy' i

lemma triangleMap_transitive (n : ℕ) (hn : 2 ≤ n)
    (C D : Triangle n) :
    ∃ τ : Equiv.Perm (Fin (6 * n)), triangleMap n τ C = D := by
  have hCpos : 0 < C.1.card := by
    rw [C.2.1]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hCpos
  have hCerasecard : (C.1.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hx, C.2.1]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp
    (show 0 < (C.1.erase x).card by omega)
  have hxy : x ≠ y := by
    intro h
    subst y
    simp at hy
  have hyC : y ∈ C.1 := Finset.mem_of_mem_erase hy
  have hxe : IsBKMEdge n x.1 y.1 := C.2.2 x hx y hyC hxy
  have hDpos : 0 < D.1.card := by
    rw [D.2.1]
    omega
  obtain ⟨x', hx'⟩ := Finset.card_pos.mp hDpos
  have hDerasecard : (D.1.erase x').card = 2 := by
    rw [Finset.card_erase_of_mem hx', D.2.1]
  obtain ⟨y', hy'⟩ := Finset.card_pos.mp
    (show 0 < (D.1.erase x').card by omega)
  have hx'y' : x' ≠ y' := by
    intro h
    subst y'
    simp at hy'
  have hy'D : y' ∈ D.1 := Finset.mem_of_mem_erase hy'
  have hx'ye : IsBKMEdge n x'.1 y'.1 := D.2.2 x' hx' y' hy'D hx'y'
  let τ := coordinatePairPerm n x y x' y' hxe hx'ye
  have hτx : coordAct n τ x = x' := by
    exact coordAct_coordinatePairPerm_left n x y x' y' hxe hx'ye
  have hτy : coordAct n τ y = y' := by
    exact coordAct_coordinatePairPerm_right n x y x' y' hxe hx'ye
  have hxm : x' ∈ (triangleMap n τ C).1 := by
    unfold triangleMap
    exact Finset.mem_image.mpr ⟨x, hx, hτx⟩
  have hym : y' ∈ (triangleMap n τ C).1 := by
    unfold triangleMap
    exact Finset.mem_image.mpr ⟨y, hyC, hτy⟩
  obtain ⟨E, _hE, hEuniq⟩ :=
    exists_unique_triangle_of_isBKMEdge n (by omega) x' y' hx'y' hx'ye
  have hmapE : triangleMap n τ C = E := hEuniq (triangleMap n τ C) ⟨hxm, hym⟩
  have hDE : D = E := hEuniq D ⟨hx', hy'D⟩
  exact ⟨τ, hmapE.trans hDE.symm⟩

lemma triangleMap_one (n : ℕ) (C : Triangle n) :
    triangleMap n (1 : Equiv.Perm (Fin (6 * n))) C = C := by
  apply Subtype.ext
  change Finset.image
      (coordActEquiv n (1 : Equiv.Perm (Fin (6 * n)))) C.1 = C.1
  have hfun :
      (coordActEquiv n (1 : Equiv.Perm (Fin (6 * n))) :
        MultiSlice n → MultiSlice n) = id := by
    funext x
    apply Subtype.ext
    change (fun i => x.1 ((1 : Equiv.Perm (Fin (6 * n))).symm i)) = x.1
    funext i
    change x.1 i = x.1 i
    rfl
  rw [hfun]
  simp

lemma triangleMap_mul (n : ℕ)
    (g h : Equiv.Perm (Fin (6 * n))) (C : Triangle n) :
    triangleMap n (g * h) C = triangleMap n g (triangleMap n h C) := by
  apply Subtype.ext
  change Finset.image (coordActEquiv n (g * h)) C.1 =
    Finset.image (coordActEquiv n g)
      (Finset.image (coordActEquiv n h) C.1)
  rw [Finset.image_image]
  have hfun :
      (coordActEquiv n (g * h) : MultiSlice n → MultiSlice n) =
        (coordActEquiv n g) ∘ (coordActEquiv n h) := by
    funext x
    apply Subtype.ext
    funext i
    change x.1 ((g * h).symm i) = x.1 (h.symm (g.symm i))
    rw [Equiv.Perm.mul_def]
    rfl
  rw [hfun]

/-- The action of coordinate permutations on triangles by `triangleMap`. -/
instance instMulActionTriangle (n : ℕ) :
    MulAction (Equiv.Perm (Fin (6 * n))) (Triangle n) where
  smul g C := triangleMap n g C
  one_smul C := triangleMap_one n C
  mul_smul g h C := triangleMap_mul n g h C

lemma triangleMap_isPretransitive (n : ℕ) (hn : 2 ≤ n) :
    MulAction.IsPretransitive (Equiv.Perm (Fin (6 * n))) (Triangle n) where
  exists_smul_eq C D := by
    obtain ⟨g, hg⟩ := triangleMap_transitive n hn C D
    exact ⟨g, hg⟩

/-- For `n ≥ 2`, averaging `f (τ · C)` over all coordinate permutations `τ` gives the uniform
average of `f` over triangles, since the coordinate action on triangles is transitive. It is
used after the local triangle trades are transported to arbitrary coordinate positions. -/

lemma avg_triangleMap_eq_avg (n : ℕ) (hn : 2 ≤ n) (C : Triangle n)
    (f : Triangle n → ℝ) :
    Probability.avg (fun τ : Equiv.Perm (Fin (6 * n)) => f (triangleMap n τ C)) =
      Probability.avg f := by
  let := instMulActionTriangle n
  let := triangleMap_isPretransitive n hn
  let : Fintype (MulAction.orbit (Equiv.Perm (Fin (6 * n))) C) :=
    Fintype.ofFinite _
  let : Fintype
      (MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C) := Fintype.ofFinite _
  let : Nonempty (MulAction.orbit (Equiv.Perm (Fin (6 * n))) C) :=
    ⟨⟨C, by simp⟩⟩
  let : Nonempty
      (MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C) := ⟨1⟩
  change Probability.avg (fun τ : Equiv.Perm (Fin (6 * n)) => f (τ • C)) =
    Probability.avg f
  let e :=
    MulAction.orbitProdStabilizerEquivGroup
      (Equiv.Perm (Fin (6 * n))) C
  have he (q :
      MulAction.orbit (Equiv.Perm (Fin (6 * n))) C ×
        MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C) :
      e q • C = q.1 := by
    let p :
        (Equiv.Perm (Fin (6 * n)) ⧸
            MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C) ×
          MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C :=
      (MulAction.orbitEquivQuotientStabilizer
        (Equiv.Perm (Fin (6 * n))) C q.1, q.2)
    have hp :
        (Subgroup.groupEquivQuotientProdSubgroup
          (s := MulAction.stabilizer
            (Equiv.Perm (Fin (6 * n))) C) (e q)).1 = p.1 := by
      have hright :=
        (Subgroup.groupEquivQuotientProdSubgroup
          (s := MulAction.stabilizer
            (Equiv.Perm (Fin (6 * n))) C)).right_inv p
      exact congrArg Prod.fst hright
    have hquot :
        (QuotientGroup.mk (e q) :
            Equiv.Perm (Fin (6 * n)) ⧸
              MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C) =
          MulAction.orbitEquivQuotientStabilizer
            (Equiv.Perm (Fin (6 * n))) C q.1 := by
      change (Subgroup.groupEquivQuotientProdSubgroup
        (s := MulAction.stabilizer
          (Equiv.Perm (Fin (6 * n))) C) (e q)).1 =
        MulAction.orbitEquivQuotientStabilizer
          (Equiv.Perm (Fin (6 * n))) C q.1
      exact hp
    have hact := congrArg
        (fun z :
            Equiv.Perm (Fin (6 * n)) ⧸
              MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
          ((MulAction.orbitEquivQuotientStabilizer
            (Equiv.Perm (Fin (6 * n))) C).symm z : Triangle n)) hquot
    simpa [e] using hact
  have hgroup := Probability.avg_equiv e
    (fun g : Equiv.Perm (Fin (6 * n)) => f (g • C))
  have hprod :
      Probability.avg (fun q :
          MulAction.orbit (Equiv.Perm (Fin (6 * n))) C ×
            MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
        f (q.1 : Triangle n)) =
        Probability.avg (fun x :
            MulAction.orbit (Equiv.Perm (Fin (6 * n))) C =>
          Probability.avg (fun _ :
              MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
            f (x : Triangle n))) := by
    exact Probability.avg_prod_eq_avg_avg
      (fun x : MulAction.orbit (Equiv.Perm (Fin (6 * n))) C =>
        fun _ : MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
          f (x : Triangle n))
  have hinner :
      (fun x : MulAction.orbit (Equiv.Perm (Fin (6 * n))) C =>
        Probability.avg (fun _ :
            MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
          f (x : Triangle n))) =
      (fun x : MulAction.orbit (Equiv.Perm (Fin (6 * n))) C =>
        f (x : Triangle n)) := by
    funext x
    exact Probability.avg_const (f (x : Triangle n))
  let eo :
      MulAction.orbit (Equiv.Perm (Fin (6 * n))) C ≃ Triangle n :=
    (Set.equivOfEq
      (MulAction.orbit_eq_univ
        (Equiv.Perm (Fin (6 * n))) C)).trans
      (Equiv.Set.univ (Triangle n))
  have horbit := Probability.avg_equiv eo f
  calc
    Probability.avg (fun τ : Equiv.Perm (Fin (6 * n)) => f (τ • C)) =
        Probability.avg (fun q :
          MulAction.orbit (Equiv.Perm (Fin (6 * n))) C ×
            MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
          f (e q • C)) := hgroup.symm
    _ = Probability.avg (fun q :
          MulAction.orbit (Equiv.Perm (Fin (6 * n))) C ×
            MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
          f (q.1 : Triangle n)) := by
      apply Probability.avg_eq_of_const
      intro q
      rw [he]
    _ = Probability.avg (fun x :
          MulAction.orbit (Equiv.Perm (Fin (6 * n))) C =>
          Probability.avg (fun _ :
              MulAction.stabilizer (Equiv.Perm (Fin (6 * n))) C =>
            f (x : Triangle n))) := hprod
    _ = Probability.avg (fun x :
          MulAction.orbit (Equiv.Perm (Fin (6 * n))) C =>
          f (x : Triangle n)) := by
      rw [hinner]
    _ = Probability.avg f := by
      simpa [eo] using horbit

lemma coordAct_coordAct (n : ℕ) (τ σ : Equiv.Perm (Fin (6 * n)))
    (x : MultiSlice n) :
    coordAct n τ (coordAct n σ x) = coordAct n (σ.trans τ) x := by
  apply Subtype.ext
  funext i
  simp [coordAct]

lemma perm_swap_conjugate {α : Type} [DecidableEq α]
    (τ : Equiv.Perm α) (s₀ s₁ t₀ t₁ : α)
    (h₀ : τ s₀ = t₀) (h₁ : τ s₁ = t₁) :
    (Equiv.swap s₀ s₁).trans τ =
      τ.trans (Equiv.swap t₀ t₁) := by
  ext q
  by_cases hq₀ : q = s₀
  · subst q
    simp [Equiv.trans_apply, h₀, h₁]
  · by_cases hq₁ : q = s₁
    · subst q
      simp [Equiv.trans_apply, h₀, h₁]
    · have hqt₀ : τ q ≠ t₀ := by
        intro h
        apply hq₀
        apply τ.injective
        rw [h, h₀]
      have hqt₁ : τ q ≠ t₁ := by
        intro h
        apply hq₁
        apply τ.injective
        rw [h, h₁]
      rw [Equiv.trans_apply, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne hq₀ hq₁,
        Equiv.swap_apply_of_ne_of_ne hqt₀ hqt₁]

lemma coordAct_swap_transport (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (x : MultiSlice n) (s₀ s₁ t₀ t₁ : Fin (6 * n))
    (h₀ : τ s₀ = t₀) (h₁ : τ s₁ = t₁) :
    coordAct n τ (coordAct n (Equiv.swap s₀ s₁) x) =
      coordAct n (Equiv.swap t₀ t₁) (coordAct n τ x) := by
  rw [coordAct_coordAct, coordAct_coordAct,
    perm_swap_conjugate τ s₀ s₁ t₀ t₁ h₀ h₁]

lemma colorRelabel_coordAct_commute (n : ℕ) (p : Equiv.Perm (Fin 3))
    (τ : Equiv.Perm (Fin (6 * n))) (x : MultiSlice n) :
    colorRelabel n p (coordAct n τ x) = coordAct n τ (colorRelabel n p x) := by
  apply Subtype.ext
  funext i
  rfl

lemma triangleIncidence_coordAct_transport (n : ℕ)
    (τ : Equiv.Perm (Fin (6 * n))) (h : MultiSlice n → ℝ) (C : Triangle n) :
    triangleIncidence n (fun x => h (coordAct n τ x)) C =
      triangleIncidence n h (triangleMap n τ C) := by
  unfold triangleIncidence triangleMap
  rw [Finset.sum_image]
  · rfl
  · intro x hx y hy hxy
    exact (coordActEquiv n τ).injective hxy

/-- Permuting coordinates by `τ` and then relabelling colors by `p` transforms the incidence
operator: `B(h ∘ p ∘ τ)(C) = (Bh)(p · (τ · C))`. -/

lemma triangleIncidence_coordColor_transport (n : ℕ)
    (p : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin (6 * n)))
    (h : MultiSlice n → ℝ) (C : Triangle n) :
    triangleIncidence n
        (fun z => h (colorRelabel n p (coordAct n τ z))) C =
      triangleIncidence n h (colorRelabelTriangle n p (triangleMap n τ C)) := by
  calc
    triangleIncidence n
        (fun z => h (colorRelabel n p (coordAct n τ z))) C =
        triangleIncidence n (fun z => h (colorRelabel n p z))
          (triangleMap n τ C) :=
      triangleIncidence_coordAct_transport n τ
        (fun z => h (colorRelabel n p z)) C
    _ = triangleIncidence n h
          (colorRelabelTriangle n p (triangleMap n τ C)) :=
      triangleIncidence_colorRelabel n p h (triangleMap n τ C)

/-- The permutation of `Fin 3` sending `0, 1, 2` to the distinct colors `a, b, c`. -/
def fin3PermOfTriple (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![a, b, c] (by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro z
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases z <;>
        first | exact by decide | simp_all)

lemma fin3PermOfTriple_zero (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    fin3PermOfTriple a b c hab hac hbc 0 = a := by
  rfl

lemma fin3PermOfTriple_one (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    fin3PermOfTriple a b c hab hac hbc 1 = b := by
  rfl

lemma fin3PermOfTriple_two (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    fin3PermOfTriple a b c hab hac hbc 2 = c := by
  rfl

lemma transport_exchange_eq (n : ℕ)
    (h : MultiSlice n → ℝ) (p : Equiv.Perm (Fin 3))
    (τ : Equiv.Perm (Fin (6 * n))) (u v : MultiSlice n)
    (s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : Fin (6 * n))
    (hbase : coordAct n τ u = v)
    (hm₀ : τ s₀ = t₀) (hm₁ : τ s₁ = t₁)
    (hm₂ : τ s₂ = t₂) (hm₃ : τ s₃ = t₃) :
    h (colorRelabel n p v) -
        h (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v)) -
        h (coordAct n (Equiv.swap t₂ t₃) (colorRelabel n p v)) +
        h (coordAct n (Equiv.swap t₂ t₃)
          (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v))) =
      (fun z => h (colorRelabel n p (coordAct n τ z))) u -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap s₀ s₁) u) -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap s₂ s₃) u) +
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap s₂ s₃)
              (coordAct n (Equiv.swap s₀ s₁) u)) := by
  have h₀ :
      colorRelabel n p (coordAct n τ u) = colorRelabel n p v := by
    rw [hbase]
  have h₁ :
      colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₀ s₁) u)) =
        coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v) := by
    rw [coordAct_swap_transport n τ u s₀ s₁ t₀ t₁ hm₀ hm₁, hbase,
      colorRelabel_coordAct_commute]
  have h₂ :
      colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₂ s₃) u)) =
        coordAct n (Equiv.swap t₂ t₃) (colorRelabel n p v) := by
    rw [coordAct_swap_transport n τ u s₂ s₃ t₂ t₃ hm₂ hm₃, hbase,
      colorRelabel_coordAct_commute]
  have h₁₂ :
      colorRelabel n p
          (coordAct n τ
            (coordAct n (Equiv.swap s₂ s₃)
              (coordAct n (Equiv.swap s₀ s₁) u))) =
        coordAct n (Equiv.swap t₂ t₃)
          (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v)) := by
    rw [coordAct_swap_transport n τ
      (coordAct n (Equiv.swap s₀ s₁) u)
      s₂ s₃ t₂ t₃ hm₂ hm₃,
      coordAct_swap_transport n τ u s₀ s₁ t₀ t₁ hm₀ hm₁,
      hbase, colorRelabel_coordAct_commute,
      colorRelabel_coordAct_commute]
  change (h (colorRelabel n p v) -
      h (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v)) -
      h (coordAct n (Equiv.swap t₂ t₃) (colorRelabel n p v)) +
      h (coordAct n (Equiv.swap t₂ t₃)
        (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v)))) =
    (h (colorRelabel n p (coordAct n τ u)) -
      h (colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₀ s₁) u))) -
      h (colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₂ s₃) u))) +
      h (colorRelabel n p
        (coordAct n τ (coordAct n (Equiv.swap s₂ s₃)
          (coordAct n (Equiv.swap s₀ s₁) u)))))
  rw [h₀, h₁, h₂, h₁₂]

lemma transport_exchange (n : ℕ)
    (h : MultiSlice n → ℝ) (p : Equiv.Perm (Fin 3))
    (τ : Equiv.Perm (Fin (6 * n))) (u v : MultiSlice n)
    (s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃ : Fin (6 * n))
    (hbase : coordAct n τ u = v)
    (hm₀ : τ s₀ = t₀) (hm₁ : τ s₁ = t₁)
    (hm₂ : τ s₂ = t₂) (hm₃ : τ s₃ = t₃)
    (hcanon :
      (fun z => h (colorRelabel n p (coordAct n τ z))) u -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap s₀ s₁) u) -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap s₂ s₃) u) +
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap s₂ s₃)
              (coordAct n (Equiv.swap s₀ s₁) u)) = 0) :
    h (colorRelabel n p v) -
        h (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v)) -
        h (coordAct n (Equiv.swap t₂ t₃) (colorRelabel n p v)) +
        h (coordAct n (Equiv.swap t₂ t₃)
          (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v))) = 0 := by
  have h₀ :
      colorRelabel n p (coordAct n τ u) = colorRelabel n p v := by
    rw [hbase]
  have h₁ :
      colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₀ s₁) u)) =
        coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v) := by
    rw [coordAct_swap_transport n τ u s₀ s₁ t₀ t₁ hm₀ hm₁, hbase,
      colorRelabel_coordAct_commute]
  have h₂ :
      colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₂ s₃) u)) =
        coordAct n (Equiv.swap t₂ t₃) (colorRelabel n p v) := by
    rw [coordAct_swap_transport n τ u s₂ s₃ t₂ t₃ hm₂ hm₃, hbase,
      colorRelabel_coordAct_commute]
  have h₁₂ :
      colorRelabel n p
          (coordAct n τ
            (coordAct n (Equiv.swap s₂ s₃)
              (coordAct n (Equiv.swap s₀ s₁) u))) =
        coordAct n (Equiv.swap t₂ t₃)
          (coordAct n (Equiv.swap t₀ t₁) (colorRelabel n p v)) := by
    rw [coordAct_swap_transport n τ
      (coordAct n (Equiv.swap s₀ s₁) u)
      s₂ s₃ t₂ t₃ hm₂ hm₃,
      coordAct_swap_transport n τ u s₀ s₁ t₀ t₁ hm₀ hm₁,
      hbase, colorRelabel_coordAct_commute,
      colorRelabel_coordAct_commute]
  change (h (colorRelabel n p (coordAct n τ u)) -
      h (colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₀ s₁) u))) -
      h (colorRelabel n p (coordAct n τ (coordAct n (Equiv.swap s₂ s₃) u))) +
      h (colorRelabel n p
        (coordAct n τ (coordAct n (Equiv.swap s₂ s₃)
          (coordAct n (Equiv.swap s₀ s₁) u))))) = 0 at hcanon
  rw [h₀, h₁, h₂, h₁₂] at hcanon
  exact hcanon

lemma kernel_comp_coordColor (n : ℕ) (h : MultiSlice n → ℝ)
    (hker : ∀ C : Triangle n, triangleIncidence n h C = 0)
    (p : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin (6 * n))) :
    ∀ C : Triangle n,
      triangleIncidence n
        (fun z => h (colorRelabel n p (coordAct n τ z))) C = 0 := by
  intro C
  calc
    triangleIncidence n
        (fun z => h (colorRelabel n p (coordAct n τ z))) C =
        triangleIncidence n (fun z => h (colorRelabel n p z))
          (triangleMap n τ C) :=
      triangleIncidence_coordAct_transport n τ
        (fun z => h (colorRelabel n p z)) C
    _ = triangleIncidence n h
          (colorRelabelTriangle n p (triangleMap n τ C)) :=
      triangleIncidence_colorRelabel n p h (triangleMap n τ C)
    _ = 0 := hker _

/-- Let `t₀, t₁, t₂, t₃` be distinct coordinates with `x_{t₀} = x_{t₂} ≠ x_{t₁} = x_{t₃}` (the
same-color-pair pattern). Then there are four triangles `C₁, …, C₄`, independent of `h`, such
that the mixed difference of the swaps `(t₀ t₁)` and `(t₂ t₃)` at `x` equals
`(Bh)(C₁) + (Bh)(C₂) - (Bh)(C₃) - (Bh)(C₄)` for every `h`. The triangles are the coordinate and
color transport of the padded trade `kernelPadded_sameColorPair`; the identity is used, before
squaring and averaging, in the Section 4 comparison. -/
lemma mixedDifference_samePattern_triangle_decomposition (n : ℕ) (hn : 2 ≤ n)
    (x : MultiSlice n) (t₀ t₁ t₂ t₃ : Fin (6 * n))
    (ht₀₁ : t₀ ≠ t₁) (ht₀₂ : t₀ ≠ t₂) (ht₀₃ : t₀ ≠ t₃)
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (hcolor₀₁ : x.1 t₀ ≠ x.1 t₁)
    (_hcolor₂₃ : x.1 t₂ ≠ x.1 t₃)
    (hsame₀₂ : x.1 t₀ = x.1 t₂)
    (hsame₁₃ : x.1 t₁ = x.1 t₃) :
    ∃ C₁ C₂ C₃ C₄ : Triangle n,
      ∀ h : MultiSlice n → ℝ,
        mixedDifference n (Equiv.swap t₀ t₁) (Equiv.swap t₂ t₃) h x =
          triangleIncidence n h C₁ + triangleIncidence n h C₂ -
            triangleIncidence n h C₃ - triangleIncidence n h C₄ := by
  let a := x.1 t₀
  let b := x.1 t₁
  let c := thirdColor a b
  have hab : a ≠ b := hcolor₀₁
  have hac : a ≠ c := (thirdColor_ne_left a b).symm
  have hbc : b ≠ c := (thirdColor_ne_right a b).symm
  let p := fin3PermOfTriple a b c hab hac hbc
  have hp₀ : p 0 = a := by
    simpa [p] using fin3PermOfTriple_zero a b c hab hac hbc
  have hp₁ : p 1 = b := by
    simpa [p] using fin3PermOfTriple_one a b c hab hac hbc
  have hps₀ : p.symm a = 0 := by
    rw [← hp₀, p.symm_apply_apply]
  have hps₁ : p.symm b = 1 := by
    rw [← hp₁, p.symm_apply_apply]
  have hps₂ : p.symm a = 0 := hps₀
  let e₀ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (0 : Fin (6 * 2))
  let e₁ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (1 : Fin (6 * 2))
  let e₂ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2))
  let e₃ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))
  let u := kernelPaddedP n hn
  let v := colorRelabel n p.symm x
  have hpad₀ : u.1 e₀ = kernelTradeP.1 (0 : Fin (6 * 2)) := by
    dsimp [u, e₀]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 0
  have hpad₁ : u.1 e₁ = kernelTradeP.1 (1 : Fin (6 * 2)) := by
    dsimp [u, e₁]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 1
  have hpad₂ : u.1 e₂ = kernelTradeP.1 (2 : Fin (6 * 2)) := by
    dsimp [u, e₂]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 2
  have hpad₃ : u.1 e₃ = kernelTradeP.1 (3 : Fin (6 * 2)) := by
    dsimp [u, e₃]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 3
  have hu₀ : u.1 e₀ = 0 := by simpa [kernelTradeP] using hpad₀
  have hu₁ : u.1 e₁ = 1 := by simpa [kernelTradeP] using hpad₁
  have hu₂ : u.1 e₂ = 0 := by simpa [kernelTradeP] using hpad₂
  have hu₃ : u.1 e₃ = 1 := by simpa [kernelTradeP] using hpad₃
  have hv₀ : v.1 t₀ = 0 := by
    change p.symm (x.1 t₀) = 0
    rw [show x.1 t₀ = a by rfl, hps₀]
  have hv₁ : v.1 t₁ = 1 := by
    change p.symm (x.1 t₁) = 1
    rw [show x.1 t₁ = b by rfl, hps₁]
  have hv₂ : v.1 t₂ = 0 := by
    change p.symm (x.1 t₂) = 0
    rw [← hsame₀₂, show x.1 t₀ = a by rfl, hps₂]
  have hv₃ : v.1 t₃ = 1 := by
    change p.symm (x.1 t₃) = 1
    rw [← hsame₁₃, show x.1 t₁ = b by rfl, hps₁]
  have h₀ : u.1 e₀ = v.1 t₀ := hu₀.trans hv₀.symm
  have h₁ : u.1 e₁ = v.1 t₁ := hu₁.trans hv₁.symm
  have h₂ : u.1 e₂ = v.1 t₂ := hu₂.trans hv₂.symm
  have h₃ : u.1 e₃ = v.1 t₃ := hu₃.trans hv₃.symm
  have hs₀₁ : e₀ ≠ e₁ := by
    intro he
    dsimp [e₀, e₁] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 1) he'
  have hs₀₂ : e₀ ≠ e₂ := by
    intro he
    dsimp [e₀, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 2) he'
  have hs₀₃ : e₀ ≠ e₃ := by
    intro he
    dsimp [e₀, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 3) he'
  have hs₁₂ : e₁ ≠ e₂ := by
    intro he
    dsimp [e₁, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 2) he'
  have hs₁₃ : e₁ ≠ e₃ := by
    intro he
    dsimp [e₁, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 3) he'
  have hs₂₃ : e₂ ≠ e₃ := by
    intro he
    dsimp [e₂, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (2 : Fin (6 * 2)) ≠ 3) he'
  let τ := markedCoordinatePerm n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
  have hmarked := markedCoordinatePerm_spec n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
    hs₀₁ hs₀₂ hs₀₃ hs₁₂ hs₁₃ hs₂₃
    ht₀₁ ht₀₂ ht₀₃ ht₁₂ ht₁₃ ht₂₃ h₀ h₁ h₂ h₃
  have hbase : coordAct n τ u = v := by simpa [τ] using hmarked.1
  have hm₀ : τ e₀ = t₀ := by simpa [τ] using hmarked.2.1
  have hm₁ : τ e₁ = t₁ := by simpa [τ] using hmarked.2.2.1
  have hm₂ : τ e₂ = t₂ := by simpa [τ] using hmarked.2.2.2.1
  have hm₃ : τ e₃ = t₃ := by simpa [τ] using hmarked.2.2.2.2
  have hback : colorRelabel n p v = x := by
    apply Subtype.ext
    funext i
    change p (p.symm (x.1 i)) = x.1 i
    exact p.apply_symm_apply _
  let C₁ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTrianglePAB n hn))
  let C₂ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTriangleDSE n hn))
  let C₃ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTriangleRAE n hn))
  let C₄ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTriangleDQB n hn))
  refine ⟨C₁, C₂, C₃, C₄, ?_⟩
  intro h
  have htransport := transport_exchange_eq n h p τ u v e₀ e₁ e₂ e₃
    t₀ t₁ t₂ t₃ hbase hm₀ hm₁ hm₂ hm₃
  have hsource :
      (fun z => h (colorRelabel n p (coordAct n τ z))) u -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₀ e₁) u) -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₂ e₃) u) +
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₂ e₃)
              (coordAct n (Equiv.swap e₀ e₁) u)) =
        triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTrianglePAB n hn))) +
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDSE n hn))) -
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleRAE n hn))) -
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDQB n hn))) := by
    have htrade := kernelPadded_sameColorPair_eval n hn
      (fun z => h (colorRelabel n p (coordAct n τ z)))
    have hPQ : coordAct n (Equiv.swap e₀ e₁) u = kernelPaddedQ n hn := by
      simpa [u, e₀, e₁] using kernelPaddedP_coordAct_swap01 n hn
    have hPR : coordAct n (Equiv.swap e₂ e₃) u = kernelPaddedR n hn := by
      simpa [u, e₂, e₃] using kernelPaddedP_coordAct_swap23 n hn
    have hQS : coordAct n (Equiv.swap e₂ e₃)
        (coordAct n (Equiv.swap e₀ e₁) u) = kernelPaddedS n hn := by
      rw [hPQ]
      simpa [u, e₂, e₃] using kernelPaddedQ_coordAct_swap23 n hn
    rw [← hPQ, ← hPR, ← hQS] at htrade
    calc
      _ = (fun z => h (colorRelabel n p (coordAct n τ z))) u -
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₀ e₁) u) -
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₂ e₃) u) +
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₂ e₃)
                (coordAct n (Equiv.swap e₀ e₁) u)) := by rfl
      _ = triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTrianglePAB n hn) +
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDSE n hn) -
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleRAE n hn) -
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDQB n hn) := htrade
      _ = _ := by
        rw [triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport]
  have htarget := htransport.trans hsource
  rw [hback] at htarget
  simpa [C₁, C₂, C₃, C₄, mixedDifference, actOnFun] using htarget

/-- Let `t₀, t₁, t₂, t₃` be distinct coordinates with `x_{t₀} = x_{t₂}`, `x_{t₀} ≠ x_{t₁}`,
`x_{t₂} ≠ x_{t₃}` and `x_{t₁} ≠ x_{t₃}` (the different-color-pair pattern). Then the mixed
difference of the swaps `(t₀ t₁)` and `(t₂ t₃)` at `x` is a signed sum
`(Bh)(C₁) + (Bh)(C₂) - (Bh)(C₃) - (Bh)(C₄)` of four triangle incidences, with triangles
independent of `h`; they are the transport of the padded trade
`kernelPadded_differentColorPair`. -/
lemma mixedDifference_differentPattern_triangle_decomposition (n : ℕ) (hn : 2 ≤ n)
    (x : MultiSlice n) (t₀ t₁ t₂ t₃ : Fin (6 * n))
    (ht₀₁ : t₀ ≠ t₁) (ht₀₂ : t₀ ≠ t₂) (ht₀₃ : t₀ ≠ t₃)
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (hcolor₀₁ : x.1 t₀ ≠ x.1 t₁)
    (hcolor₂₃ : x.1 t₂ ≠ x.1 t₃)
    (hshared₀₂ : x.1 t₀ = x.1 t₂)
    (hdiff₁₃ : x.1 t₁ ≠ x.1 t₃) :
    ∃ C₁ C₂ C₃ C₄ : Triangle n,
      ∀ h : MultiSlice n → ℝ,
        mixedDifference n (Equiv.swap t₀ t₁) (Equiv.swap t₂ t₃) h x =
          triangleIncidence n h C₁ + triangleIncidence n h C₂ -
            triangleIncidence n h C₃ - triangleIncidence n h C₄ := by
  let a := x.1 t₀
  let b := x.1 t₁
  let c := x.1 t₃
  have hab : a ≠ b := hcolor₀₁
  have hac : a ≠ c := by
    intro hac
    apply hcolor₂₃
    calc
      x.1 t₂ = x.1 t₀ := hshared₀₂.symm
      _ = a := rfl
      _ = c := hac
      _ = x.1 t₃ := rfl
  have hbc : b ≠ c := hdiff₁₃
  let p := fin3PermOfTriple a b c hab hac hbc
  have hp₀ : p 0 = a := by
    simpa [p] using fin3PermOfTriple_zero a b c hab hac hbc
  have hp₁ : p 1 = b := by
    simpa [p] using fin3PermOfTriple_one a b c hab hac hbc
  have hp₂ : p 2 = c := by
    simpa [p] using fin3PermOfTriple_two a b c hab hac hbc
  have hps₀ : p.symm a = 0 := by
    rw [← hp₀, p.symm_apply_apply]
  have hps₁ : p.symm b = 1 := by
    rw [← hp₁, p.symm_apply_apply]
  have hps₂ : p.symm c = 2 := by
    rw [← hp₂, p.symm_apply_apply]
  let e₀ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (0 : Fin (6 * 2))
  let e₁ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (1 : Fin (6 * 2))
  let e₂ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2))
  let e₃ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))
  let u := kernelPaddedDifferentP n hn
  let v := colorRelabel n p.symm x
  have hpad₀ : u.1 e₀ = kernelTradeDifferentP.1 (0 : Fin (6 * 2)) := by
    dsimp [u, e₀]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 0
  have hpad₁ : u.1 e₁ = kernelTradeDifferentP.1 (1 : Fin (6 * 2)) := by
    dsimp [u, e₁]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 1
  have hpad₂ : u.1 e₂ = kernelTradeDifferentP.1 (2 : Fin (6 * 2)) := by
    dsimp [u, e₂]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 2
  have hpad₃ : u.1 e₃ = kernelTradeDifferentP.1 (3 : Fin (6 * 2)) := by
    dsimp [u, e₃]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 3
  have hu₀ : u.1 e₀ = 0 := by simpa [kernelTradeDifferentP] using hpad₀
  have hu₁ : u.1 e₁ = 1 := by simpa [kernelTradeDifferentP] using hpad₁
  have hu₂ : u.1 e₂ = 0 := by simpa [kernelTradeDifferentP] using hpad₂
  have hu₃ : u.1 e₃ = 2 := by simpa [kernelTradeDifferentP] using hpad₃
  have hv₀ : v.1 t₀ = 0 := by
    change p.symm (x.1 t₀) = 0
    rw [show x.1 t₀ = a by rfl, hps₀]
  have hv₁ : v.1 t₁ = 1 := by
    change p.symm (x.1 t₁) = 1
    rw [show x.1 t₁ = b by rfl, hps₁]
  have hv₂ : v.1 t₂ = 0 := by
    change p.symm (x.1 t₂) = 0
    rw [← hshared₀₂, show x.1 t₀ = a by rfl, hps₀]
  have hv₃ : v.1 t₃ = 2 := by
    change p.symm (x.1 t₃) = 2
    rw [show x.1 t₃ = c by rfl, hps₂]
  have h₀ : u.1 e₀ = v.1 t₀ := hu₀.trans hv₀.symm
  have h₁ : u.1 e₁ = v.1 t₁ := hu₁.trans hv₁.symm
  have h₂ : u.1 e₂ = v.1 t₂ := hu₂.trans hv₂.symm
  have h₃ : u.1 e₃ = v.1 t₃ := hu₃.trans hv₃.symm
  have hs₀₁ : e₀ ≠ e₁ := by
    intro he
    dsimp [e₀, e₁] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 1) he'
  have hs₀₂ : e₀ ≠ e₂ := by
    intro he
    dsimp [e₀, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 2) he'
  have hs₀₃ : e₀ ≠ e₃ := by
    intro he
    dsimp [e₀, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 3) he'
  have hs₁₂ : e₁ ≠ e₂ := by
    intro he
    dsimp [e₁, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 2) he'
  have hs₁₃ : e₁ ≠ e₃ := by
    intro he
    dsimp [e₁, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 3) he'
  have hs₂₃ : e₂ ≠ e₃ := by
    intro he
    dsimp [e₂, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (2 : Fin (6 * 2)) ≠ 3) he'
  let τ := markedCoordinatePerm n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
  have hmarked := markedCoordinatePerm_spec n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
    hs₀₁ hs₀₂ hs₀₃ hs₁₂ hs₁₃ hs₂₃
    ht₀₁ ht₀₂ ht₀₃ ht₁₂ ht₁₃ ht₂₃ h₀ h₁ h₂ h₃
  have hbase : coordAct n τ u = v := by simpa [τ] using hmarked.1
  have hm₀ : τ e₀ = t₀ := by simpa [τ] using hmarked.2.1
  have hm₁ : τ e₁ = t₁ := by simpa [τ] using hmarked.2.2.1
  have hm₂ : τ e₂ = t₂ := by simpa [τ] using hmarked.2.2.2.1
  have hm₃ : τ e₃ = t₃ := by simpa [τ] using hmarked.2.2.2.2
  have hback : colorRelabel n p v = x := by
    apply Subtype.ext
    funext i
    change p (p.symm (x.1 i)) = x.1 i
    exact p.apply_symm_apply _
  let C₁ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTriangleDifferentUSY n hn))
  let C₂ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTriangleDifferentPXV n hn))
  let C₃ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTriangleDifferentUQV n hn))
  let C₄ := colorRelabelTriangle n p
      (triangleMap n τ (kernelPaddedTriangleDifferentRXY n hn))
  refine ⟨C₁, C₂, C₃, C₄, ?_⟩
  intro h
  have htransport := transport_exchange_eq n h p τ u v e₀ e₁ e₂ e₃
    t₀ t₁ t₂ t₃ hbase hm₀ hm₁ hm₂ hm₃
  have hsource :
      (fun z => h (colorRelabel n p (coordAct n τ z))) u -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₀ e₁) u) -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₂ e₃) u) +
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₂ e₃)
              (coordAct n (Equiv.swap e₀ e₁) u)) =
        triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDifferentUSY n hn))) +
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDifferentPXV n hn))) -
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDifferentUQV n hn))) -
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDifferentRXY n hn))) := by
    have htrade := kernelPadded_differentColorPair_eval n hn
      (fun z => h (colorRelabel n p (coordAct n τ z)))
    have hPQ : coordAct n (Equiv.swap e₀ e₁) u =
        kernelPaddedDifferentQ n hn := by
      simpa [u, e₀, e₁] using kernelPaddedDifferentP_coordAct_swap01 n hn
    have hPR : coordAct n (Equiv.swap e₂ e₃) u =
        kernelPaddedDifferentR n hn := by
      simpa [u, e₂, e₃] using kernelPaddedDifferentP_coordAct_swap23 n hn
    have hQS : coordAct n (Equiv.swap e₂ e₃)
        (coordAct n (Equiv.swap e₀ e₁) u) =
        kernelPaddedDifferentS n hn := by
      rw [hPQ]
      simpa [u, e₂, e₃] using kernelPaddedDifferentQ_coordAct_swap23 n hn
    rw [← hPQ, ← hPR, ← hQS] at htrade
    calc
      _ = (fun z => h (colorRelabel n p (coordAct n τ z))) u -
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₀ e₁) u) -
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₂ e₃) u) +
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₂ e₃)
                (coordAct n (Equiv.swap e₀ e₁) u)) := by rfl
      _ = triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDifferentUSY n hn) +
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDifferentPXV n hn) -
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDifferentUQV n hn) -
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDifferentRXY n hn) := htrade
      _ = _ := by
        rw [triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport]
  have htarget := htransport.trans hsource
  rw [hback] at htarget
  simpa [C₁, C₂, C₃, C₄, mixedDifference, actOnFun] using htarget

lemma coordAct_disjoint_swap_comm (n : ℕ) (x : MultiSlice n)
    (i j k l : Fin (6 * n))
    (_hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (_hkl : k ≠ l) :
    coordAct n (Equiv.swap i j)
        (coordAct n (Equiv.swap k l) x) =
      coordAct n (Equiv.swap k l)
        (coordAct n (Equiv.swap i j) x) := by
  apply Subtype.ext
  funext q
  change x.1 ((Equiv.swap k l) ((Equiv.swap i j) q)) =
    x.1 ((Equiv.swap i j) ((Equiv.swap k l) q))
  have hperm : (Equiv.swap k l) ((Equiv.swap i j) q) =
      (Equiv.swap i j) ((Equiv.swap k l) q) := by
    by_cases hqi : q = i
    · subst q
      rw [Equiv.swap_apply_left i j,
        Equiv.swap_apply_of_ne_of_ne hjk hjl,
        Equiv.swap_apply_of_ne_of_ne hik hil,
        Equiv.swap_apply_left i j]
    · by_cases hqj : q = j
      · subst q
        rw [Equiv.swap_apply_right i j,
          Equiv.swap_apply_of_ne_of_ne hik hil,
          Equiv.swap_apply_of_ne_of_ne hjk hjl,
          Equiv.swap_apply_right i j]
      · by_cases hqk : q = k
        · subst q
          rw [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
            Equiv.swap_apply_left k l,
            Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
        · by_cases hql : q = l
          · subst q
            rw [Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
              Equiv.swap_apply_right k l,
              Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hqi hqj,
              Equiv.swap_apply_of_ne_of_ne hqk hql,
              Equiv.swap_apply_of_ne_of_ne hqi hqj]
  rw [hperm]

lemma coordAct_swap_self_of_eq (n : ℕ) (i j : Fin (6 * n))
    (x : MultiSlice n) (hij : x.1 i = x.1 j) :
    coordAct n (Equiv.swap i j) x = x := by
  apply Subtype.ext
  funext q
  by_cases hqi : q = i
  · subst q
    simp [coordAct, hij]
  · by_cases hqj : q = j
    · subst q
      simp [coordAct, hij]
    · simp [coordAct, Equiv.swap_apply_of_ne_of_ne hqi hqj]

/-- For distinct coordinates `i, j, k, l`, the mixed difference of the swaps `(i j)` and `(k l)` at
`x` is a signed sum of four triangle incidences. It is zero when one swap fixes `x` (equal colors
at its two coordinates), and otherwise, after reordering, one of the two patterns above. This
pointwise decomposition is used in the Section 4 average comparison. -/
lemma mixedDifference_disjoint_triangle_decomposition (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (x : MultiSlice n) (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ C₁ C₂ C₃ C₄ : Triangle n,
      mixedDifference n (Equiv.swap i j) (Equiv.swap k l) h x =
        triangleIncidence n h C₁ + triangleIncidence n h C₂ -
          triangleIncidence n h C₃ - triangleIncidence n h C₄ := by
  by_cases hcolorij : x.1 i = x.1 j
  · have hswap : coordAct n (Equiv.swap i j) x = x :=
      coordAct_swap_self_of_eq n i j x hcolorij
    have hzero : mixedDifference n (Equiv.swap i j) (Equiv.swap k l) h x = 0 := by
      unfold mixedDifference actOnFun
      change h x - h (coordAct n (Equiv.swap i j) x) -
        h (coordAct n (Equiv.swap k l) x) +
        h (coordAct n (Equiv.swap k l)
          (coordAct n (Equiv.swap i j) x)) = 0
      rw [hswap]
      ring
    let C := kernelPaddedTrianglePAB n hn
    refine ⟨C, C, C, C, ?_⟩
    rw [hzero]
    ring
  · by_cases hcolorkl : x.1 k = x.1 l
    · have hswap : coordAct n (Equiv.swap k l) x = x :=
        coordAct_swap_self_of_eq n k l x hcolorkl
      have hcomm := coordAct_disjoint_swap_comm n x i j k l
        hij hik hil hjk hjl hkl
      have hlast :
          coordAct n (Equiv.swap k l)
              (coordAct n (Equiv.swap i j) x) =
            coordAct n (Equiv.swap i j) x := by
        rw [← hcomm, hswap]
      have hzero : mixedDifference n (Equiv.swap i j) (Equiv.swap k l) h x = 0 := by
        unfold mixedDifference actOnFun
        change h x - h (coordAct n (Equiv.swap i j) x) -
          h (coordAct n (Equiv.swap k l) x) +
          h (coordAct n (Equiv.swap k l)
            (coordAct n (Equiv.swap i j) x)) = 0
        rw [hswap, hlast]
        ring
      let C := kernelPaddedTrianglePAB n hn
      refine ⟨C, C, C, C, ?_⟩
      rw [hzero]
      ring
    · let a := x.1 i
      let b := x.1 j
      let c := x.1 k
      let d := x.1 l
      have hab : a ≠ b := hcolorij
      have hcd : c ≠ d := hcolorkl
      have hcolor_cases : ∀ (a b c d : Fin 3), a ≠ b → c ≠ d →
          (a = c ∧ b = d) ∨
            (a = d ∧ b = c) ∨
            (a = c ∧ b ≠ d) ∨
            (a = d ∧ b ≠ c) ∨
            (b = c ∧ a ≠ d) ∨
            (b = d ∧ a ≠ c) := by
        intro a b c d hab hcd
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          simp_all
      have hcases := hcolor_cases a b c d hab hcd
      rcases hcases with hsame | hsame | hdiff | hdiff | hdiff | hdiff
      · rcases mixedDifference_samePattern_triangle_decomposition n hn x i j k l
          hij hik hil hjk hjl hkl hcolorij hcolorkl hsame.1 hsame.2 with
          ⟨C₁, C₂, C₃, C₄, hEq⟩
        exact ⟨C₁, C₂, C₃, C₄, hEq h⟩
      · rcases mixedDifference_samePattern_triangle_decomposition n hn x i j l k
          hij hil hik hjl hjk hkl.symm hcolorij (Ne.symm hcolorkl)
          hsame.1 hsame.2 with ⟨C₁, C₂, C₃, C₄, hEq⟩
        refine ⟨C₁, C₂, C₃, C₄, ?_⟩
        simpa [Equiv.swap_comm] using hEq h
      · rcases mixedDifference_differentPattern_triangle_decomposition n hn x i j k l
          hij hik hil hjk hjl hkl hcolorij hcolorkl hdiff.1 hdiff.2 with
          ⟨C₁, C₂, C₃, C₄, hEq⟩
        exact ⟨C₁, C₂, C₃, C₄, hEq h⟩
      · rcases mixedDifference_differentPattern_triangle_decomposition n hn x i j l k
          hij hil hik hjl hjk hkl.symm hcolorij (Ne.symm hcolorkl)
          hdiff.1 hdiff.2 with ⟨C₁, C₂, C₃, C₄, hEq⟩
        refine ⟨C₁, C₂, C₃, C₄, ?_⟩
        simpa [Equiv.swap_comm] using hEq h
      · rcases mixedDifference_differentPattern_triangle_decomposition n hn x j i k l
          (Ne.symm hij) hjk hjl hik hil hkl (Ne.symm hcolorij) hcolorkl
          hdiff.1 hdiff.2 with ⟨C₁, C₂, C₃, C₄, hEq⟩
        refine ⟨C₁, C₂, C₃, C₄, ?_⟩
        simpa [Equiv.swap_comm] using hEq h
      · rcases mixedDifference_differentPattern_triangle_decomposition n hn x j i l k
          (Ne.symm hij) hjl hjk hil hik (Ne.symm hkl) (Ne.symm hcolorij)
          (Ne.symm hcolorkl) hdiff.1 hdiff.2 with ⟨C₁, C₂, C₃, C₄, hEq⟩
        refine ⟨C₁, C₂, C₃, C₄, ?_⟩
        simpa [Equiv.swap_comm] using hEq h

lemma fourTermSquare_le (a b c d : ℝ) :
    (a + b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d),
    sq_nonneg (b + c), sq_nonneg (b + d), sq_nonneg (c - d)]

lemma mixedDifference_disjoint_sq_le_four_triangle_sum (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (x : MultiSlice n) (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ C₁ C₂ C₃ C₄ : Triangle n,
      (mixedDifference n (Equiv.swap i j) (Equiv.swap k l) h x) ^ 2 ≤
        4 * ((triangleIncidence n h C₁) ^ 2 +
          (triangleIncidence n h C₂) ^ 2 +
          (triangleIncidence n h C₃) ^ 2 +
          (triangleIncidence n h C₄) ^ 2) := by
  rcases mixedDifference_disjoint_triangle_decomposition n hn h x i j k l
      hij hik hil hjk hjl hkl with ⟨C₁, C₂, C₃, C₄, hEq⟩
  refine ⟨C₁, C₂, C₃, C₄, ?_⟩
  rw [hEq]
  exact fourTermSquare_le _ _ _ _

lemma kernel_exchange_samePattern (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (hker : ∀ C : Triangle n, triangleIncidence n h C = 0)
    (x : MultiSlice n) (t₀ t₁ t₂ t₃ : Fin (6 * n))
    (ht₀₁ : t₀ ≠ t₁) (ht₀₂ : t₀ ≠ t₂) (ht₀₃ : t₀ ≠ t₃)
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (hcolor₀₁ : x.1 t₀ ≠ x.1 t₁)
    (_hcolor₂₃ : x.1 t₂ ≠ x.1 t₃)
    (hsame₀₂ : x.1 t₀ = x.1 t₂)
    (hsame₁₃ : x.1 t₁ = x.1 t₃) :
    h x - h (coordAct n (Equiv.swap t₀ t₁) x) -
        h (coordAct n (Equiv.swap t₂ t₃) x) +
        h (coordAct n (Equiv.swap t₂ t₃)
          (coordAct n (Equiv.swap t₀ t₁) x)) = 0 := by
  let a := x.1 t₀
  let b := x.1 t₁
  let c := thirdColor a b
  have hab : a ≠ b := hcolor₀₁
  have hac : a ≠ c := (thirdColor_ne_left a b).symm
  have hbc : b ≠ c := (thirdColor_ne_right a b).symm
  let p := fin3PermOfTriple a b c hab hac hbc
  have hp₀ : p 0 = a := by
    simpa [p] using fin3PermOfTriple_zero a b c hab hac hbc
  have hp₁ : p 1 = b := by
    simpa [p] using fin3PermOfTriple_one a b c hab hac hbc
  have hps₀ : p.symm a = 0 := by
    rw [← hp₀, p.symm_apply_apply]
  have hps₁ : p.symm b = 1 := by
    rw [← hp₁, p.symm_apply_apply]
  have hps₂ : p.symm a = 0 := hps₀
  let e₀ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (0 : Fin (6 * 2))
  let e₁ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (1 : Fin (6 * 2))
  let e₂ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2))
  let e₃ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))
  let u := kernelPaddedP n hn
  let v := colorRelabel n p.symm x
  have hpad₀ : u.1 e₀ = kernelTradeP.1 (0 : Fin (6 * 2)) := by
    dsimp [u, e₀]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 0
  have hpad₁ : u.1 e₁ = kernelTradeP.1 (1 : Fin (6 * 2)) := by
    dsimp [u, e₁]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 1
  have hpad₂ : u.1 e₂ = kernelTradeP.1 (2 : Fin (6 * 2)) := by
    dsimp [u, e₂]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 2
  have hpad₃ : u.1 e₃ = kernelTradeP.1 (3 : Fin (6 * 2)) := by
    dsimp [u, e₃]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 3
  have hu₀ : u.1 e₀ = 0 := by simpa [kernelTradeP] using hpad₀
  have hu₁ : u.1 e₁ = 1 := by simpa [kernelTradeP] using hpad₁
  have hu₂ : u.1 e₂ = 0 := by simpa [kernelTradeP] using hpad₂
  have hu₃ : u.1 e₃ = 1 := by simpa [kernelTradeP] using hpad₃
  have hv₀ : v.1 t₀ = 0 := by
    change p.symm (x.1 t₀) = 0
    rw [show x.1 t₀ = a by rfl, hps₀]
  have hv₁ : v.1 t₁ = 1 := by
    change p.symm (x.1 t₁) = 1
    rw [show x.1 t₁ = b by rfl, hps₁]
  have hv₂ : v.1 t₂ = 0 := by
    change p.symm (x.1 t₂) = 0
    rw [← hsame₀₂, show x.1 t₀ = a by rfl, hps₂]
  have hv₃ : v.1 t₃ = 1 := by
    change p.symm (x.1 t₃) = 1
    rw [← hsame₁₃, show x.1 t₁ = b by rfl, hps₁]
  have h₀ : u.1 e₀ = v.1 t₀ := hu₀.trans hv₀.symm
  have h₁ : u.1 e₁ = v.1 t₁ := hu₁.trans hv₁.symm
  have h₂ : u.1 e₂ = v.1 t₂ := hu₂.trans hv₂.symm
  have h₃ : u.1 e₃ = v.1 t₃ := hu₃.trans hv₃.symm
  have hs₀₁ : e₀ ≠ e₁ := by
    intro he
    dsimp [e₀, e₁] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 1) he'
  have hs₀₂ : e₀ ≠ e₂ := by
    intro he
    dsimp [e₀, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 2) he'
  have hs₀₃ : e₀ ≠ e₃ := by
    intro he
    dsimp [e₀, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 3) he'
  have hs₁₂ : e₁ ≠ e₂ := by
    intro he
    dsimp [e₁, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 2) he'
  have hs₁₃ : e₁ ≠ e₃ := by
    intro he
    dsimp [e₁, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 3) he'
  have hs₂₃ : e₂ ≠ e₃ := by
    intro he
    dsimp [e₂, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (2 : Fin (6 * 2)) ≠ 3) he'
  let τ := markedCoordinatePerm n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
  have hmarked := markedCoordinatePerm_spec n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
    hs₀₁ hs₀₂ hs₀₃ hs₁₂ hs₁₃ hs₂₃
    ht₀₁ ht₀₂ ht₀₃ ht₁₂ ht₁₃ ht₂₃ h₀ h₁ h₂ h₃
  have hbase : coordAct n τ u = v := by simpa [τ] using hmarked.1
  have hm₀ : τ e₀ = t₀ := by simpa [τ] using hmarked.2.1
  have hm₁ : τ e₁ = t₁ := by simpa [τ] using hmarked.2.2.1
  have hm₂ : τ e₂ = t₂ := by simpa [τ] using hmarked.2.2.2.1
  have hm₃ : τ e₃ = t₃ := by simpa [τ] using hmarked.2.2.2.2
  have hback : colorRelabel n p v = x := by
    apply Subtype.ext
    funext i
    change p (p.symm (x.1 i)) = x.1 i
    exact p.apply_symm_apply _
  have hgker := kernel_comp_coordColor n h hker p τ
  have hcan := kernelPadded_sameColorPair_kernel_equation n hn
    (fun z => h (colorRelabel n p (coordAct n τ z))) hgker
  have hPQ : coordAct n (Equiv.swap e₀ e₁) u = kernelPaddedQ n hn := by
    simpa [u, e₀, e₁] using kernelPaddedP_coordAct_swap01 n hn
  have hPR : coordAct n (Equiv.swap e₂ e₃) u = kernelPaddedR n hn := by
    simpa [u, e₂, e₃] using kernelPaddedP_coordAct_swap23 n hn
  have hQS : coordAct n (Equiv.swap e₂ e₃)
      (coordAct n (Equiv.swap e₀ e₁) u) = kernelPaddedS n hn := by
    rw [hPQ]
    simpa [u, e₂, e₃] using kernelPaddedQ_coordAct_swap23 n hn
  rw [← hPQ, ← hPR, ← hQS] at hcan
  have htransport := transport_exchange n h p τ u v e₀ e₁ e₂ e₃
    t₀ t₁ t₂ t₃ hbase hm₀ hm₁ hm₂ hm₃ hcan
  simpa [hback] using htransport

lemma kernel_exchange_differentPattern (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (hker : ∀ C : Triangle n, triangleIncidence n h C = 0)
    (x : MultiSlice n) (t₀ t₁ t₂ t₃ : Fin (6 * n))
    (ht₀₁ : t₀ ≠ t₁) (ht₀₂ : t₀ ≠ t₂) (ht₀₃ : t₀ ≠ t₃)
    (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (hcolor₀₁ : x.1 t₀ ≠ x.1 t₁)
    (hcolor₂₃ : x.1 t₂ ≠ x.1 t₃)
    (hshared₀₂ : x.1 t₀ = x.1 t₂)
    (hdiff₁₃ : x.1 t₁ ≠ x.1 t₃) :
    h x - h (coordAct n (Equiv.swap t₀ t₁) x) -
        h (coordAct n (Equiv.swap t₂ t₃) x) +
        h (coordAct n (Equiv.swap t₂ t₃)
          (coordAct n (Equiv.swap t₀ t₁) x)) = 0 := by
  let a := x.1 t₀
  let b := x.1 t₁
  let c := x.1 t₃
  have hab : a ≠ b := hcolor₀₁
  have hac : a ≠ c := by
    intro hac
    apply hcolor₂₃
    calc
      x.1 t₂ = x.1 t₀ := hshared₀₂.symm
      _ = a := rfl
      _ = c := hac
      _ = x.1 t₃ := rfl
  have hbc : b ≠ c := hdiff₁₃
  let p := fin3PermOfTriple a b c hab hac hbc
  have hp₀ : p 0 = a := by
    simpa [p] using fin3PermOfTriple_zero a b c hab hac hbc
  have hp₁ : p 1 = b := by
    simpa [p] using fin3PermOfTriple_one a b c hab hac hbc
  have hp₂ : p 2 = c := by
    simpa [p] using fin3PermOfTriple_two a b c hab hac hbc
  have hps₀ : p.symm a = 0 := by
    rw [← hp₀, p.symm_apply_apply]
  have hps₁ : p.symm b = 1 := by
    rw [← hp₁, p.symm_apply_apply]
  have hps₂ : p.symm c = 2 := by
    rw [← hp₂, p.symm_apply_apply]
  let e₀ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (0 : Fin (6 * 2))
  let e₁ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (1 : Fin (6 * 2))
  let e₂ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2))
  let e₃ : Fin (6 * n) :=
    Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))
  let u := kernelPaddedDifferentP n hn
  let v := colorRelabel n p.symm x
  have hpad₀ : u.1 e₀ = kernelTradeDifferentP.1 (0 : Fin (6 * 2)) := by
    dsimp [u, e₀]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 0
  have hpad₁ : u.1 e₁ = kernelTradeDifferentP.1 (1 : Fin (6 * 2)) := by
    dsimp [u, e₁]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 1
  have hpad₂ : u.1 e₂ = kernelTradeDifferentP.1 (2 : Fin (6 * 2)) := by
    dsimp [u, e₂]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 2
  have hpad₃ : u.1 e₃ = kernelTradeDifferentP.1 (3 : Fin (6 * 2)) := by
    dsimp [u, e₃]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 3
  have hu₀ : u.1 e₀ = 0 := by simpa [kernelTradeDifferentP] using hpad₀
  have hu₁ : u.1 e₁ = 1 := by simpa [kernelTradeDifferentP] using hpad₁
  have hu₂ : u.1 e₂ = 0 := by simpa [kernelTradeDifferentP] using hpad₂
  have hu₃ : u.1 e₃ = 2 := by simpa [kernelTradeDifferentP] using hpad₃
  have hv₀ : v.1 t₀ = 0 := by
    change p.symm (x.1 t₀) = 0
    rw [show x.1 t₀ = a by rfl, hps₀]
  have hv₁ : v.1 t₁ = 1 := by
    change p.symm (x.1 t₁) = 1
    rw [show x.1 t₁ = b by rfl, hps₁]
  have hv₂ : v.1 t₂ = 0 := by
    change p.symm (x.1 t₂) = 0
    rw [← hshared₀₂, show x.1 t₀ = a by rfl, hps₀]
  have hv₃ : v.1 t₃ = 2 := by
    change p.symm (x.1 t₃) = 2
    rw [show x.1 t₃ = c by rfl, hps₂]
  have h₀ : u.1 e₀ = v.1 t₀ := hu₀.trans hv₀.symm
  have h₁ : u.1 e₁ = v.1 t₁ := hu₁.trans hv₁.symm
  have h₂ : u.1 e₂ = v.1 t₂ := hu₂.trans hv₂.symm
  have h₃ : u.1 e₃ = v.1 t₃ := hu₃.trans hv₃.symm
  have hs₀₁ : e₀ ≠ e₁ := by
    intro he
    dsimp [e₀, e₁] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 1) he'
  have hs₀₂ : e₀ ≠ e₂ := by
    intro he
    dsimp [e₀, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 2) he'
  have hs₀₃ : e₀ ≠ e₃ := by
    intro he
    dsimp [e₀, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (0 : Fin (6 * 2)) ≠ 3) he'
  have hs₁₂ : e₁ ≠ e₂ := by
    intro he
    dsimp [e₁, e₂] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 2) he'
  have hs₁₃ : e₁ ≠ e₃ := by
    intro he
    dsimp [e₁, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (1 : Fin (6 * 2)) ≠ 3) he'
  have hs₂₃ : e₂ ≠ e₃ := by
    intro he
    dsimp [e₂, e₃] at he
    have he' := (Fin.castLE_injective (by omega : 6 * 2 ≤ 6 * n)) he
    exact (by decide : (2 : Fin (6 * 2)) ≠ 3) he'
  let τ := markedCoordinatePerm n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
  have hmarked := markedCoordinatePerm_spec n u v e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃
    hs₀₁ hs₀₂ hs₀₃ hs₁₂ hs₁₃ hs₂₃
    ht₀₁ ht₀₂ ht₀₃ ht₁₂ ht₁₃ ht₂₃ h₀ h₁ h₂ h₃
  have hbase : coordAct n τ u = v := by simpa [τ] using hmarked.1
  have hm₀ : τ e₀ = t₀ := by simpa [τ] using hmarked.2.1
  have hm₁ : τ e₁ = t₁ := by simpa [τ] using hmarked.2.2.1
  have hm₂ : τ e₂ = t₂ := by simpa [τ] using hmarked.2.2.2.1
  have hm₃ : τ e₃ = t₃ := by simpa [τ] using hmarked.2.2.2.2
  have hback : colorRelabel n p v = x := by
    apply Subtype.ext
    funext i
    change p (p.symm (x.1 i)) = x.1 i
    exact p.apply_symm_apply _
  have hgker := kernel_comp_coordColor n h hker p τ
  have hcan := kernelPadded_differentColorPair_kernel_equation n hn
    (fun z => h (colorRelabel n p (coordAct n τ z))) hgker
  have hPQ : coordAct n (Equiv.swap e₀ e₁) u = kernelPaddedDifferentQ n hn := by
    simpa [u, e₀, e₁] using kernelPaddedDifferentP_coordAct_swap01 n hn
  have hPR : coordAct n (Equiv.swap e₂ e₃) u = kernelPaddedDifferentR n hn := by
    simpa [u, e₂, e₃] using kernelPaddedDifferentP_coordAct_swap23 n hn
  have hQS : coordAct n (Equiv.swap e₂ e₃)
      (coordAct n (Equiv.swap e₀ e₁) u) = kernelPaddedDifferentS n hn := by
    rw [hPQ]
    simpa [u, e₂, e₃] using kernelPaddedDifferentQ_coordAct_swap23 n hn
  rw [← hPQ, ← hPR, ← hQS] at hcan
  have htransport := transport_exchange n h p τ u v e₀ e₁ e₂ e₃
    t₀ t₁ t₂ t₃ hbase hm₀ hm₁ hm₂ hm₃ hcan
  simpa [hback] using htransport

lemma kernel_disjoint_exchange (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (hker : ∀ C : Triangle n, triangleIncidence n h C = 0)
    (x : MultiSlice n) (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hcolorij : x.1 i ≠ x.1 j)
    (hcolorkl : x.1 k ≠ x.1 l) :
    h x - h (coordAct n (Equiv.swap i j) x) -
        h (coordAct n (Equiv.swap k l) x) +
        h (coordAct n (Equiv.swap k l)
          (coordAct n (Equiv.swap i j) x)) = 0 := by
  let a := x.1 i
  let b := x.1 j
  let c := x.1 k
  let d := x.1 l
  have hab : a ≠ b := hcolorij
  have hcd : c ≠ d := hcolorkl
  have hcolor_cases : ∀ (a b c d : Fin 3), a ≠ b → c ≠ d →
      (a = c ∧ b = d) ∨
        (a = d ∧ b = c) ∨
        (a = c ∧ b ≠ d) ∨
        (a = d ∧ b ≠ c) ∨
        (b = c ∧ a ≠ d) ∨
        (b = d ∧ a ≠ c) := by
    intro a b c d hab hcd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all
  have hcases := hcolor_cases a b c d hab hcd
  rcases hcases with hsame | hsame | hdiff | hdiff | hdiff | hdiff
  · exact kernel_exchange_samePattern n hn h hker x i j k l
      hij hik hil hjk hjl hkl hcolorij hcolorkl hsame.1 hsame.2
  · have hresult := kernel_exchange_samePattern n hn h hker x i j l k
      hij hil hik hjl hjk hkl.symm hcolorij hcolorkl.symm
      hsame.1 hsame.2
    simpa [Equiv.swap_comm] using hresult
  · exact kernel_exchange_differentPattern n hn h hker x i j k l
      hij hik hil hjk hjl hkl hcolorij hcolorkl hdiff.1 hdiff.2
  · have hresult := kernel_exchange_differentPattern n hn h hker x i j l k
      hij hil hik hjl hjk hkl.symm hcolorij hcolorkl.symm
      hdiff.1 hdiff.2
    simpa [Equiv.swap_comm] using hresult
  · have hresult := kernel_exchange_differentPattern n hn h hker x j i k l
      hij.symm hjk hjl hik hil hkl hcolorij.symm hcolorkl
      hdiff.1 hdiff.2
    simpa [Equiv.swap_comm] using hresult
  · have hresult := kernel_exchange_differentPattern n hn h hker x j i l k
      hij.symm hjl hjk hil hik hkl.symm hcolorij.symm hcolorkl.symm
      hdiff.1 hdiff.2
    simpa [Equiv.swap_comm] using hresult

/-- The first difference `h(x) - h((i j) · x)` of `h` along the transposition of coordinates
`i` and `j`. -/
def firstDifference (n : ℕ) (h : MultiSlice n → ℝ)
    (i j : Fin (6 * n)) (x : MultiSlice n) : ℝ :=
  h x - h (coordAct n (Equiv.swap i j) x)

lemma firstDifference_swap_of_kernel_exchange (n : ℕ)
    (h : MultiSlice n → ℝ)
    (i j k l : Fin (6 * n)) (x : MultiSlice n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (_hcolorij : x.1 i ≠ x.1 j)
    (hzero : x.1 k ≠ x.1 l →
      h x - h (coordAct n (Equiv.swap i j) x) -
          h (coordAct n (Equiv.swap k l) x) +
          h (coordAct n (Equiv.swap k l)
            (coordAct n (Equiv.swap i j) x)) = 0) :
    firstDifference n h i j x =
      firstDifference n h i j (coordAct n (Equiv.swap k l) x) := by
  by_cases hcolor : x.1 k = x.1 l
  · rw [coordAct_swap_self_of_eq n k l x hcolor]
  · have hEq := hzero hcolor
    have hcomm := coordAct_disjoint_swap_comm n x i j k l
      hij hik hil hjk hjl hkl
    dsimp [firstDifference] at hEq ⊢
    rw [hcomm]
    linarith

lemma ofSubtype_swap_eq_swap {N : ℕ} (T : Finset (Fin N))
    (a b : {q : Fin N // q ∉ T}) (hab : a ≠ b) :
    Equiv.Perm.ofSubtype (Equiv.swap a b) = Equiv.swap (a : Fin N) b := by
  ext q
  by_cases hq : q ∉ T
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (Equiv.swap a b) hq]
    simp only [Equiv.swap_apply_def]
    by_cases hqa : q = (a : Fin N)
    · subst q
      simp
    · by_cases hqb : q = (b : Fin N)
      · subst q
        have hba : b ≠ a := Ne.symm hab
        simp [hba, hqa]
      · have hqa' : (⟨q, hq⟩ : {q : Fin N // q ∉ T}) ≠ a := by
          intro h
          exact hqa (congrArg Subtype.val h)
        have hqb' : (⟨q, hq⟩ : {q : Fin N // q ∉ T}) ≠ b := by
          intro h
          exact hqb (congrArg Subtype.val h)
        simp [hqa, hqb, hqa', hqb']
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (Equiv.swap a b) hq]
    simp only [Equiv.swap_apply_def]
    by_cases hqa : q = (a : Fin N)
    · have hq' : q ∉ T := by simpa [hqa] using a.property
      exact (hq hq').elim
    · by_cases hqb : q = (b : Fin N)
      · have hq' : q ∉ T := by simpa [hqb] using b.property
        exact (hq hq').elim
      · simp [hqa, hqb]

lemma firstDifference_ofSubtype_perm (n : ℕ)
    (h : MultiSlice n → ℝ)
    (i j : Fin (6 * n)) (hij : i ≠ j)
    (hzero : ∀ k l : Fin (6 * n), k ≠ l →
        ({i, j} : Finset (Fin (6 * n))) ∩ {k, l} = ∅ →
        ∀ x : MultiSlice n, x.1 k ≠ x.1 l →
          h x - h (coordAct n (Equiv.swap i j) x) -
              h (coordAct n (Equiv.swap k l) x) +
              h (coordAct n (Equiv.swap k l)
                (coordAct n (Equiv.swap i j) x)) = 0)
    (σ : Equiv.Perm {q : Fin (6 * n) // q ∉ ({i, j} : Finset _)})
    (x : MultiSlice n) (hijx : x.1 i ≠ x.1 j) :
    firstDifference n h i j x =
      firstDifference n h i j
        (coordAct n (Equiv.Perm.ofSubtype σ).symm x) := by
  let T : Finset (Fin (6 * n)) := {i, j}
  let motive : Equiv.Perm {q : Fin (6 * n) // q ∉ T} → Prop := fun τ =>
    firstDifference n h i j x =
      firstDifference n h i j
        (coordAct n (Equiv.Perm.ofSubtype τ).symm x)
  have hmain : motive σ := by
    induction σ using Equiv.Perm.swap_induction_on' with
    | one =>
        change firstDifference n h i j x =
          firstDifference n h i j
            (coordAct n
              (Equiv.Perm.ofSubtype
                (1 : Equiv.Perm {q : Fin (6 * n) // q ∉ T})).symm x)
        have hact :
            coordAct n
                (Equiv.Perm.ofSubtype
                  (1 : Equiv.Perm {q : Fin (6 * n) // q ∉ T})).symm x = x := by
          apply Subtype.ext
          funext q
          simp [coordAct]
        rw [hact]
    | @mul_swap τ a b hab ih =>
        have hdisj : T ∩ ({(a : Fin (6 * n)), (b : Fin (6 * n))} :
            Finset (Fin (6 * n))) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro q hq
          rcases Finset.mem_inter.mp hq with ⟨hqT, hqab⟩
          rcases Finset.mem_insert.mp hqab with hqa | hqb
          · exact a.property (hqa ▸ hqT)
          · exact b.property ((Finset.mem_singleton.mp hqb) ▸ hqT)
        have hτi : (Equiv.Perm.ofSubtype τ) i = i := by
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem]
          simp
        have hτj : (Equiv.Perm.ofSubtype τ) j = j := by
          rw [Equiv.Perm.ofSubtype_apply_of_not_mem]
          simp
        let z := coordAct n (Equiv.Perm.ofSubtype τ).symm x
        have hzi : z.1 i = x.1 i := by
          change x.1 ((Equiv.Perm.ofSubtype τ) i) = x.1 i
          rw [hτi]
        have hzj : z.1 j = x.1 j := by
          change x.1 ((Equiv.Perm.ofSubtype τ) j) = x.1 j
          rw [hτj]
        have hzij : z.1 i ≠ z.1 j := by
          simpa [hzi, hzj] using hijx
        have hia : i ≠ (a : Fin (6 * n)) := by
          intro hia
          exact a.property (by simp [hia])
        have hja : j ≠ (a : Fin (6 * n)) := by
          intro hja
          exact a.property (by simp [hja])
        have hib : i ≠ (b : Fin (6 * n)) := by
          intro hib
          exact b.property (by simp [hib])
        have hjb : j ≠ (b : Fin (6 * n)) := by
          intro hjb
          exact b.property (by simp [hjb])
        have hstep : firstDifference n h i j z =
            firstDifference n h i j
              (coordAct n (Equiv.swap (a : Fin (6 * n)) (b : Fin (6 * n))) z) := by
          apply firstDifference_swap_of_kernel_exchange n h i j
            (a : Fin (6 * n)) (b : Fin (6 * n)) z
            hij hia hib hja hjb (Subtype.coe_ne_coe.mpr hab) hzij
          intro habcolor
          exact hzero (a : Fin (6 * n)) (b : Fin (6 * n))
            (Subtype.coe_ne_coe.mpr hab) hdisj z habcolor
        have hfun :
            coordAct n (Equiv.Perm.ofSubtype (τ * Equiv.swap a b)).symm x =
              coordAct n (Equiv.swap (a : Fin (6 * n)) (b : Fin (6 * n))).symm z := by
          apply Subtype.ext
          funext q
          change x.1 ((Equiv.Perm.ofSubtype (τ * Equiv.swap a b)) q) =
            z.1 ((Equiv.swap (a : Fin (6 * n)) (b : Fin (6 * n))) q)
          rw [map_mul, Equiv.Perm.mul_apply, ofSubtype_swap_eq_swap T a b hab]
          rfl
        change firstDifference n h i j x =
          firstDifference n h i j
            (coordAct n (Equiv.Perm.ofSubtype (τ * Equiv.swap a b)).symm x)
        rw [hfun]
        exact ih.trans hstep
  exact hmain

lemma firstDifference_fiber_invariant (n : ℕ)
    (h : MultiSlice n → ℝ)
    (i j : Fin (6 * n)) (hij : i ≠ j)
    (hzero : ∀ k l : Fin (6 * n), k ≠ l →
        ({i, j} : Finset (Fin (6 * n))) ∩ {k, l} = ∅ →
        ∀ x : MultiSlice n, x.1 k ≠ x.1 l →
          h x - h (coordAct n (Equiv.swap i j) x) -
              h (coordAct n (Equiv.swap k l) x) +
              h (coordAct n (Equiv.swap k l)
                (coordAct n (Equiv.swap i j) x)) = 0)
    {x y : MultiSlice n} (hxi : x.1 i = y.1 i)
    (hxj : x.1 j = y.1 j) :
    firstDifference n h i j x = firstDifference n h i j y := by
  by_cases hsame : x.1 i = x.1 j
  · have hysame : y.1 i = y.1 j := by
      calc
        y.1 i = x.1 i := hxi.symm
        _ = x.1 j := hsame
        _ = y.1 j := hxj
    simp only [firstDifference]
    rw [coordAct_swap_self_of_eq n i j x hsame,
      coordAct_swap_self_of_eq n i j y hysame]
    ring
  · obtain ⟨τ, hτ, hτi, hτj⟩ := fixedTwoCoordinatePerm n x y i j hij hxi hxj
    let T : Finset (Fin (6 * n)) := {i, j}
    let p : Fin (6 * n) → Prop := fun a => a ∉ T
    have hτsymmi : τ.symm i = i := by
      have hq := congrArg τ.symm hτi
      simpa using hq.symm
    have hτsymmj : τ.symm j = j := by
      have hq := congrArg τ.symm hτj
      simpa using hq.symm
    have hfix : ∀ a, ¬ p a → τ.symm a = a := by
      intro a ha
      have haT : a ∈ T := by
        by_contra haT
        exact ha haT
      have ha' : a = i ∨ a = j := by simpa [T] using haT
      rcases ha' with rfl | rfl
      · exact hτsymmi
      · exact hτsymmj
    let σ : Equiv.Perm {a : Fin (6 * n) // p a} :=
      (Equiv.Perm.subtypeEquivSubtypePerm p).symm ⟨τ.symm, hfix⟩
    have hστ : Equiv.Perm.ofSubtype σ = τ.symm := by
      have hq := (Equiv.Perm.subtypeEquivSubtypePerm p).apply_symm_apply
        ⟨τ.symm, hfix⟩
      exact congrArg Subtype.val hq
    have hmain := firstDifference_ofSubtype_perm n h i j hij hzero σ x
      (by simpa using hsame)
    have hmain' : firstDifference n h i j x =
        firstDifference n h i j (coordAct n τ x) := by
      simpa only [hστ, Equiv.symm_symm] using hmain
    rw [hτ] at hmain'
    exact hmain'

lemma exists_firstDifference_colorKernel (n : ℕ)
    (h : MultiSlice n → ℝ)
    (hzero : ∀ i j k l : Fin (6 * n), i ≠ j → k ≠ l →
        ({i, j} : Finset (Fin (6 * n))) ∩ {k, l} = ∅ →
        ∀ x : MultiSlice n, x.1 k ≠ x.1 l →
          h x - h (coordAct n (Equiv.swap i j) x) -
              h (coordAct n (Equiv.swap k l) x) +
              h (coordAct n (Equiv.swap k l)
                (coordAct n (Equiv.swap i j) x)) = 0) :
    ∃ d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ,
      ∀ i j (x : MultiSlice n),
        firstDifference n h i j x = d i j (x.1 i) (x.1 j) := by
  classical
  let d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ :=
    fun i j a b =>
      if hij : i = j then 0
      else if hpair : ∃ z : MultiSlice n, z.1 i = a ∧ z.1 j = b then
        firstDifference n h i j (Classical.choose hpair)
      else 0
  refine ⟨d, ?_⟩
  intro i j x
  by_cases hij : i = j
  · subst j
    have hs : coordAct n (Equiv.swap i i) x = x :=
      coordAct_swap_self_of_eq n i i x rfl
    have hdx : firstDifference n h i i x = 0 := by
      unfold firstDifference
      rw [hs]
      ring
    simpa [d] using hdx
  · have hpair : ∃ z : MultiSlice n, z.1 i = x.1 i ∧ z.1 j = x.1 j :=
      ⟨x, rfl, rfl⟩
    have hchoose := Classical.choose_spec hpair
    have hzero_ij : ∀ k l : Fin (6 * n), k ≠ l →
        ({i, j} : Finset (Fin (6 * n))) ∩ {k, l} = ∅ →
        ∀ z : MultiSlice n, z.1 k ≠ z.1 l →
          h z - h (coordAct n (Equiv.swap i j) z) -
              h (coordAct n (Equiv.swap k l) z) +
              h (coordAct n (Equiv.swap k l)
                (coordAct n (Equiv.swap i j) z)) = 0 := by
      intro k l hkl hdisj z hzkl
      exact hzero i j k l hij hkl hdisj z hzkl
    have hfiber := firstDifference_fiber_invariant n h i j hij hzero_ij
      (x := Classical.choose hpair) (y := x) hchoose.1 hchoose.2
    have hd : d i j (x.1 i) (x.1 j) =
        firstDifference n h i j (Classical.choose hpair) := by
      simp only [d, dite_eq_right hij]
      rw [dite_eq_left hpair]
    rw [hd]
    exact hfiber.symm

lemma firstDifference_colorKernel_three_cycle (n : ℕ)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j k : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : MultiSlice n)
    (_hxij : x.1 i ≠ x.1 j) (_hxik : x.1 i ≠ x.1 k)
    (_hxjk : x.1 j ≠ x.1 k) :
    d i j (x.1 i) (x.1 j) + d j k (x.1 i) (x.1 k) +
        d i j (x.1 j) (x.1 k) = d i k (x.1 i) (x.1 k) := by
  let x₁ := coordAct n (Equiv.swap i j) x
  let x₂ := coordAct n (Equiv.swap j k) x₁
  have hx1j : x₁.1 j = x.1 i := by
    simp [x₁, coordAct]
  have hx1k : x₁.1 k = x.1 k := by
    simp [x₁, coordAct, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hx2i : x₂.1 i = x.1 j := by
    have haway : (Equiv.swap j k) i = i :=
      Equiv.swap_apply_of_ne_of_ne hij hik
    have haway' : (Equiv.swap j k).symm i = i := by
      change (Equiv.swap j k) i = i
      exact haway
    calc
      x₂.1 i = x₁.1 ((Equiv.swap j k).symm i) := rfl
      _ = x₁.1 i := by rw [haway']
      _ = x.1 j := by simp [x₁, coordAct]
  have hx2j : x₂.1 j = x.1 k := by
    calc
      x₂.1 j = x₁.1 ((Equiv.swap j k).symm j) := rfl
      _ = x₁.1 k := by simp
      _ = x.1 k := hx1k
  have hperm : Equiv.swap i j * Equiv.swap j k * Equiv.swap i j =
      Equiv.swap i k := by
    simpa [Equiv.swap_comm] using
      (Equiv.swap_mul_swap_mul_swap (x := k) (y := j) (z := i)
        hjk.symm hik.symm)
  have hpath : coordAct n (Equiv.swap i j) x₂ =
      coordAct n (Equiv.swap i k) x := by
    apply Subtype.ext
    funext q
    simp only [x₂, x₁, coordAct]
    change x.1 ((Equiv.swap i j * Equiv.swap j k * Equiv.swap i j) q) =
      x.1 ((Equiv.swap i k) q)
    rw [hperm]
  have hd1 := hd i j x
  have hd2 := hd j k x₁
  have hd3 := hd i j x₂
  have hd4 := hd i k x
  have hd2' : firstDifference n h j k x₁ = d j k (x.1 i) (x.1 k) := by
    simpa [hx1j, hx1k] using hd2
  have hd3' : firstDifference n h i j x₂ = d i j (x.1 j) (x.1 k) := by
    simpa [hx2i, hx2j] using hd3
  have htel : firstDifference n h i j x +
      firstDifference n h j k x₁ + firstDifference n h i j x₂ =
      firstDifference n h i k x := by
    change (h x - h x₁) + (h x₁ - h x₂) +
        (h x₂ - h (coordAct n (Equiv.swap i j) x₂)) =
      h x - h (coordAct n (Equiv.swap i k) x)
    rw [hpath]
    ring
  calc
    d i j (x.1 i) (x.1 j) + d j k (x.1 i) (x.1 k) +
        d i j (x.1 j) (x.1 k) =
        firstDifference n h i j x + firstDifference n h j k x₁ +
          firstDifference n h i j x₂ := by
            rw [hd1, hd2', hd3']
    _ = firstDifference n h i k x := htel
    _ = d i k (x.1 i) (x.1 k) := hd4

lemma firstDifference_colorKernel_four_cycle (n : ℕ)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j k : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : MultiSlice n)
    (hxij : x.1 i ≠ x.1 j) (hxik : x.1 i ≠ x.1 k)
    (hxjk : x.1 j ≠ x.1 k) :
    d i j (x.1 i) (x.1 j) + d j k (x.1 i) (x.1 k) +
        d i j (x.1 j) (x.1 k) + d i k (x.1 k) (x.1 i) = 0 := by
  have hthree := firstDifference_colorKernel_three_cycle n h hd i j k hij hik hjk x
    hxij hxik hxjk
  let y := coordAct n (Equiv.swap i k) x
  have hyi : y.1 i = x.1 k := by
    simp [y, coordAct]
  have hyk : y.1 k = x.1 i := by
    simp [y, coordAct]
  have hdy : firstDifference n h i k y = d i k (x.1 k) (x.1 i) := by
    have h := hd i k y
    simpa [hyi, hyk] using h
  have hback : coordAct n (Equiv.swap i k) y = x := by
    apply Subtype.ext
    funext q
    simp [y, coordAct]
  have hneg : firstDifference n h i k y = - firstDifference n h i k x := by
    change h y - h (coordAct n (Equiv.swap i k) y) =
      -(h x - h (coordAct n (Equiv.swap i k) x))
    rw [hback]
    simp [y]
  have hanti : d i k (x.1 i) (x.1 k) + d i k (x.1 k) (x.1 i) = 0 := by
    calc
      d i k (x.1 i) (x.1 k) + d i k (x.1 k) (x.1 i) =
          firstDifference n h i k x + firstDifference n h i k y := by
            rw [hd i k x, hdy]
      _ = 0 := by rw [hneg]; ring
  calc
    d i j (x.1 i) (x.1 j) + d j k (x.1 i) (x.1 k) +
        d i j (x.1 j) (x.1 k) + d i k (x.1 k) (x.1 i) =
        d i k (x.1 i) (x.1 k) + d i k (x.1 k) (x.1 i) := by
          rw [hthree]
    _ = 0 := hanti

lemma exists_multislice_with_three_coordinate_colors (n : ℕ) (hn : 1 ≤ n)
    (i j k : Fin (6 * n)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x : MultiSlice n, x.1 i = a ∧ x.1 j = b ∧ x.1 k = c := by
  classical
  let z := balancedWord n hn
  have hcounta : (Finset.univ.filter fun q : Fin (6 * n) => z.1 q = a).card = 2 * n :=
    z.2 a
  have hcountb : (Finset.univ.filter fun q : Fin (6 * n) => z.1 q = b).card = 2 * n :=
    z.2 b
  have hcountc : (Finset.univ.filter fun q : Fin (6 * n) => z.1 q = c).card = 2 * n :=
    z.2 c
  have hposa : 0 < (Finset.univ.filter fun q : Fin (6 * n) => z.1 q = a).card := by
    rw [hcounta]
    omega
  have hposb : 0 < (Finset.univ.filter fun q : Fin (6 * n) => z.1 q = b).card := by
    rw [hcountb]
    omega
  have hposc : 0 < (Finset.univ.filter fun q : Fin (6 * n) => z.1 q = c).card := by
    rw [hcountc]
    omega
  obtain ⟨pa, hpa⟩ := Finset.card_pos.mp hposa
  obtain ⟨pb, hpb⟩ := Finset.card_pos.mp hposb
  obtain ⟨pc, hpc⟩ := Finset.card_pos.mp hposc
  have hpa_val : z.1 pa = a := (Finset.mem_filter.mp hpa).2
  have hpb_val : z.1 pb = b := (Finset.mem_filter.mp hpb).2
  have hpc_val : z.1 pc = c := (Finset.mem_filter.mp hpc).2
  have hpab : pa ≠ pb := by
    intro heq
    apply hab
    rw [← hpa_val, heq, hpb_val]
  have hpac : pa ≠ pc := by
    intro heq
    apply hac
    rw [← hpa_val, heq, hpc_val]
  have hpbc : pb ≠ pc := by
    intro heq
    apply hbc
    rw [← hpb_val, heq, hpc_val]
  let f : Fin 3 → Fin (6 * n) := ![pa, pb, pc]
  let g : Fin 3 → Fin (6 * n) := ![i, j, k]
  have hf : Function.Injective f := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [f]
  have hg : Function.Injective g := by
    intro r s hrs
    fin_cases r <;> fin_cases s
    · rfl
    · exact False.elim (hij (by simpa [g] using hrs))
    · exact False.elim (hik (by simpa [g] using hrs))
    · exact False.elim (hij.symm (by simpa [g] using hrs))
    · rfl
    · exact False.elim (hjk (by simpa [g] using hrs))
    · exact False.elim (hik.symm (by simpa [g] using hrs))
    · exact False.elim (hjk.symm (by simpa [g] using hrs))
    · rfl
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  let w : MultiSlice n := coordAct n π z
  have hπa : π pa = i := by
    simpa [f, g] using hπ (0 : Fin 3)
  have hπb : π pb = j := by
    simpa [f, g] using hπ (1 : Fin 3)
  have hπc : π pc = k := by
    simpa [f, g] using hπ (2 : Fin 3)
  have hwi : w.1 i = a := by
    change z.1 (π.symm i) = a
    rw [← hπa, Equiv.symm_apply_apply]
    exact hpa_val
  have hwj : w.1 j = b := by
    change z.1 (π.symm j) = b
    rw [← hπb, Equiv.symm_apply_apply]
    exact hpb_val
  have hwk : w.1 k = c := by
    change z.1 (π.symm k) = c
    rw [← hπc, Equiv.symm_apply_apply]
    exact hpc_val
  exact ⟨w, hwi, hwj, hwk⟩

lemma firstDifference_colorKernel_reverse (n : ℕ)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j : Fin (6 * n)) (x : MultiSlice n) :
    d i j (x.1 i) (x.1 j) + d i j (x.1 j) (x.1 i) = 0 := by
  let y := coordAct n (Equiv.swap i j) x
  have hyi : y.1 i = x.1 j := by
    simp [y, coordAct]
  have hyj : y.1 j = x.1 i := by
    simp [y, coordAct]
  have hdy := hd i j y
  have hback : coordAct n (Equiv.swap i j) y = x := by
    apply Subtype.ext
    funext q
    simp [y, coordAct]
  have hneg : firstDifference n h i j y = - firstDifference n h i j x := by
    change h y - h (coordAct n (Equiv.swap i j) y) =
      -(h x - h (coordAct n (Equiv.swap i j) x))
    rw [hback]
    simp [y]
  calc
    d i j (x.1 i) (x.1 j) + d i j (x.1 j) (x.1 i) =
        firstDifference n h i j x + firstDifference n h i j y := by
          rw [hd i j x, hdy]
          simp [hyi, hyj]
    _ = 0 := by rw [hneg]; ring

lemma firstDifference_colorKernel_coordinate_reverse (n : ℕ)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j : Fin (6 * n)) (x : MultiSlice n) :
    d i j (x.1 i) (x.1 j) = d j i (x.1 j) (x.1 i) := by
  calc
    d i j (x.1 i) (x.1 j) = firstDifference n h i j x := (hd i j x).symm
    _ = firstDifference n h j i x := by
      unfold firstDifference
      rw [Equiv.swap_comm]
    _ = d j i (x.1 j) (x.1 i) := hd j i x

lemma firstDifference_colorKernel_color_cycle_eq (n : ℕ) (hn : 1 ≤ n)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j k : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d i j a b + d i j b c + d i j c a =
      d j k a b + d j k b c + d j k c a := by
  obtain ⟨x, hxi, hxj, hxk⟩ :=
    exists_multislice_with_three_coordinate_colors n hn i j k hij hik hjk a b c
      hab hac hbc
  have haway : ∀ (p q r : Fin (6 * n)) (z : MultiSlice n),
      r ≠ p → r ≠ q → (coordAct n (Equiv.swap p q) z).1 r = z.1 r := by
    intro p q r z hrp hrq
    simp [coordAct, Equiv.swap_apply_of_ne_of_ne hrp hrq]
  have hreverse : ∀ (p q : Fin (6 * n)) (z : MultiSlice n),
      d p q (z.1 p) (z.1 q) + d p q (z.1 q) (z.1 p) = 0 := by
    intro p q z
    exact firstDifference_colorKernel_reverse n h hd p q z
  let x₁ := coordAct n (Equiv.swap i j) x
  let x₂ := coordAct n (Equiv.swap j k) x₁
  let x₃ := coordAct n (Equiv.swap i j) x₂
  let x₄ := coordAct n (Equiv.swap j k) x₃
  let x₅ := coordAct n (Equiv.swap i j) x₄
  have hki : k ≠ i := Ne.symm hik
  have hkj : k ≠ j := Ne.symm hjk
  have hx1j : x₁.1 j = a := by
    simpa [x₁, coordAct] using hxi
  have hx1k : x₁.1 k = c := by
    have h := haway i j k x hki hkj
    simpa [x₁, h] using hxk
  have hx2i : x₂.1 i = b := by
    have h := haway j k i x₁ hij hik
    calc
      x₂.1 i = x₁.1 i := by simpa [x₂] using h
      _ = x.1 j := by simp [x₁, coordAct]
      _ = b := hxj
  have hx2j : x₂.1 j = c := by
    calc
      x₂.1 j = x₁.1 k := by
        simp [x₂, coordAct]
      _ = c := hx1k
  have hx2k : x₂.1 k = a := by
    calc
      x₂.1 k = x₁.1 j := by simp [x₂, coordAct]
      _ = a := hx1j
  have hx3i : x₃.1 i = c := by
    calc
      x₃.1 i = x₂.1 j := by simp [x₃, coordAct]
      _ = c := hx2j
  have hx3j : x₃.1 j = b := by
    calc
      x₃.1 j = x₂.1 i := by simp [x₃, coordAct]
      _ = b := hx2i
  have hx3k : x₃.1 k = a := by
    have h := haway i j k x₂ hki hkj
    calc
      x₃.1 k = x₂.1 k := by simpa [x₃] using h
      _ = a := hx2k
  have hx4i : x₄.1 i = c := by
    have h := haway j k i x₃ hij hik
    calc
      x₄.1 i = x₃.1 i := by simpa [x₄] using h
      _ = c := hx3i
  have hx4j : x₄.1 j = a := by
    calc
      x₄.1 j = x₃.1 k := by simp [x₄, coordAct]
      _ = a := hx3k
  have hx4k : x₄.1 k = b := by
    calc
      x₄.1 k = x₃.1 j := by simp [x₄, coordAct]
      _ = b := hx3j
  have hx5i : x₅.1 i = a := by
    calc
      x₅.1 i = x₄.1 j := by simp [x₅, coordAct]
      _ = a := hx4j
  have hx5j : x₅.1 j = c := by
    calc
      x₅.1 j = x₄.1 i := by simp [x₅, coordAct]
      _ = c := hx4i
  have hx5k : x₅.1 k = b := by
    have h := haway i j k x₄ hki hkj
    calc
      x₅.1 k = x₄.1 k := by simpa [x₅] using h
      _ = b := hx4k
  have hAB : Equiv.swap i j * Equiv.swap j k * Equiv.swap i j =
      Equiv.swap i k := by
    simpa [Equiv.swap_comm] using
      (Equiv.swap_mul_swap_mul_swap (x := k) (y := j) (z := i)
        hjk.symm hik.symm)
  have hBA : Equiv.swap j k * Equiv.swap i j * Equiv.swap j k =
      Equiv.swap i k := by
    simpa [Equiv.swap_comm] using
      (Equiv.swap_mul_swap_mul_swap (x := i) (y := j) (z := k)
        hij hik)
  have hperm : Equiv.swap i j * Equiv.swap j k * Equiv.swap i j *
          Equiv.swap j k * Equiv.swap i j * Equiv.swap j k = 1 := by
    calc
      Equiv.swap i j * Equiv.swap j k * Equiv.swap i j *
          Equiv.swap j k * Equiv.swap i j * Equiv.swap j k =
          (Equiv.swap i j * Equiv.swap j k * Equiv.swap i j) *
            (Equiv.swap j k * Equiv.swap i j * Equiv.swap j k) := by
              simp only [mul_assoc]
      _ = Equiv.swap i k * Equiv.swap i k := by rw [hAB, hBA]
      _ = 1 := by simp
  have hpath : coordAct n (Equiv.swap j k) x₅ = x := by
    apply Subtype.ext
    funext q
    simp only [x₅, x₄, x₃, x₂, x₁, coordAct]
    change x.1 ((Equiv.swap i j * Equiv.swap j k * Equiv.swap i j *
      Equiv.swap j k * Equiv.swap i j * Equiv.swap j k) q) = x.1 q
    rw [hperm]
    rfl
  have hd0 := hd i j x
  have hd1 := hd j k x₁
  have hd2 := hd i j x₂
  have hd3 := hd j k x₃
  have hd4 := hd i j x₄
  have hd5 := hd j k x₅
  have h0 : firstDifference n h i j x = d i j a b := by
    simpa [hxi, hxj] using hd0
  have h1 : firstDifference n h j k x₁ = d j k a c := by
    simpa [hx1j, hx1k] using hd1
  have h2 : firstDifference n h i j x₂ = d i j b c := by
    simpa [hx2i, hx2j] using hd2
  have h3 : firstDifference n h j k x₃ = d j k b a := by
    simpa [hx3j, hx3k] using hd3
  have h4 : firstDifference n h i j x₄ = d i j c a := by
    simpa [hx4i, hx4j] using hd4
  have h5 : firstDifference n h j k x₅ = d j k c b := by
    simpa [hx5j, hx5k] using hd5
  have htel : firstDifference n h i j x + firstDifference n h j k x₁ +
      firstDifference n h i j x₂ + firstDifference n h j k x₃ +
      firstDifference n h i j x₄ + firstDifference n h j k x₅ = 0 := by
    change (h x - h x₁) + (h x₁ - h x₂) + (h x₂ - h x₃) +
        (h x₃ - h x₄) + (h x₄ - h x₅) +
        (h x₅ - h (coordAct n (Equiv.swap j k) x₅)) = 0
    rw [hpath]
    ring
  have hr1 := hreverse j k x₁
  have hr3 := hreverse j k x₃
  have hr5 := hreverse j k x₅
  have hr1' : d j k a c + d j k c a = 0 := by
    simpa [hx1j, hx1k] using hr1
  have hr3' : d j k b a + d j k a b = 0 := by
    simpa [hx3j, hx3k] using hr3
  have hr5' : d j k c b + d j k b c = 0 := by
    simpa [hx5j, hx5k] using hr5
  linarith [htel, h0, h1, h2, h3, h4, h5, hr1', hr3', hr5']

lemma firstDifference_colorKernel_color_cycle_zero (n : ℕ) (hn : 1 ≤ n)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    d i j a b + d i j b c + d i j c a = 0 := by
  have hijk := firstDifference_colorKernel_color_cycle_eq n hn h hd i j k hij hik hjk
    a b c hab hac hbc
  have hjkl := firstDifference_colorKernel_color_cycle_eq n hn h hd j k l hjk hjl hkl
    a b c hab hac hbc
  have hikl := firstDifference_colorKernel_color_cycle_eq n hn h hd i k l hik hil hkl
    a b c hab hac hbc
  have hikj := firstDifference_colorKernel_color_cycle_eq n hn h hd i k j hik hij hjk.symm
    a b c hab hac hbc
  obtain ⟨zab, hzab_i, hzab_j, hzab_k⟩ :=
    exists_multislice_with_three_coordinate_colors n hn i j k hij hik hjk c b a
      hbc.symm hac.symm hab.symm
  obtain ⟨zbc, hzbc_i, hzbc_j, hzbc_k⟩ :=
    exists_multislice_with_three_coordinate_colors n hn i j k hij hik hjk a c b
      hac hab hbc.symm
  obtain ⟨zca, hzca_i, hzca_j, hzca_k⟩ :=
    exists_multislice_with_three_coordinate_colors n hn i j k hij hik hjk b a c
      hab.symm hbc hac
  have hkab : d k j a b = -d j k a b := by
    have hcoord := firstDifference_colorKernel_coordinate_reverse n h hd k j zab
    have hrev := firstDifference_colorKernel_reverse n h hd j k zab
    have hcoord' : d k j a b = d j k b a := by
      simpa [hzab_i, hzab_j, hzab_k] using hcoord
    have hrev' : d j k b a + d j k a b = 0 := by
      simpa [hzab_i, hzab_j, hzab_k] using hrev
    linarith
  have hkbc : d k j b c = -d j k b c := by
    have hcoord := firstDifference_colorKernel_coordinate_reverse n h hd k j zbc
    have hrev := firstDifference_colorKernel_reverse n h hd j k zbc
    have hcoord' : d k j b c = d j k c b := by
      simpa [hzbc_i, hzbc_j, hzbc_k] using hcoord
    have hrev' : d j k c b + d j k b c = 0 := by
      simpa [hzbc_i, hzbc_j, hzbc_k] using hrev
    linarith
  have hkca : d k j c a = -d j k c a := by
    have hcoord := firstDifference_colorKernel_coordinate_reverse n h hd k j zca
    have hrev := firstDifference_colorKernel_reverse n h hd j k zca
    have hcoord' : d k j c a = d j k a c := by
      simpa [hzca_i, hzca_j, hzca_k] using hcoord
    have hrev' : d j k a c + d j k c a = 0 := by
      simpa [hzca_i, hzca_j, hzca_k] using hrev
    linarith
  have hcycle_reverse :
      d k j a b + d k j b c + d k j c a =
        -(d j k a b + d j k b c + d j k c a) := by
    linarith [hkab, hkbc, hkca]
  linarith [hijk, hjkl, hikl, hikj, hcycle_reverse]

lemma firstDifference_colorKernel_color_coboundary (n : ℕ) (hn : 1 ≤ n)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ v : Fin 3 → ℝ, ∀ a b, a ≠ b → d i j a b = v a - v b := by
  let v : Fin 3 → ℝ := fun a => if a = 0 then 0 else d i j a 0
  have hreverse0 : ∀ {a : Fin 3}, a ≠ 0 →
      d i j a 0 + d i j 0 a = 0 := by
    intro a ha
    let c := thirdColor a 0
    have hac : a ≠ c := (thirdColor_ne_left a 0).symm
    have h0c : (0 : Fin 3) ≠ c := (thirdColor_ne_right a 0).symm
    obtain ⟨z, hzi, hzj, _hzk⟩ :=
      exists_multislice_with_three_coordinate_colors n hn i j k hij hik hjk a 0 c
        ha hac h0c
    have hrev := firstDifference_colorKernel_reverse n h hd i j z
    simpa [hzi, hzj] using hrev
  refine ⟨v, ?_⟩
  intro a b hab
  by_cases ha0 : a = 0
  · subst a
    have hb0 : b ≠ 0 := by
      intro hb
      exact hab hb.symm
    have hrev := hreverse0 hb0
    simp [v, hb0]
    linarith [hrev]
  · by_cases hb0 : b = 0
    · simp [v, ha0, hb0]
    · have hcurl := firstDifference_colorKernel_color_cycle_zero n hn h hd i j k l
        hij hik hil hjk hjl hkl a b 0 hab ha0 hb0
      have hra := hreverse0 ha0
      have hrb := hreverse0 hb0
      simp only [v, ite_eq_right ha0, ite_eq_right hb0]
      linarith

lemma firstDifference_colorKernel_coordinate_cocycle (n : ℕ) (hn : 1 ≤ n)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j))
    (i j k l : Fin (6 * n))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a : Fin 3) (ha : a ≠ 0) :
    d i k a 0 = d i j a 0 + d j k a 0 := by
  let b := thirdColor a 0
  have hba : b ≠ a := by
    simpa [b] using (thirdColor_ne_left a 0)
  have hb0 : b ≠ 0 := by
    simpa [b] using (thirdColor_ne_right a 0)
  obtain ⟨x, hxi, hxj, hxk⟩ :=
    exists_multislice_with_three_coordinate_colors n hn i j k hij hik hjk 0 b a
      hb0.symm ha.symm hba
  have hxij_color : x.1 i ≠ x.1 j := by
    simpa [hxi, hxj] using hb0.symm
  have hxik_color : x.1 i ≠ x.1 k := by
    simpa [hxi, hxk] using ha.symm
  have hxjk_color : x.1 j ≠ x.1 k := by
    simpa [hxj, hxk] using hba
  have hthree := firstDifference_colorKernel_three_cycle n h hd i j k hij hik hjk x
    hxij_color hxik_color hxjk_color
  have hthree' :
      d i j 0 b + d j k 0 a + d i j b a = d i k 0 a := by
    simpa [hxi, hxj, hxk] using hthree
  obtain ⟨y, hyi, hyj, hyk⟩ :=
    exists_multislice_with_three_coordinate_colors n hn i j k hij hik hjk b 0 a
      hb0 hba ha.symm
  have hA := firstDifference_colorKernel_reverse n h hd i j x
  have hA' : d i j 0 b + d i j b 0 = 0 := by
    simpa [hxi, hxj] using hA
  have hB := firstDifference_colorKernel_reverse n h hd j k y
  have hB' : d j k 0 a + d j k a 0 = 0 := by
    simpa [hyj, hyk] using hB
  have hC := firstDifference_colorKernel_reverse n h hd i k x
  have hC' : d i k 0 a + d i k a 0 = 0 := by
    simpa [hxi, hxk] using hC
  have hcurl := firstDifference_colorKernel_color_cycle_zero n hn h hd i j k l
    hij hik hil hjk hjl hkl b a 0 hba hb0 ha
  linarith [hthree', hA', hB', hC', hcurl]

lemma firstDifference_colorKernel_coordinate_coboundary (n : ℕ) (hn : 1 ≤ n)
    (h : MultiSlice n → ℝ)
    {d : Fin (6 * n) → Fin (6 * n) → Fin 3 → Fin 3 → ℝ}
    (hd : ∀ i j (x : MultiSlice n),
      firstDifference n h i j x = d i j (x.1 i) (x.1 j)) :
    ∃ u : Fin (6 * n) → Fin 3 → ℝ,
      ∀ i j, i ≠ j → ∀ a b, a ≠ b →
        d i j a b = u i a + u j b - u i b - u j a := by
  have hN2 : 2 < 6 * n := by omega
  have hN3 : 3 < 6 * n := by omega
  have haway : ∀ S : Finset (Fin (6 * n)), S.card < 6 * n →
      ∃ q, q ∉ S := by
    intro S hS
    have hS' : S.card < Fintype.card (Fin (6 * n)) := by
      simpa using hS
    have hne : S ≠ Finset.univ := (Finset.card_lt_iff_ne_univ S).mp hS'
    have hnot : ¬ (Finset.univ : Finset (Fin (6 * n))) ⊆ S := by
      intro hsub
      exact hne (Finset.Subset.antisymm (Finset.subset_univ S) hsub)
    rcases (Finset.not_subset.mp hnot) with ⟨q, _hq, hqS⟩
    exact ⟨q, hqS⟩
  have hthird : ∀ i j : Fin (6 * n), i ≠ j →
      ∃ k, k ≠ i ∧ k ≠ j := by
    intro i j hij
    let S : Finset (Fin (6 * n)) := {i, j}
    have hScard : S.card ≤ 2 := by
      simpa [S] using (Finset.card_le_two (a := i) (b := j))
    obtain ⟨k, hk⟩ := haway S (lt_of_le_of_lt hScard hN2)
    have hk' : k ≠ i ∧ k ≠ j := by
      simpa [S] using hk
    exact ⟨k, hk'.1, hk'.2⟩
  have hfourth : ∀ i j k : Fin (6 * n), i ≠ j → i ≠ k → j ≠ k →
      ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    intro i j k hij hik hjk
    let S : Finset (Fin (6 * n)) := {i, j, k}
    have hScard : S.card ≤ 3 := by
      simpa [S] using (Finset.card_le_three (a := i) (b := j) (c := k))
    obtain ⟨l, hl⟩ := haway S (lt_of_le_of_lt hScard hN3)
    have hl' : l ≠ i ∧ l ≠ j ∧ l ≠ k := by
      simpa [S] using hl
    exact ⟨l, hl'.1, hl'.2.1, hl'.2.2⟩
  let r : Fin (6 * n) := ⟨0, by omega⟩
  let u : Fin (6 * n) → Fin 3 → ℝ := fun i a =>
    if i = r then 0 else if a = 0 then 0 else d i r a 0
  have hzero : ∀ i j : Fin (6 * n), i ≠ j → ∀ a : Fin 3, a ≠ 0 →
      d i j a 0 = u i a - u j a := by
    intro i j hij a ha
    by_cases hir : i = r
    · subst i
      obtain ⟨k, hkr, hkj⟩ := hthird r j hij
      let b := thirdColor a 0
      have hba : a ≠ b := (thirdColor_ne_left a 0).symm
      have hb0 : (0 : Fin 3) ≠ b := (thirdColor_ne_right a 0).symm
      obtain ⟨x, hxi, hxj, _hxk⟩ :=
        exists_multislice_with_three_coordinate_colors n hn r j k hij hkr.symm hkj.symm
          a 0 b ha hba hb0
      have hrev := firstDifference_colorKernel_reverse n h hd j r x
      have hrev' : d j r 0 a + d j r a 0 = 0 := by
        simpa [hxi, hxj] using hrev
      have hcoord := firstDifference_colorKernel_coordinate_reverse n h hd r j x
      have hcoord' : d r j a 0 = d j r 0 a := by
        simpa [hxi, hxj] using hcoord
      simp [u, ha, Ne.symm hij]
      linarith [hrev', hcoord']
    · by_cases hjr : j = r
      · subst j
        simp [u, hir, ha]
      · obtain ⟨l, hli, hlj, hlr⟩ := hfourth i j r hij hir hjr
        have hc := firstDifference_colorKernel_coordinate_cocycle n hn h hd i j r l
          hij hir hli.symm hjr hlj.symm hlr.symm a ha
        simp [u, hir, hjr, ha]
        linarith [hc]
  have hfull : ∀ i j : Fin (6 * n), i ≠ j → ∀ a b : Fin 3, a ≠ b →
      d i j a b = (u i a - u j a) - (u i b - u j b) := by
    intro i j hij a b hab
    obtain ⟨k, hki, hkj⟩ := hthird i j hij
    obtain ⟨l, hli, hlj, hlk⟩ := hfourth i j k hij hki.symm hkj.symm
    obtain ⟨v, hv⟩ := firstDifference_colorKernel_color_coboundary n hn h hd i j k l
      hij hki.symm hli.symm hkj.symm hlj.symm hlk.symm
    by_cases ha0 : a = 0
    · subst a
      have hb0 : b ≠ 0 := by
        intro hb
        exact hab hb.symm
      have hvab := hv 0 b hab
      have hvba := hv b 0 hb0
      have hzb := hzero i j hij b hb0
      have hui0 : u i 0 = 0 := by simp [u]
      have huj0 : u j 0 = 0 := by simp [u]
      rw [hui0, huj0]
      linarith [hvab, hvba, hzb]
    · by_cases hb0 : b = 0
      · subst b
        have hva0 := hv a 0 hab
        have hv0a := hv 0 a hab.symm
        have hza := hzero i j hij a ha0
        have hui0 : u i 0 = 0 := by simp [u]
        have huj0 : u j 0 = 0 := by simp [u]
        rw [hui0, huj0]
        linarith [hva0, hv0a, hza]
      · have hvab := hv a b hab
        have hva0 := hv a 0 ha0
        have hvb0 := hv b 0 hb0
        have hza := hzero i j hij a ha0
        have hzb := hzero i j hij b hb0
        linarith [hvab, hva0, hvb0, hza, hzb]
  refine ⟨u, ?_⟩
  intro i j hij a b hab
  have h := hfull i j hij a b hab
  linarith [h]

/-- `h` has degree at most one on `V_n`: `h(x) = c + Σ_i u_i(x_i)` for a constant `c` and
functions `u_i : Fin 3 → ℝ`. -/
def MultiSliceDegreeLeOne {n : ℕ} (h : MultiSlice n → ℝ) : Prop :=
  ∃ (c : ℝ) (u : Fin (6 * n) → Fin 3 → ℝ),
    ∀ x : MultiSlice n, h x = c + ∑ i, u i (x.1 i)

/-- If every mixed difference of two disjoint transpositions `(i j)`, `(k l)` vanishes at every `x`
with `x_k ≠ x_l`, then `h` has degree at most one (`n ≥ 2`). This is the step
`ker B ⊆ L_1` of the kernel isolation, after the triangle trades express each mixed difference
through `B`. -/
theorem degree_le_one_of_disjointExchange_zero (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ)
    (hzero : ∀ i j k l : Fin (6 * n), i ≠ j → k ≠ l →
        ({i, j} : Finset (Fin (6 * n))) ∩ {k, l} = ∅ →
        ∀ x : MultiSlice n, x.1 k ≠ x.1 l →
          h x - h (coordAct n (Equiv.swap i j) x) -
              h (coordAct n (Equiv.swap k l) x) +
              h (coordAct n (Equiv.swap k l)
                (coordAct n (Equiv.swap i j) x)) = 0) :
    MultiSliceDegreeLeOne h := by
  classical
  obtain ⟨d, hd⟩ := exists_firstDifference_colorKernel n h hzero
  obtain ⟨u, hu⟩ := firstDifference_colorKernel_coordinate_coboundary n (by omega) h hd
  let residual : MultiSlice n → ℝ := fun x => h x - ∑ i, u i (x.1 i)
  have hsum_swap : ∀ (i j : Fin (6 * n)) (x : MultiSlice n), i ≠ j →
      (∑ q, u q (x.1 q)) -
          ∑ q, u q ((coordAct n (Equiv.swap i j) x).1 q) =
        u i (x.1 i) + u j (x.1 j) - u i (x.1 j) - u j (x.1 i) := by
    intro i j x hij
    let S : Finset (Fin (6 * n)) := (Finset.univ.erase i).erase j
    have hj : j ∈ (Finset.univ : Finset (Fin (6 * n))).erase i := by
      simp [Ne.symm hij]
    have hcomp :
        (∑ q ∈ S, u q (x.1 q)) =
          ∑ q ∈ S, u q ((coordAct n (Equiv.swap i j) x).1 q) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : q ∈ (Finset.univ.erase i).erase j := by
        simpa [S] using hq
      rcases Finset.mem_erase.mp hq' with ⟨hqj, hqi_mem⟩
      rcases Finset.mem_erase.mp hqi_mem with ⟨hqi, _⟩
      simp [coordAct, Equiv.swap_apply_of_ne_of_ne hqi hqj]
    have hsumx :
        (∑ q, u q (x.1 q)) =
          u i (x.1 i) + u j (x.1 j) + ∑ q ∈ S, u q (x.1 q) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [← Finset.sum_erase_add _ _ hj]
      dsimp [S]
      ring
    have hsumy :
        (∑ q, u q ((coordAct n (Equiv.swap i j) x).1 q)) =
          u i (x.1 j) + u j (x.1 i) +
            ∑ q ∈ S, u q ((coordAct n (Equiv.swap i j) x).1 q) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [← Finset.sum_erase_add _ _ hj]
      dsimp [S]
      rw [show (coordAct n (Equiv.swap i j) x).1 i = x.1 j by simp [coordAct],
        show (coordAct n (Equiv.swap i j) x).1 j = x.1 i by simp [coordAct]]
      ring
    rw [hsumx, hsumy, hcomp]
    ring
  have hres_swap : ∀ (i j : Fin (6 * n)) (x : MultiSlice n), i ≠ j →
      residual (coordAct n (Equiv.swap i j) x) = residual x := by
    intro i j x hij
    by_cases hsame : x.1 i = x.1 j
    · rw [coordAct_swap_self_of_eq n i j x hsame]
    · have hdiff := hd i j x
      have hpotential := hu i j hij (x.1 i) (x.1 j) hsame
      have hsum := hsum_swap i j x hij
      have hsum' :
          (∑ q, u q (x.1 q)) -
              ∑ q, u q ((coordAct n (Equiv.swap i j) x).1 q) =
            d i j (x.1 i) (x.1 j) := by
        calc
          (∑ q, u q (x.1 q)) -
                ∑ q, u q ((coordAct n (Equiv.swap i j) x).1 q) =
              u i (x.1 i) + u j (x.1 j) - u i (x.1 j) - u j (x.1 i) := hsum
          _ = d i j (x.1 i) (x.1 j) := hpotential.symm
      have hdiff' : h x - h (coordAct n (Equiv.swap i j) x) =
          d i j (x.1 i) (x.1 j) := by
        simpa [firstDifference] using hdiff
      change h (coordAct n (Equiv.swap i j) x) -
          ∑ q, u q ((coordAct n (Equiv.swap i j) x).1 q) =
        h x - ∑ q, u q (x.1 q)
      linarith [hdiff', hsum']
  have hres_perm : ∀ (τ : Equiv.Perm (Fin (6 * n))) (x : MultiSlice n),
      residual (coordAct n τ x) = residual x := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on' with
    | one =>
        intro x
        have hact : coordAct n (1 : Equiv.Perm (Fin (6 * n))) x = x := by
          apply Subtype.ext
          funext q
          change x.1 ((1 : Equiv.Perm (Fin (6 * n))).symm q) = x.1 q
          have hq : (1 : Equiv.Perm (Fin (6 * n))).symm q = q := by
            change q = q
            rfl
          rw [hq]
        rw [hact]
    | @mul_swap τ a b hab ih =>
        intro x
        have hfun :
            coordAct n (τ * Equiv.swap a b) x =
              coordAct n τ (coordAct n (Equiv.swap a b) x) := by
          have hperm : (τ * Equiv.swap a b).symm =
              (Equiv.swap a b).symm * τ.symm := by
            change (τ * Equiv.swap a b)⁻¹ =
              (Equiv.swap a b)⁻¹ * τ⁻¹
            exact mul_inv_rev τ (Equiv.swap a b)
          apply Subtype.ext
          funext q
          change x.1 ((τ * Equiv.swap a b).symm q) =
            x.1 ((Equiv.swap a b).symm (τ.symm q))
          rw [hperm]
          simp [Equiv.Perm.mul_apply]
        change residual (coordAct n (τ * Equiv.swap a b) x) = residual x
        rw [hfun]
        exact (ih (coordAct n (Equiv.swap a b) x)).trans
          (hres_swap a b x hab)
  have hres_eq : ∀ {x y : MultiSlice n}, residual x = residual y := by
    intro x y
    let τ := coordinatePerm n x y
    have hτ : coordAct n τ x = y := by
      apply Subtype.ext
      funext q
      exact coordinatePerm_color n x y q
    have hperm := hres_perm τ x
    rw [hτ] at hperm
    exact hperm.symm
  let x₀ := balancedWord n (by omega)
  let c : ℝ := residual x₀
  refine ⟨c, u, ?_⟩
  intro x
  have hconst := hres_eq (x := x) (y := x₀)
  change h x = residual x₀ + ∑ i, u i (x.1 i)
  dsimp [residual] at hconst
  linarith [hconst]

/-- **Exact kernel isolation** (Section 2): for `n ≥ 2`, `ker B = L_1`, i.e. `h` vanishes on
every triangle sum `(Bh)(C)` exactly when `h ∈ degreeOneSpace n`. -/
theorem kernel_triangleIncidence_eq_degreeOneSpace (n : ℕ) (hn : 2 ≤ n) :
    {h : MultiSlice n → ℝ | ∀ C : Triangle n, triangleIncidence n h C = 0} =
      {h : MultiSlice n → ℝ | h ∈ degreeOneSpace n} := by
  apply Set.Subset.antisymm
  · intro h hh
    change ∀ C : Triangle n, triangleIncidence n h C = 0 at hh
    have hzero : ∀ i j k l : Fin (6 * n), i ≠ j → k ≠ l →
        ({i, j} : Finset (Fin (6 * n))) ∩ {k, l} = ∅ →
        ∀ x : MultiSlice n, x.1 k ≠ x.1 l →
          h x - h (coordAct n (Equiv.swap i j) x) -
              h (coordAct n (Equiv.swap k l) x) +
              h (coordAct n (Equiv.swap k l)
                (coordAct n (Equiv.swap i j) x)) = 0 := by
      intro i j k l hij hkl hdisj x hxkl
      have hdisj' : ∀ q : Fin (6 * n), q ∈ ({i, j} : Finset (Fin (6 * n))) →
          q ∈ ({k, l} : Finset (Fin (6 * n))) → False := by
        intro q hqi hqkl
        have hq : q ∈ ({i, j} : Finset (Fin (6 * n))) ∩ {k, l} :=
          Finset.mem_inter.mpr ⟨hqi, hqkl⟩
        simp [hdisj] at hq
      have hik : i ≠ k := by
        intro hik
        exact hdisj' i (by simp) (by simp [hik])
      have hil : i ≠ l := by
        intro hil
        exact hdisj' i (by simp) (by simp [hil])
      have hjk : j ≠ k := by
        intro hjk
        exact hdisj' j (by simp) (by simp [hjk])
      have hjl : j ≠ l := by
        intro hjl
        exact hdisj' j (by simp) (by simp [hjl])
      by_cases hxij : x.1 i = x.1 j
      · rw [coordAct_swap_self_of_eq n i j x hxij]
        ring
      · exact kernel_disjoint_exchange n hn h hh x i j k l hij hik hil hjk hjl hkl hxij hxkl
    obtain ⟨c, u, hrepr⟩ := degree_le_one_of_disjointExchange_zero n hn h hzero
    let g : MultiSlice n → ℝ :=
      ∑ i : Fin (6 * n), ∑ a : Fin 3, u i a • coordIndicator n i a
    have hg : g ∈ degreeOneSpace n := by
      dsimp [g]
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.sum_mem
      intro a ha
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, a), rfl⟩)
    have hcoord_eval : ∀ (i : Fin (6 * n)) (x : MultiSlice n),
        (∑ a : Fin 3, u i a * coordIndicator n i a x) =
          u i (x.1 i) - (1 / 3 : ℝ) * ∑ a : Fin 3, u i a := by
      intro i x
      unfold coordIndicator
      calc
        (∑ a : Fin 3, u i a *
            ((if x.1 i = a then (1 : ℝ) else 0) - 1 / 3)) =
            ∑ a : Fin 3,
              (u i a * (if x.1 i = a then (1 : ℝ) else 0) -
                u i a * (1 / 3 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro a ha
          ring
        _ = (∑ a : Fin 3, u i a * (if x.1 i = a then (1 : ℝ) else 0)) -
              ∑ a : Fin 3, u i a * (1 / 3 : ℝ) := by
          rw [Finset.sum_sub_distrib]
        _ = u i (x.1 i) - (1 / 3 : ℝ) * ∑ a : Fin 3, u i a := by
          have hbool :
              (∑ a : Fin 3, u i a * (if x.1 i = a then (1 : ℝ) else 0)) =
                u i (x.1 i) := by
            calc
              (∑ a : Fin 3, u i a * (if x.1 i = a then (1 : ℝ) else 0)) =
                  ∑ a : Fin 3, (if x.1 i = a then (1 : ℝ) else 0) * u i a := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    ring
              _ = u i (x.1 i) := by
                simp
          rw [hbool, ← Finset.sum_mul]
          ring
    have hgeval : ∀ x : MultiSlice n,
        g x = ∑ i, u i (x.1 i) -
          (1 / 3 : ℝ) * ∑ i, ∑ a : Fin 3, u i a := by
      intro x
      dsimp [g]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (∑ i, ∑ a : Fin 3, u i a * coordIndicator n i a x) =
            ∑ i, (u i (x.1 i) - (1 / 3 : ℝ) * ∑ a : Fin 3, u i a) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hcoord_eval i x
        _ = ∑ i, u i (x.1 i) -
              (1 / 3 : ℝ) * ∑ i, ∑ a : Fin 3, u i a := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    let C : Triangle n := canonicalTriangle n (by omega)
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hCeq⟩ :=
      Finset.card_eq_three.mp C.2.1
    have hx₁C : x₁ ∈ C.1 := by rw [hCeq]; simp
    have hx₂C : x₂ ∈ C.1 := by rw [hCeq]; simp
    have hx₃C : x₃ ∈ C.1 := by rw [hCeq]; simp
    have h12edge := C.2.2 x₁ hx₁C x₂ hx₂C h12
    have h13edge := C.2.2 x₁ hx₁C x₃ hx₃C h13
    have h23edge := C.2.2 x₂ hx₂C x₃ hx₃C h23
    have hcoord_sum : ∀ i : Fin (6 * n),
        u i (x₁.1 i) + u i (x₂.1 i) + u i (x₃.1 i) = ∑ a : Fin 3, u i a := by
      intro i
      let S : Finset (MultiSlice n) := {x₁, x₂, x₃}
      let f : MultiSlice n → Fin 3 := fun x => x.1 i
      have hinj : Set.InjOn f (↑S) := by
        intro x hx y hy hxy
        by_contra hne
        have hxC : x ∈ C.1 := by
          rw [hCeq]
          simpa [S] using hx
        have hyC : y ∈ C.1 := by
          rw [hCeq]
          simpa [S] using hy
        exact (isBKMEdge_ne_coord (C.2.2 x hxC y hyC hne) i) hxy
      have himage : Finset.image f S = (Finset.univ : Finset (Fin 3)) := by
        apply Finset.eq_univ_of_card
        calc
          (Finset.image f S).card = S.card := Finset.card_image_iff.mpr hinj
          _ = 3 := by simp [S, h12, h13, h23]
          _ = Fintype.card (Fin 3) := by simp
      have hsum := Finset.sum_image (s := S) (g := f)
        (f := fun a : Fin 3 => u i a) hinj
      rw [himage] at hsum
      simpa [S, h12, h13, h23, add_assoc] using hsum.symm
    have hsumrepr :
        h x₁ + h x₂ + h x₃ =
          3 * c + ∑ i, (u i (x₁.1 i) + u i (x₂.1 i) + u i (x₃.1 i)) := by
      rw [hrepr x₁, hrepr x₂, hrepr x₃]
      calc
        (c + ∑ i, u i (x₁.1 i)) + (c + ∑ i, u i (x₂.1 i)) +
              (c + ∑ i, u i (x₃.1 i)) =
            3 * c + ((∑ i, u i (x₁.1 i)) + (∑ i, u i (x₂.1 i)) +
              ∑ i, u i (x₃.1 i)) := by ring
        _ = 3 * c + ∑ i, (u i (x₁.1 i) + u i (x₂.1 i) + u i (x₃.1 i)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcoord_total :
        ∑ i, (u i (x₁.1 i) + u i (x₂.1 i) + u i (x₃.1 i)) =
          ∑ i, ∑ a : Fin 3, u i a := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hcoord_sum i
    have htriangle : h x₁ + h x₂ + h x₃ = 0 := by
      have htriangle' := hh C
      rw [triangleIncidence, hCeq] at htriangle'
      simpa [Finset.sum_insert, h12, h13, h23, add_assoc] using htriangle'
    have hcenter : 3 * c + ∑ i, ∑ a : Fin 3, u i a = 0 := by
      linarith [htriangle, hsumrepr, hcoord_total]
    have hEq : h = g := by
      funext x
      rw [hgeval x]
      linarith [hrepr x, hcenter]
    change h ∈ degreeOneSpace n
    rw [hEq]
    exact hg
  · intro h hh
    exact degreeOneSpace_subset_kernel_triangleIncidence n hh

lemma incident_card_coordAct (n : ℕ) (x y : MultiSlice n)
    (τ : Equiv.Perm (Fin (6 * n))) (hxy : coordAct n τ x = y) :
    (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card =
      (Finset.univ.filter (fun C : Triangle n => y ∈ C.1)).card := by
  classical
  apply Finset.card_bij
    (s := (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)))
    (t := (Finset.univ.filter (fun C : Triangle n => y ∈ C.1)))
    (fun C _ => triangleEquiv n τ C)
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    apply Finset.mem_image.mpr
    exact ⟨x, hC, hxy⟩
  · intro C₁ hC₁ C₂ hC₂ heq
    exact (triangleEquiv n τ).injective heq
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
    let C := (triangleEquiv n τ).symm D
    have hCmem : x ∈ C.1 := by
      change x ∈ Finset.image (coordActEquiv n τ.symm) D.1
      apply Finset.mem_image.mpr
      refine ⟨y, hD, ?_⟩
      change coordAct n τ.symm y = x
      rw [← hxy]
      apply Subtype.ext
      funext i
      dsimp [coordAct]
      simp
    refine ⟨C, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCmem⟩
    · exact (triangleEquiv n τ).apply_symm_apply D

lemma coordAct_coordinatePerm (n : ℕ) (x y : MultiSlice n) :
    coordAct n (coordinatePerm n x y) x = y := by
  apply Subtype.ext
  funext i
  change x.1 ((coordinatePerm n x y).symm i) = y.1 i
  exact coordinatePerm_color n x y i

lemma incident_card_eq (n : ℕ) (x y : MultiSlice n) :
    (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card =
      (Finset.univ.filter (fun C : Triangle n => y ∈ C.1)).card := by
  exact incident_card_coordAct n x y (coordinatePerm n x y)
    (coordAct_coordinatePerm n x y)

lemma sum_triangleCount_eq_sum_incident (n : ℕ) (A : Finset (MultiSlice n)) :
    ∑ C : Triangle n, triangleCount n A C =
      ∑ x ∈ A, (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card := by
  classical
  calc
    ∑ C : Triangle n, triangleCount n A C =
        ∑ C : Triangle n, ∑ x ∈ A, if x ∈ C.1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro C hC
      have hinter : A ∩ C.1 = A.filter (fun x => x ∈ C.1) := by
        ext x
        simp
      rw [triangleCount, hinter, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ x ∈ A, ∑ C : Triangle n, if x ∈ C.1 then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ x ∈ A, (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_boole]
      simp

lemma sum_triangleCount_eq_card_mul_incident (n : ℕ) (A : Finset (MultiSlice n)) (t : ℕ)
    (hinc : ∀ x : MultiSlice n,
      (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card = t) :
    ∑ C : Triangle n, triangleCount n A C = A.card * t := by
  rw [sum_triangleCount_eq_sum_incident]
  simp_rw [hinc]
  simp

lemma triangle_card_mul_three_eq_vertex_card_mul_incident (n : ℕ) (t : ℕ)
    (hinc : ∀ x : MultiSlice n,
      (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card = t) :
    (Finset.univ : Finset (Triangle n)).card * 3 =
      (Finset.univ : Finset (MultiSlice n)).card * t := by
  have h := sum_triangleCount_eq_sum_incident n
    (Finset.univ : Finset (MultiSlice n))
  have hleft :
      ∑ C : Triangle n, triangleCount n (Finset.univ : Finset (MultiSlice n)) C =
        (Finset.univ : Finset (Triangle n)).card * 3 := by
    calc
      ∑ C : Triangle n, triangleCount n (Finset.univ : Finset (MultiSlice n)) C =
          ∑ C : Triangle n, 3 := by
            apply Finset.sum_congr rfl
            intro C hC
            simp [triangleCount, C.2.1]
      _ = (Finset.univ : Finset (Triangle n)).card * 3 := by simp
  have hright :
      ∑ x ∈ (Finset.univ : Finset (MultiSlice n)),
        (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card =
        (Finset.univ : Finset (MultiSlice n)).card * t := by
    simp_rw [hinc]
    simp
  rw [hleft, hright] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **The triangle identity**: `⟨h,(T_n + I/2)h⟩ = (1/6) E_C[(Σ_{x∈C} h(x))^2]`, i.e.
`B*B = 6(T_n + I/2)` for the normalized inner products on `V_n` and `Tcal_n`.

Consequences: `T_n + I/2 ⪰ 0` (`innerProd_walkOp_add_half_nonneg`; the right side is an average
of squares) and, for `n ≥ 2`, `ker B = E_{-1/2}(T_n) = L_1`
(`kernel_triangleIncidence_eq_degreeOneSpace`). -/
theorem triangleIdentity (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ) :
    innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h
      = (1 / 6) * Probability.avg (fun C : Triangle n => (triangleIncidence n h C) ^ 2) := by
  classical
  let x₀ := balancedWord n hn
  let t := (Finset.univ.filter (fun C : Triangle n => x₀ ∈ C.1)).card
  let d := (neighbors n x₀).card
  have hneighbor_card_eq (x y : MultiSlice n) :
      (neighbors n x).card = (neighbors n y).card := by
    let τ := coordinatePerm n x y
    have hact : coordAct n τ x = y := coordAct_coordinatePerm n x y
    apply Finset.card_bij (s := neighbors n x) (t := neighbors n y)
      (fun u _ => coordAct n τ u)
    · intro u hu
      simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hu' := (isBKMEdge_coordAct_iff n τ x u).2 hu
      simpa [hact] using hu'
    · intro u hu v hv huv
      exact (coordActEquiv n τ).injective huv
    · intro v hv
      simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      let u := coordAct n τ.symm v
      have hact' : coordAct n τ.symm y = x := by
        change (coordActEquiv n τ).symm y = x
        rw [← hact]
        exact (coordActEquiv n τ).symm_apply_apply x
      have hv' := (isBKMEdge_coordAct_iff n τ.symm y v).2 hv
      have hu : u ∈ neighbors n x := by
        simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [u, hact'] using hv'
      refine ⟨u, hu, ?_⟩
      exact (coordActEquiv n τ).apply_symm_apply v
  have hinc : ∀ x : MultiSlice n,
      (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card = t := by
    intro x
    exact (incident_card_eq n x₀ x).symm
  have hdeg : ∀ x : MultiSlice n, (neighbors n x).card = d := by
    intro x
    exact (hneighbor_card_eq x x₀).trans rfl
  have htriangle_offdiag_count (C : Triangle n) :
      (∑ x ∈ C.1, ∑ y ∈ C.1,
        if x ≠ y then (1 : ℝ) else 0) = 6 := by
    have hinner : ∀ x ∈ C.1,
        (∑ y ∈ C.1, if x ≠ y then (1 : ℝ) else 0) = 2 := by
      intro x hx
      have hcard : (C.1.erase x).card = 2 := by
        calc
          (C.1.erase x).card = C.1.card - 1 := Finset.card_erase_of_mem hx
          _ = 2 := by simp [C.2.1]
      have hset : C.1.filter (fun y => x ≠ y) = C.1.erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hys, hxy⟩
          exact ⟨fun hyx => hxy hyx.symm, hys⟩
        · rintro ⟨hyx, hys⟩
          exact ⟨hys, fun hxy => hyx hxy.symm⟩
      rw [Finset.sum_ite, hset]
      simp [hcard]
    calc
      (∑ x ∈ C.1, ∑ y ∈ C.1, if x ≠ y then (1 : ℝ) else 0) =
          ∑ x ∈ C.1, (2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hinner x hx
      _ = 6 := by
        norm_num [Finset.sum_const, C.2.1]
  have htriangle :
      (∑ C : Triangle n, ∑ x ∈ C.1, ∑ y ∈ C.1,
        if x ≠ y then (1 : ℝ) else 0) =
        (Fintype.card (Triangle n) : ℝ) * 6 := by
    calc
      _ = ∑ C : Triangle n, (6 : ℝ) := by
        apply Finset.sum_congr rfl
        intro C hC
        exact htriangle_offdiag_count C
      _ = _ := by simp
  have hneighbor_sum_count (x : MultiSlice n) :
      (∑ y : MultiSlice n,
        if IsBKMEdge n x.1 y.1 then (1 : ℝ) else 0) = (neighbors n x).card := by
    unfold neighbors
    rw [Finset.card_filter]
    simp
  have hneighbor :
      (∑ x : MultiSlice n, ∑ y : MultiSlice n,
        if IsBKMEdge n x.1 y.1 then (1 : ℝ) else 0) =
        (Fintype.card (MultiSlice n) : ℝ) * (d : ℝ) := by
    calc
      _ = ∑ x : MultiSlice n, ((neighbors n x).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hneighbor_sum_count x
      _ = ∑ x : MultiSlice n, (d : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hdeg x]
      _ = _ := by simp
  have hpair :
      (∑ C : Triangle n, ∑ x ∈ C.1, ∑ y ∈ C.1,
        if x ≠ y then (1 : ℝ) else 0) =
        (∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if IsBKMEdge n x.1 y.1 then (1 : ℝ) else 0) := by
    simpa using triangleOffDiagonal_reindex n hn (fun _ => (1 : ℝ))
  have hcounts :
      (Fintype.card (MultiSlice n) : ℝ) * (d : ℝ) =
        6 * (Fintype.card (Triangle n) : ℝ) := by
    calc
      (Fintype.card (MultiSlice n) : ℝ) * (d : ℝ) =
          ∑ x : MultiSlice n, ∑ y : MultiSlice n,
            if IsBKMEdge n x.1 y.1 then (1 : ℝ) else 0 := hneighbor.symm
      _ = ∑ C : Triangle n, ∑ x ∈ C.1, ∑ y ∈ C.1,
            if x ≠ y then (1 : ℝ) else 0 := hpair.symm
      _ = (Fintype.card (Triangle n) : ℝ) * 6 := htriangle
      _ = 6 * (Fintype.card (Triangle n) : ℝ) := by ring
  have hincidenceNat := triangle_card_mul_three_eq_vertex_card_mul_incident n t hinc
  have hVt :
      (Fintype.card (MultiSlice n) : ℝ) * (t : ℝ) =
        3 * (Fintype.card (Triangle n) : ℝ) := by
    have hcast :
        (Fintype.card (Triangle n) : ℝ) * 3 =
          (Fintype.card (MultiSlice n) : ℝ) * (t : ℝ) := by
      exact_mod_cast hincidenceNat
    calc
      (Fintype.card (MultiSlice n) : ℝ) * (t : ℝ) =
          (Fintype.card (Triangle n) : ℝ) * 3 := hcast.symm
      _ = 3 * (Fintype.card (Triangle n) : ℝ) := by ring
  have hVpos : 0 < (Fintype.card (MultiSlice n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x₀⟩)
  have hTpos : 0 < (Fintype.card (Triangle n) : ℝ) := by
    exact_mod_cast triangle_card_pos n hn
  have hdt : (d : ℝ) = 2 * (t : ℝ) := by
    apply mul_left_cancel₀ (ne_of_gt hVpos)
    calc
      (Fintype.card (MultiSlice n) : ℝ) * (d : ℝ) =
          6 * (Fintype.card (Triangle n) : ℝ) := hcounts
      _ = 2 * (3 * (Fintype.card (Triangle n) : ℝ)) := by ring
      _ = 2 * ((Fintype.card (MultiSlice n) : ℝ) * (t : ℝ)) := by rw [hVt]
      _ = (Fintype.card (MultiSlice n) : ℝ) * (2 * (t : ℝ)) := by ring
  have hdpos : 0 < d := by
    have hmem : canonicalNeighbor n hn ∈ neighbors n x₀ := by
      unfold neighbors
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        balancedWord_canonicalNeighbor_edge n hn⟩
    have hpos : 0 < (neighbors n x₀).card :=
      Finset.card_pos.mpr ⟨canonicalNeighbor n hn, hmem⟩
    simpa [d] using hpos
  have hsum_mem (s : Finset (MultiSlice n)) (f : MultiSlice n → ℝ) :
      (∑ x ∈ s, f x) = ∑ x : MultiSlice n, if x ∈ s then f x else 0 := by
    have hset : s = (Finset.univ : Finset (MultiSlice n)).filter (fun x => x ∈ s) := by
      ext x
      simp
    calc
      (∑ x ∈ s, f x) =
          ∑ x ∈ (Finset.univ : Finset (MultiSlice n)).filter (fun x => x ∈ s), f x := by
            nth_rewrite 1 [hset]
            rfl
      _ = ∑ x : MultiSlice n, if x ∈ s then f x else 0 := by
        rw [Finset.sum_filter]
  have hsingle (x : MultiSlice n) (q : ℝ) :
      (∑ C : Triangle n, if x ∈ C.1 then q else 0) =
        q * (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card := by
    calc
      (∑ C : Triangle n, if x ∈ C.1 then q else 0) =
          q * ∑ C : Triangle n, if x ∈ C.1 then 1 else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro C hC
        by_cases hx : x ∈ C.1 <;> simp [hx]
      _ = _ := by
        congr 1
        rw [Finset.card_filter]
        simp
  have hsum_ne_eq_erase (s : Finset (MultiSlice n)) (x : MultiSlice n)
      (f : MultiSlice n → ℝ) :
      (∑ y ∈ s, if x ≠ y then f y else 0) = ∑ y ∈ s.erase x, f y := by
    rw [Finset.sum_ite]
    have hset : s.filter (fun y => x ≠ y) = s.erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hys, hxy⟩
        exact ⟨fun hyx => hxy hyx.symm, hys⟩
      · rintro ⟨hyx, hys⟩
        exact ⟨hys, fun hxy => hyx hxy.symm⟩
    rw [hset]
    simp
  have hsquare_split (s : Finset (MultiSlice n)) (f : MultiSlice n → ℝ) :
      (∑ x ∈ s, f x) ^ 2 =
        ∑ x ∈ s, f x ^ 2 +
          ∑ x ∈ s, ∑ y ∈ s, if x ≠ y then (f x * f y) else 0 := by
    have hinner (x : MultiSlice n) (hx : x ∈ s) :
        (∑ y ∈ s, f x * f y) =
          f x ^ 2 + ∑ y ∈ s, if x ≠ y then (f x * f y) else 0 := by
      rw [hsum_ne_eq_erase s x (fun y => f x * f y)]
      rw [← Finset.add_sum_erase s (fun y => f x * f y) hx]
      ring
    calc
      (∑ x ∈ s, f x) ^ 2 =
          (∑ x ∈ s, f x) * (∑ y ∈ s, f y) := by ring
      _ = ∑ x ∈ s, ∑ y ∈ s, f x * f y := by
        rw [Finset.sum_mul_sum]
      _ = ∑ x ∈ s,
          (f x ^ 2 + ∑ y ∈ s, if x ≠ y then (f x * f y) else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hinner x hx
      _ = ∑ x ∈ s, f x ^ 2 +
          ∑ x ∈ s, ∑ y ∈ s, if x ≠ y then (f x * f y) else 0 := by
        rw [Finset.sum_add_distrib]
  have hIncSquare :
      (∑ C : Triangle n, (triangleIncidence n h C) ^ 2) =
        (∑ C : Triangle n, ∑ x ∈ C.1, h x ^ 2) +
          (∑ C : Triangle n, ∑ x ∈ C.1, ∑ y ∈ C.1,
            if x ≠ y then (h x * h y) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    unfold triangleIncidence
    exact hsquare_split C.1 h
  have hDiag :
      (∑ C : Triangle n, ∑ x ∈ C.1, h x ^ 2) =
        (t : ℝ) * ∑ x : MultiSlice n, h x ^ 2 := by
    calc
      _ = ∑ C : Triangle n, ∑ x : MultiSlice n,
            if x ∈ C.1 then h x ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro C hC
        exact hsum_mem C.1 (fun x => h x ^ 2)
      _ = ∑ x : MultiSlice n, ∑ C : Triangle n,
            if x ∈ C.1 then h x ^ 2 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ x : MultiSlice n,
            h x ^ 2 * (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hsingle x (h x ^ 2)
      _ = ∑ x : MultiSlice n, h x ^ 2 * (t : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hinc x]
      _ = (t : ℝ) * ∑ x : MultiSlice n, h x ^ 2 := by
        calc
          (∑ x : MultiSlice n, h x ^ 2 * (t : ℝ)) =
              (∑ x : MultiSlice n, h x ^ 2) * (t : ℝ) := by
                symm
                exact Finset.sum_mul _ _ _
          _ = _ := by ring
  have hSquare :
      (∑ C : Triangle n, (triangleIncidence n h C) ^ 2) =
        (t : ℝ) * ∑ x : MultiSlice n, h x ^ 2 +
          ∑ x : MultiSlice n, ∑ y : MultiSlice n,
            if IsBKMEdge n x.1 y.1 then (h x * h y) else 0 := by
    rw [hIncSquare, hDiag, triangleOffDiagonal_reindex n hn h]
  have havgOn (x : MultiSlice n) :
      Probability.avgOn (neighbors n x) h =
        (∑ y ∈ neighbors n x, h y) / (d : ℝ) := by
    unfold Probability.avgOn
    simp [hdeg x, Nat.ne_of_gt hdpos]
  have hneighborSum (x : MultiSlice n) :
      (∑ y ∈ neighbors n x, h y) =
        ∑ y : MultiSlice n, if IsBKMEdge n x.1 y.1 then h y else 0 := by
    unfold neighbors
    rw [Finset.sum_filter]
  have hEwalk :
      (∑ x : MultiSlice n, h x * Probability.avgOn (neighbors n x) h) =
        (∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if IsBKMEdge n x.1 y.1 then (h x * h y) else 0) / (d : ℝ) := by
    calc
      _ = ∑ x : MultiSlice n,
          h x * ((∑ y ∈ neighbors n x, h y) / (d : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [havgOn x]
      _ = ∑ x : MultiSlice n,
          h x * ((∑ y : MultiSlice n,
            if IsBKMEdge n x.1 y.1 then h y else 0) / (d : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hneighborSum x]
      _ = ∑ x : MultiSlice n,
          (h x * (∑ y : MultiSlice n,
            if IsBKMEdge n x.1 y.1 then h y else 0)) / (d : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = (∑ x : MultiSlice n,
          h x * (∑ y : MultiSlice n,
            if IsBKMEdge n x.1 y.1 then h y else 0)) / (d : ℝ) := by
        simp only [div_eq_mul_inv]
        rw [Finset.sum_mul]
      _ = (∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if IsBKMEdge n x.1 y.1 then (h x * h y) else 0) / (d : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        calc
          h x * (∑ y : MultiSlice n,
              if IsBKMEdge n x.1 y.1 then h y else 0) =
              ∑ y : MultiSlice n,
                h x * (if IsBKMEdge n x.1 y.1 then h y else 0) := by
                  rw [Finset.mul_sum]
          _ = ∑ y : MultiSlice n,
              if IsBKMEdge n x.1 y.1 then (h x * h y) else 0 := by
                apply Finset.sum_congr rfl
                intro y hy
                by_cases he : IsBKMEdge n x.1 y.1 <;> simp [he]
  have hIpWalk :
      innerProd n h (walkOp n h) =
        (∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if IsBKMEdge n x.1 y.1 then (h x * h y) else 0) /
          ((Fintype.card (MultiSlice n) : ℝ) * (d : ℝ)) := by
    unfold innerProd Probability.avg walkOp
    rw [hEwalk]
    ring
  have hIpSelf :
      innerProd n h h =
        (∑ x : MultiSlice n, h x ^ 2) / (Fintype.card (MultiSlice n) : ℝ) := by
    unfold innerProd Probability.avg
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hAvgTri :
      Probability.avg (fun C : Triangle n => (triangleIncidence n h C) ^ 2) =
        ((t : ℝ) * ∑ x : MultiSlice n, h x ^ 2 +
          ∑ x : MultiSlice n, ∑ y : MultiSlice n,
            if IsBKMEdge n x.1 y.1 then (h x * h y) else 0) /
          (Fintype.card (Triangle n) : ℝ) := by
    unfold Probability.avg
    rw [hSquare]
  rw [hIpWalk, hIpSelf, hAvgTri]
  have hEden :
      (∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if IsBKMEdge n x.1 y.1 then (h x * h y) else 0) /
          ((Fintype.card (MultiSlice n) : ℝ) * (d : ℝ)) =
        (∑ x : MultiSlice n, ∑ y : MultiSlice n,
          if IsBKMEdge n x.1 y.1 then (h x * h y) else 0) /
          (6 * (Fintype.card (Triangle n) : ℝ)) := by
    rw [hcounts]
  have hSden :
      (1 / 2) * ((∑ x : MultiSlice n, h x ^ 2) /
        (Fintype.card (MultiSlice n) : ℝ)) =
        ((t : ℝ) * ∑ x : MultiSlice n, h x ^ 2) /
          (6 * (Fintype.card (Triangle n) : ℝ)) := by
    field_simp [ne_of_gt hVpos, ne_of_gt hTpos]
    calc
      (∑ x : MultiSlice n, h x ^ 2) * 6 *
          (Fintype.card (Triangle n) : ℝ) =
          (∑ x : MultiSlice n, h x ^ 2) *
            (2 * (3 * (Fintype.card (Triangle n) : ℝ))) := by ring
      _ = (∑ x : MultiSlice n, h x ^ 2) *
          (2 * ((Fintype.card (MultiSlice n) : ℝ) * (t : ℝ))) := by rw [hVt]
      _ = (2 * (∑ x : MultiSlice n, h x ^ 2)) *
          (Fintype.card (MultiSlice n) : ℝ) * (t : ℝ) := by ring
  rw [hEden, hSden]
  ring

/-- **`T_n + I/2` is positive semidefinite.**

Immediate from `triangleIdentity`: the right side is `(1/6)` times an average of squares. -/
theorem innerProd_walkOp_add_half_nonneg (n : ℕ) (hn : 1 ≤ n) (h : MultiSlice n → ℝ) :
    0 ≤ innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h := by
  rw [triangleIdentity n hn h]
  apply mul_nonneg (by norm_num)
  unfold Probability.avg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun C _ => sq_nonneg _)
  · exact Nat.cast_nonneg _

/-- **Dictators attain the minimum eigenvalue `-1/2`.**

The centered dictator functions `coordIndicator n i a` saturate
`innerProd_walkOp_add_half_nonneg`, i.e. `⟨h, T_n h⟩ = -(1/2)⟨h,h⟩` for `h = coordIndicator n i a`.
Combined with `innerProd_walkOp_add_half_nonneg` this gives `λ_min(T_n) = -1/2`. -/
theorem innerProd_walkOp_dictator_eq_neg_half (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (6 * n)) (a : Fin 3) :
    innerProd n (coordIndicator n i a) (walkOp n (coordIndicator n i a))
      = -(1 / 2) * innerProd n (coordIndicator n i a) (coordIndicator n i a) := by
  have htriangle_zero (C : Triangle n) :
      triangleIncidence n (coordIndicator n i a) C = 0 := by
    classical
    let f : MultiSlice n → Fin 3 := fun x => x.1 i
    have hinj : Set.InjOn f (↑C.1) := by
      intro x hx y hy hxy
      by_contra hne
      exact (isBKMEdge_ne_coord (C.2.2 x hx y hy hne) i) hxy
    have himage : Finset.image f C.1 = (Finset.univ : Finset (Fin 3)) := by
      apply Finset.eq_univ_of_card
      calc
        (Finset.image f C.1).card = C.1.card := Finset.card_image_iff.mpr hinj
        _ = 3 := C.2.1
        _ = Fintype.card (Fin 3) := by simp
    have ha_image : a ∈ Finset.image f C.1 := by
      rw [himage]
      simp
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha_image
    have hfilter :
        C.1.filter (fun y => y.1 i = a) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hya⟩
        have hxy : y = x := hinj hy hx (hya.trans hxa.symm)
        simp [hxy]
      · intro hy
        subst y
        exact ⟨hx, hxa⟩
    have hcount :
        (∑ y ∈ C.1, if y.1 i = a then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_boole, hfilter]
      simp
    unfold triangleIncidence coordIndicator
    rw [Finset.sum_sub_distrib, hcount]
    simp [C.2.1]
  have hsum :
      innerProd n (coordIndicator n i a) (walkOp n (coordIndicator n i a)) +
          (1 / 2) * innerProd n (coordIndicator n i a)
            (coordIndicator n i a) = 0 := by
    rw [triangleIdentity n hn (coordIndicator n i a)]
    unfold Probability.avg
    simp_rw [htriangle_zero]
    simp
  linarith

set_option maxHeartbeats 1000000 in
/-- **`μ(A) = (1/3) E_C[m_C]`.** -/
theorem measure_eq_avg_triangleCount (n : ℕ) (hn : 1 ≤ n) (A : Finset (MultiSlice n)) :
    measure n A = (1 / 3) * Probability.avg (fun C : Triangle n => (triangleCount n A C : ℝ)) := by
  classical
  let x₀ : MultiSlice n := balancedWord n hn
  let t : ℕ := (Finset.univ.filter (fun C : Triangle n => x₀ ∈ C.1)).card
  have hinc (x : MultiSlice n) :
      (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card = t := by
    change (Finset.univ.filter (fun C : Triangle n => x ∈ C.1)).card =
      (Finset.univ.filter (fun C : Triangle n => x₀ ∈ C.1)).card
    exact (incident_card_eq n x₀ x).symm
  have hnat : ∑ C : Triangle n, triangleCount n A C = A.card * t :=
    sum_triangleCount_eq_card_mul_incident n A t hinc
  have hsum :
      ∑ C : Triangle n, (triangleCount n A C : ℝ) = (A.card : ℝ) * (t : ℝ) := by
    exact_mod_cast hnat
  have hAll := triangle_card_mul_three_eq_vertex_card_mul_incident n t hinc
  have hAll' :
      (Fintype.card (Triangle n) : ℝ) * 3 =
        (Fintype.card (MultiSlice n) : ℝ) * (t : ℝ) := by
    exact_mod_cast hAll
  have htpos : 0 < t := by
    change 0 < (Finset.univ.filter (fun C : Triangle n => x₀ ∈ C.1)).card
    apply Finset.card_pos.mpr
    refine ⟨canonicalTriangle n hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (canonicalTriangle_mem n hn).1
  have hVpos : 0 < Fintype.card (MultiSlice n) := by
    rw [← Finset.card_univ]
    exact Finset.card_pos.mpr ⟨x₀, Finset.mem_univ _⟩
  have hTpos : 0 < Fintype.card (Triangle n) := triangle_card_pos n hn
  unfold measure Probability.avg
  rw [hsum]
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt htpos)
  have hV : (Fintype.card (MultiSlice n) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hVpos)
  have hT : (Fintype.card (Triangle n) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hTpos)
  field_simp
  nlinarith [hAll']

/-- **`e(A) = (1/6) E_C[m_C(m_C-1)]`**, where `e(A) = ⟨1_A, T_n 1_A⟩`. -/
theorem energy_eq_avg_triangleCount_mul_pred (n : ℕ) (hn : 1 ≤ n) (A : Finset (MultiSlice n)) :
    innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A))
      = (1 / 6) * Probability.avg
          (fun C : Triangle n => (triangleCount n A C : ℝ) * ((triangleCount n A C : ℝ) - 1)) := by
  classical
  let m : Triangle n → ℝ := fun C => (triangleCount n A C : ℝ)
  have hInc (C : Triangle n) :
      triangleIncidence n (indicatorFn n A) C = m C := by
    unfold triangleIncidence indicatorFn
    dsimp [m]
    rw [Finset.sum_boole]
    have hfilter :
        C.1.filter (fun x => x ∈ A) = A ∩ C.1 := by
      ext x
      simp [and_comm]
    rw [hfilter]
    simp [triangleCount]
  have hSelf :
      innerProd n (indicatorFn n A) (indicatorFn n A) = measure n A := by
    unfold innerProd measure Probability.avg
    have hsum :
        (∑ x : MultiSlice n, indicatorFn n A x * indicatorFn n A x) =
          (A.card : ℝ) := by
      calc
        (∑ x : MultiSlice n, indicatorFn n A x * indicatorFn n A x) =
            ∑ x : MultiSlice n, if x ∈ A then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hxa : x ∈ A <;> simp [indicatorFn, hxa]
        _ = (A.card : ℝ) := by
          rw [Finset.sum_boole]
          simp
    rw [hsum]
  have hSquare :
      Probability.avg (fun C : Triangle n =>
          (triangleIncidence n (indicatorFn n A) C) ^ 2) =
        Probability.avg (fun C : Triangle n => (m C) ^ 2) := by
    apply Probability.avg_eq_of_const
    intro C
    rw [hInc C]
  have hId :
      innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A)) +
          (1 / 2) * measure n A =
        (1 / 6) * Probability.avg (fun C : Triangle n => (m C) ^ 2) := by
    rw [← hSelf, triangleIdentity n hn (indicatorFn n A), hSquare]
  have hMeasure :
      measure n A = (1 / 3) * Probability.avg m :=
    measure_eq_avg_triangleCount n hn A
  have hTpos : 0 < (Fintype.card (Triangle n) : ℝ) := by
    exact_mod_cast triangle_card_pos n hn
  have hAvgSub :
      Probability.avg (fun C : Triangle n => (m C) ^ 2) - Probability.avg m =
        Probability.avg (fun C : Triangle n => (m C) ^ 2 - m C) := by
    unfold Probability.avg
    field_simp [ne_of_gt hTpos]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    ring
  have hAvgPoint :
      Probability.avg (fun C : Triangle n => (m C) ^ 2 - m C) =
        Probability.avg
          (fun C : Triangle n => (triangleCount n A C : ℝ) *
            ((triangleCount n A C : ℝ) - 1)) := by
    apply Probability.avg_eq_of_const
    intro C
    dsimp [m]
    ring
  calc
    innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A)) =
        (innerProd n (indicatorFn n A) (walkOp n (indicatorFn n A)) +
          (1 / 2) * measure n A) - (1 / 2) * measure n A := by ring
    _ = (1 / 6) * Probability.avg (fun C : Triangle n => (m C) ^ 2) -
          (1 / 2) * ((1 / 3) * Probability.avg m) := by rw [hId, hMeasure]
    _ = (1 / 6) *
          (Probability.avg (fun C : Triangle n => (m C) ^ 2) - Probability.avg m) := by ring
    _ = (1 / 6) * Probability.avg (fun C : Triangle n => (m C) ^ 2 - m C) := by rw [hAvgSub]
    _ = (1 / 6) * Probability.avg
          (fun C : Triangle n => (triangleCount n A C : ℝ) *
            ((triangleCount n A C : ℝ) - 1)) := by rw [hAvgPoint]

/-- An independent set meets every triangle in at most one point: `m_C ≤ 1`. -/
lemma triangleCount_le_one_of_isIndependent (n : ℕ) (A : Finset (MultiSlice n))
    (hA : isIndependent n A) (C : Triangle n) : triangleCount n A C ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_cases hxy : x = y
  · exact hxy
  · have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
    have hxC : x ∈ C.1 := (Finset.mem_inter.mp hx).2
    have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
    have hyC : y ∈ C.1 := (Finset.mem_inter.mp hy).2
    have hedge : IsBKMEdge n x.1 y.1 := C.2.2 x hxC y hyC hxy
    exact False.elim (hA x hxA y hyA hxy hedge)

/-- **`α(G_n) ≤ 1/3`**: an independent set has measure at most `1/3`, since `m_C ≤ 1` for every
triangle and `μ(A) = (1/3) E_C[m_C]` (`measure_eq_avg_triangleCount`). -/
theorem measure_le_third_of_isIndependent (n : ℕ) (hn : 1 ≤ n)
    (A : Finset (MultiSlice n)) (hA : isIndependent n A) :
    measure n A ≤ 1 / 3 := by
  rw [measure_eq_avg_triangleCount n hn A]
  have hsum_le :
      ∑ C : Triangle n, (triangleCount n A C : ℝ) ≤
        (Fintype.card (Triangle n) : ℝ) := by
    calc
      ∑ C : Triangle n, (triangleCount n A C : ℝ) ≤
          ∑ C : Triangle n, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro C hC
            exact_mod_cast triangleCount_le_one_of_isIndependent n A hA C
      _ = (Fintype.card (Triangle n) : ℝ) := by simp
  have hTpos : 0 < (Fintype.card (Triangle n) : ℝ) := by
    exact_mod_cast triangle_card_pos n hn
  have havg : Probability.avg (fun C : Triangle n => (triangleCount n A C : ℝ)) ≤ 1 := by
    unfold Probability.avg
    apply (div_le_iff₀ hTpos).2
    simpa using hsum_le
  nlinarith

/-- **`μ(dictator n i a) = 1/3`.** -/
theorem measure_dictator_eq_third (n : ℕ) (hn : 1 ≤ n) (i : Fin (6 * n)) (a : Fin 3) :
    measure n (dictator n i a) = 1 / 3 := by
  classical
  have hcard (c : Fin 3) :
      (dictator n i c).card = (dictator n i (0 : Fin 3)).card := by
    by_cases hc : c = 0
    · simp [hc]
    · exact card_dictator_eq n i c 0
  have hpartition :
      (Finset.univ : Finset (MultiSlice n)).card =
        ∑ c : Fin 3, (dictator n i c).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (MultiSlice n)))
      (f := fun x : MultiSlice n => x.1 i)
      (t := (Finset.univ : Finset (Fin 3)))
      (fun x _ => Finset.mem_univ _)
    simpa [dictator] using h
  have hsum :
      ∑ c : Fin 3, (dictator n i c).card =
        3 * (dictator n i (0 : Fin 3)).card := by
    rw [Fin.sum_univ_three]
    simp only [hcard]
    ring
  have huniv :
      Fintype.card (MultiSlice n) = 3 * (dictator n i (0 : Fin 3)).card := by
    calc
      Fintype.card (MultiSlice n) = (Finset.univ : Finset (MultiSlice n)).card := by simp
      _ = ∑ c : Fin 3, (dictator n i c).card := hpartition
      _ = 3 * (dictator n i (0 : Fin 3)).card := hsum
  let w : MultiSlice n := balancedWord n hn
  have hw : w ∈ dictator n i (w.1 i) := by
    simp [dictator]
  have hwpos : 0 < (dictator n i (w.1 i)).card := Finset.card_pos.mpr ⟨w, hw⟩
  have hpos : 0 < (dictator n i (0 : Fin 3)).card := by
    rw [← hcard (w.1 i)]
    exact hwpos
  unfold measure
  rw [hcard a, huniv]
  norm_num [Nat.cast_mul]
  field_simp [ne_of_gt hpos]

/-- **Theorem A, exact extremal size**: `α(G_n) = 1/3` for every `n ≥ 1`. -/
theorem indepDensity_eq_third (n : ℕ) (hn : 1 ≤ n) : indepDensity n = 1 / 3 := by
  classical
  unfold indepDensity
  apply le_antisymm
  · apply Finset.sup'_le
    intro B hB
    exact measure_le_third_of_isIndependent n hn B (Finset.mem_filter.mp hB).2
  · let i0 : Fin (6 * n) := ⟨0, by omega⟩
    let D := dictator n i0 (0 : Fin 3)
    have hD : D ∈ (Finset.univ.filter (fun B : Finset (MultiSlice n) =>
        isIndependent n B)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isIndependent_dictator n hn i0 0
    have hsup := Finset.le_sup'_of_le (fun B : Finset (MultiSlice n) => measure n B)
      hD (show (1 / 3 : ℝ) ≤ measure n D by
        rw [measure_dictator_eq_third n hn i0 0])
    exact hsup

/-! ## The case `n = 1` via the exact-cover certificate

The exact-cover certificate in `Slice.BKM.Exact.N1ExactCover` uses `ZMod 3` words and the base-3
codes of the 120 triangles listed in the notes.  The present development uses `Fin 3` words, so
the conversion below is explicit: it preserves coordinates, balanced fibers, adjacency, and the
code itself.  The finite certificate is applied once every triangle is known to meet the set in
exactly one point.
-/

open UniqueGames

/-- Boolean test that a word of length `6` uses each color exactly twice. -/
def n1GapBalancedBool (x : Fin 6 → Fin 3) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 0)).card = 2) &&
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 1)).card = 2) &&
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 2)).card = 2)

lemma n1GapBalanced_of_bool {x : Fin 6 → Fin 3}
    (h : n1GapBalancedBool x = true) :
    ∀ a : Fin 3, (Finset.univ.filter (fun i : Fin 6 => x i = a)).card = 2 := by
  intro a
  fin_cases a <;> simp only [n1GapBalancedBool, Bool.and_eq_true] at h ⊢
  · simpa using of_decide_eq_true h.1.1
  · simpa using of_decide_eq_true h.1.2
  · simpa using of_decide_eq_true h.2

/-- Boolean test of BKM adjacency for words of length `6`: each ordered pair of distinct colors
occurs at exactly one coordinate. -/
def n1GapAdjBool (x y : Fin 6 → Fin 3) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 0 ∧ y i = 1)).card = 1) &&
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 0 ∧ y i = 2)).card = 1) &&
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 1 ∧ y i = 0)).card = 1) &&
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 1 ∧ y i = 2)).card = 1) &&
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 2 ∧ y i = 0)).card = 1) &&
  decide ((Finset.univ.filter (fun i : Fin 6 => x i = 2 ∧ y i = 1)).card = 1)

lemma n1GapAdjBool_to_edge {x y : Fin 6 → Fin 3}
    (h : n1GapAdjBool x y = true) :
    IsBKMEdge 1 x y := by
  simp only [n1GapAdjBool, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨h01, h02⟩, h10⟩, h12⟩, h20⟩, h21⟩
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact False.elim (hab rfl)
  · exact of_decide_eq_true h01
  · exact of_decide_eq_true h02
  · exact of_decide_eq_true h10
  · exact False.elim (hab rfl)
  · exact of_decide_eq_true h12
  · exact of_decide_eq_true h20
  · exact of_decide_eq_true h21
  · exact False.elim (hab rfl)

/-- The `Fin 3` word with base-3 code `k` (`Slice.BKM.Exact.n1Decode`). -/
def n1GapDecode (k : Nat) : Fin 6 → Fin 3 :=
  fun i => ⟨(Slice.BKM.Exact.n1Decode k i).val, by exact ZMod.val_lt _⟩

/-- Boolean test that a triple of codes decodes to three balanced, pairwise adjacent words. -/
def n1GapTriangleOk (t : Nat × Nat × Nat) : Bool :=
  n1GapBalancedBool (n1GapDecode t.1) &&
  n1GapBalancedBool (n1GapDecode t.2.1) &&
  n1GapBalancedBool (n1GapDecode t.2.2) &&
  n1GapAdjBool (n1GapDecode t.1) (n1GapDecode t.2.1) &&
  n1GapAdjBool (n1GapDecode t.1) (n1GapDecode t.2.2) &&
  n1GapAdjBool (n1GapDecode t.2.1) (n1GapDecode t.2.2)

/-- Boolean test that every triple in `Slice.BKM.Exact.n1PaperTriangleCodes` passes
`n1GapTriangleOk`. -/
def n1GapTriangleAll : Bool :=
  _root_.Slice.BKM.Exact.n1PaperTriangleCodes.all n1GapTriangleOk

lemma n1GapTriangleAll_true : n1GapTriangleAll = true := by
  native_decide

lemma n1GapTriangleOk_of_mem (t : Nat × Nat × Nat)
    (ht : t ∈ Slice.BKM.Exact.n1PaperTriangleCodes) :
    n1GapTriangleOk t = true :=
  (List.all_eq_true.mp n1GapTriangleAll_true) t ht

/-- Boolean test that a triple of codes decodes to three pairwise distinct words. -/
def n1GapDistinctOk (t : Nat × Nat × Nat) : Bool :=
  decide (∃ i : Fin 6,
    n1GapDecode t.1 i ≠ n1GapDecode t.2.1 i) &&
  decide (∃ i : Fin 6,
    n1GapDecode t.1 i ≠ n1GapDecode t.2.2 i) &&
  decide (∃ i : Fin 6,
    n1GapDecode t.2.1 i ≠ n1GapDecode t.2.2 i)

/-- Boolean test that every triple in `Slice.BKM.Exact.n1PaperTriangleCodes` passes
`n1GapDistinctOk`. -/
def n1GapDistinctAll : Bool :=
  _root_.Slice.BKM.Exact.n1PaperTriangleCodes.all n1GapDistinctOk

lemma n1GapDistinctAll_true : n1GapDistinctAll = true := by
  native_decide

lemma n1GapDistinctOk_of_mem (t : Nat × Nat × Nat)
    (ht : t ∈ Slice.BKM.Exact.n1PaperTriangleCodes) :
    n1GapDistinctOk t = true :=
  (List.all_eq_true.mp n1GapDistinctAll_true) t ht

/-- The vertex of `V_1` with base-3 code `k`, given that the decoded word is balanced. -/
def n1GapWord (k : Nat) (h : n1GapBalancedBool (n1GapDecode k) = true) : MultiSlice 1 :=
  ⟨n1GapDecode k, n1GapBalanced_of_bool h⟩

/-- A vertex of `V_1` as a `ZMod 3` word, the form used by `Slice.BKM.Exact`. -/
def n1GapToExact (x : MultiSlice 1) : LongCodePoint 3 (Slice.BKM.Exact.wordLen 1) :=
  fun i => (x.1 i).val

lemma n1GapToExact_word (k : Nat)
    (h : n1GapBalancedBool (n1GapDecode k) = true) :
    n1GapToExact (n1GapWord k h) = Slice.BKM.Exact.n1Decode k := by
  funext i
  simp [n1GapToExact, n1GapWord, n1GapDecode]

lemma n1GapPaperTriangle_exists (t : Nat × Nat × Nat)
    (ht : t ∈ Slice.BKM.Exact.n1PaperTriangleCodes) :
    ∃ C : Triangle 1,
      C.1.image n1GapToExact =
        {Slice.BKM.Exact.n1Decode t.1, Slice.BKM.Exact.n1Decode t.2.1,
          Slice.BKM.Exact.n1Decode t.2.2} := by
  have hok := n1GapTriangleOk_of_mem t ht
  have hparts :
      (((((n1GapBalancedBool (n1GapDecode t.1) = true ∧
          n1GapBalancedBool (n1GapDecode t.2.1) = true) ∧
          n1GapBalancedBool (n1GapDecode t.2.2) = true) ∧
          n1GapAdjBool (n1GapDecode t.1) (n1GapDecode t.2.1) = true) ∧
          n1GapAdjBool (n1GapDecode t.1) (n1GapDecode t.2.2) = true) ∧
          n1GapAdjBool (n1GapDecode t.2.1) (n1GapDecode t.2.2) = true) := by
    simpa only [n1GapTriangleOk, Bool.and_eq_true] using hok
  obtain ⟨⟨⟨⟨⟨hbx, hby⟩, hbz⟩, hxy⟩, hxz⟩, hyz⟩ := hparts
  have hdist := n1GapDistinctOk_of_mem t ht
  have hdist' :
      ((decide (∃ i : Fin 6,
          n1GapDecode t.1 i ≠ n1GapDecode t.2.1 i) = true ∧
        decide (∃ i : Fin 6,
          n1GapDecode t.1 i ≠ n1GapDecode t.2.2 i) = true) ∧
        decide (∃ i : Fin 6,
          n1GapDecode t.2.1 i ≠ n1GapDecode t.2.2 i) = true) := by
    simpa only [n1GapDistinctOk, Bool.and_eq_true] using hdist
  obtain ⟨⟨hxyi, hxzi⟩, hyzi⟩ :=
    (⟨⟨of_decide_eq_true hdist'.1.1,
        of_decide_eq_true hdist'.1.2⟩,
      of_decide_eq_true hdist'.2⟩ :
      ((∃ i : Fin 6,
          n1GapDecode t.1 i ≠ n1GapDecode t.2.1 i) ∧
       (∃ i : Fin 6,
          n1GapDecode t.1 i ≠ n1GapDecode t.2.2 i)) ∧
      (∃ i : Fin 6,
          n1GapDecode t.2.1 i ≠ n1GapDecode t.2.2 i))
  let x := n1GapWord t.1 hbx
  let y := n1GapWord t.2.1 hby
  let z := n1GapWord t.2.2 hbz
  have hxy' : IsBKMEdge 1 x.1 y.1 := n1GapAdjBool_to_edge hxy
  have hxz' : IsBKMEdge 1 x.1 z.1 := n1GapAdjBool_to_edge hxz
  have hyz' : IsBKMEdge 1 y.1 z.1 := n1GapAdjBool_to_edge hyz
  have hxy_ne : x ≠ y := by
    intro h
    obtain ⟨i, hi⟩ := hxyi
    exact hi (congrArg (fun w : MultiSlice 1 => w.1 i) h)
  have hxz_ne : x ≠ z := by
    intro h
    obtain ⟨i, hi⟩ := hxzi
    exact hi (congrArg (fun w : MultiSlice 1 => w.1 i) h)
  have hyz_ne : y ≠ z := by
    intro h
    obtain ⟨i, hi⟩ := hyzi
    exact hi (congrArg (fun w : MultiSlice 1 => w.1 i) h)
  refine ⟨⟨{x, y, z}, ?_, ?_⟩, ?_⟩
  · simp [hxy_ne, hxz_ne, hyz_ne]
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact False.elim (huv rfl)
    · exact hxy'
    · exact hxz'
    · exact isBKMEdge_symm hxy'
    · exact False.elim (huv rfl)
    · exact hyz'
    · exact isBKMEdge_symm hxz'
    · exact isBKMEdge_symm hyz'
    · exact False.elim (huv rfl)
  · simp only [Finset.image_insert, Finset.image_singleton]
    rw [n1GapToExact_word t.1 hbx,
      n1GapToExact_word t.2.1 hby,
      n1GapToExact_word t.2.2 hbz]

lemma triangleCount_eq_one_of_isIndependent_of_measure_eq_third
    (n : ℕ) (hn : 1 ≤ n) (A : Finset (MultiSlice n)) (hA : isIndependent n A)
    (hmeas : measure n A = 1 / 3) (C : Triangle n) :
    triangleCount n A C = 1 := by
  have havg : Probability.avg (fun C : Triangle n =>
      (triangleCount n A C : ℝ)) = 1 := by
    have h := measure_eq_avg_triangleCount n hn A
    rw [hmeas] at h
    nlinarith [h]
  have hTpos : 0 < Fintype.card (Triangle n) := triangle_card_pos n hn
  have hTne : (Fintype.card (Triangle n) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hTpos)
  have hsum : ∑ C : Triangle n, (triangleCount n A C : ℝ) =
      (Fintype.card (Triangle n) : ℝ) := by
    unfold Probability.avg at havg
    field_simp [hTne] at havg
    exact havg
  have hdef : ∑ C : Triangle n,
      ((1 : ℝ) - (triangleCount n A C : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp [hsum]
  have hnonneg : ∀ D : Triangle n,
      0 ≤ (1 : ℝ) - (triangleCount n A D : ℝ) := by
    intro D
    have hle := triangleCount_le_one_of_isIndependent n A hA D
    have hle' : (triangleCount n A D : ℝ) ≤ 1 := by
      exact_mod_cast hle
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun D _ => hnonneg D)).mp hdef C (Finset.mem_univ C)
  have hcast : (triangleCount n A C : ℝ) = 1 := by
    linarith
  exact_mod_cast hcast

/-- The color in `Fin 3` with the same value as `a : ZMod 3`. -/
def n1GapFinOfZ (a : ZMod 3) : Fin 3 :=
  ⟨a.val, by exact ZMod.val_lt a⟩

lemma n1GapFinOfZ_fin (a : Fin 3) :
    n1GapFinOfZ (a.val : ZMod 3) = a := by
  apply Fin.ext
  simp only [n1GapFinOfZ, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt a.isLt

lemma n1GapToExact_coord_iff (x : MultiSlice 1) (i : Fin 6) (a : ZMod 3) :
    n1GapToExact x i = a ↔ x.1 i = n1GapFinOfZ a := by
  constructor
  · intro h
    have h' := congrArg n1GapFinOfZ h
    simpa [n1GapToExact, n1GapFinOfZ_fin] using h'
  · intro h
    have h' := congrArg (fun b : Fin 3 => (b.val : ZMod 3)) h
    simpa [n1GapToExact, n1GapFinOfZ] using
      h'.trans (ZMod.natCast_zmod_val a)

lemma n1GapToExact_injective : Function.Injective n1GapToExact := by
  intro x y h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hv := congrArg ZMod.val (congrFun h i)
  simpa only [n1GapToExact, ZMod.val_natCast,
    Nat.mod_eq_of_lt (x.1 i).isLt, Nat.mod_eq_of_lt (y.1 i).isLt] using hv

lemma n1GapToExact_mem_multislice (x : MultiSlice 1) :
    n1GapToExact x ∈ Slice.BKM.Exact.multislice 1 := by
  rw [Slice.BKM.Exact.mem_multislice]
  intro a
  have hfilter :
      (Finset.univ.filter (fun i : Fin 6 => n1GapToExact x i = a)) =
      (Finset.univ.filter (fun i : Fin 6 => x.1 i = n1GapFinOfZ a)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact n1GapToExact_coord_iff x i a
  change (Finset.univ.filter (fun i : Fin 6 => n1GapToExact x i = a)).card = 2 * 1
  rw [hfilter]
  exact x.2 (n1GapFinOfZ a)

/-- The image of `A ⊆ V_1` among the `ZMod 3` words. -/
def n1GapMappedSet (A : Finset (MultiSlice 1)) :
    Finset (LongCodePoint 3 (Slice.BKM.Exact.wordLen 1)) :=
  A.image n1GapToExact

lemma n1GapMappedSet_mem_code (A : Finset (MultiSlice 1)) (x : MultiSlice 1) :
    n1GapToExact x ∈ n1GapMappedSet A ↔ x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    have hxy' : y = x := n1GapToExact_injective hxy
    simpa [hxy'] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma n1GapMappedSet_subset (A : Finset (MultiSlice 1)) :
    n1GapMappedSet A ⊆ Slice.BKM.Exact.multislice 1 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact n1GapToExact_mem_multislice x

/-- The indicator of `A ⊆ V_1` as a bit vector on the `729` base-3 codes. -/
def n1GapIndicatorBits (A : Finset (MultiSlice 1)) : BitVec 729 :=
  Slice.BKM.Exact.n1IndicatorBits (n1GapMappedSet A)

lemma n1GapIndicatorBits_allowed (A : Finset (MultiSlice 1)) :
    n1GapIndicatorBits A &&& Slice.BKM.Exact.n1AllowedMask = n1GapIndicatorBits A :=
  Slice.BKM.Exact.n1IndicatorBits_allowed _ (n1GapMappedSet_subset A)

lemma n1GapIndicatorBits_get_code (A : Finset (MultiSlice 1)) (x : MultiSlice 1) :
    (n1GapIndicatorBits A).getLsbD
        (Slice.BKM.Exact.n1WordCode (n1GapToExact x)) = decide (x ∈ A) := by
  have h := Slice.BKM.Exact.n1IndicatorBits_get_code
    (n1GapMappedSet A) (n1GapToExact x)
  simpa [n1GapIndicatorBits, n1GapMappedSet_mem_code] using h

lemma n1GapCard_mapped_inter_image (A C : Finset (MultiSlice 1)) :
    (n1GapMappedSet A ∩ C.image n1GapToExact).card = (A ∩ C).card := by
  symm
  refine Finset.card_bij (s := A ∩ C)
      (t := n1GapMappedSet A ∩ C.image n1GapToExact)
      (fun x _ => n1GapToExact x) ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hx'.1, rfl⟩,
        Finset.mem_image.mpr ⟨x, hx'.2, rfl⟩⟩
  · intro x hx y hy hxy
    exact n1GapToExact_injective hxy
  · intro y hy
    have hy' := Finset.mem_inter.mp hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'.1
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy'.2
    have hxz : x = z := n1GapToExact_injective (hxy.trans hzy.symm)
    refine ⟨x, Finset.mem_inter.mpr ⟨hx, ?_⟩, hxy⟩
    simpa [hxz] using hz

lemma n1GapExactCover_of_triangleCounts_one (A : Finset (MultiSlice 1))
    (hone : ∀ C : Triangle 1, triangleCount 1 A C = 1) :
    Slice.BKM.Exact.n1ExactCover (n1GapIndicatorBits A) = true := by
  apply Slice.BKM.Exact.n1ExactCover_of_exact_one (n1GapMappedSet A)
  intro t ht
  obtain ⟨C, hCimage⟩ := n1GapPaperTriangle_exists t ht
  calc
    (n1GapMappedSet A ∩
        {Slice.BKM.Exact.n1Decode t.1, Slice.BKM.Exact.n1Decode t.2.1,
          Slice.BKM.Exact.n1Decode t.2.2}).card =
        (n1GapMappedSet A ∩ C.1.image n1GapToExact).card := by
      rw [hCimage]
    _ = (A ∩ C.1).card := n1GapCard_mapped_inter_image A C.1
    _ = 1 := by simpa [triangleCount] using hone C

/-- **Theorem A, uniqueness for `n = 1`**: an independent set of measure `1/3` in `V_1` is a
dictator class. Every triangle meets `A` exactly once, so the indicator of `A` is an exact cover
of the 120 listed triangles, and `Slice.BKM.Exact.n1ExactCover_classification` shows the only
exact covers are the dictators. -/
theorem eq_dictator_of_isIndependent_of_measure_eq_third_one
    (A : Finset (MultiSlice 1)) (hA : isIndependent 1 A)
    (hmeas : measure 1 A = 1 / 3) :
    ∃ (i : Fin 6) (a : Fin 3), A = dictator 1 i a := by
  classical
  have hone : ∀ C : Triangle 1, triangleCount 1 A C = 1 :=
    fun C => triangleCount_eq_one_of_isIndependent_of_measure_eq_third
      1 (by omega) A hA hmeas C
  have hcover := n1GapExactCover_of_triangleCounts_one A hone
  obtain ⟨i, a, hbits⟩ := Slice.BKM.Exact.n1ExactCover_classification
    (n1GapIndicatorBits A) (n1GapIndicatorBits_allowed A) hcover
  let a' : Fin 3 := n1GapFinOfZ a
  refine ⟨i, a', ?_⟩
  ext x
  have hbit := congrArg
    (fun b => b.getLsbD (Slice.BKM.Exact.n1WordCode (n1GapToExact x))) hbits
  rw [n1GapIndicatorBits_get_code A x, Slice.BKM.Exact.n1DictatorMask_get] at hbit
  have hdict :
      n1GapToExact x ∈ Slice.BKM.Exact.dictatorClass 1 i a ↔
        x.1 i = n1GapFinOfZ a := by
    simp only [Slice.BKM.Exact.dictatorClass, Finset.mem_filter]
    constructor
    · intro h
      exact (n1GapToExact_coord_iff x i a).1 h.2
    · intro h
      exact ⟨n1GapToExact_mem_multislice x,
        (n1GapToExact_coord_iff x i a).2 h⟩
  have hbit'' : decide (x ∈ A) =
      decide (x.1 i = n1GapFinOfZ a) := by
    simpa only [hdict] using hbit
  have hbit' : decide (x ∈ A) = decide (x.1 i = a') := by
    simpa [a'] using hbit''
  by_cases hxA : x ∈ A <;> by_cases hxi : x.1 i = a'
  all_goals simp [dictator, hxA, hxi] at hbit' ⊢

lemma coordAct_symm_cancel (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) (z : MultiSlice n) :
    coordAct n τ (coordAct n τ.symm z) = z := by
  apply Subtype.ext
  funext i
  show z.1 (τ.symm.symm (τ.symm i)) = z.1 i
  rw [Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Relabelling coordinates carries the neighbour set of `x` onto the neighbour set of `τ·x`. -/
lemma neighbors_coordAct (n : ℕ) (τ : Equiv.Perm (Fin (6 * n))) (x : MultiSlice n) :
    neighbors n (coordAct n τ x) = (neighbors n x).image (coordAct n τ) := by
  classical
  ext y
  constructor
  · intro hy
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine Finset.mem_image.mpr ⟨coordAct n τ.symm y, ?_, coordAct_symm_cancel n τ y⟩
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine (isBKMEdge_coordAct_iff n τ x (coordAct n τ.symm y)).1 ?_
    rw [coordAct_symm_cancel n τ y]
    exact hy
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isBKMEdge_coordAct_iff n τ x z).2 hz

/-- **`T_n` is `S_N`-equivariant.** -/
lemma actOnFun_walkOp_comm (n : ℕ) (τ : Equiv.Perm (Fin (6 * n)))
    (h : MultiSlice n → ℝ) :
    actOnFun n τ (walkOp n h) = walkOp n (actOnFun n τ h) := by
  classical
  funext x
  show Probability.avgOn (neighbors n (coordAct n τ x)) h
    = Probability.avgOn (neighbors n x) (fun y => h (coordAct n τ y))
  rw [neighbors_coordAct n τ x]
  unfold Probability.avgOn
  have hinj : ∀ u ∈ neighbors n x, ∀ v ∈ neighbors n x,
      coordAct n τ u = coordAct n τ v → u = v :=
    fun u _ v _ huv => (coordActAverageEquiv n τ).injective huv
  have hcard : ((neighbors n x).image (coordAct n τ)).card = (neighbors n x).card :=
    Finset.card_image_of_injOn (fun u hu v hv huv => hinj u hu v hv huv)
  rw [hcard]
  by_cases hc : (neighbors n x).card = 0
  · rw [dite_eq_left hc, dite_eq_left hc]
  · rw [dite_eq_right hc, dite_eq_right hc]
    congr 1
    exact Finset.sum_image hinj

end Slice.BKM.Gap
