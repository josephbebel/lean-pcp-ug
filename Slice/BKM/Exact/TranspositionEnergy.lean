import Slice.BKM.Exact.KernelIsolation
import Slice.BKM.Exact.FKNBridge
import Slice.FKN.TranspositionAction
import ForMathlib.Data.Finset.FilterTrichotomy
import Slice.BKM.Exact.TranspositionAlgebra
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Balanced multislice transposition counts and scalar inequalities
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators Classical

noncomputable section

-- `maxHeartbeats` is raised for the nested finite-support reindexing in the class-algebra
-- calculation.
set_option maxHeartbeats 1000000

/-- The content-square sum `∑ (j - i)²` over the cells `(i, j)` of the Young diagram of `λ`. -/

noncomputable def appendixContentSquareSum {N : ℕ} (la : Nat.Partition N) : ℂ :=
  ∑ c ∈ YoungDiagram.cellsOfRowLens (la.parts.sort (· ≥ ·)),
    ((((c.2 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) ^ 2)

/-- The triples `(k, i, j)` with `i, j < k` and `i ≠ j`, indexing the off-diagonal terms of
`∑_k J_k²`. -/
def appendixJucysOffDiagonalSource (N : ℕ) :
    Finset (Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N) :=
  (Finset.univ : Finset (Fin N)).sigma (fun k =>
    (Finset.univ.filter (fun i : Fin N => i < k)).sigma (fun i =>
      (Finset.univ.filter (fun j : Fin N => j < k)).filter (fun j => i ≠ j)))

/-- The off-diagonal term `(i k)(j k)` of `J_k²` indexed by the triple `(k, i, j)`; it is a
3-cycle. -/
def appendixJucysOffDiagonalMap {N : ℕ}
    (z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N) :
    Equiv.Perm (Fin N) :=
  Equiv.swap z.2.1 z.1 * Equiv.swap z.2.2 z.1

lemma appendixJucysOffDiagonalSource_data {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixJucysOffDiagonalSource N) :
    z.2.1 < z.1 ∧ z.2.2 < z.1 ∧ z.2.1 ≠ z.2.2 := by
  rcases z with ⟨k, ⟨i, j⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hi' := Finset.mem_sigma.mp hz'.2
  have hj' := Finset.mem_filter.mp hi'.2
  exact ⟨(Finset.mem_filter.mp hi'.1).2,
    (Finset.mem_filter.mp hj'.1).2, hj'.2⟩

lemma appendixJucysOffDiagonalMap_mem {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixJucysOffDiagonalSource N) :
    appendixJucysOffDiagonalMap z ∈ appendixThreeCycleClassSupport N := by
  rcases z with ⟨k, ⟨i, j⟩⟩
  have hdata := appendixJucysOffDiagonalSource_data hz
  have hki : k ≠ i := ne_of_gt hdata.1
  have hkj : k ≠ j := ne_of_gt hdata.2.1
  have hij : i ≠ j := hdata.2.2
  have hg3 :
      (Equiv.swap i k * Equiv.swap j k).IsThreeCycle := by
    have h := Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (a := k) (b := i) (c := j) hki hkj hdata.2.2
    simpa [Equiv.swap_comm] using h
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, hg3.cycleType⟩

lemma appendixJucysOffDiagonalMap_support_eq {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixJucysOffDiagonalSource N) :
    (appendixJucysOffDiagonalMap z).supportFinset = {z.1, z.2.1, z.2.2} := by
  rcases z with ⟨k, ⟨i, j⟩⟩
  have hdata := appendixJucysOffDiagonalSource_data hz
  have hki : k ≠ i := ne_of_gt hdata.1
  have hkj : k ≠ j := ne_of_gt hdata.2.1
  have hij : i ≠ j := hdata.2.2
  ext x
  simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxk : x = k
  · subst x
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      simp [appendixJucysOffDiagonalMap, Equiv.Perm.mul_apply,
        Equiv.swap_apply_def, hkj.symm, hij.symm]
  by_cases hxi : x = i
  · subst x
    simp_all [appendixJucysOffDiagonalMap, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def]
  by_cases hxj : x = j
  · subst x
    simp_all [appendixJucysOffDiagonalMap, Equiv.Perm.mul_apply]
  simp_all [appendixJucysOffDiagonalMap, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def]

lemma appendixJucysOffDiagonalMap_max_support_eq {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixJucysOffDiagonalSource N) :
    ∀ hne : (appendixJucysOffDiagonalMap z).supportFinset.Nonempty,
      (appendixJucysOffDiagonalMap z).supportFinset.max' hne = z.1 := by
  intro hne
  rcases z with ⟨k, ⟨i, j⟩⟩
  have hdata := appendixJucysOffDiagonalSource_data hz
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rw [appendixJucysOffDiagonalMap_support_eq hz] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact le_rfl
    · exact le_of_lt hdata.1
    · exact le_of_lt hdata.2.1
  · apply Finset.le_max'
    rw [appendixJucysOffDiagonalMap_support_eq hz]
    simp

lemma appendixJucysOffDiagonalMap_values {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixJucysOffDiagonalSource N) :
    appendixJucysOffDiagonalMap z z.1 = z.2.2 ∧
      appendixJucysOffDiagonalMap z (appendixJucysOffDiagonalMap z z.1) = z.2.1 := by
  rcases z with ⟨k, ⟨i, j⟩⟩
  have hdata := appendixJucysOffDiagonalSource_data hz
  have hki : k ≠ i := ne_of_gt hdata.1
  have hkj : k ≠ j := ne_of_gt hdata.2.1
  have hij : i ≠ j := hdata.2.2
  constructor <;>
    simp [appendixJucysOffDiagonalMap, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, hkj.symm, hij.symm]

/-- The inverse of `appendixJucysOffDiagonalMap` on 3-cycles: `k` is the largest point of the
support of `g`, and the triple is `(k, g (g k), g k)`. -/
noncomputable def appendixJucysOffDiagonalMapInv {N : ℕ}
    (g : Equiv.Perm (Fin N)) (hg : g ∈ appendixThreeCycleClassSupport N) :
    Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N := by
  have hg3 : g.IsThreeCycle := by
    change g.cycleType = ({3} : Multiset ℕ)
    simpa [appendixThreeCycleClassSupport] using hg
  have hpos : 0 < g.supportFinset.card := by
    rw [hg3.card_supportFinset]
    norm_num
  have hnonempty : g.supportFinset.Nonempty := Finset.card_pos.mp hpos
  let k := g.supportFinset.max' hnonempty
  exact ⟨k, ⟨g (g k), g k⟩⟩

lemma appendixJucysOffDiagonalMapInv_formula {N : ℕ}
    (g : Equiv.Perm (Fin N)) (hg : g ∈ appendixThreeCycleClassSupport N)
    (hne : g.supportFinset.Nonempty) :
    appendixJucysOffDiagonalMapInv g hg =
      (⟨g.supportFinset.max' hne,
          ⟨g (g (g.supportFinset.max' hne)), g (g.supportFinset.max' hne)⟩⟩ :
        Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N) := by
  unfold appendixJucysOffDiagonalMapInv
  rfl

lemma appendixJucysOffDiagonalMapInv_mem {N : ℕ}
    {g : Equiv.Perm (Fin N)}
    {hg : g ∈ appendixThreeCycleClassSupport N} :
    appendixJucysOffDiagonalMapInv g hg ∈ appendixJucysOffDiagonalSource N := by
  have hg3 : g.IsThreeCycle := by
    change g.cycleType = ({3} : Multiset ℕ)
    simpa [appendixThreeCycleClassSupport] using hg
  have hpos : 0 < g.supportFinset.card := by
    rw [hg3.card_supportFinset]
    norm_num
  have hnonempty : g.supportFinset.Nonempty := Finset.card_pos.mp hpos
  let k := g.supportFinset.max' hnonempty
  have hk : k ∈ g.supportFinset := Finset.max'_mem _ _
  have hsupport_map : ∀ x, x ∈ g.supportFinset → g x ∈ g.supportFinset := by
    intro x hx
    rw [Equiv.Perm.mem_supportFinset_iff] at hx ⊢
    intro hfix
    apply hx
    exact g.injective hfix
  have hgk : g k ≠ k := Equiv.Perm.mem_supportFinset_iff.mp hk
  have hg2k_mem : g (g k) ∈ g.supportFinset := hsupport_map _ (hsupport_map _ hk)
  have hg2k : g (g k) ≠ g k := Equiv.Perm.mem_supportFinset_iff.mp
    (hsupport_map _ hk)
  have hle_gk : g k ≤ k := Finset.le_max' g.supportFinset (g k) (hsupport_map _ hk)
  have hle_g2k : g (g k) ≤ k := Finset.le_max' g.supportFinset (g (g k)) hg2k_mem
  have hlt_gk : g k < k := lt_of_le_of_ne hle_gk hgk
  have hnd := hg3.nodup_iff_mem_supportFinset.mpr hk
  have hk2 : g (g k) ≠ k := by
    intro h
    rcases List.nodup_cons.mp hnd with ⟨h₁, _⟩
    exact h₁ (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h.symm)))
  have hlt_g2k : g (g k) < k := lt_of_le_of_ne hle_g2k hk2
  have hgk2 : g k ≠ g (g k) := by
    intro h
    rcases List.nodup_cons.mp hnd with ⟨_, hrest⟩
    rcases List.nodup_cons.mp hrest with ⟨h₂, _⟩
    exact h₂ (List.mem_cons.mpr (Or.inl h))
  rw [appendixJucysOffDiagonalMapInv_formula g hg hnonempty]
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  apply Finset.mem_sigma.mpr
  refine ⟨?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hlt_g2k⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_gk⟩, hgk2.symm⟩

lemma appendixJucys_swap_identity {α : Type} [Fintype α] [DecidableEq α]
    (a b c : α) (hac : a ≠ c) (_hab : a ≠ b) (hbc : b ≠ c) :
    Equiv.swap a c * Equiv.swap a b =
      Equiv.swap a b * Equiv.swap b c := by
  rw [Equiv.swap_mul_eq_mul_swap]
  simp [Equiv.swap_apply_def, hac.symm, hbc.symm]

lemma appendixJucysOffDiagonalMapInv_map {N : ℕ}
    {g : Equiv.Perm (Fin N)}
    {hg : g ∈ appendixThreeCycleClassSupport N} :
    appendixJucysOffDiagonalMap
        (appendixJucysOffDiagonalMapInv g hg) = g := by
  have hg3 : g.IsThreeCycle := by
    change g.cycleType = ({3} : Multiset ℕ)
    simpa [appendixThreeCycleClassSupport] using hg
  have hpos : 0 < g.supportFinset.card := by
    rw [hg3.card_supportFinset]
    norm_num
  have hnonempty : g.supportFinset.Nonempty := Finset.card_pos.mp hpos
  let k := g.supportFinset.max' hnonempty
  have hk : k ∈ g.supportFinset := Finset.max'_mem _ _
  have hnd := hg3.nodup_iff_mem_supportFinset.mpr hk
  have hk2 : g (g k) ≠ k := by
    intro h
    rcases List.nodup_cons.mp hnd with ⟨h₁, _⟩
    exact h₁ (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h.symm)))
  have hgk : g k ≠ k := Equiv.Perm.mem_supportFinset_iff.mp hk
  have hgk2 : g k ≠ g (g k) := by
    intro h
    rcases List.nodup_cons.mp hnd with ⟨_, hrest⟩
    rcases List.nodup_cons.mp hrest with ⟨h₂, _⟩
    exact h₂ (List.mem_cons.mpr (Or.inl h))
  have heq := hg3.eq_swap_mul_swap_iff_mem_supportFinset.mpr hk
  rw [appendixJucysOffDiagonalMapInv_formula g hg hnonempty]
  change Equiv.swap (g (g k)) k * Equiv.swap (g k) k = g
  rw [Equiv.swap_comm (g (g k)) k, Equiv.swap_comm (g k) k]
  rw [appendixJucys_swap_identity k (g k) (g (g k)) hk2.symm hgk.symm hgk2]
  exact heq.symm

lemma appendixJucysOffDiagonalMapInv_inv_map {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixJucysOffDiagonalSource N) :
    appendixJucysOffDiagonalMapInv (appendixJucysOffDiagonalMap z)
        (appendixJucysOffDiagonalMap_mem hz) = z := by
  rcases z with ⟨k, ⟨i, j⟩⟩
  have hne_map :
      (appendixJucysOffDiagonalMap ⟨k, ⟨i, j⟩⟩).supportFinset.Nonempty := by
    rw [appendixJucysOffDiagonalMap_support_eq hz]
    simp
  have hmax :
      (appendixJucysOffDiagonalMap ⟨k, ⟨i, j⟩⟩).supportFinset.max' hne_map = k :=
    appendixJucysOffDiagonalMap_max_support_eq hz hne_map
  have hvals := appendixJucysOffDiagonalMap_values hz
  have hvals' : appendixJucysOffDiagonalMap ⟨k, ⟨i, j⟩⟩ k = j := by
    simpa using hvals.1
  have hvals'' : appendixJucysOffDiagonalMap ⟨k, ⟨i, j⟩⟩
      (appendixJucysOffDiagonalMap ⟨k, ⟨i, j⟩⟩ k) = i := by
    simpa using hvals.2
  rw [appendixJucysOffDiagonalMapInv_formula
    (appendixJucysOffDiagonalMap ⟨k, ⟨i, j⟩⟩)
    (appendixJucysOffDiagonalMap_mem hz) hne_map]
  rw [hmax, hvals'', hvals']

lemma appendixJucysOffDiagonalSource_sum_eq_nested (N : ℕ) :
    (∑ z ∈ appendixJucysOffDiagonalSource N,
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
        (appendixJucysOffDiagonalMap z)) =
      ∑ k : Fin N,
        ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
          ∑ j ∈ (Finset.univ.filter (fun j : Fin N => j < k)).filter
            (fun j => i ≠ j),
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
              (Equiv.swap i k * Equiv.swap j k) := by
  unfold appendixJucysOffDiagonalSource appendixJucysOffDiagonalMap
  simp only [Finset.sum_sigma]

lemma appendixJucysOffDiagonalSum_eq_threeCycleClassSum (N : ℕ) :
    (∑ k : Fin N,
      ∑ i ∈ (Finset.univ.filter (fun i : Fin N => i < k)),
        ∑ j ∈ (Finset.univ.filter (fun j : Fin N => j < k)).filter
          (fun j => i ≠ j),
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N))
            (Equiv.swap i k * Equiv.swap j k)) =
      appendixThreeCycleClassSum N := by
  rw [← appendixJucysOffDiagonalSource_sum_eq_nested N]
  unfold appendixThreeCycleClassSum
  refine Finset.sum_bij' (fun z _ => appendixJucysOffDiagonalMap z)
    (fun g hg => appendixJucysOffDiagonalMapInv g hg) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact appendixJucysOffDiagonalMap_mem hz
  · intro g hg
    exact appendixJucysOffDiagonalMapInv_mem (g := g) (hg := hg)
  · intro z hz
    simpa using appendixJucysOffDiagonalMapInv_inv_map hz
  · intro g hg
    simpa using appendixJucysOffDiagonalMapInv_map (g := g) (hg := hg)
  · intro z hz
    rfl

lemma appendixJucysDiagonalSum_eq_card (N : ℕ) :
    (∑ k : Fin N,
      (Finset.univ.filter (fun i : Fin N => i < k)).card •
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) =
      (appendixTranspositionPairs N).card •
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) := by
  calc
    (∑ k : Fin N,
      (Finset.univ.filter (fun i : Fin N => i < k)).card •
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) =
        ∑ z ∈ (Finset.univ : Finset (Fin N)).sigma (fun k =>
          Finset.univ.filter (fun i : Fin N => i < k)),
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N)) := by
      symm
      rw [Finset.sum_sigma]
      simp only [Finset.sum_const]
    _ = ∑ p ∈ appendixTranspositionPairs N,
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N)) := by
      refine Finset.sum_bij' (fun z _ => (z.2, z.1))
        (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        have hz' := Finset.mem_sigma.mp hz
        have hik := (Finset.mem_filter.mp hz'.2).2
        simp [appendixTranspositionPairs, hik]
      · intro p hp
        have hp' : p.1 < p.2 := by
          simpa [appendixTranspositionPairs] using hp
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hp'⟩
      · intro z hz
        rfl
      · intro p hp
        rfl
      · intro z hz
        rfl
    _ = (appendixTranspositionPairs N).card •
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) (1 : Equiv.Perm (Fin N))) := by
      rw [Finset.sum_const]

/-- The permutations of `S_N` with nontrivial cycle type `{2, 2}`. -/
noncomputable def appendixDoubleTranspositionClassSupport (N : ℕ) :
    Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun g => g.cycleType = ({2, 2} : Multiset ℕ))

/-- A product of four consecutive integers is divisible by eight. It gives the cardinality of
the `(2,2)` conjugacy class as an exact natural-number quotient, so that the normalization below
is an equality of finite class averages. -/

lemma appendixFourConsecutiveProduct_dvd_eight (N : ℕ) (hN : 4 ≤ N) :
    8 ∣ N * (N - 1) * (N - 2) * (N - 3) := by
  have hmod : N % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hrepr := Nat.mod_add_div N 8
  interval_cases hcase : N % 8
  · have hd : 8 ∣ N := ⟨N / 8, by omega⟩
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_left hd ((N - 1) * (N - 2) * (N - 3)))
  · have hd : 8 ∣ N - 1 := ⟨N / 8, by omega⟩
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_right hd (N * (N - 2) * (N - 3)))
  · have hd : 8 ∣ N - 2 := ⟨N / 8, by omega⟩
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_right hd (N * (N - 1) * (N - 3)))
  · have hd : 8 ∣ N - 3 := ⟨N / 8, by omega⟩
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_right hd (N * (N - 1) * (N - 2)))
  · have hN0 : N = 8 * (N / 8) + 4 := by omega
    have hN2 : N - 2 = 8 * (N / 8) + 2 := by omega
    have hd : 8 ∣ N * (N - 2) := by
      refine ⟨8 * (N / 8)^2 + 6 * (N / 8) + 1, ?_⟩
      calc
        N * (N - 2) = (8 * (N / 8) + 4) * (N - 2) :=
          congrArg (fun z => z * (N - 2)) hN0
        _ = (8 * (N / 8) + 4) * (8 * (N / 8) + 2) :=
          congrArg (fun z => (8 * (N / 8) + 4) * z) hN2
        _ = 8 * (8 * (N / 8)^2 + 6 * (N / 8) + 1) := by ring
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_left hd ((N - 1) * (N - 3)))
  · have hN1 : N - 1 = 8 * (N / 8) + 4 := by omega
    have hN3 : N - 3 = 8 * (N / 8) + 2 := by omega
    have hd : 8 ∣ (N - 1) * (N - 3) := by
      refine ⟨8 * (N / 8)^2 + 6 * (N / 8) + 1, ?_⟩
      calc
        (N - 1) * (N - 3) = (8 * (N / 8) + 4) * (N - 3) :=
          congrArg (fun z => z * (N - 3)) hN1
        _ = (8 * (N / 8) + 4) * (8 * (N / 8) + 2) :=
          congrArg (fun z => (8 * (N / 8) + 4) * z) hN3
        _ = 8 * (8 * (N / 8)^2 + 6 * (N / 8) + 1) := by ring
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_right hd (N * (N - 2)))
  · have hN0 : N = 8 * (N / 8) + 6 := by omega
    have hN2 : N - 2 = 8 * (N / 8) + 4 := by omega
    have hd : 8 ∣ N * (N - 2) := by
      refine ⟨8 * (N / 8)^2 + 10 * (N / 8) + 3, ?_⟩
      calc
        N * (N - 2) = (8 * (N / 8) + 6) * (N - 2) :=
          congrArg (fun z => z * (N - 2)) hN0
        _ = (8 * (N / 8) + 6) * (8 * (N / 8) + 4) :=
          congrArg (fun z => (8 * (N / 8) + 6) * z) hN2
        _ = 8 * (8 * (N / 8)^2 + 10 * (N / 8) + 3) := by ring
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_left hd ((N - 1) * (N - 3)))
  · have hN1 : N - 1 = 8 * (N / 8) + 6 := by omega
    have hN3 : N - 3 = 8 * (N / 8) + 4 := by omega
    have hd : 8 ∣ (N - 1) * (N - 3) := by
      refine ⟨8 * (N / 8)^2 + 10 * (N / 8) + 3, ?_⟩
      calc
        (N - 1) * (N - 3) = (8 * (N / 8) + 6) * (N - 3) :=
          congrArg (fun z => z * (N - 3)) hN1
        _ = (8 * (N / 8) + 6) * (8 * (N / 8) + 4) :=
          congrArg (fun z => (8 * (N / 8) + 6) * z) hN3
        _ = 8 * (8 * (N / 8)^2 + 10 * (N / 8) + 3) := by ring
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (dvd_mul_of_dvd_right hd (N * (N - 2)))

/-- The `(2,2)` conjugacy class has cardinality `N(N-1)(N-2)(N-3)/8`. -/
lemma appendixDoubleTranspositionClassSupport_card (N : ℕ) :
    (appendixDoubleTranspositionClassSupport N).card =
      N * (N - 1) * (N - 2) * (N - 3) / 8 := by
  unfold appendixDoubleTranspositionClassSupport
  rw [Equiv.Perm.card_of_cycleType]
  by_cases hN : 4 ≤ N
  · have hsum : ({2, 2} : Multiset ℕ).sum ≤ Fintype.card (Fin N) := by
      simpa [Fintype.card_fin] using hN
    have hparts : ∀ a ∈ ({2, 2} : Multiset ℕ), 2 ≤ a := by
      intro a ha
      simp_all
    rw [ite_eq_left ⟨hsum, hparts⟩]
    simp [Fintype.card_fin]
    have hfactorial := Nat.factorial_mul_descFactorial hN
    have hdesc : N.descFactorial 4 = N * (N - 1) * (N - 2) * (N - 3) := by
      rw [show 4 = 3 + 1 by omega, Nat.descFactorial_succ,
        show 3 = 2 + 1 by omega, Nat.descFactorial_succ,
        show 2 = 1 + 1 by omega, Nat.descFactorial_succ,
        show 1 = 0 + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_zero]
      simp
      ring
    rw [hdesc] at hfactorial
    have hfour := appendixFourConsecutiveProduct_dvd_eight N hN
    have hdenpos : 0 < (N - 4).factorial * 8 := by positivity
    have hden_dvd : (N - 4).factorial * 8 ∣ N.factorial := by
      refine ⟨N * (N - 1) * (N - 2) * (N - 3) / 8, ?_⟩
      calc
        N.factorial = (N - 4).factorial *
            (N * (N - 1) * (N - 2) * (N - 3)) := hfactorial.symm
        _ = (N - 4).factorial *
            (8 * (N * (N - 1) * (N - 2) * (N - 3) / 8)) := by
              rw [Nat.mul_div_cancel' hfour]
        _ = (N - 4).factorial * 8 *
            (N * (N - 1) * (N - 2) * (N - 3) / 8) := by ring
    rw [show (N - 4).factorial * 4 * 2 = (N - 4).factorial * 8 by ring]
    refine (Nat.div_eq_iff_eq_mul_left hdenpos hden_dvd).2 ?_
    have hprod :
        8 * (N * (N - 1) * (N - 2) * (N - 3) / 8) =
          N * (N - 1) * (N - 2) * (N - 3) :=
      Nat.mul_div_cancel' hfour
    calc
      N.factorial = (N - 4).factorial *
          (N * (N - 1) * (N - 2) * (N - 3)) := hfactorial.symm
      _ = (N - 4).factorial *
          (8 * (N * (N - 1) * (N - 2) * (N - 3) / 8)) := by
            rw [hprod]
      _ = (N * (N - 1) * (N - 2) * (N - 3) / 8) *
          ((N - 4).factorial * 8) := by ring
  · have hN' : N ≤ 3 := by omega
    have hsum' :
        ¬ (({2, 2} : Multiset ℕ).sum ≤ Fintype.card (Fin N) ∧
          ∀ a ∈ ({2, 2} : Multiset ℕ), 2 ≤ a) := by
      simp [Fintype.card_fin]
      omega
    rw [ite_eq_right hsum']
    have hzero : N * (N - 1) * (N - 2) * (N - 3) = 0 := by
      interval_cases N <;> norm_num
    simp [hzero]

lemma appendixOverlapPair_product_cycleType {N : ℕ} {p q : Fin N × Fin N}
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (hov : appendixOverlapPair p q) :
    (appendixSwapPair p * appendixSwapPair q).cycleType = ({3} : Multiset ℕ) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp [appendixTranspositionPairs] at hp hq
  rcases hov with ⟨hpq, hd⟩
  have hor : a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra h
    push Not at h
    exact hd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  unfold appendixSwapPair
  change (Equiv.swap a b * Equiv.swap c d).cycleType = ({3} : Multiset ℕ)
  rcases hor with hac | had | hbc | hbd
  · subst c
    have hab : a ≠ b := ne_of_lt hp
    have had' : a ≠ d := ne_of_lt hq
    have hbd' : b ≠ d := by
      intro h
      apply hpq
      exact Prod.ext rfl h
    have hcycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (a := a) (b := b) (c := d) hab had' hbd'
    exact hcycle.cycleType
  · subst d
    have hab : a ≠ b := ne_of_lt hp
    have hac' : a ≠ c := by omega
    have hbc' : b ≠ c := by omega
    have hcycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (a := a) (b := b) (c := c) hab hac' hbc'
    simpa [Equiv.swap_comm c a] using hcycle.cycleType
  · subst c
    have hba : b ≠ a := (ne_of_lt hp).symm
    have hbd' : b ≠ d := ne_of_lt hq
    have had' : a ≠ d := by omega
    have hcycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (a := b) (b := a) (c := d) hba hbd' had'
    simpa [Equiv.swap_comm a b] using hcycle.cycleType
  · subst d
    have hba : b ≠ a := (ne_of_lt hp).symm
    have hbc' : b ≠ c := by
      exact (ne_of_lt hq).symm
    have hac' : a ≠ c := by
      intro h
      apply hpq
      exact Prod.ext h rfl
    have hcycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (a := b) (b := a) (c := c) hba hbc' hac'
    simpa [Equiv.swap_comm a b, Equiv.swap_comm c b] using hcycle.cycleType

lemma appendixDisjointPair_product_cycleType {N : ℕ} {p q : Fin N × Fin N}
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (hd : appendixDisjointPair p q) :
    (appendixSwapPair p * appendixSwapPair q).cycleType = ({2, 2} : Multiset ℕ) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp [appendixTranspositionPairs] at hp hq
  change a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d at hd
  unfold appendixSwapPair
  change (Equiv.swap a b * Equiv.swap c d).cycleType = ({2, 2} : Multiset ℕ)
  apply Equiv.Perm.cycleType_swap_mul_swap_of_nodup
  simp [List.nodup_cons, ne_of_lt hp, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
    ne_of_lt hq]

/-- The canonical ordered representative of the transposition on two distinct points. -/
def appendixCanonicalPair {N : ℕ} (a b : Fin N) : Fin N × Fin N :=
  if a < b then (a, b) else (b, a)

lemma appendixCanonicalPair_mem {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    appendixCanonicalPair a b ∈ appendixTranspositionPairs N := by
  simp [appendixCanonicalPair, appendixTranspositionPairs]
  by_cases h : a < b
  · simp [h]
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt h) hab.symm
    simp [h, hba]

lemma appendixCanonicalPair_ne {N : ℕ} {a b c : Fin N} (hbc : b ≠ c) :
    appendixCanonicalPair a b ≠ appendixCanonicalPair a c := by
  unfold appendixCanonicalPair
  by_cases h₁ : a < b
  · by_cases h₂ : a < c
    · rw [ite_eq_left h₁, ite_eq_left h₂]
      intro h
      exact hbc (congrArg Prod.snd h)
    · rw [ite_eq_left h₁, ite_eq_right h₂]
      intro h
      exact hbc ((congrArg Prod.snd h).trans (congrArg Prod.fst h))
  · by_cases h₂ : a < c
    · rw [ite_eq_right h₁, ite_eq_left h₂]
      intro h
      exact hbc ((congrArg Prod.fst h).trans (congrArg Prod.snd h))
    · rw [ite_eq_right h₁, ite_eq_right h₂]
      intro h
      exact hbc (congrArg Prod.fst h)

lemma appendixCanonicalPair_not_disjoint {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) :
    ¬ appendixDisjointPair (appendixCanonicalPair a b) (appendixCanonicalPair a c) := by
  unfold appendixCanonicalPair appendixDisjointPair
  by_cases h₁ : a < b <;> by_cases h₂ : a < c <;>
    simp [h₁, h₂, hab, hac, ne_comm]

/-- The ordered pairs `(p, q)` of distinct canonical transpositions that share a support point. -/
def appendixOverlapSource (N : ℕ) :
    Finset (Sigma fun _ : Fin N × Fin N => Fin N × Fin N) :=
  (appendixTranspositionPairs N).sigma
    (fun p => (appendixTranspositionPairs N).filter (appendixOverlapPair p))

/-- The ordered triples of distinct points of `Fin N`. -/
def appendixOverlapTriples (N : ℕ) :
    Finset (Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N) :=
  (Finset.univ : Finset (Fin N)).sigma
    (fun a => (Finset.univ.erase a).sigma
      (fun b => (Finset.univ.erase a).erase b))

/-- Choose the shared point and retain the ordered endpoints of an overlapping pair. -/
def appendixOverlapTripleOf
    {N : ℕ} (p q : Fin N × Fin N) : Fin N × Fin N × Fin N :=
  if p.1 = q.1 then
    (p.1, p.2, q.2)
  else if p.1 = q.2 then
    (p.1, p.2, q.1)
  else if p.2 = q.1 then
    (p.2, p.1, q.2)
  else
    (p.2, p.1, q.1)

/-- Encodes an overlapping pair of transpositions as the ordered triple
`appendixOverlapTripleOf`, whose first entry is the shared point. -/
def appendixOverlapMap {N : ℕ}
    (z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N) :
    Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N :=
  let t := appendixOverlapTripleOf z.1 z.2
  ⟨t.1, ⟨t.2.1, t.2.2⟩⟩

/-- Decodes an ordered triple `(a, b, c)` as the pair of canonical transpositions `(a b)` and
`(a c)`. -/
def appendixOverlapInv {N : ℕ}
    (z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N) :
    Sigma fun _ : Fin N × Fin N => Fin N × Fin N :=
  ⟨appendixCanonicalPair z.1 z.2.1, appendixCanonicalPair z.1 z.2.2⟩

lemma appendixOverlapTripleOf_ac {N : ℕ} {a b d : Fin N} :
    appendixOverlapTripleOf (a, b) (a, d) = (a, b, d) := by
  simp [appendixOverlapTripleOf]

lemma appendixOverlapTripleOf_ad {N : ℕ} {a b c : Fin N}
    (hac : a ≠ c) :
    appendixOverlapTripleOf (a, b) (c, a) = (a, b, c) := by
  simp [appendixOverlapTripleOf, hac]

lemma appendixOverlapTripleOf_bc {N : ℕ} {a b d : Fin N}
    (hab : a ≠ b) (had : a ≠ d) :
    appendixOverlapTripleOf (a, b) (b, d) = (b, a, d) := by
  simp [appendixOverlapTripleOf, hab, had]

lemma appendixOverlapTripleOf_bd {N : ℕ} {a b c : Fin N}
    (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) :
    appendixOverlapTripleOf (a, b) (c, b) = (b, a, c) := by
  simp [appendixOverlapTripleOf, hac, hbc, hab]

lemma appendixOverlapInv_ac {N : ℕ} {a b d : Fin N}
    (hab : a < b) (had : a < d) :
    appendixOverlapInv ⟨a, ⟨b, d⟩⟩ = ⟨(a, b), (a, d)⟩ := by
  simp [appendixOverlapInv, appendixCanonicalPair, hab, had]

lemma appendixOverlapInv_ad {N : ℕ} {a b c : Fin N}
    (hab : a < b) (hca : c < a) :
    appendixOverlapInv ⟨a, ⟨b, c⟩⟩ = ⟨(a, b), (c, a)⟩ := by
  have hac : ¬ a < c := by omega
  simp [appendixOverlapInv, appendixCanonicalPair, hab, hac]

lemma appendixOverlapInv_bc {N : ℕ} {a b d : Fin N}
    (hab : a < b) (hbd : b < d) :
    appendixOverlapInv ⟨b, ⟨a, d⟩⟩ = ⟨(a, b), (b, d)⟩ := by
  have hba : ¬ b < a := by omega
  simp [appendixOverlapInv, appendixCanonicalPair, hbd, hba]

lemma appendixOverlapInv_bd {N : ℕ} {a b c : Fin N}
    (hab : a < b) (hcb : c < b) :
    appendixOverlapInv ⟨b, ⟨a, c⟩⟩ = ⟨(a, b), (c, b)⟩ := by
  have hba : ¬ b < a := by omega
  have hbc : ¬ b < c := by omega
  simp [appendixOverlapInv, appendixCanonicalPair, hba, hbc]

lemma appendixOverlapMap_mem {N : ℕ}
    {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N}
    (hz : z ∈ appendixOverlapSource N) :
    appendixOverlapMap z ∈ appendixOverlapTriples N := by
  rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hp : a < b := by
    simpa [appendixTranspositionPairs] using hz'.1
  have hqmem := Finset.mem_filter.mp hz'.2
  have hq : c < d := by
    simpa [appendixTranspositionPairs] using hqmem.1
  have hneq : (a, b) ≠ (c, d) := hqmem.2.1
  have hnotdisj : ¬ appendixDisjointPair (a, b) (c, d) := hqmem.2.2
  have hor : a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra h
    push Not at h
    exact hnotdisj ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases hor with hac | had | hbc | hbd
  · subst c
    have hba : b ≠ a := by omega
    have hda : d ≠ a := by omega
    have hbd' : b ≠ d := by
      intro h
      exact hneq (by simp [h])
    have ht := appendixOverlapTripleOf_ac (a := a) (b := b) (d := d)
    rw [show appendixOverlapMap
        (⟨(a, b), (a, d)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨a, ⟨b, d⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTriples, hba, hda, hbd'.symm]
  · subst d
    have hca : c ≠ a := by omega
    have hbc' : b ≠ c := by omega
    have hac' : a ≠ c := hca.symm
    have hab : a ≠ b := ne_of_lt hp
    have ht := appendixOverlapTripleOf_ad (b := b) hac'
    rw [show appendixOverlapMap
        (⟨(a, b), (c, a)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨a, ⟨b, c⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTriples, hab, hbc', hca, ne_comm]
  · subst c
    have hdb : d ≠ b := by omega
    have had' : a ≠ d := by omega
    have hab : a ≠ b := ne_of_lt hp
    have hbd' : b ≠ d := hdb.symm
    have ht := appendixOverlapTripleOf_bc hab had'
    rw [show appendixOverlapMap
        (⟨(a, b), (b, d)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨b, ⟨a, d⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTriples, hab, hdb, had'.symm]
  · subst d
    have hca : c ≠ a := by
      intro h
      apply hneq
      simp [h]
    have hac' : a ≠ c := hca.symm
    have hcb : c ≠ b := by omega
    have hab : a ≠ b := ne_of_lt hp
    have ht := appendixOverlapTripleOf_bd hac' hcb.symm hab
    rw [show appendixOverlapMap
        (⟨(a, b), (c, b)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨b, ⟨a, c⟩⟩ by simp [appendixOverlapMap, ht]]
    simp [appendixOverlapTriples, hab, hca, hcb]

lemma appendixOverlapInv_mem {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixOverlapTriples N) :
    appendixOverlapInv z ∈ appendixOverlapSource N := by
  rcases z with ⟨a, ⟨b, c⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hbc_mem := Finset.mem_sigma.mp hz'.2
  have hba : b ≠ a := (Finset.mem_erase.mp hbc_mem.1).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hbc_mem.2).1
  have hca : c ≠ a := (Finset.mem_erase.mp
    (Finset.mem_erase.mp hbc_mem.2).2).1
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := hca.symm
  have hbc : b ≠ c := hcb.symm
  apply Finset.mem_sigma.mpr
  refine ⟨appendixCanonicalPair_mem hab, ?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨appendixCanonicalPair_mem hac,
    appendixCanonicalPair_ne hbc,
    appendixCanonicalPair_not_disjoint hab hac⟩

lemma appendixOverlapInv_map {N : ℕ}
    {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N}
    (hz : z ∈ appendixOverlapSource N) :
    appendixOverlapInv (appendixOverlapMap z) = z := by
  rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hp : a < b := by
    simpa [appendixTranspositionPairs] using hz'.1
  have hqmem := Finset.mem_filter.mp hz'.2
  have hq : c < d := by
    simpa [appendixTranspositionPairs] using hqmem.1
  have hneq : (a, b) ≠ (c, d) := hqmem.2.1
  have hnotdisj : ¬ appendixDisjointPair (a, b) (c, d) := hqmem.2.2
  have hor : a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra h
    push Not at h
    exact hnotdisj ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  rcases hor with hac | had | hbc | hbd
  · subst c
    have hbd' : b ≠ d := by
      intro h
      exact hneq (by simp [h])
    have ht := appendixOverlapTripleOf_ac (a := a) (b := b) (d := d)
    rw [show appendixOverlapMap
        (⟨(a, b), (a, d)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨a, ⟨b, d⟩⟩ by simp [appendixOverlapMap, ht]]
    exact appendixOverlapInv_ac hp hq
  · subst d
    have hca : c ≠ a := by omega
    have hbc' : b ≠ c := by omega
    have ht := appendixOverlapTripleOf_ad (b := b) hca.symm
    rw [show appendixOverlapMap
        (⟨(a, b), (c, a)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨a, ⟨b, c⟩⟩ by simp [appendixOverlapMap, ht]]
    exact appendixOverlapInv_ad hp hq
  · subst c
    have hdb : d ≠ b := by omega
    have ht := appendixOverlapTripleOf_bc (a := a) (b := b) (d := d) (ne_of_lt hp)
      (by omega)
    rw [show appendixOverlapMap
        (⟨(a, b), (b, d)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨b, ⟨a, d⟩⟩ by simp [appendixOverlapMap, ht]]
    exact appendixOverlapInv_bc hp hq
  · subst d
    have hca : c ≠ a := by
      intro h
      apply hneq
      simp [h]
    have hcb : c ≠ b := by omega
    have ht := appendixOverlapTripleOf_bd hca.symm hcb.symm (ne_of_lt hp)
    rw [show appendixOverlapMap
        (⟨(a, b), (c, b)⟩ :
          Sigma fun _ : Fin N × Fin N => Fin N × Fin N) =
        ⟨b, ⟨a, c⟩⟩ by simp [appendixOverlapMap, ht]]
    exact appendixOverlapInv_bd hp hq

lemma appendixOverlapMap_inv {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixOverlapTriples N) :
    appendixOverlapMap (appendixOverlapInv z) = z := by
  rcases z with ⟨a, ⟨b, c⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hbc_mem := Finset.mem_sigma.mp hz'.2
  have hba : b ≠ a := (Finset.mem_erase.mp hbc_mem.1).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hbc_mem.2).1
  have hca : c ≠ a := (Finset.mem_erase.mp
    (Finset.mem_erase.mp hbc_mem.2).2).1
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := hca.symm
  have hbc : b ≠ c := hcb.symm
  by_cases hablt : a < b
  · by_cases haclt : a < c
    · rw [appendixOverlapInv_ac hablt haclt]
      have ht := appendixOverlapTripleOf_ac (a := a) (b := b) (d := c)
      simp [appendixOverlapMap, ht]
    · have hca_lt : c < a := by omega
      rw [appendixOverlapInv_ad hablt hca_lt]
      have ht := appendixOverlapTripleOf_ad (b := b) hac
      simp [appendixOverlapMap, ht]
  · have hba_lt : b < a := by omega
    by_cases haclt : a < c
    · rw [appendixOverlapInv_bc hba_lt haclt]
      have ht := appendixOverlapTripleOf_bc hba hbc
      simp [appendixOverlapMap, ht]
    · have hca_lt : c < a := by omega
      rw [appendixOverlapInv_bd hba_lt hca_lt]
      have ht := appendixOverlapTripleOf_bd hbc hac hba
      simp [appendixOverlapMap, ht]

/-- The pairs `(g, x)` of a 3-cycle `g` and a point `x` of its support. -/
def appendixThreeCyclePointSet (N : ℕ) :
    Finset (Sigma fun _ : Equiv.Perm (Fin N) => Fin N) :=
  (appendixThreeCycleClassSupport N).sigma (fun g => g.supportFinset)

/-- Sends an ordered triple `(a, b, c)` to the 3-cycle `(a b)(a c)` together with the point `b`. -/
def appendixThreeCycleMap {N : ℕ}
    (z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N) :
    Sigma fun _ : Equiv.Perm (Fin N) => Fin N :=
  let g := Equiv.swap z.1 z.2.1 * Equiv.swap z.1 z.2.2
  ⟨g, z.2.1⟩

/-- The inverse of `appendixThreeCycleMap`: a 3-cycle `g` and a support point `x` give the
triple `(g x, x, g (g x))`. -/
def appendixThreeCycleMapInv {N : ℕ}
    (z : Sigma fun _ : Equiv.Perm (Fin N) => Fin N) :
    Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N :=
  ⟨z.1 z.2, ⟨z.2, z.1 (z.1 z.2)⟩⟩

lemma appendixThreeCycleMap_mem {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixOverlapTriples N) :
    appendixThreeCycleMap z ∈ appendixThreeCyclePointSet N := by
  rcases z with ⟨a, ⟨b, c⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hbc_mem := Finset.mem_sigma.mp hz'.2
  have hba : b ≠ a := (Finset.mem_erase.mp hbc_mem.1).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hbc_mem.2).1
  have hca : c ≠ a := (Finset.mem_erase.mp
    (Finset.mem_erase.mp hbc_mem.2).2).1
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := hca.symm
  have hbc : b ≠ c := hcb.symm
  have hg3 := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
  have hbmem : b ∈ (Equiv.swap a b * Equiv.swap a c).supportFinset := by
    rw [Equiv.Perm.mem_supportFinset_iff]
    simp [Equiv.swap_apply_def, hab, hab.symm, hbc]
  apply Finset.mem_sigma.mpr
  exact ⟨by
    simp [appendixThreeCycleMap, appendixThreeCycleClassSupport, hg3.cycleType],
    hbmem⟩

lemma appendixThreeCycleMapInv_mem {N : ℕ}
    {z : Sigma fun _ : Equiv.Perm (Fin N) => Fin N}
    (hz : z ∈ appendixThreeCyclePointSet N) :
    appendixThreeCycleMapInv z ∈ appendixOverlapTriples N := by
  rcases z with ⟨g, x⟩
  have hz' := Finset.mem_sigma.mp hz
  have hg : g.cycleType = ({3} : Multiset ℕ) := by
    simpa [appendixThreeCycleClassSupport] using hz'.1
  have hg3 : g.IsThreeCycle := by
    change g.cycleType = ({3} : Multiset ℕ)
    exact hg
  have hx : x ∈ g.supportFinset := hz'.2
  have hnd := hg3.nodup_iff_mem_supportFinset.mpr hx
  have hxy : x ≠ g x := by
    intro h
    rcases List.nodup_cons.mp hnd with ⟨h₁, _⟩
    exact h₁ (List.mem_cons.mpr (Or.inl h))
  have hxz : x ≠ g (g x) := by
    intro h
    rcases List.nodup_cons.mp hnd with ⟨h₁, _⟩
    exact h₁ (List.mem_cons.mpr (Or.inr
      (List.mem_singleton.mpr h)))
  have hyz : g x ≠ g (g x) := by
    intro h
    rcases List.nodup_cons.mp hnd with ⟨_, hrest⟩
    rcases List.nodup_cons.mp hrest with ⟨h₂, _⟩
    exact h₂ (List.mem_cons.mpr (Or.inl h))
  simp only [appendixThreeCycleMapInv]
  apply Finset.mem_sigma.mpr
  refine ⟨by simp, ?_⟩
  apply Finset.mem_sigma.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩)
  · simpa using
      (Finset.mem_erase.mpr
        ⟨hxz.symm, Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_univ _⟩⟩)

lemma appendixThreeCycleMapInv_map {N : ℕ}
    {z : Sigma fun _ : Equiv.Perm (Fin N) => Fin N}
    (hz : z ∈ appendixThreeCyclePointSet N) :
    appendixThreeCycleMap (appendixThreeCycleMapInv z) = z := by
  rcases z with ⟨g, x⟩
  have hz' := Finset.mem_sigma.mp hz
  have hg : g.cycleType = ({3} : Multiset ℕ) := by
    simpa [appendixThreeCycleClassSupport] using hz'.1
  have hg3 : g.IsThreeCycle := by
    change g.cycleType = ({3} : Multiset ℕ)
    exact hg
  have hx : x ∈ g.supportFinset := hz'.2
  have heq := hg3.eq_swap_mul_swap_iff_mem_supportFinset.mpr hx
  apply Sigma.ext
  · dsimp [appendixThreeCycleMap, appendixThreeCycleMapInv]
    rw [Equiv.swap_comm (g x) x]
    exact heq.symm
  · rfl

lemma appendixThreeCycleMap_inv {N : ℕ}
    {z : Sigma fun _ : Fin N => Sigma fun _ : Fin N => Fin N}
    (hz : z ∈ appendixOverlapTriples N) :
    appendixThreeCycleMapInv (appendixThreeCycleMap z) = z := by
  rcases z with ⟨a, ⟨b, c⟩⟩
  have hz' := Finset.mem_sigma.mp hz
  have hbc_mem := Finset.mem_sigma.mp hz'.2
  have hba : b ≠ a := (Finset.mem_erase.mp hbc_mem.1).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hbc_mem.2).1
  have hca : c ≠ a := (Finset.mem_erase.mp
    (Finset.mem_erase.mp hbc_mem.2).2).1
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := hca.symm
  have hbc : b ≠ c := hcb.symm
  apply Sigma.ext
  · dsimp [appendixThreeCycleMapInv, appendixThreeCycleMap]
    simp [Equiv.swap_apply_def, hab.symm, hbc]
  · apply heq_of_eq
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      dsimp [appendixThreeCycleMapInv, appendixThreeCycleMap]
      simp [Equiv.swap_apply_def, hab.symm, hac.symm, hbc, hbc.symm]

lemma appendixThreeCyclePointSum_eq_classSum (N : ℕ) :
    (∑ z ∈ appendixThreeCyclePointSet N,
      MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) z.1) =
      (3 : ℂ) • appendixThreeCycleClassSum N := by
  unfold appendixThreeCyclePointSet
  rw [Finset.sum_sigma]
  calc
    (∑ g ∈ appendixThreeCycleClassSupport N,
        ∑ x ∈ g.supportFinset,
          MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g) =
        ∑ g ∈ appendixThreeCycleClassSupport N,
          g.supportFinset.card •
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_const]
    _ = ∑ g ∈ appendixThreeCycleClassSupport N,
          (3 : ℂ) •
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g := by
      apply Finset.sum_congr rfl
      intro g hg
      have hg3 : g.IsThreeCycle := by
        change g.cycleType = ({3} : Multiset ℕ)
        simpa [appendixThreeCycleClassSupport] using hg
      rw [hg3.card_supportFinset]
      exact (Nat.cast_smul_eq_nsmul ℂ 3
        (MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g)).symm
    _ = (3 : ℂ) •
          ∑ g ∈ appendixThreeCycleClassSupport N,
            MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) g := by
      rw [Finset.smul_sum]
    _ = (3 : ℂ) • appendixThreeCycleClassSum N := by
      rfl

lemma appendixSwapPair_injective {N : ℕ} {p q : Fin N × Fin N}
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (h : appendixSwapPair p = appendixSwapPair q) : p = q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp [appendixTranspositionPairs] at hp hq
  change Equiv.swap a b = Equiv.swap c d at h
  have hs := congrArg (fun r : Equiv.Perm (Fin N) => r.supportFinset) h
  rw [Equiv.Perm.supportFinset_swap (ne_of_lt hp),
    Equiv.Perm.supportFinset_swap (ne_of_lt hq)] at hs
  have ha : a = c ∨ a = d := by
    have : a ∈ ({c, d} : Finset (Fin N)) := by rw [← hs]; simp
    simpa using this
  have hb : b = c ∨ b = d := by
    have : b ∈ ({c, d} : Finset (Fin N)) := by rw [← hs]; simp
    simpa using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all; omega

lemma appendixCanonicalPairOfSwap_exists {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : σ.IsSwap) :
    ∃ p ∈ appendixTranspositionPairs N, appendixSwapPair p = σ := by
  rcases hσ with ⟨a, b, hab, rfl⟩
  let p := appendixCanonicalPair a b
  refine ⟨p, appendixCanonicalPair_mem hab, ?_⟩
  unfold p appendixCanonicalPair appendixSwapPair
  by_cases h : a < b
  · simp [h]
  · simp [h, Equiv.swap_comm]

/-- The canonical representative `(a, b)`, `a < b`, of a transposition `σ`. -/
noncomputable def appendixCanonicalPairOfSwap {N : ℕ}
    {σ : Equiv.Perm (Fin N)} (hσ : σ.IsSwap) : Fin N × Fin N :=
  Classical.choose (appendixCanonicalPairOfSwap_exists hσ)

lemma appendixCanonicalPairOfSwap_mem {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : σ.IsSwap) :
    appendixCanonicalPairOfSwap hσ ∈ appendixTranspositionPairs N :=
  (Classical.choose_spec (appendixCanonicalPairOfSwap_exists hσ)).1

lemma appendixCanonicalPairOfSwap_spec {N : ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : σ.IsSwap) :
    appendixSwapPair (appendixCanonicalPairOfSwap hσ) = σ :=
  (Classical.choose_spec (appendixCanonicalPairOfSwap_exists hσ)).2

lemma appendixDisjointSwapPair {N : ℕ} {p q : Fin N × Fin N}
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (hd : appendixDisjointPair p q) :
    Equiv.Perm.Disjoint (appendixSwapPair p) (appendixSwapPair q) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp [appendixTranspositionPairs] at hp hq
  change a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d at hd
  unfold appendixSwapPair
  rw [Equiv.Perm.disjoint_iff_disjoint_supportFinset]
  rw [Equiv.Perm.supportFinset_swap (ne_of_lt hp),
    Equiv.Perm.supportFinset_swap (ne_of_lt hq)]
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> simp_all

lemma appendixDisjointPair_of_swap_disjoint {N : ℕ} {p q : Fin N × Fin N}
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (h : Equiv.Perm.Disjoint (appendixSwapPair p) (appendixSwapPair q)) :
    appendixDisjointPair p q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp [appendixTranspositionPairs] at hp hq
  change a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  unfold appendixSwapPair at h
  rw [Equiv.Perm.disjoint_iff_disjoint_supportFinset,
    Equiv.Perm.supportFinset_swap (ne_of_lt hp),
    Equiv.Perm.supportFinset_swap (ne_of_lt hq)] at h
  rw [Finset.disjoint_left] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hac
    exact h (a := a) (by simp) (by simp [hac])
  · intro had
    exact h (a := a) (by simp) (by simp [had])
  · intro hbc
    exact h (a := b) (by simp) (by simp [hbc])
  · intro hbd
    exact h (a := b) (by simp) (by simp [hbd])

lemma appendixDisjointSwap_mem_cycleFactors {N : ℕ} {p q : Fin N × Fin N}
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (hd : appendixDisjointPair p q) :
    appendixSwapPair p ∈
      (appendixSwapPair p * appendixSwapPair q).cycleFactorsFinset := by
  have hdisj := appendixDisjointSwapPair hp hq hd
  rw [hdisj.cycleFactorsFinset_mul_eq_union]
  have hpne : p.1 ≠ p.2 := by
    have hplt : p.1 < p.2 := by
      simpa [appendixTranspositionPairs] using hp
    exact ne_of_lt hplt
  have hpcycle : (appendixSwapPair p).IsCycle :=
    Equiv.Perm.isCycle_swap hpne
  unfold appendixSwapPair at *
  rw [hpcycle.cycleFactorsFinset_eq_singleton]
  simp

lemma appendixDisjointResidual_isSwap {N : ℕ} {g : Equiv.Perm (Fin N)}
    {p : Fin N × Fin N} (hg : g.cycleType = ({2, 2} : Multiset ℕ))
    (hp : p ∈ appendixTranspositionPairs N)
    (hpf : appendixSwapPair p ∈ g.cycleFactorsFinset) :
    (g * (appendixSwapPair p)⁻¹).IsSwap := by
  have hrest : (g * (appendixSwapPair p)⁻¹).cycleType = ({2} : Multiset ℕ) := by
    rw [Equiv.Perm.cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub hpf]
    have hpct : (appendixSwapPair p).cycleType = ({2} : Multiset ℕ) := by
      apply Equiv.Perm.isSwap_iff_cycleType.mp
      unfold appendixSwapPair
      apply Equiv.Perm.swap_isSwap_iff.mpr
      exact ne_of_lt (by simpa [appendixTranspositionPairs] using hp)
    rw [hg, hpct]
    rfl
  exact Equiv.Perm.isSwap_iff_cycleType.mpr hrest

/-- The ordered pairs `(p, q)` of canonical transpositions with disjoint supports. -/
def appendixDisjointSource (N : ℕ) :
    Finset (Sigma fun _ : Fin N × Fin N => Fin N × Fin N) :=
  (appendixTranspositionPairs N).sigma
    (fun p => (appendixTranspositionPairs N).filter (appendixDisjointPair p))

/-- The pairs `(g, p)` of a permutation `g` of cycle type `(2,2)` and a canonical transposition
`p` that is one of the two cycle factors of `g`. -/
def appendixDoubleTranspositionFactorSet (N : ℕ) :
    Finset (Sigma fun _ : Equiv.Perm (Fin N) => Fin N × Fin N) :=
  (appendixDoubleTranspositionClassSupport N).sigma
    (fun g => (appendixTranspositionPairs N).filter
      (fun p => appendixSwapPair p ∈ g.cycleFactorsFinset))

/-- Sends a disjoint pair `(p, q)` to the product `τ_p τ_q` together with the factor `p`. -/
def appendixDisjointMap {N : ℕ}
    (z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N) :
    Sigma fun _ : Equiv.Perm (Fin N) => Fin N × Fin N :=
  ⟨appendixSwapPair z.1 * appendixSwapPair z.2, z.1⟩

lemma appendixDisjointMap_mem {N : ℕ}
    {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N}
    (hz : z ∈ appendixDisjointSource N) :
    appendixDisjointMap z ∈ appendixDoubleTranspositionFactorSet N := by
  unfold appendixDisjointSource appendixDoubleTranspositionFactorSet at *
  rcases z with ⟨p, q⟩
  have hz' := Finset.mem_sigma.mp hz
  have hq' := Finset.mem_filter.mp hz'.2
  have hcycle := appendixDisjointPair_product_cycleType hz'.1 hq'.1 hq'.2
  apply Finset.mem_sigma.mpr
  refine ⟨?_, ?_⟩
  · simpa [appendixDisjointMap, appendixDoubleTranspositionClassSupport] using hcycle
  · apply Finset.mem_filter.mpr
    refine ⟨hz'.1, ?_⟩
    exact appendixDisjointSwap_mem_cycleFactors hz'.1 hq'.1 hq'.2

/-- The inverse of `appendixDisjointMap`: `(g, p)` gives `(p, q)` with `q` the canonical
representative of the residual factor `g τ_p⁻¹`. -/
noncomputable def appendixDisjointMapInv {N : ℕ}
    (z : Sigma fun _ : Equiv.Perm (Fin N) => Fin N × Fin N)
    (hz : z ∈ appendixDoubleTranspositionFactorSet N) :
    Sigma fun _ : Fin N × Fin N => Fin N × Fin N := by
  have hz' := Finset.mem_sigma.mp hz
  have hg : z.1.cycleType = ({2, 2} : Multiset ℕ) := by
    simpa [appendixDoubleTranspositionFactorSet,
      appendixDoubleTranspositionClassSupport] using hz'.1
  have hpf : z.2 ∈ appendixTranspositionPairs N ∧
      appendixSwapPair z.2 ∈ z.1.cycleFactorsFinset :=
    Finset.mem_filter.mp hz'.2
  have hr : (z.1 * (appendixSwapPair z.2)⁻¹).IsSwap :=
    appendixDisjointResidual_isSwap hg hpf.1 hpf.2
  exact ⟨z.2, appendixCanonicalPairOfSwap hr⟩

lemma appendixDisjointMapInv_mem {N : ℕ}
    {z : Sigma fun _ : Equiv.Perm (Fin N) => Fin N × Fin N}
    (hz : z ∈ appendixDoubleTranspositionFactorSet N) :
    appendixDisjointMapInv z hz ∈ appendixDisjointSource N := by
  have hz' := Finset.mem_sigma.mp hz
  have hpf : z.2 ∈ appendixTranspositionPairs N ∧
      appendixSwapPair z.2 ∈ z.1.cycleFactorsFinset :=
    Finset.mem_filter.mp hz'.2
  have hg : z.1.cycleType = ({2, 2} : Multiset ℕ) := by
    simpa [appendixDoubleTranspositionFactorSet,
      appendixDoubleTranspositionClassSupport] using hz'.1
  have hr : (z.1 * (appendixSwapPair z.2)⁻¹).IsSwap :=
    appendixDisjointResidual_isSwap hg hpf.1 hpf.2
  have hqmem := appendixCanonicalPairOfSwap_mem hr
  have hqspec := appendixCanonicalPairOfSwap_spec hr
  have hdisj : Equiv.Perm.Disjoint
      (appendixSwapPair (appendixCanonicalPairOfSwap hr))
      (appendixSwapPair z.2) := by
    rw [hqspec]
    exact Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hpf.2
  have hinv : appendixDisjointMapInv z hz =
      ⟨z.2, appendixCanonicalPairOfSwap hr⟩ := by
    dsimp [appendixDisjointMapInv]
  rw [hinv]
  apply Finset.mem_sigma.mpr
  refine ⟨hpf.1, ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · simpa using hqmem
  · exact appendixDisjointPair_of_swap_disjoint
      (p := z.2) (q := appendixCanonicalPairOfSwap hr)
      hpf.1 hqmem hdisj.symm

lemma appendixDisjointMapInv_map {N : ℕ}
    {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N}
    (hz : z ∈ appendixDisjointSource N) :
    appendixDisjointMapInv (appendixDisjointMap z) (appendixDisjointMap_mem hz) = z := by
  rcases z with ⟨p, q⟩
  have hz' := Finset.mem_sigma.mp hz
  have hq' := Finset.mem_filter.mp hz'.2
  have hqmem : q ∈ appendixTranspositionPairs N := hq'.1
  have hpf : appendixSwapPair p ∈
      (appendixSwapPair p * appendixSwapPair q).cycleFactorsFinset := by
    exact appendixDisjointSwap_mem_cycleFactors hz'.1 hq'.1 hq'.2
  have hpcomm : Commute (appendixSwapPair p) (appendixSwapPair q) := by
    exact (appendixDisjointSwapPair hz'.1 hq'.1 hq'.2).commute
  have hp_inv : (appendixSwapPair p)⁻¹ = appendixSwapPair p := by
    simp [appendixSwapPair]
  have hp_sq : appendixSwapPair p * appendixSwapPair p = 1 := by
    simp [appendixSwapPair]
  have hres : (appendixSwapPair p * appendixSwapPair q) *
      (appendixSwapPair p)⁻¹ = appendixSwapPair q := by
    rw [hp_inv, mul_assoc, ← hpcomm.eq, ← mul_assoc, hp_sq, one_mul]
  have hg : (appendixSwapPair p * appendixSwapPair q).cycleType =
      ({2, 2} : Multiset ℕ) := by
    exact appendixDisjointPair_product_cycleType hz'.1 hq'.1 hq'.2
  have hr : ((appendixSwapPair p * appendixSwapPair q) *
      (appendixSwapPair p)⁻¹).IsSwap := by
    rw [hres]
    unfold appendixSwapPair
    apply Equiv.Perm.swap_isSwap_iff.mpr
    exact ne_of_lt (by simpa [appendixTranspositionPairs] using hqmem)
  have hqchosen : appendixCanonicalPairOfSwap hr = q := by
    apply appendixSwapPair_injective (appendixCanonicalPairOfSwap_mem hr) hqmem
    rw [appendixCanonicalPairOfSwap_spec hr, hres]
  have hinv : appendixDisjointMapInv
      ⟨appendixSwapPair p * appendixSwapPair q, p⟩
      (appendixDisjointMap_mem hz) = ⟨p, appendixCanonicalPairOfSwap hr⟩ := by
    dsimp [appendixDisjointMapInv]
  dsimp [appendixDisjointMap]
  rw [hinv, hqchosen]

lemma appendixDisjointMap_map {N : ℕ}
    {z : Sigma fun _ : Equiv.Perm (Fin N) => Fin N × Fin N}
    (hz : z ∈ appendixDoubleTranspositionFactorSet N) :
    appendixDisjointMap (appendixDisjointMapInv z hz) = z := by
  have hz' := Finset.mem_sigma.mp hz
  have hpf : z.2 ∈ appendixTranspositionPairs N ∧
      appendixSwapPair z.2 ∈ z.1.cycleFactorsFinset :=
    Finset.mem_filter.mp hz'.2
  have hg : z.1.cycleType = ({2, 2} : Multiset ℕ) := by
    simpa [appendixDoubleTranspositionFactorSet,
      appendixDoubleTranspositionClassSupport] using hz'.1
  have hr : (z.1 * (appendixSwapPair z.2)⁻¹).IsSwap :=
    appendixDisjointResidual_isSwap hg hpf.1 hpf.2
  have hqspec := appendixCanonicalPairOfSwap_spec hr
  have hcomm : Commute (appendixSwapPair z.2) z.1 :=
    Equiv.Perm.self_mem_cycle_factors_commute hpf.2
  have hinv : appendixDisjointMapInv z hz =
      ⟨z.2, appendixCanonicalPairOfSwap hr⟩ := by
    dsimp [appendixDisjointMapInv]
  rw [hinv]
  apply Sigma.ext
  · dsimp [appendixDisjointMap]
    rw [hqspec]
    calc
      appendixSwapPair z.2 *
          (z.1 * (appendixSwapPair z.2)⁻¹) =
          (appendixSwapPair z.2 * z.1) *
            (appendixSwapPair z.2)⁻¹ := by
              rw [mul_assoc]
      _ = (z.1 * appendixSwapPair z.2) *
          (appendixSwapPair z.2)⁻¹ := by
            rw [hcomm.eq]
      _ = z.1 := by
        rw [mul_assoc, mul_inv_cancel, mul_one]
  · rfl

lemma appendixDoubleTranspositionCycleFactor_isSwap {N : ℕ}
    {g : Equiv.Perm (Fin N)} (hg : g.cycleType = ({2, 2} : Multiset ℕ))
    {c : Equiv.Perm (Fin N)} (hc : c ∈ g.cycleFactorsFinset) : c.IsSwap := by
  have hcval : c ∈ g.cycleFactorsFinset.1 := by
    simpa using hc
  have hmem : c.supportFinset.card ∈ g.cycleType := by
    rw [Equiv.Perm.cycleType_def]
    exact Multiset.mem_map.mpr ⟨c, hcval, rfl⟩
  have hcard : c.supportFinset.card = 2 := by
    rw [hg] at hmem
    simpa using hmem
  have hcycle : c.IsCycle :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  apply Equiv.Perm.isSwap_iff_cycleType.mpr
  rw [hcycle.cycleType, hcard]

lemma appendixDoubleTranspositionFactorSet_card {N : ℕ}
    {g : Equiv.Perm (Fin N)} (hg : g.cycleType = ({2, 2} : Multiset ℕ)) :
    ((appendixTranspositionPairs N).filter
      (fun p => appendixSwapPair p ∈ g.cycleFactorsFinset)).card =
        g.cycleFactorsFinset.card := by
  refine Finset.card_bij'
    (fun p _ => appendixSwapPair p)
    (fun c hc =>
      appendixCanonicalPairOfSwap (appendixDoubleTranspositionCycleFactor_isSwap hg hc))
    ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro c hc
    apply Finset.mem_filter.mpr
    refine ⟨appendixCanonicalPairOfSwap_mem
      (appendixDoubleTranspositionCycleFactor_isSwap hg hc), ?_⟩
    rw [appendixCanonicalPairOfSwap_spec
      (appendixDoubleTranspositionCycleFactor_isSwap hg hc)]
    exact hc
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hps : (appendixSwapPair p).IsSwap := by
      unfold appendixSwapPair
      apply Equiv.Perm.swap_isSwap_iff.mpr
      exact ne_of_lt (by
        simpa [appendixTranspositionPairs] using hp'.1)
    apply appendixSwapPair_injective (appendixCanonicalPairOfSwap_mem hps) hp'.1
    simpa using appendixCanonicalPairOfSwap_spec hps
  · intro c hc
    exact appendixCanonicalPairOfSwap_spec
      (appendixDoubleTranspositionCycleFactor_isSwap hg hc)

lemma appendixDoubleTranspositionCycleFactors_card {N : ℕ}
    {g : Equiv.Perm (Fin N)} (hg : g.cycleType = ({2, 2} : Multiset ℕ)) :
    g.cycleFactorsFinset.card = 2 := by
  have h := congrArg Multiset.card (Equiv.Perm.cycleType_def g)
  rw [hg] at h
  simpa using h.symm

lemma appendixDisjointSource_card {N : ℕ} :
    (appendixDisjointSource N).card =
      (appendixDoubleTranspositionFactorSet N).card := by
  refine Finset.card_bij' (fun z _ => appendixDisjointMap z)
    (fun z hz => appendixDisjointMapInv z hz) ?_ ?_ ?_ ?_
  · intro z hz
    exact appendixDisjointMap_mem hz
  · intro z hz
    exact appendixDisjointMapInv_mem hz
  · intro z hz
    simpa using appendixDisjointMapInv_map hz
  · intro z hz
    simpa using appendixDisjointMap_map hz

lemma appendixDisjointSource_card_eq_twice_class_card {N : ℕ} :
    (appendixDisjointSource N).card =
      2 * (appendixDoubleTranspositionClassSupport N).card := by
  rw [appendixDisjointSource_card]
  unfold appendixDoubleTranspositionFactorSet
  rw [Finset.card_sigma]
  have hsum_card :
      ∑ g ∈ appendixDoubleTranspositionClassSupport N, (2 : ℕ) =
        2 * (appendixDoubleTranspositionClassSupport N).card := by
    simp [Finset.sum_const]
    ring
  rw [← hsum_card]
  apply Finset.sum_congr rfl
  intro g hg
  have hg22 : g.cycleType = ({2, 2} : Multiset ℕ) := by
    simpa [appendixDoubleTranspositionClassSupport] using hg
  rw [appendixDoubleTranspositionFactorSet_card hg22,
    appendixDoubleTranspositionCycleFactors_card hg22]

lemma appendixDisjointFilter_card {N : ℕ} (hN : 4 ≤ N)
    {p : Fin N × Fin N} (hp : p ∈ appendixTranspositionPairs N) :
    ((appendixTranspositionPairs N).filter (appendixDisjointPair p)).card =
      (N - 2) * (N - 3) / 2 := by
  have hplt : p.1 < p.2 := by
    simpa [appendixTranspositionPairs] using hp
  let s : Finset (Fin N) := (Finset.univ.erase p.1).erase p.2
  have hp2mem : p.2 ∈ Finset.univ.erase p.1 := by
    simp [ne_of_gt hplt]
  have hs_card : s.card = N - 2 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hp2mem]
    simp
    omega
  have hfilter :
      (appendixTranspositionPairs N).filter (appendixDisjointPair p) =
        (s ×ˢ s).filter (fun q : Fin N × Fin N => q.1 < q.2) := by
    ext q
    simp [s, appendixTranspositionPairs, appendixDisjointPair, ne_comm,
      and_assoc, and_left_comm, and_comm]
  rw [hfilter, ForMathlib.card_filter_lt_product, hs_card]
  rw [show N - 2 - 1 = N - 3 by omega]

lemma appendixDisjointSource_card_eq_pair_mul_filter {N : ℕ} (hN : 4 ≤ N) :
    (appendixDisjointSource N).card =
      (appendixTranspositionPairs N).card * ((N - 2) * (N - 3) / 2) := by
  unfold appendixDisjointSource
  rw [Finset.card_sigma]
  calc
    ∑ p ∈ appendixTranspositionPairs N,
        ((appendixTranspositionPairs N).filter (appendixDisjointPair p)).card =
        ∑ p ∈ appendixTranspositionPairs N,
          ((N - 2) * (N - 3) / 2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [appendixDisjointFilter_card hN hp]
    _ = (appendixTranspositionPairs N).card *
        ((N - 2) * (N - 3) / 2) := by
      rw [Finset.sum_const]
      simp

lemma appendixDisjointFactorizationSum_eq_factorPointSum (N : ℕ) :
    appendixDisjointFactorizationSum N =
      ∑ z ∈ appendixDoubleTranspositionFactorSet N,
        MonoidAlgebra.of ℂ (Equiv.Perm (Fin N)) z.1 := by
  unfold appendixDisjointFactorizationSum
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => appendixDisjointMap z)
    (fun z hz => appendixDisjointMapInv z hz) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact appendixDisjointMap_mem hz
  · intro z hz
    exact appendixDisjointMapInv_mem hz
  · intro z hz
    simpa using appendixDisjointMapInv_map hz
  · intro z hz
    simpa using appendixDisjointMap_map hz
  · intro z hz
    rw [appendixPairTerm_mul]
    rfl

lemma appendixContentSquareSum_real {N : ℕ} (lam : Nat.Partition N) :
    appendixContentSquareSum lam =
      ((appendixContentSquareSum lam).re : ℂ) := by
  apply Complex.ext <;>
    norm_num [appendixContentSquareSum, pow_two, Complex.mul_re, Complex.mul_im]

/-- The uniform average of a complex-valued function on a finite carrier. -/
def appendixComplexAverage {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (∑ x, f x) / (Fintype.card α : ℂ)

/-- The normalized Hermitian pairing on complex-valued functions. -/
def appendixComplexInner {α : Type*} [Fintype α] (f g : α → ℂ) : ℂ :=
  appendixComplexAverage (fun x => star (f x) * g x)

/-- A Hermitian self-pairing is the normalized average of pointwise squared norms. -/
lemma appendixComplexInner_self_eq_normSq_average
    {α : Type*} [Fintype α] [Nonempty α] (g : α → ℂ) :
    appendixComplexInner g g =
      (((∑ x : α, Complex.normSq (g x)) /
        (Fintype.card α : ℝ) : ℝ) : ℂ) := by
  have hcardC : (Fintype.card α : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  unfold appendixComplexInner appendixComplexAverage
  apply Complex.ext
  · rw [Complex.div_re]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    field_simp [hcardC]
  · rw [Complex.div_im]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    apply Finset.sum_eq_zero
    intro x hx
    ring

lemma appendixComplexAverage_add {α : Type*} [Fintype α] (f g : α → ℂ) :
    appendixComplexAverage (fun x => f x + g x) =
      appendixComplexAverage f + appendixComplexAverage g := by
  unfold appendixComplexAverage
  simp only [Finset.sum_add_distrib]
  ring

lemma appendixComplexAverage_sub {α : Type*} [Fintype α] (f g : α → ℂ) :
    appendixComplexAverage (fun x => f x - g x) =
      appendixComplexAverage f - appendixComplexAverage g := by
  unfold appendixComplexAverage
  simp only [Finset.sum_sub_distrib]
  ring

lemma appendixComplexAverage_smul {α : Type*} [Fintype α] (a : ℂ) (f : α → ℂ) :
    appendixComplexAverage (fun x => a * f x) = a * appendixComplexAverage f := by
  unfold appendixComplexAverage
  rw [← Finset.mul_sum]
  ring

lemma appendixComplexInner_add_right {α : Type*} [Fintype α] (f g h : α → ℂ) :
    appendixComplexInner f (g + h) =
      appendixComplexInner f g + appendixComplexInner f h := by
  unfold appendixComplexInner
  rw [show (fun x => star (f x) * (g + h) x) =
      (fun x => star (f x) * g x + star (f x) * h x) by
    funext x
    simp only [Pi.add_apply, mul_add]]
  rw [appendixComplexAverage_add]

lemma appendixComplexInner_sub_right {α : Type*} [Fintype α] (f g h : α → ℂ) :
    appendixComplexInner f (g - h) =
      appendixComplexInner f g - appendixComplexInner f h := by
  unfold appendixComplexInner
  rw [show (fun x => star (f x) * (g - h) x) =
      (fun x => star (f x) * g x - star (f x) * h x) by
    funext x
    simp only [Pi.sub_apply, mul_sub]]
  rw [appendixComplexAverage_sub]

lemma appendixComplexInner_add_left {α : Type*} [Fintype α] (f g h : α → ℂ) :
    appendixComplexInner (f + g) h =
      appendixComplexInner f h + appendixComplexInner g h := by
  unfold appendixComplexInner
  rw [show (fun x => star ((f + g) x) * h x) =
      (fun x => star (f x) * h x + star (g x) * h x) by
    funext x
    simp only [Pi.add_apply, star_add]
    ring]
  rw [appendixComplexAverage_add]

lemma appendixComplexInner_sub_left {α : Type*} [Fintype α] (f g h : α → ℂ) :
    appendixComplexInner (f - g) h =
      appendixComplexInner f h - appendixComplexInner g h := by
  unfold appendixComplexInner
  rw [show (fun x => star ((f - g) x) * h x) =
      (fun x => star (f x) * h x - star (g x) * h x) by
    funext x
    simp only [Pi.sub_apply, star_sub]
    ring]
  rw [appendixComplexAverage_sub]

lemma appendixComplexInner_smul_right {α : Type*} [Fintype α] (a : ℂ)
    (f g : α → ℂ) :
    appendixComplexInner f (a • g) = a * appendixComplexInner f g := by
  unfold appendixComplexInner
  rw [show (fun x => star (f x) * (a • g) x) =
      (fun x => a * (star (f x) * g x)) by
    funext x
    simp only [Pi.smul_apply]
    ring]
  exact appendixComplexAverage_smul a _

lemma appendixComplexInner_smul_left {α : Type*} [Fintype α] (a : ℂ)
    (f g : α → ℂ) :
    appendixComplexInner (a • f) g = star a * appendixComplexInner f g := by
  unfold appendixComplexInner
  rw [show (fun x => star ((a • f) x) * g x) =
      (fun x => star a * (star (f x) * g x)) by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [star_mul]
    ring]
  exact appendixComplexAverage_smul (star a) _

lemma appendixComplexInner_sum_right {α ι : Type*} [Fintype α] [DecidableEq ι]
    (s : Finset ι) (f : α → ℂ) (g : ι → α → ℂ) :
    appendixComplexInner f (∑ i ∈ s, g i) =
      ∑ i ∈ s, appendixComplexInner f (g i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [appendixComplexInner, appendixComplexAverage]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [appendixComplexInner_add_right, ih]

lemma appendixComplexInner_sum_left {α ι : Type*} [Fintype α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℂ) (g : α → ℂ) :
    appendixComplexInner (∑ i ∈ s, f i) g =
      ∑ i ∈ s, appendixComplexInner (f i) g := by
  induction s using Finset.induction_on with
  | empty =>
      simp [appendixComplexInner, appendixComplexAverage]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [appendixComplexInner_add_left, ih]

/-- The adjoint of a permutation action for the uniform Hermitian pairing is the action of the
inverse permutation. -/

lemma appendixComplexInner_functionAction_adjoint
    {N c : ℕ} {κ : Fin c → ℕ} (g : Equiv.Perm (Fin N))
    (f k : Slice.FKN.Multislice N c κ → ℂ) :
    appendixComplexInner f (Slice.FKN.functionAction κ g k) =
      appendixComplexInner (Slice.FKN.functionAction κ g.symm f) k := by
  let F : Slice.FKN.Multislice N c κ → ℂ :=
    fun u => star (f u) * Slice.FKN.functionAction κ g k u
  have hsum := (Slice.FKN.permActionEquiv (κ := κ) g.symm).sum_comp F
  have hpoint :
      (fun u => F ((Slice.FKN.permActionEquiv (κ := κ) g.symm) u)) =
        (fun u =>
          star (Slice.FKN.functionAction κ g.symm f u) * k u) := by
    funext u
    have hgg : g.symm * g = (1 : Equiv.Perm (Fin N)) := by
      ext x
      simp
    simp only [F, Slice.FKN.functionAction, Slice.FKN.permActionEquiv,
      Slice.FKN.smul_eq_permAction_inv]
    change star (f (Slice.FKN.permAction g.symm u)) *
      k (Slice.FKN.permAction g
        (Slice.FKN.permAction g.symm u)) =
      star (f (Slice.FKN.permAction g.symm u)) * k u
    rw [show Slice.FKN.permAction g
        (Slice.FKN.permAction g.symm u) = u by
      rw [← Slice.FKN.permAction_mul, hgg,
        Slice.FKN.permAction_one]]
  unfold appendixComplexInner appendixComplexAverage
  rw [← Fintype.card_congr (Slice.FKN.permActionEquiv (κ := κ) g.symm)]
  rw [← hsum]
  rw [hpoint]

lemma appendixComplexInner_functionAction_involution
    {N c : ℕ} {κ : Fin c → ℕ} (g : Equiv.Perm (Fin N))
    (hginv : g.symm = g) (f k : Slice.FKN.Multislice N c κ → ℂ) :
    appendixComplexInner f (Slice.FKN.functionAction κ g k) =
      appendixComplexInner (Slice.FKN.functionAction κ g f) k := by
  rw [appendixComplexInner_functionAction_adjoint, hginv]

lemma appendixDoubleTransposition_involution {N : ℕ}
    {g : Equiv.Perm (Fin N)}
    (hg : g ∈ appendixDoubleTranspositionClassSupport N) :
    g.symm = g := by
  have hcycle : g.cycleType = ({2, 2} : Multiset ℕ) := by
    simpa [appendixDoubleTranspositionClassSupport] using hg
  have horder : orderOf g = 2 := by
    rw [← Equiv.Perm.lcm_cycleType g, hcycle]
    norm_num
  have hpow : g ^ 2 = (1 : Equiv.Perm (Fin N)) := by
    rw [← horder]
    exact pow_orderOf_eq_one g
  have hmul : g * g = (1 : Equiv.Perm (Fin N)) := by
    simpa [pow_two] using hpow
  have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_left hmul
  rw [Equiv.Perm.inv_def] at hinv
  exact hinv

lemma appendixMultisliceFunctionAction_mul
    {N c : ℕ} {κ : Fin c → ℕ}
    (p q : Equiv.Perm (Fin N))
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    Slice.FKN.functionAction κ p
        (Slice.FKN.functionAction κ q f) =
      Slice.FKN.functionAction κ (p * q) f := by
  funext u
  dsimp [Slice.FKN.functionAction]
  simp only [Slice.FKN.smul_eq_permAction_inv, inv_inv]
  rw [← Slice.FKN.permAction_mul]

lemma appendixMultisliceFunctionAction_one
    {N c : ℕ} {κ : Fin c → ℕ}
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    Slice.FKN.functionAction κ 1 f = f := by
  funext u
  dsimp [Slice.FKN.functionAction]
  simp

lemma appendixMultisliceFunctionAction_swap_involutive
    {N c : ℕ} {κ : Fin c → ℕ}
    (p : Fin N × Fin N)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    Slice.FKN.functionAction κ (appendixSwapPair p)
        (Slice.FKN.functionAction κ (appendixSwapPair p) f) = f := by
  rw [appendixMultisliceFunctionAction_mul]
  have hp : appendixSwapPair p * appendixSwapPair p =
      (1 : Equiv.Perm (Fin N)) := by
    simp [appendixSwapPair]
  rw [hp]
  exact appendixMultisliceFunctionAction_one f

lemma appendixMultisliceFunctionAction_swap_commute
    {N c : ℕ} {κ : Fin c → ℕ}
    (p q : Fin N × Fin N)
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (hd : appendixDisjointPair p q)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    Slice.FKN.functionAction κ (appendixSwapPair p)
      (Slice.FKN.functionAction κ (appendixSwapPair q) f) =
    Slice.FKN.functionAction κ (appendixSwapPair q)
      (Slice.FKN.functionAction κ (appendixSwapPair p) f) := by
  rw [appendixMultisliceFunctionAction_mul,
    appendixMultisliceFunctionAction_mul]
  rw [(appendixDisjointSwapPair hp hq hd).commute.eq]

/-- The signed four-term disjoint derivative on complex-valued multislice functions. -/
def appendixDisjointSecondDerivComplex {N c : ℕ} {κ : Fin c → ℕ}
    (p q : Fin N × Fin N)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    Slice.FKN.Multislice N c κ → ℂ :=
  f - Slice.FKN.functionAction κ (appendixSwapPair p) f -
      Slice.FKN.functionAction κ (appendixSwapPair q) f +
      Slice.FKN.functionAction κ (appendixSwapPair p)
        (Slice.FKN.functionAction κ (appendixSwapPair q) f)

lemma appendixDisjointPair_comm {N : ℕ} {p q : Fin N × Fin N} :
    appendixDisjointPair p q → appendixDisjointPair q p := by
  rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  exact ⟨h₁₁.symm, h₂₁.symm, h₁₂.symm, h₂₂.symm⟩

lemma appendixDisjointSource_sum_swap {N : ℕ} {β : Type*} [AddCommMonoid β]
    (g : (Fin N × Fin N) → β) :
    (∑ z ∈ appendixDisjointSource N, g z.1) =
      ∑ z ∈ appendixDisjointSource N, g z.2 := by
  refine Finset.sum_bij'
    (fun z _ => ⟨z.2, z.1⟩)
    (fun z _ => ⟨z.2, z.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rcases z with ⟨p, q⟩
    have hz' := Finset.mem_sigma.mp hz
    apply Finset.mem_sigma.mpr
    exact ⟨(Finset.mem_filter.mp hz'.2).1, by
      apply Finset.mem_filter.mpr
      exact ⟨hz'.1, appendixDisjointPair_comm (Finset.mem_filter.mp hz'.2).2⟩⟩
  · intro z hz
    rcases z with ⟨p, q⟩
    have hz' := Finset.mem_sigma.mp hz
    apply Finset.mem_sigma.mpr
    exact ⟨(Finset.mem_filter.mp hz'.2).1, by
      apply Finset.mem_filter.mpr
      exact ⟨hz'.1, appendixDisjointPair_comm (Finset.mem_filter.mp hz'.2).2⟩⟩
  · intro z hz
    apply Sigma.ext
    · rfl
    · rfl
  · intro z hz
    apply Sigma.ext
    · rfl
    · rfl
  · intro z hz
    rfl

lemma appendixDisjointSource_sum_firstAction {N c : ℕ} (hN : 4 ≤ N)
    {κ : Fin c → ℕ}
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    (∑ z ∈ appendixDisjointSource N,
      Slice.FKN.functionAction κ (appendixSwapPair z.1) f) =
      ((N - 2) * (N - 3) / 2 : ℕ) •
        (∑ p ∈ appendixTranspositionPairs N,
          Slice.FKN.functionAction κ (appendixSwapPair p) f) := by
  change (∑ z ∈ (appendixTranspositionPairs N).sigma
      (fun p => (appendixTranspositionPairs N).filter (appendixDisjointPair p)),
      Slice.FKN.functionAction κ (appendixSwapPair z.1) f) = _
  rw [← Finset.sum_sigma'
    (appendixTranspositionPairs N)
    (fun p => (appendixTranspositionPairs N).filter (appendixDisjointPair p))
    (fun p q => Slice.FKN.functionAction κ (appendixSwapPair p) f)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_const]
  rw [appendixDisjointFilter_card hN hp]

lemma appendixDisjointSource_sum_secondAction {N c : ℕ} (hN : 4 ≤ N)
    {κ : Fin c → ℕ}
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    (∑ z ∈ appendixDisjointSource N,
      Slice.FKN.functionAction κ (appendixSwapPair z.2) f) =
      ((N - 2) * (N - 3) / 2 : ℕ) •
        (∑ p ∈ appendixTranspositionPairs N,
          Slice.FKN.functionAction κ (appendixSwapPair p) f) := by
  rw [← appendixDisjointSource_sum_swap (fun p =>
    Slice.FKN.functionAction κ (appendixSwapPair p) f)]
  exact appendixDisjointSource_sum_firstAction hN f

/-- A disjoint transposition derivative is self-adjoint for the normalized Hermitian pairing. -/
lemma appendixComplexInner_disjointSecondDerivComplex_selfAdjoint
    {N c : ℕ} {κ : Fin c → ℕ}
    (p q : Fin N × Fin N)
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (hd : appendixDisjointPair p q)
    (f k : Slice.FKN.Multislice N c κ → ℂ) :
    appendixComplexInner (appendixDisjointSecondDerivComplex p q f) k =
      appendixComplexInner f (appendixDisjointSecondDerivComplex p q k) := by
  let pOp : (Slice.FKN.Multislice N c κ → ℂ) →ₗ[ℂ]
      (Slice.FKN.Multislice N c κ → ℂ) :=
    Slice.FKN.functionAction κ (appendixSwapPair p)
  let qOp : (Slice.FKN.Multislice N c κ → ℂ) →ₗ[ℂ]
      (Slice.FKN.Multislice N c κ → ℂ) :=
    Slice.FKN.functionAction κ (appendixSwapPair q)
  have hpAdj (g h : Slice.FKN.Multislice N c κ → ℂ) :
      appendixComplexInner (pOp g) h = appendixComplexInner g (pOp h) := by
    simpa [pOp, appendixSwapPair] using
      (appendixComplexInner_functionAction_adjoint
        (appendixSwapPair p) g h).symm
  have hqAdj (g h : Slice.FKN.Multislice N c κ → ℂ) :
      appendixComplexInner (qOp g) h = appendixComplexInner g (qOp h) := by
    simpa [qOp, appendixSwapPair] using
      (appendixComplexInner_functionAction_adjoint
        (appendixSwapPair q) g h).symm
  have hpq (g : Slice.FKN.Multislice N c κ → ℂ) :
      pOp (qOp g) = qOp (pOp g) := by
    dsimp [pOp, qOp]
    exact appendixMultisliceFunctionAction_swap_commute p q hp hq hd g
  change appendixComplexInner
      (f - pOp f - qOp f + pOp (qOp f)) k =
    appendixComplexInner f
      (k - pOp k - qOp k + pOp (qOp k))
  simp only [appendixComplexInner_add_left, appendixComplexInner_sub_left,
    appendixComplexInner_add_right, appendixComplexInner_sub_right]
  rw [hpAdj, hqAdj]
  rw [show appendixComplexInner (pOp (qOp f)) k =
      appendixComplexInner f (pOp (qOp k)) by
    rw [hpAdj, hqAdj, hpq]]

/-- For a fixed disjoint pair `p, q`, the energy of the disjoint second derivative `Δ` satisfies
`⟨Δf, Δf⟩ = 4 ⟨f, Δf⟩`. -/
lemma appendixComplexInner_disjointSecondDerivComplex_sq
    {N c : ℕ} {κ : Fin c → ℕ}
    (p q : Fin N × Fin N)
    (hp : p ∈ appendixTranspositionPairs N)
    (hq : q ∈ appendixTranspositionPairs N)
    (hd : appendixDisjointPair p q)
    (f : Slice.FKN.Multislice N c κ → ℂ) :
    appendixComplexInner (appendixDisjointSecondDerivComplex p q f)
        (appendixDisjointSecondDerivComplex p q f) =
      4 * appendixComplexInner f (appendixDisjointSecondDerivComplex p q f) := by
  let pOp : (Slice.FKN.Multislice N c κ → ℂ) →ₗ[ℂ]
      (Slice.FKN.Multislice N c κ → ℂ) :=
    Slice.FKN.functionAction κ (appendixSwapPair p)
  let qOp : (Slice.FKN.Multislice N c κ → ℂ) →ₗ[ℂ]
      (Slice.FKN.Multislice N c κ → ℂ) :=
    Slice.FKN.functionAction κ (appendixSwapPair q)
  have hpOp (g : Slice.FKN.Multislice N c κ → ℂ) : pOp (pOp g) = g := by
    dsimp [pOp]
    exact appendixMultisliceFunctionAction_swap_involutive p g
  have hqOp (g : Slice.FKN.Multislice N c κ → ℂ) : qOp (qOp g) = g := by
    dsimp [qOp]
    exact appendixMultisliceFunctionAction_swap_involutive q g
  have hpq (g : Slice.FKN.Multislice N c κ → ℂ) :
      pOp (qOp g) = qOp (pOp g) := by
    dsimp [pOp, qOp]
    exact appendixMultisliceFunctionAction_swap_commute p q hp hq hd g
  have hD2 :
      appendixDisjointSecondDerivComplex p q
          (appendixDisjointSecondDerivComplex p q f) =
        (4 : ℂ) • appendixDisjointSecondDerivComplex p q f := by
    change (f - pOp f - qOp f + pOp (qOp f) -
        pOp (f - pOp f - qOp f + pOp (qOp f)) -
        qOp (f - pOp f - qOp f + pOp (qOp f)) +
        pOp (qOp (f - pOp f - qOp f + pOp (qOp f)))) =
      (4 : ℂ) • (f - pOp f - qOp f + pOp (qOp f))
    simp only [map_sub, map_add, smul_add, smul_sub, hpOp, hqOp, hpq]
    module
  calc
    appendixComplexInner (appendixDisjointSecondDerivComplex p q f)
        (appendixDisjointSecondDerivComplex p q f) =
        appendixComplexInner f
          (appendixDisjointSecondDerivComplex p q
            (appendixDisjointSecondDerivComplex p q f)) :=
      appendixComplexInner_disjointSecondDerivComplex_selfAdjoint
        p q hp hq hd f (appendixDisjointSecondDerivComplex p q f)
    _ = appendixComplexInner f
        ((4 : ℂ) • appendixDisjointSecondDerivComplex p q f) := by
      rw [hD2]
    _ = 4 * appendixComplexInner f
        (appendixDisjointSecondDerivComplex p q f) := by
      rw [appendixComplexInner_smul_right]

/-- The content-square sum of a Young diagram, written row by row. -/

lemma appendix_content_square_rows (w : List ℕ) :
    (∑ p ∈ YoungDiagram.cellsOfRowLens w,
        ((((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) ^ 2)) =
      ∑ i ∈ Finset.range w.length, ∑ j ∈ Finset.range (w.getD i 0),
        ((((j : ℤ) - (i : ℤ) : ℤ) : ℂ) ^ 2) := by
  let rows : Finset ℕ := Finset.range w.length
  let rowSet : ℕ → Finset (ℕ × ℕ) :=
    fun i => ({i} : Finset ℕ) ×ˢ Finset.range (w.getD i 0)
  have hdis : (↑rows : Set ℕ).PairwiseDisjoint rowSet := by
    intro i hi j hj hij
    change Disjoint (rowSet i) (rowSet j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hpi' := (Finset.mem_product.mp hpi).1
    have hpj' := (Finset.mem_product.mp hpj).1
    simp only [Finset.mem_singleton] at hpi' hpj'
    exact hij (hpi'.symm.trans hpj')
  have hbi : rows.biUnion rowSet = YoungDiagram.cellsOfRowLens w := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      have hpi' := Finset.mem_product.mp (show p ∈ rowSet i from hpi)
      have hfirst : p.1 = i := Finset.mem_singleton.mp hpi'.1
      subst i
      rw [YoungDiagram.mem_cellsOfRowLens]
      have hi' : p.1 < w.length := Finset.mem_range.mp hi
      have hget : w.getD p.1 0 = w[p.1] := List.getD_eq_getElem w 0 hi'
      have h2 := hpi'.2
      rw [hget] at h2
      exact ⟨hi', Finset.mem_range.mp h2⟩
    · intro hp
      rw [YoungDiagram.mem_cellsOfRowLens] at hp
      obtain ⟨hi, hj⟩ := hp
      apply Finset.mem_biUnion.mpr
      have hi' : p.1 ∈ rows := Finset.mem_range.mpr hi
      refine ⟨p.1, hi', ?_⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_singleton.mpr rfl, ?_⟩
      have hget : w.getD p.1 0 = w[p.1] := List.getD_eq_getElem w 0 hi
      rw [hget]
      exact Finset.mem_range.mpr hj
  rw [← hbi, Finset.sum_biUnion hdis]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_product]
  simp only [Finset.sum_singleton]

lemma appendix_row_content_square_sum (i k : ℕ) :
    (∑ j ∈ Finset.range k,
        ((((j : ℤ) - (i : ℤ) : ℤ) : ℂ) ^ 2)) =
      (k : ℂ) *
        (2 * (k : ℂ)^2 - 3 * (k : ℂ) + 1 -
          6 * (i : ℂ) * (k : ℂ) + 6 * (i : ℂ) + 6 * (i : ℂ)^2) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

lemma appendix_content_square_rows_three (w : List ℕ) (hw : w.length ≤ 3) :
    (∑ p ∈ YoungDiagram.cellsOfRowLens w,
        ((((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) ^ 2)) =
      (w.getD 0 0 : ℂ) *
          (2 * (w.getD 0 0 : ℂ)^2 - 3 * (w.getD 0 0 : ℂ) + 1) / 6 +
        (w.getD 1 0 : ℂ) *
          (2 * (w.getD 1 0 : ℂ)^2 - 9 * (w.getD 1 0 : ℂ) + 13) / 6 +
        (w.getD 2 0 : ℂ) *
          (2 * (w.getD 2 0 : ℂ)^2 - 15 * (w.getD 2 0 : ℂ) + 37) / 6 := by
  rw [appendix_content_square_rows w]
  cases hlist : w with
  | nil =>
      simp
  | cons a t =>
      cases ht : t with
      | nil =>
          simp only [List.length_cons, List.length_nil, List.getD_cons_zero,
            List.getD_cons_succ, Finset.sum_range_succ,
            Finset.sum_range_zero, zero_add]
          have h0 := appendix_row_content_square_sum 0 a
          norm_num at h0 ⊢
          simpa using h0
      | cons b t =>
          cases ht' : t with
          | nil =>
              simp only [List.length_cons, List.length_nil, List.getD_cons_zero,
                List.getD_cons_succ, List.getD_nil, Finset.sum_range_succ,
                Finset.sum_range_zero, zero_add]
              have h0 := appendix_row_content_square_sum 0 a
              have h1 := appendix_row_content_square_sum 1 b
              norm_num at h0 h1 ⊢
              rw [h0, h1]
              ring
          | cons c t =>
              cases ht'' : t with
              | nil =>
                  simp only [List.length_cons, List.length_nil, List.getD_cons_zero,
                    List.getD_cons_succ, Finset.sum_range_succ,
                    Finset.sum_range_zero, zero_add]
                  have h0 := appendix_row_content_square_sum 0 a
                  have h1 := appendix_row_content_square_sum 1 b
                  have h2 := appendix_row_content_square_sum 2 c
                  norm_num at h0 h1 h2 ⊢
                  rw [h0, h1, h2]
                  ring
              | cons d t =>
                  simp [hlist, ht, ht', ht''] at *
                  omega

/-- The first content sum for the three-row partition `(N-k, k-s, s)`. -/
def appendixContentSumOne (N k s : ℝ) : ℝ :=
  (N - k) * (N - k - 1) / 2 +
    (k - s) * (k - s - 3) / 2 +
    s * (s - 5) / 2

/-- The second content-square sum for the three-row partition `(N-k, k-s, s)`. -/
def appendixContentSumTwo (N k s : ℝ) : ℝ :=
  (N - k) * (N - k - 1) * (2 * (N - k) - 1) / 6 +
    (k - s) * (2 * (k - s)^2 - 9 * (k - s) + 13) / 6 +
    s * (2 * s^2 - 15 * s + 37) / 6

/-- A function orthogonal to the constants and to every coordinate indicator is orthogonal to every
degree-one function, in the FKN normalization. -/

lemma appendixAverage_mul_zero_of_isDegreeOne
    {n c : ℕ} {κ : Fin c → ℕ}
    (f : Slice.FKN.Multislice n c κ → ℝ)
    (havg : Probability.avg f = 0)
    (hcoord : ∀ (j : Fin n) (i : Fin c),
      Probability.avg (fun u => f u * Slice.FKN.coordIndicator j i u) = 0)
    {g : Slice.FKN.Multislice n c κ → ℝ}
    (hg : Slice.FKN.IsDegreeOne g) :
    Probability.avg (fun u => f u * g u) = 0 := by
  change Slice.FKN.IsPolyDegreeOne g at hg
  rcases hg with ⟨c0, a, hga⟩
  have hconst : Probability.avg (fun u => f u * c0) = 0 := by
    calc
      Probability.avg (fun u => f u * c0) = Probability.avg (fun u => c0 * f u) := by
        apply congrArg Probability.avg
        funext u
        ring
      _ = c0 * Probability.avg f := Probability.avg_mul_left c0 f
      _ = 0 := by rw [havg, mul_zero]
  have hcoordinates : Probability.avg (fun u => f u *
      ∑ j : Fin n, ∑ i : Fin c, a j i * Slice.FKN.coordIndicator j i u) = 0 := by
    calc
      Probability.avg (fun u => f u *
          ∑ j : Fin n, ∑ i : Fin c, a j i * Slice.FKN.coordIndicator j i u) =
          Probability.avg (fun u => ∑ j : Fin n, ∑ i : Fin c,
            a j i * (f u * Slice.FKN.coordIndicator j i u)) := by
        apply congrArg Probability.avg
        funext u
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ j : Fin n, Probability.avg (fun u => ∑ i : Fin c,
          a j i * (f u * Slice.FKN.coordIndicator j i u)) := by
        rw [Probability.avg_sum_comm]
      _ = ∑ j : Fin n, ∑ i : Fin c,
          Probability.avg (fun u => a j i *
            (f u * Slice.FKN.coordIndicator j i u)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Probability.avg_sum_comm]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        apply Finset.sum_eq_zero
        intro i hi
        rw [Probability.avg_mul_left, hcoord j i, mul_zero]
  rw [hga]
  calc
    Probability.avg (fun u => f u *
        (c0 + ∑ j : Fin n, ∑ i : Fin c,
          a j i * Slice.FKN.coordIndicator j i u)) =
        Probability.avg (fun u => f u * c0 + f u *
          ∑ j : Fin n, ∑ i : Fin c,
            a j i * Slice.FKN.coordIndicator j i u) := by
      apply congrArg Probability.avg
      funext u
      ring
    _ = Probability.avg (fun u => f u * c0) +
        Probability.avg (fun u => f u *
          ∑ j : Fin n, ∑ i : Fin c,
            a j i * Slice.FKN.coordIndicator j i u) := Probability.avg_add _ _
    _ = 0 := by rw [hconst, hcoordinates, add_zero]

/-- A real function orthogonal to the constants and the coordinate indicators is orthogonal, for
the Hermitian pairing, to every complex function whose real and imaginary parts have degree one. -/

lemma appendixComplexInner_real_of_isDegreeOne_parts
    {n c : ℕ} {κ : Fin c → ℕ}
    (f : Slice.FKN.Multislice n c κ → ℝ)
    (havg : Probability.avg f = 0)
    (hcoord : ∀ (j : Fin n) (i : Fin c),
      Probability.avg (fun u => f u * Slice.FKN.coordIndicator j i u) = 0)
    {g : Slice.FKN.Multislice n c κ → ℂ}
    (hgre : Slice.FKN.IsDegreeOne (fun u => (g u).re))
    (hgim : Slice.FKN.IsDegreeOne (fun u => (g u).im)) :
    appendixComplexInner (fun u => (f u : ℂ)) g = 0 := by
  have hreal := appendixAverage_mul_zero_of_isDegreeOne f havg hcoord hgre
  have himag := appendixAverage_mul_zero_of_isDegreeOne f havg hcoord hgim
  have hcast (q : Slice.FKN.Multislice n c κ → ℝ) :
      appendixComplexAverage (fun u => (q u : ℂ)) = (Probability.avg q : ℂ) := by
    unfold appendixComplexAverage Probability.avg
    push_cast
    rfl
  have hprod :
      (fun u => star (f u : ℂ) * g u) =
        (fun u => ((f u * (g u).re : ℝ) : ℂ) +
          Complex.I * ((f u * (g u).im : ℝ) : ℂ)) := by
    funext u
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im]
  unfold appendixComplexInner
  rw [hprod, appendixComplexAverage_add, appendixComplexAverage_smul,
    hcast, hcast, hreal, himag]
  simp

/-- Orthogonality of `h` to the constants and to `L₁` on the BKM multislice gives the corresponding
orthogonality of its transport to the FKN multislice. -/

lemma appendix_bkm_fkn_orthogonality
    (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ)
    (hconst : Probability.avgOn (multislice n) h = 0)
    (hL1 : ∀ (i : Fin (wordLen n)) (a : ZMod 3),
      Probability.avgOn (multislice n) (fun x => h x * coordIndicator i a x) = 0) :
    Probability.avg (fun u : Slice.FKN.Multislice (wordLen n) 3
        (fun _ : Fin 3 => 2 * n) => h ((bkmVertexToFkn n).symm u).1) = 0 ∧
      ∀ (j : Fin (wordLen n)) (i : Fin 3),
        Probability.avg (fun u : Slice.FKN.Multislice (wordLen n) 3
          (fun _ : Fin 3 => 2 * n) =>
            h ((bkmVertexToFkn n).symm u).1 *
              Slice.FKN.coordIndicator j i u) = 0 := by
  let f : Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n) → ℝ :=
    fun u => h ((bkmVertexToFkn n).symm u).1
  have havg : Probability.avg f = 0 := by
    have ht := avgOn_multislice_eq_avg_fkn n h
    rw [hconst] at ht
    exact ht.symm
  have hcoord : ∀ (j : Fin (wordLen n)) (i : Fin 3),
      Probability.avg (fun u => f u * Slice.FKN.coordIndicator j i u) = 0 := by
    intro j i
    have hc := hL1 j ((ZMod.finEquiv 3) i)
    have hunc :
        Probability.avgOn (multislice n)
          (fun x => h x *
            (if x j = (ZMod.finEquiv 3) i then (1 : ℝ) else 0)) = 0 := by
      have hsplit :
          Probability.avgOn (multislice n)
              (fun x => h x *
                (if x j = (ZMod.finEquiv 3) i then (1 : ℝ) else 0)) =
            Probability.avgOn (multislice n)
              (fun x => h x * coordIndicator j ((ZMod.finEquiv 3) i) x) +
              Probability.avgOn (multislice n) (fun x => h x * (1 / 3 : ℝ)) := by
        unfold Probability.avgOn
        split
        · simp
        · rw [← add_div, ← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hxi : x j = (ZMod.finEquiv 3) i
          · simp [coordIndicator, hxi]
            ring
          · simp [coordIndicator, hxi]
      rw [hsplit, hc]
      have hconst' :
          Probability.avgOn (multislice n) (fun x => h x * (1 / 3 : ℝ)) = 0 := by
        by_cases hs : multislice n = ∅
        · simp [hs, Probability.avgOn]
        · have hcard : (multislice n).card ≠ 0 := by
            intro hzero
            apply hs
            exact Finset.card_eq_zero.mp hzero
          have hconst_eq :
              (∑ x ∈ multislice n, h x) / ((multislice n).card : ℝ) = 0 := by
            simpa [Probability.avgOn, hcard] using hconst
          have hcardR : ((multislice n).card : ℝ) ≠ 0 := by
            exact_mod_cast hcard
          have hsum : (∑ x ∈ multislice n, h x) = 0 := by
            exact (div_eq_zero_iff.mp hconst_eq).resolve_right hcardR
          unfold Probability.avgOn
          rw [dite_eq_right hcard]
          have hsum_scaled :
              (∑ x ∈ multislice n, h x * (1 / 3 : ℝ)) = 0 := by
            calc
              (∑ x ∈ multislice n, h x * (1 / 3 : ℝ)) =
                  ∑ x ∈ multislice n, (1 / 3 : ℝ) * h x := by
                apply Finset.sum_congr rfl
                intro x hx
                ring
              _ = (1 / 3 : ℝ) * ∑ x ∈ multislice n, h x := by
                rw [Finset.mul_sum]
              _ = 0 := by rw [hsum]; ring
          rw [hsum_scaled, zero_div]
      rw [hconst', add_zero]
    have ht := avgOn_multislice_eq_avg_fkn n
      (fun x => h x *
        (if x j = (ZMod.finEquiv 3) i then (1 : ℝ) else 0))
    rw [hunc] at ht
    have hfun :
        (fun u : Slice.FKN.Multislice (wordLen n) 3
            (fun _ : Fin 3 => 2 * n) =>
          f u * Slice.FKN.coordIndicator j i u) =
        (fun u => (fun x => h x *
          (if x j = (ZMod.finEquiv 3) i then (1 : ℝ) else 0))
            ((bkmVertexToFkn n).symm u).1) := by
      funext u
      change h ((bkmVertexToFkn n).symm u).1 *
          (if u.1 j = i then (1 : ℝ) else 0) =
        h ((bkmVertexToFkn n).symm u).1 *
          (if ((bkmVertexToFkn n).symm u).1 j = (ZMod.finEquiv 3) i
            then (1 : ℝ) else 0)
      have heq :
          u.1 j = i ↔ ((bkmVertexToFkn n).symm u).1 j = (ZMod.finEquiv 3) i := by
        change u.1 j = i ↔ (ZMod.finEquiv 3) (u.1 j) = (ZMod.finEquiv 3) i
        exact (ZMod.finEquiv 3).apply_eq_iff_eq
      simp [heq]
    exact (congrArg Probability.avg hfun).trans ht.symm
  exact ⟨by simpa [f] using havg, by simpa [f] using hcoord⟩

/-- The numerator `P_{N,k,s}` obtained from the appendix character-ratio formulas. -/
def appendixP (N k s : ℝ) : ℝ :=
  N * (N - 1) * (N - 2) * (N - 3) / 4 -
      appendixContentSumOne N k s * (N - 2) * (N - 3) +
      (appendixContentSumOne N k s)^2 -
      3 * appendixContentSumTwo N k s + N * (N - 1)

/-- The shifted numerator `Q_{N,k,s} = P_{N,k,s} - 2N(N-3)`. -/
def appendixQ (N k s : ℝ) : ℝ :=
  appendixP N k s - 2 * N * (N - 3)

/-- The residual polynomial `B_{k,s}` in the appendix factorization. -/
def appendixB (k s : ℝ) : ℝ :=
  k^3 + k^2 * s - k * s^2 - 9 * k - s^3 + 6 * s^2 - 9 * s + 12

/-- The exact algebraic factorization of the appendix's shifted numerator. -/
lemma appendixQ_eq_factorization (k s m : ℝ) :
    appendixQ (2 * k - s + m) k s =
      (k - s) * appendixB k s +
        m * (k - 2) * (2 * k^2 + 3 * k - 2 * s^2 - 3) +
        m^2 * (k - 2) * (k + 1) := by
  dsimp [appendixQ, appendixP, appendixContentSumOne, appendixContentSumTwo, appendixB]
  ring

/-- The residual polynomial is nonnegative on the integer partition range `k ≥ 2` and
`0 ≤ s ≤ k/2`.  The proof uses the equivalent decomposition `k = 2s + r`: the cases `s = 0`
and `s = 1` are explicit, while `s ≥ 2` is a sum of two nonnegative products. -/
lemma appendixB_nonneg (k s : ℕ) (hk : 2 ≤ k) (hs : 2 * s ≤ k) :
    0 ≤ appendixB (k : ℝ) (s : ℝ) := by
  by_cases hs0 : s = 0
  · have hfactor :
        appendixB (k : ℝ) 0 = (k : ℝ) * ((k : ℝ)^2 - 9) + 12 := by
      dsimp [appendixB]
      ring
    by_cases hk2 : k = 2
    · have hresult : 0 ≤ appendixB (k : ℝ) 0 := by
        rw [hfactor, hk2]
        norm_num
      simpa [hs0] using hresult
    · have hk3 : 3 ≤ k := by omega
      have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hsq : 0 ≤ (k : ℝ)^2 - 9 := by
        nlinarith [sq_nonneg ((k : ℝ) - 3)]
      have hprod : 0 ≤ (k : ℝ) * ((k : ℝ)^2 - 9) :=
        mul_nonneg (by positivity) hsq
      have hresult : 0 ≤ appendixB (k : ℝ) 0 := by
        rw [hfactor]
        nlinarith
      simpa [hs0] using hresult
  · by_cases hs1 : s = 1
    · let r : ℕ := k - 2 * s
      have hkrNat : 2 * s + r = k := by
        dsimp [r]
        omega
      have hkr : (k : ℝ) = 2 * (s : ℝ) + (r : ℝ) := by
        exact_mod_cast hkrNat.symm
      have hr : 0 ≤ (r : ℝ) := by positivity
      have hinner : 0 ≤ (r : ℝ)^2 + 7 * (r : ℝ) + 6 := by
        nlinarith [sq_nonneg (r : ℝ)]
      have hprod : 0 ≤ (r : ℝ) * ((r : ℝ)^2 + 7 * (r : ℝ) + 6) :=
        mul_nonneg hr hinner
      have hfactor :
          appendixB (k : ℝ) 1 =
            (r : ℝ) * ((r : ℝ)^2 + 7 * (r : ℝ) + 6) := by
        dsimp [appendixB]
        rw [hkr, hs1]
        ring
      have hresult : 0 ≤ appendixB (k : ℝ) 1 := by
        rw [hfactor]
        exact hprod
      simpa [hs1] using hresult
    · have hs2 : 2 ≤ s := by omega
      let r : ℕ := k - 2 * s
      have hkrNat : 2 * s + r = k := by
        dsimp [r]
        omega
      have hkr : (k : ℝ) = 2 * (s : ℝ) + (r : ℝ) := by
        exact_mod_cast hkrNat.symm
      have hr : 0 ≤ (r : ℝ) := by positivity
      have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      have hbase1 : 0 ≤ (s : ℝ) - 1 := by nlinarith
      have hbase2 : 0 ≤ 3 * (s : ℝ)^2 + 5 * (s : ℝ) - 4 := by
        nlinarith [sq_nonneg ((s : ℝ) - 2)]
      have hbase :
          0 ≤ 3 * ((s : ℝ) - 1) *
            (3 * (s : ℝ)^2 + 5 * (s : ℝ) - 4) :=
        mul_nonneg (mul_nonneg (by norm_num) hbase1) hbase2
      have hrs : 0 ≤ (r : ℝ) * (s : ℝ) :=
        mul_nonneg hr (by nlinarith)
      have hinner :
          0 ≤ (r : ℝ)^2 + 7 * (r : ℝ) * (s : ℝ) +
            15 * (s : ℝ)^2 - 9 := by
        nlinarith [sq_nonneg ((s : ℝ) - 2), sq_nonneg (r : ℝ)]
      have hprod :
          0 ≤ (r : ℝ) *
            ((r : ℝ)^2 + 7 * (r : ℝ) * (s : ℝ) +
              15 * (s : ℝ)^2 - 9) :=
        mul_nonneg hr hinner
      have hfactor :
          appendixB (k : ℝ) (s : ℝ) =
            (r : ℝ) *
                ((r : ℝ)^2 + 7 * (r : ℝ) * (s : ℝ) +
                  15 * (s : ℝ)^2 - 9) +
              3 * ((s : ℝ) - 1) *
                (3 * (s : ℝ)^2 + 5 * (s : ℝ) - 4) := by
        dsimp [appendixB]
        rw [hkr]
        ring
      have hresult : 0 ≤ appendixB (k : ℝ) (s : ℝ) := by
        rw [hfactor]
        exact add_nonneg hprod hbase
      simpa using hresult

/-- The appendix's three-row polynomial bound `P_{N,k,s} ≥ 2N(N-3)`, after the content-sum
substitution, for `N = 2k-s+m` and the integer partition range. -/
theorem appendixP_ge_bound (k s m : ℕ) (hk : 2 ≤ k) (hs : 2 * s ≤ k) :
    appendixP (2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) (k : ℝ) (s : ℝ) ≥
      2 * (2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) *
        ((2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) - 3) := by
  have hq :
      0 ≤ appendixQ (2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) (k : ℝ) (s : ℝ) := by
    rw [appendixQ_eq_factorization]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsR : 0 ≤ (s : ℝ) := by positivity
    have hksR : 0 ≤ (k : ℝ) - (s : ℝ) := by
      have hsk : s ≤ k := by omega
      exact_mod_cast (show 0 ≤ k - s by omega)
    have hB := appendixB_nonneg k s hk hs
    have hmR : 0 ≤ (m : ℝ) := by positivity
    have hkmR : 0 ≤ (k : ℝ) - 2 := by
      exact_mod_cast (show 0 ≤ k - 2 by omega)
    have hkpR : 0 ≤ (k : ℝ) + 1 := by nlinarith
    have hdiff : 0 ≤ (k : ℝ) - 2 * (s : ℝ) := by
      exact_mod_cast (show 0 ≤ k - 2 * s by omega)
    have hsum : 0 ≤ (k : ℝ) + 2 * (s : ℝ) := by nlinarith
    have hsq : 0 ≤ (k : ℝ)^2 - 4 * (s : ℝ)^2 := by
      nlinarith [mul_nonneg hdiff hsum]
    have hquad : 0 ≤ 2 * (k : ℝ)^2 + 3 * (k : ℝ) -
        2 * (s : ℝ)^2 - 3 := by
      nlinarith [hsq, sq_nonneg ((k : ℝ) - 2)]
    have hterm₁ : 0 ≤ ((k : ℝ) - (s : ℝ)) * appendixB (k : ℝ) (s : ℝ) :=
      mul_nonneg hksR hB
    have hterm₂ : 0 ≤ (m : ℝ) * ((k : ℝ) - 2) *
        (2 * (k : ℝ)^2 + 3 * (k : ℝ) - 2 * (s : ℝ)^2 - 3) :=
      mul_nonneg (mul_nonneg hmR hkmR) hquad
    have hterm₃ : 0 ≤ (m : ℝ)^2 * ((k : ℝ) - 2) * ((k : ℝ) + 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hkmR) hkpR
    nlinarith [hterm₁, hterm₂, hterm₃]
  unfold appendixQ at hq
  nlinarith [hq]

/-- The case `s = 0` of `appendixP_ge_dirichlet_sq`: with `k = b + 2`, the difference of the two
sides is a polynomial with nonnegative coefficients in `b, m`. -/
lemma appendixP_ge_dirichlet_sq_zero (b m : ℕ) (N k s : ℝ)
    (hs : s = 0) (hk : k = (b : ℝ) + 2) (hN : N = 2 * k - s + (m : ℝ)) :
    (N * (N - 1) - 2 * appendixContentSumOne N k s) ^ 2 * (N - 2) * (N - 3)
      ≤ 16 * appendixP N k s * N * (N - 1) := by
  have key :
      16 * appendixP N k s * N * (N - 1)
          - (N * (N - 1) - 2 * appendixContentSumOne N k s) ^ 2 * (N - 2) * (N - 3)
        =
            2016 + 2640 * (m : ℝ) + 6720 * (b : ℝ) + 1232 * (m : ℝ) ^ 2 +
            7664 * (b : ℝ) * (m : ℝ) + 9144 * (b : ℝ) ^ 2 + 240 * (m : ℝ) ^ 3 +
            3104 * (b : ℝ) * (m : ℝ) ^ 2 + 8708 * (b : ℝ) ^ 2 * (m : ℝ) + 6552 * (b : ℝ) ^ 3 +
            16 * (m : ℝ) ^ 4 + 528 * (b : ℝ) * (m : ℝ) ^ 3 + 2812 * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 +
            4856 * (b : ℝ) ^ 3 * (m : ℝ) + 2616 * (b : ℝ) ^ 4 + 32 * (b : ℝ) * (m : ℝ) ^ 4 +
            348 * (b : ℝ) ^ 2 * (m : ℝ) ^ 3 + 1096 * (b : ℝ) ^ 3 * (m : ℝ) ^ 2 +
            1332 * (b : ℝ) ^ 4 * (m : ℝ) + 552 * (b : ℝ) ^ 5 + 12 * (b : ℝ) ^ 2 * (m : ℝ) ^ 4 +
            72 * (b : ℝ) ^ 3 * (m : ℝ) ^ 3 + 156 * (b : ℝ) ^ 4 * (m : ℝ) ^ 2 +
            144 * (b : ℝ) ^ 5 * (m : ℝ) + 48 * (b : ℝ) ^ 6 := by
    subst hN
    subst hk
    subst hs
    simp only [appendixP, appendixContentSumOne, appendixContentSumTwo]
    ring
  nlinarith [key, (by positivity : (0:ℝ) ≤
      2016 + 2640 * (m : ℝ) + 6720 * (b : ℝ) + 1232 * (m : ℝ) ^ 2 + 7664 * (b : ℝ) * (m : ℝ) +
      9144 * (b : ℝ) ^ 2 + 240 * (m : ℝ) ^ 3 + 3104 * (b : ℝ) * (m : ℝ) ^ 2 +
      8708 * (b : ℝ) ^ 2 * (m : ℝ) + 6552 * (b : ℝ) ^ 3 + 16 * (m : ℝ) ^ 4 +
      528 * (b : ℝ) * (m : ℝ) ^ 3 + 2812 * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 +
      4856 * (b : ℝ) ^ 3 * (m : ℝ) + 2616 * (b : ℝ) ^ 4 + 32 * (b : ℝ) * (m : ℝ) ^ 4 +
      348 * (b : ℝ) ^ 2 * (m : ℝ) ^ 3 + 1096 * (b : ℝ) ^ 3 * (m : ℝ) ^ 2 +
      1332 * (b : ℝ) ^ 4 * (m : ℝ) + 552 * (b : ℝ) ^ 5 + 12 * (b : ℝ) ^ 2 * (m : ℝ) ^ 4 +
      72 * (b : ℝ) ^ 3 * (m : ℝ) ^ 3 + 156 * (b : ℝ) ^ 4 * (m : ℝ) ^ 2 +
      144 * (b : ℝ) ^ 5 * (m : ℝ) + 48 * (b : ℝ) ^ 6)]

/-- The case `s ≥ 1` of `appendixP_ge_dirichlet_sq`: with `s = u + 1` and `k = 2 * s + b`, the
difference is again a polynomial with nonnegative coefficients, now in `u, b, m`. -/
lemma appendixP_ge_dirichlet_sq_succ (u b m : ℕ) (N k s : ℝ)
    (hs : s = (u : ℝ) + 1) (hk : k = 2 * s + (b : ℝ)) (hN : N = 2 * k - s + (m : ℝ)) :
    (N * (N - 1) - 2 * appendixContentSumOne N k s) ^ 2 * (N - 2) * (N - 3)
      ≤ 16 * appendixP N k s * N * (N - 1) := by
  have key :
      16 * appendixP N k s * N * (N - 1)
          - (N * (N - 1) - 2 * appendixContentSumOne N k s) ^ 2 * (N - 2) * (N - 3)
        =
            432 * (m : ℝ) + 1440 * (b : ℝ) + 2448 * (u : ℝ) + 432 * (m : ℝ) ^ 2 +
            3024 * (b : ℝ) * (m : ℝ) + 3840 * (b : ℝ) ^ 2 + 5136 * (u : ℝ) * (m : ℝ) +
            12720 * (u : ℝ) * (b : ℝ) + 10656 * (u : ℝ) ^ 2 + 144 * (m : ℝ) ^ 3 +
            1856 * (b : ℝ) * (m : ℝ) ^ 2 + 5244 * (b : ℝ) ^ 2 * (m : ℝ) + 4024 * (b : ℝ) ^ 3 +
            3216 * (u : ℝ) * (m : ℝ) ^ 2 + 17544 * (u : ℝ) * (b : ℝ) * (m : ℝ) +
            20004 * (u : ℝ) * (b : ℝ) ^ 2 + 14796 * (u : ℝ) ^ 2 * (m : ℝ) +
            33264 * (u : ℝ) ^ 2 * (b : ℝ) + 18180 * (u : ℝ) ^ 3 + 16 * (m : ℝ) ^ 4 +
            432 * (b : ℝ) * (m : ℝ) ^ 3 + 2196 * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 +
            3768 * (b : ℝ) ^ 3 * (m : ℝ) + 2048 * (b : ℝ) ^ 4 + 784 * (u : ℝ) * (m : ℝ) ^ 3 +
            7552 * (u : ℝ) * (b : ℝ) * (m : ℝ) ^ 2 + 19096 * (u : ℝ) * (b : ℝ) ^ 2 * (m : ℝ) +
            13800 * (u : ℝ) * (b : ℝ) ^ 3 + 6540 * (u : ℝ) ^ 2 * (m : ℝ) ^ 2 +
            32208 * (u : ℝ) ^ 2 * (b : ℝ) * (m : ℝ) + 34692 * (u : ℝ) ^ 2 * (b : ℝ) ^ 2 +
            17760 * (u : ℝ) ^ 3 * (m : ℝ) + 37968 * (u : ℝ) ^ 3 * (b : ℝ) + 15156 * (u : ℝ) ^ 4 +
            32 * (b : ℝ) * (m : ℝ) ^ 4 + 324 * (b : ℝ) ^ 2 * (m : ℝ) ^ 3 +
            1000 * (b : ℝ) ^ 3 * (m : ℝ) ^ 2 + 1212 * (b : ℝ) ^ 4 * (m : ℝ) + 504 * (b : ℝ) ^ 5 +
            64 * (u : ℝ) * (m : ℝ) ^ 4 + 1176 * (u : ℝ) * (b : ℝ) * (m : ℝ) ^ 3 +
            5276 * (u : ℝ) * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 + 8440 * (u : ℝ) * (b : ℝ) ^ 3 * (m : ℝ) +
            4388 * (u : ℝ) * (b : ℝ) ^ 4 + 1072 * (u : ℝ) ^ 2 * (m : ℝ) ^ 3 +
            9168 * (u : ℝ) ^ 2 * (b : ℝ) * (m : ℝ) ^ 2 +
            21648 * (u : ℝ) ^ 2 * (b : ℝ) ^ 2 * (m : ℝ) + 14984 * (u : ℝ) ^ 2 * (b : ℝ) ^ 3 +
            5160 * (u : ℝ) ^ 3 * (m : ℝ) ^ 2 + 23952 * (u : ℝ) ^ 3 * (b : ℝ) * (m : ℝ) +
            24816 * (u : ℝ) ^ 3 * (b : ℝ) ^ 2 + 9612 * (u : ℝ) ^ 4 * (m : ℝ) +
            19872 * (u : ℝ) ^ 4 * (b : ℝ) + 6156 * (u : ℝ) ^ 5 + 12 * (b : ℝ) ^ 2 * (m : ℝ) ^ 4 +
            72 * (b : ℝ) ^ 3 * (m : ℝ) ^ 3 + 156 * (b : ℝ) ^ 4 * (m : ℝ) ^ 2 +
            144 * (b : ℝ) ^ 5 * (m : ℝ) + 48 * (b : ℝ) ^ 6 +
            48 * (u : ℝ) * (b : ℝ) * (m : ℝ) ^ 4 + 408 * (u : ℝ) * (b : ℝ) ^ 2 * (m : ℝ) ^ 3 +
            1152 * (u : ℝ) * (b : ℝ) ^ 3 * (m : ℝ) ^ 2 + 1320 * (u : ℝ) * (b : ℝ) ^ 4 * (m : ℝ) +
            528 * (u : ℝ) * (b : ℝ) ^ 5 + 48 * (u : ℝ) ^ 2 * (m : ℝ) ^ 4 +
            744 * (u : ℝ) ^ 2 * (b : ℝ) * (m : ℝ) ^ 3 +
            3060 * (u : ℝ) ^ 2 * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 +
            4632 * (u : ℝ) ^ 2 * (b : ℝ) ^ 3 * (m : ℝ) + 2316 * (u : ℝ) ^ 2 * (b : ℝ) ^ 4 +
            432 * (u : ℝ) ^ 3 * (m : ℝ) ^ 3 + 3456 * (u : ℝ) ^ 3 * (b : ℝ) * (m : ℝ) ^ 2 +
            7776 * (u : ℝ) ^ 3 * (b : ℝ) ^ 2 * (m : ℝ) + 5184 * (u : ℝ) ^ 3 * (b : ℝ) ^ 3 +
            1404 * (u : ℝ) ^ 4 * (m : ℝ) ^ 2 + 6264 * (u : ℝ) ^ 4 * (b : ℝ) * (m : ℝ) +
            6264 * (u : ℝ) ^ 4 * (b : ℝ) ^ 2 + 1944 * (u : ℝ) ^ 5 * (m : ℝ) +
            3888 * (u : ℝ) ^ 5 * (b : ℝ) + 972 * (u : ℝ) ^ 6 := by
    subst hN
    subst hk
    subst hs
    simp only [appendixP, appendixContentSumOne, appendixContentSumTwo]
    ring
  nlinarith [key, (by positivity : (0:ℝ) ≤
      432 * (m : ℝ) + 1440 * (b : ℝ) + 2448 * (u : ℝ) + 432 * (m : ℝ) ^ 2 +
      3024 * (b : ℝ) * (m : ℝ) + 3840 * (b : ℝ) ^ 2 + 5136 * (u : ℝ) * (m : ℝ) +
      12720 * (u : ℝ) * (b : ℝ) + 10656 * (u : ℝ) ^ 2 + 144 * (m : ℝ) ^ 3 +
      1856 * (b : ℝ) * (m : ℝ) ^ 2 + 5244 * (b : ℝ) ^ 2 * (m : ℝ) + 4024 * (b : ℝ) ^ 3 +
      3216 * (u : ℝ) * (m : ℝ) ^ 2 + 17544 * (u : ℝ) * (b : ℝ) * (m : ℝ) +
      20004 * (u : ℝ) * (b : ℝ) ^ 2 + 14796 * (u : ℝ) ^ 2 * (m : ℝ) +
      33264 * (u : ℝ) ^ 2 * (b : ℝ) + 18180 * (u : ℝ) ^ 3 + 16 * (m : ℝ) ^ 4 +
      432 * (b : ℝ) * (m : ℝ) ^ 3 + 2196 * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 +
      3768 * (b : ℝ) ^ 3 * (m : ℝ) + 2048 * (b : ℝ) ^ 4 + 784 * (u : ℝ) * (m : ℝ) ^ 3 +
      7552 * (u : ℝ) * (b : ℝ) * (m : ℝ) ^ 2 + 19096 * (u : ℝ) * (b : ℝ) ^ 2 * (m : ℝ) +
      13800 * (u : ℝ) * (b : ℝ) ^ 3 + 6540 * (u : ℝ) ^ 2 * (m : ℝ) ^ 2 +
      32208 * (u : ℝ) ^ 2 * (b : ℝ) * (m : ℝ) + 34692 * (u : ℝ) ^ 2 * (b : ℝ) ^ 2 +
      17760 * (u : ℝ) ^ 3 * (m : ℝ) + 37968 * (u : ℝ) ^ 3 * (b : ℝ) + 15156 * (u : ℝ) ^ 4 +
      32 * (b : ℝ) * (m : ℝ) ^ 4 + 324 * (b : ℝ) ^ 2 * (m : ℝ) ^ 3 +
      1000 * (b : ℝ) ^ 3 * (m : ℝ) ^ 2 + 1212 * (b : ℝ) ^ 4 * (m : ℝ) + 504 * (b : ℝ) ^ 5 +
      64 * (u : ℝ) * (m : ℝ) ^ 4 + 1176 * (u : ℝ) * (b : ℝ) * (m : ℝ) ^ 3 +
      5276 * (u : ℝ) * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 + 8440 * (u : ℝ) * (b : ℝ) ^ 3 * (m : ℝ) +
      4388 * (u : ℝ) * (b : ℝ) ^ 4 + 1072 * (u : ℝ) ^ 2 * (m : ℝ) ^ 3 +
      9168 * (u : ℝ) ^ 2 * (b : ℝ) * (m : ℝ) ^ 2 + 21648 * (u : ℝ) ^ 2 * (b : ℝ) ^ 2 * (m : ℝ) +
      14984 * (u : ℝ) ^ 2 * (b : ℝ) ^ 3 + 5160 * (u : ℝ) ^ 3 * (m : ℝ) ^ 2 +
      23952 * (u : ℝ) ^ 3 * (b : ℝ) * (m : ℝ) + 24816 * (u : ℝ) ^ 3 * (b : ℝ) ^ 2 +
      9612 * (u : ℝ) ^ 4 * (m : ℝ) + 19872 * (u : ℝ) ^ 4 * (b : ℝ) + 6156 * (u : ℝ) ^ 5 +
      12 * (b : ℝ) ^ 2 * (m : ℝ) ^ 4 + 72 * (b : ℝ) ^ 3 * (m : ℝ) ^ 3 +
      156 * (b : ℝ) ^ 4 * (m : ℝ) ^ 2 + 144 * (b : ℝ) ^ 5 * (m : ℝ) + 48 * (b : ℝ) ^ 6 +
      48 * (u : ℝ) * (b : ℝ) * (m : ℝ) ^ 4 + 408 * (u : ℝ) * (b : ℝ) ^ 2 * (m : ℝ) ^ 3 +
      1152 * (u : ℝ) * (b : ℝ) ^ 3 * (m : ℝ) ^ 2 + 1320 * (u : ℝ) * (b : ℝ) ^ 4 * (m : ℝ) +
      528 * (u : ℝ) * (b : ℝ) ^ 5 + 48 * (u : ℝ) ^ 2 * (m : ℝ) ^ 4 +
      744 * (u : ℝ) ^ 2 * (b : ℝ) * (m : ℝ) ^ 3 + 3060 * (u : ℝ) ^ 2 * (b : ℝ) ^ 2 * (m : ℝ) ^ 2 +
      4632 * (u : ℝ) ^ 2 * (b : ℝ) ^ 3 * (m : ℝ) + 2316 * (u : ℝ) ^ 2 * (b : ℝ) ^ 4 +
      432 * (u : ℝ) ^ 3 * (m : ℝ) ^ 3 + 3456 * (u : ℝ) ^ 3 * (b : ℝ) * (m : ℝ) ^ 2 +
      7776 * (u : ℝ) ^ 3 * (b : ℝ) ^ 2 * (m : ℝ) + 5184 * (u : ℝ) ^ 3 * (b : ℝ) ^ 3 +
      1404 * (u : ℝ) ^ 4 * (m : ℝ) ^ 2 + 6264 * (u : ℝ) ^ 4 * (b : ℝ) * (m : ℝ) +
      6264 * (u : ℝ) ^ 4 * (b : ℝ) ^ 2 + 1944 * (u : ℝ) ^ 5 * (m : ℝ) +
      3888 * (u : ℝ) ^ 5 * (b : ℝ) + 972 * (u : ℝ) ^ 6)]

/-- **The `k`-dependent appendix polynomial estimate.**

`16 P_{N,k,s} N(N-1) ≥ (N(N-1) - 2C₁)²(N-2)(N-3)` for every three-row parameter triple, i.e.
`(1/4)(1 - r_λ)² ≤ appendixSpechtScalar N λ` after dividing by `N(N-1)(N-2)(N-3)·N(N-1)`. This
is the estimate needed for the Section 4 comparison of Theorem B in `Slice.BKM.Gap` without a
correction term; `appendixP_ge_bound` above is its `k = 2` specialization and keeps no
`k`-dependence. -/
theorem appendixP_ge_dirichlet_sq (k s m : ℕ) (hk : 2 ≤ k) (hs : 2 * s ≤ k) :
    ((2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) * ((2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) - 1)
          - 2 * appendixContentSumOne (2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) (k : ℝ) (s : ℝ)) ^ 2
        * ((2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) - 2)
        * ((2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) - 3)
      ≤ 16 * appendixP (2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) (k : ℝ) (s : ℝ)
          * (2 * (k : ℝ) - (s : ℝ) + (m : ℝ))
          * ((2 * (k : ℝ) - (s : ℝ) + (m : ℝ)) - 1) := by
  rcases Nat.eq_zero_or_pos s with hs0 | hs1
  · subst hs0
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, k = b + 2 := ⟨k - 2, by omega⟩
    exact appendixP_ge_dirichlet_sq_zero b m _ _ _ (by norm_num)
      (by push_cast; ring) rfl
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, s = u + 1 := ⟨s - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, k = 2 * (u + 1) + b := ⟨k - 2 * (u + 1), by omega⟩
    exact appendixP_ge_dirichlet_sq_succ u b m _ _ _ (by push_cast; ring)
      (by push_cast; ring) rfl

/-- On the balanced multislice, the FKN permutation action of a transposition on the transport of
`h` is the BKM coordinate swap `swapCoords`. The FKN action is the inverse permutation action on
multislice points, while the BKM swap is a coordinate pullback. -/

lemma appendix_bkm_fkn_swap_action
    (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ)
    (p : Fin (wordLen n) × Fin (wordLen n))
    (u : Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n)) :
      Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
        (appendixSwapPair p)
        (fun v => (h ((bkmVertexToFkn n).symm v).1 : ℂ)) u =
      (h (swapCoords p.1 p.2 ((bkmVertexToFkn n).symm u).1) : ℂ) := by
  have hword :
      ((bkmVertexToFkn n).symm
          (Slice.FKN.permAction (appendixSwapPair p) u)).1 =
        swapCoords p.1 p.2 ((bkmVertexToFkn n).symm u).1 := by
    funext i
    rfl
  simpa [Slice.FKN.functionAction, Slice.FKN.smul_eq_permAction_inv,
    appendixSwapPair] using congrArg (fun x => (h x : ℂ)) hword

lemma appendix_bkm_fkn_disjoint_deriv_action
    (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ)
    (p q : Fin (wordLen n) × Fin (wordLen n))
    (hp : p ∈ appendixTranspositionPairs (wordLen n))
    (hq : q ∈ appendixTranspositionPairs (wordLen n))
    (hd : appendixDisjointPair p q)
    (u : Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n)) :
    appendixDisjointSecondDerivComplex p q
        (fun v => (h ((bkmVertexToFkn n).symm v).1 : ℂ)) u =
      (disjointSecondDeriv h p.1 p.2 q.1 q.2
        ((bkmVertexToFkn n).symm u).1 : ℂ) := by
  let F : Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n) → ℂ :=
    fun v => (h ((bkmVertexToFkn n).symm v).1 : ℂ)
  have hp' := appendix_bkm_fkn_swap_action n h p u
  have hqfun :
      Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
          (appendixSwapPair q) F =
        fun v =>
          (h (swapCoords q.1 q.2 ((bkmVertexToFkn n).symm v).1) : ℂ) := by
    funext v
    exact appendix_bkm_fkn_swap_action n h q v
  have hcomm :
      swapCoords q.1 q.2
          (swapCoords p.1 p.2 ((bkmVertexToFkn n).symm u).1) =
        swapCoords p.1 p.2
          (swapCoords q.1 q.2 ((bkmVertexToFkn n).symm u).1) := by
    have hperm :
        appendixSwapPair p * appendixSwapPair q =
          appendixSwapPair q * appendixSwapPair p :=
      (appendixDisjointSwapPair hp hq hd).commute.eq
    funext i
    change ((bkmVertexToFkn n).symm u).1
        ((appendixSwapPair p * appendixSwapPair q) i) =
      ((bkmVertexToFkn n).symm u).1
        ((appendixSwapPair q * appendixSwapPair p) i)
    rw [hperm]
  have hqp_raw :
      Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
          (appendixSwapPair p)
          (fun v =>
            (h (swapCoords q.1 q.2 ((bkmVertexToFkn n).symm v).1) : ℂ)) u =
        (h (swapCoords q.1 q.2
          (swapCoords p.1 p.2 ((bkmVertexToFkn n).symm u).1)) : ℂ) := by
    simpa [Function.comp_apply] using
      (appendix_bkm_fkn_swap_action n
        (fun x => h (swapCoords q.1 q.2 x)) p u)
  have hqp_fun :
      Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
          (appendixSwapPair p)
          (fun v =>
            (h (swapCoords q.1 q.2 ((bkmVertexToFkn n).symm v).1) : ℂ)) u =
        (h (swapCoords p.1 p.2
          (swapCoords q.1 q.2 ((bkmVertexToFkn n).symm u).1)) : ℂ) := by
    rw [hqp_raw, hcomm]
  change F u -
      Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
        (appendixSwapPair p) F u -
      Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
        (appendixSwapPair q) F u +
      Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
        (appendixSwapPair p)
        (Slice.FKN.functionAction (fun _ : Fin 3 => 2 * n)
          (appendixSwapPair q) F) u = _
  rw [hp', hqfun, hqp_fun]
  simp [F, disjointSecondDeriv]

lemma appendix_bkm_fkn_disjoint_deriv_self_energy
    (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ)
    (p q : Fin (wordLen n) × Fin (wordLen n))
    (hp : p ∈ appendixTranspositionPairs (wordLen n))
    (hq : q ∈ appendixTranspositionPairs (wordLen n))
    (hd : appendixDisjointPair p q) :
    (appendixComplexInner
        (appendixDisjointSecondDerivComplex p q
          (fun v => (h ((bkmVertexToFkn n).symm v).1 : ℂ)))
        (appendixDisjointSecondDerivComplex p q
          (fun v => (h ((bkmVertexToFkn n).symm v).1 : ℂ)))).re =
      Probability.avgOn (multislice n) (fun x =>
        (disjointSecondDeriv h p.1 p.2 q.1 q.2 x) ^ 2) := by
  let d : Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n) → ℂ :=
    appendixDisjointSecondDerivComplex p q
      (fun v => (h ((bkmVertexToFkn n).symm v).1 : ℂ))
  have hsum : ∑ i : Fin 3, 2 * n = wordLen n := by
    simp [wordLen]
    ring
  have hnonempty : Nonempty (Slice.FKN.Multislice (wordLen n) 3
      (fun _ : Fin 3 => 2 * n)) := Slice.FKN.Multislice.nonempty hsum
  have hpoint :
      (fun u => Complex.normSq (d u)) =
        (fun u =>
          (disjointSecondDeriv h p.1 p.2 q.1 q.2
            ((bkmVertexToFkn n).symm u).1) ^ 2) := by
    funext u
    rw [show d u =
      appendixDisjointSecondDerivComplex p q
        (fun v => (h ((bkmVertexToFkn n).symm v).1 : ℂ)) u by rfl]
    rw [appendix_bkm_fkn_disjoint_deriv_action n h p q hp hq hd u]
    simp [pow_two]
  have havg_norm :
      Probability.avg (fun u => Complex.normSq (d u)) =
        Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h p.1 p.2 q.1 q.2 x) ^ 2) := by
    calc
      Probability.avg (fun u => Complex.normSq (d u)) =
          Probability.avg (fun u =>
            (disjointSecondDeriv h p.1 p.2 q.1 q.2
              ((bkmVertexToFkn n).symm u).1) ^ 2) :=
        congrArg Probability.avg hpoint
      _ = Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h p.1 p.2 q.1 q.2 x) ^ 2) :=
        (avgOn_multislice_eq_avg_fkn n (fun x =>
          (disjointSecondDeriv h p.1 p.2 q.1 q.2 x) ^ 2)).symm
  have hself : appendixComplexInner d d =
      (Probability.avg (fun u => Complex.normSq (d u)) : ℂ) := by
    rw [@appendixComplexInner_self_eq_normSq_average _ inferInstance hnonempty d]
    rfl
  change (appendixComplexInner d d).re = _
  rw [hself]
  simpa using havg_norm

end

end Slice.BKM.Exact
