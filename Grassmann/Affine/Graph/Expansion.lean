import Grassmann.Affine.Sampler.Incidence

/-!
# Finite weighted-graph expansion facts

Elementary facts about a finite graph with vertex masses and nonnegative edge weights, used in
the expansion argument on the affine Grassmann graph. If every nonempty proper cut has a crossing
edge of positive weight, there is a positive conductance constant `Φ` for all cuts of mass at
most `1/2` (`finite_connected_graph_conductance_pos_of_crossing`). Given such a `Φ` and a
partition of the vertices whose total boundary weight is small, some part has mass at least
`1 - ζ / Φ` (`exists_large_component_mass_of_conductance_partition`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteGraph

variable {V ι : Type*}

/-- The total weight of the edges from `S` to its complement. -/
def cutBoundaryMass [Fintype V] [DecidableEq V] (edge : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ (Finset.univ.filter fun y : V => y ∉ S), edge x y

/-- The total mass of a finite vertex set. -/
def setMass [DecidableEq V] (mass : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, mass x

/--
A single positive crossing edge gives positive weighted boundary mass, provided
all edge weights are nonnegative.
-/
theorem cutBoundaryMass_pos_of_crossing
    [Fintype V] [DecidableEq V] (edge : V → V → ℝ)
    (hnonneg : ∀ x y : V, 0 ≤ edge x y)
    {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (hxy : 0 < edge x y) :
    0 < cutBoundaryMass edge S := by
  classical
  let T : Finset V := Finset.univ.filter fun z : V => z ∉ S
  have hyT : y ∈ T := by
    simp [T, hy]
  have hinner_nonneg :
      ∀ z ∈ S, 0 ≤ ∑ u ∈ T, edge z u := by
    intro z _hz
    exact Finset.sum_nonneg fun u _hu => hnonneg z u
  have hinner_ge : edge x y ≤ ∑ u ∈ T, edge x u := by
    exact Finset.single_le_sum (fun u _hu => hnonneg x u) hyT
  have hboundary_ge : (∑ u ∈ T, edge x u) ≤ cutBoundaryMass edge S := by
    exact Finset.single_le_sum hinner_nonneg hx
  exact lt_of_lt_of_le hxy (hinner_ge.trans hboundary_ge)

/-- A finite family of positive real numbers has a positive uniform lower bound. -/
theorem exists_pos_le_of_finset_pos {α : Type*} (s : Finset α) (f : α → ℝ)
    (hpos : ∀ a ∈ s, 0 < f a) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ s, c ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | insert a s ha ih =>
      have hpos_s : ∀ b ∈ s, 0 < f b := by
        intro b hb
        exact hpos b (by simp [hb])
      rcases ih hpos_s with ⟨c, hc_pos, hc_le⟩
      refine ⟨min c (f a), lt_min hc_pos (hpos a (by simp)), ?_⟩
      intro b hb
      rw [Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · exact min_le_right c (f b)
      · exact (min_le_left c (f a)).trans (hc_le b hb)

/-- The nonempty proper vertex sets of mass at most `1/2`. -/
def conductanceCuts [Fintype V] [DecidableEq V] (mass : V → ℝ) : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V =>
    S.Nonempty ∧ S ≠ Finset.univ ∧ setMass mass S ≤ (1 / 2 : ℝ)

/--
If vertex masses are positive, edge weights are nonnegative, and every nonempty proper cut has a
crossing edge of positive weight, then there is `Φ > 0` with
`Φ * mass(S) ≤ boundaryWeight(S)` for every nonempty proper `S` of mass at most `1/2`.
-/
theorem finite_connected_graph_conductance_pos_of_crossing
    [Fintype V] [DecidableEq V] [Nonempty V]
    (mass : V → ℝ) (edge : V → V → ℝ)
    (hmass_pos : ∀ x : V, 0 < mass x)
    (hedge_nonneg : ∀ x y : V, 0 ≤ edge x y)
    (hcrossing :
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∃ x ∈ S, ∃ y : V, y ∉ S ∧ 0 < edge x y) :
    ∃ Φ : ℝ, 0 < Φ ∧
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        setMass mass S ≤ (1 / 2 : ℝ) →
          Φ * setMass mass S ≤ cutBoundaryMass edge S := by
  classical
  let cuts := conductanceCuts (V := V) mass
  by_cases hcuts_empty : cuts = ∅
  · refine ⟨1, by norm_num, ?_⟩
    intro S hS_nonempty hS_proper hS_half
    have hS_mem : S ∈ cuts := by
      simp [cuts, conductanceCuts, hS_nonempty, hS_proper]
      simpa using hS_half
    rw [hcuts_empty] at hS_mem
    simp at hS_mem
  · have hratio_pos :
        ∀ S ∈ cuts, 0 < cutBoundaryMass edge S / setMass mass S := by
      intro S hS
      have hS_data :
          S.Nonempty ∧ S ≠ Finset.univ ∧ setMass mass S ≤ (1 / 2 : ℝ) := by
        simpa [cuts, conductanceCuts] using hS
      rcases hcrossing S hS_data.1 hS_data.2.1 with ⟨x, hxS, y, hyS, hxy⟩
      have hboundary_pos : 0 < cutBoundaryMass edge S :=
        cutBoundaryMass_pos_of_crossing edge hedge_nonneg hxS hyS hxy
      have hmass_S_pos : 0 < setMass mass S := by
        unfold setMass
        exact Finset.sum_pos (fun x _hx => hmass_pos x) hS_data.1
      exact div_pos hboundary_pos hmass_S_pos
    rcases exists_pos_le_of_finset_pos cuts
        (fun S => cutBoundaryMass edge S / setMass mass S) hratio_pos with
      ⟨Φ, hΦ_pos, hΦ_le⟩
    refine ⟨Φ, hΦ_pos, ?_⟩
    intro S hS_nonempty hS_proper hS_half
    have hS_mem : S ∈ cuts := by
      simp [cuts, conductanceCuts, hS_nonempty, hS_proper]
      simpa using hS_half
    have hmass_S_pos : 0 < setMass mass S := by
      unfold setMass
      exact Finset.sum_pos (fun x _hx => hmass_pos x) hS_nonempty
    have hΦ_le_ratio :
        Φ ≤ cutBoundaryMass edge S / setMass mass S :=
      hΦ_le S hS_mem
    exact (le_div_iff₀ hmass_S_pos).1 hΦ_le_ratio

/--
Large part of a partition under conductance. Let parts `i` have masses summing to `1` and
boundary weights `boundary i` summing to at most `2ζ`. Suppose every part of mass at most `1/2`
satisfies `Φ * mass i ≤ boundary i`, every part of mass above `1/2` satisfies
`Φ * (1 - mass i) ≤ ζ`, and `0 < Φ`, `ζ < Φ / 2`. Then some part has mass at least `1 - ζ / Φ`.
-/
theorem exists_large_component_mass_of_conductance_partition
    [Fintype ι] [Nonempty ι]
    (mass boundary : ι → ℝ) {Φ ζ : ℝ}
    (hsum_mass : (∑ i : ι, mass i) = 1)
    (hcond_small : ∀ i : ι, mass i ≤ (1 / 2 : ℝ) → Φ * mass i ≤ boundary i)
    (hboundary_sum : (∑ i : ι, boundary i) ≤ 2 * ζ)
    (houtside_boundary : ∀ i : ι, (1 / 2 : ℝ) < mass i → Φ * (1 - mass i) ≤ ζ)
    (hΦ_pos : 0 < Φ)
    (hζ_small : ζ < Φ / 2) :
    ∃ i : ι, 1 - ζ / Φ ≤ mass i := by
  classical
  have hlarge_exists : ∃ i : ι, (1 / 2 : ℝ) < mass i := by
    by_contra hnot
    have hsmall : ∀ i : ι, mass i ≤ (1 / 2 : ℝ) := by
      intro i
      exact le_of_not_gt (fun hi => hnot ⟨i, hi⟩)
    have hcond_sum :
        Φ * (∑ i : ι, mass i) ≤ ∑ i : ι, boundary i := by
      calc
        Φ * (∑ i : ι, mass i) = ∑ i : ι, Φ * mass i := by
          rw [Finset.mul_sum]
        _ ≤ ∑ i : ι, boundary i := by
          exact Finset.sum_le_sum fun i _hi => hcond_small i (hsmall i)
    have hΦ_le_twoζ : Φ ≤ 2 * ζ := by
      rw [hsum_mass] at hcond_sum
      linarith
    linarith
  rcases hlarge_exists with ⟨i, hi⟩
  have hout : Φ * (1 - mass i) ≤ ζ := houtside_boundary i hi
  have houtside_le : 1 - mass i ≤ ζ / Φ := by
    exact (le_div_iff₀ hΦ_pos).2 (by rwa [mul_comm])
  exact ⟨i, by linarith⟩

end FiniteGraph

end

end Grassmann.Affine
