import Grassmann.DegreeOne.Multislice
import ForMathlib.Combinatorics.DisjointPairs
import Mathlib.Tactic.Linarith

/-!
# Boolean degree one on multislices with repeated colors

If every color occurs at least twice, two disjoint coordinate swaps can
be prescribed independently. A Boolean linear function cannot vary
under both swaps. This forces its dependence to a single coordinate.
-/

namespace Grassmann.DegreeOne.MultisliceTheory

open scoped BigOperators

noncomputable section

variable {m : ℕ} {k : Fin m → ℕ}

local notation "Coord" => Fin (∑ c, k c)

/-- Four distinct positions can be prescribed in two pairs of distinct colors. -/
theorem exists_multislice_four_colors (hk : ∀ c, 2 ≤ k c)
    {i j p q : Coord} (hij : i ≠ j) (hip : i ≠ p) (hiq : i ≠ q)
    (hjp : j ≠ p) (hjq : j ≠ q) (hpq : p ≠ q)
    {c d e g : Fin m} (hcd : c ≠ d) (heg : e ≠ g) :
    ∃ x : Multislice k, x.val i = c ∧ x.val j = d ∧ x.val p = e ∧ x.val q = g := by
  let src : Fin 4 → Coord := ![i, j, p, q]
  let first (color : Fin m) : Σ c, Fin (k c) := ⟨color, ⟨0, by have := hk color; omega⟩⟩
  let second (color : Fin m) : Σ c, Fin (k c) := ⟨color, ⟨1, by have := hk color; omega⟩⟩
  let dst : Fin 4 → Σ c, Fin (k c) := ![first c, first d, second e, second g]
  have hs : Function.Injective src := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [src, hij, hip, hiq, hjp, hjq, hpq]
  have hd : Function.Injective dst := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      first
      | exfalso
        have h := congrArg (fun z : Σ c, Fin (k c) => z.2.val) hab
        simp [dst, first, second] at h <;> contradiction
      | exfalso
        have h := congrArg Sigma.fst hab
        simp [dst, first, second, hcd, hcd.symm, heg, heg.symm] at h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair src
    (baseIndexEquiv (k := k) ∘ dst) hs ((baseIndexEquiv (k := k)).injective.comp hd)
  have hx (a : Fin 4) : (permColor (k := k) σ).val (src a) = (dst a).1 := by
    rw [permColor_apply, hσ a]
    simp [baseColor]
  exact ⟨permColor σ, hx 0, hx 1, hx 2, hx 3⟩

/-- Swap the two specified positions, preserving every color multiplicity. -/
def swapCoords (x : Multislice k) (i j : Coord) : Multislice k :=
  permColor ((Equiv.swap i j).trans (permToBase x))

theorem swapCoords_apply (x : Multislice k) (i j r : Coord) :
    (swapCoords x i j).val r = x.val (Equiv.swap i j r) := by
  exact baseColor_permToBase x (Equiv.swap i j r)

/-- The change in a linear form under a swap is the corresponding four-entry difference. -/
theorem swapCoords_linear_difference
    (f : Multislice k → ℝ) (b : Coord → Fin m → ℝ) (μ : ℝ)
    (hf : ∀ x, f x = μ + ∑ r, b r (x.val r))
    (x : Multislice k) {i j : Coord} (hij : i ≠ j) :
    f (swapCoords x i j) - f x =
      (b i (x.val j) - b i (x.val i)) + (b j (x.val i) - b j (x.val j)) := by
  rw [hf, hf]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
  · simp [hij, swapCoords_apply]
    ring
  · intro r _ hr
    have hri : r ≠ i := fun he => hr (by simp [he])
    have hrj : r ≠ j := fun he => hr (by simp [he])
    simp [swapCoords_apply, Equiv.swap_apply_of_ne_of_ne hri hrj]

/-- No two disjoint swaps can give nonzero changes in a Boolean linear form. -/
theorem boolean_linear_swap_disjoint
    (f : Multislice k → ℝ) (b : Coord → Fin m → ℝ) (μ : ℝ)
    (hbool : IsBoolean f) (hf : ∀ x, f x = μ + ∑ r, b r (x.val r))
    (x : Multislice k) {i j p q : Coord} (hij : i ≠ j)
    (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    f (swapCoords x i j) = f x ∨ f (swapCoords x p q) = f x := by
  have h₁ := swapCoords_linear_difference f b μ hf x hij
  have h₂ := swapCoords_linear_difference f b μ hf (swapCoords x p q) hij
  simp only [swapCoords_apply, Equiv.swap_apply_of_ne_of_ne hip hiq,
    Equiv.swap_apply_of_ne_of_ne hjp hjq] at h₂
  have hrect : f (swapCoords (swapCoords x p q) i j) + f x =
      f (swapCoords x p q) + f (swapCoords x i j) := by linarith
  by_contra! h
  rcases h with ⟨hI, hP⟩
  rcases hbool x with hx | hx <;>
    rcases hbool (swapCoords x i j) with hi | hi <;>
    rcases hbool (swapCoords x p q) with hp | hp <;>
    rcases hbool (swapCoords (swapCoords x p q) i j) with hy | hy <;>
    first
    | exact hI (hi.trans hx.symm)
    | exact hP (hp.trans hx.symm)
    | norm_num [hx, hi, hp, hy] at hrect

/-- If all colors occur at least twice, a Boolean degree-one function depends
on the color of a single position. -/
theorem eq_of_same_coord_of_isBooleanDegreeOne
    (hm : 0 < m) (hk : ∀ c, 2 ≤ k c)
    (f : Multislice k → ℝ) (hf : IsBooleanDegreeOne (colorIndicator (k := k)) f) :
    ∃ i : Coord, ∀ x y : Multislice k, x.val i = y.val i → f x = f y := by
  classical
  let c₀ : Fin m := ⟨0, hm⟩
  by_cases hsize : 4 ≤ ∑ c, k c
  swap
  · have hone (c : Fin m) : c = c₀ := by
      by_contra hne
      have hle : k c + k c₀ ≤ ∑ d, k d := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := k) (Finset.subset_univ {c, c₀}) (fun _ _ _ => Nat.zero_le _)
        simpa [hne] using hsum
      have hc := hk c
      have hc₀ := hk c₀
      omega
    have hpos : 0 < ∑ c, k c :=
      lt_of_lt_of_le (by have := hk c₀; omega)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₀))
    refine ⟨⟨0, hpos⟩, fun x y _ => congrArg f (Subtype.ext ?_)⟩
    funext i
    exact (hone (x.val i)).trans (hone (y.val i)).symm
  rcases hf with ⟨hbool, μ, coeff, hf⟩
  let b (r : Coord) (c : Fin m) : ℝ := coeff (r, c) - coeff (r, c₀)
  let offset : ℝ := μ + ∑ r, coeff (r, c₀)
  have hb₀ (r : Coord) : b r c₀ = 0 := sub_self _
  have hform (x : Multislice k) : f x = offset + ∑ r, b r (x.val r) := by
    rw [hf, Fintype.sum_prod_type]
    simp [colorIndicator, mul_ite, offset, b, Finset.sum_sub_distrib]
  have hdisjoint {i j p q : Coord} (hip : i ≠ p) (hiq : i ≠ q)
      (hjp : j ≠ p) (hjq : j ≠ q) (hij : b i ≠ b j) : b p = b q := by
    by_contra hpq
    obtain ⟨c, hc⟩ : ∃ c, b i c ≠ b j c := by
      by_contra! hn
      exact hij (funext hn)
    obtain ⟨d, hd⟩ : ∃ d, b p d ≠ b q d := by
      by_contra! hn
      exact hpq (funext hn)
    have hc' : c ≠ c₀ := by rintro rfl; exact hc ((hb₀ i).trans (hb₀ j).symm)
    have hd' : d ≠ c₀ := by rintro rfl; exact hd ((hb₀ p).trans (hb₀ q).symm)
    have hij' : i ≠ j := fun h => hij (congrArg b h)
    have hpq' : p ≠ q := fun h => hpq (congrArg b h)
    obtain ⟨x, hxi, hxj, hxp, hxq⟩ :=
      exists_multislice_four_colors hk hij' hip hiq hjp hjq hpq' hc' hd'
    have h₁ := swapCoords_linear_difference f b offset hform x hij'
    have h₂ := swapCoords_linear_difference f b offset hform x hpq'
    rcases boolean_linear_swap_disjoint f b offset hbool hform x hij' hip hiq hjp hjq with h | h
    · apply hc
      simp only [h, sub_self, hxi, hxj, hb₀] at h₁
      linarith
    · apply hd
      simp only [h, sub_self, hxp, hxq, hb₀] at h₂
      linarith
  obtain ⟨i, v, hi⟩ := ForMathlib.exists_constant_off_singleton_of_no_disjoint_pairs
    (α := Coord) (by simpa using hsize) b hdisjoint
  refine ⟨i, fun x y hxy => ?_⟩
  have hsum (x : Multislice k) :
      (∑ r, b r (x.val r)) = (∑ r, v (x.val r)) + (b i (x.val i) - v (x.val i)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun r => v (x.val r)) (Finset.mem_univ i)]
    have hrest : (∑ r ∈ Finset.univ.erase i, b r (x.val r)) =
        ∑ r ∈ Finset.univ.erase i, v (x.val r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hi r (Finset.ne_of_mem_erase hr)]
    rw [hrest]
    ring
  have hv (z : Multislice k) : (∑ r, v (z.val r)) = ∑ r : Coord, v (baseColor k r) := by
    simp_rw [← baseColor_permToBase z]
    exact Equiv.sum_comp (permToBase z) (fun r => v (baseColor k r))
  rw [hform x, hform y, hsum x, hsum y, hv x, hv y, hxy]

/-- A Boolean degree-one function on a multislice with repeated colors is the
indicator of membership in a fixed set of colors at one coordinate. -/
theorem exists_eq_colorSetIndicator_of_isBooleanDegreeOne
    (hm : 0 < m) (hk : ∀ c, 2 ≤ k c)
    (f : Multislice k → ℝ) (hf : IsBooleanDegreeOne (colorIndicator (k := k)) f) :
    ∃ (i : Coord) (colors : Finset (Fin m)),
      ∀ x, f x = if x.val i ∈ colors then (1 : ℝ) else 0 := by
  classical
  obtain ⟨i, hi⟩ := eq_of_same_coord_of_isBooleanDegreeOne hm hk f hf
  let colors : Finset (Fin m) := Finset.univ.filter
    (fun c => ∃ x : Multislice k, x.val i = c ∧ f x = 1)
  refine ⟨i, colors, fun x => ?_⟩
  by_cases hx : x.val i ∈ colors
  · obtain ⟨y, hyi, hy⟩ := (Finset.mem_filter.mp hx).2
    rw [ite_eq_left hx, hi x y hyi.symm, hy]
  · rw [ite_eq_right hx]
    refine (hf.1 x).resolve_right fun h => hx ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, h⟩

end

end Grassmann.DegreeOne.MultisliceTheory
