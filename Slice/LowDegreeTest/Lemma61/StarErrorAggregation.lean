import Slice.LowDegreeTest.Lemma61.ErrorAggregation

/-!
# TR26-152 Lemma 6.1: the final error count, star case

This is the star-case counterpart of `Slice.LowDegreeTest.Lemma61.ErrorAggregation`. The star
has center `0` and leaves `1, …, t`; edge `i` restricts to the set `claim61_starSet` of points
whose slice coordinates `0` and `i + 1` differ. If a set `E` has relative density at most `δ`
on each of these `t` sets, then its global density is at most
`1 / 2^t + δ · t · n₀ / (2 n₀ - 1)` (`claim61_star_globalError_density_le`). The factor
`t · n₀ / (2 n₀ - 1)` accounts for overlapping local error sets (`Slice/LowDegreeTest/ERRATA.md`, E221).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The endpoints of the `i`-th star edge in `Fin (2 * n₀)`: the center `0` for `b = 0`, and
the leaf `i + 1` for `b = 1`. -/
def claim61_starCoordinate {n₀ t : ℕ} (htn : t ≤ n₀) (i : Fin t) (b : Fin 2) :
    Fin (2 * n₀) :=
  if b = 0 then
    ⟨0, by
      have hi := i.isLt
      omega⟩
  else
    ⟨i.val + 1, by
      have hi := i.isLt
      omega⟩

/-- The points of `BooleanCube n₁ × Slice (2 * n₀) n₀` whose slice coordinate sets contain
exactly one endpoint of the `i`-th star edge. -/
def claim61_starSet {n₁ n₀ t : ℕ} (htn : t ≤ n₀) (i : Fin t) :
    Finset (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
  (Finset.univ : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)).filter
    (fun z =>
      ¬ (claim61_starCoordinate htn i 0 ∈ z.2.val ↔
        claim61_starCoordinate htn i 1 ∈ z.2.val))

/-- The union of the sets `claim61_starSet` over the `t` star edges. -/
def claim61_starSetUnion {n₁ n₀ t : ℕ} (htn : t ≤ n₀) :
    Finset (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
  (Finset.univ : Finset (Fin t)).biUnion (claim61_starSet htn)

lemma claim61_starSet_card
    {n₁ n₀ t : ℕ} (htn : t ≤ n₀) (i : Fin t) :
    (claim61_starSet (n₁ := n₁) htn i).card =
      2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1)) := by
  classical
  have hab : claim61_starCoordinate htn i (0 : Fin 2) ≠
      claim61_starCoordinate htn i (1 : Fin 2) := by
    simp [claim61_starCoordinate]
  have hfilter :
      claim61_starSet (n₁ := n₁) htn i =
        (Finset.univ : Finset (BooleanCube n₁)) ×ˢ
          ((Finset.univ : Finset (Slice (2 * n₀) n₀)).filter
            (fun T =>
              ¬ (claim61_starCoordinate htn i 0 ∈ T.val ↔
                claim61_starCoordinate htn i 1 ∈ T.val))) := by
    ext z
    simp [claim61_starSet]
  rw [hfilter, Finset.card_product, claim61_slice_mismatch_card hab]
  simp [BooleanCube]

lemma claim61_starSet_card_ratio
    {n₁ n₀ t : ℕ} (hn : 1 ≤ n₀) (htn : t ≤ n₀) (i : Fin t) :
    ((claim61_starSet (n₁ := n₁) htn i).card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) =
      (n₀ : ℝ) / (2 * n₀ - 1) := by
  rw [claim61_starSet_card htn i, claim61_matching_domain_card]
  have hid := congrArg (fun z : ℕ => (z : ℝ))
    (claim61_matching_choose_identity hn)
  norm_num at hid ⊢
  have hcast1 : ((2 * n₀ - 1 : ℕ) : ℝ) = 2 * n₀ - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast1] at hid
  have hchooseNat : 0 < (2 * n₀).choose n₀ :=
    Nat.choose_pos (by omega)
  have hchoose : (0 : ℝ) < ((2 * n₀).choose n₀ : ℝ) := by
    exact_mod_cast hchooseNat
  have hnR : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn
  have hden : (0 : ℝ) < 2 * n₀ - 1 := by
    nlinarith
  have hpow : (0 : ℝ) < 2 ^ n₁ := by positivity
  have hdomainR : 2 ^ n₁ * ((2 * n₀).choose n₀ : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hpow) (ne_of_gt hchoose)
  apply (div_eq_div_iff hdomainR (ne_of_gt hden)).2
  have hid' :
      (2 * ((2 * n₀ - 2).choose (n₀ - 1) : ℝ)) *
          (2 * n₀ - 1) =
        n₀ * ((2 * n₀).choose n₀ : ℝ) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hid
  calc
    (2 ^ n₁ * (2 * ((2 * n₀ - 2).choose (n₀ - 1) : ℝ))) *
        (2 * n₀ - 1) =
        2 ^ n₁ *
          ((2 * ((2 * n₀ - 2).choose (n₀ - 1) : ℝ)) * (2 * n₀ - 1)) := by
      ring
    _ = 2 ^ n₁ * (n₀ * ((2 * n₀).choose n₀ : ℝ)) := by rw [hid']
    _ = n₀ * (2 ^ n₁ * ((2 * n₀).choose n₀ : ℝ)) := by ring

lemma claim61_starSetUnion_subset_error_inter_biUnion
    {n₁ n₀ t : ℕ} (htn : t ≤ n₀)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)) :
    E ∩ claim61_starSetUnion (n₁ := n₁) htn ⊆
      (Finset.univ : Finset (Fin t)).biUnion
        (fun i => E ∩ claim61_starSet (n₁ := n₁) htn i) := by
  intro z hz
  rcases Finset.mem_inter.mp hz with ⟨hzE, hzU⟩
  rcases Finset.mem_biUnion.mp hzU with ⟨i, hi, hzSi⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨i, hi, Finset.mem_inter.mpr ⟨hzE, hzSi⟩⟩

lemma claim61_star_error_inter_union_card_le
    {n₁ n₀ t : ℕ} (htn : t ≤ n₀)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀))
    (δ : ℝ)
    (hlocal : ∀ i : Fin t,
      ((E ∩ claim61_starSet (n₁ := n₁) htn i).card : ℝ) ≤
        δ * (claim61_starSet (n₁ := n₁) htn i).card) :
    ((E ∩ claim61_starSetUnion (n₁ := n₁) htn).card : ℝ) ≤
      δ * ∑ i : Fin t,
        (claim61_starSet (n₁ := n₁) htn i).card := by
  have hcard :
      (E ∩ claim61_starSetUnion (n₁ := n₁) htn).card ≤
        ∑ i : Fin t,
          (E ∩ claim61_starSet (n₁ := n₁) htn i).card := by
    calc
      _ ≤ ((Finset.univ : Finset (Fin t)).biUnion
          (fun i => E ∩ claim61_starSet (n₁ := n₁) htn i)).card :=
        Finset.card_le_card
          (claim61_starSetUnion_subset_error_inter_biUnion htn E)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin t)),
          (E ∩ claim61_starSet (n₁ := n₁) htn i).card :=
        Finset.card_biUnion_le
      _ = ∑ i : Fin t,
          (E ∩ claim61_starSet (n₁ := n₁) htn i).card := by
        simp
  have hcardR :
      ((E ∩ claim61_starSetUnion (n₁ := n₁) htn).card : ℝ) ≤
        ∑ i : Fin t,
          ((E ∩ claim61_starSet (n₁ := n₁) htn i).card : ℝ) := by
    exact_mod_cast hcard
  calc
    ((E ∩ claim61_starSetUnion (n₁ := n₁) htn).card : ℝ) ≤
        ∑ i : Fin t,
          ((E ∩ claim61_starSet (n₁ := n₁) htn i).card : ℝ) := hcardR
    _ ≤ ∑ i : Fin t,
        δ * (claim61_starSet (n₁ := n₁) htn i).card := by
      exact Finset.sum_le_sum (fun i _ => hlocal i)
    _ = δ * ∑ i : Fin t,
        ((claim61_starSet (n₁ := n₁) htn i).card : ℝ) := by
      rw [Finset.mul_sum]
    _ = δ * ((∑ i : Fin t,
        (claim61_starSet (n₁ := n₁) htn i).card : ℕ) : ℝ) := by
      congr 1
      simp

lemma claim61_star_error_inter_union_density_le
    {n₁ n₀ t : ℕ} (hn : 1 ≤ n₀) (htpos : 1 ≤ t)
    (htn : t ≤ n₀)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)) (δ : ℝ)
    (hlocal : ∀ i : Fin t,
      ((E ∩ claim61_starSet (n₁ := n₁) htn i).card : ℝ) ≤
        δ * (claim61_starSet (n₁ := n₁) htn i).card) :
    ((E ∩ claim61_starSetUnion (n₁ := n₁) htn).card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
      δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) := by
  have hglobal := claim61_star_error_inter_union_card_le htn E δ hlocal
  have hsumNat :
      ∑ i : Fin t, (claim61_starSet (n₁ := n₁) htn i).card =
        t * (2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1))) := by
    simp [claim61_starSet_card]
  have hDNat :
      0 < Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) := by
    rw [claim61_matching_domain_card]
    exact Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.choose_pos (by omega))
  have hDpos :
      (0 : ℝ) <
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by
    exact_mod_cast hDNat
  have hi : Fin t := ⟨0, by omega⟩
  have hratio := claim61_starSet_card_ratio (n₁ := n₁) hn htn hi
  rw [claim61_starSet_card htn hi] at hratio
  have hAeq :
      (((2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1))) : ℕ) : ℝ) =
        (n₀ : ℝ) / (2 * n₀ - 1) *
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) :=
    (div_eq_iff (ne_of_gt hDpos)).mp hratio
  apply (div_le_iff₀ hDpos).2
  calc
    ((E ∩ claim61_starSetUnion (n₁ := n₁) htn).card : ℝ) ≤
        δ * ((∑ i : Fin t,
          (claim61_starSet (n₁ := n₁) htn i).card : ℕ) : ℝ) := hglobal
    _ = δ *
        (((t * (2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1)))) : ℕ) : ℝ) := by
      rw [hsumNat]
    _ = (δ * (t : ℝ)) *
        (((2 ^ n₁ * (2 * (2 * n₀ - 2).choose (n₀ - 1))) : ℕ) : ℝ) := by
      norm_num
      ring
    _ = (δ * (t : ℝ)) *
        ((n₀ : ℝ) / (2 * n₀ - 1) *
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ)) := by
      rw [hAeq]
    _ = (δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1))) *
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by ring

/-- The last step of the proof of TR26-152 Lemma 6.1, star case: if `E` has relative density
at most `δ` on each star set `claim61_starSet`, then its global density is at most
`1 / 2^t + δ · t · n₀ / (2 n₀ - 1)`.  The factor `t · n₀ / (2 n₀ - 1)` is the correction
recorded in E221 of the component's `ERRATA.md`. -/
theorem claim61_star_globalError_density_le
    {n₁ n₀ t : ℕ} (htpos : 1 ≤ t) (htn : t ≤ n₀ / 4)
    (E : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀)) (δ : ℝ)
    (hlocal : ∀ i : Fin t,
      ((E ∩ claim61_starSet (n₁ := n₁) (by omega : t ≤ n₀) i).card : ℝ) ≤
        δ * (claim61_starSet (n₁ := n₁) (by omega : t ≤ n₀) i).card) :
    (E.card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
      1 / (2 : ℝ) ^ t +
        δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) := by
  classical
  have hn : 1 ≤ n₀ := by omega
  have htn' : t ≤ n₀ := by omega
  let firstCoordinates : Finset (Fin (2 * n₀)) :=
    Finset.univ.filter (fun j => j.val < t + 1)
  let starComplement : Finset (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
    Finset.univ.filter (fun z =>
      firstCoordinates ⊆ z.2.val ∨ firstCoordinates ∩ z.2.val = ∅)
  let z₀ : Fin (2 * n₀) := ⟨0, by omega⟩
  have hcover : E ⊆ starComplement ∪
      (E ∩ claim61_starSetUnion (n₁ := n₁) htn') := by
    intro z hzE
    by_cases hzU : z ∈ claim61_starSetUnion (n₁ := n₁) htn'
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzE, hzU⟩)
    · apply Finset.mem_union_left
      simp only [starComplement, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpair (i : Fin t) :
          claim61_starCoordinate htn' i 0 ∈ z.2.val ↔
            claim61_starCoordinate htn' i 1 ∈ z.2.val := by
        have hi : z ∉ claim61_starSet (n₁ := n₁) htn' i := by
          intro hzi
          exact hzU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hzi⟩)
        simpa [claim61_starSet] using hi
      by_cases hz₀ : z₀ ∈ z.2.val
      · left
        intro j hj
        have hjlt : j.val < t + 1 := by
          simpa [firstCoordinates] using hj
        by_cases hjzero : j.val = 0
        · have hjz₀ : j = z₀ := Fin.ext hjzero
          simpa [hjz₀] using hz₀
        · let i : Fin t := ⟨j.val - 1, by omega⟩
          have hleft : claim61_starCoordinate htn' i 0 = z₀ := by
            simp [claim61_starCoordinate, z₀]
          have hright : claim61_starCoordinate htn' i 1 = j := by
            apply Fin.ext
            simp [claim61_starCoordinate, i]
            omega
          rw [← hright]
          exact (hpair i).mp (by simpa [hleft] using hz₀)
      · right
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
        rcases Finset.mem_inter.mp hj with ⟨hjfirst, hjz⟩
        have hjlt : j.val < t + 1 := by
          simpa [firstCoordinates] using hjfirst
        by_cases hjzero : j.val = 0
        · have hjz₀ : j = z₀ := Fin.ext hjzero
          exact hz₀ (by simpa [hjz₀] using hjz)
        · let i : Fin t := ⟨j.val - 1, by omega⟩
          have hleft : claim61_starCoordinate htn' i 0 = z₀ := by
            simp [claim61_starCoordinate, z₀]
          have hright : claim61_starCoordinate htn' i 1 = j := by
            apply Fin.ext
            simp [claim61_starCoordinate, i]
            omega
          apply hz₀
          rw [← hleft]
          exact (hpair i).mpr (by simpa [hright] using hjz)
  have hcard : E.card ≤ starComplement.card +
      (E ∩ claim61_starSetUnion (n₁ := n₁) htn').card := by
    calc
      E.card ≤ (starComplement ∪
          (E ∩ claim61_starSetUnion (n₁ := n₁) htn')).card :=
        Finset.card_le_card hcover
      _ ≤ starComplement.card +
          (E ∩ claim61_starSetUnion (n₁ := n₁) htn').card :=
        Finset.card_union_le _ _
  have hcardR : (E.card : ℝ) ≤ (starComplement.card : ℝ) +
      ((E ∩ claim61_starSetUnion (n₁ := n₁) htn').card : ℝ) := by
    exact_mod_cast hcard
  have hden : (0 : ℝ) <
      (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by
    rw [claim61_matching_domain_card]
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.choose_pos (by omega))
  have hcomplement :
      (starComplement.card : ℝ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
        1 / (2 : ℝ) ^ t := by
    have hevent :
        (starComplement.card : ℝ) /
            (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) =
          Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
            firstCoordinates ⊆ z.2.val ∨
              firstCoordinates ∩ z.2.val = ∅) := by
      simpa [starComplement] using
        (claim64_eventProb_card
          (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
            firstCoordinates ⊆ z.2.val ∨
              firstCoordinates ∩ z.2.val = ∅)).symm
    rw [hevent, Probability.eventProb_prod_eq_avg_right]
    simpa [Probability.avg, firstCoordinates] using
      claim64_star_firstCoordinates_eventProb_le htpos htn
  have hunion := claim61_star_error_inter_union_density_le
    hn htpos htn' E δ hlocal
  calc
    (E.card : ℝ) /
        (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) ≤
        ((starComplement.card : ℝ) +
          ((E ∩ claim61_starSetUnion (n₁ := n₁) htn').card : ℝ)) /
            (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) :=
      div_le_div_of_nonneg_right hcardR hden.le
    _ = (starComplement.card : ℝ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) +
        ((E ∩ claim61_starSetUnion (n₁ := n₁) htn').card : ℝ) /
          (Fintype.card (BooleanCube n₁ × Slice (2 * n₀) n₀) : ℝ) := by ring
    _ ≤ 1 / (2 : ℝ) ^ t +
        δ * (t : ℝ) * ((n₀ : ℝ) / (2 * n₀ - 1)) :=
      add_le_add hcomplement hunion

end

end Slice.LowDegreeTest
