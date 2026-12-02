import Slice.LowDegreeTest.Matching.PermutationCount
import Probability.Tails.Permutation
import Probability.Average.Fubini
import Slice.Probability

namespace Slice.LowDegreeTest

open Gaussian
open scoped BigOperators
open Probability

noncomputable section

/-!
# The uniform slice as a prefix of a uniform permutation

The uniform `r`-slice of `Fin N` is the image of the first `r` positions under a uniform
permutation: every slice has exactly `r! (N - r)!` preimages (`matchingPrefixFiber_card`), so
averages over the slice equal averages over permutations (`matchingPrefix_avg_eq_perm`). The
intersection size `|C ∩ T|` is then a function of the permutation that changes by at most `2`
under a transposition, and the permutation concentration inequality
`Probability.avg_perm_indicator_le_exp` gives the two-sided tail bound
`matchingUniformSlice_twoSidedTail`. It is used in the proof of
`matchingEvenParityFixedLayer_badPrefix_mass` (TR26-152, Lemma 5.1). -/

/-- The first `r` positions `{0, …, r - 1}` of `Fin N`. -/
def matchingPrefixCarrier {N r : ℕ} (hrN : r ≤ N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin r)).image (Fin.castLE hrN)

lemma matchingPrefixCarrier_card {N r : ℕ} (hrN : r ≤ N) :
    (matchingPrefixCarrier hrN).card = r := by
  unfold matchingPrefixCarrier
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.castLE_injective hrN hij

/-- The `r`-slice `p({0, …, r - 1})`: the image of the first `r` positions under the
permutation `p`. -/
def matchingPrefixSlice {N r : ℕ} (hrN : r ≤ N) (p : Equiv.Perm (Fin N)) :
    Slice N r :=
  ⟨(matchingPrefixCarrier hrN).image p, by
    rw [Finset.card_image_of_injective _ p.injective,
      matchingPrefixCarrier_card hrN]⟩

/-- The fiber of `matchingPrefixSlice` over a slice point `C` is equivalent to
`finsetPermImageFiber (matchingPrefixCarrier hrN) C.1`, the permutations that map the prefix
set `{0, …, r - 1}` onto the set `C.1`. -/
def matchingPrefixFiberEquiv {N r : ℕ} (hrN : r ≤ N) (C : Slice N r) :
    {p : Equiv.Perm (Fin N) // matchingPrefixSlice hrN p = C} ≃
      finsetPermImageFiber (matchingPrefixCarrier hrN) C.1 := by
  let e :
      {p : Equiv.Perm (Fin N) // matchingPrefixSlice hrN p = C} ≃
        finsetPermImageFiber (matchingPrefixCarrier hrN) C.1 :=
    { toFun := fun p =>
        ⟨p.1, by
          have hp := congrArg Subtype.val p.2
          simpa [matchingPrefixSlice] using hp⟩
      invFun := fun p =>
        ⟨p.1, by
          apply Subtype.ext
          simpa [matchingPrefixSlice] using p.2⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  exact e

lemma matchingPrefixFiber_card {N r : ℕ} (hrN : r ≤ N) (C : Slice N r) :
    Fintype.card {p : Equiv.Perm (Fin N) // matchingPrefixSlice hrN p = C} =
      Nat.factorial r * Nat.factorial (N - r) := by
  have hcard : (matchingPrefixCarrier hrN).card = C.1.card :=
    (matchingPrefixCarrier_card hrN).trans C.2.symm
  rw [Fintype.card_congr (matchingPrefixFiberEquiv hrN C)]
  rw [finsetPermImageFiber_card
    (matchingPrefixCarrier hrN) C.1 hcard]
  simp [hcard]

/-- The uniform average over the slice `Slice N r` equals the uniform average over
permutations `p` of `f` evaluated at the prefix image `matchingPrefixSlice hrN p`. -/
lemma matchingPrefix_avg_eq_perm {N r : ℕ} (hrN : r ≤ N)
    (f : Slice N r → ℝ) :
    Probability.avg (fun C : Slice N r => f C) =
      Probability.avg (fun p : Equiv.Perm (Fin N) => f (matchingPrefixSlice hrN p)) := by
  let map := matchingPrefixSlice hrN
  let d := Nat.factorial r * Nat.factorial (N - r)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hreg : ∀ C : Slice N r,
      Fintype.card {p : Equiv.Perm (Fin N) // map p = C} = d := by
    intro C
    exact matchingPrefixFiber_card hrN C
  have hdecomp := avg_eq_avg_fiber_avg_of_fiber_card_const_pos
    map (fun p : Equiv.Perm (Fin N) => f (map p)) hd hreg
  calc
    Probability.avg (fun C : Slice N r => f C) =
        Probability.avg (fun C : Slice N r =>
          Probability.avg (fun p : {p : Equiv.Perm (Fin N) // map p = C} =>
            f (map p.1))) := by
      apply Probability.avg_eq_of_const
      intro C
      have hFiberNonempty : Nonempty {p : Equiv.Perm (Fin N) // map p = C} :=
        Fintype.card_pos_iff.mp (by rw [hreg C]; exact hd)
      calc
        f C = Probability.avg (fun _ : {p : Equiv.Perm (Fin N) // map p = C} => f C) :=
          (@Probability.avg_const _ _ hFiberNonempty _).symm
        _ = Probability.avg (fun p : {p : Equiv.Perm (Fin N) // map p = C} =>
            f (map p.1)) := by
          apply Probability.avg_eq_of_const
          intro p
          exact congrArg f p.2.symm
    _ = Probability.avg (fun p : Equiv.Perm (Fin N) => f (map p)) := hdecomp.symm

/-- The number of the first `r` positions that `p` sends into `T`, as a real number; it
equals `|p({0, …, r - 1}) ∩ T|` (`matchingPrefixCount_eq_card_inter`). -/
def matchingPrefixCount {N r : ℕ} (hrN : r ≤ N) (T : Finset (Fin N))
    (p : Equiv.Perm (Fin N)) : ℝ :=
  (matchingPrefixCarrier hrN).sum
    (fun i => if p i ∈ T then (1 : ℝ) else 0)

lemma matchingPrefixCount_eq_card_inter {N r : ℕ} (hrN : r ≤ N)
    (T : Finset (Fin N)) (p : Equiv.Perm (Fin N)) :
    matchingPrefixCount hrN T p =
      (((matchingPrefixCarrier hrN).image p ∩ T).card : ℝ) := by
  unfold matchingPrefixCount
  have hfilter :
      ((matchingPrefixCarrier hrN).image p).filter (fun z => z ∈ T) =
        (matchingPrefixCarrier hrN).image p ∩ T := by
    ext z
    simp
  calc
    (matchingPrefixCarrier hrN).sum
        (fun i => if p i ∈ T then (1 : ℝ) else 0) =
        ((matchingPrefixCarrier hrN).image p).sum
          (fun z => if z ∈ T then (1 : ℝ) else 0) := by
      symm
      apply Finset.sum_image
      intro i hi j hj hij
      exact p.injective hij
    _ = (((matchingPrefixCarrier hrN).image p).filter (fun z => z ∈ T)).sum
        (fun _ => (1 : ℝ)) := by
      rw [Finset.sum_filter]
    _ = (((matchingPrefixCarrier hrN).image p ∩ T).card : ℝ) := by
      rw [hfilter]
      simp

/-- Composing the permutation with a transposition changes `matchingPrefixCount` by at most
`2`. -/
lemma matchingPrefixCount_swap_lipschitz {N r : ℕ} (hrN : r ≤ N)
    (T : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) (x y : Fin N) :
    |matchingPrefixCount hrN T ((Equiv.swap x y).trans σ) -
        matchingPrefixCount hrN T σ| ≤ 2 := by
  let U := matchingPrefixCarrier hrN
  let s := U.filter (fun i => i = x ∨ i = y)
  let diff : Fin N → ℝ := fun i =>
    (if ((Equiv.swap x y).trans σ) i ∈ T then (1 : ℝ) else 0) -
      (if σ i ∈ T then (1 : ℝ) else 0)
  have hzero : ∀ i ∈ U, i ∉ s → diff i = 0 := by
    intro i hiU his
    have hnot : ¬ (i = x ∨ i = y) := by
      intro hxy
      apply his
      exact Finset.mem_filter.mpr ⟨hiU, hxy⟩
    have hixy : i ≠ x ∧ i ≠ y := by
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
    have hswap : σ ((Equiv.swap x y) i) = σ i := by
      rw [Equiv.swap_apply_of_ne_of_ne hixy.1 hixy.2]
    change (if σ ((Equiv.swap x y) i) ∈ T then (1 : ℝ) else 0) -
        (if σ i ∈ T then (1 : ℝ) else 0) = 0
    rw [hswap]
    simp only [sub_self]
  have hsum : s.sum diff = U.sum diff :=
    Finset.sum_subset (by
      intro i hi
      exact (Finset.mem_filter.mp hi).1) (by
      intro i hiU his
      exact hzero i hiU (by
        intro hmem
        exact his hmem))
  have hterm : ∀ i ∈ s, |diff i| ≤ 1 := by
    intro i hi
    change |(if ((Equiv.swap x y).trans σ) i ∈ T then (1 : ℝ) else 0) -
        (if σ i ∈ T then (1 : ℝ) else 0)| ≤ 1
    split_ifs <;> norm_num
  have hsxy : s ⊆ ({x, y} : Finset (Fin N)) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rcases hi' with hix | hiy
    · exact Finset.mem_insert.mpr (Or.inl hix)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hiy))
  have hscard : s.card ≤ 2 := by
    calc
      s.card ≤ ({x, y} : Finset (Fin N)).card := Finset.card_le_card hsxy
      _ ≤ ({y} : Finset (Fin N)).card + 1 := Finset.card_insert_le x {y}
      _ = 2 := by simp
  calc
    |matchingPrefixCount hrN T ((Equiv.swap x y).trans σ) -
        matchingPrefixCount hrN T σ| =
        |U.sum diff| := by
          congr 1
          rw [show matchingPrefixCount hrN T ((Equiv.swap x y).trans σ) =
              U.sum (fun i =>
                if ((Equiv.swap x y).trans σ) i ∈ T then (1 : ℝ) else 0) by
                rfl]
          rw [show matchingPrefixCount hrN T σ =
              U.sum (fun i => if σ i ∈ T then (1 : ℝ) else 0) by rfl]
          rw [Finset.sum_sub_distrib]
    _ = |s.sum diff| := by rw [hsum]
    _ ≤ s.sum (fun i => |diff i|) := Finset.abs_sum_le_sum_abs diff s
    _ ≤ s.sum (fun _ => (1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hterm i hi
    _ = s.card := by simp
    _ ≤ 2 := by exact_mod_cast hscard

/-- For `0 < r`, the expected intersection of a uniform `r`-slice of `Fin N` with a fixed set
`T` is `(r / N) |T|`. -/
lemma matchingSlice_intersection_avg
    {N r : ℕ} (hr : 0 < r) (hrN : r ≤ N) (T : Finset (Fin N)) :
    Probability.avg (fun C : Slice N r => ((C.1 ∩ T).card : ℝ)) =
      (r : ℝ) / (N : ℝ) * (T.card : ℝ) := by
  have hpoint (C : Slice N r) :
      ((C.1 ∩ T).card : ℝ) =
        T.sum (fun i => if i ∈ C.1 then (1 : ℝ) else 0) := by
    have hfilter :
        C.1 ∩ T = T.filter (fun i => i ∈ C.1) := by
      ext i
      simp [and_comm]
    calc
      ((C.1 ∩ T).card : ℝ) =
          ((T.filter (fun i => i ∈ C.1)).card : ℝ) := by rw [hfilter]
      _ = T.sum (fun i => if i ∈ C.1 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter]
        simp
  have hswap :
      Probability.avg (fun C : Slice N r =>
        T.sum (fun i => if i ∈ C.1 then (1 : ℝ) else 0)) =
        T.sum (fun i => Probability.avg (fun C : Slice N r =>
          if i ∈ C.1 then (1 : ℝ) else 0)) := by
    unfold Probability.avg
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [Probability.avg_eq_of_const hpoint, hswap]
  calc
    T.sum (fun i => Probability.avg (fun C : Slice N r =>
        if i ∈ C.1 then (1 : ℝ) else 0)) =
        T.sum (fun _ => (r : ℝ) / (N : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact prob_coord_present hr hrN i
    _ = (T.card : ℝ) * ((r : ℝ) / (N : ℝ)) := by simp
    _ = (r : ℝ) / (N : ℝ) * (T.card : ℝ) := by ring

/-- **Two-sided tail for `|C ∩ T|` on the uniform slice.** Let `μ = (r / N) |T|` be the mean
of `|C ∩ T|`. If `|r - 2μ| ≤ b`, `0 ≤ s` and `b + 2s ≤ a`, then for a uniform `r`-slice `C`
`Pr[|r - 2|C ∩ T|| > a] ≤ 2 exp(-s² / (8N))`. -/
theorem matchingUniformSlice_twoSidedTail
    {N r : ℕ} (hr : 0 < r) (hrN : r ≤ N) (T : Finset (Fin N))
    (a b s : ℝ)
    (hshift : |(r : ℝ) - 2 * ((r : ℝ) / (N : ℝ) * (T.card : ℝ))| ≤ b)
    (hs : 0 ≤ s) (hsa : b + 2 * s ≤ a) :
    Probability.avg (fun C : Slice N r =>
      if |((r : ℝ) - 2 * ((C.1 ∩ T).card : ℝ))| > a then
        (1 : ℝ) else 0) ≤
      2 * Real.exp (-s ^ 2 / (8 * (N : ℝ))) := by
  have hNnat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNnat
  let f : Equiv.Perm (Fin N) → ℝ := fun p => matchingPrefixCount hrN T p
  let μ : ℝ := (r : ℝ) / (N : ℝ) * (T.card : ℝ)
  let q : ℝ := s / (4 * (N : ℝ))
  have hmean : Probability.avg f = μ := by
    calc
      Probability.avg f = Probability.avg (fun p : Equiv.Perm (Fin N) =>
          (((matchingPrefixCarrier hrN).image p ∩ T).card : ℝ)) := by
        apply Probability.avg_eq_of_const
        intro p
        exact matchingPrefixCount_eq_card_inter hrN T p
      _ = Probability.avg (fun C : Slice N r => ((C.1 ∩ T).card : ℝ)) := by
        symm
        exact matchingPrefix_avg_eq_perm hrN
          (fun C : Slice N r => ((C.1 ∩ T).card : ℝ))
      _ = μ := matchingSlice_intersection_avg hr hrN T
  have hshift' : |(r : ℝ) - 2 * μ| ≤ b := by
    simpa [μ] using hshift
  have hshift_bounds :
      -b ≤ (r : ℝ) - 2 * μ ∧ (r : ℝ) - 2 * μ ≤ b :=
    abs_le.mp hshift'
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hswap : ∀ σ x y,
      |f ((Equiv.swap x y).trans σ) - f σ| ≤ 2 := by
    intro σ x y
    exact matchingPrefixCount_swap_lipschitz hrN T σ x y
  have hupper := Probability.avg_perm_indicator_le_exp
    N f 2 s q (by norm_num) hq hswap
  have hswap_neg : ∀ σ x y,
      |(fun p => -f p) ((Equiv.swap x y).trans σ) -
          (fun p => -f p) σ| ≤ 2 := by
    intro σ x y
    change |-f ((Equiv.swap x y).trans σ) - -f σ| ≤ 2
    calc
      |-f ((Equiv.swap x y).trans σ) - -f σ| =
          |f ((Equiv.swap x y).trans σ) - f σ| := by
            rw [show -f ((Equiv.swap x y).trans σ) - -f σ =
                -(f ((Equiv.swap x y).trans σ) - f σ) by ring]
            rw [abs_neg]
      _ ≤ 2 := hswap σ x y
  have hmean_neg : Probability.avg (fun p => -f p) = -μ := by
    calc
      Probability.avg (fun p => -f p) = -Probability.avg f := by
        simpa only [neg_one_mul] using
          (Probability.avg_const_mul (α := Equiv.Perm (Fin N)) f (-1))
      _ = -μ := by rw [hmean]
  have hlower := Probability.avg_perm_indicator_le_exp
    N (fun p => -f p) 2 s q (by norm_num) hq hswap_neg
  let bad : Equiv.Perm (Fin N) → Prop := fun p =>
    |(r : ℝ) - 2 * f p| > a
  let upper : Equiv.Perm (Fin N) → Prop := fun p =>
    Probability.avg f + s ≤ f p
  let lower : Equiv.Perm (Fin N) → Prop := fun p =>
    Probability.avg (fun p => -f p) + s ≤ -f p
  have hpoint : ∀ p : Equiv.Perm (Fin N),
      (if bad p then (1 : ℝ) else 0) ≤
        (if upper p then (1 : ℝ) else 0) +
          (if lower p then (1 : ℝ) else 0) := by
    intro p
    by_cases hbad : bad p
    · have hbad' : |(r : ℝ) - 2 * f p| > a := hbad
      by_cases hz : 0 ≤ (r : ℝ) - 2 * f p
      · have hz' : a < (r : ℝ) - 2 * f p := by
          rw [abs_of_nonneg hz] at hbad'
          exact hbad'
        have hlow : lower p := by
          dsimp [lower]
          rw [hmean_neg]
          linarith [hshift_bounds.2]
        simp only [ite_eq_left hbad, ite_eq_left hlow]
        split_ifs <;> norm_num
      · have hz' : (r : ℝ) - 2 * f p < 0 := lt_of_not_ge hz
        have hz'' : a < -((r : ℝ) - 2 * f p) := by
          rw [abs_of_neg hz'] at hbad'
          exact hbad'
        have hupp : upper p := by
          dsimp [upper]
          rw [hmean]
          linarith [hshift_bounds.1]
        simp only [ite_eq_left hbad, ite_eq_left hupp]
        split_ifs <;> norm_num
    · simp only [ite_eq_right hbad]
      split_ifs <;> norm_num
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_add] at havg
  calc
    Probability.avg (fun C : Slice N r =>
        if |((r : ℝ) - 2 * ((C.1 ∩ T).card : ℝ))| > a then
          (1 : ℝ) else 0) =
        Probability.avg (fun p : Equiv.Perm (Fin N) => if bad p then (1 : ℝ) else 0) := by
      rw [matchingPrefix_avg_eq_perm hrN]
      apply Probability.avg_eq_of_const
      intro p
      dsimp [bad, f]
      simp only [matchingPrefixCount_eq_card_inter]
      rfl
    _ ≤ Probability.avg (fun p : Equiv.Perm (Fin N) => if upper p then (1 : ℝ) else 0) +
        Probability.avg (fun p : Equiv.Perm (Fin N) => if lower p then (1 : ℝ) else 0) := havg
    _ ≤ Real.exp ((N : ℝ) * 2 ^ 2 * q ^ 2 / 2 - q * s) +
        Real.exp ((N : ℝ) * 2 ^ 2 * q ^ 2 / 2 - q * s) := by
      exact add_le_add hupper hlower
    _ = 2 * Real.exp (-s ^ 2 / (8 * (N : ℝ))) := by
      have hexp : (N : ℝ) * 2 ^ 2 * q ^ 2 / 2 - q * s =
          -s ^ 2 / (8 * (N : ℝ)) := by
        dsimp [q]
        field_simp [hNpos.ne']
        ring
      rw [hexp]
      ring

end
end Slice.LowDegreeTest
