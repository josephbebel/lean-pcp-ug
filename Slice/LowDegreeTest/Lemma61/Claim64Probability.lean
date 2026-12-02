import Slice.LowDegreeTest.Section5.SmallDistance

namespace Slice.LowDegreeTest

open Gaussian
open scoped BigOperators

noncomputable section

/-!
# TR26-152 Claim 6.4: probability estimates

For `1 ≤ t ≤ n / 4`, a uniform point of the balanced slice `Slice (2 * n) n`
* is constant on a fixed set of `t + 1` coordinates (the star case) with probability at most
  `1 / 2^t` (`claim64_star_eventProb_le`);
* is constant on each of the `t` pairs `{2i, 2i + 1}` (the matching case) with probability at
  most `1 / 2^(t-1)` (`claim64_matching_eventProb_le`).

The proofs are finite counts.
-/

lemma claim64_descFactorial_half_bound {n m : ℕ} (hm : m ≤ n) :
    2 ^ m * n.descFactorial m ≤ (2 * n).descFactorial m := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have hfactor : 2 * (n - m) ≤ 2 * n - m := by omega
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
      rw [hpow]
      have hi := ih (by omega)
      calc
        (2 ^ m * 2) * ((n - m) * n.descFactorial m) =
            (2 ^ m * n.descFactorial m) * (2 * (n - m)) := by ring
        _ ≤ (2 ^ m * n.descFactorial m) * (2 * n - m) := by
          exact Nat.mul_le_mul_left _ hfactor
        _ ≤ (2 * n - m) * (2 * n).descFactorial m := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ hi

lemma claim64_choose_cast_desc {N k : ℕ} :
    (N.choose k : ℝ) = (N.descFactorial k : ℝ) / (k.factorial : ℝ) := by
  have h := congrArg (fun z : ℕ => (z : ℝ))
    (Nat.descFactorial_eq_factorial_mul_choose N k)
  norm_num [Nat.cast_mul] at h ⊢
  rw [h]
  field_simp

lemma claim64_choose_ratio_desc_ratio {n m : ℕ} :
    (n.choose m : ℝ) / ((2 * n).choose m : ℝ) =
      (n.descFactorial m : ℝ) / ((2 * n).descFactorial m : ℝ) := by
  have hnum := claim64_choose_cast_desc (N := n) (k := m)
  have hden := claim64_choose_cast_desc (N := 2 * n) (k := m)
  rw [hnum, hden]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  field_simp

lemma claim64_desc_ratio_eq_choose_ratio
    {n m : ℕ} (hm : m ≤ n) :
    ((2 * n - m).choose n : ℝ) / ((2 * n).choose n : ℝ) =
      (n.descFactorial m : ℝ) / ((2 * n).descFactorial m : ℝ) := by
  have hnum := claim64_choose_cast_desc (N := 2 * n - m) (k := n)
  have hden := claim64_choose_cast_desc (N := 2 * n) (k := n)
  rw [hnum, hden]
  have h1 := Nat.factorial_mul_descFactorial
    (n := 2 * n - m) (k := n) (by omega)
  have h2 := Nat.factorial_mul_descFactorial
    (n := 2 * n) (k := n) (by omega)
  have h3 := Nat.factorial_mul_descFactorial
    (n := n) (k := m) hm
  have h4 := Nat.factorial_mul_descFactorial
    (n := 2 * n) (k := m) (by omega)
  have h1' : (n - m).factorial * (2 * n - m).descFactorial n =
      (2 * n - m).factorial := by
    simpa [show 2 * n - m - n = n - m by omega] using h1
  have h2' : n.factorial * (2 * n).descFactorial n =
      (2 * n).factorial := by
    simpa [show 2 * n - n = n by omega] using h2
  have hnat :
      (2 * n - m).descFactorial n * (2 * n).descFactorial m =
        n.descFactorial m * (2 * n).descFactorial n := by
    apply Nat.mul_left_cancel (Nat.factorial_pos (n - m))
    calc
      (n - m).factorial *
          ((2 * n - m).descFactorial n * (2 * n).descFactorial m) =
          ((n - m).factorial * (2 * n - m).descFactorial n) *
            (2 * n).descFactorial m := by ring
      _ = (2 * n - m).factorial * (2 * n).descFactorial m := by rw [h1']
      _ = (2 * n).factorial := by rw [h4]
      _ = n.factorial * (2 * n).descFactorial n := h2'.symm
      _ = ((n - m).factorial * n.descFactorial m) *
            (2 * n).descFactorial n := by rw [h3]
      _ = (n - m).factorial *
          (n.descFactorial m * (2 * n).descFactorial n) := by ring
  have hnatR := congrArg (fun z : ℕ => (z : ℝ)) hnat
  norm_num [Nat.cast_mul] at hnatR
  have hDnpos : (0 : ℝ) < ((2 * n).descFactorial n : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hDmpos : (0 : ℝ) < ((2 * n).descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  field_simp [ne_of_gt hDnpos, ne_of_gt hDmpos]
  simpa [mul_comm] using hnatR

lemma claim64_choose_ratio_bound {n m : ℕ} (hm : m ≤ n) :
    ((2 * n - m).choose n : ℝ) / ((2 * n).choose n : ℝ) ≤
      1 / (2 : ℝ) ^ m := by
  rw [claim64_desc_ratio_eq_choose_ratio hm]
  by_cases hn : n = 0
  · have hm0 : m = 0 := by omega
    subst n
    subst m
    norm_num
  · have hratio := matchingKernelSpectral_choose_ratio_le_pow
      (n := 2 * n) (t := n) (m := m) (by omega) hm (by omega)
    have hratio' :
        (n.descFactorial m : ℝ) / ((2 * n).descFactorial m : ℝ) ≤
          ((n : ℝ) / ((2 * n : ℕ) : ℝ)) ^ m := by
      rw [← claim64_choose_ratio_desc_ratio]
      simpa using hratio
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hpow :
        ((n : ℝ) / ((2 * n : ℕ) : ℝ)) ^ m =
          1 / (2 : ℝ) ^ m := by
      have hbase : (n : ℝ) / ((2 * n : ℕ) : ℝ) = (1 : ℝ) / 2 := by
        norm_num [Nat.cast_mul]
        field_simp
      rw [hbase]
      simp [one_div, inv_pow]
    rw [hpow] at hratio'
    exact hratio'

lemma claim64_eventProb_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    Probability.eventProb E =
      ((@Finset.filter Ω E (fun x => Classical.propDecidable (E x)) Finset.univ).card : ℝ) /
        (Fintype.card Ω : ℝ) := by
  unfold Probability.eventProb Probability.avg
  rw [Finset.sum_boole]

/-- The `r`-subsets of `Fin N` containing `pset` and avoiding `qset` (disjoint, with
`pset.card ≤ r`) correspond to the `(r - pset.card)`-subsets of the remaining
`N - pset.card - qset.card` coordinates. -/
lemma claim64_fixed_membership_card
    {N r : ℕ} (pset qset : Finset (Fin N))
    (hpq : Disjoint pset qset)
    (hpr : pset.card ≤ r) :
    ((blocks N r).filter (fun S => pset ⊆ S ∧ S ∩ qset = ∅)).card =
      (N - pset.card - qset.card).choose (r - pset.card) := by
  classical
  let u : Finset (Fin N) := Finset.univ \ (pset ∪ qset)
  let left : Finset (Finset (Fin N)) :=
    (blocks N r).filter (fun S => pset ⊆ S ∧ S ∩ qset = ∅)
  let right : Finset (Finset (Fin N)) := u.powersetCard (r - pset.card)
  have hu_card : u.card = N - pset.card - qset.card := by
    dsimp [u]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [Finset.card_union_of_disjoint hpq]
    simp
    omega
  have hcard : left.card = right.card := by
    apply Finset.card_bij (i := fun S _ => S \ pset)
    · intro S hS
      rw [Finset.mem_powersetCard]
      have hSleft := (Finset.mem_filter.mp hS).2
      have hSblock := (Finset.mem_filter.mp hS).1
      have hsub : pset ⊆ S := hSleft.1
      have hScard : S.card = r := (mem_blocks.mp hSblock).2
      have hSdiffcard : (S \ pset).card = r - pset.card := by
        rw [Finset.card_sdiff_of_subset hsub]
        exact congrArg (fun z => z - pset.card) hScard
      refine ⟨?_, hSdiffcard⟩
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      have hxS : x ∈ S := hx'.1
      have hxp : x ∉ pset := hx'.2
      have hxq : x ∉ qset := by
        intro hxq
        have hxempty : x ∈ S ∩ qset := Finset.mem_inter.mpr ⟨hxS, hxq⟩
        rw [(Finset.mem_filter.mp hS).2.2] at hxempty
        simp at hxempty
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, by
          intro hxunion
          rcases Finset.mem_union.mp hxunion with hxps | hxqs
          · exact hxp hxps
          · exact hxq hxqs⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hS₁p : S₁ \ pset ∪ pset = S₁ :=
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2.1
      have hS₂p : S₂ \ pset ∪ pset = S₂ :=
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2.1
      calc
        S₁ = S₁ \ pset ∪ pset := hS₁p.symm
        _ = S₂ \ pset ∪ pset := by rw [heq]
        _ = S₂ := hS₂p
    · intro R hR
      have hRmem := Finset.mem_powersetCard.mp hR
      have hRsub : R ⊆ u := hRmem.1
      have hRcard : R.card = r - pset.card := hRmem.2
      have hpu : Disjoint pset R := by
        rw [Finset.disjoint_left]
        intro x hxps hxR
        have hxU := hRsub hxR
        exact (Finset.mem_sdiff.mp hxU).2
          (Finset.mem_union_left qset hxps)
      have hqu : Disjoint R qset := by
        rw [Finset.disjoint_left]
        intro x hxR hxqs
        have hxU := hRsub hxR
        exact (Finset.mem_sdiff.mp hxU).2
          (Finset.mem_union_right pset hxqs)
      have hblock : pset ∪ R ∈ blocks N r := by
        rw [mem_blocks]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_union_of_disjoint hpu, hRcard]
        exact Nat.add_sub_of_le hpr
      have hleft : pset ∪ R ∈ left := by
        rw [Finset.mem_filter]
        refine ⟨hblock, Finset.subset_union_left, ?_⟩
        apply Finset.disjoint_iff_inter_eq_empty.mp
        rw [Finset.disjoint_left]
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hxps | hxR
        · exact Finset.disjoint_left.mp hpq hxps
        · exact Finset.disjoint_left.mp hqu hxR
      refine ⟨pset ∪ R, hleft, ?_⟩
      simpa using Finset.union_sdiff_cancel_left hpu
  rw [hcard]
  simp [right, hu_card]

/-! ### Coordinate pairs for the matching event -/

/-- The coordinate `2 i + b` of `Fin (2 * n)`: endpoint `b` of the `i`-th matching pair. -/
def claim64_pairCoordinate {n t : ℕ} (htn : t ≤ n)
    (i : Fin t) (b : Fin 2) : Fin (2 * n) :=
  ⟨2 * i.val + b.val, by omega⟩

/-- The union of the matching pairs `{2 i, 2 i + 1}` for `i ∈ I`. -/
def claim64_pairSet {n t : ℕ} (htn : t ≤ n) (I : Finset (Fin t)) :
    Finset (Fin (2 * n)) :=
  I.biUnion (fun i =>
    {claim64_pairCoordinate htn i 0, claim64_pairCoordinate htn i 1})

lemma claim64_pairCoordinate_injective {n t : ℕ} (htn : t ≤ n)
    {i j : Fin t} {b c : Fin 2}
    (h : claim64_pairCoordinate htn i b = claim64_pairCoordinate htn j c) :
    i = j ∧ b = c := by
  have hv := congrArg Fin.val h
  simp [claim64_pairCoordinate] at hv
  constructor <;> apply Fin.ext <;> omega

lemma claim64_pairSet_card {n t : ℕ} (htn : t ≤ n) (I : Finset (Fin t)) :
    (claim64_pairSet htn I).card = 2 * I.card := by
  classical
  have hpaircard : ∀ i : Fin t,
      ({claim64_pairCoordinate htn i 0, claim64_pairCoordinate htn i 1} :
        Finset (Fin (2 * n))).card = 2 := by
    intro i
    have hne : claim64_pairCoordinate htn i (0 : Fin 2) ≠
        claim64_pairCoordinate htn i (1 : Fin 2) := by
      intro h
      have hv := congrArg Fin.val h
      simp [claim64_pairCoordinate] at hv
    simp [hne]
  have hdisj :
      (I : Set (Fin t)).PairwiseDisjoint
        (fun i => ({claim64_pairCoordinate htn i 0,
          claim64_pairCoordinate htn i 1} : Finset (Fin (2 * n)))) := by
    intro i hi j hj hij
    change Disjoint
      {claim64_pairCoordinate htn i 0, claim64_pairCoordinate htn i 1}
      {claim64_pairCoordinate htn j 0, claim64_pairCoordinate htn j 1}
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with hxy | hxy
    all_goals
      have hv := congrArg Fin.val hxy
      simp [claim64_pairCoordinate] at hv
      apply hij
      apply Fin.ext
      omega
  rw [claim64_pairSet, Finset.card_biUnion hdisj]
  simp_rw [hpaircard]
  simp [Nat.mul_comm]

lemma claim64_pairSet_disjoint {n t : ℕ} (htn : t ≤ n)
    {I J : Finset (Fin t)} (hIJ : Disjoint I J) :
    Disjoint (claim64_pairSet htn I) (claim64_pairSet htn J) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxI hxJ
  rcases Finset.mem_biUnion.mp hxI with ⟨i, hiI, hxi⟩
  rcases Finset.mem_biUnion.mp hxJ with ⟨j, hjJ, hxj⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
  rcases hxi with rfl | rfl <;> rcases hxj with hxy | hxy
  all_goals
    have hcoord := claim64_pairCoordinate_injective htn (h := hxy)
    exact Finset.disjoint_left.mp hIJ hiI (hcoord.1 ▸ hjJ)

lemma claim64_slice_filter_val_card
    {N r : ℕ} (Q : Finset (Fin N) → Prop) [DecidablePred Q] :
    ((Finset.univ : Finset (Slice N r)).filter (fun T => Q T.val)).card =
      ((blocks N r).filter Q).card := by
  classical
  apply Finset.card_bij (i := fun T _ => T.val)
  · intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.mem_filter]
    refine ⟨?_, hT.2⟩
    exact mem_blocks.mpr ⟨Finset.subset_univ _, T.property⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    exact Subtype.ext heq
  · intro S hS
    have hSblock := Finset.mem_filter.mp hS
    refine ⟨⟨S, (mem_blocks.mp hSblock.1).2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hSblock.2

lemma claim64_matching_fiber_card
    {n t : ℕ} (htn : t ≤ n) (I : Finset (Fin t))
    (hsmall : 2 * I.card ≤ n) :
    ((Finset.univ : Finset (Slice (2 * n) n)).filter
      (fun T =>
        (∀ i : Fin t,
          claim64_pairCoordinate htn i 0 ∈ T.val ↔
            claim64_pairCoordinate htn i 1 ∈ T.val) ∧
        (Finset.univ.filter (fun i : Fin t =>
          claim64_pairCoordinate htn i 0 ∈ T.val ∧
            claim64_pairCoordinate htn i 1 ∈ T.val)) = I)).card =
      (2 * n - 2 * t).choose (n - 2 * I.card) := by
  classical
  let oneSet : Slice (2 * n) n → Finset (Fin t) := fun T =>
    Finset.univ.filter (fun i : Fin t =>
      claim64_pairCoordinate htn i 0 ∈ T.val ∧
        claim64_pairCoordinate htn i 1 ∈ T.val)
  let pset : Finset (Fin (2 * n)) := claim64_pairSet htn I
  let qset : Finset (Fin (2 * n)) :=
    claim64_pairSet htn ((Finset.univ : Finset (Fin t)) \ I)
  have hcomp : Disjoint I ((Finset.univ : Finset (Fin t)) \ I) := by
    rw [Finset.disjoint_left]
    intro i hiI hiComp
    exact (Finset.mem_sdiff.mp hiComp).2 hiI
  have hpq : Disjoint pset qset := by
    exact claim64_pairSet_disjoint htn hcomp
  have hpcard : pset.card = 2 * I.card := by
    exact claim64_pairSet_card htn I
  have hqcard : qset.card = 2 * (t - I.card) := by
    rw [show qset = claim64_pairSet htn
        ((Finset.univ : Finset (Fin t)) \ I) by rfl]
    rw [claim64_pairSet_card]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hpr : pset.card ≤ n := by omega
  have hfiber :
      (Finset.univ.filter
        (fun T : Slice (2 * n) n =>
          (∀ i : Fin t,
            claim64_pairCoordinate htn i 0 ∈ T.val ↔
              claim64_pairCoordinate htn i 1 ∈ T.val) ∧
          oneSet T = I)) =
        (Finset.univ.filter
          (fun T : Slice (2 * n) n =>
            pset ⊆ T.val ∧ T.val ∩ qset = ∅)) := by
    apply Finset.filter_congr
    intro T hT
    constructor
    · intro hleft
      have hE := hleft.1
      have hone : oneSet T = I := hleft.2
      have hp : pset ⊆ T.val := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, hiI, hxi⟩
        have hiOne : i ∈ oneSet T := by
          rw [hone]
          exact hiI
        have hiBoth := (Finset.mem_filter.mp hiOne).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
        rcases hxi with hxi | hxi
        · simpa [hxi] using hiBoth.1
        · simpa [hxi] using hiBoth.2
      have hdis : Disjoint T.val qset := by
        rw [Finset.disjoint_left]
        intro x hxT hxq
        rcases Finset.mem_biUnion.mp hxq with ⟨i, hiComp, hxi⟩
        have hiNot : i ∉ I := (Finset.mem_sdiff.mp hiComp).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
        have hiOne : i ∈ oneSet T := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hxi with hxi | hxi
          · have hx0 : claim64_pairCoordinate htn i 0 ∈ T.val := by
              simpa [hxi] using hxT
            exact ⟨hx0, (hE i).mp hx0⟩
          · have hx1 : claim64_pairCoordinate htn i 1 ∈ T.val := by
              simpa [hxi] using hxT
            exact ⟨(hE i).mpr hx1, hx1⟩
        apply hiNot
        rw [← hone]
        exact hiOne
      exact ⟨hp, Finset.disjoint_iff_inter_eq_empty.mp hdis⟩
    · intro hright
      have hp := hright.1
      have hdis : Disjoint T.val qset :=
        Finset.disjoint_iff_inter_eq_empty.mpr hright.2
      have hpair : ∀ i : Fin t,
          (i ∈ I → claim64_pairCoordinate htn i 0 ∈ T.val ∧
            claim64_pairCoordinate htn i 1 ∈ T.val) ∧
          (i ∉ I → claim64_pairCoordinate htn i 0 ∉ T.val ∧
            claim64_pairCoordinate htn i 1 ∉ T.val) := by
        intro i
        constructor
        · intro hiI
          have hpi : claim64_pairCoordinate htn i 0 ∈ pset := by
            dsimp [pset]
            exact Finset.mem_biUnion.mpr ⟨i, hiI, by simp⟩
          have hpi' : claim64_pairCoordinate htn i 1 ∈ pset := by
            dsimp [pset]
            exact Finset.mem_biUnion.mpr ⟨i, hiI, by simp⟩
          exact ⟨hp hpi, hp hpi'⟩
        · intro hiNot
          have hiComp : i ∈ (Finset.univ : Finset (Fin t)) \ I :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiNot⟩
          have hqi : claim64_pairCoordinate htn i 0 ∈ qset := by
            dsimp [qset]
            exact Finset.mem_biUnion.mpr ⟨i, hiComp, by simp⟩
          have hqi' : claim64_pairCoordinate htn i 1 ∈ qset := by
            dsimp [qset]
            exact Finset.mem_biUnion.mpr ⟨i, hiComp, by simp⟩
          constructor
          · intro hiT
            exact Finset.disjoint_left.mp hdis hiT hqi
          · intro hiT
            exact Finset.disjoint_left.mp hdis hiT hqi'
      have hE : ∀ i : Fin t,
          claim64_pairCoordinate htn i 0 ∈ T.val ↔
            claim64_pairCoordinate htn i 1 ∈ T.val := by
        intro i
        by_cases hiI : i ∈ I
        · have hboth := (hpair i).1 hiI
          exact ⟨fun _ => hboth.2, fun _ => hboth.1⟩
        · have hnone := (hpair i).2 hiI
          exact ⟨fun h => False.elim (hnone.1 h), fun h => False.elim (hnone.2 h)⟩
      have hone : oneSet T = I := by
        ext i
        by_cases hiI : i ∈ I
        · have hboth := (hpair i).1 hiI
          simp only [oneSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => hiI, fun _ => hboth⟩
        · have hnone := (hpair i).2 hiI
          simp only [oneSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => False.elim (hnone.1 h.1), fun hi => (hiI hi).elim⟩
      exact ⟨hE, hone⟩
  rw [hfiber]
  have hfixed := claim64_fixed_membership_card pset qset hpq hpr
  calc
    ((Finset.univ.filter
      (fun T : Slice (2 * n) n => pset ⊆ T.val ∧ T.val ∩ qset = ∅)).card) =
        ((blocks (2 * n) n).filter
          (fun S => pset ⊆ S ∧ S ∩ qset = ∅)).card :=
      claim64_slice_filter_val_card
        (N := 2 * n) (r := n)
        (Q := fun S : Finset (Fin (2 * n)) => pset ⊆ S ∧ S ∩ qset = ∅)
    _ = (2 * n - pset.card - qset.card).choose (n - pset.card) := hfixed
    _ = (2 * n - 2 * t).choose (n - 2 * I.card) := by
      have hIcard : I.card ≤ t := by
        simpa using Finset.card_le_univ I
      have htop : 2 * n - pset.card - qset.card = 2 * n - 2 * t := by
        rw [hpcard, hqcard]
        omega
      have hbot : n - pset.card = n - 2 * I.card := by rw [hpcard]
      rw [htop, hbot]

lemma claim64_matching_event_card
    {n t : ℕ} (htn : t ≤ n) (htsmall : 2 * t ≤ n) :
    ((Finset.univ : Finset (Slice (2 * n) n)).filter
      (fun T =>
        ∀ i : Fin t,
          claim64_pairCoordinate htn i 0 ∈ T.val ↔
            claim64_pairCoordinate htn i 1 ∈ T.val)).card =
      ∑ i ∈ Finset.range (t + 1),
        t.choose i * (2 * n - 2 * t).choose (n - 2 * i) := by
  classical
  let Eset : Finset (Slice (2 * n) n) :=
    Finset.univ.filter (fun T =>
      ∀ i : Fin t,
        claim64_pairCoordinate htn i 0 ∈ T.val ↔
          claim64_pairCoordinate htn i 1 ∈ T.val)
  let oneSet : Slice (2 * n) n → Finset (Fin t) := fun T =>
    Finset.univ.filter (fun i : Fin t =>
      claim64_pairCoordinate htn i 0 ∈ T.val ∧
        claim64_pairCoordinate htn i 1 ∈ T.val)
  have hmap : Set.MapsTo (α := Slice (2 * n) n) (β := Finset (Fin t))
      oneSet (Eset : Set (Slice (2 * n) n))
      ((Finset.univ : Finset (Fin t)).powerset : Set (Finset (Fin t))) := by
    intro T hT
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hsplit :
      Eset.card = ∑ I ∈ (Finset.univ : Finset (Fin t)).powerset,
        (Eset.filter (fun T => oneSet T = I)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hfiber : ∀ I ∈ (Finset.univ : Finset (Fin t)).powerset,
      ((Eset.filter (fun T => oneSet T = I)).card) =
        (2 * n - 2 * t).choose (n - 2 * I.card) := by
    intro I hI
    have hIcard : I.card ≤ t := by
      simpa using Finset.card_le_univ I
    have hIsmall : 2 * I.card ≤ n := by omega
    have h := claim64_matching_fiber_card htn I hIsmall
    have hfiltereq :
        Eset.filter (fun T => oneSet T = I) =
          Finset.univ.filter (fun T =>
            (∀ i : Fin t,
              claim64_pairCoordinate htn i 0 ∈ T.val ↔
                claim64_pairCoordinate htn i 1 ∈ T.val) ∧
            oneSet T = I) := by
      ext T
      simp [Eset]
    rw [hfiltereq]
    simpa [oneSet] using h
  calc
    ((Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T =>
          ∀ i : Fin t,
            claim64_pairCoordinate htn i 0 ∈ T.val ↔
              claim64_pairCoordinate htn i 1 ∈ T.val)).card =
        Eset.card := by rfl
    _ = ∑ I ∈ (Finset.univ : Finset (Fin t)).powerset,
        (Eset.filter (fun T => oneSet T = I)).card := hsplit
    _ = ∑ I ∈ (Finset.univ : Finset (Fin t)).powerset,
        (2 * n - 2 * t).choose (n - 2 * I.card) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [hfiber I hI]
    _ = ∑ i ∈ Finset.range (t + 1),
        t.choose i * (2 * n - 2 * t).choose (n - 2 * i) := by
      have hsum := Finset.sum_powerset_apply_card
        (x := (Finset.univ : Finset (Fin t)))
        (f := fun i => (2 * n - 2 * t).choose (n - 2 * i))
      simpa [nsmul_eq_mul] using hsum

lemma claim64_matching_residual_le_central {n t i : ℕ} :
    (2 * n - 2 * t).choose (n - 2 * i) ≤
      (2 * n - 2 * t).choose (n - t) := by
  have htop : 2 * n - 2 * t = 2 * (n - t) := by omega
  rw [htop]
  have h := Nat.choose_le_middle (n - 2 * i) (2 * (n - t))
  simpa using h

lemma claim64_matching_event_sum_le_central {n t : ℕ} :
    (∑ i ∈ Finset.range (t + 1),
      t.choose i * (2 * n - 2 * t).choose (n - 2 * i)) ≤
      2 ^ t * (2 * n - 2 * t).choose (n - t) := by
  calc
    (∑ i ∈ Finset.range (t + 1),
        t.choose i * (2 * n - 2 * t).choose (n - 2 * i)) ≤
        ∑ i ∈ Finset.range (t + 1),
          t.choose i * (2 * n - 2 * t).choose (n - t) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left _ (claim64_matching_residual_le_central)
    _ = (∑ i ∈ Finset.range (t + 1), t.choose i) *
        (2 * n - 2 * t).choose (n - t) := by
      rw [Finset.sum_mul]
    _ = 2 ^ t * (2 * n - 2 * t).choose (n - t) := by
      rw [Nat.sum_range_choose]

lemma claim64_matching_choose_two_step_product {N K : ℕ} (hN : N = 2 * K)
    (hK : 1 ≤ K) :
    (N - 2).choose (K - 1) * N * (N - 1) =
      N.choose K * K * K := by
  have hKsub : K - 1 + 1 = K := by omega
  have hNsub : N - (K - 1) = K + 1 := by omega
  have h1 := Nat.choose_succ_right_eq N (K - 1)
  rw [hKsub, hNsub] at h1
  have hN1 : N - 1 + 1 = N := by omega
  have h3 := Nat.choose_mul_succ_eq (N - 1) (K - 1)
  rw [hN1, hNsub] at h3
  have hN2 : N - 2 + 1 = N - 1 := by omega
  have hN2sub : N - 1 - (K - 1) = K := by omega
  have h2 := Nat.choose_mul_succ_eq (N - 2) (K - 1)
  rw [hN2, hN2sub] at h2
  calc
    (N - 2).choose (K - 1) * N * (N - 1) =
        ((N - 2).choose (K - 1) * (N - 1)) * N := by ring
    _ = ((N - 1).choose (K - 1) * K) * N := by rw [h2]
    _ = ((N - 1).choose (K - 1) * N) * K := by ring
    _ = (N.choose (K - 1) * (K + 1)) * K := by rw [h3]
    _ = (N.choose K * K) * K := by rw [h1]
    _ = N.choose K * K * K := by ring

lemma claim64_matching_choose_two_step_ratio {N K B : ℕ} (hN : N = 2 * K)
    (hK : 1 ≤ K) (hB : 0 < B) :
    ((N - 2).choose (K - 1) : ℝ) / (B : ℝ) =
      ((N.choose K : ℝ) / (B : ℝ)) *
        ((K : ℝ) / (2 * ((N - 1 : ℕ) : ℝ))) := by
  have hmul := claim64_matching_choose_two_step_product hN hK
  have hmulR := congrArg (fun z : ℕ => (z : ℝ)) hmul
  norm_num [Nat.cast_mul] at hmulR
  have hN1pos : 0 < N - 1 := by omega
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hK
  have hN1posR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast hN1pos
  have hBposR : (0 : ℝ) < B := by exact_mod_cast hB
  have hNR : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hN
  have hratio :
      ((N - 2).choose (K - 1) : ℝ) * (2 * ((N - 1 : ℕ) : ℝ)) =
        (N.choose K : ℝ) * K := by
    apply mul_right_cancel₀ (ne_of_gt hKposR)
    calc
      ((N - 2).choose (K - 1) : ℝ) * (2 * ((N - 1 : ℕ) : ℝ)) * K =
          ((N - 2).choose (K - 1) : ℝ) * (N : ℝ) *
            ((N - 1 : ℕ) : ℝ) := by
              rw [hNR]
              ring
      _ = (N.choose K : ℝ) * K * K := hmulR
      _ = ((N.choose K : ℝ) * K) * K := by ring
  field_simp [ne_of_gt hBposR, ne_of_gt hN1posR]
  simpa [mul_assoc] using hratio

lemma claim64_matching_central_ratio_step {n t : ℕ} (ht : t + 1 ≤ n) :
    ((2 * n - 2 * (t + 1)).choose (n - (t + 1)) : ℝ) /
        ((2 * n).choose n : ℝ) =
      ((2 * n - 2 * t).choose (n - t) : ℝ) /
          ((2 * n).choose n : ℝ) *
        ((n - t : ℕ) : ℝ) /
          (2 * ((2 * n - 2 * t - 1 : ℕ) : ℝ)) := by
  have hN : 2 * n - 2 * t = 2 * (n - t) := by omega
  have hK : 1 ≤ n - t := by omega
  have hB : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have h := claim64_matching_choose_two_step_ratio
    (N := 2 * n - 2 * t) (K := n - t) (B := (2 * n).choose n)
    hN hK hB
  have hleft1 : 2 * n - 2 * (t + 1) = 2 * n - 2 * t - 2 := by omega
  have hleft2 : n - (t + 1) = n - t - 1 := by omega
  rw [hleft1, hleft2]
  convert h using 1
  · ring

lemma claim64_matching_central_ratio_le_base {n t : ℕ} (ht : t ≤ n) :
    ((2 * n - 2 * t).choose (n - t) : ℝ) / ((2 * n).choose n : ℝ) ≤
      (((n - t + 1 : ℕ) : ℝ) /
        ((2 * n - 2 * t + 1 : ℕ) : ℝ)) ^ (2 * t) := by
  induction t with
  | zero =>
      have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
      have hposR : (0 : ℝ) < (2 * n).choose n := by exact_mod_cast hpos
      norm_num
      exact le_of_eq (div_self (ne_of_gt hposR))
  | succ t ih =>
      have htstep : t + 1 ≤ n := ht
      have hih := ih (by omega)
      have hstep := claim64_matching_central_ratio_step (n := n) (t := t) htstep
      have hk : (1 : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n - t by omega)
      have hnum0 :
          ((n - t + 1 : ℕ) : ℝ) = ((n - t : ℕ) : ℝ) + 1 := by
        norm_num
      have hden0 :
          ((2 * n - 2 * t + 1 : ℕ) : ℝ) =
            2 * ((n - t : ℕ) : ℝ) + 1 := by
        have htop : 2 * n - 2 * t = 2 * (n - t) := by omega
        rw [htop]
        norm_num
      have hden1 :
          ((2 * n - 2 * t - 1 : ℕ) : ℝ) =
            2 * ((n - t : ℕ) : ℝ) - 1 := by
        have htop : 2 * n - 2 * t = 2 * (n - t) := by omega
        rw [htop, Nat.cast_sub (by omega)]
        norm_num
      let r0 : ℝ :=
        ((n - t + 1 : ℕ) : ℝ) / ((2 * n - 2 * t + 1 : ℕ) : ℝ)
      let r1 : ℝ :=
        ((n - t : ℕ) : ℝ) / ((2 * n - 2 * t - 1 : ℕ) : ℝ)
      have hih' :
          ((2 * n - 2 * t).choose (n - t) : ℝ) /
              ((2 * n).choose n : ℝ) ≤ r0 ^ (2 * t) := by
        simpa [r0] using hih
      have hmono : r0 ≤ r1 := by
        have hden0' : 0 < 2 * ((n - t : ℕ) : ℝ) + 1 := by linarith
        have hden1' : 0 < 2 * ((n - t : ℕ) : ℝ) - 1 := by linarith
        dsimp [r0, r1]
        rw [hnum0, hden0, hden1]
        apply (div_le_div_iff₀ hden0' hden1').2
        nlinarith
      have hfactor :
          ((n - t : ℕ) : ℝ) /
              (2 * ((2 * n - 2 * t - 1 : ℕ) : ℝ)) ≤ r1 ^ 2 := by
        have hden1' : 0 < 2 * ((n - t : ℕ) : ℝ) - 1 := by linarith
        have hden2' : 0 < 2 * (2 * ((n - t : ℕ) : ℝ) - 1) := by linarith
        dsimp [r1]
        rw [hden1, div_pow]
        apply (div_le_div_iff₀ hden2' (sq_pos_of_pos hden1')).2
        nlinarith
      have hr0nonneg : 0 ≤ r0 := by
        dsimp [r0]
        positivity
      have hpow : r0 ^ (2 * t) ≤ r1 ^ (2 * t) :=
        pow_le_pow_left₀ hr0nonneg hmono _
      calc
        ((2 * n - 2 * (t + 1)).choose (n - (t + 1)) : ℝ) /
              ((2 * n).choose n : ℝ) =
            (((2 * n - 2 * t).choose (n - t) : ℝ) /
              ((2 * n).choose n : ℝ)) *
              (((n - t : ℕ) : ℝ) /
                (2 * ((2 * n - 2 * t - 1 : ℕ) : ℝ))) := by
          rw [hstep]
          ring
        _ ≤ r0 ^ (2 * t) *
              (((n - t : ℕ) : ℝ) /
                (2 * ((2 * n - 2 * t - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hih' (by positivity)
        _ ≤ r1 ^ (2 * t) * r1 ^ 2 := by
          exact mul_le_mul hpow hfactor (by positivity) (by positivity)
        _ = r1 ^ (2 * (t + 1)) := by
          rw [← pow_add]
          congr 1
        _ = (((n - (t + 1) + 1 : ℕ) : ℝ) /
              ((2 * n - 2 * (t + 1) + 1 : ℕ) : ℝ)) ^ (2 * (t + 1)) := by
          have hnum : n - (t + 1) + 1 = n - t := by omega
          have hden : 2 * n - 2 * (t + 1) + 1 = 2 * n - 2 * t - 1 := by omega
          rw [hnum, hden]

lemma claim64_pow_one_add_le_geometric (x : ℝ) (hx : 0 ≤ x) :
    ∀ m : ℕ, (m : ℝ) * x < 1 →
      (1 + x) ^ m ≤ 1 / (1 - (m : ℝ) * x) := by
  intro m
  induction m with
  | zero =>
      intro hm
      norm_num
  | succ m ih =>
      intro hm
      have hmm : (m : ℝ) * x < 1 := by
        have hcast : (m : ℝ) ≤ (m + 1 : ℕ) := by norm_num
        nlinarith
      have hdenm : 0 < 1 - (m : ℝ) * x := by linarith
      have hdenms : 0 < 1 - ((m + 1 : ℕ) : ℝ) * x := by linarith
      have hprod :
          0 ≤ (((m : ℝ) + 1) * x ^ 2) :=
        mul_nonneg (by positivity) (sq_nonneg x)
      calc
        (1 + x) ^ (m + 1) =
            (1 + x) ^ m * (1 + x) := by rw [pow_succ]
        _ ≤ (1 / (1 - (m : ℝ) * x)) * (1 + x) :=
          mul_le_mul_of_nonneg_right (ih hmm) (by linarith)
        _ = (1 + x) / (1 - (m : ℝ) * x) := by ring
        _ ≤ 1 / (1 - ((m + 1 : ℕ) : ℝ) * x) := by
          apply (div_le_div_iff₀ hdenm hdenms).2
          norm_num [Nat.cast_add]
          nlinarith

lemma claim64_matching_ratio_half_correction {k : ℝ} (hk : 0 < k) :
    (k + 1) / (2 * k + 1) ≤
      (1 / 2 : ℝ) * (1 + 1 / (2 * k)) := by
  have hden0 : 0 < 2 * k + 1 := by linarith
  have hden1 : 0 < 2 * k := by linarith
  rw [show (1 / 2 : ℝ) * (1 + 1 / (2 * k)) =
      (1 + 1 / (2 * k)) / 2 by ring]
  apply (div_le_div_iff₀ hden0 (by norm_num : (0 : ℝ) < 2)).2
  field_simp [ne_of_gt hden1]
  nlinarith

lemma claim64_matching_scale_pow {t : ℕ} {x : ℝ} :
    (2 : ℝ) ^ t * ((1 / 2 : ℝ) * (1 + x)) ^ (2 * t) =
      (1 / (2 : ℝ) ^ t) * (1 + x) ^ (2 * t) := by
  rw [mul_pow, pow_mul]
  have hhalf : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [hhalf]
  calc
    (2 : ℝ) ^ t * ((1 / 4 : ℝ) ^ t * (1 + x) ^ (2 * t)) =
        ((2 : ℝ) ^ t * (1 / 4 : ℝ) ^ t) * (1 + x) ^ (2 * t) := by ring
    _ = (2 * (1 / 4 : ℝ)) ^ t * (1 + x) ^ (2 * t) := by
      rw [mul_pow]
    _ = (1 / (2 : ℝ) ^ t) * (1 + x) ^ (2 * t) := by
      rw [show 2 * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num]
      rw [one_div_pow]

lemma claim64_matching_central_product_endpoint {n t : ℕ} (htpos : 1 ≤ t)
    (htn : t ≤ n / 4) :
    (2 : ℝ) ^ t *
        ((((n - t + 1 : ℕ) : ℝ) /
          ((2 * n - 2 * t + 1 : ℕ) : ℝ)) ^ (2 * t)) ≤
      1 / (2 : ℝ) ^ (t - 1) := by
  have ht4 : 4 * t ≤ n := by omega
  have hkt : 3 * t ≤ n - t := by omega
  have hkpos : 0 < n - t := by omega
  have hkRpos : (0 : ℝ) < (n - t : ℕ) := by exact_mod_cast hkpos
  have hmx :
      ((2 * t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) < 1 := by
    rw [show ((2 * t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) =
      ((2 * t : ℕ) : ℝ) / (2 * ((n - t : ℕ) : ℝ)) by ring]
    apply (div_lt_iff₀ (by positivity)).2
    have hcast : ((2 * t : ℕ) : ℝ) < (2 * ((n - t : ℕ)) : ℝ) := by
      exact_mod_cast (show 2 * t < 2 * (n - t) by omega)
    norm_num at hcast ⊢
    exact hcast
  have hmxle :
      ((2 * t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) ≤ 1 / 2 := by
    rw [show ((2 * t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) =
      ((2 * t : ℕ) : ℝ) / (2 * ((n - t : ℕ) : ℝ)) by ring]
    apply (div_le_iff₀ (by positivity)).2
    have hcast : ((2 * t : ℕ) : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * t ≤ n - t by omega)
    nlinarith
  have hden : (1 / 2 : ℝ) ≤
      1 - ((2 * t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) := by
    linarith
  have hgeom :
      (1 + 1 / (2 * ((n - t : ℕ) : ℝ))) ^ (2 * t) ≤ 2 := by
    have h := claim64_pow_one_add_le_geometric
      (1 / (2 * ((n - t : ℕ) : ℝ))) (by positivity) (2 * t) hmx
    have hdenpos : 0 < 1 -
        ((2 * t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) := by
      linarith
    calc
      (1 + 1 / (2 * ((n - t : ℕ) : ℝ))) ^ (2 * t) ≤
          1 / (1 - ((2 * t : ℕ) : ℝ) *
            (1 / (2 * ((n - t : ℕ) : ℝ)))) := h
      _ ≤ 2 := by
        apply (div_le_iff₀ hdenpos).2
        nlinarith
  have hratio :
      (((n - t + 1 : ℕ) : ℝ) /
        ((2 * n - 2 * t + 1 : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * (1 + 1 / (2 * ((n - t : ℕ) : ℝ))) := by
    have hnum :
        ((n - t + 1 : ℕ) : ℝ) = ((n - t : ℕ) : ℝ) + 1 := by norm_num
    have hden :
        ((2 * n - 2 * t + 1 : ℕ) : ℝ) =
          2 * ((n - t : ℕ) : ℝ) + 1 := by
      have htop : 2 * n - 2 * t = 2 * (n - t) := by omega
      rw [htop]
      norm_num
    rw [hnum, hden]
    exact claim64_matching_ratio_half_correction hkRpos
  have hpow := pow_le_pow_left₀
    (show 0 ≤ (((n - t + 1 : ℕ) : ℝ) /
      ((2 * n - 2 * t + 1 : ℕ) : ℝ)) by positivity)
    hratio (2 * t)
  calc
    (2 : ℝ) ^ t *
        ((((n - t + 1 : ℕ) : ℝ) /
          ((2 * n - 2 * t + 1 : ℕ) : ℝ)) ^ (2 * t)) ≤
        (2 : ℝ) ^ t *
          (((1 / 2 : ℝ) * (1 + 1 /
            (2 * ((n - t : ℕ) : ℝ)))) ^ (2 * t)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (1 / (2 : ℝ) ^ t) *
          (1 + 1 / (2 * ((n - t : ℕ) : ℝ))) ^ (2 * t) := by
      exact claim64_matching_scale_pow
    _ ≤ (1 / (2 : ℝ) ^ t) * 2 :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 1 / (2 : ℝ) ^ (t - 1) := by
      have ht' : t = (t - 1) + 1 := by omega
      rw [ht', pow_succ]
      simp
      field_simp

/-- TR26-152 Claim 6.4, matching case: for `1 ≤ t ≤ n / 4`, a uniform point of the
balanced slice `Slice (2 * n) n` is constant on each of the `t` pairs `{2 i, 2 i + 1}`
with probability at most `1 / 2^(t-1)`. -/
theorem claim64_matching_eventProb_le
    {n t : ℕ} (htpos : 1 ≤ t) (htn : t ≤ n / 4) :
    Probability.eventProb (fun T : Slice (2 * n) n =>
      ∀ i : Fin t,
        claim64_pairCoordinate (by omega : t ≤ n) i 0 ∈ T.val ↔
          claim64_pairCoordinate (by omega : t ≤ n) i 1 ∈ T.val) ≤
      1 / (2 : ℝ) ^ (t - 1) := by
  have htn' : t ≤ n := by omega
  have hsmall : 2 * t ≤ n := by omega
  let E : Slice (2 * n) n → Prop := fun T =>
    ∀ i : Fin t,
      claim64_pairCoordinate htn' i 0 ∈ T.val ↔
        claim64_pairCoordinate htn' i 1 ∈ T.val
  let F : Finset (Slice (2 * n) n) :=
    @Finset.filter (Slice (2 * n) n) E
      (fun T => Classical.propDecidable (E T)) Finset.univ
  change Probability.eventProb E ≤ 1 / (2 : ℝ) ^ (t - 1)
  have hcard := claim64_matching_event_card htn' hsmall
  have hcardF :
      F.card =
        ∑ i ∈ Finset.range (t + 1),
          t.choose i * (2 * n - 2 * t).choose (n - 2 * i) := by
    simpa [F, E] using hcard
  have hsum := claim64_matching_event_sum_le_central (n := n) (t := t)
  have hsumR :
      ((∑ i ∈ Finset.range (t + 1),
          t.choose i * (2 * n - 2 * t).choose (n - 2 * i) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ t * ((2 * n - 2 * t).choose (n - t) : ℝ) := by
    exact_mod_cast hsum
  have hfull : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  have hfullR : (0 : ℝ) < (2 * n).choose n := by exact_mod_cast hfull
  have hcardR :
      (F.card : ℝ) =
        ((∑ i ∈ Finset.range (t + 1),
          t.choose i * (2 * n - 2 * t).choose (n - 2 * i) : ℕ) : ℝ) := by
    exact_mod_cast hcardF
  rw [claim64_eventProb_card E, _root_.Slice.card, hcardR]
  calc
    ((∑ i ∈ Finset.range (t + 1),
        t.choose i * (2 * n - 2 * t).choose (n - 2 * i) : ℕ) : ℝ) /
          ((2 * n).choose n : ℝ) ≤
        ((2 : ℝ) ^ t * ((2 * n - 2 * t).choose (n - t) : ℝ)) /
          ((2 * n).choose n : ℝ) :=
      div_le_div_of_nonneg_right hsumR (le_of_lt hfullR)
    _ = (2 : ℝ) ^ t *
        (((2 * n - 2 * t).choose (n - t) : ℝ) /
          ((2 * n).choose n : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ t *
        ((((n - t + 1 : ℕ) : ℝ) /
          ((2 * n - 2 * t + 1 : ℕ) : ℝ)) ^ (2 * t)) :=
      mul_le_mul_of_nonneg_left
        (claim64_matching_central_ratio_le_base (n := n) (t := t) htn')
        (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ (t - 1) :=
      claim64_matching_central_product_endpoint htpos htn

lemma claim64_all_equal_eventProb_le
    {n m : ℕ} (A : Finset (Fin (2 * n)))
    (hA : A.card = m) (hmpos : 1 ≤ m) (hmn : m ≤ n) :
    Probability.eventProb (fun T : Slice (2 * n) n =>
      A ⊆ T.val ∨ A ∩ T.val = ∅) ≤
      2 / (2 : ℝ) ^ m := by
  classical
  let E : Slice (2 * n) n → Prop := fun T =>
    A ⊆ T.val ∨ A ∩ T.val = ∅
  let F : Finset (Slice (2 * n) n) :=
    @Finset.filter (Slice (2 * n) n) E
      (fun T => Classical.propDecidable (E T)) Finset.univ
  change Probability.eventProb E ≤ 2 / (2 : ℝ) ^ m
  have htm : A.card ≤ n := by simpa [hA] using hmn
  have htrue_card :
      (Finset.univ.filter (fun T : Slice (2 * n) n => A ⊆ T.val)).card =
        (2 * n - A.card).choose (n - A.card) := by
    have hfilter :=
      _root_.Slice.card_filter_slice_inter_eq_choose_mul_choose
        (n := 2 * n) (r := n) (t := A.card) A htm
    have hfiltereq :
        (Finset.univ.filter (fun T : Slice (2 * n) n => A ⊆ T.val)) =
          (Finset.univ.filter
            (fun T : Slice (2 * n) n => (T.val ∩ A).card = A.card)) := by
      apply Finset.filter_congr
      intro T hT
      constructor
      · intro ha
        have hsub : T.val ∩ A ⊆ A := Finset.inter_subset_right
        have hcard : (T.val ∩ A).card = A.card := by
          apply Nat.le_antisymm
          · exact Finset.card_le_card hsub
          · exact Finset.card_le_card (by
              intro x hx
              exact Finset.mem_inter.mpr ⟨ha hx, hx⟩)
        exact hcard
      · intro ha
        have heq : T.val ∩ A = A :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (Nat.le_of_eq ha.symm)
        intro x hx
        have : x ∈ T.val ∩ A := by rw [heq]; exact hx
        exact (Finset.mem_inter.mp this).1
    rw [hfiltereq, hfilter]
    simp only [Nat.choose_self, Nat.one_mul]
  have hfalse_card :
      (Finset.univ.filter (fun T : Slice (2 * n) n => A ∩ T.val = ∅)).card =
        (2 * n - A.card).choose n := by
    have hfilter :=
      _root_.Slice.card_filter_slice_inter_eq_choose_mul_choose
        (n := 2 * n) (r := n) (t := 0) A (by omega)
    have hfiltereq :
        (Finset.univ.filter (fun T : Slice (2 * n) n => A ∩ T.val = ∅)) =
          (Finset.univ.filter
            (fun T : Slice (2 * n) n => (T.val ∩ A).card = 0)) := by
      apply Finset.filter_congr
      intro T hT
      constructor
      · intro ha
        have hcomm : T.val ∩ A = A ∩ T.val := by ext x; simp [and_comm]
        rw [hcomm, ha]
        simp
      · intro ha
        have hzero : T.val ∩ A = ∅ := Finset.card_eq_zero.mp ha
        have hcomm : A ∩ T.val = T.val ∩ A := by ext x; simp [and_comm]
        rw [hcomm, hzero]
    rw [hfiltereq, hfilter]
    simp only [Nat.choose_zero_right, Nat.one_mul, Nat.sub_zero]
  have hfilter_card :
      F.card =
        2 * (2 * n - A.card).choose n := by
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun T : Slice (2 * n) n => A ⊆ T.val))
          (Finset.univ.filter (fun T : Slice (2 * n) n => A ∩ T.val = ∅)) := by
      rw [Finset.disjoint_left]
      intro T hTtrue hTfalse
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTtrue hTfalse
      have hx : (A.card : ℕ) > 0 := by omega
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp hx
      have hxT := hTtrue hxA
      have hxempty : x ∈ A ∩ T.val := Finset.mem_inter.mpr ⟨hxA, hxT⟩
      simp [hTfalse] at hxempty
    have hunion :
        F =
          (Finset.univ.filter (fun T : Slice (2 * n) n => A ⊆ T.val) ∪
            Finset.univ.filter (fun T : Slice (2 * n) n => A ∩ T.val = ∅)) := by
      ext T
      simp [F, E, or_comm]
    rw [hunion, Finset.card_union_of_disjoint hdisj, htrue_card, hfalse_card]
    have hsymmetric :
        (2 * n - A.card).choose (n - A.card) =
          (2 * n - A.card).choose n := by
      have hsymm := Nat.choose_symm
        (n := 2 * n - A.card) (k := n - A.card) (by omega)
      have htop : 2 * n - A.card - (n - A.card) = n := by omega
      rw [htop] at hsymm
      exact hsymm.symm
    rw [hsymmetric]
    ring
  have hfilter_cardR :
      (F.card : ℝ) =
        (2 * (2 * n - A.card).choose n : ℕ) := by
    exact_mod_cast hfilter_card
  rw [claim64_eventProb_card E, _root_.Slice.card, hfilter_cardR]
  calc
    ((2 * (2 * n - A.card).choose n : ℕ) : ℝ) /
          ((2 * n).choose n : ℝ) =
        (2 : ℝ) * (((2 * n - A.card).choose n : ℝ) /
          ((2 * n).choose n : ℝ)) := by
      norm_num
      ring
    _ ≤ 2 * (1 / (2 : ℝ) ^ A.card) := by
      exact mul_le_mul_of_nonneg_left
        (claim64_choose_ratio_bound htm) (by norm_num)
    _ = 2 / (2 : ℝ) ^ m := by rw [hA]; ring

/-- TR26-152 Claim 6.4, star case: for `1 ≤ t ≤ n / 4` and any set `A` of `t + 1`
coordinates, a uniform point of `Slice (2 * n) n` contains `A` or is disjoint from it
with probability at most `1 / 2^t`. -/
theorem claim64_star_eventProb_le
    {n t : ℕ} (htpos : 1 ≤ t) (htn : t ≤ n / 4)
    (A : Finset (Fin (2 * n))) (hA : A.card = t + 1) :
    Probability.eventProb (fun T : Slice (2 * n) n =>
      A ⊆ T.val ∨ A ∩ T.val = ∅) ≤
      1 / (2 : ℝ) ^ t := by
  have hmpos : 1 ≤ A.card := by rw [hA]; omega
  have hmn : A.card ≤ n := by rw [hA]; omega
  have htpos : 1 ≤ t + 1 := by omega
  have htn : t + 1 ≤ n := by simpa [hA] using hmn
  calc
    Probability.eventProb (fun T : Slice (2 * n) n =>
        A ⊆ T.val ∨ A ∩ T.val = ∅) ≤
        2 / (2 : ℝ) ^ A.card :=
      by
        simpa [hA] using
          (claim64_all_equal_eventProb_le (m := t + 1) A hA htpos htn)
    _ = 1 / (2 : ℝ) ^ t := by rw [hA]; ring

/-- The star case of Claim 6.4 for the first `t + 1` coordinates, the star used in the
proof of Lemma 6.1. -/
theorem claim64_star_firstCoordinates_eventProb_le
    {n t : ℕ} (htpos : 1 ≤ t) (htn : t ≤ n / 4) :
    Probability.eventProb (fun T : Slice (2 * n) n =>
      (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t + 1)) ⊆ T.val ∨
        (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t + 1)) ∩
          T.val = ∅) ≤
      1 / (2 : ℝ) ^ t := by
  classical
  let A : Finset (Fin (2 * n)) :=
    Finset.univ.filter (fun j : Fin (2 * n) => j.val < t + 1)
  have hbound : t + 1 ≤ 2 * n := by omega
  have he : Fin (t + 1) ≃
      {j : Fin (2 * n) // j.val < t + 1} := by
    exact Equiv.ofBijective
      (fun i : Fin (t + 1) =>
        ⟨⟨i.val, lt_of_lt_of_le i.isLt hbound⟩, i.isLt⟩)
      ⟨by
        intro i j hij
        apply Fin.ext
        exact congrArg (fun x => x.1.1) hij
      , by
        intro j
        exact ⟨⟨j.1.val, j.2⟩, Subtype.ext rfl⟩⟩
  have hsubcard : Fintype.card {j : Fin (2 * n) // j.val < t + 1} = t + 1 := by
    rw [← Fintype.card_congr he]
    simp
  have hA : A.card = t + 1 := by
    simpa [A] using
      (Fintype.card_subtype (fun j : Fin (2 * n) => j.val < t + 1)).symm.trans
        (by exact hsubcard)
  change Probability.eventProb (fun T : Slice (2 * n) n =>
    A ⊆ T.val ∨ A ∩ T.val = ∅) ≤ 1 / (2 : ℝ) ^ t
  exact claim64_star_eventProb_le htpos htn A hA

end
end Slice.LowDegreeTest
