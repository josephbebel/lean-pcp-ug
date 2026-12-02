import PCP.BGHSV04.Verifier.CarrierAssembly
import PCP.RobustLTC.Proximity

/-!
# Distance to a code on a disjoint union of query sets

The algebraic and proximity tests of the short verifier read disjoint parts `A` and `B` of one
local query word, indexed by `A ⊕ B`.  This file bounds the distance of the whole word to the
accepting code from below by the distances of its two parts to the codes they project to
(`distanceToCode_sum_ge_left`, `distanceToCode_sum_ge_right`, `distanceToCode_sum_ge_add`), and
computes the distance to the product code `sumCode CA CB` exactly as the weighted average of the
two part distances (`distanceToCode_sum_eq_weighted`).  The results are independent of the
definitions of the tests: the only hypothesis is that every accepting word projects to an
accepting word of each part.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The product code on `A ⊕ B`: the words whose restriction to `A` lies in `CA` and whose
restriction to `B` lies in `CB`. -/
def sumCode {A B Alphabet : Type*}
    (CA : Set (A → Alphabet)) (CB : Set (B → Alphabet)) :
    Set ((A ⊕ B) → Alphabet) :=
  {c | (fun a => c (Sum.inl a)) ∈ CA ∧ (fun b => c (Sum.inr b)) ∈ CB}

/-- If every word of the nonempty code `C` restricts on `A` to a word of `CA`, then
`|A| · distanceToCode CA (w|_A) ≤ |A ⊕ B| · distanceToCode C w`. -/
theorem distanceToCode_sum_ge_left
    {A B Alphabet : Type*}
    [Fintype A] [Fintype B] [Fintype Alphabet]
    [DecidableEq A] [DecidableEq B] [DecidableEq Alphabet]
    [Nonempty A]
    {C : Set ((A ⊕ B) → Alphabet)}
    {CA : Set (A → Alphabet)}
    {w : (A ⊕ B) → Alphabet}
    (hproj : ∀ c ∈ C, (fun a => c (Sum.inl a)) ∈ CA)
    (hC : C.Nonempty) :
    (Fintype.card A : ℝ) * distanceToCode CA (fun a => w (Sum.inl a)) ≤
      (Fintype.card (A ⊕ B) : ℝ) * distanceToCode C w := by
  classical
  obtain ⟨c, hc, hclosest⟩ := exists_closest_word hC
  have hbranch :
      distanceToCode CA (fun a => w (Sum.inl a)) ≤
        relativeDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) :=
    distanceToCode_le (hproj c hc)
  let e : A ↪ A ⊕ B := ⟨Sum.inl, Sum.inl_injective⟩
  have hsubset :
      (Finset.univ.filter (fun a : A => w (Sum.inl a) ≠ c (Sum.inl a))).map e ⊆
        (Finset.univ.filter (fun q : A ⊕ B => w q ≠ c q)) := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨a, ha, hqa⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ q
    · rw [← hqa]
      simpa [e] using (Finset.mem_filter.mp ha).2
  have hham :
      hammingDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) ≤
        hammingDistance w c := by
    have hcard := Finset.card_le_card hsubset
    simpa [hammingDistance, e] using hcard
  have hcardA : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hcardSum : 0 < (Fintype.card (A ⊕ B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A ⊕ B))
  have hrel :
      (Fintype.card A : ℝ) *
          relativeDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) ≤
        (Fintype.card (A ⊕ B) : ℝ) * relativeDistance w c := by
    unfold relativeDistance
    calc
      (Fintype.card A : ℝ) *
          ((hammingDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) : ℝ) /
            (Fintype.card A : ℝ)) =
          (hammingDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) : ℝ) := by
            field_simp [ne_of_gt hcardA]
      _ ≤ (hammingDistance w c : ℝ) := by
        exact_mod_cast hham
      _ = (Fintype.card (A ⊕ B) : ℝ) *
          ((hammingDistance w c : ℝ) / (Fintype.card (A ⊕ B) : ℝ)) := by
        field_simp [ne_of_gt hcardSum]
  calc
    (Fintype.card A : ℝ) * distanceToCode CA (fun a => w (Sum.inl a)) ≤
        (Fintype.card A : ℝ) *
          relativeDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) :=
      mul_le_mul_of_nonneg_left hbranch (Nat.cast_nonneg _)
    _ ≤ (Fintype.card (A ⊕ B) : ℝ) * relativeDistance w c := hrel
    _ = (Fintype.card (A ⊕ B) : ℝ) * distanceToCode C w := by
      rw [hclosest]

/-- If every word of the nonempty code `C` restricts on `B` to a word of `CB`, then
`|B| · distanceToCode CB (w|_B) ≤ |A ⊕ B| · distanceToCode C w`. -/
theorem distanceToCode_sum_ge_right
    {A B Alphabet : Type*}
    [Fintype A] [Fintype B] [Fintype Alphabet]
    [DecidableEq A] [DecidableEq B] [DecidableEq Alphabet]
    [Nonempty B]
    {C : Set ((A ⊕ B) → Alphabet)}
    {CB : Set (B → Alphabet)}
    {w : (A ⊕ B) → Alphabet}
    (hproj : ∀ c ∈ C, (fun b => c (Sum.inr b)) ∈ CB)
    (hC : C.Nonempty) :
    (Fintype.card B : ℝ) * distanceToCode CB (fun b => w (Sum.inr b)) ≤
      (Fintype.card (A ⊕ B) : ℝ) * distanceToCode C w := by
  classical
  obtain ⟨c, hc, hclosest⟩ := exists_closest_word hC
  have hbranch :
      distanceToCode CB (fun b => w (Sum.inr b)) ≤
        relativeDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) :=
    distanceToCode_le (hproj c hc)
  let e : B ↪ A ⊕ B := ⟨Sum.inr, Sum.inr_injective⟩
  have hsubset :
      (Finset.univ.filter (fun b : B => w (Sum.inr b) ≠ c (Sum.inr b))).map e ⊆
        (Finset.univ.filter (fun q : A ⊕ B => w q ≠ c q)) := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨b, hb, hqb⟩
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_univ q
    · rw [← hqb]
      simpa [e] using (Finset.mem_filter.mp hb).2
  have hham :
      hammingDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) ≤
        hammingDistance w c := by
    have hcard := Finset.card_le_card hsubset
    simpa [hammingDistance, e] using hcard
  have hcardB : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have hcardSum : 0 < (Fintype.card (A ⊕ B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A ⊕ B))
  have hrel :
      (Fintype.card B : ℝ) *
          relativeDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) ≤
        (Fintype.card (A ⊕ B) : ℝ) * relativeDistance w c := by
    unfold relativeDistance
    calc
      (Fintype.card B : ℝ) *
          ((hammingDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) : ℝ) /
            (Fintype.card B : ℝ)) =
          (hammingDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) : ℝ) := by
            field_simp [ne_of_gt hcardB]
      _ ≤ (hammingDistance w c : ℝ) := by
        exact_mod_cast hham
      _ = (Fintype.card (A ⊕ B) : ℝ) *
          ((hammingDistance w c : ℝ) / (Fintype.card (A ⊕ B) : ℝ)) := by
        field_simp [ne_of_gt hcardSum]
  calc
    (Fintype.card B : ℝ) * distanceToCode CB (fun b => w (Sum.inr b)) ≤
        (Fintype.card B : ℝ) *
          relativeDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) :=
      mul_le_mul_of_nonneg_left hbranch (Nat.cast_nonneg _)
    _ ≤ (Fintype.card (A ⊕ B) : ℝ) * relativeDistance w c := hrel
    _ = (Fintype.card (A ⊕ B) : ℝ) * distanceToCode C w := by
      rw [hclosest]

/-- The Hamming distance on `A ⊕ B` is the sum of the Hamming distances on `A` and on `B`. -/
theorem hammingDistance_sum_eq_add
    {A B Alphabet : Type*}
    [Fintype A] [Fintype B] [Fintype Alphabet]
    [DecidableEq A] [DecidableEq B] [DecidableEq Alphabet]
    (w v : (A ⊕ B) → Alphabet) :
    hammingDistance (fun a => w (Sum.inl a)) (fun a => v (Sum.inl a)) +
        hammingDistance (fun b => w (Sum.inr b)) (fun b => v (Sum.inr b)) =
      hammingDistance w v := by
  unfold hammingDistance
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [Fintype.sum_sum_type]

/-- The relative distance on `A ⊕ B` is the average of the relative distances on `A` and on `B`,
weighted by `|A|/|A ⊕ B|` and `|B|/|A ⊕ B|`. -/
theorem relativeDistance_sum_eq_weighted
    {A B Alphabet : Type*}
    [Fintype A] [Fintype B] [Fintype Alphabet]
    [DecidableEq A] [DecidableEq B] [DecidableEq Alphabet]
    [Nonempty A] [Nonempty B]
    (w v : (A ⊕ B) → Alphabet) :
    relativeDistance w v =
      (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
          relativeDistance (fun a => w (Sum.inl a)) (fun a => v (Sum.inl a)) +
        (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
          relativeDistance (fun b => w (Sum.inr b)) (fun b => v (Sum.inr b)) := by
  have hcardA : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hcardB : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have hcardSum : 0 < (Fintype.card (A ⊕ B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A ⊕ B))
  unfold relativeDistance
  rw [← hammingDistance_sum_eq_add w v]
  field_simp [ne_of_gt hcardA, ne_of_gt hcardB, ne_of_gt hcardSum]
  rw [Nat.cast_add]

/-- If every word of the nonempty code `C` restricts to words of `CA` on `A` and of `CB` on `B`,
then `|A| · distanceToCode CA (w|_A) + |B| · distanceToCode CB (w|_B) ≤ |A ⊕ B| ·
distanceToCode C w`. -/
theorem distanceToCode_sum_ge_add
    {A B Alphabet : Type*}
    [Fintype A] [Fintype B] [Fintype Alphabet]
    [DecidableEq A] [DecidableEq B] [DecidableEq Alphabet]
    [Nonempty A] [Nonempty B]
    {C : Set ((A ⊕ B) → Alphabet)}
    {CA : Set (A → Alphabet)}
    {CB : Set (B → Alphabet)}
    {w : (A ⊕ B) → Alphabet}
    (hprojA : ∀ c ∈ C, (fun a => c (Sum.inl a)) ∈ CA)
    (hprojB : ∀ c ∈ C, (fun b => c (Sum.inr b)) ∈ CB)
    (hC : C.Nonempty) :
    (Fintype.card A : ℝ) * distanceToCode CA (fun a => w (Sum.inl a)) +
        (Fintype.card B : ℝ) * distanceToCode CB (fun b => w (Sum.inr b)) ≤
      (Fintype.card (A ⊕ B) : ℝ) * distanceToCode C w := by
  classical
  obtain ⟨c, hc, hclosest⟩ := exists_closest_word hC
  have hbranchA :
      distanceToCode CA (fun a => w (Sum.inl a)) ≤
        relativeDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) :=
    distanceToCode_le (hprojA c hc)
  have hbranchB :
      distanceToCode CB (fun b => w (Sum.inr b)) ≤
        relativeDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) :=
    distanceToCode_le (hprojB c hc)
  have hcardA : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hcardB : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have hcardSum : 0 < (Fintype.card (A ⊕ B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A ⊕ B))
  have hrel :
      (Fintype.card A : ℝ) *
            relativeDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) +
          (Fintype.card B : ℝ) *
            relativeDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) =
        (Fintype.card (A ⊕ B) : ℝ) * relativeDistance w c := by
    unfold relativeDistance
    rw [← hammingDistance_sum_eq_add w c]
    field_simp [ne_of_gt hcardA, ne_of_gt hcardB, ne_of_gt hcardSum]
    rw [Nat.cast_add]
  calc
    (Fintype.card A : ℝ) * distanceToCode CA (fun a => w (Sum.inl a)) +
          (Fintype.card B : ℝ) * distanceToCode CB (fun b => w (Sum.inr b)) ≤
        (Fintype.card A : ℝ) *
            relativeDistance (fun a => w (Sum.inl a)) (fun a => c (Sum.inl a)) +
          (Fintype.card B : ℝ) *
            relativeDistance (fun b => w (Sum.inr b)) (fun b => c (Sum.inr b)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hbranchA (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hbranchB (Nat.cast_nonneg _))
    _ = (Fintype.card (A ⊕ B) : ℝ) * relativeDistance w c := hrel
    _ = (Fintype.card (A ⊕ B) : ℝ) * distanceToCode C w := by
      rw [hclosest]

/-- The distance to the product code `sumCode CA CB` of nonempty codes is the weighted average
`|A|/|A ⊕ B| · distanceToCode CA (w|_A) + |B|/|A ⊕ B| · distanceToCode CB (w|_B)`. -/
theorem distanceToCode_sum_eq_weighted
    {A B Alphabet : Type*}
    [Fintype A] [Fintype B] [Fintype Alphabet]
    [DecidableEq A] [DecidableEq B] [DecidableEq Alphabet]
    [Nonempty A] [Nonempty B]
    (CA : Set (A → Alphabet)) (CB : Set (B → Alphabet))
    (hCA : CA.Nonempty) (hCB : CB.Nonempty)
    (w : (A ⊕ B) → Alphabet) :
    distanceToCode (sumCode CA CB) w =
      (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
          distanceToCode CA (fun a => w (Sum.inl a)) +
        (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
          distanceToCode CB (fun b => w (Sum.inr b)) := by
  classical
  obtain ⟨cA, hcA, hminA⟩ :=
    exists_closest_word (r := fun a => w (Sum.inl a)) hCA
  obtain ⟨cB, hcB, hminB⟩ :=
    exists_closest_word (r := fun b => w (Sum.inr b)) hCB
  let c : (A ⊕ B) → Alphabet := Sum.elim cA cB
  have hc : c ∈ sumCode CA CB := by
    simp [sumCode, c, hcA, hcB]
  have hcardSum : 0 < (Fintype.card (A ⊕ B) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A ⊕ B))
  have hlowCross := distanceToCode_sum_ge_add
    (C := sumCode CA CB) (CA := CA) (CB := CB) (w := w)
    (hprojA := by
      intro q hq
      exact hq.1)
    (hprojB := by
      intro q hq
      exact hq.2)
    (hC := ⟨c, hc⟩)
  have hlow :
      (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
            distanceToCode CA (fun a => w (Sum.inl a)) +
          (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
            distanceToCode CB (fun b => w (Sum.inr b)) ≤
        distanceToCode (sumCode CA CB) w := by
    calc
      (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
              distanceToCode CA (fun a => w (Sum.inl a)) +
            (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
              distanceToCode CB (fun b => w (Sum.inr b)) =
          ((Fintype.card A : ℝ) * distanceToCode CA (fun a => w (Sum.inl a)) +
              (Fintype.card B : ℝ) * distanceToCode CB (fun b => w (Sum.inr b))) /
            (Fintype.card (A ⊕ B) : ℝ) := by
        field_simp [ne_of_gt hcardSum]
      _ ≤ ((Fintype.card (A ⊕ B) : ℝ) *
              distanceToCode (sumCode CA CB) w) /
            (Fintype.card (A ⊕ B) : ℝ) := by
        exact div_le_div_of_nonneg_right hlowCross (le_of_lt hcardSum)
      _ = distanceToCode (sumCode CA CB) w := by
        field_simp [ne_of_gt hcardSum]
  apply le_antisymm
  · calc
      distanceToCode (sumCode CA CB) w ≤ relativeDistance w c := distanceToCode_le hc
      _ = (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
            relativeDistance (fun a => w (Sum.inl a)) cA +
          (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
            relativeDistance (fun b => w (Sum.inr b)) cB := by
        rw [relativeDistance_sum_eq_weighted w c]
        simp [c]
      _ = (Fintype.card A : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
            distanceToCode CA (fun a => w (Sum.inl a)) +
          (Fintype.card B : ℝ) / (Fintype.card (A ⊕ B) : ℝ) *
            distanceToCode CB (fun b => w (Sum.inr b)) := by
        rw [hminA, hminB]
  · exact hlow
