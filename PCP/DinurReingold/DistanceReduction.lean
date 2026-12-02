import PCP.DinurReingold.Basic
import PCP.DinurReingold.HittingSets
import PCP.DinurReingold.Codes.Lemma21
import PCP.DinurReingold.NeighborHitter

/-!
# Distance reduction (Dinur–Reingold, "Assignment Testers", §4.1)

This file formalizes Lemma 4.1 (Distance Reduction) of Dinur & Reingold, *Assignment Testers:
Towards a Combinatorial Proof of the PCP Theorem*: given an assignment tester `A` (applicable to
circuits over an amplified-distance encoding `X'` of the real input variables `X`), and an
"amplifying encoding" witnessing Lemma 4.3, produce a new assignment tester over `X` itself with a
smaller distance parameter `δ'`.

## Modeling

* `DistanceAmplifier X X' δ1 δ2` formalizes Lemma 4.3: an encoding
  `E : (X → Bool) → (X' → Bool)` that (1) amplifies distance `δ1 → δ2`; (2) is invertible
  (`decode`, as in Notation 2.2, made total via `Option`); (3) comes with a family of "compare"
  circuits (each reading only a bounded-size `compareWidth` support of `X ⊕ X'`) that verify
  `b = E(a)` locally, rejecting on at least a `dist(b, E(a))` fraction when it doesn't.
* Its general existence (Lemma 4.3, for a universal constant `δ̄` and all `0 < δ1 < δ2 < δ̄`) is
  the paper's combinatorial construction (built from Lemma 2.1's error-correcting codes plus
  Lemma 2.3's simpler hitting set, composing a "read `k`-bit substrings" encoding with an
  error-correcting code). `exists_distanceAmplifierBound` proves it from
  `PCP.DinurReingold.exists_ECCFamily` and
  `PCP.DinurReingold.exists_neighborHitterFamily_target`.
* **Lemma 4.1's transformation** (`exists_distanceReduction` below) is proved from a
  `DistanceAmplifier` plus a `HittingSetFamily`, using
  `PCP.DinurReingold.aggregateCircuits` and `card_accept_aggregateCircuits_le` (Corollary 2.5)
  for the "amplify the compare circuits' rejection probability by derandomized serial
  error-reduction" step, as the paper's proof does.
* As in `PCP.DinurReingold.Basic`, this is a *single-instance* formalization: `A` is taken
  directly as an `AssignmentTester X' Y φ' R q δ ε` for the specific encoded circuit `φ'`, rather
  than obtained from the existential `HasAssignmentTesterOfSize`, quantified over input size
  (which would additionally require a bound on `Fintype.card X'`).
-/

namespace PCP.DinurReingold
section

open scoped Classical

noncomputable section

variable {X X' Y : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype Y] [DecidableEq Y]

/-- **Lemma 4.3** (amplifying, locally-checkable encoding).

An encoding `E : (X → Bool) → (X' → Bool)` such that:
* (distance amplification) `δ1`-far assignments encode to `δ2`-far codewords;
* (invertibility) `decode` recovers the original message from its encoding (Notation 2.2 style);
* (local checkability) a family of `compareCount` "compare" circuits, each reading only a bounded
  `compareWidth`-size support of `X ⊕ X'`, that accept on `b = E(a)` and reject on at least a
  `dist(b, E(a))` fraction otherwise. -/
structure DistanceAmplifier (X X' : Type) [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (δ1 δ2 : ℝ) where
  /-- The distance-amplifying encoding. -/
  encode : (X → Bool) → (X' → Bool)
  /-- `δ1`-far assignments for `X` encode to `δ2`-far assignments for `X'`. -/
  amplify : ∀ a1 a2 : X → Bool, δ1 ≤ relDist a1 a2 → δ2 ≤ relDist (encode a1) (encode a2)
  /-- A decoder inverting the encoding (Notation 2.2), total via `Option`. -/
  decode : (X' → Bool) → Option (X → Bool)
  /-- Decoding correctly inverts encoding. -/
  decode_encode : ∀ a, decode (encode a) = some a
  /-- Number of local "compare" circuits. -/
  compareCount : ℕ
  /-- The `r`-th compare circuit, over `(X → Bool) × (X' → Bool)`. -/
  compare : Fin compareCount → (X → Bool) → (X' → Bool) → Bool
  /-- The (bounded) support that `compare r` reads. -/
  compareSupport : Fin compareCount → Finset (X ⊕ X')
  /-- Uniform bound on each compare circuit's support size. -/
  compareWidth : ℕ
  compareSupport_card_le : ∀ r, (compareSupport r).card ≤ compareWidth
  /-- `compare r` depends only on the restriction of `(a, b)` to its support. -/
  compare_reads : ∀ r (a a' : X → Bool) (b b' : X' → Bool),
      (∀ x, Sum.inl x ∈ compareSupport r → a x = a' x) →
      (∀ x', Sum.inr x' ∈ compareSupport r → b x' = b' x') →
      compare r a b = compare r a' b'
  /-- `b = E(a)`: every compare circuit accepts. -/
  compare_correct : ∀ a r, compare r a (encode a) = true
  /-- Otherwise: at least a `dist(b, E(a))` fraction of the compare circuits reject. -/
  compare_rejects : ∀ a b, relDist (encode a) b ≤
      ((Finset.univ.filter fun r => compare r a b ≠ true).card : ℝ) / compareCount

/-! ## Lemma 4.3, the construction (Dinur–Reingold pp. 17–18)

The paper builds Lemma 4.3 from Lemma 2.1 (`ECCFamily`) and Lemma 2.3 (a one-shot hitter, a
`HittingSetFamily n n k δ1 β` from `PCP.DinurReingold.NeighborHitter`, rather than Lemma 2.4's
randomness-efficient hitter). The construction: the "outer" encoding
`E1(a) = (a|_{S_1}, …, a|_{S_n})` reads each of `n` `k`-sized coordinate blocks `S_j = Fam.F j`
(the hitting family's tuples); `δ1`-far `a, a'` disagree on `≥ δ1 n` coordinates, so by the hitting property, `≥ (1-β)n` of the
blocks *differ* as `k`-bit symbols. Concatenating each block with the ECC
`e_k : Bool^k → Bool^(len k)` turns "≥ (1-β)n symbol-blocks differ" into
"≥ (1-β)n · k bit-positions differ" (`ECCFamily.min_distance`), giving the required *bit-level*
distance amplification once `δ2 ≤ (1-β)/rateConst`. -/

/-- Counting a predicate over a product `Fin n × Fin m` by summing its per-fiber (fixed first
coordinate) counts — the "Fubini" step used twice below (once for `amplify`, once for
`compare_rejects`), to relate a *bit-level* Hamming distance on `X' = Fin n × Fin m` to *block*
sums. -/
theorem card_filter_prod_eq_sum_fiber {n m : ℕ} (P : Fin n × Fin m → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ j : Fin n, (Finset.univ.filter fun ℓ : Fin m => P (j, ℓ)).card := by
  simp_rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]

set_option maxHeartbeats 4000000 in
/-- **Lemma 4.3, the construction**, given its two ingredients: an `ECCFamily` (Lemma 2.1) and a
Lemma-2.3-shaped `HittingSetFamily n n k δ1 β` with the coverage property (every outer coordinate
`x : Fin n` is read by *some* block — needed to invert the outer encoding coordinatewise;
`neighborHitterFamily_cover` supplies this for the neighbor-list
family). Given the arithmetic relation `δ2 ≤ (1-β)/Ecc.rateConst` (matching the paper's
"concatenate with a code of relative distance `≥ 1/c1`" step, `c1 = (1-β)/δ2` here), produces a
`DistanceAmplifier X (Fin n × Fin (Ecc.len k)) δ1 δ2`.

This is the paper's composition (pp. 17–18); see `exists_distanceAmplifierBound` below for
how the ingredients are supplied. -/
theorem distanceAmplifier_of_ECC_hitter {X : Type} [Fintype X] [DecidableEq X]
    {n k : ℕ} {δ1 δ2 β : ℝ} (hn : Fintype.card X = n) (hk : 0 < k)
    (Ecc : ECCFamily) (Fam : HittingSetFamily n n k δ1 β)
    (hcov : ∀ x : Fin n, ∃ j i, Fam.F j i = x)
    (hβ1 : β < 1) (hδ1 : 0 < δ1) (hδ2 : 0 < δ2)
    (hrate : δ2 ≤ (1 - β) / Ecc.rateConst) :
    Nonempty (DistanceAmplifier X (Fin n × Fin (Ecc.len k)) δ1 δ2) := by
  classical
  set e : X ≃ Fin n := Fintype.equivFinOfCardEq hn with he
  have hratepos : (0 : ℝ) < Ecc.rateConst := by exact_mod_cast Ecc.rateConst_pos
  have hlenpos : 0 < Ecc.len k := Ecc.len_pos hk
  choose covJ covI hcovSpec using fun x : X => hcov (e x)
  set blk : (X → Bool) → Fin n → Fin k → Bool := fun a j i => a (e.symm (Fam.F j i)) with hblk
  set E : (X → Bool) → (Fin n × Fin (Ecc.len k) → Bool) :=
      fun a p => Ecc.encode k (blk a p.1) p.2 with hE
  set D0 : (Fin n × Fin (Ecc.len k) → Bool) → Option (X → Bool) :=
      fun b => some (fun x => ((Ecc.decode k (fun ℓ => b (covJ x, ℓ))).map
        (fun g => g (covI x))).getD false) with hD0
  set Cmp : Fin n → (X → Bool) → (Fin n × Fin (Ecc.len k) → Bool) → Bool :=
      fun j a b => decide (∀ ℓ, Ecc.encode k (blk a j) ℓ = b (j, ℓ)) with hCmp
  set Supp : Fin n → Finset (X ⊕ Fin n × Fin (Ecc.len k)) :=
      fun j => (Finset.univ.image (fun i : Fin k =>
          (Sum.inl (e.symm (Fam.F j i)) : X ⊕ Fin n × Fin (Ecc.len k))))
        ∪ (Finset.univ.image (fun ℓ : Fin (Ecc.len k) =>
              (Sum.inr (j, ℓ) : X ⊕ Fin n × Fin (Ecc.len k)))) with hSupp
  have hDecEnc : ∀ a, D0 (E a) = some a := by
    intro a
    rw [hD0, hE]
    simp only
    congr 1
    funext x
    have hdec : Ecc.decode k (fun ℓ => Ecc.encode k (blk a (covJ x)) ℓ) = some (blk a (covJ x)) :=
      Ecc.decode_encode k (blk a (covJ x))
    simp only [hdec, Option.map_some, Option.getD]
    rw [hblk]
    simp only
    rw [hcovSpec x, Equiv.symm_apply_apply]
  have hAmp : ∀ a1 a2 : X → Bool, δ1 ≤ relDist a1 a2 → δ2 ≤ relDist (E a1) (E a2) := by
    intro a1 a2 hδ
    set D : Finset X := Finset.univ.filter (fun x => a1 x ≠ a2 x) with hDdef
    set T : Finset (Fin n) := D.image e with hTdef
    have hTcard : T.card = D.card := Finset.card_image_of_injective _ e.injective
    -- `n > 0`: if `n = 0` then `relDist a1 a2 = 0`, contradicting `δ1 ≤ relDist a1 a2` and
    -- `0 < δ1`.
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · exfalso
        have : relDist a1 a2 = 0 := by
          unfold relDist
          rw [hn, hn0]
          simp
        rw [this] at hδ
        linarith
      · exact hn0
    have hDcard : (δ1 * n : ℝ) ≤ (D.card : ℝ) := by
      have hrel : δ1 ≤ (hammingDistance a1 a2 : ℝ) / (n : ℝ) := by
        have := hδ; unfold relDist at this; rw [hn] at this; exact this
      rw [le_div_iff₀ (by exact_mod_cast hnpos)] at hrel
      have : hammingDistance a1 a2 = D.card := rfl
      rw [this] at hrel
      linarith
    have hTcard' : (δ1 * n : ℝ) ≤ (T.card : ℝ) := by rw [hTcard]; exact hDcard
    have hhit := Fam.hit T hTcard'
    set GOODJ : Finset (Fin n) := Finset.univ.filter (fun j => ∃ i, Fam.F j i ∈ T) with hGJdef
    have hgoodcard : ((1 - β) * n : ℝ) ≤ (GOODJ.card : ℝ) := hhit
    have hblockdiff : ∀ j ∈ GOODJ, (k : ℝ) ≤
        ((Finset.univ.filter fun ℓ : Fin (Ecc.len k) =>
          Ecc.encode k (blk a1 j) ℓ ≠ Ecc.encode k (blk a2 j) ℓ).card : ℝ) := by
      intro j hj
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
      have hxD : e.symm (Fam.F j i) ∈ D := by
        rw [hTdef, Finset.mem_image] at hi
        obtain ⟨x, hx, hxeq⟩ := hi
        rw [← hxeq, Equiv.symm_apply_apply]
        exact hx
      have hne : blk a1 j ≠ blk a2 j := by
        intro hcon
        have hcc := congrFun hcon i
        simp only [hblk] at hcc
        exact (Finset.mem_filter.mp hxD).2 hcc
      exact_mod_cast Ecc.min_distance k (blk a1 j) (blk a2 j) hne
    have hcard_eq := card_filter_prod_eq_sum_fiber
      (n := n) (m := Ecc.len k)
      (fun p => Ecc.encode k (blk a1 p.1) p.2 ≠ Ecc.encode k (blk a2 p.1) p.2)
    have hsum_ge : (k : ℝ) * GOODJ.card ≤
        ∑ j : Fin n, ((Finset.univ.filter fun ℓ : Fin (Ecc.len k) =>
          Ecc.encode k (blk a1 j) ℓ ≠ Ecc.encode k (blk a2 j) ℓ).card : ℝ) := by
      have hstep : ∑ j ∈ GOODJ, (k : ℝ) ≤ ∑ j : Fin n, ((Finset.univ.filter fun ℓ =>
          Ecc.encode k (blk a1 j) ℓ ≠ Ecc.encode k (blk a2 j) ℓ).card : ℝ) := by
        calc ∑ j ∈ GOODJ, (k : ℝ)
            ≤ ∑ j ∈ GOODJ, ((Finset.univ.filter fun ℓ =>
                Ecc.encode k (blk a1 j) ℓ ≠ Ecc.encode k (blk a2 j) ℓ).card : ℝ) :=
              Finset.sum_le_sum hblockdiff
          _ ≤ ∑ j : Fin n, ((Finset.univ.filter fun ℓ =>
                Ecc.encode k (blk a1 j) ℓ ≠ Ecc.encode k (blk a2 j) ℓ).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun j _ _ => by positivity)
      calc (k : ℝ) * GOODJ.card = ∑ _j ∈ GOODJ, (k : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := hstep
    have htotal : (k : ℝ) * GOODJ.card ≤
        ((Finset.univ.filter fun p : Fin n × Fin (Ecc.len k) =>
          Ecc.encode k (blk a1 p.1) p.2 ≠ Ecc.encode k (blk a2 p.1) p.2).card : ℝ) := by
      rw [hcard_eq]; push_cast; exact hsum_ge
    have hkβn : (k : ℝ) * ((1 - β) * n) ≤
        ((Finset.univ.filter fun p : Fin n × Fin (Ecc.len k) =>
          Ecc.encode k (blk a1 p.1) p.2 ≠ Ecc.encode k (blk a2 p.1) p.2).card : ℝ) := by
      have hknn : (0:ℝ) ≤ (k:ℝ) := by positivity
      calc (k:ℝ) * ((1-β)*n) ≤ (k:ℝ) * GOODJ.card :=
            mul_le_mul_of_nonneg_left hgoodcard hknn
        _ ≤ _ := htotal
    have hcardX' : (Fintype.card (Fin n × Fin (Ecc.len k)) : ℝ) = (n : ℝ) * (Ecc.len k : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
    simp only [hE]
    unfold relDist hammingDistance
    rw [hcardX']
    have hlenR : (0:ℝ) < (Ecc.len k : ℝ) := by exact_mod_cast hlenpos
    have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
    rw [le_div_iff₀ (by positivity)]
    have hlerate : (Ecc.len k : ℝ) ≤ Ecc.rateConst * k := by exact_mod_cast Ecc.len_le k
    have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
    have h1mβ : (0:ℝ) ≤ 1 - β := by linarith
    have key : δ2 * ((n:ℝ) * (Ecc.len k:ℝ)) ≤ (k:ℝ) * ((1-β) * n) := by
      have hδ2rate : δ2 * Ecc.rateConst ≤ 1 - β := by
        rw [le_div_iff₀ hratepos] at hrate; linarith
      have hstep1 : δ2 * (Ecc.len k : ℝ) ≤ δ2 * (Ecc.rateConst * k) :=
        mul_le_mul_of_nonneg_left hlerate hδ2.le
      have hstep2 : δ2 * Ecc.rateConst * (k : ℝ) ≤ (1 - β) * k :=
        mul_le_mul_of_nonneg_right hδ2rate hkR.le
      calc δ2 * ((n:ℝ) * (Ecc.len k:ℝ)) = (n:ℝ) * (δ2 * (Ecc.len k:ℝ)) := by ring
        _ ≤ (n:ℝ) * (δ2 * (Ecc.rateConst * k)) := mul_le_mul_of_nonneg_left hstep1 hnR.le
        _ = (n:ℝ) * (δ2 * Ecc.rateConst * (k:ℝ)) := by ring
        _ ≤ (n:ℝ) * ((1 - β) * k) := mul_le_mul_of_nonneg_left hstep2 hnR.le
        _ = (k:ℝ) * ((1-β) * n) := by ring
    calc δ2 * ((n:ℝ) * (Ecc.len k:ℝ)) ≤ (k:ℝ) * ((1-β)*n) := key
      _ ≤ _ := hkβn
  have hSuppCard : ∀ j, (Supp j).card ≤ k + Ecc.len k := by
    intro j
    rw [hSupp]
    calc (_ : Finset (X ⊕ Fin n × Fin (Ecc.len k))).card
        ≤ (Finset.univ.image (fun i : Fin k =>
            (Sum.inl (e.symm (Fam.F j i)) : X ⊕ Fin n × Fin (Ecc.len k)))).card
          + (Finset.univ.image (fun ℓ : Fin (Ecc.len k) =>
            (Sum.inr (j, ℓ) : X ⊕ Fin n × Fin (Ecc.len k)))).card :=
          Finset.card_union_le _ _
      _ ≤ k + Ecc.len k := by
          gcongr <;> [exact (Finset.card_image_le).trans (by simp);
            exact (Finset.card_image_le).trans (by simp)]
  have hReads : ∀ j (a a' : X → Bool) (b b' : Fin n × Fin (Ecc.len k) → Bool),
      (∀ x, Sum.inl x ∈ Supp j → a x = a' x) →
      (∀ x', Sum.inr x' ∈ Supp j → b x' = b' x') →
      Cmp j a b = Cmp j a' b' := by
    intro j a a' b b' ha hb
    have hblkeq : blk a j = blk a' j := by
      funext i
      apply ha
      rw [hSupp]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hbeq : ∀ ℓ, b (j, ℓ) = b' (j, ℓ) := by
      intro ℓ
      apply hb
      rw [hSupp]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ))
    rw [hCmp]
    simp only [decide_eq_decide]
    constructor <;> intro h ℓ
    · rw [← hblkeq, ← hbeq]; exact h ℓ
    · rw [hblkeq, hbeq]; exact h ℓ
  have hCorrect : ∀ a j, Cmp j a (E a) = true := by
    intro a j
    simp [hCmp, hE]
  have hRejects : ∀ a b, relDist (E a) b ≤
      ((Finset.univ.filter fun j : Fin n => Cmp j a b ≠ true).card : ℝ) / n := by
    intro a b
    set BAD : Finset (Fin n) := Finset.univ.filter
      (fun j => ¬ ∀ ℓ, Ecc.encode k (blk a j) ℓ = b (j, ℓ)) with hBADdef
    have hnR : (0:ℝ) < (n:ℝ) ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · right; exact h
      · left; exact_mod_cast h
    have hcard_eq := card_filter_prod_eq_sum_fiber
      (n := n) (m := Ecc.len k) (fun p => Ecc.encode k (blk a p.1) p.2 ≠ b p)
    have hfiber_le : ∀ j : Fin n, ((Finset.univ.filter fun ℓ : Fin (Ecc.len k) =>
        Ecc.encode k (blk a j) ℓ ≠ b (j, ℓ)).card : ℝ) ≤
        if j ∈ BAD then (Ecc.len k : ℝ) else 0 := by
      intro j
      by_cases hj : j ∈ BAD
      · simp only [hj, ite_true]
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      · simp only [hj, ite_false]
        have : (Finset.univ.filter fun ℓ : Fin (Ecc.len k) =>
            Ecc.encode k (blk a j) ℓ ≠ b (j, ℓ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ℓ _
          simp only [hBADdef, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          simp [hj ℓ]
        rw [this]; simp
    have htotal_le : ((Finset.univ.filter fun p : Fin n × Fin (Ecc.len k) =>
        Ecc.encode k (blk a p.1) p.2 ≠ b p).card : ℝ) ≤ (BAD.card : ℝ) * (Ecc.len k : ℝ) := by
      rw [hcard_eq]
      push_cast
      calc ∑ j : Fin n, ((Finset.univ.filter fun ℓ : Fin (Ecc.len k) =>
            Ecc.encode k (blk a j) ℓ ≠ b (j, ℓ)).card : ℝ)
          ≤ ∑ j : Fin n, (if j ∈ BAD then (Ecc.len k : ℝ) else 0) :=
            Finset.sum_le_sum (fun j _ => hfiber_le j)
        _ = (BAD.card : ℝ) * (Ecc.len k : ℝ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcardX' : (Fintype.card (Fin n × Fin (Ecc.len k)) : ℝ) = (n : ℝ) * (Ecc.len k : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
    have hfilter_eq : (Finset.univ.filter fun j : Fin n => Cmp j a b ≠ true) = BAD := by
      rw [hCmp]
      ext j
      simp only [hBADdef, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        decide_eq_true_eq]
    rw [hfilter_eq]
    simp only [hE]
    unfold relDist hammingDistance
    rw [hcardX']
    rcases hnR with hnpos | hn0
    · rw [div_le_div_iff₀ (by positivity) hnpos]
      calc ((Finset.univ.filter fun p : Fin n × Fin (Ecc.len k) =>
            Ecc.encode k (blk a p.1) p.2 ≠ b p).card : ℝ) * n
          ≤ ((BAD.card:ℝ) * (Ecc.len k:ℝ)) * n := by
            apply mul_le_mul_of_nonneg_right htotal_le hnpos.le
        _ = (BAD.card : ℝ) * (n * Ecc.len k) := by ring
    · -- `n = 0`: `X` is empty, both sides are `0`.
      have : Fintype.card X = 0 := by rw [hn, hn0]
      have : IsEmpty X := Fintype.card_eq_zero_iff.mp this
      simp [hn0]
  exact ⟨{
    encode := E
    decode := D0
    decode_encode := hDecEnc
    amplify := hAmp
    compareCount := n
    compare := Cmp
    compareSupport := Supp
    compareWidth := k + Ecc.len k
    compareSupport_card_le := hSuppCard
    compare_reads := hReads
    compare_correct := hCorrect
    compare_rejects := hRejects
  }⟩

/-- **Lemma 4.3**, existence: there is a constant `δ̄ > 0` such that for every finite `X` and all
`0 < δ1 < δ2 < δ̄` some `DistanceAmplifier X X' δ1 δ2` exists. Composes
`distanceAmplifier_of_ECC_hitter` with `exists_ECCFamily` (Lemma 2.1) and
`exists_neighborHitterFamily_target` (Lemma 2.3 for a tunable target), choosing
`δ̄ = 1/rateConst` and `β = 1 - δ2·rateConst`. -/
theorem exists_distanceAmplifierBound :
    ∃ δbar : ℝ, 0 < δbar ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (δ1 δ2 : ℝ),
      0 < δ1 → δ1 < δ2 → δ2 < δbar →
        ∃ (X' : Type) (_ : Fintype X') (_ : DecidableEq X'),
          Nonempty (DistanceAmplifier X X' δ1 δ2) := by
  classical
  obtain ⟨Ecc⟩ := exists_ECCFamily
  have hratepos : (0:ℝ) < Ecc.rateConst := by exact_mod_cast Ecc.rateConst_pos
  refine ⟨1 / Ecc.rateConst, div_pos one_pos hratepos, ?_⟩
  intro X _ _ δ1 δ2 hδ1 hδ12 hδ2
  set n := Fintype.card X with hndef
  set β : ℝ := 1 - δ2 * Ecc.rateConst with hβdef
  have hδ2rate : δ2 * Ecc.rateConst < 1 := by
    rw [lt_div_iff₀ hratepos] at hδ2; linarith
  have hδ2pos : 0 < δ2 := lt_trans hδ1 hδ12
  have hβ1 : β < 1 := by
    have : 0 < δ2 * Ecc.rateConst := mul_pos hδ2pos hratepos
    rw [hβdef]; linarith
  have hβpos : 0 < β := by rw [hβdef]; linarith
  obtain ⟨k, hk, Fam, hcov⟩ := exists_neighborHitterFamily_target n δ1 β hδ1 hβpos hβ1
  have hrate : δ2 ≤ (1 - β) / Ecc.rateConst := by
    rw [hβdef]
    have : (1 - (1 - δ2 * Ecc.rateConst)) = δ2 * Ecc.rateConst := by ring
    rw [this, mul_div_assoc, div_self (ne_of_gt hratepos), mul_one]
  obtain ⟨Da⟩ := distanceAmplifier_of_ECC_hitter (X := X) hndef hk Ecc Fam hcov hβ1 hδ1 hδ2pos hrate
  exact ⟨Fin n × Fin (Ecc.len k), inferInstance, inferInstance, ⟨Da⟩⟩

/-! ## Lemma 4.1 (the transformation, given a `DistanceAmplifier`)

We embed the coordinates read by `A` (over `X' ⊕ Y`) and by the `compare` circuits (over `X ⊕ X'`)
into the composed tester's variable space `X ⊕ (X' ⊕ Y)`. -/

/-- Embed a coordinate read by a `compare` circuit into `X ⊕ (X' ⊕ Y)`. -/
def compareEmbed : (X ⊕ X') → (X ⊕ (X' ⊕ Y)) :=
  Sum.map id Sum.inl

variable {φ : (X → Bool) → Prop} {R q : ℕ} {δ ε δ' : ℝ}

/-- The output circuits of the distance-reduced tester: the AND of the original tester's circuit
`A.ψ p.1` (run on the encoded/auxiliary variables `X' ⊕ Y`) with the aggregated (via Corollary
2.5) `compare` test `p.2`, verifying that the `X'`-part of the assignment is close to `encode a`. -/
def distanceReducePsi (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε)
    (p : Fin R × Fin M1) (a : X → Bool) (yy : X' ⊕ Y → Bool) : Bool :=
  A.ψ p.1 (fun x' => yy (Sum.inl x')) (fun y => yy (Sum.inr y)) &&
    aggregateCircuits (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam p.2
      (a, fun x' => yy (Sum.inl x'))

/-- The support of the distance-reduced tester's output circuit `p`: `A.support p.1`'s coordinates
(embedded into the auxiliary `X' ⊕ Y` slot) together with the `k` `compare`-circuit supports
indexed by `Fam.F p.2` (embedded via `compareEmbed`). -/
def distanceReduceSupport (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε)
    (p : Fin R × Fin M1) : Finset (X ⊕ (X' ⊕ Y)) :=
  (A.support p.1).image Sum.inr ∪
    Finset.univ.biUnion fun r : Fin k => (Da.compareSupport (Fam.F p.2 r)).image compareEmbed

theorem distanceReduceSupport_card_le (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε) (p : Fin R × Fin M1) :
    (distanceReduceSupport Da A Fam p).card ≤ q + k * Da.compareWidth := by
  have h1 : ((A.support p.1).image (Sum.inr : (X' ⊕ Y) → X ⊕ (X' ⊕ Y))).card ≤ q :=
    (Finset.card_image_le).trans (A.support_card_le p.1)
  have h2 : (Finset.univ.biUnion fun r : Fin k =>
      (Da.compareSupport (Fam.F p.2 r)).image (compareEmbed (X := X) (X' := X') (Y := Y))).card
      ≤ k * Da.compareWidth := by
    calc (Finset.univ.biUnion fun r : Fin k =>
          (Da.compareSupport (Fam.F p.2 r)).image compareEmbed).card
        ≤ ∑ r : Fin k, ((Da.compareSupport (Fam.F p.2 r)).image compareEmbed).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k, Da.compareWidth := by
          apply Finset.sum_le_sum
          intro r _
          exact (Finset.card_image_le).trans (Da.compareSupport_card_le _)
      _ = k * Da.compareWidth := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc (distanceReduceSupport Da A Fam p).card
      ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ q + k * Da.compareWidth := add_le_add h1 h2

theorem distanceReducePsi_reads_support (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε) (p : Fin R × Fin M1)
    (a a' : X → Bool) (yy yy' : X' ⊕ Y → Bool)
    (ha : ∀ x, Sum.inl x ∈ distanceReduceSupport Da A Fam p → a x = a' x)
    (hyy : ∀ z, Sum.inr z ∈ distanceReduceSupport Da A Fam p → yy z = yy' z) :
    distanceReducePsi Da A Fam p a yy = distanceReducePsi Da A Fam p a' yy' := by
  have hA : A.ψ p.1 (fun x' => yy (Sum.inl x')) (fun y => yy (Sum.inr y))
      = A.ψ p.1 (fun x' => yy' (Sum.inl x')) (fun y => yy' (Sum.inr y)) := by
    apply A.reads_support p.1
    · intro x' hx'
      apply hyy (Sum.inl x')
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx')
    · intro y hy
      apply hyy (Sum.inr y)
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
  have hC : aggregateCircuits (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam
        p.2 (a, fun x' => yy (Sum.inl x'))
      = aggregateCircuits (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam
        p.2 (a', fun x' => yy' (Sum.inl x')) := by
    have hEq : ∀ r : Fin k, Da.compare (Fam.F p.2 r) a (fun x' => yy (Sum.inl x'))
        = Da.compare (Fam.F p.2 r) a' (fun x' => yy' (Sum.inl x')) := by
      intro r
      apply Da.compare_reads (Fam.F p.2 r)
      · intro x hx
        apply ha
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem _ hx⟩)
      · intro x' hx'
        apply hyy (Sum.inl x')
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem _ hx'⟩)
    simp only [aggregateCircuits_apply, decide_eq_decide]
    exact forall_congr' fun r => by rw [hEq r]
  simp only [distanceReducePsi, hA, hC]

theorem distanceReducePsi_completeness (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε)
    (a : X → Bool) (ha : φ a) :
    ∃ yy : X' ⊕ Y → Bool, ∀ p : Fin R × Fin M1, distanceReducePsi Da A Fam p a yy = true := by
  have hφ' : (fun b => ∃ a, φ a ∧ b = Da.encode a) (Da.encode a) := ⟨a, ha, rfl⟩
  obtain ⟨y, hy⟩ := A.completeness (Da.encode a) hφ'
  refine ⟨Sum.elim (Da.encode a) y, fun p => ?_⟩
  have hA : A.ψ p.1 (fun x' => Sum.elim (Da.encode a) y (Sum.inl x'))
      (fun yv => Sum.elim (Da.encode a) y (Sum.inr yv)) = true := by
    simpa using hy p.1
  have hC : aggregateCircuits (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam
      p.2 (a, fun x' => Sum.elim (Da.encode a) y (Sum.inl x')) = true := by
    apply aggregateCircuits_true_of_forall
    intro n
    simpa using Da.compare_correct a n
  simp only [distanceReducePsi, hA, hC, Bool.and_self]

/-- Case A of Lemma 4.1's soundness argument: if the `X'`-assignment `b` is `δ`-far (in the
`relDist` sense) from `Da.encode a`, the `compare`-aggregation already bounds the acceptance
fraction. -/
theorem distanceReducePsi_soundness_caseA (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε)
    (a : X → Bool) (b : X' → Bool) (y : Y → Bool)
    (hcase : δ ≤ relDist (Da.encode a) b) :
    ((Finset.univ.filter fun p : Fin R × Fin M1 =>
        distanceReducePsi Da A Fam p a (Sum.elim b y) = true).card : ℝ) ≤ ε * (R * M1) := by
  have hcc : (0 : ℝ) ≤ (Da.compareCount : ℝ) := Nat.cast_nonneg _
  have hrejcompare : (δ * Da.compareCount : ℝ) ≤
      ((Finset.univ.filter fun r => Da.compare r a b ≠ true).card : ℝ) := by
    have hcr := Da.compare_rejects a b
    rcases eq_or_ne (Da.compareCount : ℝ) 0 with h0 | h0
    · rw [h0, mul_zero]
      positivity
    · calc (δ * Da.compareCount : ℝ) ≤ relDist (Da.encode a) b * Da.compareCount :=
            mul_le_mul_of_nonneg_right hcase hcc
        _ ≤ (((Finset.univ.filter fun r => Da.compare r a b ≠ true).card : ℝ)
              / Da.compareCount) * Da.compareCount :=
            mul_le_mul_of_nonneg_right hcr hcc
        _ = ((Finset.univ.filter fun r => Da.compare r a b ≠ true).card : ℝ) := by
            exact div_mul_cancel₀ _ h0
  have htot : (Finset.univ.filter fun r : Fin Da.compareCount => Da.compare r a b = true).card +
      (Finset.univ.filter fun r : Fin Da.compareCount => Da.compare r a b ≠ true).card
      = Da.compareCount := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have htot' : ((Finset.univ.filter fun r : Fin Da.compareCount =>
        Da.compare r a b = true).card : ℝ) +
      ((Finset.univ.filter fun r : Fin Da.compareCount =>
        Da.compare r a b ≠ true).card : ℝ) = (Da.compareCount : ℝ) := by exact_mod_cast htot
  have hacc : ((Finset.univ.filter fun r : Fin Da.compareCount =>
        Da.compare r a b = true).card : ℝ) ≤ (1 - δ) * Da.compareCount := by linarith
  have hnew := card_accept_aggregateCircuits_le
      (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam (a, b) hacc
  have hsub : (Finset.univ.filter fun p : Fin R × Fin M1 =>
      distanceReducePsi Da A Fam p a (Sum.elim b y) = true) ⊆
      (Finset.univ : Finset (Fin R)) ×ˢ (Finset.univ.filter fun j : Fin M1 =>
        aggregateCircuits (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam j
          (a, b) = true) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, distanceReducePsi,
      Bool.and_eq_true] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
    exact hp.2
  calc ((Finset.univ.filter fun p : Fin R × Fin M1 =>
        distanceReducePsi Da A Fam p a (Sum.elim b y) = true).card : ℝ)
      ≤ (((Finset.univ : Finset (Fin R)) ×ˢ (Finset.univ.filter fun j : Fin M1 =>
          aggregateCircuits (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam j
            (a, b) = true)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (R : ℝ) * ((Finset.univ.filter fun j : Fin M1 =>
          aggregateCircuits (fun r (z : (X → Bool) × (X' → Bool)) => Da.compare r z.1 z.2) Fam j
            (a, b) = true).card : ℝ) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
    _ ≤ (R : ℝ) * (ε * M1) := by
        apply mul_le_mul_of_nonneg_left hnew (Nat.cast_nonneg _)
    _ = ε * (R * M1) := by ring

/-- Case B of Lemma 4.1's soundness argument: if `b` is close to `Da.encode a` (`relDist < δ`),
distance amplification (`Da.amplify`) plus the triangle inequality (`relDist_triangle`) shows `b`
is itself `δ`-far from every satisfying assignment of the encoded predicate, so `A`'s own soundness
directly bounds the acceptance fraction. -/
theorem distanceReducePsi_soundness_caseB (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε)
    (a : X → Bool) (hfar : IsFarFromSat φ a δ') (b : X' → Bool) (y : Y → Bool)
    (hcase : relDist (Da.encode a) b < δ) :
    ((Finset.univ.filter fun p : Fin R × Fin M1 =>
        distanceReducePsi Da A Fam p a (Sum.elim b y) = true).card : ℝ) ≤ ε * (R * M1) := by
  have hfarb : IsFarFromSat (fun b'' => ∃ a'', φ a'' ∧ b'' = Da.encode a'') b δ := by
    rintro b'' ⟨a'', ha'', rfl⟩
    have h1 : δ' ≤ relDist a a'' := hfar a'' ha''
    have h2 : 2 * δ ≤ relDist (Da.encode a) (Da.encode a'') := Da.amplify a a'' h1
    have h3 := relDist_triangle (Da.encode a) b (Da.encode a'')
    linarith
  have hA' := A.soundness b hfarb y
  have hsub : (Finset.univ.filter fun p : Fin R × Fin M1 =>
      distanceReducePsi Da A Fam p a (Sum.elim b y) = true) ⊆
      (Finset.univ.filter fun i : Fin R => A.ψ i b y = true) ×ˢ (Finset.univ : Finset (Fin M1)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, distanceReducePsi,
      Bool.and_eq_true] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
    simpa using hp.1
  calc ((Finset.univ.filter fun p : Fin R × Fin M1 =>
        distanceReducePsi Da A Fam p a (Sum.elim b y) = true).card : ℝ)
      ≤ (((Finset.univ.filter fun i : Fin R => A.ψ i b y = true) ×ˢ
          (Finset.univ : Finset (Fin M1))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ((Finset.univ.filter fun i : Fin R => A.ψ i b y = true).card : ℝ) * (M1 : ℝ) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
    _ ≤ (ε * R) * (M1 : ℝ) := by
        apply mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg _)
    _ = ε * (R * M1) := by ring

/-- **Lemma 4.1** (Distance Reduction).

Given an assignment tester `A` applicable to the encoded predicate `fun b => ∃ a, φ a ∧ b =
Da.encode a` (over `X'`), a `DistanceAmplifier` `Da` witnessing Lemma 4.3 for `(δ', 2δ)`, and a
hitting-set family (Lemma 2.4) for parameters `μ = δ`, `β = ε`, produce a new assignment tester for
`φ` itself (over `X`), with distance parameter `δ'` in place of `δ`, the same error `ε`,
`R * M1` circuits, and query complexity `q + k * Da.compareWidth`. -/
theorem exists_distanceReduction (Da : DistanceAmplifier X X' δ' (2 * δ))
    (A : AssignmentTester X' Y (fun b => ∃ a, φ a ∧ b = Da.encode a) R q δ ε)
    {M1 k : ℕ} (Fam : HittingSetFamily Da.compareCount M1 k δ ε) :
    Nonempty (AssignmentTester X (X' ⊕ Y) φ (R * M1) (q + k * Da.compareWidth) δ' ε) := by
  refine ⟨ofIndexEquiv finProdFinEquiv (distanceReducePsi Da A Fam)
    (distanceReduceSupport Da A Fam) (distanceReduceSupport_card_le Da A Fam)
    (distanceReducePsi_reads_support Da A Fam) (distanceReducePsi_completeness Da A Fam) ?_⟩
  intro a hfar yy
  have hyy : yy = Sum.elim (fun x' => yy (Sum.inl x')) (fun y => yy (Sum.inr y)) := by
    funext z; cases z <;> rfl
  rw [hyy]
  have hcard : (Fintype.card (Fin R × Fin M1) : ℝ) = (R : ℝ) * (M1 : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  rw [hcard]
  by_cases hcase : δ ≤ relDist (Da.encode a) (fun x' => yy (Sum.inl x'))
  · exact distanceReducePsi_soundness_caseA Da A Fam a (fun x' => yy (Sum.inl x'))
      (fun y => yy (Sum.inr y)) hcase
  · push Not at hcase
    exact distanceReducePsi_soundness_caseB Da A Fam a hfar (fun x' => yy (Sum.inl x'))
      (fun y => yy (Sum.inr y)) hcase

end

end
end PCP.DinurReingold
