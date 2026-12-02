import UniqueGames.KhotMoshkovitz.Extractor.Obstruction

/-!
# Lemma 8.1: the finite probabilistic step of the obstruction

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, Section 8.1, Lemma 8.1, and
`UniqueGames/KhotMoshkovitz/ERRATA.md` E238 (step 2). The deterministic core is in
`UniqueGames.KhotMoshkovitz.Extractor.Obstruction`.

The labelled constraint family is `Φ : Fin M → Finset V`, with every `Φ j` a `k`-subset of the
variable set `V` (`|V| = N`); the left side of the extractor graph is the set of `n`-subsets of
`V`, and `S` is adjacent to the constraints `j` with `Φ j ⊆ S`.

Proved here, for every `k ≤ n ≤ N`, by exact double counting:

* `degSum_eq`: for every family `Φ`, the degree sum is `M * choose (N - k) (n - k)`, i.e. the
  average left degree is `d = M * choose n k / choose N k` (`avgDegree_eq`);
* `zeroTotal_eq`: summed over all `choose N k ^ M` families, the number of isolated left vertices
  is `choose N n * (choose N k - choose n k) ^ M`;
* `card_bad_le`: at most a `4 * exp (-d)` fraction of the families have more than a quarter of the
  left vertices isolated;
* `card_not_extractor_ge`: for every other family the graph is not a `(δ, ε)`-extractor
  as soon as `D ≥ 4 d`, `δ * 2 * (M + 1) ^ D ≤ 1` and `ε < 2 * (1 - D / M)`.

What is not proved: the asymptotic substitution (`n ~ c N / log N`, `M = T N`, `d → ∞`,
`D log M = o(n)`) that makes the hypotheses meet the paper's `δ`; that is the parameter
arithmetic of step 3 of `UniqueGames/KhotMoshkovitz/ERRATA.md` E238.
-/

namespace UniqueGames.KhotMoshkovitz

namespace ExtractorObstruction

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The left side of Lemma 8.1's graph: the `n`-subsets of the variable set. -/
abbrev LeftSide (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) : Type _ :=
  ↥(powersetCard n (univ : Finset V))

/-- The neighbourhood of the `n`-set `S` in the constraint family `Φ`: the constraints inside
`S`. -/
def instNbhd {M : ℕ} (n : ℕ) (Φ : Fin M → Finset V) (S : LeftSide V n) : Finset (Fin M) :=
  univ.filter fun j => Φ j ⊆ S.1

/-- All families of `M` labelled `k`-subsets of `V`. -/
def instances (V : Type*) [Fintype V] [DecidableEq V] (k M : ℕ) : Finset (Fin M → Finset V) :=
  Fintype.piFinset fun _ => powersetCard k (univ : Finset V)

theorem card_instances (k M : ℕ) :
    (instances V k M).card = (Fintype.card V).choose k ^ M := by
  simp [instances, Fintype.card_piFinset, card_powersetCard]

theorem card_leftSide (n : ℕ) : Fintype.card (LeftSide V n) = (Fintype.card V).choose n := by
  simp [LeftSide]

/-- The degree sum is the same for every family. -/
theorem degSum_eq {M k n : ℕ} (hkn : k ≤ n) (Φ : Fin M → Finset V)
    (hΦ : Φ ∈ instances V k M) :
    ∑ S : LeftSide V n, (instNbhd n Φ S).card = M * (Fintype.card V - k).choose (n - k) := by
  have hΦ' : ∀ j, (Φ j).card = k := fun j => by
    have := (Fintype.mem_piFinset.1 hΦ) j
    exact (mem_powersetCard.1 this).2
  have h1 : ∀ S : LeftSide V n, (instNbhd n Φ S).card = ∑ j : Fin M, if Φ j ⊆ S.1 then 1 else 0 := by
    intro S
    rw [instNbhd, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j : Fin M, ∑ S : LeftSide V n, (if Φ j ⊆ S.1 then 1 else 0) =
      (Fintype.card V - k).choose (n - k) := by
    intro j
    rw [Finset.sum_coe_sort (powersetCard n (univ : Finset V)) (fun S => if Φ j ⊆ S then 1 else 0)]
    rw [← Finset.card_filter]
    have := card_filter_powersetCard_subset (Φ j) (univ : Finset V) n (subset_univ _)
      (by rw [hΦ' j]; exact hkn)
    rw [this, hΦ' j, card_univ]
  rw [Finset.sum_congr rfl (fun j _ => h2 j)]
  simp

/-- The average degree has two equivalent expressions. -/
theorem avgDegree_eq {k n N M : ℕ} (hkn : k ≤ n) (hnN : n ≤ N) (hk : 0 < N.choose k) :
    (M : ℝ) * (N - k).choose (n - k) / N.choose n = (M : ℝ) * n.choose k / N.choose k := by
  have hn : 0 < N.choose n := Nat.choose_pos hnN
  have h := Nat.choose_mul (n := N) (k := n) (s := k) hkn
  have h' : (N.choose n : ℝ) * n.choose k = N.choose k * (N - k).choose (n - k) := by
    exact_mod_cast h
  have hn' : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_eq_div_iff hn' hk']
  calc (M : ℝ) * (N - k).choose (n - k) * N.choose k
      = M * (N.choose k * (N - k).choose (n - k)) := by ring
    _ = M * (N.choose n * n.choose k) := by rw [h']
    _ = _ := by ring

/-- Total number of isolated left vertices over all families. -/
theorem zeroTotal_eq (k M n : ℕ) :
    ∑ Φ ∈ instances V k M, (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card =
      (Fintype.card V).choose n *
        ((Fintype.card V).choose k - n.choose k) ^ M := by
  have h1 : ∀ Φ : Fin M → Finset V,
      (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card =
        ∑ S : LeftSide V n, if (instNbhd n Φ S).card = 0 then 1 else 0 := by
    intro Φ; rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ S : LeftSide V n,
      ∑ Φ ∈ instances V k M, (if (instNbhd n Φ S).card = 0 then 1 else 0) =
        ((Fintype.card V).choose k - n.choose k) ^ M := by
    intro S
    rw [← Finset.card_filter]
    have hfilt : (instances V k M).filter (fun Φ => (instNbhd n Φ S).card = 0) =
        Fintype.piFinset fun _ : Fin M =>
          (powersetCard k (univ : Finset V)).filter fun C => ¬ C ⊆ S.1 := by
      ext Φ
      simp only [instances, mem_filter, Fintype.mem_piFinset, instNbhd, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, mem_univ, forall_true_left]
      constructor
      · rintro ⟨h, h0⟩ j
        exact ⟨h j, h0 (x := j)⟩
      · intro h
        exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    rw [hfilt, Fintype.card_piFinset]
    simp only [prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have hS : (powersetCard k (univ : Finset V)).filter (· ⊆ S.1) = powersetCard k S.1 := by
      ext C
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [hS, card_powersetCard, card_powersetCard, card_univ]
    have := (mem_powersetCard.1 S.2).2
    rw [this]
  rw [Finset.sum_congr rfl (fun S _ => h2 S)]
  simp

/-! ### Markov and the exponential bound -/

/-- Families with more than a quarter of the left vertices isolated. -/
def badInstances (V : Type*) [Fintype V] [DecidableEq V] (k M n : ℕ) :
    Finset (Fin M → Finset V) :=
  (instances V k M).filter fun Φ =>
    Fintype.card (LeftSide V n) <
      4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card

/-- Markov: at most `4 * (choose N k - choose n k) ^ M` bad families. -/
theorem card_bad_le_nat {k M n : ℕ} (hnN : n ≤ Fintype.card V) :
    (badInstances V k M n).card ≤
      4 * ((Fintype.card V).choose k - n.choose k) ^ M := by
  have hpos : 0 < (Fintype.card V).choose n := Nat.choose_pos hnN
  have h1 : (badInstances V k M n).card * Fintype.card (LeftSide V n) ≤
      ∑ Φ ∈ badInstances V k M n,
        4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card := by
    have := Finset.card_nsmul_le_sum (badInstances V k M n)
      (fun Φ => 4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card)
      (Fintype.card (LeftSide V n)) (fun Φ hΦ => (Finset.mem_filter.1 hΦ).2.le)
    simpa [smul_eq_mul] using this
  have h2 : ∑ Φ ∈ badInstances V k M n,
        4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card ≤
      ∑ Φ ∈ instances V k M,
        4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2' : ∑ Φ ∈ instances V k M,
        4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card =
      4 * ((Fintype.card V).choose n * ((Fintype.card V).choose k - n.choose k) ^ M) := by
    rw [← Finset.mul_sum, zeroTotal_eq]
  rw [card_leftSide] at h1
  have h3 : (badInstances V k M n).card * (Fintype.card V).choose n ≤
      ((Fintype.card V).choose n) * (4 * ((Fintype.card V).choose k - n.choose k) ^ M) := by
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h2'
      _ = _ := by ring
  rw [mul_comm ((Fintype.card V).choose n)] at h3
  exact Nat.le_of_mul_le_mul_right h3 hpos

/-- `(K - c) ^ M ≤ K ^ M * exp (-(M * c / K))`. -/
theorem pow_sub_le_exp {K c : ℕ} (M : ℕ) (hK : 0 < K) (hc : c ≤ K) :
    (((K - c : ℕ) : ℝ)) ^ M ≤ (K : ℝ) ^ M * Real.exp (-((M : ℝ) * c / K)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (((K - c : ℕ) : ℝ)) = K * (1 - (c : ℝ) / K) := by
    rw [Nat.cast_sub hc]; field_simp
  have h2 : 1 - (c : ℝ) / K ≤ Real.exp (-((c : ℝ) / K)) := by
    have := Real.add_one_le_exp (-((c : ℝ) / K))
    linarith
  have h3 : 0 ≤ 1 - (c : ℝ) / K := by
    rw [sub_nonneg, div_le_one hKr]; exact_mod_cast hc
  rw [h1, mul_pow]
  have : (1 - (c : ℝ) / K) ^ M ≤ Real.exp (-((M : ℝ) * c / K)) := by
    calc (1 - (c : ℝ) / K) ^ M ≤ (Real.exp (-((c : ℝ) / K))) ^ M :=
          pow_le_pow_left₀ h3 h2 M
      _ = Real.exp (-((M : ℝ) * c / K)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- At most a `4 * exp (-d)` fraction of the families are bad, `d = M * choose n k / choose N k`. -/
theorem card_bad_le {k M n : ℕ} (hkn : k ≤ n) (hnN : n ≤ Fintype.card V) :
    ((badInstances V k M n).card : ℝ) ≤
      4 * Real.exp (-((M : ℝ) * n.choose k / (Fintype.card V).choose k)) *
        ((Fintype.card V).choose k : ℝ) ^ M := by
  have hK : 0 < (Fintype.card V).choose k := Nat.choose_pos (hkn.trans hnN)
  have hc : n.choose k ≤ (Fintype.card V).choose k := Nat.choose_le_choose k hnN
  have h1 := card_bad_le_nat (V := V) (k := k) (M := M) hnN
  have h2 : ((badInstances V k M n).card : ℝ) ≤
      4 * (((Fintype.card V).choose k - n.choose k : ℕ) : ℝ) ^ M := by exact_mod_cast h1
  refine h2.trans ?_
  have := pow_sub_le_exp (K := (Fintype.card V).choose k) (c := n.choose k) M hK hc
  nlinarith [this]

/-! ### The finite theorem -/

open Classical in
/-- Finite obstruction for random constraint graphs.  For `k ≤ n ≤ N` and `D ≥ 4 d` in the sense
`4 * M * choose (N - k) (n - k) ≤ D * choose N n` (the average left degree
`d = M * choose n k / choose N k` is at most `D / 4`), all but a `4 * exp (-d)` fraction of the
`choose N k ^ M` labelled `k`-uniform families on `N` variables give a graph that is not a
`(δ, ε)`-extractor, whenever `0 < δ`, `δ * 2 * (M + 1) ^ D ≤ 1` and `ε < 2 * (1 - D / M)`.
(For total variation, replace `ε` by `2 * ε`.) -/
theorem card_not_extractor_ge {k M n D : ℕ} (hkn : k ≤ n) (hnN : n ≤ Fintype.card V)
    (hD : 0 < D)
    (hD4 : 4 * (M * (Fintype.card V - k).choose (n - k)) ≤ D * (Fintype.card V).choose n)
    (δ ε : ℝ) (hδ : 0 < δ) (hδ' : δ * (2 * ((M : ℝ) + 1) ^ D) ≤ 1)
    (hε : ε < 2 * (1 - (D : ℝ) / M)) :
    (1 - 4 * Real.exp (-((M : ℝ) * n.choose k / (Fintype.card V).choose k))) *
        ((Fintype.card V).choose k : ℝ) ^ M ≤
      (((instances V k M).filter fun Φ => ¬ IsExtractor (instNbhd n Φ) δ ε).card : ℝ) := by
  have hpos : 0 < (Fintype.card V).choose n := Nat.choose_pos hnN
  have hsub : (instances V k M) \ badInstances V k M n ⊆
      (instances V k M).filter fun Φ => ¬ IsExtractor (instNbhd n Φ) δ ε := by
    intro Φ hΦ
    rw [Finset.mem_sdiff] at hΦ
    obtain ⟨hΦi, hbad⟩ := hΦ
    rw [Finset.mem_filter]
    refine ⟨hΦi, ?_⟩
    have hbad' : ¬ (Fintype.card (LeftSide V n) <
        4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card) := by
      intro h; exact hbad (Finset.mem_filter.2 ⟨hΦi, h⟩)
    have hzero : 4 * (univ.filter fun S : LeftSide V n => (instNbhd n Φ S).card = 0).card ≤
        Fintype.card (LeftSide V n) := not_lt.1 hbad'
    have hsum : 4 * ∑ S : LeftSide V n, (instNbhd n Φ S).card ≤
        D * Fintype.card (LeftSide V n) := by
      rw [degSum_eq hkn Φ hΦi, card_leftSide]; exact hD4
    refine not_isExtractor (A := LeftSide V n) (B := Fin M) (instNbhd n Φ) D hD
      (by rw [card_leftSide]; exact hpos) hsum hzero δ ε hδ ?_ ?_
    · simpa [Fintype.card_fin] using hδ'
    · simpa [Fintype.card_fin] using hε
  have h1 : (((instances V k M).filter fun Φ => ¬ IsExtractor (instNbhd n Φ) δ ε).card : ℝ) ≥
      (instances V k M).card - (badInstances V k M n).card := by
    have h2 : ((instances V k M) \ badInstances V k M n).card ≤
        ((instances V k M).filter fun Φ => ¬ IsExtractor (instNbhd n Φ) δ ε).card :=
      Finset.card_le_card hsub
    have h3 : (badInstances V k M n).card ≤ (instances V k M).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h4 : ((instances V k M) \ badInstances V k M n).card =
        (instances V k M).card - (badInstances V k M n).card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have : ((instances V k M).card : ℝ) - (badInstances V k M n).card ≤
        (((instances V k M).filter fun Φ => ¬ IsExtractor (instNbhd n Φ) δ ε).card : ℝ) := by
      have h5 : (((instances V k M) \ badInstances V k M n).card : ℝ) =
          ((instances V k M).card : ℝ) - (badInstances V k M n).card := by
        rw [h4, Nat.cast_sub h3]
      rw [← h5]; exact_mod_cast h2
    linarith
  have h6 := card_bad_le (V := V) (k := k) (M := M) hkn hnN
  rw [card_instances] at h1
  push_cast at h1
  nlinarith [h1, h6]

open Classical in
/-- The hypotheses of `card_not_extractor_ge` can be met simultaneously: `N = 20`, `k = 2`,
`n = 10`, `M = 20`, `D = 19`, with `d ≈ 4.7`, so that `1 - 4 exp (-d) > 0`. -/
example :
    (1 - 4 * Real.exp (-((20 : ℕ) * (10 : ℕ).choose 2 / (Fintype.card (Fin 20)).choose 2))) *
        ((Fintype.card (Fin 20)).choose 2 : ℝ) ^ 20 ≤
      ((((instances (Fin 20) 2 20).filter fun Φ =>
        ¬ IsExtractor (instNbhd 10 Φ) (1 / (2 * 21 ^ 19)) (1 / 20 : ℝ)).card : ℕ) : ℝ) := by
  classical
  refine card_not_extractor_ge (V := Fin 20) (k := 2) (M := 20) (n := 10) (D := 19)
    (by norm_num) (by simp) (by norm_num) ?_ _ _ (by norm_num) ?_ ?_
  · simp only [Fintype.card_fin]; decide +kernel
  · norm_num
  · norm_num

end ExtractorObstruction

end UniqueGames.KhotMoshkovitz
