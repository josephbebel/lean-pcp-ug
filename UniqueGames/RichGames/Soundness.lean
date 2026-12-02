import UniqueGames.RichGames.RestrictionEstimates

/-!
# Decoding and probabilities of failed restrictions
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators

noncomputable section

/-- **The degree-`d`, `τ`-influential list of `f`** (§5.2): the coordinates whose
degree-`d` influence is at least `τ`. The reduction's decoding assigns to a left vertex a
uniformly random member of this list. -/
def influentialCoords {q R : ℕ} [NeZero q] (d : ℕ) (τ : ℝ) (f : LongCodeRealFunc q R) :
    Finset (Fin R) :=
  univ.filter fun i => τ ≤ longCodeLowDegreeInfluence (q := q) (R := R) d f i

theorem mem_influentialCoords {q R : ℕ} [NeZero q] {d : ℕ} {τ : ℝ} {f : LongCodeRealFunc q R}
    {i : Fin R} :
    i ∈ influentialCoords d τ f ↔ τ ≤ longCodeLowDegreeInfluence (q := q) (R := R) d f i := by
  simp [influentialCoords]

theorem longCodeLowDegreeInfluence_nonneg {q R : ℕ} [NeZero q] (d : ℕ)
    (f : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d f i :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- A `[0,1]`-valued function has variance at most `1`. -/
theorem longCodeVariance_le_one {q R : ℕ} [NeZero q] (f : LongCodeRealFunc q R)
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) : longCodeVariance f ≤ 1 := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card (LongCodePoint q R) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h1 : Probability.avg (fun x : LongCodePoint q R => f x ^ 2) ≤ 1 := by
    rw [show Probability.avg (fun x : LongCodePoint q R => f x ^ 2)
        = (∑ x : LongCodePoint q R, f x ^ 2) / (Fintype.card (LongCodePoint q R) : ℝ) from rfl,
      div_le_one hcard]
    calc (∑ x : LongCodePoint q R, f x ^ 2)
        ≤ ∑ _x : LongCodePoint q R, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [(hf x).1, (hf x).2]
      _ = (Fintype.card (LongCodePoint q R) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h2 : (0 : ℝ) ≤ (longCodeMean f) ^ 2 := sq_nonneg _
  have : longCodeVariance f = Probability.avg (fun x : LongCodePoint q R => f x ^ 2)
      - (longCodeMean f) ^ 2 := rfl
  rw [this]
  linarith

/-- **"The list size is `O(d/τ)`"** (§5.2): for `τ > 0` and a `[0,1]`-valued `f`, the total
degree-`d` influence is at most `d`, so at most `d/τ` coordinates carry influence at least `τ`. -/
theorem card_influentialCoords_le {q R : ℕ} [NeZero q] {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (f : LongCodeRealFunc q R) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ((influentialCoords d τ f).card : ℝ) ≤ (d : ℝ) / τ := by
  classical
  have hlow : τ * ((influentialCoords d τ f).card : ℝ)
      ≤ ∑ i ∈ influentialCoords d τ f, longCodeLowDegreeInfluence (q := q) (R := R) d f i := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun i hi => mem_influentialCoords.1 hi
  have hsub : (∑ i ∈ influentialCoords d τ f, longCodeLowDegreeInfluence (q := q) (R := R) d f i)
      ≤ ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => longCodeLowDegreeInfluence_nonneg d f i
  have htot : (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d f i) ≤ (d : ℝ) := by
    refine (sum_longCodeLowDegreeInfluence_le d f).trans ?_
    have := longCodeVariance_le_one f hf
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  rw [le_div_iff₀ hτ, mul_comm]
  linarith

/-- The probability that a uniformly random member of the degree-`d`, `τ`-influential list of `f`
is a `π`-preimage of `j`. -/
def decodeProb {m n : ℕ} [NeZero m] (d : ℕ) (τ : ℝ) (f : LongCodeRealFunc m (2 * n))
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (j : Fin n) : ℝ :=
  (((influentialCoords d τ f).filter fun i => π.1 i = j).card : ℝ)
    / ((influentialCoords d τ f).card : ℝ)

/-- **"A random label from the list agrees with probability `Ω(τ/d)`"** (§5.2).

Let `τ > 0`, `d ≥ 1` and `f` be `[0,1]`-valued. If the influential list contains some
`π`-preimage of `j`, then a uniformly random member of it is a preimage of `j` with probability
at least `τ / d`. -/
theorem decodeProb_ge {m n : ℕ} [NeZero m] {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (f : LongCodeRealFunc m (2 * n)) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (π : TwoToOne (Fin (2 * n)) (Fin n)) (j : Fin n)
    (hex : ∃ i ∈ influentialCoords d τ f, π.1 i = j) :
    τ / (d : ℝ) ≤ decodeProb d τ f π j := by
  classical
  obtain ⟨i₀, hi₀mem, hi₀⟩ := hex
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnum : (1 : ℝ) ≤ (((influentialCoords d τ f).filter fun i => π.1 i = j).card : ℝ) := by
    have : ((influentialCoords d τ f).filter fun i => π.1 i = j).Nonempty :=
      ⟨i₀, Finset.mem_filter.2 ⟨hi₀mem, hi₀⟩⟩
    exact_mod_cast Finset.card_pos.2 this
  have hden : (0 : ℝ) < ((influentialCoords d τ f).card : ℝ) := by
    have : (influentialCoords d τ f).Nonempty := ⟨i₀, hi₀mem⟩
    exact_mod_cast Finset.card_pos.2 this
  have hdenle : ((influentialCoords d τ f).card : ℝ) ≤ (d : ℝ) / τ :=
    card_influentialCoords_le hτ f hf
  rw [decodeProb, le_div_iff₀ hden]
  have : τ / (d : ℝ) * ((influentialCoords d τ f).card : ℝ) ≤ τ / (d : ℝ) * ((d : ℝ) / τ) :=
    mul_le_mul_of_nonneg_left hdenle (by positivity)
  have heq : τ / (d : ℝ) * ((d : ℝ) / τ) = 1 := by field_simp
  linarith [hnum, this, heq.le]

/-- The `π` for which some `δ`-influential coordinate of `f|_π` has **no** preimage in the
influential list are among Lemma 3.1's bad `π`. -/
theorem influentialPreimageFraction_le_badRestrictionFraction {m : ℕ} [NeZero m] (n d : ℕ)
    (δ τ : ℝ) (f : LongCodeRealFunc m (2 * n)) :
    ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i ∈ influentialCoords d τ f, π.1 i ≠ j).card : ℝ)
        / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
      ≤ badRestrictionFraction n d δ τ f := by
  classical
  rw [badRestrictionFraction]
  have hcard : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i ∈ influentialCoords d τ f, π.1 i ≠ j).card
      ≤ (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card := by
    refine Finset.card_le_card ?_
    intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    obtain ⟨-, j, hj, hall⟩ := hπ
    refine ⟨Finset.mem_univ _, j, hj, fun i hij => ?_⟩
    by_contra hcon
    exact hall i (mem_influentialCoords.2 (le_of_lt (lt_of_not_ge hcon))) hij
  gcongr

/-- The `π` on which the list decoding fails are among those for which some `δ`-influential
coordinate of `f|_π` has no preimage in the influential list. -/
theorem decodeFailFraction_le_influentialPreimageFraction {m n : ℕ} [NeZero m] {d : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hd : 1 ≤ d) (δ : ℝ) (f : LongCodeRealFunc m (2 * n))
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          decodeProb d τ f π j < τ / (d : ℝ)).card : ℝ)
        / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
      ≤ ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i ∈ influentialCoords d τ f, π.1 i ≠ j).card : ℝ)
        / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
  classical
  have hcard : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          decodeProb d τ f π j < τ / (d : ℝ)).card
      ≤ (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i ∈ influentialCoords d τ f, π.1 i ≠ j).card := by
    refine Finset.card_le_card ?_
    intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    obtain ⟨-, j, hj, hlt⟩ := hπ
    refine ⟨Finset.mem_univ _, j, hj, fun i hi hij => ?_⟩
    exact absurd (decodeProb_ge hτ hd f hf π j ⟨i, hi, hij⟩) (not_le.2 hlt)
  gcongr

end

end UniqueGames.RichGames
