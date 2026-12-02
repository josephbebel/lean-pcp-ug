import Mathlib

/-!
# Heavy cores of short-supported distributions

Finite lemmas about thresholding a distribution to its heavy atoms. Throughout, `mu : A → ℝ` is
nonnegative with total mass `1` on a finset `S` of cardinality at most `M`, and the *heavy core*
at level `kappa` is `S.filter (fun a => kappa ≤ mu a)`.

* The heavy core has at most `M` elements, is nonempty when `kappa ≤ 1/M`, and the mass outside
  it is at most `M * kappa`.
* If no heavy atom of `mu` is mapped by a bijection `theta` to a heavy atom of `nu`, the
  correlation `∑ a, mu a * nu (theta a)` is at most `2 M kappa` (`correlation_le_two_M_kappa`).
* For a relation `R`, if some heavy atom on one side has no `R`-compatible heavy atom on the other
  side, the correlation deficit `1 - corrRel` is at least `kappa (1 - M kappa)`; hence the
  indicator of such a failure on either side is bounded by the sum of the two normalized
  deficits (`coverFailure_le_two_correlationDeficit`).
-/

open scoped BigOperators

noncomputable section

namespace Probability

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-! ## Heavy-core lists -/

omit [Fintype A] [DecidableEq A] in
/-- The heavy core is a subset of the support `S`, hence its cardinality is at most `M`
whenever `S.card ≤ M`. -/
theorem heavy_core_card_le
    (S : Finset A) (mu : A → ℝ) (kappa : ℝ) (M : ℕ)
    (hSM : S.card ≤ M) :
    (S.filter (fun a => kappa ≤ mu a)).card ≤ M :=
  le_trans (Finset.card_filter_le _ _) hSM

omit [Fintype A] [DecidableEq A] in
/-- If `0 < M`, `kappa ≤ 1/M`, `mu` is nonnegative, supported
on `S` with `S.card ≤ M`, and has total mass `1`, then the heavy core is nonempty:
some support atom carries mass at least `1/M ≥ kappa`. -/
theorem heavy_core_nonempty
    (S : Finset A) (mu : A → ℝ) (kappa : ℝ) (M : ℕ)
    (hMpos : 0 < M)
    (hkappa : kappa ≤ 1 / M)
    (hSM : S.card ≤ M)
    (hsum : ∑ a ∈ S, mu a = 1) :
    (S.filter (fun a => kappa ≤ mu a)).Nonempty := by
  -- Suppose the heavy core is empty.  Then every atom of `S` has `mu a < kappa ≤ 1/M`,
  -- so the sum over `S` is `< M * (1/M) = 1`, contradicting `hsum`.
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
  have hlt : ∀ a ∈ S, mu a < kappa := by
    intro a ha
    have := hempty ha
    simpa using not_le.mp this
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hlt' : ∀ a ∈ S, mu a < 1 / M := fun a ha => lt_of_lt_of_le (hlt a ha) hkappa
  -- sum over S < S.card * (1/M) ≤ M * (1/M) = 1
  have hsumlt : ∑ a ∈ S, mu a < ∑ _a ∈ S, (1 / (M : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty
    · -- S nonempty since sum = 1 > 0
      rcases Finset.eq_empty_or_nonempty S with hS | hS
      · exfalso; rw [hS] at hsum; simp at hsum
      · exact hS
    · exact hlt'
  rw [Finset.sum_const, nsmul_eq_mul] at hsumlt
  have hcard : (S.card : ℝ) ≤ M := by exact_mod_cast hSM
  have : (S.card : ℝ) * (1 / M) ≤ 1 := by
    rw [mul_one_div]
    apply div_le_one_of_le₀ hcard (le_of_lt hMR)
  rw [hsum] at hsumlt
  linarith

omit [Fintype A] in
/-- The total mass of `mu` over the non-heavy part of `S`
(i.e. `S` minus the heavy core) is at most `M * kappa`: at most `M` atoms, each of
mass less than `kappa`. -/
theorem lowMass_le
    (S : Finset A) (mu : A → ℝ) (kappa : ℝ) (M : ℕ)
    (hkappa : 0 ≤ kappa)
    (hSM : S.card ≤ M) :
    ∑ a ∈ (S \ S.filter (fun a => kappa ≤ mu a)), mu a ≤ M * kappa := by
  set L := S \ S.filter (fun a => kappa ≤ mu a) with hL
  -- every atom of `L` has mass below `kappa`
  have hbound : ∀ a ∈ L, mu a ≤ kappa := by
    intro a ha
    rw [hL, Finset.mem_sdiff, Finset.mem_filter] at ha
    obtain ⟨haS, hnot⟩ := ha
    have : ¬ kappa ≤ mu a := fun h => hnot ⟨haS, h⟩
    exact le_of_lt (not_le.mp this)
  have hle : ∑ a ∈ L, mu a ≤ ∑ _a ∈ L, kappa :=
    Finset.sum_le_sum hbound
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hLS : L.card ≤ S.card := Finset.card_le_card (Finset.sdiff_subset)
  have hcard : (L.card : ℝ) ≤ M := by
    have : L.card ≤ M := le_trans hLS hSM
    exact_mod_cast this
  calc ∑ a ∈ L, mu a ≤ (L.card : ℝ) * kappa := hle
    _ ≤ (M : ℝ) * kappa := by
        apply mul_le_mul_of_nonneg_right hcard hkappa

omit [Fintype A] in
/-- A single atom of a nonnegative distribution supported on `S` with total mass `1`
has mass at most `1`. -/
theorem atom_le_one
    (S : Finset A) (mu : A → ℝ)
    (hnonneg : ∀ a, 0 ≤ mu a)
    (hsupp : ∀ a, a ∉ S → mu a = 0)
    (hsum : ∑ a ∈ S, mu a = 1)
    (a : A) : mu a ≤ 1 := by
  by_cases ha : a ∈ S
  · -- `a ∈ S`, so `mu a ≤ ∑_{S} mu = 1`
    have hle : mu a ≤ ∑ x ∈ S, mu x :=
      Finset.single_le_sum (fun x _ => hnonneg x) ha
    rw [hsum] at hle; exact hle
  · rw [hsupp a ha]; norm_num

/-! ## Correlation without a heavy compatible pair -/

omit [Fintype A] [Fintype B] in
/-- If there is no heavy compatible pair (no `a` in the heavy core of `A`
whose image `theta a` lies in the heavy core of `B`), then the distributional
correlation `∑ a, mu a * nu (theta a)` is at most `2 * M * kappa`.

Splitting the sum over heavy vs non-heavy left atoms: the non-heavy left mass is at
most `M * kappa` (`lowMass_le`, using `nu (theta a) ≤ 1`), and the heavy left atoms
each map to a non-heavy right atom, so their contribution is at most
`kappa * ∑_{heavy} mu ≤ kappa ≤ M * kappa`. -/
theorem correlation_le_two_M_kappa
    (SA : Finset A) (SB : Finset B) (mu : A → ℝ) (nu : B → ℝ)
    (kappa : ℝ) (M : ℕ) (theta : A ≃ B)
    (hMpos : 0 < M)
    (hkappa : 0 ≤ kappa)
    (hmu_nonneg : ∀ a, 0 ≤ mu a)
    (hmu_sum : ∑ a ∈ SA, mu a = 1)
    (hSA : SA.card ≤ M)
    (hnu_nonneg : ∀ b, 0 ≤ nu b)
    (hnu_supp : ∀ b, b ∉ SB → nu b = 0)
    (hnu_sum : ∑ b ∈ SB, nu b = 1)
    (hno : ¬ ∃ a ∈ SA.filter (fun a => kappa ≤ mu a),
              theta a ∈ SB.filter (fun b => kappa ≤ nu b)) :
    ∑ a ∈ SA, mu a * nu (theta a) ≤ 2 * (M : ℝ) * kappa := by
  classical
  set HA := SA.filter (fun a => kappa ≤ mu a) with hHA
  have hnu_le_one : ∀ b, nu b ≤ 1 := atom_le_one SB nu hnu_nonneg hnu_supp hnu_sum
  -- split SA into HA and SA \ HA
  have hHAsub : HA ⊆ SA := Finset.filter_subset _ _
  have hsplit :
      ∑ a ∈ SA, mu a * nu (theta a)
        = (∑ a ∈ HA, mu a * nu (theta a))
          + ∑ a ∈ (SA \ HA), mu a * nu (theta a) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    rw [Finset.union_sdiff_of_subset hHAsub]
  -- Bound the heavy-left part: each theta a is non-heavy, so nu (theta a) ≤ kappa.
  have hheavy : ∑ a ∈ HA, mu a * nu (theta a) ≤ kappa := by
    have hbound : ∀ a ∈ HA, mu a * nu (theta a) ≤ mu a * kappa := by
      intro a ha
      have hnotheavy : theta a ∉ SB.filter (fun b => kappa ≤ nu b) := by
        intro hmem; exact hno ⟨a, ha, hmem⟩
      have hlt : nu (theta a) ≤ kappa := by
        by_cases hb : theta a ∈ SB
        · rw [Finset.mem_filter] at hnotheavy
          have : ¬ kappa ≤ nu (theta a) := fun h => hnotheavy ⟨hb, h⟩
          exact le_of_lt (not_le.mp this)
        · rw [hnu_supp _ hb]; exact hkappa
      exact mul_le_mul_of_nonneg_left hlt (hmu_nonneg a)
    calc ∑ a ∈ HA, mu a * nu (theta a)
          ≤ ∑ a ∈ HA, mu a * kappa := Finset.sum_le_sum hbound
      _ = (∑ a ∈ HA, mu a) * kappa := by rw [Finset.sum_mul]
      _ ≤ 1 * kappa := by
            apply mul_le_mul_of_nonneg_right _ hkappa
            have : ∑ a ∈ HA, mu a ≤ ∑ a ∈ SA, mu a :=
              Finset.sum_le_sum_of_subset_of_nonneg hHAsub
                (fun a _ _ => hmu_nonneg a)
            rw [hmu_sum] at this; exact this
      _ = kappa := one_mul kappa
  -- Bound the non-heavy-left part: nu (theta a) ≤ 1, so ≤ low-mass ≤ M*kappa.
  have hlow : ∑ a ∈ (SA \ HA), mu a * nu (theta a) ≤ (M : ℝ) * kappa := by
    have hbound : ∀ a ∈ (SA \ HA), mu a * nu (theta a) ≤ mu a := by
      intro a _
      calc mu a * nu (theta a) ≤ mu a * 1 :=
            mul_le_mul_of_nonneg_left (hnu_le_one _) (hmu_nonneg a)
        _ = mu a := mul_one _
    calc ∑ a ∈ (SA \ HA), mu a * nu (theta a)
          ≤ ∑ a ∈ (SA \ HA), mu a := Finset.sum_le_sum hbound
      _ ≤ (M : ℝ) * kappa := lowMass_le SA mu kappa M hkappa hSA
  have hMk : kappa ≤ (M : ℝ) * kappa := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
    nlinarith [hkappa, hM1]
  rw [hsplit]
  linarith [hheavy, hlow, hMk]

/-! ## Cover failure and correlation deficit -/

/-- The one-sided correlation `C_R(mu,nu) = ∑_{a ∈ SA} mu a * (∑_{b ∈ SB, R a b} nu b)`: the
probability that `a ∼ mu` and `b ∼ nu` drawn independently satisfy `R a b`. -/
def corrRel (SA : Finset A) (SB : Finset B) (mu : A → ℝ) (nu : B → ℝ)
    (R : A → B → Prop) [DecidableRel R] : ℝ :=
  ∑ a ∈ SA, mu a * (∑ b ∈ SB.filter (fun b => R a b), nu b)

omit [Fintype A] [DecidableEq A] [Fintype B] in
/-- If some heavy `a₀` of `mu` has no `R`-compatible heavy `b` of `nu`, and
`0 ≤ kappa`, `M * kappa < 1`, then the correlation deficit `1 - corrRel` is at least
`kappa * (1 - M * kappa)`. -/
theorem leftCoverFailure_le_correlationDeficit
    (SA : Finset A) (SB : Finset B) (mu : A → ℝ) (nu : B → ℝ)
    (kappa : ℝ) (M : ℕ) (R : A → B → Prop)
    [DecidableRel R]
    (hkappa : 0 ≤ kappa)
    (hMk : (M : ℝ) * kappa < 1)
    (hmu_nonneg : ∀ a, 0 ≤ mu a)
    (hmu_sum : ∑ a ∈ SA, mu a = 1)
    (hnu_nonneg : ∀ b, 0 ≤ nu b)
    (hnu_sum : ∑ b ∈ SB, nu b = 1)
    (hSB : SB.card ≤ M)
    (hfail : ∃ a₀ ∈ SA.filter (fun a => kappa ≤ mu a),
              ∀ b ∈ SB.filter (fun b => kappa ≤ nu b), ¬ R a₀ b) :
    kappa * (1 - (M : ℝ) * kappa) ≤ 1 - corrRel SA SB mu nu R := by
  classical
  obtain ⟨a₀, ha₀mem, ha₀fail⟩ := hfail
  rw [Finset.mem_filter] at ha₀mem
  obtain ⟨ha₀SA, ha₀heavy⟩ := ha₀mem
  have hinner_le_one : ∀ a, ∑ b ∈ SB.filter (fun b => R a b), nu b ≤ 1 := by
    intro a
    calc ∑ b ∈ SB.filter (fun b => R a b), nu b
          ≤ ∑ b ∈ SB, nu b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun b _ _ => hnu_nonneg b)
      _ = 1 := hnu_sum
  have hinner_nonneg : ∀ a, 0 ≤ ∑ b ∈ SB.filter (fun b => R a b), nu b :=
    fun a => Finset.sum_nonneg (fun b _ => hnu_nonneg b)
  -- deficit = ∑_a mu a * (1 - inner a)
  have hdeficit :
      1 - corrRel SA SB mu nu R
        = ∑ a ∈ SA, mu a * (1 - ∑ b ∈ SB.filter (fun b => R a b), nu b) := by
    unfold corrRel
    have : ∑ a ∈ SA, mu a * (1 - ∑ b ∈ SB.filter (fun b => R a b), nu b)
            = (∑ a ∈ SA, mu a)
              - ∑ a ∈ SA, mu a * (∑ b ∈ SB.filter (fun b => R a b), nu b) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [this, hmu_sum]
  -- Each term is nonnegative; keep only the a₀ term.
  have hterm_nonneg : ∀ a ∈ SA,
      0 ≤ mu a * (1 - ∑ b ∈ SB.filter (fun b => R a b), nu b) := by
    intro a _
    apply mul_nonneg (hmu_nonneg a)
    linarith [hinner_le_one a]
  -- the inner compatible mass at a₀: all compatible b are non-heavy, so ≤ M*kappa.
  have hinner_a0 : ∑ b ∈ SB.filter (fun b => R a₀ b), nu b ≤ (M : ℝ) * kappa := by
    have hsub : SB.filter (fun b => R a₀ b)
                  ⊆ SB \ SB.filter (fun b => kappa ≤ nu b) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbSB, hRb⟩ := hb
      rw [Finset.mem_sdiff]
      refine ⟨hbSB, ?_⟩
      rw [Finset.mem_filter]
      rintro ⟨_, hheavy⟩
      exact ha₀fail b (Finset.mem_filter.mpr ⟨hbSB, hheavy⟩) hRb
    calc ∑ b ∈ SB.filter (fun b => R a₀ b), nu b
          ≤ ∑ b ∈ (SB \ SB.filter (fun b => kappa ≤ nu b)), nu b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hnu_nonneg b)
      _ ≤ (M : ℝ) * kappa := lowMass_le SB nu kappa M hkappa hSB
  have ha0term : kappa * (1 - (M : ℝ) * kappa)
      ≤ mu a₀ * (1 - ∑ b ∈ SB.filter (fun b => R a₀ b), nu b) := by
    have h1 : kappa ≤ mu a₀ := ha₀heavy
    have h2 : 1 - (M : ℝ) * kappa ≤ 1 - ∑ b ∈ SB.filter (fun b => R a₀ b), nu b := by
      linarith [hinner_a0]
    have h3 : (0 : ℝ) ≤ 1 - (M : ℝ) * kappa := by linarith [hMk]
    have h4 : (0 : ℝ) ≤ kappa := hkappa
    nlinarith [h1, h2, h3, h4, hkappa]
  rw [hdeficit]
  calc kappa * (1 - (M : ℝ) * kappa)
        ≤ mu a₀ * (1 - ∑ b ∈ SB.filter (fun b => R a₀ b), nu b) := ha0term
    _ ≤ ∑ a ∈ SA, mu a * (1 - ∑ b ∈ SB.filter (fun b => R a b), nu b) :=
          Finset.single_le_sum hterm_nonneg ha₀SA

omit [Fintype A] [Fintype B] in
/-- Two-sided cover failure bound. Let `leftFails` say that some heavy atom of `mu` has no
`R`-compatible heavy atom of `nu`, and `rightFails` the same with the roles exchanged. For
`0 < kappa` and `M * kappa < 1`, the indicator of `leftFails ∨ rightFails` is at most the sum of
the two correlation deficits `1 - corrRel`, each divided by `kappa * (1 - M * kappa)`; the right
deficit uses the reversed relation `fun b a => R a b`. -/
theorem coverFailure_le_two_correlationDeficit
    (SA : Finset A) (SB : Finset B) (mu : A → ℝ) (nu : B → ℝ)
    (kappa : ℝ) (M : ℕ) (R : A → B → Prop)
    [DecidableRel R]
    (hkappa : 0 < kappa)
    (hMk : (M : ℝ) * kappa < 1)
    (hmu_nonneg : ∀ a, 0 ≤ mu a)
    (hmu_sum : ∑ a ∈ SA, mu a = 1)
    (hSA : SA.card ≤ M)
    (hnu_nonneg : ∀ b, 0 ≤ nu b)
    (hnu_sum : ∑ b ∈ SB, nu b = 1)
    (hSB : SB.card ≤ M)
    -- left-cover failure predicate
    (leftFails : Prop) [Decidable leftFails]
    (hleftFails : leftFails ↔
        ∃ a₀ ∈ SA.filter (fun a => kappa ≤ mu a),
          ∀ b ∈ SB.filter (fun b => kappa ≤ nu b), ¬ R a₀ b)
    (rightFails : Prop) [Decidable rightFails]
    (hrightFails : rightFails ↔
        ∃ b₀ ∈ SB.filter (fun b => kappa ≤ nu b),
          ∀ a ∈ SA.filter (fun a => kappa ≤ mu a), ¬ R a b₀) :
    (if (leftFails ∨ rightFails) then (1 : ℝ) else 0)
      ≤ (1 - corrRel SA SB mu nu R) / (kappa * (1 - (M : ℝ) * kappa))
        + (1 - corrRel SB SA nu mu (fun b a => R a b))
            / (kappa * (1 - (M : ℝ) * kappa)) := by
  classical
  have hden : 0 < kappa * (1 - (M : ℝ) * kappa) := by
    apply mul_pos hkappa; linarith [hMk]
  have hdefL_nonneg : 0 ≤ 1 - corrRel SA SB mu nu R := by
    unfold corrRel
    have hinner_le_one : ∀ a, ∑ b ∈ SB.filter (fun b => R a b), nu b ≤ 1 := by
      intro a
      calc ∑ b ∈ SB.filter (fun b => R a b), nu b
            ≤ ∑ b ∈ SB, nu b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun b _ _ => hnu_nonneg b)
        _ = 1 := hnu_sum
    have : ∑ a ∈ SA, mu a * (∑ b ∈ SB.filter (fun b => R a b), nu b)
            ≤ ∑ a ∈ SA, mu a * 1 := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (hinner_le_one a) (hmu_nonneg a)
    simp only [mul_one] at this
    rw [hmu_sum] at this
    linarith
  have hdefR_nonneg : 0 ≤ 1 - corrRel SB SA nu mu (fun b a => R a b) := by
    unfold corrRel
    have hinner_le_one : ∀ b, ∑ a ∈ SA.filter (fun a => R a b), mu a ≤ 1 := by
      intro b
      calc ∑ a ∈ SA.filter (fun a => R a b), mu a
            ≤ ∑ a ∈ SA, mu a :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun a _ _ => hmu_nonneg a)
        _ = 1 := hmu_sum
    have : ∑ b ∈ SB, nu b * (∑ a ∈ SA.filter (fun a => R a b), mu a)
            ≤ ∑ b ∈ SB, nu b * 1 := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (hinner_le_one b) (hnu_nonneg b)
    simp only [mul_one] at this
    rw [hnu_sum] at this
    linarith
  have htermL_nonneg :
      0 ≤ (1 - corrRel SA SB mu nu R) / (kappa * (1 - (M : ℝ) * kappa)) :=
    div_nonneg hdefL_nonneg (le_of_lt hden)
  have htermR_nonneg :
      0 ≤ (1 - corrRel SB SA nu mu (fun b a => R a b))
            / (kappa * (1 - (M : ℝ) * kappa)) :=
    div_nonneg hdefR_nonneg (le_of_lt hden)
  by_cases hcov : leftFails ∨ rightFails
  · -- indicator = 1; one of the two deficits is ≥ kappa*(1-M*kappa), so its term ≥ 1.
    rw [ite_eq_left hcov]
    rcases hcov with hl | hr
    · -- left failure
      have hfail := (hleftFails.mp hl)
      have hdef := leftCoverFailure_le_correlationDeficit SA SB mu nu kappa M R
        (le_of_lt hkappa) hMk hmu_nonneg hmu_sum hnu_nonneg hnu_sum
        hSB hfail
      have hterm1 :
          1 ≤ (1 - corrRel SA SB mu nu R) / (kappa * (1 - (M : ℝ) * kappa)) := by
        rw [le_div_iff₀ hden]; linarith [hdef]
      linarith [hterm1, htermR_nonneg]
    · -- right failure: `leftCoverFailure_le_correlationDeficit` with the roles swapped
      have hfail := (hrightFails.mp hr)
      have hdef := leftCoverFailure_le_correlationDeficit SB SA nu mu kappa M
        (fun b a => R a b) (le_of_lt hkappa) hMk hnu_nonneg hnu_sum
        hmu_nonneg hmu_sum hSA hfail
      have hterm1 :
          1 ≤ (1 - corrRel SB SA nu mu (fun b a => R a b))
                / (kappa * (1 - (M : ℝ) * kappa)) := by
        rw [le_div_iff₀ hden]; linarith [hdef]
      linarith [hterm1, htermL_nonneg]
  · -- neither side fails: both terms are nonnegative
    rw [ite_eq_right hcov]
    linarith [htermL_nonneg, htermR_nonneg]

end Probability

end
