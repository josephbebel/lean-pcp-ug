import Grassmann.BilinearForms.Games.PairFamilyStability

/-!
# Charging disjoint pair failures to three-point incidence tests

An incidence system consists of three-element blocks (planes) of line indices, with an acceptance
predicate on incidences (plane, line).  Assume two lines accepted by the same plane always have
intersecting two-point edges, and every ordered pair of distinct lines is assigned a plane
containing both.  Then every disjoint ordered line pair is charged to a failed incidence of its
plane, and each failed incidence receives at most four charges
(`card_orderedDisjointPairs_le_four_mul_threePointIncidenceFailures`).

Combined with the results for pair families, for a design with `6 · #planes = m(m - 1)` and
`m ≥ 7` lines this gives: the pair rejection rate is at most twice the incidence rejection rate;
a family with no common point has incidence rejection at least `(m - 3) / (m(m - 1))`; and if the
incidence rejection `δ` is at most `1/8`, some point lies outside at most a `5δ` fraction of the
edges (`exists_vertex_outsideFraction_le_five_mul_incidenceRejection`).
-/

namespace Grassmann.BilinearForms
section

open scoped BigOperators

noncomputable section

/-- Ordered disjoint edge pairs whose indices lie in one three-point block. -/
def blockOrderedDisjointPairs
    {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (block : Finset ι) : Finset (ι × ι) :=
  block.offDiag.filter fun pair => Disjoint (edge pair.1) (edge pair.2)

/-- Failed incidences in one block. -/
def blockFailures
    {ι : Type*} [DecidableEq ι]
    (block : Finset ι) (accept : ι → Prop) [DecidablePred accept] : Finset ι :=
  block.filter fun i => ¬accept i

/-- A three-element block has six ordered pairs of distinct elements. -/
theorem card_offDiag_of_card_eq_three
    {ι : Type*} [DecidableEq ι] (block : Finset ι)
    (hcard : block.card = 3) :
    block.offDiag.card = 6 := by
  rw [Finset.offDiag_card, hcard]

/-- In a three-element block in which any two accepted indices have intersecting edges, the number
of ordered disjoint pairs inside the block is at most four times the number of failed indices. -/
theorem card_blockOrderedDisjointPairs_le_four_mul_failures
    {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (block : Finset ι) (accept : ι → Prop)
    [DecidablePred accept]
    (hcard : block.card = 3)
    (hsound : ∀ i ∈ block, ∀ j ∈ block,
      accept i → accept j → ¬Disjoint (edge i) (edge j)) :
    (blockOrderedDisjointPairs edge block).card ≤
      4 * (blockFailures block accept).card := by
  classical
  let failures := blockFailures block accept
  let disjointPairs := blockOrderedDisjointPairs edge block
  have hfailSubset : failures ⊆ block := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  by_cases hzero : failures.card = 0
  · have hfailEmpty : failures = ∅ := Finset.card_eq_zero.mp hzero
    have hdisjointEmpty : disjointPairs = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro pair hpair
      have hdata := Finset.mem_filter.mp hpair
      have hoff := Finset.mem_offDiag.mp hdata.1
      have haccept (i : ι) (hi : i ∈ block) : accept i := by
        by_contra hnot
        have : i ∈ failures := by
          exact Finset.mem_filter.mpr ⟨hi, hnot⟩
        rw [hfailEmpty] at this
        simp at this
      exact (hsound pair.1 hoff.1 pair.2 hoff.2.1
        (haccept pair.1 hoff.1) (haccept pair.2 hoff.2.1)) hdata.2
    change disjointPairs.card ≤ 4 * failures.card
    rw [hdisjointEmpty, hfailEmpty]
    simp
  by_cases hone : failures.card = 1
  · obtain ⟨bad, hfailures⟩ := Finset.card_eq_one.mp hone
    have hbadMem : bad ∈ block := hfailSubset (by simp [hfailures])
    have heraseCard : (block.erase bad).card = 2 := by
      rw [Finset.card_erase_of_mem hbadMem, hcard]
    let cover := ({bad} : Finset ι).product (block.erase bad) ∪
      (block.erase bad).product ({bad} : Finset ι)
    have hcover : disjointPairs ⊆ cover := by
      intro pair hpair
      have hdata := Finset.mem_filter.mp hpair
      have hoff := Finset.mem_offDiag.mp hdata.1
      by_cases hfirst : pair.1 = bad
      · rw [Finset.mem_union]
        left
        exact Finset.mem_product.mpr ⟨by simp [hfirst],
          Finset.mem_erase.mpr ⟨by
            intro h
            exact hoff.2.2 (hfirst.trans h.symm), hoff.2.1⟩⟩
      by_cases hsecond : pair.2 = bad
      · rw [Finset.mem_union]
        right
        exact Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨by
              intro h
              exact hoff.2.2 (h.trans hsecond.symm), hoff.1⟩,
            by simp [hsecond]⟩
      have haccept (i : ι) (hi : i ∈ block) (hibad : i ≠ bad) : accept i := by
        by_contra hnot
        have hiFailure : i ∈ failures :=
          Finset.mem_filter.mpr ⟨hi, hnot⟩
        rw [hfailures] at hiFailure
        exact hibad (Finset.mem_singleton.mp hiFailure)
      exact False.elim ((hsound pair.1 hoff.1 pair.2 hoff.2.1
        (haccept pair.1 hoff.1 hfirst)
        (haccept pair.2 hoff.2.1 hsecond)) hdata.2)
    calc
      disjointPairs.card ≤ cover.card := Finset.card_le_card hcover
      _ ≤ (({bad} : Finset ι).product (block.erase bad)).card +
          ((block.erase bad).product ({bad} : Finset ι)).card :=
        Finset.card_union_le _ _
      _ = 4 := by
        change (({bad} : Finset ι) ×ˢ (block.erase bad)).card +
          ((block.erase bad) ×ˢ ({bad} : Finset ι)).card = 4
        rw [Finset.card_product, Finset.card_product, heraseCard]
        simp
      _ = 4 * failures.card := by rw [hone, mul_one]
  · have hfailTwo : 2 ≤ failures.card := by omega
    have hsub : disjointPairs ⊆ block.offDiag := by
      intro pair hpair
      exact (Finset.mem_filter.mp hpair).1
    calc
      disjointPairs.card ≤ block.offDiag.card := Finset.card_le_card hsub
      _ = 6 := card_offDiag_of_card_eq_three block hcard
      _ ≤ 4 * failures.card := by omega

/-- Failed incidences over all three-point blocks. -/
def threePointIncidenceFailures
    {ι PlaneIndex : Type*} [Fintype ι] [Fintype PlaneIndex] [DecidableEq ι]
    (members : PlaneIndex → Finset ι) (accept : PlaneIndex → ι → Prop)
    [∀ P, DecidablePred (accept P)] : Finset (PlaneIndex × ι) := by
  classical
  exact (Finset.univ.product Finset.univ).filter fun incidence =>
    incidence.2 ∈ members incidence.1 ∧ ¬accept incidence.1 incidence.2

/-- The global ordered disjoint-pair count is at most four times the number
of failed three-point incidences. -/
theorem card_orderedDisjointPairs_le_four_mul_threePointIncidenceFailures
    {ι V PlaneIndex : Type*} [Fintype ι] [Fintype PlaneIndex]
    [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (members : PlaneIndex → Finset ι)
    (accept : PlaneIndex → ι → Prop) [∀ P, DecidablePred (accept P)]
    (planeOf : ι × ι → PlaneIndex)
    (hcard : ∀ P, (members P).card = 3)
    (hassigned : ∀ i j, i ≠ j →
      i ∈ members (planeOf (i, j)) ∧ j ∈ members (planeOf (i, j)))
    (hsound : ∀ P i, i ∈ members P → ∀ j, j ∈ members P →
      accept P i → accept P j → ¬Disjoint (edge i) (edge j)) :
    (pairFamilyOrderedDisjointPairs edge).card ≤
      4 * (threePointIncidenceFailures members accept).card := by
  classical
  let disjointPairs := pairFamilyOrderedDisjointPairs edge
  let localPairs : PlaneIndex → Finset (ι × ι) := fun P =>
    blockOrderedDisjointPairs edge (members P)
  have hfiber : disjointPairs.card =
      ∑ P, (disjointPairs.filter fun pair => planeOf pair = P).card := by
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hfiberLe : ∀ P,
      (disjointPairs.filter fun pair => planeOf pair = P).card ≤
        (localPairs P).card := by
    intro P
    apply Finset.card_le_card
    intro pair hpair
    have houter := Finset.mem_filter.mp hpair
    have hpairData := Finset.mem_filter.mp houter.1
    have hplane : planeOf pair = P := houter.2
    have hmembers := hassigned pair.1 pair.2 hpairData.2.1
    rw [hplane] at hmembers
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_offDiag.mpr
      ⟨hmembers.1, hmembers.2, hpairData.2.1⟩, hpairData.2.2⟩
  have hlocal : ∀ P, (localPairs P).card ≤
      4 * (blockFailures (members P) (accept P)).card := by
    intro P
    exact card_blockOrderedDisjointPairs_le_four_mul_failures
      edge (members P) (accept P) (hcard P) (hsound P)
  have hfailureCard : (threePointIncidenceFailures members accept).card =
      ∑ P, (blockFailures (members P) (accept P)).card := by
    unfold threePointIncidenceFailures blockFailures
    calc
      ((Finset.univ.product Finset.univ).filter fun incidence =>
          incidence.2 ∈ members incidence.1 ∧
            ¬accept incidence.1 incidence.2).card =
          ∑ incidence ∈ Finset.univ.product Finset.univ,
            if incidence.2 ∈ members incidence.1 ∧
              ¬accept incidence.1 incidence.2 then 1 else 0 := by
        rw [Finset.card_filter]
      _ = ∑ P ∈ (Finset.univ : Finset PlaneIndex),
          ∑ i ∈ (Finset.univ : Finset ι),
            if i ∈ members P ∧ ¬accept P i then 1 else 0 := by
        exact Finset.sum_product _ _ _
      _ = ∑ P, ((members P).filter fun i => ¬accept P i).card := by
        apply Finset.sum_congr rfl
        intro P _hP
        rw [Finset.card_filter]
        calc
          (∑ i, if i ∈ members P ∧ ¬accept P i then 1 else 0) =
              ∑ i, if i ∈ members P then
                (if ¬accept P i then 1 else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro i _hi
            by_cases himem : i ∈ members P <;>
              by_cases hiaccept : accept P i <;> simp [himem, hiaccept]
          _ = ∑ i ∈ members P, if ¬accept P i then 1 else 0 := by
            rw [← Finset.sum_filter]
            simp
  calc
    disjointPairs.card =
        ∑ P, (disjointPairs.filter fun pair => planeOf pair = P).card := hfiber
    _ ≤ ∑ P, (localPairs P).card := Finset.sum_le_sum fun P _ => hfiberLe P
    _ ≤ ∑ P, 4 * (blockFailures (members P) (accept P)).card :=
      Finset.sum_le_sum fun P _ => hlocal P
    _ = 4 * (threePointIncidenceFailures members accept).card := by
      rw [← Finset.mul_sum, ← hfailureCard]

/-- Rejection fraction of a three-point incidence system. -/
noncomputable def threePointIncidenceRejection
    {ι PlaneIndex : Type*} [Fintype ι] [Fintype PlaneIndex] [DecidableEq ι]
    (members : PlaneIndex → Finset ι) (accept : PlaneIndex → ι → Prop)
    [∀ P, DecidablePred (accept P)] : ℝ :=
  ((threePointIncidenceFailures members accept).card : ℝ) /
    (3 * Fintype.card PlaneIndex : ℕ)

/-- In a three-point pair design, the pair-family rejection rate is at most
twice the incidence rejection rate. -/
theorem pairFamilyRejection_le_two_mul_threePointIncidenceRejection
    {ι V PlaneIndex : Type*} [Fintype ι] [Fintype PlaneIndex]
    [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (members : PlaneIndex → Finset ι)
    (accept : PlaneIndex → ι → Prop) [∀ P, DecidablePred (accept P)]
    (planeOf : ι × ι → PlaneIndex)
    (hι : 2 ≤ Fintype.card ι)
    (hblock : ∀ P, (members P).card = 3)
    (hdesignCard : 6 * Fintype.card PlaneIndex =
      Fintype.card ι * (Fintype.card ι - 1))
    (hassigned : ∀ i j, i ≠ j →
      i ∈ members (planeOf (i, j)) ∧ j ∈ members (planeOf (i, j)))
    (hsound : ∀ P i, i ∈ members P → ∀ j, j ∈ members P →
      accept P i → accept P j → ¬Disjoint (edge i) (edge j)) :
    pairFamilyRejection edge ≤
      2 * threePointIncidenceRejection members accept := by
  let m := Fintype.card ι
  let planeCount := Fintype.card PlaneIndex
  let total := m * (m - 1)
  let incidenceTotal := 3 * planeCount
  let disjointCount := (pairFamilyOrderedDisjointPairs edge).card
  let failureCount := (threePointIncidenceFailures members accept).card
  have hcount : disjointCount ≤ 4 * failureCount :=
    card_orderedDisjointPairs_le_four_mul_threePointIncidenceFailures
      edge members accept planeOf hblock hassigned hsound
  have htotalEq : total = 2 * incidenceTotal := by
    dsimp [total, incidenceTotal, m, planeCount]
    omega
  have htotalPosNat : 0 < total := by
    dsimp [total, m]
    apply Nat.mul_pos
    · omega
    · omega
  have hincidencePosNat : 0 < incidenceTotal := by
    by_contra hzero
    have : incidenceTotal = 0 := by omega
    have : total = 0 := by omega
    omega
  have hincidencePos : (0 : ℝ) < incidenceTotal := by
    exact_mod_cast hincidencePosNat
  have htotalEqReal : (total : ℝ) = 2 * (incidenceTotal : ℝ) := by
    exact_mod_cast htotalEq
  unfold pairFamilyRejection threePointIncidenceRejection
  change (disjointCount : ℝ) / total ≤
    2 * ((failureCount : ℝ) / incidenceTotal)
  rw [htotalEqReal]
  have hcountReal : (disjointCount : ℝ) ≤ 4 * failureCount := by
    exact_mod_cast hcount
  field_simp [ne_of_gt hincidencePos]
  nlinarith

/-- If the edge family has no common point, the incidence rejection is at least
`(m - 3) / (m * (m - 1))`, where `m ≥ 7` is the number of lines.  This follows from the sharp
disjoint-pair count and the factor-two comparison with the pair rejection rate. -/
theorem threePointIncidenceRejection_ge_of_no_common_vertex
    {ι V PlaneIndex : Type*} [Fintype ι] [Fintype V] [Fintype PlaneIndex]
    [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge)
    (members : PlaneIndex → Finset ι)
    (accept : PlaneIndex → ι → Prop) [∀ P, DecidablePred (accept P)]
    (planeOf : ι × ι → PlaneIndex)
    (hι : 7 ≤ Fintype.card ι)
    (hblock : ∀ P, (members P).card = 3)
    (hdesignCard : 6 * Fintype.card PlaneIndex =
      Fintype.card ι * (Fintype.card ι - 1))
    (hassigned : ∀ i j, i ≠ j →
      i ∈ members (planeOf (i, j)) ∧ j ∈ members (planeOf (i, j)))
    (hsound : ∀ P i, i ∈ members P → ∀ j, j ∈ members P →
      accept P i → accept P j → ¬Disjoint (edge i) (edge j))
    (hnoCommon : ¬∃ x, ∀ i, x ∈ edge i) :
    ((Fintype.card ι : ℝ) - 3) /
        (Fintype.card ι * (Fintype.card ι - 1) : ℕ) ≤
      threePointIncidenceRejection members accept := by
  let m := Fintype.card ι
  let planeCount := Fintype.card PlaneIndex
  let total := m * (m - 1)
  let incidenceTotal := 3 * planeCount
  let disjointCount := (pairFamilyOrderedDisjointPairs edge).card
  let failureCount := (threePointIncidenceFailures members accept).card
  have hlower : 2 * (m - 3) ≤ disjointCount :=
    twice_card_sub_three_le_orderedDisjointPairs_of_no_common_vertex
      edge hsize hinjective hι hnoCommon
  have hupper : disjointCount ≤ 4 * failureCount :=
    card_orderedDisjointPairs_le_four_mul_threePointIncidenceFailures
      edge members accept planeOf hblock hassigned hsound
  have hcount : m - 3 ≤ 2 * failureCount := by omega
  have htotalEq : total = 2 * incidenceTotal := by
    dsimp [total, incidenceTotal, m, planeCount]
    omega
  have htotalPosNat : 0 < total := by
    dsimp [total, m]
    apply Nat.mul_pos <;> omega
  have hincidencePosNat : 0 < incidenceTotal := by omega
  have hincidencePos : (0 : ℝ) < incidenceTotal := by
    exact_mod_cast hincidencePosNat
  have htotalEqReal : (total : ℝ) = 2 * (incidenceTotal : ℝ) := by
    exact_mod_cast htotalEq
  unfold threePointIncidenceRejection
  change ((m : ℝ) - 3) / total ≤ (failureCount : ℝ) / incidenceTotal
  rw [htotalEqReal]
  have hcountRealNat : ((m - 3 : ℕ) : ℝ) ≤ ((2 * failureCount : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hcountReal : (m : ℝ) - 3 ≤ 2 * failureCount := by
    rw [← Nat.cast_ofNat, ← Nat.cast_sub (by omega)]
    norm_num at hcountRealNat ⊢
    exact hcountRealNat
  field_simp [ne_of_gt hincidencePos]
  nlinarith

/-- Exact point decoder for three-point incidence systems: if the incidence rejection `δ` is at most
`1/8`, some point lies outside at most a `2δ(m - 1) / (m - 3 - 2δ(m - 1))` fraction of the
edges.  This combines the factor-two pair-rejection comparison with
`exists_vertex_outsideFraction_le_rejection_ratio`. -/
theorem exists_vertex_outsideFraction_le_incidence_ratio
    {ι V PlaneIndex : Type*} [Fintype ι] [Fintype V] [Fintype PlaneIndex]
    [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge)
    (members : PlaneIndex → Finset ι)
    (accept : PlaneIndex → ι → Prop) [∀ P, DecidablePred (accept P)]
    (planeOf : ι × ι → PlaneIndex)
    (hι : 7 ≤ Fintype.card ι)
    (hblock : ∀ P, (members P).card = 3)
    (hdesignCard : 6 * Fintype.card PlaneIndex =
      Fintype.card ι * (Fintype.card ι - 1))
    (hassigned : ∀ i j, i ≠ j →
      i ∈ members (planeOf (i, j)) ∧ j ∈ members (planeOf (i, j)))
    (hsound : ∀ P i, i ∈ members P → ∀ j, j ∈ members P →
      accept P i → accept P j → ¬Disjoint (edge i) (edge j))
    (hrejection : threePointIncidenceRejection members accept ≤ 1 / 8) :
    ∃ x, ((pairFamilyOutsideStar edge x).card : ℝ) / Fintype.card ι ≤
      (2 * threePointIncidenceRejection members accept) *
          ((Fintype.card ι : ℝ) - 1) /
        ((Fintype.card ι : ℝ) - 3 -
          (2 * threePointIncidenceRejection members accept) *
            ((Fintype.card ι : ℝ) - 1)) := by
  classical
  let delta := threePointIncidenceRejection members accept
  let eta := pairFamilyRejection edge
  have hetaNonneg : 0 ≤ eta := by
    unfold eta pairFamilyRejection
    positivity
  have hdeltaNonneg : 0 ≤ delta := by
    unfold delta threePointIncidenceRejection
    positivity
  have heta : eta ≤ 2 * delta :=
    pairFamilyRejection_le_two_mul_threePointIncidenceRejection
      edge members accept planeOf (by omega) hblock hdesignCard hassigned hsound
  have hetaQuarter : eta ≤ 1 / 4 := by
    nlinarith
  obtain ⟨x, hx⟩ := exists_vertex_outsideFraction_le_rejection_ratio
    edge hsize hinjective hι hetaQuarter
  let m := Fintype.card ι
  have hmReal : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hι
  have hdenomDelta :
      0 < (m : ℝ) - 3 - (2 * delta) * ((m : ℝ) - 1) := by
    nlinarith
  have hdenomEta :
      0 < (m : ℝ) - 3 - eta * ((m : ℝ) - 1) := by
    nlinarith
  have hratioMono :
      eta * ((m : ℝ) - 1) /
          ((m : ℝ) - 3 - eta * ((m : ℝ) - 1)) ≤
        (2 * delta) * ((m : ℝ) - 1) /
          ((m : ℝ) - 3 - (2 * delta) * ((m : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hdenomEta hdenomDelta]
    have hscaleNonneg :
        0 ≤ ((m : ℝ) - 1) * ((m : ℝ) - 3) := by
      exact mul_nonneg (by linarith) (by linarith)
    have hscaled :
        eta * (((m : ℝ) - 1) * ((m : ℝ) - 3)) ≤
          (2 * delta) * (((m : ℝ) - 1) * ((m : ℝ) - 3)) :=
      mul_le_mul_of_nonneg_right heta hscaleNonneg
    nlinarith [hscaled]
  refine ⟨x, le_trans hx ?_⟩
  exact hratioMono

/-- Point decoder with the uniform bound: if the incidence rejection `δ` is at most `1/8` and there
are at least seven lines, some point lies outside at most a `5δ` fraction of the edges. -/
theorem exists_vertex_outsideFraction_le_five_mul_incidenceRejection
    {ι V PlaneIndex : Type*} [Fintype ι] [Fintype V] [Fintype PlaneIndex]
    [DecidableEq ι] [DecidableEq V]
    (edge : ι → Finset V) (hsize : ∀ i, (edge i).card = 2)
    (hinjective : Function.Injective edge)
    (members : PlaneIndex → Finset ι)
    (accept : PlaneIndex → ι → Prop) [∀ P, DecidablePred (accept P)]
    (planeOf : ι × ι → PlaneIndex)
    (hι : 7 ≤ Fintype.card ι)
    (hblock : ∀ P, (members P).card = 3)
    (hdesignCard : 6 * Fintype.card PlaneIndex =
      Fintype.card ι * (Fintype.card ι - 1))
    (hassigned : ∀ i j, i ≠ j →
      i ∈ members (planeOf (i, j)) ∧ j ∈ members (planeOf (i, j)))
    (hsound : ∀ P i, i ∈ members P → ∀ j, j ∈ members P →
      accept P i → accept P j → ¬Disjoint (edge i) (edge j))
    (hrejection : threePointIncidenceRejection members accept ≤ 1 / 8) :
    ∃ x, ((pairFamilyOutsideStar edge x).card : ℝ) / Fintype.card ι ≤
      5 * threePointIncidenceRejection members accept := by
  classical
  obtain ⟨x, hx⟩ := exists_vertex_outsideFraction_le_incidence_ratio
    edge hsize hinjective members accept planeOf hι hblock hdesignCard
      hassigned hsound hrejection
  let m := Fintype.card ι
  let delta := threePointIncidenceRejection members accept
  have hmReal : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hι
  have hdeltaNonneg : 0 ≤ delta := by
    unfold delta threePointIncidenceRejection
    positivity
  have hdenom :
      0 < (m : ℝ) - 3 - (2 * delta) * ((m : ℝ) - 1) := by
    nlinarith
  have hratioFive :
      (2 * delta) * ((m : ℝ) - 1) /
          ((m : ℝ) - 3 - (2 * delta) * ((m : ℝ) - 1)) ≤
        5 * delta := by
    apply (div_le_iff₀ hdenom).2
    have hdeltaUpper : delta ≤ 1 / 8 := hrejection
    have hbracket :
        0 ≤ 5 * ((m : ℝ) - 3 - (2 * delta) * ((m : ℝ) - 1)) -
          2 * ((m : ℝ) - 1) := by
      nlinarith
    have hproduct : 0 ≤ delta *
        (5 * ((m : ℝ) - 3 - (2 * delta) * ((m : ℝ) - 1)) -
          2 * ((m : ℝ) - 1)) :=
      mul_nonneg hdeltaNonneg hbracket
    nlinarith [hproduct]
  refine ⟨x, le_trans hx ?_⟩
  exact hratioFive

end

end
end Grassmann.BilinearForms
