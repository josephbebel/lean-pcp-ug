import Slice.LowDegreeTest.Lemma62.Claim65FamilyAgreement

/-!
# TR26-152 Claim 6.5 for an arbitrary matching pair

The matching counterpart of `Slice.LowDegreeTest.Lemma62.Claim65FamilyAgreement`: Claim 6.5 of
TR26-152 for two vertex-disjoint edges `{left₁, right₁}` and `{left₂, right₂}` of a selected
matching. The main result, `claim65_matchingPair_agreement`, says that if `f` is `delta`-close to
both lifted local polynomials on their mismatch fibers, with `delta ≤ 2^{-(2d+6)}`, then the two
lifts agree everywhere on each of the four overlap fibers.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The overlap fiber of the matching pair `{left₁, right₁}`, `{left₂, right₂}`, indexed by
`b c : Fin 2`: the points whose slice part contains `left₁` (if `b = 0`) or `right₁` (if `b = 1`)
and `left₂` (if `c = 0`) or `right₂` (if `c = 1`), and avoids the other two endpoints. It lies in
both edges' mismatch fibers. -/
def claim65_matchingPairOverlapFiber
    {n₁ n : ℕ} (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (b c : Fin 2) : Finset (BooleanCube n₁ × Slice (2 * n) n) :=
  if b = 0 then
    if c = 0 then
      (Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {left₁, left₂} ⊆ T.1 ∧ T.1 ∩ {right₁, right₂} = ∅))
    else
      (Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {left₁, right₂} ⊆ T.1 ∧ T.1 ∩ {right₁, left₂} = ∅))
  else if c = 0 then
    (Finset.univ : Finset (BooleanCube n₁)).product
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => {right₁, left₂} ⊆ T.1 ∧ T.1 ∩ {left₁, right₂} = ∅))
  else
    (Finset.univ : Finset (BooleanCube n₁)).product
      ((Finset.univ : Finset (Slice (2 * n) n)).filter
        (fun T => {right₁, right₂} ⊆ T.1 ∧ T.1 ∩ {left₁, left₂} = ∅))

lemma claim65_matchingPairOverlapFiber_card
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂}) (b c : Fin 2) :
    (claim65_matchingPairOverlapFiber (n₁ := n₁)
      left₁ right₁ left₂ right₂ b c).card =
      2 ^ n₁ * (2 * n - 4).choose (n - 2) := by
  have hcross_not : ∀ x : Fin (2 * n),
      x ∈ ({left₁, right₁} : Finset (Fin (2 * n))) →
        x ∈ ({left₂, right₂} : Finset (Fin (2 * n))) → False := by
    intro x hx₁ hx₂
    exact (Finset.disjoint_left.mp hcross) hx₁ hx₂
  have hleft₁left₂ : left₁ ≠ left₂ := by
    intro h
    subst left₂
    exact hcross_not left₁ (by simp) (by simp)
  have hleft₁right₂ : left₁ ≠ right₂ := by
    intro h
    subst right₂
    exact hcross_not left₁ (by simp) (by simp)
  have hright₁left₂ : right₁ ≠ left₂ := by
    intro h
    subst left₂
    exact hcross_not right₁ (by simp) (by simp)
  have hright₁right₂ : right₁ ≠ right₂ := by
    intro h
    subst right₂
    exact hcross_not right₁ (by simp) (by simp)
  have orientation_card
      (p₁ p₂ q₁ q₂ : Fin (2 * n))
      (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂)
      (hdisjoint : Disjoint ({p₁, p₂} : Finset (Fin (2 * n))) {q₁, q₂}) :
      ((Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {p₁, p₂} ⊆ T.1 ∧ T.1 ∩ {q₁, q₂} = ∅))).card =
        2 ^ n₁ * (2 * n - 4).choose (n - 2) := by
    have hslice := claim65_slice_fixed_membership_card
      (N := 2 * n) (r := n)
      ({p₁, p₂} : Finset (Fin (2 * n))) {q₁, q₂}
      hdisjoint (by simp [hp]; omega)
    have hN : 2 * n - 2 - 2 = 2 * n - 4 := by omega
    rw [Finset.product_eq_sprod, Finset.card_product]
    simp only [Finset.card_univ]
    rw [hslice]
    simp [hp, hq, hN, BooleanCube]
  fin_cases b <;> fin_cases c
  · change
      ((Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {left₁, left₂} ⊆ T.1 ∧
            T.1 ∩ {right₁, right₂} = ∅))).card = _
    apply orientation_card left₁ left₂ right₁ right₂
      hleft₁left₂ hright₁right₂
    rw [Finset.disjoint_left]
    simp [h₁, h₂, hleft₁right₂, Ne.symm hright₁left₂]

  · change
      ((Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {left₁, right₂} ⊆ T.1 ∧
            T.1 ∩ {right₁, left₂} = ∅))).card = _
    apply orientation_card left₁ right₂ right₁ left₂
      hleft₁right₂ hright₁left₂
    rw [Finset.disjoint_left]
    simp [h₁, Ne.symm h₂, hleft₁left₂, Ne.symm hright₁right₂]
  · change
      ((Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {right₁, left₂} ⊆ T.1 ∧
            T.1 ∩ {left₁, right₂} = ∅))).card = _
    apply orientation_card right₁ left₂ left₁ right₂
      hright₁left₂ hleft₁right₂
    rw [Finset.disjoint_left]
    simp [h₂, Ne.symm h₁, hright₁right₂, Ne.symm hleft₁left₂]
  · change
      ((Finset.univ : Finset (BooleanCube n₁)).product
        ((Finset.univ : Finset (Slice (2 * n) n)).filter
          (fun T => {right₁, right₂} ⊆ T.1 ∧
            T.1 ∩ {left₁, left₂} = ∅))).card = _
    apply orientation_card right₁ right₂ left₁ left₂
      hright₁right₂ hleft₁left₂
    rw [Finset.disjoint_left]
    simp [Ne.symm h₁, Ne.symm h₂, hright₁left₂, Ne.symm hleft₁right₂]

lemma claim65_matchingPairOverlapFiber_subset_mismatch
    {n₁ n : ℕ} (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (b c : Fin 2) :
    claim65_matchingPairOverlapFiber (n₁ := n₁)
      left₁ right₁ left₂ right₂ b c ⊆
      claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁ ∩
        claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂ := by
  intro z hz
  rcases z with ⟨x, T⟩
  have excluded_of_inter_empty (u v : Fin (2 * n))
      (h : T.1 ∩ {u, v} = ∅) : u ∉ T.1 ∧ v ∉ T.1 := by
    constructor
    · intro hu
      have hm : u ∈ T.1 ∩ {u, v} := by simp [hu]
      rw [h] at hm
      simp at hm
    · intro hv
      have hm : v ∈ T.1 ∩ {u, v} := by simp [hv]
      rw [h] at hm
      simp at hm
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · rw [claim65_matchingPairOverlapFiber, ite_eq_left hb, ite_eq_left hc] at hz
      simp only [Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hinc, hexc⟩
      have hl₁ : left₁ ∈ T.1 := hinc (by simp)
      have hl₂ : left₂ ∈ T.1 := hinc (by simp)
      have hr := excluded_of_inter_empty right₁ right₂ hexc
      simp [claim65_edgeMismatchFiber, Finset.product_eq_sprod,
        hl₁, hl₂, hr.1, hr.2]
    · rw [claim65_matchingPairOverlapFiber, ite_eq_left hb, ite_eq_right hc] at hz
      simp only [Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hinc, hexc⟩
      have hl₁ : left₁ ∈ T.1 := hinc (by simp)
      have hr₂ : right₂ ∈ T.1 := hinc (by simp)
      have hr := excluded_of_inter_empty right₁ left₂ hexc
      simp [claim65_edgeMismatchFiber, Finset.product_eq_sprod,
        hl₁, hr₂, hr.1, hr.2]
  · by_cases hc : c = 0
    · rw [claim65_matchingPairOverlapFiber, ite_eq_right hb, ite_eq_left hc] at hz
      simp only [Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hinc, hexc⟩
      have hr₁ : right₁ ∈ T.1 := hinc (by simp)
      have hl₂ : left₂ ∈ T.1 := hinc (by simp)
      have hr := excluded_of_inter_empty left₁ right₂ hexc
      simp [claim65_edgeMismatchFiber, Finset.product_eq_sprod,
        hr₁, hl₂, hr.1, hr.2]
    · rw [claim65_matchingPairOverlapFiber, ite_eq_right hb, ite_eq_right hc] at hz
      simp only [Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hinc, hexc⟩
      have hr₁ : right₁ ∈ T.1 := hinc (by simp)
      have hr₂ : right₂ ∈ T.1 := hinc (by simp)
      have hr := excluded_of_inter_empty left₁ left₂ hexc
      simp [claim65_edgeMismatchFiber, Finset.product_eq_sprod,
        hr₁, hr₂, hr.1, hr.2]

/-- Each edge mismatch fiber has at most `8` times as many points as a matching overlap fiber. -/
lemma claim65_edgeMismatchFiber_card_le_eight_matchingPair
    {n₁ n : ℕ} (hn : 2 ≤ n)
    (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂}) (b c : Fin 2) :
    (claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁).card ≤
      8 * (claim65_matchingPairOverlapFiber (n₁ := n₁)
        left₁ right₁ left₂ right₂ b c).card := by
  rw [claim65_edgeMismatchFiber_card left₁ right₁ h₁,
    claim65_matchingPairOverlapFiber_card
      hn left₁ right₁ left₂ right₂ h₁ h₂ hcross b c]
  have hchoose := claim65_matching_choose_four_bound hn
  calc
    2 ^ n₁ * (2 * (2 * n - 2).choose (n - 1)) =
        (2 ^ n₁ * 2) * (2 * n - 2).choose (n - 1) := by ring
    _ ≤ (2 ^ n₁ * 2) * (4 * (2 * n - 4).choose (n - 2)) :=
      Nat.mul_le_mul_left _ hchoose
    _ = 8 * (2 ^ n₁ * (2 * n - 4).choose (n - 2)) := by ring

/-- If `f` disagrees with `q₁` and `q₂` on at most a `delta` fraction of the respective mismatch
fibers, then `q₁` and `q₂` disagree on at most a `16 * delta` fraction of each matching overlap
fiber. -/
lemma claim65_matchingPair_overlap_disagreement_card_le
    {n₁ n : ℕ} {G : Type*}
    (hn : 2 ≤ n) (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂})
    (b c : Fin 2) (delta : ℝ)
    (f q₁ q₂ : BooleanCube n₁ × Slice (2 * n) n → G)
    (hbad₁ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁).filter
        (fun z => f z ≠ q₁ z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁).card)
    (hbad₂ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂).filter
        (fun z => f z ≠ q₂ z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂).card)
    (hdelta : 0 ≤ delta) :
    (((claim65_matchingPairOverlapFiber (n₁ := n₁)
      left₁ right₁ left₂ right₂ b c).filter
      (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
      16 * delta *
        (claim65_matchingPairOverlapFiber (n₁ := n₁)
          left₁ right₁ left₂ right₂ b c).card := by
  let E := claim65_matchingPairOverlapFiber (n₁ := n₁)
    left₁ right₁ left₂ right₂ b c
  let S₁ := claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁
  let S₂ := claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂
  have hsub := claim65_matchingPairOverlapFiber_subset_mismatch
    (n₁ := n₁) left₁ right₁ left₂ right₂ b c
  have hES₁ : E ⊆ S₁ := by
    intro z hz
    exact (Finset.mem_inter.mp (hsub hz)).1
  have hES₂ : E ⊆ S₂ := by
    intro z hz
    exact (Finset.mem_inter.mp (hsub hz)).2
  have hS₁ : (S₁.card : ℝ) ≤ 8 * (E.card : ℝ) := by
    exact_mod_cast claim65_edgeMismatchFiber_card_le_eight_matchingPair
      hn left₁ right₁ left₂ right₂ h₁ h₂ hcross b c
  have hS₂ : (S₂.card : ℝ) ≤ 8 * (E.card : ℝ) := by
    have hS₂nat : S₂.card ≤ 8 * E.card := by
      dsimp [S₂, E]
      rw [claim65_edgeMismatchFiber_card left₂ right₂ h₂,
        claim65_matchingPairOverlapFiber_card
          hn left₁ right₁ left₂ right₂ h₁ h₂ hcross b c]
      have hchoose := claim65_matching_choose_four_bound hn
      calc
        2 ^ n₁ * (2 * (2 * n - 2).choose (n - 1)) =
            (2 ^ n₁ * 2) * (2 * n - 2).choose (n - 1) := by ring
        _ ≤ (2 ^ n₁ * 2) * (4 * (2 * n - 4).choose (n - 2)) :=
          Nat.mul_le_mul_left _ hchoose
        _ = 8 * (2 ^ n₁ * (2 * n - 4).choose (n - 2)) := by ring
    exact_mod_cast hS₂nat
  have hmain := claim65_overlap_disagreement_card_le
    (E := E) (H := E) (S₁ := S₁) (S₂ := S₂)
    (f := f) (q₁ := q₁) (q₂ := q₂)
    (hEH := Finset.Subset.rfl) (hHS₁ := hES₁) (hHS₂ := hES₂)
    (kappa := 1) (eta := 8) (delta := delta)
    (heta := by norm_num) (hdelta := hdelta)
    (hH := by norm_num) (hS₁ := hS₁) (hS₂ := hS₂)
    (hbad₁ := by simpa [S₁] using hbad₁)
    (hbad₂ := by simpa [S₂] using hbad₂)
  calc
    (((claim65_matchingPairOverlapFiber (n₁ := n₁)
      left₁ right₁ left₂ right₂ b c).filter
      (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        2 * 1 * 8 * delta *
          (claim65_matchingPairOverlapFiber (n₁ := n₁)
            left₁ right₁ left₂ right₂ b c).card := by
      simpa [E] using hmain
    _ = 16 * delta *
        (claim65_matchingPairOverlapFiber (n₁ := n₁)
          left₁ right₁ left₂ right₂ b c).card := by ring

/-- Distance lemma on a matching overlap fiber: if the lifts of two polynomials `p`, `q` of degree
at most `d` disagree somewhere on the overlap fiber, they disagree on at least a `2^{-2d}`
fraction of it. -/
lemma claim65_matchingPair_disagreement_prob_ge
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4)
    (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂}) (b c : Fin 2)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hne :
      ((claim65_matchingPairOverlapFiber (n₁ := n₁)
        left₁ right₁ left₂ right₂ b c).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p z ≠
            claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q z)).Nonempty) :
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((claim65_matchingPairOverlapFiber (n₁ := n₁)
        left₁ right₁ left₂ right₂ b c).filter
        (fun z : BooleanCube n₁ × Slice (2 * n) n =>
          claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p z ≠
            claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q z)).card : ℚ) /
        ((claim65_matchingPairOverlapFiber (n₁ := n₁)
          left₁ right₁ left₂ right₂ b c).card : ℚ) := by
  classical
  have hcross_not : ∀ x : Fin (2 * n),
      x ∈ ({left₁, right₁} : Finset (Fin (2 * n))) →
        x ∈ ({left₂, right₂} : Finset (Fin (2 * n))) → False := by
    intro x hx₁ hx₂
    exact (Finset.disjoint_left.mp hcross) hx₁ hx₂
  have hleft₁left₂ : left₁ ≠ left₂ := by
    intro h
    subst left₂
    exact hcross_not left₁ (by simp) (by simp)
  have hleft₁right₂ : left₁ ≠ right₂ := by
    intro h
    subst right₂
    exact hcross_not left₁ (by simp) (by simp)
  have hright₁left₂ : right₁ ≠ left₂ := by
    intro h
    subst left₂
    exact hcross_not right₁ (by simp) (by simp)
  have hright₁right₂ : right₁ ≠ right₂ := by
    intro h
    subst right₂
    exact hcross_not right₁ (by simp) (by simp)
  let pset : Finset (Fin (2 * n)) :=
    if b = 0 then
      if c = 0 then {left₁, left₂} else {left₁, right₂}
    else if c = 0 then {right₁, left₂} else {right₁, right₂}
  let qset : Finset (Fin (2 * n)) :=
    if b = 0 then
      if c = 0 then {right₁, right₂} else {right₁, left₂}
    else if c = 0 then {left₁, right₂} else {left₁, left₂}
  have hdisjoint : Disjoint pset qset := by
    dsimp [pset, qset]
    fin_cases b <;> fin_cases c <;> rw [Finset.disjoint_left]
    all_goals
      simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂,
        hleft₁left₂, hleft₁right₂, hright₁left₂, hright₁right₂,
        Ne.symm hleft₁left₂, Ne.symm hleft₁right₂,
        Ne.symm hright₁left₂, Ne.symm hright₁right₂]
  have hcard : (fixedEndpointResidual pset qset).card = 2 * n - 4 := by
    rw [fixedEndpointResidual_card _ _ hdisjoint]
    fin_cases b <;> fin_cases c
    all_goals
      simp [pset, qset, hleft₁left₂, hleft₁right₂,
        hright₁left₂, hright₁right₂]
      omega
  have hpr : pset.card + (n - 2) = n := by
    fin_cases b <;> fin_cases c
    all_goals
      simp [pset, hleft₁left₂, hleft₁right₂,
        hright₁left₂, hright₁right₂]
      omega
  have hs : n - 2 = (2 * n - 4) / 2 := by omega
  let bit₁ : Bool := if b = 0 then true else false
  let bit₂ : Bool := if c = 0 then true else false
  let e :
      BooleanCube n₁ × Slice (2 * n - 4) (n - 2) ≃
        {z : BooleanCube n₁ × Slice (2 * n) n //
          fixedEndpointFiberPredicate pset qset z.2} :=
    productSubtypeFiberEquiv
      (fixedEndpointSliceEquiv pset qset hdisjoint hcard hpr)
      (fun _ => Iff.rfl)
  let bad : BooleanCube n₁ × Slice (2 * n) n → Prop :=
    fun z =>
      claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p z ≠
        claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q z
  let evalP : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → G :=
    fun z => GroupPolynomial.eval p
      (fun w => claim65_fixedEndpointEdgeCoordinate left₁ right₁
        pset qset hdisjoint hcard hpr bit₁ w.1 w.2) z
  let evalQ : BooleanCube n₁ × Slice (2 * n - 4) (n - 2) → G :=
    fun z => GroupPolynomial.eval q
      (fun w => claim65_fixedEndpointEdgeCoordinate left₂ right₂
        pset qset hdisjoint hcard hpr bit₂ w.1 w.2) z
  have hiff : ∀ z, bad (e z).1 ↔ evalP z ≠ evalQ z := by
    intro z
    have hmap : (e z).1 =
        (z.1, fixedEndpointSliceMap pset qset hdisjoint hcard hpr z.2) := by
      rfl
    rw [hmap]
    dsimp [bad, evalP, evalQ]
    rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
      left₁ right₁ h₁ pset qset hdisjoint hcard hpr
      (by omega) bit₁
      (by fin_cases b <;> fin_cases c <;> simp [bit₁, pset])
      (by fin_cases b <;> fin_cases c <;> simp [bit₁, qset])
      (by fin_cases b <;> fin_cases c <;> simp [bit₁, qset])
      (by fin_cases b <;> fin_cases c <;> simp [bit₁, pset])
      z.1 z.2 p]
    rw [claim65_edgePolynomialLift_on_fixedEndpointSliceMap_of_bit
      left₂ right₂ h₂ pset qset hdisjoint hcard hpr
      (by omega) bit₂
      (by fin_cases b <;> fin_cases c <;> simp [bit₂, pset])
      (by fin_cases b <;> fin_cases c <;> simp [bit₂, qset])
      (by fin_cases b <;> fin_cases c <;> simp [bit₂, qset])
      (by fin_cases b <;> fin_cases c <;> simp [bit₂, pset])
      z.1 z.2 q]
  have hcarrier : ∀ z,
      fixedEndpointFiberPredicate pset qset z.2 ↔
        z ∈ claim65_matchingPairOverlapFiber (n₁ := n₁)
          left₁ right₁ left₂ right₂ b c := by
    intro z
    rcases z with ⟨x, T⟩
    fin_cases b <;> fin_cases c <;>
      simp [claim65_matchingPairOverlapFiber, pset, qset,
        Finset.product_eq_sprod, fixedEndpointFiberPredicate]
  have filter_card_eq_of_equiv
      {β : Type} [Fintype β] [DecidableEq β]
      (E : Finset (BooleanCube n₁ × Slice (2 * n) n))
      (carrier : BooleanCube n₁ × Slice (2 * n) n → Prop)
      (e' : β ≃ {z : BooleanCube n₁ × Slice (2 * n) n // carrier z})
      (hcarrier' : ∀ z, carrier z ↔ z ∈ E) :
      (E.filter bad).card =
        ((Finset.univ : Finset β).filter (fun z => bad (e' z).1)).card := by
    let ef :
        {z : β // bad (e' z).1} ≃
          {z : BooleanCube n₁ × Slice (2 * n) n // z ∈ E.filter bad} :=
      { toFun := fun z =>
          ⟨(e' z.1).1, Finset.mem_filter.mpr
            ⟨(hcarrier' _).mp (e' z.1).property, z.property⟩⟩
        invFun := fun z =>
          ⟨e'.symm ⟨z.1, (hcarrier' _).mpr (Finset.mem_filter.mp z.property).1⟩,
            by simpa using (Finset.mem_filter.mp z.property).2⟩
        left_inv := by
          intro z
          apply Subtype.ext
          simp
        right_inv := by
          intro z
          apply Subtype.ext
          change (e' (e'.symm ⟨z.1, _⟩)).1 = z.1
          exact congrArg Subtype.val (e'.apply_symm_apply ⟨z.1, _⟩) }
    calc
      (E.filter bad).card =
          Fintype.card {z // z ∈ E.filter bad} := (Fintype.card_coe _).symm
      _ = Fintype.card {z : β // bad (e' z).1} :=
        (Fintype.card_congr ef).symm
      _ = ((Finset.univ : Finset β).filter
          (fun z => bad (e' z).1)).card := by
        rw [Fintype.card_subtype]
  have hcard_eq :
      ((claim65_matchingPairOverlapFiber (n₁ := n₁)
        left₁ right₁ left₂ right₂ b c).filter bad).card =
        ((Finset.univ : Finset
          (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card := by
    calc
      _ = ((Finset.univ : Finset
            (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
            (fun z => bad (e z).1)).card := by
        exact filter_card_eq_of_equiv _ _ e hcarrier
      _ = _ := by
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro z hz
        exact hiff z
  have hres_ne : ∃ z, evalP z ≠ evalQ z := by
    have hpos : 0 < ((Finset.univ : Finset
        (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
        (fun z => evalP z ≠ evalQ z)).card := by
      rw [← hcard_eq]
      exact Finset.card_pos.mpr (by simpa [bad] using hne)
    rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  have hlower := claim65_fixedEndpoint_pair_disagreement_prob_ge
    left₁ right₁ left₂ right₂ pset qset hdisjoint hcard hpr hs hN
    bit₁ bit₂ p q hp hq hres_ne
  have hden :
      Fintype.card (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)) =
        (claim65_matchingPairOverlapFiber (n₁ := n₁)
          left₁ right₁ left₂ right₂ b c).card := by
    calc
      _ = Fintype.card
          {z : BooleanCube n₁ × Slice (2 * n) n //
            fixedEndpointFiberPredicate pset qset z.2} :=
        Fintype.card_congr e
      _ = _ := by
        rw [Fintype.card_subtype]
        apply congrArg Finset.card
        ext z
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and]
          using hcarrier z
  simpa [bad] using (show
    (1 / 2 : ℚ) ^ (2 * d) ≤
      (((claim65_matchingPairOverlapFiber (n₁ := n₁)
        left₁ right₁ left₂ right₂ b c).filter bad).card : ℚ) /
        ((claim65_matchingPairOverlapFiber (n₁ := n₁)
          left₁ right₁ left₂ right₂ b c).card : ℚ) by
    calc
      _ ≤ (((Finset.univ : Finset
          (BooleanCube n₁ × Slice (2 * n - 4) (n - 2))).filter
          (fun z => evalP z ≠ evalQ z)).card : ℚ) /
          (Fintype.card
            (BooleanCube n₁ × Slice (2 * n - 4) (n - 2)) : ℚ) := hlower
      _ = _ := by rw [hcard_eq, hden])

/-- Claim 6.5 for a matching pair: if `f` is `delta`-close, with `0 ≤ delta ≤ 2^{-(2d+6)}`, to the
lifts of the degree-`d` polynomials `p` and `q` on the mismatch fibers of two disjoint edges, then
the two lifts agree on every point of the overlap fiber indexed by `b c`. -/
lemma claim65_matchingPair_agreement
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n) (hN : 2 * d ≤ 2 * n - 4)
    (left₁ right₁ left₂ right₂ : Fin (2 * n))
    (h₁ : left₁ ≠ right₁) (h₂ : left₂ ≠ right₂)
    (hcross : Disjoint ({left₁, right₁} : Finset (Fin (2 * n)))
      {left₂, right₂}) (b c : Fin 2) (delta : ℝ)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (hdelta_nonneg : 0 ≤ delta)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p q : GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hbad₁ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) left₁ right₁).card)
    (hbad₂ :
      (((claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q z)).card :
        ℝ) ≤
      delta * (claim65_edgeMismatchFiber (n₁ := n₁) left₂ right₂).card) :
    (claim65_matchingPairOverlapFiber (n₁ := n₁)
      left₁ right₁ left₂ right₂ b c).filter
      (fun z : BooleanCube n₁ × Slice (2 * n) n =>
        claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p z ≠
          claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q z) = ∅ := by
  classical
  let E := claim65_matchingPairOverlapFiber (n₁ := n₁)
    left₁ right₁ left₂ right₂ b c
  let q₁ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z => claim65_edgePolynomialLift left₁ right₁ h₁ (by omega) p z
  let q₂ : BooleanCube n₁ × Slice (2 * n) n → G :=
    fun z => claim65_edgePolynomialLift left₂ right₂ h₂ (by omega) q z
  have hE : 0 < E.card := by
    dsimp [E]
    rw [claim65_matchingPairOverlapFiber_card
      hn left₁ right₁ left₂ right₂ h₁ h₂ hcross b c]
    have hchoose : 0 < (2 * n - 4).choose (n - 2) :=
      Nat.choose_pos (by omega)
    positivity
  have hupper :
      ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) ≤
        16 * delta * (E.card : ℝ) := by
    dsimp [E]
    exact claim65_matchingPair_overlap_disagreement_card_le
      hn left₁ right₁ left₂ right₂ h₁ h₂ hcross b c delta f q₁ q₂
      (by simpa [q₁] using hbad₁)
      (by simpa [q₂] using hbad₂)
      hdelta_nonneg
  have hlower :
      ∀ _hbad : (E.filter (fun z => q₁ z ≠ q₂ z)).Nonempty,
        (1 / 2 : ℝ) ^ (2 * d) ≤
          ((E.filter (fun z => q₁ z ≠ q₂ z)).card : ℝ) /
            (E.card : ℝ) := by
    intro hbad
    have hbad' :
        (claim65_matchingPairOverlapFiber (n₁ := n₁)
          left₁ right₁ left₂ right₂ b c).filter
          (fun z => q₁ z ≠ q₂ z) |>.Nonempty := by
      simpa [E] using hbad
    have hrat := claim65_matchingPair_disagreement_prob_ge
      hn hN left₁ right₁ left₂ right₂ h₁ h₂ hcross b c p q hp hq
      (by simpa [q₁, q₂] using hbad')
    have hrat' :
        ((1 / 2 : ℚ) : ℝ) ^ (2 * d) ≤
          ((((claim65_matchingPairOverlapFiber (n₁ := n₁)
            left₁ right₁ left₂ right₂ b c).filter
            (fun z => q₁ z ≠ q₂ z)).card : ℚ) /
            ((claim65_matchingPairOverlapFiber (n₁ := n₁)
              left₁ right₁ left₂ right₂ b c).card : ℚ) : ℝ) := by
      exact_mod_cast hrat
    norm_num at hrat'
    simpa [E] using hrat'
  have hexact := claim65_exact_agreement_of_card_upper_and_distance_lower
    E q₁ q₂ d delta hE hdelta hupper hlower
  simpa [E, q₁, q₂] using hexact

end

end Slice.LowDegreeTest
