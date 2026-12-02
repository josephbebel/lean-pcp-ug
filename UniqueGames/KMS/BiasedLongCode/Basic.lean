import Grassmann.Subspace.LocalFun

/-!
# Biased Long Code projection lemmas (KMS, Lemmas B.3 and B.4)

Appendix B of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann Graphs*,
uses two lemmas about families of subsets of an alphabet `Σ` with a 2-to-1 map `π : Σ → Γ`.
Lemma B.3 (`aux_1`): projecting a family through `π` does not decrease its biased weight when the
bias `q` is replaced by `1 - (1-q)²`. Lemma B.4 (`aux_2`): two families of `q`-weight greater
than `1/2`, for `q = 1 - 1/√2`, contain members with disjoint projections.

Enumerating each fiber of `π` by `Fin 2` identifies `Σ` with `Γ × Fin 2`, so a subset of `Σ` is
a function `Γ → Fin 2 → Bool`. This keeps the independent choices in each fiber explicit and lets
the product measure factor as a product of finite sums.
-/

noncomputable section

namespace UniqueGames.KMS.BiasedLongCode

open scoped BigOperators

/-- All Boolean assignments on the two-point fibers over `Γ`. -/
def allTwoFiberAssignments {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    Finset (Γ → Fin 2 → Bool) :=
  Fintype.piFinset (fun _ : Γ =>
    Fintype.piFinset (fun _ : Fin 2 => (Finset.univ : Finset Bool)))

/-- The `q`-biased mass of a Boolean assignment on `Γ × Fin 2`. -/
def twoFiberWeight {Γ : Type*} [Fintype Γ] (q : ℝ) (f : Γ → Fin 2 → Bool) : ℝ :=
  ∏ g, ∏ i, if f g i then q else 1 - q

/-- The biased mass of an assignment on the projected alphabet `Γ`. -/
def projectedWeight {Γ : Type*} [Fintype Γ] (p : ℝ) (h : Γ → Bool) : ℝ :=
  ∏ g, if h g then p else 1 - p

/-- Projection of a subset of `Γ × Fin 2` to its first-coordinate support. -/
def projectTwoFiber {Γ : Type*} (f : Γ → Fin 2 → Bool) : Γ → Bool :=
  fun g => f g 0 || f g 1

/-- The biased weight of a family of subsets on `Γ × Fin 2`. -/
def familyWeight {Γ : Type*} [Fintype Γ] (q : ℝ)
    (𝓕 : Finset (Γ → Fin 2 → Bool)) : ℝ :=
  ∑ f ∈ 𝓕, twoFiberWeight q f

/-- The family obtained by projecting every member to `Γ`. -/
noncomputable def projectedFamily {Γ : Type*} [DecidableEq Γ]
    [DecidableEq (Γ → Bool)] (𝓕 : Finset (Γ → Fin 2 → Bool)) : Finset (Γ → Bool) := by
  exact 𝓕.image projectTwoFiber

open Classical in
-- The two Boolean choices in one fiber have total masses `(1-q)²` and `1-(1-q)²`, according as
-- the projected bit is false or true.
lemma pairMass (q : ℝ) (b : Bool) :
    (∑ a : Fin 2 → Bool,
      if (a 0 || a 1) = b then
        ∏ i, if a i then q else 1 - q
      else 0) =
      if b then 1 - (1 - q)^2 else (1 - q)^2 := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool)
    (fun a =>
      if (a 0 || a 1) = b then
        ∏ i, if a i then q else 1 - q
      else 0)
    (fun ab =>
      if (ab.1 || ab.2) = b then
        (if ab.1 then q else 1 - q) * (if ab.2 then q else 1 - q)
      else 0)]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases hb : b
    · simp [hb, pow_two]
      ring
    · simp [hb, pow_two]
  · intro a
    simp [finTwoArrowEquiv]

open Classical in
/- The sum over independent fiber choices factors into a product of sums. -/
lemma sum_if_forall_eq_prod_sum_finset {Γ A : Type*} [Fintype Γ] [DecidableEq Γ]
    (sA : Finset A) (P : Γ → A → Prop) (w : Γ → A → ℝ) :
    (∑ f ∈ Fintype.piFinset (fun _ : Γ => sA),
        if (∀ g, P g (f g)) then ∏ g, w g (f g) else 0) =
      ∏ g, ∑ a ∈ sA, if P g a then w g a else 0 := by
  calc
    (∑ f ∈ Fintype.piFinset (fun _ : Γ => sA),
        if (∀ g, P g (f g)) then ∏ g, w g (f g) else 0) =
        ∑ f ∈ Fintype.piFinset (fun _ : Γ => sA),
          ∏ g, if P g (f g) then w g (f g) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : ∀ g, P g (f g)
      · simp [h]
      · rw [ite_eq_right h]
        obtain ⟨g, hg⟩ := not_forall.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ g)]
        simp [hg]
    _ = ∏ g, ∑ a ∈ sA, if P g a then w g a else 0 := by
      exact Finset.sum_prod_piFinset sA (fun g a => if P g a then w g a else 0)

open Classical in
/- The mass of one complete projection fiber. -/
lemma completeFiberWeight {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    [DecidableEq (Γ → Bool)] (q : ℝ) (h : Γ → Bool) :
    (∑ f ∈ allTwoFiberAssignments,
      if projectTwoFiber f = h then twoFiberWeight q f else 0) =
      projectedWeight (1 - (1 - q)^2) h := by
  have hfun (f : Γ → Fin 2 → Bool) :
      projectTwoFiber f = h ↔ ∀ g, projectTwoFiber f g = h g := by
    constructor
    · intro hf g
      simpa using congrFun hf g
    · intro hf
      funext g
      exact hf g
  simp_rw [hfun]
  simp only [allTwoFiberAssignments, twoFiberWeight]
  calc
    _ = ∏ g, ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 => (Finset.univ : Finset Bool)),
        if (a 0 || a 1) = h g then ∏ i, if a i then q else 1 - q else 0 := by
      simpa [projectTwoFiber] using
        (sum_if_forall_eq_prod_sum_finset
          (sA := Fintype.piFinset (fun _ : Fin 2 => (Finset.univ : Finset Bool)))
          (P := fun g a => (a 0 || a 1) = h g)
          (w := fun _ a => ∏ i, if a i then q else 1 - q))
    _ = ∏ g, if h g then 1 - (1 - q)^2 else (1 - q)^2 := by
      apply Finset.prod_congr rfl
      intro g _
      simpa only [Fintype.piFinset_univ] using pairMass q (h g)
    _ = projectedWeight (1 - (1 - q)^2) h := by
      simp [projectedWeight]

open Classical in
/-- **KMS, Lemma B.3.** Projecting a family of subsets of `Γ × Fin 2` to `Γ` does not decrease its
biased weight after replacing `q` by `1 - (1-q)²`: for `0 < q < 1`,
`μ_q(𝓕) ≤ μ_{1-(1-q)²}(π(𝓕))`.

The fiber enumeration `Γ × Fin 2` stands for the paper's 2-to-1 map `π : Σ → Γ`. -/
theorem aux_1 {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq (Γ → Bool)]
    (𝓕 : Finset (Γ → Fin 2 → Bool)) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    familyWeight q 𝓕 ≤
      ∑ h ∈ projectedFamily 𝓕, projectedWeight (1 - (1 - q)^2) h := by
  have hmaps : ∀ f ∈ 𝓕, projectTwoFiber f ∈ projectedFamily 𝓕 := by
    intro f hf
    exact Finset.mem_image.2 ⟨f, hf, rfl⟩
  have hpartition := Finset.sum_fiberwise_of_maps_to
    (s := 𝓕) (t := projectedFamily 𝓕) (g := projectTwoFiber)
    (fun f hf => hmaps f hf) (fun f => twoFiberWeight q f)
  have hweight : ∀ f : Γ → Fin 2 → Bool, 0 ≤ twoFiberWeight q f := by
    intro f
    unfold twoFiberWeight
    positivity
  have hsub : 𝓕 ⊆ allTwoFiberAssignments := by
    intro f _
    simp [allTwoFiberAssignments]
  rw [familyWeight]
  calc
    (∑ f ∈ 𝓕, twoFiberWeight q f) =
        ∑ h ∈ projectedFamily 𝓕,
          ∑ f ∈ 𝓕 with projectTwoFiber f = h, twoFiberWeight q f := hpartition.symm
    _ ≤ ∑ h ∈ projectedFamily 𝓕,
          ∑ f ∈ allTwoFiberAssignments,
            if projectTwoFiber f = h then twoFiberWeight q f else 0 := by
      apply Finset.sum_le_sum
      intro h _
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun f _ _ => by
          by_cases hp : projectTwoFiber f = h
          · simp [hp, hweight f]
          · simp [hp])
    _ = ∑ h ∈ projectedFamily 𝓕, projectedWeight (1 - (1 - q)^2) h := by
      apply Finset.sum_congr rfl
      intro h _
      simpa using completeFiberWeight q h

/-! ## KMS, Lemma B.4 -/

/-- Complement every projected Boolean assignment. -/
def complementAssignment {Γ : Type*} (h : Γ → Bool) : Γ → Bool :=
  fun g => !h g

/-- Complementation is an involution on projected assignments. -/
lemma complementAssignment_involutive {Γ : Type*} (h : Γ → Bool) :
    complementAssignment (complementAssignment h) = h := by
  funext g
  simp [complementAssignment]

/-- Complementation is injective on projected assignments. -/
lemma complementAssignment_injective {Γ : Type*} :
    Function.Injective (@complementAssignment Γ) := by
  intro h₁ h₂ heq
  calc
    h₁ = complementAssignment (complementAssignment h₁) :=
      (complementAssignment_involutive h₁).symm
    _ = complementAssignment (complementAssignment h₂) :=
      congrArg (@complementAssignment Γ) heq
    _ = h₂ := complementAssignment_involutive h₂

/-- Two families of assignments `Γ → Bool`, each containing more than half of the Boolean cube,
contain a complementary pair. This is the counting step in the proof of KMS Lemma B.4. -/
lemma existsComplementPairOfCardGtHalf
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq (Γ → Bool)]
    (A B : Finset (Γ → Bool))
    (hA : 2 * A.card > (Finset.univ : Finset (Γ → Bool)).card)
    (hB : 2 * B.card > (Finset.univ : Finset (Γ → Bool)).card) :
    ∃ h ∈ A, complementAssignment h ∈ B := by
  by_contra! hnone
  let C := B.image complementAssignment
  have hCcard : C.card = B.card := by
    exact Finset.card_image_of_injective B complementAssignment_injective
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro h ha hC
    obtain ⟨h', hb, heq⟩ := Finset.mem_image.1 hC
    have hcomp : complementAssignment h = h' := by
      calc
        complementAssignment h =
            complementAssignment (complementAssignment h') := by rw [heq]
        _ = h' := complementAssignment_involutive h'
    have hno := hnone h ha
    rw [hcomp] at hno
    exact hno hb
  have hsum : A.card + C.card ≤ (Finset.univ : Finset (Γ → Bool)).card := by
    calc
      A.card + C.card = (A ∪ C).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Γ → Bool)).card :=
        Finset.card_le_card (Finset.subset_univ _)
  have hsum' : A.card + B.card ≤ (Finset.univ : Finset (Γ → Bool)).card := by
    simpa [hCcard] using hsum
  omega

/-- Every projected assignment has the same weight at bias `1/2`. -/
lemma projectedWeightAtHalf {Γ : Type*} [Fintype Γ] (h : Γ → Bool) :
    projectedWeight (1 / 2 : ℝ) h = 1 / (2 : ℝ) ^ Fintype.card Γ := by
  unfold projectedWeight
  have hfactor : ∀ g : Γ,
      (if h g then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
    intro g
    by_cases hg : h g = true
    · simp [hg]
    · simp [hg]
      norm_num
  simp_rw [hfactor]
  simp

/-- The uniform projected mass is the cardinality divided by the cube size. -/
lemma projectedFamilySumAtHalf
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq (Γ → Bool)]
    (𝓕 : Finset (Γ → Fin 2 → Bool)) :
    (∑ h ∈ projectedFamily 𝓕, projectedWeight (1 / 2 : ℝ) h) =
      ((projectedFamily 𝓕).card : ℝ) / (2 : ℝ) ^ Fintype.card Γ := by
  calc
    (∑ h ∈ projectedFamily 𝓕, projectedWeight (1 / 2 : ℝ) h) =
        ∑ h ∈ projectedFamily 𝓕, 1 / (2 : ℝ) ^ Fintype.card Γ := by
      apply Finset.sum_congr rfl
      intro h _
      exact projectedWeightAtHalf h
    _ = ((projectedFamily 𝓕).card : ℝ) *
        (1 / (2 : ℝ) ^ Fintype.card Γ) := by
      simp
    _ = ((projectedFamily 𝓕).card : ℝ) / (2 : ℝ) ^ Fintype.card Γ := by
      ring

/-- Strictly more than half of the uniform projected mass gives a strict
cardinality majority of the Boolean cube. -/
lemma projectedFamilyCardGtHalf
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq (Γ → Bool)]
    (𝓕 : Finset (Γ → Fin 2 → Bool))
    (hproj : (1 / 2 : ℝ) <
      ∑ h ∈ projectedFamily 𝓕, projectedWeight (1 / 2 : ℝ) h) :
    2 * (projectedFamily 𝓕).card >
      (Finset.univ : Finset (Γ → Bool)).card := by
  have hsum := projectedFamilySumAtHalf 𝓕
  rw [hsum] at hproj
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card Γ := by positivity
  have hcross :
      (1 / 2 : ℝ) * (2 : ℝ) ^ Fintype.card Γ <
        (projectedFamily 𝓕).card :=
    (lt_div_iff₀ hpowpos).mp hproj
  have hcardReal :
      (2 : ℝ) * (projectedFamily 𝓕).card >
        (2 : ℝ) ^ Fintype.card Γ := by
    nlinarith
  have hcardNat :
      2 * (projectedFamily 𝓕).card > 2 ^ Fintype.card Γ := by
    exact_mod_cast hcardReal
  simpa using hcardNat

/-- **KMS, Lemma B.4.** For `q = 1 - 1/√2`, two families of subsets of `Γ × Fin 2`, each of
`q`-weight greater than `1/2`, contain members `f ∈ 𝓕`, `f' ∈ 𝓕'` whose projections to `Γ` are
disjoint. -/
theorem aux_2
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq (Γ → Bool)]
    (𝓕 𝓕' : Finset (Γ → Fin 2 → Bool))
    (h𝓕 : (1 / 2 : ℝ) <
      familyWeight (1 - 1 / Real.sqrt 2) 𝓕)
    (h𝓕' : (1 / 2 : ℝ) <
      familyWeight (1 - 1 / Real.sqrt 2) 𝓕') :
    ∃ f ∈ 𝓕, ∃ f' ∈ 𝓕',
      ∀ g, projectTwoFiber f g = true →
        projectTwoFiber f' g = false := by
  let q : ℝ := 1 - 1 / Real.sqrt 2
  have h𝓕q : (1 / 2 : ℝ) < familyWeight q 𝓕 := by
    simpa [q] using h𝓕
  have h𝓕q' : (1 / 2 : ℝ) < familyWeight q 𝓕' := by
    simpa [q] using h𝓕'
  have hq0 : 0 < q := by
    dsimp [q]
    have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
      Real.sq_sqrt (by norm_num)
    have hsqrt_gt_one : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith
    rw [sub_pos]
    rw [div_lt_iff₀ hsqrtpos]
    nlinarith
  have hq1 : q < 1 := by
    dsimp [q]
    have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    linarith [one_div_pos.mpr hsqrtpos]
  have hp : 1 - (1 - q) ^ 2 = (1 / 2 : ℝ) := by
    dsimp [q]
    have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
      Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have hproj := aux_1 𝓕 q hq0 hq1
  have hproj' := aux_1 𝓕' q hq0 hq1
  have hmassQ : (1 / 2 : ℝ) <
      ∑ h ∈ projectedFamily 𝓕,
        projectedWeight (1 - (1 - q) ^ 2) h :=
    lt_of_lt_of_le h𝓕q hproj
  have hmassQ' : (1 / 2 : ℝ) <
      ∑ h ∈ projectedFamily 𝓕',
        projectedWeight (1 - (1 - q) ^ 2) h :=
    lt_of_lt_of_le h𝓕q' hproj'
  have hmass : (1 / 2 : ℝ) <
      ∑ h ∈ projectedFamily 𝓕, projectedWeight (1 / 2 : ℝ) h := by
    simpa [hp] using hmassQ
  have hmass' : (1 / 2 : ℝ) <
      ∑ h ∈ projectedFamily 𝓕', projectedWeight (1 / 2 : ℝ) h := by
    simpa [hp] using hmassQ'
  have hcard := projectedFamilyCardGtHalf 𝓕 hmass
  have hcard' := projectedFamilyCardGtHalf 𝓕' hmass'
  obtain ⟨h, hh, hcomp⟩ :=
    existsComplementPairOfCardGtHalf
      (projectedFamily 𝓕) (projectedFamily 𝓕') hcard hcard'
  obtain ⟨f, hf, hfproj⟩ := Finset.mem_image.1 hh
  obtain ⟨f', hf', hfproj'⟩ := Finset.mem_image.1 hcomp
  refine ⟨f, hf, f', hf', ?_⟩
  intro g hg
  have hpoint := congrFun hfproj' g
  rw [← hfproj] at hpoint
  simpa [complementAssignment, hg] using hpoint

end UniqueGames.KMS.BiasedLongCode
