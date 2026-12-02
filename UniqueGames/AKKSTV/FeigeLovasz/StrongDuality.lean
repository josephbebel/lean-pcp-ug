import UniqueGames.AKKSTV.FeigeLovasz.Relaxation

/-!
# Strong duality for the Feige–Lovász relaxation

If every feasible vector solution of the Feige–Lovász SDP has objective at most `t`, then there
is a dual certificate (`IsDual`) whose bounds satisfy `∑ λ + ∑ μ ≤ 2t`
(`exists_isDual_of_bound`); by AM–GM its value bound `√(∑ λ) · √(∑ μ)` is then at most `t`, which
is how `UniqueGames.AKKSTV.FeigeLovasz.Repetition` uses it.  The proof works with arrays indexed by
`(X ⊕ Y) × S`: it applies the Slater-type separation lemma `exists_dual_functional` to the
positive-definite cone and the convex set `budgetSet` of arrays satisfying the linear constraints
of the SDP, then reads the dual vectors off the Gram vectors of the separating array.
-/

namespace UniqueGames.AKKSTV.FL

open Games
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]

/-- The index set of the Gram array: pairs (vertex on either side, label). -/
abbrev Idx (X Y S : Type*) := (X ⊕ Y) × S

theorem sum_idx {M : Type*} [AddCommMonoid M] (f : Idx X Y S → M) :
    ∑ a, f a = ∑ x, ∑ i, f (Sum.inl x, i) + ∑ y, ∑ j, f (Sum.inr y, j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- The symmetrized objective array: entry `q(x, y)/2` at the positions `((x, i), (y, j))` and
`((y, j), (x, i))` with `i = π_{xy} j`, and `0` elsewhere. -/
def cArr (G : UniqueGame X Y S) : Arr (Idx X Y S) := fun a b =>
  match a, b with
  | (Sum.inl x, i), (Sum.inr y, j) => if i = G.perm x y j then (G.q.p (x, y) : ℝ) / 2 else 0
  | (Sum.inr y, j), (Sum.inl x, i) => if i = G.perm x y j then (G.q.p (x, y) : ℝ) / 2 else 0
  | _, _ => 0

/-- The arrays satisfying the linear constraints of the Feige–Lovász SDP, without
semidefiniteness: nonnegative cross entries (between `X` and `Y` indices) and, in each block
`(x, x')` or `(y, y')`, absolute entries summing to at most `1`. -/
def budgetSet (X Y S : Type*) [Fintype X] [Fintype Y] [Fintype S] : Set (Arr (Idx X Y S)) :=
  {W | (∀ x i y j, 0 ≤ W (Sum.inl x, i) (Sum.inr y, j)) ∧
    (∀ x i y j, 0 ≤ W (Sum.inr y, j) (Sum.inl x, i)) ∧
    (∀ x x', ∑ i, ∑ i', |W (Sum.inl x, i) (Sum.inl x', i')| ≤ 1) ∧
    (∀ y y', ∑ j, ∑ j', |W (Sum.inr y, j) (Sum.inr y', j')| ≤ 1)}

theorem budgetSet_convex : Convex ℝ (budgetSet X Y S) := by
  intro W hW V hV a b ha hb hab
  obtain ⟨w1, w2, w3, w4⟩ := hW
  obtain ⟨v1, v2, v3, v4⟩ := hV
  have key : ∀ (f g : S → S → ℝ), (∑ i, ∑ i', |f i i'| ≤ 1) → (∑ i, ∑ i', |g i i'| ≤ 1) →
      ∑ i, ∑ i', |(a • f + b • g) i i'| ≤ 1 := by
    intro f g hf hg
    calc ∑ i, ∑ i', |(a • f + b • g) i i'|
        ≤ ∑ i, ∑ i', (a * |f i i'| + b * |g i i'|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc _ ≤ |a * f i i'| + |b * g i i'| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ i, ∑ i', |f i i'| + b * ∑ i, ∑ i', |g i i'| := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i y j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (w1 x i y j)) (mul_nonneg hb (v1 x i y j))
  · intro x i y j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (w2 x i y j)) (mul_nonneg hb (v2 x i y j))
  · intro x x'
    exact key (fun i i' => W (Sum.inl x, i) (Sum.inl x', i'))
      (fun i i' => V (Sum.inl x, i) (Sum.inl x', i')) (w3 x x') (v3 x x')
  · intro y y'
    exact key (fun i i' => W (Sum.inr y, i) (Sum.inr y', i'))
      (fun i i' => V (Sum.inr y, i) (Sum.inr y', i')) (w4 y y') (v4 y y')

theorem pairing_cArr (G : UniqueGame X Y S) (W : Arr (Idx X Y S)) :
    ∑ a, ∑ b, cArr G a b * W a b =
      ∑ x, ∑ y, (G.q.p (x, y) : ℝ) * ∑ j,
        (W (Sum.inl x, G.perm x y j) (Sum.inr y, j) +
          W (Sum.inr y, j) (Sum.inl x, G.perm x y j)) / 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [cArr, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have hVW : ∑ x, ∑ i, ∑ y, ∑ j, (if i = G.perm x y j then (G.q.p (x, y) : ℝ) / 2 else 0) *
      W (Sum.inl x, i) (Sum.inr y, j) =
      ∑ x, ∑ y, ∑ j, (G.q.p (x, y) : ℝ) / 2 * W (Sum.inl x, G.perm x y j) (Sum.inr y, j) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ite_mul, Finset.sum_ite_eq']
  have hWV : ∑ y, ∑ j, ∑ x, ∑ i, (if i = G.perm x y j then (G.q.p (x, y) : ℝ) / 2 else 0) *
      W (Sum.inr y, j) (Sum.inl x, i) =
      ∑ x, ∑ y, ∑ j, (G.q.p (x, y) : ℝ) / 2 * W (Sum.inr y, j) (Sum.inl x, G.perm x y j) := by
    refine Eq.trans (Finset.sum_congr rfl fun y _ => Finset.sum_comm) ?_
    refine Eq.trans Finset.sum_comm ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun j _ => ?_
    simp [ite_mul, Finset.sum_ite_eq']
  rw [hVW, hWV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_symm (v : Idx X Y S → ℝ) (W : Arr (Idx X Y S)) :
    quad v (fun a b => (W a b + W b a) / 2) = quad v W := by
  have h : ∑ a, ∑ b, v a * W b a * v b = ∑ a, ∑ b, v a * W a b * v b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [quad]
  have e : ∀ a b, v a * ((W a b + W b a) / 2) * v b =
      (v a * W a b * v b) / 2 + (v a * W b a * v b) / 2 := by intro a b; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, h]
  ring

/-- A positive-definite array in `budgetSet` yields a feasible vector solution whose objective is
the pairing with `cArr`. -/
theorem exists_feasible_of_mem (G : UniqueGame X Y S) {W : Arr (Idx X Y S)}
    (hW : W ∈ budgetSet X Y S) (hP : W ∈ posCone (Idx X Y S)) :
    ∃ (d : ℕ) (b : X → S → Vec d) (c : Y → S → Vec d), FeasibleFL b c ∧
      flObj G b c = ∑ a, ∑ b, cArr G a b * W a b := by
  classical
  obtain ⟨w1, w2, w3, w4⟩ := hW
  obtain ⟨ε, hε, hq⟩ := hP
  set Ws : Arr (Idx X Y S) := fun a b => (W a b + W b a) / 2 with hWs
  have hsymm : ∀ a b, Ws a b = Ws b a := fun a b => by simp only [hWs]; ring
  have hquad : ∀ v, 0 ≤ quad v Ws := by
    intro v
    rw [hWs, quad_symm]
    exact le_trans (mul_nonneg hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hq v)
  obtain ⟨vec, hvec⟩ := exists_gram Ws hsymm hquad
  refine ⟨_, fun x i => vec (Sum.inl x, i), fun y j => vec (Sum.inr y, j), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y i j
    rw [hvec]
    exact div_nonneg (add_nonneg (w1 x i y j) (w2 x i y j)) (by norm_num)
  · intro x x'
    have h1 : ∀ i i', |⟪vec (Sum.inl x, i), vec (Sum.inl x', i')⟫_ℝ| ≤
        (|W (Sum.inl x, i) (Sum.inl x', i')| + |W (Sum.inl x', i') (Sum.inl x, i)|) / 2 := by
      intro i i'
      rw [hvec]
      simp only [hWs, abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    calc ∑ i, ∑ i', |⟪vec (Sum.inl x, i), vec (Sum.inl x', i')⟫_ℝ|
        ≤ ∑ i, ∑ i', (|W (Sum.inl x, i) (Sum.inl x', i')| +
          |W (Sum.inl x', i') (Sum.inl x, i)|) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i'
      _ = ((∑ i, ∑ i', |W (Sum.inl x, i) (Sum.inl x', i')|) +
          ∑ i, ∑ i', |W (Sum.inl x', i') (Sum.inl x, i)|) / 2 := by
          simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      _ ≤ 1 := by
          have e : ∑ i, ∑ i', |W (Sum.inl x', i') (Sum.inl x, i)| =
              ∑ i, ∑ i', |W (Sum.inl x', i) (Sum.inl x, i')| := Finset.sum_comm
          rw [e]
          linarith [w3 x x', w3 x' x]
  · intro y y'
    have h1 : ∀ i i', |⟪vec (Sum.inr y, i), vec (Sum.inr y', i')⟫_ℝ| ≤
        (|W (Sum.inr y, i) (Sum.inr y', i')| + |W (Sum.inr y', i') (Sum.inr y, i)|) / 2 := by
      intro i i'
      rw [hvec]
      simp only [hWs, abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    calc ∑ i, ∑ i', |⟪vec (Sum.inr y, i), vec (Sum.inr y', i')⟫_ℝ|
        ≤ ∑ i, ∑ i', (|W (Sum.inr y, i) (Sum.inr y', i')| +
          |W (Sum.inr y', i') (Sum.inr y, i)|) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i'
      _ = ((∑ i, ∑ i', |W (Sum.inr y, i) (Sum.inr y', i')|) +
          ∑ i, ∑ i', |W (Sum.inr y', i') (Sum.inr y, i)|) / 2 := by
          simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      _ ≤ 1 := by
          have e : ∑ i, ∑ i', |W (Sum.inr y', i') (Sum.inr y, i)| =
              ∑ i, ∑ i', |W (Sum.inr y', i) (Sum.inr y, i')| := Finset.sum_comm
          rw [e]
          linarith [w4 y y', w4 y' y]
  · rw [pairing_cArr]
    unfold flObj
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvec]

open Classical in
/-- The array with a single entry `s` at position `(a0, b0)`. -/
def singleArr (a0 b0 : Idx X Y S) (s : ℝ) : Arr (Idx X Y S) :=
  fun a b => if a = a0 ∧ b = b0 then s else 0

theorem sum_singleArr (F : Arr (Idx X Y S)) (a0 b0 : Idx X Y S) (s : ℝ) :
    ∑ a, ∑ b, F a b * singleArr a0 b0 s a b = F a0 b0 * s := by
  classical
  simp only [singleArr, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a0]
  · rw [Finset.sum_eq_single b0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

theorem singleArr_mem {a0 b0 : Idx X Y S} {s : ℝ} (hs : 0 ≤ s)
    (h1 : ∀ x i x' i', ¬(a0 = (Sum.inl x, i) ∧ b0 = (Sum.inl x', i')))
    (h2 : ∀ y j y' j', ¬(a0 = (Sum.inr y, j) ∧ b0 = (Sum.inr y', j'))) :
    singleArr a0 b0 s ∈ budgetSet X Y S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i y j; unfold singleArr; split_ifs <;> simp [hs]
  · intro x i y j; unfold singleArr; split_ifs <;> simp [hs]
  · intro x x'
    have : ∀ i i', |singleArr a0 b0 s (Sum.inl x, i) (Sum.inl x', i')| = 0 := by
      intro i i'
      unfold singleArr
      rw [if_neg, abs_zero]
      rintro ⟨ha, hb⟩
      exact h1 x i x' i' ⟨ha.symm, hb.symm⟩
    simp [this]
  · intro y y'
    have : ∀ i i', |singleArr a0 b0 s (Sum.inr y, i) (Sum.inr y', i')| = 0 := by
      intro i i'
      unfold singleArr
      rw [if_neg, abs_zero]
      rintro ⟨ha, hb⟩
      exact h2 y i y' i' ⟨ha.symm, hb.symm⟩
    simp [this]

/-- The test array that, in each block `(x, x')`, has the single entry `±1` at position
`pV x x'` with the sign of `Z` there (likewise `pW y y'` in each block `(y, y')`), and `0` on the
cross blocks. -/
def blockTest (Z : Arr (Idx X Y S)) (pV : X → X → S × S) (pW : Y → Y → S × S) :
    Arr (Idx X Y S) := fun a b =>
  match a, b with
  | (Sum.inl x, i), (Sum.inl x', i') =>
      if (i, i') = pV x x' then (if 0 ≤ Z a b then 1 else -1) else 0
  | (Sum.inr y, j), (Sum.inr y', j') =>
      if (j, j') = pW y y' then (if 0 ≤ Z a b then 1 else -1) else 0
  | _, _ => 0

theorem sum_block_ite (f : S → S → ℝ) (p : S × S) :
    ∑ i, ∑ i', (if (i, i') = p then f i i' else 0) = f p.1 p.2 := by
  rw [← Fintype.sum_prod_type' (f := fun i i' => if (i, i') = p then f i i' else 0)]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · simp

theorem blockTest_mem (Z : Arr (Idx X Y S)) (pV : X → X → S × S) (pW : Y → Y → S × S) :
    blockTest Z pV pW ∈ budgetSet X Y S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i y j; simp [blockTest]
  · intro x i y j; simp [blockTest]
  · intro x x'
    have : ∀ i i', |blockTest Z pV pW (Sum.inl x, i) (Sum.inl x', i')| =
        if (i, i') = pV x x' then 1 else 0 := by
      intro i i'
      simp only [blockTest]
      split_ifs <;> simp
    simp only [this]
    rw [sum_block_ite (fun _ _ => (1 : ℝ))]
  · intro y y'
    have : ∀ i i', |blockTest Z pV pW (Sum.inr y, i) (Sum.inr y', i')| =
        if (i, i') = pW y y' then 1 else 0 := by
      intro i i'
      simp only [blockTest]
      split_ifs <;> simp
    simp only [this]
    rw [sum_block_ite (fun _ _ => (1 : ℝ))]

theorem pairing_cArr_blockTest (G : UniqueGame X Y S) (Z : Arr (Idx X Y S))
    (pV : X → X → S × S) (pW : Y → Y → S × S) :
    ∑ a, ∑ b, cArr G a b * blockTest Z pV pW a b = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  obtain ⟨(x | y), i⟩ := a <;> obtain ⟨(x' | y'), i'⟩ := b <;> simp [cArr, blockTest]

theorem pairing_Y_blockTest (Z : Arr (Idx X Y S)) (pV : X → X → S × S) (pW : Y → Y → S × S) :
    ∑ a, ∑ b, Z a b * blockTest Z pV pW a b =
      ∑ x, ∑ x', |Z (Sum.inl x, (pV x x').1) (Sum.inl x', (pV x x').2)| +
      ∑ y, ∑ y', |Z (Sum.inr y, (pW y y').1) (Sum.inr y', (pW y y').2)| := by
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [blockTest, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have hs : ∀ z : ℝ, z * (if 0 ≤ z then (1 : ℝ) else -1) = |z| := by
    intro z
    by_cases h : 0 ≤ z
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  congr 1
  · refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    have e : ∀ i i', Z (Sum.inl x, i) (Sum.inl x', i') *
        (if (i, i') = pV x x' then
          (if 0 ≤ Z (Sum.inl x, i) (Sum.inl x', i') then (1 : ℝ) else -1) else 0) =
        if (i, i') = pV x x' then Z (Sum.inl x, i) (Sum.inl x', i') *
          (if 0 ≤ Z (Sum.inl x, i) (Sum.inl x', i') then (1 : ℝ) else -1) else 0 := by
      intro i i'; split_ifs <;> simp
    simp only [e]
    rw [sum_block_ite (fun i i' => Z (Sum.inl x, i) (Sum.inl x', i') *
      (if 0 ≤ Z (Sum.inl x, i) (Sum.inl x', i') then (1 : ℝ) else -1))]
    exact hs _
  · refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    have e : ∀ i i', Z (Sum.inr x, i) (Sum.inr x', i') *
        (if (i, i') = pW x x' then
          (if 0 ≤ Z (Sum.inr x, i) (Sum.inr x', i') then (1 : ℝ) else -1) else 0) =
        if (i, i') = pW x x' then Z (Sum.inr x, i) (Sum.inr x', i') *
          (if 0 ≤ Z (Sum.inr x, i) (Sum.inr x', i') then (1 : ℝ) else -1) else 0 := by
      intro i i'; split_ifs <;> simp
    simp only [e]
    rw [sum_block_ite (fun i i' => Z (Sum.inr x, i) (Sum.inr x', i') *
      (if 0 ≤ Z (Sum.inr x, i) (Sum.inr x', i') then (1 : ℝ) else -1))]
    exact hs _

theorem slater_mem : ∃ x0 : Arr (Idx X Y S),
    x0 ∈ budgetSet X Y S ∧ x0 ∈ posCone (Idx X Y S) := by
  classical
  set δ : ℝ := 1 / ((Fintype.card S : ℝ) + 1) with hδ
  have hδpos : 0 < δ := by positivity
  refine ⟨fun a b => if a = b then δ else 0, ⟨?_, ?_, ?_, ?_⟩, δ, hδpos, fun v => ?_⟩
  · intro x i y j; simp
  · intro x i y j; simp
  · intro x x'
    have h1 : ∀ i i' : S, |(if ((Sum.inl x, i) : Idx X Y S) = (Sum.inl x', i') then δ else 0)| ≤
        if i = i' then δ else 0 := by
      intro i i'
      by_cases h : i = i'
      · by_cases hx : x = x' <;> simp [h, hx, abs_of_pos hδpos, hδpos.le]
      · simp [h]
    calc _ ≤ ∑ i : S, ∑ i' : S, (if i = i' then δ else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i'
      _ = (Fintype.card S : ℝ) * δ := by simp
      _ ≤ 1 := by
          rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
  · intro y y'
    have h1 : ∀ i i' : S, |(if ((Sum.inr y, i) : Idx X Y S) = (Sum.inr y', i') then δ else 0)| ≤
        if i = i' then δ else 0 := by
      intro i i'
      by_cases h : i = i'
      · by_cases hx : y = y' <;> simp [h, hx, abs_of_pos hδpos, hδpos.le]
      · simp [h]
    calc _ ≤ ∑ i : S, ∑ i' : S, (if i = i' then δ else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i'
      _ = (Fintype.card S : ℝ) * δ := by simp
      _ ≤ 1 := by
          rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
  · simp only [quad]
    simp [mul_ite, Finset.mul_sum, mul_comm, mul_left_comm, pow_two]
    exact le_of_eq (Finset.sum_congr rfl fun a _ => by ring)

theorem entry_le_zero {C Z : Arr (Idx X Y S)} {t : ℝ}
    (hK : ∀ W ∈ budgetSet X Y S, ∑ a, ∑ b, C a b * W a b + ∑ a, ∑ b, Z a b * W a b ≤ t)
    {a0 b0 : Idx X Y S}
    (h1 : ∀ x i x' i', ¬(a0 = (Sum.inl x, i) ∧ b0 = (Sum.inl x', i')))
    (h2 : ∀ y j y' j', ¬(a0 = (Sum.inr y, j) ∧ b0 = (Sum.inr y', j'))) :
    C a0 b0 + Z a0 b0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set r := C a0 b0 + Z a0 b0 with hr
  set s : ℝ := (|t| + 1) / r with hs
  have hs0 : 0 ≤ s := by positivity
  have := hK _ (singleArr_mem hs0 h1 h2)
  rw [sum_singleArr, sum_singleArr, ← add_mul] at this
  have e : r * s = |t| + 1 := by rw [hs]; field_simp
  have := le_abs_self t
  linarith

theorem exists_max_block (Z : Arr (Idx X Y S)) [Nonempty S] :
    (∃ pV : X → X → S × S, ∀ x x' (q : S × S),
      |Z (Sum.inl x, q.1) (Sum.inl x', q.2)| ≤
        |Z (Sum.inl x, (pV x x').1) (Sum.inl x', (pV x x').2)|) ∧
    (∃ pW : Y → Y → S × S, ∀ y y' (q : S × S),
      |Z (Sum.inr y, q.1) (Sum.inr y', q.2)| ≤
        |Z (Sum.inr y, (pW y y').1) (Sum.inr y', (pW y y').2)|) := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  constructor
  · have : ∀ x x', ∃ p : S × S, ∀ q : S × S,
        |Z (Sum.inl x, q.1) (Sum.inl x', q.2)| ≤ |Z (Sum.inl x, p.1) (Sum.inl x', p.2)| := by
      intro x x'
      obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (S × S))
        (fun q : S × S => |Z (Sum.inl x, q.1) (Sum.inl x', q.2)|) ⟨(s0, s0), Finset.mem_univ _⟩
      exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
    choose pV hpV using this
    exact ⟨pV, hpV⟩
  · have : ∀ y y', ∃ p : S × S, ∀ q : S × S,
        |Z (Sum.inr y, q.1) (Sum.inr y', q.2)| ≤ |Z (Sum.inr y, p.1) (Sum.inr y', p.2)| := by
      intro y y'
      obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (S × S))
        (fun q : S × S => |Z (Sum.inr y, q.1) (Sum.inr y', q.2)|) ⟨(s0, s0), Finset.mem_univ _⟩
      exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
    choose pW hpW using this
    exact ⟨pW, hpW⟩

theorem inner_smul_smul' {ι : Type} [Fintype ι] (c d : ℝ) (u w : EuclideanSpace ℝ ι) :
    ⟪c • u, d • w⟫_ℝ = c * d * ⟪u, w⟫_ℝ := by
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- **Strong duality**: if every feasible vector solution has objective at most `t`, there is a
dual certificate with `∑ₓ,ₓ' λ x x' + ∑_{y,y'} μ y y' ≤ 2t`. -/
theorem exists_isDual_of_bound [Nonempty S] (G : UniqueGame X Y S) {t : ℝ}
    (ht : ∀ (d : ℕ) (b : X → S → Vec d) (c : Y → S → Vec d), FeasibleFL b c → flObj G b c ≤ t) :
    ∃ (N : ℕ) (α : X → S → Vec N) (β : Y → S → Vec N) (lam : X → X → ℝ) (mu : Y → Y → ℝ),
      IsDual G α β lam mu ∧ (∑ x, ∑ x', lam x x') + (∑ y, ∑ y', mu y y') ≤ 2 * t := by
  classical
  obtain ⟨x0, hx0K, hx0P⟩ := slater_mem (X := X) (Y := Y) (S := S)
  have hlt : ∀ W ∈ budgetSet X Y S, W ∈ posCone (Idx X Y S) → pairing (cArr G) W ≤ t := by
    intro W hK hP
    obtain ⟨d, b, c, hf, he⟩ := exists_feasible_of_mem G hK hP
    rw [pairing_apply, ← he]
    exact ht d b c hf
  obtain ⟨ψ, hψP, hψK⟩ := exists_dual_functional (posCone (Idx X Y S)) (budgetSet X Y S)
    posCone_isOpen posCone_convex (fun w hw c hc => posCone_smul hw hc) budgetSet_convex
    x0 hx0K hx0P (pairing (cArr G)) t hlt
  obtain ⟨Z, hZ⟩ := exists_pairing ψ
  have hZP : ∀ w ∈ posCone (Idx X Y S), 0 ≤ ∑ a, ∑ b, Z a b * w a b := fun w hw => by
    rw [← hZ]; exact hψP w hw
  have hquad : ∀ v, 0 ≤ quad v Z := quad_nonneg_of_pairing hZP
  have hK : ∀ W ∈ budgetSet X Y S,
      ∑ a, ∑ b, cArr G a b * W a b + ∑ a, ∑ b, Z a b * W a b ≤ t := by
    intro W hW
    have := hψK W hW
    rwa [pairing_apply, hZ] at this
  have hVW : ∀ x i y j, cArr G (Sum.inl x, i) (Sum.inr y, j) + Z (Sum.inl x, i) (Sum.inr y, j) ≤ 0 :=
    fun x i y j => entry_le_zero hK (by simp) (by simp)
  have hWV : ∀ x i y j, cArr G (Sum.inr y, j) (Sum.inl x, i) + Z (Sum.inr y, j) (Sum.inl x, i) ≤ 0 :=
    fun x i y j => entry_le_zero hK (by simp) (by simp)
  obtain ⟨⟨pV, hpV⟩, ⟨pW, hpW⟩⟩ := exists_max_block (X := X) (Y := Y) Z
  have hblock := hK _ (blockTest_mem Z pV pW)
  rw [pairing_cArr_blockTest, pairing_Y_blockTest, zero_add] at hblock
  set lam0 : X → X → ℝ := fun x x' =>
    |Z (Sum.inl x, (pV x x').1) (Sum.inl x', (pV x x').2)| with hlam0
  set mu0 : Y → Y → ℝ := fun y y' =>
    |Z (Sum.inr y, (pW y y').1) (Sum.inr y', (pW y y').2)| with hmu0
  -- Gram vectors of the symmetrized array
  set Zs : Arr (Idx X Y S) := fun a b => (Z a b + Z b a) / 2 with hZs
  have hsymm : ∀ a b, Zs a b = Zs b a := fun a b => by simp only [hZs]; ring
  have hqs : ∀ v, 0 ≤ quad v Zs := fun v => by rw [hZs, quad_symm]; exact hquad v
  obtain ⟨vec, hvec⟩ := exists_gram Zs hsymm hqs
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨_, fun x i => Real.sqrt 2 • vec (Sum.inl x, i),
    fun y j => (-Real.sqrt 2) • vec (Sum.inr y, j),
    fun x x' => lam0 x x' + lam0 x' x, fun y y' => mu0 y y' + mu0 y' y, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x x'; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro y y'; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro x x' i i'
    rw [inner_smul_smul', h2, hvec]
    have e : 2 * Zs (Sum.inl x, i) (Sum.inl x', i') =
        Z (Sum.inl x, i) (Sum.inl x', i') + Z (Sum.inl x', i') (Sum.inl x, i) := by
      simp only [hZs]; ring
    rw [e]
    calc _ ≤ |Z (Sum.inl x, i) (Sum.inl x', i')| + |Z (Sum.inl x', i') (Sum.inl x, i)| :=
          abs_add_le _ _
      _ ≤ _ := add_le_add (hpV x x' (i, i')) (hpV x' x (i', i))
  · intro y y' j j'
    rw [inner_smul_smul', neg_mul_neg, h2, hvec]
    have e : 2 * Zs (Sum.inr y, j) (Sum.inr y', j') =
        Z (Sum.inr y, j) (Sum.inr y', j') + Z (Sum.inr y', j') (Sum.inr y, j) := by
      simp only [hZs]; ring
    rw [e]
    calc _ ≤ |Z (Sum.inr y, j) (Sum.inr y', j')| + |Z (Sum.inr y', j') (Sum.inr y, j)| :=
          abs_add_le _ _
      _ ≤ _ := add_le_add (hpW y y' (j, j')) (hpW y' y (j', j))
  · intro x y i j
    rw [inner_smul_smul', hvec]
    have e : Real.sqrt 2 * -Real.sqrt 2 * Zs (Sum.inl x, i) (Sum.inr y, j) =
        -(Z (Sum.inl x, i) (Sum.inr y, j) + Z (Sum.inr y, j) (Sum.inl x, i)) := by
      have h4 : Real.sqrt 2 * -Real.sqrt 2 = -2 := by rw [mul_neg, h2]
      simp only [hZs]; rw [h4]; ring
    rw [e]
    have h1 := hVW x i y j
    have h3 := hWV x i y j
    simp only [cArr] at h1 h3
    split_ifs at h1 h3 ⊢ <;> linarith
  · have e1 : ∑ x, ∑ x', lam0 x' x = ∑ x, ∑ x', lam0 x x' := Finset.sum_comm
    have e2 : ∑ y, ∑ y', mu0 y' y = ∑ y, ∑ y', mu0 y y' := Finset.sum_comm
    simp only [Finset.sum_add_distrib, e1, e2]
    linarith

end

end UniqueGames.AKKSTV.FL
