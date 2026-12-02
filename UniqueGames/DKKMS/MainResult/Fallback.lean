import UniqueGames.DKKMS.Weighted.Bundled

/-!
# Explicit fallback games for the total DKKMS reduction

Section 5.3 of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games
Conjecture?", implicitly restricts attention to sufficiently large source instances.  A Lean
`GapReduces` map is total, so on the remaining instances it needs fixed YES and NO instances with
the same alphabets as the main construction.  This file constructs them.

For `m > 0`, identify the left alphabet `Fin (2 * m)` with `Fin 2 × Fin m`.  The low-value game
`cyclicProjectionGame m` has one edge for every cyclic shift `v : Fin m`, with projection
`(i,j) ↦ j+v`.  Every constraint is 2-to-1, but any fixed pair of endpoint labels satisfies exactly
one of the `m` edges, so every assignment has value exactly `1/m`.  The perfect game
`perfectProjectionGame m` keeps only the zero-shift projection and has value `1`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

/-- The game with one left vertex, one right vertex, left alphabet `Fin (2 * m) ≃ Fin 2 × Fin m` and
right alphabet `Fin m`, and `m` edges of weight `1/m`: edge `v` accepts `((i, j), y)` when
`j + v = y`. -/
def cyclicProjectionGame (m : ℕ) [NeZero m] :
    WeightedGame (Fin 1) (Fin 1) (Fin m) (fun _ => Fin (2 * m)) (fun _ => Fin m) where
  edges := Finset.univ
  weight := fun _ => (m : ℝ)⁻¹
  left := fun _ => 0
  right := fun _ => 0
  accepts := fun e x y => (finProdFinEquiv.symm x).2 + e = y
  weight_nonneg := fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  weight_total := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne m))

open Classical in
/-- Every cyclic projection has exactly two left labels above each right label. -/
theorem cyclicProjectionGame_isDTo1 (m : ℕ) [NeZero m] :
    (cyclicProjectionGame m).IsDTo1 2 := by
  intro e _
  refine ⟨fun x => (finProdFinEquiv.symm x).2 + e, fun _ _ => Iff.rfl, ?_⟩
  intro y
  let f : {x : Fin (2 * m) // (finProdFinEquiv.symm x).2 + e = y} → Fin 2 :=
    fun x => (finProdFinEquiv.symm x.1).1
  have hf : Function.Bijective f := by
    constructor
    · intro x z hxz
      apply Subtype.ext
      apply finProdFinEquiv.symm.injective
      apply Prod.ext hxz
      exact (eq_sub_of_add_eq x.2).trans (eq_sub_of_add_eq z.2).symm
    · intro i
      refine ⟨⟨finProdFinEquiv (i, y - e), by simp⟩, ?_⟩
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, y - e))
  change Nat.card {x : Fin (2 * m) // (finProdFinEquiv.symm x).2 + e = y} = 2
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

open Classical in
/-- Every assignment satisfies exactly one of the `m` cyclic projections. -/
theorem cyclicProjectionGame_value (m : ℕ) [NeZero m]
    (c : (cyclicProjectionGame m).Assignment) :
    (cyclicProjectionGame m).value c = (m : ℝ)⁻¹ := by
  let x : Fin m := (finProdFinEquiv.symm (c.labelA 0)).2
  let y : Fin m := c.labelB 0
  have hsat : ∀ e : Fin m, (cyclicProjectionGame m).Satisfies c e ↔ x + e = y := by
    intro e
    rfl
  rw [WeightedGame.value, wexp]
  change (∑ e ∈ (Finset.univ : Finset (Fin m)), (m : ℝ)⁻¹ *
    (if (cyclicProjectionGame m).Satisfies c e then 1 else 0)) = _
  simp_rw [hsat]
  rw [Finset.sum_eq_single (y - x)]
  · simp
  · intro e _ hne
    have hfalse : ¬x + e = y := by
      intro h
      apply hne
      rw [eq_sub_iff_add_eq]
      simpa [add_comm] using h
    rw [ite_eq_right hfalse]
    simp
  · simp

/-- `cyclicProjectionGame m` as a `WeightedBundledGame`. -/
def cyclicProjectionBundledGame (m : ℕ) [NeZero m] : WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 2 * m
  sB := m
  nE := m
  game := cyclicProjectionGame m

theorem cyclicProjectionBundledGame_isDTo1 (m : ℕ) [NeZero m] :
    (cyclicProjectionBundledGame m).IsDTo1 2 :=
  cyclicProjectionGame_isDTo1 m

/-- The cyclic fallback has soundness exactly `1/m`. -/
theorem cyclicProjectionBundledGame_no (m : ℕ) [NeZero m] :
    (cyclicProjectionBundledGame m).No (m : ℝ)⁻¹ := by
  intro c
  exact le_of_eq (cyclicProjectionGame_value m c)

/-- A single fully satisfiable 2-to-1 projection `(i, j) ↦ j` on the same alphabets as
`cyclicProjectionGame m`. -/
def perfectProjectionGame (m : ℕ) [NeZero m] :
    WeightedGame (Fin 1) (Fin 1) (Fin 1) (fun _ => Fin (2 * m)) (fun _ => Fin m) where
  edges := Finset.univ
  weight := fun _ => 1
  left := fun _ => 0
  right := fun _ => 0
  accepts := fun _ x y => (finProdFinEquiv.symm x).2 = y
  weight_nonneg := fun _ _ => zero_le_one
  weight_total := by simp

open Classical in
theorem perfectProjectionGame_isDTo1 (m : ℕ) [NeZero m] :
    (perfectProjectionGame m).IsDTo1 2 := by
  intro _ _
  refine ⟨fun x => (finProdFinEquiv.symm x).2, fun _ _ => Iff.rfl, ?_⟩
  intro y
  let f : {x : Fin (2 * m) // (finProdFinEquiv.symm x).2 = y} → Fin 2 :=
    fun x => (finProdFinEquiv.symm x.1).1
  have hf : Function.Bijective f := by
    constructor
    · intro x z hxz
      apply Subtype.ext
      apply finProdFinEquiv.symm.injective
      apply Prod.ext hxz
      exact x.2.trans z.2.symm
    · intro i
      refine ⟨⟨finProdFinEquiv (i, y), by simp⟩, ?_⟩
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, y))
  change Nat.card {x : Fin (2 * m) // (finProdFinEquiv.symm x).2 = y} = 2
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- A satisfying assignment for the perfect projection game. -/
def perfectProjectionAssignment (m : ℕ) [NeZero m] : (perfectProjectionGame m).Assignment where
  labelA := fun _ => finProdFinEquiv (0, 0)
  labelB := fun _ => 0

open Classical in
theorem perfectProjectionGame_value (m : ℕ) [NeZero m] :
    (perfectProjectionGame m).value (perfectProjectionAssignment m) = 1 := by
  have hz : (finProdFinEquiv ((0 : Fin 2), (0 : Fin m))).modNat = 0 := by
    change (finProdFinEquiv.symm
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin m)))).2 = 0
    exact congrArg Prod.snd
      (finProdFinEquiv.symm_apply_apply ((0 : Fin 2), (0 : Fin m)))
  rw [WeightedGame.value, wexp]
  simp [perfectProjectionGame, perfectProjectionAssignment, WeightedGame.Satisfies, hz]

/-- `perfectProjectionGame m` as a `WeightedBundledGame`, with the same alphabets as the cyclic
fallback. -/
def perfectProjectionBundledGame (m : ℕ) [NeZero m] : WeightedBundledGame where
  nA := 1
  nB := 1
  sA := 2 * m
  sB := m
  nE := 1
  game := perfectProjectionGame m

theorem perfectProjectionBundledGame_isDTo1 (m : ℕ) [NeZero m] :
    (perfectProjectionBundledGame m).IsDTo1 2 :=
  perfectProjectionGame_isDTo1 m

theorem perfectProjectionBundledGame_yes (m : ℕ) [NeZero m] :
    (perfectProjectionBundledGame m).Yes 1 :=
  ⟨perfectProjectionAssignment m, le_of_eq (perfectProjectionGame_value m).symm⟩

/-- The perfect fallback is `δ`-almost perfect for every `δ ≥ 0`, with no vertices removed. -/
theorem perfectProjectionBundledGame_almostPerfect (m : ℕ) [NeZero m] {δ : ℝ}
    (hδ : 0 ≤ δ) : (perfectProjectionBundledGame m).AlmostPerfect δ := by
  refine ⟨perfectProjectionAssignment m, ∅, ∅, ?_, ?_⟩
  · simpa using hδ
  · intro e _ _ _
    fin_cases e
    rfl

end UniqueGames.DKKMS
