import Hardness.BhangaleKhot.AM.Defs

/-!
# The Austrin–Mossel map against the abstract instance

This file compares the encoded instance `amCore` (`Hardness.BhangaleKhot.AM.Defs`) with
the abstract `P`-CSP of §6 of Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half*, built
following Austrin–Mossel, *Approximation Resistant Predicates from Pairwise Independence*.  For
`G = Q.toUG hA hB hU` (the `UGInstance` view of an encoded unique game over `Fin L`):

* **folded assignments**: `gFold Q g` (an assignment of the encoded CSP, read as a
  function on `B × [q]^L` via `f(v, x) = g(v, repOf x) + x_0`) is folded (`gFold_isFolded`), and
  `gFold`/`gUnfold` are mutually inverse on folded assignments (`gFold_gUnfold`, `gUnfold_gFold`);
* **value transfer**: `|cspValue (amCore …) g - value G D ε (gFold Q g)| ≤ η` for every `g`
  (`core_bridge`), the only loss being the rounding of the weights (the total-variation bound of
  `Hardness.BhangaleKhot.Poly.Rounding`);
* **completeness** (`am_yes`, from Lemma 6.1 `completeness'` and `MainYesK.toUG`) and
  **soundness** (`am_no`, from any bound on the value of folded assignments of games with
  `val ≤ δ`, such as `AMSoundness`, and `MainNoK.toUG`).
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open UniqueGames.DKKMS BhangaleKhot BhangaleKhot.Poly BhangaleKhot.PairwiseIndependent

variable {k q : ℕ} [NeZero q] {P : (Fin k → Fin q) → Bool}

/-! ## Fold classes -/

section Fold

variable {L : ℕ} [NeZero L]

theorem repOf_add (y : Fin L → Fin q) (α : Fin q) : repOf (fun i => y i + α) = repOf y := by
  unfold repOf
  congr 1
  funext i
  exact add_sub_add_right_eq_sub _ _ _

/-- The representative `x` (with `x_0 = 0`) of a fold class. -/
def unrep (r : Fin (q ^ (L - 1))) : Fin L → Fin q :=
  fun i => if h : (i : ℕ) = 0 then 0 else
    finFunctionFinEquiv.symm r ⟨i - 1, by have := i.2; omega⟩

theorem unrep_zero (r : Fin (q ^ (L - 1))) : unrep r (0 : Fin L) = 0 := by
  simp [unrep]

omit [NeZero L] in
theorem unrep_succL (r : Fin (q ^ (L - 1))) (i : Fin (L - 1)) :
    unrep r (succL i) = finFunctionFinEquiv.symm r i := by
  unfold unrep succL
  rw [dif_neg (by simp)]
  congr 1

theorem repOf_unrep (r : Fin (q ^ (L - 1))) : repOf (unrep r) = r := by
  unfold repOf
  simp only [unrep_succL, unrep_zero, sub_zero]
  exact Equiv.apply_symm_apply _ r

theorem unrep_repOf (y : Fin L → Fin q) : unrep (repOf y) = fun i => y i - y 0 := by
  funext i
  by_cases hi : (i : ℕ) = 0
  · have : i = 0 := Fin.ext hi
    subst this
    rw [unrep_zero, sub_self]
  · have hs : i = succL ⟨(i : ℕ) - 1, by have := i.2; omega⟩ := by
      ext; simp [succL]; omega
    rw [hs, unrep_succL]
    unfold repOf
    rw [Equiv.symm_apply_apply]

variable (Q : MultWeightedGame)

/-- **An encoded assignment as an assignment of the abstract instance**:
`f(v, x) = g(v, repOf x) + x_0`. -/
def gFold (g : Fin (Q.nB * q ^ (L - 1)) → Fin q) : Fin Q.nB → (Fin L → Fin q) → Fin q :=
  fun v x => g (finProdFinEquiv (v, repOf x)) + x 0

/-- A folded abstract assignment, restricted to the representatives. -/
def gUnfold (f : Fin Q.nB → (Fin L → Fin q) → Fin q) : Fin (Q.nB * q ^ (L - 1)) → Fin q :=
  fun w => f (finProdFinEquiv.symm w).1 (unrep (finProdFinEquiv.symm w).2)

theorem gFold_isFolded (g : Fin (Q.nB * q ^ (L - 1)) → Fin q) : IsFolded (gFold Q g) := by
  intro v x α
  unfold gFold
  rw [repOf_add]
  exact (add_assoc _ _ _).symm

theorem gFold_gUnfold {f : Fin Q.nB → (Fin L → Fin q) → Fin q} (hf : IsFolded f) :
    gFold Q (gUnfold Q f) = f := by
  funext v x
  unfold gFold gUnfold
  rw [Equiv.symm_apply_apply, unrep_repOf]
  have := hf v (fun i => x i - x 0) (x 0)
  simp only [sub_add_cancel] at this
  exact this.symm

theorem gUnfold_gFold (g : Fin (Q.nB * q ^ (L - 1)) → Fin q) : gUnfold Q (gFold Q g) = g := by
  funext w
  unfold gFold gUnfold
  beta_reduce
  rw [repOf_unrep, unrep_zero, add_zero, Prod.mk.eta, Equiv.apply_symm_apply]

end Fold

/-! ## Weights -/

section Weights

variable (D : PairwiseDistQ k q P) (ε : ℚ) {L : ℕ} [NeZero L] (Q : MultWeightedGame)

/-- The exact (unrounded) weight of a constraint. -/
def wQ (c : Fin (nCon k q L Q)) : ℚ :=
  ((mAt Q (cU c) : ℚ) / mTot Q) *
    (∏ j, if Q.leftIdx (eFun Q k (cE c) j) = cU c then
      (Q.mult (eFun Q k (cE c) j) : ℚ) / mAt Q (cU c) else 0) * rhoQ D ε L (cZ c)

omit [NeZero q] [NeZero L] in
theorem sum_dec {M : Type*} [AddCommMonoid M]
    (F : Fin Q.nA → Fin (Q.nE ^ k) → Fin (nZ k q L) → M) :
    ∑ c : Fin (nCon k q L Q), F (cU c) (cE c) (cZ c) = ∑ u, ∑ x, ∑ z, F u x z := by
  unfold nCon
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [cU, cE, cZ]

variable {Q} (hA : Q.sA = L) (hB : Q.sB = L) (hU : Q.toWeighted.IsUniqueGame)

omit [NeZero q] [NeZero L] in
theorem leftMass_toUG_eq (u : Fin Q.nA) :
    leftMass (Q.toUG hA hB hU).game u = (mAt Q u : ℝ) / mTot Q := by
  classical
  unfold leftMass mAt mTot
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [toUG_weight]
  by_cases h : Q.leftIdx e = (u : ℕ)
  · rw [if_pos (show (Q.toUG hA hB hU).game.left e = u from Fin.ext h), if_pos h]
  · rw [if_neg (fun h' => h (congrArg Fin.val h')), if_neg h]
    simp

omit [NeZero q] [NeZero L] in
theorem condEdge_toUG_eq (u : Fin Q.nA) (e : Fin Q.nE) :
    condEdge (Q.toUG hA hB hU) u e
      = if Q.leftIdx e = (u : ℕ) then (Q.mult e : ℝ) / mAt Q u else 0 := by
  classical
  unfold condEdge
  rw [leftMass_toUG_eq hA hB hU, toUG_weight]
  have hM : ((∑ e', Q.mult e' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Q.total_pos.ne'
  by_cases h : Q.leftIdx e = (u : ℕ)
  · rw [if_pos (show (Q.toUG hA hB hU).game.left e = u from Fin.ext h), if_pos h]
    unfold mTot
    rw [div_div_div_cancel_right₀ hM]
  · rw [if_neg (fun h' => h (congrArg Fin.val h')), if_neg h]

omit [NeZero q] [NeZero L] in
theorem rhoQ_cast (z : Fin (nZ k q L)) :
    (rhoQ D ε L z : ℝ) = ∏ i, noisyWeight D.toReal (ε : ℝ) (zFun z i) := by
  unfold rhoQ
  rw [Rat.cast_prod]
  simp only [nuQ_cast]

omit [NeZero q] [NeZero L] in
theorem wQ_cast (c : Fin (nCon k q L Q)) :
    (wQ D ε Q c : ℝ) = leftMass (Q.toUG hA hB hU).game (cU c)
      * tupleWeight (Q.toUG hA hB hU) k (cU c) (eFun Q k (cE c))
      * ∏ i, noisyWeight D.toReal (ε : ℝ) (zFun (cZ c) i) := by
  unfold wQ tupleWeight
  rw [leftMass_toUG_eq hA hB hU, ← rhoQ_cast]
  push_cast
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [condEdge_toUG_eq hA hB hU]
  split_ifs <;> simp

omit [NeZero L] in
theorem toUG_edges_piFinset :
    Fintype.piFinset (fun _ : Fin k => (Q.toUG hA hB hU).game.edges) = Finset.univ := by
  simp

omit [NeZero q] [NeZero L] in
/-- **Weighted sums over constraints are the abstract instance's sampling sums.** -/
theorem sum_wQ_mul (F : Fin Q.nA → (Fin k → Fin Q.nE) → (Fin L → Fin k → Fin q) → ℝ) :
    ∑ c, (wQ D ε Q c : ℝ) * F (cU c) (eFun Q k (cE c)) (zFun (cZ c))
      = ∑ u, leftMass (Q.toUG hA hB hU).game u *
          ∑ e ∈ Fintype.piFinset (fun _ : Fin k => (Q.toUG hA hB hU).game.edges),
            tupleWeight (Q.toUG hA hB hU) k u e *
              ∑ z : Fin L → Fin k → Fin q, (∏ i, noisyWeight D.toReal (ε : ℝ) (z i)) * F u e z := by
  simp_rw [wQ_cast D ε hA hB hU]
  rw [sum_dec Q (fun u x z => leftMass (Q.toUG hA hB hU).game u
      * tupleWeight (Q.toUG hA hB hU) k u (eFun Q k x)
      * (∏ i, noisyWeight D.toReal (ε : ℝ) (zFun z i)) * F u (eFun Q k x) (zFun z))]
  rw [toUG_edges_piFinset]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, ← (finFunctionFinEquiv (m := Q.nE) (n := k)).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← ((zEquiv k q L).symm).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold eFun
  rw [← zFun_eq]
  ring

/-- **The abstract value as a weighted sum over the encoded constraints.** -/
theorem value_eq_sum (f : Fin Q.nB → (Fin L → Fin q) → Fin q) :
    value (Q.toUG hA hB hU) D.toReal (ε : ℝ) f
      = ∑ c, (wQ D ε Q c : ℝ) * (if P (constraintTuple (Q.toUG hA hB hU) f
          (eFun Q k (cE c)) (zFun (cZ c))) then 1 else 0) := by
  rw [sum_wQ_mul D ε hA hB hU (fun _ e z =>
    if P (constraintTuple (Q.toUG hA hB hU) f e z) then 1 else 0)]
  rfl

variable {D ε}

theorem nuQ_nonneg (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : Fin k → Fin q) : 0 ≤ nuQ D ε t := by
  unfold nuQ
  have := D.nonneg t
  have : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have : 0 ≤ 1 - ε := by linarith
  positivity

omit [NeZero L] in
theorem rhoQ_nonneg (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (z : Fin (nZ k q L)) : 0 ≤ rhoQ D ε L z :=
  Finset.prod_nonneg fun _ _ => nuQ_nonneg h0 h1 _

omit [NeZero L] in
theorem wQ_nonneg (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c : Fin (nCon k q L Q)) : 0 ≤ wQ D ε Q c := by
  unfold wQ
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => ?_))
    (rhoQ_nonneg h0 h1 _)
  split_ifs <;> positivity

include hA hB hU in
theorem sum_wQ : ∑ c, wQ (L := L) D ε Q c = 1 := by
  have h := sum_wQ_mul D ε hA hB hU (fun _ _ _ => 1)
  simp only [mul_one] at h
  have hz : ∑ z : Fin L → Fin k → Fin q, ∏ i, noisyWeight D.toReal (ε : ℝ) (z i) = 1 :=
    sum_prod_eq_one _ (sum_noisyWeight D.toReal _)
  simp only [hz, mul_one] at h
  have hu : ∀ u, leftMass (Q.toUG hA hB hU).game u *
      ∑ e ∈ Fintype.piFinset (fun _ : Fin k => (Q.toUG hA hB hU).game.edges),
        tupleWeight (Q.toUG hA hB hU) k u e = leftMass (Q.toUG hA hB hU).game u := by
    intro u
    by_cases hm : leftMass (Q.toUG hA hB hU).game u = 0
    · rw [hm, zero_mul]
    · rw [sum_tupleWeight _ k u hm, mul_one]
  simp only [hu, sum_leftMass] at h
  exact_mod_cast h

/-! ## Rounding -/

omit [NeZero L] in
theorem prod_ite_div (x : Fin (Q.nE ^ k)) (u : ℕ) :
    (∏ j, if Q.leftIdx (eFun Q k x j) = u then (Q.mult (eFun Q k x j) : ℚ) / mAt Q u else 0)
      = ((∏ j, if Q.leftIdx (eFun Q k x j) = u then Q.mult (eFun Q k x j) else 0 : ℕ) : ℚ)
          / (mAt Q u : ℚ) ^ k := by
  have hj : ∀ j : Fin k, (if Q.leftIdx (eFun Q k x j) = u then
      (Q.mult (eFun Q k x j) : ℚ) / mAt Q u else 0)
      = ((if Q.leftIdx (eFun Q k x j) = u then Q.mult (eFun Q k x j) else 0 : ℕ) : ℚ)
          / (mAt Q u : ℚ) := by
    intro j
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun j _ => hj j, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_prod]

omit [NeZero L] in
theorem fracWeight_eq (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    fracWeight (numV D ε L Q) (denV D ε L Q) = wQ D ε Q := by
  funext c
  unfold fracWeight numV denV wQ
  rw [prod_ite_div]
  have hρ : (rhoQ D ε L (cZ c)) = (rhoNum D ε L (cZ c) : ℚ) / (rhoDen D ε L (cZ c) : ℚ) := by
    unfold rhoNum rhoDen
    have hn : 0 ≤ (rhoQ D ε L (cZ c)).num := Rat.num_nonneg.2 (rhoQ_nonneg h0 h1 _)
    rw [show ((rhoQ D ε L (cZ c)).num.toNat : ℚ) = ((rhoQ D ε L (cZ c)).num : ℚ) by
      exact_mod_cast Int.toNat_of_nonneg hn]
    exact (Rat.num_div_den _).symm
  rw [hρ]
  push_cast
  rw [div_mul_div_comm, div_mul_div_comm]

omit [NeZero L] in
theorem cmultV_eq (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (η : ℚ) :
    cmultV D ε L η Q = roundMult (precN (k := k) (q := q) L η Q) (wQ D ε Q) := by
  funext c
  rw [← fracWeight_eq h0 h1, roundMult_frac]
  rfl

omit [NeZero q] [NeZero L] in
theorem nCon_lt_precN (η : ℚ) : nCon k q L Q < precN (k := k) (q := q) L η Q := by
  unfold precN c0
  nlinarith [Nat.zero_le (nCon k q L Q), Nat.zero_le ⌈2 / η⌉₊]

include hA hB hU in
theorem total_pos (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (η : ℚ) : 0 < ∑ c, cmultV D ε L η Q c := by
  rw [cmultV_eq h0 h1]
  exact roundTotal_pos (wQ_nonneg h0 h1) (sum_wQ hA hB hU)
    (by rw [Fintype.card_fin]; exact nCon_lt_precN η)

omit [NeZero q] [NeZero L] in
theorem two_mul_div_precN_le {η : ℚ} (hη : 0 < η) :
    2 * (nCon k q L Q : ℝ) / (precN (k := k) (q := q) L η Q : ℝ) ≤ η := by
  have hc : (2 / η : ℚ) ≤ ⌈2 / η⌉₊ := Nat.le_ceil _
  have hc' : (2 : ℝ) / η ≤ (⌈2 / η⌉₊ : ℝ) := by exact_mod_cast hc
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  have h2 : (2 : ℝ) ≤ η * ⌈2 / η⌉₊ := by
    rw [div_le_iff₀ hηr] at hc'; linarith
  have hN : (precN (k := k) (q := q) L η Q : ℝ) = (⌈2 / η⌉₊ + 1) * nCon k q L Q + 1 := by
    unfold precN c0; push_cast; ring
  rw [hN, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ nCon k q L Q := Nat.cast_nonneg _
  nlinarith

end Weights

/-! ## Value transfer -/

section Bridge

variable (D : PairwiseDistQ k q P) (ε : ℚ) {L : ℕ} [NeZero L] (η : ℚ) {Q : MultWeightedGame}
  (hA : Q.sA = L) (hB : Q.sB = L) (hU : Q.toWeighted.IsUniqueGame)

omit [NeZero q] in
include hB in
theorem perm_eq_clampL (e : Fin Q.nE) (i : Fin L) :
    (Q.toUG hA hB hU).perm e i = clampL L (firstA Q e i) := by
  have h := toUG_perm_apply hA hB hU e i
  unfold clampL
  rw [dif_pos (h ▸ ((Q.toUG hA hB hU).perm e i).2)]
  exact Fin.ext h

/-- **The encoded constraint is the abstract constraint** on the folded assignment `gFold g`. -/
theorem constraint_eq (g : Fin (Q.nB * q ^ (L - 1)) → Fin q) (c : Fin (nCon k q L Q)) :
    (fun j : Fin k => g ⟨tupV L Q c j, tupV_lt L Q c j⟩ + Fin.ofNat q (labV L Q c j))
      = constraintTuple (Q.toUG hA hB hU) (gFold Q g) (eFun Q k (cE c)) (zFun (cZ c)) := by
  funext j
  unfold constraintTuple gFold
  have hy : (fun i => zFun (cZ c) ((Q.toUG hA hB hU).perm (eFun Q k (cE c) j) i) j)
      = yv Q L (eFun Q k (cE c) j) (cZ c) j := by
    funext i
    rw [perm_eq_clampL hA hB hU]
    rfl
  rw [hy]
  unfold labV
  rw [Fin.ofNat_val_eq_self]
  rfl

/-- **Value transfer**: the encoded CSP value of `g` is the abstract value of `gFold g`, up to
the rounding error `η`. -/
theorem core_bridge (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hη : 0 < η) (h : 0 < ∑ c, cmultV D ε L η Q c)
    (g : Fin (Q.nB * q ^ (L - 1)) → Fin q) :
    |(amCore D ε L η Q h).cspValue rfl P g
      - value (Q.toUG hA hB hU) D.toReal (ε : ℝ) (gFold Q g)| ≤ η := by
  rw [value_eq_sum D ε hA hB hU, abs_sub_comm]
  have hcsp : (amCore D ε L η Q h).cspValue rfl P g
      = ∑ c, roundWeight (precN (k := k) (q := q) L η Q) (wQ D ε Q) c *
          (if P (constraintTuple (Q.toUG hA hB hU) (gFold Q g) (eFun Q k (cE c)) (zFun (cZ c)))
            then 1 else 0) := by
    unfold WeightedTupleInstance.cspValue
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc := constraint_eq hA hB hU g c
    simp only [Fin.cast_eq_self] at hc ⊢
    congr 1
    · unfold WeightedTupleInstance.cw roundWeight roundTotal
      simp only [amCore, cmultV_eq h0 h1]
      rfl
    · exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0) (congrArg P hc)
  rw [hcsp]
  refine (abs_sum_sub_roundWeight_le (wQ_nonneg h0 h1) (sum_wQ hA hB hU)
    (by rw [Fintype.card_fin]; exact nCon_lt_precN η) _ (fun c => by split_ifs <;> norm_num)
    (fun c => by split_ifs <;> norm_num)).trans ?_
  rw [Fintype.card_fin]
  exact two_mul_div_precN_le (k := k) (q := q) (L := L) (Q := Q) hη

end Bridge

/-! ## Target predicates and the promise transfer -/

/-- Target YES: a `k`-ary instance with an assignment of `P`-CSP value at least `θ`. -/
def AMYes (P : (Fin k → Fin q) → Bool) (θ : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = k, ∃ g : Fin T.nV → Fin q, θ ≤ T.cspValue hk P g

/-- Target NO: a `k`-ary instance all of whose assignments have `P`-CSP value at most `θ`. -/
def AMNo (P : (Fin k → Fin q) → Bool) (θ : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = k, ∀ g : Fin T.nV → Fin q, T.cspValue hk P g ≤ θ

section Promise

variable (D : PairwiseDistQ k q P) {ε : ℚ} {L : ℕ} [NeZero L] {η : ℚ} {Q : MultWeightedGame}

/-- **Completeness** (Lemma 6.1 through the map): a `MainYesK` game goes to an instance with an
assignment of value `≥ ½ - δ - ε - η` (the encoded dictator). -/
theorem am_yes (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hη : 0 < η) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : MainYesK L δ Q) : AMYes P (1 / 2 - δ - ε - η) (amMult D ε L η Q) := by
  have hpos := total_pos h.1 h.2.1 h.2.2.1 h0 h1 η (D := D)
  rw [amMult_eq_core D ε L η Q hpos]
  obtain ⟨c, hc⟩ := MainYesK.toUG h
  have h0' : (0 : ℝ) ≤ ε := by exact_mod_cast h0
  have h1' : (ε : ℝ) ≤ 1 := by exact_mod_cast h1
  have hv := completeness' (Q.toUG h.1 h.2.1 h.2.2.1) D.toReal h0' h1' c hc (by linarith)
  refine ⟨rfl, gUnfold Q (dictator (Q.toUG h.1 h.2.1 h.2.2.1) c), ?_⟩
  have hb := core_bridge D ε η h.1 h.2.1 h.2.2.1 h0 h1 hη hpos
    (gUnfold Q (dictator (Q.toUG h.1 h.2.1 h.2.2.1) c))
  rw [gFold_gUnfold Q (dictator_isFolded _ c)] at hb
  have key : value (Q.toUG h.1 h.2.1 h.2.2.1) D.toReal (ε : ℝ)
      (dictator (Q.toUG h.1 h.2.1 h.2.2.1) c) - η
      ≤ (amCore D ε L η Q hpos).cspValue rfl P
          (gUnfold Q (dictator (Q.toUG h.1 h.2.1 h.2.2.1) c)) := by
    have := (abs_le.1 hb).1
    linarith
  exact le_trans (by linarith) key

/-- **Soundness** through the map: if every folded assignment of every unique game with
`val ≤ δ` has value `≤ θ` (the shape of `AMSoundness`), then a `MainNoK` game goes to an instance
all of whose assignments have value `≤ θ + η`. -/
theorem am_no (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hη : 0 < η) {δ θ : ℝ}
    (hsnd : ∀ (A B Ed : Type) [Fintype A] (L : ℕ) (G : UGInstance A B Ed L),
      (∀ c : G.Labeling, G.val c ≤ δ) →
        ∀ f : B → (Fin L → Fin q) → Fin q, IsFolded f → value G D.toReal (ε : ℝ) f ≤ θ)
    (h : MainNoK L δ Q) : AMNo P (θ + η) (amMult D ε L η Q) := by
  have hpos := total_pos h.1 h.2.1 h.2.2.1 h0 h1 η (D := D)
  rw [amMult_eq_core D ε L η Q hpos]
  refine ⟨rfl, fun g => ?_⟩
  have hb := core_bridge D ε η h.1 h.2.1 h.2.2.1 h0 h1 hη hpos g
  have hv := hsnd _ _ _ L (Q.toUG h.1 h.2.1 h.2.2.1) (MainNoK.toUG h) (gFold Q g)
    (gFold_isFolded Q g)
  exact (sub_le_iff_le_add.1 (abs_le.1 hb).2).trans (by linarith)

end Promise

end Hardness.BhangaleKhot.Poly.Apps.AM
