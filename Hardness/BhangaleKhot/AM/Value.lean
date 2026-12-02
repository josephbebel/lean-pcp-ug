import Hardness.BhangaleKhot.AM.Noise

/-!
# Austrin–Mossel soundness: the value of a folded assignment as a product expectation

For a left vertex `u`, average the neighbours' tables into

  `g_{u,a}(x) = ∑_e condEdge(u, e) · [f(v_e, x ∘ π_e) = a]`.

Because the `k` neighbours are drawn independently, the contribution of `u` to
`PairwiseIndependent.value` is exactly

  `∑_z ν^L(z) ∑_{t ∈ P⁻¹(1)} ∏ⱼ g_{u,tⱼ}(z_{·j})`,

and folding makes every `g_{u,a}` have uniform mean `(∑_e condEdge(u,e))/q ≤ 1/q`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.AMSoundness

open UniqueGames.DKKMS BhangaleKhot BhangaleKhot.PairwiseIndependent

variable {q : ℕ} [NeZero q] {k : ℕ} {P : (Fin k → Fin q) → Bool}
variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

/-- The indicator table `[f(v, x) = a]`. -/
def indFun (f : B → (Fin L → Fin q) → Fin q) (v : B) (a : Fin q) (x : Fin L → Fin q) : ℝ :=
  if f v x = a then 1 else 0

/-- The neighbour-averaged table `g_{u,a}(x) = ∑_e condEdge(u, e) · [f(v_e, x ∘ π_e) = a]`. -/
def gFun (f : B → (Fin L → Fin q) → Fin q) (u : A) (a : Fin q) (x : Fin L → Fin q) : ℝ :=
  ∑ e ∈ G.game.edges, condEdge G u e * indFun f (G.game.right e) a (fun i => x (G.perm e i))

omit [NeZero q] in
theorem indFun_mem_Icc (f : B → (Fin L → Fin q) → Fin q) (v : B) (a : Fin q) (x : Fin L → Fin q) :
    0 ≤ indFun f v a x ∧ indFun f v a x ≤ 1 := by
  unfold indFun; split_ifs <;> norm_num

theorem condEdge_eq_zero_of_leftMass (u : A) (hu : leftMass G.game u = 0) (e : Ed) :
    condEdge G u e = 0 := by
  unfold condEdge; split_ifs <;> simp [hu]

theorem sum_condEdge_le_one (u : A) : ∑ e ∈ G.game.edges, condEdge G u e ≤ 1 := by
  by_cases hu : leftMass G.game u = 0
  · simp [condEdge_eq_zero_of_leftMass G u hu]
  · rw [sum_condEdge G u hu]

omit [NeZero q] in
theorem gFun_mem_Icc (f : B → (Fin L → Fin q) → Fin q) (u : A) (a : Fin q) (x : Fin L → Fin q) :
    0 ≤ gFun G f u a x ∧ gFun G f u a x ≤ 1 := by
  unfold gFun
  constructor
  · exact Finset.sum_nonneg fun e he =>
      mul_nonneg (condEdge_nonneg G u e he) (indFun_mem_Icc f _ a _).1
  · calc ∑ e ∈ G.game.edges, condEdge G u e * indFun f (G.game.right e) a (fun i => x (G.perm e i))
        ≤ ∑ e ∈ G.game.edges, condEdge G u e := Finset.sum_le_sum fun e he => by
          have := indFun_mem_Icc f (G.game.right e) a (fun i => x (G.perm e i))
          have := condEdge_nonneg G u e he
          nlinarith
      _ ≤ 1 := sum_condEdge_le_one G u

/-! ## The product identity -/

omit [NeZero q] in
theorem ite_P_eq_sum (b : Fin k → Fin q) :
    (if P b then (1 : ℝ) else 0)
      = ∑ t, (if P t then (1 : ℝ) else 0) * ∏ j, (if b j = t j then (1 : ℝ) else 0) := by
  classical
  have hpt : ∀ t : Fin k → Fin q,
      (if P t then (1 : ℝ) else 0) * ∏ j, (if b j = t j then (1 : ℝ) else 0)
        = if t = b then (if P t then (1 : ℝ) else 0) else 0 := by
    intro t
    by_cases h : t = b
    · subst h; simp
    · obtain ⟨j, hj⟩ : ∃ j, b j ≠ t j := by
        by_contra hc; push_neg at hc; exact h (funext fun j => (hc j).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
      simp [h]
  rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_ite_eq']
  simp

/-- **The contribution of `u`** as a product expectation of the averaged tables. -/
theorem inner_eq_prod (D : PairwiseDist k q P) (ε : ℝ) (f : B → (Fin L → Fin q) → Fin q)
    (u : A) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
        tupleWeight G k u e * innerValue G D ε f e
      = ∑ t, (if P t then (1 : ℝ) else 0) *
          ∑ z : Fin L → Fin k → Fin q,
            (∏ l, noisyWeight D ε (z l)) * ∏ j, gFun G f u (t j) (fun l => z l j) := by
  classical
  unfold innerValue tupleWeight
  simp_rw [ite_P_eq_sum (P := P) (constraintTuple G f _ _)]
  simp_rw [Finset.mul_sum]
  -- move the edge-tuple sum innermost
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Fintype.piFinset fun _ : Fin k => G.game.edges)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
  have hfac : ∀ e : Fin k → Ed,
      (∏ j, condEdge G u (e j)) * ((∏ i, noisyWeight D ε (z i)) *
        ((if P t then (1 : ℝ) else 0) *
          ∏ j, (if constraintTuple G f e z j = t j then (1 : ℝ) else 0)))
        = (if P t then (1 : ℝ) else 0) * ((∏ i, noisyWeight D ε (z i)) *
          ∏ j, (condEdge G u (e j) *
            indFun f (G.game.right (e j)) (t j) (fun i => z (G.perm (e j) i) j))) := by
    intro e
    rw [Finset.prod_mul_distrib]
    unfold indFun constraintTuple
    ring
  simp_rw [hfac, ← Finset.mul_sum]
  congr 2
  rw [← Finset.prod_univ_sum (fun _ : Fin k => G.game.edges)
    (fun j e' => condEdge G u e' * indFun f (G.game.right e') (t j) (fun i => z (G.perm e' i) j))]
  rfl

/-- `PairwiseIndependent.value` as a sum of product expectations. -/
theorem value_eq_sum_prod [Fintype A] (D : PairwiseDist k q P) (ε : ℝ)
    (f : B → (Fin L → Fin q) → Fin q) :
    value G D ε f = ∑ u, leftMass G.game u *
      ∑ t, (if P t then (1 : ℝ) else 0) *
        ∑ z : Fin L → Fin k → Fin q,
          (∏ l, noisyWeight D ε (z l)) * ∏ j, gFun G f u (t j) (fun l => z l j) := by
  unfold value
  simp_rw [inner_eq_prod]

/-! ## Elementary bounds -/

theorem sum_leftMass [Fintype A] : ∑ u, leftMass G.game u = 1 := by
  classical
  unfold leftMass
  rw [Finset.sum_comm]
  simp [G.game.weight_total]

theorem sum_tupleWeight_le_one (u : A) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges), tupleWeight G k u e ≤ 1 := by
  by_cases hu : leftMass G.game u = 0
  · unfold tupleWeight
    rw [← Finset.prod_univ_sum (fun _ : Fin k => G.game.edges)]
    simp_rw [condEdge_eq_zero_of_leftMass G u hu, Finset.sum_const_zero]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rw [Finset.prod_const, zero_pow (by simp; omega)]; norm_num
  · rw [sum_tupleWeight G k u hu]

theorem innerValue_le_one (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (f : B → (Fin L → Fin q) → Fin q) (e : Fin k → Ed) : innerValue G D ε f e ≤ 1 := by
  unfold innerValue
  calc ∑ z : Fin L → Fin k → Fin q, (∏ i, noisyWeight D ε (z i)) *
        (if P (constraintTuple G f e z) then (1 : ℝ) else 0)
      ≤ ∑ z : Fin L → Fin k → Fin q, ∏ i, noisyWeight D ε (z i) :=
        Finset.sum_le_sum fun z _ => by
          have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) =>
            noisyWeight_nonneg D h0 h1 (z i)
          split_ifs <;> nlinarith
    _ = 1 := sum_prod_eq_one _ (sum_noisyWeight D ε)

theorem contribution_le_one (D : PairwiseDist k q P) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (f : B → (Fin L → Fin q) → Fin q) (u : A) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges),
        tupleWeight G k u e * innerValue G D ε f e ≤ 1 :=
  calc _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : Fin k => G.game.edges), tupleWeight G k u e :=
        Finset.sum_le_sum fun e he => by
          have := tupleWeight_nonneg G k u he
          have := innerValue_le_one G D h0 h1 f e
          nlinarith
    _ ≤ 1 := sum_tupleWeight_le_one G u

/-! ## Folding -/

/-- A folded table takes every value on exactly a `1/q` fraction of `[q]^L`. -/
theorem folded_mean (f : B → (Fin L → Fin q) → Fin q) (hf : IsFolded f) (v : B) (a : Fin q) :
    ∑ x : Fin L → Fin q, (1 / (q : ℝ)) ^ L * indFun f v a x = 1 / q := by
  classical
  have hq : (q : ℝ) ≠ 0 := q_pos.ne'
  -- all fibres have the same size
  have hshift : ∀ b : Fin q, ∑ x : Fin L → Fin q, indFun f v b x
      = ∑ x : Fin L → Fin q, indFun f v 0 x := by
    intro b
    let eb : (Fin L → Fin q) ≃ (Fin L → Fin q) :=
      { toFun := fun x i => x i + b, invFun := fun x i => x i - b,
        left_inv := fun x => by funext i; simp, right_inv := fun x => by funext i; simp }
    rw [← eb.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold indFun
    show (if f v (fun i => x i + b) = b then (1 : ℝ) else 0) = if f v x = 0 then 1 else 0
    rw [hf v x b]
    simp
  have htot : ∑ b : Fin q, ∑ x : Fin L → Fin q, indFun f v b x = (q : ℝ) ^ L := by
    rw [Finset.sum_comm]
    have : ∀ x : Fin L → Fin q, ∑ b : Fin q, indFun f v b x = 1 := by
      intro x; unfold indFun; simp [Finset.sum_ite_eq]
    simp [this]
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  rw [← Finset.mul_sum, hshift a]
  have h0 : ∑ x : Fin L → Fin q, indFun f v 0 x = (q : ℝ) ^ L / q := by
    field_simp; linarith
  rw [h0, one_div_pow]
  field_simp

/-- Uniform mean of the averaged table: `E g_{u,a} = (∑_e condEdge(u, e)) / q`. -/
theorem gFun_mean (f : B → (Fin L → Fin q) → Fin q) (hf : IsFolded f) (u : A) (a : Fin q) :
    ∑ x : Fin L → Fin q, (1 / (q : ℝ)) ^ L * gFun G f u a x
      = (∑ e ∈ G.game.edges, condEdge G u e) * (1 / q) := by
  unfold gFun
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  let eπ : (Fin L → Fin q) ≃ (Fin L → Fin q) :=
    { toFun := fun x i => x (G.perm e i), invFun := fun x i => x ((G.perm e).symm i),
      left_inv := fun x => by funext i; simp, right_inv := fun x => by funext i; simp }
  have h := folded_mean f hf (G.game.right e) a
  have h2 : ∑ x, (1 / (q : ℝ)) ^ L * indFun f (G.game.right e) a (eπ x) = 1 / q := by
    rw [eπ.sum_comp (fun y => (1 / (q : ℝ)) ^ L * indFun f (G.game.right e) a y)]; exact h
  have : ∀ x : Fin L → Fin q, (1 / (q : ℝ)) ^ L *
      (condEdge G u e * indFun f (G.game.right e) a (fun i => x (G.perm e i)))
        = condEdge G u e * ((1 / (q : ℝ)) ^ L *
            indFun f (G.game.right e) a (eπ x)) := fun x => by
    change _ = condEdge G u e * ((1 / (q : ℝ)) ^ L *
      indFun f (G.game.right e) a (fun i => x (G.perm e i)))
    ring
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, h2]

theorem gFun_mean_le (f : B → (Fin L → Fin q) → Fin q) (hf : IsFolded f) (u : A) (a : Fin q) :
    0 ≤ ∑ x : Fin L → Fin q, (1 / (q : ℝ)) ^ L * gFun G f u a x ∧
      ∑ x : Fin L → Fin q, (1 / (q : ℝ)) ^ L * gFun G f u a x ≤ 1 / q := by
  rw [gFun_mean G f hf u a]
  have hq := q_pos (q := q)
  have h1 := sum_condEdge_le_one G u
  have h0 : 0 ≤ ∑ e ∈ G.game.edges, condEdge G u e :=
    Finset.sum_nonneg fun e he => condEdge_nonneg G u e he
  constructor
  · positivity
  · have : 0 ≤ 1 / (q : ℝ) := by positivity
    nlinarith

end Hardness.BhangaleKhot.AMSoundness
