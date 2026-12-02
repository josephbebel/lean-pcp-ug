import UniqueGames.AKKSTV.FeigeLovasz.StrongDuality
import UniqueGames.AKKSTV.Section4.RelaxationGap

/-!
# Feige–Lovász bound and parallel repetition for expanding unique games (AKKSTV §4)

Section 4 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding
Constraint Graphs are Easy*.

* `value_parallelRepeat_le_of_bound`: if every feasible vector solution of the Feige–Lovász SDP
  has objective at most `t`, the value of the `n`-fold repeated game is at most `t ^ n`.  The
  proof is strong duality for one round (`exists_isDual_of_bound`), tensorization of the dual
  certificate (`IsDual.parallelRepeat`) and weak duality for the repeated game.
* `feigeLovasz` (Theorem 4.1): `value (G^n) ≤ σ̄(G)^n`; `feigeLovasz_amortized` gives the
  amortized form `value (G^n)^{1/n} ≤ σ̄(G)`, and `value_le_sigmaBar` the relaxation bound
  `value G ≤ σ̄(G)`.
* `symInstance`: the bipartite game as a unique-game instance on `X ⊕ Y`, each question
  appearing in both orientations; a feasible solution gives a vector family on `X ⊕ Y` with
  defect `1 − flObj` (`sym_defect_eq`).
* `theorem_4_3` (Theorem 4.3): parallel repetition for unique games whose symmetrization is a
  regular spectral expander.
-/

namespace UniqueGames.AKKSTV.FL

open Games
open scoped BigOperators InnerProductSpace
open Probability

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

section Bipartite

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]

theorem sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha _), ih, pow_succ]

/-- **Multiplicativity of the relaxation, in bound form.**  If every feasible vector solution
of the Feige–Lovász SDP of `G` has objective at most `t`, the `n`-fold repeated game has value at
most `t ^ n`. -/
theorem value_parallelRepeat_le_of_bound [Nonempty S] (G : UniqueGame X Y S) {t : ℝ}
    (ht : ∀ (d : ℕ) (b : X → S → Vec d) (c : Y → S → Vec d), FeasibleFL b c → flObj G b c ≤ t)
    (n : ℕ) : (G.parallelRepeat n).value ≤ t ^ n := by
  obtain ⟨N, α, β, lam, mu, hdual, hsum⟩ := exists_isDual_of_bound G ht
  have hdn := hdual.parallelRepeat n
  have hl : ∀ x x', 0 ≤ lam x x' := hdual.1
  have hm : ∀ y y', 0 ≤ mu y y' := hdual.2.1
  set Λ : ℝ := ∑ x, ∑ x', lam x x' with hΛ
  set M : ℝ := ∑ y, ∑ y', mu y y' with hM
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => hl x x'
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => hm x x'
  have hamgm : Real.sqrt Λ * Real.sqrt M ≤ t := by
    nlinarith [sq_nonneg (Real.sqrt Λ - Real.sqrt M), Real.sq_sqrt hΛ0, Real.sq_sqrt hM0]
  have hprod : 0 ≤ Real.sqrt Λ * Real.sqrt M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply ProjectionGame.value_le_of_forall_strategy
  intro σ
  have hw := winProb_le_of_isDual (G.parallelRepeat n) hdn σ
  rw [sum_prod_pairs lam n, sum_prod_pairs mu n, sqrt_pow_eq hΛ0, sqrt_pow_eq hM0,
    ← mul_pow] at hw
  exact hw.trans (pow_le_pow_left₀ hprod hamgm n)

/-- A feasible solution has objective at most `1` (Cauchy–Schwarz and the diagonal Gram bounds). -/
theorem flObj_le_one (G : UniqueGame X Y S) {d : ℕ} {b : X → S → Vec d} {c : Y → S → Vec d}
    (h : FeasibleFL b c) : flObj G b c ≤ 1 := by
  obtain ⟨_, hb, hc⟩ := h
  have hdiag : ∀ x, ∑ i, ‖b x i‖ ^ 2 ≤ 1 := by
    intro x
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hb x x)
    rw [← real_inner_self_eq_norm_sq]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i' => |⟪b x i, b x i'⟫_ℝ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hdiag' : ∀ y, ∑ j, ‖c y j‖ ^ 2 ≤ 1 := by
    intro y
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hc y y)
    rw [← real_inner_self_eq_norm_sq]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i' => |⟪c y i, c y i'⟫_ℝ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hxy : ∀ x y, ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ ≤ 1 := by
    intro x y
    have h1 : ∀ j, ⟪b x (G.perm x y j), c y j⟫_ℝ ≤
        (‖b x (G.perm x y j)‖ ^ 2 + ‖c y j‖ ^ 2) / 2 := by
      intro j
      have := real_inner_le_norm (b x (G.perm x y j)) (c y j)
      nlinarith [sq_nonneg (‖b x (G.perm x y j)‖ - ‖c y j‖), norm_nonneg (b x (G.perm x y j)),
        norm_nonneg (c y j)]
    calc ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ
        ≤ ∑ j, (‖b x (G.perm x y j)‖ ^ 2 + ‖c y j‖ ^ 2) / 2 := Finset.sum_le_sum fun j _ => h1 j
      _ = ((∑ j, ‖b x (G.perm x y j)‖ ^ 2) + ∑ j, ‖c y j‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ((∑ i, ‖b x i‖ ^ 2) + ∑ j, ‖c y j‖ ^ 2) / 2 := by
          rw [Equiv.sum_comp (G.perm x y) (fun i => ‖b x i‖ ^ 2)]
      _ ≤ 1 := by linarith [hdiag x, hdiag' y]
  unfold flObj
  calc ∑ x, ∑ y, (G.q.p (x, y) : ℝ) * ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ
      ≤ ∑ x, ∑ y, (G.q.p (x, y) : ℝ) * 1 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hxy x y) (NNReal.coe_nonneg _)
    _ = 1 := by
        simp only [mul_one]
        rw [← Fintype.sum_prod_type' (f := fun x y => (G.q.p (x, y) : ℝ))]
        exact_mod_cast G.q.mass_one

theorem feasible_zero (d : ℕ) : FeasibleFL (X := X) (Y := Y) (S := S)
    (fun _ _ => (0 : Vec d)) (fun _ _ => (0 : Vec d)) := by
  refine ⟨fun _ _ _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩

theorem flObj_zero (G : UniqueGame X Y S) (d : ℕ) :
    flObj G (fun _ _ => (0 : Vec d)) (fun _ _ => (0 : Vec d)) = 0 := by
  simp [flObj]

theorem sigmaBar_bddAbove (G : UniqueGame X Y S) :
    BddAbove {r : ℝ | ∃ (d : ℕ) (b : X → S → Vec d) (c : Y → S → Vec d),
      FeasibleFL b c ∧ flObj G b c = r} := by
  refine ⟨1, ?_⟩
  rintro r ⟨d, b, c, hf, rfl⟩
  exact flObj_le_one G hf

theorem flObj_le_sigmaBar (G : UniqueGame X Y S) {d : ℕ} {b : X → S → Vec d}
    {c : Y → S → Vec d} (h : FeasibleFL b c) : flObj G b c ≤ sigmaBar G :=
  le_csSup (sigmaBar_bddAbove G) ⟨d, b, c, h, rfl⟩

theorem sigmaBar_nonneg (G : UniqueGame X Y S) : 0 ≤ sigmaBar G := by
  have := flObj_le_sigmaBar G (feasible_zero (X := X) (Y := Y) (S := S) 0)
  rwa [flObj_zero] at this

/-- **Feige–Lovász (Theorem 4.1 of AKKSTV)**: the value of the `n`-fold repeated game is at most
`σ̄(G)^n`. -/
theorem feigeLovasz [Nonempty S] (G : UniqueGame X Y S) (n : ℕ) :
    (G.parallelRepeat n).value ≤ sigmaBar G ^ n :=
  value_parallelRepeat_le_of_bound G (fun _ _ _ h => flObj_le_sigmaBar G h) n

/-- The amortized value is at most `σ̄(G)`: `value (G^n)^{1/n} ≤ σ̄(G)` for every `n ≥ 1`. -/
theorem feigeLovasz_amortized [Nonempty S] (G : UniqueGame X Y S) {n : ℕ} (hn : 1 ≤ n) :
    (G.parallelRepeat n).value ^ ((1 : ℝ) / n) ≤ sigmaBar G := by
  have h0 : 0 ≤ (G.parallelRepeat n).value := ProjectionGame.value_nonneg _
  have h1 := feigeLovasz G n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  calc (G.parallelRepeat n).value ^ ((1 : ℝ) / n)
      ≤ (sigmaBar G ^ n) ^ ((1 : ℝ) / n) :=
        Real.rpow_le_rpow h0 h1 (by positivity)
    _ = sigmaBar G := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sigmaBar_nonneg G)]
        simp [hn']

/-- Integral strategies give feasible solutions of the Feige–Lovász SDP, so `σ̄` relaxes the game
value: `value G ≤ σ̄(G)`. -/
theorem value_le_sigmaBar [Nonempty S] (G : UniqueGame X Y S) :
    G.value ≤ sigmaBar G := by
  classical
  unfold UniqueGame.value
  apply ProjectionGame.value_le_of_forall_strategy
  intro σ
  set e : Vec 1 := EuclideanSpace.single (0 : Fin 1) 1 with he
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [he]
  let b : X → S → Vec 1 := fun x i => (if σ.1 x = i then (1 : ℝ) else 0) • e
  let c : Y → S → Vec 1 := fun y j => (if σ.2 y = j then (1 : ℝ) else 0) • e
  have hbb : ∀ x x' i i', ⟪b x i, b x' i'⟫_ℝ =
      (if σ.1 x = i then (1 : ℝ) else 0) * (if σ.1 x' = i' then (1 : ℝ) else 0) := by
    intro x x' i i'; simp only [b]; rw [inner_smul_smul', hee, mul_one]
  have hcc : ∀ y y' j j', ⟪c y j, c y' j'⟫_ℝ =
      (if σ.2 y = j then (1 : ℝ) else 0) * (if σ.2 y' = j' then (1 : ℝ) else 0) := by
    intro y y' i i'; simp only [c]; rw [inner_smul_smul', hee, mul_one]
  have hbc : ∀ x y i j, ⟪b x i, c y j⟫_ℝ =
      (if σ.1 x = i then (1 : ℝ) else 0) * (if σ.2 y = j then (1 : ℝ) else 0) := by
    intro x y i j; simp only [b, c]; rw [inner_smul_smul', hee, mul_one]
  have hfeas : FeasibleFL b c := by
    refine ⟨fun x y i j => ?_, fun x x' => ?_, fun y y' => ?_⟩
    · rw [hbc]; positivity
    · simp only [hbb]
      have : ∀ i i' : S, |(if σ.1 x = i then (1 : ℝ) else 0) * (if σ.1 x' = i' then (1 : ℝ) else 0)| =
          (if σ.1 x = i then (1 : ℝ) else 0) * (if σ.1 x' = i' then (1 : ℝ) else 0) :=
        fun i i' => abs_of_nonneg (by positivity)
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => this i i']
      simp [Finset.sum_ite_eq]
    · simp only [hcc]
      have : ∀ i i' : S, |(if σ.2 y = i then (1 : ℝ) else 0) * (if σ.2 y' = i' then (1 : ℝ) else 0)| =
          (if σ.2 y = i then (1 : ℝ) else 0) * (if σ.2 y' = i' then (1 : ℝ) else 0) :=
        fun i i' => abs_of_nonneg (by positivity)
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => this i i']
      simp [Finset.sum_ite_eq]
  have hobj : flObj G b c = G.toProjectionGame.winProb σ := by
    rw [winProb_eq]
    unfold flObj
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [hbc]
    by_cases h : σ.1 x = G.perm x y (σ.2 y)
    · simp [h, Finset.sum_ite_eq]
    · simp [h]
  rw [← hobj]
  exact flObj_le_sigmaBar G hfeas

end Bipartite

section Symmetrization

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]

/-- Edge masses of the symmetrization of a bipartite game: the question `(x, y)` is
presented as the ordered pairs `(x, y)` and `(y, x)`, each with half its mass. -/
def symMass (G : UniqueGame X Y S) : (X ⊕ Y) × (X ⊕ Y) → NNReal := fun e =>
  match e with
  | (Sum.inl x, Sum.inr y) => G.q.p (x, y) / 2
  | (Sum.inr y, Sum.inl x) => G.q.p (x, y) / 2
  | _ => 0

theorem symMass_sum (G : UniqueGame X Y S) : ∑ e, symMass G e = 1 := by
  have h1 : (∑ x, ∑ y, G.q.p (x, y)) = 1 := by
    rw [← Fintype.sum_prod_type' (f := fun x y => G.q.p (x, y))]
    exact G.q.mass_one
  have h2 : (∑ y, ∑ x, G.q.p (x, y)) = 1 := by rw [Finset.sum_comm]; exact h1
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, symMass, Finset.sum_const_zero,
    zero_add, add_zero, ← Finset.sum_div]
  rw [h1, h2]
  apply NNReal.coe_injective
  push_cast; norm_num

/-- The symmetrized unique-game instance on `X ⊕ Y`: the bipartite game viewed as a
constraint graph, with each edge present in both orientations. -/
def symInstance (G : UniqueGame X Y S) : UGInstance (X ⊕ Y) S where
  edges := ⟨symMass G, symMass_sum G⟩
  perm := fun u v =>
    match u, v with
    | Sum.inl x, Sum.inr y => (G.perm x y).symm
    | Sum.inr y, Sum.inl x => G.perm x y
    | _, _ => 1

theorem symInstance_loopless (G : UniqueGame X Y S) (u : X ⊕ Y) :
    (symInstance G).edges.p (u, u) = 0 := by
  rcases u with x | y <;> rfl

theorem symInstance_value (G : UniqueGame X Y S) (Λ : X ⊕ Y → S) :
    (symInstance G).value Λ =
      G.toProjectionGame.winProb (fun x => Λ (Sum.inl x), fun y => Λ (Sum.inr y)) := by
  rw [winProb_eq]
  unfold UGInstance.value FDist.prob FDist.probNNReal
  have hxx : ∀ x x', (if (symInstance G).perm (Sum.inl x) (Sum.inl x') (Λ (Sum.inl x)) =
      Λ (Sum.inl x') then (symInstance G).edges.p (Sum.inl x, Sum.inl x') else 0) = 0 := by
    intro x x'; split_ifs <;> rfl
  have hyy : ∀ y y', (if (symInstance G).perm (Sum.inr y) (Sum.inr y') (Λ (Sum.inr y)) =
      Λ (Sum.inr y') then (symInstance G).edges.p (Sum.inr y, Sum.inr y') else 0) = 0 := by
    intro y y'; split_ifs <;> rfl
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, hxx, hyy, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y)), ← Finset.sum_add_distrib]
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc : ((symInstance G).perm (Sum.inl x) (Sum.inr y) (Λ (Sum.inl x)) = Λ (Sum.inr y)) ↔
      Λ (Sum.inl x) = G.perm x y (Λ (Sum.inr y)) := by
    show (G.perm x y).symm (Λ (Sum.inl x)) = Λ (Sum.inr y) ↔ _
    rw [Equiv.symm_apply_eq]
  have hc' : ((symInstance G).perm (Sum.inr y) (Sum.inl x) (Λ (Sum.inr y)) = Λ (Sum.inl x)) ↔
      Λ (Sum.inl x) = G.perm x y (Λ (Sum.inr y)) := by
    show G.perm x y (Λ (Sum.inr y)) = Λ (Sum.inl x) ↔ _
    exact eq_comm
  by_cases h : Λ (Sum.inl x) = G.perm x y (Λ (Sum.inr y))
  · rw [if_pos (hc.mpr h), if_pos (hc'.mpr h), if_pos h]
    show ((G.q.p (x, y) / 2 : NNReal) + (G.q.p (x, y) / 2 : NNReal) : NNReal).toReal = _
    push_cast; ring
  · simp [hc, hc', h]

theorem symInstance_opt_le [Nonempty S] (G : UniqueGame X Y S) :
    (symInstance G).opt ≤ G.value := by
  classical
  unfold UGInstance.opt
  apply Finset.max'_le
  intro v hv
  obtain ⟨Λ, _, rfl⟩ := Finset.mem_image.mp hv
  rw [symInstance_value]
  exact ProjectionGame.strategyValue_le_value _ _

/-- The vector family on `X ⊕ Y` that is `b` on `X` and `c` on `Y`. -/
def bsym {H : Type*} (b : X → S → H) (c : Y → S → H) : X ⊕ Y → S → H :=
  fun u i => Sum.elim (fun x => b x i) (fun y => c y i) u

/-- The weighted defect of `bsym b c` on the symmetrized instance is `1 - flObj G b c`. -/
theorem sym_defect_eq (G : UniqueGame X Y S) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : X → S → H) (c : Y → S → H) :
    ∑ e : (X ⊕ Y) × (X ⊕ Y), ((symInstance G).edges.p e : ℝ) *
      (1 - ∑ i : S, ⟪bsym b c e.1 i, bsym b c e.2 ((symInstance G).perm e.1 e.2 i)⟫_ℝ) =
      1 - flObj G b c := by
  have hT : ∀ x y, ∑ i : S, ⟪b x i, c y ((G.perm x y).symm i)⟫_ℝ =
      ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ := by
    intro x y
    rw [← Equiv.sum_comp (G.perm x y) (fun i => ⟪b x i, c y ((G.perm x y).symm i)⟫_ℝ)]
    simp
  have hT' : ∀ x y, ∑ i : S, ⟪c y i, b x (G.perm x y i)⟫_ℝ =
      ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ := by
    intro x y
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  have h1 : (∑ x, ∑ y, (G.q.p (x, y) : ℝ)) = 1 := by
    rw [← Fintype.sum_prod_type' (f := fun x y => (G.q.p (x, y) : ℝ))]
    exact_mod_cast G.q.mass_one
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have e1 : ∀ x x', ((symInstance G).edges.p (Sum.inl x, Sum.inl x') : ℝ) = 0 := fun _ _ => rfl
  have e2 : ∀ y y', ((symInstance G).edges.p (Sum.inr y, Sum.inr y') : ℝ) = 0 := fun _ _ => rfl
  have e3 : ∀ x y, ((symInstance G).edges.p (Sum.inl x, Sum.inr y) : ℝ) =
      (G.q.p (x, y) : ℝ) / 2 := fun _ _ => by
    show ((G.q.p (_, _) / 2 : NNReal) : ℝ) = _; push_cast; rfl
  have e4 : ∀ x y, ((symInstance G).edges.p (Sum.inr y, Sum.inl x) : ℝ) =
      (G.q.p (x, y) : ℝ) / 2 := fun _ _ => by
    show ((G.q.p (_, _) / 2 : NNReal) : ℝ) = _; push_cast; rfl
  simp only [e1, e2, e3, e4, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have e5 : ∀ x y, ∑ i : S, ⟪bsym b c (Sum.inl x) i,
      bsym b c (Sum.inr y) ((symInstance G).perm (Sum.inl x) (Sum.inr y) i)⟫_ℝ =
      ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ := fun x y => hT x y
  have e6 : ∀ x y, ∑ i : S, ⟪bsym b c (Sum.inr y) i,
      bsym b c (Sum.inl x) ((symInstance G).perm (Sum.inr y) (Sum.inl x) i)⟫_ℝ =
      ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ := fun x y => hT' x y
  simp only [e5, e6]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Y)), ← Finset.sum_add_distrib]
  unfold flObj
  have : ∀ x, ∑ y, (G.q.p (x, y) : ℝ) / 2 * (1 - ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ) +
      ∑ y, (G.q.p (x, y) : ℝ) / 2 * (1 - ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ) =
      ∑ y, (G.q.p (x, y) : ℝ) - ∑ y, (G.q.p (x, y) : ℝ) *
        ∑ j, ⟪b x (G.perm x y j), c y j⟫_ℝ := by
    intro x
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [this]
  rw [Finset.sum_sub_distrib, h1]

/-- The vector family `bsym b c` of a feasible solution satisfies the local Gram bound
`∑ᵢ ∑ⱼ |⟪b u i, b u j⟫| ≤ 1` at every vertex, the hypothesis of `theorem_4_3_source_defect`. -/
theorem bsym_budget {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : X → S → H} {c : Y → S → H} (h : FeasibleFL b c) (u : X ⊕ Y) :
    ∑ i : S, ∑ j : S, |⟪bsym b c u i, bsym b c u j⟫_ℝ| ≤ 1 := by
  rcases u with x | y
  · exact h.2.1 x x
  · exact h.2.2 y y

end Symmetrization

section Main

universe u v

/-- **Theorem 4.3 of AKKSTV** (parallel repetition for expanding unique games).  There is a
universal constant `c > 0` such that for every bipartite unique game `G` whose symmetrization is
regular with spectral gap `λ ∈ (0, 2]` and whose value is at most `1 - ε` (`0 < ε ≤ 1/2`), the
`n`-fold repetition has value at most `(1 - c λ ε / log (1/ε))^n`.

The paper's proof ends with the multiplied-log `λ ε log (1/ε)`; that line does not follow from
its premises, and the denominator-log statement proved here is the intended theorem (see
`UniqueGames/AKKSTV/ERRATA.md` E232). -/
theorem theorem_4_3 :
    ∃ c : ℝ, 0 < c ∧
      ∀ {X Y : Type u} {S : Type v} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
        [Nonempty S] [Nonempty X] (G : UniqueGame X Y S) {lam ε : ℝ},
        HasUniformVertexMarginals (symInstance G) → 0 < lam → lam ≤ 2 →
        HasScalarSpectralGap (symInstance G) lam → 0 < ε → ε ≤ 1 / 2 → G.value ≤ 1 - ε →
        ∀ n : ℕ, (G.parallelRepeat n).value ≤ (1 - c * lam * ε / Real.log (1 / ε)) ^ n := by
  obtain ⟨c, hc, hsrc⟩ := theorem_4_3_source_defect.{u, v, 0}
  refine ⟨c, hc, ?_⟩
  intro X Y S _ _ _ _ _ _ G lam ε hreg hlam hlam2 hgap hε hhalf hval n
  classical
  have hopt : (symInstance G).opt ≤ 1 - ε := (symInstance_opt_le G).trans hval
  apply value_parallelRepeat_le_of_bound G _ n
  intro d b c' hfeas
  have := hsrc (symInstance G) (bsym b c') (lam := lam) (ε := ε) (bsym_budget hfeas)
    (symInstance_loopless G) hreg hlam hlam2 hgap hε hhalf hopt
  rw [sym_defect_eq] at this
  linarith

end Main

end

end UniqueGames.AKKSTV.FL
