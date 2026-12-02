import UniqueGames.RichGames.Completeness
import UniqueGames.RichGames.MIST
import UniqueGames.RichGames.Soundness
import Games.Weighted.LeftDisintegration
import Games.Weighted.ListRounding
import Probability.FDist.Noise
import Games.Projection.Edge.ConstantStrategy
import UniqueGames.DKKMS.Weighted.Bundled

/-!
# Weighted Rich Games long-code reduction and completeness
-/

namespace UniqueGames.RichGames

open Games Fortification
open scoped BigOperators

noncomputable section

variable {L R Ω : Type*} [Fintype L] [Fintype R] [Fintype Ω]
variable [DecidableEq L] [DecidableEq R] [DecidableEq Ω]
variable {n m : ℕ} [NeZero m]

export Games (condOnLeft_apply_of_ne_zero bind_condOnLeft)

/-- The real-valued probability of an event, as a sum of point masses. -/
theorem prob_eq_sum {α : Type*} [Fintype α] (μ : Probability.FDist α)
    (E : α → Prop) [DecidablePred E] :
    μ.prob E = ∑ a : α, (if E a then ((μ.p a : ℝ)) else 0) := by
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : E a <;> simp [h]

/-- The point masses of a finite distribution sum to `1`, in `ℝ`. -/
theorem sum_coe_mass {α : Type*} [Fintype α] (μ : Probability.FDist α) :
    (∑ a : α, ((μ.p a : ℝ))) = 1 := by
  calc (∑ a : α, ((μ.p a : ℝ))) = ((∑ a : α, μ.p a : NNReal) : ℝ) := by rw [NNReal.coe_sum]
    _ = 1 := by rw [μ.mass_one]; norm_num

/-- Decidability of the event is irrelevant to its probability. -/
theorem prob_irrel {α : Type*} [Fintype α] (μ : Probability.FDist α) (E : α → Prop)
    (i₁ i₂ : DecidablePred E) :
    @Probability.FDist.prob _ _ μ E i₁ = @Probability.FDist.prob _ _ μ E i₂ := by
  have h : i₁ = i₂ := funext fun a => Subsingleton.elim _ _
  rw [h]

/-- **A union bound, in the form §5.1 uses it.**  Two events both hold with probability at least
`1` minus the probabilities of their complements. -/
theorem prob_and_ge {α : Type*} [Fintype α] (μ : Probability.FDist α)
    (Pg Q : α → Prop) [DecidablePred Pg] [DecidablePred Q] :
    1 - μ.prob (fun a => ¬ Pg a) - μ.prob (fun a => ¬ Q a) ≤ μ.prob (fun a => Pg a ∧ Q a) := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← sum_coe_mass μ,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : (0 : ℝ) ≤ (μ.p a : ℝ) := (μ.p a).coe_nonneg
  by_cases hP : Pg a <;> by_cases hQ : Q a <;> simp [hP, hQ]

/-- The source game read as a hidden-edge game, so that the marginal and conditioning API of
`Games.Weighted.EdgeSampling` applies to it. -/
def srcE (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) :
    EGame Ω R L (Fin n) (Fin (2 * n)) where
  q := Pg.q
  left := Pg.left
  right := Pg.right
  accept := fun ω a b => a = Pg.proj ω b

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
@[simp] theorem srcE_q (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) :
    (srcE Pg).q = Pg.q := rfl

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The two acceptance probabilities agree: reading the source as an `EGame` changes nothing. -/
theorem winProb_srcE (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (σ : Strategy R L (Fin n) (Fin (2 * n))) :
    (srcE Pg).winProb σ = Pg.winProb σ := by
  classical
  unfold EGame.winProb EdgeProjectionGame.winProb
  rfl

/-- The random tape of one test: the two source edges `(u,v)`, `(w,v)` and the two long-code
positions `x`, `y` that are queried.  The intermediate `a`, `b`, `A`, `B` are integrated out. -/
abbrev Tape (Ω : Type*) (n m : ℕ) [NeZero m] :=
  (Ω × Ω) × (LongCodePoint m (2 * n) × LongCodePoint m (2 * n))

/-- **§5, clauses 1–2**: sample `v ∈ R` at random, then two neighbours `u, w` of `v`
independently at random. -/
def edgePairLaw (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) :
    Probability.FDist (Ω × Ω) :=
  (Games.qLeft (srcE Pg)).bind fun v =>
    (Games.condOnLeft (srcE Pg) v).bind fun e₁ =>
      (Games.condOnLeft (srcE Pg) v).map fun e₂ => (e₁, e₂)

/-- **§5, clauses 3–5**: sample `a` at random and `b ∼_ρ a`; set `A = π_{(u,v)}⁻¹(a)`,
`B = π_{(w,v)}⁻¹(b)`; sample `x ∼_ρ A` and `y ∼_ρ B`.

The parameter is the **correlation** `ρ` (the paper's `1 - ε`), not `ε`: `NNReal` subtraction is
truncated, so parametrising by `ε` would silently read `ε > 1` as `ρ = 0`. -/
def queryLaw (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal) (hρ : ρ ≤ 1)
    (e : Ω × Ω) :
    Probability.FDist (LongCodePoint m (2 * n) × LongCodePoint m (2 * n)) :=
  (Probability.FDist.corrPairPi (ι := Fin n) ρ hρ
      (Probability.FDist.uniform (ZMod m))).bind fun ab =>
    (Probability.FDist.noisePi (ι := Fin (2 * n)) ρ hρ
        (Probability.FDist.uniform (ZMod m)) (pullback (Pg.proj e.1) ab.1)).bind fun x =>
      (Probability.FDist.noisePi (ι := Fin (2 * n)) ρ hρ
          (Probability.FDist.uniform (ZMod m))
          (pullback (Pg.proj e.2) ab.2)).map fun y => (x, y)

/-- **The law of one test**, clause by clause as in §5. -/
def tapeLaw (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal) (hρ : ρ ≤ 1) :
    Probability.FDist (Tape Ω n m) :=
  (edgePairLaw Pg).bind fun e => (queryLaw (m := m) Pg ρ hρ e).map fun xy => (e, xy)

/-- The shift taking a long-code point to its class representative.  (At `N = 0` the class is a
single point and the shift is `0`.) -/
def foldShift {N : ℕ} (x : LongCodePoint m N) : ZMod m :=
  if h : 0 < N then x ⟨0, h⟩ else 0

/-- The class representative of `x` under the diagonal shift action `x ↦ x + s·1`. -/
def foldRep {N : ℕ} (x : LongCodePoint m N) : LongCodePoint m N :=
  fun i => x i - foldShift x

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
@[simp] theorem foldRep_add_foldShift {N : ℕ} (x : LongCodePoint m N) (i : Fin N) :
    foldRep x i + foldShift x = x i := by
  simp [foldRep]

/-- **The Unique Games instance produced by §5.**  Its variables are pairs `(u, x)` — a left
vertex of the source together with a *folded* long-code position — its alphabet is `Z_m`, and the
equation output by a test is `F_u(x) = F_w(y)`, i.e. `p + s_x = q + s_y` on representatives. -/
def ugTest (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal) (hρ : ρ ≤ 1) :
    EGame (Tape Ω n m) (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m) where
  q := tapeLaw Pg ρ hρ
  left := fun t => (Pg.right t.1.1, foldRep t.2.1)
  right := fun t => (Pg.right t.1.2, foldRep t.2.2)
  accept := fun t p q => p + foldShift t.2.1 = q + foldShift t.2.2

omit [DecidableEq L] [DecidableEq Ω] in
/-- **The output is a Unique Game.**  Every constraint is a permutation constraint: the
translation `q = p + (s_x - s_y)` of `Z_m`, which is §5's `p = q + s`. -/
theorem ugTest_isUnique (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (t : Tape Ω n m) (p q : ZMod m) :
    (ugTest Pg ρ hρ).accept t p q ↔
      (Equiv.addRight (foldShift t.2.1 - foldShift t.2.2)) p = q := by
  show p + foldShift t.2.1 = q + foldShift t.2.2 ↔ p + (foldShift t.2.1 - foldShift t.2.2) = q
  constructor
  · intro h
    have : p + (foldShift t.2.1 - foldShift t.2.2) + foldShift t.2.2
        = q + foldShift t.2.2 := by rw [← h]; ring
    exact add_right_cancel this
  · intro h
    rw [← h]
    ring

/-- The uniform mass on `Z_m`, as a real number. -/
theorem coe_uniform_apply (a : ZMod m) :
    (((Probability.FDist.uniform (ZMod m)).p a : NNReal) : ℝ) = ((m : ℝ))⁻¹ := by
  rw [Probability.FDist.uniform_apply, NNReal.coe_inv, ZMod.card m]
  push_cast
  rfl

/-- One coordinate: the `FDist` noise kernel is `UniqueGames.longCodeCoordKernel`. -/
theorem coe_noise_apply (ρ : NNReal) (hρ : ρ ≤ 1) (a b : ZMod m) :
    (((Probability.FDist.noise ρ hρ (Probability.FDist.uniform (ZMod m)) a).p b : NNReal)
        : ℝ)
      = longCodeCoordKernel (q := m) (ρ : ℝ) a b := by
  classical
  rw [Probability.FDist.noise_apply]
  have hcard : (Fintype.card (ZMod m) : NNReal) = (m : NNReal) := by
    rw [ZMod.card m]
  have hsub : (((1 - ρ : NNReal) : ℝ)) = 1 - (ρ : ℝ) := by
    rw [NNReal.coe_sub hρ, NNReal.coe_one]
  rw [longCodeCoordKernel]
  by_cases h : b = a
  · simp only [h]
    push_cast [hsub]
    rw [coe_uniform_apply]
    ring
  · simp only [h]
    push_cast [hsub]
    rw [coe_uniform_apply]
    ring

/-- **The product kernel.**  The coordinatewise `FDist` noise law `Probability.FDist.noisePi` is
`UniqueGames.longCodeKernel`, the kernel that `dictator_test_completeness` computes with. -/
theorem coe_noisePi_apply {N : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1) (x y : LongCodePoint m N) :
    (((Probability.FDist.noisePi (ι := Fin N) ρ hρ
        (Probability.FDist.uniform (ZMod m)) x).p y : NNReal) : ℝ)
      = longCodeKernel (q := m) (ρ : ℝ) x y := by
  classical
  rw [Probability.FDist.noisePi_apply, longCodeKernel, NNReal.coe_prod]
  exact Finset.prod_congr rfl fun i _ => coe_noise_apply ρ hρ (x i) (y i)

/-- **The correlated-pair law.**  Sampling `a` uniformly and `b ∼_ρ a` coordinatewise gives the
point mass `m^{-n} · K_ρ(a, b)`. -/
theorem coe_corrPairPi_apply {N : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1) (a b : LongCodePoint m N) :
    (((Probability.FDist.corrPairPi (ι := Fin N) ρ hρ
        (Probability.FDist.uniform (ZMod m))).p (a, b) : NNReal) : ℝ)
      = ((Fintype.card (LongCodePoint m N) : ℝ))⁻¹ * longCodeKernel (q := m) (ρ : ℝ) a b := by
  classical
  have hstep : ∀ i : Fin N,
      (((Probability.FDist.corrPair ρ hρ
          (Probability.FDist.uniform (ZMod m))).p (a i, b i) : NNReal) : ℝ)
        = ((m : ℝ))⁻¹ * longCodeCoordKernel (q := m) (ρ : ℝ) (a i) (b i) := by
    intro i
    rw [Probability.FDist.corrPair_apply, NNReal.coe_mul, coe_noise_apply ρ hρ (a i) (b i),
      coe_uniform_apply]
  rw [Probability.FDist.corrPairPi_apply, NNReal.coe_prod,
    Finset.prod_congr rfl fun i _ => hstep i, Finset.prod_mul_distrib, longCodeKernel]
  congr 1
  have hcard : (Fintype.card (LongCodePoint m N) : ℝ) = ((m : ℝ)) ^ N := by
    simp [LongCodePoint, ZMod.card m]
  rw [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]

/-- The test's acceptance probability on the dictator long codes, conditioned on the two source
edges `e = (u,v), (w,v)`: the paper's inner expectation over `a, b, x, y`. -/
def queryAccept (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal) (hρ : ρ ≤ 1)
    (e : Ω × Ω) (su sw : Fin (2 * n)) : ℝ :=
  (queryLaw (m := m) Pg ρ hρ e).prob fun xy => xy.1 su = xy.2 sw

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The two-noise-step inner probability, as an explicit double sum against the long-code
kernel. -/
theorem prob_noise_pair (ρ : NNReal) (hρ : ρ ≤ 1) (A B : LongCodePoint m (2 * n))
    (su sw : Fin (2 * n)) :
    (((Probability.FDist.noisePi (ι := Fin (2 * n)) ρ hρ
          (Probability.FDist.uniform (ZMod m)) A).bind fun x =>
        (Probability.FDist.noisePi (ι := Fin (2 * n)) ρ hρ
          (Probability.FDist.uniform (ZMod m)) B).map fun y =>
            ((x, y) : LongCodePoint m (2 * n) × LongCodePoint m (2 * n))).prob
        fun xy => xy.1 su = xy.2 sw)
      = ∑ x : LongCodePoint m (2 * n), ∑ y : LongCodePoint m (2 * n),
          longCodeKernel (q := m) (ρ : ℝ) A x * longCodeKernel (q := m) (ρ : ℝ) B y
            * (if x su = y sw then 1 else 0 : ℝ) := by
  classical
  rw [Probability.FDist.prob_bind]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Probability.FDist.prob_map_preimage, prob_eq_sum, coe_noisePi_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x su = y sw
  · rw [ite_eq_left h, ite_eq_left h, coe_noisePi_apply]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **The conditional acceptance probability is the paper's triple expectation.**

The left-hand side is a probability in the game `ugTest`; the right-hand side is the uniform
average over `a` of `UniqueGames.RichGames.dictatorAccept`, which is what §5.1's analysis bounds.
The identification is `coe_noisePi_apply` above. -/
theorem queryAccept_eq_avg (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (e : Ω × Ω) (su sw : Fin (2 * n))
    (h1 : IsDToOne 2 (Pg.proj e.1)) (h2 : IsDToOne 2 (Pg.proj e.2)) :
    queryAccept (m := m) Pg ρ hρ e su sw
      = Probability.avg fun a : LongCodePoint m n =>
          dictatorAccept (1 - (ρ : ℝ)) ⟨Pg.proj e.1, h1⟩ ⟨Pg.proj e.2, h2⟩ su sw a := by
  classical
  have hρρ : (1 : ℝ) - (1 - (ρ : ℝ)) = (ρ : ℝ) := by ring
  rw [queryAccept, queryLaw, Probability.FDist.prob_bind, Fintype.sum_prod_type,
    Probability.avg, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dictatorAccept, hρρ, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coe_corrPairPi_apply, prob_noise_pair, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [div_eq_inv_mul]
  ring

/-- The dictatorship long code of a labelling: `F_u(x) = x_{σ(u)}`. -/
def dictator (σ : L → Fin (2 * n)) : L × LongCodePoint m (2 * n) → ZMod m := fun p => p.2 (σ p.1)

/-- The probability of a constant event. -/
theorem prob_const {α : Type*} [Fintype α] (μ : Probability.FDist α) (Q : Prop)
    [Decidable Q] : μ.prob (fun _ => Q) = if Q then 1 else 0 := by
  classical
  by_cases h : Q
  · simp only [h, ite_eq_left]
    rw [prob_eq_sum]
    simp [sum_coe_mass μ]
  · simp only [h,  ite_false]
    rw [prob_eq_sum]
    simp []

omit [DecidableEq L] [DecidableEq Ω] in
/-- An event of the *first* of the two neighbours has the probability it has in the source game:
`u` is a uniformly random neighbour of a uniformly random `v`, which is a uniformly random edge. -/
theorem edgePairLaw_prob_fst (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (Pred : Ω → Prop) [DecidablePred Pred] :
    (edgePairLaw Pg).prob (fun e => Pred e.1) = Pg.q.prob Pred := by
  classical
  have hinner : ∀ v : R,
      ((Games.condOnLeft (srcE Pg) v).bind fun e₁ =>
          (Games.condOnLeft (srcE Pg) v).map fun e₂ => ((e₁, e₂) : Ω × Ω)).prob
        (fun e => Pred e.1)
        = (Games.condOnLeft (srcE Pg) v).prob Pred := by
    intro v
    rw [Probability.FDist.prob_bind, prob_eq_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Probability.FDist.prob_map_preimage, prob_eq_sum]
    by_cases h : Pred e₁
    · simp [h, sum_coe_mass]
    · simp [h]
  rw [edgePairLaw, Probability.FDist.prob_bind,
    Finset.sum_congr rfl (fun v _ => by rw [hinner v] :
      ∀ v ∈ (Finset.univ : Finset R),
        ((Games.qLeft (srcE Pg)).p v : ℝ) *
            (((Games.condOnLeft (srcE Pg) v).bind fun e₁ =>
              (Games.condOnLeft (srcE Pg) v).map fun e₂ => ((e₁, e₂) : Ω × Ω)).prob
                fun e => Pred e.1)
          = ((Games.qLeft (srcE Pg)).p v : ℝ) *
              (Games.condOnLeft (srcE Pg) v).prob Pred),
    ← Probability.FDist.prob_bind, bind_condOnLeft, srcE_q]

omit [DecidableEq L] [DecidableEq Ω] in
/-- The same for the *second* neighbour. -/
theorem edgePairLaw_prob_snd (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (Pred : Ω → Prop) [DecidablePred Pred] :
    (edgePairLaw Pg).prob (fun e => Pred e.2) = Pg.q.prob Pred := by
  classical
  have hinner : ∀ v : R,
      ((Games.condOnLeft (srcE Pg) v).bind fun e₁ =>
          (Games.condOnLeft (srcE Pg) v).map fun e₂ => ((e₁, e₂) : Ω × Ω)).prob
        (fun e => Pred e.2)
        = (Games.condOnLeft (srcE Pg) v).prob Pred := by
    intro v
    rw [Probability.FDist.prob_bind]
    have hstep : ∀ e₁ : Ω,
        ((Games.condOnLeft (srcE Pg) v).map fun e₂ => ((e₁, e₂) : Ω × Ω)).prob
            (fun e => Pred e.2)
          = (Games.condOnLeft (srcE Pg) v).prob Pred := by
      intro e₁
      rw [Probability.FDist.prob_map_preimage]
    rw [Finset.sum_congr rfl (fun e₁ _ => by rw [hstep e₁] :
      ∀ e₁ ∈ (Finset.univ : Finset Ω),
        (((Games.condOnLeft (srcE Pg) v).p e₁ : ℝ)) *
            (((Games.condOnLeft (srcE Pg) v).map fun e₂ => ((e₁, e₂) : Ω × Ω)).prob
              fun e => Pred e.2)
          = (((Games.condOnLeft (srcE Pg) v).p e₁ : ℝ)) *
              (Games.condOnLeft (srcE Pg) v).prob Pred), ← Finset.sum_mul,
      sum_coe_mass, one_mul]
  rw [edgePairLaw, Probability.FDist.prob_bind,
    Finset.sum_congr rfl (fun v _ => by rw [hinner v] :
      ∀ v ∈ (Finset.univ : Finset R),
        ((Games.qLeft (srcE Pg)).p v : ℝ) *
            (((Games.condOnLeft (srcE Pg) v).bind fun e₁ =>
              (Games.condOnLeft (srcE Pg) v).map fun e₂ => ((e₁, e₂) : Ω × Ω)).prob
                fun e => Pred e.2)
          = ((Games.qLeft (srcE Pg)).p v : ℝ) *
              (Games.condOnLeft (srcE Pg) v).prob Pred),
    ← Probability.FDist.prob_bind, bind_condOnLeft, srcE_q]

/-- The source edge `ω` is satisfied by the labelling `σ`: `ρ(v) = π_{(u,v)}(σ(u))`.  This is
`EdgeProjectionGame.wins` at the labels `σ` assigns, packaged as a decidable predicate. -/
def srcSat (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (σ : Strategy R L (Fin n) (Fin (2 * n))) (ω : Ω) : Prop :=
  σ.1 (Pg.left ω) = Pg.proj ω (σ.2 (Pg.right ω))

instance (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (σ : Strategy R L (Fin n) (Fin (2 * n))) : DecidablePred (srcSat Pg σ) :=
  fun ω => decidable_of_iff _ (Iff.rfl : (σ.1 (Pg.left ω) = Pg.proj ω (σ.2 (Pg.right ω))) ↔ _)

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The source acceptance probability is the probability that a random edge is satisfied. -/
theorem winProb_eq_prob_srcSat (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (σ : Strategy R L (Fin n) (Fin (2 * n))) :
    Pg.winProb σ = Pg.q.prob (srcSat Pg σ) := by
  classical
  unfold EdgeProjectionGame.winProb
  congr 1

omit [DecidableEq L] [DecidableEq Ω] in
/-- **Both source edges are satisfied with probability at least `1 - 2η`.**  This is §5.1's first
sentence: two independent neighbours of a random `v` are two (dependent, but individually
uniform) random edges, so a union bound costs twice the source's failure probability. -/
theorem edgePairLaw_prob_both (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (σ : Strategy R L (Fin n) (Fin (2 * n))) :
    1 - 2 * (1 - Pg.winProb σ)
      ≤ (edgePairLaw Pg).prob fun e => srcSat Pg σ e.1 ∧ srcSat Pg σ e.2 := by
  classical
  have hfst := edgePairLaw_prob_fst Pg (fun ω => ¬ srcSat Pg σ ω)
  have hsnd := edgePairLaw_prob_snd Pg (fun ω => ¬ srcSat Pg σ ω)
  have hnot : Pg.q.prob (fun ω => ¬ srcSat Pg σ ω) = 1 - Pg.winProb σ := by
    rw [Probability.FDist.prob_not_eq_one_sub_prob, winProb_eq_prob_srcSat]
  have hbound := prob_and_ge (edgePairLaw Pg)
    (fun e : Ω × Ω => srcSat Pg σ e.1) (fun e : Ω × Ω => srcSat Pg σ e.2)
  rw [hfst, hsnd, hnot] at hbound
  linarith

omit [DecidableEq L] in
/-- The point mass of the edge-pair law: `v` from the left marginal, then two independent draws
from the conditional law at `v`. -/
theorem edgePairLaw_apply (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (e : Ω × Ω) :
    (edgePairLaw Pg).p e = ∑ v : R, (Games.qLeft (srcE Pg)).p v *
      ((Games.condOnLeft (srcE Pg) v).p e.1 *
        (Games.condOnLeft (srcE Pg) v).p e.2) := by
  classical
  obtain ⟨a₁, a₂⟩ := e
  rw [edgePairLaw, Probability.FDist.bind_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [Probability.FDist.bind_apply]
  have hmap : ∀ f : Ω,
      ((Games.condOnLeft (srcE Pg) v).map fun g => ((f, g) : Ω × Ω)).p (a₁, a₂)
        = if f = a₁ then (Games.condOnLeft (srcE Pg) v).p a₂ else 0 := by
    intro f
    by_cases hf : f = a₁
    · subst hf
      have hinj : Function.Injective (fun g : Ω => ((f, g) : Ω × Ω)) := by
        intro g₁ g₂ h
        exact congrArg Prod.snd h
      have hval := Probability.FDist.map_apply_of_injective
        (Games.condOnLeft (srcE Pg) v) (fun g : Ω => ((f, g) : Ω × Ω)) hinj a₂
      rw [ite_eq_left rfl]
      exact hval
    · rw [ite_eq_right hf]
      refine Probability.FDist.map_apply_eq_zero_of_not_mem_range _ _ _ ?_
      intro g h
      exact hf (congrArg Prod.fst h)
  rw [Finset.sum_congr rfl (fun f _ => by rw [hmap f] :
    ∀ f ∈ (Finset.univ : Finset Ω),
      (Games.condOnLeft (srcE Pg) v).p f *
          ((Games.condOnLeft (srcE Pg) v).map fun g => ((f, g) : Ω × Ω)).p (a₁, a₂)
        = (Games.condOnLeft (srcE Pg) v).p f *
            (if f = a₁ then (Games.condOnLeft (srcE Pg) v).p a₂ else 0))]
  rw [Finset.sum_eq_single_of_mem a₁ (Finset.mem_univ _) (by
    intro f _hf hne
    simp [hne]), ite_eq_left rfl]

omit [DecidableEq L] in
/-- **The two neighbours share their `R`-endpoint.**  Both are drawn from the edge law conditioned
on that endpoint being `v`, so any pair of positive mass has `v` on both sides.  (At a `v` of mass
`0` `Games.condOnLeft` returns the unconditioned edge law as a default, but then the outer
factor `q_R(v)` is `0`, which is what this proof checks.) -/
theorem edgePairLaw_left_eq (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) {e : Ω × Ω}
    (he : (edgePairLaw Pg).p e ≠ 0) : Pg.left e.1 = Pg.left e.2 := by
  classical
  rw [edgePairLaw_apply] at he
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hq : (Games.qLeft (srcE Pg)).p v ≠ 0 := fun h => hv (by rw [h, zero_mul])
  have hprob : (srcE Pg).q.probNNReal (fun ω => (srcE Pg).left ω = v) ≠ 0 := by
    intro h
    exact hq (by rw [Games.qLeft_apply, h])
  have h1 : (Games.condOnLeft (srcE Pg) v).p e.1 ≠ 0 := by
    intro h
    exact hv (by rw [h, zero_mul, mul_zero])
  have h2 : (Games.condOnLeft (srcE Pg) v).p e.2 ≠ 0 := by
    intro h
    exact hv (by rw [h, mul_zero, mul_zero])
  have e1 : (srcE Pg).left e.1 = v := by
    by_contra hc
    exact h1 (by rw [condOnLeft_apply_of_ne_zero (srcE Pg) hprob, ite_eq_right hc])
  have e2 : (srcE Pg).left e.2 = v := by
    by_contra hc
    exact h2 (by rw [condOnLeft_apply_of_ne_zero (srcE Pg) hprob, ite_eq_right hc])
  exact e1.trans e2.symm

/-- A uniform average dominates any pointwise lower bound. -/
theorem le_avg_of_forall_le {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ∀ a, c ≤ f a) : c ≤ Probability.avg f := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  rw [Probability.avg, le_div_iff₀ hcard]
  calc c * (Fintype.card α : ℝ) = ∑ _a : α, c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a : α, f a := Finset.sum_le_sum fun a _ => h a

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **§5.1's analytic half, transported to the game.**  Conditioned on two source edges that share
their `R`-endpoint and are both satisfied by `σ`, the dictator long codes pass the test with
probability at least `1 - 3ε`, `ε = 1 - ρ`.

This is `UniqueGames.RichGames.dictator_test_completeness` (the paper's three bad events and their
union bound), applied through `queryAccept_eq_avg`. -/
theorem queryAccept_ge (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (h2 : ∀ ω, IsDToOne 2 (Pg.proj ω))
    (σ : Strategy R L (Fin n) (Fin (2 * n))) (e : Ω × Ω)
    (hsat1 : srcSat Pg σ e.1) (hsat2 : srcSat Pg σ e.2) (hv : Pg.left e.1 = Pg.left e.2) :
    1 - 3 * (1 - (ρ : ℝ))
      ≤ queryAccept (m := m) Pg ρ hρ e (σ.2 (Pg.right e.1)) (σ.2 (Pg.right e.2)) := by
  classical
  have hρ1 : ((ρ : ℝ)) ≤ 1 := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) ≤ (ρ : ℝ) := (ρ : NNReal).coe_nonneg
  rw [queryAccept_eq_avg Pg ρ hρ e _ _ (h2 e.1) (h2 e.2)]
  refine le_avg_of_forall_le fun a => ?_
  refine dictator_test_completeness (m := m) (by linarith) (by linarith)
    ⟨Pg.proj e.1, h2 e.1⟩ ⟨Pg.proj e.2, h2 e.2⟩ (rv := σ.1 (Pg.left e.1)) hsat1.symm ?_ a
  show Pg.proj e.2 (σ.2 (Pg.right e.2)) = σ.1 (Pg.left e.1)
  rw [← hsat2, hv]

omit [DecidableEq L] [DecidableEq Ω] in
/-- The test's acceptance probability on the dictator long codes, edge pair by edge pair. -/
theorem winProb_ugTest_dictator (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (σL : L → Fin (2 * n)) :
    (ugTest Pg ρ hρ).winProb (dictator (m := m) σL, dictator (m := m) σL)
      = ∑ e : Ω × Ω, (((edgePairLaw Pg).p e : ℝ)) *
          queryAccept (m := m) Pg ρ hρ e (σL (Pg.right e.1)) (σL (Pg.right e.2)) := by
  classical
  rw [EGame.winProb]
  have hpred : ∀ t : Tape Ω n m,
      ((ugTest (m := m) Pg ρ hρ).accept t
          ((dictator (m := m) σL, dictator (m := m) σL).1 ((ugTest Pg ρ hρ).left t))
          ((dictator (m := m) σL, dictator (m := m) σL).2 ((ugTest Pg ρ hρ).right t)))
        ↔ (t.2.1 (σL (Pg.right t.1.1)) = t.2.2 (σL (Pg.right t.1.2))) := by
    intro t
    show foldRep t.2.1 (σL (Pg.right t.1.1)) + foldShift t.2.1
        = foldRep t.2.2 (σL (Pg.right t.1.2)) + foldShift t.2.2 ↔ _
    rw [foldRep_add_foldShift, foldRep_add_foldShift]
  rw [Probability.FDist.prob_congr _ hpred]
  show (tapeLaw Pg ρ hρ).prob _ = _
  rw [tapeLaw, Probability.FDist.prob_bind]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [Probability.FDist.prob_map_preimage]
  exact prob_irrel _ _ _ _

omit [DecidableEq L] in
/-- **`TR19-141` §5.1, completeness, at the level of the game.**

A labelling of the source of value `1 - η` lifts to the dictatorship long codes, which pass the
test with probability at least `1 - 2η - 3ε`, `ε = 1 - ρ`.  The strategy is the *same* function on
both sides, which is what makes the produced instance a Unique Game with a consistent assignment.

Both halves of §5.1 are used: `edgePairLaw_prob_both` for "with probability at least `1 - 2η` both
edges are satisfied" and `queryAccept_ge` for "whenever this happens, the test accepts with
probability at least `1 - 3ε`". -/
theorem ugTest_completeness (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (h2 : ∀ ω, IsDToOne 2 (Pg.proj ω))
    (σ : Strategy R L (Fin n) (Fin (2 * n))) :
    1 - 2 * (1 - Pg.winProb σ) - 3 * (1 - (ρ : ℝ))
      ≤ (ugTest Pg ρ hρ).winProb (dictator (m := m) σ.2, dictator (m := m) σ.2) := by
  classical
  have hρ1 : ((ρ : ℝ)) ≤ 1 := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) ≤ (ρ : ℝ) := (ρ : NNReal).coe_nonneg
  have hη : 0 ≤ 1 - Pg.winProb σ := by
    have := Pg.winProb_le_one σ
    linarith
  by_cases hsign : 1 - 3 * (1 - (ρ : ℝ)) < 0
  · have h0 := (ugTest (m := m) Pg ρ hρ).winProb_nonneg
      (dictator (m := m) σ.2, dictator (m := m) σ.2)
    nlinarith
  · push Not at hsign
    rw [winProb_ugTest_dictator]
    have key : ∀ e : Ω × Ω,
        (((edgePairLaw Pg).p e : ℝ)) *
            (if srcSat Pg σ e.1 ∧ srcSat Pg σ e.2 then 1 - 3 * (1 - (ρ : ℝ)) else 0)
          ≤ (((edgePairLaw Pg).p e : ℝ)) *
              queryAccept (m := m) Pg ρ hρ e (σ.2 (Pg.right e.1)) (σ.2 (Pg.right e.2)) := by
      intro e
      have hw : (0 : ℝ) ≤ (((edgePairLaw Pg).p e : ℝ)) := ((edgePairLaw Pg).p e).coe_nonneg
      have hq : (0 : ℝ) ≤ queryAccept (m := m) Pg ρ hρ e (σ.2 (Pg.right e.1))
          (σ.2 (Pg.right e.2)) := Probability.FDist.prob_nonneg _ _
      by_cases hsat : srcSat Pg σ e.1 ∧ srcSat Pg σ e.2
      · rw [ite_eq_left hsat]
        by_cases hzero : (edgePairLaw Pg).p e = 0
        · rw [hzero]
          simp
        · exact mul_le_mul_of_nonneg_left
            (queryAccept_ge Pg ρ hρ h2 σ e hsat.1 hsat.2 (edgePairLaw_left_eq Pg hzero)) hw
      · rw [ite_eq_right hsat, mul_zero]
        exact mul_nonneg hw hq
    have hsum : (∑ e : Ω × Ω, (((edgePairLaw Pg).p e : ℝ)) *
          (if srcSat Pg σ e.1 ∧ srcSat Pg σ e.2 then 1 - 3 * (1 - (ρ : ℝ)) else 0))
        = (1 - 3 * (1 - (ρ : ℝ))) *
            ((edgePairLaw Pg).prob fun e => srcSat Pg σ e.1 ∧ srcSat Pg σ e.2) := by
      rw [prob_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hsat : srcSat Pg σ e.1 ∧ srcSat Pg σ e.2
      · rw [ite_eq_left hsat, ite_eq_left hsat]; ring
      · rw [ite_eq_right hsat, ite_eq_right hsat]; ring
    have hboth := edgePairLaw_prob_both Pg σ
    have hle : (1 - 3 * (1 - (ρ : ℝ))) *
        ((edgePairLaw Pg).prob fun e => srcSat Pg σ e.1 ∧ srcSat Pg σ e.2)
        ≤ ∑ e : Ω × Ω, (((edgePairLaw Pg).p e : ℝ)) *
            queryAccept (m := m) Pg ρ hρ e (σ.2 (Pg.right e.1)) (σ.2 (Pg.right e.2)) := by
      rw [← hsum]
      exact Finset.sum_le_sum fun e _ => key e
    nlinarith

/-- **The long code a strategy of `ugTest` represents.**  A strategy assigns a value to each
*representative*; the value at an arbitrary `x` is inferred, `F_u(x) = F_u(rep x) + s_x`.  This is
§5.2's `F_u`, and `unfoldStrategy_folded` says it is folded — which is the property §5.2 uses, via
`E[F_{u,r}] = 1/m`. -/
def unfoldStrategy (F : L × LongCodePoint m (2 * n) → ZMod m) (u : L)
    (x : LongCodePoint m (2 * n)) : ZMod m :=
  F (u, foldRep x) + foldShift x

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
theorem foldShift_add_const {N : ℕ} (hN : 0 < N) (x : LongCodePoint m N) (s : ZMod m) :
    foldShift (x + longCodeConstPoint (q := m) (R := N) s) = foldShift x + s := by
  simp [foldShift, dite_eq_left hN, longCodeConstPoint]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
theorem foldRep_add_const {N : ℕ} (hN : 0 < N) (x : LongCodePoint m N) (s : ZMod m) :
    foldRep (x + longCodeConstPoint (q := m) (R := N) s) = foldRep x := by
  funext i
  simp [foldRep, foldShift_add_const hN, longCodeConstPoint]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **The strategies of `ugTest` are exactly the folded long codes**: `F_u(x + s·1) = F_u(x) + s`.
This is what folding is for, and it is why §5.2's `E[F_{u,r}] = 1/m` is available.  (It needs
`0 < n`: on a one-point domain no non-constant shift equivariance is possible, which is the same
degeneracy that forces the `0 < n` hypothesis of `ugTest_soundness`.) -/
theorem unfoldStrategy_folded (hn : 0 < n) (F : L × LongCodePoint m (2 * n) → ZMod m) (u : L)
    (x : LongCodePoint m (2 * n)) (s : ZMod m) :
    unfoldStrategy F u (x + longCodeConstPoint (q := m) (R := 2 * n) s)
      = unfoldStrategy F u x + s := by
  have hN : 0 < 2 * n := by omega
  rw [unfoldStrategy, unfoldStrategy, foldRep_add_const hN, foldShift_add_const hN, ← add_assoc]

omit [DecidableEq L] [DecidableEq Ω] in
/-- The test accepts exactly when the two folded long codes agree at the queried points. -/
theorem ugTest_accept_iff (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (F : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m)) (t : Tape Ω n m) :
    (ugTest Pg ρ hρ).accept t (F.1 ((ugTest Pg ρ hρ).left t)) (F.2 ((ugTest Pg ρ hρ).right t))
      ↔ unfoldStrategy F.1 (Pg.right t.1.1) t.2.1 = unfoldStrategy F.2 (Pg.right t.1.2) t.2.2 :=
  Iff.rfl

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`TR19-141` (6), the arithmetization.**  Writing `F_u` in the simplex — `F_{u,r}` the
indicator of `F_u = r` — the acceptance probability is `∑_r E[F_{u,r}(x) · F_{w,r}(y)]`.

This is the first step of §5.2, and the point at which the produced game's strategies are read as
the folded long codes `F_u` of `unfoldStrategy`. -/
theorem winProb_eq_sum_fiber (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (F : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m)) :
    (ugTest Pg ρ hρ).winProb F
      = ∑ r : ZMod m, ∑ t : Tape Ω n m, (((tapeLaw Pg ρ hρ).p t : ℝ)) *
          ((if unfoldStrategy F.1 (Pg.right t.1.1) t.2.1 = r then (1 : ℝ) else 0) *
            (if unfoldStrategy F.2 (Pg.right t.1.2) t.2.2 = r then (1 : ℝ) else 0)) := by
  classical
  have hfib : ∀ a b : ZMod m,
      (∑ r : ZMod m, (if a = r then (1 : ℝ) else 0) * (if b = r then (1 : ℝ) else 0))
        = if a = b then 1 else 0 := by
    intro a b
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (by
      intro r _hr hne
      rw [ite_eq_right (fun h => hne h.symm), zero_mul])]
    rw [ite_eq_left rfl, one_mul]
    by_cases h : a = b
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun hc => h hc.symm), ite_eq_right h]
  rw [EGame.winProb, prob_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, hfib]
  by_cases h : unfoldStrategy F.1 (Pg.right t.1.1) t.2.1
      = unfoldStrategy F.2 (Pg.right t.1.2) t.2.2
  · rw [ite_eq_left h, mul_one, ite_eq_left ((ugTest_accept_iff Pg ρ hρ F t).mpr h)]
    rfl
  · rw [ite_eq_right h, mul_zero, ite_eq_right (fun hc => h ((ugTest_accept_iff Pg ρ hρ F t).mp hc))]

/-- The expectation of a real-valued function against a finite distribution. -/
def expect {α : Type*} [Fintype α] (μ : Probability.FDist α) (h : α → ℝ) : ℝ :=
  ∑ a : α, ((μ.p a : ℝ)) * h a

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
theorem expect_congr {α : Type*} [Fintype α] (μ : Probability.FDist α) {h₁ h₂ : α → ℝ}
    (h : ∀ a, h₁ a = h₂ a) : expect μ h₁ = expect μ h₂ :=
  Finset.sum_congr rfl fun a _ => by rw [h a]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
theorem expect_const_mul {α : Type*} [Fintype α] (μ : Probability.FDist α) (c : ℝ)
    (h : α → ℝ) : expect μ (fun a => h a * c) = expect μ h * c := by
  unfold expect
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- Expectation against a bind is the iterated expectation. -/
theorem expect_bind {α β : Type*} [Fintype α] [Fintype β] (μ : Probability.FDist α)
    (κ : α → Probability.FDist β) (h : β → ℝ) :
    expect (μ.bind κ) h = expect μ fun a => expect (κ a) h := by
  classical
  simp only [expect, Probability.FDist.bind_apply, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- Expectation against a pushforward is the expectation of the composite. -/
theorem expect_map {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (μ : Probability.FDist α) (h : β → ℝ) :
    expect (μ.map f) h = expect μ fun a => h (f a) := by
  classical
  have hb : ∀ b : β, ((((μ.map f).p b : NNReal)) : ℝ)
      = ∑ a : α, (if f a = b then ((μ.p a : ℝ)) else 0) := by
    intro b
    rw [Probability.FDist.map_apply]
    exact prob_eq_sum μ (fun a => f a = b)
  unfold expect
  rw [Finset.sum_congr rfl (fun b _ => by rw [hb b] :
    ∀ b ∈ (Finset.univ : Finset β), ((((μ.map f).p b : NNReal)) : ℝ) * h b
      = (∑ a : α, (if f a = b then ((μ.p a : ℝ)) else 0)) * h b)]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem (f a) (Finset.mem_univ _) (by
    intro b _hb hne
    rw [ite_eq_right (fun hc => hne hc.symm), zero_mul]), ite_eq_left rfl]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Averaging against the noise law *is* the noise operator `T_ρ`.**

This is `coe_noisePi_apply` in expectation form: the `FDist` law `x ∼_ρ A`
(`Probability.FDist.noisePi`) and the operator `UniqueGames.longCodeNoise` of the Fourier analysis
are the same object. -/
theorem expect_noisePi {N : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1) (A : LongCodePoint m N)
    (f : LongCodePoint m N → ℝ) :
    expect (Probability.FDist.noisePi (ι := Fin N) ρ hρ
        (Probability.FDist.uniform (ZMod m)) A) f
      = longCodeNoise (q := m) (ρ : ℝ) f A := by
  unfold expect longCodeNoise
  exact Finset.sum_congr rfl fun x _ => by rw [coe_noisePi_apply]

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **`TR19-141` (7), the noise absorption.**  The inner expectation over the two noise clauses
`x ∼_ρ A`, `y ∼_ρ B` of a product `f(x)·g(y)` is the product of the noised functions at
`A = π_{(u,v)}⁻¹(a)` and `B = π_{(w,v)}⁻¹(b)`.

This is the step "`g_u = T_{1-ε} f_u`": after it, the only randomness left in the query law is the
correlated pair `(a, b)`. -/
theorem expect_queryLaw_prod (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (e : Ω × Ω) (f g : LongCodePoint m (2 * n) → ℝ) :
    expect (queryLaw (m := m) Pg ρ hρ e) (fun xy => f xy.1 * g xy.2)
      = expect (Probability.FDist.corrPairPi (ι := Fin n) ρ hρ
            (Probability.FDist.uniform (ZMod m)))
          (fun ab => longCodeNoise (q := m) (ρ : ℝ) f (pullback (Pg.proj e.1) ab.1)
            * longCodeNoise (q := m) (ρ : ℝ) g (pullback (Pg.proj e.2) ab.2)) := by
  classical
  rw [queryLaw, expect_bind]
  refine expect_congr _ fun ab => ?_
  rw [expect_bind]
  have hinner : ∀ x : LongCodePoint m (2 * n),
      expect ((Probability.FDist.noisePi (ι := Fin (2 * n)) ρ hρ
          (Probability.FDist.uniform (ZMod m))
          (pullback (Pg.proj e.2) ab.2)).map fun y => ((x, y) :
            LongCodePoint m (2 * n) × LongCodePoint m (2 * n)))
        (fun xy => f xy.1 * g xy.2)
        = f x * longCodeNoise (q := m) (ρ : ℝ) g (pullback (Pg.proj e.2) ab.2) := by
    intro x
    rw [expect_map]
    have : (fun y : LongCodePoint m (2 * n) => f x * g y)
        = fun y : LongCodePoint m (2 * n) => g y * f x := by
      funext y; ring
    rw [show (fun y : LongCodePoint m (2 * n) =>
        f ((x, y) : LongCodePoint m (2 * n) × LongCodePoint m (2 * n)).1
          * g ((x, y) : LongCodePoint m (2 * n) × LongCodePoint m (2 * n)).2)
        = fun y : LongCodePoint m (2 * n) => g y * f x from by funext y; simp; ring,
      expect_const_mul, expect_noisePi]
    ring
  rw [expect_congr _ hinner, expect_const_mul, expect_noisePi]

/-- **`F_{u,r}`**, the simplex representation of §5.2: the `{0,1}`-valued indicator that the folded
long code at `u` takes the value `r`. -/
def fiberFun (F : L × LongCodePoint m (2 * n) → ZMod m) (u : L) (r : ZMod m) :
    LongCodePoint m (2 * n) → ℝ :=
  fun x => if unfoldStrategy F u x = r then 1 else 0

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`TR19-141` (6) and (7), combined.**

The acceptance probability of `ugTest` on an arbitrary assignment is

`∑_r E_{(u,v),(w,v)} E_{a, b ∼_ρ a} [ (T_ρ F_{u,r})(π_{(u,v)}⁻¹ a) · (T_ρ F_{w,r})(π_{(w,v)}⁻¹ b) ]`.

This is the noise-absorbed form of the acceptance probability.
`winProb_eq_expect_inner` rewrites it as a sum of inner products by using conditional
independence of the two edges given their shared vertex and the correlated-pair identity.
For an assignment with equal strategy components, the inner product is
`⟨h_v, T_ρ h_v⟩`, as in the paper. -/
theorem winProb_eq_expect_noise (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (F : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m)) :
    (ugTest Pg ρ hρ).winProb F
      = ∑ r : ZMod m, expect (edgePairLaw Pg) fun e =>
          expect (Probability.FDist.corrPairPi (ι := Fin n) ρ hρ
              (Probability.FDist.uniform (ZMod m))) fun ab =>
            longCodeNoise (q := m) (ρ : ℝ) (fiberFun F.1 (Pg.right e.1) r)
                (pullback (Pg.proj e.1) ab.1)
              * longCodeNoise (q := m) (ρ : ℝ) (fiberFun F.2 (Pg.right e.2) r)
                (pullback (Pg.proj e.2) ab.2) := by
  classical
  rw [winProb_eq_sum_fiber]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hstep : (∑ t : Tape Ω n m, (((tapeLaw Pg ρ hρ).p t : ℝ)) *
        ((if unfoldStrategy F.1 (Pg.right t.1.1) t.2.1 = r then (1 : ℝ) else 0) *
          (if unfoldStrategy F.2 (Pg.right t.1.2) t.2.2 = r then (1 : ℝ) else 0)))
      = expect (tapeLaw Pg ρ hρ) fun t =>
          fiberFun F.1 (Pg.right t.1.1) r t.2.1 * fiberFun F.2 (Pg.right t.1.2) r t.2.2 := rfl
  rw [hstep, tapeLaw, expect_bind]
  refine expect_congr _ fun e => ?_
  rw [expect_map]
  exact expect_queryLaw_prod (m := m) Pg ρ hρ e
    (fiberFun F.1 (Pg.right e.1) r) (fiberFun F.2 (Pg.right e.2) r)

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- Two independent expectations commute. -/
theorem expect_comm {α β : Type*} [Fintype α] [Fintype β] (μ : Probability.FDist α)
    (ν : Probability.FDist β) (H : α → β → ℝ) :
    expect μ (fun a => expect ν (fun b => H a b))
      = expect ν (fun b => expect μ (fun a => H a b)) := by
  unfold expect
  rw [Finset.sum_congr rfl (fun a _ => Finset.mul_sum _ _ _ :
      ∀ a ∈ (Finset.univ : Finset α), ((μ.p a : ℝ)) * ∑ b : β, ((ν.p b : ℝ)) * H a b
        = ∑ b : β, ((μ.p a : ℝ)) * (((ν.p b : ℝ)) * H a b)),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq L] [DecidableEq Ω] in
/-- **The two neighbours are drawn independently given `v`**, in expectation form.  This is the
disintegration that `edgePairLaw` is defined by, read off directly. -/
theorem expect_edgePairLaw (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (Φ : Ω × Ω → ℝ) :
    expect (edgePairLaw Pg) Φ
      = expect (Games.qLeft (srcE Pg)) fun v =>
          expect (Games.condOnLeft (srcE Pg) v) fun e₁ =>
            expect (Games.condOnLeft (srcE Pg) v) fun e₂ => Φ (e₁, e₂) := by
  classical
  rw [edgePairLaw, expect_bind]
  refine expect_congr _ fun v => ?_
  rw [expect_bind]
  refine expect_congr _ fun e₁ => ?_
  rw [expect_map]

omit [DecidableEq L] [DecidableEq Ω] in
/-- **The product form**: on an integrand that splits between the two neighbours, the conditional
independence turns the expectation into a product of two identical conditional expectations. -/
theorem expect_edgePairLaw_prod (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (Φ₁ Φ₂ : Ω → ℝ) :
    expect (edgePairLaw Pg) (fun e => Φ₁ e.1 * Φ₂ e.2)
      = expect (Games.qLeft (srcE Pg)) fun v =>
          expect (Games.condOnLeft (srcE Pg) v) Φ₁
            * expect (Games.condOnLeft (srcE Pg) v) Φ₂ := by
  classical
  rw [expect_edgePairLaw]
  refine expect_congr _ fun v => ?_
  have hinner : ∀ e₁ : Ω,
      expect (Games.condOnLeft (srcE Pg) v)
          (fun e₂ => Φ₁ ((e₁, e₂) : Ω × Ω).1 * Φ₂ ((e₁, e₂) : Ω × Ω).2)
        = Φ₁ e₁ * expect (Games.condOnLeft (srcE Pg) v) Φ₂ := by
    intro e₁
    calc expect (Games.condOnLeft (srcE Pg) v)
          (fun e₂ => Φ₁ ((e₁, e₂) : Ω × Ω).1 * Φ₂ ((e₁, e₂) : Ω × Ω).2)
        = expect (Games.condOnLeft (srcE Pg) v) (fun e₂ => Φ₂ e₂ * Φ₁ e₁) :=
          expect_congr _ fun e₂ => by dsimp only; ring
      _ = expect (Games.condOnLeft (srcE Pg) v) Φ₂ * Φ₁ e₁ := expect_const_mul _ _ _
      _ = Φ₁ e₁ * expect (Games.condOnLeft (srcE Pg) v) Φ₂ := by ring
  exact (expect_congr _ hinner).trans (expect_const_mul _ _ _)

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Averaging a product against the correlated pair is an inner product against `T_ρ`.**

`E_{a, b ∼_ρ a}[f(a)·g(b)] = ⟨f, T_ρ g⟩`, the identity that turns (7) into a noise-stability
statement. -/
theorem expect_corrPairPi_prod {N : ℕ} (ρ : NNReal) (hρ : ρ ≤ 1)
    (f g : LongCodeRealFunc m N) :
    expect (Probability.FDist.corrPairPi (ι := Fin N) ρ hρ
        (Probability.FDist.uniform (ZMod m))) (fun ab => f ab.1 * g ab.2)
      = longCodeInner (q := m) f (longCodeNoise (q := m) (ρ : ℝ) g) := by
  classical
  unfold expect longCodeInner longCodeNoise Probability.avg
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coe_corrPairPi_apply, div_eq_inv_mul]
  ring

/-- **The paper's `h_v`**, at the fibre `r` and on the given side of the strategy: the conditional
average over the neighbours `u` of `v` of the restricted, noised long code
`(T_ρ F_{u,r})|_{π_{(u,v)}} : [m]^n → ℝ`. -/
def hFun (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (v : R) :
    LongCodeRealFunc m n :=
  fun a => expect (Games.condOnLeft (srcE Pg) v) fun e =>
    longCodeNoise (q := m) (ρ : ℝ) (fiberFun G (Pg.right e) r) (pullback (Pg.proj e) a)

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`TR19-141` (7), in the paper's final form.**

`Pr[accept] = ∑_r E_v ⟨h_v^{r,1}, T_ρ h_v^{r,2}⟩`.

For a Unique Games assignment the two components of `Strategy` are the same function, so the two
`h_v` coincide and this is literally the paper's `E_v[⟨h_v, T_ρ h_v⟩]`.  Theorem 2.6 is applied
to the right-hand side. -/
theorem winProb_eq_expect_inner (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (F : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m)) :
    (ugTest Pg ρ hρ).winProb F
      = ∑ r : ZMod m, expect (Games.qLeft (srcE Pg)) fun v =>
          longCodeInner (q := m) (hFun Pg ρ F.1 r v)
            (longCodeNoise (q := m) (ρ : ℝ) (hFun Pg ρ F.2 r v)) := by
  classical
  rw [winProb_eq_expect_noise]
  refine Finset.sum_congr rfl fun r _ => ?_
  -- commute the edge expectation past the correlated-pair expectation, then split the edges
  rw [expect_comm]
  have hsplit : ∀ ab : LongCodePoint m n × LongCodePoint m n,
      expect (edgePairLaw Pg) (fun e =>
          longCodeNoise (q := m) (ρ : ℝ) (fiberFun F.1 (Pg.right e.1) r)
              (pullback (Pg.proj e.1) ab.1)
            * longCodeNoise (q := m) (ρ : ℝ) (fiberFun F.2 (Pg.right e.2) r)
              (pullback (Pg.proj e.2) ab.2))
        = expect (Games.qLeft (srcE Pg)) fun v =>
            hFun Pg ρ F.1 r v ab.1 * hFun Pg ρ F.2 r v ab.2 := by
    intro ab
    exact expect_edgePairLaw_prod Pg
      (fun e => longCodeNoise (q := m) (ρ : ℝ) (fiberFun F.1 (Pg.right e) r)
        (pullback (Pg.proj e) ab.1))
      (fun e => longCodeNoise (q := m) (ρ : ℝ) (fiberFun F.2 (Pg.right e) r)
        (pullback (Pg.proj e) ab.2))
  rw [expect_congr _ hsplit, expect_comm]
  refine expect_congr _ fun v => ?_
  exact expect_corrPairPi_prod ρ hρ (hFun Pg ρ F.1 r v) (hFun Pg ρ F.2 r v)

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The `ρ`-noise kernel is invariant under a diagonal translation of both arguments. -/
theorem longCodeKernel_add_const {N : ℕ} (ρ : ℝ) (x y c : LongCodePoint m N) :
    longCodeKernel (q := m) ρ (x + c) (y + c) = longCodeKernel (q := m) ρ x y := by
  classical
  unfold longCodeKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold longCodeCoordKernel
  have hiff : (y + c) i = (x + c) i ↔ y i = x i := by
    show y i + c i = x i + c i ↔ y i = x i
    exact add_left_inj _
  by_cases h : y i = x i
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (hiff.1 hc)), ite_eq_right h]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- `T_ρ` commutes with a diagonal translation. -/
theorem longCodeNoise_add_const {N : ℕ} (ρ : ℝ) (f : LongCodeRealFunc m N)
    (x c : LongCodePoint m N) :
    longCodeNoise (q := m) ρ f (x + c) = longCodeNoise (q := m) ρ (fun z => f (z + c)) x := by
  classical
  unfold longCodeNoise
  rw [← Equiv.sum_comp (Equiv.addRight c)
    (fun y : LongCodePoint m N => longCodeKernel (q := m) ρ (x + c) y * f y)]
  exact Finset.sum_congr rfl fun z _ => by
    show longCodeKernel (q := m) ρ (x + c) (z + c) * f (z + c) = _
    rw [longCodeKernel_add_const]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **The fibres of a folded long code are translates of one another.** -/
theorem fiberFun_add_const (hn : 0 < n) (F : L × LongCodePoint m (2 * n) → ZMod m) (u : L)
    (r s : ZMod m) (x : LongCodePoint m (2 * n)) :
    fiberFun F u r (x + longCodeConstPoint (q := m) (R := 2 * n) s) = fiberFun F u (r - s) x := by
  classical
  unfold fiberFun
  rw [unfoldStrategy_folded hn]
  by_cases h : unfoldStrategy F u x = r - s
  · rw [ite_eq_left (by rw [h]; ring), ite_eq_left h]
  · refine (ite_eq_right fun hc => h ?_).trans (ite_eq_right h).symm
    have := congrArg (fun t => t - s) hc
    simpa using this

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The `m` fibre indicators sum to `1`: they are the simplex representation of `F_u`. -/
theorem sum_fiberFun (F : L × LongCodePoint m (2 * n) → ZMod m) (u : L)
    (x : LongCodePoint m (2 * n)) :
    ∑ r : ZMod m, fiberFun F u r x = 1 := by
  classical
  unfold fiberFun
  rw [Finset.sum_eq_single_of_mem (unfoldStrategy F u x) (Finset.mem_univ _) (by
    intro r _hr hne
    exact ite_eq_right (fun hc => hne hc.symm)), ite_eq_left rfl]

omit [NeZero m] in
/-- The pull-back intertwines the two diagonal shifts. -/
theorem pullback_add_const [NeZero m] {N : ℕ} (π : Fin N → Fin n) (a : LongCodePoint m n)
    (s : ZMod m) :
    pullback π (a + longCodeConstPoint (q := m) (R := n) s)
      = pullback π a + longCodeConstPoint (q := m) (R := N) s := rfl

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`h_v` inherits the folding.** -/
theorem hFun_add_const (hn : 0 < n) (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (G : L × LongCodePoint m (2 * n) → ZMod m) (r s : ZMod m)
    (v : R) (a : LongCodePoint m n) :
    hFun Pg ρ G r v (a + longCodeConstPoint (q := m) (R := n) s)
      = hFun Pg ρ G (r - s) v a := by
  classical
  unfold hFun
  refine expect_congr _ fun e => ?_
  rw [pullback_add_const, longCodeNoise_add_const]
  refine congrArg (fun f => longCodeNoise (q := m) (ρ : ℝ) f (pullback (Pg.proj e) a)) ?_
  funext z
  exact fiberFun_add_const hn G (Pg.right e) r s z

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`h_v` is a partition of unity**: the `m` fibres sum to `1` pointwise. -/
theorem sum_hFun (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (G : L × LongCodePoint m (2 * n) → ZMod m) (v : R) (a : LongCodePoint m n) :
    ∑ r : ZMod m, hFun Pg ρ G r v a = 1 := by
  classical
  unfold hFun expect
  rw [Finset.sum_comm]
  have hone : ∀ e : Ω, ∑ r : ZMod m,
      longCodeNoise (q := m) (ρ : ℝ) (fiberFun G (Pg.right e) r) (pullback (Pg.proj e) a) = 1 := by
    intro e
    unfold longCodeNoise
    rw [Finset.sum_comm]
    have : ∀ z : LongCodePoint m (2 * n),
        ∑ r : ZMod m, longCodeKernel (q := m) (ρ : ℝ) (pullback (Pg.proj e) a) z
            * fiberFun G (Pg.right e) r z
          = longCodeKernel (q := m) (ρ : ℝ) (pullback (Pg.proj e) a) z := by
      intro z
      rw [← Finset.mul_sum, sum_fiberFun, mul_one]
    rw [Finset.sum_congr rfl fun z _ => this z]
    exact sum_longCodeKernel_eq_one (q := m) _ _
  rw [Finset.sum_congr rfl (fun e _ => by rw [← Finset.mul_sum, hone e, mul_one] :
    ∀ e ∈ (Finset.univ : Finset Ω),
      (∑ r : ZMod m, ((Games.condOnLeft (srcE Pg) v).p e : ℝ) *
          longCodeNoise (q := m) (ρ : ℝ) (fiberFun G (Pg.right e) r) (pullback (Pg.proj e) a))
        = ((Games.condOnLeft (srcE Pg) v).p e : ℝ))]
  exact sum_coe_mass _

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`TR19-141` §5.2's `E[h_v] = 1/m`.**

The mean of every fibre of `h_v` is `1/m`, and this is exactly what folding is for: without it the
constant assignment gives `E[h_v] = 1` at one fibre and `0` at the others, Theorem 2.6 is not
applicable, and (as `UniqueGames.RichGames.longCodeTestUnfolded_constant_wins` shows) §5.2 is
false. -/
theorem avg_hFun (hn : 0 < n) (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (v : R) :
    Probability.avg (hFun Pg ρ G r v) = 1 / (m : ℝ) := by
  classical
  have hshift : ∀ r' : ZMod m,
      Probability.avg (hFun Pg ρ G r' v) = Probability.avg (hFun Pg ρ G r v) := by
    intro r'
    unfold Probability.avg
    congr 1
    rw [← Equiv.sum_comp (Equiv.addRight (longCodeConstPoint (q := m) (R := n) (r' - r)))
      (hFun Pg ρ G r' v)]
    refine Finset.sum_congr rfl fun a _ => ?_
    show hFun Pg ρ G r' v (a + longCodeConstPoint (q := m) (R := n) (r' - r)) = _
    rw [hFun_add_const hn]
    congr 1
    ring
  have htotal : ∑ r' : ZMod m, Probability.avg (hFun Pg ρ G r' v) = 1 := by
    unfold Probability.avg
    rw [← Finset.sum_div, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun a _ => sum_hFun Pg ρ G v a]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (by
      have : 0 < Fintype.card (LongCodePoint m n) := Fintype.card_pos
      exact_mod_cast this.ne')
  rw [Finset.sum_congr rfl fun r' _ => hshift r', Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at htotal
  have hm : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  field_simp at htotal ⊢
  linarith [htotal]

/-- **Richness** (`TR19-141` Definition 1.5) for the weighted source: at every left vertex `u`,
the constraint map induced by a random incident edge is uniform over all 2-to-1 maps `Σ_L → Σ_R`.
Uniformity is recorded, as in `UniqueGames.RichGames.IsRich`, by "any two 2-to-1 maps have the
same conditional mass". -/
def IsRichE (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) : Prop :=
  ∀ u : L, ∀ π₁ π₂ : TwoToOne (Fin (2 * n)) (Fin n),
    (Games.condOnRight (srcE Pg) u).probNNReal (fun ω => Pg.proj ω = π₁.1)
      = (Games.condOnRight (srcE Pg) u).probNNReal (fun ω => Pg.proj ω = π₂.1)

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- At `ρ = 1` the noise kernel is the identity kernel. -/
theorem longCodeKernel_one {N : ℕ} (x y : LongCodePoint m N) :
    longCodeKernel (q := m) 1 x y = if y = x then 1 else 0 := by
  classical
  unfold longCodeKernel longCodeCoordKernel
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **`T_1 = id`**: at `ρ = 1` the noise operator does nothing. -/
theorem longCodeNoise_one {N : ℕ} (f : LongCodeRealFunc m N) (x : LongCodePoint m N) :
    longCodeNoise (q := m) 1 f x = f x := by
  classical
  unfold longCodeNoise
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
    (fun y _hy hne => by rw [longCodeKernel_one, ite_eq_right hne, zero_mul]),
    longCodeKernel_one, ite_eq_left rfl, one_mul]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The expectation of a constant is that constant. -/
theorem expect_const {α : Type*} [Fintype α] (μ : Probability.FDist α) (k : ℝ) :
    expect μ (fun _ => k) = k := by
  unfold expect
  rw [← Finset.sum_mul, sum_coe_mass, one_mul]

/-- **The diagonal folded long code** `F_u(x) = c · ∑_i x_i`.  It is folded — hence a legitimate
strategy of `ugTest` — exactly when `c · 2n = 1` in `Z_m`, and it does **not** depend on `u`. -/
def diagStrategy (c : ZMod m) : L × LongCodePoint m (2 * n) → ZMod m :=
  fun p => c * ∑ i, p.2 i

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- Unfolding the diagonal strategy recovers `c · ∑_i x_i` at *every* point, not just at
representatives: this is exactly the folding condition, and it needs `c · 2n = 1`. -/
theorem unfoldStrategy_diagStrategy {c : ZMod m} (hc : c * ((2 * n : ℕ) : ZMod m) = 1)
    (u : L) (x : LongCodePoint m (2 * n)) :
    unfoldStrategy (diagStrategy (n := n) c) u x = c * ∑ i, x i := by
  classical
  simp only [unfoldStrategy, diagStrategy, foldRep]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, hc, one_mul, sub_add_cancel]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq Ω] in
/-- **Every fibre of a 2-to-1 map has exactly two elements**, so the sum of a pull-back is twice
the sum: `∑_{i ∈ [2n]} a_{π(i)} = 2 ∑_{j ∈ [n]} a_j`, *independently of `π`*.  This is the whole
reason `ρ = 1` is degenerate. -/
theorem sum_pullback_of_isTwoToOne (π : Fin (2 * n) → Fin n) (hπ : IsDToOne 2 π)
    (a : LongCodePoint m n) :
    ∑ i : Fin (2 * n), pullback π a i = 2 * ∑ j : Fin n, a j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (2 * n)))) => Finset.mem_univ (π i))
    (fun i => pullback π a i)]
  have hin : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i => π i = j), pullback π a i) = 2 * a j := by
    intro j
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [pullback_apply, (Finset.mem_filter.1 hi).2] :
        ∀ i ∈ Finset.univ.filter (fun i => π i = j), pullback π a i = a j)]
    rw [Finset.sum_const, hπ j, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl fun j _ => hin j, ← Finset.mul_sum]

omit [DecidableEq L] [DecidableEq Ω] in
/-- **The `ρ = 1` test is degenerate.**  Whenever `2n` is invertible in `Z_m`, the folded diagonal
strategy `F_u(x) = c · ∑_i x_i` (with `c · 2n = 1`) makes `ugTest Pg 1` accept with probability
`1`, on **every** 2-to-1 source instance `Pg`, rich or not, of any value.

Consequently **no soundness statement about `ugTest Pg 1` can be true**: the hypothesis
`ε ≤ winProb F` is satisfiable while the source is arbitrary.  This is why `ugTest_soundness`
carries `ρ < 1`.  Compare `UniqueGames.RichGames.longCodeTestUnfolded_constant_wins`, which
records the analogous defect of the *unfolded* test.

The side condition is real and not removable: at `2n = 0` in `Z_m` the diagonal character is not
folded, which is why this is a *family* of counterexamples (one for each `m` coprime to `2n`)
rather than a single one. -/
theorem ugTest_rho_one_diag_wins (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (h2 : ∀ ω, IsDToOne 2 (Pg.proj ω)) {c : ZMod m} (hc : c * ((2 * n : ℕ) : ZMod m) = 1) :
    (ugTest (m := m) Pg 1 le_rfl).winProb
        (diagStrategy (n := n) c, diagStrategy (n := n) c) = 1 := by
  classical
  -- the fibre indicators, as functions of `a` alone — this is where `π` disappears
  set χ : ZMod m → LongCodeRealFunc m n :=
    fun r a => if c * (2 * ∑ j : Fin n, a j) = r then (1 : ℝ) else 0 with hχ
  have hfib : ∀ (u : L) (r : ZMod m) (ω : Ω) (a : LongCodePoint m n),
      fiberFun (diagStrategy (n := n) c) u r (pullback (Pg.proj ω) a) = χ r a := by
    intro u r ω a
    unfold fiberFun
    rw [unfoldStrategy_diagStrategy hc, sum_pullback_of_isTwoToOne _ (h2 ω)]
  have hh : ∀ (r : ZMod m) (v : R) (a : LongCodePoint m n),
      hFun Pg 1 (diagStrategy (n := n) c) r v a = χ r a := by
    intro r v a
    have hpt : ∀ e : Ω, longCodeNoise (q := m) (((1 : NNReal) : ℝ))
        (fiberFun (diagStrategy (n := n) c) (Pg.right e) r) (pullback (Pg.proj e) a) = χ r a := by
      intro e
      rw [NNReal.coe_one, longCodeNoise_one]
      exact hfib (Pg.right e) r e a
    unfold hFun
    rw [expect_congr _ hpt, expect_const]
  have hsq : ∀ (r : ZMod m) (a : LongCodePoint m n), χ r a * χ r a = χ r a := by
    intro r a
    rw [hχ]
    by_cases h : c * (2 * ∑ j : Fin n, a j) = r <;> simp [h]
  have hstep : ∀ r : ZMod m,
      (expect (Games.qLeft (srcE Pg)) fun v =>
          longCodeInner (q := m) (hFun Pg 1 (diagStrategy (n := n) c) r v)
            (longCodeNoise (q := m) (((1 : NNReal) : ℝ))
              (hFun Pg 1 (diagStrategy (n := n) c) r v)))
        = Probability.avg (χ r) := by
    intro r
    refine (expect_congr _ fun v => ?_).trans (expect_const _ _)
    unfold longCodeInner
    refine UniqueGames.avg_congr fun a => ?_
    rw [NNReal.coe_one, longCodeNoise_one, hh r v a, hsq]
  rw [winProb_eq_expect_inner]
  rw [Finset.sum_congr rfl fun r _ => hstep r]
  rw [UniqueGames.sum_avg_eq_avg_sum]
  have hone : ∀ a : LongCodePoint m n, (∑ r : ZMod m, χ r a) = 1 := by
    intro a
    have hpt : ∀ r : ZMod m,
        χ r a = if c * (2 * ∑ j : Fin n, a j) = r then (1 : ℝ) else 0 := fun _ => rfl
    rw [Finset.sum_congr rfl (fun r _ => hpt r)]
    simp
  rw [UniqueGames.avg_congr hone]
  exact UniqueGames.avg_const (1 : ℝ)

omit [DecidableEq L] [DecidableEq Ω] in
/-- The `ρ = 1` defect, in existential form: whenever `2n` is invertible in `Z_m`, `ugTest Pg 1`
has a strategy of value `1`. -/
theorem exists_ugTest_rho_one_winning (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (h2 : ∀ ω, IsDToOne 2 (Pg.proj ω)) (hu : IsUnit ((2 * n : ℕ) : ZMod m)) :
    ∃ F : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m), (ugTest (m := m) Pg 1 le_rfl).winProb F = 1 := by
  obtain ⟨w, hw⟩ := hu
  exact ⟨(diagStrategy (n := n) (↑w⁻¹), diagStrategy (n := n) (↑w⁻¹)),
    ugTest_rho_one_diag_wins Pg h2 (by rw [← hw]; simp)⟩

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The noise kernel is nonnegative on `0 ≤ ρ ≤ 1`. -/
theorem longCodeKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x y : LongCodePoint m N) : 0 ≤ longCodeKernel (q := m) ρ x y := by
  classical
  refine Finset.prod_nonneg fun i _ => ?_
  have hq : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  have hrest : (0 : ℝ) ≤ (1 - ρ) / (m : ℝ) := div_nonneg (by linarith) hq.le
  unfold longCodeCoordKernel
  by_cases h : y i = x i
  · rw [ite_eq_left h]; linarith
  · rw [ite_eq_right h]; exact hrest

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **`T_ρ` preserves `[0,1]`**: it is an average against a probability kernel. -/
theorem longCodeNoise_mem_Icc {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : LongCodeRealFunc m N) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (x : LongCodePoint m N) :
    longCodeNoise (q := m) ρ f x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (longCodeKernel_nonneg hρ0 hρ1 x y) (hf y).1
  · calc (∑ y : LongCodePoint m N, longCodeKernel (q := m) ρ x y * f y)
        ≤ ∑ y : LongCodePoint m N, longCodeKernel (q := m) ρ x y * 1 :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hf y).2 (longCodeKernel_nonneg hρ0 hρ1 x y)
      _ = 1 := by
          rw [Finset.sum_congr rfl (fun y _ => mul_one _)]
          exact sum_longCodeKernel_eq_one (q := m) _ _

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- An `FDist`-expectation of a `[0,1]`-valued function lies in `[0,1]`. -/
theorem expect_mem_Icc {α : Type*} [Fintype α] (μ : Probability.FDist α) (f : α → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : expect μ f ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (μ.p a).coe_nonneg (hf a).1
  · calc expect μ f ≤ ∑ a : α, ((μ.p a : ℝ)) * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a).2 (μ.p a).coe_nonneg
      _ = 1 := by rw [Finset.sum_congr rfl (fun a _ => mul_one _)]; exact sum_coe_mass μ

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- A `[0,1]`-valued function has average in `[0,1]`. -/
theorem avg_mem_Icc {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : Probability.avg f ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun a _ => (hf a).1) hcard.le
  · rw [show Probability.avg f = (∑ a : α, f a) / (Fintype.card α : ℝ) from rfl, div_le_one hcard]
    calc (∑ a : α, f a) ≤ ∑ _a : α, (1 : ℝ) := Finset.sum_le_sum fun a _ => (hf a).2
      _ = (Fintype.card α : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The simplex representation `F_{u,r}` is `{0,1}`-valued, hence `[0,1]`-valued. -/
theorem fiberFun_mem_Icc (G : L × LongCodePoint m (2 * n) → ZMod m) (u : L) (r : ZMod m)
    (x : LongCodePoint m (2 * n)) : fiberFun G u r x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fiberFun
  by_cases h : unfoldStrategy G u x = r <;> simp [h]

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`h_v` is `[0,1]`-valued.**  Together with `avg_hFun` (`E[h_v] = 1/m`) this is exactly the
input Theorem 2.6 asks for. -/
theorem hFun_mem_Icc (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (hρ : ρ ≤ 1) (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (v : R)
    (a : LongCodePoint m n) : hFun Pg ρ G r v a ∈ Set.Icc (0 : ℝ) 1 := by
  refine expect_mem_Icc _ _ fun e => ?_
  exact longCodeNoise_mem_Icc (ρ := (ρ : ℝ)) (ρ.coe_nonneg)
    (by exact_mod_cast hρ) _ (fun z => fiberFun_mem_Icc G (Pg.right e) r z) _

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The noise-stability inner product of two `[0,1]`-valued functions lies in `[0,1]`. -/
theorem longCodeInner_noise_mem_Icc {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f g : LongCodeRealFunc m N) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) :
    longCodeInner (q := m) f (longCodeNoise (q := m) ρ g) ∈ Set.Icc (0 : ℝ) 1 := by
  refine avg_mem_Icc _ fun z => ?_
  have h2 := longCodeNoise_mem_Icc hρ0 hρ1 g hg z
  exact ⟨mul_nonneg (hf z).1 h2.1, by nlinarith [(hf z).1, (hf z).2, h2.1, h2.2]⟩

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Markov, in the form §5.2 uses it.**  For a `[0,1]`-valued `X` and `0 ≤ t`,
`E[X] - t ≤ Pr[X ≥ t]`. -/
theorem prob_ge_of_expect {α : Type*} [Fintype α] (μ : Probability.FDist α) (X : α → ℝ)
    (hX : ∀ a, X a ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    expect μ X - t ≤ μ.prob (fun a => t ≤ X a) := by
  classical
  have hsplit : expect μ X
      ≤ (∑ a : α, (if t ≤ X a then ((μ.p a : ℝ)) else 0))
        + t * ∑ a : α, ((μ.p a : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hp : (0 : ℝ) ≤ (μ.p a : ℝ) := (μ.p a).coe_nonneg
    by_cases h : t ≤ X a
    · rw [ite_eq_left h]
      nlinarith [(hX a).2, (hX a).1]
    · rw [ite_eq_right h]
      nlinarith [(hX a).1, le_of_not_ge h]
  rw [prob_eq_sum]
  rw [sum_coe_mass, mul_one] at hsplit
  linarith

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- Pigeonhole over the `m` fibre indices. -/
theorem exists_fiber_ge {c : ZMod m → ℝ} {S : ℝ} (hS : S ≤ ∑ r : ZMod m, c r) :
    ∃ r : ZMod m, S / (m : ℝ) ≤ c r := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard : (Finset.univ : Finset (ZMod m)).card = m := by
    rw [Finset.card_univ, ZMod.card]
  have hne : (Finset.univ : Finset (ZMod m)).Nonempty :=
    Finset.univ_nonempty (α := ZMod m)
  have hlt : (∑ r : ZMod m, c r) < ∑ _r : ZMod m, S / (m : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun r _ => hcon r
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlt
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  rw [mul_div_cancel₀ _ hm.ne'] at hlt
  linarith

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`TR19-141` §5.2, equation (8).**  If the test accepts with probability at least `ε`, then
for some fibre index `r` the set of right vertices `v` at which the noise stability
`⟨h_v^{r,1}, T_ρ h_v^{r,2}⟩` is at least `β/2` has mass at least `β/2`, where `β = ε/m`.

This is the paper's "by an averaging argument, for at least `β/2` fraction of vertices `v ∈ R`,
the inner product `⟨h_v, T_{1-ε} h_v⟩` is at least `β/2`". -/
theorem exists_fiber_prob_stable (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (F : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m)) {ε : ℝ} (hε : 0 ≤ ε) (hF : ε ≤ (ugTest Pg ρ hρ).winProb F) :
    ∃ r : ZMod m, ε / (2 * m) ≤ (Games.qLeft (srcE Pg)).prob
      (fun v => ε / (2 * m) ≤ longCodeInner (q := m) (hFun Pg ρ F.1 r v)
        (longCodeNoise (q := m) (ρ : ℝ) (hFun Pg ρ F.2 r v))) := by
  classical
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  have hsum : ε ≤ ∑ r : ZMod m, expect (Games.qLeft (srcE Pg)) fun v =>
      longCodeInner (q := m) (hFun Pg ρ F.1 r v)
        (longCodeNoise (q := m) (ρ : ℝ) (hFun Pg ρ F.2 r v)) := by
    rw [← winProb_eq_expect_inner]; exact hF
  obtain ⟨r, hr⟩ := exists_fiber_ge (m := m) hsum
  refine ⟨r, ?_⟩
  have hIcc : ∀ v : R, longCodeInner (q := m) (hFun Pg ρ F.1 r v)
      (longCodeNoise (q := m) (ρ : ℝ) (hFun Pg ρ F.2 r v)) ∈ Set.Icc (0 : ℝ) 1 := fun v =>
    longCodeInner_noise_mem_Icc (ρ.coe_nonneg) (by exact_mod_cast hρ) _ _
      (fun z => hFun_mem_Icc Pg ρ hρ F.1 r v z) (fun z => hFun_mem_Icc Pg ρ hρ F.2 r v z)
  have hnn : (0 : ℝ) ≤ ε / (2 * m) := by positivity
  have hmk := prob_ge_of_expect (Games.qLeft (srcE Pg))
    (fun v => longCodeInner (q := m) (hFun Pg ρ F.1 r v)
      (longCodeNoise (q := m) (ρ : ℝ) (hFun Pg ρ F.2 r v))) hIcc hnn
  have hhalf : ε / (m : ℝ) - ε / (2 * m) = ε / (2 * m) := by field_simp; ring
  linarith [hr, hmk]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Monotonicity of `FDist.prob`.** -/
theorem prob_mono {α : Type*} [Fintype α] (μ : Probability.FDist α) (E E' : α → Prop)
    [DecidablePred E] [DecidablePred E'] (h : ∀ a, E a → E' a) :
    μ.prob E ≤ μ.prob E' := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : (0 : ℝ) ≤ (μ.p a : ℝ) := (μ.p a).coe_nonneg
  by_cases hE : E a
  · rw [ite_eq_left hE, ite_eq_left (h a hE)]
  · rw [ite_eq_right hE]
    by_cases hE' : E' a
    · rw [ite_eq_left hE']; exact hp
    · rw [ite_eq_right hE']

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **The Fourier tail of `g_u = T_ρ f_u` is exponentially small in the degree.**  `T_ρ` multiplies
the degree-`k` Fourier coefficient by `ρ^k`, so the Fourier mass beyond degree `d` is damped by
`ρ^{2(d+1)}`.

This is §5.2's "since `g_u = T_{1-ε} f_u`, its Fourier mass beyond degree `d` is at most
`γ = 2^{-Ω(d/ε)}`, which can be made sufficiently small by taking `d` sufficiently large" — and it
is exactly what lets `d` be chosen so that Lemma 3.1's tail hypothesis holds. -/
theorem longCodeHighDegreeFourierMass_noise_le {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (f : LongCodeRealFunc m N) :
    longCodeHighDegreeFourierMass (q := m) d (longCodeNoise (q := m) ρ f)
      ≤ ρ ^ (2 * (d + 1)) * longCodeVariance f := by
  classical
  have hcoeff : ∀ α : LongCodePoint m N,
      Complex.normSq (longCodeFourierCoeffReal (q := m) (longCodeNoise (q := m) ρ f) α)
        = ρ ^ (2 * longCodeDegree (q := m) α)
          * Complex.normSq (longCodeFourierCoeffReal (q := m) f α) := by
    intro α
    have h1 : longCodeFourierCoeffReal (q := m) (longCodeNoise (q := m) ρ f) α
        = ((ρ : ℂ) ^ longCodeDegree (q := m) α)
          * longCodeFourierCoeffReal (q := m) f α := by
      unfold longCodeFourierCoeffReal
      rw [← longCodeNoiseC_complexify_eq, longCodeNoiseC_fourierCoeff_eq]
    rw [h1, Complex.normSq_mul]
    congr 1
    rw [← Complex.ofReal_pow, Complex.normSq_ofReal, ← pow_add, two_mul]
  unfold longCodeHighDegreeFourierMass
  rw [Finset.sum_congr rfl (fun α _ => hcoeff α)]
  calc (∑ α ∈ Finset.univ.filter (fun α : LongCodePoint m N => d < longCodeDegree (q := m) α),
          ρ ^ (2 * longCodeDegree (q := m) α)
            * Complex.normSq (longCodeFourierCoeffReal (q := m) f α))
      ≤ ∑ α ∈ Finset.univ.filter (fun α : LongCodePoint m N => d < longCodeDegree (q := m) α),
          ρ ^ (2 * (d + 1)) * Complex.normSq (longCodeFourierCoeffReal (q := m) f α) := by
        refine Finset.sum_le_sum fun α hα => ?_
        refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
        exact pow_le_pow_of_le_one hρ0 hρ1 (by
          have := (Finset.mem_filter.1 hα).2
          omega)
    _ = ρ ^ (2 * (d + 1)) * longCodeHighDegreeFourierMass (q := m) d f := by
        rw [← Finset.mul_sum]
        rfl
    _ ≤ ρ ^ (2 * (d + 1)) * longCodeVariance f :=
        mul_le_mul_of_nonneg_left
          (longCodeHighDegreeFourierMass_le_variance (q := m) d f) (pow_nonneg hρ0 _)

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Jensen for `x ↦ x²` against an `FDist`.**  The proof is the variance identity, so no
Cauchy–Schwarz import is needed. -/
theorem sq_expect_le {α : Type*} [Fintype α] (μ : Probability.FDist α) (x : α → ℝ) :
    (expect μ x) ^ 2 ≤ expect μ (fun a => (x a) ^ 2) := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ a : α, ((μ.p a : ℝ)) * (x a - expect μ x) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (μ.p a).coe_nonneg (sq_nonneg _)
  have key : (∑ a : α, ((μ.p a : ℝ)) * (x a - expect μ x) ^ 2)
      = expect μ (fun a => (x a) ^ 2) - (expect μ x) ^ 2 := by
    have h1 : ∀ a : α, ((μ.p a : ℝ)) * (x a - expect μ x) ^ 2
        = ((μ.p a : ℝ)) * (x a) ^ 2
          - 2 * (expect μ x) * (((μ.p a : ℝ)) * x a)
          + (expect μ x) ^ 2 * ((μ.p a : ℝ)) := fun a => by ring
    rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [sum_coe_mass]
    show expect μ (fun a => (x a) ^ 2) - 2 * (expect μ x) * expect μ x
        + (expect μ x) ^ 2 * 1 = _
    ring
  linarith

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Jensen for `Complex.normSq`**: the squared modulus of an average is at most the average of
the squared moduli. -/
theorem normSq_expect_le {α : Type*} [Fintype α] (μ : Probability.FDist α) (z : α → ℂ) :
    Complex.normSq (∑ a : α, (((μ.p a : ℝ)) : ℂ) * z a)
      ≤ expect μ (fun a => Complex.normSq (z a)) := by
  classical
  have hre : (∑ a : α, (((μ.p a : ℝ)) : ℂ) * z a).re = expect μ (fun a => (z a).re) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => by simp
  have him : (∑ a : α, (((μ.p a : ℝ)) : ℂ) * z a).im = expect μ (fun a => (z a).im) := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun a _ => by simp
  have hsplit : expect μ (fun a => Complex.normSq (z a))
      = expect μ (fun a => ((z a).re) ^ 2) + expect μ (fun a => ((z a).im) ^ 2) := by
    unfold expect
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [Complex.normSq_apply]; ring
  have h1 := sq_expect_le μ (fun a => (z a).re)
  have h2 := sq_expect_le μ (fun a => (z a).im)
  rw [Complex.normSq_apply, hre, him, hsplit]
  nlinarith [h1, h2]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The Fourier coefficient is linear, so it commutes with an `FDist`-average. -/
theorem longCodeFourierCoeffReal_expect {N : ℕ} {α : Type*} [Fintype α]
    (μ : Probability.FDist α) (H : α → LongCodeRealFunc m N)
    (β : LongCodePoint m N) :
    longCodeFourierCoeffReal (q := m) (fun x => expect μ (fun a => H a x)) β
      = ∑ a : α, (((μ.p a : ℝ)) : ℂ) * longCodeFourierCoeffReal (q := m) (H a) β := by
  classical
  unfold longCodeFourierCoeffReal longCodeFourierCoeff longCodeComplexify
  dsimp only
  have hswap : ∀ x : LongCodePoint m N,
      ((expect μ (fun a => H a x) : ℝ) : ℂ) * (starRingEnd ℂ) (longCodeChar (q := m) β x)
        = ∑ a : α, (((μ.p a : ℝ)) : ℂ)
            * (((H a x : ℝ) : ℂ) * (starRingEnd ℂ) (longCodeChar (q := m) β x)) := by
    intro x
    rw [show ((expect μ (fun a => H a x) : ℝ) : ℂ)
        = ∑ a : α, (((μ.p a : ℝ)) : ℂ) * ((H a x : ℝ) : ℂ) by
      unfold expect
      push_cast
      rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl (fun x _ => hswap x), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  ring

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **`I_j` is convex**: the influence of an average is at most the average of the influences.

This is the step "since `h_v = E_u[g_{u,v}]` and `ρ(v)` has influence at least `δ` on `h_v`, it
follows that for at least a `δ/2` fraction of neighbours `u` we have `I_{ρ(v)}[g_{u,v}] ≥ δ/2`" —
its analytic half. -/
theorem longCodeInfluence_expect_le {N : ℕ} {α : Type*} [Fintype α]
    (μ : Probability.FDist α) (H : α → LongCodeRealFunc m N) (j : Fin N) :
    longCodeInfluence (q := m) (fun x => expect μ (fun a => H a x)) j
      ≤ expect μ (fun a => longCodeInfluence (q := m) (H a) j) := by
  classical
  rw [longCodeInfluence_eq]
  have hstep : ∀ β ∈ Finset.univ.filter (fun β : LongCodePoint m N => β j ≠ 0),
      Complex.normSq (longCodeFourierCoeffReal (q := m)
          (fun x => expect μ (fun a => H a x)) β)
        ≤ expect μ (fun a => Complex.normSq (longCodeFourierCoeffReal (q := m) (H a) β)) := by
    intro β _
    rw [longCodeFourierCoeffReal_expect]
    exact normSq_expect_le μ _
  refine le_trans (Finset.sum_le_sum hstep) (le_of_eq ?_)
  unfold expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  dsimp only
  rw [longCodeInfluence_eq]

/-- **The paper's `g_{u,v} = g_u|_{π_{(u,v)}}`**, at the fibre `r` and at one source edge: the
noised long code `T_ρ F_{u,r}` restricted along the edge's projection, read as a function of
`a ∈ [m]^n`.  By construction `h_v` is the conditional average of these over the neighbours `u`
of `v`. -/
def gFun (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (e : Ω) : LongCodeRealFunc m n :=
  fun a => longCodeNoise (q := m) (ρ : ℝ) (fiberFun G (Pg.right e) r) (pullback (Pg.proj e) a)

omit [DecidableEq L] [DecidableEq Ω] in
/-- `h_v = E_{u ∼ v}[g_{u,v}]`, by definition. -/
theorem hFun_eq_expect_gFun (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (v : R) :
    hFun Pg ρ G r v
      = fun a => expect (Games.condOnLeft (srcE Pg) v)
          (fun e => gFun Pg ρ G r e a) := rfl

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- `g_{u,v}` **is** the restriction `g_u|_π` that Lemma 3.1 talks about. -/
theorem gFun_eq_restrict (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) {e : Ω}
    (he : IsDToOne 2 (Pg.proj e)) :
    gFun Pg ρ G r e
      = restrict (longCodeNoise (q := m) (ρ : ℝ) (fiberFun G (Pg.right e) r))
          ⟨Pg.proj e, he⟩ := rfl

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- `g_{u,v}` is `[0,1]`-valued. -/
theorem gFun_mem_Icc (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (hρ : ρ ≤ 1) (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (e : Ω)
    (a : LongCodePoint m n) : gFun Pg ρ G r e a ∈ Set.Icc (0 : ℝ) 1 :=
  longCodeNoise_mem_Icc (ρ := (ρ : ℝ)) (ρ.coe_nonneg) (by exact_mod_cast hρ) _
    (fun z => fiberFun_mem_Icc G (Pg.right e) r z) _

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- Every influence of `g_{u,v}` lies in `[0,1]`: it is at most the variance of a `[0,1]`-valued
function. -/
theorem longCodeInfluence_gFun_mem_Icc (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1) (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (e : Ω)
    (j : Fin n) : longCodeInfluence (q := m) (gFun Pg ρ G r e) j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨longCodeInfluence_nonneg _ _,
    le_trans (longCodeInfluence_le_variance _ _)
      (longCodeVariance_le_one _ (fun z => gFun_mem_Icc Pg ρ hρ G r e z))⟩

omit [DecidableEq L] [DecidableEq Ω] in
/-- **`TR19-141` §5.2: "for at least a `δ/2` fraction of neighbours `u ∈ L` of `v` we have
`I_{ρ(v)}[g_{u,v}] ≥ δ/2`".**

Proof: `I_j` is convex (`longCodeInfluence_expect_le`) so `δ ≤ I_j[h_v] ≤ E_u I_j[g_{u,v}]`, and
Markov (`prob_ge_of_expect`) converts the mean bound into a mass bound. -/
theorem prob_influential_gFun (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (hρ : ρ ≤ 1) (G : L × LongCodePoint m (2 * n) → ZMod m) (r : ZMod m) (v : R) (j : Fin n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hinf : δ ≤ longCodeInfluence (q := m) (hFun Pg ρ G r v) j) :
    δ / 2 ≤ (Games.condOnLeft (srcE Pg) v).prob
      (fun e => δ / 2 ≤ longCodeInfluence (q := m) (gFun Pg ρ G r e) j) := by
  classical
  have hconv : longCodeInfluence (q := m) (hFun Pg ρ G r v) j
      ≤ expect (Games.condOnLeft (srcE Pg) v)
          (fun e => longCodeInfluence (q := m) (gFun Pg ρ G r e) j) :=
    longCodeInfluence_expect_le (Games.condOnLeft (srcE Pg) v) (gFun Pg ρ G r) j
  have hmk := prob_ge_of_expect (Games.condOnLeft (srcE Pg) v)
    (fun e => longCodeInfluence (q := m) (gFun Pg ρ G r e) j)
    (fun e => longCodeInfluence_gFun_mem_Icc Pg ρ hρ G r e j) (t := δ / 2) (by linarith)
  linarith

universe w

/-- **`TR19-141` Theorem 2.6 (majority is stablest), in the `Z_m` long-code setting, together with
§5.2's choice of the alphabet size.**

For every target `ε > 0` and every correlation `ρ < 1` there are an alphabet size `m = k+2` and an
influence bound `δ > 0` such that: two `[0,1]`-valued functions on `[m]^N`, both of mean `1/m`,
whose noise stability `⟨f, T_ρ g⟩` is at least `ε/(2m)`, cannot both have all influences below
`δ`.

`ρ < 1` is **necessary**: at `ρ = 1` the stability `⟨f, T_1 g⟩` is just `E[f g]`, and for
`f = g` a symmetric `[0,1]`-valued threshold function of mean `1/m` it tends to `1/m`, which
exceeds `ε/(2m)` when `ε < 2`, while every influence tends to `0` as `N → ∞`.  `ugTest_rho_one_diag_wins` exhibits the resulting failure of
soundness for the test. -/
theorem exists_alphabet_influence_bound (ε ρ : ℝ) (hε : 0 < ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∀ f g : LongCodeRealFunc (k + 2) N,
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) → (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) →
        Probability.avg f = 1 / ((k + 2 : ℕ) : ℝ) → Probability.avg g = 1 / ((k + 2 : ℕ) : ℝ) →
        ε / (2 * ((k + 2 : ℕ) : ℝ))
            ≤ longCodeInner (q := k + 2) f (longCodeNoise (q := k + 2) ρ g) →
        (∃ j : Fin N, δ ≤ longCodeInfluence (q := k + 2) f j) ∨
          (∃ j : Fin N, δ ≤ longCodeInfluence (q := k + 2) g j) :=
  exists_alphabet_influence_bound_aux ε ρ hε hρ0 hρ1

/-- **`TR19-141` §5.2, from the acceptance probability to an influential coordinate of `h_v`.**

For every `ε > 0` there are an alphabet size `m = k+2`, a correlation `1 - ε ≤ ρ < 1` and an
influence bound `δ > 0` such that on every source instance, an assignment of `ugTest Pg ρ` of value
at least `ε` produces a fibre index `r` for which the set of right vertices `v` whose `h_v` (on one
of the two sides) has a `δ`-influential coordinate has mass at least `ε/(2m)`.

Proved from `exists_fiber_prob_stable` (equation (8)), `avg_hFun` (`E[h_v] = 1/m`),
`hFun_mem_Icc` and Theorem 2.6 in the form `exists_alphabet_influence_bound`. -/
theorem exists_fiber_prob_influential (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∃ ρ : NNReal, ∃ hρ : ρ ≤ 1, ρ < 1 ∧ 1 - (ρ : ℝ) ≤ ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {L' R' Ω' : Type w} [Fintype L'] [Fintype R'] [Fintype Ω']
        [DecidableEq L'] [DecidableEq R'] [DecidableEq Ω'] {n' : ℕ}
        (Pg : EdgeProjectionGame R' L' (Fin n') (Fin (2 * n')) Ω'), 0 < n' →
        ∀ F : Strategy (L' × LongCodePoint (k + 2) (2 * n'))
            (L' × LongCodePoint (k + 2) (2 * n')) (ZMod (k + 2)) (ZMod (k + 2)),
          ε ≤ (ugTest (m := k + 2) Pg ρ hρ).winProb F →
            ∃ r : ZMod (k + 2), ε / (2 * ((k + 2 : ℕ) : ℝ))
              ≤ (Games.qLeft (srcE Pg)).prob (fun v =>
                  (∃ j : Fin n', δ ≤ longCodeInfluence (q := k + 2) (hFun Pg ρ F.1 r v) j) ∨
                  (∃ j : Fin n', δ ≤ longCodeInfluence (q := k + 2) (hFun Pg ρ F.2 r v) j)) := by
  classical
  have hmin : (0 : ℝ) < min ε 1 := lt_min hε one_pos
  have hmin1 : min ε 1 ≤ 1 := min_le_right _ _
  have hmine : min ε 1 ≤ ε := min_le_left _ _
  set ρ : NNReal := ⟨1 - min ε 1 / 2, by linarith⟩ with hρdef
  have hcoe : (ρ : ℝ) = 1 - min ε 1 / 2 := rfl
  have hρ : ρ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]; linarith
  have hρlt : ρ < 1 := by
    rw [← NNReal.coe_lt_coe, hcoe, NNReal.coe_one]; linarith
  have hρε : 1 - (ρ : ℝ) ≤ ε := by rw [hcoe]; linarith
  -- the alphabet size and the influence bound come from Theorem 2.6
  -- (`exists_alphabet_influence_bound`)
  obtain ⟨k, δ, hδ, hMIST⟩ := exists_alphabet_influence_bound ε (ρ : ℝ) hε
    (by rw [hcoe]; linarith) (by rw [hcoe]; linarith)
  refine ⟨k, ρ, hρ, hρlt, hρε, δ, hδ, ?_⟩
  intro L' R' Ω' _ _ _ _ _ _ n' Pg hn F hF
  obtain ⟨r, hr⟩ := exists_fiber_prob_stable (m := k + 2) Pg ρ hρ F hε.le hF
  refine ⟨r, le_trans hr (prob_mono _ _ _ fun v hv => ?_)⟩
  exact hMIST n' _ _ (fun z => hFun_mem_Icc Pg ρ hρ F.1 r v z)
    (fun z => hFun_mem_Icc Pg ρ hρ F.2 r v z)
    (avg_hFun hn Pg ρ F.1 r v) (avg_hFun hn Pg ρ F.2 r v) hv

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- Two events that agree on the support of `μ` have the same probability. -/
theorem prob_congr_of_support {α : Type*} [Fintype α] (μ : Probability.FDist α)
    (S T : α → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ a, μ.p a ≠ 0 → (S a ↔ T a)) : μ.prob S = μ.prob T := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : μ.p a = 0
  · simp [hp]
  · by_cases hS : S a
    · rw [ite_eq_left hS, ite_eq_left ((h a hp).1 hS)]
    · rw [ite_eq_right hS, ite_eq_right fun hT => hS ((h a hp).2 hT)]

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Subadditivity of `FDist.prob`.** -/
theorem prob_or_le {α : Type*} [Fintype α] (μ : Probability.FDist α) (E E' : α → Prop)
    [DecidablePred E] [DecidablePred E'] :
    μ.prob (fun a => E a ∨ E' a) ≤ μ.prob E + μ.prob E' := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : (0 : ℝ) ≤ (μ.p a : ℝ) := (μ.p a).coe_nonneg
  by_cases h : E a
  · rw [ite_eq_left (Or.inl h), ite_eq_left h]
    by_cases h' : E' a
    · rw [ite_eq_left h']; linarith
    · rw [ite_eq_right h']; linarith
  · by_cases h' : E' a
    · rw [ite_eq_left (Or.inr h'), ite_eq_right h, ite_eq_left h']; linarith
    · rw [ite_eq_right (fun hc => hc.elim h h'), ite_eq_right h, ite_eq_right h']; linarith

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- The elementary bound `Pr[A] - Pr[B] ≤ Pr[A ∧ ¬B]`. -/
theorem prob_sub_le_and_not {α : Type*} [Fintype α] (μ : Probability.FDist α)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    μ.prob A - μ.prob B ≤ μ.prob (fun a => A a ∧ ¬ B a) := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : (0 : ℝ) ≤ (μ.p a : ℝ) := (μ.p a).coe_nonneg
  by_cases hA : A a
  · by_cases hB : B a
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_right (fun h : A a ∧ ¬ B a => h.2 hB)]; linarith
    · rw [ite_eq_left hA, ite_eq_right hB, ite_eq_left (⟨hA, hB⟩ : A a ∧ ¬ B a)]; linarith
  · rw [ite_eq_right hA, ite_eq_right (fun h : A a ∧ ¬ B a => hA h.1)]
    by_cases hB : B a
    · rw [ite_eq_left hB]; linarith
    · rw [ite_eq_right hB]; linarith

omit [Fintype L] [Fintype R] [Fintype Ω] [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- **Markov, the other way round.**  A nonnegative `f` bounded below by `c` on an event has
expectation at least `c` times the mass of that event. -/
theorem expect_ge_mul_prob {α : Type*} [Fintype α] (μ : Probability.FDist α) (f : α → ℝ)
    (E : α → Prop) [DecidablePred E] {c : ℝ} (hf : ∀ a, 0 ≤ f a)
    (hfE : ∀ a, E a → c ≤ f a) : c * μ.prob E ≤ expect μ f := by
  classical
  rw [prob_eq_sum, Finset.mul_sum]
  unfold expect
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : (0 : ℝ) ≤ (μ.p a : ℝ) := (μ.p a).coe_nonneg
  by_cases h : E a
  · rw [ite_eq_left h]
    nlinarith [hfE a h]
  · rw [ite_eq_right h]
    nlinarith [hf a]

export Games (condOnLeft_eq_zero_of_ne prob_chain_left)

omit [DecidableEq L] [DecidableEq Ω] in
/-- Step (h), specialized to the source game. -/
theorem prob_chain_src (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (V : R → Prop)
    [DecidablePred V] (S : R → Ω → Prop) [∀ v, DecidablePred (S v)] {c : ℝ}
    (hcond : ∀ v, V v → c ≤ (Games.condOnLeft (srcE Pg) v).prob (S v)) :
    c * (Games.qLeft (srcE Pg)).prob V
      ≤ Pg.q.prob (fun ω => V (Pg.left ω) ∧ S (Pg.left ω) ω) :=
  prob_chain_left (srcE Pg) V S hcond

omit [DecidableEq R] [DecidableEq Ω] in
/-- **Richness, unwound.**  Conditioned on the left endpoint being `u`, the constraint map of a
random edge is *uniformly distributed* over `S_{2n,n}`: the probability of any set `Q` of 2-to-1
maps is `|Q| / |S_{2n,n}|`.

`IsRichE` gives only that any two 2-to-1 maps are equally likely; the hypothesis
`∀ ω, IsDToOne 2 (Pg.proj ω)` is what says the law is *supported* on `S_{2n,n}`, and the two
together pin it down. -/
theorem prob_proj_of_isRichE (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (h2 : ∀ ω, IsDToOne 2 (Pg.proj ω)) (hrich : IsRichE Pg) (u : L)
    (Q : TwoToOne (Fin (2 * n)) (Fin n) → Prop) [DecidablePred Q] :
    (Games.condOnRight (srcE Pg) u).prob
        (fun ω => Q (⟨Pg.proj ω, h2 ω⟩ : TwoToOne (Fin (2 * n)) (Fin n)))
      = ((Finset.univ.filter Q).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
  classical
  set μ := Games.condOnRight (srcE Pg) u with hμ
  set Pi : Ω → TwoToOne (Fin (2 * n)) (Fin n) := fun ω => ⟨Pg.proj ω, h2 ω⟩ with hPi
  have hmap : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
      (((μ.map Pi).p π : ℝ)) = μ.prob (fun ω => Pi ω = π) := by
    intro π
    rw [Probability.FDist.map_apply]
    rfl
  have hval1 : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
      μ.prob (fun ω => Pi ω = π) = μ.prob (fun ω => Pg.proj ω = π.1) := by
    intro π
    refine prob_congr_of_support _ _ _ fun ω _ => ?_
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hall : ∀ π₁ π₂ : TwoToOne (Fin (2 * n)) (Fin n),
      μ.prob (fun ω => Pi ω = π₁) = μ.prob (fun ω => Pi ω = π₂) := by
    intro π₁ π₂
    rw [hval1, hval1]
    unfold Probability.FDist.prob
    rw [hrich u π₁ π₂]
  have hsum : (∑ π : TwoToOne (Fin (2 * n)) (Fin n), μ.prob (fun ω => Pi ω = π)) = 1 := by
    rw [← sum_coe_mass (μ.map Pi)]
    exact Finset.sum_congr rfl fun π _ => (hmap π).symm
  have hcardpos : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    have : 0 < Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨π₀⟩ : Nonempty (TwoToOne (Fin (2 * n)) (Fin n)) := inferInstance
  have hconst : (∑ π : TwoToOne (Fin (2 * n)) (Fin n), μ.prob (fun ω => Pi ω = π))
      = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * μ.prob (fun ω => Pi ω = π₀) := by
    rw [Finset.sum_congr rfl (fun π _ => hall π π₀), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hconst] at hsum
  have hval : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
      μ.prob (fun ω => Pi ω = π)
        = 1 / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    intro π
    rw [hall π π₀]
    field_simp
    linarith [hsum]
  have hfinal : μ.prob (fun ω => Q (Pi ω))
      = ∑ π ∈ Finset.univ.filter Q, μ.prob (fun ω => Pi ω = π) := by
    have h1 : μ.prob (fun ω => Q (Pi ω)) = (μ.map Pi).prob Q :=
      (Probability.FDist.prob_map_preimage μ Pi Q).symm
    rw [h1, prob_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : Q π
    · rw [ite_eq_left h, ite_eq_left h, hmap]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hfinal, Finset.sum_congr rfl (fun π _ => hval π), Finset.sum_const, nsmul_eq_mul]
  ring

omit [DecidableEq R] [DecidableEq Ω] in
/-- **Lemma 3.1, delivered at the level of source edges.**  If for every left vertex `u` the
uniform fraction of bad 2-to-1 maps is at most `ζ`, then the edge law gives the bad event mass at
most `ζ`.

This is the one place where richness is used. -/
theorem prob_bad_le_of_isRichE (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (h2 : ∀ ω, IsDToOne 2 (Pg.proj ω)) (hrich : IsRichE Pg)
    (Bad : L → TwoToOne (Fin (2 * n)) (Fin n) → Prop) [∀ u, DecidablePred (Bad u)] {ζ : ℝ}
    (hζ : ∀ u : L, ((Finset.univ.filter (Bad u)).card : ℝ)
        / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ) :
    Pg.q.prob (fun ω => Bad (Pg.right ω) (⟨Pg.proj ω, h2 ω⟩ : TwoToOne (Fin (2 * n)) (Fin n)))
      ≤ ζ := by
  classical
  have hrw : Pg.q.prob
        (fun ω => Bad (Pg.right ω) (⟨Pg.proj ω, h2 ω⟩ : TwoToOne (Fin (2 * n)) (Fin n)))
      = ∑ u : L, (((Games.qRight (srcE Pg)).p u : ℝ)) *
          (Games.condOnRight (srcE Pg) u).prob
            (fun ω => Bad (Pg.right ω) (⟨Pg.proj ω, h2 ω⟩ : TwoToOne (Fin (2 * n)) (Fin n))) := by
    conv_lhs => rw [show Pg.q = (srcE Pg).q from rfl, ← Games.bind_condOnRight (srcE Pg)]
    exact Probability.FDist.prob_bind _ _ _
  rw [hrw]
  have hterm : ∀ u : L, (((Games.qRight (srcE Pg)).p u : ℝ)) *
      (Games.condOnRight (srcE Pg) u).prob
        (fun ω => Bad (Pg.right ω) (⟨Pg.proj ω, h2 ω⟩ : TwoToOne (Fin (2 * n)) (Fin n)))
      ≤ (((Games.qRight (srcE Pg)).p u : ℝ)) * ζ := by
    intro u
    by_cases hz : (srcE Pg).q.probNNReal (fun ω => (srcE Pg).right ω = u) = 0
    · have hzz : (((Games.qRight (srcE Pg)).p u : ℝ)) = 0 := by
        rw [Games.qRight_apply, hz]; norm_num
      rw [hzz, zero_mul, zero_mul]
    · have heq : (Games.condOnRight (srcE Pg) u).prob
          (fun ω => Bad (Pg.right ω) (⟨Pg.proj ω, h2 ω⟩ : TwoToOne (Fin (2 * n)) (Fin n)))
          = (Games.condOnRight (srcE Pg) u).prob
            (fun ω => Bad u (⟨Pg.proj ω, h2 ω⟩ : TwoToOne (Fin (2 * n)) (Fin n))) := by
        refine prob_congr_of_support _ _ _ fun ω hω => ?_
        have hru : Pg.right ω = u := by
          by_contra hne
          exact hω (by
            rw [Games.condOnRight_apply_of_ne_zero (srcE Pg) hz,
              ite_eq_right (show ¬ (srcE Pg).right ω = u from hne)])
        rw [hru]
      rw [heq, prob_proj_of_isRichE Pg h2 hrich u (Bad u)]
      exact mul_le_mul_of_nonneg_left (hζ u) (NNReal.coe_nonneg _)
  refine le_trans (Finset.sum_le_sum fun u _ => hterm u) ?_
  rw [← Finset.sum_mul, sum_coe_mass, one_mul]

omit [DecidableEq R] [DecidableEq Ω] in
/-- **Derandomizing the list decoding.**  For any labelling `σ₁` of the right vertices and any
family of candidate lists `Λ u ⊆ Σ_L`, some labelling `σ₂` of the left vertices does at least as
well as picking a uniformly random member of `Λ u`. -/
theorem exists_strategy_ge_expect_decode (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (hn : 0 < n) (σ₁ : R → Fin n) (Λ : L → Finset (Fin (2 * n))) :
    ∃ σ₂ : L → Fin (2 * n),
      expect Pg.q (fun ω =>
          ((((Λ (Pg.right ω)).filter fun i => Pg.proj ω i = σ₁ (Pg.left ω)).card : ℝ))
            / (((Λ (Pg.right ω)).card : ℝ)))
        ≤ Pg.winProb (σ₁, σ₂) := by
  classical
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨σ₂, _, hσ₂⟩ := (srcE Pg).exists_right_reply_ge_list_average σ₁ Λ
  refine ⟨σ₂, ?_⟩
  rw [winProb_srcE] at hσ₂
  refine le_trans (le_of_eq ?_) hσ₂
  unfold expect
  refine Finset.sum_congr rfl fun e _ => ?_
  apply congrArg (fun card : ℕ =>
    (Pg.q.p e : ℝ) * ((card : ℝ) / ((Λ (Pg.right e)).card : ℝ)))
  apply congrArg (Finset.card : Finset (Fin (2 * n)) → ℕ)
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ => eq_comm

omit [DecidableEq L] [DecidableEq R] [DecidableEq Ω] in
/-- A projection game with left alphabet `[n]`, `0 < n`, has value at least `1/n`. -/
theorem exists_strategy_winProb_ge_inv (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (hn : 0 < n) :
    ∃ σ : Strategy R L (Fin n) (Fin (2 * n)), 1 / (n : ℝ) ≤ Pg.winProb σ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b : Fin (2 * n) := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := Pg.exists_constant_left_reply_ge_inv_card (fun _ => b)
  exact ⟨(fun _ => a, fun _ => b), by simpa only [Fintype.card_fin] using ha⟩

/-!
The argument for Section 5.2 uses the identities above to write test
acceptance as an average of noise inner products. The influence step
extracts a positive mass of source edges with a shared influential
coordinate (see `UniqueGames.RichGames.InfluentialEdges`). To derive full
soundness, one still needs the large-alphabet restriction estimate from
Section 4 to turn those coordinates into decoding lists. The lower bound
`exists_strategy_winProb_ge_inv` covers bounded source alphabets when the
source soundness threshold is chosen below the reciprocal of that bound.
-/

/-- The test `ugTest Pg ρ hρ`, as a `UniqueGames.DKKMS.WeightedGame` (via
`Games.toWeightedGame`). -/
def ugTestWeighted (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω) (ρ : NNReal)
    (hρ : ρ ≤ 1) :
    DKKMS.WeightedGame (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (Tape Ω n m) (fun _ => ZMod m) (fun _ => ZMod m) :=
  Games.toWeightedGame (ugTest Pg ρ hρ)

omit [DecidableEq L] [DecidableEq Ω] in
/-- `ugTestWeighted` has the value of `ugTest`: the value of the weighted game at the transported
assignment equals the acceptance probability of the strategy. -/
theorem ugTestWeighted_value (Pg : EdgeProjectionGame R L (Fin n) (Fin (2 * n)) Ω)
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (σ : Strategy (L × LongCodePoint m (2 * n)) (L × LongCodePoint m (2 * n))
      (ZMod m) (ZMod m)) :
    (ugTestWeighted Pg ρ hρ).value
        (Games.toWeightedAssignment (ugTest Pg ρ hρ) σ)
      = (ugTest Pg ρ hρ).winProb σ :=
  Games.value_toWeightedGame _ _

end

end UniqueGames.RichGames
