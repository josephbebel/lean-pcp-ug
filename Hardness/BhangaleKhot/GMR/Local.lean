import Hardness.BhangaleKhot.GMR.MaxAcyclic
import Hardness.BhangaleKhot.GMR.Noise
import Hardness.BhangaleKhot.GMR.Dyadic

/-!
# GMR08 soundness at one left vertex: the local test, rounding (Lemma 6.4), coarsening loss

References are to Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard* (GMR08).
Fix a left vertex `u` of the Unique Game.  Its contribution to the reduction `𝒢` is an average,
over two edges `e₁, e₂` at `u` drawn from the conditional edge distribution `wE`, over an edge
`p = (a, b)` of the gadget `H` and over the per-coordinate seed `ω`, of the indicator that the
ordering `O` puts `(v₁, x̃ ∘ π₁)` before `(v₂, ỹ ∘ π₂)`.  This file works with that *local test*
`testE` for an abstract finite edge set `E` with weights `wE`, and proves the two estimates from
which `Hardness.BhangaleKhot.GMR.local_bound` (in `Hardness.BhangaleKhot.GMR.Coarsen`) derives the
per-vertex soundness statement of GMR08 Theorem 7.5:

> if no coordinate is "decodable" at `u` (see `Sdec`), then the local value is at most
> `½ + η + ½ ((2/t)^c + t ε'')`.

The proof is GMR08's, with one simplification: the gadget's SDP solution is *integral* (a
distribution `𝒟` over orderings), so GMR08 Lemma 6.4 (`Val_t(O*) ≤ Val_t(G) + o(1)`) holds
exactly, with no invariance principle: running the test on all vertices of `H` at once with
independent per-vertex noise and edges is a random `t`-ordering of `H` whose expected value is the
test value (`testE_rounding_le`).  The only analytic input is GMR08 Lemma 3.4
(`noisy_stab_bound`), used for the coarsening loss of Lemma 6.3.

* `testE` — the local test, as a weighted sum over `(e₁, e₂, p, ω)`.
* `seed_noise` / `seed_uniform` — the perturbation is the noise operator `T_{1-ε}`, and the
  coordinates `x = (O_k a)_k` are uniform.
* `testE_rounding_le` — GMR08 Lemma 6.4 for integral gadgets: `≤ Val_t(H)`.
* `testE_collision_le` — the coarsening loss: `Σ_i ‖T_{1-ε} F^i‖²`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.GMR

open Finset UniqueGames UniqueGames UniqueGames.RichGames UniqueGames Hardness.BhangaleKhot.MaxAcyclic UniqueGames

/-! ## Product-weight marginals -/

/-- **Two-coordinate marginal** of a product weight, for an arbitrary function of the two
coordinates. -/
theorem sum_pi_pair {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (w : S → ℝ) (hw : ∑ s, w s = 1) {a b : ι} (hab : a ≠ b) (Φ : S → S → ℝ) :
    ∑ f : ι → S, (∏ i, w (f i)) * Φ (f a) (f b) = ∑ s, ∑ s', w s * w s' * Φ s s' := by
  have hΦ : ∀ f : ι → S, Φ (f a) (f b) = ∑ s, ∑ s', Φ s s' *
      ((if f a = s then (1 : ℝ) else 0) * (if f b = s' then 1 else 0)) := by
    intro f
    rw [Finset.sum_eq_single (f a)]
    · rw [Finset.sum_eq_single (f b)]
      · simp
      · intro s' _ hs'; rw [if_neg (Ne.symm hs')]; simp
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [if_neg (Ne.symm hs)]; simp
    · simp
  simp_rw [hΦ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have h2 := sum_pi_marg2 w hw hab (fun x => if x = s then (1 : ℝ) else 0)
    (fun x => if x = s' then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  calc ∑ f : ι → S, (∏ i, w (f i)) * (Φ s s' *
        ((if f a = s then (1 : ℝ) else 0) * (if f b = s' then 1 else 0)))
      = Φ s s' * ∑ f : ι → S, (∏ i, w (f i)) *
        ((if f a = s then (1 : ℝ) else 0) * (if f b = s' then 1 else 0)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    _ = _ := by
        rw [show (∑ f : ι → S, (∏ i, w (f i)) *
            ((if f a = s then (1 : ℝ) else 0) * (if f b = s' then 1 else 0)))
            = w s * w s' by
          rw [← h2]
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs <;> simp]
        ring

/-- Reorder a four-fold sum: bring the third index to the front. -/
theorem reorder4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (G : A → B → C → D → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ c, ∑ a, ∑ b, ∑ d, G a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ a, ∑ c, ∑ b, ∑ d, G a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Reorder a three-fold sum: bring the last index to the front. -/
theorem reorder3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (G : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ a, ∑ b, G a b c := by
  calc ∑ a, ∑ b, ∑ c, G a b c = ∑ a, ∑ c, ∑ b, G a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A function of a point, written through coordinatewise indicators. -/
theorem fun_eq_sum_prod_ite {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (Φ : (ι → S) → ℝ) (w : ι → S) :
    Φ w = ∑ y : ι → S, (∏ k, if w k = y k then (1 : ℝ) else 0) * Φ y := by
  rw [Finset.sum_eq_single w]
  · simp
  · intro y _ hy
    have : ∃ k, w k ≠ y k := by
      by_contra h
      push_neg at h
      exact hy (funext h).symm
    obtain ⟨k, hk⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk), zero_mul]
  · simp

/-! ## The seed -/

variable {n : ℕ} {η : ℝ} {t : ℕ} (g : GMRGadget (n + 1) η t) {L : ℕ}

/-- The seed vector, split into its three components. -/
def seedSplit : (Fin L → Seed (n + 1)) ≃ (Fin L → (Fin (n + 1) → Fin (n + 1))) ×
    (Fin L → Option (Fin (n + 1))) × (Fin L → Option (Fin (n + 1))) where
  toFun ω := (fun k => (ω k).1, fun k => (ω k).2.1, fun k => (ω k).2.2)
  invFun x := fun k => (x.1 k, x.2.1 k, x.2.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_seed_split (F : (Fin L → Seed (n + 1)) → ℝ) :
    ∑ ω, F ω = ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), ∑ r : Fin L → Option (Fin (n + 1)),
      ∑ r' : Fin L → Option (Fin (n + 1)), F (fun k => (O k, r k, r' k)) := by
  rw [← Fintype.sum_equiv (seedSplit (n := n) (L := L)).symm _ F (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The perturbed `x`-vector `x̃ = (xOf p (ω k))_k`. -/
def xt (p : Fin (n + 1) × Fin (n + 1)) (ω : Fin L → Seed (n + 1)) : Fin L → Fin (n + 1) :=
  fun k => xOf p (ω k)

/-- The perturbed `y`-vector `ỹ = (yOf p (ω k))_k`. -/
def yt (p : Fin (n + 1) × Fin (n + 1)) (ω : Fin L → Seed (n + 1)) : Fin L → Fin (n + 1) :=
  fun k => yOf p (ω k)

/-- **The perturbation is the noise operator** `T_{1-ε}`. -/
theorem seed_noise (ε : ℝ) (Φ : (Fin L → Fin (n + 1)) → ℝ) (z : Fin L → Fin (n + 1)) :
    ∑ r : Fin L → Option (Fin (n + 1)), (∏ k, noiseW (n + 1) ε (r k)) *
        Φ (fun k => (r k).getD (z k))
      = longCodeNoise (q := n + 1) (1 - ε) Φ z := by
  unfold longCodeNoise longCodeKernel
  have hΦ : ∀ r : Fin L → Option (Fin (n + 1)), Φ (fun k => (r k).getD (z k))
      = ∑ y : Fin L → Fin (n + 1), (∏ k, if (r k).getD (z k) = y k then (1 : ℝ) else 0) * Φ y :=
    fun r => fun_eq_sum_prod_ite Φ _
  simp_rw [hΦ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := sum_pi_prod_mul_prod (ι := Fin L) (noiseW (n + 1) ε)
    (fun k s => if s.getD (z k) = y k then (1 : ℝ) else 0)
  calc ∑ r : Fin L → Option (Fin (n + 1)), (∏ k, noiseW (n + 1) ε (r k)) *
        ((∏ k, if (r k).getD (z k) = y k then (1 : ℝ) else 0) * Φ y)
      = (∑ r : Fin L → Option (Fin (n + 1)), (∏ k, noiseW (n + 1) ε (r k)) *
        ∏ k, if (r k).getD (z k) = y k then (1 : ℝ) else 0) * Φ y := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by
        rw [h]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [sum_noiseW_getD]
        unfold longCodeCoordKernel
        split_ifs with h1 h2 h2
        · ring
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · ring

/-- **Uniform coordinates**: `x = (O_k a)_k` with `O_k ∼ 𝒟` i.i.d. is uniform. -/
theorem seed_uniform (Ψ : (Fin L → Fin (n + 1)) → ℝ) (a : Fin (n + 1)) :
    ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) * Ψ (fun k => O k a)
      = (∑ y, Ψ y) / ((n + 1 : ℕ) : ℝ) ^ L := by
  have hΨ : ∀ O : Fin L → (Fin (n + 1) → Fin (n + 1)), Ψ (fun k => O k a)
      = ∑ y : Fin L → Fin (n + 1), (∏ k, if O k a = y k then (1 : ℝ) else 0) * Ψ y :=
    fun O => fun_eq_sum_prod_ite Ψ _
  simp_rw [hΨ, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := sum_pi_prod_mul_prod (ι := Fin L) g.dw
    (fun k O => if O a = y k then (1 : ℝ) else 0)
  calc ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
        ((∏ k, if O k a = y k then (1 : ℝ) else 0) * Ψ y)
      = (∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
        ∏ k, if O k a = y k then (1 : ℝ) else 0) * Ψ y := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by
        rw [h]
        simp only [g.uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [div_pow, one_pow]
        ring

/-! ## The local test -/

variable {B : Type*} {E : Type*} [Fintype E] (wE : E → ℝ)

/-- The index of the local test: two edges at `u`, an edge of `H`, and the seed. -/
abbrev TIdx (E : Type*) (n L : ℕ) :=
  E × E × (Fin (n + 1) × Fin (n + 1)) × (Fin L → Seed (n + 1))

/-- The weight of a local test outcome. -/
def tw (ε : ℝ) (q : TIdx E n L) : ℝ :=
  wE q.1 * wE q.2.1 * g.hw q.2.2.1 * ∏ i, seedW g ε (q.2.2.2 i)

/-- **The local test** `E_{e₁,e₂,p,ω}[Ψ(e₁, e₂, x̃, ỹ)]`. -/
def testE (ε : ℝ) (Ψ : E → E → (Fin L → Fin (n + 1)) → (Fin L → Fin (n + 1)) → ℝ) : ℝ :=
  ∑ q : TIdx E n L, tw g wE ε q * Ψ q.1 q.2.1 (xt q.2.2.1 q.2.2.2) (yt q.2.2.1 q.2.2.2)

theorem tw_nonneg (hw0 : ∀ e, 0 ≤ wE e) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (q : TIdx E n L) :
    0 ≤ tw g wE ε q :=
  mul_nonneg (mul_nonneg (mul_nonneg (hw0 _) (hw0 _)) (g.hw_nonneg _))
    (Finset.prod_nonneg fun i _ => seedW_nonneg g h0 h1 _)

theorem testE_mono (hw0 : ∀ e, 0 ≤ wE e) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {Ψ Ψ' : E → E → (Fin L → Fin (n + 1)) → (Fin L → Fin (n + 1)) → ℝ}
    (h : ∀ e₁ e₂ x y, Ψ e₁ e₂ x y ≤ Ψ' e₁ e₂ x y) : testE g wE ε Ψ ≤ testE g wE ε Ψ' :=
  Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h _ _ _ _) (tw_nonneg g wE hw0 h0 h1 q)

theorem testE_add_smul (ε c : ℝ)
    (Ψ Ψ' : E → E → (Fin L → Fin (n + 1)) → (Fin L → Fin (n + 1)) → ℝ) :
    testE g wE ε (fun e₁ e₂ x y => Ψ e₁ e₂ x y + c * Ψ' e₁ e₂ x y)
      = testE g wE ε Ψ + c * testE g wE ε Ψ' := by
  unfold testE
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The local test in nested form. -/
theorem testE_eq (ε : ℝ) (Ψ : E → E → (Fin L → Fin (n + 1)) → (Fin L → Fin (n + 1)) → ℝ) :
    testE g wE ε Ψ = ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * ∑ p, g.hw p *
      ∑ ω : Fin L → Seed (n + 1), (∏ i, seedW g ε (ω i)) * Ψ e₁ e₂ (xt p ω) (yt p ω) := by
  unfold testE tw
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ω _ => by ring

/-- The seed sum of a product `Φ(x̃) Ψ(ỹ)` is `E_O[(T Φ)(x) (T Ψ)(y)]`. -/
theorem seed_prod (ε : ℝ) (p : Fin (n + 1) × Fin (n + 1)) (Φ Ψ : (Fin L → Fin (n + 1)) → ℝ) :
    ∑ ω : Fin L → Seed (n + 1), (∏ i, seedW g ε (ω i)) * (Φ (xt p ω) * Ψ (yt p ω))
      = ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
          (longCodeNoise (q := n + 1) (1 - ε) Φ (fun k => O k p.1) *
            longCodeNoise (q := n + 1) (1 - ε) Ψ (fun k => O k p.2)) := by
  rw [sum_seed_split]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← seed_noise ε Φ, ← seed_noise ε Ψ, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have hx : xt p (fun k => (O k, r k, r' k)) = fun k => (r k).getD (O k p.1) := rfl
  have hy : yt p (fun k => (O k, r k, r' k)) = fun k => (r' k).getD (O k p.2) := rfl
  rw [hx, hy]
  simp only [seedW, Finset.prod_mul_distrib]
  ring

/-- **The coarsening loss**: `Σ_p w_p E_ω[Φ(x̃) Φ(ỹ)] ≤ ‖T_{1-ε} Φ‖²`. -/
theorem seed_collision_le (ε : ℝ) (Φ : (Fin L → Fin (n + 1)) → ℝ) :
    ∑ p, g.hw p * ∑ ω : Fin L → Seed (n + 1), (∏ i, seedW g ε (ω i)) *
        (Φ (xt p ω) * Φ (yt p ω))
      ≤ (∑ z : Fin L → Fin (n + 1), longCodeNoise (q := n + 1) (1 - ε) Φ z ^ 2)
          / ((n + 1 : ℕ) : ℝ) ^ L := by
  set T := longCodeNoise (q := n + 1) (1 - ε) Φ
  have hp : ∀ p : Fin (n + 1) × Fin (n + 1), ∑ ω : Fin L → Seed (n + 1),
      (∏ i, seedW g ε (ω i)) * (Φ (xt p ω) * Φ (yt p ω))
        ≤ (∑ z : Fin L → Fin (n + 1), T z ^ 2) / ((n + 1 : ℕ) : ℝ) ^ L := by
    intro p
    rw [seed_prod]
    calc ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
          (T (fun k => O k p.1) * T (fun k => O k p.2))
        ≤ ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
          ((T (fun k => O k p.1) ^ 2 + T (fun k => O k p.2) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun O _ => mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun k _ => g.dw_nonneg _)
          nlinarith [sq_nonneg (T (fun k => O k p.1) - T (fun k => O k p.2))]
      _ = ((∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
            T (fun k => O k p.1) ^ 2) + ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)),
            (∏ k, g.dw (O k)) * T (fun k => O k p.2) ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun O _ => by ring
      _ = _ := by
          rw [seed_uniform g (fun x => T x ^ 2) p.1, seed_uniform g (fun x => T x ^ 2) p.2]
          ring
  calc _ ≤ ∑ p, g.hw p * ((∑ z : Fin L → Fin (n + 1), T z ^ 2) / ((n + 1 : ℕ) : ℝ) ^ L) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp p) (g.hw_nonneg p)
    _ = _ := by rw [← Finset.sum_mul, g.hw_total, one_mul]

/-! ## GMR08 Lemma 6.4 for integral gadgets: rounding to a `t`-ordering of `H` -/

/-- The payoff of the `t`-ordering problem: `[i < j] + ½ [i = j]`. -/
def pay {t : ℕ} (i j : Fin t) : ℝ := (if i < j then 1 else 0) + 1 / 2 * (if i = j then 1 else 0)

theorem pay_nonneg {t : ℕ} (i j : Fin t) : 0 ≤ pay i j := by
  unfold pay; split_ifs <;> norm_num

/-- The gadget DAG `H` as a weighted digraph. -/
def gH : WDigraph (Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) :=
  ⟨g.hw, Prod.fst, Prod.snd, g.hw_nonneg, g.hw_total⟩

theorem valOrd_gH (Y : Fin (n + 1) → Fin t) :
    (gH g).valOrd Y = ∑ p, g.hw p * pay (Y p.1) (Y p.2) := by
  unfold WDigraph.valOrd WDigraph.fwdMass WDigraph.tieMass gH pay
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The perturbed coordinates of vertex `v` of `H` in the global rounding experiment. -/
def gX (O : Fin L → (Fin (n + 1) → Fin (n + 1))) (r : Fin L → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : Fin L → Fin (n + 1) :=
  fun k => (r k).getD (O k v)

/-- **The global marginal**: running the local test at all vertices of `H` simultaneously (with
independent edges `f₁ v`, shared orderings `O`, and independent per-vertex perturbations `f₃ v`),
the pair of views at two *distinct* vertices `a ≠ b` has the law of the local test at `(a, b)`. -/
theorem global_marginal (hw1 : ∑ e, wE e = 1) (ε : ℝ) {a b : Fin (n + 1)} (hab : a ≠ b)
    (Ψ : E → E → (Fin L → Fin (n + 1)) → (Fin L → Fin (n + 1)) → ℝ) :
    ∑ f₁ : Fin (n + 1) → E, ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)),
      ∑ f₃ : Fin (n + 1) → (Fin L → Option (Fin (n + 1))),
        (∏ v, wE (f₁ v)) * ((∏ k, g.dw (O k)) * ∏ v, ∏ k, noiseW (n + 1) ε (f₃ v k)) *
          Ψ (f₁ a) (f₁ b) (gX O (f₃ a) a) (gX O (f₃ b) b)
      = ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * ∑ ω : Fin L → Seed (n + 1),
          (∏ i, seedW g ε (ω i)) * Ψ e₁ e₂ (xt (a, b) ω) (yt (a, b) ω) := by
  classical
  have hnw : ∑ r : Fin L → Option (Fin (n + 1)), ∏ k, noiseW (n + 1) ε (r k) = 1 :=
    sum_pi_prod _ (sum_noiseW (Nat.succ_ne_zero n) ε)
  -- the perturbations: only `f₃ a`, `f₃ b` matter
  have h3 : ∀ (f₁ : Fin (n + 1) → E) (O : Fin L → (Fin (n + 1) → Fin (n + 1))),
      ∑ f₃ : Fin (n + 1) → (Fin L → Option (Fin (n + 1))),
        (∏ v, wE (f₁ v)) * ((∏ k, g.dw (O k)) * ∏ v, ∏ k, noiseW (n + 1) ε (f₃ v k)) *
          Ψ (f₁ a) (f₁ b) (gX O (f₃ a) a) (gX O (f₃ b) b)
        = (∏ v, wE (f₁ v)) * ((∏ k, g.dw (O k)) *
            ∑ r : Fin L → Option (Fin (n + 1)), ∑ r' : Fin L → Option (Fin (n + 1)),
              (∏ k, noiseW (n + 1) ε (r k)) * (∏ k, noiseW (n + 1) ε (r' k)) *
                Ψ (f₁ a) (f₁ b) (gX O r a) (gX O r' b)) := by
    intro f₁ O
    rw [← sum_pi_pair (fun r : Fin L → Option (Fin (n + 1)) => ∏ k, noiseW (n + 1) ε (r k)) hnw
      hab (fun r r' => Ψ (f₁ a) (f₁ b) (gX O r a) (gX O r' b)), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f₃ _ => by ring
  simp_rw [h3]
  -- the edges: only `f₁ a`, `f₁ b` matter
  have h1 := sum_pi_pair wE hw1 hab (fun e₁ e₂ =>
    ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
      ∑ r : Fin L → Option (Fin (n + 1)), ∑ r' : Fin L → Option (Fin (n + 1)),
        (∏ k, noiseW (n + 1) ε (r k)) * (∏ k, noiseW (n + 1) ε (r' k)) *
          Ψ e₁ e₂ (gX O r a) (gX O r' b))
  calc ∑ f₁ : Fin (n + 1) → E, ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)),
        (∏ v, wE (f₁ v)) * ((∏ k, g.dw (O k)) *
          ∑ r : Fin L → Option (Fin (n + 1)), ∑ r' : Fin L → Option (Fin (n + 1)),
            (∏ k, noiseW (n + 1) ε (r k)) * (∏ k, noiseW (n + 1) ε (r' k)) *
              Ψ (f₁ a) (f₁ b) (gX O r a) (gX O r' b))
      = ∑ f₁ : Fin (n + 1) → E, (∏ v, wE (f₁ v)) *
          ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), (∏ k, g.dw (O k)) *
            ∑ r : Fin L → Option (Fin (n + 1)), ∑ r' : Fin L → Option (Fin (n + 1)),
              (∏ k, noiseW (n + 1) ε (r k)) * (∏ k, noiseW (n + 1) ε (r' k)) *
                Ψ (f₁ a) (f₁ b) (gX O r a) (gX O r' b) := by
        refine Finset.sum_congr rfl fun f₁ _ => ?_
        rw [Finset.mul_sum]
    _ = _ := by
        rw [h1]
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        congr 1
        rw [sum_seed_split]
        refine Finset.sum_congr rfl fun O _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        have hx : xt (a, b) (fun k => (O k, r k, r' k)) = gX O r a := rfl
        have hy : yt (a, b) (fun k => (O k, r k, r' k)) = gX O r' b := rfl
        rw [hx, hy]
        simp only [seedW, Finset.prod_mul_distrib]
        ring

/-- **GMR08 Lemma 6.4, exact for integral gadgets**: the local test of any
`β : E → [m]^L → [t]` under the payoff `pay` is at most `Val_t(H)`. -/
theorem testE_rounding_le (hw0 : ∀ e, 0 ≤ wE e) (hw1 : ∑ e, wE e = 1) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) (β : E → (Fin L → Fin (n + 1)) → Fin t) :
    testE g wE ε (fun e₁ e₂ x y => pay (β e₁ x) (β e₂ y)) ≤ (gH g).valT t := by
  classical
  -- the global experiment
  let W : (Fin (n + 1) → E) → (Fin L → (Fin (n + 1) → Fin (n + 1))) →
      (Fin (n + 1) → (Fin L → Option (Fin (n + 1)))) → ℝ := fun f₁ O f₃ =>
    (∏ v, wE (f₁ v)) * ((∏ k, g.dw (O k)) * ∏ v, ∏ k, noiseW (n + 1) ε (f₃ v k))
  let Y : (Fin (n + 1) → E) → (Fin L → (Fin (n + 1) → Fin (n + 1))) →
      (Fin (n + 1) → (Fin L → Option (Fin (n + 1)))) → Fin (n + 1) → Fin t :=
    fun f₁ O f₃ v => β (f₁ v) (gX O (f₃ v) v)
  have hW0 : ∀ f₁ O f₃, 0 ≤ W f₁ O f₃ := fun f₁ O f₃ =>
    mul_nonneg (Finset.prod_nonneg fun v _ => hw0 _) (mul_nonneg
      (Finset.prod_nonneg fun k _ => g.dw_nonneg _)
      (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun k _ => noiseW_nonneg h0 h1 _))
  have hW1 : ∑ f₁, ∑ O, ∑ f₃, W f₁ O f₃ = 1 := by
    have e1 : ∑ f₁ : Fin (n + 1) → E, ∏ v, wE (f₁ v) = 1 := sum_pi_prod wE hw1
    have e2 : ∑ O : Fin L → (Fin (n + 1) → Fin (n + 1)), ∏ k, g.dw (O k) = 1 :=
      sum_pi_prod g.dw g.dw_total
    have e3 : ∑ f₃ : Fin (n + 1) → (Fin L → Option (Fin (n + 1))),
        ∏ v, ∏ k, noiseW (n + 1) ε (f₃ v k) = 1 :=
      sum_pi_prod (fun r : Fin L → Option (Fin (n + 1)) => ∏ k, noiseW (n + 1) ε (r k))
        (sum_pi_prod _ (sum_noiseW (Nat.succ_ne_zero n) ε))
    simp only [W, ← Finset.mul_sum, e3, mul_one, e2, ← Finset.sum_mul, e1]
  -- the pairwise identity
  have hpair : ∀ p : Fin (n + 1) × Fin (n + 1), g.hw p * (∑ f₁, ∑ O, ∑ f₃, W f₁ O f₃ *
      pay (Y f₁ O f₃ p.1) (Y f₁ O f₃ p.2))
        = g.hw p * ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * ∑ ω : Fin L → Seed (n + 1),
            (∏ i, seedW g ε (ω i)) * pay (β e₁ (xt p ω)) (β e₂ (yt p ω)) := by
    intro p
    rcases (g.hw_nonneg p).lt_or_eq with hp | hp
    · congr 1
      obtain ⟨r, hr⟩ := g.acyclic
      have hab : p.1 ≠ p.2 := fun h => by have := hr p hp; rw [h] at this; exact lt_irrefl _ this
      exact global_marginal g wE hw1 ε hab (fun e₁ e₂ x y => pay (β e₁ x) (β e₂ y))
    · rw [← hp, zero_mul, zero_mul]
  calc testE g wE ε (fun e₁ e₂ x y => pay (β e₁ x) (β e₂ y))
      = ∑ p, g.hw p * ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * ∑ ω : Fin L → Seed (n + 1),
            (∏ i, seedW g ε (ω i)) * pay (β e₁ (xt p ω)) (β e₂ (yt p ω)) := by
        rw [testE_eq]
        simp only [Finset.mul_sum]
        rw [reorder4]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e₁ _ =>
          Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ p, g.hw p * (∑ f₁, ∑ O, ∑ f₃, W f₁ O f₃ * pay (Y f₁ O f₃ p.1) (Y f₁ O f₃ p.2)) :=
        Finset.sum_congr rfl fun p _ => (hpair p).symm
    _ = ∑ f₁, ∑ O, ∑ f₃, W f₁ O f₃ * (gH g).valOrd (Y f₁ O f₃) := by
        simp only [valOrd_gH, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun O _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f₃ _ => Finset.sum_congr rfl fun p _ => by ring
    _ ≤ ∑ f₁, ∑ O, ∑ f₃, W f₁ O f₃ * (gH g).valT t :=
        Finset.sum_le_sum fun f₁ _ => Finset.sum_le_sum fun O _ => Finset.sum_le_sum fun f₃ _ =>
          mul_le_mul_of_nonneg_left (WDigraph.valOrd_le_valT _ _) (hW0 f₁ O f₃)
    _ = (gH g).valT t := by
        simp only [← Finset.sum_mul, hW1, one_mul]

/-! ## The coarsening loss -/

/-- **The collision term** of a `t`-coarsening `β`: with `F^i(x) = Σ_e w_e [β e x = i]`,
`E[β e₁ x̃ = β e₂ ỹ] ≤ Σ_i ‖T_{1-ε} F^i‖²`. -/
theorem testE_collision_le (ε : ℝ) (β : E → (Fin L → Fin (n + 1)) → Fin t) :
    testE g wE ε (fun e₁ e₂ x y => if β e₁ x = β e₂ y then 1 else 0)
      ≤ ∑ i : Fin t, (∑ z : Fin L → Fin (n + 1),
          longCodeNoise (q := n + 1) (1 - ε) (fun x => ∑ e, wE e * if β e x = i then 1 else 0) z ^ 2)
          / ((n + 1 : ℕ) : ℝ) ^ L := by
  classical
  have hsplit : ∀ e₁ e₂ (x y : Fin L → Fin (n + 1)),
      wE e₁ * wE e₂ * (if β e₁ x = β e₂ y then (1 : ℝ) else 0)
        = ∑ i : Fin t, (wE e₁ * if β e₁ x = i then 1 else 0) * (wE e₂ * if β e₂ y = i then 1 else 0) := by
    intro e₁ e₂ x y
    rw [Finset.sum_eq_single (β e₁ x)]
    · by_cases h : β e₁ x = β e₂ y
      · simp [h]
      · simp [h, Ne.symm h]
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  set F : Fin t → (Fin L → Fin (n + 1)) → ℝ := fun i x => ∑ e, wE e * if β e x = i then 1 else 0
  have hin : ∀ x y : Fin L → Fin (n + 1), ∑ e₁, ∑ e₂, wE e₁ * wE e₂ *
      (if β e₁ x = β e₂ y then (1 : ℝ) else 0) = ∑ i, F i x * F i y := by
    intro x y
    simp only [hsplit, F, Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
  have heq : testE g wE ε (fun e₁ e₂ x y => if β e₁ x = β e₂ y then 1 else 0)
      = ∑ i : Fin t, ∑ p, g.hw p * ∑ ω : Fin L → Seed (n + 1), (∏ k, seedW g ε (ω k)) *
          (F i (xt p ω) * F i (yt p ω)) := by
    calc testE g wE ε (fun e₁ e₂ x y => if β e₁ x = β e₂ y then 1 else 0)
        = ∑ p, g.hw p * ∑ ω : Fin L → Seed (n + 1), (∏ k, seedW g ε (ω k)) *
            ∑ e₁, ∑ e₂, wE e₁ * wE e₂ * (if β e₁ (xt p ω) = β e₂ (yt p ω) then (1 : ℝ) else 0) := by
          rw [testE_eq]
          simp only [Finset.mul_sum]
          rw [sum_comm4]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ω _ =>
            Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by ring
      _ = ∑ p, g.hw p * ∑ ω : Fin L → Seed (n + 1), (∏ k, seedW g ε (ω k)) *
            ∑ i, F i (xt p ω) * F i (yt p ω) := by
          simp only [hin]
      _ = _ := by
          simp only [Finset.mul_sum]
          rw [reorder3]
  rw [heq]
  exact Finset.sum_le_sum fun i _ => seed_collision_le g ε _

end Hardness.BhangaleKhot.GMR
