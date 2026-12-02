import UniqueGames.RichGames.MIST
import UniqueGames.RichGames.Influence

/-!
# GMR08 §3: noise, influences and the small-mean stability bound on `[q]^L`

Analytic facts used by the soundness proof of the Max-Acyclic-Subgraph reduction of
Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard* (GMR08), in
`Hardness.BhangaleKhot.GMR.Local` and `Hardness.BhangaleKhot.GMR.Coarsen`, stated in the
long-code vocabulary of `UniqueGames.LongCode` and `UniqueGames.RichGames` (`longCodeNoise`,
`longCodeInner`, `UniqueGames.RichGames.longCodeInfluence`, uniform `Probability.avg`):

* the noise operator `T_a` is a symmetric Markov semigroup (`noise_noise`, `inner_noise_comm`),
  preserves `[0,1]` and the mean, contracts `L²`, and commutes with coordinate permutations;
* the influence `I_k` is subadditive up to a factor `2`, convex, permutation-covariant,
  at most `2 E[h²]`, and the noisy total influence is bounded: `Σ_k I_k(T_a h) ≤ E[h²]/(1 - a²)`
  (GMR08 Lemma 3.5);
* **GMR08 Lemma 3.4** (`noisy_stab_bound`): for `0 ≤ σ < 1` there is `c > 0` (depending only on
  `σ`) such that for every alphabet `q` and slack `ε'` there is `τ > 0` with
  `‖T_σ F‖² ≤ E[F]^{1+c} + ε'` for every `F : [q]^L → [0,1]` of mean `≤ ½` whose smoothed
  version `T_{√σ} F` has all influences `≤ τ`.  This is Majority-is-Stablest
  (`UniqueGames.RichGames.mist_longCode_stability`) applied to `T_{√σ} F`, plus Borell's bound
  `Γ_ρ(μ) ≤ μ^{2/(1+ρ)}`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.GMR

open Finset UniqueGames UniqueGames UniqueGames.RichGames UniqueGames

variable {q L : ℕ} [NeZero q]

/-! ## The noise kernel -/

theorem coordKernel_eq (a : ℝ) (x y : ZMod q) :
    longCodeCoordKernel (q := q) a x y = a * (if y = x then 1 else 0) + (1 - a) / q := by
  unfold longCodeCoordKernel
  split_ifs <;> ring

theorem coordKernel_symm (a : ℝ) (x y : ZMod q) :
    longCodeCoordKernel (q := q) a x y = longCodeCoordKernel (q := q) a y x := by
  rw [coordKernel_eq, coordKernel_eq]
  simp only [eq_comm]

theorem coordKernel_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (x y : ZMod q) :
    0 ≤ longCodeCoordKernel (q := q) a x y := by
  rw [coordKernel_eq]
  have : (0 : ℝ) ≤ (1 - a) / q := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have : (0 : ℝ) ≤ a * (if y = x then 1 else 0) := mul_nonneg h0 (by split_ifs <;> norm_num)
  linarith

/-- One-coordinate semigroup: `Σ_y k_a(x,y) k_b(y,z) = k_{ab}(x,z)`. -/
theorem sum_coordKernel_mul (a b : ℝ) (x z : ZMod q) :
    ∑ y : ZMod q, longCodeCoordKernel (q := q) a x y * longCodeCoordKernel (q := q) b y z
      = longCodeCoordKernel (q := q) (a * b) x z := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  simp only [coordKernel_eq]
  have e : ∀ y : ZMod q, (a * (if y = x then 1 else 0) + (1 - a) / q) *
      (b * (if z = y then 1 else 0) + (1 - b) / q)
      = a * b * ((if y = x then 1 else 0) * (if z = y then 1 else 0))
        + a * (1 - b) / q * (if y = x then 1 else 0)
        + b * (1 - a) / q * (if z = y then 1 else 0) + (1 - a) * (1 - b) / q / q := by
    intro y; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ y : ZMod q, ((if y = x then (1 : ℝ) else 0) * (if z = y then 1 else 0))
      = if z = x then 1 else 0 := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  have h2 : ∑ y : ZMod q, (if y = x then (1 : ℝ) else 0) = 1 := by simp
  have h3 : ∑ y : ZMod q, (if z = y then (1 : ℝ) else 0) = 1 := by simp
  have h4 : ∑ _y : ZMod q, (1 - a) * (1 - b) / q / q = (1 - a) * (1 - b) / q := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  rw [h1, h2, h3, h4]
  field_simp
  ring

/-- The product kernel composes: `Σ_y K_a(x,y) K_b(y,z) = K_{ab}(x,z)`. -/
theorem sum_kernel_mul (a b : ℝ) (x z : LongCodePoint q L) :
    ∑ y : LongCodePoint q L, longCodeKernel (q := q) a x y * longCodeKernel (q := q) b y z
      = longCodeKernel (q := q) (a * b) x z := by
  unfold longCodeKernel
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (y : ZMod q) => longCodeCoordKernel (q := q) a (x i) y *
      longCodeCoordKernel (q := q) b y (z i))]
  exact Finset.prod_congr rfl fun i _ => sum_coordKernel_mul a b (x i) (z i)

theorem kernel_symm (a : ℝ) (x y : LongCodePoint q L) :
    longCodeKernel (q := q) a x y = longCodeKernel (q := q) a y x := by
  unfold longCodeKernel
  exact Finset.prod_congr rfl fun i _ => coordKernel_symm a (x i) (y i)

theorem kernel_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (x y : LongCodePoint q L) :
    0 ≤ longCodeKernel (q := q) a x y :=
  Finset.prod_nonneg fun i _ => coordKernel_nonneg h0 h1 _ _

/-- **Semigroup**: `T_a (T_b h) = T_{ab} h`. -/
theorem noise_noise (a b : ℝ) (h : LongCodeRealFunc q L) :
    longCodeNoise (q := q) a (longCodeNoise (q := q) b h) = longCodeNoise (q := q) (a * b) h := by
  funext x
  unfold longCodeNoise
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← sum_kernel_mul a b x z, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `Σ_x f(x) (T_a g)(x) = Σ_x (T_a f)(x) g(x)`. -/
theorem sum_mul_noise_comm (a : ℝ) (f g : LongCodeRealFunc q L) :
    ∑ x, f x * longCodeNoise (q := q) a g x = ∑ x, longCodeNoise (q := q) a f x * g x := by
  unfold longCodeNoise
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [kernel_symm a y x]; ring

/-- **Self-adjointness**: `⟨f, T_a g⟩ = ⟨T_a f, g⟩`. -/
theorem inner_noise_comm (a : ℝ) (f g : LongCodeRealFunc q L) :
    longCodeInner (q := q) f (longCodeNoise (q := q) a g)
      = longCodeInner (q := q) (longCodeNoise (q := q) a f) g := by
  unfold longCodeInner Probability.avg
  rw [sum_mul_noise_comm]

/-- `‖T_σ F‖² = ⟨T_a F, T_σ (T_a F)⟩` for `a² = σ`. -/
theorem inner_noise_self_eq {a σ : ℝ} (has : a * a = σ) (F : LongCodeRealFunc q L) :
    longCodeInner (q := q) (longCodeNoise (q := q) σ F) (longCodeNoise (q := q) σ F)
      = longCodeInner (q := q) (longCodeNoise (q := q) a F)
          (longCodeNoise (q := q) σ (longCodeNoise (q := q) a F)) := by
  subst has
  rw [← noise_noise a a F, ← inner_noise_comm, noise_noise a a (longCodeNoise (q := q) a F)]

theorem noise_mem_Icc {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {h : LongCodeRealFunc q L}
    (hh : ∀ z, h z ∈ Set.Icc (0 : ℝ) 1) (x : LongCodePoint q L) :
    longCodeNoise (q := q) a h x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold longCodeNoise
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (kernel_nonneg h0 h1 x y) (hh y).1
  · calc ∑ y, longCodeKernel (q := q) a x y * h y ≤ ∑ y, longCodeKernel (q := q) a x y :=
          Finset.sum_le_sum fun y _ =>
            mul_le_of_le_one_right (kernel_nonneg h0 h1 x y) (hh y).2
      _ = 1 := sum_longCodeKernel_eq_one a x

/-- `Σ_x (T_a h)(x) = Σ_x h(x)`. -/
theorem sum_noise (a : ℝ) (h : LongCodeRealFunc q L) :
    ∑ x, longCodeNoise (q := q) a h x = ∑ x, h x := by
  have := sum_mul_noise_comm (q := q) (L := L) a (fun _ => 1) h
  simp only [one_mul] at this
  rw [this]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold longCodeNoise
  simp only [mul_one]
  rw [show ∑ z, longCodeKernel (q := q) a y z = 1 from sum_longCodeKernel_eq_one a y, one_mul]

theorem avg_noise (a : ℝ) (h : LongCodeRealFunc q L) :
    Probability.avg (longCodeNoise (q := q) a h) = Probability.avg h := by
  unfold Probability.avg
  rw [sum_noise]

/-- **`L²` contraction** (Jensen): `Σ (T_a h)² ≤ Σ h²` for `0 ≤ a ≤ 1`. -/
theorem sum_sq_noise_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (h : LongCodeRealFunc q L) :
    ∑ x, longCodeNoise (q := q) a h x ^ 2 ≤ ∑ x, h x ^ 2 := by
  have hpt : ∀ x, longCodeNoise (q := q) a h x ^ 2
      ≤ longCodeNoise (q := q) a (fun y => h y ^ 2) x := by
    intro x
    unfold longCodeNoise
    set μ := ∑ y, longCodeKernel (q := q) a x y * h y
    have hK := sum_longCodeKernel_eq_one (q := q) (R := L) a x
    have hnn : 0 ≤ ∑ y, longCodeKernel (q := q) a x y * (h y - μ) ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (kernel_nonneg h0 h1 x y) (sq_nonneg _)
    have hexp : ∑ y, longCodeKernel (q := q) a x y * (h y - μ) ^ 2
        = ∑ y, longCodeKernel (q := q) a x y * h y ^ 2 - 2 * μ * μ
          + μ ^ 2 * ∑ y, longCodeKernel (q := q) a x y := by
      have e : ∀ y, longCodeKernel (q := q) a x y * (h y - μ) ^ 2
          = longCodeKernel (q := q) a x y * h y ^ 2 - 2 * μ * (longCodeKernel (q := q) a x y * h y)
            + μ ^ 2 * longCodeKernel (q := q) a x y := fun y => by ring
      rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hK] at hexp
    nlinarith
  calc ∑ x, longCodeNoise (q := q) a h x ^ 2
      ≤ ∑ x, longCodeNoise (q := q) a (fun y => h y ^ 2) x := Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ x, h x ^ 2 := sum_noise a _

/-- The noise operator is linear. -/
theorem noise_sum {ι : Type*} (s : Finset ι) (a : ℝ) (w : ι → ℝ) (H : ι → LongCodeRealFunc q L) :
    longCodeNoise (q := q) a (fun x => ∑ i ∈ s, w i * H i x)
      = fun x => ∑ i ∈ s, w i * longCodeNoise (q := q) a (H i) x := by
  funext x
  unfold longCodeNoise
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring

/-! ## Coordinate permutations -/

/-- Reading coordinates through a permutation: `(x ∘ π)_i = x_{π i}`. -/
def permPt (π : Equiv.Perm (Fin L)) (x : LongCodePoint q L) : LongCodePoint q L :=
  fun i => x (π i)

/-- `x ↦ x ∘ π` as an equivalence. -/
def permEquiv (π : Equiv.Perm (Fin L)) : LongCodePoint q L ≃ LongCodePoint q L where
  toFun := permPt π
  invFun := permPt π.symm
  left_inv x := by funext i; simp [permPt]
  right_inv x := by funext i; simp [permPt]

theorem kernel_permPt (a : ℝ) (π : Equiv.Perm (Fin L)) (x y : LongCodePoint q L) :
    longCodeKernel (q := q) a (permPt π x) (permPt π y) = longCodeKernel (q := q) a x y := by
  unfold longCodeKernel permPt
  exact Fintype.prod_equiv π _ _ fun i => rfl

/-- The noise operator commutes with coordinate permutations. -/
theorem noise_comp_permPt (a : ℝ) (π : Equiv.Perm (Fin L)) (h : LongCodeRealFunc q L) :
    longCodeNoise (q := q) a (fun x => h (permPt π x))
      = fun x => longCodeNoise (q := q) a h (permPt π x) := by
  funext x
  unfold longCodeNoise
  refine Fintype.sum_equiv (permEquiv π) _ _ fun y => ?_
  simp only [permEquiv, Equiv.coe_fn_mk]
  rw [kernel_permPt]

/-! ## Influences -/

/-- The influence in Efron–Stein form (`UniqueGames.RichGames.expected_sq_unitShift_eq`). -/
theorem influence_eq_es (h : LongCodeRealFunc q L) (i : Fin L) :
    longCodeInfluence h i
      = (∑ z : LongCodePoint q L, ∑ s : ZMod q, (h z - h (z + unitShift i s)) ^ 2)
          / ((q : ℝ) * (Fintype.card (LongCodePoint q L) : ℝ)) / 2 := by
  rw [expected_sq_unitShift_eq]; ring

theorem card_pos_real : (0 : ℝ) < (q : ℝ) * (Fintype.card (LongCodePoint q L) : ℝ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : (0 : ℝ) < (Fintype.card (LongCodePoint q L) : ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

/-- `I_i(f + g) ≤ 2 I_i(f) + 2 I_i(g)`. -/
theorem influence_add_le (f g : LongCodeRealFunc q L) (i : Fin L) :
    longCodeInfluence (fun x => f x + g x) i ≤ 2 * longCodeInfluence f i + 2 * longCodeInfluence g i := by
  rw [influence_eq_es, influence_eq_es, influence_eq_es]
  have hc := card_pos_real (q := q) (L := L)
  set N := (q : ℝ) * (Fintype.card (LongCodePoint q L) : ℝ)
  have hS : (∑ z : LongCodePoint q L, ∑ s : ZMod q,
        (f z + g z - (f (z + unitShift i s) + g (z + unitShift i s))) ^ 2)
      ≤ 2 * (∑ z : LongCodePoint q L, ∑ s : ZMod q, (f z - f (z + unitShift i s)) ^ 2)
        + 2 * (∑ z : LongCodePoint q L, ∑ s : ZMod q, (g z - g (z + unitShift i s)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    nlinarith [sq_nonneg ((f z - f (z + unitShift i s)) - (g z - g (z + unitShift i s)))]
  have h2 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS hc.le) (by norm_num : (0:ℝ) ≤ 2)
  calc _ ≤ _ := h2
    _ = _ := by ring

/-- `I_i(f - g) ≤ 2 I_i(f) + 2 I_i(g)`. -/
theorem influence_sub_le (f g : LongCodeRealFunc q L) (i : Fin L) :
    longCodeInfluence (fun x => f x - g x) i ≤ 2 * longCodeInfluence f i + 2 * longCodeInfluence g i := by
  have h := influence_add_le f (fun x => -g x) i
  have hneg : longCodeInfluence (fun x => -g x) i = longCodeInfluence g i := by
    rw [influence_eq_es, influence_eq_es]
    congr 2
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  simp only [← sub_eq_add_neg] at h
  rwa [hneg] at h

/-- **Convexity**: `I_i(Σ_e w_e H_e) ≤ Σ_e w_e I_i(H_e)` for probability weights `w`. -/
theorem influence_wsum_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw0 : ∀ e ∈ s, 0 ≤ w e)
    (hw1 : ∑ e ∈ s, w e = 1) (H : ι → LongCodeRealFunc q L) (i : Fin L) :
    longCodeInfluence (fun x => ∑ e ∈ s, w e * H e x) i
      ≤ ∑ e ∈ s, w e * longCodeInfluence (H e) i := by
  simp only [influence_eq_es]
  have hc := card_pos_real (q := q) (L := L)
  set N := (q : ℝ) * (Fintype.card (LongCodePoint q L) : ℝ)
  have hR : ∑ e ∈ s, w e * ((∑ z : LongCodePoint q L, ∑ t : ZMod q,
        (H e z - H e (z + unitShift i t)) ^ 2) / N / 2)
      = (∑ z : LongCodePoint q L, ∑ t : ZMod q, ∑ e ∈ s,
          w e * (H e z - H e (z + unitShift i t)) ^ 2) / N / 2 := by
    have e1 : ∀ e ∈ s, w e * ((∑ z : LongCodePoint q L, ∑ t : ZMod q,
        (H e z - H e (z + unitShift i t)) ^ 2) / N / 2)
        = (w e * ∑ z : LongCodePoint q L, ∑ t : ZMod q,
          (H e z - H e (z + unitShift i t)) ^ 2) / N / 2 := fun e _ => by ring
    rw [Finset.sum_congr rfl e1, ← Finset.sum_div, ← Finset.sum_div]
    congr 2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  rw [hR]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hc.le) (by norm_num)
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun t _ => ?_
  -- Jensen: `(Σ w d)² ≤ Σ w d²`
  set d : ι → ℝ := fun e => H e z - H e (z + unitShift i t)
  have hdiff : (∑ e ∈ s, w e * H e z) - (∑ e ∈ s, w e * H e (z + unitShift i t))
      = ∑ e ∈ s, w e * d e := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by simp only [d]; ring
  rw [hdiff]
  set μ := ∑ e ∈ s, w e * d e
  have hnn : 0 ≤ ∑ e ∈ s, w e * (d e - μ) ^ 2 :=
    Finset.sum_nonneg fun e he => mul_nonneg (hw0 e he) (sq_nonneg _)
  have hexp : ∑ e ∈ s, w e * (d e - μ) ^ 2
      = ∑ e ∈ s, w e * d e ^ 2 - 2 * μ * μ + μ ^ 2 * ∑ e ∈ s, w e := by
    have e1 : ∀ e, w e * (d e - μ) ^ 2 = w e * d e ^ 2 - 2 * μ * (w e * d e) + μ ^ 2 * w e :=
      fun e => by ring
    rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hw1] at hexp
  have : μ ^ 2 ≤ ∑ e ∈ s, w e * d e ^ 2 := by nlinarith
  calc μ ^ 2 ≤ ∑ e ∈ s, w e * d e ^ 2 := this
    _ = _ := Finset.sum_congr rfl fun e _ => by simp only [d]

theorem permPt_add_unitShift (π : Equiv.Perm (Fin L)) (z : LongCodePoint q L) (k : Fin L)
    (s : ZMod q) :
    permPt π (z + unitShift k s) = permPt π z + unitShift (π.symm k) s := by
  funext i
  simp only [permPt, Pi.add_apply, unitShift_apply]
  congr 1
  by_cases h : π i = k
  · rw [if_pos h, if_pos (by rw [← h]; simp)]
  · rw [if_neg h, if_neg (by intro h'; apply h; rw [h']; simp)]

/-- **Permutation covariance**: `I_k(h ∘ π) = I_{π⁻¹ k}(h)`. -/
theorem influence_comp_permPt (π : Equiv.Perm (Fin L)) (h : LongCodeRealFunc q L) (k : Fin L) :
    longCodeInfluence (fun x => h (permPt π x)) k = longCodeInfluence h (π.symm k) := by
  rw [influence_eq_es, influence_eq_es]
  congr 2
  refine Fintype.sum_equiv (permEquiv π) _ _ fun z => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [permEquiv, Equiv.coe_fn_mk]
  rw [permPt_add_unitShift]

/-- `I_i(h) ≤ 2 E[h²]`. -/
theorem influence_le_two_avg_sq (h : LongCodeRealFunc q L) (i : Fin L) :
    longCodeInfluence h i ≤ 2 * Probability.avg (fun x => h x ^ 2) := by
  rw [influence_eq_es]
  have hc := card_pos_real (q := q) (L := L)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hN : (0 : ℝ) < (Fintype.card (LongCodePoint q L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : ∑ z : LongCodePoint q L, ∑ s : ZMod q, (h z - h (z + unitShift i s)) ^ 2
      ≤ ∑ s : ZMod q, ∑ z : LongCodePoint q L, (2 * h z ^ 2 + 2 * h (z + unitShift i s) ^ 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun z _ => by
      nlinarith [sq_nonneg (h z + h (z + unitShift i s))]
  have hr : ∑ s : ZMod q, ∑ z : LongCodePoint q L, (2 * h z ^ 2 + 2 * h (z + unitShift i s) ^ 2)
      = (q : ℝ) * (4 * ∑ z, h z ^ 2) := by
    have : ∀ s : ZMod q, ∑ z : LongCodePoint q L, (2 * h z ^ 2 + 2 * h (z + unitShift i s) ^ 2)
        = 4 * ∑ z, h z ^ 2 := by
      intro s
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sq_translate]
      ring
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  unfold Probability.avg
  rw [div_div, div_le_iff₀ (by positivity)]
  calc _ ≤ (q : ℝ) * (4 * ∑ z, h z ^ 2) := hb.trans hr.le
    _ = _ := by field_simp; ring

/-! ## Total noisy influence (GMR08 Lemma 3.5) -/

theorem nat_mul_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (d : ℕ) :
    (d : ℝ) * r ^ d ≤ 1 / (1 - r) := by
  have hgeom : (∑ k ∈ range d, r ^ k) * (1 - r) = 1 - r ^ d := by
    rw [← neg_sub, mul_neg, geom_sum_mul]; ring
  have hle : (d : ℝ) * r ^ d ≤ ∑ k ∈ range d, r ^ k := by
    calc (d : ℝ) * r ^ d = ∑ _k ∈ range d, r ^ d := by simp
      _ ≤ ∑ k ∈ range d, r ^ k := Finset.sum_le_sum fun k hk =>
          pow_le_pow_of_le_one h0 h1.le (Finset.mem_range.1 hk).le
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ r ^ d := pow_nonneg h0 d
  nlinarith

/-- The Fourier coefficient of a noised real function. -/
theorem fourierCoeffReal_noise (a : ℝ) (h : LongCodeRealFunc q L) (α : LongCodePoint q L) :
    longCodeFourierCoeffReal (q := q) (R := L) (longCodeNoise (q := q) a h) α
      = ((a : ℂ) ^ longCodeDegree (q := q) α) * longCodeFourierCoeffReal (q := q) (R := L) h α := by
  unfold longCodeFourierCoeffReal
  rw [← longCodeNoiseC_complexify_eq, longCodeNoiseC_fourierCoeff_eq]

/-- **GMR08 Lemma 3.5**: `Σ_k I_k(T_a h) ≤ E[h²] / (1 - a²)` for `0 ≤ a < 1`. -/
theorem sum_influence_noise_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (h : LongCodeRealFunc q L) :
    ∑ k : Fin L, longCodeInfluence (longCodeNoise (q := q) a h) k
      ≤ Probability.avg (fun x => h x ^ 2) / (1 - a ^ 2) := by
  classical
  have ha2 : a ^ 2 < 1 := by nlinarith
  set w : LongCodePoint q L → ℝ := fun α =>
    Complex.normSq (longCodeFourierCoeffReal (q := q) (R := L) h α)
  have hw0 : ∀ α, 0 ≤ w α := fun α => Complex.normSq_nonneg _
  have hcoef : ∀ α, Complex.normSq (longCodeFourierCoeffReal (q := q) (R := L)
      (longCodeNoise (q := q) a h) α) = (a ^ 2) ^ longCodeDegree (q := q) α * w α := by
    intro α
    rw [fourierCoeffReal_noise, Complex.normSq_mul, map_pow, Complex.normSq_ofReal, ← sq]
  have hswap : ∑ k : Fin L, longCodeInfluence (longCodeNoise (q := q) a h) k
      = ∑ α : LongCodePoint q L, (longCodeDegree (q := q) α : ℝ)
          * ((a ^ 2) ^ longCodeDegree (q := q) α * w α) := by
    simp only [longCodeInfluence_eq, hcoef]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hswap]
  have hpars : ∑ α : LongCodePoint q L, w α = Probability.avg (fun x => h x ^ 2) := by
    have := sum_sq_eq h
    unfold Probability.avg
    have hN : (0 : ℝ) < (Fintype.card (LongCodePoint q L) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [this, mul_div_cancel_left₀ _ hN.ne']
  calc ∑ α : LongCodePoint q L, (longCodeDegree (q := q) α : ℝ)
          * ((a ^ 2) ^ longCodeDegree (q := q) α * w α)
      ≤ ∑ α : LongCodePoint q L, 1 / (1 - a ^ 2) * w α := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (nat_mul_pow_le (sq_nonneg a) ha2 _) (hw0 α)
    _ = Probability.avg (fun x => h x ^ 2) / (1 - a ^ 2) := by
        rw [← Finset.mul_sum, hpars]; ring

/-! ## GMR08 Lemma 3.4: small-mean noise stability -/

/-- **GMR08 Lemma 3.4** (from Majority-is-Stablest and Borell's bound): for `0 ≤ σ < 1` there is
`c > 0` such that for every alphabet size `q` and `ε' > 0` there is `τ > 0` with
`‖T_σ F‖² ≤ E[F]^{1+c} + ε'` for every `F : [q]^L → [0,1]` with `E[F] ≤ ½` all of whose
influences of `T_{√σ} F` are at most `τ`. -/
theorem noisy_stab_bound {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (ε' : ℝ), 0 < ε' → ∃ τ : ℝ, 0 < τ ∧
      ∀ (L : ℕ) (F : LongCodeRealFunc q L), (∀ z, F z ∈ Set.Icc (0 : ℝ) 1) →
        Probability.avg F ≤ 1 / 2 →
        (∀ j, longCodeInfluence (longCodeNoise (q := q) (Real.sqrt σ) F) j ≤ τ) →
        longCodeInner (q := q) (longCodeNoise (q := q) σ F) (longCodeNoise (q := q) σ F)
          ≤ Probability.avg F ^ (1 + c) + ε' := by
  set ρ' : ℝ := max (Real.sqrt σ) (1 / 2) with hρ'
  have hρ'pos : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ'1 : ρ' < 1 := max_lt (sqrt_lt_one_of_lt_one hσ0 hσ1) (by norm_num)
  refine ⟨2 / (1 + ρ') - 1, ?_, ?_⟩
  · rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith
  intro q _ ε' hε'
  obtain ⟨τ, hτ, hmist⟩ := mist_longCode_stability q hσ0 hσ1 (le_max_left _ _) hρ'1 hε'
  refine ⟨τ, hτ, fun L F hF hμ hinf => ?_⟩
  set a := Real.sqrt σ
  have ha0 : 0 ≤ a := Real.sqrt_nonneg σ
  have ha1 : a ≤ 1 := (sqrt_lt_one_of_lt_one hσ0 hσ1).le
  have has : a * a = σ := Real.mul_self_sqrt hσ0
  set G := longCodeNoise (q := q) a F
  have hG : ∀ z, G z ∈ Set.Icc (0 : ℝ) 1 := noise_mem_Icc ha0 ha1 hF
  have hGavg : Probability.avg G = Probability.avg F := avg_noise a F
  rw [inner_noise_self_eq has F]
  have h := hmist L G G hG hG hinf hinf
  have hΓ : Invariance.Mossel.stabThrMax₂ ρ' (Probability.avg G) (Probability.avg G) ≤ Probability.avg F ^ (1 + (2 / (1 + ρ') - 1)) := by
    rw [hGavg, show 1 + (2 / (1 + ρ') - 1) = 2 / (1 + ρ') by ring]
    have hμ0 : 0 ≤ Probability.avg F := by
      unfold Probability.avg
      exact div_nonneg (Finset.sum_nonneg fun z _ => (hF z).1) (Nat.cast_nonneg _)
    exact Gaussian.borelGamma_le_rpow_two_div_one_add_of_le_half ⟨hρ'pos, hρ'1⟩ hμ0 hμ
  linarith

end Hardness.BhangaleKhot.GMR
