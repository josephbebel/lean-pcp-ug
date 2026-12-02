import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Combinatorics.KatonaCircle
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian
import Probability.Average.Fubini

/-!
# Concentration for uniform finite permutations

Let `f` be a real statistic of a uniformly random permutation `σ` of `Fin n` that changes by at
most `c` when `σ` is precomposed with a transposition. Then
`𝔼 exp(t (f - 𝔼 f)) ≤ exp(n c² t² / 2)` (`avg_exp_perm_sub_avg_le`), and hence
`P(f ≥ 𝔼 f + s) ≤ exp(n c² t² / 2 - t s)` for `t ≥ 0`. The proof is by induction on `n`: a
permutation of `Fin (n + 1)` is decomposed by the image of `0` (`Equiv.Perm.decomposeFin`),
the induction hypothesis bounds the inner average, and Hoeffding's lemma bounds the average over
the image of `0`.

The tail bound is then transferred to uniformly random bijections `X ≃ Fin N` and to Mathlib's
`Numbering X`. It is the concentration step used in Section 3.1 of Dinur–Khot–Kindler–Minzer–Safra,
*Towards a proof of the 2-to-1 Games Conjecture?*.
-/

noncomputable section

namespace Probability

open MeasureTheory ProbabilityTheory

open scoped BigOperators

/-- The uniform measure on all of a nonempty finite type is a probability measure. -/
theorem isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) :=
  ⟨by simp [Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

/-- Integration against the uniform measure on a nonempty finite type is `Probability.avg`. -/
theorem uniformIntegral_eq_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    letI : MeasurableSpace α := ⊤
    ∫ x, f x ∂(Measure.uniformOfFinset (Finset.univ : Finset α)) = Probability.avg f := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have := isProbabilityMeasure_uniformOfFinset_univ (α := α)
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  have hsingle (x : α) :
      (Measure.uniformOfFinset (Finset.univ : Finset α)).real {x} =
        (Fintype.card α : ℝ)⁻¹ := by
    rw [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
    simp
  simp_rw [hsingle]
  rw [Probability.avg]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  congr 1
  funext x
  ring

/-- Hoeffding's lemma for a uniform finite average. -/
theorem avg_exp_sub_avg_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (a b t : ℝ) (hab : a ≤ b) (h : ∀ x, f x ∈ Set.Icc a b) :
    Probability.avg (fun x => Real.exp (t * (f x - Probability.avg f))) ≤
      Real.exp ((b - a) ^ 2 * t ^ 2 / 8) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let μ := Measure.uniformOfFinset (Finset.univ : Finset α)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_univ
  have hmean : ∫ x, f x ∂μ = Probability.avg f := uniformIntegral_eq_avg f
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := μ) (X := f) AEMeasurable.of_discrete (Filter.Eventually.of_forall h)
  have hmgf := hsub.mgf_le t
  rw [ProbabilityTheory.mgf, hmean] at hmgf
  rw [uniformIntegral_eq_avg] at hmgf
  have hparam :
      ((((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ) * t ^ 2 / 2) =
        (b - a) ^ 2 * t ^ 2 / 8 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)]
    ring
  rwa [hparam] at hmgf

/-- The permutation of `Fin (n + 1)` that sends `0` to `p` and is given by `e` on the remaining
points: the inverse of `Equiv.Perm.decomposeFin` at `(p, e)`. -/
def permBranch {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (p, e)

theorem swap_succ_apply_zero {n : ℕ} (x y : Fin n) :
    Equiv.swap x.succ y.succ (0 : Fin (n + 1)) = 0 := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact (Fin.succ_ne_zero x).symm
  · exact (Fin.succ_ne_zero y).symm

theorem swap_succ_apply_succ {n : ℕ} (x y z : Fin n) :
    Equiv.swap x.succ y.succ z.succ = (Equiv.swap x y z).succ := by
  by_cases hzx : z = x
  · subst z
    simp
  by_cases hzy : z = y
  · subst z
    simp
  rw [Equiv.swap_apply_of_ne_of_ne]
  · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  · simpa using hzx
  · simpa using hzy

/-- Precomposing `e` with the transposition `(x y)` corresponds to precomposing `permBranch p e`
with the transposition `(x+1 y+1)`. -/
theorem permBranch_tail_swap {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n))
    (x y : Fin n) :
    permBranch p ((Equiv.swap x y).trans e) =
      (Equiv.swap x.succ y.succ).trans (permBranch p e) := by
  ext z
  refine Fin.cases ?_ (fun w => ?_) z
  · rw [Equiv.trans_apply, swap_succ_apply_zero]
    simp [permBranch, Equiv.Perm.decomposeFin_symm_apply_zero]
  · rw [Equiv.trans_apply, swap_succ_apply_succ]
    simp [permBranch, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- Postcomposing a permutation `σ` with the transposition `(a b)` equals precomposing it with
`(σ⁻¹ a  σ⁻¹ b)`. -/
theorem perm_trans_swap_eq_swap_trans {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (a b : α) :
    σ.trans (Equiv.swap a b) =
      (Equiv.swap (σ.symm a) (σ.symm b)).trans σ := by
  calc
    σ.trans (Equiv.swap a b) =
        ((σ.trans (Equiv.swap a b)).trans σ.symm).trans σ := by
      simp [Equiv.trans_assoc]
    _ = (Equiv.swap (σ.symm a) (σ.symm b)).trans σ := by
      rw [Equiv.trans_swap_trans_symm]

/-- `permBranch p e` is `permBranch 0 e` precomposed with a single transposition. -/
theorem permBranch_eq_swap_trans_zero {n : ℕ} (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) :
    permBranch p e =
      (Equiv.swap ((permBranch 0 e).symm 0) ((permBranch 0 e).symm p)).trans
        (permBranch 0 e) := by
  calc
    permBranch p e = (permBranch 0 e).trans (Equiv.swap 0 p) := by
      ext z
      refine Fin.cases ?_ (fun w => ?_) z <;>
        simp [permBranch, Equiv.Perm.decomposeFin_symm_apply_zero,
          Equiv.Perm.decomposeFin_symm_apply_succ]
    _ = _ := perm_trans_swap_eq_swap_trans _ _ _

/-- Sub-Gaussian bound for a statistic of a uniform permutation: if `f` changes by at most `c`
when its argument is precomposed with any transposition, then
`𝔼 exp(t (f - 𝔼 f)) ≤ exp(n c² t² / 2)`. -/
theorem avg_exp_perm_sub_avg_le (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ)
    (c t : ℝ) (hc : 0 ≤ c)
    (hswap : ∀ σ x y, |f ((Equiv.swap x y).trans σ) - f σ| ≤ c) :
    Probability.avg (fun σ => Real.exp (t * (f σ - Probability.avg f))) ≤
      Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
  induction n with
  | zero =>
      have hf : f = fun _ => f 1 := by
        funext σ
        congr 1
        exact Subsingleton.elim _ _
      rw [hf]
      have hinner : Probability.avg (fun _ : Equiv.Perm (Fin 0) => f 1) = f 1 :=
        Probability.avg_const _
      rw [hinner]
      simp
      rw [Probability.avg_const]
  | succ n ih =>
      let F : Fin (n + 1) → Equiv.Perm (Fin n) → ℝ := fun p e => f (permBranch p e)
      let m : Fin (n + 1) → ℝ := fun p => Probability.avg (F p)
      let M : ℝ := Probability.avg m
      have htail (p : Fin (n + 1)) :
          Probability.avg (fun e => Real.exp (t * (F p e - Probability.avg (F p)))) ≤
            Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
        apply ih (F p)
        intro e x y
        dsimp only [F]
        rw [permBranch_tail_swap]
        exact hswap _ _ _
      have hbranch (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
          |F p e - F 0 e| ≤ c := by
        dsimp only [F]
        rw [permBranch_eq_swap_trans_zero]
        exact hswap _ _ _
      have hm (p : Fin (n + 1)) : |m p - m 0| ≤ c := by
        calc
          |m p - m 0| = |Probability.avg (fun e => F p e - F 0 e)| := by
            rw [Probability.avg_sub]
          _ ≤ Probability.avg (fun e => |F p e - F 0 e|) :=
            Probability.abs_avg_le_avg_abs _
          _ ≤ Probability.avg (fun _ : Equiv.Perm (Fin n) => c) := by
            apply Probability.avg_le_avg
            exact hbranch p
          _ = c := Probability.avg_const _
      have hfM : Probability.avg f = M := by
        calc
          Probability.avg f = Probability.avg (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
              f (Equiv.Perm.decomposeFin.symm pe)) := by
            exact (Probability.avg_equiv Equiv.Perm.decomposeFin.symm f).symm
          _ = Probability.avg (fun p : Fin (n + 1) =>
              Probability.avg (fun e : Equiv.Perm (Fin n) => F p e)) := by
            change Probability.avg (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) => F pe.1 pe.2) = _
            rw [Probability.avg_prod_eq_avg_avg]
          _ = M := rfl
      have hmRange (p : Fin (n + 1)) : m p ∈ Set.Icc (m 0 - c) (m 0 + c) := by
        have hp := (abs_le.mp (hm p))
        constructor <;> linarith
      have hbranchMgf :
          Probability.avg (fun p => Real.exp (t * (m p - Probability.avg m))) ≤
            Real.exp (c ^ 2 * t ^ 2 / 2) := by
        have h := avg_exp_sub_avg_le m (m 0 - c) (m 0 + c) t (by linarith) hmRange
        convert h using 1
        ring_nf
      calc
        Probability.avg (fun σ => Real.exp (t * (f σ - Probability.avg f))) =
            Probability.avg (fun pe : Fin (n + 1) × Equiv.Perm (Fin n) =>
              Real.exp (t * (F pe.1 pe.2 - M))) := by
          rw [hfM]
          exact (Probability.avg_equiv Equiv.Perm.decomposeFin.symm
            (fun σ => Real.exp (t * (f σ - M)))).symm
        _ = Probability.avg (fun p : Fin (n + 1) =>
            Probability.avg (fun e : Equiv.Perm (Fin n) =>
              Real.exp (t * (F p e - M)))) :=
          Probability.avg_prod_eq_avg_avg
            (α := Fin (n + 1)) (β := Equiv.Perm (Fin n))
            (fun p e => Real.exp (t * (F p e - M)))
        _ = Probability.avg (fun p : Fin (n + 1) =>
            Real.exp (t * (m p - M)) *
              Probability.avg (fun e => Real.exp (t * (F p e - m p)))) := by
          apply congrArg Probability.avg
          funext p
          calc
            Probability.avg (fun e => Real.exp (t * (F p e - M))) =
                Probability.avg (fun e => Real.exp (t * (m p - M)) *
                  Real.exp (t * (F p e - m p))) := by
              apply congrArg Probability.avg
              funext e
              rw [← Real.exp_add]
              congr 1
              ring
            _ = Real.exp (t * (m p - M)) *
                Probability.avg (fun e => Real.exp (t * (F p e - m p))) := by
              rw [Probability.avg_mul_left]
        _ ≤ Probability.avg (fun p : Fin (n + 1) =>
            Real.exp (t * (m p - M)) *
              Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2)) := by
          apply Probability.avg_le_avg
          intro p
          exact mul_le_mul_of_nonneg_left (htail p) (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2) *
            Probability.avg (fun p : Fin (n + 1) => Real.exp (t * (m p - M))) := by
          rw [← Probability.avg_mul_left]
          apply congrArg Probability.avg
          funext p
          ring
        _ ≤ Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2) *
            Real.exp (c ^ 2 * t ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left
          · simpa [M] using hbranchMgf
          · exact (Real.exp_pos _).le
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * c ^ 2 * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- Chernoff bound for a uniform permutation: under the transposition hypothesis of
`avg_exp_perm_sub_avg_le` and `t ≥ 0`, `P(f ≥ 𝔼 f + s) ≤ exp(n c² t² / 2 - t s)`. -/
theorem avg_perm_indicator_le_exp (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ)
    (c s t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hswap : ∀ σ x y, |f ((Equiv.swap x y).trans σ) - f σ| ≤ c) :
    Probability.avg (fun σ => if Probability.avg f + s ≤ f σ then (1 : ℝ) else 0) ≤
      Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
  calc
    Probability.avg (fun σ => if Probability.avg f + s ≤ f σ then (1 : ℝ) else 0) ≤
        Probability.avg (fun σ => Real.exp (t * (f σ - Probability.avg f - s))) := by
      apply Probability.avg_le_avg
      intro σ
      split_ifs with hbad
      · rw [show (1 : ℝ) = Real.exp 0 by simp]
        apply Real.exp_le_exp.2
        exact mul_nonneg ht (by linarith)
      · exact (Real.exp_pos _).le
    _ = Real.exp (-t * s) *
        Probability.avg (fun σ => Real.exp (t * (f σ - Probability.avg f))) := by
      rw [← Probability.avg_mul_left]
      apply congrArg Probability.avg
      funext σ
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-t * s) * Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left
      · exact avg_exp_perm_sub_avg_le n f c t hc hswap
      · exact (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Chernoff bound on a finite type `Ω` identified with `Perm (Fin N)` by `e`: if `𝔼 f ≤ μ` and
`f ∘ e` changes by at most `c` under precomposition with a transposition, then for `t ≥ 0`,
`P(f > μ + s) ≤ exp(N c² t² / 2 - t s)`. -/
theorem avg_equiv_perm_indicator_above_le_exp {Ω : Type*} [Fintype Ω]
    (N : ℕ) (e : Equiv.Perm (Fin N) ≃ Ω) (f : Ω → ℝ) (μ c s t : ℝ)
    (hmean : Probability.avg f ≤ μ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hperm : ∀ σ x y,
      |f (e ((Equiv.swap x y).trans σ)) - f (e σ)| ≤ c) :
    Probability.avg (fun ω => if μ + s < f ω then (1 : ℝ) else 0) ≤
      Real.exp ((N : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
  let fp : Equiv.Perm (Fin N) → ℝ := fun σ => f (e σ)
  have hfpMean : Probability.avg fp = Probability.avg f := Probability.avg_equiv e f
  have hfpMeanLe : Probability.avg fp ≤ μ := hfpMean ▸ hmean
  have htail := avg_perm_indicator_le_exp N fp c s t hc ht hperm
  have hthreshold (σ : Equiv.Perm (Fin N)) :
      (if μ + s < fp σ then (1 : ℝ) else 0) ≤
        if Probability.avg fp + s ≤ fp σ then (1 : ℝ) else 0 := by
    split_ifs with hbad hcon
    · norm_num
    · exfalso
      apply hcon
      linarith
    · norm_num
    · norm_num
  calc
    Probability.avg (fun ω => if μ + s < f ω then (1 : ℝ) else 0) =
        Probability.avg (fun σ => if μ + s < fp σ then (1 : ℝ) else 0) := by
      exact (Probability.avg_equiv e
        (fun ω => if μ + s < f ω then (1 : ℝ) else 0)).symm
    _ ≤ Probability.avg (fun σ => if Probability.avg fp + s ≤ fp σ then (1 : ℝ) else 0) :=
      Probability.avg_le_avg hthreshold
    _ ≤ _ := htail

/-- The bijection `σ ↦ (Fintype.equivFin X).trans σ` from permutations of `Fin |X|` to
numberings of `X`. -/
def permEquivNumbering (X : Type*) [Fintype X] :
    Equiv.Perm (Fin (Fintype.card X)) ≃ Numbering X where
  toFun σ := (Fintype.equivFin X).trans σ
  invFun ν := (Fintype.equivFin X).symm.trans ν
  left_inv σ := by
    ext x
    simp
  right_inv ν := by
    ext x
    simp

theorem equiv_trans_swap_eq_swap_trans {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : β) :
    e.trans (Equiv.swap a b) =
      (Equiv.swap (e.symm a) (e.symm b)).trans e := by
  calc
    e.trans (Equiv.swap a b) =
        ((e.trans (Equiv.swap a b)).trans e.symm).trans e := by
      simp [Equiv.trans_assoc]
    _ = (Equiv.swap (e.symm a) (e.symm b)).trans e := by
      rw [Equiv.trans_swap_trans_symm]

/-- The bijection `σ ↦ e0.trans σ` from permutations of `Fin N` to bijections `X ≃ Fin N`. -/
def permEquivOrdering {X : Type*} {N : ℕ} (e0 : X ≃ Fin N) :
    Equiv.Perm (Fin N) ≃ (X ≃ Fin N) where
  toFun σ := e0.trans σ
  invFun ν := e0.symm.trans ν
  left_inv σ := by
    ext x
    simp
  right_inv ν := by
    ext x
    simp

open Classical in
/-- Chernoff bound for a uniform bijection `ν : X ≃ Fin N`: if `f` changes by at most `c` when `ν`
is precomposed with a transposition of `X`, then for `t ≥ 0`,
`P(f ≥ 𝔼 f + s) ≤ exp(N c² t² / 2 - t s)`. -/
theorem avg_ordering_indicator_le_exp {X : Type*} [Fintype X] (N : ℕ)
    (e0 : X ≃ Fin N) (f : (X ≃ Fin N) → ℝ) (c s t : ℝ)
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hswap : ∀ ν x y, |f ((Equiv.swap x y).trans ν) - f ν| ≤ c) :
    Probability.avg (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0) ≤
      Real.exp ((N : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
  let e := permEquivOrdering e0
  let fp : Equiv.Perm (Fin N) → ℝ := fun σ => f (e σ)
  have hfpSwap (σ : Equiv.Perm (Fin N)) (a b : Fin N) :
      |fp ((Equiv.swap a b).trans σ) - fp σ| ≤ c := by
    have heq : e ((Equiv.swap a b).trans σ) =
        (Equiv.swap (e0.symm a) (e0.symm b)).trans (e σ) := by
      change e0.trans ((Equiv.swap a b).trans σ) =
        (Equiv.swap (e0.symm a) (e0.symm b)).trans (e0.trans σ)
      rw [← Equiv.trans_assoc, equiv_trans_swap_eq_swap_trans]
      rw [Equiv.trans_assoc]
    dsimp only [fp]
    rw [heq]
    exact hswap _ _ _
  have hmean : Probability.avg fp = Probability.avg f := Probability.avg_equiv e f
  have htail := avg_perm_indicator_le_exp N fp c s t hc ht hfpSwap
  rw [hmean] at htail
  calc
    Probability.avg (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0) =
        Probability.avg (fun σ => if Probability.avg f + s ≤ fp σ then (1 : ℝ) else 0) := by
      exact (Probability.avg_equiv e
        (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0)).symm
    _ ≤ _ := htail

open Classical in
/-- The bound of `avg_ordering_indicator_le_exp` at a threshold above an upper bound `μ` of the
mean: if `𝔼 f ≤ μ`, then `P(f > μ + s) ≤ exp(N c² t² / 2 - t s)`. -/
theorem avg_ordering_indicator_above_le_exp {X : Type*} [Fintype X] (N : ℕ)
    (e0 : X ≃ Fin N) (f : (X ≃ Fin N) → ℝ) (μ c s t : ℝ)
    (hmean : Probability.avg f ≤ μ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hswap : ∀ ν x y, |f ((Equiv.swap x y).trans ν) - f ν| ≤ c) :
    Probability.avg (fun ν => if μ + s < f ν then (1 : ℝ) else 0) ≤
      Real.exp ((N : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
  have htail := avg_ordering_indicator_le_exp N e0 f c s t hc ht hswap
  calc
    Probability.avg (fun ν => if μ + s < f ν then (1 : ℝ) else 0) ≤
        Probability.avg (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro ν
      split_ifs with hbad hcon
      · norm_num
      · exfalso
        apply hcon
        linarith
      · norm_num
      · norm_num
    _ ≤ _ := htail

open Classical in
/-- Chernoff bound for a uniform numbering `ν` of `X`: if `f` changes by at most `c` when `ν` is
precomposed with a transposition of `X`, then for `t ≥ 0`,
`P(f ≥ 𝔼 f + s) ≤ exp(|X| c² t² / 2 - t s)`. -/
theorem avg_numbering_indicator_le_exp {X : Type*} [Fintype X]
    (f : Numbering X → ℝ) (c s t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hswap : ∀ ν x y, |f ((Equiv.swap x y).trans ν) - f ν| ≤ c) :
    Probability.avg (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0) ≤
      Real.exp ((Fintype.card X : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
  let e := permEquivNumbering X
  let fp : Equiv.Perm (Fin (Fintype.card X)) → ℝ := fun σ => f (e σ)
  have hfpSwap (σ : Equiv.Perm (Fin (Fintype.card X)))
      (a b : Fin (Fintype.card X)) :
      |fp ((Equiv.swap a b).trans σ) - fp σ| ≤ c := by
    let e0 := Fintype.equivFin X
    have heq : e ((Equiv.swap a b).trans σ) =
        (Equiv.swap (e0.symm a) (e0.symm b)).trans (e σ) := by
      change e0.trans ((Equiv.swap a b).trans σ) =
        (Equiv.swap (e0.symm a) (e0.symm b)).trans (e0.trans σ)
      rw [← Equiv.trans_assoc, equiv_trans_swap_eq_swap_trans]
      rw [Equiv.trans_assoc]
    dsimp only [fp]
    rw [heq]
    exact hswap _ _ _
  have hmean : Probability.avg fp = Probability.avg f := Probability.avg_equiv e f
  have htail := avg_perm_indicator_le_exp (Fintype.card X) fp c s t hc ht hfpSwap
  rw [hmean] at htail
  calc
    Probability.avg (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0) =
        Probability.avg (fun σ => if Probability.avg f + s ≤ fp σ then (1 : ℝ) else 0) := by
      exact (Probability.avg_equiv e
        (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0)).symm
    _ ≤ _ := htail

open Classical in
/-- The bound of `avg_numbering_indicator_le_exp` at a threshold above an upper bound `μ` of the
mean: if `𝔼 f ≤ μ`, then `P(f > μ + s) ≤ exp(|X| c² t² / 2 - t s)`. -/
theorem avg_numbering_indicator_above_le_exp {X : Type*} [Fintype X]
    (f : Numbering X → ℝ) (μ c s t : ℝ) (hmean : Probability.avg f ≤ μ)
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hswap : ∀ ν x y, |f ((Equiv.swap x y).trans ν) - f ν| ≤ c) :
    Probability.avg (fun ν => if μ + s < f ν then (1 : ℝ) else 0) ≤
      Real.exp ((Fintype.card X : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
  have htail := avg_numbering_indicator_le_exp f c s t hc ht hswap
  calc
    Probability.avg (fun ν => if μ + s < f ν then (1 : ℝ) else 0) ≤
        Probability.avg (fun ν => if Probability.avg f + s ≤ f ν then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro ν
      split_ifs with hbad hcon
      · norm_num
      · exfalso
        apply hcon
        linarith
      · norm_num
      · norm_num
    _ ≤ _ := htail

open Classical in
/-- `avg_numbering_indicator_above_le_exp` with `|X|` replaced by any `N` with `|X| = N`. -/
theorem avg_numbering_indicator_above_le_exp_of_card {X : Type*} [Fintype X]
    (N : ℕ) (hcard : Fintype.card X = N) (f : Numbering X → ℝ)
    (μ c s t : ℝ) (hmean : Probability.avg f ≤ μ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hswap : ∀ ν x y, |f ((Equiv.swap x y).trans ν) - f ν| ≤ c) :
    Probability.avg (fun ν => if μ + s < f ν then (1 : ℝ) else 0) ≤
      Real.exp ((N : ℝ) * c ^ 2 * t ^ 2 / 2 - t * s) := by
  simpa [hcard] using
    (avg_numbering_indicator_above_le_exp f μ c s t hmean hc ht hswap)

end Probability
