import PCP.MRTwoQuery.Encoded.WalkSource
import PCP.Repetition.ExpanderWalkHitter

/-!
# Frontier expander-walk hitting bounds

A fixed power of the dyadic rotation family bounds the probability that every visit stays inside an event of density at most `3/4`.
-/

namespace PCP.MRTwoQuery
open Probability
open scoped BigOperators RealInnerProductSpace
/-- Restrict an averaging operator to a set using its contraction on zero-sum functions. -/
theorem restrictedAveraging_norm_le {V : Type} [Fintype V] [Nonempty V] {lam : ℝ}
    (hlam : 0 ≤ lam) (op : (V → ℝ) → V → ℝ)
    (hadd : ∀ f g, op (f + g) = op f + op g)
    (hconst : ∀ c : ℝ, op (fun _ => c) = fun _ => c)
    (hdecay : ∀ g : EuclideanSpace ℝ V, (∑ v, g v) = 0 →
      ‖(WithLp.toLp 2 (op (fun v => g v)) : EuclideanSpace ℝ V)‖ ≤ lam * ‖g‖)
    (A : V → Prop) (f : EuclideanSpace ℝ V) (hf : restrictVec A f = f) :
    ‖restrictVec A (WithLp.toLp 2 (op (fun v => f v)))‖ ≤ (eventProb A+lam)*‖f‖ := by
  classical
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  let S : ℝ := ∑ v : V, f v
  let c := S/N
  let par : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => c)
  let perp : EuclideanSpace ℝ V := f-par
  have hsum : (∑ v : V, perp v)=0 := by
    change (∑ v : V, (f v-c))=0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change S-N*(S/N)=0
    field_simp
    ring
  have hsplit : f=par+perp := by dsimp only [perp]; abel
  have horth : (⟪par,perp⟫:ℝ)=0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [par,star_trivial]
    rw [← Finset.sum_mul,hsum,zero_mul]
  have hpyth : ‖f‖^2=‖par‖^2+‖perp‖^2 := by
    rw [hsplit,norm_add_sq_real,horth]
    ring
  have hperp : ‖perp‖ ≤ ‖f‖ := by
    nlinarith only [hpyth,sq_nonneg ‖par‖,norm_nonneg f,norm_nonneg perp]
  have hnSq (g : EuclideanSpace ℝ V) : ‖g‖^2=∑ v : V,(g v)^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
    apply Finset.sum_congr rfl
    intro v _
    rw [Real.norm_eq_abs,sq_abs]
  have hMsplit : (WithLp.toLp 2 (op (fun v => f v)) : EuclideanSpace ℝ V) =
      par+WithLp.toLp 2 (op (fun v => perp v)) := by
    have heq : (fun v => f v) = (fun _ : V => c) + (fun v => perp v) := by
      funext v
      exact congrArg (fun x : EuclideanSpace ℝ V => x v) hsplit
    rw [heq, hadd, hconst]
    rfl
  let mu := eventProb A
  let NA : ℝ := ∑ v : V, if A v then (1:ℝ) else 0
  have hmu : 0 ≤ mu := eventProb_nonneg _
  have hNA : NA=mu*N := by
    change (∑ v : V, if A v then (1:ℝ) else 0) = eventProb A*(Fintype.card V:ℝ)
    unfold Probability.eventProb Probability.avg
    rw [div_mul_cancel₀ _ (ne_of_gt hN)]
  have hnormPar : ‖restrictVec A par‖^2=c^2*NA := by
    rw [hnSq]
    dsimp only [NA]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [restrictVec_apply,par]
    by_cases h : A v <;> simp [h]
  have hzero (v : V) (h : ¬ A v) : f v=0 := by
    have hh := congrArg (fun x : EuclideanSpace ℝ V => x v) hf
    simpa only [restrictVec_apply,ite_eq_right h] using hh.symm
  have hCS : S^2 ≤ NA*‖f‖^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => if A v then (1:ℝ) else 0) (fun v => f v)
    have hleft : (∑ v : V, (if A v then (1:ℝ) else 0)*f v)=S := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : A v <;> simp [h,hzero v]
    have hcount : (∑ v : V, (if A v then (1:ℝ) else 0)^2)=NA := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : A v <;> simp [h]
    rw [hleft,hcount,← hnSq] at hh
    exact hh
  have hc : S=c*N := by dsimp only [c]; field_simp
  have hscale : c^2*N ≤ mu*‖f‖^2 := by
    rw [hc,hNA] at hCS
    nlinarith only [hCS,hN]
  have hparSq : ‖restrictVec A par‖^2 ≤ mu^2*‖f‖^2 := by
    rw [hnormPar,hNA]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hmu]
  have hpar : ‖restrictVec A par‖ ≤ mu*‖f‖ := by
    have hnon : 0 ≤ mu*‖f‖ := mul_nonneg hmu (norm_nonneg _)
    nlinarith only [hparSq,hnon,norm_nonneg (restrictVec A par)]
  calc
    ‖restrictVec A (WithLp.toLp 2 (op (fun v => f v)))‖ =
        ‖restrictVec A par+restrictVec A (WithLp.toLp 2 (op (fun v => perp v)))‖ := by
          rw [hMsplit,restrictVec_add]
    _ ≤ ‖restrictVec A par‖+‖restrictVec A (WithLp.toLp 2 (op (fun v => perp v)))‖ := norm_add_le _ _
    _ ≤ mu*‖f‖+lam*‖perp‖ := add_le_add hpar
      ((norm_restrictVec_le A _).trans (hdecay perp hsum))
    _ ≤ mu*‖f‖+lam*‖f‖ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hperp hlam)
    _ = (eventProb A+lam)*‖f‖ := by dsimp only [mu]; ring

open scoped BigOperators in
theorem frontierWalk_restricted_norm_le {V D : Type}
    [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    (G : Cslib.RotationMap V D) {lam : ℝ}
    (hlam : 0 ≤ lam) (hspec : G.spectralExpansion ≤ lam)
    (A : V → Prop) (f : EuclideanSpace ℝ V) (hf : restrictVec A f = f) :
    ‖restrictVec A (WithLp.toLp 2 (G.walk (fun v => f v)))‖ ≤ (eventProb A+lam)*‖f‖ := by
  apply restrictedAveraging_norm_le hlam G.walk G.walk.map_add G.walk_const _ A f hf
  intro g hg
  have hmean : (𝔼 v, g v) = 0 := by
    simp [Finset.expect, hg]
  have hsq := (G.spectralExpansion_le_iff hlam).mp hspec (fun v => g v) hmean
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mul_pow, ← Cslib.RotationMap.card_mul_expect_sq, ← Cslib.RotationMap.card_mul_expect_sq,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)

open Classical in
/-- `frontierWalkSurvival G A k v` is the probability that a `k`-step walk from `v` stays in `A`
(including `v`), defined by the recurrence `s₀ = 1_A`, `s_{k+1} = 1_A · G s_k`. -/
noncomputable def frontierWalkSurvival {V D : Type} [Fintype D] (G : Cslib.RotationMap V D) (A : V → Prop) : ℕ → V → ℝ :=
  Nat.rec (fun v => if A v then 1 else 0) (fun _ f v => if A v then G.walk f v else 0)
/-- The survival recurrence equals the probability, over the `k` step choices, that the walk
from `v` stays in `A` at all `k + 1` times. -/
theorem frontierWalkSurvival_eq_prob {V D : Type} [Fintype D] (G : Cslib.RotationMap V D) (A : V → Prop) (k : ℕ) (v : V) :
    frontierWalkSurvival G A k v = Probability.eventProb
      (fun coins : Fin k → D => ∀ j : Fin (k+1), A (G.walkAt (v, coins) j.val)) := by
  classical
  induction k generalizing v with
  | zero =>
    simp only [frontierWalkSurvival,Nat.rec_zero]
    have hevent : (fun coins : Fin 0 → D => ∀ j : Fin 1, A (G.walkAt (v, coins) j.val)) =
        (fun _ => A v) := by
      funext coins
      apply propext
      simp only [Fin.forall_fin_one,Fin.val_zero,Cslib.RotationMap.walkAt_zero]
    rw [hevent,Probability.eventProb_const]
    rfl
  | succ k ih =>
    have hevent (i : D) (coins : Fin k → D) :
        (∀ j : Fin (k+2), A (G.walkAt (v, Fin.cons i coins) j.val)) ↔
        A v ∧ ∀ j : Fin (k+1), A (G.walkAt (G.neighbor v i, coins) j.val) := by
      rw [Fin.forall_fin_succ]
      simp only [Fin.val_zero,Cslib.RotationMap.walkAt_zero,Fin.val_succ,G.walkAt_cons_succ]
    rw [Probability.eventProb_equiv (Fin.consEquiv (fun _ : Fin (k+1) => D)).symm
      _ (fun p : D × (Fin k → D) => A v ∧
        ∀ j : Fin (k+1), A (G.walkAt (G.neighbor v p.1, p.2) j.val))]
    · unfold Probability.eventProb
      rw [Probability.avg_prod_eq_avg_right]
      change (if A v then G.walk (frontierWalkSurvival G A k) v else 0) = _
      by_cases h : A v
      · simp only [h,true_and,ite_true]
        simp only [Probability.eventProb] at ih
        rw [Cslib.RotationMap.walk_apply]
        unfold Probability.avg Finset.expect
        simp only [NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Finset.card_univ,
          ← div_eq_inv_mul]
        apply congrArg (fun x : ℝ => x/(Fintype.card D:ℝ))
        apply Finset.sum_congr rfl
        intro i _
        rw [ih (G.neighbor v i)]
        unfold Probability.avg
        apply congrArg (fun x : ℝ => x/(Fintype.card (Fin k → D):ℝ))
        apply Finset.sum_congr rfl
        intro coins _
        exact ite_decidable_irrelevant _ _ _ _ _
      · simp [h, Probability.avg]
    · intro coins
      change (∀ j : Fin (k+2), A (G.walkAt (v, coins) j.val)) ↔
        A v ∧ ∀ j : Fin (k+1), A (G.walkAt (G.neighbor v (coins 0), Fin.tail coins) j.val)
      have hh := hevent (coins 0) (Fin.tail coins)
      rw [Fin.cons_self_tail] at hh
      exact hh

/-- Bound the probability that all visits of a Frontier walk stay in a set. -/
theorem frontierWalk_stay_prob_le {V D : Type} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    (G : Cslib.RotationMap V D) {lam theta : ℝ}
    (hlam : 0 ≤ lam) (hspec : G.spectralExpansion ≤ lam) (htheta : 0 ≤ theta)
    (A : V → Prop) (hbound : Probability.eventProb A+lam ≤ theta) (k : ℕ) :
    Probability.eventProb (fun sample : V × (Fin k → D) =>
      ∀ j : Fin (k+1), A (G.walkAt sample j.val)) ≤ theta^k := by
  classical
  let q := fun k => (WithLp.toLp 2 (frontierWalkSurvival G A k) : EuclideanSpace ℝ V)
  let one : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => 1)
  have hfixed (k : ℕ) : restrictVec A (q k)=q k := by
    ext v
    cases k <;> by_cases h : A v <;> simp [q,frontierWalkSurvival,restrictVec_apply,h]
  have hstep (k : ℕ) : ‖q (k+1)‖ ≤ theta*‖q k‖ := by
    have hh := frontierWalk_restricted_norm_le G hlam hspec A (q k) (hfixed k)
    have heq : restrictVec A (WithLp.toLp 2 (G.walk (fun v => q k v)))=q (k+1) := by
      ext v
      simp only [q,frontierWalkSurvival,restrictVec_apply]
    rw [heq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  have hq0 : ‖q 0‖ ≤ ‖one‖ := by
    have heq : q 0=restrictVec A one := by
      ext v
      simp only [q,one,frontierWalkSurvival,restrictVec_apply,Nat.rec_zero]
    rw [heq]
    exact norm_restrictVec_le A one
  have hnorm (k : ℕ) : ‖q k‖ ≤ theta^k*‖one‖ := by
    induction k with
    | zero => simpa only [pow_zero,one_mul] using hq0
    | succ k ih => calc
        ‖q (k+1)‖ ≤ theta*‖q k‖ := hstep k
        _ ≤ theta*(theta^k*‖one‖) := mul_le_mul_of_nonneg_left ih htheta
        _ = theta^(k+1)*‖one‖ := by ring
  have hinner : (⟪one,q k⟫:ℝ)=∑ v : V,frontierWalkSurvival G A k v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [one,q,star_trivial,mul_one]
  have honeSq : ‖one‖^2=(Fintype.card V:ℝ) := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
    simp [one]
  have hN : (0:ℝ)<Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card V)
  have hsum : (∑ v : V,frontierWalkSurvival G A k v) ≤ theta^k*(Fintype.card V:ℝ) := by
    calc
      _ = (⟪one,q k⟫:ℝ) := hinner.symm
      _ ≤ ‖one‖*‖q k‖ := real_inner_le_norm _ _
      _ ≤ ‖one‖*(theta^k*‖one‖) := mul_le_mul_of_nonneg_left (hnorm k) (norm_nonneg _)
      _ = theta^k*(Fintype.card V:ℝ) := by rw [← honeSq]; ring
  unfold Probability.eventProb
  rw [Probability.avg_prod_eq_avg_right]
  change Probability.avg (fun v : V => Probability.eventProb
    (fun coins : Fin k → D => ∀ j : Fin (k+1), A (G.walkAt (v,coins) j.val))) ≤ _
  simp_rw [← frontierWalkSurvival_eq_prob]
  exact (div_le_iff₀ hN).mpr hsum

attribute [local irreducible] frontierDyadicLambda arithmeticCoinWidth arithmeticDegree

/-- A single power of the Frontier dyadic family amplifies every density-`3/4` event. -/
theorem frontierDyadicWalk_power_bound :
    ∃ u : ℕ, 0 < u ∧ ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → Prop),
      eventProb A ≤ (3/4 : ℝ) → ∀ k : ℕ,
      eventProb (fun p : Fin n × (Fin k → Fin u → FrontierDyadicLabel) =>
        ∀ j : Fin (k+1), A (((frontierDyadicExpander n).pow u).walkAt p j.val)) ≤ (7/8 : ℝ)^k := by
  obtain ⟨u,hu⟩ := PCP.exists_pow_spectralGap_le (D := 1) (lam := frontierDyadicLambda)
    (by decide) (by simpa only [Nat.cast_one] using frontierDyadicLambda_lt_one)
    (by norm_num : (0:ℝ) < 1/8)
  simp only [Nat.cast_one, div_one] at hu
  have hupos : 0 < u := by
    by_contra h
    rw [show u = 0 by omega, pow_zero] at hu
    norm_num at hu
  refine ⟨u,hupos,fun n hn A hA k => ?_⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty FrontierDyadicLabel := ⟨.inl (.inr 0)⟩
  have hnon : 0 ≤ frontierDyadicLambda :=
    (frontierDyadicExpander n).spectralExpansion_nonneg.trans (frontierDyadicExpander_spectral n)
  have hspec : ((frontierDyadicExpander n).pow u).spectralExpansion ≤ frontierDyadicLambda^u :=
    ((frontierDyadicExpander n).spectralExpansion_pow_le u).trans (by
      gcongr
      exact frontierDyadicExpander_spectral n)
  exact frontierWalk_stay_prob_le _ (pow_nonneg hnon _) hspec (by norm_num)
    A (by linarith) k

end PCP.MRTwoQuery
