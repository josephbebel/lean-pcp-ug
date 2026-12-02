import PCP.GoldreichSudan.InnerVerifier.Composition
import PCP.Composition.PaperSoundness

/-!
# Quantitative Proposition 5.3

This file proves the additive, smooth-query form of Goldreich--Sudan Proposition 5.3 needed by
the regularized truncated-FS outer tester.  The proof keeps the complete local rejection average,
splits outer coins at the paper threshold `γδ/2`, and applies the two exact query marginals before
forgetting either queried coordinate.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped BigOperators

namespace Prop53

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {q b p a : ℕ} {δ γ : ℝ}

/-- The paper's low/high local-rejection split, retaining a satisfying tuple in both categories.
In the low category augmented soundness supplies the quantitative correction; in the high
category homogeneity supplies the zero tuple and the outer proof charges the entire category by
Markov's inequality at `γδ/2`. -/
theorem exists_sat_tuple_with_low_close
    (V : LinearInnerVerifier F q b p a δ γ)
    (L : LinearConditions F (q * b))
    (X : OracleIdx q V.n V.N → Sym F a) :
    ∃ x : Fin q → Sym F b, L.Sat (flatten x) ∧
      (V.rejProb L X < γ * (δ / 2) →
        V.epsilon L X x ≤ V.rejProb L X / γ) := by
  by_cases hlow : V.rejProb L X < γ * (δ / 2)
  · obtain ⟨x, hsat, heps⟩ :=
      LinearInnerVerifierData.exists_close_of_rejProb_lt V L X hlow
    exact ⟨x, hsat, fun _ => heps⟩
  · refine ⟨0, ?_, fun h => (hlow h).elim⟩
    simp [LinearConditions.Sat]

/-- Proposition 5.3's categorywise correction step for a two-query tester whose two queried
slots jointly cover the outer carrier up to the factor `κ`.  The first bound charges an outer
rejection to one of the two high-category query collisions.  Aggregate coverage changes only
the physical input-block estimate; the complete curve/proof carrier remains averaged over the
outer randomness itself. -/
theorem exists_categorywise_correction_of_aggregate_coverage
    {Nout : ℕ} {RandOut : Type} [Fintype RandOut] [Nonempty RandOut]
    (T : LinearCodewordTester F Nout b 2 RandOut)
    (V : LinearInnerVerifier F 2 b p a δ γ)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hCoverage : ∀ (f : Fin Nout → ℝ), (∀ i, 0 ≤ f i) →
      Probability.avg f ≤ κ * Probability.avg (fun omega : RandOut =>
        f (T.query omega 0) + f (T.query omega 1)))
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a) :
    ∃ y : Fin Nout → Sym F b,
      T.rejProb y ≤ 2 * ((tester T V).rejProb w / (γ * (δ / 2))) ∧
      Probability.avg (fun i : Fin Nout =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i))) ≤
        2 * κ * ((tester T V).rejProb w / γ +
          (tester T V).rejProb w / (γ * (δ / 2))) ∧
      Probability.avg (fun omega : RandOut =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
          (V.P (T.cond omega) (fun t => y (T.query omega t)))) ≤
        (tester T V).rejProb w / γ + (tester T V).rejProb w / (γ * (δ / 2)) := by
  classical
  let localOracle (omega : RandOut) : OracleIdx 2 V.n V.N → Sym F a :=
    fun z => rawWord V w (remap T V omega z)
  let localRej (omega : RandOut) : ℝ := V.rejProb (T.cond omega) (localOracle omega)
  have hlocal : ∀ omega : RandOut, ∃ x : Fin 2 → Sym F b,
      (T.cond omega).Sat (flatten x) ∧
        (localRej omega < γ * (δ / 2) →
          V.epsilon (T.cond omega) (localOracle omega) x ≤ localRej omega / γ) := by
    intro omega
    exact exists_sat_tuple_with_low_close V (T.cond omega) (localOracle omega)
  let x (omega : RandOut) : Fin 2 → Sym F b := Classical.choose (hlocal omega)
  have hxSat (omega : RandOut) : (T.cond omega).Sat (flatten (x omega)) :=
    (Classical.choose_spec (hlocal omega)).1
  have hxLow (omega : RandOut) (hlow : localRej omega < γ * (δ / 2)) :
      V.epsilon (T.cond omega) (localOracle omega) (x omega) ≤ localRej omega / γ :=
    (Classical.choose_spec (hlocal omega)).2 hlow
  have hr : (tester T V).rejProb w = Probability.avg localRej := by
    simpa [localOracle, localRej] using tester_rejProb_eq_avg_localRej T V w
  have hlocalRej_nonneg (omega : RandOut) : 0 ≤ localRej omega :=
    Probability.eventProb_nonneg _
  let Xblock (i : Fin Nout) : Fin V.n → Sym F a :=
    fun j => rawWord V w (Sum.inl (i, j))
  have hclosest : ∀ i : Fin Nout, ∃ yi : Sym F b,
      PCP.RobustLTC.relativeDistance (Xblock i) (V.E yi) =
        PCP.RobustLTC.distanceToCode (Set.range V.E) (Xblock i) := by
    intro i
    obtain ⟨_e, ⟨yi, rfl⟩, he⟩ :=
      Aux.exists_relativeDistance_eq_distanceToCode (Xblock i)
        (show (Set.range V.E).Nonempty from ⟨V.E 0, ⟨0, rfl⟩⟩)
    exact ⟨yi, he⟩
  let y (i : Fin Nout) : Sym F b := Classical.choose (hclosest i)
  have hyClosest (i : Fin Nout) :
      PCP.RobustLTC.relativeDistance (Xblock i) (V.E (y i)) =
        PCP.RobustLTC.distanceToCode (Set.range V.E) (Xblock i) :=
    Classical.choose_spec (hclosest i)
  have hxBlockLow (omega : RandOut) (t : Fin 2)
      (hlow : localRej omega < γ * (δ / 2)) :
      PCP.RobustLTC.relativeDistance (Xblock (T.query omega t)) (V.E (x omega t))
        ≤ localRej omega / γ := by
    have hcomponent := LinearInnerVerifierData.relDistAt_le_epsilon
      (T.cond omega) (localOracle omega) (x omega) (Fin.castSucc t)
    have h := hcomponent.trans (hxLow omega hlow)
    simpa [LinearInnerVerifierData.relDistAt, localOracle, Xblock, remap] using h
  have hyBlockLe (omega : RandOut) (t : Fin 2) :
      PCP.RobustLTC.relativeDistance (Xblock (T.query omega t)) (V.E (y (T.query omega t))) ≤
        PCP.RobustLTC.relativeDistance (Xblock (T.query omega t)) (V.E (x omega t)) := by
    rw [hyClosest]
    exact PCP.RobustLTC.distanceToCode_le ⟨x omega t, rfl⟩
  have hxyLow (omega : RandOut) (t : Fin 2)
      (hlow : localRej omega < γ * (δ / 2)) :
      x omega t = y (T.query omega t) := by
    have hratio : localRej omega / γ < δ / 2 := by
      rw [div_lt_iff₀ V.γ_pos]
      simpa [mul_comm] using hlow
    apply V.E_unique_decode (X := Xblock (T.query omega t))
    · rw [PCP.RobustLTC.relativeDistance_comm]
      exact (hxBlockLow omega t hlow).trans_lt hratio
    · rw [PCP.RobustLTC.relativeDistance_comm]
      exact ((hyBlockLe omega t).trans (hxBlockLow omega t hlow)).trans_lt hratio
  have hthreshold : 0 < γ * (δ / 2) := mul_pos V.γ_pos (half_pos V.δ_pos)
  have hmarkov :
      Probability.eventProb (fun omega : RandOut => γ * (δ / 2) ≤ localRej omega) ≤
        Probability.avg localRej / (γ * (δ / 2)) := by
    simpa [Probability.eventProb] using
      (Probability.avg_indicator_ge_le_div_avg localRej hlocalRej_nonneg
        (γ * (δ / 2)) hthreshold)
  have hmismatch (t : Fin 2) :
      Probability.eventProb (fun omega : RandOut => x omega t ≠ y (T.query omega t)) ≤
        Probability.avg localRej / (γ * (δ / 2)) := by
    exact (Probability.eventProb_mono (fun omega hne =>
      le_of_not_gt (fun hlow => hne (hxyLow omega t hlow)))).trans hmarkov
  have houterSubset (omega : RandOut) (hreject : ¬T.accepts y omega) :
      x omega 0 ≠ y (T.query omega 0) ∨ x omega 1 ≠ y (T.query omega 1) := by
    by_contra hnone
    push Not at hnone
    have htuple : x omega = fun t => y (T.query omega t) := by
      funext t
      fin_cases t
      · exact hnone.1
      · exact hnone.2
    apply hreject
    unfold LinearCodewordTester.accepts
    have hsat := hxSat omega
    rw [htuple] at hsat
    rw [show T.view y omega = flatten (fun t => y (T.query omega t)) by
      funext i
      rfl]
    exact hsat
  have hyRej : T.rejProb y ≤ 2 * (Probability.avg localRej / (γ * (δ / 2))) := by
    calc
      T.rejProb y ≤ Probability.eventProb (fun omega : RandOut =>
          x omega 0 ≠ y (T.query omega 0) ∨ x omega 1 ≠ y (T.query omega 1)) :=
        Probability.eventProb_mono houterSubset
      _ ≤ Probability.eventProb (fun omega : RandOut => x omega 0 ≠ y (T.query omega 0)) +
          Probability.eventProb (fun omega : RandOut => x omega 1 ≠ y (T.query omega 1)) :=
        Probability.eventProb_or_le _ _
      _ ≤ 2 * (Probability.avg localRej / (γ * (δ / 2))) := by
        linarith [hmismatch (0 : Fin 2), hmismatch (1 : Fin 2)]
  have hpointE (omega : RandOut) (t : Fin 2) :
      PCP.RobustLTC.relativeDistance
          (Xblock (T.query omega t)) (V.E (y (T.query omega t))) ≤
        localRej omega / γ +
          (if γ * (δ / 2) ≤ localRej omega then (1 : ℝ) else 0) := by
    by_cases hlow : localRej omega < γ * (δ / 2)
    · rw [ite_eq_right (not_le_of_gt hlow)]
      exact (hyBlockLe omega t).trans (by
        simpa only [add_zero] using hxBlockLow omega t hlow)
    · rw [ite_eq_left (le_of_not_gt hlow)]
      have hone := IVComp.relativeDistance_le_one
        (Xblock (T.query omega t)) (V.E (y (T.query omega t)))
      have hdiv : 0 ≤ localRej omega / γ :=
        div_nonneg (hlocalRej_nonneg omega) V.γ_pos.le
      linarith
  have havgDiv : Probability.avg (fun omega : RandOut => localRej omega / γ) =
      Probability.avg localRej / γ := by
    simpa [div_eq_mul_inv, mul_comm] using Probability.avg_mul_left γ⁻¹ localRej
  let e : Fin Nout → ℝ := fun i =>
    PCP.RobustLTC.relativeDistance (Xblock i) (V.E (y i))
  have he_nonneg (i : Fin Nout) : 0 ≤ e i :=
    PCP.RobustLTC.relativeDistance_nonneg _ _
  have hslotE (t : Fin 2) :
      Probability.avg (fun omega : RandOut => e (T.query omega t)) ≤
        Probability.avg localRej / γ + Probability.avg localRej / (γ * (δ / 2)) := by
    calc
      _ ≤ Probability.avg (fun omega : RandOut =>
          localRej omega / γ +
            (if γ * (δ / 2) ≤ localRej omega then (1 : ℝ) else 0)) :=
        Probability.avg_le_avg (fun omega => hpointE omega t)
      _ = Probability.avg localRej / γ +
          Probability.eventProb (fun omega : RandOut => γ * (δ / 2) ≤ localRej omega) := by
        rw [Probability.avg_add, havgDiv]
        rfl
      _ ≤ Probability.avg localRej / γ + Probability.avg localRej / (γ * (δ / 2)) := by
        linarith
  have hqueryE :
      Probability.avg (fun omega : RandOut =>
          e (T.query omega 0) + e (T.query omega 1)) ≤
        2 * (Probability.avg localRej / γ + Probability.avg localRej / (γ * (δ / 2))) := by
    rw [Probability.avg_add]
    linarith [hslotE (0 : Fin 2), hslotE (1 : Fin 2)]
  have hEavg :
      Probability.avg (fun i : Fin Nout =>
        PCP.RobustLTC.relativeDistance (Xblock i) (V.E (y i))) ≤
        2 * κ * (Probability.avg localRej / γ + Probability.avg localRej / (γ * (δ / 2))) := by
    calc
      _ = Probability.avg e := rfl
      _ ≤ κ * Probability.avg (fun omega : RandOut =>
          e (T.query omega 0) + e (T.query omega 1)) := hCoverage e he_nonneg
      _ ≤ κ * (2 * (Probability.avg localRej / γ +
          Probability.avg localRej / (γ * (δ / 2)))) :=
        mul_le_mul_of_nonneg_left hqueryE hκ
      _ = 2 * κ * (Probability.avg localRej / γ +
          Probability.avg localRej / (γ * (δ / 2))) := by ring
  let Yblock (omega : RandOut) : Fin V.N → Sym F a :=
    fun j => rawWord V w (Sum.inr (omega, j))
  have hproofLow (omega : RandOut) (hlow : localRej omega < γ * (δ / 2)) :
      PCP.RobustLTC.relativeDistance (Yblock omega) (V.P (T.cond omega) (x omega))
        ≤ localRej omega / γ := by
    have hcomponent := LinearInnerVerifierData.relDistAt_le_epsilon
      (T.cond omega) (localOracle omega) (x omega) (Fin.last 2)
    have hcomponent' : PCP.RobustLTC.relativeDistance
        (fun j => localOracle omega (Sum.inr j)) (V.P (T.cond omega) (x omega)) ≤
        V.epsilon (T.cond omega) (localOracle omega) (x omega) := by
      simpa only [LinearInnerVerifierData.relDistAt, Fin.snoc_last] using hcomponent
    have h := hcomponent'.trans (hxLow omega hlow)
    simpa [localOracle, Yblock, remap] using h
  have hpointP (omega : RandOut) :
      PCP.RobustLTC.relativeDistance
          (Yblock omega) (V.P (T.cond omega) (fun t => y (T.query omega t))) ≤
        localRej omega / γ +
          (if γ * (δ / 2) ≤ localRej omega then (1 : ℝ) else 0) := by
    by_cases hlow : localRej omega < γ * (δ / 2)
    · rw [ite_eq_right (not_le_of_gt hlow)]
      have htuple : x omega = fun t => y (T.query omega t) := by
        funext t
        exact hxyLow omega t hlow
      simpa [htuple] using hproofLow omega hlow
    · rw [ite_eq_left (le_of_not_gt hlow)]
      have hone := IVComp.relativeDistance_le_one
        (Yblock omega) (V.P (T.cond omega) (fun t => y (T.query omega t)))
      have hdiv : 0 ≤ localRej omega / γ :=
        div_nonneg (hlocalRej_nonneg omega) V.γ_pos.le
      linarith
  have hPavg :
      Probability.avg (fun omega : RandOut =>
        PCP.RobustLTC.relativeDistance
          (Yblock omega) (V.P (T.cond omega) (fun t => y (T.query omega t)))) ≤
        Probability.avg localRej / γ + Probability.avg localRej / (γ * (δ / 2)) := by
    calc
      _ ≤ Probability.avg (fun omega : RandOut =>
          localRej omega / γ +
            (if γ * (δ / 2) ≤ localRej omega then (1 : ℝ) else 0)) :=
        Probability.avg_le_avg hpointP
      _ = Probability.avg localRej / γ +
          Probability.eventProb (fun omega : RandOut => γ * (δ / 2) ≤ localRej omega) := by
        rw [Probability.avg_add, havgDiv]
        rfl
      _ ≤ Probability.avg localRej / γ + Probability.avg localRej / (γ * (δ / 2)) := by
        linarith
  refine ⟨y, ?_, ?_, ?_⟩
  · simpa [hr] using hyRej
  · simpa [Xblock, hr] using hEavg
  · simpa [Yblock, hr] using hPavg

/-- Proposition 5.3's exact-slot-marginal specialization.  Two uniform slots give aggregate
coverage with `κ = 1/2`, recovering the sharp physical correction estimate above. -/
theorem exists_categorywise_correction
    {Nout : ℕ} {RandOut : Type} [Fintype RandOut] [Nonempty RandOut]
    (T : LinearCodewordTester F Nout b 2 RandOut)
    (V : LinearInnerVerifier F 2 b p a δ γ)
    (hMarginal : ∀ (t : Fin 2) (f : Fin Nout → ℝ),
      Probability.avg (fun omega : RandOut => f (T.query omega t)) = Probability.avg f)
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a) :
    ∃ y : Fin Nout → Sym F b,
      T.rejProb y ≤ 2 * ((tester T V).rejProb w / (γ * (δ / 2))) ∧
      Probability.avg (fun i : Fin Nout =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i))) ≤
        (tester T V).rejProb w / γ + (tester T V).rejProb w / (γ * (δ / 2)) ∧
      Probability.avg (fun omega : RandOut =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
          (V.P (T.cond omega) (fun t => y (T.query omega t)))) ≤
        (tester T V).rejProb w / γ + (tester T V).rejProb w / (γ * (δ / 2)) := by
  have hCoverage : ∀ (f : Fin Nout → ℝ), (∀ i, 0 ≤ f i) →
      Probability.avg f ≤ (1 / 2 : ℝ) * Probability.avg (fun omega : RandOut =>
        f (T.query omega 0) + f (T.query omega 1)) := by
    intro f _hf
    rw [Probability.avg_add, hMarginal 0 f, hMarginal 1 f]
    linarith
  simpa using exists_categorywise_correction_of_aggregate_coverage
    T V (1 / 2 : ℝ) (by norm_num) hCoverage w

/-- The final arithmetic of quantitative Proposition 5.3: substituting the decoded outer-word
distance into the two physical correction terms, with the coefficient collected as
`2 + 8/δ + 12/(cOut*δ)`, the form used by Theorem 5.7. -/
theorem quantitative_endpoint_arithmetic
    (cOut oOut δ γ r Dout D : ℝ)
    (hcOut : 0 < cOut) (hδ : 0 < δ) (hγ : 0 < γ) (hr : 0 ≤ r)
    (hDout : Dout ≤ oOut / cOut + 4 * r / (cOut * γ * δ))
    (hD : D ≤ 2 * (r / γ + r / (γ * (δ / 2))) + 3 * Dout) :
    D ≤ (2 + 8 / δ + 12 / (cOut * δ)) * r / γ + 3 * oOut / cOut := by
  have hthreshold : r / (γ * (δ / 2)) = 2 * r / (γ * δ) := by
    field_simp [hγ.ne', hδ.ne']
  rw [hthreshold] at hD
  have hD' : D ≤ 2 * (r / γ + 2 * r / (γ * δ)) +
      3 * (oOut / cOut + 4 * r / (cOut * γ * δ)) := by
    linarith
  field_simp [hcOut.ne', hγ.ne', hδ.ne'] at hD' ⊢
  nlinarith [hcOut, hγ, hδ, hr]

set_option maxHeartbeats 1000000 in
/-- Quantitative additive Proposition 5.3 for two-query outer testers whose queries have exact
uniform marginals, as in the corrected Goldreich--Sudan construction.  The statement keeps the
outer additive slack `oOut` and gives the explicit soundness coefficient
`c = 1/(2 + 8/δ + 12/(cOut*δ))` used in Theorem 5.7. -/
theorem quantitative_soundness_of_uniform_queries
    {K Nout : ℕ} {RandOut : Type} [Fintype RandOut] [Nonempty RandOut]
    (C : BlockCode F b K Nout)
    (T : LinearCodewordTester F Nout b 2 RandOut)
    (V : LinearInnerVerifier F 2 b p a δ γ)
    (cOut oOut : ℝ) (hcOut : 0 < cOut) (hNout : 0 < Nout)
    (hOut : T.RejectsFar (Set.range C.encode) cOut oOut)
    (hMarginal : ∀ (t : Fin 2) (f : Fin Nout → ℝ),
      Probability.avg (fun omega : RandOut => f (T.query omega t)) = Probability.avg f)
    (w : Fin (Nout * V.n + Fintype.card RandOut * V.N) → Sym F a) :
    let B : ℝ := 2 + 8 / δ + 12 / (cOut * δ)
    let c : ℝ := 1 / B
    c * γ * PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w -
        (3 * c * γ / cOut) * oOut ≤
      (tester T V).rejProb w := by
  classical
  let r := (tester T V).rejProb w
  obtain ⟨y, hyRej, hE, hP⟩ := exists_categorywise_correction T V hMarginal w
  obtain ⟨_cw, ⟨z, rfl⟩, hz⟩ :=
    Aux.exists_relativeDistance_eq_distanceToCode y
      (show (Set.range C.encode).Nonempty from ⟨C.encode 0, ⟨0, rfl⟩⟩)
  let Dout := PCP.RobustLTC.distanceToCode (Set.range C.encode) y
  have hDout : Dout ≤ oOut / cOut + 4 * r / (cOut * γ * δ) := by
    have hout := hOut y
    have hrej : T.rejProb y ≤ 4 * r / (γ * δ) := by
      calc
        T.rejProb y ≤ 2 * (r / (γ * (δ / 2))) := by simpa [r] using hyRej
        _ = 4 * r / (γ * δ) := by
          field_simp [V.γ_pos.ne', V.δ_pos.ne'] <;> ring
    have hscaled : cOut * Dout ≤ oOut + 4 * r / (γ * δ) := by
      dsimp [Dout]
      linarith
    have htargetScaled :
        cOut * (oOut / cOut + 4 * r / (cOut * γ * δ)) =
          oOut + 4 * r / (γ * δ) := by
      field_simp [hcOut.ne', V.γ_pos.ne', V.δ_pos.ne']
    nlinarith
  have hEfinal :
      Probability.avg (fun i : Fin Nout =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
          (V.E (C.encode z i))) ≤
        r / γ + r / (γ * (δ / 2)) + Dout := by
    have hpoint (i : Fin Nout) :
        PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j)))
            (V.E (C.encode z i)) ≤
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C.encode z i then (0 : ℝ) else 1) := by
      calc
        _ ≤ PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            PCP.RobustLTC.relativeDistance (V.E (y i)) (V.E (C.encode z i)) :=
          PCP.RobustLTC.relativeDistance_triangle _ _ _
        _ ≤ PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C.encode z i then (0 : ℝ) else 1) := by
          have hcode : PCP.RobustLTC.relativeDistance (V.E (y i)) (V.E (C.encode z i)) ≤
              (if y i = C.encode z i then (0 : ℝ) else 1) := by
            by_cases heq : y i = C.encode z i
            · simp [heq, PCP.RobustLTC.relativeDistance]
            · simpa [heq] using
                IVComp.relativeDistance_le_one (V.E (y i)) (V.E (C.encode z i))
          linarith
    calc
      _ ≤ Probability.avg (fun i : Fin Nout =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i)) +
            (if y i = C.encode z i then (0 : ℝ) else 1)) :=
        Probability.avg_le_avg hpoint
      _ = Probability.avg (fun i : Fin Nout =>
          PCP.RobustLTC.relativeDistance
            (fun j : Fin V.n => rawWord V w (Sum.inl (i, j))) (V.E (y i))) +
          PCP.RobustLTC.relativeDistance y (C.encode z) := by
        rw [Probability.avg_add, IVComp.avg_ite_eq_relativeDistance]
      _ ≤ (r / γ + r / (γ * (δ / 2))) + Dout := by
        have hE' := hE
        dsimp [r] at hE' ⊢
        dsimp [Dout]
        rw [← hz]
        linarith
  have hslot (t : Fin 2) :
      Probability.eventProb (fun omega : RandOut =>
        y (T.query omega t) ≠ C.encode z (T.query omega t)) =
        PCP.RobustLTC.relativeDistance y (C.encode z) := by
    calc
      _ = Probability.avg (fun omega : RandOut =>
          if y (T.query omega t) = C.encode z (T.query omega t) then (0 : ℝ) else 1) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext omega
        by_cases heq : y (T.query omega t) = C.encode z (T.query omega t) <;> simp [heq]
      _ = Probability.avg (fun i : Fin Nout =>
          if y i = C.encode z i then (0 : ℝ) else 1) :=
        hMarginal t (fun i => if y i = C.encode z i then (0 : ℝ) else 1)
      _ = _ := IVComp.avg_ite_eq_relativeDistance y (C.encode z)
  have hPshift :
      Probability.avg (fun omega : RandOut =>
        PCP.RobustLTC.relativeDistance
          (V.P (T.cond omega) (fun t => y (T.query omega t)))
          (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) ≤
        2 * Dout := by
    have hpoint (omega : RandOut) :
        PCP.RobustLTC.relativeDistance
            (V.P (T.cond omega) (fun t => y (T.query omega t)))
            (V.P (T.cond omega) (fun t => C.encode z (T.query omega t))) ≤
          if y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
              y (T.query omega 1) ≠ C.encode z (T.query omega 1) then (1 : ℝ) else 0 := by
      by_cases hbad : y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
          y (T.query omega 1) ≠ C.encode z (T.query omega 1)
      · rw [ite_eq_left hbad]
        exact IVComp.relativeDistance_le_one _ _
      · rw [ite_eq_right hbad]
        push Not at hbad
        have htuple : (fun t => y (T.query omega t)) =
            fun t => C.encode z (T.query omega t) := by
          funext t
          fin_cases t
          · exact hbad.1
          · exact hbad.2
        simp [htuple, PCP.RobustLTC.relativeDistance]
    calc
      _ ≤ Probability.avg (fun omega : RandOut =>
          if y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
              y (T.query omega 1) ≠ C.encode z (T.query omega 1) then (1 : ℝ) else 0) :=
        Probability.avg_le_avg hpoint
      _ = Probability.eventProb (fun omega : RandOut =>
          y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
            y (T.query omega 1) ≠ C.encode z (T.query omega 1)) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext omega
        by_cases hbad : y (T.query omega 0) ≠ C.encode z (T.query omega 0) ∨
            y (T.query omega 1) ≠ C.encode z (T.query omega 1) <;> simp [hbad]
      _ ≤ Probability.eventProb (fun omega : RandOut =>
          y (T.query omega 0) ≠ C.encode z (T.query omega 0)) +
          Probability.eventProb (fun omega : RandOut =>
            y (T.query omega 1) ≠ C.encode z (T.query omega 1)) :=
        Probability.eventProb_or_le _ _
      _ = 2 * Dout := by
        rw [hslot 0, hslot 1, hz]
        dsimp [Dout]
        ring
  have hPfinal :
      Probability.avg (fun omega : RandOut =>
        PCP.RobustLTC.relativeDistance
          (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
          (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) ≤
        r / γ + r / (γ * (δ / 2)) + 2 * Dout := by
    calc
      _ ≤ Probability.avg (fun omega : RandOut =>
          PCP.RobustLTC.relativeDistance
              (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
              (V.P (T.cond omega) (fun t => y (T.query omega t))) +
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) := by
        apply Probability.avg_le_avg
        intro omega
        exact PCP.RobustLTC.relativeDistance_triangle _ _ _
      _ = Probability.avg (fun omega : RandOut =>
          PCP.RobustLTC.relativeDistance
            (fun j : Fin V.N => rawWord V w (Sum.inr (omega, j)))
            (V.P (T.cond omega) (fun t => y (T.query omega t)))) +
          Probability.avg (fun omega : RandOut =>
            PCP.RobustLTC.relativeDistance
              (V.P (T.cond omega) (fun t => y (T.query omega t)))
              (V.P (T.cond omega) (fun t => C.encode z (T.query omega t)))) := by
        rw [Probability.avg_add]
      _ ≤ (r / γ + r / (γ * (δ / 2))) + 2 * Dout := by
        have hP' := hP
        dsimp [r] at hP' ⊢
        exact add_le_add hP' hPshift
  have hreindex :
      PCP.RobustLTC.relativeDistance w (encode C T V z) =
        PCP.RobustLTC.relativeDistance (rawWord V w) (raw C T V z) := by
    have h := IVComp.relativeDistance_congr_equiv
      (composedIdxEquiv Nout V.n RandOut V.N) w (encode C T V z)
    have hw : (fun i => w (composedIdxEquiv Nout V.n RandOut V.N i)) = rawWord V w := rfl
    have henc : (fun i => encode C T V z (composedIdxEquiv Nout V.n RandOut V.N i)) =
        raw C T V z := by
      funext i
      exact encode_apply_equiv C T V z i
    rw [hw, henc] at h
    exact h.symm
  have hleft :
      PCP.RobustLTC.relativeDistance
          (fun q : Fin Nout × Fin V.n => rawWord V w (Sum.inl q))
          (fun q : Fin Nout × Fin V.n => raw C T V z (Sum.inl q)) ≤
        r / γ + r / (γ * (δ / 2)) + Dout := by
    rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [raw] using hEfinal
  have hright :
      PCP.RobustLTC.relativeDistance
          (fun q : RandOut × Fin V.N => rawWord V w (Sum.inr q))
          (fun q : RandOut × Fin V.N => raw C T V z (Sum.inr q)) ≤
        r / γ + r / (γ * (δ / 2)) + 2 * Dout := by
    rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
    simpa [raw] using hPfinal
  have htotalCard : 0 < Fintype.card
      ((Fin Nout × Fin V.n) ⊕ (RandOut × Fin V.N)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : 0 < Nout * V.n := Nat.mul_pos hNout V.n_pos
    omega
  let cE : ℝ := (Fintype.card (Fin Nout × Fin V.n) : ℝ) /
    (Fintype.card ((Fin Nout × Fin V.n) ⊕ (RandOut × Fin V.N)) : ℝ)
  let cP : ℝ := (Fintype.card (RandOut × Fin V.N) : ℝ) /
    (Fintype.card ((Fin Nout × Fin V.n) ⊕ (RandOut × Fin V.N)) : ℝ)
  have hden : 0 < (Fintype.card
      ((Fin Nout × Fin V.n) ⊕ (RandOut × Fin V.N)) : ℝ) := by
    exact_mod_cast htotalCard
  have hcE0 : 0 ≤ cE := div_nonneg (Nat.cast_nonneg _) hden.le
  have hcP0 : 0 ≤ cP := div_nonneg (Nat.cast_nonneg _) hden.le
  have hcE1 : cE ≤ 1 := by
    rw [div_le_one hden]
    simp only [Fintype.card_sum]
    exact_mod_cast Nat.le_add_right (Fintype.card (Fin Nout × Fin V.n))
      (Fintype.card (RandOut × Fin V.N))
  have hcP1 : cP ≤ 1 := by
    rw [div_le_one hden]
    simp only [Fintype.card_sum]
    exact_mod_cast Nat.le_add_left (Fintype.card (RandOut × Fin V.N))
      (Fintype.card (Fin Nout × Fin V.n))
  have hglobal :
      PCP.RobustLTC.relativeDistance w (encode C T V z) ≤
        2 * (r / γ + r / (γ * (δ / 2))) + 3 * Dout := by
    rw [hreindex, IVComp.relativeDistance_sum_eq_weighted]
    change cE * _ + cP * _ ≤ _
    have hl0 := PCP.RobustLTC.relativeDistance_nonneg
      (fun q : Fin Nout × Fin V.n => rawWord V w (Sum.inl q))
      (fun q : Fin Nout × Fin V.n => raw C T V z (Sum.inl q))
    have hp0 := PCP.RobustLTC.relativeDistance_nonneg
      (fun q : RandOut × Fin V.N => rawWord V w (Sum.inr q))
      (fun q : RandOut × Fin V.N => raw C T V z (Sum.inr q))
    have hcl := mul_le_of_le_one_left hl0 hcE1
    have hcp := mul_le_of_le_one_left hp0 hcP1
    linarith
  have hdistance :
      PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w ≤
        2 * (r / γ + r / (γ * (δ / 2))) + 3 * Dout := by
    have hcode := PCP.RobustLTC.distanceToCode_le
      (C := Set.range (encode C T V)) (r := w) (c := encode C T V z) ⟨z, rfl⟩
    exact hcode.trans hglobal
  let B : ℝ := 2 + 8 / δ + 12 / (cOut * δ)
  let c : ℝ := 1 / B
  have hr_nonneg : 0 ≤ r := Probability.eventProb_nonneg _
  have hB_pos : 0 < B := by
    have h8 : 0 < (8 : ℝ) / δ := div_pos (by norm_num) V.δ_pos
    have h12 : 0 < (12 : ℝ) / (cOut * δ) :=
      div_pos (by norm_num) (mul_pos hcOut V.δ_pos)
    dsimp [B]
    linarith
  have hc_pos : 0 < c := by
    dsimp [c]
    exact one_div_pos.mpr hB_pos
  have hcoarse :
      PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w ≤
        B * r / γ + 3 * oOut / cOut := by
    dsimp [B]
    exact quantitative_endpoint_arithmetic cOut oOut δ γ r Dout _
      hcOut V.δ_pos V.γ_pos hr_nonneg hDout hdistance
  change c * γ * PCP.RobustLTC.distanceToCode (Set.range (encode C T V)) w -
      (3 * c * γ / cOut) * oOut ≤ r
  have hmul := mul_le_mul_of_nonneg_left hcoarse (mul_nonneg hc_pos.le V.γ_pos.le)
  have hcB : c * γ * (B * r / γ + 3 * oOut / cOut) =
      r + (3 * c * γ / cOut) * oOut := by
    dsimp [c]
    field_simp [hB_pos.ne', hcOut.ne', V.γ_pos.ne']
  rw [hcB] at hmul
  linarith

end Prop53

end

end
end PCP.GoldreichSudan
