import PCP.ABSSW.LDT.Weighted
import PCP.ALMSS.Lemma66
import PCP.LDT.Sampling
import Probability.Average.Basic
import Probability.Events.Basic
import Probability.Events.Product
import PCP.GoldreichSudan.Lemma56.Regular.RestrictDegree

universe u

namespace PCP.GoldreichSudan

open DHK

noncomputable section

set_option maxHeartbeats 800000 in
/-- After the top first-axis coefficient survives, the complete affine restriction test
retains its offset and nonzero-scale averages. -/
theorem almssFirstAxis_restrictAffine_eventProb_ge_agent
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h d : ℕ} (hh : 0 < h)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (P : MvPolynomial (Fin (n + 1)) K)
    (hPtotal : P.totalDegree ≤ d)
    (hdegree : h ≤ P.degreeOf 0)
    (hmoment :
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ P.degreeOf 0 ≠ 0)
    (hfield : d < Fintype.card K) :
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (P.degreeOf 0 : ℝ) /
          ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
      Probability.eventProb (fun q : (Fin n → K) × (K × Kˣ) =>
        let beta : Fin (h - 1 + 2) ↪ K :=
          ⟨fun i => q.2.1 + (q.2.2 : K) * alpha i, by
            intro x y hxy
            apply alpha.injective
            apply mul_left_cancel₀ (Units.ne_zero q.2.2)
            exact add_left_cancel hxy⟩
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient beta i *
            MvPolynomial.eval
              (Fin.cons (beta i) q.1) P ≠ 0) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  let A := ((MvPolynomial.finSuccEquiv K n) P).coeff (P.degreeOf 0)
  have hPne : P ≠ 0 := by
    intro hP
    subst P
    simp at hdegree
    omega
  have hgood :
      1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) := by
    exact almssConditionTwo_topCoefficient_nonzero_eventProb_ge P hPtotal hPne
  let beta : ℝ :=
    1 - (P.degreeOf 0 : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)
  have hbeta : 0 ≤ beta := by
    have hDle : P.degreeOf 0 ≤ d :=
      (MvPolynomial.degreeOf_le_totalDegree P 0).trans hPtotal
    have hDcard : P.degreeOf 0 ≤ Fintype.card K - 1 := by
      omega
    have hdenNat : 0 < Fintype.card K - 1 := by
      omega
    have hden : 0 < ((Fintype.card K - 1 : ℕ) : ℝ) := by
      exact_mod_cast hdenNat
    dsimp [beta]
    rw [sub_nonneg, div_le_one hden]
    exact_mod_cast hDcard
  have hfiber :
      ∀ tail : Fin n → K, MvPolynomial.eval tail A ≠ 0 →
        beta ≤ Probability.eventProb (fun pair : K × Kˣ =>
          let betaNodes : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero pair.2)
              exact add_left_cancel hxy⟩
          ∑ i : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient betaNodes i *
              MvPolynomial.eval
                (Fin.cons (betaNodes i) tail) P ≠ 0) := by
    intro tail htail
    let p : Polynomial K :=
      Polynomial.map (MvPolynomial.eval tail) ((MvPolynomial.finSuccEquiv K n) P)
    have hpdeg : p.natDegree = P.degreeOf 0 := by
      unfold p
      have hmap := Polynomial.natDegree_map_of_leadingCoeff_ne_zero
        (MvPolynomial.eval tail) (p := (MvPolynomial.finSuccEquiv K n) P) (by
          rw [← Polynomial.coeff_natDegree, MvPolynomial.natDegree_finSuccEquiv]
          simpa [A] using htail)
      exact hmap.trans (MvPolynomial.natDegree_finSuccEquiv P)
    have hscale := almssGoodFiber_restrictAffine_eventProb_ge
      hh hdegree alpha hmoment p hpdeg
    simpa [beta, p, MvPolynomial.eval_eq_eval_mv_eval'] using hscale
  have havg :
      Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) * beta ≤
        Probability.avg (fun tail : Fin n → K =>
          Probability.eventProb (fun pair : K × Kˣ =>
            let betaNodes : Fin (h - 1 + 2) ↪ K :=
              ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
                intro x y hxy
                apply alpha.injective
                apply mul_left_cancel₀ (Units.ne_zero pair.2)
                exact add_left_cancel hxy⟩
            ∑ i : Fin (h - 1 + 2),
              PCP.ABSSW.weightedBarycentricCoefficient betaNodes i *
                MvPolynomial.eval
                  (Fin.cons (betaNodes i) tail) P ≠ 0)) :=
    PCP.eventProb_mul_le_avg_of_event_imp_le (r := beta)
      (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0)
      (fun tail => Probability.eventProb (fun pair : K × Kˣ =>
        let betaNodes : Fin (h - 1 + 2) ↪ K :=
          ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
            intro x y hxy
            apply alpha.injective
            apply mul_left_cancel₀ (Units.ne_zero pair.2)
            exact add_left_cancel hxy⟩
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient betaNodes i *
            MvPolynomial.eval
              (Fin.cons (betaNodes i) tail) P ≠ 0))
      (fun _ => Probability.eventProb_nonneg _) hfiber
  calc
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (P.degreeOf 0 : ℝ) /
          ((Fintype.card K - 1 : ℕ) : ℝ)) =
      (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) * beta := rfl
    _ ≤ Probability.eventProb
          (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) * beta :=
      mul_le_mul_of_nonneg_right hgood hbeta
    _ ≤ Probability.avg (fun tail : Fin n → K =>
        Probability.eventProb (fun pair : K × Kˣ =>
          let betaNodes : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero pair.2)
              exact add_left_cancel hxy⟩
          ∑ i : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient betaNodes i *
              MvPolynomial.eval
                (Fin.cons (betaNodes i) tail) P ≠ 0)) := havg

set_option maxHeartbeats 800000 in
/-- A degree at least `h` on any finite coordinate is detected by the complete affine
`h+1`-node barycentric restriction sum with the two paper root-counting factors. -/
theorem finAxis_restrictAffine_eventProb_ge_agent
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {N h d : ℕ} (hNpos : 0 < N) (hh : 0 < h)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (Q : MvPolynomial (Fin N) K)
    (hQtotal : Q.totalDegree ≤ d)
    (c : Fin N)
    (hdegree : h ≤ Q.degreeOf c)
    (hmoment :
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ Q.degreeOf c ≠ 0)
    (hfield : d < Fintype.card K) :
    (1 - ((d - Q.degreeOf c : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (Q.degreeOf c : ℝ) /
          ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
      Probability.eventProb (fun q : (Fin N → K) × (K × Kˣ) =>
        let beta : Fin (h - 1 + 2) ↪ K :=
          ⟨fun i => q.2.1 + (q.2.2 : K) * alpha i, by
            intro x y hxy
            apply alpha.injective
            apply mul_left_cancel₀ (Units.ne_zero q.2.2)
            exact add_left_cancel hxy⟩
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient beta i *
            MvPolynomial.eval
              (Function.update q.1 c
                (q.2.1 + (q.2.2 : K) * alpha i)) Q ≠ 0) := by
  classical
  let n := N - 1
  have hN : N = n + 1 := by omega
  let zeroN : Fin N := ⟨0, hNpos⟩
  let cast : Fin N ≃ Fin (n + 1) := finCongr hN
  let e : Fin N ≃ Fin (n + 1) := (Equiv.swap zeroN c).trans cast
  have hec : e c = 0 := by
    apply Fin.ext
    simp [e, cast, zeroN, Equiv.trans_apply]
  let Q' : MvPolynomial (Fin (n + 1)) K := MvPolynomial.rename e Q
  let split : (Fin N → K) ≃ K × (Fin n → K) :=
    (Equiv.arrowCongr e (Equiv.refl K)).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => K)).symm
  let Base : (Fin n → K) × (K × Kˣ) → Prop := fun q =>
    let beta : Fin (h - 1 + 2) ↪ K :=
      ⟨fun i => q.2.1 + (q.2.2 : K) * alpha i, by
        intro x y hxy
        apply alpha.injective
        apply mul_left_cancel₀ (Units.ne_zero q.2.2)
        exact add_left_cancel hxy⟩
    ∑ i : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient beta i *
        MvPolynomial.eval
          (Fin.cons (q.2.1 + (q.2.2 : K) * alpha i) q.1) Q' ≠ 0
  let Actual : (Fin N → K) × (K × Kˣ) → Prop := fun q =>
    let beta : Fin (h - 1 + 2) ↪ K :=
      ⟨fun i => q.2.1 + (q.2.2 : K) * alpha i, by
        intro x y hxy
        apply alpha.injective
        apply mul_left_cancel₀ (Units.ne_zero q.2.2)
        exact add_left_cancel hxy⟩
    ∑ i : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient beta i *
        MvPolynomial.eval
          (Function.update q.1 c
            (q.2.1 + (q.2.2 : K) * alpha i)) Q ≠ 0
  have hQ'total : Q'.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_rename_le e Q).trans hQtotal
  have hdegreeEq : Q'.degreeOf 0 = Q.degreeOf c := by
    have h := MvPolynomial.degreeOf_rename_of_injective (p := Q) e.injective c
    rw [hec] at h
    simpa [Q'] using h
  have hdegree' : h ≤ Q'.degreeOf 0 := by
    rw [hdegreeEq]
    exact hdegree
  have hmoment' :
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ Q'.degreeOf 0 ≠ 0 := by
    simpa [hdegreeEq] using hmoment
  have hlow :
      (1 - ((d - Q'.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (1 - (Q'.degreeOf 0 : ℝ) /
            ((Fintype.card K - 1 : ℕ) : ℝ)) ≤ Probability.eventProb Base := by
    exact almssFirstAxis_restrictAffine_eventProb_ge_agent
      hh alpha Q' hQ'total hdegree' hmoment' hfield
  have hpoint (x : Fin N → K) (pair : K × Kˣ) :
      Base ((split x).2, pair) = Actual (x, pair) := by
    apply propext
    dsimp [Base, Actual]
    let y := (Equiv.arrowCongr e (Equiv.refl K)) x
    have hcons (a : K) :
        Fin.cons a (Fin.tail y) = Function.update y 0 a := by
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j
      · simp
      · rfl
    have hupdate (a : K) :
        (Function.update y 0 a) ∘ e = Function.update x c a := by
      funext j
      by_cases hj : j = c
      · subst j
        simp [hec]
      · have hej : e j ≠ 0 := by
          intro hzero
          apply hj
          apply e.injective
          rw [hzero, hec]
        change Function.update y 0 a (e j) = Function.update x c a j
        rw [Function.update_of_ne hej, Function.update_of_ne hj]
        simp [y, Equiv.arrowCongr_apply]
    change
      (∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
            (⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
              intro a b hab
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero pair.2)
              exact add_left_cancel hab⟩ : Fin (h - 1 + 2) ↪ K) i *
          MvPolynomial.eval
            (Fin.cons (pair.1 + (pair.2 : K) * alpha i) (Fin.tail y)) Q') ≠ 0 ↔ _
    rw [show Q' = MvPolynomial.rename e Q by rfl]
    simp_rw [MvPolynomial.eval_rename, hcons, hupdate]
  have hevent : Probability.eventProb Actual = Probability.eventProb Base := by
    calc
      Probability.eventProb Actual =
          Probability.eventProb (fun q : (K × (Fin n → K)) × (K × Kˣ) =>
            Base (q.1.2, q.2)) := by
              apply Probability.eventProb_equiv
                (split.prodCongr (Equiv.refl (K × Kˣ)))
              intro q
              exact Iff.of_eq (hpoint q.1 q.2).symm
      _ = Probability.eventProb (fun q : K × ((Fin n → K) × (K × Kˣ)) =>
            Base q.2) := by
              apply Probability.eventProb_equiv
                (Equiv.prodAssoc K (Fin n → K) (K × Kˣ))
              intro q
              rfl
      _ = Probability.eventProb (fun q : ((Fin n → K) × (K × Kˣ)) × K =>
            Base q.1) := by
              apply Probability.eventProb_equiv
                (Equiv.prodComm K ((Fin n → K) × (K × Kˣ)))
              intro q
              rfl
      _ = Probability.eventProb Base := PCP.ALMSS.eventProb_prod_fst Base
  rw [← hevent] at hlow
  simpa [Actual, hdegreeEq] using hlow

end

end PCP.GoldreichSudan
