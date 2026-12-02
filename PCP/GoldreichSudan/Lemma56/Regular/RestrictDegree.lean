import PCP.GoldreichSudan.Lemma56.Regular.LevelZeroDegree
import PCP.GoldreichSudan.Lemma56.Conditions.Six

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6, condition (6): individual degree of the level-zero restriction

For the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), this file proves the corrected condition (6)
(`ERRATA.md` E40): the level-zero restriction `almssLevelZeroPolynomial` of the polynomial decoded
from a low-rejection proof has degree at most `h - 1` in each of its `m + 1` variables.

The verifier tests one coordinate by a weighted barycentric sum over the affine images
`a + s · αᵢ` of `h + 1` fixed nodes `α`, with uniform offset `a` and nonzero scale `s`. If the
degree `D` in that coordinate is at least `h` and the barycentric moment `∑ᵢ λᵢ αᵢ^D` is nonzero,
two Schwartz–Zippel steps (survival of the top coefficient in the other coordinates, then root
counting in the scale) show that the sum is nonzero with probability at least
`(1 - (d - D)/|K|)(1 - D/(|K| - 1)) ≥ 1/4`. Nodes with all the needed moments nonzero exist
(`exists_almssRestrictNodes_barycentricMoments_ne_zero`), and the main result
`exists_almssRegularRestrictNodes_restrictDegree_of_lowRejection` fixes them before the verifier.
-/

set_option maxHeartbeats 800000 in
/-- Let `p` be a univariate polynomial of degree `D ≥ h` and suppose the barycentric moment
`∑ᵢ λᵢ(α) αᵢ^D` of the nodes `α` is nonzero. For a uniform offset `a` and uniform nonzero scale
`s`, the weighted barycentric sum of `p` over the nodes `a + s · αᵢ` is nonzero with probability at
least `1 - D/(|K| - 1)`. -/
theorem almssGoodFiber_restrictAffine_eventProb_ge
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {h D : ℕ} (hh : 0 < h) (hD : h ≤ D)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (hmoment :
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i * alpha i ^ D ≠ 0)
    (p : Polynomial K) (hpdeg : p.natDegree = D) :
    1 - (D : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) ≤
      Probability.eventProb (fun pair : K × Kˣ =>
        let beta : Fin (h - 1 + 2) ↪ K :=
          ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
            intro x y hxy
            apply alpha.injective
            apply mul_left_cancel₀ (Units.ne_zero pair.2)
            exact add_left_cancel hxy⟩
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient beta i *
            p.eval (beta i) ≠ 0) := by
  classical
  let S : K → Polynomial K := fun a =>
    ∑ i : Fin (h - 1 + 2),
      Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i) *
        p.comp (Polynomial.C a + Polynomial.C (alpha i) * Polynomial.X)
  have hpne : p ≠ 0 := by
    intro hp
    have hz := congrArg Polynomial.natDegree hp
    rw [hpdeg] at hz
    simp at hz
    omega
  have hpcoeff : p.coeff D ≠ 0 := by
    rw [← hpdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hpne
  have hS (a : K) : S a ≠ 0 ∧ (S a).natDegree ≤ D := by
    have hdata := almssRestrictScalePolynomial_coeff_degree hh hD alpha p hpdeg a
    have hcoeff : (S a).coeff D = p.coeff D *
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient alpha i * alpha i ^ D := by
      simpa [S] using hdata.1
    constructor
    · intro hzero
      have hz := congrArg (fun q : Polynomial K => q.coeff D) hzero
      rw [hcoeff] at hz
      simp only [Polynomial.coeff_zero] at hz
      exact (mul_ne_zero hpcoeff hmoment) hz
    · simpa [S] using hdata.2
  have hfiber (a : K) :
      1 - (D : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) ≤
        Probability.eventProb (fun b : Kˣ =>
          let beta : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => a + (b : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero b)
              exact add_left_cancel hxy⟩
          ∑ i : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient beta i *
              p.eval (beta i) ≠ 0) := by
    have hzero :=
      PCP.ABSSW.polynomial_zero_eventProb_units_le_natDegree_div_card_sub_one
        (S a) (hS a).1
    have hdegree :
        ((S a).natDegree : ℝ) /
            ((Fintype.card K - 1 : ℕ) : ℝ) ≤
          (D : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (hS a).2) (by positivity)
    have hcomp := Probability.eventProb_not_eq_one_sub
      (fun b : Kˣ => Polynomial.eval (b : K) (S a) = 0)
    change Probability.eventProb (fun b : Kˣ => Polynomial.eval (b : K) (S a) ≠ 0) =
      1 - Probability.eventProb (fun b : Kˣ => Polynomial.eval (b : K) (S a) = 0) at hcomp
    have hnonzero :
        1 - (D : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) ≤
          Probability.eventProb (fun b : Kˣ => Polynomial.eval (b : K) (S a) ≠ 0) := by
      rw [hcomp]
      linarith
    have hevent :
        (fun b : Kˣ =>
          let beta : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => a + (b : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero b)
              exact add_left_cancel hxy⟩
          ∑ i : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient beta i *
              p.eval (beta i) ≠ 0) =
        (fun b : Kˣ => Polynomial.eval (b : K) (S a) ≠ 0) := by
      funext b
      apply propext
      let beta : Fin (h - 1 + 2) ↪ K :=
        ⟨fun i => a + (b : K) * alpha i, by
          intro x y hxy
          apply alpha.injective
          apply mul_left_cancel₀ (Units.ne_zero b)
          exact add_left_cancel hxy⟩
      change (∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient beta i *
            p.eval (beta i)) ≠ 0 ↔ Polynomial.eval (b : K) (S a) ≠ 0
      have hnorm :
          (b : K) ^ h *
              (∑ i : Fin (h - 1 + 2),
                PCP.ABSSW.weightedBarycentricCoefficient beta i * p.eval (beta i)) =
            (S a).eval (b : K) := by
        rw [Finset.mul_sum, Polynomial.eval_finsetSum]
        apply Finset.sum_congr rfl
        intro i hi
        have hw := weightedBarycentricCoefficient_affine hh alpha a b i
        change (b : K) ^ h *
            PCP.ABSSW.weightedBarycentricCoefficient beta i =
          PCP.ABSSW.weightedBarycentricCoefficient alpha i at hw
        calc
          (b : K) ^ h *
              (PCP.ABSSW.weightedBarycentricCoefficient beta i * p.eval (beta i)) =
            ((b : K) ^ h * PCP.ABSSW.weightedBarycentricCoefficient beta i) *
              p.eval (beta i) := by ring
          _ = PCP.ABSSW.weightedBarycentricCoefficient alpha i * p.eval (beta i) := by
            rw [hw]
          _ = PCP.ABSSW.weightedBarycentricCoefficient alpha i *
              p.eval (a + alpha i * (b : K)) := by
            congr 2
            change a + (b : K) * alpha i = a + alpha i * (b : K)
            ring
          _ = (Polynomial.C (PCP.ABSSW.weightedBarycentricCoefficient alpha i) *
              p.comp (Polynomial.C a + Polynomial.C (alpha i) * Polynomial.X)).eval
                (b : K) := by
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
              Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
      constructor
      · intro hlive
        rw [← hnorm]
        exact mul_ne_zero (pow_ne_zero h (Units.ne_zero b)) hlive
      · intro hscale hlive
        apply hscale
        rw [← hnorm, hlive, mul_zero]
    rw [hevent]
    exact hnonzero
  rw [Probability.eventProb_prod_eq_avg_right]
  calc
    1 - (D : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) =
        Probability.avg (fun _a : K =>
          1 - (D : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)) := by
      rw [Probability.avg_const]
    _ ≤ Probability.avg (fun a : K =>
        Probability.eventProb (fun b : Kˣ =>
          let beta : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => a + (b : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero b)
              exact add_left_cancel hxy⟩
          ∑ i : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient beta i *
              p.eval (beta i) ≠ 0)) :=
      Probability.avg_le_avg hfiber

set_option maxHeartbeats 1000000 in
/-- Let `P` have total degree at most `d < |K|` and degree `D ≥ h` in its first variable, with
`∑ᵢ λᵢ(α) αᵢ^D ≠ 0`. For a uniform point of the remaining coordinates, a uniform offset and a
uniform nonzero scale, the barycentric sum of `P` along the first coordinate over the nodes
`a + s · αᵢ` is nonzero with probability at least `(1 - (d - D)/|K|)(1 - D/(|K| - 1))`. The first
factor bounds the survival of the top coefficient in the other coordinates, the second comes from
`almssGoodFiber_restrictAffine_eventProb_ge`. -/
theorem almssFirstAxis_restrictAffine_eventProb_ge
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n h d : ℕ} (hh : 0 < h)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (P : MvPolynomial (Fin (n + 1)) K)
    (hmoment :
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ P.degreeOf 0 ≠ 0)
    (hPtotal : P.totalDegree ≤ d)
    (hdegree : h ≤ P.degreeOf 0)
    (hfield : d < Fintype.card K) :
    (1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (P.degreeOf 0 : ℝ) /
          ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
      Probability.eventProb (fun r : (Fin n → K) × (K × Kˣ) =>
        let beta : Fin (h - 1 + 2) ↪ K :=
          ⟨fun i => r.2.1 + (r.2.2 : K) * alpha i, by
            intro x y hxy
            apply alpha.injective
            apply mul_left_cancel₀ (Units.ne_zero r.2.2)
            exact add_left_cancel hxy⟩
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient beta i *
            MvPolynomial.eval (Fin.cons (beta i) r.1) P ≠ 0) := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  let A := ((MvPolynomial.finSuccEquiv K n) P).coeff (P.degreeOf 0)
  have hPne : P ≠ 0 := by
    intro hP
    subst P
    simp at hdegree
    omega
  have hDle : P.degreeOf 0 ≤ d :=
    (MvPolynomial.degreeOf_le_totalDegree P 0).trans hPtotal
  have hgood :
      1 - ((d - P.degreeOf 0 : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) := by
    exact almssConditionTwo_topCoefficient_nonzero_eventProb_ge P hPtotal hPne
  let beta : ℝ :=
    1 - (P.degreeOf 0 : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ)
  have hqsub : P.degreeOf 0 ≤ Fintype.card K - 1 := by
    omega
  have hdenposNat : 0 < Fintype.card K - 1 := by
    omega
  have hdenpos : (0 : ℝ) < ((Fintype.card K - 1 : ℕ) : ℝ) := by
    exact_mod_cast hdenposNat
  have hbeta : 0 ≤ beta := by
    dsimp [beta]
    have hratio :
        (P.degreeOf 0 : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) ≤ 1 := by
      apply (div_le_one hdenpos).2
      exact_mod_cast hqsub
    linarith
  have hfiber :
      ∀ tail : Fin n → K, MvPolynomial.eval tail A ≠ 0 →
        beta ≤ Probability.eventProb (fun pair : K × Kˣ =>
          let gamma : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero pair.2)
              exact add_left_cancel hxy⟩
          ∑ i : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient gamma i *
              MvPolynomial.eval (Fin.cons (gamma i) tail) P ≠ 0) := by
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
    simpa only [beta, p, MvPolynomial.eval_eq_eval_mv_eval'] using hscale
  have havg :
      Probability.eventProb (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0) * beta ≤
        Probability.avg (fun tail : Fin n → K =>
          Probability.eventProb (fun pair : K × Kˣ =>
            let gamma : Fin (h - 1 + 2) ↪ K :=
              ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
                intro x y hxy
                apply alpha.injective
                apply mul_left_cancel₀ (Units.ne_zero pair.2)
                exact add_left_cancel hxy⟩
            ∑ i : Fin (h - 1 + 2),
              PCP.ABSSW.weightedBarycentricCoefficient gamma i *
                MvPolynomial.eval (Fin.cons (gamma i) tail) P ≠ 0)) :=
    PCP.eventProb_mul_le_avg_of_event_imp_le (r := beta)
      (fun tail : Fin n → K => MvPolynomial.eval tail A ≠ 0)
      (fun tail => Probability.eventProb (fun pair : K × Kˣ =>
        let gamma : Fin (h - 1 + 2) ↪ K :=
          ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
            intro x y hxy
            apply alpha.injective
            apply mul_left_cancel₀ (Units.ne_zero pair.2)
            exact add_left_cancel hxy⟩
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient gamma i *
            MvPolynomial.eval (Fin.cons (gamma i) tail) P ≠ 0))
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
          let gamma : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero pair.2)
              exact add_left_cancel hxy⟩
          ∑ i : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient gamma i *
              MvPolynomial.eval (Fin.cons (gamma i) tail) P ≠ 0)) := havg

set_option maxHeartbeats 800000 in
/-- The same bound as `almssFirstAxis_restrictAffine_eventProb_ge` for an arbitrary coordinate
`c`: if `Q` has total degree at most `d < |K|`, degree `D ≥ h` in `c`, and `∑ᵢ λᵢ(α) αᵢ^D ≠ 0`,
the barycentric sum along `c` over the nodes `a + s · αᵢ` is nonzero with probability at least
`(1 - (d - D)/|K|)(1 - D/(|K| - 1))`. -/
theorem finAxis_restrictAffine_eventProb_ge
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
    exact almssFirstAxis_restrictAffine_eventProb_ge
      hh alpha Q' hmoment' hQ'total hdegree' hfield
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

set_option linter.style.haveILetI false in
/-- On the batch randomness `AlmssGenuineBatchRandomness`, the first `m + 1` coordinates of the
common point and the affine pair (offset, nonzero scale) are jointly uniform on
`K^{m+1} × (K × Kˣ)`. -/
theorem almssGenuineBatchRandomness_restrictAffine_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (E : (Fin (m + 1) → K) → (K × Kˣ) → Prop) :
    Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E (almssBatchPrefix r.1 (by simp only [mPrime]; omega))
          (r.1.affineOffset, r.1.affineScale)) =
      Probability.eventProb (fun q : (Fin (m + 1) → K) × (K × Kˣ) => E q.1 q.2) := by
  classical
  let Prefix := Fin (m + 1) → K
  let Suffix := Fin (mPrime m - (m + 1)) → K
  let Pair := K × Kˣ
  let Alpha := Fin (mPrime m + 3) ↪ K
  have hsplit : (m + 1) + (mPrime m - (m + 1)) = mPrime m := by
    simp only [mPrime]
    omega
  let splitCommon : (Fin (mPrime m) → K) ≃ Prefix × Suffix :=
    (Equiv.arrowCongr (finCongr hsplit.symm) (Equiv.refl K)).trans
      (Fin.appendEquiv (m + 1) (mPrime m - (m + 1))).symm
  have splitCommon_fst (r : AlmssBatchRandomness K m) :
      (splitCommon r.common).1 =
        almssBatchPrefix r (by simp only [mPrime]; omega) := by
    funext i
    simp only [splitCommon, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Fin.appendEquiv_symm_apply]
    apply congrArg r.common
    apply Fin.ext
    rfl
  let shuffle : ((Prefix × Suffix) × (Pair × Alpha)) ≃
      ((Prefix × Pair) × (Suffix × Alpha)) :=
    { toFun := fun q : (Prefix × Suffix) × (Pair × Alpha) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2))
      invFun := fun q : (Prefix × Pair) × (Suffix × Alpha) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2))
      left_inv := by
        intro q
        rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
        rfl
      right_inv := by
        intro q
        rcases q with ⟨⟨a, c⟩, ⟨b, d⟩⟩
        rfl }
  let e :=
    almssGenuineBatchRandomnessEquiv.trans
      ((splitCommon.prodCongr (Equiv.refl (Pair × Alpha))).trans shuffle)
  letI : Nonempty Alpha := ⟨⟨nodesFirst, hnodesFirst⟩⟩
  letI : Nonempty (Suffix × Alpha) := inferInstance
  calc
    Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E (almssBatchPrefix r.1 (by simp only [mPrime]; omega))
          (r.1.affineOffset, r.1.affineScale)) =
      Probability.eventProb (fun q : (Prefix × Pair) × (Suffix × Alpha) =>
        E q.1.1 q.1.2) := by
          apply Probability.eventProb_equiv e
          intro r
          change
            E (almssBatchPrefix r.1 (by simp only [mPrime]; omega))
                (r.1.affineOffset, r.1.affineScale) ↔
              E (splitCommon r.1.common).1
                (r.1.affineOffset, r.1.affineScale)
          exact Iff.of_eq (congrArg
            (fun z => E z (r.1.affineOffset, r.1.affineScale))
            (splitCommon_fst r.1).symm)
    _ = Probability.eventProb (fun q : Prefix × Pair => E q.1 q.2) :=
      PCP.ALMSS.eventProb_prod_fst (fun q : Prefix × Pair => E q.1 q.2)

/-- On the regular ALMSS randomness, the first `m + 1` coordinates of the common point and the
affine pair of the batch are jointly uniform on `K^{m+1} × (K × Kˣ)`. -/
theorem almssRegularVerifierRandomness_restrictAffine_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (E : (Fin (m + 1) → K) → (K × Kˣ) → Prop) :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E (almssBatchPrefix R.batch.1 (by simp only [mPrime]; omega))
          (R.batch.1.affineOffset, R.batch.1.affineScale)) =
      Probability.eventProb (fun q : (Fin (m + 1) → K) × (K × Kˣ) => E q.1 q.2) := by
  calc
    _ = Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E (almssBatchPrefix r.1 (by simp only [mPrime]; omega))
          (r.1.affineOffset, r.1.affineScale)) :=
      almssRegularVerifierRandomness_batch_eventProb_eq
        nodesFirst hnodesFirst scalar hfresh _
    _ = _ := almssGenuineBatchRandomness_restrictAffine_eventProb_eq
      nodesFirst hnodesFirst E

/-- With restriction nodes `nodesRestrict j = α (cast j)`, the probability that the verifier's
condition-(6) barycentric sum for coordinate `c` is nonzero equals the probability, over a
uniform point of `K^{m+1}` and a uniform affine pair `(a, s)`, that the barycentric sum of the
level-zero restriction of `P` along `c` over the nodes `a + s · αᵢ` is nonzero. -/
theorem almssRegular_conditionSix_completeSum_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (hh : 0 < h)
    (levelTag : Fin (mPrime m + 2) → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (c : Fin (m + 1))
    (P : MvPolynomial (Fin (mPrime m + 1)) K) :
    let hEq : h - 1 + 2 = h + 1 := by omega
    let nodesRestrict : Fin (h + 1) → K :=
      fun j => alpha (Fin.cast hEq.symm j)
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        (∑ x : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient
              ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
                (almssAffineScalar_injective R.batch.1 nodesRestrict
                  (alpha.injective.comp (Fin.cast_injective hEq.symm))).comp
                    (Fin.cast_injective hEq)⟩ x *
            MvPolynomial.eval
              (almssConditionSixBatchPoint levelTag nodesRestrict R.batch.1
                (c, Fin.cast hEq x)) P) ≠ 0) =
      Probability.eventProb
        (fun q : (Fin (m + 1) → K) × (K × Kˣ) =>
          let beta : Fin (h - 1 + 2) ↪ K :=
            ⟨fun i => q.2.1 + (q.2.2 : K) * alpha i, by
              intro x y hxy
              apply alpha.injective
              apply mul_left_cancel₀ (Units.ne_zero q.2.2)
              exact add_left_cancel hxy⟩
          (∑ x : Fin (h - 1 + 2),
            PCP.ABSSW.weightedBarycentricCoefficient beta x *
              MvPolynomial.eval
                (Function.update q.1 c
                  (q.2.1 + (q.2.2 : K) * alpha x))
                (almssLevelZeroPolynomial levelTag P)) ≠ 0) := by
  classical
  let hEq : h - 1 + 2 = h + 1 := by omega
  let nodesRestrict : Fin (h + 1) → K :=
    fun j => alpha (Fin.cast hEq.symm j)
  let E : (Fin (m + 1) → K) → (K × Kˣ) → Prop := fun z pair =>
    let beta : Fin (h - 1 + 2) ↪ K :=
      ⟨fun i => pair.1 + (pair.2 : K) * alpha i, by
        intro x y hxy
        apply alpha.injective
        apply mul_left_cancel₀ (Units.ne_zero pair.2)
        exact add_left_cancel hxy⟩
    (∑ x : Fin (h - 1 + 2),
      PCP.ABSSW.weightedBarycentricCoefficient beta x *
        MvPolynomial.eval
          (Function.update z c (pair.1 + (pair.2 : K) * alpha x))
          (almssLevelZeroPolynomial levelTag P)) ≠ 0
  have hmarg :=
    almssRegularVerifierRandomness_restrictAffine_eventProb_eq
      nodesFirst hnodesFirst scalar hfresh E
  have hcast (x : Fin (h - 1 + 2)) :
      Fin.cast hEq.symm (Fin.cast hEq x) = x := by simp
  have hlevel :
      levelTag (almssLevelIndex 0 (by omega)) = levelTag 0 := by
    congr 1
  simpa only [E, hEq, nodesRestrict, almssAffineScalar,
    almssConditionSixBatchPoint, almssLevelZeroPolynomial_eval, hcast, hlevel] using hmarg

/-- If `0 < h ≤ D ≤ d` and `q ≥ 10⁵ (d + 1)³`, then
`(1 - (d - D)/q)(1 - D/(q - 1)) ≥ 1/4`. -/
theorem restrict_degree_detection_one_quarter_le
    {h d D q : ℕ} (hh : 0 < h) (hDlow : h ≤ D) (hDhigh : D ≤ d)
    (hfield : 100000 * (d + 1) ^ 3 ≤ q) :
    (1 / 4 : ℝ) ≤
      (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
        (1 - (D : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
  have hdpow : d ≤ (d + 1) ^ 3 := by
    calc
      d ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_pow (by norm_num)
  have honepow : 1 ≤ (d + 1) ^ 3 := by
    calc
      1 ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_pow (by norm_num)
  have h2powq : 2 * (d + 1) ^ 3 ≤ q := by
    have hmul := Nat.mul_le_mul_right ((d + 1) ^ 3)
      (by norm_num : 2 ≤ 100000)
    exact hmul.trans hfield
  have h3powq : 3 * (d + 1) ^ 3 ≤ q := by
    have hmul := Nat.mul_le_mul_right ((d + 1) ^ 3)
      (by norm_num : 3 ≤ 100000)
    exact hmul.trans hfield
  have h2d : 2 * d ≤ q :=
    (Nat.mul_le_mul_left 2 hdpow).trans h2powq
  have h2Dplus : 2 * D + 1 ≤ q := by
    have hbound : 2 * d + 1 ≤ 3 * (d + 1) ^ 3 := by omega
    exact (by omega : 2 * D + 1 ≤ 2 * d + 1).trans (hbound.trans h3powq)
  have hdq : d < q := by omega
  have hqposNat : 0 < q := lt_of_le_of_lt (Nat.zero_le d) hdq
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast hqposNat
  have h2diff : 2 * (d - D) ≤ q :=
    (Nat.mul_le_mul_left 2 (Nat.sub_le d D)).trans h2d
  have h2diffReal : (2 : ℝ) * ((d - D : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast h2diff
  have hsurvival :
      (1 / 2 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) := by
    have hratio : ((d - D : ℕ) : ℝ) / (q : ℝ) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hqpos).2
      nlinarith
    linarith
  have hdenNat : 0 < q - 1 := by omega
  have hden : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have h2Dsub : 2 * D ≤ q - 1 := by omega
  have h2DsubReal : (2 : ℝ) * (D : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast h2Dsub
  have hscale :
      (1 / 2 : ℝ) ≤ 1 - (D : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    have hratio : (D : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hden).2
      nlinarith
    linarith
  have hsurvival_nonneg :
      (0 : ℝ) ≤ 1 - ((d - D : ℕ) : ℝ) / (q : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hsurvival
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsurvival (by norm_num)
    _ ≤ (1 - ((d - D : ℕ) : ℝ) / (q : ℝ)) *
        (1 - (D : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hscale hsurvival_nonneg

set_option maxHeartbeats 2000000 in
/-- Condition (6) of Lemma 5.6 for restriction nodes `α` whose barycentric moments
`∑ᵢ λᵢ(α) αᵢ^(h + r)` are nonzero for all `r ≤ d - h`. If the regular ALMSS verifier rejects `X`
with probability at most `10⁻⁶` and `P` has total degree at most `d` and is within relative
distance `1/50000` of the decoded point oracle, then the level-zero restriction of `P` is computed
by a polynomial of total degree at most `d` and degree at most `h - 1` in each variable. -/
theorem almssRegularSupportedVerifierData_restrictDegree_of_lowRejection_at_goodNodes
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hnode : ∀ j, nodesRestrict j =
      alpha (Fin.cast (by omega : h - 1 + 2 = h + 1).symm j))
    (hmoments : ∀ r : ℕ, r ≤ dParam h m - h →
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ (h + r) ≠ 0)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    IsPolyWithBounds
      (fun z : Fin (m + 1) → K =>
        MvPolynomial.eval z (almssLevelZeroPolynomial levelTag P))
      (dParam h m) (fun _ => h - 1) := by
  classical
  let hEq : h - 1 + 2 = h + 1 := by omega
  have hnodesEq : nodesRestrict =
      fun j => alpha (Fin.cast hEq.symm j) := by
    funext j
    exact hnode j
  subst nodesRestrict
  let nodesRestrict : Fin (h + 1) → K :=
    fun j => alpha (Fin.cast hEq.symm j)
  have hnodesRestrict' : Function.Injective nodesRestrict :=
    alpha.injective.comp (Fin.cast_injective hEq.symm)
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict' scalar hcard hfresh
  let Q := almssLevelZeroPolynomial levelTag P
  have hQtotal : Q.totalDegree ≤ dParam h m :=
    (almssLevelZeroPolynomial_totalDegree_le levelTag P).trans hP
  refine ⟨Q, hQtotal, ?_, ?_⟩
  · intro c
    have hDhigh : Q.degreeOf c ≤ dParam h m :=
      (MvPolynomial.degreeOf_le_totalDegree Q c).trans hQtotal
    change Q.degreeOf c ≤ h - 1
    by_contra hnot
    have hhPred : h - 1 + 1 = h := by omega
    have hdegree : h ≤ Q.degreeOf c := by omega
    have hfieldSmall : dParam h m < Fintype.card K := by
      have hdpow : dParam h m ≤ (dParam h m + 1) ^ 3 := by
        calc
          dParam h m ≤ dParam h m + 1 := by omega
          _ ≤ (dParam h m + 1) ^ 3 := Nat.le_pow (by norm_num)
      omega
    have hmoment :
        ∑ i : Fin (h - 1 + 2),
          PCP.ABSSW.weightedBarycentricCoefficient alpha i *
            alpha i ^ Q.degreeOf c ≠ 0 := by
      have hmom := hmoments (Q.degreeOf c - h)
        (Nat.sub_le_sub_right hDhigh h)
      simpa [Nat.add_sub_of_le hdegree] using hmom
    have haxis :=
      finAxis_restrictAffine_eventProb_ge
        (K := K) (N := m + 1) (d := dParam h m)
        (by positivity) hh alpha Q hQtotal c hdegree hmoment hfieldSmall
    have hevent :=
      almssRegular_conditionSix_completeSum_eventProb_eq
        (p := p) hh (levelTag : Fin (mPrime m + 2) → K)
        nodesFirst hnodesFirst alpha scalar hfresh c P
    let ConditionEvent : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
            ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
              (almssAffineScalar_injective R.batch.1 nodesRestrict
                hnodesRestrict').comp (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssConditionSixBatchPoint levelTag nodesRestrict R.batch.1
              (c, Fin.cast hEq x)) P) ≠ 0
    have haxisRegular :
        (1 - (((dParam h m) - Q.degreeOf c : ℕ) : ℝ) /
            (Fintype.card K : ℝ)) *
          (1 - (Q.degreeOf c : ℝ) /
            ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
        Probability.eventProb ConditionEvent := by
      rw [show Probability.eventProb ConditionEvent =
          Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
            (∑ x : Fin (h - 1 + 2),
              PCP.ABSSW.weightedBarycentricCoefficient
                  ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
                    (almssAffineScalar_injective R.batch.1 nodesRestrict
                      hnodesRestrict').comp (Fin.cast_injective hEq)⟩ x *
                MvPolynomial.eval
                  (almssConditionSixBatchPoint levelTag nodesRestrict R.batch.1
                    (c, Fin.cast hEq x)) P) ≠ 0) by rfl]
      rw [hevent]
      simpa [Q] using haxis
    let BatchEvent : AlmssRegularVerifierRandomness K p h m scalar → Prop := fun R =>
      (∑ x : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient
            ⟨fun x => almssAffineScalar R.batch.1 nodesRestrict (Fin.cast hEq x),
              (almssAffineScalar_injective R.batch.1 nodesRestrict
                hnodesRestrict').comp (Fin.cast_injective hEq)⟩ x *
          MvPolynomial.eval
            (almssBatchPoint (levelTag : Fin (mPrime m + 2) → K)
              (fun j => (blockTag j : K)) (fun j => (enum j : K))
              nodesTwo nodesFirst nodesRestrict R.batch.1
                (almssConditionSixBatchNode (m := m) c (Fin.cast hEq x) :
                  AlmssBatchNode.{u} p h m)) P) ≠ 0
    have heventBatch : Probability.eventProb ConditionEvent = Probability.eventProb BatchEvent := by
      apply Probability.eventProb_equiv (Equiv.refl _)
      intro R
      rfl
    have haxisBatch :
        (1 - (((dParam h m) - Q.degreeOf c : ℕ) : ℝ) /
            (Fintype.card K : ℝ)) *
          (1 - (Q.degreeOf c : ℝ) /
            ((Fintype.card K - 1 : ℕ) : ℝ)) ≤
        Probability.eventProb BatchEvent := by
      rw [← heventBatch]
      exact haxisRegular
    have hupper :=
      almssRegularSupportedVerifierData_conditionSix_eventProb_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict' scalar hcard hfresh L X c P hP
    have hsmall :
        3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b
              (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar X))
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) /
              (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) < 1 / 8 := by
      exact almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
        scalar hh hm hp hfield (by simpa [V] using hrej) hdistance
    have hquarter :
        (1 / 4 : ℝ) ≤
          (1 - (((dParam h m) - Q.degreeOf c : ℕ) : ℝ) /
            (Fintype.card K : ℝ)) *
          (1 - (Q.degreeOf c : ℝ) /
            ((Fintype.card K - 1 : ℕ) : ℝ)) :=
      restrict_degree_detection_one_quarter_le hh hdegree hDhigh hfield
    have hmajor :
        Probability.eventProb BatchEvent ≤
          3 * V.rejProb L X +
            PCP.ALMSS.dist (almssDecodedPointOracle hh b
              (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar X))
              (fun x => MvPolynomial.eval x P) +
            (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
            (ellPP h m : ℕ) /
              (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
      simpa [V, BatchEvent] using hupper
    linarith
  · intro z
    rfl

set_option maxHeartbeats 2000000 in
/-- Condition (6) of Lemma 5.6, in the corrected form of `ERRATA.md` E40. Assuming `m' ≤ h`,
`p + 1 ≤ h` and `|K| ≥ 10⁵ (d + 1)³`, there are restriction nodes `α`, chosen before the remaining
data, such that for every `scalar`, oracle `X` and polynomial `P` of total degree at most `d`: if
the regular ALMSS verifier with these nodes rejects `X` with probability at most `10⁻⁶` and `P` is
within relative distance `1/50000` of the decoded point oracle, then the level-zero restriction of
`P` has degree at most `h - 1` in each variable. -/
theorem exists_almssRegularRestrictNodes_restrictDegree_of_lowRejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K) :
    ∃ alpha : Fin (h - 1 + 2) ↪ K,
      let hEq : h - 1 + 2 = h + 1 := by omega
      let nodesRestrict : Fin (h + 1) → K :=
        fun j => alpha (Fin.cast hEq.symm j)
      let hnodesRestrict : Function.Injective nodesRestrict :=
        alpha.injective.comp (Fin.cast_injective hEq.symm)
      ∀ (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
        (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
        (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
        (L : LinearConditions (ZMod 2) (p * ell))
        (X : OracleIdx p (Fintype.card (Fin m → K))
          (Fintype.card
            (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar)) → Sym (ZMod 2) (ellPP h m * k))
        (P : MvPolynomial (Fin (mPrime m + 1)) K)
        (hP : P.totalDegree ≤ dParam h m),
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
            L X ≤ 1 / 1000000 →
        PCP.ALMSS.dist (almssDecodedPointOracle hh b
          (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar X))
          (fun x => MvPolynomial.eval x P) ≤ 1 / 50000 →
        IsPolyWithBounds
          (fun z : Fin (m + 1) → K =>
            MvPolynomial.eval z (almssLevelZeroPolynomial levelTag P))
          (dParam h m) (fun _ => h - 1) := by
  classical
  obtain ⟨alpha, hmoments⟩ :=
    exists_almssRestrictNodes_barycentricMoments_ne_zero
      (K := K) (m := m) hh hfield
  refine ⟨alpha, ?_⟩
  dsimp only
  let hEq : h - 1 + 2 = h + 1 := by omega
  let nodesRestrict : Fin (h + 1) → K :=
    fun j => alpha (Fin.cast hEq.symm j)
  let hnodesRestrict : Function.Injective nodesRestrict :=
    alpha.injective.comp (Fin.cast_injective hEq.symm)
  intro scalar hcard hfresh L X P hP hrej hdistance
  exact almssRegularSupportedVerifierData_restrictDegree_of_lowRejection_at_goodNodes
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
    hnodesFirst alpha nodesRestrict hnodesRestrict (fun _ => rfl) hmoments
    scalar hcard hfresh hfield L X P hP hrej hdistance

end

end
end PCP.GoldreichSudan
