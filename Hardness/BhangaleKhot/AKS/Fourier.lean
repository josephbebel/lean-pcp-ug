import Hardness.BhangaleKhot.AKS.Gamma
import Invariance.Mossel.MIST.ZeroCorrelation
import Invariance.Mossel.Multilinear.HighInfluenceSet
import Invariance.Mossel.MIST.Bonami.ScalarInputs
import Invariance.Mossel.LongCode.InfluenceTranslation
import Invariance.Mossel.LongCode.PaddedProjection.ProductOverlap
import Invariance.Mossel.TensorPrefix.Permutation
import Gaussian.Borell.J.ProductDomination

/-!
# Mossel's majority-is-stablest theorem on the AKS pair distribution `𝒟_p`

The soundness proof for the Austrin–Khot–Safra (AKS) graph of §4 of Bhangale–Khot,
*UG-hardness to NP-hardness by Losing Half*, needs, for `0 < p < 1/2`: every `[0,1]`-valued `f`
on `{0,1}^L` with all low-degree `p`-biased influences small has
`E_{(x,y) ~ 𝒟_p^L}[f(x) f(y)] ≥ Λ_{p/(1-p)}(E_{μ_p} f) - ε`, where `Λ_r(μ) = stabThrMin₂ r μ μ`
(`= Γ_{-p/(1-p)}(μ)`, `aksGamma_eq_aksLambda`).  This file instantiates Mossel's theorem
`Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix`
at the distribution `𝒟_p` on `Bool × Bool`.

* `bitMass`, `pairMass`: `μ_p` and `𝒟_p` as `Probability.FiniteProbabilityMass`es; the marginals
  of `pairMass` are `bitMass`.
* `boolEnsemble`: the complete `q`-biased orthonormal ensemble `{1, (x - q)/√(q(1-q))}` on any
  mass on `Bool` with `Pr[true] = q ∈ (0,1)`.
* `pairMass_maxCorrelationAtMost`: the maximal correlation of `𝒟_p` is `≤ p/(1-p)` (the correlation
  is exactly `-p/(1-p)`).
* `pbCoeff`, `pbModel`, `pbInf`: the `p`-biased Fourier coefficients and low-degree influences of a
  function on `Fin L → Bool`; `prefixCoefficientModel_eq_pbModel` identifies `pbModel` with the
  coefficient model of `Invariance.Mossel`.
* `pbInf_pull`: influences move with a coordinate permutation; `pbInf_sum_le`: influences are
  convex; `pbInf_le_quarter`, `card_pbHigh_le`: the bounds used for list decoding.
* `aks_mist`: the theorem above.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.IndependentSet
open Gaussian

open Invariance.Mossel Invariance.Mossel.FiniteProbabilityMass Invariance.Mossel.CompleteFiniteOrthonormalEnsemble

/-! ## The masses -/

/-- `μ_p` on one bit. -/
def bitMass (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) : Probability.FiniteProbabilityMass Bool where
  weight := bitWeight p
  nonneg := bitWeight_nonneg h0 h1
  total := sum_bitWeight p

/-- `𝒟_p` on a pair of bits. -/
def pairMass (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    Probability.FiniteProbabilityMass (Bool × Bool) where
  weight := pairWeight p
  nonneg := pairWeight_nonneg h0 h1
  total := sum_pairWeight p

theorem marginalLeft_pairMass_weight {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (b : Bool) :
    (marginalLeft (pairMass p h0 h1)).weight b = bitWeight p b := by
  show ∑ y : Bool, pairWeight p (b, y) = bitWeight p b
  cases b <;> simp [pairWeight, bitWeight, Fintype.sum_bool] <;> ring

theorem marginalRight_pairMass_weight {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (b : Bool) :
    (marginalRight (pairMass p h0 h1)).weight b = bitWeight p b := by
  show ∑ x : Bool, pairWeight p (x, b) = bitWeight p b
  cases b <;> simp [pairWeight, bitWeight, Fintype.sum_bool] <;> ring

/-! ## The `p`-biased ensemble on one bit -/

/-- The normalized `q`-biased character `(1[b] - q)/√(q(1-q))`. -/
def boolChar (q : ℝ) (b : Bool) : ℝ := ((if b then 1 else 0) - q) / Real.sqrt (q * (1 - q))

/-- The one-bit basis: `1` and the normalized character. -/
def pbBasis (q : ℝ) (a : Fin 2) (b : Bool) : ℝ := if a = 0 then 1 else boolChar q b

theorem weight_false_of_weight_true {M : Probability.FiniteProbabilityMass Bool} {q : ℝ}
    (hq : M.weight true = q) : M.weight false = 1 - q := by
  have h := M.total
  rw [Fintype.sum_bool, hq] at h
  linarith

theorem sqrt_sq_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.sqrt (q * (1 - q)) ^ 2 = q * (1 - q) :=
  Real.sq_sqrt (by nlinarith)

theorem sqrt_q_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < Real.sqrt (q * (1 - q)) :=
  Real.sqrt_pos.2 (by nlinarith)

/-- **The complete `q`-biased ensemble** on a mass on `Bool` with `Pr[true] = q ∈ (0,1)`. -/
def boolEnsemble (M : Probability.FiniteProbabilityMass Bool) (q : ℝ) (hq : M.weight true = q)
    (hq0 : 0 < q) (hq1 : q < 1) : CompleteFiniteOrthonormalEnsemble M 1 where
  ensemble :=
    { basis := pbBasis q
      basis_zero := by funext b; simp [pbBasis]
      orthonormal := by
        intro a c
        have hf := weight_false_of_weight_true hq
        have hs := sqrt_sq_q hq0 hq1
        have hs0 := (sqrt_q_pos hq0 hq1).ne'
        unfold Probability.FiniteProbabilityMass.avg
        rw [Fintype.sum_bool, hq, hf]
        fin_cases a <;> fin_cases c <;> simp [pbBasis, boolChar] <;> field_simp <;>
          nlinarith [hs] }
  complete := by
    intro f
    have hf := weight_false_of_weight_true hq
    have hs := sqrt_sq_q hq0 hq1
    have hs0 := (sqrt_q_pos hq0 hq1).ne'
    funext b
    unfold FiniteOrthonormalEnsemble.linearEval Probability.FiniteProbabilityMass.avg
    simp only [Fin.sum_univ_two, Fintype.sum_bool, hq, hf]
    cases b <;> simp [pbBasis, boolChar] <;> field_simp <;> rw [hs] <;> ring

theorem boolEnsemble_basis (M : Probability.FiniteProbabilityMass Bool) (q : ℝ)
    (hq : M.weight true = q) (hq0 : 0 < q) (hq1 : q < 1) (a : Fin 2) (b : Bool) :
    (boolEnsemble M q hq hq0 hq1).ensemble.basis a b = pbBasis q a b := rfl

/-! ## The source `𝒟_p`: atoms and maximal correlation -/

theorem pairMass_nonzeroAtomMassAtLeast {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    nonzeroAtomMassAtLeast (pairMass p h0 h1) (min p (1 - 2 * p)) := by
  rintro ⟨a, b⟩ hne
  change pairWeight p (a, b) ≠ 0 at hne
  change min p (1 - 2 * p) ≤ pairWeight p (a, b)
  cases a <;> cases b <;> simp [pairWeight] at hne ⊢

/-- **The maximal correlation of `𝒟_p` is at most `p/(1-p)`** (`0 < p ≤ 1/2`).  A centered `f`
on `μ_p` is determined by `f false`, since `p f(true) = -(1-p) f(false)`; the `𝒟_p` pair average
of two centered `f`, `g` is `-f(false) g(false)`, and `(1-p) f(false)² ≤ p` once `E f² ≤ 1`. -/
theorem pairMass_maxCorrelationAtMost {p : ℝ} (hp0 : 0 < p) (h1 : p ≤ 1 / 2) :
    maxCorrelationAtMost (pairMass p hp0.le h1) (p / (1 - p)) := by
  intro f g hf hg hf2 hg2
  have hq : 0 < 1 - p := by linarith
  simp only [Probability.FiniteProbabilityMass.avg, Probability.FiniteProbabilityMass.secondMoment,
    Fintype.sum_bool, marginalLeft_pairMass_weight, marginalRight_pairMass_weight,
    bitWeight] at hf hg hf2 hg2
  simp only [if_true, if_false, Bool.false_eq_true] at hf hg hf2 hg2
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairMass, pairWeight, Bool.and_true, Bool.and_false, Bool.or_true,
    Bool.or_false, Bool.true_and, Bool.false_and, if_true, if_false, Bool.false_eq_true]
  set a := f true; set b := f false; set c := g true; set d := g false
  -- centering: `p a = -(1-p) b`, `p c = -(1-p) d`
  have ha : p * a = -((1 - p) * b) := by linarith
  have hc : p * c = -((1 - p) * d) := by linarith
  have hV : 0 * (a * c) + p * (a * d) + (p * (b * c) + (1 - 2 * p) * (b * d)) = -(b * d) := by
    have : p * (0 * (a * c) + p * (a * d) + (p * (b * c) + (1 - 2 * p) * (b * d)))
        = p * (-(b * d)) := by
      have e1 : p * (0 * (a * c) + p * (a * d) + (p * (b * c) + (1 - 2 * p) * (b * d)))
          = d * p * (p * a) + b * p * (p * c) + p * (1 - 2 * p) * (b * d) := by ring
      rw [e1, ha, hc]; ring
    exact mul_left_cancel₀ hp0.ne' this
  rw [hV, abs_neg]
  -- second moments
  have hb : (1 - p) * b ^ 2 ≤ p := by
    have : p * (p * a ^ 2 + (1 - p) * b ^ 2) = (p * a) ^ 2 + p * (1 - p) * b ^ 2 := by ring
    rw [ha] at this
    nlinarith
  have hd : (1 - p) * d ^ 2 ≤ p := by
    have : p * (p * c ^ 2 + (1 - p) * d ^ 2) = (p * c) ^ 2 + p * (1 - p) * d ^ 2 := by ring
    rw [hc] at this
    nlinarith
  rw [le_div_iff₀ hq, abs_mul]
  nlinarith [abs_nonneg b, abs_nonneg d, sq_abs b, sq_abs d, sq_nonneg (|b| - |d|)]

/-! ## `p`-biased coefficients and influences on `Fin L → Bool` -/

/-- The `p`-biased Fourier coefficient `E_{μ_p}[f · χ_σ]`. -/
def pbCoeff (p : ℝ) {L : ℕ} (f : (Fin L → Bool) → ℝ) (σ : MultiIndex L 1) : ℝ :=
  ∑ x : Fin L → Bool, muP p x * (f x * ∏ j, pbBasis p (σ j) (x j))

/-- The `p`-biased coefficient model of `f`. -/
def pbModel (p : ℝ) {L : ℕ} (f : (Fin L → Bool) → ℝ) : MultilinearCoefficientModel L 1 :=
  ⟨pbCoeff p f⟩

/-- The degree-`≤ d` `p`-biased influence of coordinate `i`. -/
def pbInf (p : ℝ) (d : ℕ) {L : ℕ} (f : (Fin L → Bool) → ℝ) (i : Fin L) : ℝ :=
  (pbModel p f).lowDegreeInfluence d i

/-- The coefficient model of `Invariance.Mossel` for the `p`-biased ensemble on `μ_p` is
`pbModel`. -/
theorem coefficientModel_boolEnsemble_eq_pbModel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (M : Probability.FiniteProbabilityMass Bool) (hM : ∀ b, M.weight b = bitWeight p b)
    (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    (boolEnsemble M p (by rw [hM]; rfl) hp0 hp1).coefficientModel n
        (fun z => f (nonemptyTensorPowerFinEquiv Bool n z))
      = pbModel p f := by
  refine congrArg MultilinearCoefficientModel.mk ?_
  funext σ
  show CompleteFiniteOrthonormalEnsemble.tensorCoeff _ n _
      ((nonemptyTensorPowerFinEquiv (Fin (1 + 1)) n).symm σ) = pbCoeff p f σ
  unfold CompleteFiniteOrthonormalEnsemble.tensorCoeff Probability.FiniteProbabilityMass.avg
  set e := nonemptyTensorPowerFinEquiv Bool n
  have hterm : ∀ z, (tensorPowerMass M n).weight z *
      (f (e z) * (boolEnsemble M p (by rw [hM]; rfl) hp0 hp1).ensemble.tensorBasis n
        ((nonemptyTensorPowerFinEquiv (Fin (1 + 1)) n).symm σ) z)
      = (fun x : Fin (n + 1) → Bool => muP p x * (f x * ∏ j, pbBasis p (σ j) (x j))) (e z) := by
    intro z
    rw [FiniteOrthonormalEnsemble.tensorBasis_eq_prod, Equiv.apply_symm_apply]
    have hw : (tensorPowerMass M n).weight z = ∏ i, M.weight (e z i) :=
      tensorPrefixMass_weight_eq_finprod (fun _ : ℕ => M) z
    rw [hw]
    simp only [muP, hM]
    rfl
  rw [Finset.sum_congr rfl fun z _ => hterm z]
  exact e.sum_comp (fun x : Fin (n + 1) → Bool => muP p x * (f x * ∏ j, pbBasis p (σ j) (x j)))

/-! ## The product law of `𝒟_p^{⊗L}` -/

/-- A sum over `z : Fin L → Bool × Bool` against `zWeight` is a double sum over the two halves
`x`, `y` against `∏ i, pairWeight p (x i, y i)`. -/
theorem sum_zWeight_eq_sum_sum (p : ℝ) {L : ℕ} (F : (Fin L → Bool) → (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, zWeight p z * F (fun i => (z i).1) (fun i => (z i).2)
      = ∑ x : Fin L → Bool, ∑ y : Fin L → Bool,
          (∏ i, pairWeight p (x i, y i)) * F x y := by
  rw [← Fintype.sum_prod_type']
  exact ((Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).sum_comp
    (fun q => (∏ i, pairWeight p (q.1 i, q.2 i)) * F q.1 q.2))

theorem sum_prod_pairWeight_right (p : ℝ) {L : ℕ} (x : Fin L → Bool) :
    ∑ y : Fin L → Bool, ∏ i, pairWeight p (x i, y i) = muP p x := by
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset Bool))
    (fun i b => pairWeight p (x i, b))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  unfold muP
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize x i = b
  cases b <;> simp [pairWeight, bitWeight, Fintype.sum_bool] <;> ring

theorem sum_prod_pairWeight_left (p : ℝ) {L : ℕ} (y : Fin L → Bool) :
    ∑ x : Fin L → Bool, ∏ i, pairWeight p (x i, y i) = muP p y := by
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset Bool))
    (fun i b => pairWeight p (b, y i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  unfold muP
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize y i = b
  cases b <;> simp [pairWeight, bitWeight, Fintype.sum_bool] <;> ring

/-- `E_{𝒟_p^L}[f(x)] = E_{μ_p}[f]`. -/
theorem sum_zWeight_left (p : ℝ) {L : ℕ} (f : (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, zWeight p z * f (fun i => (z i).1)
      = ∑ x : Fin L → Bool, muP p x * f x := by
  have h := sum_zWeight_eq_sum_sum p (fun x _ => f x)
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, sum_prod_pairWeight_right]

/-- `E_{𝒟_p^L}[g(y)] = E_{μ_p}[g]`. -/
theorem sum_zWeight_right (p : ℝ) {L : ℕ} (g : (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, zWeight p z * g (fun i => (z i).2)
      = ∑ y : Fin L → Bool, muP p y * g y := by
  have h := sum_zWeight_eq_sum_sum p (fun _ y => g y)
  rw [h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, sum_prod_pairWeight_left]

/-- **The product law**: the pair average under `mistPaperPairSource` of the constant sequence
`𝒟_p` is the `zWeight` average. -/
theorem pairAvg_pairMass_source {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (n : ℕ)
    (f g : (Fin (n + 1) → Bool) → ℝ) :
    pairAvg (mistPaperPairSource (fun _ : ℕ => pairMass p h0 h1) n)
        (fun z => f (nonemptyTensorPowerFinEquiv Bool n z))
        (fun z => g (nonemptyTensorPowerFinEquiv Bool n z))
      = ∑ z : Fin (n + 1) → Bool × Bool,
          zWeight p z * (f (fun i => (z i).1) * g (fun i => (z i).2)) := by
  rw [sum_zWeight_eq_sum_sum p (fun x y => f x * g y)]
  set e := nonemptyTensorPowerFinEquiv Bool n
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  have hw : ∀ x y, (mistPaperPairSource (fun _ : ℕ => pairMass p h0 h1) n).weight (x, y)
      = ∏ i, pairWeight p (e x i, e y i) := fun x y =>
    pairTensorPrefixMass_weight_eq_finprod (fun _ : ℕ => pairMass p h0 h1) (x, y)
  simp only [hw]
  rw [← e.sum_comp (fun u => ∑ y : Fin (n + 1) → Bool,
    (∏ i, pairWeight p (u i, y i)) * (f u * g y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact e.sum_comp (fun v => (∏ i, pairWeight p (e x i, v i)) * (f (e x) * g v))

/-- The pair average against the constant `1` is the left marginal average. -/
theorem pairAvg_const_one_right {X Y : Type*} [Fintype X] [Fintype Y]
    (Q : Probability.FiniteProbabilityMass (X × Y)) (F : X → ℝ) :
    pairAvg Q F (fun _ => 1) = (marginalLeft Q).avg F := by
  show (∑ q : X × Y, Q.weight q * (F q.1 * 1)) = ∑ x : X, (∑ y : Y, Q.weight (x, y)) * F x
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The pair average against the constant `1` is the right marginal average. -/
theorem pairAvg_const_one_left {X Y : Type*} [Fintype X] [Fintype Y]
    (Q : Probability.FiniteProbabilityMass (X × Y)) (G : Y → ℝ) :
    pairAvg Q (fun _ => 1) G = (marginalRight Q).avg G := by
  show (∑ q : X × Y, Q.weight q * (1 * G q.2)) = ∑ y : Y, (∑ x : X, Q.weight (x, y)) * G y
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem marginalLeft_pairMass_source_avg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (n : ℕ)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    (marginalLeft (mistPaperPairSource (fun _ : ℕ => pairMass p h0 h1) n)).avg
        (fun z => f (nonemptyTensorPowerFinEquiv Bool n z))
      = ∑ x : Fin (n + 1) → Bool, muP p x * f x := by
  rw [← pairAvg_const_one_right]
  have h := pairAvg_pairMass_source h0 h1 n f (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_zWeight_left]

theorem marginalRight_pairMass_source_avg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (n : ℕ)
    (g : (Fin (n + 1) → Bool) → ℝ) :
    (marginalRight (mistPaperPairSource (fun _ : ℕ => pairMass p h0 h1) n)).avg
        (fun z => g (nonemptyTensorPowerFinEquiv Bool n z))
      = ∑ y : Fin (n + 1) → Bool, muP p y * g y := by
  rw [← pairAvg_const_one_left]
  have h := pairAvg_pairMass_source h0 h1 n (fun _ => 1) g
  simp only [one_mul] at h
  rw [h, sum_zWeight_right]

/-! ## Influences: permutation, convexity, bounds -/

theorem muP_pull (p : ℝ) {L : ℕ} (π : Equiv.Perm (Fin L)) (x : Fin L → Bool) :
    muP p (fun j => x (π j)) = muP p x := by
  unfold muP
  exact Equiv.prod_comp π (fun j => bitWeight p (x j))

/-- **Coefficients of a pulled-back function**: `(f ∘ π⁻¹)^(σ) = f^(σ ∘ π⁻¹)`. -/
theorem pbCoeff_pull (p : ℝ) {L : ℕ} (π : Equiv.Perm (Fin L)) (f : (Fin L → Bool) → ℝ)
    (σ : MultiIndex L 1) :
    pbCoeff p (fun x => f (fun j => x (π.symm j))) σ = pbCoeff p f (fun k => σ (π.symm k)) := by
  unfold pbCoeff
  let E : (Fin L → Bool) ≃ (Fin L → Bool) := Equiv.arrowCongr π.symm (Equiv.refl Bool)
  have hE : ∀ y j, E y j = y (π j) := fun y j => by simp [E, Equiv.arrowCongr_apply]
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (fun j => E y j) = fun j => y (π j) := funext (hE y)
  have h2 : (fun j => E y (π.symm j)) = y := funext fun j => by rw [hE, Equiv.apply_symm_apply]
  have h3 : ∏ j, pbBasis p (σ j) (E y j) = ∏ k, pbBasis p (σ (π.symm k)) (y k) := by
    have := Equiv.prod_comp π (fun k => pbBasis p (σ (π.symm k)) (y k))
    simp only [Equiv.symm_apply_apply] at this
    simp only [hE]
    exact this
  show muP p (E y) * (f (fun j => E y (π.symm j)) * ∏ j, pbBasis p (σ j) (E y j))
    = muP p y * (f y * ∏ k, pbBasis p (σ (π.symm k)) (y k))
  rw [h2, h3]
  congr 1
  show muP p (fun j => E y j) = muP p y
  rw [h1, muP_pull]

theorem degree_pull {L : ℕ} (Q R : MultilinearCoefficientModel L 1) (π : Equiv.Perm (Fin L))
    (τ : MultiIndex L 1) : Q.degree (fun j => τ (π j)) = R.degree τ := by
  unfold MultilinearCoefficientModel.degree MultilinearCoefficientModel.support
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp π (fun k => if τ k ≠ 0 then 1 else 0)

/-- **Influences move with the permutation**: `Inf_i(f ∘ π⁻¹) = Inf_{π i}(f)`. -/
theorem pbInf_pull (p : ℝ) (d : ℕ) {L : ℕ} (π : Equiv.Perm (Fin L)) (f : (Fin L → Bool) → ℝ)
    (i : Fin L) :
    pbInf p d (fun x => f (fun j => x (π.symm j))) i = pbInf p d f (π i) := by
  unfold pbInf MultilinearCoefficientModel.lowDegreeInfluence
  let E : MultiIndex L 1 ≃ MultiIndex L 1 := Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))
  have hE : ∀ τ j, E τ j = τ (π j) := fun τ j => by simp [E, Equiv.arrowCongr_apply]
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hdeg : (pbModel p (fun x => f (fun j => x (π.symm j)))).degree (E τ)
      = (pbModel p f).degree τ := by
    rw [show E τ = fun j => τ (π j) from funext (hE τ)]
    exact degree_pull _ _ π τ
  have hcoeff : (pbModel p (fun x => f (fun j => x (π.symm j)))).coeffSq (E τ)
      = (pbModel p f).coeffSq τ := by
    unfold MultilinearCoefficientModel.coeffSq
    show pbCoeff p _ (E τ) ^ 2 = pbCoeff p f τ ^ 2
    rw [pbCoeff_pull]
    congr 2
    funext k
    rw [hE, Equiv.apply_symm_apply]
  rw [hdeg, hcoeff, hE]

/-- Coefficients are linear. -/
theorem pbCoeff_sum (p : ℝ) {L : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f : ι → (Fin L → Bool) → ℝ) (σ : MultiIndex L 1) :
    pbCoeff p (fun x => ∑ k ∈ s, w k * f k x) σ = ∑ k ∈ s, w k * pbCoeff p (f k) σ := by
  unfold pbCoeff
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **Influences are convex**: the influence of a convex combination is at most the combination
of the influences. -/
theorem pbInf_sum_le (p : ℝ) (d : ℕ) {L : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1) (f : ι → (Fin L → Bool) → ℝ) (i : Fin L) :
    pbInf p d (fun x => ∑ k ∈ s, w k * f k x) i ≤ ∑ k ∈ s, w k * pbInf p d (f k) i := by
  unfold pbInf MultilinearCoefficientModel.lowDegreeInfluence
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hcond : ∀ g : (Fin L → Bool) → ℝ, ((pbModel p g).degree σ ≤ d ∧ σ i ≠ 0)
      ↔ ((Finset.univ.filter fun j => σ j ≠ 0).card ≤ d ∧ σ i ≠ 0) := fun _ => Iff.rfl
  simp only [hcond]
  split_ifs with h
  · unfold MultilinearCoefficientModel.coeffSq
    show pbCoeff p (fun x => ∑ k ∈ s, w k * f k x) σ ^ 2 ≤ ∑ k ∈ s, w k * pbCoeff p (f k) σ ^ 2
    rw [pbCoeff_sum]
    have hc := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le hw hw1
      (p := fun k => pbCoeff p (f k) σ) (fun k _ => Set.mem_univ _)
    simpa [smul_eq_mul] using hc
  · simp

/-- A low-degree influence is at most the variance. -/
theorem lowDegreeInfluence_le_variance {n : ℕ} (Q : MultilinearCoefficientModel n 1) (d : ℕ)
    (i : Fin n) : Q.lowDegreeInfluence d i ≤ Q.variance := by
  unfold MultilinearCoefficientModel.lowDegreeInfluence MultilinearCoefficientModel.variance
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs with h1 h2
  · exact absurd (congrFun h2 i) (by simpa [zeroMultiIndex] using h1.2)
  · exact le_rfl
  · exact le_rfl
  · exact Q.coeffSq_nonneg σ

/-- `pbModel` is the prefix coefficient model of `Invariance.Mossel` on a nonempty prefix. -/
theorem prefixCoefficientModel_eq_pbModel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (M : Probability.FiniteProbabilityMass Bool) (hM : ∀ b, M.weight b = bitWeight p b)
    (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    prefixCoefficientModel (fun _ : ℕ => boolEnsemble M p (by rw [hM]; rfl) hp0 hp1) n
        (fun z => f (nonemptyTensorPowerFinEquiv Bool n z))
      = pbModel p f := by
  rw [prefixCoefficientModel_const_eq_coefficientModel]
  exact coefficientModel_boolEnsemble_eq_pbModel hp0 hp1 M hM n f

/-- The variance of a `[0,1]`-valued function's `p`-biased model is at most `1/4`. -/
theorem pbModel_variance_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) {L : ℕ}
    (f : (Fin L → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (pbModel p f).variance ≤ 1 / 4 := by
  cases L with
  | zero =>
      unfold MultilinearCoefficientModel.variance
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun σ _ => ?_)) (by norm_num)
      rw [if_pos (Subsingleton.elim _ _)]
  | succ n =>
      have hp1' : p < 1 := by linarith
      rw [← prefixCoefficientModel_eq_pbModel hp0 hp1' (bitMass p hp0.le hp1) (fun _ => rfl) n f]
      exact prefixCoefficientModel_variance_le_quarter_of_mem_Icc _ n _ fun z => hf _

theorem pbInf_le_quarter {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (d : ℕ) {L : ℕ}
    (f : (Fin L → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (i : Fin L) :
    pbInf p d f i ≤ 1 / 4 :=
  (lowDegreeInfluence_le_variance _ d i).trans (pbModel_variance_le hp0 hp1 f hf)

theorem pbInf_nonneg (p : ℝ) (d : ℕ) {L : ℕ} (f : (Fin L → Bool) → ℝ) (i : Fin L) :
    0 ≤ pbInf p d f i := by
  unfold pbInf MultilinearCoefficientModel.lowDegreeInfluence
  exact Finset.sum_nonneg fun σ _ => by split_ifs <;> simp [MultilinearCoefficientModel.coeffSq_nonneg]

/-- The coordinates whose degree-`≤ d` `p`-biased influence exceeds `τ`. -/
def pbHigh (p : ℝ) (d : ℕ) (τ : ℝ) {L : ℕ} (f : (Fin L → Bool) → ℝ) : Finset (Fin L) :=
  (pbModel p f).highLowDegreeInfluenceSet d τ

theorem mem_pbHigh {p : ℝ} {d : ℕ} {τ : ℝ} {L : ℕ} {f : (Fin L → Bool) → ℝ} {i : Fin L} :
    i ∈ pbHigh p d τ f ↔ τ < pbInf p d f i := by
  unfold pbHigh MultilinearCoefficientModel.highLowDegreeInfluenceSet
  simp [pbInf]

/-- **List size**: for `[0,1]`-valued `f` and `τ > 0`, at most `d/τ` coordinates have
degree-`≤ d` influence `> τ`. -/
theorem card_pbHigh_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (d : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {L : ℕ} (f : (Fin L → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ((pbHigh p d τ f).card : ℝ) ≤ d / τ :=
  MultilinearCoefficientModel.highLowDegreeInfluenceSet_card_le_degree_div_of_variance_le_one
    _ d hτ ((pbModel_variance_le hp0 hp1 f hf).trans (by norm_num))

/-! ## Majority is stablest on `𝒟_p` -/

/-- `Λ_r(μ) ≤ μ²` for `0 < r < 1` (Gaussian FKG). -/
theorem aksLambda_le_sq {r μ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    aksLambda r μ ≤ μ * μ := by
  have h := mul_le_borellJ (x := μ) (y := 1 - μ) ⟨hμ0, hμ1⟩ ⟨by linarith, by linarith⟩ ⟨hr0, hr1⟩
  show μ - borellJ μ (1 - μ) r ≤ μ * μ
  nlinarith

/-- **Majority is stablest on `𝒟_p`** (`0 < p < 1/2`): there are `τ > 0` and `d` such that every
`[0,1]`-valued `f` on `{0,1}^L` with all degree-`≤ d` `p`-biased influences `≤ τ` has
`E_{𝒟_p^L}[f(x) f(y)] ≥ Λ_{p/(1-p)}(E_{μ_p} f) - ε`. -/
theorem aks_mist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ d : ℕ, ∀ (L : ℕ) (f : (Fin L → Bool) → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ i, pbInf p d f i ≤ τ) →
        aksLambda (p / (1 - p)) (∑ x, muP p x * f x) - ε
          ≤ ∑ z : Fin L → Bool × Bool,
              zWeight p z * (f (fun i => (z i).1) * f (fun i => (z i).2)) := by
  classical
  have h0 := hp0.le
  have h1 := hp1.le
  have hp1' : p < 1 := by linarith
  have hq : 0 < 1 - p := by linarith
  have hr0 : 0 < p / (1 - p) := div_pos hp0 hq
  have hr1 : p / (1 - p) < 1 := by rw [div_lt_one hq]; linarith
  have hML : (marginalLeft (pairMass p h0 h1)).weight true = p := by
    rw [marginalLeft_pairMass_weight]; rfl
  have hMR : (marginalRight (pairMass p h0 h1)).weight true = p := by
    rw [marginalRight_pairMass_weight]; rfl
  let EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble
      (paperLeftMarginalSeq (fun _ : ℕ => pairMass p h0 h1) i) 1 :=
    fun _ => boolEnsemble (marginalLeft (pairMass p h0 h1)) p hML hp0 hp1'
  let EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble
      (paperRightMarginalSeq (fun _ : ℕ => pairMass p h0 h1) i) 1 :=
    fun _ => boolEnsemble (marginalRight (pairMass p h0 h1)) p hMR hp0 hp1'
  have hα0 : 0 < min p (1 - 2 * p) := lt_min hp0 (by linarith)
  have hαhalf : min p (1 - 2 * p) ≤ 1 / 2 := (min_le_left _ _).trans h1
  obtain ⟨τ, hτ, -, hconc⟩ :=
    mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
      (fun _ : ℕ => pairMass p h0 h1) EX EY hα0 hαhalf hr0.le hr1 hε
      (fun _ => pairMass_nonzeroAtomMassAtLeast h0 h1)
      (fun _ => pairMass_maxCorrelationAtMost hp0 h1)
  refine ⟨τ, hτ, mistPaperLowDegreeCutoff (min p (1 - 2 * p)) τ, ?_⟩
  intro L f hf hinf
  cases L with
  | zero =>
      have hμ : ∑ x : Fin 0 → Bool, muP p x * f x = f default := by
        simp [muP, Finset.univ_unique]
        congr 1; exact Subsingleton.elim _ _
      have hz : ∑ z : Fin 0 → Bool × Bool,
          zWeight p z * (f (fun i => (z i).1) * f (fun i => (z i).2)) = f default * f default := by
        simp only [zWeight, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
          Finset.prod_empty, one_mul]
        congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _
      rw [hμ, hz]
      have := aksLambda_le_sq hr0 hr1 (hf default).1 (hf default).2
      linarith
  | succ n =>
      set e := nonemptyTensorPowerFinEquiv Bool n
      have hIcc : PairFunctionsMemIccLeftRight (X := Bool) (Y := Bool) (N := n)
          (fun z => f (e z)) (fun z => f (e z)) := ⟨fun z => hf _, fun z => hf _⟩
      have hmodelL : pairLeftSourceModel EX n (fun z => f (e z)) = pbModel p f :=
        prefixCoefficientModel_eq_pbModel hp0 hp1' (marginalLeft (pairMass p h0 h1))
          (marginalLeft_pairMass_weight h0 h1) n f
      have hmodelR : pairRightSourceModel EY n (fun z => f (e z)) = pbModel p f :=
        prefixCoefficientModel_eq_pbModel hp0 hp1' (marginalRight (pairMass p h0 h1))
          (marginalRight_pairMass_weight h0 h1) n f
      have hlow : MistPaperLowDegreeInfluence (fun _ : ℕ => pairMass p h0 h1) EX EY n
          (min p (1 - 2 * p)) τ (fun z => f (e z)) (fun z => f (e z)) := by
        intro i
        rw [hmodelL, hmodelR, max_self]
        exact hinf i
      have key := (hconc n (fun z => f (e z)) (fun z => f (e z)) hIcc hlow).1
      rw [marginalLeft_pairMass_source_avg, marginalRight_pairMass_source_avg,
        pairAvg_pairMass_source] at key
      exact key

end Hardness.BhangaleKhot.IndependentSet
