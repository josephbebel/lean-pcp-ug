import Hardness.BhangaleKhot.AKS.Soundness

/-!
# Majority is stablest on the `ρ`-correlated uniform bit pair (KKMO)

The Max-Cut reduction of Khot–Kindler–Mossel–O'Donnell (KKMO) draws pairs of bits `(x, y)` with
uniform marginals and correlation `ρ ∈ (-1, 0)`: `Pr[x = y] = (1+ρ)/2`, `Pr[x ≠ y] = (1-ρ)/2`.
This file instantiates the two-function majority-is-stablest theorem of Mossel, *Gaussian bounds
for noise correlation of functions*
(`Invariance.Mossel.CompleteFiniteOrthonormalEnsemble.mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix`)
on this pair, using the `p`-biased Fourier analysis of `Hardness.BhangaleKhot.AKS.Fourier` at
`p = 1/2`.

* `rhoPairWeight`, `rhoPairMass`: the pair law; its marginals are `bitWeight (1/2)`.
* `rhoPairMass_maxCorrelationAtMost`: the maximal correlation is `≤ -ρ` (it is exactly `|ρ|`).
* `rhoZWeight`: the product law on `(Fin L → Bool × Bool)`; `pairAvg_rhoPairMass_source`
  identifies it with Mossel's pair source.
* `kkmo_mist`: every `[0,1]`-valued `f` with small degree-`≤ d` influences has
  `E[f(x) f(y)] ≥ Λ_{-ρ}(E f) - ε`, where `Λ_r(μ) = stabThrMin₂ r μ μ` (`aksLambda`).
-/

noncomputable section

open scoped BigOperators

namespace Gaussian.KindlerODonnell.MaxCut

open Hardness.BhangaleKhot.IndependentSet
open Invariance.Mossel Invariance.Mossel.FiniteProbabilityMass Invariance.Mossel.CompleteFiniteOrthonormalEnsemble

/-! ## The pair law -/

/-- The `ρ`-correlated uniform bit pair: `(1+ρ)/4` on equal bits, `(1-ρ)/4` on unequal bits. -/
def rhoPairWeight (ρ : ℝ) (t : Bool × Bool) : ℝ := if t.1 = t.2 then (1 + ρ) / 4 else (1 - ρ) / 4

theorem rhoPairWeight_nonneg {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (t : Bool × Bool) :
    0 ≤ rhoPairWeight ρ t := by
  unfold rhoPairWeight
  split_ifs <;> linarith [h.1, h.2]

theorem sum_rhoPairWeight (ρ : ℝ) : ∑ t : Bool × Bool, rhoPairWeight ρ t = 1 := by
  rw [Fintype.sum_prod_type]
  simp [rhoPairWeight]
  ring

theorem sum_rhoPairWeight_right (ρ : ℝ) (b : Bool) :
    ∑ y : Bool, rhoPairWeight ρ (b, y) = bitWeight (1 / 2) b := by
  cases b <;> simp [rhoPairWeight, bitWeight] <;> ring

theorem sum_rhoPairWeight_left (ρ : ℝ) (b : Bool) :
    ∑ x : Bool, rhoPairWeight ρ (x, b) = bitWeight (1 / 2) b := by
  cases b <;> simp [rhoPairWeight, bitWeight] <;> ring

/-- The `ρ`-correlated uniform bit pair as a finite probability mass on `Bool × Bool`
(for `ρ ∈ [-1, 1]`). -/
def rhoPairMass (ρ : ℝ) (h : -1 ≤ ρ ∧ ρ ≤ 1) :
    Probability.FiniteProbabilityMass (Bool × Bool) where
  weight := rhoPairWeight ρ
  nonneg := rhoPairWeight_nonneg h
  total := sum_rhoPairWeight ρ

theorem marginalLeft_rhoPairMass_weight {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (b : Bool) :
    (marginalLeft (rhoPairMass ρ h)).weight b = bitWeight (1 / 2) b :=
  sum_rhoPairWeight_right ρ b

theorem marginalRight_rhoPairMass_weight {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (b : Bool) :
    (marginalRight (rhoPairMass ρ h)).weight b = bitWeight (1 / 2) b :=
  sum_rhoPairWeight_left ρ b

theorem rhoPairMass_nonzeroAtomMassAtLeast {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (hρ : ρ ≤ 0) :
    nonzeroAtomMassAtLeast (rhoPairMass ρ h) ((1 + ρ) / 4) := by
  rintro ⟨a, b⟩ _
  change (1 + ρ) / 4 ≤ rhoPairWeight ρ (a, b)
  unfold rhoPairWeight
  split_ifs <;> linarith

/-- **The maximal correlation of the pair is at most `-ρ`** (`ρ ≤ 0`).  A centered function of a
uniform bit is `±a`; the pair average of two centered functions is `ρ a c`. -/
theorem rhoPairMass_maxCorrelationAtMost {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (hρ : ρ ≤ 0) :
    maxCorrelationAtMost (rhoPairMass ρ h) (-ρ) := by
  intro f g hf hg hf2 hg2
  simp only [Probability.FiniteProbabilityMass.avg,
    Probability.FiniteProbabilityMass.secondMoment, Fintype.sum_bool,
    marginalLeft_rhoPairMass_weight, marginalRight_rhoPairMass_weight, bitWeight] at hf hg hf2 hg2
  simp only [if_true, Bool.false_eq_true, if_false] at hf hg hf2 hg2
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, rhoPairMass, rhoPairWeight]
  simp only [if_true, Bool.true_eq_false, Bool.false_eq_true, if_false]
  set a := f true; set b := f false; set c := g true; set d := g false
  have hb : b = -a := by linarith
  have hd : d = -c := by linarith
  rw [hb, hd]
  rw [hb] at hf2
  rw [hd] at hg2
  have hV : (1 + ρ) / 4 * (a * c) + (1 - ρ) / 4 * (a * -c)
      + ((1 - ρ) / 4 * (-a * c) + (1 + ρ) / 4 * (-a * -c)) = ρ * (a * c) := by ring
  rw [hV, abs_mul, abs_of_nonpos hρ, abs_mul]
  have ha : |a| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith
  have hc : |c| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith
  have : |a| * |c| ≤ 1 := by
    nlinarith [abs_nonneg a, abs_nonneg c]
  nlinarith [abs_nonneg a, abs_nonneg c]

/-! ## The product law -/

/-- `∏ᵢ rhoPairWeight ρ (zᵢ)`, the law of the pair of strings `(x, y)`. -/
def rhoZWeight {L : ℕ} (ρ : ℝ) (z : Fin L → Bool × Bool) : ℝ := ∏ i, rhoPairWeight ρ (z i)

theorem rhoZWeight_nonneg {L : ℕ} {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (z : Fin L → Bool × Bool) :
    0 ≤ rhoZWeight ρ z :=
  Finset.prod_nonneg fun _ _ => rhoPairWeight_nonneg h _

theorem sum_rhoZWeight (L : ℕ) (ρ : ℝ) : ∑ z : Fin L → Bool × Bool, rhoZWeight ρ z = 1 :=
  Hardness.BhangaleKhot.sum_prod_eq_one _ (sum_rhoPairWeight ρ)

/-- Summing against `rhoZWeight` over `z : Fin L → Bool × Bool` is the double sum over its two
halves `x = (zᵢ.1)ᵢ`, `y = (zᵢ.2)ᵢ` against `∏ᵢ rhoPairWeight ρ (xᵢ, yᵢ)`. -/
theorem sum_rhoZWeight_eq_sum_sum (ρ : ℝ) {L : ℕ} (F : (Fin L → Bool) → (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, rhoZWeight ρ z * F (fun i => (z i).1) (fun i => (z i).2)
      = ∑ x : Fin L → Bool, ∑ y : Fin L → Bool,
          (∏ i, rhoPairWeight ρ (x i, y i)) * F x y := by
  rw [← Fintype.sum_prod_type']
  exact ((Equiv.arrowProdEquivProdArrow (Fin L) (fun _ => Bool) (fun _ => Bool)).sum_comp
    (fun q => (∏ i, rhoPairWeight ρ (q.1 i, q.2 i)) * F q.1 q.2))

theorem sum_prod_rhoPairWeight_right (ρ : ℝ) {L : ℕ} (x : Fin L → Bool) :
    ∑ y : Fin L → Bool, ∏ i, rhoPairWeight ρ (x i, y i) = muP (1 / 2) x := by
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset Bool))
    (fun i b => rhoPairWeight ρ (x i, b))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  unfold muP
  exact Finset.prod_congr rfl fun i _ => sum_rhoPairWeight_right ρ (x i)

theorem sum_prod_rhoPairWeight_left (ρ : ℝ) {L : ℕ} (y : Fin L → Bool) :
    ∑ x : Fin L → Bool, ∏ i, rhoPairWeight ρ (x i, y i) = muP (1 / 2) y := by
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset Bool))
    (fun i b => rhoPairWeight ρ (b, y i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  unfold muP
  exact Finset.prod_congr rfl fun i _ => sum_rhoPairWeight_left ρ (y i)

/-- The first string `x` of the `ρ`-pair is uniform: `E[f(x)] = E_{unif}[f]`. -/
theorem sum_rhoZWeight_left (ρ : ℝ) {L : ℕ} (f : (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, rhoZWeight ρ z * f (fun i => (z i).1)
      = ∑ x : Fin L → Bool, muP (1 / 2) x * f x := by
  rw [sum_rhoZWeight_eq_sum_sum ρ (fun x _ => f x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, sum_prod_rhoPairWeight_right]

/-- The second string `y` of the `ρ`-pair is uniform: `E[g(y)] = E_{unif}[g]`. -/
theorem sum_rhoZWeight_right (ρ : ℝ) {L : ℕ} (g : (Fin L → Bool) → ℝ) :
    ∑ z : Fin L → Bool × Bool, rhoZWeight ρ z * g (fun i => (z i).2)
      = ∑ y : Fin L → Bool, muP (1 / 2) y * g y := by
  rw [sum_rhoZWeight_eq_sum_sum ρ (fun _ y => g y), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, sum_prod_rhoPairWeight_left]

/-- **The product law**: Mossel's pair source of the `ρ`-pair is `rhoZWeight`. -/
theorem pairAvg_rhoPairMass_source {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (n : ℕ)
    (f g : (Fin (n + 1) → Bool) → ℝ) :
    pairAvg (mistPaperPairSource (fun _ : ℕ => rhoPairMass ρ h) n)
        (fun z => f (nonemptyTensorPowerFinEquiv Bool n z))
        (fun z => g (nonemptyTensorPowerFinEquiv Bool n z))
      = ∑ z : Fin (n + 1) → Bool × Bool,
          rhoZWeight ρ z * (f (fun i => (z i).1) * g (fun i => (z i).2)) := by
  rw [sum_rhoZWeight_eq_sum_sum ρ (fun x y => f x * g y)]
  set e := nonemptyTensorPowerFinEquiv Bool n
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  rw [Fintype.sum_prod_type]
  have hw : ∀ x y, (mistPaperPairSource (fun _ : ℕ => rhoPairMass ρ h) n).weight (x, y)
      = ∏ i, rhoPairWeight ρ (e x i, e y i) := fun x y =>
    pairTensorPrefixMass_weight_eq_finprod (fun _ : ℕ => rhoPairMass ρ h) (x, y)
  simp only [hw]
  rw [← e.sum_comp (fun u => ∑ y : Fin (n + 1) → Bool,
    (∏ i, rhoPairWeight ρ (u i, y i)) * (f u * g y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact e.sum_comp (fun v => (∏ i, rhoPairWeight ρ (e x i, v i)) * (f (e x) * g v))

theorem marginalLeft_rhoPairMass_source_avg {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (n : ℕ)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    (marginalLeft (mistPaperPairSource (fun _ : ℕ => rhoPairMass ρ h) n)).avg
        (fun z => f (nonemptyTensorPowerFinEquiv Bool n z))
      = ∑ x : Fin (n + 1) → Bool, muP (1 / 2) x * f x := by
  rw [← pairAvg_const_one_right]
  have h' := pairAvg_rhoPairMass_source h n f (fun _ => 1)
  simp only [mul_one] at h'
  rw [h', sum_rhoZWeight_left]

theorem marginalRight_rhoPairMass_source_avg {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (n : ℕ)
    (g : (Fin (n + 1) → Bool) → ℝ) :
    (marginalRight (mistPaperPairSource (fun _ : ℕ => rhoPairMass ρ h) n)).avg
        (fun z => g (nonemptyTensorPowerFinEquiv Bool n z))
      = ∑ y : Fin (n + 1) → Bool, muP (1 / 2) y * g y := by
  rw [← pairAvg_const_one_left]
  have h' := pairAvg_rhoPairMass_source h n (fun _ => 1) g
  simp only [one_mul] at h'
  rw [h', sum_rhoZWeight_right]

/-! ## Majority is stablest on the `ρ`-pair -/

/-- **Majority is stablest for the KKMO pair** (`-1 < ρ < 0`): there are `τ > 0` and `d` such
that every `[0,1]`-valued `f` on `{0,1}^L` with all degree-`≤ d` uniform influences `≤ τ` has
`E_{(x,y)}[f(x) f(y)] ≥ Λ_{-ρ}(E f) - ε`. -/
theorem kkmo_mist {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ d : ℕ, ∀ (L : ℕ) (f : (Fin L → Bool) → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ i, pbInf (1 / 2) d f i ≤ τ) →
        aksLambda (-ρ) (∑ x, muP (1 / 2) x * f x) - ε
          ≤ ∑ z : Fin L → Bool × Bool,
              rhoZWeight ρ z * (f (fun i => (z i).1) * f (fun i => (z i).2)) := by
  classical
  have h : -1 ≤ ρ ∧ ρ ≤ 1 := ⟨hρ1.le, by linarith⟩
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hML : (marginalLeft (rhoPairMass ρ h)).weight true = 1 / 2 := by
    rw [marginalLeft_rhoPairMass_weight]; rfl
  have hMR : (marginalRight (rhoPairMass ρ h)).weight true = 1 / 2 := by
    rw [marginalRight_rhoPairMass_weight]; rfl
  let EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble
      (paperLeftMarginalSeq (fun _ : ℕ => rhoPairMass ρ h) i) 1 :=
    fun _ => boolEnsemble (marginalLeft (rhoPairMass ρ h)) (1 / 2) hML hp0 hp1
  let EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble
      (paperRightMarginalSeq (fun _ : ℕ => rhoPairMass ρ h) i) 1 :=
    fun _ => boolEnsemble (marginalRight (rhoPairMass ρ h)) (1 / 2) hMR hp0 hp1
  have hα0 : 0 < (1 + ρ) / 4 := by linarith
  have hαhalf : (1 + ρ) / 4 ≤ 1 / 2 := by linarith
  have hr0 : 0 < -ρ := by linarith
  have hr1 : -ρ < 1 := by linarith
  obtain ⟨τ, hτ, -, hconc⟩ :=
    mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
      (fun _ : ℕ => rhoPairMass ρ h) EX EY hα0 hαhalf hr0.le hr1 hε
      (fun _ => rhoPairMass_nonzeroAtomMassAtLeast h hρ0.le)
      (fun _ => rhoPairMass_maxCorrelationAtMost h hρ0.le)
  refine ⟨τ, hτ, mistPaperLowDegreeCutoff ((1 + ρ) / 4) τ, ?_⟩
  intro L f hf hinf
  cases L with
  | zero =>
      have hμ : ∑ x : Fin 0 → Bool, muP (1 / 2) x * f x = f default := by
        simp [muP, Finset.univ_unique]
        congr 1; exact Subsingleton.elim _ _
      have hz : ∑ z : Fin 0 → Bool × Bool,
          rhoZWeight ρ z * (f (fun i => (z i).1) * f (fun i => (z i).2))
            = f default * f default := by
        simp only [rhoZWeight, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
          Finset.prod_empty, one_mul]
        congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _
      rw [hμ, hz]
      have := aksLambda_le_sq hr0 hr1 (hf default).1 (hf default).2
      linarith
  | succ n =>
      set e := nonemptyTensorPowerFinEquiv Bool n
      have hIcc : PairFunctionsMemIccLeftRight (X := Bool) (Y := Bool) (N := n)
          (fun z => f (e z)) (fun z => f (e z)) := ⟨fun z => hf _, fun z => hf _⟩
      have hmodelL : pairLeftSourceModel EX n (fun z => f (e z)) = pbModel (1 / 2) f :=
        prefixCoefficientModel_eq_pbModel hp0 hp1 (marginalLeft (rhoPairMass ρ h))
          (marginalLeft_rhoPairMass_weight h) n f
      have hmodelR : pairRightSourceModel EY n (fun z => f (e z)) = pbModel (1 / 2) f :=
        prefixCoefficientModel_eq_pbModel hp0 hp1 (marginalRight (rhoPairMass ρ h))
          (marginalRight_rhoPairMass_weight h) n f
      have hlow : MistPaperLowDegreeInfluence (fun _ : ℕ => rhoPairMass ρ h) EX EY n
          ((1 + ρ) / 4) τ (fun z => f (e z)) (fun z => f (e z)) := by
        intro i
        rw [hmodelL, hmodelR, max_self]
        exact hinf i
      have key := (hconc n (fun z => f (e z)) (fun z => f (e z)) hIcc hlow).1
      rw [marginalLeft_rhoPairMass_source_avg, marginalRight_rhoPairMass_source_avg,
        pairAvg_rhoPairMass_source] at key
      exact key

end Gaussian.KindlerODonnell.MaxCut
