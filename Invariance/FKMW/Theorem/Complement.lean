import Invariance.FKMW.Theorem.Endpoints
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Slice.Harmonic.Extension.Complement
import Slice.Harmonic.Gaussian.Measure
import Gaussian.Measure.Mean
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
open Finset

/-!
# Complement symmetry `p ↦ 1 - p`, `r ↦ n - r`

The invariance theorem of Filmus–Kindler–Mossel–Wimmer (CCC 2016) is first proved for `p ≤ 1/2`.
This file proves the symmetry lemmas used to remove that hypothesis: under complementing the
slice (`Slice.complFun`) and flipping every bit of the cube, the `μ_p` cube mean, the slice
average and the Gaussian mean of `ψ` applied to the harmonic extension turn into the
corresponding quantities for `1 - p` and `n - r` (`endpointMean_complFun`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice Probability

open CubeGaussian

/-! ### Bool complement on the cube -/

/-- Bitwise negation `x ↦ ¬x` on the cube `{0,1}ⁿ`. -/
def boolCompl {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun i => !(x i)

lemma boolCompl_boolCompl {n : ℕ} (x : Fin n → Bool) : boolCompl (boolCompl x) = x := by
  funext i
  simp [boolCompl]

/-- Bitwise negation as an involutive equivalence of the cube. -/
noncomputable def boolComplEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := boolCompl
  invFun := boolCompl
  left_inv := by intro x; simp [boolCompl_boolCompl]
  right_inv := by intro x; simp [boolCompl_boolCompl]

lemma boolToReal_boolCompl {n : ℕ} (x : Fin n → Bool) :
    boolToReal (n := n) (boolCompl x) = fun i => 1 - boolToReal (n := n) x i := by
  funext i
  cases h : x i <;> simp [boolToReal, boolCompl, h]

/-! ### Cube mean symmetry (`μ_p` under bit-flip) -/

lemma cubeMeanP_boolCompl (n : ℕ) (p : ℝ) (g : (Fin n → Bool) → ℝ) :
    cubeMeanP n p g = cubeMeanP n (1 - p) (fun x => g (boolCompl x)) := by
  classical
  -- Reindex the cube sum by the involution `x ↦ ¬x`.
  unfold cubeMeanP
  refine
    (Fintype.sum_equiv (boolComplEquiv n)
      (fun x => g x * ∏ i : Fin n, if x i then p else (1 - p))
      (fun x => g (boolCompl x) * ∏ i : Fin n, if x i then (1 - p) else (1 - (1 - p))) ?_)
  intro x
  -- `weight_p(x) = weight_{1-p}(¬x)`
  have hwt :
      (∏ i : Fin n, if x i then p else (1 - p)) =
        ∏ i : Fin n, if boolCompl x i then (1 - p) else (1 - (1 - p)) := by
    refine Finset.prod_congr rfl ?_
    intro i _hi
    cases h : x i <;> simp [boolCompl, h]
  simp [boolComplEquiv, boolCompl_boolCompl, hwt]

/-! ### Harmonic Boolean extension under complement -/

lemma harmonicExtensionBool_complFun
    {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) (x : Fin n → Bool) :
    harmonicExtensionBool (n := n) (r := n - r) (Slice.complFun (n := n) (m := r) hrn f) x =
      harmonicExtensionBool (n := n) (r := r) f (boolCompl x) := by
  -- Reduce to `harmonicExtension_complFun` on `boolToReal`.
  unfold harmonicExtensionBool
  -- `boolToReal (¬x) = 1 - boolToReal x`.
  have hbr := boolToReal_boolCompl (n := n) x
  -- Apply the real identity and rewrite.
  simpa [hbr, Pi.sub_apply] using
    (harmonicExtension_complFun (n := n) (r := r) hrn f (boolToReal (n := n) x))

lemma harmonicExtensionBool_mem_eq
    {n r : ℕ} (f : Slice n r → ℝ) (S : Slice n r) :
    harmonicExtensionBool f (fun i => decide (i ∈ (S : Finset (Fin n)))) = f S := by
  exact harmonicExtensionBool_sliceToBool_eq (f := f) S

/-! ### Slice average symmetry -/

lemma sliceAvgBool_complFun
    {n r : ℕ} (hrn : r ≤ n) (ψ : ℝ → ℝ) (f : Slice n r → ℝ) :
    sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
      sliceAvgBool n (n - r) (fun x =>
        ψ (harmonicExtensionBool (n := n) (r := n - r) (Slice.complFun (n := n) (m := r) hrn f) x)) := by
  classical
  -- Both sides are averages of `ψ ∘ f` on the corresponding slice, since `harmonicExtensionBool`
  -- agrees with `f` on slice indicator points.
  have hrn' : (n - r) ≤ n := Nat.sub_le n r
  have : Nonempty (Slice n r) := by
    refine ⟨⟨Finset.image (Fin.castLE hrn) (Finset.univ : Finset (Fin r)), ?_⟩⟩
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn)]
    simp [Fintype.card_fin]
  have : Nonempty (Slice n (n - r)) := by
    refine ⟨⟨Finset.image (Fin.castLE hrn') (Finset.univ : Finset (Fin (n - r))), ?_⟩⟩
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn')]
    simp [Fintype.card_fin]
  -- Unfold `sliceAvgBool` on both sides, rewriting `harmonicExtensionBool` to `f` on slice points.
  have hL :
      sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) =
        avg (fun S : Slice n r => ψ (f S)) := by
    have hchoose_ne : Nat.choose n r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn)
    simp [sliceAvgBool, hrn, hchoose_ne, harmonicExtensionBool_mem_eq, avg]
  have hR :
      sliceAvgBool n (n - r) (fun x =>
        ψ (harmonicExtensionBool (n := n) (r := n - r) (Slice.complFun (n := n) (m := r) hrn f) x)) =
        avg (fun T : Slice n (n - r) => ψ (Slice.complFun (n := n) (m := r) hrn f T)) := by
    have hchoose_ne : Nat.choose n (n - r) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hrn')
    simp [sliceAvgBool, hrn', hchoose_ne, harmonicExtensionBool_mem_eq, avg]
  -- Compare these averages via the complement equivalence.
  have hsum :
      (∑ S : Slice n r, ψ (f S)) =
        ∑ T : Slice n (n - r), ψ (Slice.complFun (n := n) (m := r) hrn f T) := by
    refine
      (Fintype.sum_equiv (Slice.complEquiv (n := n) (m := r) hrn) (fun S => ψ (f S))
        (fun T => ψ (Slice.complFun (n := n) (m := r) hrn f T)) ?_)
    intro S
    simp [Slice.complEquiv, Slice.complFun, Slice.complInv_compl]
  have hcardNat :
      Fintype.card (Slice n r) = Fintype.card (Slice n (n - r)) :=
    Fintype.card_congr (Slice.complEquiv (n := n) (m := r) hrn)
  have hcard :
      (Fintype.card (Slice n (n - r)) : ℝ) = (Fintype.card (Slice n r) : ℝ) := by
    exact_mod_cast hcardNat.symm
  rw [hL, hR]
  unfold avg
  rw [hsum, hcard]

/-! ### Gaussian symmetry under negation -/

lemma gaussianMean_comp_neg (n : ℕ) (F : (Fin n → ℝ) → ℝ) :
    Gaussian.gaussianMean n (fun z => F (fun i => -z i)) = Gaussian.gaussianMean n F := by
  classical
  -- Use measure-preservation of coordinatewise negation for the product standard Gaussian measure.
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ : Fin n => MeasurableEquiv.neg ℝ)
  have hmap : MeasureTheory.Measure.map e μ = μ := by
    have hpi :
        MeasureTheory.Measure.map (fun x i => -(x i))
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
          MeasureTheory.Measure.pi
            (fun _ : Fin n => MeasureTheory.Measure.map (fun x => -x) (ProbabilityTheory.gaussianReal 0 1)) := by
      simpa using
        (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
          (f := fun _ : Fin n => (fun x : ℝ => -x))
          (hf := fun _ => (measurable_neg : Measurable fun x : ℝ => -x).aemeasurable))
    have hcoord : (fun _ : Fin n => MeasureTheory.Measure.map (fun x => -x) (ProbabilityTheory.gaussianReal 0 1)) =
        fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1 := by
      funext _i
      simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal)))
    -- `e` is pointwise negation.
    have he : (fun x : Fin n → ℝ => e x) = (fun x : Fin n → ℝ => fun i => -x i) := by
      funext x i
      rfl
    simpa [μ, he, hcoord] using hpi
  have hmp : MeasureTheory.MeasurePreserving e μ μ := by
    refine ⟨e.measurable, ?_⟩
    simp [hmap]
  have hint :=
    (MeasureTheory.MeasurePreserving.integral_comp' (μ := μ) (ν := μ) hmp (g := F))
  -- `e x` is `-x` pointwise.
  have he' : (fun x : Fin n → ℝ => F (e x)) = fun z => F (fun i => -z i) := by
    funext z
    rfl
  simpa [Gaussian.gaussianMean, μ, he'] using hint

/-! ### Endpoint means under complement (`π ∈ {𝒢_p, μ_p}` simultaneously) -/

/-- For both endpoints (the cube `μ_p` and the Gaussian), the endpoint mean of `ψ ∘ Hf` at bias `p`
equals the endpoint mean of `ψ ∘ H(complFun f)` at bias `1 - p` on the complementary slice
`Slice n (n - r)`. -/
lemma endpointMean_complFun
    {n r : ℕ} (hrn : r ≤ n)
    (p : ℝ) (ψ : ℝ → ℝ) (f : Slice n r → ℝ) :
    ∀ ep : Endpoint,
      endpointMean (n := n) (r := r) ep p f ψ =
        endpointMean (n := n) (r := n - r) ep (1 - p)
          (Slice.complFun (n := n) (m := r) hrn f) ψ
  | Endpoint.cube => by
      -- cube: reindex by `x ↦ ¬x` and use `harmonicExtensionBool_complFun`.
      -- Avoid `simp`-loops between `p` and `1-p`.
      simp [endpointMean]
      -- Reindex the `p`-cube mean by bit-flip.
      rw [cubeMeanP_boolCompl (n := n) (p := p)
        (g := fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))]
      -- Identify the integrands using the harmonic complement identity.
      simp [harmonicExtensionBool_complFun]
  | Endpoint.gaussian => by
      classical
      -- Rewrite both endpoint means in the `gaussianMean` form.
      have hL :
          endpointMean (n := n) (r := r) Endpoint.gaussian p f ψ =
            Gaussian.gaussianMean n (fun z =>
              ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))) := by
        simpa [endpointMean] using
          (gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled (n := n) (r := r) (f := f) (p := p) (ψ := ψ))
      have hR :
          endpointMean (n := n) (r := n - r) Endpoint.gaussian (1 - p)
              (Slice.complFun (n := n) (m := r) hrn f) ψ =
            Gaussian.gaussianMean n (fun z =>
              ψ (harmonicExtension (n := n) (r := n - r)
                (Slice.complFun (n := n) (m := r) hrn f)
                (fun i => Real.sqrt ((1 - p) * (1 - (1 - p))) * z i))) := by
        simpa [endpointMean] using
          (gaussianMeanP_harmonicExtension_eq_gaussianMean_scaled (n := n) (r := n - r)
            (f := Slice.complFun (n := n) (m := r) hrn f) (p := (1 - p)) (ψ := ψ))
      have hsqrt : Real.sqrt ((1 - p) * p) = Real.sqrt (p * (1 - p)) := by
        simp [mul_comm]
      -- Compare the two `gaussianMean` expressions using complement + shift invariance + `z ↦ -z`.
      have hcomp :
          Gaussian.gaussianMean n (fun z =>
            ψ (harmonicExtension (n := n) (r := n - r)
              (Slice.complFun (n := n) (m := r) hrn f)
              (fun i => Real.sqrt (p * (1 - p)) * z i))) =
            Gaussian.gaussianMean n (fun z =>
              ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))) := by
        have hshift :
            (fun z : Fin n → ℝ =>
                ψ (harmonicExtension (n := n) (r := r) f
                  (fun i => 1 - (Real.sqrt (p * (1 - p)) * z i)))) =
              fun z : Fin n → ℝ =>
                ψ (harmonicExtension (n := n) (r := r) f (fun i => -(Real.sqrt (p * (1 - p)) * z i))) := by
          funext z
          have h :=
            MultilinearPoly.harmonicExtension_shift_invariant (f := f)
              (x := fun i => -(Real.sqrt (p * (1 - p)) * z i)) (c := (1 : ℝ))
          have h' :
              harmonicExtension f (fun i => 1 - (Real.sqrt (p * (1 - p)) * z i)) =
                harmonicExtension f (fun i => -(Real.sqrt (p * (1 - p)) * z i)) := by
            simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
          simp [h']
        calc
          Gaussian.gaussianMean n (fun z =>
              ψ (harmonicExtension (n := n) (r := n - r)
                (Slice.complFun (n := n) (m := r) hrn f)
                (fun i => Real.sqrt (p * (1 - p)) * z i)))
              =
              Gaussian.gaussianMean n (fun z =>
                ψ (harmonicExtension (n := n) (r := r) f
                  (fun i => 1 - (Real.sqrt (p * (1 - p)) * z i)))) := by
                simp [Gaussian.gaussianMean, harmonicExtension_complFun]
          _ =
              Gaussian.gaussianMean n (fun z =>
                ψ (harmonicExtension (n := n) (r := r) f
                  (fun i => -(Real.sqrt (p * (1 - p)) * z i)))) := by
                simp [hshift]
          _ =
              Gaussian.gaussianMean n (fun z =>
                ψ (harmonicExtension (n := n) (r := r) f
                  (fun i => Real.sqrt (p * (1 - p)) * z i))) := by
                -- Reindex by `z ↦ -z`.
                simpa [mul_assoc, mul_left_comm, mul_comm] using
                  (gaussianMean_comp_neg (n := n)
                    (F := fun z => ψ (harmonicExtension (n := n) (r := r) f
                      (fun i => Real.sqrt (p * (1 - p)) * z i))))
      calc
        endpointMean (n := n) (r := r) Endpoint.gaussian p f ψ
            =
            Gaussian.gaussianMean n (fun z =>
              ψ (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i))) := hL
        _ =
            Gaussian.gaussianMean n (fun z =>
              ψ (harmonicExtension (n := n) (r := n - r)
                (Slice.complFun (n := n) (m := r) hrn f)
                (fun i => Real.sqrt (p * (1 - p)) * z i))) := hcomp.symm
        _ =
            Gaussian.gaussianMean n (fun z =>
              ψ (harmonicExtension (n := n) (r := n - r)
                (Slice.complFun (n := n) (m := r) hrn f)
                (fun i => Real.sqrt ((1 - p) * (1 - (1 - p))) * z i))) := by
              -- rewrite the scaling factor
              simp [mul_comm]
        _ =
            endpointMean (n := n) (r := n - r) Endpoint.gaussian (1 - p)
              (Slice.complFun (n := n) (m := r) hrn f) ψ := by
              simp [hR]

end

end

end

end Invariance.FKMW
