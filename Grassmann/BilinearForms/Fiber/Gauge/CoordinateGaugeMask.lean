import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Fourier.RankMaskGeometry
import Grassmann.BilinearForms.Fiber.Gauge.MaskedGaugeConvolution
import Grassmann.BilinearForms.Fiber.Strip.AffineStripIncidence

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- The literal one-cell tensor gauge, with its remaining vector unrestricted. -/
def coordinateTensorGaugeMap {p q r : ℕ} (i : Fin p) (j : Fin q) :
    (Fin r → F2) →ₗ[F2] TensorSpace p q r where
  toFun z := pureTensor (Pi.single i 1) (Pi.single j 1) z
  map_add' z w := by ext a b c; simp [pureTensor, mul_add]
  map_smul' t z := by ext a b c; simp [pureTensor]; ring

/-- The actual high-flattening part of one coordinate mixed strip. -/
def coordinateStripHighFrequencies {p q r : ℕ} (i : Fin p) (j : Fin q) (d : ℕ) :
    Finset (TensorSpace p q r) :=
  Finset.univ.filter (fun A =>
    A ∈ tensorStrip (Pi.single i 1) (Pi.single j 1) ∧
    d < (tensorFlattenU p q r A).rank ∧ d < (tensorFlattenV p q r A).rank ∧
    d < (tensorFlattenUV p q r A).rank)

/-- The actual high-rank strip mask has a bounded exceptional set on each
active one-cell gauge coset. The geometry is proved, not assumed. -/
theorem coordinateStripHighFrequencies_holes_le {p q r : ℕ}
    (i : Fin p) (j : Fin q) (d : ℕ) (B : TensorSpace p q r)
    (hactive : ∃ z : (coordinateTensorGaugeMap (r := r) i j).range,
      B + z.1 ∈ coordinateStripHighFrequencies i j d) :
    (Finset.univ.filter (fun z : (coordinateTensorGaugeMap (r := r) i j).range =>
      B + z.1 ∉ coordinateStripHighFrequencies i j d)).card ≤ 3 * 2 ^ d := by
  let L := coordinateTensorGaugeMap (r := r) i j
  let H := L.range
  let C := tensorStrip (Pi.single i 1) (Pi.single j 1) (r := r)
  have hL : Function.Injective L := by
    intro z w h
    funext k
    have hk := congrFun (congrFun (congrFun h i) j) k
    simp [L, coordinateTensorGaugeMap, pureTensor] at hk
    exact hk
  let e := LinearEquiv.ofInjective L hL
  have hHC : H ≤ C := by
    rintro T ⟨z, rfl⟩
    refine ⟨(fun b c => (Pi.single j (1 : F2) : Fin q → F2) b * z c), 0, ?_⟩
    ext a b c
    simp [L, coordinateTensorGaugeMap, pureTensor, tensorOfU, tensorOfV, mul_assoc]
  obtain ⟨z0, hz0⟩ := hactive
  have hgood := (Finset.mem_filter.mp hz0).2
  have hB : B ∈ C := by
    have h := C.sub_mem hgood.1 (hHC z0.property)
    simp at h
    exact h
  have hcoset (z : H) : B + z.1 ∈ C := C.add_mem hB (hHC z.property)
  have he (z : H) :
      (B + z0.1) + L (e.symm (z + z0)) = B + z.1 := by
    have hval : L (e.symm (z + z0)) = (z + z0).1 := by
      have h := congrArg (fun w : H => w.1) (e.apply_symm_apply (z + z0))
      exact h
    rw [hval]
    have hz : z0.1 + z0.1 = 0 := by ext a b c; exact f2_add_self _
    change B + z0.1 + (z.1 + z0.1) = B + z.1
    calc
      _ = B + z.1 + (z0.1 + z0.1) := by abel
      _ = _ := by rw [hz, add_zero]
  let bad (v : Fin r → F2) :=
    (tensorFlattenU p q r ((B + z0.1) + L v)).rank ≤ d ∨
    (tensorFlattenV p q r ((B + z0.1) + L v)).rank ≤ d ∨
    (tensorFlattenUV p q r ((B + z0.1) + L v)).rank ≤ d
  have hbad (z : H) (hz : B + z.1 ∉ coordinateStripHighFrequencies i j d) :
      bad (e.symm (z + z0)) := by
    dsimp only [bad]
    rw [he]
    by_contra hn
    push Not at hn
    apply hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoset z, hn⟩
  let encode : {z : H // B + z.1 ∉ coordinateStripHighFrequencies i j d} →
      {v : Fin r → F2 // bad v} :=
    fun z => ⟨e.symm (z.1 + z0), hbad z.1 z.2⟩
  have hinj : Function.Injective encode := by
    intro z w h
    apply Subtype.ext
    apply add_right_cancel (b := z0)
    apply e.symm.injective
    exact congrArg Subtype.val h
  have hcard := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_subtype, Fintype.card_subtype] at hcard
  exact hcard.trans (tensor_coordinateGauge_bad_card_le (B + z0.1) i j
    hgood.2.1 hgood.2.2.1 hgood.2.2.2)

/-- Signed masked gauge control for the literal >4 part of an actual coordinate
mixed strip. No exceptional-fiber hypothesis is supplied by the caller. -/
theorem tensorIndicator_coordinateStripHighGauge_mass_le {p q r : ℕ}
    (S : TensorSpace p q r → Bool) (i : Fin p) (j : Fin q) (Delta : ℝ)
    (hDelta : ∀ x, tensorFiberDensity (coordinateTensorGaugeMap i j).range
      (Probability.boolIndicator S) x ≤ Delta) :
    (1 / (Fintype.card (coordinateTensorGaugeMap (r := r) i j).range : ℝ)) *
      (∑ A : TensorSpace p q r, ∑ B : TensorSpace p q r,
        (∑ z : (coordinateTensorGaugeMap (r := r) i j).range,
          (if A + z.1 ∈ coordinateStripHighFrequencies i j 4 then
            tensorFourierCoeff (Probability.boolIndicator S) (A + z.1) else 0) *
          (if B + z.1 ∈ coordinateStripHighFrequencies i j 4 then
            tensorFourierCoeff (Probability.boolIndicator S) (B + z.1) else 0)) ^ 2) ≤
      2 * (Delta + 48 * ∑ D : TensorSpace p q r,
        if D ∈ coordinateStripHighFrequencies i j 4 then 0 else
          tensorFourierCoeff (Probability.boolIndicator S) D ^ 2) *
        ∑ D ∈ coordinateStripHighFrequencies i j 4,
          tensorFourierCoeff (Probability.boolIndicator S) D ^ 2 := by
  have hholes := coordinateStripHighFrequencies_holes_le (r := r) i j 4
  norm_num only [show 3 * 2 ^ 4 = (48 : ℕ) by decide] at hholes
  exact tensorIndicator_maskedGauge_mass_le_of_bounded_holes S
    (coordinateTensorGaugeMap i j).range (coordinateStripHighFrequencies i j 4)
    48 hholes Delta hDelta

end Grassmann.BilinearForms
