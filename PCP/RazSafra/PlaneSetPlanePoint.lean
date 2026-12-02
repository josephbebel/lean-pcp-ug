import PCP.RazSafra.LowDegreeTest
import Probability.Events.Averaging
import Probability.Events.ProductConditioning

/-!
# The plane-point sampler on geometric planes (Raz–Safra)

The Raz–Safra plane-point test samples a plane and a point on it. For raw charts
`AffPlane × F²` the point marginal is uniform by construction. The proof of Theorem 7 of
Raz–Safra uses the sampler on geometric planes `RS97PlaneSet × F²` (the paper's plane set `S₂`:
nondegenerate planes as point sets, each read in a chosen chart), and this file proves the
corresponding facts for it: uniform point marginals, same-point resampling, the line-conditioned
sampler of Claims 4.7/4.8 and its change of variables, and the decomposition of plane-point
acceptance into supported and bad accepted mass.

## References

* R. Raz and S. Safra, *A sub-constant error-probability low-degree test, and a sub-constant
  error-probability PCP characterization of NP* (RS97).
* I. Dinur, E. Fischer, G. Kindler, R. Raz and S. Safra, *PCP characterizations of NP: towards a
  polynomially-small error-probability*, cited here as Ppcp49 (formalized in `PCP.DFKRS`).
  Lemma 4.6 and Claims 4.7, 4.8 and 4.12 are numbered as in its Section 4.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace RS97PlaneSet

/-- Summing over a geometric plane's chosen chart is the same as summing over
the underlying point set. -/
theorem sum_chart_pointAt_eq_sum_points {d : ℕ} (P : RS97PlaneSet F d)
    (w : (Fin d → F) → ℝ) :
    (∑ st : Fin 2 → F, w ((P.chart : AffPlane F d).pointAt st)) =
      ∑ x ∈ P.1, w x := by
  classical
  let pointAt : (Fin 2 → F) → (Fin d → F) :=
    fun st => (P.chart : AffPlane F d).pointAt st
  have hinj : Function.Injective pointAt :=
    RS97Plane.pointAt_injective P.chart
  have himage :
      (Finset.univ.image pointAt) = (P.chart : AffPlane F d).points := by
    ext x
    simp [pointAt, AffPlane.mem_points, AffPlane.mem]
  calc
    (∑ st : Fin 2 → F, w ((P.chart : AffPlane F d).pointAt st))
        = ∑ st : Fin 2 → F, w (pointAt st) := rfl
    _ = ∑ x ∈ Finset.univ.image pointAt, w x := by
          rw [Finset.sum_image]
          intro st _ su _ h
          exact hinj h
    _ = ∑ x ∈ (P.chart : AffPlane F d).points, w x := by rw [himage]
    _ = ∑ x ∈ P.1, w x := by rw [chart_points P]

/-- The all-dimensional point-fiber double count for geometric planes.
The number of geometric planes through a fixed point, multiplied by the ambient
point count, is the total plane count times `|F|²`. -/
theorem pointFiber_card_mul_ambient_card_eq_plane_card_mul_card_sq {d : ℕ}
    (x : Fin d → F) :
    ((Finset.univ : Finset (RS97PlaneSet F d)).filter (fun P => x ∈ P.1)).card *
        Fintype.card (Fin d → F) =
      Fintype.card (RS97PlaneSet F d) * Fintype.card F ^ 2 := by
  classical
  let c :=
    ((Finset.univ : Finset (RS97PlaneSet F d)).filter (fun P => x ∈ P.1)).card
  have hfiber :
      ∀ y : Fin d → F,
        ((Finset.univ : Finset (RS97PlaneSet F d)).filter (fun P => y ∈ P.1)).card =
          c := by
    intro y
    simpa [c] using pointFiber_card_eq (F := F) y x
  have hsum := sum_pointMultiplicities_eq (F := F)
    (Y := (Finset.univ : Finset (RS97PlaneSet F d)))
  have hsum_const :
      (∑ y : Fin d → F,
          ((Finset.univ : Finset (RS97PlaneSet F d)).filter (fun P => y ∈ P.1)).card) =
        ∑ _y : Fin d → F, c := by
    apply Finset.sum_congr rfl
    intro y _hy
    exact hfiber y
  rw [hsum_const] at hsum
  have hmain :
      Fintype.card (Fin d → F) * c =
        Fintype.card (RS97PlaneSet F d) * Fintype.card F ^ 2 := by
    simpa [c, Finset.sum_const, nsmul_eq_mul] using hsum
  rw [Nat.mul_comm]
  exact hmain

/--
The geometric plane-point sampler has uniform point marginal in every ambient
dimension where geometric planes are nonempty. Sampling a geometric plane
and then a uniform coordinate in its chosen chart queries a uniform ambient
point.
-/
theorem planePointSample_pointAt_eventProb_eq {d : ℕ}
    [Nonempty (RS97PlaneSet F d)] (Q : (Fin d → F) → Prop) :
    eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
      Q ((sample.1.chart : AffPlane F d).pointAt sample.2)) =
      eventProb Q := by
  classical
  let q := Fintype.card F
  let N := Fintype.card (RS97PlaneSet F d)
  let M := Fintype.card (Fin d → F)
  let c :=
    ((Finset.univ : Finset (RS97PlaneSet F d)).filter
      (fun P => (0 : Fin d → F) ∈ P.1)).card
  let ind : (Fin d → F) → ℝ := fun x => if Q x then (1 : ℝ) else 0
  have hfiber :
      ∀ x : Fin d → F,
        ((Finset.univ : Finset (RS97PlaneSet F d)).filter
          (fun P => x ∈ P.1)).card = c := by
    intro x
    simpa [c] using pointFiber_card_eq (F := F) x (0 : Fin d → F)
  have hcount_nat :
      c * M = N * q ^ 2 := by
    simpa [c, M, N, q] using
      pointFiber_card_mul_ambient_card_eq_plane_card_mul_card_sq
        (F := F) (d := d) (0 : Fin d → F)
  have hfiber_sum :
      ∀ x : Fin d → F,
        (∑ P : RS97PlaneSet F d, if x ∈ P.1 then (1 : ℝ) else 0) = (c : ℝ) := by
    intro x
    have hcard :
        ((Finset.univ : Finset (RS97PlaneSet F d)).filter
          (fun P => x ∈ P.1)).card = c := hfiber x
    rw [← hcard, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro P _hP
    by_cases hPmem : x ∈ P.1 <;> simp [hPmem]
  have hincidence :
      (∑ P : RS97PlaneSet F d, ∑ x ∈ P.1, ind x) =
        ∑ x : Fin d → F, ind x * (c : ℝ) := by
    calc
      (∑ P : RS97PlaneSet F d, ∑ x ∈ P.1, ind x)
          = ∑ P : RS97PlaneSet F d,
              ∑ x : Fin d → F, if x ∈ P.1 then ind x else 0 := by
            apply Finset.sum_congr rfl
            intro P _hP
            have hfilter :
                (Finset.univ.filter (fun x : Fin d → F => x ∈ P.1)) = P.1 := by
              ext x
              simp
            rw [← hfilter, Finset.sum_filter, hfilter]
      _ = ∑ x : Fin d → F,
            ∑ P : RS97PlaneSet F d, if x ∈ P.1 then ind x else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ x : Fin d → F, ind x * (c : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hx : Q x
            · calc
                (∑ P : RS97PlaneSet F d, if x ∈ P.1 then ind x else 0)
                    = ∑ P : RS97PlaneSet F d, if x ∈ P.1 then (1 : ℝ) else 0 := by
                      simp [ind, hx]
                _ = (c : ℝ) := hfiber_sum x
                _ = ind x * (c : ℝ) := by simp [ind, hx]
            · calc
                (∑ P : RS97PlaneSet F d, if x ∈ P.1 then ind x else 0)
                    = 0 := by simp [ind, hx]
                _ = ind x * (c : ℝ) := by simp [ind, hx]
  have hsample_sum :
      (∑ sample : RS97PlaneSet F d × (Fin 2 → F),
          if Q ((sample.1.chart : AffPlane F d).pointAt sample.2) then (1 : ℝ) else 0) =
        ∑ x : Fin d → F, ind x * (c : ℝ) := by
    calc
      (∑ sample : RS97PlaneSet F d × (Fin 2 → F),
          if Q ((sample.1.chart : AffPlane F d).pointAt sample.2) then (1 : ℝ) else 0)
          = ∑ P : RS97PlaneSet F d, ∑ st : Fin 2 → F,
              ind ((P.chart : AffPlane F d).pointAt st) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ P : RS97PlaneSet F d, ∑ x ∈ P.1, ind x := by
            apply Finset.sum_congr rfl
            intro P _hP
            exact sum_chart_pointAt_eq_sum_points P ind
      _ = ∑ x : Fin d → F, ind x * (c : ℝ) := hincidence
  unfold eventProb Probability.avg
  rw [hsample_sum, Fintype.card_prod]
  have hcoord : (Fintype.card (Fin 2 → F) : ℝ) = (q : ℝ) ^ 2 := by
    simp [q]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < q)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance : 0 < N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < M)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  let S : ℝ := ∑ x : Fin d → F, ind x
  have hsum_mul :
      (∑ x : Fin d → F, ind x * (c : ℝ)) = S * (c : ℝ) := by
    simp [S, Finset.sum_mul]
  rw [hsum_mul]
  rw [Nat.cast_mul]
  rw [hcoord]
  change S * (c : ℝ) / ((N : ℝ) * (q : ℝ) ^ 2) = S / (M : ℝ)
  have hcount :
      (c : ℝ) * (M : ℝ) = (N : ℝ) * (q : ℝ) ^ 2 := by
    exact_mod_cast hcount_nat
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    have hright_pos : (0 : ℝ) < (N : ℝ) * (q : ℝ) ^ 2 := by
      positivity
    nlinarith
  have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
  calc
    S * (c : ℝ) / ((N : ℝ) * (q : ℝ) ^ 2)
        = S * (c : ℝ) / ((c : ℝ) * (M : ℝ)) := by rw [hcount]
    _ = S / (M : ℝ) := by
          field_simp [hc_ne, hM_ne]

/-- The point-fiber ratio for geometric planes in `F³`, in cardinality form. -/
theorem pointFiber_ratio_dim3_eq_inv_card (x : Fin 3 → F) :
    ((((Finset.univ : Finset (RS97PlaneSet F 3)).filter
        (fun P => x ∈ P.1)).card : ℝ) /
      (Fintype.card (RS97PlaneSet F 3) : ℝ)) =
        1 / (Fintype.card F : ℝ) := by
  classical
  let fiber :=
    (Finset.univ : Finset (RS97PlaneSet F 3)).filter (fun P => x ∈ P.1)
  have hmem :=
    eventProb_mem_dim3_eq_inv_card (F := F) x
  have hfilter :
      eventProb (fun P : RS97PlaneSet F 3 => P ∈ fiber) =
        eventProb (fun P : RS97PlaneSet F 3 => x ∈ P.1) := by
    congr 1
    funext P
    apply propext
    simp [fiber]
  have hcard := Probability.eventProb_mem_finset (Ω := RS97PlaneSet F 3) fiber
  rw [hfilter, hmem] at hcard
  simpa [fiber] using hcard.symm

/--
The geometric plane-point sampler in `F³` has uniform point marginal: sampling a
geometric plane and then uniform coordinates in its chosen chart queries a
uniform ambient point.
-/
theorem planePointSample_pointAt_eventProb_eq_dim3
    (Q : (Fin 3 → F) → Prop) :
    eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
      Q ((sample.1.chart : AffPlane F 3).pointAt sample.2)) =
      eventProb Q := by
  classical
  let q := Fintype.card F
  let N := Fintype.card (RS97PlaneSet F 3)
  let c :=
    ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
      (fun P => (0 : Fin 3 → F) ∈ P.1)).card
  let ind : (Fin 3 → F) → ℝ := fun x => if Q x then (1 : ℝ) else 0
  have hfiber :
      ∀ x : Fin 3 → F,
        ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
          (fun P => x ∈ P.1)).card = c := by
    intro x
    simpa [c] using pointFiber_card_eq (F := F) x (0 : Fin 3 → F)
  have hratio : (c : ℝ) / (N : ℝ) = 1 / (q : ℝ) := by
    simpa [c, N, q] using
      pointFiber_ratio_dim3_eq_inv_card (F := F) (0 : Fin 3 → F)
  have hfiber_sum :
      ∀ x : Fin 3 → F,
        (∑ P : RS97PlaneSet F 3, if x ∈ P.1 then (1 : ℝ) else 0) = (c : ℝ) := by
    intro x
    have hcard :
        ((Finset.univ : Finset (RS97PlaneSet F 3)).filter
          (fun P => x ∈ P.1)).card = c := hfiber x
    rw [← hcard, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro P _hP
    by_cases hPmem : x ∈ P.1 <;> simp [hPmem]
  have hincidence :
      (∑ P : RS97PlaneSet F 3, ∑ x ∈ P.1, ind x) =
        ∑ x : Fin 3 → F, ind x * (c : ℝ) := by
    calc
      (∑ P : RS97PlaneSet F 3, ∑ x ∈ P.1, ind x)
          = ∑ P : RS97PlaneSet F 3,
              ∑ x : Fin 3 → F, if x ∈ P.1 then ind x else 0 := by
            apply Finset.sum_congr rfl
            intro P _hP
            have hfilter :
                (Finset.univ.filter (fun x : Fin 3 → F => x ∈ P.1)) = P.1 := by
              ext x
              simp
            rw [← hfilter, Finset.sum_filter, hfilter]
      _ = ∑ x : Fin 3 → F,
            ∑ P : RS97PlaneSet F 3, if x ∈ P.1 then ind x else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ x : Fin 3 → F, ind x * (c : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _hx
            by_cases hx : Q x
            · calc
                (∑ P : RS97PlaneSet F 3, if x ∈ P.1 then ind x else 0)
                    = ∑ P : RS97PlaneSet F 3, if x ∈ P.1 then (1 : ℝ) else 0 := by
                      simp [ind, hx]
                _ = (c : ℝ) := hfiber_sum x
                _ = ind x * (c : ℝ) := by simp [ind, hx]
            · calc
                (∑ P : RS97PlaneSet F 3, if x ∈ P.1 then ind x else 0)
                    = 0 := by simp [ind, hx]
                _ = ind x * (c : ℝ) := by simp [ind, hx]
  have hsample_sum :
      (∑ sample : RS97PlaneSet F 3 × (Fin 2 → F),
          if Q ((sample.1.chart : AffPlane F 3).pointAt sample.2) then (1 : ℝ) else 0) =
        ∑ x : Fin 3 → F, ind x * (c : ℝ) := by
    calc
      (∑ sample : RS97PlaneSet F 3 × (Fin 2 → F),
          if Q ((sample.1.chart : AffPlane F 3).pointAt sample.2) then (1 : ℝ) else 0)
          = ∑ P : RS97PlaneSet F 3, ∑ st : Fin 2 → F,
              ind ((P.chart : AffPlane F 3).pointAt st) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ P : RS97PlaneSet F 3, ∑ x ∈ P.1, ind x := by
            apply Finset.sum_congr rfl
            intro P _hP
            exact sum_chart_pointAt_eq_sum_points P ind
      _ = ∑ x : Fin 3 → F, ind x * (c : ℝ) := hincidence
  unfold eventProb Probability.avg
  rw [hsample_sum, Fintype.card_prod]
  have hcoord : (Fintype.card (Fin 2 → F) : ℝ) = (q : ℝ) ^ 2 := by
    simp [q]
  have hambient : (Fintype.card (Fin 3 → F) : ℝ) = (q : ℝ) ^ 3 := by
    simp [q]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < q)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance : 0 < N)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  let S : ℝ := ∑ x : Fin 3 → F, ind x
  have hsum_mul :
      (∑ x : Fin 3 → F, ind x * (c : ℝ)) = S * (c : ℝ) := by
    simp [S, Finset.sum_mul]
  rw [hsum_mul]
  rw [Nat.cast_mul]
  change S * (c : ℝ) / ((N : ℝ) * (Fintype.card (Fin 2 → F) : ℝ)) =
    S / (Fintype.card (Fin 3 → F) : ℝ)
  rw [hcoord, hambient]
  calc
    S * (c : ℝ) / ((N : ℝ) * (q : ℝ) ^ 2)
        = S * ((c : ℝ) / (N : ℝ)) / (q : ℝ) ^ 2 := by
          field_simp [hN_ne, hq_ne]
    _ = S * (1 / (q : ℝ)) / (q : ℝ) ^ 2 := by rw [hratio]
    _ = S / (q : ℝ) ^ 3 := by
          field_simp [hq_ne]

end RS97PlaneSet

omit [Fintype F] [DecidableEq F] in
/-- Translate an affine-line chart by an ambient vector. -/
def AffLine.translate {d : ℕ} (ℓ : AffLine F d) (v : Fin d → F) : AffLine F d where
  base := ℓ.base + v
  dir := ℓ.dir

omit [Fintype F] [DecidableEq F] in
/-- Translating the base point preserves line nondegeneracy. -/
theorem AffLine.translate_nondegenerate {d : ℕ} (ℓ : AffLine F d) (v : Fin d → F)
    (hℓ : ℓ.Nondegenerate) :
    (ℓ.translate v).Nondegenerate := by
  simpa [AffLine.translate, AffLine.Nondegenerate] using hℓ

omit [Fintype F] [DecidableEq F] in
/-- Translation commutes with affine-line parametrisation. -/
theorem AffLine.pointAt_translate {d : ℕ} (ℓ : AffLine F d) (v : Fin d → F)
    (t : F) :
    (ℓ.translate v).pointAt t = ℓ.pointAt t + v := by
  ext i
  simp [AffLine.translate, AffLine.pointAt, Pi.add_apply]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Membership in a translated affine-line chart. -/
theorem AffLine.mem_translate_add_iff {d : ℕ} (ℓ : AffLine F d)
    (v x : Fin d → F) :
    (ℓ.translate v).mem (x + v) ↔ ℓ.mem x := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i
    have hi := congrFun ht i
    simp [AffLine.translate, AffLine.pointAt, Pi.add_apply] at hi ⊢
    linear_combination hi
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i
    have hi := congrFun ht i
    simp [AffLine.translate, AffLine.pointAt, Pi.add_apply] at hi ⊢
    linear_combination hi

/-- Membership in the finite point set of an affine-line chart. -/
theorem AffLine.mem_points {d : ℕ} (ℓ : AffLine F d) (x : Fin d → F) :
    x ∈ ℓ.points ↔ ℓ.mem x := by
  unfold AffLine.points AffLine.mem
  simp

omit [Fintype F] [DecidableEq F] in
/-- Membership in an affine line is equivalent to the base-point offset lying
in the one-dimensional span of the line direction. -/
theorem AffLine.mem_iff_sub_base_mem_span_singleton {d : ℕ} (ℓ : AffLine F d)
    (x : Fin d → F) :
    ℓ.mem x ↔ x - ℓ.base ∈ F ∙ ℓ.dir := by
  constructor
  · rintro ⟨t, ht⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨t, ?_⟩
    ext i
    have hi := congrFun ht i
    simp [AffLine.pointAt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    rw [← hi]
    ring
  · intro hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i
    have hi := congrFun ht i
    simp [AffLine.pointAt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    rw [hi]
    ring

omit [Fintype F] [DecidableEq F] in
/-- If the base of `ℓ` lies on `m` and the two direction spans agree, every
point of `ℓ` lies on `m`. -/
theorem AffLine.mem_of_mem_of_span_eq {d : ℕ} {ℓ m : AffLine F d}
    (hbase : m.mem ℓ.base) (hspan : F ∙ ℓ.dir = F ∙ m.dir)
    {x : Fin d → F} (hx : ℓ.mem x) :
    m.mem x := by
  rw [AffLine.mem_iff_sub_base_mem_span_singleton]
  have hxSubL : x - ℓ.base ∈ F ∙ ℓ.dir :=
    (AffLine.mem_iff_sub_base_mem_span_singleton ℓ x).1 hx
  have hxSubM : x - ℓ.base ∈ F ∙ m.dir := by
    rw [← hspan]
    exact hxSubL
  have hbaseSub : ℓ.base - m.base ∈ F ∙ m.dir :=
    (AffLine.mem_iff_sub_base_mem_span_singleton m ℓ.base).1 hbase
  have hsum : x - m.base = (x - ℓ.base) + (ℓ.base - m.base) := by
    ext i
    simp [Pi.sub_apply, Pi.add_apply]
  rw [hsum]
  exact (F ∙ m.dir).add_mem hxSubM hbaseSub

/-- Point-set inclusion for affine line charts with compatible base point and
direction span. -/
theorem AffLine.points_subset_of_base_mem_of_span_eq {d : ℕ} {ℓ m : AffLine F d}
    (hbase : m.mem ℓ.base) (hspan : F ∙ ℓ.dir = F ∙ m.dir) :
    ℓ.points ⊆ m.points := by
  intro x hx
  rw [AffLine.mem_points] at hx ⊢
  exact AffLine.mem_of_mem_of_span_eq hbase hspan hx

/-- Two affine-line charts have the same finite point set if one base point
lies on the other line and their direction spans agree. -/
theorem AffLine.points_eq_of_base_mem_of_span_eq {d : ℕ} {ℓ m : AffLine F d}
    (hbase : m.mem ℓ.base) (hspan : F ∙ ℓ.dir = F ∙ m.dir) :
    ℓ.points = m.points := by
  apply Finset.Subset.antisymm
  · exact AffLine.points_subset_of_base_mem_of_span_eq hbase hspan
  · have hbaseSubM : ℓ.base - m.base ∈ F ∙ m.dir :=
      (AffLine.mem_iff_sub_base_mem_span_singleton m ℓ.base).1 hbase
    have hbaseSubL : ℓ.base - m.base ∈ F ∙ ℓ.dir := by
      rw [hspan]
      exact hbaseSubM
    have hmBase : ℓ.mem m.base := by
      rw [AffLine.mem_iff_sub_base_mem_span_singleton]
      have hneg : m.base - ℓ.base = -(ℓ.base - m.base) := by
        ext i
        simp [Pi.sub_apply]
      rw [hneg]
      exact (F ∙ ℓ.dir).neg_mem hbaseSubL
    exact AffLine.points_subset_of_base_mem_of_span_eq hmBase hspan.symm

omit [Fintype F] [DecidableEq F] in
/-- Apply an invertible linear change of ambient coordinates to an affine-line chart. -/
def AffLine.mapLinearEquiv {d : ℕ} (ℓ : AffLine F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) : AffLine F d where
  base := φ ℓ.base
  dir := φ ℓ.dir

omit [Fintype F] [DecidableEq F] in
/-- Linear coordinate changes preserve line nondegeneracy. -/
theorem AffLine.mapLinearEquiv_nondegenerate {d : ℕ} (ℓ : AffLine F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (hℓ : ℓ.Nondegenerate) :
    (ℓ.mapLinearEquiv φ).Nondegenerate := by
  classical
  have hdir_ne : ℓ.dir ≠ 0 := by
    intro hzero
    rcases hℓ with ⟨i, hi⟩
    exact hi (congrFun hzero i)
  have hmap_ne : φ ℓ.dir ≠ 0 := by
    intro hzero
    exact hdir_ne (φ.injective (by simpa using hzero))
  by_contra hnone
  apply hmap_ne
  ext i
  by_contra hi
  exact hnone ⟨i, hi⟩

omit [Fintype F] [DecidableEq F] in
/-- Linear coordinate changes commute with affine-line parametrisation. -/
theorem AffLine.pointAt_mapLinearEquiv {d : ℕ} (ℓ : AffLine F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (t : F) :
    (ℓ.mapLinearEquiv φ).pointAt t = φ (ℓ.pointAt t) := by
  have hpoint : ℓ.pointAt t = ℓ.base + t • ℓ.dir := by
    ext i
    simp [AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpoint]
  ext i
  simp [AffLine.mapLinearEquiv, AffLine.pointAt, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]

omit [Fintype F] [DecidableEq F] in
/-- Membership after an invertible linear change of ambient coordinates. -/
theorem AffLine.mem_mapLinearEquiv_iff {d : ℕ} (ℓ : AffLine F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (x : Fin d → F) :
    (ℓ.mapLinearEquiv φ).mem (φ x) ↔ ℓ.mem x := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply φ.injective
    rw [← AffLine.pointAt_mapLinearEquiv, ht]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ht]
    exact AffLine.pointAt_mapLinearEquiv ℓ φ t

namespace RS97Line

/-- The standard coordinate line `span(e₀)` in any positive ambient dimension. -/
def coordinateLineSucc (n : ℕ) : RS97Line F (n + 1) :=
  ⟨{ base := fun _ => 0
     dir := fun i => if i = 0 then 1 else 0 }, by
    exact ⟨0, by simp⟩⟩

omit [Fintype F] [DecidableEq F] in
/-- Translate a nondegenerate line chart by an ambient vector. -/
def translate {d : ℕ} (ℓ : RS97Line F d) (v : Fin d → F) : RS97Line F d :=
  ⟨(ℓ : AffLine F d).translate v,
    AffLine.translate_nondegenerate (ℓ : AffLine F d) v ℓ.property⟩

omit [Fintype F] [DecidableEq F] in
/-- Apply an invertible linear change of ambient coordinates to a nondegenerate line chart. -/
def mapLinearEquiv {d : ℕ} (ℓ : RS97Line F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) : RS97Line F d :=
  ⟨(ℓ : AffLine F d).mapLinearEquiv φ,
    AffLine.mapLinearEquiv_nondegenerate (ℓ : AffLine F d) φ ℓ.property⟩

end RS97Line

namespace RS97LineSet

/-- The standard coordinate line as a geometric line set. -/
def coordinateLineSucc (n : ℕ) : RS97LineSet F (n + 1) :=
  ⟨((RS97Line.coordinateLineSucc (F := F) n : RS97Line F (n + 1)) :
      AffLine F (n + 1)).points,
    ⟨RS97Line.coordinateLineSucc (F := F) n, rfl⟩⟩

/-- There is at least one geometric line in every positive dimension. -/
theorem nonempty_succ (n : ℕ) : Nonempty (RS97LineSet F (n + 1)) :=
  ⟨coordinateLineSucc (F := F) n⟩

/-- Translate a geometric line by an ambient vector. -/
noncomputable def translate {d : ℕ} (L : RS97LineSet F d) (v : Fin d → F) :
    RS97LineSet F d :=
  ⟨(RS97Line.translate L.chart v : AffLine F d).points,
    ⟨RS97Line.translate L.chart v, rfl⟩⟩

/-- Membership in a translated geometric line. -/
theorem mem_translate_add_iff {d : ℕ} (L : RS97LineSet F d) (v x : Fin d → F) :
    x + v ∈ (translate L v).1 ↔ x ∈ L.1 := by
  change x + v ∈ ((L.chart : AffLine F d).translate v).points ↔ x ∈ L.1
  rw [← L.chart_points, AffLine.mem_points, AffLine.mem_points]
  exact AffLine.mem_translate_add_iff (L.chart : AffLine F d) v x

/-- Translating by `v` and then by `-v` recovers the same geometric line. -/
theorem translate_neg_translate {d : ℕ} (L : RS97LineSet F d) (v : Fin d → F) :
    translate (translate L v) (-v) = L := by
  apply Subtype.ext
  ext x
  have hcancel : x + v + (-v) = x := by
    ext i
    simp [Pi.add_apply]
  calc
    x ∈ (translate (translate L v) (-v)).1
        ↔ x + v ∈ (translate L v).1 := by
          have hstep := mem_translate_add_iff (translate L v) (-v) (x + v)
          rw [hcancel] at hstep
          exact hstep
    _ ↔ x ∈ L.1 := mem_translate_add_iff L v x

/-- Translations act as permutations of the geometric-line space. -/
noncomputable def translateEquiv {d : ℕ} (v : Fin d → F) :
    RS97LineSet F d ≃ RS97LineSet F d where
  toFun L := translate L v
  invFun L := translate L (-v)
  left_inv L := translate_neg_translate L v
  right_inv L := by
    simpa using translate_neg_translate L (-v)

/-- Apply an invertible linear coordinate change to a geometric line. -/
noncomputable def mapLinearEquiv {d : ℕ} (L : RS97LineSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) : RS97LineSet F d :=
  ⟨(RS97Line.mapLinearEquiv L.chart φ : AffLine F d).points,
    ⟨RS97Line.mapLinearEquiv L.chart φ, rfl⟩⟩

/-- Membership in a linearly transformed geometric line. -/
theorem mem_mapLinearEquiv_iff {d : ℕ} (L : RS97LineSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (x : Fin d → F) :
    φ x ∈ (mapLinearEquiv L φ).1 ↔ x ∈ L.1 := by
  change φ x ∈ ((L.chart : AffLine F d).mapLinearEquiv φ).points ↔ x ∈ L.1
  rw [← L.chart_points, AffLine.mem_points, AffLine.mem_points]
  exact AffLine.mem_mapLinearEquiv_iff (L.chart : AffLine F d) φ x

/-- Linear coordinate changes act as permutations of geometric lines. -/
noncomputable def mapLinearEquivEquiv {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    RS97LineSet F d ≃ RS97LineSet F d where
  toFun L := mapLinearEquiv L φ
  invFun L := mapLinearEquiv L φ.symm
  left_inv L := by
    apply Subtype.ext
    ext x
    calc
      x ∈ (mapLinearEquiv (mapLinearEquiv L φ) φ.symm).1
          ↔ φ x ∈ (mapLinearEquiv L φ).1 := by
            simpa using mem_mapLinearEquiv_iff (mapLinearEquiv L φ) φ.symm (φ x)
      _ ↔ x ∈ L.1 := mem_mapLinearEquiv_iff L φ x
  right_inv L := by
    apply Subtype.ext
    ext x
    calc
      x ∈ (mapLinearEquiv (mapLinearEquiv L φ.symm) φ).1
          ↔ φ.symm x ∈ (mapLinearEquiv L φ.symm).1 := by
            simpa using mem_mapLinearEquiv_iff (mapLinearEquiv L φ.symm) φ (φ.symm x)
      _ ↔ x ∈ L.1 := by
            simpa using mem_mapLinearEquiv_iff L φ.symm x

/-- Any two geometric lines are related by an invertible linear
coordinate change and a translation. -/
theorem exists_translate_mapLinearEquiv_eq {d : ℕ} (L M : RS97LineSet F d) :
    ∃ φ : (Fin d → F) ≃ₗ[F] (Fin d → F), ∃ v : Fin d → F,
      translate (mapLinearEquiv L φ) v = M := by
  classical
  let ℓ : AffLine F d := L.chart
  let m : AffLine F d := M.chart
  have hℓ_ne : ℓ.dir ≠ 0 :=
    AffLine.dir_ne_zero_of_nondegenerate (F := F) (ℓ := ℓ) (L.chart : RS97Line F d).property
  have hm_ne : m.dir ≠ 0 :=
    AffLine.dir_ne_zero_of_nondegenerate (F := F) (ℓ := m) (M.chart : RS97Line F d).property
  let Wℓ : Submodule F (Fin d → F) := F ∙ ℓ.dir
  let Wm : Submodule F (Fin d → F) := F ∙ m.dir
  have hWℓ : Module.finrank F Wℓ = 1 := by
    change Module.finrank F (F ∙ ℓ.dir) = 1
    rw [finrank_span_singleton]
    simp [hℓ_ne]
  have hWm : Module.finrank F Wm = 1 := by
    change Module.finrank F (F ∙ m.dir) = 1
    rw [finrank_span_singleton]
    simp [hm_ne]
  obtain ⟨φ, hφ⟩ :=
    exists_linearEquiv_map_eq_of_finrank_eq (K := F) Wℓ Wm (hWℓ.trans hWm.symm)
  let v : Fin d → F := m.base - φ ℓ.base
  refine ⟨φ, v, ?_⟩
  apply Subtype.ext
  ext x
  let lineφ : AffLine F d := (ℓ.mapLinearEquiv φ).translate v
  have hcancel : x - v + v = x := by
    ext i
    simp [Pi.sub_apply]
  have hlineSet :
      x ∈ (translate (mapLinearEquiv L φ) v).1 ↔ lineφ.mem x := by
    have htrans := mem_translate_add_iff (mapLinearEquiv L φ) v (x - v)
    rw [hcancel] at htrans
    have hmap :
        x - v ∈ (mapLinearEquiv L φ).1 ↔ (ℓ.mapLinearEquiv φ).mem (x - v) := by
      change x - v ∈ (ℓ.mapLinearEquiv φ).points ↔ (ℓ.mapLinearEquiv φ).mem (x - v)
      exact AffLine.mem_points (ℓ.mapLinearEquiv φ) (x - v)
    have hline := AffLine.mem_translate_add_iff (ℓ.mapLinearEquiv φ) v (x - v)
    rw [hcancel] at hline
    exact htrans.trans (hmap.trans hline.symm)
  have hbase : m.mem lineφ.base := by
    refine ⟨0, ?_⟩
    ext i
    simp [lineφ, v, AffLine.translate, AffLine.mapLinearEquiv, AffLine.pointAt]
  have hspan_map :
      Submodule.map (φ : (Fin d → F) →ₗ[F] (Fin d → F)) (F ∙ ℓ.dir) =
        F ∙ φ ℓ.dir := by
    rw [Submodule.map_span]
    congr 1
    ext y
    simp
  have hspan : F ∙ lineφ.dir = F ∙ m.dir := by
    change F ∙ φ ℓ.dir = F ∙ m.dir
    exact hspan_map ▸ hφ
  have hpoints : lineφ.points = m.points :=
    AffLine.points_eq_of_base_mem_of_span_eq hbase hspan
  calc
    x ∈ (translate (mapLinearEquiv L φ) v).1
        ↔ lineφ.mem x := hlineSet
    _ ↔ x ∈ lineφ.points := (AffLine.mem_points lineφ x).symm
    _ ↔ x ∈ m.points := by rw [hpoints]
    _ ↔ x ∈ M.1 := by rw [RS97LineSet.chart_points M]

end RS97LineSet

/-- Point-agreement probability pulled back along the geometric `RS97PlaneSet × F²`
plane-point sampler. -/
theorem rs97PlaneSetPlanePointAgreementSampleProb_eq_pointAgreementFraction_dim3
    {r : ℕ} (Tpoint : (Fin 3 → F) → F) (g : RS97Encoding F 3 r) :
    eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
      Tpoint ((sample.1.chart : AffPlane F 3).pointAt sample.2) =
        MvPolynomial.eval ((sample.1.chart : AffPlane F 3).pointAt sample.2)
          (g : MvPolynomial (Fin 3) F)) =
      pointAgreementFraction Tpoint g := by
  unfold pointAgreementFraction
  exact RS97PlaneSet.planePointSample_pointAt_eventProb_eq_dim3
    (fun x : Fin 3 → F =>
      Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin 3) F))

/-- The plane marginal of the geometric plane-point sampler is uniform. -/
theorem rs97PlaneSetPlanePointSupportSampleProb_eq_encodingSupportFraction {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (g : RS97Encoding F d r) :
    eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
      sample.1.restrictsTo Tplane g) =
      rs97PlaneSetEncodingSupportFraction Tplane g := by
  unfold rs97PlaneSetEncodingSupportFraction
  let : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
  exact eventProb_prod_fst
    (α := RS97PlaneSet F d) (β := Fin 2 → F)
    (fun P : RS97PlaneSet F d => P.restrictsTo Tplane g)

theorem rs97PlaneSetPlanePointAccepts_iff_pointAgreement_of_restrictsTo {d r : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {sample : RS97PlaneSet F d × (Fin 2 → F)} {g : RS97Encoding F d r}
    (hg : sample.1.restrictsTo Tplane g) :
    rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ↔
      Tpoint ((sample.1.chart : AffPlane F d).pointAt sample.2) =
        MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
          (g : MvPolynomial (Fin d) F) := by
  unfold rs97PlaneSetPlanePointAccepts RS97PlaneSet.restrictsTo restrictsToPlane at *
  have hrestr := hg sample.2
  constructor
  · intro hacc
    exact hacc.symm.trans hrestr.symm
  · intro hpoint
    exact hrestr.symm.trans hpoint.symm

/-- Point-agreement probability pulled back along the geometric `RS97PlaneSet × F²`
plane-point sampler in arbitrary nonempty ambient dimension. -/
theorem rs97PlaneSetPlanePointAgreementSampleProb_eq_pointAgreementFraction
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F) (g : RS97Encoding F d r) :
    eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
      Tpoint ((sample.1.chart : AffPlane F d).pointAt sample.2) =
        MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
          (g : MvPolynomial (Fin d) F)) =
      pointAgreementFraction Tpoint g := by
  unfold pointAgreementFraction
  exact RS97PlaneSet.planePointSample_pointAt_eventProb_eq
    (fun x : Fin d → F =>
      Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F))

/-- If the sampled geometric plane is explained by `g`, accepting at the sampled
plane point is bounded by point agreement with `g`. -/
theorem rs97PlaneSetPlanePointAccepts_and_restrictsTo_prob_le_pointAgreementFraction
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (g : RS97Encoding F d r) :
    eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
      rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
        sample.1.restrictsTo Tplane g) ≤
      pointAgreementFraction Tpoint g := by
  calc
    eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
        rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
          sample.1.restrictsTo Tplane g)
        ≤ eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
            Tpoint ((sample.1.chart : AffPlane F d).pointAt sample.2) =
              MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
                (g : MvPolynomial (Fin d) F)) := by
          refine Probability.eventProb_mono ?_
          intro sample hs
          exact (rs97PlaneSetPlanePointAccepts_iff_pointAgreement_of_restrictsTo
            hs.2).mp hs.1
    _ = pointAgreementFraction Tpoint g :=
      rs97PlaneSetPlanePointAgreementSampleProb_eq_pointAgreementFraction Tpoint g

/--
Overlap bound for the plane-point sampler on geometric planes, in every dimension: for a global
encoding `g`, the acceptance probability plus the fraction of planes explained by `g`, minus
one, is at most the point-table agreement of `Tpoint` with `g`.
-/
theorem rs97PlaneSetPlanePointAcceptProb_add_encodingSupportFraction_sub_one_le_pointAgreementFraction
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (g : RS97Encoding F d r) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane +
        rs97PlaneSetEncodingSupportFraction Tplane g - 1 ≤
      pointAgreementFraction Tpoint g := by
  let : Nonempty (RS97PlaneSet F d × (Fin 2 → F)) := inferInstance
  have hinter := eventProb_and_ge_add_sub_one
    (Ω := RS97PlaneSet F d × (Fin 2 → F))
    (A := rs97PlaneSetPlanePointAccepts Tpoint Tplane)
    (B := fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
      sample.1.restrictsTo Tplane g)
  calc
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane +
          rs97PlaneSetEncodingSupportFraction Tplane g - 1
        = eventProb (rs97PlaneSetPlanePointAccepts Tpoint Tplane) +
            eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
              sample.1.restrictsTo Tplane g) - 1 := by
          unfold rs97PlaneSetPlanePointAcceptProb
          rw [rs97PlaneSetPlanePointSupportSampleProb_eq_encodingSupportFraction Tplane g]
    _ ≤ eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
          rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
            sample.1.restrictsTo Tplane g) := hinter
    _ ≤ pointAgreementFraction Tpoint g :=
      rs97PlaneSetPlanePointAccepts_and_restrictsTo_prob_le_pointAgreementFraction
        Tpoint Tplane g

theorem rs97PlaneSetPlanePointAccepts_and_restrictsTo_prob_le_pointAgreementFraction_dim3
    {r : ℕ} (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (g : RS97Encoding F 3 r) :
    eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
      rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
        sample.1.restrictsTo Tplane g) ≤
      pointAgreementFraction Tpoint g := by
  calc
    eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
        rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
          sample.1.restrictsTo Tplane g)
        ≤ eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
            Tpoint ((sample.1.chart : AffPlane F 3).pointAt sample.2) =
              MvPolynomial.eval ((sample.1.chart : AffPlane F 3).pointAt sample.2)
                (g : MvPolynomial (Fin 3) F)) := by
          refine Probability.eventProb_mono ?_
          intro sample hs
          exact (rs97PlaneSetPlanePointAccepts_iff_pointAgreement_of_restrictsTo
            hs.2).mp hs.1
    _ = pointAgreementFraction Tpoint g :=
      rs97PlaneSetPlanePointAgreementSampleProb_eq_pointAgreementFraction_dim3 Tpoint g

/--
The overlap bound in `F³`, used in the reconstruction step of Theorem 7: the acceptance
probability plus the fraction of geometric planes explained by `g`, minus one, is at most the
point-table agreement of `Tpoint` with `g`.
-/
theorem rs97PlaneSetPlanePointAcceptProb_add_encodingSupportFraction_sub_one_le_pointAgreementFraction_dim3
    {r : ℕ} (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (g : RS97Encoding F 3 r) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane +
        rs97PlaneSetEncodingSupportFraction Tplane g - 1 ≤
      pointAgreementFraction Tpoint g := by
  let : Nonempty (RS97PlaneSet F 3 × (Fin 2 → F)) :=
    ⟨(RS97PlaneSet.coordinatePlane3 F, fun _ => 0)⟩
  have hinter := eventProb_and_ge_add_sub_one
    (Ω := RS97PlaneSet F 3 × (Fin 2 → F))
    (A := rs97PlaneSetPlanePointAccepts Tpoint Tplane)
    (B := fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
      sample.1.restrictsTo Tplane g)
  calc
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane +
          rs97PlaneSetEncodingSupportFraction Tplane g - 1
        = eventProb (rs97PlaneSetPlanePointAccepts Tpoint Tplane) +
            eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
              sample.1.restrictsTo Tplane g) - 1 := by
          unfold rs97PlaneSetPlanePointAcceptProb
          rw [rs97PlaneSetPlanePointSupportSampleProb_eq_encodingSupportFraction Tplane g]
    _ ≤ eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
          rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
            sample.1.restrictsTo Tplane g) := hinter
    _ ≤ pointAgreementFraction Tpoint g :=
      rs97PlaneSetPlanePointAccepts_and_restrictsTo_prob_le_pointAgreementFraction_dim3
        Tpoint Tplane g

omit [DecidableEq F] in
/--
The raw affine-plane sampler differs from the geometric-plane sampler first by
the possibility of degenerate charts.  Raw plane-point acceptance is bounded by
acceptance on independent raw charts plus the degenerate-chart mass, which is
`≤ 1 / |F|` in dimension three.
-/
theorem planePointAcceptProb_le_indepPlanePointAcceptProb_add_inv_card_dim3
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) :
    planePointAcceptProb Tpoint Tplane ≤
      eventProb (fun sample : AffPlane F 3 × (Fin 2 → F) =>
        sample.1.Indep ∧ planePointAccepts Tpoint Tplane sample) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
  have hcover :
      ∀ sample : AffPlane F 3 × (Fin 2 → F),
        planePointAccepts Tpoint Tplane sample →
          (sample.1.Indep ∧ planePointAccepts Tpoint Tplane sample) ∨
            ¬ sample.1.Indep := by
    intro sample hsample
    by_cases hP : sample.1.Indep
    · exact Or.inl ⟨hP, hsample⟩
    · exact Or.inr hP
  have hdeg :
      eventProb (fun sample : AffPlane F 3 × (Fin 2 → F) => ¬ sample.1.Indep) ≤
        1 / (Fintype.card F : ℝ) := by
    rw [eventProb_prod_fst (α := AffPlane F 3) (β := Fin 2 → F)
      (fun p : AffPlane F 3 => ¬ p.Indep)]
    exact eventProb_affPlane_not_indep_le_inv_card (F := F)
  calc
    planePointAcceptProb Tpoint Tplane
        = eventProb (planePointAccepts Tpoint Tplane) := rfl
    _ ≤ eventProb (fun sample : AffPlane F 3 × (Fin 2 → F) =>
            (sample.1.Indep ∧ planePointAccepts Tpoint Tplane sample) ∨
              ¬ sample.1.Indep) := Probability.eventProb_mono hcover
    _ ≤ eventProb (fun sample : AffPlane F 3 × (Fin 2 → F) =>
            sample.1.Indep ∧ planePointAccepts Tpoint Tplane sample) +
          eventProb (fun sample : AffPlane F 3 × (Fin 2 → F) => ¬ sample.1.Indep) :=
        Probability.eventProb_or_le _ _
    _ ≤ eventProb (fun sample : AffPlane F 3 × (Fin 2 → F) =>
            sample.1.Indep ∧ planePointAccepts Tpoint Tplane sample) +
          1 / (Fintype.card F : ℝ) := add_le_add le_rfl hdeg

omit [DecidableEq F] in
/--
Lower-bound form of `planePointAcceptProb_le_indepPlanePointAcceptProb_add_inv_card_dim3`.
If the raw plane-point sampler accepts with probability at least `gamma`, then
the independent raw sub-sampler carries at least `gamma - 1 / |F|` acceptance
mass.  This is the loss term needed before quotienting independent charts to
the geometric `RS97PlaneSet` sampler.
-/
theorem sub_inv_card_le_indepPlanePointAcceptProb_of_le_planePointAcceptProb_dim3
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : AffPlane F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (haccept : gamma ≤ planePointAcceptProb Tpoint Tplane) :
    gamma - 1 / (Fintype.card F : ℝ) ≤
      eventProb (fun sample : AffPlane F 3 × (Fin 2 → F) =>
        sample.1.Indep ∧ planePointAccepts Tpoint Tplane sample) := by
  have hsplit :=
    planePointAcceptProb_le_indepPlanePointAcceptProb_add_inv_card_dim3
      Tpoint Tplane
  nlinarith

/-! ## Same-point resampling on geometric planes -/

namespace RS97PlaneSet

/-- Geometric planes containing a fixed ambient point. -/
abbrev Through {d : ℕ} (x : Fin d → F) :=
  {P : RS97PlaneSet F d // x ∈ P.1}

/-- The coordinate plane contains the origin. -/
theorem coordinatePlane3_zero_mem :
    (0 : Fin 3 → F) ∈ (coordinatePlane3 F).1 := by
  change (0 : Fin 3 → F) ∈
    (RS97Plane.coordinatePlane3 F : AffPlane F 3).points
  rw [AffPlane.mem_points]
  refine ⟨fun _ => 0, ?_⟩
  ext i
  simp [AffPlane.pointAt, RS97Plane.coordinatePlane3]

/-- Every ambient point is contained in at least one geometric plane, as
soon as the ambient dimension has at least one geometric plane. -/
theorem through_nonempty {d : ℕ} [Nonempty (RS97PlaneSet F d)]
    (x : Fin d → F) : Nonempty (Through (F := F) x) := by
  classical
  let P0 : RS97PlaneSet F d :=
    Classical.choice (inferInstance : Nonempty (RS97PlaneSet F d))
  let z : Fin d → F := (P0.chart : AffPlane F d).pointAt 0
  have hz : z ∈ P0.1 := by
    rw [← chart_points P0, AffPlane.mem_points]
    exact ⟨0, rfl⟩
  refine ⟨⟨translate P0 (x - z), ?_⟩⟩
  have hmem := (mem_translate_add_iff P0 (x - z) z).mpr hz
  have hzadd : z + (x - z) = x := by
    ext i
    simp [Pi.sub_apply]
  rwa [hzadd] at hmem

/-- Chosen chart coordinate of a point known to lie on a geometric plane. -/
noncomputable def coordOfPoint {d : ℕ} (P : RS97PlaneSet F d) (x : Fin d → F)
    (hx : x ∈ P.1) : Fin 2 → F :=
  Classical.choose (by
    have hx' : x ∈ (P.chart : AffPlane F d).points := by
      rwa [chart_points P]
    rw [AffPlane.mem_points] at hx'
    exact hx')

/-- The chosen coordinate evaluates back to the point. -/
theorem coordOfPoint_spec {d : ℕ} (P : RS97PlaneSet F d) (x : Fin d → F)
    (hx : x ∈ P.1) :
    (P.chart : AffPlane F d).pointAt (coordOfPoint P x hx) = x :=
  Classical.choose_spec (by
    have hx' : x ∈ (P.chart : AffPlane F d).points := by
      rwa [chart_points P]
    rw [AffPlane.mem_points] at hx'
    exact hx')

/--
Incidence reindexing for the geometric plane-point sampler: a sampled plane and
chart coordinate is equivalently a queried point together with a sampled plane
containing it.
-/
noncomputable def planePointIncidenceEquiv {d : ℕ} :
    RS97PlaneSet F d × (Fin 2 → F) ≃ Σ x : Fin d → F, Through (F := F) x where
  toFun sample :=
    ⟨(sample.1.chart : AffPlane F d).pointAt sample.2,
      ⟨sample.1, by
        rw [← chart_points sample.1, AffPlane.mem_points]
        exact ⟨sample.2, rfl⟩⟩⟩
  invFun sample :=
    (sample.2.1, coordOfPoint sample.2.1 sample.1 sample.2.2)
  left_inv := by
    intro sample
    rcases sample with ⟨P, st⟩
    apply Prod.ext
    · rfl
    · exact (RS97Plane.pointAt_injective P.chart)
        (coordOfPoint_spec P ((P.chart : AffPlane F d).pointAt st)
          (by
            rw [← chart_points P, AffPlane.mem_points]
            exact ⟨st, rfl⟩))
  right_inv := by
    intro sample
    rcases sample with ⟨x, P, hx⟩
    apply Sigma.ext (coordOfPoint_spec P x hx)
    rw [Subtype.heq_iff_coe_eq (by
      intro Q
      change (P.chart : AffPlane F d).pointAt (coordOfPoint P x hx) ∈ Q.1 ↔
        x ∈ Q.1
      rw [coordOfPoint_spec P x hx])]

theorem through_card_eq {d : ℕ} (x y : Fin d → F) :
    Fintype.card (Through (F := F) x) = Fintype.card (Through (F := F) y) := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact pointFiber_card_eq (F := F) x y

theorem through_card_pos {d : ℕ} [Nonempty (RS97PlaneSet F d)] (x : Fin d → F) :
    0 < Fintype.card (Through (F := F) x) :=
  Fintype.card_pos_iff.mpr (through_nonempty (F := F) x)

/-- The affine ambient image of a geometric plane set. -/
noncomputable def affineImage {d : ℕ}
    (S : RS97PlaneSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    RS97PlaneSet F d :=
  translate (mapLinearEquiv S φ) v

/-- An ambient point on a geometric plane maps to a point on the affine image
plane. -/
theorem affineImage_point_mem {d : ℕ}
    (S : RS97PlaneSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v x : Fin d → F)
    (hx : x ∈ S.1) :
    φ x + v ∈ (affineImage S φ v).1 := by
  have hmap : φ x ∈ (mapLinearEquiv S φ).1 :=
    (mem_mapLinearEquiv_iff S φ x).2 hx
  exact (mem_translate_add_iff (mapLinearEquiv S φ) v (φ x)).2 hmap

/-- The direction of a geometric plane after an affine ambient image is the
linear image of its original direction; the translation part does not affect
the direction. -/
theorem affineImage_chart_dirSpan {d : ℕ}
    (S : RS97PlaneSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    ((affineImage S φ v).chart : AffPlane F d).dirSpan =
      Submodule.map (φ : (Fin d → F) →ₗ[F] (Fin d → F))
        (S.chart : AffPlane F d).dirSpan := by
  have htranslate :
      ((affineImage S φ v).chart : AffPlane F d).dirSpan =
        ((mapLinearEquiv S φ).chart : AffPlane F d).dirSpan := by
    unfold affineImage
    rw [chart_dirSpan_eq_of_points
      (P := translate (mapLinearEquiv S φ) v)
      (p := RS97Plane.translate (mapLinearEquiv S φ).chart v) rfl]
    simp [RS97Plane.translate, AffPlane.dirSpan, AffPlane.translate]
  rw [htranslate, chart_dirSpan_mapLinearEquiv]

/-- The chosen chart coordinate is independent of definitional choices of the
same geometric plane and ambient point. -/
theorem coordOfPoint_congr_point {d : ℕ} {P Q : RS97PlaneSet F d}
    {x y : Fin d → F} (hPQ : P = Q) (hxy : x = y)
    (hx : x ∈ P.1) (hy : y ∈ Q.1) :
    coordOfPoint P x hx = coordOfPoint Q y hy := by
  subst Q
  subst y
  apply RS97Plane.pointAt_injective P.chart
  simp [coordOfPoint_spec P x hx]

/-- The affine ambient image of a geometric plane-point sample, with the
transformed point read in the image plane's chosen chart. -/
noncomputable def planePointAffineImage {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F)
    (sample : RS97PlaneSet F d × (Fin 2 → F)) :
    RS97PlaneSet F d × (Fin 2 → F) :=
  let x : Fin d → F := (sample.1.chart : AffPlane F d).pointAt sample.2
  let hx : x ∈ sample.1.1 := by
    rw [← chart_points sample.1, AffPlane.mem_points]
    exact ⟨sample.2, rfl⟩
  let S' : RS97PlaneSet F d := affineImage sample.1 φ v
  (S', coordOfPoint S' (φ x + v) (affineImage_point_mem sample.1 φ v x hx))

/-- The affine image plane-point sample decodes to the affine image of the
source queried point. -/
theorem planePointAffineImage_pointAt {d : ℕ}
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F)
    (sample : RS97PlaneSet F d × (Fin 2 → F)) :
    ((planePointAffineImage φ v sample).1.chart : AffPlane F d).pointAt
        (planePointAffineImage φ v sample).2 =
      φ ((sample.1.chart : AffPlane F d).pointAt sample.2) + v := by
  simp [planePointAffineImage, coordOfPoint_spec]

/-- Affine ambient automorphisms act transitively on geometric plane-point
samples. -/
theorem exists_planePointAffineImage_eq {d : ℕ}
    (source target : RS97PlaneSet F d × (Fin 2 → F)) :
    ∃ φ : (Fin d → F) ≃ₗ[F] (Fin d → F), ∃ v : Fin d → F,
      planePointAffineImage φ v source = target := by
  classical
  rcases source with ⟨S, st⟩
  rcases target with ⟨T, uv⟩
  let x : Fin d → F := (S.chart : AffPlane F d).pointAt st
  let y : Fin d → F := (T.chart : AffPlane F d).pointAt uv
  have hx : x ∈ S.1 := by
    rw [← chart_points S, AffPlane.mem_points]
    exact ⟨st, rfl⟩
  have hy : y ∈ T.1 := by
    rw [← chart_points T, AffPlane.mem_points]
    exact ⟨uv, rfl⟩
  have hfin :
      Module.finrank F (S.chart : AffPlane F d).dirSpan =
        Module.finrank F (T.chart : AffPlane F d).dirSpan := by
    rw [RS97Plane.dirSpan_finrank S.chart, RS97Plane.dirSpan_finrank T.chart]
  rcases exists_linearEquiv_map_eq_of_finrank_eq
      ((S.chart : AffPlane F d).dirSpan)
      ((T.chart : AffPlane F d).dirSpan) hfin with
    ⟨φ, hφ⟩
  let v : Fin d → F := y - φ x
  have hxy : φ x + v = y := by
    ext i
    simp [v, Pi.add_apply, Pi.sub_apply]
  let Simg : RS97PlaneSet F d := affineImage S φ v
  have hximg : φ x + v ∈ Simg.1 :=
    affineImage_point_mem S φ v x hx
  have hyimg : y ∈ Simg.1 := by
    rwa [hxy] at hximg
  have hSimg_mem : (Simg.chart : AffPlane F d).mem y := by
    rw [← AffPlane.mem_points, chart_points Simg]
    exact hyimg
  have hT_mem : (T.chart : AffPlane F d).mem y :=
    ⟨uv, rfl⟩
  have hspan :
      (Simg.chart : AffPlane F d).dirSpan =
        (T.chart : AffPlane F d).dirSpan := by
    rw [affineImage_chart_dirSpan S φ v, hφ]
  have hSimg : Simg = T :=
    ext_of_chart_points_eq
      (AffPlane.points_eq_of_dirSpan_eq_of_shared_point
        hSimg_mem hT_mem hspan)
  have hcoordT :
      coordOfPoint T y hy = uv := by
    apply RS97Plane.pointAt_injective T.chart
    rw [coordOfPoint_spec T y hy]
  have hcoord :
      coordOfPoint Simg (φ x + v) hximg = uv := by
    exact (coordOfPoint_congr_point hSimg hxy hximg hy).trans hcoordT
  refine ⟨φ, v, ?_⟩
  apply Prod.ext
  · change Simg = T
    exact hSimg
  · change coordOfPoint Simg (φ x + v) hximg = uv
    exact hcoord

/-- A geometric plane contains a geometric line if every point of
the line belongs to the plane. -/
def ContainsLine {d : ℕ} (P : RS97PlaneSet F d) (L : RS97LineSet F d) : Prop :=
  ∀ x ∈ L.1, x ∈ P.1

/-- Translating both a plane and a line preserves the incidence relation. -/
theorem containsLine_translate_iff {d : ℕ} (P : RS97PlaneSet F d)
    (L : RS97LineSet F d) (v : Fin d → F) :
    ContainsLine (translate P v) (RS97LineSet.translate L v) ↔ ContainsLine P L := by
  constructor
  · intro h x hx
    have hxv : x + v ∈ (RS97LineSet.translate L v).1 :=
      (RS97LineSet.mem_translate_add_iff L v x).2 hx
    have hpv : x + v ∈ (translate P v).1 := h (x + v) hxv
    exact (mem_translate_add_iff P v x).1 hpv
  · intro h y hy
    let x : Fin d → F := y - v
    have hcancel : x + v = y := by
      ext i
      simp [x, Pi.sub_apply]
    have hxL : x ∈ L.1 := by
      have hiff := RS97LineSet.mem_translate_add_iff L v x
      rw [hcancel] at hiff
      exact hiff.1 hy
    have hxP : x ∈ P.1 := h x hxL
    have hiff := mem_translate_add_iff P v x
    rw [hcancel] at hiff
    exact hiff.2 hxP

/-- Linear coordinate changes preserve the incidence relation between planes and lines. -/
theorem containsLine_mapLinearEquiv_iff {d : ℕ} (P : RS97PlaneSet F d)
    (L : RS97LineSet F d) (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    ContainsLine (mapLinearEquiv P φ) (RS97LineSet.mapLinearEquiv L φ) ↔
      ContainsLine P L := by
  constructor
  · intro h x hx
    have hxφ : φ x ∈ (RS97LineSet.mapLinearEquiv L φ).1 :=
      (RS97LineSet.mem_mapLinearEquiv_iff L φ x).2 hx
    have hpφ : φ x ∈ (mapLinearEquiv P φ).1 := h (φ x) hxφ
    exact (mem_mapLinearEquiv_iff P φ x).1 hpφ
  · intro h y hy
    let x : Fin d → F := φ.symm y
    have hxL : x ∈ L.1 := by
      have hiff := RS97LineSet.mem_mapLinearEquiv_iff L φ x
      exact hiff.1 (by simpa [x] using hy)
    have hxP : x ∈ P.1 := h x hxL
    have hiff := mem_mapLinearEquiv_iff P φ x
    have hyP : φ x ∈ (mapLinearEquiv P φ).1 := hiff.2 hxP
    simpa [x] using hyP

/-- Geometric planes containing a fixed geometric line. -/
abbrev ThroughLine {d : ℕ} (L : RS97LineSet F d) :=
  {P : RS97PlaneSet F d // ContainsLine P L}

noncomputable instance instFintypeThroughLine {d : ℕ} (L : RS97LineSet F d) :
    Fintype (ThroughLine (F := F) L) := by
  classical
  unfold ThroughLine
  infer_instance

/-- Translating the line transports its incident-plane fiber by translating
planes. -/
noncomputable def throughLineTranslateEquiv {d : ℕ} (L : RS97LineSet F d)
    (v : Fin d → F) :
    ThroughLine (F := F) L ≃ ThroughLine (F := F) (RS97LineSet.translate L v) where
  toFun Pth :=
    ⟨translate Pth.1 v, (containsLine_translate_iff Pth.1 L v).2 Pth.2⟩
  invFun Pth :=
    ⟨translate Pth.1 (-v), by
      have htmp :
          ContainsLine (translate (translate Pth.1 (-v)) v)
            (RS97LineSet.translate L v) := by
        have hplane : translate (translate Pth.1 (-v)) v = Pth.1 := by
          simpa using translate_neg_translate Pth.1 (-v)
        simpa [hplane] using Pth.2
      exact (containsLine_translate_iff (translate Pth.1 (-v)) L v).1 htmp⟩
  left_inv Pth := by
    apply Subtype.ext
    exact translate_neg_translate Pth.1 v
  right_inv Pth := by
    apply Subtype.ext
    simpa using translate_neg_translate Pth.1 (-v)

/-- Linear coordinate changes transport the incident-plane fiber of a line. -/
noncomputable def throughLineMapLinearEquiv {d : ℕ} (L : RS97LineSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    ThroughLine (F := F) L ≃
      ThroughLine (F := F) (RS97LineSet.mapLinearEquiv L φ) where
  toFun Pth :=
    ⟨mapLinearEquiv Pth.1 φ, (containsLine_mapLinearEquiv_iff Pth.1 L φ).2 Pth.2⟩
  invFun Pth :=
    ⟨mapLinearEquiv Pth.1 φ.symm, by
      have htmp :
          ContainsLine (mapLinearEquiv (mapLinearEquiv Pth.1 φ.symm) φ)
            (RS97LineSet.mapLinearEquiv L φ) := by
        have hplane :
            mapLinearEquiv (mapLinearEquiv Pth.1 φ.symm) φ = Pth.1 :=
          (mapLinearEquivEquiv (F := F) φ).right_inv Pth.1
        simpa [hplane] using Pth.2
      exact (containsLine_mapLinearEquiv_iff (mapLinearEquiv Pth.1 φ.symm) L φ).1 htmp⟩
  left_inv Pth := by
    apply Subtype.ext
    exact (mapLinearEquivEquiv (F := F) φ).left_inv Pth.1
  right_inv Pth := by
    apply Subtype.ext
    exact (mapLinearEquivEquiv (F := F) φ).right_inv Pth.1

/-- The number of planes through a line is invariant under translation. -/
theorem throughLine_card_translate {d : ℕ} (L : RS97LineSet F d) (v : Fin d → F) :
    Fintype.card (ThroughLine (F := F) (RS97LineSet.translate L v)) =
      Fintype.card (ThroughLine (F := F) L) := by
  exact Fintype.card_congr (throughLineTranslateEquiv (F := F) L v).symm

/-- The number of planes through a line is invariant under linear coordinate
change. -/
theorem throughLine_card_mapLinearEquiv {d : ℕ} (L : RS97LineSet F d)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    Fintype.card (ThroughLine (F := F) (RS97LineSet.mapLinearEquiv L φ)) =
      Fintype.card (ThroughLine (F := F) L) := by
  exact Fintype.card_congr (throughLineMapLinearEquiv (F := F) L φ).symm

/-- The number of geometric planes through a geometric line is
independent of the line. -/
theorem throughLine_card_eq {d : ℕ} (L M : RS97LineSet F d) :
    Fintype.card (ThroughLine (F := F) M) =
      Fintype.card (ThroughLine (F := F) L) := by
  rcases RS97LineSet.exists_translate_mapLinearEquiv_eq (F := F) L M with
    ⟨φ, v, hLM⟩
  calc
    Fintype.card (ThroughLine (F := F) M)
        = Fintype.card
            (ThroughLine (F := F) (RS97LineSet.translate (RS97LineSet.mapLinearEquiv L φ) v)) := by
          rw [hLM]
    _ = Fintype.card (ThroughLine (F := F) (RS97LineSet.mapLinearEquiv L φ)) :=
          throughLine_card_translate (F := F) (RS97LineSet.mapLinearEquiv L φ) v
    _ = Fintype.card (ThroughLine (F := F) L) :=
          throughLine_card_mapLinearEquiv (F := F) L φ

/-- Geometric lines contained in a fixed plane and passing through a
fixed ambient point. This is the line-counting fiber of Ppcp49, Claim 4.8. -/
abbrev LinesThroughPointInPlane {d : ℕ} (P : RS97PlaneSet F d) (x : Fin d → F) :=
  {L : RS97LineSet F d // ContainsLine P L ∧ x ∈ L.1}

noncomputable instance instFintypeLinesThroughPointInPlane {d : ℕ}
    (P : RS97PlaneSet F d) (x : Fin d → F) :
    Fintype (LinesThroughPointInPlane (F := F) P x) := by
  classical
  unfold LinesThroughPointInPlane
  infer_instance

/-- Every point on a geometric plane lies on at least one geometric line
contained in that plane. -/
theorem linesThroughPointInPlane_nonempty {d : ℕ} (P : RS97PlaneSet F d)
    (x : Fin d → F) (hx : x ∈ P.1) :
    Nonempty (LinesThroughPointInPlane (F := F) P x) := by
  classical
  let p : AffPlane F d := P.chart
  let st : Fin 2 → F := coordOfPoint P x hx
  let ℓ : AffLine F d := { base := x, dir := p.dir1 }
  have hxcoord : p.pointAt st = x := by
    simpa [p, st] using coordOfPoint_spec P x hx
  have hdir_ne : p.dir1 ≠ 0 := by
    intro hzero
    have hcomb : ∀ i : Fin d, (1 : F) * p.dir1 i + (0 : F) * p.dir2 i = 0 := by
      intro i
      simp [hzero]
    have hbad := (P.chart.property 1 0 hcomb).1
    exact one_ne_zero hbad
  have hℓ : ℓ.Nondegenerate := by
    by_contra hnon
    rw [AffLine.Nondegenerate] at hnon
    push Not at hnon
    apply hdir_ne
    funext i
    exact hnon i
  let L : RS97LineSet F d := ⟨ℓ.points, ⟨⟨ℓ, hℓ⟩, rfl⟩⟩
  have hcontains : ContainsLine P L := by
    intro y hy
    change y ∈ ℓ.points at hy
    rw [AffLine.mem_points] at hy
    rcases hy with ⟨t, ht⟩
    rw [← chart_points P, AffPlane.mem_points]
    refine ⟨fun j : Fin 2 => if j = 0 then st 0 + t else st 1, ?_⟩
    rw [← ht]
    ext i
    have hxi := congrFun hxcoord i
    simp [ℓ, p, AffLine.pointAt, AffPlane.pointAt] at hxi ⊢
    rw [← hxi]
    ring
  have hxL : x ∈ L.1 := by
    change x ∈ ℓ.points
    rw [AffLine.mem_points]
    exact ⟨0, by
      ext i
      simp [ℓ, AffLine.pointAt]⟩
  exact ⟨⟨L, hcontains, hxL⟩⟩

/-- Translating the ambient space transports lines in a fixed plane through a
fixed point. -/
noncomputable def linesThroughPointInPlaneTranslateEquiv {d : ℕ}
    (P : RS97PlaneSet F d) (x v : Fin d → F) :
    LinesThroughPointInPlane (F := F) P x ≃
      LinesThroughPointInPlane (F := F) (translate P v) (x + v) where
  toFun L :=
    ⟨RS97LineSet.translate L.1 v,
      ⟨(containsLine_translate_iff P L.1 v).2 L.2.1,
        (RS97LineSet.mem_translate_add_iff L.1 v x).2 L.2.2⟩⟩
  invFun L :=
    ⟨RS97LineSet.translate L.1 (-v),
      ⟨by
        have htmp :
            ContainsLine (translate (translate P v) (-v))
              (RS97LineSet.translate L.1 (-v)) := by
          exact (containsLine_translate_iff (translate P v) L.1 (-v)).2 L.2.1
        have hplane : translate (translate P v) (-v) = P :=
          translate_neg_translate P v
        simpa [hplane] using htmp,
        by
          have htmp :
              (x + v) + (-v) ∈ (RS97LineSet.translate L.1 (-v)).1 :=
            (RS97LineSet.mem_translate_add_iff L.1 (-v) (x + v)).2 L.2.2
          have hcancel : (x + v) + (-v) = x := by
            ext i
            simp [Pi.add_apply]
          rwa [hcancel] at htmp⟩⟩
  left_inv L := by
    apply Subtype.ext
    exact RS97LineSet.translate_neg_translate L.1 v
  right_inv L := by
    apply Subtype.ext
    simpa using RS97LineSet.translate_neg_translate L.1 (-v)

/-- Linear coordinate changes transport lines in a fixed plane through a fixed
point. -/
noncomputable def linesThroughPointInPlaneMapLinearEquiv {d : ℕ}
    (P : RS97PlaneSet F d) (x : Fin d → F)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    LinesThroughPointInPlane (F := F) P x ≃
      LinesThroughPointInPlane (F := F) (mapLinearEquiv P φ) (φ x) where
  toFun L :=
    ⟨RS97LineSet.mapLinearEquiv L.1 φ,
      ⟨(containsLine_mapLinearEquiv_iff P L.1 φ).2 L.2.1,
        (RS97LineSet.mem_mapLinearEquiv_iff L.1 φ x).2 L.2.2⟩⟩
  invFun L :=
    ⟨RS97LineSet.mapLinearEquiv L.1 φ.symm,
      ⟨by
        have htmp :
            ContainsLine (mapLinearEquiv (mapLinearEquiv P φ) φ.symm)
              (RS97LineSet.mapLinearEquiv L.1 φ.symm) := by
          exact (containsLine_mapLinearEquiv_iff
            (mapLinearEquiv P φ) L.1 φ.symm).2 L.2.1
        have hplane :
            mapLinearEquiv (mapLinearEquiv P φ) φ.symm = P :=
          (mapLinearEquivEquiv (F := F) φ).left_inv P
        simpa [hplane] using htmp,
        by
          have htmp :
              φ.symm (φ x) ∈ (RS97LineSet.mapLinearEquiv L.1 φ.symm).1 :=
            (RS97LineSet.mem_mapLinearEquiv_iff L.1 φ.symm (φ x)).2 L.2.2
          simp at htmp
          exact htmp⟩⟩
  left_inv L := by
    apply Subtype.ext
    exact (RS97LineSet.mapLinearEquivEquiv (F := F) φ).left_inv L.1
  right_inv L := by
    apply Subtype.ext
    exact (RS97LineSet.mapLinearEquivEquiv (F := F) φ).right_inv L.1

/-- The line-counting fiber is invariant under affine ambient images. -/
theorem linesThroughPointInPlane_card_affineImage {d : ℕ}
    (P : RS97PlaneSet F d) (x : Fin d → F)
    (φ : (Fin d → F) ≃ₗ[F] (Fin d → F)) (v : Fin d → F) :
    Fintype.card
        (LinesThroughPointInPlane (F := F) (affineImage P φ v) (φ x + v)) =
      Fintype.card (LinesThroughPointInPlane (F := F) P x) := by
  calc
    Fintype.card
        (LinesThroughPointInPlane (F := F) (affineImage P φ v) (φ x + v))
        = Fintype.card
            (LinesThroughPointInPlane (F := F) (mapLinearEquiv P φ) (φ x)) := by
          exact Fintype.card_congr
            (linesThroughPointInPlaneTranslateEquiv
              (F := F) (mapLinearEquiv P φ) (φ x) v).symm
    _ = Fintype.card (LinesThroughPointInPlane (F := F) P x) := by
          exact Fintype.card_congr
            (linesThroughPointInPlaneMapLinearEquiv (F := F) P x φ).symm

/-- The number of geometric lines in a target plane through the target point is
independent of the geometric plane-point sample. -/
theorem linesThroughPointInPlane_card_eq_of_planePointSamples {d : ℕ}
    (source target : RS97PlaneSet F d × (Fin 2 → F)) :
    Fintype.card
        (LinesThroughPointInPlane (F := F) target.1
          ((target.1.chart : AffPlane F d).pointAt target.2)) =
      Fintype.card
        (LinesThroughPointInPlane (F := F) source.1
          ((source.1.chart : AffPlane F d).pointAt source.2)) := by
  classical
  rcases exists_planePointAffineImage_eq (F := F) source target with
    ⟨φ, v, hφv⟩
  let img : RS97PlaneSet F d × (Fin 2 → F) := planePointAffineImage φ v source
  have htarget_point :
      ((target.1.chart : AffPlane F d).pointAt target.2) =
        φ ((source.1.chart : AffPlane F d).pointAt source.2) + v := by
    have hcongr :=
      congrArg (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
        ((sample.1.chart : AffPlane F d).pointAt sample.2)) hφv
    have himg := planePointAffineImage_pointAt (F := F) φ v source
    exact hcongr.symm.trans himg
  have htarget_plane : target.1 = affineImage source.1 φ v := by
    have hfst := congrArg Prod.fst hφv
    exact hfst.symm
  rw [htarget_plane] at htarget_point ⊢
  rw [htarget_point]
  exact linesThroughPointInPlane_card_affineImage (F := F) source.1
    ((source.1.chart : AffPlane F d).pointAt source.2) φ v

/-- If a plane contains a line, every point of the chosen line chart lies on
the plane. -/
theorem linePoint_mem_of_containsLine {d : ℕ} {P : RS97PlaneSet F d}
    {L : RS97LineSet F d} (hPL : ContainsLine P L) (t : F) :
    (L.chart : AffLine F d).pointAt t ∈ P.1 := by
  apply hPL
  rw [← RS97LineSet.chart_points L]
  unfold AffLine.points
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩

/-- If a geometric plane contains a geometric line, then the line
direction belongs to the plane's direction span. -/
theorem line_dir_mem_dirSpan_of_containsLine {d : ℕ} {P : RS97PlaneSet F d}
    {L : RS97LineSet F d} (hPL : ContainsLine P L) :
    (L.chart : AffLine F d).dir ∈ (P.chart : AffPlane F d).dirSpan := by
  let ℓ : AffLine F d := L.chart
  let p : AffPlane F d := P.chart
  have h0p : p.mem (ℓ.pointAt 0) := by
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    simpa [p, ℓ] using linePoint_mem_of_containsLine (F := F) hPL 0
  have h1p : p.mem (ℓ.pointAt 1) := by
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    simpa [p, ℓ] using linePoint_mem_of_containsLine (F := F) hPL 1
  have hsub : ℓ.pointAt 1 - ℓ.pointAt 0 ∈ p.dirSpan :=
    p.sub_mem_dirSpan_of_mem h0p h1p
  have hdir : ℓ.pointAt 1 - ℓ.pointAt 0 = ℓ.dir := by
    ext i
    simp [ℓ, AffLine.pointAt, Pi.sub_apply]
  simpa [p, ℓ] using hdir ▸ hsub

omit [Fintype F] [DecidableEq F] in
/-- A point on an affine line has offset from the line base in the span of the
line direction. -/
theorem sub_base_mem_span_singleton_of_line_mem {d : ℕ} {ℓ : AffLine F d}
    {x : Fin d → F} (hx : ℓ.mem x) :
    x - ℓ.base ∈ F ∙ ℓ.dir := by
  rcases hx with ⟨t, ht⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨t, ?_⟩
  ext i
  have hi := congrFun ht i
  simp [AffLine.pointAt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
  rw [← hi]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Conversely, an offset in the span of the line direction gives a point on
the affine line. -/
theorem line_mem_of_sub_base_mem_span_singleton {d : ℕ} {ℓ : AffLine F d}
    {x : Fin d → F} (hx : x - ℓ.base ∈ F ∙ ℓ.dir) :
    ℓ.mem x := by
  rw [Submodule.mem_span_singleton] at hx
  rcases hx with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  ext i
  have hi := congrFun ht i
  simp [AffLine.pointAt, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
  rw [hi]
  ring

/--
If a plane contains a nondegenerate line and an additional point not on that
line, then its direction span is generated by the line direction and the
additional point's offset from the line base.
-/
theorem span_line_dir_sub_base_eq_dirSpan_of_containsLine_of_point_not_mem
    {d : ℕ} {P : RS97PlaneSet F d} {L : RS97LineSet F d} {x : Fin d → F}
    (hPL : ContainsLine P L) (hxP : (P.chart : AffPlane F d).mem x)
    (hxnot : ¬ (L.chart : AffLine F d).mem x) :
    Submodule.span F
        ({(L.chart : AffLine F d).dir,
          x - (L.chart : AffLine F d).base} : Set (Fin d → F)) =
      (P.chart : AffPlane F d).dirSpan := by
  classical
  let ℓ : AffLine F d := L.chart
  let p : AffPlane F d := P.chart
  let W : Submodule F (Fin d → F) :=
    Submodule.span F ({ℓ.dir, x - ℓ.base} : Set (Fin d → F))
  have hbaseP : p.mem ℓ.base := by
    have h0 := linePoint_mem_of_containsLine (F := F) hPL 0
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    convert h0 using 1
    ext i
    simp [ℓ, AffLine.pointAt]
  have hdir_mem : ℓ.dir ∈ p.dirSpan := by
    simpa [p, ℓ] using line_dir_mem_dirSpan_of_containsLine (F := F) hPL
  have hxsub : x - ℓ.base ∈ p.dirSpan :=
    p.sub_mem_dirSpan_of_mem hbaseP hxP
  have hW_le : W ≤ p.dirSpan := by
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hdir_mem
    · exact hxsub
  let b : Fin 2 → (Fin d → F) := fun j => ![ℓ.dir, x - ℓ.base] j
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum j
    have hcomb : ∀ i : Fin d, g 0 * ℓ.dir i + g 1 * (x i - ℓ.base i) = 0 := by
      intro i
      have hi := congrFun hsum i
      simp [b, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
      exact hi
    have h1 : g 1 = 0 := by
      by_contra hg1
      have hxspan : x - ℓ.base ∈ F ∙ ℓ.dir := by
        rw [Submodule.mem_span_singleton]
        refine ⟨-(g 0) / g 1, ?_⟩
        ext i
        have hi := hcomb i
        have hi_eq : g 1 * (x i - ℓ.base i) = -(g 0 * ℓ.dir i) := by
          linear_combination hi
        have hi_solve : x i - ℓ.base i = -(g 0) / g 1 * ℓ.dir i := by
          calc
            x i - ℓ.base i = (g 1)⁻¹ * (g 1 * (x i - ℓ.base i)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hg1, one_mul]
            _ = (g 1)⁻¹ * (-(g 0 * ℓ.dir i)) := by rw [hi_eq]
            _ = -(g 0) / g 1 * ℓ.dir i := by
              rw [div_eq_mul_inv]
              ring
        simp [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [hi_solve]
      exact hxnot (line_mem_of_sub_base_mem_span_singleton (F := F) hxspan)
    have h0 : g 0 = 0 := by
      by_contra hg0
      have hdir_zero : ℓ.dir = 0 := by
        ext i
        have hi := hcomb i
        simp [h1] at hi
        rcases hi with h0' | hdir
        · exact False.elim (hg0 h0')
        · exact hdir
      rcases L.chart.property with ⟨i, hi⟩
      exact hi (congrFun hdir_zero i)
    fin_cases j
    · exact h0
    · exact h1
  have hrange :
      Set.range b = ({ℓ.dir, x - ℓ.base} : Set (Fin d → F)) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · simp [b]
      · simp [b]
    · intro hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact ⟨0, by simp [b]⟩
      · exact ⟨1, by simp [b]⟩
  have hfinW : Module.finrank F W = 2 := by
    have hfin := finrank_span_eq_card (R := F) (b := b) hli
    have hspan_eq : Submodule.span F (Set.range b) = W := by
      simp [W, hrange]
    rw [← hspan_eq]
    simpa [b] using hfin
  have hpfin : Module.finrank F p.dirSpan = 2 :=
    p.dirSpan_finrank_eq_of_indep P.chart.property
  have hW_eq : W = p.dirSpan :=
    Submodule.eq_of_le_of_finrank_eq hW_le (by rw [hfinW, hpfin])
  simpa [W, p, ℓ] using hW_eq

/--
Two distinct geometric planes containing the same geometric line
intersect exactly in that selected line.  This is the all-dimensional affine
span fact used by the line-conditioned Claim 4.7/4.8 sampler.
-/
theorem lineIntersection_of_containsLine_of_ne {d : ℕ} {P Q : RS97PlaneSet F d}
    {L : RS97LineSet F d} (hPL : ContainsLine P L) (hQL : ContainsLine Q L)
    (hne : P ≠ Q) :
    (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d)
      (L.chart : AffLine F d) := by
  classical
  let ℓ : AffLine F d := L.chart
  let p : AffPlane F d := P.chart
  let q : AffPlane F d := Q.chart
  have hbaseP : p.mem ℓ.base := by
    have h0 := linePoint_mem_of_containsLine (F := F) hPL 0
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    convert h0 using 1
    ext i
    simp [ℓ, AffLine.pointAt]
  have hbaseQ : q.mem ℓ.base := by
    have h0 := linePoint_mem_of_containsLine (F := F) hQL 0
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    convert h0 using 1
    ext i
    simp [ℓ, AffLine.pointAt]
  refine ⟨L.chart.property, ?_⟩
  intro x
  constructor
  · intro hxL
    have hxLset : x ∈ L.1 := by
      rw [← RS97LineSet.chart_points L]
      unfold AffLine.points
      rcases hxL with ⟨t, ht⟩
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
    constructor
    · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact hPL x hxLset
    · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact hQL x hxLset
  · intro hxcommon
    by_contra hxnot
    have hspanP :
        Submodule.span F ({ℓ.dir, x - ℓ.base} : Set (Fin d → F)) = p.dirSpan := by
      exact span_line_dir_sub_base_eq_dirSpan_of_containsLine_of_point_not_mem
        (F := F) (P := P) (L := L) hPL (by simpa [p] using hxcommon.1)
        (by simpa [ℓ] using hxnot)
    have hspanQ :
        Submodule.span F ({ℓ.dir, x - ℓ.base} : Set (Fin d → F)) = q.dirSpan := by
      exact span_line_dir_sub_base_eq_dirSpan_of_containsLine_of_point_not_mem
        (F := F) (P := Q) (L := L) hQL (by simpa [q] using hxcommon.2)
        (by simpa [ℓ] using hxnot)
    have hspan : p.dirSpan = q.dirSpan := hspanP.symm.trans hspanQ
    have hpoints : p.points = q.points :=
      AffPlane.points_eq_of_dirSpan_eq_of_shared_point hbaseP hbaseQ hspan
    apply hne
    apply Subtype.ext
    rw [← RS97PlaneSet.chart_points P, ← RS97PlaneSet.chart_points Q]
    simpa [p, q] using hpoints

/--
Two distinct geometric planes in `F³` containing the same geometric line
intersect exactly in that selected line.
-/
theorem lineIntersection_of_containsLine_of_ne_dim3 {P Q : RS97PlaneSet F 3}
    {L : RS97LineSet F 3} (hPL : ContainsLine P L) (hQL : ContainsLine Q L)
    (hne : P ≠ Q) :
    (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3)
      (L.chart : AffLine F 3) := by
  classical
  let x0 : Fin 3 → F := (L.chart : AffLine F 3).pointAt 0
  have hx0L : x0 ∈ L.1 := by
    rw [← RS97LineSet.chart_points L]
    unfold AffLine.points
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have hx0Pset : x0 ∈ P.1 := hPL x0 hx0L
  have hx0Qset : x0 ∈ Q.1 := hQL x0 hx0L
  have hx0P : (P.chart : AffPlane F 3).mem x0 := by
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    exact hx0Pset
  have hx0Q : (Q.chart : AffPlane F 3).mem x0 := by
    rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
    exact hx0Qset
  have hspan_ne : (P.chart : AffPlane F 3).dirSpan ≠ (Q.chart : AffPlane F 3).dirSpan := by
    intro hspan
    have hpoints :
        (P.chart : AffPlane F 3).points = (Q.chart : AffPlane F 3).points :=
      AffPlane.points_eq_of_dirSpan_eq_of_shared_point hx0P hx0Q hspan
    apply hne
    apply Subtype.ext
    rw [← RS97PlaneSet.chart_points P, ← RS97PlaneSet.chart_points Q]
    exact hpoints
  rcases exists_lineIntersection_of_indep_of_shared_point_of_dirSpan_ne
      P.chart.property Q.chart.property hx0P hx0Q hspan_ne with ⟨ℓ, hℓ⟩
  have hsubset : (L.chart : AffLine F 3).points ⊆ ℓ.points := by
    intro y hy
    have hyLset : y ∈ L.1 := by
      rw [← RS97LineSet.chart_points L]
      exact hy
    have hyPset : y ∈ P.1 := hPL y hyLset
    have hyQset : y ∈ Q.1 := hQL y hyLset
    have hyP : (P.chart : AffPlane F 3).mem y := by
      rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact hyPset
    have hyQ : (Q.chart : AffPlane F 3).mem y := by
      rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact hyQset
    rcases (hℓ.2 y).mpr ⟨hyP, hyQ⟩ with ⟨t, ht⟩
    unfold AffLine.points
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
  have hcardL : (L.chart : AffLine F 3).points.card = Fintype.card F :=
    (L.chart : AffLine F 3).points_card_eq_of_nondegenerate L.chart.property
  have hcardℓ : ℓ.points.card = Fintype.card F :=
    ℓ.points_card_eq_of_nondegenerate hℓ.1
  have hcard_le : ℓ.points.card ≤ (L.chart : AffLine F 3).points.card := by
    rw [hcardℓ, hcardL]
  have hpoints_eq : (L.chart : AffLine F 3).points = ℓ.points :=
    Finset.eq_of_subset_of_card_le hsubset hcard_le
  refine ⟨L.chart.property, ?_⟩
  intro y
  constructor
  · rintro ⟨t, ht⟩
    have hyLset : y ∈ L.1 := by
      rw [← RS97LineSet.chart_points L]
      unfold AffLine.points
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
    have hyPset : y ∈ P.1 := hPL y hyLset
    have hyQset : y ∈ Q.1 := hQL y hyLset
    constructor
    · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact hyPset
    · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact hyQset
  · intro hycommon
    have hyℓ : ℓ.mem y := (hℓ.2 y).mpr hycommon
    rcases hyℓ with ⟨t, ht⟩
    have hyℓset : y ∈ ℓ.points := by
      unfold AffLine.points
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
    have hyLset : y ∈ (L.chart : AffLine F 3).points := by
      rwa [hpoints_eq]
    unfold AffLine.points at hyLset
    rcases Finset.mem_image.mp hyLset with ⟨u, _hu, hu⟩
    exact ⟨u, hu⟩

/--
If two geometric lines are both certified as the exact line intersection
of the same two geometric planes, then they are the same line.
-/
theorem lineSet_eq_of_lineIntersection_same_planes {d : ℕ} {P Q : RS97PlaneSet F d}
    {L M : RS97LineSet F d}
    (hL : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d)
      (L.chart : AffLine F d))
    (hM : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d)
      (M.chart : AffLine F d)) :
    L = M := by
  classical
  apply Subtype.ext
  rw [← RS97LineSet.chart_points L, ← RS97LineSet.chart_points M]
  ext x
  constructor
  · intro hxL
    have hxLine : (L.chart : AffLine F d).mem x := by
      unfold AffLine.points at hxL
      rcases Finset.mem_image.mp hxL with ⟨t, _ht, ht⟩
      exact ⟨t, ht⟩
    have hxCommon : (P.chart : AffPlane F d).mem x ∧
        (Q.chart : AffPlane F d).mem x :=
      (hL.2 x).mp hxLine
    rcases (hM.2 x).mpr hxCommon with ⟨t, ht⟩
    unfold AffLine.points
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
  · intro hxM
    have hxLine : (M.chart : AffLine F d).mem x := by
      unfold AffLine.points at hxM
      rcases Finset.mem_image.mp hxM with ⟨t, _ht, ht⟩
      exact ⟨t, ht⟩
    have hxCommon : (P.chart : AffPlane F d).mem x ∧
        (Q.chart : AffPlane F d).mem x :=
      (hM.2 x).mp hxLine
    rcases (hL.2 x).mpr hxCommon with ⟨t, ht⟩
    unfold AffLine.points
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩

omit [Fintype F] [DecidableEq F] in
/-- Auxiliary direction for planes through a line whose direction has nonzero
coordinate `0`. -/
def lineThroughPlaneAuxDir0 (a : F) : Fin 3 → F :=
  ![0, 1, a]

omit [Fintype F] [DecidableEq F] in
/-- Coordinate-`0` family of affine planes through the affine line chart `ℓ`. -/
def lineThroughPlaneChart0 (ℓ : AffLine F 3) (a : F) : AffPlane F 3 where
  base := ℓ.base
  dir1 := ℓ.dir
  dir2 := lineThroughPlaneAuxDir0 a

omit [Fintype F] [DecidableEq F] in
theorem lineThroughPlaneChart0_indep {ℓ : AffLine F 3}
    (hdir0 : ℓ.dir 0 ≠ 0) (a : F) :
    (lineThroughPlaneChart0 ℓ a).Indep := by
  intro s t hcomb
  have h0 := hcomb 0
  have h1 := hcomb 1
  simp [lineThroughPlaneChart0, lineThroughPlaneAuxDir0] at h0 h1
  have hs : s = 0 := by
    exact h0.resolve_right hdir0
  have ht : t = 0 := by
    simpa [hs] using h1
  exact ⟨hs, ht⟩

/-- The coordinate-`0` family as geometric planes. -/
def lineThroughPlaneSet0 (ℓ : AffLine F 3) (hdir0 : ℓ.dir 0 ≠ 0) (a : F) :
    RS97PlaneSet F 3 :=
  ⟨(lineThroughPlaneChart0 ℓ a).points,
    ⟨⟨lineThroughPlaneChart0 ℓ a,
        lineThroughPlaneChart0_indep (F := F) hdir0 a⟩, rfl⟩⟩

theorem lineThroughPlaneSet0_containsLine
    (L : RS97LineSet F 3) (hdir0 : (L.chart : AffLine F 3).dir 0 ≠ 0) (a : F) :
    ContainsLine (F := F)
      (lineThroughPlaneSet0 (F := F) (L.chart : AffLine F 3) hdir0 a) L := by
  intro x hx
  have hxChart : x ∈ (L.chart : AffLine F 3).points := by
    rwa [RS97LineSet.chart_points L]
  unfold AffLine.points at hxChart
  rcases Finset.mem_image.mp hxChart with ⟨t, _ht, ht⟩
  rw [← ht]
  change (L.chart : AffLine F 3).pointAt t ∈
    (lineThroughPlaneChart0 (L.chart : AffLine F 3) a).points
  rw [AffPlane.mem_points]
  refine ⟨![t, 0], ?_⟩
  ext i
  fin_cases i <;>
    simp [lineThroughPlaneChart0, lineThroughPlaneAuxDir0, AffPlane.pointAt,
      AffLine.pointAt]

theorem lineThroughPlaneSet0_injective
    (ℓ : AffLine F 3) (hdir0 : ℓ.dir 0 ≠ 0) :
    Function.Injective
      (lineThroughPlaneSet0 (F := F) ℓ hdir0) := by
  intro a b hplanes
  let x : Fin 3 → F := (lineThroughPlaneChart0 ℓ a).pointAt ![0, 1]
  have hxA : x ∈ (lineThroughPlaneSet0 (F := F) ℓ hdir0 a).1 := by
    change x ∈ (lineThroughPlaneChart0 ℓ a).points
    rw [AffPlane.mem_points]
    exact ⟨![0, 1], rfl⟩
  have hxB : x ∈ (lineThroughPlaneSet0 (F := F) ℓ hdir0 b).1 := by
    simpa [hplanes] using hxA
  change x ∈ (lineThroughPlaneChart0 ℓ b).points at hxB
  rw [AffPlane.mem_points] at hxB
  rcases hxB with ⟨st, hst⟩
  have h0raw := congrFun hst 0
  have h1raw := congrFun hst 1
  have h2raw := congrFun hst 2
  have hst0 : st 0 = 0 := by
    have hmul : st 0 * ℓ.dir 0 = 0 := by
      simpa [x, lineThroughPlaneChart0, lineThroughPlaneAuxDir0, AffPlane.pointAt]
        using h0raw.symm
    exact (mul_eq_zero.mp hmul).resolve_right hdir0
  have hst1 : st 1 = 1 := by
    have hone : 1 = st 1 := by
      simpa [x, lineThroughPlaneChart0, lineThroughPlaneAuxDir0, AffPlane.pointAt, hst0]
        using h1raw.symm
    exact hone.symm
  have hab : a = b := by
    simpa [x, lineThroughPlaneChart0, lineThroughPlaneAuxDir0, AffPlane.pointAt, hst0, hst1]
      using h2raw.symm
  exact hab

omit [Fintype F] [DecidableEq F] in
/-- Auxiliary direction for planes through a line whose direction has nonzero
coordinate `1`. -/
def lineThroughPlaneAuxDir1 (a : F) : Fin 3 → F :=
  ![1, 0, a]

omit [Fintype F] [DecidableEq F] in
/-- Coordinate-`1` family of affine planes through the affine line chart `ℓ`. -/
def lineThroughPlaneChart1 (ℓ : AffLine F 3) (a : F) : AffPlane F 3 where
  base := ℓ.base
  dir1 := ℓ.dir
  dir2 := lineThroughPlaneAuxDir1 a

omit [Fintype F] [DecidableEq F] in
theorem lineThroughPlaneChart1_indep {ℓ : AffLine F 3}
    (hdir1 : ℓ.dir 1 ≠ 0) (a : F) :
    (lineThroughPlaneChart1 ℓ a).Indep := by
  intro s t hcomb
  have h0 := hcomb 0
  have h1 := hcomb 1
  simp [lineThroughPlaneChart1, lineThroughPlaneAuxDir1] at h0 h1
  have hs : s = 0 := by
    exact h1.resolve_right hdir1
  have ht : t = 0 := by
    simpa [hs] using h0
  exact ⟨hs, ht⟩

/-- The coordinate-`1` family as geometric planes. -/
def lineThroughPlaneSet1 (ℓ : AffLine F 3) (hdir1 : ℓ.dir 1 ≠ 0) (a : F) :
    RS97PlaneSet F 3 :=
  ⟨(lineThroughPlaneChart1 ℓ a).points,
    ⟨⟨lineThroughPlaneChart1 ℓ a,
        lineThroughPlaneChart1_indep (F := F) hdir1 a⟩, rfl⟩⟩

theorem lineThroughPlaneSet1_containsLine
    (L : RS97LineSet F 3) (hdir1 : (L.chart : AffLine F 3).dir 1 ≠ 0) (a : F) :
    ContainsLine (F := F)
      (lineThroughPlaneSet1 (F := F) (L.chart : AffLine F 3) hdir1 a) L := by
  intro x hx
  have hxChart : x ∈ (L.chart : AffLine F 3).points := by
    rwa [RS97LineSet.chart_points L]
  unfold AffLine.points at hxChart
  rcases Finset.mem_image.mp hxChart with ⟨t, _ht, ht⟩
  rw [← ht]
  change (L.chart : AffLine F 3).pointAt t ∈
    (lineThroughPlaneChart1 (L.chart : AffLine F 3) a).points
  rw [AffPlane.mem_points]
  refine ⟨![t, 0], ?_⟩
  ext i
  fin_cases i <;>
    simp [lineThroughPlaneChart1, lineThroughPlaneAuxDir1, AffPlane.pointAt,
      AffLine.pointAt]

theorem lineThroughPlaneSet1_injective
    (ℓ : AffLine F 3) (hdir1 : ℓ.dir 1 ≠ 0) :
    Function.Injective
      (lineThroughPlaneSet1 (F := F) ℓ hdir1) := by
  intro a b hplanes
  let x : Fin 3 → F := (lineThroughPlaneChart1 ℓ a).pointAt ![0, 1]
  have hxA : x ∈ (lineThroughPlaneSet1 (F := F) ℓ hdir1 a).1 := by
    change x ∈ (lineThroughPlaneChart1 ℓ a).points
    rw [AffPlane.mem_points]
    exact ⟨![0, 1], rfl⟩
  have hxB : x ∈ (lineThroughPlaneSet1 (F := F) ℓ hdir1 b).1 := by
    simpa [hplanes] using hxA
  change x ∈ (lineThroughPlaneChart1 ℓ b).points at hxB
  rw [AffPlane.mem_points] at hxB
  rcases hxB with ⟨st, hst⟩
  have h0raw := congrFun hst 0
  have h1raw := congrFun hst 1
  have h2raw := congrFun hst 2
  have hst0 : st 0 = 0 := by
    have hmul : st 0 * ℓ.dir 1 = 0 := by
      simpa [x, lineThroughPlaneChart1, lineThroughPlaneAuxDir1, AffPlane.pointAt]
        using h1raw.symm
    exact (mul_eq_zero.mp hmul).resolve_right hdir1
  have hst1 : st 1 = 1 := by
    have hone : 1 = st 1 := by
      simpa [x, lineThroughPlaneChart1, lineThroughPlaneAuxDir1, AffPlane.pointAt, hst0]
        using h0raw.symm
    exact hone.symm
  have hab : a = b := by
    simpa [x, lineThroughPlaneChart1, lineThroughPlaneAuxDir1, AffPlane.pointAt, hst0, hst1]
      using h2raw.symm
  exact hab

omit [Fintype F] [DecidableEq F] in
/-- Auxiliary direction for planes through a line whose direction has nonzero
coordinate `2`. -/
def lineThroughPlaneAuxDir2 (a : F) : Fin 3 → F :=
  ![1, a, 0]

omit [Fintype F] [DecidableEq F] in
/-- Coordinate-`2` family of affine planes through the affine line chart `ℓ`. -/
def lineThroughPlaneChart2 (ℓ : AffLine F 3) (a : F) : AffPlane F 3 where
  base := ℓ.base
  dir1 := ℓ.dir
  dir2 := lineThroughPlaneAuxDir2 a

omit [Fintype F] [DecidableEq F] in
theorem lineThroughPlaneChart2_indep {ℓ : AffLine F 3}
    (hdir2 : ℓ.dir 2 ≠ 0) (a : F) :
    (lineThroughPlaneChart2 ℓ a).Indep := by
  intro s t hcomb
  have h0 := hcomb 0
  have h2 := hcomb 2
  simp [lineThroughPlaneChart2, lineThroughPlaneAuxDir2] at h0 h2
  have hs : s = 0 := by
    exact h2.resolve_right hdir2
  have ht : t = 0 := by
    simpa [hs] using h0
  exact ⟨hs, ht⟩

/-- The coordinate-`2` family as geometric planes. -/
def lineThroughPlaneSet2 (ℓ : AffLine F 3) (hdir2 : ℓ.dir 2 ≠ 0) (a : F) :
    RS97PlaneSet F 3 :=
  ⟨(lineThroughPlaneChart2 ℓ a).points,
    ⟨⟨lineThroughPlaneChart2 ℓ a,
        lineThroughPlaneChart2_indep (F := F) hdir2 a⟩, rfl⟩⟩

theorem lineThroughPlaneSet2_containsLine
    (L : RS97LineSet F 3) (hdir2 : (L.chart : AffLine F 3).dir 2 ≠ 0) (a : F) :
    ContainsLine (F := F)
      (lineThroughPlaneSet2 (F := F) (L.chart : AffLine F 3) hdir2 a) L := by
  intro x hx
  have hxChart : x ∈ (L.chart : AffLine F 3).points := by
    rwa [RS97LineSet.chart_points L]
  unfold AffLine.points at hxChart
  rcases Finset.mem_image.mp hxChart with ⟨t, _ht, ht⟩
  rw [← ht]
  change (L.chart : AffLine F 3).pointAt t ∈
    (lineThroughPlaneChart2 (L.chart : AffLine F 3) a).points
  rw [AffPlane.mem_points]
  refine ⟨![t, 0], ?_⟩
  ext i
  fin_cases i <;>
    simp [lineThroughPlaneChart2, lineThroughPlaneAuxDir2, AffPlane.pointAt,
      AffLine.pointAt]

theorem lineThroughPlaneSet2_injective
    (ℓ : AffLine F 3) (hdir2 : ℓ.dir 2 ≠ 0) :
    Function.Injective
      (lineThroughPlaneSet2 (F := F) ℓ hdir2) := by
  intro a b hplanes
  let x : Fin 3 → F := (lineThroughPlaneChart2 ℓ a).pointAt ![0, 1]
  have hxA : x ∈ (lineThroughPlaneSet2 (F := F) ℓ hdir2 a).1 := by
    change x ∈ (lineThroughPlaneChart2 ℓ a).points
    rw [AffPlane.mem_points]
    exact ⟨![0, 1], rfl⟩
  have hxB : x ∈ (lineThroughPlaneSet2 (F := F) ℓ hdir2 b).1 := by
    simpa [hplanes] using hxA
  change x ∈ (lineThroughPlaneChart2 ℓ b).points at hxB
  rw [AffPlane.mem_points] at hxB
  rcases hxB with ⟨st, hst⟩
  have h0raw := congrFun hst 0
  have h1raw := congrFun hst 1
  have h2raw := congrFun hst 2
  have hst0 : st 0 = 0 := by
    have hmul : st 0 * ℓ.dir 2 = 0 := by
      simpa [x, lineThroughPlaneChart2, lineThroughPlaneAuxDir2, AffPlane.pointAt]
        using h2raw.symm
    exact (mul_eq_zero.mp hmul).resolve_right hdir2
  have hst1 : st 1 = 1 := by
    have hone : 1 = st 1 := by
      simpa [x, lineThroughPlaneChart2, lineThroughPlaneAuxDir2, AffPlane.pointAt, hst0]
        using h0raw.symm
    exact hone.symm
  have hab : a = b := by
    simpa [x, lineThroughPlaneChart2, lineThroughPlaneAuxDir2, AffPlane.pointAt, hst0, hst1]
      using h1raw.symm
  exact hab

/-- A geometric line in `F³` is contained in at least `|F|` geometric planes. -/
theorem throughLine_card_ge_card_dim3 (L : RS97LineSet F 3) :
    Fintype.card F ≤ Fintype.card (ThroughLine (F := F) L) := by
  classical
  let ℓ : AffLine F 3 := L.chart
  rcases (L.chart : RS97Line F 3).property with ⟨i, hi⟩
  fin_cases i
  · let embed : F → ThroughLine (F := F) L := fun a =>
      ⟨lineThroughPlaneSet0 (F := F) ℓ hi a,
        lineThroughPlaneSet0_containsLine (F := F) L hi a⟩
    exact Fintype.card_le_of_injective embed (by
      intro a b h
      exact lineThroughPlaneSet0_injective (F := F) ℓ hi
        (congrArg Subtype.val h))
  · let embed : F → ThroughLine (F := F) L := fun a =>
      ⟨lineThroughPlaneSet1 (F := F) ℓ hi a,
        lineThroughPlaneSet1_containsLine (F := F) L hi a⟩
    exact Fintype.card_le_of_injective embed (by
      intro a b h
      exact lineThroughPlaneSet1_injective (F := F) ℓ hi
        (congrArg Subtype.val h))
  · let embed : F → ThroughLine (F := F) L := fun a =>
      ⟨lineThroughPlaneSet2 (F := F) ℓ hi a,
        lineThroughPlaneSet2_containsLine (F := F) L hi a⟩
    exact Fintype.card_le_of_injective embed (by
      intro a b h
      exact lineThroughPlaneSet2_injective (F := F) ℓ hi
        (congrArg Subtype.val h))

omit [Fintype F] [DecidableEq F] in
/-- First auxiliary coordinate used to build a one-parameter family of planes
through a line in ambient dimension at least three. -/
def lineThroughPlaneAuxCoord0 {n : ℕ} (hn : 2 ≤ n) (pivot : Fin (n + 1)) :
    Fin (n + 1) :=
  pivot.succAbove (Fin.castLE hn (0 : Fin 2))

omit [Fintype F] [DecidableEq F] in
/-- Second auxiliary coordinate used to build a one-parameter family of planes
through a line in ambient dimension at least three. -/
def lineThroughPlaneAuxCoord1 {n : ℕ} (hn : 2 ≤ n) (pivot : Fin (n + 1)) :
    Fin (n + 1) :=
  pivot.succAbove (Fin.castLE hn (1 : Fin 2))

omit [Fintype F] [DecidableEq F] in
theorem lineThroughPlaneAuxCoord0_ne_pivot {n : ℕ} (hn : 2 ≤ n) (pivot : Fin (n + 1)) :
    lineThroughPlaneAuxCoord0 hn pivot ≠ pivot := by
  exact Fin.succAbove_ne pivot _

omit [Fintype F] [DecidableEq F] in
theorem lineThroughPlaneAuxCoord1_ne_pivot {n : ℕ} (hn : 2 ≤ n) (pivot : Fin (n + 1)) :
    lineThroughPlaneAuxCoord1 hn pivot ≠ pivot := by
  exact Fin.succAbove_ne pivot _

omit [Fintype F] [DecidableEq F] in
theorem lineThroughPlaneAuxCoord0_ne_coord1 {n : ℕ} (hn : 2 ≤ n)
    (pivot : Fin (n + 1)) :
    lineThroughPlaneAuxCoord0 hn pivot ≠ lineThroughPlaneAuxCoord1 hn pivot := by
  intro h
  have h01 :
      (Fin.castLE hn (0 : Fin 2)) = Fin.castLE hn (1 : Fin 2) :=
    Fin.succAbove_right_inj.mp h
  have hfin : (0 : Fin 2) = (1 : Fin 2) :=
    Fin.castLE_injective hn h01
  norm_num at hfin

omit [Fintype F] [DecidableEq F] in
/-- Auxiliary direction for planes through a line in dimension at least three.
It is zero on the line's nonzero coordinate and has coordinates `(1, a)` on
two other axes. -/
def lineThroughPlaneAuxDirGe3 {n : ℕ} (hn : 2 ≤ n) (pivot : Fin (n + 1)) (a : F) :
    Fin (n + 1) → F :=
  fun i =>
    if i = lineThroughPlaneAuxCoord0 hn pivot then 1
    else if i = lineThroughPlaneAuxCoord1 hn pivot then a
    else 0

omit [Fintype F] [DecidableEq F] in
@[simp] theorem lineThroughPlaneAuxDirGe3_apply_pivot {n : ℕ}
    (hn : 2 ≤ n) (pivot : Fin (n + 1)) (a : F) :
    lineThroughPlaneAuxDirGe3 (F := F) hn pivot a pivot = 0 := by
  have h0 : pivot ≠ lineThroughPlaneAuxCoord0 hn pivot :=
    (lineThroughPlaneAuxCoord0_ne_pivot hn pivot).symm
  have h1 : pivot ≠ lineThroughPlaneAuxCoord1 hn pivot :=
    (lineThroughPlaneAuxCoord1_ne_pivot hn pivot).symm
  simp [lineThroughPlaneAuxDirGe3, h0, h1]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem lineThroughPlaneAuxDirGe3_apply_coord0 {n : ℕ}
    (hn : 2 ≤ n) (pivot : Fin (n + 1)) (a : F) :
    lineThroughPlaneAuxDirGe3 (F := F) hn pivot a
        (lineThroughPlaneAuxCoord0 hn pivot) = 1 := by
  simp [lineThroughPlaneAuxDirGe3]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem lineThroughPlaneAuxDirGe3_apply_coord1 {n : ℕ}
    (hn : 2 ≤ n) (pivot : Fin (n + 1)) (a : F) :
    lineThroughPlaneAuxDirGe3 (F := F) hn pivot a
        (lineThroughPlaneAuxCoord1 hn pivot) = a := by
  have h10 :
      lineThroughPlaneAuxCoord1 hn pivot ≠ lineThroughPlaneAuxCoord0 hn pivot :=
    (lineThroughPlaneAuxCoord0_ne_coord1 hn pivot).symm
  simp [lineThroughPlaneAuxDirGe3, h10]

omit [Fintype F] [DecidableEq F] in
/-- Coordinate-free family of affine planes through a line in ambient dimension
`n + 1` for `2 ≤ n`, obtained by adding the auxiliary direction
`lineThroughPlaneAuxDirGe3`. -/
def lineThroughPlaneChartGe3 {n : ℕ}
    (hn : 2 ≤ n) (ℓ : AffLine F (n + 1)) (pivot : Fin (n + 1)) (a : F) :
    AffPlane F (n + 1) where
  base := ℓ.base
  dir1 := ℓ.dir
  dir2 := lineThroughPlaneAuxDirGe3 (F := F) hn pivot a

omit [Fintype F] [DecidableEq F] in
theorem lineThroughPlaneChartGe3_indep {n : ℕ}
    {hn : 2 ≤ n} {ℓ : AffLine F (n + 1)} {pivot : Fin (n + 1)}
    (hpivot : ℓ.dir pivot ≠ 0) (a : F) :
    (lineThroughPlaneChartGe3 (F := F) hn ℓ pivot a).Indep := by
  intro s t hcomb
  have hpivot_raw := hcomb pivot
  have hs : s = 0 := by
    have hmul : s * ℓ.dir pivot = 0 := by
      simpa [lineThroughPlaneChartGe3, AffPlane.pointAt] using hpivot_raw
    exact (mul_eq_zero.mp hmul).resolve_right hpivot
  have hcoord0_raw := hcomb (lineThroughPlaneAuxCoord0 hn pivot)
  have ht : t = 0 := by
    simpa [lineThroughPlaneChartGe3, AffPlane.pointAt, hs] using hcoord0_raw
  exact ⟨hs, ht⟩

/-- The generic dimension-`≥ 3` plane family as geometric planes. -/
def lineThroughPlaneSetGe3 {n : ℕ}
    (hn : 2 ≤ n) (ℓ : AffLine F (n + 1)) (pivot : Fin (n + 1))
    (hpivot : ℓ.dir pivot ≠ 0) (a : F) : RS97PlaneSet F (n + 1) :=
  ⟨(lineThroughPlaneChartGe3 (F := F) hn ℓ pivot a).points,
    ⟨⟨lineThroughPlaneChartGe3 (F := F) hn ℓ pivot a,
        lineThroughPlaneChartGe3_indep (F := F) hpivot a⟩, rfl⟩⟩

theorem lineThroughPlaneSetGe3_containsLine {n : ℕ}
    (hn : 2 ≤ n) (L : RS97LineSet F (n + 1)) (pivot : Fin (n + 1))
    (hpivot : (L.chart : AffLine F (n + 1)).dir pivot ≠ 0) (a : F) :
    ContainsLine (F := F)
      (lineThroughPlaneSetGe3 (F := F) hn (L.chart : AffLine F (n + 1)) pivot hpivot a)
      L := by
  intro x hx
  have hxChart : x ∈ (L.chart : AffLine F (n + 1)).points := by
    rwa [RS97LineSet.chart_points L]
  unfold AffLine.points at hxChart
  rcases Finset.mem_image.mp hxChart with ⟨t, _ht, ht⟩
  rw [← ht]
  change (L.chart : AffLine F (n + 1)).pointAt t ∈
    (lineThroughPlaneChartGe3 (F := F) hn (L.chart : AffLine F (n + 1)) pivot a).points
  rw [AffPlane.mem_points]
  refine ⟨![t, 0], ?_⟩
  ext i
  simp [lineThroughPlaneChartGe3, AffPlane.pointAt, AffLine.pointAt]

theorem lineThroughPlaneSetGe3_injective {n : ℕ}
    (hn : 2 ≤ n) (ℓ : AffLine F (n + 1)) (pivot : Fin (n + 1))
    (hpivot : ℓ.dir pivot ≠ 0) :
    Function.Injective
      (lineThroughPlaneSetGe3 (F := F) hn ℓ pivot hpivot) := by
  intro a b hplanes
  let x : Fin (n + 1) → F :=
    (lineThroughPlaneChartGe3 (F := F) hn ℓ pivot a).pointAt ![0, 1]
  have hxA : x ∈ (lineThroughPlaneSetGe3 (F := F) hn ℓ pivot hpivot a).1 := by
    change x ∈ (lineThroughPlaneChartGe3 (F := F) hn ℓ pivot a).points
    rw [AffPlane.mem_points]
    exact ⟨![0, 1], rfl⟩
  have hxB : x ∈ (lineThroughPlaneSetGe3 (F := F) hn ℓ pivot hpivot b).1 := by
    simpa [hplanes] using hxA
  change x ∈ (lineThroughPlaneChartGe3 (F := F) hn ℓ pivot b).points at hxB
  rw [AffPlane.mem_points] at hxB
  rcases hxB with ⟨st, hst⟩
  have hpivot_raw := congrFun hst pivot
  have hcoord0_raw := congrFun hst (lineThroughPlaneAuxCoord0 hn pivot)
  have hcoord1_raw := congrFun hst (lineThroughPlaneAuxCoord1 hn pivot)
  have hst0 : st 0 = 0 := by
    have hmul : st 0 * ℓ.dir pivot = 0 := by
      simpa [x, lineThroughPlaneChartGe3, AffPlane.pointAt] using hpivot_raw.symm
    exact (mul_eq_zero.mp hmul).resolve_right hpivot
  have hst1 : st 1 = 1 := by
    have hone : 1 = st 1 := by
      simpa [x, lineThroughPlaneChartGe3, AffPlane.pointAt, hst0]
        using hcoord0_raw.symm
    exact hone.symm
  have hab : a = b := by
    simpa [x, lineThroughPlaneChartGe3, AffPlane.pointAt, hst0, hst1]
      using hcoord1_raw.symm
  exact hab

/-- A geometric line in `F^(n+1)`, for `2 ≤ n`, is contained in at least `|F|`
geometric planes. -/
theorem throughLine_card_ge_card_dimGe3 {n : ℕ} (hn : 2 ≤ n)
    (L : RS97LineSet F (n + 1)) :
    Fintype.card F ≤ Fintype.card (ThroughLine (F := F) L) := by
  classical
  let ℓ : AffLine F (n + 1) := L.chart
  rcases (L.chart : RS97Line F (n + 1)).property with ⟨pivot, hpivot⟩
  let embed : F → ThroughLine (F := F) L := fun a =>
    ⟨lineThroughPlaneSetGe3 (F := F) hn ℓ pivot hpivot a,
      lineThroughPlaneSetGe3_containsLine (F := F) hn L pivot hpivot a⟩
  exact Fintype.card_le_of_injective embed (by
    intro a b h
    exact lineThroughPlaneSetGe3_injective (F := F) hn ℓ pivot hpivot
      (congrArg Subtype.val h))

/--
The line-conditioned sampler of Claims 4.7/4.8 of Ppcp49: choose a geometric line, a point on
it through the chosen line chart, and two independently sampled planes containing that line.
-/
abbrev LineConditionedPointPlanePairSample {d : ℕ} :=
  Σ L : RS97LineSet F d, F × ThroughLine (F := F) L × ThroughLine (F := F) L

/-- The non-point part of the line-conditioned sampler: a selected line and
two planes containing it. -/
abbrev LineConditionedPlanePairBase {d : ℕ} :=
  Σ L : RS97LineSet F d, ThroughLine (F := F) L × ThroughLine (F := F) L

/-- Forget the selected line from the non-point line-conditioned sampler. -/
def lineConditionedBasePair {d : ℕ}
    (base : LineConditionedPlanePairBase (F := F) (d := d)) :
    RS97PlaneSet F d × RS97PlaneSet F d :=
  (base.2.1.1, base.2.2.1)

noncomputable instance instFintypeLineConditionedPointPlanePairSample {d : ℕ} :
    Fintype (LineConditionedPointPlanePairSample (F := F) (d := d)) := by
  classical
  unfold LineConditionedPointPlanePairSample ThroughLine
  infer_instance

noncomputable instance instFintypeLineConditionedPlanePairBase {d : ℕ} :
    Fintype (LineConditionedPlanePairBase (F := F) (d := d)) := by
  classical
  unfold LineConditionedPlanePairBase ThroughLine
  infer_instance

/-- Reindex the line-conditioned sampler as a base choice and a line
parameter. -/
def lineConditionedBaseParamEquiv {d : ℕ} :
    LineConditionedPointPlanePairSample (F := F) (d := d) ≃
      Σ _ : LineConditionedPlanePairBase (F := F) (d := d), F where
  toFun sample := ⟨⟨sample.1, (sample.2.2.1, sample.2.2.2)⟩, sample.2.1⟩
  invFun sample := ⟨sample.1.1, (sample.2, sample.1.2.1, sample.1.2.2)⟩
  left_inv := by
    intro sample
    rcases sample with ⟨L, t, P, Q⟩
    rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨L, P, Q⟩, t⟩
    rfl

/--
Reindex the line-conditioned sampler as a selected line and point parameter,
followed by two independent planes through that line.  This is the sampler
shape used in the paper's Claim 4.8 square-root step.
-/
def lineConditionedPointBasePairEquiv {d : ℕ} :
    LineConditionedPointPlanePairSample (F := F) (d := d) ≃
      Σ base : Σ _ : RS97LineSet F d, F,
        ThroughLine (F := F) base.1 × ThroughLine (F := F) base.1 where
  toFun sample :=
    ⟨⟨sample.1, sample.2.1⟩, (sample.2.2.1, sample.2.2.2)⟩
  invFun sample :=
    ⟨sample.1.1, (sample.1.2, sample.2.1, sample.2.2)⟩
  left_inv := by
    intro sample
    rcases sample with ⟨L, t, P, Q⟩
    rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨_, t⟩, P, Q⟩
    rfl

/-- The line-conditioned point sampler is the non-point base times one
uniform line parameter. -/
theorem lineConditionedPointPlanePairSample_card_eq_cardF_mul_base_card {d : ℕ} :
    Fintype.card (LineConditionedPointPlanePairSample (F := F) (d := d)) =
      Fintype.card F *
        Fintype.card (LineConditionedPlanePairBase (F := F) (d := d)) := by
  classical
  have hcongr := Fintype.card_congr (lineConditionedBaseParamEquiv (F := F) (d := d))
  rw [hcongr, Fintype.card_sigma]
  simp [Finset.sum_const, Nat.mul_comm]

noncomputable instance instFintypeLineIntersectingPlanePair {d : ℕ} :
    Fintype
      {pq : RS97PlaneSet F d × RS97PlaneSet F d //
        (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)} := by
  classical
  infer_instance

/--
Every ordered pair of geometric planes that intersects in a line embeds
into the non-point line-conditioned sampler by choosing one certified
intersection line.
-/
theorem lineIntersectingPlanePair_card_le_lineConditionedBase_card {d : ℕ} :
    Fintype.card
        {pq : RS97PlaneSet F d × RS97PlaneSet F d //
          (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)} ≤
      Fintype.card (LineConditionedPlanePairBase (F := F) (d := d)) := by
  classical
  let Space :=
    {pq : RS97PlaneSet F d × RS97PlaneSet F d //
      (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)}
  let toBase : Space → LineConditionedPlanePairBase (F := F) (d := d) :=
    fun pq =>
      let ℓ : AffLine F d := Classical.choose pq.2
      let hℓ :
          (pq.1.1.chart : AffPlane F d).lineIntersection
            (pq.1.2.chart : AffPlane F d) ℓ :=
        Classical.choose_spec pq.2
      let L : RS97LineSet F d := ⟨ℓ.points, ⟨⟨ℓ, hℓ.1⟩, rfl⟩⟩
      have hleft : ContainsLine pq.1.1 L := by
        intro x hxL
        have hxLine : ℓ.mem x := by
          unfold AffLine.points at hxL
          rcases Finset.mem_image.mp hxL with ⟨t, _ht, ht⟩
          exact ⟨t, ht⟩
        have hxP : (pq.1.1.chart : AffPlane F d).mem x := ((hℓ.2 x).mp hxLine).1
        rw [← RS97PlaneSet.chart_points pq.1.1, AffPlane.mem_points]
        exact hxP
      have hright : ContainsLine pq.1.2 L := by
        intro x hxL
        have hxLine : ℓ.mem x := by
          unfold AffLine.points at hxL
          rcases Finset.mem_image.mp hxL with ⟨t, _ht, ht⟩
          exact ⟨t, ht⟩
        have hxQ : (pq.1.2.chart : AffPlane F d).mem x := ((hℓ.2 x).mp hxLine).2
        rw [← RS97PlaneSet.chart_points pq.1.2, AffPlane.mem_points]
        exact hxQ
      ⟨L, (⟨pq.1.1, hleft⟩, ⟨pq.1.2, hright⟩)⟩
  have hinj : Function.Injective toBase := by
    intro pq pq' hpq
    apply Subtype.ext
    have hpair := congrArg (lineConditionedBasePair (F := F) (d := d)) hpq
    simpa [toBase, lineConditionedBasePair] using hpair
  exact Fintype.card_le_of_injective toBase hinj

/-- The sampled line in the line-conditioned Claim 4.7/4.8 sampler. -/
def lineConditionedLine {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    RS97LineSet F d :=
  sample.1

/-- The sampled line parameter in the line-conditioned Claim 4.7/4.8 sampler. -/
def lineConditionedParam {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : F :=
  sample.2.1

/-- The ambient queried point in the line-conditioned Claim 4.7/4.8 sampler. -/
def lineConditionedPoint {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Fin d → F :=
  ((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt
    (lineConditionedParam (F := F) sample)

/-- The left sampled plane, still carrying its proof that it contains the line. -/
def lineConditionedLeftThroughLine {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    ThroughLine (F := F) (lineConditionedLine (F := F) sample) :=
  sample.2.2.1

/-- The right sampled plane, still carrying its proof that it contains the line. -/
def lineConditionedRightThroughLine {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    ThroughLine (F := F) (lineConditionedLine (F := F) sample) :=
  sample.2.2.2

/-- The left sampled plane in the line-conditioned Claim 4.7/4.8 sampler. -/
def lineConditionedLeftPlane {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    RS97PlaneSet F d :=
  (lineConditionedLeftThroughLine (F := F) sample).1

/-- The right sampled plane in the line-conditioned Claim 4.7/4.8 sampler. -/
def lineConditionedRightPlane {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    RS97PlaneSet F d :=
  (lineConditionedRightThroughLine (F := F) sample).1

@[simp]
theorem lineConditionedLeftThroughLine_coe {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    ((lineConditionedLeftThroughLine (F := F) sample : ThroughLine (F := F)
      (lineConditionedLine (F := F) sample)) : RS97PlaneSet F d) =
      lineConditionedLeftPlane (F := F) sample := by
  rfl

@[simp]
theorem lineConditionedRightThroughLine_coe {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    ((lineConditionedRightThroughLine (F := F) sample : ThroughLine (F := F)
      (lineConditionedLine (F := F) sample)) : RS97PlaneSet F d) =
      lineConditionedRightPlane (F := F) sample := by
  rfl

/-- The queried point lies on the left sampled plane. -/
theorem lineConditionedPoint_mem_left {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedPoint (F := F) sample ∈
      (lineConditionedLeftPlane (F := F) sample).1 :=
  linePoint_mem_of_containsLine
    (F := F) (lineConditionedLeftThroughLine (F := F) sample).2
    (lineConditionedParam (F := F) sample)

/-- The queried point lies on the right sampled plane. -/
theorem lineConditionedPoint_mem_right {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedPoint (F := F) sample ∈
      (lineConditionedRightPlane (F := F) sample).1 :=
  linePoint_mem_of_containsLine
    (F := F) (lineConditionedRightThroughLine (F := F) sample).2
    (lineConditionedParam (F := F) sample)

/--
The left view of the paper's line-conditioned sampler as an ordinary
`RS97PlaneSet × F²` plane-point sample.
-/
noncomputable def lineConditionedLeftPlanePointSample {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    RS97PlaneSet F d × (Fin 2 → F) :=
  (lineConditionedLeftPlane (F := F) sample,
    coordOfPoint (lineConditionedLeftPlane (F := F) sample)
      (lineConditionedPoint (F := F) sample)
      (lineConditionedPoint_mem_left (F := F) sample))

/--
The right view of the paper's line-conditioned sampler as an ordinary
`RS97PlaneSet × F²` plane-point sample.
-/
noncomputable def lineConditionedRightPlanePointSample {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    RS97PlaneSet F d × (Fin 2 → F) :=
  (lineConditionedRightPlane (F := F) sample,
    coordOfPoint (lineConditionedRightPlane (F := F) sample)
      (lineConditionedPoint (F := F) sample)
      (lineConditionedPoint_mem_right (F := F) sample))

/-- The left plane-point view decodes to the line-conditioned queried point. -/
theorem lineConditionedLeftPlanePointSample_pointAt {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    ((lineConditionedLeftPlanePointSample (F := F) sample).1.chart : AffPlane F d).pointAt
        (lineConditionedLeftPlanePointSample (F := F) sample).2 =
      lineConditionedPoint (F := F) sample := by
  simp [lineConditionedLeftPlanePointSample, coordOfPoint_spec]

/-- The right plane-point view decodes to the line-conditioned queried point. -/
theorem lineConditionedRightPlanePointSample_pointAt {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    ((lineConditionedRightPlanePointSample (F := F) sample).1.chart : AffPlane F d).pointAt
        (lineConditionedRightPlanePointSample (F := F) sample).2 =
      lineConditionedPoint (F := F) sample := by
  simp [lineConditionedRightPlanePointSample, coordOfPoint_spec]

/-- The line-conditioned sampler canonically maps to the same-point double
plane sampler by forgetting the common line and retaining the queried point. -/
def lineConditionedToSamePointSample {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    Σ x : Fin d → F, Through (F := F) x × Through (F := F) x :=
  ⟨lineConditionedPoint (F := F) sample,
    (⟨lineConditionedLeftPlane (F := F) sample,
        lineConditionedPoint_mem_left (F := F) sample⟩,
      ⟨lineConditionedRightPlane (F := F) sample,
        lineConditionedPoint_mem_right (F := F) sample⟩)⟩

/-- The ambient point decoded by a geometric plane-point sample. -/
def planePointSamplePoint {d : ℕ}
    (target : RS97PlaneSet F d × (Fin 2 → F)) : Fin d → F :=
  (target.1.chart : AffPlane F d).pointAt target.2

/-- The decoded point of a geometric plane-point sample lies on its plane. -/
theorem planePointSamplePoint_mem {d : ℕ}
    (target : RS97PlaneSet F d × (Fin 2 → F)) :
    planePointSamplePoint (F := F) target ∈ target.1.1 := by
  rw [planePointSamplePoint, ← chart_points target.1, AffPlane.mem_points]
  exact ⟨target.2, rfl⟩

/--
The combinatorial shape of a left plane-point fiber of the line-conditioned
sampler: choose a line in the target plane through the target point, then
choose the independent right plane through that line.
-/
abbrev LineConditionedLeftPlanePointFiberShape {d : ℕ}
    (target : RS97PlaneSet F d × (Fin 2 → F)) :=
  Σ L : LinesThroughPointInPlane (F := F) target.1
      (planePointSamplePoint (F := F) target),
    ThroughLine (F := F) L.1

/-- The preimage fiber of a target sample under the left plane-point view of the
line-conditioned sampler. -/
abbrev LineConditionedLeftPlanePointFiber {d : ℕ}
    (target : RS97PlaneSet F d × (Fin 2 → F)) :=
  {sample : LineConditionedPointPlanePairSample (F := F) (d := d) //
    lineConditionedLeftPlanePointSample (F := F) sample = target}

/-- The fiber-shape cardinal factors into the number of target lines and the
constant number of planes through any selected line. -/
theorem lineConditionedLeftPlanePointFiberShape_card_mul {d : ℕ}
    (target : RS97PlaneSet F d × (Fin 2 → F)) :
    Fintype.card (LineConditionedLeftPlanePointFiberShape (F := F) target) =
      Fintype.card
          (LinesThroughPointInPlane (F := F) target.1
            (planePointSamplePoint (F := F) target)) *
        Fintype.card
          (ThroughLine (F := F)
            (Classical.choice
              (linesThroughPointInPlane_nonempty (F := F) target.1
                (planePointSamplePoint (F := F) target)
                (planePointSamplePoint_mem (F := F) target))).1) := by
  classical
  let L0 :
      LinesThroughPointInPlane (F := F) target.1
        (planePointSamplePoint (F := F) target) :=
    Classical.choice
      (linesThroughPointInPlane_nonempty (F := F) target.1
        (planePointSamplePoint (F := F) target)
        (planePointSamplePoint_mem (F := F) target))
  rw [Fintype.card_sigma]
  have hconst :
      ∀ L : LinesThroughPointInPlane (F := F) target.1
          (planePointSamplePoint (F := F) target),
        Fintype.card (ThroughLine (F := F) L.1) =
          Fintype.card (ThroughLine (F := F) L0.1) := by
    intro L
    exact throughLine_card_eq (F := F) L0.1 L.1
  calc
    (∑ L : LinesThroughPointInPlane (F := F) target.1
        (planePointSamplePoint (F := F) target),
        Fintype.card (ThroughLine (F := F) L.1))
        = ∑ _L : LinesThroughPointInPlane (F := F) target.1
            (planePointSamplePoint (F := F) target),
            Fintype.card (ThroughLine (F := F) L0.1) := by
          apply Finset.sum_congr rfl
          intro L _hL
          exact hconst L
    _ =
        Fintype.card
            (LinesThroughPointInPlane (F := F) target.1
              (planePointSamplePoint (F := F) target)) *
          Fintype.card (ThroughLine (F := F) L0.1) := by
          simp [Finset.sum_const]
    _ =
        Fintype.card
            (LinesThroughPointInPlane (F := F) target.1
              (planePointSamplePoint (F := F) target)) *
          Fintype.card
            (ThroughLine (F := F)
              (Classical.choice
                (linesThroughPointInPlane_nonempty (F := F) target.1
                  (planePointSamplePoint (F := F) target)
                  (planePointSamplePoint_mem (F := F) target))).1) := by
          rfl

/-- The left plane-point fiber shape has target-independent cardinality. -/
theorem lineConditionedLeftPlanePointFiberShape_card_eq {d : ℕ}
    (source target : RS97PlaneSet F d × (Fin 2 → F)) :
    Fintype.card (LineConditionedLeftPlanePointFiberShape (F := F) target) =
      Fintype.card (LineConditionedLeftPlanePointFiberShape (F := F) source) := by
  classical
  let Lt :
      LinesThroughPointInPlane (F := F) target.1
        (planePointSamplePoint (F := F) target) :=
    Classical.choice
      (linesThroughPointInPlane_nonempty (F := F) target.1
        (planePointSamplePoint (F := F) target)
        (planePointSamplePoint_mem (F := F) target))
  let Ls :
      LinesThroughPointInPlane (F := F) source.1
        (planePointSamplePoint (F := F) source) :=
    Classical.choice
      (linesThroughPointInPlane_nonempty (F := F) source.1
        (planePointSamplePoint (F := F) source)
        (planePointSamplePoint_mem (F := F) source))
  rw [lineConditionedLeftPlanePointFiberShape_card_mul,
    lineConditionedLeftPlanePointFiberShape_card_mul]
  have hlines :
      Fintype.card
          (LinesThroughPointInPlane (F := F) target.1
            (planePointSamplePoint (F := F) target)) =
        Fintype.card
          (LinesThroughPointInPlane (F := F) source.1
            (planePointSamplePoint (F := F) source)) := by
    change
      Fintype.card
          (LinesThroughPointInPlane (F := F) target.1
            ((target.1.chart : AffPlane F d).pointAt target.2)) =
        Fintype.card
          (LinesThroughPointInPlane (F := F) source.1
            ((source.1.chart : AffPlane F d).pointAt source.2))
    exact linesThroughPointInPlane_card_eq_of_planePointSamples (F := F) source target
  have hthrough :
      Fintype.card
          (ThroughLine (F := F)
            (Classical.choice
              (linesThroughPointInPlane_nonempty (F := F) target.1
                (planePointSamplePoint (F := F) target)
                (planePointSamplePoint_mem (F := F) target))).1) =
        Fintype.card
          (ThroughLine (F := F)
            (Classical.choice
              (linesThroughPointInPlane_nonempty (F := F) source.1
                (planePointSamplePoint (F := F) source)
                (planePointSamplePoint_mem (F := F) source))).1) := by
    exact throughLine_card_eq (F := F)
      (Classical.choice
        (linesThroughPointInPlane_nonempty (F := F) source.1
          (planePointSamplePoint (F := F) source)
          (planePointSamplePoint_mem (F := F) source))).1
      (Classical.choice
        (linesThroughPointInPlane_nonempty (F := F) target.1
          (planePointSamplePoint (F := F) target)
          (planePointSamplePoint_mem (F := F) target))).1
  rw [hlines, hthrough]

/-- The left plane component of a line-conditioned sample is the target plane
whenever its left plane-point view is the target sample. -/
theorem lineConditionedLeftPlane_eq_of_planePointSample_eq {d : ℕ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    {target : RS97PlaneSet F d × (Fin 2 → F)}
    (hsample : lineConditionedLeftPlanePointSample (F := F) sample = target) :
    lineConditionedLeftPlane (F := F) sample = target.1 := by
  exact congrArg Prod.fst hsample

/-- The queried point of a line-conditioned sample is the decoded point of the
target whenever its left plane-point view is the target sample. -/
theorem lineConditionedPoint_eq_planePointSamplePoint_of_leftPlanePoint_eq {d : ℕ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    {target : RS97PlaneSet F d × (Fin 2 → F)}
    (hsample : lineConditionedLeftPlanePointSample (F := F) sample = target) :
    lineConditionedPoint (F := F) sample =
      planePointSamplePoint (F := F) target := by
  have hcongr :=
    congrArg (fun pp : RS97PlaneSet F d × (Fin 2 → F) =>
      ((pp.1.chart : AffPlane F d).pointAt pp.2)) hsample
  have hleft := lineConditionedLeftPlanePointSample_pointAt (F := F) sample
  exact hleft.symm.trans hcongr

/--
The left plane-point preimage fiber is equivalent to the fiber shape
`LineConditionedLeftPlanePointFiberShape`: a line in the target plane through the queried point,
plus the independent right plane through that line.
-/
noncomputable def lineConditionedLeftPlanePointFiberEquiv {d : ℕ}
    (target : RS97PlaneSet F d × (Fin 2 → F)) :
    LineConditionedLeftPlanePointFiber (F := F) target ≃
      LineConditionedLeftPlanePointFiberShape (F := F) target where
  toFun sample := by
    let L : RS97LineSet F d := lineConditionedLine (F := F) sample.1
    have hplane :
        lineConditionedLeftPlane (F := F) sample.1 = target.1 :=
      lineConditionedLeftPlane_eq_of_planePointSample_eq (F := F) sample.2
    have hpoint :
        lineConditionedPoint (F := F) sample.1 =
          planePointSamplePoint (F := F) target :=
      lineConditionedPoint_eq_planePointSamplePoint_of_leftPlanePoint_eq
        (F := F) sample.2
    have hcontains :
        ContainsLine target.1 L := by
      rw [← hplane]
      exact (lineConditionedLeftThroughLine (F := F) sample.1).2
    have hlinePoint :
        lineConditionedPoint (F := F) sample.1 ∈ L.1 := by
      change
        ((L.chart : AffLine F d).pointAt
          (lineConditionedParam (F := F) sample.1)) ∈ L.1
      rw [← RS97LineSet.chart_points L, AffLine.mem_points]
      exact ⟨lineConditionedParam (F := F) sample.1, rfl⟩
    have htargetLine :
        planePointSamplePoint (F := F) target ∈ L.1 := by
      rwa [← hpoint]
    exact ⟨⟨L, hcontains, htargetLine⟩,
      lineConditionedRightThroughLine (F := F) sample.1⟩
  invFun shape := by
    let L : RS97LineSet F d := shape.1.1
    let x : Fin d → F := planePointSamplePoint (F := F) target
    have hxL : x ∈ L.1 := shape.1.2.2
    have hxLine : (L.chart : AffLine F d).mem x := by
      have hxPoints : x ∈ (L.chart : AffLine F d).points := by
        rwa [RS97LineSet.chart_points L]
      exact (AffLine.mem_points (L.chart : AffLine F d) x).mp hxPoints
    let t : F := Classical.choose hxLine
    have ht : (L.chart : AffLine F d).pointAt t = x :=
      Classical.choose_spec hxLine
    let left : ThroughLine (F := F) L := ⟨target.1, shape.1.2.1⟩
    let sample : LineConditionedPointPlanePairSample (F := F) (d := d) :=
      ⟨L, (t, left, shape.2)⟩
    refine ⟨sample, ?_⟩
    apply Prod.ext
    · rfl
    · apply RS97Plane.pointAt_injective target.1.chart
      simp [sample, lineConditionedLeftPlanePointSample, lineConditionedLeftPlane,
        lineConditionedLeftThroughLine, lineConditionedPoint, lineConditionedLine,
        lineConditionedParam, planePointSamplePoint, L, left]
      calc
        _ = (L.chart : AffLine F d).pointAt t :=
          RS97PlaneSet.coordOfPoint_spec target.1
            ((L.chart : AffLine F d).pointAt t) _
        _ = x := ht
        _ = (target.1.chart : AffPlane F d).pointAt target.2 := rfl
  left_inv sample := by
    apply Subtype.ext
    rcases sample with ⟨⟨L, t, Pth, Qth⟩, hsample⟩
    dsimp only [lineConditionedLine, lineConditionedParam,
      lineConditionedLeftThroughLine, lineConditionedRightThroughLine,
      lineConditionedLeftPlane, LineConditionedLeftPlanePointFiberShape] at *
    have hpoint :
        (L.chart : AffLine F d).pointAt t =
          planePointSamplePoint (F := F) target := by
      simpa [lineConditionedPoint, lineConditionedLine, lineConditionedParam] using
        lineConditionedPoint_eq_planePointSamplePoint_of_leftPlanePoint_eq
          (F := F) hsample
    let hxLine : (L.chart : AffLine F d).mem
        (planePointSamplePoint (F := F) target) := ⟨t, hpoint⟩
    have ht :
        Classical.choose hxLine = t := by
      apply RS97Line.pointAt_injective L.chart
      exact (Classical.choose_spec hxLine).trans hpoint.symm
    have hPth : ⟨target.1, by
        have hplane : Pth.1 = target.1 :=
          lineConditionedLeftPlane_eq_of_planePointSample_eq (F := F) hsample
        rw [← hplane]
        exact Pth.2⟩ = Pth := by
      apply Subtype.ext
      exact (lineConditionedLeftPlane_eq_of_planePointSample_eq (F := F) hsample).symm
    simp [ht, hPth]
  right_inv shape := by
    rcases shape with ⟨L, Qth⟩
    apply Sigma.ext rfl
    simp

/-- All left plane-point fibers of the line-conditioned sampler have the same
cardinality. -/
theorem lineConditionedLeftPlanePointSample_fiber_card_eq {d : ℕ}
    (source target : RS97PlaneSet F d × (Fin 2 → F)) :
    Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target) =
      Fintype.card (LineConditionedLeftPlanePointFiber (F := F) source) := by
  calc
    Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target)
        = Fintype.card
            (LineConditionedLeftPlanePointFiberShape (F := F) target) := by
          exact Fintype.card_congr
            (lineConditionedLeftPlanePointFiberEquiv (F := F) target)
    _ = Fintype.card
            (LineConditionedLeftPlanePointFiberShape (F := F) source) :=
          lineConditionedLeftPlanePointFiberShape_card_eq (F := F) source target
    _ = Fintype.card
        (LineConditionedLeftPlanePointFiber (F := F) source) := by
          exact (Fintype.card_congr
            (lineConditionedLeftPlanePointFiberEquiv (F := F) source)).symm

/-- Every left plane-point fiber of the line-conditioned sampler is nonempty:
inside the target plane choose a line through the target point, and use the
target plane itself as the right plane through that line. -/
theorem lineConditionedLeftPlanePointSample_fiber_card_pos {d : ℕ}
    (target : RS97PlaneSet F d × (Fin 2 → F)) :
    0 < Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target) := by
  classical
  let L :
      LinesThroughPointInPlane (F := F) target.1
        (planePointSamplePoint (F := F) target) :=
    Classical.choice
      (linesThroughPointInPlane_nonempty (F := F) target.1
        (planePointSamplePoint (F := F) target)
        (planePointSamplePoint_mem (F := F) target))
  let shape : LineConditionedLeftPlanePointFiberShape (F := F) target :=
    ⟨L, ⟨target.1, L.2.1⟩⟩
  have hfiber_nonempty :
      Nonempty (LineConditionedLeftPlanePointFiber (F := F) target) :=
    ⟨(lineConditionedLeftPlanePointFiberEquiv (F := F) target).symm shape⟩
  exact Fintype.card_pos_iff.mpr hfiber_nonempty

/-- A finite map with nonzero constant fibers preserves event probabilities
under pullback. -/
theorem eventProb_comp_eq_of_fiber_card_const_pos
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Nonempty β]
    (f : Ω → β) (P : β → Prop) [DecidablePred P] {fiberCard : ℕ}
    (hfiber_pos : 0 < fiberCard)
    (hfiber : ∀ b : β, Fintype.card {ω : Ω // f ω = b} = fiberCard) :
    eventProb (fun ω => P (f ω)) = eventProb P := by
  classical
  let b0 : β := Classical.choice inferInstance
  have hΩ_nonempty : Nonempty Ω := by
    have hcard : Fintype.card {ω : Ω // f ω = b0} = fiberCard := hfiber b0
    have hcard_pos : 0 < Fintype.card {ω : Ω // f ω = b0} := by
      rw [hcard]
      exact hfiber_pos
    rcases Fintype.card_pos_iff.mp hcard_pos with ⟨ω⟩
    exact ⟨ω.1⟩
  let : Nonempty Ω := hΩ_nonempty
  have hle :
      eventProb (fun ω => P (f ω)) ≤ eventProb P :=
    Probability.eventProb_comp_le_of_fiber_card_const f P hfiber
  have hle_not :
      eventProb (fun ω => ¬ P (f ω)) ≤ eventProb (fun b => ¬ P b) :=
    Probability.eventProb_comp_le_of_fiber_card_const f (fun b => ¬ P b) hfiber
  have hnotΩ :
      eventProb (fun ω => ¬ P (f ω)) =
        1 - eventProb (fun ω => P (f ω)) :=
    Probability.eventProb_not_eq_one_sub (fun ω => P (f ω))
  have hnotβ :
      eventProb (fun b => ¬ P b) = 1 - eventProb P :=
    Probability.eventProb_not_eq_one_sub P
  rw [hnotΩ, hnotβ] at hle_not
  linarith

/-- Joint support by a `delta`-permissible encoding in the line-conditioned sampler. -/
def lineConditionedSupportedByPermissible {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
    (lineConditionedLeftPlane (F := F) sample)
    (lineConditionedRightPlane (F := F) sample)

/-- A point of `F³` lies on exactly one offset for each plane direction. -/
theorem through_card_eq_direction_card_dim3 (x : Fin 3 → F) :
    Fintype.card (Through (F := F) x) =
      Fintype.card (RS97PlaneDirection F 3) := by
  classical
  let c :=
    ((Finset.univ : Finset (RS97PlaneSet F 3)).filter (fun P => x ∈ P.1)).card
  let N := Fintype.card (RS97PlaneSet F 3)
  let q := Fintype.card F
  let D := Fintype.card (RS97PlaneDirection F 3)
  have hthrough : Fintype.card (Through (F := F) x) = c := by
    rw [Fintype.card_subtype]
  have hratio : (c : ℝ) / (N : ℝ) = 1 / (q : ℝ) := by
    simpa [c, N, q] using pointFiber_ratio_dim3_eq_inv_card (F := F) x
  have hN_nat : N = D * q := by
    simpa [N, D, q] using card_eq_direction_card_mul_cardF_dim3 (F := F)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < q)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < D)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hN : (N : ℝ) = (D : ℝ) * (q : ℝ) := by
    exact_mod_cast hN_nat
  have hcD : (c : ℝ) = (D : ℝ) := by
    rw [hN] at hratio
    field_simp [hD_ne, hq_ne] at hratio
    nlinarith
  rw [hthrough]
  exact_mod_cast hcD

end RS97PlaneSet

omit [Field F] [Fintype F] [DecidableEq F] in
theorem eventProb_prod_diagonal_eq_inv_card
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] :
    eventProb (fun pair : Ω × Ω => pair.1 = pair.2) =
      1 / (Fintype.card Ω : ℝ) := by
  rw [Probability.eventProb_prod_eq_avg_right]
  have hfiber :
      (fun a : Ω => eventProb (fun b : Ω => (a, b).1 = (a, b).2)) =
        fun _a : Ω => 1 / (Fintype.card Ω : ℝ) := by
    funext a
    have hsingle := Probability.eventProb_singleton_eq_inv_card a
    simpa [eq_comm] using hsingle
  rw [hfiber]
  simp [Probability.avg, Finset.sum_const, nsmul_eq_mul]

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Uniform finite event probability as a subtype-cardinality ratio. -/
theorem eventProb_eq_card_subtype_div
    {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    eventProb E = (Fintype.card {ω : Ω // E ω} : ℝ) /
      (Fintype.card Ω : ℝ) := by
  classical
  rw [Probability.eventProb_eq_filter_card_div]
  have hfilter :
      (@Finset.filter Ω E (Classical.decPred E) Finset.univ).card =
        (Finset.univ.filter E).card := by
    congr 1
    ext ω
    simp
  rw [hfilter]
  congr 1
  exact_mod_cast (Fintype.card_subtype (p := E)).symm

omit [Field F] [Fintype F] [DecidableEq F] in
/--
Finite fiber-counting for a sigma sample.  If the event has at most `N` points
in each marked base fiber and no points in unmarked fibers, and the sigma sample
has cardinal `N * |base|`, then its probability is bounded by the marked-base
probability.
-/
theorem eventProb_sigma_event_le_base_event_of_fiber_card_le
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    {A : ι → Prop} [DecidablePred A]
    {E : (Σ i : ι, β i) → Prop} [DecidablePred E]
    [∀ i, DecidablePred (fun b : β i => E ⟨i, b⟩)]
    {N : ℕ} (hNpos : 0 < N)
    (hcard : Fintype.card (Σ i : ι, β i) = N * Fintype.card ι)
    (hfiber :
      ∀ i : ι,
        Fintype.card {b : β i // E ⟨i, b⟩} ≤ if A i then N else 0) :
    eventProb E ≤ eventProb A := by
  classical
  let eventByFiber :
      {s : (Σ i : ι, β i) // E s} ≃
        Σ i : ι, {b : β i // E ⟨i, b⟩} :=
    { toFun := fun s => ⟨s.1.1, ⟨s.1.2, s.2⟩⟩
      invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        intro s
        cases s
        rfl }
  have hmarked_sum :
      (∑ i : ι, if A i then N else 0) =
        N * Fintype.card {i : ι // A i} := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, Fintype.card_subtype, Nat.mul_comm]
  have hcardEvent :
      Fintype.card {s : (Σ i : ι, β i) // E s} ≤
        N * Fintype.card {i : ι // A i} := by
    calc
      Fintype.card {s : (Σ i : ι, β i) // E s}
          = Fintype.card (Σ i : ι, {b : β i // E ⟨i, b⟩}) :=
            Fintype.card_congr eventByFiber
      _ = ∑ i : ι, Fintype.card {b : β i // E ⟨i, b⟩} :=
            Fintype.card_sigma
      _ ≤ ∑ i : ι, if A i then N else 0 :=
            Finset.sum_le_sum fun i _hi => hfiber i
      _ = N * Fintype.card {i : ι // A i} := hmarked_sum
  have hEprob := eventProb_eq_card_subtype_div E
  have hAprob := eventProb_eq_card_subtype_div A
  rw [hEprob, hAprob, hcard]
  have hIpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card ι)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hcardEventR :
      (Fintype.card {s : (Σ i : ι, β i) // E s} : ℝ) ≤
        (N : ℝ) * (Fintype.card {i : ι // A i} : ℝ) := by
    exact_mod_cast hcardEvent
  rw [Nat.cast_mul]
  rw [div_le_div_iff₀ (mul_pos hNposR hIpos) hIpos]
  nlinarith

omit [Field F] [Fintype F] [DecidableEq F] in
/--
Finite fiber-counting for a sigma sample.  If every base fiber contributes at
most `N` event points, then the event probability is at most
`N * |base| / |total sample|`.
-/
theorem eventProb_sigma_event_le_mul_base_card_div_of_fiber_card_le
    {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    {E : (Σ i : ι, β i) → Prop} [DecidablePred E]
    {N : ℕ}
    (eventFiberFintype : ∀ i : ι, Fintype {b : β i // E ⟨i, b⟩})
    (hfiber :
      ∀ i : ι,
        @Fintype.card {b : β i // E ⟨i, b⟩} (eventFiberFintype i) ≤ N) :
    eventProb E ≤
      (N : ℝ) * (Fintype.card ι : ℝ) /
        (Fintype.card (Σ i : ι, β i) : ℝ) := by
  classical
  let : ∀ i : ι, Fintype {b : β i // E ⟨i, b⟩} := eventFiberFintype
  let eventByFiber :
      {s : (Σ i : ι, β i) // E s} ≃
        Σ i : ι, {b : β i // E ⟨i, b⟩} :=
    { toFun := fun s => ⟨s.1.1, ⟨s.1.2, s.2⟩⟩
      invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        intro s
        cases s
        rfl }
  have hcardEvent :
      Fintype.card {s : (Σ i : ι, β i) // E s} ≤
        N * Fintype.card ι := by
    calc
      Fintype.card {s : (Σ i : ι, β i) // E s}
          = Fintype.card (Σ i : ι, {b : β i // E ⟨i, b⟩}) :=
            Fintype.card_congr eventByFiber
      _ = ∑ i : ι, Fintype.card {b : β i // E ⟨i, b⟩} :=
            Fintype.card_sigma
      _ ≤ ∑ _i : ι, N :=
            Finset.sum_le_sum fun i _hi => hfiber i
      _ = N * Fintype.card ι := by
            simp [Finset.sum_const, Nat.mul_comm]
  have hEprob := eventProb_eq_card_subtype_div E
  rw [hEprob]
  have hcardEventR :
      (Fintype.card {s : (Σ i : ι, β i) // E s} : ℝ) ≤
        (N : ℝ) * (Fintype.card ι : ℝ) := by
    exact_mod_cast hcardEvent
  exact div_le_div_of_nonneg_right hcardEventR (Nat.cast_nonneg _)

omit [Field F] [Fintype F] [DecidableEq F] in
/--
Variable-fiber sigma counting: if every fiber has event density at most `δ`,
then the whole sigma sampler has event density at most `δ`.
-/
theorem eventProb_sigma_le_of_fiber_card_le_mul
    {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    {E : (Σ i : ι, β i) → Prop} [DecidablePred E]
    (δ : ℝ) (hδ : 0 ≤ δ)
    (eventFiberFintype : ∀ i : ι, Fintype {b : β i // E ⟨i, b⟩})
    (hfiber :
      ∀ i : ι,
        (Fintype.card {b : β i // E ⟨i, b⟩} : ℝ) ≤
          δ * (Fintype.card (β i) : ℝ)) :
    eventProb E ≤ δ := by
  classical
  let : ∀ i : ι, Fintype {b : β i // E ⟨i, b⟩} := eventFiberFintype
  let eventByFiber :
      {s : (Σ i : ι, β i) // E s} ≃
        Σ i : ι, {b : β i // E ⟨i, b⟩} :=
    { toFun := fun s => ⟨s.1.1, ⟨s.1.2, s.2⟩⟩
      invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        intro s
        cases s
        rfl }
  have hcardEventR :
      (Fintype.card {s : (Σ i : ι, β i) // E s} : ℝ) ≤
        δ * (Fintype.card (Σ i : ι, β i) : ℝ) := by
    calc
      (Fintype.card {s : (Σ i : ι, β i) // E s} : ℝ)
          = (Fintype.card (Σ i : ι, {b : β i // E ⟨i, b⟩}) : ℝ) := by
            exact_mod_cast Fintype.card_congr eventByFiber
      _ = ∑ i : ι, (Fintype.card {b : β i // E ⟨i, b⟩} : ℝ) := by
            rw [Fintype.card_sigma, Nat.cast_sum]
      _ ≤ ∑ i : ι, δ * (Fintype.card (β i) : ℝ) :=
            Finset.sum_le_sum fun i _hi => hfiber i
      _ = δ * ∑ i : ι, (Fintype.card (β i) : ℝ) := by
            rw [Finset.mul_sum]
      _ = δ * (Fintype.card (Σ i : ι, β i) : ℝ) := by
            rw [Fintype.card_sigma, Nat.cast_sum]
  by_cases htotal_zero : Fintype.card (Σ i : ι, β i) = 0
  · have _ : IsEmpty (Σ i : ι, β i) := Fintype.card_eq_zero_iff.mp htotal_zero
    rw [eventProb_eq_card_subtype_div E]
    simp [hδ]
  · have htotal_pos : (0 : ℝ) < (Fintype.card (Σ i : ι, β i) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero htotal_zero
    rw [eventProb_eq_card_subtype_div E]
    rw [div_le_iff₀ htotal_pos]
    exact hcardEventR

omit [Field F] [Fintype F] [DecidableEq F] in
/-- An event included in the conditioning space has no larger unconditional probability. -/
theorem eventProb_le_conditionalEventProb_of_imp
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {space event : Ω → Prop}
    (himp : ∀ ω : Ω, event ω → space ω) :
    eventProb event ≤ conditionalEventProb space event := by
  classical
  by_cases hspace_zero : eventProb space = 0
  · have hevent_zero : eventProb event = 0 := by
      have hle : eventProb event ≤ eventProb space :=
        Probability.eventProb_mono himp
      have hnonneg := Probability.eventProb_nonneg event
      nlinarith
    rw [hevent_zero]
    exact conditionalEventProb_nonneg space event
  · have hspace_nonneg := Probability.eventProb_nonneg space
    have hspace_pos : 0 < eventProb space := by
      exact lt_of_le_of_ne hspace_nonneg (Ne.symm hspace_zero)
    have hevent_nonneg := Probability.eventProb_nonneg event
    have hspace_le_one := Probability.eventProb_le_one space
    have hand_eq :
        eventProb (fun ω : Ω => space ω ∧ event ω) = eventProb event := by
      apply le_antisymm
      · exact Probability.eventProb_mono fun ω hω => hω.2
      · exact Probability.eventProb_mono fun ω hω => ⟨himp ω hω, hω⟩
    rw [conditionalEventProb_eq_eventProb_div space event, hand_eq]
    rw [le_div_iff₀ hspace_pos]
    nlinarith

lemma eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
    {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    [∀ a, Nonempty (β a)]
    (a₀ : α)
    (hcard : ∀ a : α, Fintype.card (β a) = Fintype.card (β a₀))
    (E : (Σ a : α, β a) → Prop) :
    eventProb E =
      Probability.avg (fun a : α => eventProb (fun b : β a => E ⟨a, b⟩)) := by
  classical
  let M := Fintype.card (β a₀)
  have hM_pos_nat : 0 < M := by
    exact Fintype.card_pos_iff.mpr inferInstance
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM_pos_nat
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hcard' : ∀ a : α, (Fintype.card (β a) : ℝ) = (M : ℝ) := by
    intro a
    exact_mod_cast hcard a
  unfold eventProb Probability.avg
  rw [Fintype.sum_sigma]
  have hden :
      (Fintype.card (Σ a : α, β a) : ℝ) =
        (Fintype.card α : ℝ) * (M : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      (∑ a : α, (Fintype.card (β a) : ℝ))
          = ∑ _a : α, (M : ℝ) := by
            apply Finset.sum_congr rfl
            intro a _ha
            exact hcard' a
      _ = (Fintype.card α : ℝ) * (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hden]
  have hfiber :
      ∀ a : α,
        (∑ b : β a, (if E ⟨a, b⟩ then (1 : ℝ) else 0)) /
            (Fintype.card (β a) : ℝ) =
          (∑ b : β a, (if E ⟨a, b⟩ then (1 : ℝ) else 0)) / (M : ℝ) := by
    intro a
    rw [hcard' a]
  simp_rw [hfiber]
  have hsum_div :
      (∑ a : α,
          (∑ b : β a, (if E ⟨a, b⟩ then (1 : ℝ) else 0)) / (M : ℝ)) =
        (∑ a : α, ∑ b : β a, (if E ⟨a, b⟩ then (1 : ℝ) else 0)) / (M : ℝ) := by
    rw [Finset.sum_div]
  rw [hsum_div]
  field_simp [hM_ne]

/-- The plane-point test at a fixed point `x`: the plane `P` through `x` accepts when queried at
`x`, read in `P`'s chosen chart. -/
def rs97PlaneSetPlanePointAcceptsAt {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (x : Fin d → F) (P : RS97PlaneSet.Through (F := F) x) : Prop :=
  rs97PlaneSetPlanePointAccepts Tpoint Tplane
    (P.1, RS97PlaneSet.coordOfPoint P.1 x P.2)

/-- Plane-point acceptance is the average over ambient points `x` of the acceptance
probability of a uniform geometric plane through `x`. -/
theorem rs97PlaneSetPlanePointAcceptProb_eq_avg_throughAcceptProb
    {d : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane =
      Probability.avg (fun x : Fin d → F =>
        eventProb (rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane x)) := by
  classical
  let : ∀ x : Fin d → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  unfold rs97PlaneSetPlanePointAcceptProb
  have hreindex := Probability.eventProb_equiv
    (RS97PlaneSet.planePointIncidenceEquiv (F := F))
    (rs97PlaneSetPlanePointAccepts Tpoint Tplane)
    (fun sample : Σ x : Fin d → F, RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane sample.1 sample.2)
    (by
      intro sample
      rcases sample with ⟨P, st⟩
      have hcoord :
          RS97PlaneSet.coordOfPoint P ((P.chart : AffPlane F d).pointAt st)
              (by
                rw [← RS97PlaneSet.chart_points P, AffPlane.mem_points]
                exact ⟨st, rfl⟩) = st :=
        (RS97Plane.pointAt_injective P.chart)
          (RS97PlaneSet.coordOfPoint_spec P ((P.chart : AffPlane F d).pointAt st)
            (by
              rw [← RS97PlaneSet.chart_points P, AffPlane.mem_points]
              exact ⟨st, rfl⟩))
      dsimp [RS97PlaneSet.planePointIncidenceEquiv,
        rs97PlaneSetPlanePointAcceptsAt, rs97PlaneSetPlanePointAccepts]
      rw [hcoord])
  rw [hreindex]
  exact eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
    (a₀ := (0 : Fin d → F))
    (fun x => RS97PlaneSet.through_card_eq (F := F) x (0 : Fin d → F))
    (fun sample : Σ x : Fin d → F, RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane sample.1 sample.2)

/-- Two independent geometric plane-point views sharing the same queried point. -/
def rs97PlaneSetSamePointDoubleAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (sample :
      Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) : Prop :=
  rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane sample.1 sample.2.1 ∧
    rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane sample.1 sample.2.2

theorem rs97PlaneSetSamePointDoubleAcceptProb_eq_avg_sq
    {d : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    eventProb (rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane) =
      Probability.avg (fun x : Fin d → F =>
        eventProb (rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane x) ^ (2 : ℕ)) := by
  classical
  let : ∀ x : Fin d → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  rw [eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
    (a₀ := (0 : Fin d → F))
    (β := fun x : Fin d → F =>
      RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x)
    (fun x => by
      rw [Fintype.card_prod, Fintype.card_prod,
        RS97PlaneSet.through_card_eq (F := F) x (0 : Fin d → F)])
    (rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane)]
  apply congrArg Probability.avg
  funext x
  exact eventProb_two_independent_success_eq_sq
    (fun P : RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane x P)

theorem sq_le_rs97PlaneSetSamePointDoubleAcceptProb_of_le_planePointAccept
    {d : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      eventProb (rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane) := by
  rw [rs97PlaneSetSamePointDoubleAcceptProb_eq_avg_sq]
  rw [rs97PlaneSetPlanePointAcceptProb_eq_avg_throughAcceptProb] at haccept
  exact sq_le_avg_sq_of_le_avg
    (fun x : Fin d → F =>
      eventProb (rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane x))
    hgamma_nonneg haccept

/-- The two geometric planes obtained from a geometric same-point double sample. -/
def rs97PlaneSetSamePointPair {d : ℕ}
    (sample :
      Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) :
    RS97PlaneSet F d × RS97PlaneSet F d :=
  (sample.2.1.1, sample.2.2.1)

/-- A same-point sampled pair is supported by some `delta`-permissible encoding. -/
def rs97PlaneSetSamePointSupportedByPermissible {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample :
      Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) : Prop :=
  rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
    (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2

/-- Same-point sampled-pair mass supported by a `delta`-permissible encoding. -/
def rs97PlaneSetSamePointSupportedByPermissibleProb {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  eventProb (rs97PlaneSetSamePointSupportedByPermissible (r := r) Tplane delta)

/-- A same-point sample is both double accepted and supported by a permissible encoding. -/
def rs97PlaneSetSamePointSupportedDoubleAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample :
      Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) : Prop :=
  rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane sample ∧
    rs97PlaneSetSamePointSupportedByPermissible (r := r) Tplane delta sample

/-- Same-point mass that is both double accepted and supported by a permissible encoding. -/
def rs97PlaneSetSamePointSupportedDoubleAcceptProb {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  eventProb (rs97PlaneSetSamePointSupportedDoubleAccepts (r := r) Tpoint Tplane delta)

/--
A same-point double-accepted sample whose two planes are not jointly supported
by a `delta`-permissible encoding.  This is the residual left after the
supported part has been bounded by point explanations; it is bounded by the
line-conditioned argument of Claims 4.7/4.8.
-/
def rs97PlaneSetSamePointUnsupportedDoubleAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample :
      Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) : Prop :=
  rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane sample ∧
    ¬ rs97PlaneSetSamePointSupportedByPermissible (r := r) Tplane delta sample

/-- Mass of the unsupported same-point double-accepted residual. -/
def rs97PlaneSetSamePointUnsupportedDoubleAcceptProb {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  eventProb (rs97PlaneSetSamePointUnsupportedDoubleAccepts (r := r) Tpoint Tplane delta)

/--
The queried point is explained by some `delta`-permissible encoding for the
plane table.
-/
def rs97PlaneSetPointExplainedByPermissible {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (x : Fin d → F) : Prop :=
  ∃ g : RS97Encoding F d r,
    rs97PlaneSetTPermissible Tplane delta g ∧
      Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F)

/-- Point mass explained by `delta`-permissible encodings. -/
def rs97PlaneSetPointExplainedByPermissibleProb {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  eventProb (rs97PlaneSetPointExplainedByPermissible (r := r) Tpoint Tplane delta)

/--
A plane-point sample is accepted through a fixed `delta`-permissible global
encoding `g`: the sample accepts, `g` is permissible for the plane table, and
the sampled plane is one of the planes explained by `g`.
-/
def rs97PlaneSetPlanePointAcceptedByEncoding {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r)
    (sample : RS97PlaneSet F d × (Fin 2 → F)) : Prop :=
  rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
    rs97PlaneSetTPermissible Tplane delta g ∧
      sample.1.restrictsTo Tplane g

/-- Accepted plane-point mass carried by a fixed permissible encoding. -/
def rs97PlaneSetPlanePointAcceptedByEncodingProb {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) : ℝ :=
  eventProb (rs97PlaneSetPlanePointAcceptedByEncoding (r := r) Tpoint Tplane delta g)

/--
A plane-point sample is accepted and its sampled plane has at least one
`delta`-permissible global explanation.
-/
def rs97PlaneSetPlanePointSupportedAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : RS97PlaneSet F d × (Fin 2 → F)) : Prop :=
  ∃ g : RS97Encoding F d r,
    rs97PlaneSetPlanePointAcceptedByEncoding (r := r) Tpoint Tplane delta g sample

/-- Accepted plane-point mass whose plane has a permissible global explanation. -/
def rs97PlaneSetPlanePointSupportedAcceptProb {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  eventProb (rs97PlaneSetPlanePointSupportedAccepts (r := r) Tpoint Tplane delta)

/--
An accepting plane-point sample whose plane is not itself explained by any
`delta`-permissible global encoding.
-/
def rs97PlaneSetPlanePointBadAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : RS97PlaneSet F d × (Fin 2 → F)) : Prop :=
  rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
    ¬ ∃ g : RS97Encoding F d r,
      rs97PlaneSetTPermissible Tplane delta g ∧ sample.1.restrictsTo Tplane g

/-- Bad accepting mass for the geometric plane-point sampler. -/
def rs97PlaneSetPlanePointBadAcceptProb {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  eventProb (rs97PlaneSetPlanePointBadAccepts (r := r) Tpoint Tplane delta)

theorem rs97PlaneSetPlanePointAcceptedByEncoding_imp_pointAgreement {d r : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {g : RS97Encoding F d r} {sample : RS97PlaneSet F d × (Fin 2 → F)}
    (hsample :
      rs97PlaneSetPlanePointAcceptedByEncoding (r := r) Tpoint Tplane delta g sample) :
    Tpoint ((sample.1.chart : AffPlane F d).pointAt sample.2) =
      MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
        (g : MvPolynomial (Fin d) F) :=
  (rs97PlaneSetPlanePointAccepts_iff_pointAgreement_of_restrictsTo
    hsample.2.2).mp hsample.1

/--
Accepted mass carried by a fixed encoding is point-table agreement mass for
that encoding.
-/
theorem rs97PlaneSetPlanePointAcceptedByEncodingProb_le_pointAgreementFraction
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) :
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g ≤
      pointAgreementFraction Tpoint g := by
  calc
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g
        ≤ eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
            Tpoint ((sample.1.chart : AffPlane F d).pointAt sample.2) =
              MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
                (g : MvPolynomial (Fin d) F)) := by
          refine Probability.eventProb_mono ?_
          intro sample hsample
          exact rs97PlaneSetPlanePointAcceptedByEncoding_imp_pointAgreement hsample
    _ = pointAgreementFraction Tpoint g :=
      rs97PlaneSetPlanePointAgreementSampleProb_eq_pointAgreementFraction Tpoint g

/-- Accepted mass carried by `g` is bounded by the plane support of `g`. -/
theorem rs97PlaneSetPlanePointAcceptedByEncodingProb_le_encodingSupportFraction
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) :
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g ≤
      rs97PlaneSetEncodingSupportFraction Tplane g := by
  calc
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g
        ≤ eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
            sample.1.restrictsTo Tplane g) := by
          refine Probability.eventProb_mono ?_
          intro sample hsample
          exact hsample.2.2
    _ = rs97PlaneSetEncodingSupportFraction Tplane g :=
      rs97PlaneSetPlanePointSupportSampleProb_eq_encodingSupportFraction Tplane g

/-- Accepted mass carried by `g` is bounded by total plane-point acceptance. -/
theorem rs97PlaneSetPlanePointAcceptedByEncodingProb_le_acceptProb
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) :
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g ≤
      rs97PlaneSetPlanePointAcceptProb Tpoint Tplane := by
  unfold rs97PlaneSetPlanePointAcceptedByEncodingProb rs97PlaneSetPlanePointAcceptProb
  exact Probability.eventProb_mono
    (fun sample hsample =>
      (hsample :
        rs97PlaneSetPlanePointAcceptedByEncoding (r := r) Tpoint Tplane delta g sample).1)

/--
The generic finite union bound for accepted mass supported by some permissible
encoding.  On its own it loses a factor proportional to the number of permissible
encodings.
-/
theorem rs97PlaneSetPlanePointSupportedAcceptProb_le_sum_acceptedByEncodingProb
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta ≤
      ∑ g : RS97Encoding F d r,
        rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g := by
  unfold rs97PlaneSetPlanePointSupportedAcceptProb
    rs97PlaneSetPlanePointSupportedAccepts
    rs97PlaneSetPlanePointAcceptedByEncodingProb
  exact Probability.eventProb_exists_le_sum
    (Ω := RS97PlaneSet F d × (Fin 2 → F))
    (ι := RS97Encoding F d r)
    (fun g sample =>
      rs97PlaneSetPlanePointAcceptedByEncoding (r := r) Tpoint Tplane delta g sample)

/-- Plane-point acceptance splits into supported accepted samples and bad accepted samples. -/
theorem rs97PlaneSetPlanePointAcceptProb_le_supportedAcceptProb_add_badAcceptProb
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta +
        rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta := by
  classical
  have hcover := Probability.eventProb_union3_le
    (Bad := rs97PlaneSetPlanePointAccepts Tpoint Tplane)
    (A := rs97PlaneSetPlanePointSupportedAccepts (r := r) Tpoint Tplane delta)
    (B := rs97PlaneSetPlanePointBadAccepts (r := r) Tpoint Tplane delta)
    (C := fun _sample : RS97PlaneSet F d × (Fin 2 → F) => False)
    (by
      intro sample hsample
      by_cases hgood :
          ∃ g : RS97Encoding F d r,
            rs97PlaneSetTPermissible Tplane delta g ∧ sample.1.restrictsTo Tplane g
      · rcases hgood with ⟨g, hgperm, hgP⟩
        exact Or.inl ⟨g, hsample, hgperm, hgP⟩
      · exact Or.inr (Or.inl ⟨hsample, hgood⟩))
  rw [Probability.eventProb_false] at hcover
  unfold rs97PlaneSetPlanePointAcceptProb
    rs97PlaneSetPlanePointSupportedAcceptProb
    rs97PlaneSetPlanePointBadAcceptProb
  nlinarith

/--
Supported accepted samples project to points explained by permissible encodings.
This is linear in the plane-point sample; no same-point resampling is used.
-/
theorem rs97PlaneSetPlanePointSupportedAcceptProb_le_pointExplainedByPermissibleProb
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta ≤
      rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta := by
  calc
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta
        ≤ eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
            rs97PlaneSetPointExplainedByPermissible (r := r) Tpoint Tplane delta
              ((sample.1.chart : AffPlane F d).pointAt sample.2)) := by
          refine Probability.eventProb_mono ?_
          intro sample hsample
          rcases hsample with ⟨g, hg⟩
          exact ⟨g, hg.2.1,
            rs97PlaneSetPlanePointAcceptedByEncoding_imp_pointAgreement hg⟩
    _ = rs97PlaneSetPointExplainedByPermissibleProb
          (r := r) Tpoint Tplane delta := by
        exact RS97PlaneSet.planePointSample_pointAt_eventProb_eq
          (F := F)
          (rs97PlaneSetPointExplainedByPermissible
            (r := r) Tpoint Tplane delta)

/--
The same bad-accept event in a fixed point fiber: the sampled plane through `x`
accepts at `x`, but has no `delta`-permissible global explanation.
-/
def rs97PlaneSetPlanePointBadAcceptsAt {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (x : Fin d → F) (P : RS97PlaneSet.Through (F := F) x) : Prop :=
  rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane x P ∧
    ¬ ∃ g : RS97Encoding F d r,
      rs97PlaneSetTPermissible Tplane delta g ∧ P.1.restrictsTo Tplane g

/--
Two independent bad accepting views through the same point.  This is the
single-bad event squared inside each point fiber, as in Ppcp49 Claim 4.8.
-/
def rs97PlaneSetSamePointDoubleBadAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample :
      Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) : Prop :=
  rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta sample.1 sample.2.1 ∧
    rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta sample.1 sample.2.2

/-- Double-bad accepting mass in the geometric same-point sampler. -/
def rs97PlaneSetSamePointDoubleBadAcceptProb {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) : ℝ :=
  eventProb (rs97PlaneSetSamePointDoubleBadAccepts (r := r) Tpoint Tplane delta)

/--
The bad-accept mass reindexed by the queried point.  This is the single-event
side of the Claim-4.8 square-root argument.
-/
theorem rs97PlaneSetPlanePointBadAcceptProb_eq_avg_badAcceptsAt
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta =
      Probability.avg (fun x : Fin d → F =>
        eventProb (rs97PlaneSetPlanePointBadAcceptsAt
          (r := r) Tpoint Tplane delta x)) := by
  classical
  let : ∀ x : Fin d → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  unfold rs97PlaneSetPlanePointBadAcceptProb
  have hreindex := Probability.eventProb_equiv
    (RS97PlaneSet.planePointIncidenceEquiv (F := F))
    (rs97PlaneSetPlanePointBadAccepts (r := r) Tpoint Tplane delta)
    (fun sample : Σ x : Fin d → F, RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta sample.1 sample.2)
    (by
      intro sample
      rcases sample with ⟨P, st⟩
      have hcoord :
          RS97PlaneSet.coordOfPoint P ((P.chart : AffPlane F d).pointAt st)
              (by
                rw [← RS97PlaneSet.chart_points P, AffPlane.mem_points]
                exact ⟨st, rfl⟩) = st :=
        (RS97Plane.pointAt_injective P.chart)
          (RS97PlaneSet.coordOfPoint_spec P ((P.chart : AffPlane F d).pointAt st)
            (by
              rw [← RS97PlaneSet.chart_points P, AffPlane.mem_points]
              exact ⟨st, rfl⟩))
      simp [RS97PlaneSet.planePointIncidenceEquiv,
        rs97PlaneSetPlanePointBadAccepts, rs97PlaneSetPlanePointBadAcceptsAt,
        rs97PlaneSetPlanePointAcceptsAt, rs97PlaneSetPlanePointAccepts, hcoord])
  rw [hreindex]
  exact eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
    (a₀ := (0 : Fin d → F))
    (fun x => RS97PlaneSet.through_card_eq (F := F) x (0 : Fin d → F))
    (fun sample : Σ x : Fin d → F, RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta sample.1 sample.2)

/--
The double-bad same-point sampler is the average over points of the square of
the bad-accept fiber probability.
-/
theorem rs97PlaneSetSamePointDoubleBadAcceptProb_eq_avg_sq
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetSamePointDoubleBadAcceptProb (r := r) Tpoint Tplane delta =
      Probability.avg (fun x : Fin d → F =>
        eventProb (rs97PlaneSetPlanePointBadAcceptsAt
          (r := r) Tpoint Tplane delta x) ^ (2 : ℕ)) := by
  classical
  let : ∀ x : Fin d → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  rw [rs97PlaneSetSamePointDoubleBadAcceptProb,
    eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
      (a₀ := (0 : Fin d → F))
      (β := fun x : Fin d → F =>
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x)
      (fun x => by
        rw [Fintype.card_prod, Fintype.card_prod,
          RS97PlaneSet.through_card_eq (F := F) x (0 : Fin d → F)])
      (rs97PlaneSetSamePointDoubleBadAccepts (r := r) Tpoint Tplane delta)]
  apply congrArg Probability.avg
  funext x
  exact eventProb_two_independent_success_eq_sq
    (fun P : RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta x P)

/--
Squaring the single bad-accept mass is dominated by the double-bad same-point
mass.  This Cauchy/Jensen step means only the bad residual, not the whole
plane-point acceptance probability, gets squared.
-/
theorem sq_rs97PlaneSetPlanePointBadAcceptProb_le_samePointDoubleBadAcceptProb
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta ^ (2 : ℕ) ≤
      rs97PlaneSetSamePointDoubleBadAcceptProb (r := r) Tpoint Tplane delta := by
  classical
  let Z : (Fin d → F) → ℝ := fun x =>
    eventProb (rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta x)
  have hbad_nonneg :
      0 ≤ rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta := by
    unfold rs97PlaneSetPlanePointBadAcceptProb
    exact Probability.eventProb_nonneg _
  have hbad_avg :
      rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta ≤ Probability.avg Z := by
    rw [rs97PlaneSetPlanePointBadAcceptProb_eq_avg_badAcceptsAt]
  have hsq := sq_le_avg_sq_of_le_avg Z hbad_nonneg hbad_avg
  rw [rs97PlaneSetSamePointDoubleBadAcceptProb_eq_avg_sq]
  exact hsq

/--
Square-root form of the dimension-free bad-accept Jensen step: the mass of
bad accepting plane-point samples is bounded by the square root of the
same-point double-bad mass.
-/
theorem rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_samePointDoubleBadAcceptProb
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta ≤
      Real.sqrt
        (rs97PlaneSetSamePointDoubleBadAcceptProb (r := r) Tpoint Tplane delta) :=
  Real.le_sqrt_of_sq_le
    (sq_rs97PlaneSetPlanePointBadAcceptProb_le_samePointDoubleBadAcceptProb
      (r := r) Tpoint Tplane delta)

/--
A supported double-accepted same-point sample gives a point-table explanation at the sampled
point.
-/
theorem rs97PlaneSetSamePointSupportedDoubleAccepts_imp_pointExplainedByPermissible
    {d r : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {sample :
      Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    (hsample :
      rs97PlaneSetSamePointSupportedDoubleAccepts (r := r) Tpoint Tplane delta sample) :
    rs97PlaneSetPointExplainedByPermissible (r := r) Tpoint Tplane delta sample.1 := by
  classical
  rcases sample with ⟨x, P, Q⟩
  rcases hsample with ⟨haccept, hsupport⟩
  rcases hsupport with ⟨g, hgperm, hP, _hQ⟩
  refine ⟨g, hgperm, ?_⟩
  have hpoint :=
    (rs97PlaneSetPlanePointAccepts_iff_pointAgreement_of_restrictsTo
      (sample := (P.1, RS97PlaneSet.coordOfPoint P.1 x P.2)) hP).mp haccept.1
  have hcoord :=
    RS97PlaneSet.coordOfPoint_spec P.1 x P.2
  simpa [hcoord] using hpoint

/--
Pushing supported double-accepted mass through the sampled point marginal gives
only points explained by permissible encodings.
-/
theorem eventProb_rs97PlaneSetSamePointSupportedDoubleAccept_le_pointExplainedByPermissible
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetSamePointSupportedDoubleAcceptProb (r := r) Tpoint Tplane delta ≤
      rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta := by
  classical
  let : ∀ x : Fin d → F,
      Nonempty (RS97PlaneSet.Through (F := F) x ×
        RS97PlaneSet.Through (F := F) x) :=
    fun x => ⟨(RS97PlaneSet.through_nonempty (F := F) x).some,
      (RS97PlaneSet.through_nonempty (F := F) x).some⟩
  rw [rs97PlaneSetSamePointSupportedDoubleAcceptProb,
    eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
      (a₀ := (0 : Fin d → F))
      (β := fun x : Fin d → F =>
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x)
      (fun x => by
        rw [Fintype.card_prod, Fintype.card_prod,
          RS97PlaneSet.through_card_eq (F := F) x (0 : Fin d → F)])
      (rs97PlaneSetSamePointSupportedDoubleAccepts (r := r) Tpoint Tplane delta)]
  change Probability.avg (fun x : Fin d → F =>
      eventProb (fun pair :
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          rs97PlaneSetSamePointSupportedDoubleAccepts (r := r) Tpoint Tplane delta
            ⟨x, pair⟩)) ≤
    Probability.avg (fun x : Fin d → F =>
      if rs97PlaneSetPointExplainedByPermissible (r := r) Tpoint Tplane delta x then
        (1 : ℝ)
      else
        0)
  apply Probability.avg_le_avg'
  intro x
  by_cases hx :
      rs97PlaneSetPointExplainedByPermissible (r := r) Tpoint Tplane delta x
  · have hle_one :
        eventProb (fun pair :
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          rs97PlaneSetSamePointSupportedDoubleAccepts (r := r) Tpoint Tplane delta
            ⟨x, pair⟩) ≤ 1 :=
      Probability.eventProb_le_one _
    simpa [hx] using hle_one
  · have hfalse :
        (fun pair :
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          rs97PlaneSetSamePointSupportedDoubleAccepts (r := r) Tpoint Tplane delta
            ⟨x, pair⟩) = fun _pair => False := by
      funext pair
      apply propext
      constructor
      · intro hpair
        exact False.elim
          (hx
            (rs97PlaneSetSamePointSupportedDoubleAccepts_imp_pointExplainedByPermissible
              (sample := ⟨x, pair⟩) hpair))
      · intro hpair
        exact False.elim hpair
    rw [hfalse, Probability.eventProb_false]
    simp [hx]

/--
Same-point double acceptance splits into the jointly supported part and the
explicit unsupported residual.  This is a pure event decomposition, independent
of any incidence geometry.
-/
theorem rs97PlaneSetSamePointDoubleAcceptProb_le_supportedDoubleAccept_add_unsupported
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane) ≤
      rs97PlaneSetSamePointSupportedDoubleAcceptProb (r := r) Tpoint Tplane delta +
        rs97PlaneSetSamePointUnsupportedDoubleAcceptProb (r := r) Tpoint Tplane delta := by
  classical
  let Supported :
      (Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) → Prop :=
    rs97PlaneSetSamePointSupportedDoubleAccepts (r := r) Tpoint Tplane delta
  let Unsupported :
      (Σ x : Fin d → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) → Prop :=
    rs97PlaneSetSamePointUnsupportedDoubleAccepts (r := r) Tpoint Tplane delta
  have hcover :
      ∀ sample,
        rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane sample →
          Supported sample ∨ Unsupported sample := by
    intro sample hsample
    by_cases hsupport :
        rs97PlaneSetSamePointSupportedByPermissible (r := r) Tplane delta sample
    · exact Or.inl ⟨hsample, hsupport⟩
    · exact Or.inr ⟨hsample, hsupport⟩
  calc
    eventProb (rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane)
        ≤ eventProb (fun sample => Supported sample ∨ Unsupported sample) :=
          Probability.eventProb_mono hcover
    _ ≤ eventProb Supported + eventProb Unsupported :=
          Probability.eventProb_or_le Supported Unsupported

/--
Same-point decomposition in every dimension. If `0 ≤ gamma` and the plane-point acceptance
mass is at least `gamma`, then `gamma ^ 2` is bounded by the point mass explained by
`delta`-permissible encodings plus the unsupported same-point double-accept residual.
-/
theorem sq_le_rs97PlaneSetPointExplainedByPermissible_add_unsupportedDoubleAccept
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) {gamma : ℝ}
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta +
        rs97PlaneSetSamePointUnsupportedDoubleAcceptProb (r := r) Tpoint Tplane delta := by
  have hsq :=
    sq_le_rs97PlaneSetSamePointDoubleAcceptProb_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  have hsplit :=
    rs97PlaneSetSamePointDoubleAcceptProb_le_supportedDoubleAccept_add_unsupported
      (r := r) Tpoint Tplane delta
  have hpush :=
    eventProb_rs97PlaneSetSamePointSupportedDoubleAccept_le_pointExplainedByPermissible
      (r := r) Tpoint Tplane delta
  nlinarith

namespace RS97PlaneSet

/-! ### The line-conditioned sampler of Claims 4.7/4.8 -/

/-- Double acceptance for the line-conditioned sampler. -/
def lineConditionedDoubleAccepts {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane
      (lineConditionedPoint (F := F) sample)
      ⟨lineConditionedLeftPlane (F := F) sample,
        lineConditionedPoint_mem_left (F := F) sample⟩ ∧
    rs97PlaneSetPlanePointAcceptsAt Tpoint Tplane
      (lineConditionedPoint (F := F) sample)
      ⟨lineConditionedRightPlane (F := F) sample,
        lineConditionedPoint_mem_right (F := F) sample⟩

/-- The left plane chart coordinate of a point on the selected line. -/
noncomputable def lineConditionedLeftCoordOnLine {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) (t : F) :
    Fin 2 → F :=
  coordOfPoint (lineConditionedLeftPlane (F := F) sample)
    (((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t)
    (linePoint_mem_of_containsLine
      (F := F) (lineConditionedLeftThroughLine (F := F) sample).2 t)

/-- The right plane chart coordinate of a point on the selected line. -/
noncomputable def lineConditionedRightCoordOnLine {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) (t : F) :
    Fin 2 → F :=
  coordOfPoint (lineConditionedRightPlane (F := F) sample)
    (((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t)
    (linePoint_mem_of_containsLine
      (F := F) (lineConditionedRightThroughLine (F := F) sample).2 t)

/-- The left plane chart coordinate of the sampled point. -/
noncomputable def lineConditionedLeftCoordAtPoint {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    Fin 2 → F :=
  coordOfPoint (lineConditionedLeftPlane (F := F) sample)
    (lineConditionedPoint (F := F) sample)
    (lineConditionedPoint_mem_left (F := F) sample)

/-- The right plane chart coordinate of the sampled point. -/
noncomputable def lineConditionedRightCoordAtPoint {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    Fin 2 → F :=
  coordOfPoint (lineConditionedRightPlane (F := F) sample)
    (lineConditionedPoint (F := F) sample)
    (lineConditionedPoint_mem_right (F := F) sample)

/-- At the sampled line parameter, the left line-coordinate and point-coordinate agree. -/
theorem lineConditionedLeftCoordOnLine_param_eq {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedLeftCoordOnLine (F := F) sample
        (lineConditionedParam (F := F) sample) =
      lineConditionedLeftCoordAtPoint (F := F) sample := by
  apply RS97Plane.pointAt_injective (lineConditionedLeftPlane (F := F) sample).chart
  simp [lineConditionedLeftCoordOnLine, lineConditionedLeftCoordAtPoint,
    lineConditionedPoint]

/-- At the sampled line parameter, the right line-coordinate and point-coordinate agree. -/
theorem lineConditionedRightCoordOnLine_param_eq {d : ℕ}
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedRightCoordOnLine (F := F) sample
        (lineConditionedParam (F := F) sample) =
      lineConditionedRightCoordAtPoint (F := F) sample := by
  apply RS97Plane.pointAt_injective (lineConditionedRightPlane (F := F) sample).chart
  simp [lineConditionedRightCoordOnLine, lineConditionedRightCoordAtPoint,
    lineConditionedPoint]

/-- The two sampled plane entries agree along the selected line. -/
def lineConditionedPlanesAgreeOnLine {d : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  ∀ t : F,
    MvPolynomial.eval (lineConditionedLeftCoordOnLine (F := F) sample t)
        (Tplane (lineConditionedLeftPlane (F := F) sample)) =
      MvPolynomial.eval (lineConditionedRightCoordOnLine (F := F) sample t)
        (Tplane (lineConditionedRightPlane (F := F) sample))

/-- The selected-line analogue of Lemma 4.6's bad event. -/
def lineConditionedSelectedLineImpermissible {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  lineConditionedPlanesAgreeOnLine Tplane sample ∧
    ¬ lineConditionedSupportedByPermissible (r := r) Tplane delta sample

/-- The literal Claim 4.7 selected-line bad event: the two plane entries agree
on the selected line, but they are not both individually planewise
`delta`-permissible. -/
def lineConditionedSelectedLineNotBothPlanewise {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  lineConditionedPlanesAgreeOnLine Tplane sample ∧
    ¬ (rs97PlaneSetPlanewisePermissible (r := r) Tplane delta
        (lineConditionedLeftPlane (F := F) sample) ∧
      rs97PlaneSetPlanewisePermissible (r := r) Tplane delta
        (lineConditionedRightPlane (F := F) sample))

/--
The Claim 4.7 residual: the two restrictions to the selected line are not
identical, but they collide at the sampled point on that line.
-/
def lineConditionedDisagreeingLinePointCollision {d : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  ¬ lineConditionedPlanesAgreeOnLine Tplane sample ∧
    MvPolynomial.eval (lineConditionedLeftCoordAtPoint (F := F) sample)
        (Tplane (lineConditionedLeftPlane (F := F) sample)) =
      MvPolynomial.eval (lineConditionedRightCoordAtPoint (F := F) sample)
        (Tplane (lineConditionedRightPlane (F := F) sample))

/-- The literal Claim 4.7 point-comparison event: the two sampled plane
entries agree at the sampled point, but are not both planewise permissible. -/
def lineConditionedPointAgreeNotBothPlanewise {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  MvPolynomial.eval (lineConditionedLeftCoordAtPoint (F := F) sample)
      (Tplane (lineConditionedLeftPlane (F := F) sample)) =
    MvPolynomial.eval (lineConditionedRightCoordAtPoint (F := F) sample)
      (Tplane (lineConditionedRightPlane (F := F) sample)) ∧
    ¬ (rs97PlaneSetPlanewisePermissible (r := r) Tplane delta
        (lineConditionedLeftPlane (F := F) sample) ∧
      rs97PlaneSetPlanewisePermissible (r := r) Tplane delta
        (lineConditionedRightPlane (F := F) sample))

/-- Double acceptance forces the two sampled plane entries to agree at the queried point. -/
theorem lineConditionedDoubleAccepts_agreeAtPoint {d : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (haccept : lineConditionedDoubleAccepts Tpoint Tplane sample) :
    MvPolynomial.eval (lineConditionedLeftCoordAtPoint (F := F) sample)
        (Tplane (lineConditionedLeftPlane (F := F) sample)) =
      MvPolynomial.eval (lineConditionedRightCoordAtPoint (F := F) sample)
        (Tplane (lineConditionedRightPlane (F := F) sample)) := by
  have hleft :
      MvPolynomial.eval (lineConditionedLeftCoordAtPoint (F := F) sample)
          (Tplane (lineConditionedLeftPlane (F := F) sample)) =
        Tpoint (lineConditionedPoint (F := F) sample) := by
    simpa [lineConditionedDoubleAccepts, lineConditionedLeftCoordAtPoint,
      rs97PlaneSetPlanePointAcceptsAt, rs97PlaneSetPlanePointAccepts,
      coordOfPoint_spec] using haccept.1
  have hright :
      MvPolynomial.eval (lineConditionedRightCoordAtPoint (F := F) sample)
          (Tplane (lineConditionedRightPlane (F := F) sample)) =
        Tpoint (lineConditionedPoint (F := F) sample) := by
    simpa [lineConditionedDoubleAccepts, lineConditionedRightCoordAtPoint,
      rs97PlaneSetPlanePointAcceptsAt, rs97PlaneSetPlanePointAccepts,
      coordOfPoint_spec] using haccept.2
  exact hleft.trans hright.symm

/-- Line-conditioned double acceptance on a pair supported by a permissible encoding. -/
def lineConditionedSupportedDoubleAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  lineConditionedDoubleAccepts Tpoint Tplane sample ∧
    lineConditionedSupportedByPermissible (r := r) Tplane delta sample

/-- Line-conditioned double acceptance not supported by a permissible encoding. -/
def lineConditionedUnsupportedDoubleAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  lineConditionedDoubleAccepts Tpoint Tplane sample ∧
    ¬ lineConditionedSupportedByPermissible (r := r) Tplane delta sample

/--
The left single-view bad event in the line-conditioned sampler of Claim 4.8: the left plane
accepts at the sampled point, but the plane has no `delta`-permissible global explanation.
-/
def lineConditionedLeftBadAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta
    (lineConditionedPoint (F := F) sample)
    ⟨lineConditionedLeftPlane (F := F) sample,
      lineConditionedPoint_mem_left (F := F) sample⟩

/--
The right single-view bad event in the line-conditioned sampler of Claim 4.8.
-/
def lineConditionedRightBadAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  rs97PlaneSetPlanePointBadAcceptsAt (r := r) Tpoint Tplane delta
    (lineConditionedPoint (F := F) sample)
    ⟨lineConditionedRightPlane (F := F) sample,
      lineConditionedPoint_mem_right (F := F) sample⟩

/--
The left line-conditioned bad event is exactly the ordinary plane-point bad
event after applying the left-view sampler projection.
-/
theorem lineConditionedLeftBadAccepts_iff_planePointBadAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedLeftBadAccepts (r := r) Tpoint Tplane delta sample ↔
      rs97PlaneSetPlanePointBadAccepts (r := r) Tpoint Tplane delta
        (lineConditionedLeftPlanePointSample (F := F) sample) := by
  simp [lineConditionedLeftBadAccepts, lineConditionedLeftPlanePointSample,
    rs97PlaneSetPlanePointBadAcceptsAt, rs97PlaneSetPlanePointAcceptsAt,
    rs97PlaneSetPlanePointBadAccepts]

/--
The right line-conditioned bad event is exactly the ordinary plane-point bad
event after applying the right-view sampler projection.
-/
theorem lineConditionedRightBadAccepts_iff_planePointBadAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedRightBadAccepts (r := r) Tpoint Tplane delta sample ↔
      rs97PlaneSetPlanePointBadAccepts (r := r) Tpoint Tplane delta
        (lineConditionedRightPlanePointSample (F := F) sample) := by
  simp [lineConditionedRightBadAccepts, lineConditionedRightPlanePointSample,
    rs97PlaneSetPlanePointBadAcceptsAt, rs97PlaneSetPlanePointAcceptsAt,
    rs97PlaneSetPlanePointBadAccepts]

/-- Probability form of the left-view bad-event pullback identity. -/
theorem eventProb_lineConditionedLeftBadAccepts_eq_planePointBadAccepts_pullback
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedLeftBadAccepts (F := F) (r := r) Tpoint Tplane delta) =
      eventProb (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
        rs97PlaneSetPlanePointBadAccepts (r := r) Tpoint Tplane delta
          (lineConditionedLeftPlanePointSample (F := F) sample)) := by
  exact congrArg eventProb (funext fun sample =>
    propext (lineConditionedLeftBadAccepts_iff_planePointBadAccepts
      (F := F) (r := r) Tpoint Tplane delta sample))

/-- Probability form of the right-view bad-event pullback identity. -/
theorem eventProb_lineConditionedRightBadAccepts_eq_planePointBadAccepts_pullback
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedRightBadAccepts (F := F) (r := r) Tpoint Tplane delta) =
      eventProb (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
        rs97PlaneSetPlanePointBadAccepts (r := r) Tpoint Tplane delta
          (lineConditionedRightPlanePointSample (F := F) sample)) := by
  exact congrArg eventProb (funext fun sample =>
    propext (lineConditionedRightBadAccepts_iff_planePointBadAccepts
      (F := F) (r := r) Tpoint Tplane delta sample))

/-- There is at least one plane in every ambient dimension at least `3`. -/
theorem nonempty_dimGe3 {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (RS97PlaneSet F (n + 1)) := by
  classical
  rcases RS97LineSet.nonempty_succ (F := F) n with ⟨L⟩
  have hcard :
      Fintype.card F ≤ Fintype.card (ThroughLine (F := F) L) :=
    throughLine_card_ge_card_dimGe3 (F := F) hn L
  have hFpos : 0 < Fintype.card F :=
    Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  rcases Fintype.card_pos_iff.mp (lt_of_lt_of_le hFpos hcard) with ⟨P⟩
  exact ⟨P.1⟩

/--
Claim 4.8 sampler marginal for the paper's change of variables.

For ambient dimension at least `3`, the left view of the shared-line sampler
`(y, ell, P, P')`, where `ell` is a random line through `y` and `P, P'` are
independent random planes through `ell`, has the same distribution as the
ordinary sampler that chooses a random plane `P` and then a random point of
`P`.  This is the finite-geometry counting statement behind the sentence in
Ppcp49, Claim 4.8, that "to obtain the claim it is enough" to prove the
bound in the changed variables.

The proof uses the positive, target-independent fiber cardinality of
`lineConditionedLeftPlanePointSample` and applies the constant-fiber probability
identity.  The fiber count combines lines through a point in a plane with the
constant number of planes containing a line.
-/
theorem eventProb_lineConditionedLeftPlanePointSample_eq_planePoint_dimGe3
    {n : ℕ} (hn : 2 ≤ n)
    (E : RS97PlaneSet F (n + 1) × (Fin 2 → F) → Prop) :
    eventProb (fun sample : LineConditionedPointPlanePairSample (F := F) (d := n + 1) =>
      E (lineConditionedLeftPlanePointSample (F := F) sample)) =
      eventProb E := by
  classical
  let : Nonempty (RS97PlaneSet F (n + 1)) := nonempty_dimGe3 (F := F) hn
  let target0 : RS97PlaneSet F (n + 1) × (Fin 2 → F) :=
    (Classical.choice (inferInstance : Nonempty (RS97PlaneSet F (n + 1))), 0)
  let fiberCard : ℕ :=
    Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target0)
  have hfiber_pos : 0 < fiberCard := by
    change 0 < Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target0)
    exact lineConditionedLeftPlanePointSample_fiber_card_pos (F := F) target0
  have hfiber :
      ∀ target : RS97PlaneSet F (n + 1) × (Fin 2 → F),
        Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target) =
          fiberCard := by
    intro target
    change Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target) =
      Fintype.card (LineConditionedLeftPlanePointFiber (F := F) target0)
    exact lineConditionedLeftPlanePointSample_fiber_card_eq (F := F) target0 target
  exact eventProb_comp_eq_of_fiber_card_const_pos
    (f := lineConditionedLeftPlanePointSample (F := F)
      (d := n + 1))
    (P := E) hfiber_pos hfiber

/--
The Claim 4.8 double-bad event for the shared-line sampler: both independently
sampled planes through the selected line are individually bad at the sampled
point.
-/
def lineConditionedDoubleBadAccepts {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  lineConditionedLeftBadAccepts (r := r) Tpoint Tplane delta sample ∧
    lineConditionedRightBadAccepts (r := r) Tpoint Tplane delta sample

/--
If both line-conditioned views are individually bad, then the two plane entries
agree at the sampled point and are not both planewise permissible.  This is the
step of Claim 4.8 that reduces it to the literal Claim 4.7 event.
-/
theorem lineConditionedDoubleBadAccepts_imp_pointAgreeNotBothPlanewise
    {d r : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hsample :
      lineConditionedDoubleBadAccepts (r := r) Tpoint Tplane delta sample) :
    lineConditionedPointAgreeNotBothPlanewise (r := r) Tplane delta sample := by
  refine ⟨?_, ?_⟩
  · exact lineConditionedDoubleAccepts_agreeAtPoint ⟨hsample.1.1, hsample.2.1⟩
  · intro hboth
    exact hsample.1.2 hboth.1

/-- Probability form of the double-bad to literal Claim 4.7 inclusion. -/
theorem eventProb_lineConditionedDoubleBadAccept_le_pointAgreeNotBothPlanewise
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedDoubleBadAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb (lineConditionedPointAgreeNotBothPlanewise (F := F) (r := r)
        Tplane delta) :=
  Probability.eventProb_mono fun sample hsample =>
    lineConditionedDoubleBadAccepts_imp_pointAgreeNotBothPlanewise
      (F := F) (sample := sample) hsample

/--
If both line-conditioned views are individually bad, then the pair is an
unsupported double-accept sample.  This is the step of Claim 4.8 that reduces it
to the Claim 4.7/Lemma 4.6 two-plane bound.
-/
theorem lineConditionedDoubleBadAccepts_imp_unsupportedDoubleAccepts
    {d r : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hsample :
      lineConditionedDoubleBadAccepts (r := r) Tpoint Tplane delta sample) :
    lineConditionedUnsupportedDoubleAccepts (r := r) Tpoint Tplane delta sample := by
  refine ⟨?_, ?_⟩
  · exact ⟨hsample.1.1, hsample.2.1⟩
  · intro hsupport
    rcases hsupport with ⟨g, hgperm, hleft, _hright⟩
    exact hsample.1.2 ⟨g, hgperm, hleft⟩

/--
Probability form of the double-bad to unsupported-double inclusion for the
line-conditioned sampler.
-/
theorem eventProb_lineConditionedDoubleBadAccept_le_unsupportedDoubleAccept
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedDoubleBadAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) :=
  Probability.eventProb_mono fun sample hsample =>
    lineConditionedDoubleBadAccepts_imp_unsupportedDoubleAccepts
      (F := F) (sample := sample) hsample

/--
Claim 4.7 event inclusion for the selected-line sampler: an unsupported
double point-accept sample either is already bad for selected-line agreement,
or the two distinct line restrictions collide at the sampled point.
-/
theorem lineConditionedUnsupportedDoubleAccepts_imp_selectedLineImpermissible_or_collision
    {d r : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hsample :
      lineConditionedUnsupportedDoubleAccepts (r := r) Tpoint Tplane delta sample) :
    lineConditionedSelectedLineImpermissible (r := r) Tplane delta sample ∨
      lineConditionedDisagreeingLinePointCollision Tplane sample := by
  by_cases hagree : lineConditionedPlanesAgreeOnLine Tplane sample
  · exact Or.inl ⟨hagree, hsample.2⟩
  · exact Or.inr ⟨hagree, lineConditionedDoubleAccepts_agreeAtPoint hsample.1⟩

/--
Literal Claim 4.7 event inclusion: if the two plane entries agree at the
sampled point and are not both planewise permissible, then either they already
agree on the selected line with that same not-both-planewise obstruction, or
their two line restrictions differ and collide at the sampled point.
-/
theorem lineConditionedPointAgreeNotBothPlanewise_imp_selectedLineNotBoth_or_collision
    {d r : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hsample :
      lineConditionedPointAgreeNotBothPlanewise (r := r) Tplane delta sample) :
    lineConditionedSelectedLineNotBothPlanewise (r := r) Tplane delta sample ∨
      lineConditionedDisagreeingLinePointCollision Tplane sample := by
  by_cases hagree : lineConditionedPlanesAgreeOnLine Tplane sample
  · exact Or.inl ⟨hagree, hsample.2⟩
  · exact Or.inr ⟨hagree, hsample.1⟩

/-- The line-conditioned double-accept event is the pullback of the same-point
double-accept event along `lineConditionedToSamePointSample`. -/
theorem lineConditionedDoubleAccepts_iff_samePoint {d : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedDoubleAccepts Tpoint Tplane sample ↔
      rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane
        (lineConditionedToSamePointSample (F := F) sample) := by
  rfl

/-- The line-conditioned support event is the pullback of the same-point
support event along `lineConditionedToSamePointSample`. -/
theorem lineConditionedSupportedByPermissible_iff_samePoint {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) :
    lineConditionedSupportedByPermissible (r := r) Tplane delta sample ↔
      rs97PlaneSetSamePointSupportedByPermissible (r := r) Tplane delta
        (lineConditionedToSamePointSample (F := F) sample) := by
  rfl

/-- Supported line-conditioned double acceptance explains the sampled ambient
point by a `delta`-permissible encoding. -/
theorem lineConditionedSupportedDoubleAccepts_imp_pointExplainedByPermissible
    {d r : ℕ}
    {Tpoint : (Fin d → F) → F}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hsample :
      lineConditionedSupportedDoubleAccepts (r := r) Tpoint Tplane delta sample) :
    rs97PlaneSetPointExplainedByPermissible (r := r) Tpoint Tplane delta
      (lineConditionedPoint (F := F) sample) := by
  exact
    rs97PlaneSetSamePointSupportedDoubleAccepts_imp_pointExplainedByPermissible
      (sample := lineConditionedToSamePointSample (F := F) sample) hsample

/-- The supported part of the line-conditioned double-acceptance sampler is
bounded by the pullback of the point-explained event under its point marginal. -/
theorem eventProb_lineConditionedSupportedDoubleAccept_le_pointExplained_pullback
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedSupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
        rs97PlaneSetPointExplainedByPermissible (r := r) Tpoint Tplane delta
          (lineConditionedPoint (F := F) sample)) :=
  Probability.eventProb_mono fun sample hsample =>
    lineConditionedSupportedDoubleAccepts_imp_pointExplainedByPermissible
      (F := F) (sample := sample) hsample

/-- The line-conditioned double-accept event splits into the jointly supported
part and the explicit unsupported residual. -/
theorem eventProb_lineConditionedDoubleAccept_le_supported_add_unsupported
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedDoubleAccepts (F := F) Tpoint Tplane) ≤
      eventProb (lineConditionedSupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) +
        eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
          Tpoint Tplane delta) := by
  classical
  let Supported : LineConditionedPointPlanePairSample (F := F) (d := d) → Prop :=
    lineConditionedSupportedDoubleAccepts (F := F) (r := r) Tpoint Tplane delta
  let Unsupported : LineConditionedPointPlanePairSample (F := F) (d := d) → Prop :=
    lineConditionedUnsupportedDoubleAccepts (F := F) (r := r) Tpoint Tplane delta
  have hcover :
      ∀ sample,
        lineConditionedDoubleAccepts (F := F) Tpoint Tplane sample →
          Supported sample ∨ Unsupported sample := by
    intro sample hsample
    by_cases hsupport :
        lineConditionedSupportedByPermissible (F := F) (r := r) Tplane delta sample
    · exact Or.inl ⟨hsample, hsupport⟩
    · exact Or.inr ⟨hsample, hsupport⟩
  calc
    eventProb (lineConditionedDoubleAccepts (F := F) Tpoint Tplane)
        ≤ eventProb (fun sample => Supported sample ∨ Unsupported sample) :=
          Probability.eventProb_mono hcover
    _ ≤ eventProb Supported + eventProb Unsupported :=
          Probability.eventProb_or_le Supported Unsupported

/--
Probability-level Claim 4.7 inclusion for the selected-line sampler.  The first
term is the exact selected-line Lemma 4.6 bad event; the second is the
Schwartz-Zippel residual where unequal line restrictions collide at the sampled
point.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_selectedLineImpermissible_add_collision
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) +
        eventProb (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) := by
  calc
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta)
        ≤ eventProb (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
          lineConditionedSelectedLineImpermissible (F := F) (r := r) Tplane delta sample ∨
            lineConditionedDisagreeingLinePointCollision (F := F) Tplane sample) :=
          Probability.eventProb_mono fun sample hsample =>
            lineConditionedUnsupportedDoubleAccepts_imp_selectedLineImpermissible_or_collision
              (F := F) (sample := sample) hsample
    _ ≤ eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
          Tplane delta) +
        eventProb (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) :=
          Probability.eventProb_or_le
            (lineConditionedSelectedLineImpermissible (F := F) (r := r) Tplane delta)
            (lineConditionedDisagreeingLinePointCollision (F := F) Tplane)

/--
Agreement on the full intersection of the two sampled planes implies agreement
along the selected line contained in both planes.
-/
theorem lineConditionedPlanesAgreeOnLine_of_planesAgreeOnInter {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hagree :
      planesAgreeOnInter
        (Tplane (lineConditionedLeftPlane (F := F) sample))
        (Tplane (lineConditionedRightPlane (F := F) sample))
        ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d)
        ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d)) :
    lineConditionedPlanesAgreeOnLine (F := F) Tplane sample := by
  intro t
  exact hagree
    (((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t)
    (lineConditionedLeftCoordOnLine (F := F) sample t)
    (lineConditionedRightCoordOnLine (F := F) sample t)
    (coordOfPoint_spec (lineConditionedLeftPlane (F := F) sample)
      (((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t)
      (linePoint_mem_of_containsLine
        (F := F) (lineConditionedLeftThroughLine (F := F) sample).2 t))
    (coordOfPoint_spec (lineConditionedRightPlane (F := F) sample)
      (((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t)
      (linePoint_mem_of_containsLine
        (F := F) (lineConditionedRightThroughLine (F := F) sample).2 t))

/-- If the two line-conditioned sampled planes are the same geometric plane,
then they agree along the selected line. -/
theorem lineConditionedPlanesAgreeOnLine_of_leftPlane_eq_rightPlane {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hplane :
      lineConditionedLeftPlane (F := F) sample =
        lineConditionedRightPlane (F := F) sample) :
    lineConditionedPlanesAgreeOnLine (F := F) Tplane sample := by
  apply lineConditionedPlanesAgreeOnLine_of_planesAgreeOnInter
  rw [← hplane]
  exact planesAgreeOnInter_self_of_indep
    (Tplane (lineConditionedLeftPlane (F := F) sample))
    ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d)
    (lineConditionedLeftPlane (F := F) sample).chart.property

/--
If the selected line in a line-conditioned sample is the exact geometric
intersection of the two sampled planes, then agreement along that selected line
is agreement on the intersection used by the RS97 plane-pair test.
-/
theorem planesAgreeOnInter_of_lineConditionedPlanesAgreeOnLine_of_lineIntersection
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hline :
      ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d).lineIntersection
        ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d)
        ((lineConditionedLine (F := F) sample).chart : AffLine F d))
    (hagree : lineConditionedPlanesAgreeOnLine (F := F) Tplane sample) :
    planesAgreeOnInter
      (Tplane (lineConditionedLeftPlane (F := F) sample))
      (Tplane (lineConditionedRightPlane (F := F) sample))
      ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d)
      ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d) := by
  classical
  intro x st su hst hsu
  let P : RS97PlaneSet F d := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F d := lineConditionedRightPlane (F := F) sample
  have hxcommon : (P.chart : AffPlane F d).mem x ∧ (Q.chart : AffPlane F d).mem x :=
    ⟨⟨st, hst⟩, ⟨su, hsu⟩⟩
  rcases (hline.2 x).mpr (by simpa [P, Q] using hxcommon) with ⟨t, ht⟩
  have hleft :
      lineConditionedLeftCoordOnLine (F := F) sample t = st := by
    apply RS97Plane.pointAt_injective (lineConditionedLeftPlane (F := F) sample).chart
    calc
      ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d).pointAt
          (lineConditionedLeftCoordOnLine (F := F) sample t)
          = ((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t := by
            exact coordOfPoint_spec (lineConditionedLeftPlane (F := F) sample)
              (((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t)
              (linePoint_mem_of_containsLine
                (F := F) (lineConditionedLeftThroughLine (F := F) sample).2 t)
      _ = x := ht
      _ = ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d).pointAt st :=
            hst.symm
  have hright :
      lineConditionedRightCoordOnLine (F := F) sample t = su := by
    apply RS97Plane.pointAt_injective (lineConditionedRightPlane (F := F) sample).chart
    calc
      ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d).pointAt
          (lineConditionedRightCoordOnLine (F := F) sample t)
          = ((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t := by
            exact coordOfPoint_spec (lineConditionedRightPlane (F := F) sample)
              (((lineConditionedLine (F := F) sample).chart : AffLine F d).pointAt t)
              (linePoint_mem_of_containsLine
                (F := F) (lineConditionedRightThroughLine (F := F) sample).2 t)
      _ = x := ht
      _ = ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d).pointAt su :=
            hsu.symm
  simpa [hleft, hright] using hagree t

/--
For distinct line-conditioned `F³` planes, the selected line is their exact
ambient intersection.  Hence agreement along the selected line gives agreement
on the plane intersection used by the RS97 plane-pair test.
-/
theorem planesAgreeOnInter_of_lineConditionedPlanesAgreeOnLine_dim3
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := 3)}
    (hne :
      lineConditionedLeftPlane (F := F) sample ≠
        lineConditionedRightPlane (F := F) sample)
    (hagree : lineConditionedPlanesAgreeOnLine (F := F) Tplane sample) :
    planesAgreeOnInter
      (Tplane (lineConditionedLeftPlane (F := F) sample))
      (Tplane (lineConditionedRightPlane (F := F) sample))
      ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F 3)
      ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F 3) := by
  classical
  let P : RS97PlaneSet F 3 := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F 3 := lineConditionedRightPlane (F := F) sample
  let L : RS97LineSet F 3 := lineConditionedLine (F := F) sample
  have hline :
      (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3)
        (L.chart : AffLine F 3) := by
    exact lineIntersection_of_containsLine_of_ne_dim3
      (P := P) (Q := Q) (L := L)
      (by simpa [P, L] using (lineConditionedLeftThroughLine (F := F) sample).2)
      (by simpa [Q, L] using (lineConditionedRightThroughLine (F := F) sample).2)
      (by simpa [P, Q] using hne)
  exact planesAgreeOnInter_of_lineConditionedPlanesAgreeOnLine_of_lineIntersection
    (F := F) (Tplane := Tplane) (sample := sample)
    (by simpa [P, Q, L] using hline) hagree

/--
A distinct selected-line impermissible sample is an impermissible accepting
plane pair for the RS97 line-intersection test.
-/
theorem lineConditionedSelectedLineImpermissible_imp_pairImpermissible_of_lineIntersection
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hline :
      ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d).lineIntersection
        ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d)
        ((lineConditionedLine (F := F) sample).chart : AffLine F d))
    (hbad :
      lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta sample) :
    rs97PlaneSetPairAccepts Tplane
        (lineConditionedLeftPlane (F := F) sample,
          lineConditionedRightPlane (F := F) sample) ∧
      ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
        (lineConditionedLeftPlane (F := F) sample)
        (lineConditionedRightPlane (F := F) sample) := by
  classical
  let P : RS97PlaneSet F d := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F d := lineConditionedRightPlane (F := F) sample
  let L : RS97LineSet F d := lineConditionedLine (F := F) sample
  have hagree :
      planesAgreeOnInter (Tplane P) (Tplane Q)
        (P.chart : AffPlane F d) (Q.chart : AffPlane F d) := by
    exact planesAgreeOnInter_of_lineConditionedPlanesAgreeOnLine_of_lineIntersection
      (F := F) (Tplane := Tplane) (sample := sample)
      (by simpa [P, Q, L] using hline) hbad.1
  have haccept :
      rs97PlaneSetPairAccepts Tplane (P, Q) :=
    ⟨L.chart, by simpa [P, Q, L] using hline, hagree⟩
  exact
    ⟨by simpa [P, Q] using haccept,
      by simpa [P, Q, lineConditionedSupportedByPermissible] using hbad.2⟩

/--
For `F³`, distinct line-conditioned samples satisfy the exact-intersection
hypothesis needed by the generic selected-line comparison.
-/
theorem lineConditionedSelectedLineImpermissible_imp_pairImpermissible_dim3
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := 3)}
    (hne :
      lineConditionedLeftPlane (F := F) sample ≠
        lineConditionedRightPlane (F := F) sample)
    (hbad :
      lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta sample) :
    rs97PlaneSetPairAccepts Tplane
        (lineConditionedLeftPlane (F := F) sample,
          lineConditionedRightPlane (F := F) sample) ∧
      ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
        (lineConditionedLeftPlane (F := F) sample)
        (lineConditionedRightPlane (F := F) sample) := by
  classical
  let P : RS97PlaneSet F 3 := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F 3 := lineConditionedRightPlane (F := F) sample
  let L : RS97LineSet F 3 := lineConditionedLine (F := F) sample
  have hline :
      (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3)
        (L.chart : AffLine F 3) := by
    exact lineIntersection_of_containsLine_of_ne_dim3
      (P := P) (Q := Q) (L := L)
      (by simpa [P, L] using (lineConditionedLeftThroughLine (F := F) sample).2)
      (by simpa [Q, L] using (lineConditionedRightThroughLine (F := F) sample).2)
      (by simpa [P, Q] using hne)
  exact lineConditionedSelectedLineImpermissible_imp_pairImpermissible_of_lineIntersection
    (F := F) (Tplane := Tplane) (r := r) (delta := delta)
    (sample := sample) (by simpa [P, Q, L] using hline) hbad

/--
A distinct selected-line not-both-planewise sample is a literal
not-both-planewise accepting pair for the RS97 line-intersection test.
-/
theorem lineConditionedSelectedLineNotBothPlanewise_imp_pairNotBothPlanewise_of_lineIntersection
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hline :
      ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d).lineIntersection
        ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d)
        ((lineConditionedLine (F := F) sample).chart : AffLine F d))
    (hbad :
      lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta sample) :
    rs97PlaneSetPairNotBothPlanewise (r := r) Tplane delta
      (lineConditionedLeftPlane (F := F) sample,
        lineConditionedRightPlane (F := F) sample) := by
  classical
  let P : RS97PlaneSet F d := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F d := lineConditionedRightPlane (F := F) sample
  let L : RS97LineSet F d := lineConditionedLine (F := F) sample
  have hagree :
      planesAgreeOnInter (Tplane P) (Tplane Q)
        (P.chart : AffPlane F d) (Q.chart : AffPlane F d) := by
    exact planesAgreeOnInter_of_lineConditionedPlanesAgreeOnLine_of_lineIntersection
      (F := F) (Tplane := Tplane) (sample := sample)
      (by simpa [P, Q, L] using hline) hbad.1
  have haccept :
      rs97PlaneSetPairAccepts Tplane (P, Q) :=
    ⟨L.chart, by simpa [P, Q, L] using hline, hagree⟩
  exact ⟨by simpa [P, Q] using haccept, by simpa [P, Q] using hbad.2⟩

/--
For `F³`, distinct line-conditioned samples satisfy the exact-intersection
hypothesis needed by the literal selected-line comparison.
-/
theorem lineConditionedSelectedLineNotBothPlanewise_imp_pairNotBothPlanewise_dim3
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ}
    {sample : LineConditionedPointPlanePairSample (F := F) (d := 3)}
    (hne :
      lineConditionedLeftPlane (F := F) sample ≠
        lineConditionedRightPlane (F := F) sample)
    (hbad :
      lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta sample) :
    rs97PlaneSetPairNotBothPlanewise (r := r) Tplane delta
      (lineConditionedLeftPlane (F := F) sample,
        lineConditionedRightPlane (F := F) sample) := by
  classical
  let P : RS97PlaneSet F 3 := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F 3 := lineConditionedRightPlane (F := F) sample
  let L : RS97LineSet F 3 := lineConditionedLine (F := F) sample
  have hline :
      (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3)
        (L.chart : AffLine F 3) := by
    exact lineIntersection_of_containsLine_of_ne_dim3
      (P := P) (Q := Q) (L := L)
      (by simpa [P, L] using (lineConditionedLeftThroughLine (F := F) sample).2)
      (by simpa [Q, L] using (lineConditionedRightThroughLine (F := F) sample).2)
      (by simpa [P, Q] using hne)
  exact
    lineConditionedSelectedLineNotBothPlanewise_imp_pairNotBothPlanewise_of_lineIntersection
      (F := F) (Tplane := Tplane) (r := r) (delta := delta)
      (sample := sample) (by simpa [P, Q, L] using hline) hbad

/--
For two line-conditioned samples with the same distinct left and right planes,
the selected geometric line is forced to be the common intersection line.
-/
theorem lineConditionedLine_eq_of_same_distinct_planes
    {d : ℕ}
    {sample sample' : LineConditionedPointPlanePairSample (F := F) (d := d)}
    (hleft :
      lineConditionedLeftPlane (F := F) sample =
        lineConditionedLeftPlane (F := F) sample')
    (hright :
      lineConditionedRightPlane (F := F) sample =
        lineConditionedRightPlane (F := F) sample')
    (hne :
      lineConditionedLeftPlane (F := F) sample ≠
        lineConditionedRightPlane (F := F) sample) :
    lineConditionedLine (F := F) sample =
      lineConditionedLine (F := F) sample' := by
  classical
  let P : RS97PlaneSet F d := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F d := lineConditionedRightPlane (F := F) sample
  let L : RS97LineSet F d := lineConditionedLine (F := F) sample
  let M : RS97LineSet F d := lineConditionedLine (F := F) sample'
  have hlineL :
      (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d)
        (L.chart : AffLine F d) := by
    exact lineIntersection_of_containsLine_of_ne
      (P := P) (Q := Q) (L := L)
      (by simpa [P, L] using (lineConditionedLeftThroughLine (F := F) sample).2)
      (by simpa [Q, L] using (lineConditionedRightThroughLine (F := F) sample).2)
      (by simpa [P, Q] using hne)
  have hne' :
      lineConditionedLeftPlane (F := F) sample' ≠
        lineConditionedRightPlane (F := F) sample' := by
    intro heq
    exact hne (by rw [hleft, hright, heq])
  have hlineM :
      (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d)
        (M.chart : AffLine F d) := by
    have hraw := lineIntersection_of_containsLine_of_ne
      (P := lineConditionedLeftPlane (F := F) sample')
      (Q := lineConditionedRightPlane (F := F) sample')
      (L := M)
      (by simpa [M] using (lineConditionedLeftThroughLine (F := F) sample').2)
      (by simpa [M] using (lineConditionedRightThroughLine (F := F) sample').2)
      hne'
    simpa [P, Q, M, ← hleft, ← hright] using hraw
  simpa [L, M] using
    lineSet_eq_of_lineIntersection_same_planes (F := F) hlineL hlineM

/--
Probability-level selected-line to plane-pair comparison, with the only
pointwise obstruction left explicit: the diagonal event where the two sampled
planes are the same.
-/
theorem eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_diagonal_of_lineIntersection
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ}
    (hlineOfNe :
      ∀ sample : LineConditionedPointPlanePairSample (F := F) (d := d),
        lineConditionedLeftPlane (F := F) sample ≠
          lineConditionedRightPlane (F := F) sample →
          ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d).lineIntersection
            ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d)
            ((lineConditionedLine (F := F) sample).chart : AffLine F d)) :
    eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
          rs97PlaneSetPairAccepts Tplane
              (lineConditionedLeftPlane (F := F) sample,
                lineConditionedRightPlane (F := F) sample) ∧
            ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
              (lineConditionedLeftPlane (F := F) sample)
              (lineConditionedRightPlane (F := F) sample)) +
        eventProb
          (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
            lineConditionedLeftPlane (F := F) sample =
              lineConditionedRightPlane (F := F) sample) := by
  classical
  let PairBad : LineConditionedPointPlanePairSample (F := F) (d := d) → Prop :=
    fun sample =>
      rs97PlaneSetPairAccepts Tplane
          (lineConditionedLeftPlane (F := F) sample,
            lineConditionedRightPlane (F := F) sample) ∧
        ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
          (lineConditionedLeftPlane (F := F) sample)
          (lineConditionedRightPlane (F := F) sample)
  let Diagonal : LineConditionedPointPlanePairSample (F := F) (d := d) → Prop :=
    fun sample =>
      lineConditionedLeftPlane (F := F) sample =
        lineConditionedRightPlane (F := F) sample
  have hcover : ∀ sample,
      lineConditionedSelectedLineImpermissible (F := F) (r := r) Tplane delta sample →
        PairBad sample ∨ Diagonal sample := by
    intro sample hsample
    by_cases hne :
        lineConditionedLeftPlane (F := F) sample ≠
          lineConditionedRightPlane (F := F) sample
    · exact Or.inl
        (lineConditionedSelectedLineImpermissible_imp_pairImpermissible_of_lineIntersection
          (F := F) (Tplane := Tplane) (r := r) (delta := delta)
          (sample := sample) (hlineOfNe sample hne) hsample)
    · exact Or.inr (not_not.mp hne)
  calc
    eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta)
        ≤ eventProb (fun sample => PairBad sample ∨ Diagonal sample) :=
          Probability.eventProb_mono hcover
    _ ≤ eventProb PairBad + eventProb Diagonal :=
          Probability.eventProb_or_le PairBad Diagonal

/--
Selected-line to plane-pair comparison for the paper's line-conditioned
sampler.  Two distinct geometric planes through the sampled line intersect
exactly in that line, so the only remaining pointwise obstruction is the
diagonal event where the sampled planes are equal.
-/
theorem eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_diagonal
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
          rs97PlaneSetPairAccepts Tplane
              (lineConditionedLeftPlane (F := F) sample,
                lineConditionedRightPlane (F := F) sample) ∧
            ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
              (lineConditionedLeftPlane (F := F) sample)
              (lineConditionedRightPlane (F := F) sample)) +
        eventProb
          (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
            lineConditionedLeftPlane (F := F) sample =
              lineConditionedRightPlane (F := F) sample) := by
  classical
  exact
    eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_diagonal_of_lineIntersection
      (F := F) (d := d) (Tplane := Tplane) (r := r) (delta := delta)
      (fun sample hne => by
        let P : RS97PlaneSet F d := lineConditionedLeftPlane (F := F) sample
        let Q : RS97PlaneSet F d := lineConditionedRightPlane (F := F) sample
        let L : RS97LineSet F d := lineConditionedLine (F := F) sample
        have hline :
            (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d)
              (L.chart : AffLine F d) := by
          exact lineIntersection_of_containsLine_of_ne
            (P := P) (Q := Q) (L := L)
            (by simpa [P, L] using (lineConditionedLeftThroughLine (F := F) sample).2)
            (by simpa [Q, L] using (lineConditionedRightThroughLine (F := F) sample).2)
            (by simpa [P, Q] using hne)
        simpa [P, Q, L] using hline)

/--
Probability-level selected-line to plane-pair comparison for the literal
not-both-planewise event, with the diagonal obstruction left explicit.
-/
theorem eventProb_lineConditionedSelectedLineNotBothPlanewise_le_pairNotBothPlanewise_pullback_add_diagonal_of_lineIntersection
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ}
    (hlineOfNe :
      ∀ sample : LineConditionedPointPlanePairSample (F := F) (d := d),
        lineConditionedLeftPlane (F := F) sample ≠
          lineConditionedRightPlane (F := F) sample →
          ((lineConditionedLeftPlane (F := F) sample).chart : AffPlane F d).lineIntersection
            ((lineConditionedRightPlane (F := F) sample).chart : AffPlane F d)
            ((lineConditionedLine (F := F) sample).chart : AffLine F d)) :
    eventProb (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
          rs97PlaneSetPairNotBothPlanewise (r := r) Tplane delta
            (lineConditionedLeftPlane (F := F) sample,
              lineConditionedRightPlane (F := F) sample)) +
        eventProb
          (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
            lineConditionedLeftPlane (F := F) sample =
              lineConditionedRightPlane (F := F) sample) := by
  classical
  let PairBad : LineConditionedPointPlanePairSample (F := F) (d := d) → Prop :=
    fun sample =>
      rs97PlaneSetPairNotBothPlanewise (r := r) Tplane delta
        (lineConditionedLeftPlane (F := F) sample,
          lineConditionedRightPlane (F := F) sample)
  let Diagonal : LineConditionedPointPlanePairSample (F := F) (d := d) → Prop :=
    fun sample =>
      lineConditionedLeftPlane (F := F) sample =
        lineConditionedRightPlane (F := F) sample
  have hcover : ∀ sample,
      lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r) Tplane delta sample →
        PairBad sample ∨ Diagonal sample := by
    intro sample hsample
    by_cases hne :
        lineConditionedLeftPlane (F := F) sample ≠
          lineConditionedRightPlane (F := F) sample
    · exact Or.inl
        (lineConditionedSelectedLineNotBothPlanewise_imp_pairNotBothPlanewise_of_lineIntersection
          (F := F) (Tplane := Tplane) (r := r) (delta := delta)
          (sample := sample) (hlineOfNe sample hne) hsample)
    · exact Or.inr (not_not.mp hne)
  calc
    eventProb (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta)
        ≤ eventProb (fun sample => PairBad sample ∨ Diagonal sample) :=
          Probability.eventProb_mono hcover
    _ ≤ eventProb PairBad + eventProb Diagonal :=
          Probability.eventProb_or_le PairBad Diagonal

/--
Selected-line to plane-pair comparison for the paper's literal
not-both-planewise event.  Distinct sampled planes intersect exactly in the
selected line; the only remaining pointwise obstruction is the diagonal.
-/
theorem eventProb_lineConditionedSelectedLineNotBothPlanewise_le_pairNotBothPlanewise_pullback_add_diagonal
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
          rs97PlaneSetPairNotBothPlanewise (r := r) Tplane delta
            (lineConditionedLeftPlane (F := F) sample,
              lineConditionedRightPlane (F := F) sample)) +
        eventProb
          (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
            lineConditionedLeftPlane (F := F) sample =
              lineConditionedRightPlane (F := F) sample) := by
  classical
  exact
    eventProb_lineConditionedSelectedLineNotBothPlanewise_le_pairNotBothPlanewise_pullback_add_diagonal_of_lineIntersection
      (F := F) (d := d) (Tplane := Tplane) (r := r) (delta := delta)
      (fun sample hne => by
        let P : RS97PlaneSet F d := lineConditionedLeftPlane (F := F) sample
        let Q : RS97PlaneSet F d := lineConditionedRightPlane (F := F) sample
        let L : RS97LineSet F d := lineConditionedLine (F := F) sample
        have hline :
            (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d)
              (L.chart : AffLine F d) := by
          exact lineIntersection_of_containsLine_of_ne
            (P := P) (Q := Q) (L := L)
            (by simpa [P, L] using (lineConditionedLeftThroughLine (F := F) sample).2)
            (by simpa [Q, L] using (lineConditionedRightThroughLine (F := F) sample).2)
            (by simpa [P, Q] using hne)
        simpa [P, Q, L] using hline)

/-- The diagonal obstruction in the line-conditioned sampler has mass at most
`1 / |F|` in every ambient dimension `n + 1 ≥ 3`.  Fiberwise, the two planes are
sampled independently from the planes containing the selected line, and every
such line has at least `|F|` available planes. -/
theorem eventProb_lineConditionedPlaneDiagonal_le_inv_card_dimGe3 {n : ℕ} (hn : 2 ≤ n) :
    eventProb
      (fun sample : LineConditionedPointPlanePairSample (F := F) (d := n + 1) =>
        lineConditionedLeftPlane (F := F) sample =
          lineConditionedRightPlane (F := F) sample) ≤
        1 / (Fintype.card F : ℝ) := by
  classical
  let E :
      (Σ L : RS97LineSet F (n + 1),
        F × ThroughLine (F := F) L × ThroughLine (F := F) L) → Prop :=
    fun sample =>
      lineConditionedLeftPlane (F := F) sample =
        lineConditionedRightPlane (F := F) sample
  change eventProb E ≤ 1 / (Fintype.card F : ℝ)
  refine eventProb_sigma_le_of_fiber_card_le_mul
    (ι := RS97LineSet F (n + 1))
    (β := fun L : RS97LineSet F (n + 1) =>
      F × ThroughLine (F := F) L × ThroughLine (F := F) L)
    (E := E)
    (1 / (Fintype.card F : ℝ)) (by positivity)
    (fun _L => by infer_instance) ?_
  intro L
  let TL := ThroughLine (F := F) L
  let FiberEvent := {b : F × TL × TL // E ⟨L, b⟩}
  let embed : FiberEvent → F × TL := fun b => (b.1.1, b.1.2.1)
  have hembed : Function.Injective embed := by
    intro x y hxy
    rcases x with ⟨⟨tx, Px, Qx⟩, hx⟩
    rcases y with ⟨⟨ty, Py, Qy⟩, hy⟩
    have ht : tx = ty := congrArg Prod.fst hxy
    have hP : Px = Py := congrArg Prod.snd hxy
    have hPxQx : Px = Qx := by
      apply Subtype.ext
      simpa [E, lineConditionedLeftPlane, lineConditionedRightPlane,
        lineConditionedLeftThroughLine, lineConditionedRightThroughLine] using hx
    have hPyQy : Py = Qy := by
      apply Subtype.ext
      simpa [E, lineConditionedLeftPlane, lineConditionedRightPlane,
        lineConditionedLeftThroughLine, lineConditionedRightThroughLine] using hy
    have hQ : Qx = Qy := by
      calc
        Qx = Px := hPxQx.symm
        _ = Py := hP
        _ = Qy := hPyQy
    apply Subtype.ext
    simp [ht, hP, hQ]
  have hdiagCard :
      Fintype.card FiberEvent ≤ Fintype.card (F × TL) :=
    Fintype.card_le_of_injective embed hembed
  let q : ℝ := Fintype.card F
  let n : ℝ := Fintype.card TL
  have hdiagCardR :
      (Fintype.card FiberEvent : ℝ) ≤ q * n := by
    have hdiagCardR' :
        (Fintype.card FiberEvent : ℝ) ≤ (Fintype.card (F × TL) : ℝ) := by
      exact_mod_cast hdiagCard
    simpa [q, n, Fintype.card_prod] using hdiagCardR'
  have hTL_ge : q ≤ n := by
    simpa [q, n, TL] using
      (by exact_mod_cast throughLine_card_ge_card_dimGe3 (F := F) hn L :
        (Fintype.card F : ℝ) ≤ (Fintype.card (ThroughLine (F := F) L) : ℝ))
  have hn_nonneg : 0 ≤ n := by
    simp [n]
  have hq_pos : 0 < q := by
    simpa [q] using
      (by exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card F) : (0 : ℝ) < (Fintype.card F : ℝ))
  have hbetaCard :
      (Fintype.card (F × TL × TL) : ℝ) = q * n * n := by
    simp [q, n, Fintype.card_prod, mul_assoc]
  change (Fintype.card FiberEvent : ℝ) ≤
    (1 / (Fintype.card F : ℝ)) *
      (Fintype.card (F × TL × TL) : ℝ)
  rw [hbetaCard]
  calc
    (Fintype.card FiberEvent : ℝ) ≤ q * n := hdiagCardR
    _ ≤ n * n := mul_le_mul_of_nonneg_right hTL_ge hn_nonneg
    _ = (1 / q) * (q * n * n) := by
      field_simp [ne_of_gt hq_pos]

/-- Dimension-`3` specialization of the line-conditioned diagonal obstruction. -/
theorem eventProb_lineConditionedPlaneDiagonal_le_inv_card :
    eventProb
      (fun sample : LineConditionedPointPlanePairSample (F := F) (d := 3) =>
        lineConditionedLeftPlane (F := F) sample =
          lineConditionedRightPlane (F := F) sample) ≤
        1 / (Fintype.card F : ℝ) := by
  exact eventProb_lineConditionedPlaneDiagonal_le_inv_card_dimGe3 (F := F) (n := 2) (by omega)

/-- Selected-line impermissibility is bounded by the pulled-back plane-pair bad
event plus the diagonal mass `1 / |F|` in every ambient dimension
`n + 1 ≥ 3`. -/
theorem eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_inv_card_dimGe3
    {n : ℕ} (hn : 2 ≤ n)
    {Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := n + 1) =>
          rs97PlaneSetPairAccepts Tplane
              (lineConditionedLeftPlane (F := F) sample,
                lineConditionedRightPlane (F := F) sample) ∧
            ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
              (lineConditionedLeftPlane (F := F) sample)
              (lineConditionedRightPlane (F := F) sample)) +
        1 / (Fintype.card F : ℝ) := by
  have hsplit :=
    eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_diagonal
      (F := F) (d := n + 1) (Tplane := Tplane) (r := r) (delta := delta)
  have hdiag := eventProb_lineConditionedPlaneDiagonal_le_inv_card_dimGe3 (F := F) hn
  linarith

/--
Selected-line impermissibility is bounded by the pulled-back plane-pair bad
event plus the diagonal mass `1 / |F|`.
-/
theorem eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_inv_card
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := 3) =>
          rs97PlaneSetPairAccepts Tplane
              (lineConditionedLeftPlane (F := F) sample,
                lineConditionedRightPlane (F := F) sample) ∧
            ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
              (lineConditionedLeftPlane (F := F) sample)
              (lineConditionedRightPlane (F := F) sample)) +
        1 / (Fintype.card F : ℝ) := by
  exact
    eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_inv_card_dimGe3
      (F := F) (n := 2) (by omega) (Tplane := Tplane) (r := r) (delta := delta)

/-- The conditioning space for the RS97 geometric plane-pair sampler. -/
def rs97PlaneSetPairIntersectsByLine {d : ℕ}
    (pq : RS97PlaneSet F d × RS97PlaneSet F d) : Prop :=
  (pq.1.chart : AffPlane F d).intersectByLine (pq.2.chart : AffPlane F d)

/-- The impermissible accepting-pair event in the geometric RS97 plane-pair sampler. -/
def rs97PlaneSetPairImpermissible {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (pq : RS97PlaneSet F d × RS97PlaneSet F d) : Prop :=
  rs97PlaneSetPairAccepts Tplane pq ∧
    ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta pq.1 pq.2

/-- Pull back the RS97 impermissible accepting-pair event to the line-conditioned sampler. -/
def lineConditionedPairImpermissiblePullback {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  rs97PlaneSetPairImpermissible (F := F) (r := r) Tplane delta
    (lineConditionedLeftPlane (F := F) sample,
      lineConditionedRightPlane (F := F) sample)

/-- The distinct-plane part of the pulled-back impermissible accepting-pair event. -/
def lineConditionedPairImpermissibleDistinctPullback {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  lineConditionedPairImpermissiblePullback (F := F) (r := r) Tplane delta sample ∧
    lineConditionedLeftPlane (F := F) sample ≠
      lineConditionedRightPlane (F := F) sample

/-- Pull back the literal not-both-planewise accepting-pair event to the
line-conditioned sampler. -/
def lineConditionedPairNotBothPlanewisePullback {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  rs97PlaneSetPairNotBothPlanewise (r := r) Tplane delta
    (lineConditionedLeftPlane (F := F) sample,
      lineConditionedRightPlane (F := F) sample)

/-- The distinct-plane part of the pulled-back literal not-both-planewise
accepting-pair event. -/
def lineConditionedPairNotBothPlanewiseDistinctPullback {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (sample : LineConditionedPointPlanePairSample (F := F) (d := d)) : Prop :=
  lineConditionedPairNotBothPlanewisePullback (F := F) (r := r) Tplane delta sample ∧
    lineConditionedLeftPlane (F := F) sample ≠
      lineConditionedRightPlane (F := F) sample

/--
The pulled-back impermissible-pair event under the line-conditioned sampler,
restricted to distinct sampled planes, is dominated by the geometric RS97
line-intersecting plane-pair impermissible probability.
-/
theorem eventProb_lineConditionedPairImpermissibleDistinct_pullback_le_impermissible
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb
        (lineConditionedPairImpermissibleDistinctPullback (F := F) (r := r)
          Tplane delta) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta := by
  classical
  let Sample := LineConditionedPointPlanePairSample (F := F) (d := d)
  let Base := LineConditionedPlanePairBase (F := F) (d := d)
  let Pair := RS97PlaneSet F d × RS97PlaneSet F d
  let SpacePred : Pair → Prop := rs97PlaneSetPairIntersectsByLine (F := F)
  let PairBad : Pair → Prop :=
    rs97PlaneSetPairImpermissible (F := F) (r := r) Tplane delta
  let E : Sample → Prop :=
    lineConditionedPairImpermissibleDistinctPullback (F := F) (r := r) Tplane delta
  let Space := {pq : Pair // SpacePred pq}
  let BadPair := {pq : Pair // PairBad pq}
  let EventSample := {sample : Sample // E sample}
  have hbad_space : ∀ pq : Pair, PairBad pq → SpacePred pq := by
    intro pq hpq
    rcases hpq.1 with ⟨ℓ, hline, _hagree⟩
    exact ⟨ℓ, hline⟩
  let embed : EventSample → BadPair × F := fun sample =>
    (⟨(lineConditionedLeftPlane (F := F) sample.1,
        lineConditionedRightPlane (F := F) sample.1), sample.2.1⟩,
      lineConditionedParam (F := F) sample.1)
  have hembed : Function.Injective embed := by
    intro a b hab
    have hpair :
        (lineConditionedLeftPlane (F := F) a.1,
            lineConditionedRightPlane (F := F) a.1) =
          (lineConditionedLeftPlane (F := F) b.1,
            lineConditionedRightPlane (F := F) b.1) := by
      have hbadPair := congrArg (fun z : BadPair × F => (z.1 : BadPair).1) hab
      exact hbadPair
    have hparam :
        lineConditionedParam (F := F) a.1 =
          lineConditionedParam (F := F) b.1 := by
      have ht := congrArg Prod.snd hab
      simpa [embed] using ht
    have hleft :
        lineConditionedLeftPlane (F := F) a.1 =
          lineConditionedLeftPlane (F := F) b.1 :=
      congrArg Prod.fst hpair
    have hright :
        lineConditionedRightPlane (F := F) a.1 =
          lineConditionedRightPlane (F := F) b.1 :=
      congrArg Prod.snd hpair
    have hline :
        lineConditionedLine (F := F) a.1 =
          lineConditionedLine (F := F) b.1 :=
      lineConditionedLine_eq_of_same_distinct_planes
        (F := F) (sample := a.1) (sample' := b.1) hleft hright a.2.2
    apply Subtype.ext
    rcases a with ⟨sa, hsa⟩
    rcases b with ⟨sb, hsb⟩
    rcases sa with ⟨La, ta, Pa, Qa⟩
    rcases sb with ⟨Lb, tb, Pb, Qb⟩
    simp [lineConditionedLine, lineConditionedParam, lineConditionedLeftPlane,
      lineConditionedRightPlane, lineConditionedLeftThroughLine,
      lineConditionedRightThroughLine] at hline hparam hleft hright ⊢
    subst Lb
    subst tb
    have hPa : Pa = Pb := Subtype.ext hleft
    have hQa : Qa = Qb := Subtype.ext hright
    cases hPa
    cases hQa
    rfl
  have hcardE_le :
      Fintype.card EventSample ≤ Fintype.card BadPair * Fintype.card F := by
    have h := Fintype.card_le_of_injective embed hembed
    simpa [embed, Fintype.card_prod, Nat.mul_comm] using h
  have hspace_le_base : Fintype.card Space ≤ Fintype.card Base := by
    simpa [Space, SpacePred, Base, Pair, rs97PlaneSetPairIntersectsByLine] using
      lineIntersectingPlanePair_card_le_lineConditionedBase_card (F := F) (d := d)
  have hbad_le_space : Fintype.card BadPair ≤ Fintype.card Space := by
    let toSpace : BadPair → Space := fun pq => ⟨pq.1, hbad_space pq.1 pq.2⟩
    exact Fintype.card_le_of_injective toSpace (by
      intro pq pq' hpq
      apply Subtype.ext
      exact congrArg (fun x : Space => (x : Pair)) hpq)
  have hcond_eq :
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta =
        (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ) := by
    have hfilter :
        (Finset.univ.filter (fun pq : Pair => SpacePred pq ∧ PairBad pq)) =
          Finset.univ.filter PairBad := by
      apply Finset.filter_congr
      intro pq _hpq
      exact Iff.intro
        (fun hp : SpacePred pq ∧ PairBad pq => hp.2)
        (fun hp : PairBad pq => ⟨hbad_space pq hp, hp⟩)
    have hnum :
        (Finset.univ.filter (fun pq : Pair => SpacePred pq ∧ PairBad pq)).card =
          Fintype.card BadPair := by
      rw [hfilter]
      exact (Fintype.card_subtype (p := PairBad)).symm
    have hden :
        (Finset.univ.filter SpacePred).card = Fintype.card Space :=
      (Fintype.card_subtype (p := SpacePred)).symm
    unfold rs97PlaneSetImpermissibleAcceptProb conditionalEventProb
    change
      (((Finset.univ.filter (fun pq : Pair => SpacePred pq ∧ PairBad pq)).card : ℝ) /
          ((Finset.univ.filter SpacePred).card : ℝ)) =
        (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ)
    rw [hnum, hden]
  rw [eventProb_eq_card_subtype_div E, hcond_eq]
  change
    (Fintype.card EventSample : ℝ) / (Fintype.card Sample : ℝ) ≤
      (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ)
  by_cases hspace_zero : Fintype.card Space = 0
  · have hbad_zero : Fintype.card BadPair = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hspace_zero] using hbad_le_space)
    have hE_zero : Fintype.card EventSample = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa [hbad_zero] using hcardE_le
    rw [hE_zero, hbad_zero, hspace_zero]
    simp only [Nat.cast_zero, zero_div, le_refl]
  · have hspace_pos : (0 : ℝ) < (Fintype.card Space : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hspace_zero
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card F)
    have hbase_pos : (0 : ℝ) < (Fintype.card Base : ℝ) := by
      have hspace_pos_nat : 0 < Fintype.card Space := Nat.pos_of_ne_zero hspace_zero
      have hbase_pos_nat : 0 < Fintype.card Base :=
        lt_of_lt_of_le hspace_pos_nat hspace_le_base
      exact_mod_cast hbase_pos_nat
    have hcardE_le_real :
        (Fintype.card EventSample : ℝ) ≤
          (Fintype.card BadPair : ℝ) * (Fintype.card F : ℝ) := by
      exact_mod_cast hcardE_le
    have hspace_le_base_real :
        (Fintype.card Space : ℝ) ≤ (Fintype.card Base : ℝ) := by
      exact_mod_cast hspace_le_base
    have hsample_card :=
      lineConditionedPointPlanePairSample_card_eq_cardF_mul_base_card
        (F := F) (d := d)
    rw [hsample_card, Nat.cast_mul]
    have hbad_nonneg : 0 ≤ (Fintype.card BadPair : ℝ) := by
      exact_mod_cast (Nat.zero_le (Fintype.card BadPair))
    have hq_nonneg : 0 ≤ (Fintype.card F : ℝ) := le_of_lt hq_pos
    calc
      (Fintype.card EventSample : ℝ) /
          ((Fintype.card F : ℝ) * (Fintype.card Base : ℝ))
          ≤ ((Fintype.card BadPair : ℝ) * (Fintype.card F : ℝ)) /
              ((Fintype.card F : ℝ) * (Fintype.card Base : ℝ)) := by
            exact div_le_div_of_nonneg_right hcardE_le_real
              (mul_nonneg hq_nonneg (le_of_lt hbase_pos))
      _ = (Fintype.card BadPair : ℝ) / (Fintype.card Base : ℝ) := by
            field_simp [ne_of_gt hq_pos, ne_of_gt hbase_pos]
      _ ≤ (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ) := by
            field_simp [ne_of_gt hbase_pos, ne_of_gt hspace_pos]
            nlinarith [hspace_le_base_real, hbad_nonneg]

/--
The pulled-back literal not-both-planewise event under the line-conditioned
sampler, restricted to distinct sampled planes, is dominated by the geometric
RS97 line-intersecting plane-pair not-both-planewise probability.
-/
theorem eventProb_lineConditionedPairNotBothPlanewiseDistinct_pullback_le_notBothPlanewise
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb
        (lineConditionedPairNotBothPlanewiseDistinctPullback (F := F) (r := r)
          Tplane delta) ≤
      rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta := by
  classical
  let Sample := LineConditionedPointPlanePairSample (F := F) (d := d)
  let Base := LineConditionedPlanePairBase (F := F) (d := d)
  let Pair := RS97PlaneSet F d × RS97PlaneSet F d
  let SpacePred : Pair → Prop := rs97PlaneSetPairIntersectsByLine (F := F)
  let PairBad : Pair → Prop :=
    rs97PlaneSetPairNotBothPlanewise (r := r) Tplane delta
  let E : Sample → Prop :=
    lineConditionedPairNotBothPlanewiseDistinctPullback (F := F) (r := r) Tplane delta
  let Space := {pq : Pair // SpacePred pq}
  let BadPair := {pq : Pair // PairBad pq}
  let EventSample := {sample : Sample // E sample}
  have hbad_space : ∀ pq : Pair, PairBad pq → SpacePred pq := by
    intro pq hpq
    rcases hpq.1 with ⟨ℓ, hline, _hagree⟩
    exact ⟨ℓ, hline⟩
  let embed : EventSample → BadPair × F := fun sample =>
    (⟨(lineConditionedLeftPlane (F := F) sample.1,
        lineConditionedRightPlane (F := F) sample.1), sample.2.1⟩,
      lineConditionedParam (F := F) sample.1)
  have hembed : Function.Injective embed := by
    intro a b hab
    have hpair :
        (lineConditionedLeftPlane (F := F) a.1,
            lineConditionedRightPlane (F := F) a.1) =
          (lineConditionedLeftPlane (F := F) b.1,
            lineConditionedRightPlane (F := F) b.1) := by
      have hbadPair := congrArg (fun z : BadPair × F => (z.1 : BadPair).1) hab
      exact hbadPair
    have hparam :
        lineConditionedParam (F := F) a.1 =
          lineConditionedParam (F := F) b.1 := by
      have ht := congrArg Prod.snd hab
      simpa [embed] using ht
    have hleft :
        lineConditionedLeftPlane (F := F) a.1 =
          lineConditionedLeftPlane (F := F) b.1 :=
      congrArg Prod.fst hpair
    have hright :
        lineConditionedRightPlane (F := F) a.1 =
          lineConditionedRightPlane (F := F) b.1 :=
      congrArg Prod.snd hpair
    have hline :
        lineConditionedLine (F := F) a.1 =
          lineConditionedLine (F := F) b.1 :=
      lineConditionedLine_eq_of_same_distinct_planes
        (F := F) (sample := a.1) (sample' := b.1) hleft hright a.2.2
    apply Subtype.ext
    rcases a with ⟨sa, hsa⟩
    rcases b with ⟨sb, hsb⟩
    rcases sa with ⟨La, ta, Pa, Qa⟩
    rcases sb with ⟨Lb, tb, Pb, Qb⟩
    simp [lineConditionedLine, lineConditionedParam, lineConditionedLeftPlane,
      lineConditionedRightPlane, lineConditionedLeftThroughLine,
      lineConditionedRightThroughLine] at hline hparam hleft hright ⊢
    subst Lb
    subst tb
    have hPa : Pa = Pb := Subtype.ext hleft
    have hQa : Qa = Qb := Subtype.ext hright
    cases hPa
    cases hQa
    rfl
  have hcardE_le :
      Fintype.card EventSample ≤ Fintype.card BadPair * Fintype.card F := by
    have h := Fintype.card_le_of_injective embed hembed
    simpa [embed, Fintype.card_prod, Nat.mul_comm] using h
  have hspace_le_base : Fintype.card Space ≤ Fintype.card Base := by
    simpa [Space, SpacePred, Base, Pair, rs97PlaneSetPairIntersectsByLine] using
      lineIntersectingPlanePair_card_le_lineConditionedBase_card (F := F) (d := d)
  have hbad_le_space : Fintype.card BadPair ≤ Fintype.card Space := by
    let toSpace : BadPair → Space := fun pq => ⟨pq.1, hbad_space pq.1 pq.2⟩
    exact Fintype.card_le_of_injective toSpace (by
      intro pq pq' hpq
      apply Subtype.ext
      exact congrArg (fun x : Space => (x : Pair)) hpq)
  have hcond_eq :
      rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta =
        (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ) := by
    have hfilter :
        (Finset.univ.filter (fun pq : Pair => SpacePred pq ∧ PairBad pq)) =
          Finset.univ.filter PairBad := by
      apply Finset.filter_congr
      intro pq _hpq
      exact Iff.intro
        (fun hp : SpacePred pq ∧ PairBad pq => hp.2)
        (fun hp : PairBad pq => ⟨hbad_space pq hp, hp⟩)
    have hnum :
        (Finset.univ.filter (fun pq : Pair => SpacePred pq ∧ PairBad pq)).card =
          Fintype.card BadPair := by
      rw [hfilter]
      exact (Fintype.card_subtype (p := PairBad)).symm
    have hden :
        (Finset.univ.filter SpacePred).card = Fintype.card Space :=
      (Fintype.card_subtype (p := SpacePred)).symm
    unfold rs97PlaneSetNotBothPlanewiseAcceptProb conditionalEventProb
    change
      (((Finset.univ.filter (fun pq : Pair => SpacePred pq ∧ PairBad pq)).card : ℝ) /
          ((Finset.univ.filter SpacePred).card : ℝ)) =
        (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ)
    rw [hnum, hden]
  rw [eventProb_eq_card_subtype_div E, hcond_eq]
  change
    (Fintype.card EventSample : ℝ) / (Fintype.card Sample : ℝ) ≤
      (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ)
  by_cases hspace_zero : Fintype.card Space = 0
  · have hbad_zero : Fintype.card BadPair = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hspace_zero] using hbad_le_space)
    have hE_zero : Fintype.card EventSample = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa [hbad_zero] using hcardE_le
    rw [hE_zero, hbad_zero, hspace_zero]
    simp only [Nat.cast_zero, zero_div, le_refl]
  · have hspace_pos : (0 : ℝ) < (Fintype.card Space : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hspace_zero
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card F)
    have hbase_pos : (0 : ℝ) < (Fintype.card Base : ℝ) := by
      have hspace_pos_nat : 0 < Fintype.card Space := Nat.pos_of_ne_zero hspace_zero
      have hbase_pos_nat : 0 < Fintype.card Base :=
        lt_of_lt_of_le hspace_pos_nat hspace_le_base
      exact_mod_cast hbase_pos_nat
    have hcardE_le_real :
        (Fintype.card EventSample : ℝ) ≤
          (Fintype.card BadPair : ℝ) * (Fintype.card F : ℝ) := by
      exact_mod_cast hcardE_le
    have hspace_le_base_real :
        (Fintype.card Space : ℝ) ≤ (Fintype.card Base : ℝ) := by
      exact_mod_cast hspace_le_base
    have hsample_card :=
      lineConditionedPointPlanePairSample_card_eq_cardF_mul_base_card
        (F := F) (d := d)
    rw [hsample_card, Nat.cast_mul]
    have hbad_nonneg : 0 ≤ (Fintype.card BadPair : ℝ) := by
      exact_mod_cast (Nat.zero_le (Fintype.card BadPair))
    have hq_nonneg : 0 ≤ (Fintype.card F : ℝ) := le_of_lt hq_pos
    calc
      (Fintype.card EventSample : ℝ) /
          ((Fintype.card F : ℝ) * (Fintype.card Base : ℝ))
          ≤ ((Fintype.card BadPair : ℝ) * (Fintype.card F : ℝ)) /
              ((Fintype.card F : ℝ) * (Fintype.card Base : ℝ)) := by
            exact div_le_div_of_nonneg_right hcardE_le_real
              (mul_nonneg hq_nonneg (le_of_lt hbase_pos))
      _ = (Fintype.card BadPair : ℝ) / (Fintype.card Base : ℝ) := by
            field_simp [ne_of_gt hq_pos, ne_of_gt hbase_pos]
      _ ≤ (Fintype.card BadPair : ℝ) / (Fintype.card Space : ℝ) := by
            field_simp [ne_of_gt hbase_pos, ne_of_gt hspace_pos]
            nlinarith [hspace_le_base_real, hbad_nonneg]

/-- The pulled-back line-conditioned impermissible-pair event is bounded by the
geometric RS97 impermissible-pair probability plus the explicit diagonal loss in
every ambient dimension `n + 1 ≥ 3`. -/
theorem eventProb_lineConditionedPairImpermissible_pullback_le_impermissible_add_inv_card_dimGe3
    {n : ℕ} (hn : 2 ≤ n)
    {Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb
        (lineConditionedPairImpermissiblePullback (F := F) (r := r)
          Tplane delta) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) := by
  classical
  let PairBad : LineConditionedPointPlanePairSample (F := F) (d := n + 1) → Prop :=
    lineConditionedPairImpermissiblePullback (F := F) (r := r) Tplane delta
  let Distinct : LineConditionedPointPlanePairSample (F := F) (d := n + 1) → Prop :=
    fun sample =>
      lineConditionedLeftPlane (F := F) sample ≠
        lineConditionedRightPlane (F := F) sample
  let Diagonal : LineConditionedPointPlanePairSample (F := F) (d := n + 1) → Prop :=
    fun sample =>
      lineConditionedLeftPlane (F := F) sample =
        lineConditionedRightPlane (F := F) sample
  have hcover : ∀ sample, PairBad sample → (PairBad sample ∧ Distinct sample) ∨ Diagonal sample := by
    intro sample hsample
    by_cases hdistinct : Distinct sample
    · exact Or.inl ⟨hsample, hdistinct⟩
    · exact Or.inr (not_not.mp hdistinct)
  have hsplit :
      eventProb PairBad ≤ eventProb (fun sample => PairBad sample ∧ Distinct sample) +
        eventProb Diagonal := by
    calc
      eventProb PairBad
          ≤ eventProb (fun sample => (PairBad sample ∧ Distinct sample) ∨ Diagonal sample) :=
            Probability.eventProb_mono hcover
      _ ≤ eventProb (fun sample => PairBad sample ∧ Distinct sample) +
          eventProb Diagonal :=
            Probability.eventProb_or_le
              (fun sample => PairBad sample ∧ Distinct sample) Diagonal
  have hdistinctProb :=
    eventProb_lineConditionedPairImpermissibleDistinct_pullback_le_impermissible
      (F := F) (d := n + 1) (Tplane := Tplane) (r := r) (delta := delta)
  have hdiag := eventProb_lineConditionedPlaneDiagonal_le_inv_card_dimGe3 (F := F) hn
  have hdistinctLocal :
      eventProb (fun sample => PairBad sample ∧ Distinct sample) ≤
        rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta := by
    change
      eventProb
        (lineConditionedPairImpermissibleDistinctPullback (F := F) (r := r)
          Tplane delta) ≤
        rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta
    exact hdistinctProb
  have hdiagLocal : eventProb Diagonal ≤ 1 / (Fintype.card F : ℝ) := by
    change
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := n + 1) =>
          lineConditionedLeftPlane (F := F) sample =
            lineConditionedRightPlane (F := F) sample) ≤
        1 / (Fintype.card F : ℝ)
    exact hdiag
  change eventProb PairBad ≤
    rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
      1 / (Fintype.card F : ℝ)
  linarith

/--
The pulled-back line-conditioned impermissible-pair event is bounded by the
geometric RS97 impermissible-pair probability plus the explicit diagonal loss.
-/
theorem eventProb_lineConditionedPairImpermissible_pullback_le_impermissible_add_inv_card
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb
        (lineConditionedPairImpermissiblePullback (F := F) (r := r)
          Tplane delta) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) := by
  exact
    eventProb_lineConditionedPairImpermissible_pullback_le_impermissible_add_inv_card_dimGe3
      (F := F) (n := 2) (by omega) (Tplane := Tplane) (r := r) (delta := delta)

/-- The pulled-back line-conditioned literal not-both-planewise event is
bounded by the geometric RS97 not-both-planewise probability plus the explicit
diagonal loss in every ambient dimension `n + 1 ≥ 3`. -/
theorem eventProb_lineConditionedPairNotBothPlanewise_pullback_le_notBothPlanewise_add_inv_card_dimGe3
    {n : ℕ} (hn : 2 ≤ n)
    {Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb
        (lineConditionedPairNotBothPlanewisePullback (F := F) (r := r)
          Tplane delta) ≤
      rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) := by
  classical
  let PairBad : LineConditionedPointPlanePairSample (F := F) (d := n + 1) → Prop :=
    lineConditionedPairNotBothPlanewisePullback (F := F) (r := r) Tplane delta
  let Distinct : LineConditionedPointPlanePairSample (F := F) (d := n + 1) → Prop :=
    fun sample =>
      lineConditionedLeftPlane (F := F) sample ≠
        lineConditionedRightPlane (F := F) sample
  let Diagonal : LineConditionedPointPlanePairSample (F := F) (d := n + 1) → Prop :=
    fun sample =>
      lineConditionedLeftPlane (F := F) sample =
        lineConditionedRightPlane (F := F) sample
  have hcover : ∀ sample, PairBad sample → (PairBad sample ∧ Distinct sample) ∨ Diagonal sample := by
    intro sample hsample
    by_cases hdistinct : Distinct sample
    · exact Or.inl ⟨hsample, hdistinct⟩
    · exact Or.inr (not_not.mp hdistinct)
  have hsplit :
      eventProb PairBad ≤ eventProb (fun sample => PairBad sample ∧ Distinct sample) +
        eventProb Diagonal := by
    calc
      eventProb PairBad
          ≤ eventProb (fun sample => (PairBad sample ∧ Distinct sample) ∨ Diagonal sample) :=
            Probability.eventProb_mono hcover
      _ ≤ eventProb (fun sample => PairBad sample ∧ Distinct sample) +
          eventProb Diagonal :=
            Probability.eventProb_or_le
              (fun sample => PairBad sample ∧ Distinct sample) Diagonal
  have hdistinctProb :=
    eventProb_lineConditionedPairNotBothPlanewiseDistinct_pullback_le_notBothPlanewise
      (F := F) (d := n + 1) (Tplane := Tplane) (r := r) (delta := delta)
  have hdiag := eventProb_lineConditionedPlaneDiagonal_le_inv_card_dimGe3 (F := F) hn
  have hdistinctLocal :
      eventProb (fun sample => PairBad sample ∧ Distinct sample) ≤
        rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta := by
    change
      eventProb
        (lineConditionedPairNotBothPlanewiseDistinctPullback (F := F) (r := r)
          Tplane delta) ≤
        rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta
    exact hdistinctProb
  have hdiagLocal : eventProb Diagonal ≤ 1 / (Fintype.card F : ℝ) := by
    change
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := n + 1) =>
          lineConditionedLeftPlane (F := F) sample =
            lineConditionedRightPlane (F := F) sample) ≤
        1 / (Fintype.card F : ℝ)
    exact hdiag
  change eventProb PairBad ≤
    rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
      1 / (Fintype.card F : ℝ)
  linarith

/-- Dimension-`3` specialization of the pulled-back literal not-both-planewise
event bound. -/
theorem eventProb_lineConditionedPairNotBothPlanewise_pullback_le_notBothPlanewise_add_inv_card
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {r : ℕ} {delta : ℝ} :
    eventProb
        (lineConditionedPairNotBothPlanewisePullback (F := F) (r := r)
          Tplane delta) ≤
      rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) := by
  exact
    eventProb_lineConditionedPairNotBothPlanewise_pullback_le_notBothPlanewise_add_inv_card_dimGe3
      (F := F) (n := 2) (by omega) (Tplane := Tplane) (r := r) (delta := delta)

/-- Selected-line not-both-planewise mass is bounded by the geometric RS97
not-both-planewise pair probability plus the two diagonal losses. -/
theorem eventProb_lineConditionedSelectedLineNotBothPlanewise_le_notBothPlanewise_add_two_inv_card_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta) ≤
      rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) +
        1 / (Fintype.card F : ℝ) := by
  have hselected :=
    eventProb_lineConditionedSelectedLineNotBothPlanewise_le_pairNotBothPlanewise_pullback_add_diagonal
      (F := F) (d := n + 1) (Tplane := Tplane) (r := r) (delta := delta)
  have hpull :=
    eventProb_lineConditionedPairNotBothPlanewise_pullback_le_notBothPlanewise_add_inv_card_dimGe3
      (F := F) (n := n) hn (Tplane := Tplane) (r := r) (delta := delta)
  have hdiag := eventProb_lineConditionedPlaneDiagonal_le_inv_card_dimGe3 (F := F) hn
  calc
    eventProb (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta) ≤
        eventProb
          (lineConditionedPairNotBothPlanewisePullback (F := F) (r := r)
            Tplane delta) +
          eventProb
            (fun sample : LineConditionedPointPlanePairSample (F := F) (d := n + 1) =>
              lineConditionedLeftPlane (F := F) sample =
                lineConditionedRightPlane (F := F) sample) := by
          exact hselected
    _ ≤ (rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
          1 / (Fintype.card F : ℝ)) +
        1 / (Fintype.card F : ℝ) := by
          exact add_le_add hpull hdiag
    _ = rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
          1 / (Fintype.card F : ℝ) +
          1 / (Fintype.card F : ℝ) := by
          ring

end RS97PlaneSet

/-- The diagonal event in the geometric same-point sampler, written by direct projections. -/
def rs97PlaneSetSamePointPairEq
    (sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) :
    Prop :=
  sample.2.1.1 = sample.2.2.1

/--
Reindex a geometric same-point double sample by its two sampled planes and the
common point.  This is the finite counting form of the paper sampler:
`x` is chosen first, then two planes through `x`.
-/
def rs97PlaneSetSamePointPairFiberEquiv :
    (Σ x : Fin 3 → F,
      RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) ≃
      Σ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
        {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1} where
  toFun sample :=
    ⟨(sample.2.1.1, sample.2.2.1),
      ⟨sample.1, sample.2.1.2, sample.2.2.2⟩⟩
  invFun sample :=
    ⟨sample.2.1,
      (⟨sample.1.1, sample.2.2.1⟩, ⟨sample.1.2, sample.2.2.2⟩)⟩
  left_inv := by
    intro sample
    rcases sample with ⟨x, P, Q⟩
    rfl
  right_inv := by
    intro sample
    rcases sample with ⟨⟨P, Q⟩, x, hxP, hxQ⟩
    rfl

/-- Common points of a line-intersecting pair of planes have cardinal `|F|`. -/
theorem commonPointFiber_card_eq_cardF_of_lineIntersection
    {P Q : RS97PlaneSet F 3} {ℓ : AffLine F 3}
    (hline : (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3) ℓ) :
    Fintype.card {x : Fin 3 → F // x ∈ P.1 ∧ x ∈ Q.1} =
      Fintype.card F := by
  classical
  have hcommon_line :
      {x : Fin 3 → F // x ∈ P.1 ∧ x ∈ Q.1} ≃
        {x : Fin 3 → F // x ∈ ℓ.points} :=
    { toFun := fun x => ⟨x.1, by
        have hxline : ℓ.mem x.1 := by
          rw [hline.2]
          constructor
          · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
            exact x.2.1
          · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
            exact x.2.2
        rcases hxline with ⟨t, ht⟩
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩⟩
      invFun := fun x => ⟨x.1, by
        have hxline : ℓ.mem x.1 := by
          rcases Finset.mem_image.mp x.2 with ⟨t, _ht, ht⟩
          exact ⟨t, ht⟩
        have hcommon := (hline.2 x.1).mp hxline
        constructor
        · rw [← RS97PlaneSet.chart_points, AffPlane.mem_points]
          exact hcommon.1
        · rw [← RS97PlaneSet.chart_points, AffPlane.mem_points]
          exact hcommon.2⟩
      left_inv := by
        intro x
        cases x
        rfl
      right_inv := by
        intro x
        cases x
        rfl }
  calc
    Fintype.card {x : Fin 3 → F // x ∈ P.1 ∧ x ∈ Q.1}
        = Fintype.card {x : Fin 3 → F // x ∈ ℓ.points} :=
          Fintype.card_congr hcommon_line
    _ = ℓ.points.card := Fintype.card_coe ℓ.points
    _ = Fintype.card F := ℓ.points_card_eq_of_nondegenerate hline.1

/-- The geometric same-point double sample has cardinal `|F|` times the pair space. -/
theorem samePointSample_card_eq_cardF_mul_pair_card :
    Fintype.card
        (Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) =
      Fintype.card F * Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) := by
  classical
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, RS97PlaneSet.through_card_eq_direction_card_dim3]
  rw [Finset.sum_const]
  have hplanes := RS97PlaneSet.card_eq_direction_card_mul_cardF_dim3 (F := F)
  have hpoints : Fintype.card (Fin 3 → F) = Fintype.card F ^ 3 := by
    simp [Fintype.card_fin]
  rw [Finset.card_univ, hpoints, hplanes]
  ring_nf

/--
The same-point sampler's accepting-pair mass is dominated by the paper's
conditional plane-pair test.  The counting point is that every accepting pair
has a line intersection and therefore exactly `|F|` possible common-point
witnesses in the same-point sample.
-/
theorem eventProb_rs97PlaneSetSamePointPairAccept_le_pairAcceptProb
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) :
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample)) ≤
        rs97PlaneSetPairAcceptProb Tplane := by
  classical
  let FiberSample :=
    Σ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
      {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1}
  let fiberEvent : FiberSample → Prop :=
    fun sample => rs97PlaneSetPairAccepts Tplane sample.1
  have hreindex :
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample)) =
        eventProb fiberEvent := by
    refine Probability.eventProb_equiv
      (rs97PlaneSetSamePointPairFiberEquiv (F := F))
      (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample))
      fiberEvent ?_
    intro sample
    rfl
  have hfiberCard :
      Fintype.card FiberSample =
        Fintype.card F * Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) := by
    have hsame := samePointSample_card_eq_cardF_mul_pair_card (F := F)
    have hcongr :=
      Fintype.card_congr (rs97PlaneSetSamePointPairFiberEquiv (F := F))
    rw [← hcongr]
    exact hsame
  have huncond :
      eventProb fiberEvent ≤ eventProb (rs97PlaneSetPairAccepts Tplane) := by
    refine eventProb_sigma_event_le_base_event_of_fiber_card_le
      (ι := RS97PlaneSet F 3 × RS97PlaneSet F 3)
      (β := fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1})
      (A := rs97PlaneSetPairAccepts Tplane)
      (E := fiberEvent)
      (N := Fintype.card F)
      (Fintype.card_pos_iff.mpr inferInstance)
      hfiberCard ?_
    intro pq
    by_cases hpq : rs97PlaneSetPairAccepts Tplane pq
    · simp [fiberEvent, hpq]
      rcases hpq with ⟨ℓ, hline, _hagree⟩
      exact le_of_eq
        (commonPointFiber_card_eq_cardF_of_lineIntersection
          (P := pq.1) (Q := pq.2) hline)
    · simp [fiberEvent, hpq]
  rw [hreindex]
  exact huncond.trans
    (eventProb_le_conditionalEventProb_of_imp (space :=
      fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
      (event := rs97PlaneSetPairAccepts Tplane)
      (fun pq hpq => by
        rcases hpq with ⟨ℓ, hline, _hagree⟩
        exact ⟨ℓ, hline⟩))

/--
The same-point sampler's impermissible accepting-pair mass is dominated by the
paper's conditional impermissible-pair probability.  Theorem 7 uses this sampler
comparison after applying the Theorem 9 permissible-pair bound.
-/
theorem eventProb_rs97PlaneSetSamePointPairImpermissibleAccept_le
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) (delta : ℝ) :
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
        ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
          (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2) ≤
        rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta := by
  classical
  let FiberSample :=
    Σ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
      {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1}
  let pairBad : RS97PlaneSet F 3 × RS97PlaneSet F 3 → Prop :=
    fun pq =>
      rs97PlaneSetPairAccepts Tplane pq ∧
        ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta pq.1 pq.2
  let fiberEvent : FiberSample → Prop := fun sample => pairBad sample.1
  have hreindex :
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
          ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
            (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2) =
        eventProb fiberEvent := by
    refine Probability.eventProb_equiv
      (rs97PlaneSetSamePointPairFiberEquiv (F := F))
      (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
          ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
            (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2)
      fiberEvent ?_
    intro sample
    rfl
  have hfiberCard :
      Fintype.card FiberSample =
        Fintype.card F * Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) := by
    have hsame := samePointSample_card_eq_cardF_mul_pair_card (F := F)
    have hcongr :=
      Fintype.card_congr (rs97PlaneSetSamePointPairFiberEquiv (F := F))
    rw [← hcongr]
    exact hsame
  have huncond : eventProb fiberEvent ≤ eventProb pairBad := by
    refine eventProb_sigma_event_le_base_event_of_fiber_card_le
      (ι := RS97PlaneSet F 3 × RS97PlaneSet F 3)
      (β := fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1})
      (A := pairBad)
      (E := fiberEvent)
      (N := Fintype.card F)
      (Fintype.card_pos_iff.mpr inferInstance)
      hfiberCard ?_
    intro pq
    by_cases hpq : pairBad pq
    · simp [fiberEvent, pairBad, hpq]
      rcases hpq.1 with ⟨ℓ, hline, _hagree⟩
      exact le_of_eq
        (commonPointFiber_card_eq_cardF_of_lineIntersection
          (P := pq.1) (Q := pq.2) hline)
    · simp [fiberEvent, pairBad, hpq]
  rw [hreindex]
  exact huncond.trans
    (eventProb_le_conditionalEventProb_of_imp
      (space := fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        (pq.1.chart : AffPlane F 3).intersectByLine (pq.2.chart : AffPlane F 3))
      (event := pairBad)
      (fun pq hpq => by
        rcases hpq.1 with ⟨ℓ, hline, _hagree⟩
        exact ⟨ℓ, hline⟩))

/--
Same-point accepting-pair mass is covered by pairs supported by a permissible
global encoding, plus the impermissible accepting-pair mass.
-/
theorem eventProb_rs97PlaneSetSamePointPairAccept_le_supported_add_impermissible
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) (delta : ℝ) :
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample)) ≤
        eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
            (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2) +
          eventProb (fun sample :
            Σ x : Fin 3 → F,
              RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
            rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
              ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
                (rs97PlaneSetSamePointPair sample).1
                (rs97PlaneSetSamePointPair sample).2) := by
  classical
  have hcover := Probability.eventProb_union3_le
    (Bad := fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample))
    (A := fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
        (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2)
    (B := fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
        ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
          (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2)
    (C := fun _sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      False)
    (by
      intro sample hsample
      by_cases hsupport :
          rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
            (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2
      · exact Or.inl hsupport
      · exact Or.inr (Or.inl ⟨hsample, hsupport⟩))
  simpa using hcover

/--
The low-degree part of a rejecting geometric same-point collision: the queried
point lies on the pair's intersection line, and the two line restrictions have
agreement set of size at most `r`.
-/
def rs97PlaneSetSamePointSmallLineAgreementHit
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) :
    Prop :=
  ∃ ℓ : AffLine F 3,
    ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).lineIntersection
      ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) ℓ ∧
    ∃ ℓp ℓq : AffLine F 2,
      IntersectionLineCharts
        ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3)
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) ℓp ℓq ∧
      (twoLineAgreeSet
        (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1)
        (Tplane (rs97PlaneSetSamePointPair sample).2) ℓp ℓq).card ≤ r ∧
      ∃ t : F,
        t ∈ twoLineAgreeSet
          (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1)
          (Tplane (rs97PlaneSetSamePointPair sample).2) ℓp ℓq ∧
        ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).pointAt
            (ℓp.pointAt t) = sample.1 ∧
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3).pointAt
            (ℓq.pointAt t) = sample.1

namespace RS97PlaneSet

/--
A selected-line collision in the line-conditioned sampler gives the same
small-line-hit certificate used in the same-point Claim 4.8 analysis.
-/
theorem lineConditionedDisagreeingLinePointCollision_imp_samePointSmallLineAgreementHit
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    {sample : LineConditionedPointPlanePairSample (F := F) (d := 3)}
    (hcollision : lineConditionedDisagreeingLinePointCollision (F := F) Tplane sample) :
    rs97PlaneSetSamePointSmallLineAgreementHit Tplane r
      (lineConditionedToSamePointSample (F := F) sample) := by
  classical
  let P : RS97PlaneSet F 3 := lineConditionedLeftPlane (F := F) sample
  let Q : RS97PlaneSet F 3 := lineConditionedRightPlane (F := F) sample
  let x : Fin 3 → F := lineConditionedPoint (F := F) sample
  have hxPset : x ∈ P.1 := by
    simpa [P, x] using lineConditionedPoint_mem_left (F := F) sample
  have hxQset : x ∈ Q.1 := by
    simpa [Q, x] using lineConditionedPoint_mem_right (F := F) sample
  have hPQ_ne : P ≠ Q := by
    intro hPQ
    exact hcollision.1
      (lineConditionedPlanesAgreeOnLine_of_leftPlane_eq_rightPlane
        (F := F) (Tplane := Tplane) (sample := sample) (by simpa [P, Q] using hPQ))
  let ℓ : AffLine F 3 := (lineConditionedLine (F := F) sample).chart
  have hline : (P.chart : AffPlane F 3).lineIntersection (Q.chart : AffPlane F 3) ℓ := by
    exact lineIntersection_of_containsLine_of_ne_dim3
      (P := P) (Q := Q) (L := lineConditionedLine (F := F) sample)
      (by simpa [P] using (lineConditionedLeftThroughLine (F := F) sample).2)
      (by simpa [Q] using (lineConditionedRightThroughLine (F := F) sample).2)
      hPQ_ne
  obtain ⟨ℓp, ℓq, hcharts⟩ :=
    exists_intersectionLineCharts_of_lineIntersection_of_indep
      P.chart.property Q.chart.property hline
  have hnotInter :
      ¬ planesAgreeOnInter (Tplane P) (Tplane Q)
        (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) := by
    intro hagree
    exact hcollision.1
      (lineConditionedPlanesAgreeOnLine_of_planesAgreeOnInter
        (F := F) (Tplane := Tplane) (sample := sample) (by
          simpa [P, Q] using hagree))
  let Traw : AffPlane F 3 → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw Tplane
  have hrawDeg : PlaneTableDegreeLE Traw r :=
    RS97PlaneSetTableDegreeLE.asRaw hTdeg
  have hnotRaw :
      ¬ planesAgreeOnInter (Traw (P.chart : AffPlane F 3))
        (Traw (Q.chart : AffPlane F 3))
        (P.chart : AffPlane F 3) (Q.chart : AffPlane F 3) := by
    simpa [Traw, rs97PlaneSetTableAsRaw_apply] using hnotInter
  have hcardRaw :=
    hrawDeg.twoLineAgreeSet_card_le_of_not_planesAgreeOnInter
      (p := (P.chart : AffPlane F 3)) (q := (Q.chart : AffPlane F 3))
      (ℓp := ℓp) (ℓq := ℓq) hcharts hnotRaw
  have hcard :
      (twoLineAgreeSet (Tplane P) (Tplane Q) ℓp ℓq).card ≤ r := by
    simpa [Traw, rs97PlaneSetTableAsRaw_apply] using hcardRaw
  let st : Fin 2 → F := lineConditionedLeftCoordAtPoint (F := F) sample
  let su : Fin 2 → F := lineConditionedRightCoordAtPoint (F := F) sample
  have hst : (P.chart : AffPlane F 3).pointAt st = x := by
    simpa [P, x, st, lineConditionedLeftCoordAtPoint] using
      coordOfPoint_spec (lineConditionedLeftPlane (F := F) sample)
        (lineConditionedPoint (F := F) sample)
        (lineConditionedPoint_mem_left (F := F) sample)
  have hsu : (Q.chart : AffPlane F 3).pointAt su = x := by
    simpa [Q, x, su, lineConditionedRightCoordAtPoint] using
      coordOfPoint_spec (lineConditionedRightPlane (F := F) sample)
        (lineConditionedPoint (F := F) sample)
        (lineConditionedPoint_mem_right (F := F) sample)
  obtain ⟨t, htp, htq⟩ := hcharts.covers x st su hst hsu
  have hmem : t ∈ twoLineAgreeSet (Tplane P) (Tplane Q) ℓp ℓq := by
    simp [twoLineAgreeSet, htp, htq, st, su, P, Q, hcollision.2]
  have hsmall :
      rs97PlaneSetSamePointSmallLineAgreementHit Tplane r
        (⟨x, (⟨P, hxPset⟩, ⟨Q, hxQset⟩)⟩ :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) :=
    ⟨ℓ, hline, ℓp, ℓq, hcharts, hcard, t, hmem,
      by simp [rs97PlaneSetSamePointPair, htp, hst],
      by simp [rs97PlaneSetSamePointPair, htq, hsu]⟩
  simpa [lineConditionedToSamePointSample, P, Q, x] using hsmall

/-- Probability form: the selected-line collision residual is contained in the
pullback of the same-point small-line-hit event. -/
theorem eventProb_lineConditionedDisagreeingLinePointCollision_le_smallLineHit_pullback
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := 3) =>
          rs97PlaneSetSamePointSmallLineAgreementHit Tplane r
            (lineConditionedToSamePointSample (F := F) sample)) :=
  Probability.eventProb_mono fun _ hsample =>
    lineConditionedDisagreeingLinePointCollision_imp_samePointSmallLineAgreementHit
      (F := F) hTdeg hsample

/--
Claim 4.7-style line-conditioned split with the low-degree collision residual
already converted to the same-point small-line-hit event.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_selectedLineImpermissible_add_smallLineHit
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) +
        eventProb
          (fun sample : LineConditionedPointPlanePairSample (F := F) (d := 3) =>
            rs97PlaneSetSamePointSmallLineAgreementHit Tplane r
              (lineConditionedToSamePointSample (F := F) sample)) := by
  have hsplit :=
    eventProb_lineConditionedUnsupportedDoubleAccept_le_selectedLineImpermissible_add_collision
      (F := F) (r := r) Tpoint Tplane delta
  have hcollision :=
    eventProb_lineConditionedDisagreeingLinePointCollision_le_smallLineHit_pullback
      (F := F) hTdeg
  linarith

noncomputable instance lineConditionedDisagreeingLinePointCollisionParamFiber_fintype
    {d : ℕ}
    {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    (base : LineConditionedPlanePairBase (F := F) (d := d)) :
    Fintype {t : F //
      lineConditionedDisagreeingLinePointCollision (F := F) Tplane
        ((lineConditionedBaseParamEquiv (F := F) (d := d)).symm ⟨base, t⟩)} :=
  Fintype.ofFinite _

/--
For each fixed selected line and ordered pair of planes containing it, the
selected-line collision event has at most `r` bad line parameters.
-/
theorem lineConditionedDisagreeingLinePointCollision_paramFiber_card_le
    {d : ℕ} {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (base : LineConditionedPlanePairBase (F := F) (d := d)) :
    Fintype.card {t : F //
      lineConditionedDisagreeingLinePointCollision (F := F) Tplane
        ((lineConditionedBaseParamEquiv (F := F) (d := d)).symm ⟨base, t⟩)} ≤ r := by
  classical
  let sampleOf : F → LineConditionedPointPlanePairSample (F := F) (d := d) :=
    fun t => (lineConditionedBaseParamEquiv (F := F) (d := d)).symm ⟨base, t⟩
  let HitFiber :=
    {t : F // lineConditionedDisagreeingLinePointCollision (F := F) Tplane (sampleOf t)}
  change Fintype.card HitFiber ≤ r
  by_cases hzero : Fintype.card HitFiber = 0
  · rw [hzero]
    exact Nat.zero_le r
  · have hnonempty : Nonempty HitFiber :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hzero)
    let t0 : HitFiber := Classical.choice hnonempty
    have hcollision0 :
        lineConditionedDisagreeingLinePointCollision (F := F) Tplane (sampleOf t0.1) :=
      t0.2
    let L : RS97LineSet F d := base.1
    let Pth : ThroughLine (F := F) L := base.2.1
    let Qth : ThroughLine (F := F) L := base.2.2
    let P : RS97PlaneSet F d := Pth.1
    let Q : RS97PlaneSet F d := Qth.1
    have hPQ_ne : P ≠ Q := by
      intro hPQ
      exact hcollision0.1
        (lineConditionedPlanesAgreeOnLine_of_leftPlane_eq_rightPlane
          (F := F) (Tplane := Tplane) (sample := sampleOf t0.1) (by
            simpa [sampleOf, lineConditionedBaseParamEquiv, lineConditionedLeftPlane,
              lineConditionedRightPlane, lineConditionedLeftThroughLine,
              lineConditionedRightThroughLine, P, Q] using hPQ))
    let ℓ : AffLine F d := L.chart
    have hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ := by
      exact lineIntersection_of_containsLine_of_ne
        (P := P) (Q := Q) (L := L) (by simpa [P] using Pth.2)
        (by simpa [Q] using Qth.2) hPQ_ne
    obtain ⟨ℓp, ℓq, hcharts⟩ :=
      exists_intersectionLineCharts_of_lineIntersection_of_indep
        P.chart.property Q.chart.property hline
    have hnotInter :
        ¬ planesAgreeOnInter (Tplane P) (Tplane Q)
          (P.chart : AffPlane F d) (Q.chart : AffPlane F d) := by
      intro hagree
      exact hcollision0.1
        (lineConditionedPlanesAgreeOnLine_of_planesAgreeOnInter
          (F := F) (Tplane := Tplane) (sample := sampleOf t0.1) (by
            simpa [sampleOf, lineConditionedBaseParamEquiv, lineConditionedLeftPlane,
              lineConditionedRightPlane, lineConditionedLeftThroughLine,
              lineConditionedRightThroughLine, P, Q] using hagree))
    let Traw : AffPlane F d → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw Tplane
    have hrawDeg : PlaneTableDegreeLE Traw r :=
      RS97PlaneSetTableDegreeLE.asRaw hTdeg
    have hnotRaw :
        ¬ planesAgreeOnInter (Traw (P.chart : AffPlane F d))
          (Traw (Q.chart : AffPlane F d))
          (P.chart : AffPlane F d) (Q.chart : AffPlane F d) := by
      simpa [Traw, rs97PlaneSetTableAsRaw_apply] using hnotInter
    have hcardRaw :=
      hrawDeg.twoLineAgreeSet_card_le_of_not_planesAgreeOnInter
        (p := (P.chart : AffPlane F d)) (q := (Q.chart : AffPlane F d))
        (ℓp := ℓp) (ℓq := ℓq) hcharts hnotRaw
    have hcard :
        (twoLineAgreeSet (Tplane P) (Tplane Q) ℓp ℓq).card ≤ r := by
      simpa [Traw, rs97PlaneSetTableAsRaw_apply] using hcardRaw
    let stOf : HitFiber → Fin 2 → F :=
      fun t => lineConditionedLeftCoordAtPoint (F := F) (sampleOf t.1)
    let suOf : HitFiber → Fin 2 → F :=
      fun t => lineConditionedRightCoordAtPoint (F := F) (sampleOf t.1)
    have hst : ∀ t : HitFiber,
        (P.chart : AffPlane F d).pointAt (stOf t) = (L.chart : AffLine F d).pointAt t.1 := by
      intro t
      simpa [stOf, sampleOf, lineConditionedBaseParamEquiv, lineConditionedLeftCoordAtPoint,
        lineConditionedPoint, lineConditionedLine, lineConditionedParam,
        lineConditionedLeftPlane, lineConditionedLeftThroughLine, L, P] using
        coordOfPoint_spec (lineConditionedLeftPlane (F := F) (sampleOf t.1))
          (lineConditionedPoint (F := F) (sampleOf t.1))
          (lineConditionedPoint_mem_left (F := F) (sampleOf t.1))
    have hsu : ∀ t : HitFiber,
        (Q.chart : AffPlane F d).pointAt (suOf t) = (L.chart : AffLine F d).pointAt t.1 := by
      intro t
      simpa [suOf, sampleOf, lineConditionedBaseParamEquiv, lineConditionedRightCoordAtPoint,
        lineConditionedPoint, lineConditionedLine, lineConditionedParam,
        lineConditionedRightPlane, lineConditionedRightThroughLine, L, Q] using
        coordOfPoint_spec (lineConditionedRightPlane (F := F) (sampleOf t.1))
          (lineConditionedPoint (F := F) (sampleOf t.1))
          (lineConditionedPoint_mem_right (F := F) (sampleOf t.1))
    have hcover : ∀ t : HitFiber,
        ∃ u : F, ℓp.pointAt u = stOf t ∧ ℓq.pointAt u = suOf t := by
      intro t
      exact hcharts.covers ((L.chart : AffLine F d).pointAt t.1)
        (stOf t) (suOf t) (hst t) (hsu t)
    let paramOf : HitFiber → F := fun t => Classical.choose (hcover t)
    have hparam_left : ∀ t : HitFiber, ℓp.pointAt (paramOf t) = stOf t := by
      intro t
      exact (Classical.choose_spec (hcover t)).1
    have hparam_right : ∀ t : HitFiber, ℓq.pointAt (paramOf t) = suOf t := by
      intro t
      exact (Classical.choose_spec (hcover t)).2
    have hparam_mem : ∀ t : HitFiber,
        paramOf t ∈ twoLineAgreeSet (Tplane P) (Tplane Q) ℓp ℓq := by
      intro t
      have hagree :
          MvPolynomial.eval (stOf t) (Tplane P) =
            MvPolynomial.eval (suOf t) (Tplane Q) := by
        simpa [stOf, suOf, sampleOf, lineConditionedBaseParamEquiv,
          lineConditionedLeftCoordAtPoint, lineConditionedRightCoordAtPoint,
          lineConditionedLeftPlane, lineConditionedRightPlane, lineConditionedLeftThroughLine,
          lineConditionedRightThroughLine, P, Q] using t.2.2
      simp [twoLineAgreeSet, hparam_left t, hparam_right t, hagree]
    let agreeParams :=
      {u : F // u ∈ twoLineAgreeSet (Tplane P) (Tplane Q) ℓp ℓq}
    let embed : HitFiber → agreeParams := fun t => ⟨paramOf t, hparam_mem t⟩
    have hembed_inj : Function.Injective embed := by
      intro s t hst_eq
      have hparam : paramOf s = paramOf t := congrArg Subtype.val hst_eq
      apply Subtype.ext
      apply RS97Line.pointAt_injective L.chart
      calc
        (L.chart : AffLine F d).pointAt s.1
            = (P.chart : AffPlane F d).pointAt (stOf s) := (hst s).symm
        _ = (P.chart : AffPlane F d).pointAt (ℓp.pointAt (paramOf s)) := by
              rw [← hparam_left s]
        _ = (P.chart : AffPlane F d).pointAt (ℓp.pointAt (paramOf t)) := by
              rw [hparam]
        _ = (P.chart : AffPlane F d).pointAt (stOf t) := by
              rw [hparam_left t]
        _ = (L.chart : AffLine F d).pointAt t.1 := hst t
    have hle_embed :
        Fintype.card HitFiber ≤ Fintype.card agreeParams :=
      Fintype.card_le_of_injective embed hembed_inj
    have hagree_card :
        Fintype.card agreeParams =
          (twoLineAgreeSet (Tplane P) (Tplane Q) ℓp ℓq).card := by
      simp [agreeParams]
    exact hle_embed.trans (by simpa [hagree_card] using hcard)

/-- The selected-line collision residual has Schwartz-Zippel mass at most
`r / |F|` under the line-conditioned sampler. -/
theorem eventProb_lineConditionedDisagreeingLinePointCollision_le
    {d : ℕ} {Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let Base := LineConditionedPlanePairBase (F := F) (d := d)
  let E : (Σ _ : Base, F) → Prop := fun sample =>
    lineConditionedDisagreeingLinePointCollision (F := F) Tplane
      ((lineConditionedBaseParamEquiv (F := F) (d := d)).symm sample)
  have hreindex :
      eventProb (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) =
        eventProb E := by
    refine Probability.eventProb_equiv
      (lineConditionedBaseParamEquiv (F := F) (d := d))
      (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) E ?_
    intro sample
    simp [E]
  have hfiber :
      ∀ base : Base,
        Fintype.card {t : F // E ⟨base, t⟩} ≤ r := by
    intro base
    simpa [E, Base] using
      lineConditionedDisagreeingLinePointCollision_paramFiber_card_le
        (F := F) hTdeg base
  have hcount :
      eventProb E ≤
        (r : ℝ) * (Fintype.card Base : ℝ) /
          (Fintype.card (Σ _ : Base, F) : ℝ) := by
    exact eventProb_sigma_event_le_mul_base_card_div_of_fiber_card_le
      (ι := Base) (β := fun _ : Base => F) (E := E) (N := r)
      (fun base =>
        lineConditionedDisagreeingLinePointCollisionParamFiber_fintype
          (F := F) (Tplane := Tplane) base)
      hfiber
  have htotal :
      Fintype.card (Σ _ : Base, F) =
        Fintype.card Base * Fintype.card F := by
    rw [Fintype.card_sigma]
    simp [Finset.sum_const]
  have hsimplify :
      (r : ℝ) * (Fintype.card Base : ℝ) /
          (Fintype.card (Σ _ : Base, F) : ℝ) ≤
        (r : ℝ) / (Fintype.card F : ℝ) := by
    by_cases hbase_zero : Fintype.card Base = 0
    · have htotal_zero : Fintype.card (Σ _ : Base, F) = 0 := by
        rw [htotal, hbase_zero, Nat.zero_mul]
      rw [hbase_zero, htotal_zero]
      have hnonneg : 0 ≤ (r : ℝ) / (Fintype.card F : ℝ) := by
        positivity
      simpa using hnonneg
    · have hbase_pos : (0 : ℝ) < (Fintype.card Base : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hbase_zero
      have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
        exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
          0 < Fintype.card F)
      rw [htotal, Nat.cast_mul]
      field_simp [ne_of_gt hbase_pos, ne_of_gt hF_pos]
      exact le_rfl
  rw [hreindex]
  exact hcount.trans hsimplify

/-- Literal Claim 4.7 split in probability form: the point-agreement
not-both-planewise event is covered by the selected-line not-both-planewise
event plus the Schwartz-Zippel collision residual. -/
theorem eventProb_lineConditionedPointAgreeNotBothPlanewise_le_selectedLineNotBoth_add_collision
    {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    eventProb (lineConditionedPointAgreeNotBothPlanewise (F := F) (r := r)
        Tplane delta) ≤
      eventProb (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
        Tplane delta) +
        eventProb (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) := by
  calc
    eventProb (lineConditionedPointAgreeNotBothPlanewise (F := F) (r := r)
        Tplane delta)
        ≤ eventProb
            (fun sample : LineConditionedPointPlanePairSample (F := F) (d := d) =>
              lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
                Tplane delta sample ∨
                lineConditionedDisagreeingLinePointCollision (F := F) Tplane sample) :=
          Probability.eventProb_mono fun sample hsample =>
            lineConditionedPointAgreeNotBothPlanewise_imp_selectedLineNotBoth_or_collision
              (F := F) (sample := sample) hsample
    _ ≤ eventProb (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r)
          Tplane delta) +
        eventProb (lineConditionedDisagreeingLinePointCollision (F := F) Tplane) :=
          Probability.eventProb_or_le
            (lineConditionedSelectedLineNotBothPlanewise (F := F) (r := r) Tplane delta)
            (lineConditionedDisagreeingLinePointCollision (F := F) Tplane)

/--
Claim 4.7 residual for the line-conditioned sampler: comparing the two plane polynomials at the
sampled point costs only the selected-line Schwartz-Zippel collision term `r / |F|`, beyond the
Lemma 4.6 pair event and the two sampler diagonal losses `1 / |F|`.
-/
theorem eventProb_lineConditionedPointAgreeNotBothPlanewise_le_notBothPlanewise_add_two_inv_card_add_r_div_card_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedPointAgreeNotBothPlanewise (F := F) (r := r)
        Tplane delta) ≤
      rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  have hsplit :=
    eventProb_lineConditionedPointAgreeNotBothPlanewise_le_selectedLineNotBoth_add_collision
      (F := F) (r := r) Tplane delta
  have hselected :=
    eventProb_lineConditionedSelectedLineNotBothPlanewise_le_notBothPlanewise_add_two_inv_card_dimGe3
      (F := F) (n := n) hn (r := r) Tplane delta
  have hcollision :=
    eventProb_lineConditionedDisagreeingLinePointCollision_le
      (F := F) (Tplane := Tplane) (r := r) hTdeg
  linarith

/-- The line-conditioned double-bad Claim 4.8 event is controlled by the
literal Lemma 4.6/Claim 4.7 residual. -/
theorem eventProb_lineConditionedDoubleBadAccept_le_notBothPlanewise_add_two_inv_card_add_r_div_card_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tpoint : (Fin (n + 1) → F) → F)
    (Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedDoubleBadAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  exact
    (eventProb_lineConditionedDoubleBadAccept_le_pointAgreeNotBothPlanewise
      (F := F) (r := r) Tpoint Tplane delta).trans
      (eventProb_lineConditionedPointAgreeNotBothPlanewise_le_notBothPlanewise_add_two_inv_card_add_r_div_card_dimGe3
        (F := F) (n := n) hn (r := r) Tplane delta hTdeg)

/--
Claim 4.7-style line-conditioned split with the collision residual bounded by
the explicit low-degree term `r / |F|`.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_selectedLineImpermissible_add_r_div_card
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  have hsplit :=
    eventProb_lineConditionedUnsupportedDoubleAccept_le_selectedLineImpermissible_add_collision
      (F := F) (r := r) Tpoint Tplane delta
  have hcollision :=
    eventProb_lineConditionedDisagreeingLinePointCollision_le
      (F := F) hTdeg
  linarith

/--
Claim 4.7-style unsupported double-acceptance bound after replacing the
selected-line bad event by the pulled-back plane-pair bad event.  The only
remaining sampler-local losses are the diagonal `1 / |F|` and the
Schwartz-Zippel collision term `r / |F|`.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_pairImpermissible_pullback_add_inv_card_add_r_div_card_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tpoint : (Fin (n + 1) → F) → F)
    (Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := n + 1) =>
          rs97PlaneSetPairAccepts Tplane
              (lineConditionedLeftPlane (F := F) sample,
                lineConditionedRightPlane (F := F) sample) ∧
            ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
              (lineConditionedLeftPlane (F := F) sample)
              (lineConditionedRightPlane (F := F) sample)) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  have hunsupported :=
    eventProb_lineConditionedUnsupportedDoubleAccept_le_selectedLineImpermissible_add_r_div_card
      (F := F) (r := r) Tpoint Tplane delta hTdeg
  have hselected :=
    eventProb_lineConditionedSelectedLineImpermissible_le_pairImpermissible_pullback_add_inv_card_dimGe3
      (F := F) (n := n) hn (Tplane := Tplane) (r := r) (delta := delta)
  linarith

/--
Dimension-`3` specialization of the line-conditioned unsupported
double-acceptance bound against the pulled-back plane-pair bad event.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_pairImpermissible_pullback_add_inv_card_add_r_div_card
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      eventProb
        (fun sample : LineConditionedPointPlanePairSample (F := F) (d := 3) =>
          rs97PlaneSetPairAccepts Tplane
              (lineConditionedLeftPlane (F := F) sample,
                lineConditionedRightPlane (F := F) sample) ∧
            ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
              (lineConditionedLeftPlane (F := F) sample)
              (lineConditionedRightPlane (F := F) sample)) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  exact
    eventProb_lineConditionedUnsupportedDoubleAccept_le_pairImpermissible_pullback_add_inv_card_add_r_div_card_dimGe3
      (F := F) (n := 2) (by omega) Tpoint Tplane delta hTdeg

/--
Claim 4.7-style bound on line-conditioned unsupported double acceptance: it is at most the
impermissible accepting-pair probability (the event of Lemma 4.6) plus explicit losses. The two
`1 / |F|` losses are the selected-line diagonal and the pullback diagonal; the
`r / |F|` loss is the Schwartz-Zippel collision term on the selected line.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_impermissible_add_two_inv_card_add_r_div_card_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tpoint : (Fin (n + 1) → F) → F)
    (Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  have hpull :=
    eventProb_lineConditionedUnsupportedDoubleAccept_le_pairImpermissible_pullback_add_inv_card_add_r_div_card_dimGe3
      (F := F) (n := n) hn (r := r) Tpoint Tplane delta hTdeg
  have hpullNamed :
      eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
          Tpoint Tplane delta) ≤
        eventProb
          (lineConditionedPairImpermissiblePullback (F := F) (r := r)
            Tplane delta) +
          1 / (Fintype.card F : ℝ) +
          (r : ℝ) / (Fintype.card F : ℝ) := by
    exact hpull
  have hpair :=
    eventProb_lineConditionedPairImpermissible_pullback_le_impermissible_add_inv_card_dimGe3
      (F := F) (n := n) hn (Tplane := Tplane) (r := r) (delta := delta)
  linarith

/--
The line-conditioned double-bad Claim 4.8 event is controlled by the same
Lemma 4.6/Claim 4.7 residual as unsupported double acceptance.
-/
theorem eventProb_lineConditionedDoubleBadAccept_le_impermissible_add_two_inv_card_add_r_div_card_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tpoint : (Fin (n + 1) → F) → F)
    (Tplane : RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedDoubleBadAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  exact
    (eventProb_lineConditionedDoubleBadAccept_le_unsupportedDoubleAccept
      (F := F) (r := r) Tpoint Tplane delta).trans
      (eventProb_lineConditionedUnsupportedDoubleAccept_le_impermissible_add_two_inv_card_add_r_div_card_dimGe3
        (F := F) (n := n) hn (r := r) Tpoint Tplane delta hTdeg)

/--
Dimension-`3` specialization of the line-conditioned unsupported
double-acceptance bound with the RS97 Lemma 4.6 impermissible-pair term.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_impermissible_add_two_inv_card_add_r_div_card
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  exact
    eventProb_lineConditionedUnsupportedDoubleAccept_le_impermissible_add_two_inv_card_add_r_div_card_dimGe3
      (F := F) (n := 2) (by omega) Tpoint Tplane delta hTdeg

/--
Dimension-`3` specialization of the line-conditioned double-bad bound.
-/
theorem eventProb_lineConditionedDoubleBadAccept_le_impermissible_add_two_inv_card_add_r_div_card
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (lineConditionedDoubleBadAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        1 / (Fintype.card F : ℝ) +
        1 / (Fintype.card F : ℝ) +
        (r : ℝ) / (Fintype.card F : ℝ) := by
  exact
    eventProb_lineConditionedDoubleBadAccept_le_impermissible_add_two_inv_card_add_r_div_card_dimGe3
      (F := F) (n := 2) (by omega) Tpoint Tplane delta hTdeg

/--
Claim 4.7 in the line-conditioned sampler, with the low-degree selected-line collision residual
already bounded.

The remaining hypothesis is the Lemma 4.6-style bound on the selected-line impermissible event
under this sampler. The theorem then adds only the Schwartz-Zippel residual `r / |F|`, assumed
below the same `rho` scale.
-/
theorem eventProb_lineConditionedUnsupportedDoubleAccept_le_Crho_of_selectedLineImpermissible_le
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {delta rho C : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hselected :
      eventProb (lineConditionedSelectedLineImpermissible (F := F) (r := r)
        Tplane delta) ≤ C * rho)
    (hrate : (r : ℝ) / (Fintype.card F : ℝ) ≤ rho) :
    eventProb (lineConditionedUnsupportedDoubleAccepts (F := F) (r := r)
        Tpoint Tplane delta) ≤
      (C + 1) * rho := by
  have hsplit :=
    eventProb_lineConditionedUnsupportedDoubleAccept_le_selectedLineImpermissible_add_r_div_card
      (F := F) (r := r) Tpoint Tplane delta hTdeg
  nlinarith

end RS97PlaneSet

/-- Common ambient points of an ordered pair of geometric planes. -/
abbrev rs97PlaneSetSamePointCommonPoint
    (pq : RS97PlaneSet F 3 × RS97PlaneSet F 3) :=
  {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1}

/-- The fixed ordered-pair fiber of the geometric small line-hit event. -/
abbrev rs97PlaneSetSamePointSmallLineAgreementHitFiber
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (pq : RS97PlaneSet F 3 × RS97PlaneSet F 3) :=
  {x : rs97PlaneSetSamePointCommonPoint (F := F) pq //
    rs97PlaneSetSamePointSmallLineAgreementHit Tplane r
      ((rs97PlaneSetSamePointPairFiberEquiv (F := F)).symm ⟨pq, x⟩)}

noncomputable instance rs97PlaneSetSamePointCommonPoint_fintype
    (pq : RS97PlaneSet F 3 × RS97PlaneSet F 3) :
    Fintype (rs97PlaneSetSamePointCommonPoint (F := F) pq) :=
  Fintype.ofFinite _

noncomputable instance rs97PlaneSetSamePointSmallLineAgreementHitFiber_fintype
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (pq : RS97PlaneSet F 3 × RS97PlaneSet F 3) :
    Fintype
      (rs97PlaneSetSamePointSmallLineAgreementHitFiber (F := F) Tplane r pq) :=
  Fintype.ofFinite _

/-- A small line-hit gives agreement at the sampled point's plane coordinates. -/
theorem rs97PlaneSetSamePointSmallLineAgreementHit_coord_agree
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    {sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    (hsmall : rs97PlaneSetSamePointSmallLineAgreementHit Tplane r sample) :
    MvPolynomial.eval
        (RS97PlaneSet.coordOfPoint
          (rs97PlaneSetSamePointPair (F := F) sample).1 sample.1 sample.2.1.2)
        (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1) =
      MvPolynomial.eval
        (RS97PlaneSet.coordOfPoint
          (rs97PlaneSetSamePointPair (F := F) sample).2 sample.1 sample.2.2.2)
        (Tplane (rs97PlaneSetSamePointPair (F := F) sample).2) := by
  rcases hsmall with
    ⟨_ℓ, _hline, ℓp, ℓq, _hcharts, _hcard, t, ht, hp, hq⟩
  have hleft :
      ℓp.pointAt t =
        RS97PlaneSet.coordOfPoint
          (rs97PlaneSetSamePointPair (F := F) sample).1 sample.1 sample.2.1.2 := by
    apply RS97Plane.pointAt_injective
      (rs97PlaneSetSamePointPair (F := F) sample).1.chart
    exact hp.trans
      (RS97PlaneSet.coordOfPoint_spec
        (rs97PlaneSetSamePointPair (F := F) sample).1 sample.1 sample.2.1.2).symm
  have hright :
      ℓq.pointAt t =
        RS97PlaneSet.coordOfPoint
          (rs97PlaneSetSamePointPair (F := F) sample).2 sample.1 sample.2.2.2 := by
    apply RS97Plane.pointAt_injective
      (rs97PlaneSetSamePointPair (F := F) sample).2.chart
    exact hq.trans
      (RS97PlaneSet.coordOfPoint_spec
        (rs97PlaneSetSamePointPair (F := F) sample).2 sample.1 sample.2.2.2).symm
  simpa [twoLineAgreeSet, hleft, hright] using ht

/--
For a fixed ordered pair of geometric planes, the small line-hit event has at
most `r` common-point witnesses.  One small-hit witness fixes aligned
intersection charts; every other hit in the same pair fiber injects into the
same `twoLineAgreeSet`.
-/
theorem rs97PlaneSetSamePointSmallLineAgreementHit_pairFiber_card_le
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ)
    (pq : RS97PlaneSet F 3 × RS97PlaneSet F 3) :
    Fintype.card
        (rs97PlaneSetSamePointSmallLineAgreementHitFiber (F := F) Tplane r pq) ≤
      r := by
  classical
  let HitFiber :=
    rs97PlaneSetSamePointSmallLineAgreementHitFiber (F := F) Tplane r pq
  change Fintype.card HitFiber ≤ r
  by_cases hzero : Fintype.card HitFiber = 0
  · rw [hzero]
    exact Nat.zero_le r
  · have hnonempty : Nonempty HitFiber :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hzero)
    let x0 : HitFiber := Classical.choice hnonempty
    have hsmall0 :
        rs97PlaneSetSamePointSmallLineAgreementHit Tplane r
          ((rs97PlaneSetSamePointPairFiberEquiv (F := F)).symm ⟨pq, x0.1⟩) :=
      x0.2
    rcases hsmall0 with ⟨ℓ, hline, ℓp, ℓq, hcharts, hcard, _t0, _ht0, _hp0, _hq0⟩
    let stOf (x : HitFiber) : Fin 2 → F :=
      RS97PlaneSet.coordOfPoint pq.1 x.1.1 x.1.2.1
    let suOf (x : HitFiber) : Fin 2 → F :=
      RS97PlaneSet.coordOfPoint pq.2 x.1.1 x.1.2.2
    have hst_spec : ∀ x : HitFiber,
        (pq.1.chart : AffPlane F 3).pointAt (stOf x) = x.1.1 := by
      intro x
      exact RS97PlaneSet.coordOfPoint_spec pq.1 x.1.1 x.1.2.1
    have hsu_spec : ∀ x : HitFiber,
        (pq.2.chart : AffPlane F 3).pointAt (suOf x) = x.1.1 := by
      intro x
      exact RS97PlaneSet.coordOfPoint_spec pq.2 x.1.1 x.1.2.2
    have hcover : ∀ x : HitFiber,
        ∃ t : F, ℓp.pointAt t = stOf x ∧ ℓq.pointAt t = suOf x := by
      intro x
      simpa [rs97PlaneSetSamePointPairFiberEquiv, rs97PlaneSetSamePointPair,
        stOf, suOf] using
        hcharts.covers x.1.1 (stOf x) (suOf x) (hst_spec x) (hsu_spec x)
    let paramOf : HitFiber → F := fun x => Classical.choose (hcover x)
    have hparam_left : ∀ x : HitFiber, ℓp.pointAt (paramOf x) = stOf x := by
      intro x
      exact (Classical.choose_spec (hcover x)).1
    have hparam_right : ∀ x : HitFiber, ℓq.pointAt (paramOf x) = suOf x := by
      intro x
      exact (Classical.choose_spec (hcover x)).2
    have hparam_mem : ∀ x : HitFiber,
        paramOf x ∈ twoLineAgreeSet (Tplane pq.1) (Tplane pq.2) ℓp ℓq := by
      intro x
      have hagreeSample :=
        rs97PlaneSetSamePointSmallLineAgreementHit_coord_agree
          (Tplane := Tplane) (r := r)
          (sample := (rs97PlaneSetSamePointPairFiberEquiv (F := F)).symm ⟨pq, x.1⟩)
          x.2
      have hagree :
          MvPolynomial.eval (stOf x) (Tplane pq.1) =
            MvPolynomial.eval (suOf x) (Tplane pq.2) := by
        simpa [rs97PlaneSetSamePointPairFiberEquiv, rs97PlaneSetSamePointPair,
          stOf, suOf] using hagreeSample
      simp [twoLineAgreeSet, hparam_left x, hparam_right x, hagree]
    let agreeParams :=
      {t : F // t ∈ twoLineAgreeSet (Tplane pq.1) (Tplane pq.2) ℓp ℓq}
    let embed : HitFiber → agreeParams :=
      fun x => ⟨paramOf x, hparam_mem x⟩
    have hembed_inj : Function.Injective embed := by
      intro x y hxy
      have hparam : paramOf x = paramOf y := congrArg Subtype.val hxy
      apply Subtype.ext
      apply Subtype.ext
      have hst_eq : stOf x = stOf y := by
        rw [← hparam_left x, ← hparam_left y, hparam]
      have hx_eq : x.1.1 = y.1.1 := by
        rw [← hst_spec x, ← hst_spec y, hst_eq]
      exact hx_eq
    have hle_embed :
        Fintype.card HitFiber ≤ Fintype.card agreeParams :=
      Fintype.card_le_of_injective embed hembed_inj
    have hagree_card :
        Fintype.card agreeParams =
          (twoLineAgreeSet (Tplane pq.1) (Tplane pq.2) ℓp ℓq).card := by
      simp [agreeParams]
    have hle :
        Fintype.card HitFiber ≤
          (twoLineAgreeSet (Tplane pq.1) (Tplane pq.2) ℓp ℓq).card := by
      simpa [hagree_card] using hle_embed
    exact hle.trans hcard

/-- The geometric same-point small line-hit event has probability at most `r/|F|`. -/
theorem eventProb_rs97PlaneSetSamePointSmallLineAgreementHit_le
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) :
    eventProb (rs97PlaneSetSamePointSmallLineAgreementHit Tplane r) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  classical
  let FiberSample :=
    Σ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
      rs97PlaneSetSamePointCommonPoint (F := F) pq
  let fiberEvent : FiberSample → Prop :=
    fun sample =>
      rs97PlaneSetSamePointSmallLineAgreementHit Tplane r
        ((rs97PlaneSetSamePointPairFiberEquiv (F := F)).symm sample)
  have hreindex :
      eventProb (rs97PlaneSetSamePointSmallLineAgreementHit Tplane r) =
        eventProb fiberEvent := by
    refine Probability.eventProb_equiv
      (rs97PlaneSetSamePointPairFiberEquiv (F := F))
      (rs97PlaneSetSamePointSmallLineAgreementHit Tplane r)
      fiberEvent ?_
    intro sample
    rfl
  have hfiber :
      ∀ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
        Fintype.card {x : rs97PlaneSetSamePointCommonPoint (F := F) pq //
          fiberEvent ⟨pq, x⟩} ≤ r := by
    intro pq
    change
      Fintype.card
        (rs97PlaneSetSamePointSmallLineAgreementHitFiber (F := F) Tplane r pq) ≤ r
    exact rs97PlaneSetSamePointSmallLineAgreementHit_pairFiber_card_le Tplane r pq
  have hcount :
      eventProb fiberEvent ≤
        (r : ℝ) *
            (Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) : ℝ) /
          (Fintype.card FiberSample : ℝ) := by
    exact eventProb_sigma_event_le_mul_base_card_div_of_fiber_card_le
      (ι := RS97PlaneSet F 3 × RS97PlaneSet F 3)
      (β := fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        rs97PlaneSetSamePointCommonPoint (F := F) pq)
      (E := fiberEvent)
      (N := r)
      (fun pq =>
        rs97PlaneSetSamePointSmallLineAgreementHitFiber_fintype
          (F := F) Tplane r pq)
      hfiber
  have hFiberSampleCard :
      Fintype.card FiberSample =
        Fintype.card F * Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) := by
    have hsame := samePointSample_card_eq_cardF_mul_pair_card (F := F)
    have hcongr :=
      Fintype.card_congr (rs97PlaneSetSamePointPairFiberEquiv (F := F))
    rw [← hcongr]
    exact hsame
  have hsimplify :
      (r : ℝ) *
          (Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) : ℝ) /
        (Fintype.card FiberSample : ℝ) =
      (r : ℝ) / (Fintype.card F : ℝ) := by
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card F)
    have hpairs_pos_nat :
        0 < Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) :=
      Fintype.card_pos_iff.mpr
        ⟨(RS97PlaneSet.coordinatePlane3 F, RS97PlaneSet.coordinatePlane3 F)⟩
    have hpairs_pos :
        (0 : ℝ) <
          (Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) : ℝ) := by
      exact_mod_cast hpairs_pos_nat
    rw [hFiberSampleCard, Nat.cast_mul]
    field_simp [ne_of_gt hq_pos, ne_of_gt hpairs_pos]
  rw [hreindex]
  exact hcount.trans_eq hsimplify

/--
Double acceptance over the same queried point forces the two sampled plane polynomials to agree
at that point in their chosen charts.
-/
theorem rs97PlaneSetSamePointPair_agreesAtQuery_of_doubleAccepts
    {Tpoint : (Fin 3 → F) → F}
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    (haccept : rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane sample) :
    MvPolynomial.eval
        (RS97PlaneSet.coordOfPoint
          (rs97PlaneSetSamePointPair (F := F) sample).1 sample.1 sample.2.1.2)
        (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1) =
      MvPolynomial.eval
        (RS97PlaneSet.coordOfPoint
          (rs97PlaneSetSamePointPair (F := F) sample).2 sample.1 sample.2.2.2)
        (Tplane (rs97PlaneSetSamePointPair (F := F) sample).2) := by
  rcases sample with ⟨x, P, Q⟩
  have hleft :
      MvPolynomial.eval (RS97PlaneSet.coordOfPoint P.1 x P.2) (Tplane P.1) =
        Tpoint x := by
    simpa [rs97PlaneSetSamePointDoubleAccepts, rs97PlaneSetPlanePointAcceptsAt,
      rs97PlaneSetPlanePointAccepts, RS97PlaneSet.coordOfPoint_spec] using haccept.1
  have hright :
      MvPolynomial.eval (RS97PlaneSet.coordOfPoint Q.1 x Q.2) (Tplane Q.1) =
        Tpoint x := by
    simpa [rs97PlaneSetSamePointDoubleAccepts, rs97PlaneSetPlanePointAcceptsAt,
      rs97PlaneSetPlanePointAccepts, RS97PlaneSet.coordOfPoint_spec] using haccept.2
  exact hleft.trans hright.symm

/--
Pointwise geometric same-point reduction: if two accepting views through the same
point have charts intersecting in a line, then either the plane-pair test
accepts, or the shared query lands in the aligned line-agreement set.
-/
theorem rs97PlaneSetSamePointDoubleAccepts_imp_pairAccepts_or_exists_twoLineAgreeSet
    {Tpoint : (Fin 3 → F) → F}
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F}
    {sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    {ℓ : AffLine F 3}
    (hline :
      ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).lineIntersection
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) ℓ)
    (haccept : rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane sample) :
    rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair (F := F) sample) ∨
      ∃ ℓp ℓq : AffLine F 2,
        IntersectionLineCharts
          ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3)
          ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) ℓp ℓq ∧
          ∃ t : F,
            t ∈ twoLineAgreeSet
              (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1)
              (Tplane (rs97PlaneSetSamePointPair sample).2) ℓp ℓq ∧
            ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).pointAt
                (ℓp.pointAt t) = sample.1 ∧
            ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3).pointAt
                (ℓq.pointAt t) = sample.1 := by
  by_cases hpq : rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair (F := F) sample)
  · exact Or.inl hpq
  · obtain ⟨ℓp, ℓq, hcharts⟩ :=
      exists_intersectionLineCharts_of_lineIntersection_of_indep
        (rs97PlaneSetSamePointPair (F := F) sample).1.chart.property
        (rs97PlaneSetSamePointPair (F := F) sample).2.chart.property
        hline
    let st : Fin 2 → F :=
      RS97PlaneSet.coordOfPoint
        (rs97PlaneSetSamePointPair (F := F) sample).1 sample.1 sample.2.1.2
    let su : Fin 2 → F :=
      RS97PlaneSet.coordOfPoint
        (rs97PlaneSetSamePointPair (F := F) sample).2 sample.1 sample.2.2.2
    have hst :
        ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).pointAt
            st = sample.1 :=
      RS97PlaneSet.coordOfPoint_spec
        (rs97PlaneSetSamePointPair (F := F) sample).1 sample.1 sample.2.1.2
    have hsu :
        ((rs97PlaneSetSamePointPair (F := F) sample).2.chart : AffPlane F 3).pointAt
            su = sample.1 :=
      RS97PlaneSet.coordOfPoint_spec
        (rs97PlaneSetSamePointPair (F := F) sample).2 sample.1 sample.2.2.2
    have hagree :
        MvPolynomial.eval st (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1) =
          MvPolynomial.eval su (Tplane (rs97PlaneSetSamePointPair (F := F) sample).2) := by
      simpa [st, su] using
        rs97PlaneSetSamePointPair_agreesAtQuery_of_doubleAccepts haccept
    obtain ⟨t, htp, htq⟩ := hcharts.covers sample.1 st su hst hsu
    have hmem :
        t ∈ twoLineAgreeSet
          (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1)
          (Tplane (rs97PlaneSetSamePointPair sample).2) ℓp ℓq := by
      simp [twoLineAgreeSet, htp, htq, hagree]
    exact Or.inr ⟨ℓp, ℓq, hcharts, t, hmem, by rw [htp, hst], by rw [htq, hsu]⟩

/-- A rejecting geometric same-point collision is a small line hit. -/
theorem rs97PlaneSetSamePoint_lineAgreementCollision_imp_smallLineHit_of_reject
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    {sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    {ℓ : AffLine F 3} {ℓp ℓq : AffLine F 2}
    (hline :
      ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).lineIntersection
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) ℓ)
    (hcharts :
      IntersectionLineCharts
        ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3)
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) ℓp ℓq)
    (hreject : ¬ rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair (F := F) sample))
    (hhit :
      ∃ t : F,
        t ∈ twoLineAgreeSet
          (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1)
          (Tplane (rs97PlaneSetSamePointPair sample).2) ℓp ℓq ∧
        ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).pointAt
            (ℓp.pointAt t) = sample.1 ∧
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3).pointAt
            (ℓq.pointAt t) = sample.1) :
    rs97PlaneSetSamePointSmallLineAgreementHit Tplane r sample := by
  let Traw : AffPlane F 3 → MvPolynomial (Fin 2) F := rs97PlaneSetTableAsRaw Tplane
  have hrawDeg : PlaneTableDegreeLE Traw r :=
    RS97PlaneSetTableDegreeLE.asRaw hTdeg
  have hrawReject :
      ¬ planePairAccepts Traw
        (((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3),
          ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3)) := by
    intro hraw
    exact hreject (rs97PlaneSetPairAccepts_of_planePairAccepts_rs97PlaneSetTableAsRaw hraw)
  have hcardRaw :=
    hrawDeg.twoLineAgreeSet_card_le_of_not_planePairAccepts hline hcharts hrawReject
  have hcard :
      (twoLineAgreeSet
        (Tplane (rs97PlaneSetSamePointPair (F := F) sample).1)
        (Tplane (rs97PlaneSetSamePointPair sample).2) ℓp ℓq).card ≤ r := by
    simpa [Traw, rs97PlaneSetTableAsRaw_apply] using hcardRaw
  exact ⟨ℓ, hline, ℓp, ℓq, hcharts, hcard, hhit⟩

/--
For two geometric planes through the same point in `F³`, failure to
line-intersect means they are the same geometric plane.
-/
theorem rs97PlaneSetSamePoint_not_intersect_imp_pair_eq
    {sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    (hnot :
      ¬ ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).intersectByLine
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3)) :
    rs97PlaneSetSamePointPairEq (F := F) sample := by
  by_cases hspan :
      ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).dirSpan =
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3).dirSpan
  · apply RS97PlaneSet.ext_of_chart_points_eq
    apply AffPlane.points_eq_of_dirSpan_eq_of_shared_point
    · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact sample.2.1.2
    · rw [← AffPlane.mem_points, RS97PlaneSet.chart_points]
      exact sample.2.2.2
    · exact hspan
  · exact False.elim
      (hnot (AffPlane.intersectByLine_of_indep_of_dirSpan_ne
        (rs97PlaneSetSamePointPair (F := F) sample).1.chart.property
        (rs97PlaneSetSamePointPair (F := F) sample).2.chart.property
        hspan))

/-- The diagonal in a geometric same-point fiber has probability at most `1/|F|`. -/
theorem eventProb_rs97PlaneSetSamePointPair_eq_le_inv_card :
    eventProb (rs97PlaneSetSamePointPairEq (F := F)) ≤
        1 / (Fintype.card F : ℝ) := by
  classical
  let : ∀ x : Fin 3 → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  rw [eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
    (a₀ := (0 : Fin 3 → F))
    (β := fun x : Fin 3 → F =>
      RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x)
    (fun x => by
      rw [Fintype.card_prod, Fintype.card_prod,
        RS97PlaneSet.through_card_eq (F := F) x (0 : Fin 3 → F)])
    (rs97PlaneSetSamePointPairEq (F := F))]
  have hfiber_le : ∀ x : Fin 3 → F,
      eventProb (fun pair :
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetSamePointPairEq (F := F) ⟨x, pair⟩) ≤
          1 / (Fintype.card (RS97PlaneSet.Through (F := F) x) : ℝ) := by
    intro x
    have hdiag :=
      eventProb_prod_diagonal_eq_inv_card
        (Ω := RS97PlaneSet.Through (F := F) x)
    refine (Probability.eventProb_mono ?_).trans_eq hdiag
    intro pair hpair
    exact Subtype.ext hpair
  calc
    Probability.avg (fun x : Fin 3 → F =>
        eventProb (fun pair :
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          rs97PlaneSetSamePointPairEq (F := F) ⟨x, pair⟩))
        ≤ Probability.avg (fun x : Fin 3 → F =>
            1 / (Fintype.card (RS97PlaneSet.Through (F := F) x) : ℝ)) :=
          Probability.avg_le_avg' hfiber_le
    _ ≤ 1 / (Fintype.card F : ℝ) := by
      clear hfiber_le
      have hdirFiber :
          (fun x : Fin 3 → F =>
              1 / (Fintype.card (RS97PlaneSet.Through (F := F) x) : ℝ)) =
            fun _x : Fin 3 → F =>
              1 / (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
        funext x
        rw [RS97PlaneSet.through_card_eq_direction_card_dim3]
      rw [hdirFiber]
      have hconstAvg :
          Probability.avg (fun _x : Fin 3 → F =>
              1 / (Fintype.card (RS97PlaneDirection F 3) : ℝ)) =
            1 / (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
        simp [Probability.avg, Finset.sum_const, nsmul_eq_mul]
      rw [hconstAvg]
      have hqD : (Fintype.card F : ℝ) ≤
          (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
        exact_mod_cast RS97PlaneDirection.card_le_card_dim3 (F := F)
      have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
        exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
          0 < Fintype.card F)
      exact one_div_le_one_div_of_le hq_pos hqD

/-- The non-line-intersection residual in the geometric same-point sampler is diagonal. -/
theorem eventProb_rs97PlaneSetSamePoint_not_intersect_le_inv_card :
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3)) ≤
        1 / (Fintype.card F : ℝ) := by
  exact (Probability.eventProb_mono
    (fun sample hsample =>
      rs97PlaneSetSamePoint_not_intersect_imp_pair_eq hsample)).trans
    eventProb_rs97PlaneSetSamePointPair_eq_le_inv_card

/--
Sharpened pointwise cover for the geometric same-point reduction: a double
accepted sample either already gives an accepting plane pair, gives a small
line hit, or the two sampled geometric planes are outside the line-intersection
sample space.
-/
theorem rs97PlaneSetSamePointDoubleAccepts_imp_pairAccepts_or_smallLineHit_or_not_intersect
    {Tpoint : (Fin 3 → F) → F}
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    {sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    (haccept : rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane sample) :
    rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair (F := F) sample) ∨
      rs97PlaneSetSamePointSmallLineAgreementHit Tplane r sample ∨
        ¬ ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).intersectByLine
          ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) := by
  by_cases hpq : rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair (F := F) sample)
  · exact Or.inl hpq
  · by_cases hinter :
      ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).intersectByLine
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3)
    · obtain ⟨ℓ, hline⟩ := hinter
      have hsplit :=
        rs97PlaneSetSamePointDoubleAccepts_imp_pairAccepts_or_exists_twoLineAgreeSet
          (sample := sample) (ℓ := ℓ) hline haccept
      rcases hsplit with hpair | hcollision
      · exact False.elim (hpq hpair)
      · rcases hcollision with ⟨ℓp, ℓq, hcharts, hhit⟩
        exact Or.inr (Or.inl
          (rs97PlaneSetSamePoint_lineAgreementCollision_imp_smallLineHit_of_reject
            hTdeg hline hcharts hpq hhit))
    · exact Or.inr (Or.inr hinter)

/--
Pointwise bad-event cover for the square-root step of Claim 4.8: two bad accepting views through
the same point either form an impermissible accepting plane pair, hit a small line-agreement
collision, or fall into the diagonal non-line-intersection residual.
-/
theorem rs97PlaneSetSamePointDoubleBadAccepts_imp_pairImpermissible_or_smallLineHit_or_not_intersect
    {Tpoint : (Fin 3 → F) → F}
    {Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F} {r : ℕ} {delta : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    {sample :
      Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x}
    (hbad :
      rs97PlaneSetSamePointDoubleBadAccepts (r := r) Tpoint Tplane delta sample) :
    (rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair (F := F) sample) ∧
        ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
          (rs97PlaneSetSamePointPair (F := F) sample).1
          (rs97PlaneSetSamePointPair sample).2) ∨
      rs97PlaneSetSamePointSmallLineAgreementHit Tplane r sample ∨
        ¬ ((rs97PlaneSetSamePointPair (F := F) sample).1.chart : AffPlane F 3).intersectByLine
          ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3) := by
  have haccept :
      rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane sample := by
    exact ⟨hbad.1.1, hbad.2.1⟩
  have hsplit :=
    rs97PlaneSetSamePointDoubleAccepts_imp_pairAccepts_or_smallLineHit_or_not_intersect
      hTdeg haccept
  rcases hsplit with hpair | hsmall | hnot
  · refine Or.inl ⟨hpair, ?_⟩
    intro hsupport
    rcases hsupport with ⟨g, hgperm, hP, _hQ⟩
    exact hbad.1.2 ⟨g, hgperm, hP⟩
  · exact Or.inr (Or.inl hsmall)
  · exact Or.inr (Or.inr hnot)

/--
Probability form of the geometric same-point cover.  This is the plane-set
analogue of the raw same-point reduction, with the diagonal/non-sampled
line-intersection mass left explicit.
-/
theorem rs97PlaneSetSamePointDoubleAcceptProb_le_pairAccept_add_smallLineHit_add_not_intersect
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    eventProb (rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane) ≤
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample)) +
        eventProb (rs97PlaneSetSamePointSmallLineAgreementHit Tplane r) +
          eventProb (fun sample :
              Σ x : Fin 3 → F,
                RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
            ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
              ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3)) := by
  exact Probability.eventProb_union3_le
    (Bad := rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane)
    (A := fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample))
    (B := rs97PlaneSetSamePointSmallLineAgreementHit Tplane r)
    (C := fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3))
    (fun sample hsample =>
      rs97PlaneSetSamePointDoubleAccepts_imp_pairAccepts_or_smallLineHit_or_not_intersect
        hTdeg hsample)

/--
If the geometric plane-point test accepts with probability at least `gamma`, then
`gamma²` is covered by same-point plane-pair acceptance, small line hits, and
the explicit non-line-intersection mass.
-/
theorem sq_le_rs97PlaneSetSamePointPairAccept_add_smallLineHit_add_not_intersect
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample)) +
        eventProb (rs97PlaneSetSamePointSmallLineAgreementHit Tplane r) +
          eventProb (fun sample :
              Σ x : Fin 3 → F,
                RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
            ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
              ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3)) := by
  have hsq :=
    sq_le_rs97PlaneSetSamePointDoubleAcceptProb_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  have hcover :=
    rs97PlaneSetSamePointDoubleAcceptProb_le_pairAccept_add_smallLineHit_add_not_intersect
      Tpoint Tplane hTdeg
  exact hsq.trans hcover

/--
Same-point cover in `F³` with explicit losses: if `0 ≤ gamma` and plane-point acceptance is at
least `gamma`, then `gamma ^ 2` is at most the same-point plane-pair acceptance, plus the small
line-hit mass, plus `1/|F|`.
-/
theorem sq_le_rs97PlaneSetSamePointPairAccept_add_smallLineHit_add_inv_card
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample)) +
        eventProb (rs97PlaneSetSamePointSmallLineAgreementHit Tplane r) +
          1 / (Fintype.card F : ℝ) := by
  have hcover :=
    sq_le_rs97PlaneSetSamePointPairAccept_add_smallLineHit_add_not_intersect
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  have hdiag :=
    eventProb_rs97PlaneSetSamePoint_not_intersect_le_inv_card (F := F)
  linarith

/--
Same-point reduction in the paper sampler's terms: plane-point acceptance
`gamma` forces `gamma²` to be covered by plane-pair acceptance, the small
line-hit event, and the diagonal `1/|F|` loss.
-/
theorem sq_le_rs97PlaneSetPairAcceptProb_add_smallLineHit_add_inv_card
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      rs97PlaneSetPairAcceptProb Tplane +
        eventProb (rs97PlaneSetSamePointSmallLineAgreementHit Tplane r) +
          1 / (Fintype.card F : ℝ) := by
  have hcover :=
    sq_le_rs97PlaneSetSamePointPairAccept_add_smallLineHit_add_inv_card
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  have hpair :=
    eventProb_rs97PlaneSetSamePointPairAccept_le_pairAcceptProb Tplane
  linarith

/--
Geometric plane-point to plane-pair reduction in the `alphaPlus` scale: plane-point acceptance
`gamma` forces `gamma²` to be covered by the RS97 plane-pair test plus the RS97 Claim 3 loss
`r/|F| + 1/|F|`.
-/
theorem sq_le_rs97PlaneSetPairAcceptProb_add_alphaPlus
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      rs97PlaneSetPairAcceptProb Tplane + alphaPlus (F := F) r := by
  have hcover :=
    sq_le_rs97PlaneSetPairAcceptProb_add_smallLineHit_add_inv_card
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  have hsmall :=
    eventProb_rs97PlaneSetSamePointSmallLineAgreementHit_le Tplane r
  unfold alphaPlus
  linarith

/--
The Theorem 7 same-point reduction in the form needed by the permissible-label
argument: plane-point acceptance squared is covered by same-point pairs
supported by some `delta`-permissible encoding, the conditional impermissible
acceptance term from Theorem 9, and the explicit `alphaPlus` sampler loss.
-/
theorem sq_le_rs97PlaneSetSamePointSupportedByPermissible_add_impermissible_add_alphaPlus
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
          (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2) +
        rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
          alphaPlus (F := F) r := by
  have hcover :=
    sq_le_rs97PlaneSetSamePointPairAccept_add_smallLineHit_add_not_intersect
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  have hsplit :=
    eventProb_rs97PlaneSetSamePointPairAccept_le_supported_add_impermissible
      Tplane r delta
  have himp :=
    eventProb_rs97PlaneSetSamePointPairImpermissibleAccept_le
      Tplane r delta
  have hsmall :=
    eventProb_rs97PlaneSetSamePointSmallLineAgreementHit_le Tplane r
  have hnot :=
    eventProb_rs97PlaneSetSamePoint_not_intersect_le_inv_card (F := F)
  unfold alphaPlus
  linarith

/--
Same-point reduction of Theorem 7 that keeps the double-accept condition on the supported part:
`gamma ^ 2` is at most the supported double-accept mass, plus the impermissible accepting-pair
mass, plus `alphaPlus r`. Unlike the supported-pair cover, the first term can be pushed to the
point marginal (`sq_le_rs97PlaneSetPointExplainedByPermissible_add_impermissible_add_alphaPlus`).
-/
theorem sq_le_rs97PlaneSetSamePointSupportedDoubleAccept_add_impermissible_add_alphaPlus
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      rs97PlaneSetSamePointSupportedDoubleAcceptProb (r := r) Tpoint Tplane delta +
        rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
          alphaPlus (F := F) r := by
  have hsq :=
    sq_le_rs97PlaneSetSamePointDoubleAcceptProb_of_le_planePointAccept
      Tpoint Tplane hgamma_nonneg haccept
  have hcover :=
    Probability.eventProb_union3_le
      (Bad := rs97PlaneSetSamePointDoubleAccepts Tpoint Tplane)
      (A := rs97PlaneSetSamePointSupportedDoubleAccepts
        (r := r) Tpoint Tplane delta)
      (B := fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
          ¬ rs97PlaneSetSamePointSupportedByPermissible
            (r := r) Tplane delta sample)
      (C := fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetSamePointSmallLineAgreementHit Tplane r sample ∨
          ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
            ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3))
      (by
        intro sample hsample
        have hsplit :=
          rs97PlaneSetSamePointDoubleAccepts_imp_pairAccepts_or_smallLineHit_or_not_intersect
            hTdeg hsample
        rcases hsplit with hpair | hsmall | hnot
        · by_cases hsupport :
            rs97PlaneSetSamePointSupportedByPermissible (r := r) Tplane delta sample
          · exact Or.inl ⟨hsample, hsupport⟩
          · exact Or.inr (Or.inl ⟨hpair, hsupport⟩)
        · exact Or.inr (Or.inr (Or.inl hsmall))
        · exact Or.inr (Or.inr (Or.inr hnot)))
  have htail :=
    Probability.eventProb_union3_le
      (Bad := fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetSamePointSmallLineAgreementHit Tplane r sample ∨
          ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
            ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3))
      (A := rs97PlaneSetSamePointSmallLineAgreementHit Tplane r)
      (B := fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
          ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3))
      (C := fun _sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        False)
      (by
        intro sample hsample
        rcases hsample with hsmall | hnot
        · exact Or.inl hsmall
        · exact Or.inr (Or.inl hnot))
  have himp :=
    eventProb_rs97PlaneSetSamePointPairImpermissibleAccept_le
      Tplane r delta
  have hbad_le :
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
          ¬ rs97PlaneSetSamePointSupportedByPermissible
            (r := r) Tplane delta sample) ≤
        rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta := by
    simpa [rs97PlaneSetSamePointSupportedByPermissible] using himp
  have hsmall :=
    eventProb_rs97PlaneSetSamePointSmallLineAgreementHit_le Tplane r
  have hnot :=
    eventProb_rs97PlaneSetSamePoint_not_intersect_le_inv_card (F := F)
  rw [Probability.eventProb_false] at htail
  unfold rs97PlaneSetSamePointSupportedDoubleAcceptProb at *
  unfold alphaPlus
  nlinarith

/--
The double-bad mass is linearly controlled by the impermissible-pair mass plus the low-degree and
diagonal loss `alphaPlus r`. This is the main estimate of the square-root step of Claim 4.8.
-/
theorem rs97PlaneSetSamePointDoubleBadAcceptProb_le_impermissible_add_alphaPlus
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    rs97PlaneSetSamePointDoubleBadAcceptProb (r := r) Tpoint Tplane delta ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        alphaPlus (F := F) r := by
  have hcover := Probability.eventProb_union3_le
    (Bad := rs97PlaneSetSamePointDoubleBadAccepts (r := r) Tpoint Tplane delta)
    (A := fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetPairAccepts Tplane (rs97PlaneSetSamePointPair sample) ∧
        ¬ rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
          (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2)
    (B := rs97PlaneSetSamePointSmallLineAgreementHit Tplane r)
    (C := fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      ¬ ((rs97PlaneSetSamePointPair sample).1.chart : AffPlane F 3).intersectByLine
        ((rs97PlaneSetSamePointPair sample).2.chart : AffPlane F 3))
    (fun sample hsample =>
      rs97PlaneSetSamePointDoubleBadAccepts_imp_pairImpermissible_or_smallLineHit_or_not_intersect
        hTdeg hsample)
  have himp :=
    eventProb_rs97PlaneSetSamePointPairImpermissibleAccept_le Tplane r delta
  have hsmall :=
    eventProb_rs97PlaneSetSamePointSmallLineAgreementHit_le Tplane r
  have hnot :=
    eventProb_rs97PlaneSetSamePoint_not_intersect_le_inv_card (F := F)
  unfold rs97PlaneSetSamePointDoubleBadAcceptProb at *
  unfold alphaPlus
  nlinarith

/--
The single bad plane-point accepting mass satisfies the paper's square-root
bound: its square is controlled by the impermissible-pair mass plus the
low-degree/diagonal sampler loss.
-/
theorem sq_rs97PlaneSetPlanePointBadAcceptProb_le_impermissible_add_alphaPlus
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta ^ (2 : ℕ) ≤
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        alphaPlus (F := F) r := by
  exact
    (sq_rs97PlaneSetPlanePointBadAcceptProb_le_samePointDoubleBadAcceptProb
      (r := r) Tpoint Tplane delta).trans
      (rs97PlaneSetSamePointDoubleBadAcceptProb_le_impermissible_add_alphaPlus
        (r := r) Tpoint Tplane delta hTdeg)

/--
Square-root form of the bad-accept estimate.
-/
theorem rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_impermissible_add_alphaPlus
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta ≤
      Real.sqrt (rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
        alphaPlus (F := F) r) := by
  exact Real.le_sqrt_of_sq_le
    (sq_rs97PlaneSetPlanePointBadAcceptProb_le_impermissible_add_alphaPlus
      (r := r) Tpoint Tplane delta hTdeg)

/--
Linear decomposition of plane-point acceptance: every accepting sample is
either explained at its queried point by a `delta`-permissible global encoding,
or it is a bad accepting sample in the sense controlled by the square-root
lemma above.
-/
theorem rs97PlaneSetPlanePointAcceptProb_le_pointExplainedByPermissible_add_badAcceptProb
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta +
        rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta := by
  have hsplit :=
    rs97PlaneSetPlanePointAcceptProb_le_supportedAcceptProb_add_badAcceptProb
      (r := r) Tpoint Tplane delta
  have hpush :=
    rs97PlaneSetPlanePointSupportedAcceptProb_le_pointExplainedByPermissibleProb
      (r := r) Tpoint Tplane delta
  nlinarith

/--
The square-root bad-event estimate inserted into the linear decomposition: plane-point
acceptance is at most the point mass explained by `delta`-permissible encodings plus
`√(impermissible accepting-pair mass + alphaPlus r)`. This is the single-sample form of the
Claim 4.8 bound.
-/
theorem rs97PlaneSetPlanePointAcceptProb_le_pointExplainedByPermissible_add_sqrt
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta +
        Real.sqrt (rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
          alphaPlus (F := F) r) := by
  have hdecomp :=
    rs97PlaneSetPlanePointAcceptProb_le_pointExplainedByPermissible_add_badAcceptProb
      (r := r) Tpoint Tplane delta
  have hbad :=
    rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_impermissible_add_alphaPlus
      (r := r) Tpoint Tplane delta hTdeg
  nlinarith

/--
The same-point reduction with the supported double-accepted mass pushed to the sampled point:
`gamma ^ 2` is at most the point mass explained by `delta`-permissible encodings, plus the
impermissible accepting-pair mass, plus `alphaPlus r`.
-/
theorem sq_le_rs97PlaneSetPointExplainedByPermissible_add_impermissible_add_alphaPlus
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) ≤
      rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta +
        rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
          alphaPlus (F := F) r := by
  have hcover :=
    sq_le_rs97PlaneSetSamePointSupportedDoubleAccept_add_impermissible_add_alphaPlus
      Tpoint Tplane delta hTdeg hgamma_nonneg haccept
  have hpush :=
    eventProb_rs97PlaneSetSamePointSupportedDoubleAccept_le_pointExplainedByPermissible
      (r := r) Tpoint Tplane delta
  nlinarith

/--
Rearranged form of the plane-point to plane-pair reduction on geometric planes, in the form used
by the plane-vs-plane reconstruction theorem.
-/
theorem sq_sub_alphaPlus_le_rs97PlaneSetPairAcceptProb_of_le_planePointAccept
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hgamma_nonneg : 0 ≤ gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    gamma ^ (2 : ℕ) - alphaPlus (F := F) r ≤
      rs97PlaneSetPairAcceptProb Tplane := by
  have h :=
    sq_le_rs97PlaneSetPairAcceptProb_add_alphaPlus
      Tpoint Tplane hTdeg hgamma_nonneg haccept
  linarith

end

end
end PCP.RazSafra
