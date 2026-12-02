import PCP.ABSSW.LDT.Algorithm6

/-!
# Soundness of the corrected local correction (Theorem 5.1)

Theorem 5.1 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple algebraic proof of the
PCP theorem, ECCC TR26-134) for the corrected Algorithm 6 (NewLC, the local-correction procedure
whose syntactic check is the barycentric test). Fix a basepoint `a`, a point table `f` close to
the degree-Hadamard encoding of a polynomial `P` (error `delta` on degree-one queries), and a
lines table `g`. Let `R` be the rejection probability of Algorithm 6 at `a`, averaged over the
homogeneous output query. Then the probability that Algorithm 6 rejects or returns a value other
than the encoding of `P(a)` is at most the explicit bound `newLCFixedPointFailureBound` in `R`
and `delta`.

The proof compares the value returned at `Φ(0)` with the line polynomial
`newLDTLineComposedPolynomial` selected from `g` along the line through `a` in direction `b`:
Claim C.1 bounds the local-correction error against this polynomial, the third rejection branch
and the proximity of `f` bound its disagreement with `P` at nonzero line parameters,
Observation 3.8 converts between Hadamard-query and scalar disagreement at a factor of two, and
root counting moves from nonzero parameters to the parameter `0` at a cost `d/(|F| - 1)`.

The samplers and rejection events are defined in `PCP.ABSSW.LDT.Warmup`; Claim C.1 is proved in
`PCP.ABSSW.LDT.Algorithm6`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- At a fixed basepoint `a` and homogeneous query `L`, the probability over the direction `b`,
the local-correction point `v` and a nonzero line parameter `λ` that the local correction of
`g` at `Φ(λ)` differs from `f(a + λ b)` is at most the rejection probability of Algorithm 6.
This event is the third rejection branch. -/
theorem newLC_thirdBranch_avg_le_reject
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × Fˣ =>
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
            (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr L))
            (setMultilinearPoint m1 c p.2) p.1 ≠
          f (fun i => a i + p.2 * b i)
            (homogeneousHadamardDegreeQuery hr L))) ≤
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let e : WeightedNewLCTestSample (F := F) m m1 c t r ≃
      ((Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ)) ×
        ((Fin c × Fin m1 → F) × ((Fin (c + 2) ↪ F) × DegreeHadamardTestSample t r)) :=
    { toFun := fun s => ((s.b, (s.v, s.lambda)),
        (s.u, (s.alpha, s.lineHadamardSample)))
      invFun := fun p => ⟨p.1.1, p.2.1, p.1.2.1, p.2.2.1, p.1.2.2, p.2.2.2⟩
      left_inv := by
        intro s
        cases s
        rfl
      right_inv := by
        rintro ⟨⟨b, ⟨v, lambda⟩⟩, ⟨u, ⟨alpha, h⟩⟩⟩
        rfl }
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty ((Fin c × Fin m1 → F) ×
      ((Fin (c + 2) ↪ F) × DegreeHadamardTestSample t r)) :=
    ⟨(0, (alpha0, default))⟩
  let E : (Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ) → Prop := fun p =>
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => g (a, p.1) w (homogeneousHadamardDegreeQuery hr L))
        (setMultilinearPoint m1 c p.2.2) p.2.1 ≠
      f (fun i => a i + p.2.2 * p.1 i)
        (homogeneousHadamardDegreeQuery hr L)
  have hevent : (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (fun w => g (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
          (setMultilinearPoint m1 c s.lambda) s.v ≠
        f (fun i => a i + s.lambda * s.b i)
          (homogeneousHadamardDegreeQuery hr L)) =
      fun s => E (e s).1 := by
    funext s
    rfl
  have havg : Probability.avg (fun b : Fin m → F =>
      Probability.eventProb (fun p : (Fin c × Fin m1 → F) × Fˣ => E (b, p))) =
      Probability.eventProb E := by
    exact (Probability.eventProb_prod_eq_avg_right E).symm
  calc
    Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : (Fin c × Fin m1 → F) × Fˣ =>
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
              (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr L))
              (setMultilinearPoint m1 c p.2) p.1 ≠
            f (fun i => a i + p.2 * b i)
              (homogeneousHadamardDegreeQuery hr L))) = Probability.eventProb E := by
      exact havg
    _ = Probability.eventProb (fun s : WeightedNewLCTestSample (F := F) m m1 c t r =>
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
            (fun w => g (a, s.b) w (homogeneousHadamardDegreeQuery hr L))
            (setMultilinearPoint m1 c s.lambda) s.v ≠
          f (fun i => a i + s.lambda * s.b i)
            (homogeneousHadamardDegreeQuery hr L)) := by
      rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv e (fun p => E p.1)]
      exact (PCP.DFKRS.DHK.eventProb_fst E).symm
    _ ≤ Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L) :=
      weightedNewLC_receivedLocalCorrection_eventProb_le_reject basis zeta hr f g a L

/-- `newLC_thirdBranch_avg_le_reject` averaged over the homogeneous query `L`. -/
theorem newLC_thirdBranch_avgL_le_reject_avg
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : (Fin c × Fin m1 → F) × Fˣ =>
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
              (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr L))
              (setMultilinearPoint m1 c p.2) p.1 ≠
            f (fun i => a i + p.2 * b i)
              (homogeneousHadamardDegreeQuery hr L)))) ≤
      Probability.avg (fun L : HomogeneousHadamardQuery t =>
        Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  apply Probability.avg_le_avg
  intro L
  exact newLC_thirdBranch_avg_le_reject hroom basis zeta hr f g a L

/-- Claim C.1 averaged over the nonzero line parameter `λ`: the probability over
`(λ, b, v, L)` that the encoding of the selected line polynomial at `λ` differs from the local
correction of `g` at `Φ(λ)` is at most `(c + 1) E + (c + 1) · 2(3R + 20R)`, with `R`, `D` and
`E` the explicit quantities of the statement. -/
theorem newLC_claimC1_units_avg_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        (2 * D) / (1 / 100000 : ℝ)
    Probability.eventProb (fun p :
      Fˣ × ((Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) =>
      degreeHadamardEncode
          (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
            (a, p.2.1)).eval p.1))
          (homogeneousHadamardDegreeQuery hr p.2.2.2) ≠
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (fun w => g (a, p.2.1) w
            (homogeneousHadamardDegreeQuery hr p.2.2.2))
          (setMultilinearPoint m1 c p.1) p.2.2.1) ≤
      (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
      (2 * D) / (1 / 100000 : ℝ)
  let EClaim : Fˣ →
      (Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t) → Prop :=
    fun lambda p =>
      degreeHadamardEncode
          (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
            (a, p.1)).eval lambda))
          (homogeneousHadamardDegreeQuery hr p.2.2) ≠
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (fun w => g (a, p.1) w
            (homogeneousHadamardDegreeQuery hr p.2.2))
          (setMultilinearPoint m1 c lambda) p.2.1
  have hfixed : ∀ lambda : Fˣ,
      Probability.avg (fun b : Fin m → F =>
        Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
          EClaim lambda (b, p))) ≤
        (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
    intro lambda
    have h := newLC_claimC1_receivedLocalCorrection_avg_le
      hc hzeta hroom hfield basis hr f g a (lambda : F)
    simpa only [R, D, E, EClaim, ne_comm] using h
  have hreindex :
      Probability.eventProb (fun p :
        Fˣ × ((Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) =>
        degreeHadamardEncode
            (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
              (a, p.2.1)).eval p.1))
            (homogeneousHadamardDegreeQuery hr p.2.2.2) ≠
          standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
            (fun w => g (a, p.2.1) w
              (homogeneousHadamardDegreeQuery hr p.2.2.2))
            (setMultilinearPoint m1 c p.1) p.2.2.1) =
        Probability.avg (fun lambda : Fˣ =>
          Probability.avg (fun b : Fin m → F =>
            Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
              EClaim lambda (b, p)))) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext lambda
    rw [Probability.eventProb_prod_eq_avg_right]
  rw [hreindex]
  calc
    Probability.avg (fun lambda : Fˣ =>
        Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            EClaim lambda (b, p)))) ≤
        Probability.avg (fun _lambda : Fˣ =>
          (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) := by
      exact Probability.avg_le_avg hfixed
    _ = (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
      rw [Probability.avg_const]

/-- For a fixed basepoint `a` and a uniform nonzero `λ`, the point `a + λ b` is uniform when
`b` is, so an event of `(a + λ b, L)` has the same probability as the event at a uniform point
and query. -/
theorem newLC_affinePoint_homogeneous_eventProb_eq
    {m t : ℕ} [Fintype F]
    (a : Fin m → F)
    (E : (Fin m → F) → HomogeneousHadamardQuery t → Prop) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    Probability.eventProb (fun p : Fˣ × ((Fin m → F) × HomogeneousHadamardQuery t) =>
      E (fun i => a i + p.1 * p.2.1 i) p.2.2) =
      Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t => E p.1 p.2) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  classical
  rw [Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun lambda : Fˣ =>
        Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
          E (fun i => a i + lambda * p.1 i) p.2)) =
        Probability.avg (fun _lambda : Fˣ =>
          Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t => E p.1 p.2)) := by
      apply congrArg Probability.avg
      funext lambda
      rw [show (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
          E (fun i => a i + lambda * p.1 i) p.2) =
          (fun p => E (a + (lambda : F) • p.1) p.2) by
        funext p
        have hpoint : (fun i => a i + lambda * p.1 i) =
            a + (lambda : F) • p.1 := by
          funext i
          simp
        rw [hpoint]]
      exact eventProb_affineScale_first_eq a (lambda : F) lambda.ne_zero
        (fun p : (Fin m → F) × HomogeneousHadamardQuery t => E p.1 p.2)
    _ = Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t => E p.1 p.2) := by
      rw [Probability.avg_const]

/-- The union bound at a fixed basepoint over nonzero line parameters: the probability over
`(L, b, v, λ)` that the encoding of the selected line polynomial at `λ` differs from the
encoding of `P(a + λ b)` is at most the Claim C.1 bound `(c + 1) E + (c + 1) · 2(3R + 20R)`,
plus `R` (the third rejection branch), plus the error `delta` of `f` on homogeneous queries. -/
theorem newLC_nonzeroLine_encoded_union_le
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (delta : ℝ)
    (hdelta : Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
      f p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
          (homogeneousHadamardDegreeQuery hr p.2)) ≤ delta) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        (2 * D) / (1 / 100000 : ℝ)
    Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
      ((Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ)) =>
      degreeHadamardEncode
          (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
            (a, p.2.1)).eval p.2.2.2))
          (homogeneousHadamardDegreeQuery hr p.1) ≠
        degreeHadamardEncode
          (basis.repr (MvPolynomial.eval
            (fun i => a i + p.2.2.2 * p.2.1 i) P))
          (homogeneousHadamardDegreeQuery hr p.1)) ≤
      (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) +
        R + delta := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
      (2 * D) / (1 / 100000 : ℝ)
  let Ω := HomogeneousHadamardQuery t ×
    ((Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ))
  let A : Ω → Prop := fun p =>
    degreeHadamardEncode
        (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
          (a, p.2.1)).eval p.2.2.2))
        (homogeneousHadamardDegreeQuery hr p.1) ≠
      standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => g (a, p.2.1) w (homogeneousHadamardDegreeQuery hr p.1))
        (setMultilinearPoint m1 c p.2.2.2) p.2.2.1
  let B : Ω → Prop := fun p =>
    standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
        (fun w => g (a, p.2.1) w (homogeneousHadamardDegreeQuery hr p.1))
        (setMultilinearPoint m1 c p.2.2.2) p.2.2.1 ≠
      f (fun i => a i + p.2.2.2 * p.2.1 i)
        (homogeneousHadamardDegreeQuery hr p.1)
  let C : Ω → Prop := fun p =>
    f (fun i => a i + p.2.2.2 * p.2.1 i)
        (homogeneousHadamardDegreeQuery hr p.1) ≠
      degreeHadamardEncode
        (basis.repr (MvPolynomial.eval
          (fun i => a i + p.2.2.2 * p.2.1 i) P))
        (homogeneousHadamardDegreeQuery hr p.1)
  let eA : Ω ≃
      Fˣ × ((Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) :=
    { toFun := fun p => (p.2.2.2, (p.2.1, (p.2.2.1, p.1)))
      invFun := fun p => (p.2.2.2, (p.2.1, (p.2.2.1, p.1)))
      left_inv := by
        rintro ⟨L, ⟨b, ⟨v, lambda⟩⟩⟩
        rfl
      right_inv := by
        rintro ⟨lambda, ⟨b, ⟨v, L⟩⟩⟩
        rfl }
  let Aold : Fˣ ×
      ((Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) → Prop :=
    fun p =>
      degreeHadamardEncode
          (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
            (a, p.2.1)).eval p.1))
          (homogeneousHadamardDegreeQuery hr p.2.2.2) ≠
        standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
          (fun w => g (a, p.2.1) w
            (homogeneousHadamardDegreeQuery hr p.2.2.2))
          (setMultilinearPoint m1 c p.1) p.2.2.1
  have hA : Probability.eventProb A ≤
      (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
    calc
      Probability.eventProb A = Probability.eventProb Aold := by
        rw [show A = fun p => Aold (eA p) by rfl,
          PCP.DFKRS.DHK.eventProb_comp_equiv eA Aold]
      _ ≤ _ := by
        simpa only [R, D, E] using
          (newLC_claimC1_units_avg_le hc hzeta hroom hfield basis hr f g a)
  have hB : Probability.eventProb B ≤ R := by
    calc
      Probability.eventProb B =
          Probability.avg (fun L : HomogeneousHadamardQuery t =>
            Probability.avg (fun b : Fin m → F =>
              Probability.eventProb (fun p : (Fin c × Fin m1 → F) × Fˣ =>
                standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
                    (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr L))
                    (setMultilinearPoint m1 c p.2) p.1 ≠
                  f (fun i => a i + p.2 * b i)
                    (homogeneousHadamardDegreeQuery hr L)))) := by
        rw [Probability.eventProb_prod_eq_avg_right]
        apply congrArg Probability.avg
        funext L
        rw [Probability.eventProb_prod_eq_avg_right]
      _ ≤ R := by
        simpa only [R] using newLC_thirdBranch_avgL_le_reject_avg
          hroom basis zeta hr f g a
  let ELine : Fˣ × ((Fin m → F) × HomogeneousHadamardQuery t) → Prop := fun p =>
    f (fun i => a i + p.1 * p.2.1 i)
        (homogeneousHadamardDegreeQuery hr p.2.2) ≠
      degreeHadamardEncode
        (basis.repr (MvPolynomial.eval (fun i => a i + p.1 * p.2.1 i) P))
        (homogeneousHadamardDegreeQuery hr p.2.2)
  let eC : Ω ≃ (Fˣ × ((Fin m → F) × HomogeneousHadamardQuery t)) ×
      (Fin c × Fin m1 → F) :=
    { toFun := fun p => ((p.2.2.2, (p.2.1, p.1)), p.2.2.1)
      invFun := fun p => (p.1.2.2, (p.1.2.1, (p.2, p.1.1)))
      left_inv := by
        rintro ⟨L, ⟨b, ⟨v, lambda⟩⟩⟩
        rfl
      right_inv := by
        rintro ⟨⟨lambda, ⟨b, L⟩⟩, v⟩
        rfl }
  let EPoint : (Fin m → F) → HomogeneousHadamardQuery t → Prop := fun x L =>
    f x (homogeneousHadamardDegreeQuery hr L) ≠
      degreeHadamardEncode (basis.repr (MvPolynomial.eval x P))
        (homogeneousHadamardDegreeQuery hr L)
  have hC : Probability.eventProb C ≤ delta := by
    calc
      Probability.eventProb C = Probability.eventProb ELine := by
        rw [show C = fun p => ELine (eC p).1 by rfl,
          PCP.DFKRS.DHK.eventProb_comp_equiv eC (fun p => ELine p.1)]
        exact PCP.DFKRS.DHK.eventProb_fst ELine
      _ = Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
          EPoint p.1 p.2) := by
        simpa only [ELine, EPoint] using
          (newLC_affinePoint_homogeneous_eventProb_eq a EPoint)
      _ ≤ delta := by
        simpa only [EPoint] using hdelta
  have hcover : ∀ p : Ω,
      degreeHadamardEncode
          (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
            (a, p.2.1)).eval p.2.2.2))
          (homogeneousHadamardDegreeQuery hr p.1) ≠
        degreeHadamardEncode
          (basis.repr (MvPolynomial.eval
            (fun i => a i + p.2.2.2 * p.2.1 i) P))
          (homogeneousHadamardDegreeQuery hr p.1) → A p ∨ B p ∨ C p := by
    intro p hp
    by_cases hA' : A p
    · exact Or.inl hA'
    by_cases hB' : B p
    · exact Or.inr (Or.inl hB')
    right
    right
    intro hC'
    apply hp
    exact (not_ne_iff.mp hA').trans ((not_ne_iff.mp hB').trans hC')
  calc
    Probability.eventProb (fun p : Ω =>
        degreeHadamardEncode
            (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
              (a, p.2.1)).eval p.2.2.2))
            (homogeneousHadamardDegreeQuery hr p.1) ≠
          degreeHadamardEncode
            (basis.repr (MvPolynomial.eval
              (fun i => a i + p.2.2.2 * p.2.1 i) P))
            (homogeneousHadamardDegreeQuery hr p.1)) ≤
        Probability.eventProb A + Probability.eventProb B + Probability.eventProb C := by
      apply Probability.eventProb_union3_le
      exact hcover
    _ ≤ (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) +
        R + delta := by
      linarith [hA, hB, hC]

/-- An event that depends only on the query `L`, the direction `b` and the parameter `λ` has
the same probability whether or not the unused local-correction point `v` is sampled. -/
theorem newLC_homogeneousEncoded_eventProb_eq_drop_direction
    {m m1 t r : ℕ} [Fintype F]
    (hr : 1 ≤ r)
    (p q : ((Fin m → F) × Fˣ) → Fin t → ZMod 2) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    Probability.eventProb (fun x : HomogeneousHadamardQuery t ×
      ((Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ)) =>
      degreeHadamardEncode (p (x.2.1, x.2.2.2))
          (homogeneousHadamardDegreeQuery hr x.1) ≠
        degreeHadamardEncode (q (x.2.1, x.2.2.2))
          (homogeneousHadamardDegreeQuery hr x.1)) =
      Probability.eventProb (fun x : ((Fin m → F) × Fˣ) × HomogeneousHadamardQuery t =>
        degreeHadamardEncode (p x.1) (homogeneousHadamardDegreeQuery hr x.2) ≠
          degreeHadamardEncode (q x.1) (homogeneousHadamardDegreeQuery hr x.2)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let Ω := HomogeneousHadamardQuery t ×
    ((Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ))
  let A := (Fin m → F) × Fˣ
  let U := Fin c × Fin m1 → F
  let e : Ω ≃ (A × HomogeneousHadamardQuery t) × U :=
    { toFun := fun x => (((x.2.1, x.2.2.2), x.1), x.2.2.1)
      invFun := fun x => (x.1.2, (x.1.1.1, (x.2, x.1.1.2)))
      left_inv := by
        rintro ⟨L, ⟨b, ⟨v, lambda⟩⟩⟩
        rfl
      right_inv := by
        rintro ⟨⟨⟨b, lambda⟩, L⟩, v⟩
        rfl }
  let E : A × HomogeneousHadamardQuery t → Prop := fun x =>
    degreeHadamardEncode (p x.1) (homogeneousHadamardDegreeQuery hr x.2) ≠
      degreeHadamardEncode (q x.1) (homogeneousHadamardDegreeQuery hr x.2)
  calc
    Probability.eventProb (fun x : Ω =>
        degreeHadamardEncode (p (x.2.1, x.2.2.2))
            (homogeneousHadamardDegreeQuery hr x.1) ≠
          degreeHadamardEncode (q (x.2.1, x.2.2.2))
            (homogeneousHadamardDegreeQuery hr x.1)) =
        Probability.eventProb (fun x : (A × HomogeneousHadamardQuery t) × U => E x.1) := by
      rw [show (fun x : Ω =>
          degreeHadamardEncode (p (x.2.1, x.2.2.2))
              (homogeneousHadamardDegreeQuery hr x.1) ≠
            degreeHadamardEncode (q (x.2.1, x.2.2.2))
              (homogeneousHadamardDegreeQuery hr x.1)) =
          fun x => E (e x).1 by rfl,
        PCP.DFKRS.DHK.eventProb_comp_equiv e (fun x => E x.1)]
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E

/-- A uniform event probability on a finite type does not depend on the chosen `Fintype`
instance. -/
theorem eventProb_eq_of_fintype
    {Ω : Type*} (i j : Fintype Ω) (E : Ω → Prop) :
    @Probability.eventProb Ω i E = @Probability.eventProb Ω j E := by
  exact @Probability.eventProb_equiv Ω Ω i j (Equiv.refl Ω) E E (fun _ => Iff.rfl)

/-- `eventProb_eq_of_fintype` with the ambient `Fintype` instance on one side. -/
theorem eventProb_eq_of_fintype_current
    {Ω : Type*} [Fintype Ω] (i : Fintype Ω) (E : Ω → Prop) :
    @Probability.eventProb Ω i E = Probability.eventProb E :=
  eventProb_eq_of_fintype i inferInstance E

/-- The event, at basepoint `a` and sample `(L, b, v, λ)`, that the encoding of the selected line
polynomial at `λ` differs from the encoding of `P(a + λ b)` at the homogeneous query `L`. -/
@[irreducible] def newLCNonzeroLineEncodedMismatch
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (x : HomogeneousHadamardQuery t ×
      ((Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ))) : Prop :=
  degreeHadamardEncode
      (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
        (a, x.2.1)).eval x.2.2.2))
      (homogeneousHadamardDegreeQuery hr x.1) ≠
    degreeHadamardEncode
      (basis.repr (MvPolynomial.eval
        (fun i => a i + x.2.2.2 * x.2.1 i) P))
      (homogeneousHadamardDegreeQuery hr x.1)

/-- The event, for a direction `b`, that the selected line polynomial at `0` differs from
`P(a)`. -/
@[irreducible] def newLCZeroLineScalarMismatch
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (b : Fin m → F) : Prop :=
  (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval 0 ≠
    MvPolynomial.eval a P

/-- The event, for a direction `b` and a nonzero `λ`, that the selected line polynomial at `λ`
differs from `P(a + λ b)`. -/
@[irreducible] def newLCNonzeroLineScalarMismatch
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (x : (Fin m → F) × Fˣ) : Prop :=
  (newLDTLineComposedPolynomial hroom hfield basis g (a, x.1)).eval (x.2 : F) ≠
    MvPolynomial.eval (fun i => a i + x.2 * x.1 i) P

/-- Observation 3.8 at nonzero line parameters: the probability of the scalar disagreement
`newLCNonzeroLineScalarMismatch` is at most twice that of the encoded disagreement
`newLCNonzeroLineEncodedMismatch`. -/
theorem newLC_nonzeroLine_scalar_le_two_mul_encoded
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    Probability.eventProb (newLCNonzeroLineScalarMismatch hroom hfield basis g P a) ≤
      2 * Probability.eventProb (newLCNonzeroLineEncodedMismatch hroom hfield basis hr g P a) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let A := (Fin m → F) × Fˣ
  let p : A → F := fun x =>
    (newLDTLineComposedPolynomial hroom hfield basis g (a, x.1)).eval (x.2 : F)
  let q : A → F := fun x =>
    MvPolynomial.eval (fun i => a i + x.2 * x.1 i) P
  let pc : A → Fin t → ZMod 2 := fun x => basis.repr (p x)
  let qc : A → Fin t → ZMod 2 := fun x => basis.repr (q x)
  let Ω := HomogeneousHadamardQuery t ×
    ((Fin m → F) × ((Fin c × Fin m1 → F) × Fˣ))
  unfold newLCNonzeroLineScalarMismatch
  have hscalar : Probability.eventProb (fun x : A => p x ≠ q x) =
      Probability.eventProb (fun x : (Fin m → F) × Fˣ =>
        (newLDTLineComposedPolynomial hroom hfield basis g (a, x.1)).eval (x.2 : F) ≠
          MvPolynomial.eval (fun i => a i + x.2 * x.1 i) P) := by
    rfl
  have hquery : Probability.eventProb (fun x : Ω =>
      degreeHadamardEncode (basis.repr (p (x.2.1, x.2.2.2)))
          (homogeneousHadamardDegreeQuery hr x.1) ≠
        degreeHadamardEncode (basis.repr (q (x.2.1, x.2.2.2)))
          (homogeneousHadamardDegreeQuery hr x.1)) =
      (1 / 2 : ℝ) * Probability.eventProb (fun x : A => p x ≠ q x) := by
    calc
      Probability.eventProb (fun x : Ω =>
          degreeHadamardEncode (basis.repr (p (x.2.1, x.2.2.2)))
              (homogeneousHadamardDegreeQuery hr x.1) ≠
            degreeHadamardEncode (basis.repr (q (x.2.1, x.2.2.2)))
              (homogeneousHadamardDegreeQuery hr x.1)) =
          Probability.eventProb (fun z : A × HomogeneousHadamardQuery t =>
          degreeHadamardEncode (basis.repr (p z.1))
              (homogeneousHadamardDegreeQuery hr z.2) ≠
            degreeHadamardEncode (basis.repr (q z.1))
              (homogeneousHadamardDegreeQuery hr z.2)) := by
        simpa only [Ω, A] using
          (newLC_homogeneousEncoded_eventProb_eq_drop_direction (F := F)
            (m := m) (m1 := m1) hr (fun x => basis.repr (p x))
            (fun x => basis.repr (q x)))
      _ = Probability.eventProb (fun z : A × HomogeneousHadamardQuery t =>
          homogeneousHadamardEncode (pc z.1) z.2 ≠
            homogeneousHadamardEncode (qc z.1) z.2) := by
        apply congrArg Probability.eventProb
        funext z
        simp [pc, qc, degreeHadamardEncode_homogeneousHadamardDegreeQuery]
      _ = (1 / 2 : ℝ) * Probability.eventProb (fun x : A => pc x ≠ qc x) := by
        exact homogeneousHadamardEncodeFunction_eventProb pc qc
      _ = (1 / 2 : ℝ) * Probability.eventProb (fun x : A => p x ≠ q x) := by
        have hcoords : (fun x : A => pc x ≠ qc x) = (fun x : A => p x ≠ q x) := by
          funext x
          apply propext
          constructor
          · intro h hvalue
            apply h
            simp [pc, qc, hvalue]
          · intro h hcoord
            apply h
            apply basis.repr.injective
            simpa [pc, qc] using hcoord
        rw [hcoords]
  unfold newLCNonzeroLineEncodedMismatch
  change Probability.eventProb (fun x : A => p x ≠ q x) ≤
    2 * Probability.eventProb (fun x : Ω =>
      degreeHadamardEncode (basis.repr (p (x.2.1, x.2.2.2)))
          (homogeneousHadamardDegreeQuery hr x.1) ≠
        degreeHadamardEncode (basis.repr (q (x.2.1, x.2.2.2)))
          (homogeneousHadamardDegreeQuery hr x.1))
  linarith [hquery]

/-- `newLCNonzeroLineScalarMismatch` has the same probability under the `Fintype` instance
`Fintype.ofFinite` on `Fˣ` and under `instFintypeUnitsOfDecidableEq`. -/
theorem newLC_nonzeroLineScalar_eventProb_ofFinite_eq_canonical
    {m m1 c t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    Probability.eventProb (newLCNonzeroLineScalarMismatch hroom hfield basis g P a) =
      letI : Fintype Fˣ := instFintypeUnitsOfDecidableEq
      Probability.eventProb (newLCNonzeroLineScalarMismatch hroom hfield basis g P a) := by
  exact eventProb_eq_of_fintype
    (@instFintypeProd (Fin m → F) Fˣ Pi.instFintype (Fintype.ofFinite _))
    (@instFintypeProd (Fin m → F) Fˣ Pi.instFintype instFintypeUnitsOfDecidableEq)
    (newLCNonzeroLineScalarMismatch hroom hfield basis g P a)

/-- Root counting at a fixed basepoint: if `deg P ≤ d` and every selected line polynomial has
degree at most `d`, the probability that the line polynomial differs from `P(a)` at `0` is at
most the probability of disagreement at a uniform nonzero parameter plus `d/(|F| - 1)`. -/
theorem newLC_zeroLine_scalar_le_nonzeroLine_scalar_add_root
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (hP : P.totalDegree ≤ d)
    (hline : ∀ b : Fin m → F,
      (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).natDegree ≤ d) :
    letI : Fintype Fˣ := instFintypeUnitsOfDecidableEq
    Probability.eventProb (newLCZeroLineScalarMismatch hroom hfield basis g P a) ≤
      Probability.eventProb (newLCNonzeroLineScalarMismatch hroom hfield basis g P a) +
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  let Q : (Fin m → F) → Polynomial F :=
    fun b => newLDTLineComposedPolynomial hroom hfield basis g (a, b)
  have hQ : ∀ b : Fin m → F, (Q b).natDegree ≤ d := by
    intro b
    exact hline b
  unfold newLCZeroLineScalarMismatch newLCNonzeroLineScalarMismatch
  simpa only [Q] using
    (affineLineRestriction_zero_disagreement_eventProb_le_nonzero_disagreement_add
      (F := F) (ι := Fin m) (d := d) P Q hP hQ a)

/-- Root counting followed by Observation 3.8: the zero-parameter scalar disagreement has
probability at most twice that of `newLCNonzeroLineEncodedMismatch`, plus `d/(|F| - 1)`. -/
theorem newLC_zeroLine_scalar_le_two_mul_encoded_add_root
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (hP : P.totalDegree ≤ d)
    (hline : ∀ b : Fin m → F,
      (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).natDegree ≤ d) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    Probability.eventProb (newLCZeroLineScalarMismatch hroom hfield basis g P a) ≤
      2 * Probability.eventProb (newLCNonzeroLineEncodedMismatch hroom hfield basis hr g P a) +
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  have hroot := newLC_zeroLine_scalar_le_nonzeroLine_scalar_add_root
    hroom hfield basis g P a hP hline
  calc
    Probability.eventProb (newLCZeroLineScalarMismatch hroom hfield basis g P a) ≤
        (letI : Fintype Fˣ := instFintypeUnitsOfDecidableEq
        Probability.eventProb (newLCNonzeroLineScalarMismatch hroom hfield basis g P a)) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := hroot
    _ = Probability.eventProb (newLCNonzeroLineScalarMismatch hroom hfield basis g P a) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
      rw [← newLC_nonzeroLineScalar_eventProb_ofFinite_eq_canonical
        hroom hfield basis g P a]
    _ ≤ 2 * Probability.eventProb (newLCNonzeroLineEncodedMismatch hroom hfield basis hr g P a) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
      exact add_le_add
        (newLC_nonzeroLine_scalar_le_two_mul_encoded hroom hfield basis hr g P a) le_rfl

/-- The zero-parameter scalar disagreement bounded by twice the union bound of
`newLC_nonzeroLine_encoded_union_le`, plus `d/(|F| - 1)`. -/
theorem newLC_zeroLine_scalar_le_union_add_root
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (delta : ℝ)
    (hdelta : Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
      f p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
          (homogeneousHadamardDegreeQuery hr p.2)) ≤ delta)
    (hP : P.totalDegree ≤ d)
    (hline : ∀ b : Fin m → F,
      (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).natDegree ≤ d) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
    Probability.eventProb (newLCZeroLineScalarMismatch hroom hfield basis g P a) ≤
      2 * ((c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) +
        R + delta) + (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
  have hroot := newLC_zeroLine_scalar_le_two_mul_encoded_add_root
    hroom hfield basis hr g P a hP hline
  have hunion := newLC_nonzeroLine_encoded_union_le
    hc hzeta hroom hfield basis hr f g P a delta hdelta
  have hunion' : Probability.eventProb
      (newLCNonzeroLineEncodedMismatch hroom hfield basis hr g P a) ≤
      (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) +
        R + delta := by
    unfold newLCNonzeroLineEncodedMismatch
    exact hunion
  calc
    Probability.eventProb (newLCZeroLineScalarMismatch hroom hfield basis g P a) ≤
        2 * Probability.eventProb (newLCNonzeroLineEncodedMismatch hroom hfield basis hr g P a) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := hroot
    _ ≤ 2 * ((c + 1 : ℝ) * E +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) + R + delta) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hunion' (by norm_num)) le_rfl

/-- The event, for a query `L` and direction `b`, that the encoding of the selected line
polynomial at `0` differs from the encoding of `P(a)` at `L`. -/
@[irreducible] def newLCZeroLineEncodedMismatch
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (x : HomogeneousHadamardQuery t × (Fin m → F)) : Prop :=
  degreeHadamardEncode
      (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
        (a, x.2)).eval 0))
      (homogeneousHadamardDegreeQuery hr x.1) ≠
    degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
      (homogeneousHadamardDegreeQuery hr x.1)

/-- Observation 3.8 at the parameter `0`: the encoded disagreement has exactly half the
probability of the scalar disagreement. -/
theorem newLC_zeroLine_encoded_eventProb_eq_half_scalar
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    Probability.eventProb (newLCZeroLineEncodedMismatch hroom hfield basis hr g P a) =
      (1 / 2 : ℝ) * Probability.eventProb
        (newLCZeroLineScalarMismatch hroom hfield basis g P a) := by
  let A := Fin m → F
  let p : A → Fin t → ZMod 2 := fun b =>
    basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g (a, b)).eval 0)
  let q : A → Fin t → ZMod 2 := fun _ => basis.repr (MvPolynomial.eval a P)
  let e : HomogeneousHadamardQuery t × A ≃ A × HomogeneousHadamardQuery t :=
    Equiv.prodComm _ _
  calc
    Probability.eventProb (newLCZeroLineEncodedMismatch hroom hfield basis hr g P a) =
        Probability.eventProb (fun x : A × HomogeneousHadamardQuery t =>
          homogeneousHadamardEncode (p x.1) x.2 ≠
            homogeneousHadamardEncode (q x.1) x.2) := by
      unfold newLCZeroLineEncodedMismatch
      rw [show (fun x : HomogeneousHadamardQuery t × A =>
          degreeHadamardEncode
              (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
                (a, x.2)).eval 0))
              (homogeneousHadamardDegreeQuery hr x.1) ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
              (homogeneousHadamardDegreeQuery hr x.1)) =
          fun x => (fun y : A × HomogeneousHadamardQuery t =>
            homogeneousHadamardEncode (p y.1) y.2 ≠
              homogeneousHadamardEncode (q y.1) y.2) (e x) by
            funext x
            simp [e, p, q, degreeHadamardEncode_homogeneousHadamardDegreeQuery],
        PCP.DFKRS.DHK.eventProb_comp_equiv e (fun y =>
          homogeneousHadamardEncode (p y.1) y.2 ≠
            homogeneousHadamardEncode (q y.1) y.2)]
    _ = (1 / 2 : ℝ) * Probability.eventProb (fun b : A => p b ≠ q b) := by
      exact homogeneousHadamardEncodeFunction_eventProb p q
    _ = (1 / 2 : ℝ) * Probability.eventProb
          (newLCZeroLineScalarMismatch hroom hfield basis g P a) := by
      congr 1
      apply congrArg Probability.eventProb
      funext b
      unfold newLCZeroLineScalarMismatch
      apply propext
      constructor
      · intro h hvalue
        apply h
        simp [p, q, hvalue]
      · intro h hcoords
        apply h
        apply basis.repr.injective
        simpa [p, q] using hcoords

/-- The zero-point homogeneous mismatch is bounded by its scalar counterpart. -/
theorem newLC_zeroLine_encoded_eventProb_le_scalar
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    Probability.eventProb (newLCZeroLineEncodedMismatch hroom hfield basis hr g P a) ≤
      Probability.eventProb (newLCZeroLineScalarMismatch hroom hfield basis g P a) := by
  rw [newLC_zeroLine_encoded_eventProb_eq_half_scalar hroom hfield basis hr g P a]
  have hnonneg := Probability.eventProb_nonneg
    (newLCZeroLineScalarMismatch hroom hfield basis g P a)
  nlinarith

/-- The event, for a sample `(b, v, L)`, that the local correction of `g` at `Φ(0)` differs from
the encoding of the selected line polynomial at `0`. -/
@[irreducible] def newLCZeroLocalCorrectionLineMismatch
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F)
    (x : (Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) : Prop :=
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => g (a, x.1) w (homogeneousHadamardDegreeQuery hr x.2.2))
      (setMultilinearPoint m1 c 0) x.2.1 ≠
    degreeHadamardEncode
      (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g (a, x.1)).eval 0))
      (homogeneousHadamardDegreeQuery hr x.2.2)

/-- The event, for a sample `(b, v, L)`, that the local correction of `g` at `Φ(0)` differs from
the encoding of `P(a)`. This is the event that Algorithm 6 returns a wrong value. -/
@[irreducible] def newLCZeroLocalCorrectionMismatch
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (x : (Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) : Prop :=
  standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
      (fun w => g (a, x.1) w (homogeneousHadamardDegreeQuery hr x.2.2))
      (setMultilinearPoint m1 c 0) x.2.1 ≠
    degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
      (homogeneousHadamardDegreeQuery hr x.2.2)

/-- Claim C.1 at `λ = 0`: the probability of `newLCZeroLocalCorrectionLineMismatch` is at most
`(c + 1) E + (c + 1) · 2(3R + 20R)`. -/
theorem newLC_zeroLocalCorrectionLine_eventProb_le_claimC1
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]
    (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
    Probability.eventProb (newLCZeroLocalCorrectionLineMismatch
      hroom hfield basis zeta hr g a) ≤
      (c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
  calc
    Probability.eventProb (newLCZeroLocalCorrectionLineMismatch
        hroom hfield basis zeta hr g a) =
        Probability.avg (fun b : Fin m → F =>
          Probability.eventProb (fun p : (Fin c × Fin m1 → F) × HomogeneousHadamardQuery t =>
            standardLocalCorrectionValue (K := F) (A := ZMod 2) (c := c) zeta
                (fun w => g (a, b) w (homogeneousHadamardDegreeQuery hr p.2))
                (setMultilinearPoint m1 c 0) p.1 ≠
              degreeHadamardEncode
                (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
                  (a, b)).eval 0))
                (homogeneousHadamardDegreeQuery hr p.2))) := by
      unfold newLCZeroLocalCorrectionLineMismatch
      exact Probability.eventProb_prod_eq_avg_right _
    _ ≤ (c + 1 : ℝ) * E +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) := by
      simpa only [R, D, E] using
        (newLC_claimC1_receivedLocalCorrection_avg_le
          hc hzeta hroom hfield basis hr f g a 0)

/-- `newLCZeroLineEncodedMismatch` as an event of `(b, v, L)`; it does not depend on `v`. -/
@[irreducible] def newLCZeroLineEncodedMismatchLift
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F)
    (x : (Fin m → F) × ((Fin c × Fin m1 → F) × HomogeneousHadamardQuery t)) : Prop :=
  degreeHadamardEncode
      (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
        (a, x.1)).eval 0))
      (homogeneousHadamardDegreeQuery hr x.2.2) ≠
    degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
      (homogeneousHadamardDegreeQuery hr x.2.2)

/-- `newLCZeroLineEncodedMismatchLift` has the same probability as
`newLCZeroLineEncodedMismatch`. -/
theorem newLC_zeroLineEncodedMismatchLift_eventProb_eq
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    Probability.eventProb (newLCZeroLineEncodedMismatchLift hroom hfield basis hr g P a) =
      Probability.eventProb (newLCZeroLineEncodedMismatch hroom hfield basis hr g P a) := by
  let B := Fin m → F
  let V := Fin c × Fin m1 → F
  let H := HomogeneousHadamardQuery t
  let e : B × (V × H) ≃ (H × B) × V :=
    { toFun := fun x => ((x.2.2, x.1), x.2.1)
      invFun := fun x => (x.1.2, (x.2, x.1.1))
      left_inv := by
        rintro ⟨b, ⟨v, L⟩⟩
        rfl
      right_inv := by
        rintro ⟨⟨L, b⟩, v⟩
        rfl }
  let E : H × B → Prop := newLCZeroLineEncodedMismatch hroom hfield basis hr g P a
  calc
    Probability.eventProb (newLCZeroLineEncodedMismatchLift hroom hfield basis hr g P a) =
        Probability.eventProb (fun x : (H × B) × V => E x.1) := by
      unfold newLCZeroLineEncodedMismatchLift
      rw [show (fun x : B × (V × H) =>
          degreeHadamardEncode
              (basis.repr ((newLDTLineComposedPolynomial hroom hfield basis g
                (a, x.1)).eval 0))
              (homogeneousHadamardDegreeQuery hr x.2.2) ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
              (homogeneousHadamardDegreeQuery hr x.2.2)) =
          fun x => E (e x).1 by
            funext x
            unfold E newLCZeroLineEncodedMismatch
            rfl,
        PCP.DFKRS.DHK.eventProb_comp_equiv e (fun x => E x.1)]
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E

/-- The probability that the local correction at `Φ(0)` differs from the encoding of `P(a)` is at
most the probability that it differs from the selected line polynomial at `0` plus the
probability that the line polynomial at `0` differs from `P(a)` in encoding. -/
theorem newLC_zeroLocalCorrection_eventProb_le_line_add_zeroEncoded
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    Probability.eventProb (newLCZeroLocalCorrectionMismatch basis zeta hr g P a) ≤
    Probability.eventProb (newLCZeroLocalCorrectionLineMismatch
        hroom hfield basis zeta hr g a) +
        Probability.eventProb (newLCZeroLineEncodedMismatchLift hroom hfield basis hr g P a) := by
  let A := newLCZeroLocalCorrectionLineMismatch hroom hfield basis zeta hr g a
  let B := newLCZeroLineEncodedMismatchLift hroom hfield basis hr g P a
  have hcover : ∀ x, newLCZeroLocalCorrectionMismatch basis zeta hr g P a x → A x ∨ B x := by
    intro x hx
    by_cases hline : A x
    · exact Or.inl hline
    right
    simp only [A, B, newLCZeroLocalCorrectionMismatch,
      newLCZeroLocalCorrectionLineMismatch, newLCZeroLineEncodedMismatchLift] at hx hline ⊢
    intro hzero
    apply hx
    exact (not_ne_iff.mp hline).trans hzero
  calc
    Probability.eventProb (newLCZeroLocalCorrectionMismatch basis zeta hr g P a) ≤
        Probability.eventProb (fun x => A x ∨ B x) := Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb A + Probability.eventProb B := PCP.DFKRS.DHK.eventProb_or_le A B
    _ = Probability.eventProb (newLCZeroLocalCorrectionLineMismatch
          hroom hfield basis zeta hr g a) +
        Probability.eventProb (newLCZeroLineEncodedMismatchLift hroom hfield basis hr g P a) := rfl

/-- The fixed-basepoint bound of Theorem 5.1 for the value at `Φ(0)`: if `f` has proximity error
at most `delta` on homogeneous queries, `deg P ≤ d` and all selected line polynomials have
degree at most `d`, the probability of `newLCZeroLocalCorrectionMismatch` is at most the stated
explicit expression in `R`, `delta` and `d/(|F| - 1)`. -/
theorem newLC_zeroLocalCorrection_eventProb_le_finalBound
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (delta : ℝ)
    (hdelta : Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
      f p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
          (homogeneousHadamardDegreeQuery hr p.2)) ≤ delta)
    (hP : P.totalDegree ≤ d)
    (hline : ∀ b : Fin m → F,
      (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).natDegree ≤ d) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
    Probability.eventProb (newLCZeroLocalCorrectionMismatch basis zeta hr g P a) ≤
      ((c + 1 : ℝ) * E + (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) +
        (2 * ((c + 1 : ℝ) * E +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) + R + delta) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
  let K : ℝ := (c + 1 : ℝ) * E +
    (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  have hlineC1 := newLC_zeroLocalCorrectionLine_eventProb_le_claimC1
    hc hzeta hroom hfield basis hr f g a
  have hroot := newLC_zeroLine_scalar_le_union_add_root
    hc hzeta hroom hfield basis hr f g P a delta hdelta hP hline
  have hlift : Probability.eventProb (newLCZeroLineEncodedMismatchLift
      hroom hfield basis hr g P a) ≤
      2 * (K + R + delta) + (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
    calc
      Probability.eventProb (newLCZeroLineEncodedMismatchLift hroom hfield basis hr g P a) =
          Probability.eventProb (newLCZeroLineEncodedMismatch hroom hfield basis hr g P a) :=
        newLC_zeroLineEncodedMismatchLift_eventProb_eq hroom hfield basis hr g P a
      _ ≤ Probability.eventProb (newLCZeroLineScalarMismatch hroom hfield basis g P a) :=
        newLC_zeroLine_encoded_eventProb_le_scalar hroom hfield basis hr g P a
      _ ≤ 2 * (K + R + delta) + (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
        simpa only [K, R, D, E] using hroot
  calc
    Probability.eventProb (newLCZeroLocalCorrectionMismatch basis zeta hr g P a) ≤
        Probability.eventProb (newLCZeroLocalCorrectionLineMismatch
          hroom hfield basis zeta hr g a) +
          Probability.eventProb (newLCZeroLineEncodedMismatchLift hroom hfield basis hr g P a) :=
      newLC_zeroLocalCorrection_eventProb_le_line_add_zeroEncoded
        hroom hfield basis zeta hr g P a
    _ ≤ K + (2 * (K + R + delta) + (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)) := by
      apply add_le_add
      · simpa only [K, R, D, E] using hlineC1
      · exact hlift
    _ = ((c + 1 : ℝ) * E +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) +
        (2 * ((c + 1 : ℝ) * E +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) + R + delta) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)) := by
      rfl

/-- The probability that Algorithm 6 returns a value other than the encoding of `P(a)` equals the
probability of `newLCZeroLocalCorrectionMismatch`. -/
theorem weightedNewLCValue_mismatch_eventProb_eq_zeroLocalCorrection
    {m m1 c t r : ℕ} [Fintype F] [Algebra (ZMod 2) F]
    (hroom : c + 1 < Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F) (hr : 1 ≤ r)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
      WeightedNewLCTestSample (F := F) m m1 c t r =>
      weightedNewLCValue (c := c) zeta hr g a p.1 p.2 ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
          (homogeneousHadamardDegreeQuery hr p.1)) =
      Probability.eventProb (newLCZeroLocalCorrectionMismatch basis zeta hr g P a) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let B := Fin m → F
  let U := Fin c × Fin m1 → F
  let H := HomogeneousHadamardQuery t
  let S := U × (Fˣ × ((Fin (c + 2) ↪ F) × DegreeHadamardTestSample t r))
  let e : H × WeightedNewLCTestSample (F := F) m m1 c t r ≃
      (B × (U × H)) × S :=
    { toFun := fun p => ((p.2.b, (p.2.v, p.1)),
        (p.2.u, (p.2.lambda, (p.2.alpha, p.2.lineHadamardSample))))
      invFun := fun p => ⟨p.1.2.2,
        ⟨p.1.1, p.2.1, p.1.2.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2⟩⟩
      left_inv := by
        rintro ⟨L, s⟩
        cases s
        rfl
      right_inv := by
        rintro ⟨⟨b, ⟨v, L⟩⟩, ⟨u, ⟨lambda, ⟨alpha, h⟩⟩⟩⟩
        rfl }
  have hcard : c + 2 ≤ Fintype.card F := by omega
  let alpha0 : Fin (c + 2) ↪ F :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin F).symm.toEmbedding
  let : Nonempty S := ⟨(0, (1, (alpha0, default)))⟩
  let E : B × (U × H) → Prop := newLCZeroLocalCorrectionMismatch basis zeta hr g P a
  calc
    Probability.eventProb (fun p : H × WeightedNewLCTestSample (F := F) m m1 c t r =>
        weightedNewLCValue (c := c) zeta hr g a p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
            (homogeneousHadamardDegreeQuery hr p.1)) =
        Probability.eventProb (fun x : (B × (U × H)) × S => E x.1) := by
      rw [show (fun p : H × WeightedNewLCTestSample (F := F) m m1 c t r =>
          weightedNewLCValue (c := c) zeta hr g a p.1 p.2 ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
              (homogeneousHadamardDegreeQuery hr p.1)) =
          fun p => E (e p).1 by
            funext p
            unfold E newLCZeroLocalCorrectionMismatch weightedNewLCValue
            rfl,
        PCP.DFKRS.DHK.eventProb_comp_equiv e (fun x => E x.1)]
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_fst E

/-- Theorem 5.1 at a fixed basepoint, with a homogeneous-query proximity hypothesis: the
probability that Algorithm 6 rejects or returns a value other than `Had(P(a))` is at most `R`
plus the bound of `newLC_zeroLocalCorrection_eventProb_le_finalBound`. -/
theorem weightedNewLC_failure_eventProb_le_finalBound
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hc : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) (delta : ℝ)
    (hdelta : Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
      f p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
          (homogeneousHadamardDegreeQuery hr p.2)) ≤ delta)
    (hP : P.totalDegree ≤ d)
    (hline : ∀ b : Fin m → F,
      (newLDTLineComposedPolynomial hroom hfield basis g (a, b)).natDegree ≤ d) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
    Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
      WeightedNewLCTestSample (F := F) m m1 c t r =>
      weightedNewLCReject (c := c) basis zeta hr f g a p.1 p.2 ∨
        weightedNewLCValue (c := c) zeta hr g a p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
            (homogeneousHadamardDegreeQuery hr p.1)) ≤
      R + (((c + 1 : ℝ) * E +
        (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) +
        (2 * ((c + 1 : ℝ) * E +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) + R + delta) +
          (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
    Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
  have hreject : Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
      WeightedNewLCTestSample (F := F) m m1 c t r =>
      weightedNewLCReject (c := c) basis zeta hr f g a p.1 p.2) = R := by
    exact Probability.eventProb_prod_eq_avg_right _
  have hvalue := weightedNewLCValue_mismatch_eventProb_eq_zeroLocalCorrection
    hroom basis zeta hr g P a
  have hlocal := newLC_zeroLocalCorrection_eventProb_le_finalBound
    hc hzeta hroom hfield basis hr f g P a delta hdelta hP hline
  calc
    Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
        WeightedNewLCTestSample (F := F) m m1 c t r =>
        weightedNewLCReject (c := c) basis zeta hr f g a p.1 p.2 ∨
          weightedNewLCValue (c := c) zeta hr g a p.1 p.2 ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
              (homogeneousHadamardDegreeQuery hr p.1)) ≤
        Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
          WeightedNewLCTestSample (F := F) m m1 c t r =>
          weightedNewLCReject (c := c) basis zeta hr f g a p.1 p.2) +
          Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
            WeightedNewLCTestSample (F := F) m m1 c t r =>
            weightedNewLCValue (c := c) zeta hr g a p.1 p.2 ≠
              degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
                (homogeneousHadamardDegreeQuery hr p.1)) :=
      PCP.DFKRS.DHK.eventProb_or_le _ _
    _ = R + Probability.eventProb (newLCZeroLocalCorrectionMismatch basis zeta hr g P a) := by
      rw [hreject, hvalue]
    _ ≤ R + (((c + 1 : ℝ) * E +
          (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) +
          (2 * ((c + 1 : ℝ) * E +
            (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) + R + delta) +
            (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ))) := by
      apply add_le_add le_rfl
      simpa only [R, D, E] using hlocal

/-- The explicit failure bound of Theorem 5.1 at a fixed basepoint, as a function of the
rejection probability `R` of Algorithm 6 and the proximity error `delta`; it is the right-hand
side of `weightedNewLC_failure_eventProb_le_finalBound`. -/
def newLCFixedPointFailureBound [Fintype F]
    (c d : ℕ) (R delta : ℝ) : ℝ :=
  let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
  let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) +
    (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
  R + (((c + 1 : ℝ) * E +
    (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) +
      (2 * ((c + 1 : ℝ) * E +
        (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) + R + delta) +
        (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ)))

omit [Field F] in
/-- At `R = 0` and `delta = 0`, the bound reduces to the root-counting term `d/(|F| - 1)`. -/
theorem newLCFixedPointFailureBound_zero_zero [Fintype F] (c d : ℕ) :
    newLCFixedPointFailureBound (F := F) c d 0 0 =
      (d : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ) := by
  unfold newLCFixedPointFailureBound
  ring

omit [Field F] in
/-- The bound is affine in `R`, so it commutes with averaging over `R`. -/
theorem avg_newLCFixedPointFailureBound
    {A : Type*} [Fintype A] [Nonempty A] [Fintype F]
    (c d : ℕ) (delta : ℝ) (R : A → ℝ) :
    Probability.avg (fun a => newLCFixedPointFailureBound (F := F) c d (R a) delta) =
      newLCFixedPointFailureBound (F := F) c d (Probability.avg R) delta := by
  let B : ℝ → ℝ := fun x => newLCFixedPointFailureBound (F := F) c d x delta
  change Probability.avg (fun a => B (R a)) = B (Probability.avg R)
  have hlinear : ∀ x : ℝ, B x = x * B 1 + (1 - x) * B 0 := by
    intro x
    dsimp [B, newLCFixedPointFailureBound]
    ring
  rw [show (fun a => B (R a)) = fun a => R a * B 1 + (1 - R a) * B 0 by
      funext a
      exact hlinear (R a), hlinear (Probability.avg R)]
  unfold Probability.avg
  have hsum :
      (∑ a : A, (R a * B 1 + (1 - R a) * B 0)) =
        (∑ a : A, R a) * B 1 + ((Fintype.card A : ℝ) - ∑ a : A, R a) * B 0 := by
    calc
      ∑ a : A, (R a * B 1 + (1 - R a) * B 0) =
          (∑ a : A, R a * B 1) + ∑ a : A, (1 - R a) * B 0 := by
            rw [Finset.sum_add_distrib]
      _ = (∑ a : A, R a) * B 1 + (∑ a : A, (1 - R a)) * B 0 := by
            rw [Finset.sum_mul, Finset.sum_mul]
      _ = (∑ a : A, R a) * B 1 +
          ((Fintype.card A : ℝ) - ∑ a : A, R a) * B 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        ring
  rw [hsum]
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hcard]

/-- The bound is monotone in `R`. -/
theorem newLCFixedPointFailureBound_mono [Fintype F]
    (c d : ℕ) (delta : ℝ) {R S : ℝ} (hRS : R ≤ S) :
    newLCFixedPointFailureBound (F := F) c d R delta ≤
      newLCFixedPointFailureBound (F := F) c d S delta := by
  have hcard_pos : 0 < (Fintype.card F : ℝ) := by
    positivity
  have hratio_nonneg : 0 ≤ ((Fintype.card F - (c + 1) : ℕ) : ℝ) /
      (Fintype.card F : ℝ) := by
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hcard_pos)
  let q : ℝ := ((Fintype.card F - (c + 1) : ℕ) : ℝ) /
    (Fintype.card F : ℝ)
  let A : ℝ := 1 + (c + 2 : ℝ) * (2 * (3 + 1 / (1 / 20 : ℝ)))
  let E : ℝ := (2 * q * 2 + q * 2 / (1 / 100000 : ℝ)) * A
  let K : ℝ := 1 + (c + 1 : ℝ) * E +
    (c + 1 : ℝ) * (2 * (3 + 1 / (1 / 20 : ℝ))) +
    2 * ((c + 1 : ℝ) * E +
      (c + 1 : ℝ) * (2 * (3 + 1 / (1 / 20 : ℝ))) + 1)
  let C : ℝ := 2 * delta + (d : ℝ) /
    ((Fintype.card F - 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := by
    simpa only [q] using hratio_nonneg
  have hK : 0 ≤ K := by
    dsimp [K, E, A]
    positivity
  have hform (x : ℝ) :
      newLCFixedPointFailureBound (F := F) c d x delta = x * K + C := by
    dsimp [newLCFixedPointFailureBound, K, E, A, C, q]
    ring
  calc
    newLCFixedPointFailureBound (F := F) c d R delta = R * K + C := hform R
    _ ≤ S * K + C := by gcongr
    _ = newLCFixedPointFailureBound (F := F) c d S delta := (hform S).symm

omit [Field F] in
/-- The bound is monotone in `delta`. -/
theorem newLCFixedPointFailureBound_mono_delta [Fintype F]
    (c d : ℕ) (R : ℝ) {delta epsilon : ℝ} (hdelta : delta ≤ epsilon) :
  newLCFixedPointFailureBound (F := F) c d R delta ≤
      newLCFixedPointFailureBound (F := F) c d R epsilon := by
  unfold newLCFixedPointFailureBound
  dsimp
  linarith

/-- If the average of `R` is at most `eta`, the average of the bound is at most its value at
`eta`. -/
theorem avg_newLCFixedPointFailureBound_le_of_avg_le
    {A : Type*} [Fintype A] [Nonempty A] [Fintype F]
    (c d : ℕ) (delta eta : ℝ) (R : A → ℝ)
    (hR : Probability.avg R ≤ eta) :
    Probability.avg (fun a => newLCFixedPointFailureBound (F := F) c d (R a) delta) ≤
      newLCFixedPointFailureBound (F := F) c d eta delta := by
  rw [avg_newLCFixedPointFailureBound]
  exact newLCFixedPointFailureBound_mono c d delta hR

/-- Theorem 5.1 (corrected, `ERRATA.md` E139) at a fixed basepoint `a`: let `F` have
characteristic two with `100000 (c + 1)³ ≤ |F|`, let `c` be even with `2 ≤ c ≤ m1`, `ζ` a
primitive `(c + 1)`-th root of unity, `(m1 - 1)^c ≤ d` and `deg P ≤ 4cd`. If `f` differs from
the degree-Hadamard encoding of `P` on at most a `delta` fraction of points and degree-one
queries, then the probability that Algorithm 6 rejects or returns a value other than
`Had(P(a))` is at most the explicit bound in `R`, `2 delta` and `4cd/(|F| - 1)`. The factor two
comes from restricting the proximity hypothesis to homogeneous queries. -/
theorem newLC_theorem51_soundness
    {m m1 c d t r : ℕ} [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [CharP F 2] (hcEven : Even c) {zeta : F} (hzeta : IsPrimitiveRoot zeta (c + 1))
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (f : (Fin m → F) → DegreeHadamardQuery t r → ZMod 2)
    (g : ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t r → ZMod 2)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ 4 * c * d)
    (a : Fin m → F) (delta : ℝ) :
    letI : Fintype Fˣ := Fintype.ofFinite _
    letI : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
      weightedNewLCTestSampleFintype m m1 c t r
    letI : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
    Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
      f p.1 (degreeHadamardQueryLift hr p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
          (degreeHadamardQueryLift hr p.2)) ≤ delta →
    let R : ℝ := Probability.avg (fun L : HomogeneousHadamardQuery t =>
      Probability.eventProb (weightedNewLCReject (c := c) basis zeta hr f g a L))
    let D : ℝ := R + (c + 2 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))
    let E : ℝ := 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) +
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) /
        (Fintype.card F : ℝ)) * (2 * D) / (1 / 100000 : ℝ)
    Probability.eventProb (fun p : HomogeneousHadamardQuery t ×
      WeightedNewLCTestSample (F := F) m m1 c t r =>
      weightedNewLCReject (c := c) basis zeta hr f g a p.1 p.2 ∨
        weightedNewLCValue (c := c) zeta hr g a p.1 p.2 ≠
          degreeHadamardEncode (basis.repr (MvPolynomial.eval a P))
            (homogeneousHadamardDegreeQuery hr p.1)) ≤
      R + (((c + 1 : ℝ) * E +
        (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ)))) +
          (2 * ((c + 1 : ℝ) * E +
            (c + 1 : ℝ) * (2 * (3 * R + R / (1 / 20 : ℝ))) + R + 2 * delta) +
          ((4 * c * d : ℕ) : ℝ) / ((Fintype.card F - 1 : ℕ) : ℝ))) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (WeightedNewLCTestSample (F := F) m m1 c t r) :=
    weightedNewLCTestSampleFintype m m1 c t r
  let _ : Fintype (DegreeHadamardQuery t 1) := degreeHadamardQueryFintype t 1
  dsimp
  intro hdelta
  have hhomogeneous : Probability.eventProb (fun p :
      (Fin m → F) × HomogeneousHadamardQuery t =>
      f p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
        degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
          (homogeneousHadamardDegreeQuery hr p.2)) ≤ 2 * delta := by
    calc
      Probability.eventProb (fun p : (Fin m → F) × HomogeneousHadamardQuery t =>
          f p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
              (homogeneousHadamardDegreeQuery hr p.2)) =
          Probability.avg (fun x : Fin m → F => Probability.eventProb (fun L :
            HomogeneousHadamardQuery t =>
            f x (homogeneousHadamardDegreeQuery hr L) ≠
              degreeHadamardEncode (basis.repr (MvPolynomial.eval x P))
                (homogeneousHadamardDegreeQuery hr L))) :=
        Probability.eventProb_prod_eq_avg_right _
      _ ≤ Probability.avg (fun x : Fin m → F => 2 * Probability.eventProb (fun Q :
          DegreeHadamardQuery t 1 =>
          f x (degreeHadamardQueryLift hr Q) ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval x P))
              (degreeHadamardQueryLift hr Q))) := by
        refine Probability.avg_le_avg fun x => ?_
        exact homogeneousHadamardDegreeQueryLift_eventProb_le_two_mul hr
          (fun Q => f x Q ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval x P)) Q)
      _ = 2 * Probability.eventProb (fun p : (Fin m → F) × DegreeHadamardQuery t 1 =>
          f p.1 (degreeHadamardQueryLift hr p.2) ≠
            degreeHadamardEncode (basis.repr (MvPolynomial.eval p.1 P))
              (degreeHadamardQueryLift hr p.2)) := by
        rw [Probability.eventProb_prod_eq_avg_right, Probability.avg_mul_left]
      _ ≤ 2 * delta := mul_le_mul_of_nonneg_left hdelta (by norm_num)
  exact weightedNewLC_failure_eventProb_le_finalBound
    hcEven hzeta hroom hfield basis hr f g P a (2 * delta) hhomogeneous hP
    (fun b => newLDTLineComposedPolynomial_natDegree_le_four_mul
      hroom hfield basis g hc hcm hd (a, b))


end

end
end PCP.ABSSW
