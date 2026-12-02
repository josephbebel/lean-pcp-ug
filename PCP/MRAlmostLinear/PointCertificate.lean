import PCP.MRTwoQuery.LowDegreeTest.Theorem21Extraction

/-!
# Theorem 21 point certificates in point-first sampler form

The Section 7 composition of Moshkovitz–Raz, *Sub-constant error probabilistically checkable
proof of almost-linear size*, uses a list-decoding certificate for the point low-degree test on
samples of the form `(ambient point, tester randomness)`.  Theorem 21 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*, is stated with a nonzero manifold
sample `(t₀, z, y₁, y₂, t₁, t₂)` whose base point `z` is chosen before the queried point
`x = t₀ z + t₁ y₁ + t₂ y₂` is formed.

This file proves the change of variables for that sampler: for fixed nonzero `t₀`, directions
and remaining parameters, `z ↦ x` is a bijection, so choosing `x` uniformly is equivalent to
choosing `z` uniformly (`theorem21PointFirstEquivNonzeroSample`).  It then transfers a
Theorem 21 list-decoder certificate to the point-first sample space
(`ppcptoPointCertificateOfTheorem21NonzeroCertificate`, `ppcptoPointCertificateOfTheorem21`)
and collects the resulting heavy list and certificate with their properties in
`PpcptoPointCertificatePackage` (`ppcptoPointCertificatePackageOfTheorem21`).
-/

namespace PCP.MRAlmostLinear
section
open DHK PCP.MRLowDegree PCP.MRTwoQuery

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Codes Probability Codes.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

/-- The randomness of a nonzero Theorem 21 sample other than its base point: the nonzero scalar
`t₀`, the directions `y₁, y₂` and the scalars `t₁, t₂`. Paired with the queried point it
parametrises the point-first sampler. -/
structure Theorem21PointRand (K F : Type*) [Field F] (m : ℕ) where
  t₀ : Fˣ
  y₁ : ManifoldDirection K m
  y₂ : ManifoldDirection K m
  t₁ : F
  t₂ : F

namespace Theorem21PointRand

variable [Fintype K] [Fintype F] [Fintype Fˣ]

instance : Fintype (Theorem21PointRand K F m) :=
  Fintype.ofEquiv
    (Fˣ × ManifoldDirection K m × ManifoldDirection K m × F × F)
    { toFun := fun R =>
        { t₀ := R.1
          y₁ := R.2.1
          y₂ := R.2.2.1
          t₁ := R.2.2.2.1
          t₂ := R.2.2.2.2 }
      invFun := fun R => (R.t₀, R.y₁, R.y₂, R.t₁, R.t₂)
      left_inv := by intro R; cases R; rfl
      right_inv := by intro R; cases R; rfl }

end Theorem21PointRand

/--
The manifold base point `z = t₀⁻¹ (x - t₁ y₁ - t₂ y₂)` determined by the queried point `x` and
the remaining nonzero Theorem 21 randomness.
-/
def theorem21BasePointFromQuery
    (x : ManifoldAmbient F m) (R : Theorem21PointRand K F m) :
    ManifoldAmbient F m :=
  ((R.t₀ : F)⁻¹) •
    (x - R.t₁ • embeddedDirection (F := F) R.y₁ -
      R.t₂ • embeddedDirection (F := F) R.y₂)

/-- The nonzero Theorem 21 sample determined by a queried point and the remaining randomness,
with base point `theorem21BasePointFromQuery`. -/
def theorem21PointFirstToNonzeroSample
    (sample : ManifoldAmbient F m × Theorem21PointRand K F m) :
    ManifoldLDTNonzeroSample K F m :=
  (sample.2.t₀,
    (theorem21BasePointFromQuery (K := K) (F := F) sample.1 sample.2,
      sample.2.y₁, sample.2.y₂, sample.2.t₁, sample.2.t₂))

/-- The queried point and the remaining randomness of a nonzero Theorem 21 sample (the inverse of
`theorem21PointFirstToNonzeroSample`). -/
def theorem21NonzeroSampleToPointFirst
    (sample : ManifoldLDTNonzeroSample K F m) :
    ManifoldAmbient F m × Theorem21PointRand K F m :=
  (manifoldNonzeroQuery (K := K) (F := F) (m := m) sample,
    { t₀ := sample.1
      y₁ := sample.2.y₁
      y₂ := sample.2.y₂
      t₁ := sample.2.t₁
      t₂ := sample.2.t₂ })

@[simp]
theorem manifoldNonzeroQuery_theorem21PointFirstToNonzeroSample
    (sample : ManifoldAmbient F m × Theorem21PointRand K F m) :
    manifoldNonzeroQuery (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample) =
      sample.1 := by
  classical
  ext i
  simp [theorem21PointFirstToNonzeroSample, manifoldNonzeroQuery,
    manifoldNonzeroToFull, manifoldQuery, theorem21BasePointFromQuery,
    ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
    ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  field_simp [sample.2.t₀.ne_zero]
  ring

@[simp]
theorem theorem21PointFirstToNonzeroSample_toPointFirst
    (sample : ManifoldAmbient F m × Theorem21PointRand K F m) :
    theorem21NonzeroSampleToPointFirst (K := K) (F := F) (m := m)
        (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample) =
      sample := by
  cases sample with
  | mk x R =>
    apply Prod.ext
    · exact manifoldNonzeroQuery_theorem21PointFirstToNonzeroSample
        (K := K) (F := F) (m := m) (x, R)
    · cases R
      rfl

@[simp]
theorem theorem21NonzeroSampleToPointFirst_toNonzeroSample
    (sample : ManifoldLDTNonzeroSample K F m) :
    theorem21PointFirstToNonzeroSample (K := K) (F := F)
        (theorem21NonzeroSampleToPointFirst (K := K) (F := F) (m := m) sample) =
      sample := by
  cases sample with
  | mk t rest =>
    rcases rest with ⟨z, y₁, y₂, t₁, t₂⟩
    ext i <;> simp [theorem21NonzeroSampleToPointFirst, theorem21PointFirstToNonzeroSample,
      theorem21BasePointFromQuery, manifoldNonzeroQuery, manifoldNonzeroToFull,
      manifoldQuery, ManifoldLDTRest.z, ManifoldLDTRest.y₁,
      ManifoldLDTRest.y₂, ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    field_simp [t.ne_zero]
    ring

/-- The point-first parametrisation `(x, R)` of nonzero Theorem 21 samples is a bijection with the
standard parametrisation, so the two uniform samplers agree. -/
def theorem21PointFirstEquivNonzeroSample :
    (ManifoldAmbient F m × Theorem21PointRand K F m) ≃
      ManifoldLDTNonzeroSample K F m where
  toFun := theorem21PointFirstToNonzeroSample (K := K) (F := F)
  invFun := theorem21NonzeroSampleToPointFirst (K := K) (F := F) (m := m)
  left_inv := theorem21PointFirstToNonzeroSample_toPointFirst (K := K) (F := F) (m := m)
  right_inv := theorem21NonzeroSampleToPointFirst_toNonzeroSample (K := K) (F := F) (m := m)

/--
A list-decoder certificate on nonzero Theorem 21 samples, whose observed and candidate values are
read at the queried point, transferred to the point-first sample space
`ManifoldAmbient F m × Theorem21PointRand K F m`. The list error and list size are unchanged,
since the change of variables preserves the uniform distribution.
-/
def ppcptoPointCertificateOfTheorem21NonzeroCertificate
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (accepts : ManifoldLDTNonzeroSample K F m → Prop)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (C :
      ExternalIngredients.ListDecoderCertificate
        (ManifoldLDTNonzeroSample K F m)
        {P : MvPolynomial (Fin m) F // P ∈ candidates} F)
    (haccept :
      ∀ sample : ManifoldLDTNonzeroSample K F m,
        C.accepts sample ↔ accepts sample)
    (hobserved :
      ∀ sample : ManifoldLDTNonzeroSample K F m,
        C.observed sample = B (manifoldNonzeroQuery (K := K) (F := F) (m := m) sample))
    (hcandidate :
      ∀ (P : {P : MvPolynomial (Fin m) F // P ∈ candidates})
        (sample : ManifoldLDTNonzeroSample K F m),
        C.candidateValue P sample =
          MvPolynomial.eval
            (manifoldNonzeroQuery (K := K) (F := F) (m := m) sample) P.1) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldAmbient F m × Theorem21PointRand K F m)
      {P : MvPolynomial (Fin m) F // P ∈ candidates} F where
  accepts := fun sample =>
    accepts (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample)
  observed := fun sample => B sample.1
  candidateValue := fun P sample => MvPolynomial.eval sample.1 P.1
  listError := C.listError
  listSizeBudget := C.listSizeBudget
  outsideListBound := by
    classical
    let E : ManifoldAmbient F m × Theorem21PointRand K F m → Prop :=
      fun sample =>
        accepts (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample) ∧
          ListSoundness.missesAll
            (fun sample => B sample.1)
            (fun (P : {P : MvPolynomial (Fin m) F // P ∈ candidates}) sample =>
              MvPolynomial.eval sample.1 P.1) sample
    let Fevent : ManifoldLDTNonzeroSample K F m → Prop :=
      fun sample => C.accepts sample ∧
        ListSoundness.missesAll C.observed C.candidateValue sample
    have heq : eventProb E = eventProb Fevent := by
      refine eventProb_equiv
        (theorem21PointFirstEquivNonzeroSample (K := K) (F := F) (m := m))
        E Fevent ?_
      intro sample
      constructor
      · intro h
        refine ⟨(haccept _).2 h.1, ?_⟩
        intro P hmatch
        exact h.2 P (by
          calc
            B sample.1 =
                C.observed
                  (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample) := by
                  rw [hobserved]
                  simp
            _ =
                C.candidateValue P
                  (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample) := hmatch
            _ = MvPolynomial.eval sample.1 P.1 := by
                  rw [hcandidate]
                  simp)
      · intro h
        refine ⟨(haccept _).1 h.1, ?_⟩
        intro P hmatch
        exact h.2 P (by
          calc
            C.observed
                (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample) =
                B sample.1 := by
                  rw [hobserved]
                  simp
            _ = MvPolynomial.eval sample.1 P.1 := hmatch
            _ =
                C.candidateValue P
                  (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample) := by
                  rw [hcandidate]
                  simp)
    simpa [E] using heq.trans_le C.outsideListBound
  card_bound := C.card_bound

@[simp]
theorem ppcptoPointCertificateOfTheorem21NonzeroCertificate_listError
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (accepts : ManifoldLDTNonzeroSample K F m → Prop)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (C :
      ExternalIngredients.ListDecoderCertificate
        (ManifoldLDTNonzeroSample K F m)
        {P : MvPolynomial (Fin m) F // P ∈ candidates} F)
    (haccept hobserved hcandidate) :
    (ppcptoPointCertificateOfTheorem21NonzeroCertificate
      (K := K) (F := F) (m := m) B accepts candidates C
      haccept hobserved hcandidate).listError = C.listError := by
  rfl

@[simp]
theorem ppcptoPointCertificateOfTheorem21NonzeroCertificate_listSizeBudget
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (accepts : ManifoldLDTNonzeroSample K F m → Prop)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (C :
      ExternalIngredients.ListDecoderCertificate
        (ManifoldLDTNonzeroSample K F m)
        {P : MvPolynomial (Fin m) F // P ∈ candidates} F)
    (haccept hobserved hcandidate) :
    (ppcptoPointCertificateOfTheorem21NonzeroCertificate
      (K := K) (F := F) (m := m) B accepts candidates C
      haccept hobserved hcandidate).listSizeBudget = C.listSizeBudget := by
  rfl

/--
The Theorem 21 list-decoder certificate for the canonical nonzero heavy list, in the point-first
sample space. The hypothesis `hMR21` is the outside-list acceptance bound of Theorem 21 for that
list.
-/
def ppcptoPointCertificateOfTheorem21
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldAmbient F m × Theorem21PointRand K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B
          hδ_pos hδ_lt_two hm hδ_bound).candidates} F :=
  ppcptoPointCertificateOfTheorem21NonzeroCertificate
    (K := K) (F := F) (m := m) B
    (manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A)
    (mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound).candidates
    (manifoldNonzeroLDTListDecoderCertificateOfTheorem21
      (K := K) (F := F) (m := m) (d0 := d0)
      B A hδ_pos hδ_lt_two hm hδ_bound hMR21)
    (by intro sample; rfl)
    (by intro sample; rfl)
    (by intro P sample; rfl)

/--
Theorem 21 data on the point-first sample space: a list of candidate polynomials of degree at
most `d0` containing every such polynomial that agrees with `B` on a `δ` fraction of points, of
size at most `2 / δ`, together with a list-decoder certificate for it with list error
`mrTheorem21ErrorConstant * δ`, whose acceptance is the nonzero manifold test and whose observed
and candidate values are `B` and the candidates evaluated at the queried point.
-/
structure PpcptoPointCertificatePackage
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (δ : ℝ) where
  candidates : Finset (MvPolynomial (Fin m) F)
  degree_mem :
    ∀ P : MvPolynomial (Fin m) F, P ∈ candidates → P.totalDegree ≤ d0
  complete :
    ∀ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 → δ ≤ lowDegreeAgreementProb B P → P ∈ candidates
  card_bound : ((candidates.card : ℝ) ≤ 2 / δ)
  cert :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldAmbient F m × Theorem21PointRand K F m)
      {P : MvPolynomial (Fin m) F // P ∈ candidates} F
  listError_eq : cert.listError = mrTheorem21ErrorConstant * δ
  listSizeBudget_eq : cert.listSizeBudget = 2 / δ
  haccept :
    ∀ sample : ManifoldAmbient F m × Theorem21PointRand K F m,
      cert.accepts sample ↔
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m)
          B A (theorem21PointFirstToNonzeroSample (K := K) (F := F) sample)
  hobserved :
    ∀ sample : ManifoldAmbient F m × Theorem21PointRand K F m,
      cert.observed sample = B sample.1
  hcandidate :
    ∀ (P : {P : MvPolynomial (Fin m) F // P ∈ candidates})
      (sample : ManifoldAmbient F m × Theorem21PointRand K F m),
      cert.candidateValue P sample = MvPolynomial.eval sample.1 P.1

/--
The point-first Theorem 21 data for the canonical heavy list, from the Theorem 21 outside-list
bound `hMR21`; the list-size bound `2 / δ` comes from the Plotkin bound
`LowDegreeHeavyList.card_le_two_div_tau`.
-/
def ppcptoPointCertificatePackageOfTheorem21
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d0 ≤ δ)
    (hMR21 :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (mrTheorem21CanonicalNonzeroHeavyList
            (K := K) (F := F) (m := m) (d0 := d0) B
            hδ_pos hδ_lt_two hm hδ_bound).candidates ≤
        mrTheorem21ErrorConstant * δ) :
    PpcptoPointCertificatePackage
      (K := K) (F := F) (m := m) (d0 := d0) B A δ := by
  classical
  let H :=
    mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B
      hδ_pos hδ_lt_two hm hδ_bound
  let C :
      ExternalIngredients.ListDecoderCertificate
        (ManifoldAmbient F m × Theorem21PointRand K F m)
        {P : MvPolynomial (Fin m) F // P ∈ H.candidates} F :=
    ppcptoPointCertificateOfTheorem21
      (K := K) (F := F) (m := m) (d0 := d0)
      B A hδ_pos hδ_lt_two hm hδ_bound
      (by simpa [H] using hMR21)
  have hfield_plotkin :
      (d0 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
    degree_div_card_le_delta_sq_div_four_of_mrTheorem21DeltaLowerBound_le
      (K := K) (F := F) (m := m) (d := d0) hm
      (lt_of_le_of_lt hδ_bound hδ_lt_two) hδ_bound
  have hcard : (H.candidates.card : ℝ) ≤ 2 / δ :=
    LowDegreeHeavyList.card_le_two_div_tau
      (K := F) (n := m) (d := d0) H hδ_pos hfield_plotkin
  exact
    { candidates := H.candidates
      degree_mem := H.degree_mem
      complete := H.complete
      card_bound := hcard
      cert := C
      listError_eq := rfl
      listSizeBudget_eq := rfl
      haccept := by
        intro sample
        rfl
      hobserved := by
        intro sample
        rfl
      hcandidate := by
        intro P sample
        rfl }

end

end
end PCP.MRAlmostLinear
