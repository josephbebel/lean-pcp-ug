import PCP.MRLowDegree.Theorem21.Surface
import Codes.ListDecoding.LocalDecoding
import PCP.MRLowDegree.Section7.Interpolation.OffDiagonalEndpoint
import PCP.MRLowDegree.Sampling.ProductPointMarginal
import Probability.Events.FiniteField

/-!
# Product-sampler form of the nonzero manifold sampler

This file rewrites the nonzero Figure-8/manifold sampler of Moshkovitz–Raz, "Sub-Constant
Error Low Degree Test of Almost Linear Size", as the product sampler used by the finite
Section 8 off-diagonal theorem.  The change of variables (`manifoldNonzeroBridgeEquiv`;
declarations named `manifoldNonzeroBridge...` live on its product side) is

`(t₀, z, y₁, y₂, t₁, t₂) ↔ ((t₀, t₁, t₂), x, (y₁, y₂))`,

where `x = t₀ z + t₁ y₁ + t₂ y₂` and `t₀ ≠ 0`.  This lets the finite off-diagonal
theorem use a uniform ambient point as its `Point` coordinate.

The almost-transitivity/large-clique geometric statement of Moshkovitz–Raz and Raz–Safra for
these manifold views is stated (not proved) as the proposition
`manifoldNonzero_offDiagonal_missing_geometric_theorem` at the end of this file.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Codes Codes.ReedMuller Probability

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/-- The common randomness in the Section 8 product view of the nonzero manifold sampler. -/
abbrev ManifoldNonzeroCore (F : Type*) [Field F] := Fˣ × F × F

/--
The local-view randomness left after the common trivariate parameter and
ambient query point are fixed.
-/
abbrev ManifoldNonzeroHyper (K : Type*) (m : ℕ) :=
  ManifoldDirection K m × ManifoldDirection K m

/-- Product-sampler form used by `oneHyperplaneSuccessEvent`. -/
abbrev ManifoldNonzeroBridgeSample (K F : Type*) [Field K] [Field F] (m : ℕ) :=
  (ManifoldNonzeroCore F × ManifoldAmbient F m) × ManifoldNonzeroHyper K m

/-- The two-view product sample space: common randomness, ambient point, and two hyper-views. -/
abbrev ManifoldNonzeroBridgePairSample (K F : Type*) [Field K] [Field F] (m : ℕ) :=
  (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
    (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m)

/-- The sampled ambient point in the product-sampler representation. -/
def manifoldNonzeroBridgePoint (S : ManifoldNonzeroBridgeSample K F m) :
    ManifoldAmbient F m :=
  S.1.2

/-- The trivariate parameter determined by the common Section 8 randomness. -/
def manifoldNonzeroCoreParam (c : ManifoldNonzeroCore F) : ManifoldParam F :=
  fun i =>
    if i = 0 then (c.1 : F)
    else if i = 1 then c.2.1
    else c.2.2

@[simp]
theorem manifoldNonzeroCoreParam_zero (c : ManifoldNonzeroCore F) :
    manifoldNonzeroCoreParam c 0 = (c.1 : F) := by
  simp [manifoldNonzeroCoreParam]

@[simp]
theorem manifoldNonzeroCoreParam_one (c : ManifoldNonzeroCore F) :
    manifoldNonzeroCoreParam c 1 = c.2.1 := by
  simp [manifoldNonzeroCoreParam]

@[simp]
theorem manifoldNonzeroCoreParam_two (c : ManifoldNonzeroCore F) :
    manifoldNonzeroCoreParam c 2 = c.2.2 := by
  simp [manifoldNonzeroCoreParam]

/--
Recover the representation base point `z` from the common trivariate
parameter, the sampled ambient query point, and the two subfield directions.
-/
def manifoldNonzeroBridgeBase
    (c : ManifoldNonzeroCore F) (h : ManifoldNonzeroHyper K m)
    (x : ManifoldAmbient F m) : ManifoldAmbient F m :=
  ((c.1 : F)⁻¹) •
    (x - c.2.1 • embeddedDirection (K := K) (F := F) h.1 -
      c.2.2 • embeddedDirection (K := K) (F := F) h.2)

/-- Recovered local view for the original representation-dependent oracle. -/
def manifoldNonzeroBridgeView
    (c : ManifoldNonzeroCore F) (h : ManifoldNonzeroHyper K m)
    (x : ManifoldAmbient F m) : ManifoldLDTView K F m :=
  (manifoldNonzeroBridgeBase (K := K) (F := F) c h x, h.1, h.2)

/-- Local oracle value in the product-sampler coordinates. -/
def manifoldNonzeroBridgeOracleValue
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (c : ManifoldNonzeroCore F) (h : ManifoldNonzeroHyper K m)
    (x : ManifoldAmbient F m) : F :=
  MvPolynomial.eval (manifoldNonzeroCoreParam (F := F) c)
    (A (manifoldNonzeroBridgeView (K := K) (F := F) c h x))

/-- The Section 8 `success` predicate for the nonzero manifold LDT sampler. -/
def manifoldNonzeroBridgeSuccess
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (c : ManifoldNonzeroCore F) (h : ManifoldNonzeroHyper K m)
    (x : ManifoldAmbient F m) : Prop :=
  manifoldNonzeroBridgeOracleValue (K := K) (F := F) A c h x = B x

/--
Raw consistency of two local manifold-direction views in the product sampler:
for every common trivariate parameter and ambient point, the two recovered
representation-dependent oracle values agree.
-/
def manifoldNonzeroBridgeConsistent
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (u v : ManifoldNonzeroHyper K m) : Prop :=
  ∀ (c : ManifoldNonzeroCore F) (x : ManifoldAmbient F m),
    manifoldNonzeroBridgeOracleValue (K := K) (F := F) A c u x =
      manifoldNonzeroBridgeOracleValue (K := K) (F := F) A c v x

/-- The consistency predicate `manifoldNonzeroBridgeConsistent` is symmetric. -/
theorem manifoldNonzeroBridgeConsistent_symm
    (A : LowDegreeManifoldLDTOracle K F m d₀) :
    ∀ u v : ManifoldNonzeroHyper K m,
      manifoldNonzeroBridgeConsistent (K := K) (F := F) A u v →
        manifoldNonzeroBridgeConsistent (K := K) (F := F) A v u := by
  intro u v huv c x
  exact (huv c x).symm

/-- A global polynomial `P` explains a hyper-view `h`: for every common parameter `c` and ambient
point `x`, the local oracle value of `h` at `(c, x)` equals `P(x)`. -/
def manifoldNonzeroBridgeGlobalExplains
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F) (h : ManifoldNonzeroHyper K m) : Prop :=
  ∀ (c : ManifoldNonzeroCore F) (x : ManifoldAmbient F m),
    manifoldNonzeroBridgeOracleValue (K := K) (F := F) A c h x =
      MvPolynomial.eval x P

/-- Pointwise agreement density for the ambient point coordinate of a Section 8 sample. -/
def manifoldNonzeroBridgePointDensity
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F)
    (sample :
      (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
        (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m)) : ℝ :=
  Agreement.propIndicator (B sample.1.2 = MvPolynomial.eval sample.1.2 P)

/-- Global agreement density for a candidate polynomial. -/
def manifoldNonzeroBridgeGlobalDensity
    [Fintype F] (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F) : ℝ :=
  lowDegreeAgreementProb B P

/-- The canonical Theorem 21 heavy global candidate list, in product-sampler notation. -/
def manifoldNonzeroBridgeCanonicalCandidates
    [Fintype F] [Fintype K] [DecidableEq F]
    (B : ManifoldAmbient F m → F) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ) :
    Finset (MvPolynomial (Fin m) F) :=
  (mrTheorem21CanonicalNonzeroHeavyList
    (K := K) (F := F) (m := m) (d0 := d₀) B
    hδ_pos hδ_lt_two hm hδ_bound).candidates

@[simp]
theorem manifoldNonzeroBridgeBase_of_query
    (c : ManifoldNonzeroCore F) (h : ManifoldNonzeroHyper K m)
    (z : ManifoldAmbient F m) :
    manifoldNonzeroBridgeBase (K := K) (F := F) c h
      ((c.1 : F) • z + c.2.1 • embeddedDirection (K := K) (F := F) h.1 +
        c.2.2 • embeddedDirection (K := K) (F := F) h.2) = z := by
  ext i
  dsimp [manifoldNonzeroBridgeBase, embeddedDirection]
  field_simp [c.1.ne_zero]
  ring

@[simp]
theorem manifoldNonzeroBridge_query_of_base
    (c : ManifoldNonzeroCore F) (h : ManifoldNonzeroHyper K m)
    (x : ManifoldAmbient F m) :
    (c.1 : F) • manifoldNonzeroBridgeBase (K := K) (F := F) c h x +
        c.2.1 • embeddedDirection (K := K) (F := F) h.1 +
          c.2.2 • embeddedDirection (K := K) (F := F) h.2 = x := by
  ext i
  dsimp [manifoldNonzeroBridgeBase, embeddedDirection]
  field_simp [c.1.ne_zero]
  ring

/--
The finite change of variables between the nonzero sampler of the paper and the
Section 8 product sampler.
-/
def manifoldNonzeroBridgeEquiv :
    ManifoldLDTNonzeroSample K F m ≃ ManifoldNonzeroBridgeSample K F m where
  toFun := fun R =>
    ((((R.1, (R.2.t₁, R.2.t₂)),
      manifoldNonzeroQuery (K := K) (F := F) (m := m) R), (R.2.y₁, R.2.y₂)))
  invFun := fun S =>
    let c : ManifoldNonzeroCore F := S.1.1
    let x : ManifoldAmbient F m := S.1.2
    let h : ManifoldNonzeroHyper K m := S.2
    (c.1,
      (manifoldNonzeroBridgeBase (K := K) (F := F) c h x,
        (h.1, (h.2, (c.2.1, c.2.2)))))
  left_inv := by
    intro R
    cases R with
    | mk t rest =>
      cases rest with
      | mk z rest2 =>
      cases rest2 with
      | mk y1 rest3 =>
      cases rest3 with
      | mk y2 rest4 =>
      cases rest4 with
      | mk t1 t2 =>
        simp [ManifoldLDTRest.t₁, ManifoldLDTRest.t₂, ManifoldLDTRest.y₁,
          ManifoldLDTRest.y₂, manifoldNonzeroQuery, manifoldNonzeroToFull,
          manifoldQuery]
        exact manifoldNonzeroBridgeBase_of_query
          (K := K) (F := F) (m := m) (t, (t1, t2)) (y1, y2) z
  right_inv := by
    intro S
    cases S with
    | mk cx h =>
      cases cx with
      | mk c x =>
      cases c with
      | mk t tt =>
      cases tt with
      | mk t1 t2 =>
      cases h with
      | mk y1 y2 =>
        simp [manifoldNonzeroQuery, manifoldNonzeroToFull, manifoldQuery,
          ManifoldLDTRest.t₁, ManifoldLDTRest.t₂, ManifoldLDTRest.y₁,
          ManifoldLDTRest.y₂]
        exact manifoldNonzeroBridge_query_of_base
          (K := K) (F := F) (m := m) (t, (t1, t2)) (y1, y2) x

@[simp]
theorem manifoldNonzeroBridgeView_of_sample
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroBridgeView (K := K) (F := F)
        (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R).1.1
        (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R).2
        (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R).1.2 =
      manifoldNonzeroView (K := K) (F := F) (m := m) R := by
  cases R with
  | mk t rest =>
    cases rest with
    | mk z rest2 =>
    cases rest2 with
    | mk y1 rest3 =>
    cases rest3 with
    | mk y2 rest4 =>
    cases rest4 with
    | mk t1 t2 =>
      simp [manifoldNonzeroBridgeEquiv, manifoldNonzeroBridgeView,
        manifoldNonzeroQuery, manifoldNonzeroToFull, manifoldQuery,
        ManifoldLDTRest.t₁, ManifoldLDTRest.t₂, ManifoldLDTRest.y₁,
        ManifoldLDTRest.y₂]
      simpa [ManifoldLDTRest.z] using manifoldNonzeroBridgeBase_of_query
        (K := K) (F := F) (m := m) (t, (t1, t2)) (y1, y2) z

@[simp]
theorem manifoldNonzeroCoreParam_of_sample
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroCoreParam (F := F)
        (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R).1.1 =
      manifoldNonzeroParam (K := K) (F := F) (m := m) R := by
  ext i
  fin_cases i <;> simp [manifoldNonzeroBridgeEquiv, manifoldNonzeroCoreParam]

@[simp]
theorem manifoldNonzeroBridgePoint_of_sample
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroBridgePoint
        (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R) =
      manifoldNonzeroQuery (K := K) (F := F) (m := m) R := by
  rfl

/-- The product-sampler success event is exactly the nonzero manifold LDT acceptance event. -/
theorem manifoldNonzeroLDTAccepts_iff_bridgeSuccess
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A R ↔
      oneHyperplaneSuccessEvent
        (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A)
        (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R) := by
  simp [oneHyperplaneSuccessEvent, manifoldNonzeroBridgeSuccess,
    manifoldNonzeroBridgeOracleValue, manifoldNonzeroLDTAccepts,
    manifoldNonzeroOracleValue]
  rfl

/-- The outside-list event is unchanged by the product-sampler change of variables. -/
theorem manifoldNonzeroOutsideList_iff_bridgeOutsideList
    [Fintype F] [Fintype K]
    (B : ManifoldAmbient F m → F)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (R : ManifoldLDTNonzeroSample K F m) :
    manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R ↔
      outsideLowDegreeList
        (K := F) (Rand := ManifoldNonzeroBridgeSample K F m) (n := m)
        manifoldNonzeroBridgePoint B candidates
        (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m) R) := by
  rfl

/--
Outside-list accepting mass for the nonzero sampler, rewritten on the
Section 8 product sample space.
-/
theorem manifoldNonzeroOutsideListAcceptProb_eq_bridge
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A candidates =
      eventProb (fun S : ManifoldNonzeroBridgeSample K F m =>
        oneHyperplaneSuccessEvent
            (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A) S ∧
          outsideLowDegreeList
            (K := F) (Rand := ManifoldNonzeroBridgeSample K F m) (n := m)
            manifoldNonzeroBridgePoint B candidates S) := by
  refine eventProb_equiv
    (manifoldNonzeroBridgeEquiv (K := K) (F := F) (m := m))
    (fun R : ManifoldLDTNonzeroSample K F m =>
      manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B A R ∧
        manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B candidates R)
    (fun S : ManifoldNonzeroBridgeSample K F m =>
      oneHyperplaneSuccessEvent
          (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A) S ∧
        outsideLowDegreeList
          (K := F) (Rand := ManifoldNonzeroBridgeSample K F m) (n := m)
          manifoldNonzeroBridgePoint B candidates S)
    ?_
  intro R
  constructor
  · intro hR
    exact ⟨(manifoldNonzeroLDTAccepts_iff_bridgeSuccess
      (K := K) (F := F) (m := m) B A R).1 hR.1, hR.2⟩
  · intro hR
    exact ⟨(manifoldNonzeroLDTAccepts_iff_bridgeSuccess
      (K := K) (F := F) (m := m) B A R).2 hR.1, hR.2⟩

/-- Adding an independent right coordinate preserves an event on the first coordinate. -/
theorem eventProb_prod_fst_eq
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    eventProb (fun sample : A × B => E sample.1) = eventProb E := by
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb
  apply Probability.avg_eq_of_const
  intro a
  by_cases ha : E a
  · unfold Probability.avg
    have hcard : (Fintype.card B : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
    simp [ha, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [ha, Probability.avg]

omit [Algebra K F] in
/-- The ambient point coordinate of the product sampler is uniformly distributed. -/
theorem eventProb_bridgePoint_eq
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (E : ManifoldAmbient F m → Prop) :
    eventProb (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        E sample.1.2) =
      eventProb E := by
  change eventProb (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        (fun pointSample : ManifoldNonzeroCore F × ManifoldAmbient F m =>
          E pointSample.2) sample.1) =
      eventProb E
  rw [eventProb_prod_fst_eq
    (A := ManifoldNonzeroCore F × ManifoldAmbient F m)
    (B := ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m)
    (E := fun pointSample : ManifoldNonzeroCore F × ManifoldAmbient F m =>
      E pointSample.2)]
  exact eventProb_prod_snd_eq E

omit [Algebra K F] in
/-- The average point-agreement density over the product sampler is the global
point-agreement probability. -/
theorem manifoldNonzeroBridgePointDensity_avg_eq_global
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
        (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        manifoldNonzeroBridgePointDensity (K := K) (F := F) B P sample) =
      manifoldNonzeroBridgeGlobalDensity (F := F) B P := by
  change
    eventProb (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        B sample.1.2 = MvPolynomial.eval sample.1.2 P) =
      lowDegreeAgreementProb B P
  exact eventProb_bridgePoint_eq
    (K := K) (F := F) (m := m)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)

omit [Algebra K F] in
/--
A coarse finite variance bound (`≤ 1`) for the point-agreement density.  The subfield sampler
bound of Corollary 5.6 of Moshkovitz–Raz (`≤ 1 / |K|`) holds only after averaging along a
subfield line; that line version is
`manifoldNonzeroBridgeSubfieldLineDensity_variance_le_global_div_card`.
-/
theorem manifoldNonzeroBridgePointDensity_variance_le_one
    [Fintype F] [Fintype K] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F) (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun sample :
        (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
          (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m) =>
        (manifoldNonzeroBridgePointDensity (K := K) (F := F) B P sample -
          manifoldNonzeroBridgeGlobalDensity (F := F) B P) ^ (2 : ℕ)) ≤
      1 := by
  classical
  let Ω :=
    (ManifoldNonzeroCore F × ManifoldAmbient F m) ×
      (ManifoldNonzeroHyper K m × ManifoldNonzeroHyper K m)
  let g : ℝ := manifoldNonzeroBridgeGlobalDensity (F := F) B P
  have hg_nonneg : 0 ≤ g := by
    simpa [g, manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using
      eventProb_nonneg
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  have hg_le_one : g ≤ 1 := by
    simpa [g, manifoldNonzeroBridgeGlobalDensity, lowDegreeAgreementProb] using
      eventProb_le_one
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  have hpoint : ∀ sample : Ω,
      (manifoldNonzeroBridgePointDensity (K := K) (F := F) B P sample - g) ^ (2 : ℕ) ≤
        1 := by
    intro sample
    by_cases h :
        B sample.1.2 = MvPolynomial.eval sample.1.2 P
    · have hsq : (1 - g) ^ (2 : ℕ) ≤ 1 := by
        nlinarith [hg_nonneg, hg_le_one]
      simpa [manifoldNonzeroBridgePointDensity, Agreement.propIndicator, g, h] using hsq
    · have hsq : (0 - g) ^ (2 : ℕ) ≤ 1 := by
        nlinarith [hg_nonneg, hg_le_one]
      simpa [manifoldNonzeroBridgePointDensity, Agreement.propIndicator, g, h] using hsq
  have havg :
      Probability.avg (fun sample : Ω =>
        (manifoldNonzeroBridgePointDensity (K := K) (F := F) B P sample - g) ^
          (2 : ℕ)) ≤ Probability.avg (fun _sample : Ω => (1 : ℝ)) :=
    Probability.avg_le_avg' hpoint
  have hconst : Probability.avg (fun _sample : Ω => (1 : ℝ)) = 1 := by
    unfold Probability.avg
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  simpa [Ω, g, hconst] using havg

/--
If a global candidate explains a sampled hyper-view and that view succeeds,
then the point-agreement density of the candidate is exactly one on that sample.
-/
theorem manifoldNonzeroBridgePointDensity_eq_one_of_success_of_explains
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    (c : ManifoldNonzeroCore F) (h : ManifoldNonzeroHyper K m)
    (x : ManifoldAmbient F m)
    (hsuccess :
      manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A c h x)
    (hexplains :
      manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) A P h) :
    manifoldNonzeroBridgePointDensity (K := K) (F := F) B P
        (((c, x), (h, h))) = 1 := by
  have hBx : B x = MvPolynomial.eval x P := by
    exact hsuccess.symm.trans (hexplains c x)
  simp [manifoldNonzeroBridgePointDensity, Agreement.propIndicator, hBx]

/--
The Moshkovitz–Raz/Raz–Safra geometric statement for the product-sampler form above, as a
proposition; it is not proved in the library.

It says that for `0 < m`, every word `B`, every local oracle `A` and every `δ` with
`0 < δ < 2` and `mrTheorem21DeltaLowerBound ≤ δ`, the accepting probability outside the
canonical Theorem 21 heavy list `manifoldNonzeroBridgeCanonicalCandidates`
(`manifoldNonzeroOutsideListAcceptProb`) is at most `mrTheorem21ErrorConstant * δ`.  Deriving
it from
`ComponentLargeClique.exists_heavy_polynomial_candidate_of_offDiagonal_spotting_card_mrTheorem21Budget`
needs the off-diagonal hyperplane relation for `manifoldNonzeroBridgeConsistent`, the
bad-geometry and polynomial spotting events with cardinality bounds at the paper's parameter
scale, the large-clique agreement model `PairwiseCutAgreementModel` for the recovered manifold
views, and the subfield sampler variance bound `≤ 1 / |K|` for the point-agreement density.
-/
def manifoldNonzero_offDiagonal_missing_geometric_theorem
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] : Prop :=
  ∀ (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ),
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A
          (manifoldNonzeroBridgeCanonicalCandidates
            (K := K) (F := F) (m := m) (d₀ := d₀) B
            hδ_pos hδ_lt_two hm hδ_bound) ≤
        mrTheorem21ErrorConstant * δ

end

end
end PCP.MRLowDegree
