import PCP.MRLowDegree.Section6.RawEstimate
import Codes.ReedMuller.Uniqueness

/-!
# Nondegenerate Section 6 quotient geometry

This module proves the finite affine-plane coordinate facts needed for the
nondegenerate case of the Section 6 Schwartz–Zippel quotient in Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*. The
fiber quotient keeps the ordered directions and quotients only the recovered
base point by shifts in those two directions. The file builds that quotient
explicitly and assembles it into a
`PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient`
(`plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_badAwareSection`).
-/

namespace PCP.MRLowDegree
section
open DHK


noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Recovered SpacePoint base point of a fixed-core plane-point sample. -/
def plowDimSection6FixedCoreRecoveredBase
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) : ManifoldAmbient F m :=
  planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Recovered SpacePoint view of a fixed-core plane-point sample. -/
def plowDimSection6FixedCoreRecoveredView
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) : ManifoldLDTView K F m :=
  (plowDimSection6FixedCoreRecoveredBase (K := K) (F := F) c sample,
    sample.2.1, sample.2.2)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A nondegenerate fixed-core sample has an independent recovered view. -/
theorem plowDimSection6FixedCoreRecoveredView_independent
    (c : PlanePointFixedCore F)
    (sample : PlowDimSection6FixedCoreNondegenerateSample
      (K := K) (F := F) (m := m) c) :
    spacePointIndependent (K := K) (F := F)
      (plowDimSection6FixedCoreRecoveredView
        (K := K) (F := F) (m := m) c sample.1).1
      (plowDimSection6FixedCoreRecoveredView
        (K := K) (F := F) (m := m) c sample.1).2.1
      (plowDimSection6FixedCoreRecoveredView
        (K := K) (F := F) (m := m) c sample.1).2.2 := by
  have hsample := sample.2
  rw [plowDimSection6FixedCoreSampleNondegenerate] at hsample
  rw [spacePointDependent] at hsample
  simpa [plowDimSection6FixedCoreRecoveredView,
    plowDimSection6FixedCoreRecoveredBase] using hsample

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Replacing the SpacePoint base vector by the base plus a linear combination of
the two direction vectors preserves the nondegeneracy condition `spacePointIndependent`.
-/
theorem spacePointIndependent_base_add_direction_combo
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (a b : F) :
    spacePointIndependent (K := K) (F := F)
      (z + a • embeddedDirection (F := F) y₁ +
        b • embeddedDirection (F := F) y₂) y₁ y₂ := by
  classical
  rw [spacePointIndependent, Fintype.linearIndependent_iff] at hind ⊢
  intro coeff hsum i
  let oldCoeff : Fin 3 → F := fun j =>
    if j = 0 then coeff 0
    else if j = 1 then coeff 1 + coeff 0 * a
    else coeff 2 + coeff 0 * b
  have hsum_old :
      ∑ j : Fin 3, oldCoeff j •
          spacePointGenerator (K := K) (F := F) z y₁ y₂ j = 0 := by
    have hsum_eq :
        ∑ j : Fin 3, coeff j •
            spacePointGenerator (K := K) (F := F)
              (z + a • embeddedDirection (F := F) y₁ +
                b • embeddedDirection (F := F) y₂) y₁ y₂ j =
          ∑ j : Fin 3, oldCoeff j •
            spacePointGenerator (K := K) (F := F) z y₁ y₂ j := by
      simp [oldCoeff, spacePointGenerator, smul_add, add_smul, mul_smul,
        Fin.sum_univ_three]
      abel
    rw [← hsum_eq]
    exact hsum
  have hcoeff := hind oldCoeff hsum_old
  have h0 : coeff 0 = 0 := by
    simpa [oldCoeff] using hcoeff 0
  have h1 : coeff 1 = 0 := by
    have h := hcoeff 1
    simp [oldCoeff, h0] at h
    exact h
  have h2 : coeff 2 = 0 := by
    have h := hcoeff 2
    simp [oldCoeff, h0] at h
    exact h
  fin_cases i <;> assumption

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The converse base-shift nondegeneracy statement, obtained by shifting back.
-/
theorem spacePointIndependent_of_base_add_direction_combo
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    {a b : F}
    (hind :
      spacePointIndependent (K := K) (F := F)
        (z + a • embeddedDirection (F := F) y₁ +
          b • embeddedDirection (F := F) y₂) y₁ y₂) :
    spacePointIndependent (K := K) (F := F) z y₁ y₂ := by
  have hshift :=
    spacePointIndependent_base_add_direction_combo
      (K := K) (F := F)
      (z := z + a • embeddedDirection (F := F) y₁ +
        b • embeddedDirection (F := F) y₂)
      (y₁ := y₁) (y₂ := y₂) hind (-a) (-b)
  convert hshift using 3
  ext i
  simp [Pi.add_apply, Pi.smul_apply]
  abel

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Base shifts along the two direction vectors preserve and reflect SpacePoint
nondegeneracy.
-/
theorem spacePointIndependent_base_add_direction_combo_iff
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (a b : F) :
    spacePointIndependent (K := K) (F := F)
        (z + a • embeddedDirection (F := F) y₁ +
          b • embeddedDirection (F := F) y₂) y₁ y₂ ↔
      spacePointIndependent (K := K) (F := F) z y₁ y₂ := by
  constructor
  · exact spacePointIndependent_of_base_add_direction_combo
      (K := K) (F := F) (z := z) (y₁ := y₁) (y₂ := y₂)
      (a := a) (b := b)
  · intro hind
    exact spacePointIndependent_base_add_direction_combo
      (K := K) (F := F) (z := z) (y₁ := y₁) (y₂ := y₂) hind a b

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
In an independent SpacePoint chart, the two direction-shift coordinates of a
base point are unique.
-/
theorem spacePointIndependent_direction_shift_unique
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    {a b a' b' : F}
    (h :
      z + a • embeddedDirection (F := F) y₁ +
          b • embeddedDirection (F := F) y₂ =
        z + a' • embeddedDirection (F := F) y₁ +
          b' • embeddedDirection (F := F) y₂) :
    a = a' ∧ b = b' := by
  classical
  rw [spacePointIndependent, Fintype.linearIndependent_iff] at hind
  let coeff : Fin 3 → F := fun i =>
    if i = 0 then 0 else if i = 1 then a - a' else b - b'
  have hsum :
      ∑ i : Fin 3, coeff i •
          spacePointGenerator (K := K) (F := F) z y₁ y₂ i = 0 := by
    have hsub :
        a • embeddedDirection (F := F) y₁ +
            b • embeddedDirection (F := F) y₂ -
          (a' • embeddedDirection (F := F) y₁ +
            b' • embeddedDirection (F := F) y₂) = 0 := by
      calc
        a • embeddedDirection (F := F) y₁ +
              b • embeddedDirection (F := F) y₂ -
            (a' • embeddedDirection (F := F) y₁ +
              b' • embeddedDirection (F := F) y₂)
            =
          (z + a • embeddedDirection (F := F) y₁ +
              b • embeddedDirection (F := F) y₂) -
            (z + a' • embeddedDirection (F := F) y₁ +
              b' • embeddedDirection (F := F) y₂) := by
              abel
        _ = 0 := by
              rw [h]
              abel
    calc
      ∑ i : Fin 3, coeff i •
          spacePointGenerator (K := K) (F := F) z y₁ y₂ i =
        a • embeddedDirection (F := F) y₁ -
            a' • embeddedDirection (F := F) y₁ +
          (b • embeddedDirection (F := F) y₂ -
            b' • embeddedDirection (F := F) y₂) := by
          simp [coeff, spacePointGenerator, Fin.sum_univ_three, sub_smul]
      _ =
        a • embeddedDirection (F := F) y₁ +
            b • embeddedDirection (F := F) y₂ -
          (a' • embeddedDirection (F := F) y₁ +
            b' • embeddedDirection (F := F) y₂) := by
          abel
      _ = 0 := hsub
  have hcoeff := hind coeff hsum
  have h1 : a - a' = 0 := by
    simpa [coeff] using hcoeff 1
  have h2 : b - b' = 0 := by
    simpa [coeff] using hcoeff 2
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
A fixed-core plane sample built from an independent stable chart is
nondegenerate. The recovered base is the stable base shifted by the
sampled bivariate coordinate.
-/
theorem plowDimSection6FixedCorePlaneSample_nonDegenerate
    (c : PlanePointFixedCore F)
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (u : Fin 2 → F) :
    plowDimSection6FixedCoreSampleNondegenerate
      (K := K) (F := F) (m := m) c
      (plowDimSection6FixedCorePlaneSample
        (K := K) (F := F) (m := m) c z y₁ y₂ u) := by
  rw [plowDimSection6FixedCoreSampleNondegenerate]
  dsimp [plowDimSection6FixedCorePlaneSample]
  intro hdep
  rw [spacePointDependent] at hdep
  apply hdep
  rw [planePointBasePointFromQuery_fixedCorePlanePoint
    (K := K) (F := F) (m := m) c z y₁ y₂ u]
  exact spacePointIndependent_base_add_direction_combo
    (K := K) (F := F) (z := z) (y₁ := y₁) (y₂ := y₂) hind
    ((c.1 : F)⁻¹ * (u 0 - c.2.1))
    ((c.1 : F)⁻¹ * (u 1 - c.2.2))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Two nondegenerate fixed-core samples lie in the same Section 6 fiber when
they have the same ordered directions and their recovered bases differ by a
linear combination of those two directions.
-/
def plowDimSection6FixedCoreNondegenerateSameFiber
    (c : PlanePointFixedCore F)
    (sample target :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) : Prop :=
  sample.1.2.1 = target.1.2.1 ∧
    sample.1.2.2 = target.1.2.2 ∧
      ∃ a b : F,
        plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c target.1 =
          plowDimSection6FixedCoreRecoveredBase
              (K := K) (F := F) (m := m) c sample.1 +
            a • embeddedDirection (F := F) sample.1.2.1 +
              b • embeddedDirection (F := F) sample.1.2.2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The fixed-core same-fiber relation is reflexive. -/
theorem plowDimSection6FixedCoreNondegenerateSameFiber_refl
    (c : PlanePointFixedCore F)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c sample sample := by
  refine ⟨rfl, rfl, 0, 0, ?_⟩
  simp

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The fixed-core same-fiber relation is symmetric. -/
theorem plowDimSection6FixedCoreNondegenerateSameFiber_symm
    (c : PlanePointFixedCore F)
    {sample target :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c}
    (h :
      plowDimSection6FixedCoreNondegenerateSameFiber
        (K := K) (F := F) (m := m) c sample target) :
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c target sample := by
  rcases h with ⟨hy₁, hy₂, a, b, hbase⟩
  refine ⟨hy₁.symm, hy₂.symm, -a, -b, ?_⟩
  rw [hbase]
  simp [hy₁, hy₂]
  abel

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The fixed-core same-fiber relation is transitive. -/
theorem plowDimSection6FixedCoreNondegenerateSameFiber_trans
    (c : PlanePointFixedCore F)
    {s t r :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c}
    (hst :
      plowDimSection6FixedCoreNondegenerateSameFiber
        (K := K) (F := F) (m := m) c s t)
    (htr :
      plowDimSection6FixedCoreNondegenerateSameFiber
        (K := K) (F := F) (m := m) c t r) :
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c s r := by
  rcases hst with ⟨hsty₁, hsty₂, a, b, hstbase⟩
  rcases htr with ⟨htry₁, htry₂, a', b', htrbase⟩
  refine ⟨hsty₁.trans htry₁, hsty₂.trans htry₂, a + a', b + b', ?_⟩
  rw [htrbase, hstbase]
  simp [hsty₁, hsty₂]
  ext i
  simp [Pi.add_apply, Pi.smul_apply, add_smul]
  ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Setoid of nondegenerate fixed-core samples modulo base shifts in the sampled plane. -/
def plowDimSection6FixedCoreNondegenerateFiberSetoid
    (c : PlanePointFixedCore F) :
    Setoid (PlowDimSection6FixedCoreNondegenerateSample
      (K := K) (F := F) (m := m) c) where
  r :=
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · exact plowDimSection6FixedCoreNondegenerateSameFiber_refl
        (K := K) (F := F) (m := m) c
    · intro sample target
      exact plowDimSection6FixedCoreNondegenerateSameFiber_symm
        (K := K) (F := F) (m := m) c
    · intro sample target final
      exact plowDimSection6FixedCoreNondegenerateSameFiber_trans
        (K := K) (F := F) (m := m) c

/-- The finite fiber type for the nondegenerate Section 6 quotient. -/
abbrev PlowDimSection6FixedCoreNondegenerateFiber
    (c : PlanePointFixedCore F) :=
  Quotient (plowDimSection6FixedCoreNondegenerateFiberSetoid
    (K := K) (F := F) (m := m) c)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Quotient class of a nondegenerate fixed-core sample. -/
def plowDimSection6FixedCoreNondegenerateFiberMk
    (c : PlanePointFixedCore F)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    PlowDimSection6FixedCoreNondegenerateFiber
      (K := K) (F := F) (m := m) c :=
  Quotient.mk
    (plowDimSection6FixedCoreNondegenerateFiberSetoid
      (K := K) (F := F) (m := m) c) sample

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A chosen representative sample for a nondegenerate fixed-core fiber. -/
def plowDimSection6FixedCoreNondegenerateFiberRep
    (c : PlanePointFixedCore F)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c) :
    PlowDimSection6FixedCoreNondegenerateSample
      (K := K) (F := F) (m := m) c :=
  Classical.choose (Quotient.exists_rep fiber)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem plowDimSection6FixedCoreNondegenerateFiberRep_spec
    (c : PlanePointFixedCore F)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c) :
    plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberRep
          (K := K) (F := F) (m := m) c fiber) =
      fiber := by
  exact Classical.choose_spec (Quotient.exists_rep fiber)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The chosen representative of `sample`'s fiber is in the same fiber as `sample`. -/
theorem plowDimSection6FixedCoreNondegenerateFiberRep_sameFiber
    (c : PlanePointFixedCore F)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c
      (plowDimSection6FixedCoreNondegenerateFiberRep
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample))
      sample := by
  change
    (plowDimSection6FixedCoreNondegenerateFiberSetoid
      (K := K) (F := F) (m := m) c).r
      (plowDimSection6FixedCoreNondegenerateFiberRep
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample)) sample
  exact
    Quotient.exact
      (plowDimSection6FixedCoreNondegenerateFiberRep_spec
      (K := K) (F := F) (m := m) c
      (plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c sample))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- First base-shift coordinate in a same-fiber proof. -/
def plowDimSection6FixedCoreSameFiberShift₁
    (c : PlanePointFixedCore F)
    {sample target :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c}
    (h :
      plowDimSection6FixedCoreNondegenerateSameFiber
        (K := K) (F := F) (m := m) c sample target) : F :=
  Classical.choose h.2.2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Second base-shift coordinate in a same-fiber proof. -/
def plowDimSection6FixedCoreSameFiberShift₂
    (c : PlanePointFixedCore F)
    {sample target :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c}
    (h :
      plowDimSection6FixedCoreNondegenerateSameFiber
        (K := K) (F := F) (m := m) c sample target) : F :=
  Classical.choose (Classical.choose_spec h.2.2)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Recovered-base equation encoded by the chosen same-fiber shift coordinates. -/
theorem plowDimSection6FixedCoreSameFiber_base_eq
    (c : PlanePointFixedCore F)
    {sample target :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c}
    (h :
      plowDimSection6FixedCoreNondegenerateSameFiber
        (K := K) (F := F) (m := m) c sample target) :
    plowDimSection6FixedCoreRecoveredBase
        (K := K) (F := F) (m := m) c target.1 =
      plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample.1 +
        plowDimSection6FixedCoreSameFiberShift₁
            (K := K) (F := F) (m := m) c h •
          embeddedDirection (F := F) sample.1.2.1 +
        plowDimSection6FixedCoreSameFiberShift₂
            (K := K) (F := F) (m := m) c h •
          embeddedDirection (F := F) sample.1.2.2 := by
  dsimp [plowDimSection6FixedCoreSameFiberShift₁,
    plowDimSection6FixedCoreSameFiberShift₂]
  exact Classical.choose_spec (Classical.choose_spec h.2.2)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
If a same-fiber proof is supplied with a concrete recovered-base shift in an
independent chart, the chosen shift coordinates must equal the concrete ones.
-/
theorem plowDimSection6FixedCoreSameFiberShift_eq_of_base_eq
    (c : PlanePointFixedCore F)
    {sample target :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c}
    (h :
      plowDimSection6FixedCoreNondegenerateSameFiber
        (K := K) (F := F) (m := m) c sample target)
    {a b : F}
    (hbase :
      plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c target.1 =
        plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c sample.1 +
          a • embeddedDirection (F := F) sample.1.2.1 +
          b • embeddedDirection (F := F) sample.1.2.2) :
    plowDimSection6FixedCoreSameFiberShift₁
        (K := K) (F := F) (m := m) c h = a ∧
      plowDimSection6FixedCoreSameFiberShift₂
        (K := K) (F := F) (m := m) c h = b := by
  have hind :=
    plowDimSection6FixedCoreRecoveredView_independent
      (K := K) (F := F) (m := m) c sample
  have hchosen :=
    plowDimSection6FixedCoreSameFiber_base_eq
      (K := K) (F := F) (m := m) c h
  exact
    spacePointIndependent_direction_shift_unique
      (K := K) (F := F)
      (z := plowDimSection6FixedCoreRecoveredBase
        (K := K) (F := F) (m := m) c sample.1)
      (y₁ := sample.1.2.1) (y₂ := sample.1.2.2) hind
      (hchosen.symm.trans hbase)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Stable chart chosen for a nondegenerate fixed-core fiber. -/
def plowDimSection6FixedCoreNondegenerateFiberChart
    (c : PlanePointFixedCore F)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c) :
    ManifoldLDTView K F m :=
  plowDimSection6FixedCoreRecoveredView
    (K := K) (F := F) (m := m) c
    (plowDimSection6FixedCoreNondegenerateFiberRep
      (K := K) (F := F) (m := m) c fiber).1

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Bivariate coordinate of a nondegenerate sample relative to the chosen
representative of its quotient fiber.
-/
def plowDimSection6FixedCoreNondegenerateFiberCoord
    (c : PlanePointFixedCore F)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) : Fin 2 → F :=
  let h :=
    plowDimSection6FixedCoreNondegenerateFiberRep_sameFiber
      (K := K) (F := F) (m := m) c sample
  fun i =>
    if i = 0 then
      c.2.1 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₁
          (K := K) (F := F) (m := m) c h
    else
      c.2.2 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₂
          (K := K) (F := F) (m := m) c h

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimSection6FixedCoreNondegenerateFiberCoord_zero
    (c : PlanePointFixedCore F)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    plowDimSection6FixedCoreNondegenerateFiberCoord
        (K := K) (F := F) (m := m) c sample 0 =
      c.2.1 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₁
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreNondegenerateFiberRep_sameFiber
            (K := K) (F := F) (m := m) c sample) := by
  simp [plowDimSection6FixedCoreNondegenerateFiberCoord]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimSection6FixedCoreNondegenerateFiberCoord_one
    (c : PlanePointFixedCore F)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    plowDimSection6FixedCoreNondegenerateFiberCoord
        (K := K) (F := F) (m := m) c sample 1 =
      c.2.2 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₂
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreNondegenerateFiberRep_sameFiber
            (K := K) (F := F) (m := m) c sample) := by
  simp [plowDimSection6FixedCoreNondegenerateFiberCoord]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The quotient representative together with the bivariate fiber coordinate
reconstructs the original nondegenerate fixed-core sample.
-/
theorem plowDimSection6FixedCoreNondegenerateFiber_sample_eq
    (c : PlanePointFixedCore F)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    sample.1 =
      plowDimSection6FixedCorePlaneSample
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberChart
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample)).1
        (plowDimSection6FixedCoreNondegenerateFiberChart
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample)).2.1
        (plowDimSection6FixedCoreNondegenerateFiberChart
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample)).2.2
        (plowDimSection6FixedCoreNondegenerateFiberCoord
          (K := K) (F := F) (m := m) c sample) := by
  classical
  let fiber :=
    plowDimSection6FixedCoreNondegenerateFiberMk
      (K := K) (F := F) (m := m) c sample
  let rep :=
    plowDimSection6FixedCoreNondegenerateFiberRep
      (K := K) (F := F) (m := m) c fiber
  let hsame :=
    plowDimSection6FixedCoreNondegenerateFiberRep_sameFiber
      (K := K) (F := F) (m := m) c sample
  have hy₁ : rep.1.2.1 = sample.1.2.1 := hsame.1
  have hy₂ : rep.1.2.2 = sample.1.2.2 := hsame.2.1
  have hbase :=
    plowDimSection6FixedCoreSameFiber_base_eq
      (K := K) (F := F) (m := m) c hsame
  apply Prod.ext
  · rw [← spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) (m := m) sample.1.1 c sample.1.2.1 sample.1.2.2]
    ext i
    have hbase_i := congrFun hbase i
    simp [plowDimSection6FixedCoreRecoveredBase, Pi.add_apply,
      Pi.smul_apply] at hbase_i
    simp [fiber, rep,
      plowDimSection6FixedCoreNondegenerateFiberChart,
      plowDimSection6FixedCoreRecoveredView,
      plowDimSection6FixedCoreRecoveredBase,
      plowDimSection6FixedCorePlaneSample,
      plowDimSection6FixedCorePlanePoint,
      plowDimSection6FixedCoreNondegenerateFiberCoord,
      plowDimSection6FixedCorePlaneOffset,
      spacePointLinearCombination, spacePointCoordinatePlaneParam,
      spacePointPlaneDirOne, spacePointPlaneDirTwo,
      planePointCoreParam, Pi.add_apply, Pi.smul_apply,
      hbase_i, hy₁, hy₂]
    ring
  · simp [fiber, rep, plowDimSection6FixedCoreNondegenerateFiberChart,
      plowDimSection6FixedCoreRecoveredView,
      plowDimSection6FixedCorePlaneSample, hy₁, hy₂]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Sample represented by a quotient fiber and a bivariate coordinate. -/
def plowDimSection6FixedCoreNondegenerateFiberSample
    (c : PlanePointFixedCore F)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    PlowDimSection6FixedCoreNondegenerateSample
      (K := K) (F := F) (m := m) c :=
  let chart :=
    plowDimSection6FixedCoreNondegenerateFiberChart
      (K := K) (F := F) (m := m) c fiber
  ⟨plowDimSection6FixedCorePlaneSample
      (K := K) (F := F) (m := m) c chart.1 chart.2.1 chart.2.2 u,
    by
      have hind :=
        plowDimSection6FixedCoreRecoveredView_independent
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreNondegenerateFiberRep
            (K := K) (F := F) (m := m) c fiber)
      simpa [chart, plowDimSection6FixedCoreNondegenerateFiberChart] using
        plowDimSection6FixedCorePlaneSample_nonDegenerate
          (K := K) (F := F) (m := m) c hind u⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The sample built from a fiber and coordinate is in the same quotient class as
the chosen representative of that fiber.
-/
theorem plowDimSection6FixedCoreNondegenerateFiberSample_sameFiber_rep
    (c : PlanePointFixedCore F)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c
      (plowDimSection6FixedCoreNondegenerateFiberRep
        (K := K) (F := F) (m := m) c fiber)
      (plowDimSection6FixedCoreNondegenerateFiberSample
        (K := K) (F := F) (m := m) c fiber u) := by
  let rep :=
    plowDimSection6FixedCoreNondegenerateFiberRep
      (K := K) (F := F) (m := m) c fiber
  refine ⟨rfl, rfl,
    (c.1 : F)⁻¹ * (u 0 - c.2.1),
    (c.1 : F)⁻¹ * (u 1 - c.2.2), ?_⟩
  simp [plowDimSection6FixedCoreNondegenerateFiberSample,
    plowDimSection6FixedCoreNondegenerateFiberChart,
    plowDimSection6FixedCoreRecoveredView,
    plowDimSection6FixedCoreRecoveredBase,
    plowDimSection6FixedCorePlaneSample]
  rw [planePointBasePointFromQuery_fixedCorePlanePoint]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem plowDimSection6FixedCoreNondegenerateFiberSample_mk
    (c : PlanePointFixedCore F)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberSample
          (K := K) (F := F) (m := m) c fiber u) =
      fiber := by
  calc
    plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberSample
          (K := K) (F := F) (m := m) c fiber u)
        =
      plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberRep
          (K := K) (F := F) (m := m) c fiber) := by
          exact (Quotient.sound
            (plowDimSection6FixedCoreNondegenerateFiberSample_sameFiber_rep
              (K := K) (F := F) (m := m) c fiber u)).symm
    _ = fiber :=
      plowDimSection6FixedCoreNondegenerateFiberRep_spec
        (K := K) (F := F) (m := m) c fiber

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Coordinate recovery is inverse to building a sample from a fiber and coordinate. -/
theorem plowDimSection6FixedCoreNondegenerateFiberCoord_fiberSample
    (c : PlanePointFixedCore F)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    plowDimSection6FixedCoreNondegenerateFiberCoord
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateFiberSample
          (K := K) (F := F) (m := m) c fiber u) =
      u := by
  classical
  let sample :=
    plowDimSection6FixedCoreNondegenerateFiberSample
      (K := K) (F := F) (m := m) c fiber u
  let rep :=
    plowDimSection6FixedCoreNondegenerateFiberRep
      (K := K) (F := F) (m := m) c fiber
  let hsame :=
    plowDimSection6FixedCoreNondegenerateFiberRep_sameFiber
      (K := K) (F := F) (m := m) c sample
  have hmk :
      plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample = fiber := by
    simpa [sample] using
      plowDimSection6FixedCoreNondegenerateFiberSample_mk
        (K := K) (F := F) (m := m) c fiber u
  let repMk :=
    plowDimSection6FixedCoreNondegenerateFiberRep
      (K := K) (F := F) (m := m) c
      (plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c sample)
  have hrepMk_eq : repMk = rep := by
    dsimp [repMk, rep]
    exact congrArg
      (plowDimSection6FixedCoreNondegenerateFiberRep
        (K := K) (F := F) (m := m) c) hmk
  have hbase_known :
      plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample.1 =
        plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c rep.1 +
          ((c.1 : F)⁻¹ * (u 0 - c.2.1)) •
            embeddedDirection (F := F) rep.1.2.1 +
          ((c.1 : F)⁻¹ * (u 1 - c.2.2)) •
            embeddedDirection (F := F) rep.1.2.2 := by
    simp [sample, rep, plowDimSection6FixedCoreNondegenerateFiberSample,
      plowDimSection6FixedCoreNondegenerateFiberChart,
      plowDimSection6FixedCoreRecoveredView,
      plowDimSection6FixedCoreRecoveredBase,
      plowDimSection6FixedCorePlaneSample]
    rw [planePointBasePointFromQuery_fixedCorePlanePoint]
  have hbase_known_hsame :
      plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample.1 =
        plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c repMk.1 +
          ((c.1 : F)⁻¹ * (u 0 - c.2.1)) •
            embeddedDirection (F := F) repMk.1.2.1 +
          ((c.1 : F)⁻¹ * (u 1 - c.2.2)) •
            embeddedDirection (F := F) repMk.1.2.2 := by
    simpa [repMk, hrepMk_eq] using hbase_known
  have hshift :=
    plowDimSection6FixedCoreSameFiberShift_eq_of_base_eq
      (K := K) (F := F) (m := m) c hsame hbase_known_hsame
  funext i
  fin_cases i
  · dsimp [sample, plowDimSection6FixedCoreNondegenerateFiberCoord]
    change c.2.1 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₁
          (K := K) (F := F) (m := m) c hsame = u 0
    rw [hshift.1]
    field_simp [c.1.ne_zero]
    ring
  · dsimp [sample, plowDimSection6FixedCoreNondegenerateFiberCoord]
    change c.2.2 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₂
          (K := K) (F := F) (m := m) c hsame = u 1
    rw [hshift.2]
    field_simp [c.1.ne_zero]
    ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Finite sampler factorization for nondegenerate fixed-core samples:
a nondegenerate sample is exactly a quotient fiber plus a uniform bivariate
coordinate on that fiber.
-/
def plowDimSection6FixedCoreNondegenerateSampleEquivFiberCoord
    (c : PlanePointFixedCore F) :
    PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c ≃
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c × (Fin 2 → F) where
  toFun sample :=
    (plowDimSection6FixedCoreNondegenerateFiberMk
      (K := K) (F := F) (m := m) c sample,
      plowDimSection6FixedCoreNondegenerateFiberCoord
        (K := K) (F := F) (m := m) c sample)
  invFun sample :=
    plowDimSection6FixedCoreNondegenerateFiberSample
      (K := K) (F := F) (m := m) c sample.1 sample.2
  left_inv := by
    intro sample
    apply Subtype.ext
    exact
      (plowDimSection6FixedCoreNondegenerateFiber_sample_eq
        (K := K) (F := F) (m := m) c sample).symm
  right_inv := by
    intro sample
    apply Prod.ext
    · exact plowDimSection6FixedCoreNondegenerateFiberSample_mk
        (K := K) (F := F) (m := m) c sample.1 sample.2
    · exact plowDimSection6FixedCoreNondegenerateFiberCoord_fiberSample
        (K := K) (F := F) (m := m) c sample.1 sample.2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
A choice of one nondegenerate representative for every quotient fiber.

The final Section 6 construction uses a bad-aware section: on a fiber that
contains a candidate leak, the representative is chosen to be one such leaking
sample.  The equivalence and coordinate lemmas below work for any section with
the same quotient class.
-/
structure PlowDimSection6FixedCoreNondegenerateFiberSection
    (c : PlanePointFixedCore F) where
  rep :
    PlowDimSection6FixedCoreNondegenerateFiber
      (K := K) (F := F) (m := m) c →
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c
  rep_mk :
    ∀ fiber,
      plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c (rep fiber) =
        fiber

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The canonical quotient representative gives a section. -/
def plowDimSection6FixedCoreNondegenerateCanonicalSection
    (c : PlanePointFixedCore F) :
    PlowDimSection6FixedCoreNondegenerateFiberSection
      (K := K) (F := F) (m := m) c where
  rep := plowDimSection6FixedCoreNondegenerateFiberRep
    (K := K) (F := F) (m := m) c
  rep_mk := plowDimSection6FixedCoreNondegenerateFiberRep_spec
    (K := K) (F := F) (m := m) c

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- A section representative is in the same quotient fiber as the sample. -/
theorem PlowDimSection6FixedCoreNondegenerateFiberSection.rep_sameFiber
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c
      (sect.rep
        (plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample))
      sample := by
  change
    (plowDimSection6FixedCoreNondegenerateFiberSetoid
      (K := K) (F := F) (m := m) c).r
      (sect.rep
        (plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample)) sample
  exact
    Quotient.exact
      (sect.rep_mk
        (plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Stable chart attached to a quotient fiber through a chosen section. -/
def plowDimSection6FixedCoreNondegenerateSectionChart
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c) :
    ManifoldLDTView K F m :=
  plowDimSection6FixedCoreRecoveredView
    (K := K) (F := F) (m := m) c (sect.rep fiber).1

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Bivariate coordinate of a nondegenerate sample relative to the representative
chosen by an arbitrary section.
-/
def plowDimSection6FixedCoreNondegenerateSectionCoord
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) : Fin 2 → F :=
  let h := sect.rep_sameFiber (K := K) (F := F) (m := m) c sample
  fun i =>
    if i = 0 then
      c.2.1 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₁
          (K := K) (F := F) (m := m) c h
    else
      c.2.2 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₂
          (K := K) (F := F) (m := m) c h

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The section representative together with the section coordinate reconstructs
the original nondegenerate fixed-core sample.
-/
theorem plowDimSection6FixedCoreNondegenerateSection_sample_eq
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    sample.1 =
      plowDimSection6FixedCorePlaneSample
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateSectionChart
          (K := K) (F := F) (m := m) c sect
          (plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample)).1
        (plowDimSection6FixedCoreNondegenerateSectionChart
          (K := K) (F := F) (m := m) c sect
          (plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample)).2.1
        (plowDimSection6FixedCoreNondegenerateSectionChart
          (K := K) (F := F) (m := m) c sect
          (plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample)).2.2
        (plowDimSection6FixedCoreNondegenerateSectionCoord
          (K := K) (F := F) (m := m) c sect sample) := by
  classical
  let fiber :=
    plowDimSection6FixedCoreNondegenerateFiberMk
      (K := K) (F := F) (m := m) c sample
  let rep := sect.rep fiber
  let hsame := sect.rep_sameFiber (K := K) (F := F) (m := m) c sample
  have hy₁ : rep.1.2.1 = sample.1.2.1 := hsame.1
  have hy₂ : rep.1.2.2 = sample.1.2.2 := hsame.2.1
  have hbase :=
    plowDimSection6FixedCoreSameFiber_base_eq
      (K := K) (F := F) (m := m) c hsame
  apply Prod.ext
  · rw [← spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) (m := m) sample.1.1 c sample.1.2.1 sample.1.2.2]
    ext i
    have hbase_i := congrFun hbase i
    simp [plowDimSection6FixedCoreRecoveredBase, Pi.add_apply,
      Pi.smul_apply] at hbase_i
    simp [fiber, rep, plowDimSection6FixedCoreNondegenerateSectionChart,
      plowDimSection6FixedCoreRecoveredView,
      plowDimSection6FixedCoreRecoveredBase,
      plowDimSection6FixedCorePlaneSample,
      plowDimSection6FixedCorePlanePoint,
      plowDimSection6FixedCoreNondegenerateSectionCoord,
      plowDimSection6FixedCorePlaneOffset,
      spacePointLinearCombination, spacePointCoordinatePlaneParam,
      spacePointPlaneDirOne, spacePointPlaneDirTwo,
      planePointCoreParam, Pi.add_apply, Pi.smul_apply,
      hbase_i, hy₁, hy₂]
    ring
  · simp [fiber, rep, plowDimSection6FixedCoreNondegenerateSectionChart,
      plowDimSection6FixedCoreRecoveredView,
      plowDimSection6FixedCorePlaneSample, hy₁, hy₂]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Sample represented by a section fiber and a bivariate coordinate. -/
def plowDimSection6FixedCoreNondegenerateSectionSample
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    PlowDimSection6FixedCoreNondegenerateSample
      (K := K) (F := F) (m := m) c :=
  let chart :=
    plowDimSection6FixedCoreNondegenerateSectionChart
      (K := K) (F := F) (m := m) c sect fiber
  ⟨plowDimSection6FixedCorePlaneSample
      (K := K) (F := F) (m := m) c chart.1 chart.2.1 chart.2.2 u,
    by
      have hind :=
        plowDimSection6FixedCoreRecoveredView_independent
          (K := K) (F := F) (m := m) c (sect.rep fiber)
      simpa [chart, plowDimSection6FixedCoreNondegenerateSectionChart] using
        plowDimSection6FixedCorePlaneSample_nonDegenerate
          (K := K) (F := F) (m := m) c hind u⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The sample built from a section fiber and coordinate is in the same quotient
class as the section representative of that fiber.
-/
theorem plowDimSection6FixedCoreNondegenerateSectionSample_sameFiber_rep
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    plowDimSection6FixedCoreNondegenerateSameFiber
      (K := K) (F := F) (m := m) c
      (sect.rep fiber)
      (plowDimSection6FixedCoreNondegenerateSectionSample
        (K := K) (F := F) (m := m) c sect fiber u) := by
  let rep := sect.rep fiber
  refine ⟨rfl, rfl,
    (c.1 : F)⁻¹ * (u 0 - c.2.1),
    (c.1 : F)⁻¹ * (u 1 - c.2.2), ?_⟩
  simp [plowDimSection6FixedCoreNondegenerateSectionSample,
    plowDimSection6FixedCoreNondegenerateSectionChart,
    plowDimSection6FixedCoreRecoveredView,
    plowDimSection6FixedCoreRecoveredBase,
    plowDimSection6FixedCorePlaneSample]
  rw [planePointBasePointFromQuery_fixedCorePlanePoint]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem plowDimSection6FixedCoreNondegenerateSectionSample_mk
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateSectionSample
          (K := K) (F := F) (m := m) c sect fiber u) =
      fiber := by
  calc
    plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreNondegenerateSectionSample
          (K := K) (F := F) (m := m) c sect fiber u)
        =
      plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c (sect.rep fiber) := by
          exact (Quotient.sound
            (plowDimSection6FixedCoreNondegenerateSectionSample_sameFiber_rep
              (K := K) (F := F) (m := m) c sect fiber u)).symm
    _ = fiber := sect.rep_mk fiber

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Section-coordinate recovery is inverse to building a section sample. -/
theorem plowDimSection6FixedCoreNondegenerateSectionCoord_sectionSample
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (u : Fin 2 → F) :
    plowDimSection6FixedCoreNondegenerateSectionCoord
        (K := K) (F := F) (m := m) c sect
        (plowDimSection6FixedCoreNondegenerateSectionSample
          (K := K) (F := F) (m := m) c sect fiber u) =
      u := by
  classical
  let sample :=
    plowDimSection6FixedCoreNondegenerateSectionSample
      (K := K) (F := F) (m := m) c sect fiber u
  let rep := sect.rep fiber
  let hsame := sect.rep_sameFiber (K := K) (F := F) (m := m) c sample
  have hmk :
      plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample = fiber := by
    simpa [sample] using
      plowDimSection6FixedCoreNondegenerateSectionSample_mk
        (K := K) (F := F) (m := m) c sect fiber u
  let repMk :=
    sect.rep
      (plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c sample)
  have hrepMk_eq : repMk = rep := by
    dsimp [repMk, rep]
    exact congrArg sect.rep hmk
  have hbase_known :
      plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample.1 =
        plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c rep.1 +
          ((c.1 : F)⁻¹ * (u 0 - c.2.1)) •
            embeddedDirection (F := F) rep.1.2.1 +
          ((c.1 : F)⁻¹ * (u 1 - c.2.2)) •
            embeddedDirection (F := F) rep.1.2.2 := by
    simp [sample, rep, plowDimSection6FixedCoreNondegenerateSectionSample,
      plowDimSection6FixedCoreNondegenerateSectionChart,
      plowDimSection6FixedCoreRecoveredView,
      plowDimSection6FixedCoreRecoveredBase,
      plowDimSection6FixedCorePlaneSample]
    rw [planePointBasePointFromQuery_fixedCorePlanePoint]
  have hbase_known_hsame :
      plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample.1 =
        plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c repMk.1 +
          ((c.1 : F)⁻¹ * (u 0 - c.2.1)) •
            embeddedDirection (F := F) repMk.1.2.1 +
          ((c.1 : F)⁻¹ * (u 1 - c.2.2)) •
            embeddedDirection (F := F) repMk.1.2.2 := by
    simpa [repMk, hrepMk_eq] using hbase_known
  have hshift :=
    plowDimSection6FixedCoreSameFiberShift_eq_of_base_eq
      (K := K) (F := F) (m := m) c hsame hbase_known_hsame
  funext i
  fin_cases i
  · dsimp [sample, plowDimSection6FixedCoreNondegenerateSectionCoord]
    change c.2.1 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₁
          (K := K) (F := F) (m := m) c hsame = u 0
    rw [hshift.1]
    field_simp [c.1.ne_zero]
    ring
  · dsimp [sample, plowDimSection6FixedCoreNondegenerateSectionCoord]
    change c.2.2 + (c.1 : F) *
        plowDimSection6FixedCoreSameFiberShift₂
          (K := K) (F := F) (m := m) c hsame = u 1
    rw [hshift.2]
    field_simp [c.1.ne_zero]
    ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Finite sampler factorization for any chosen quotient section.
-/
def plowDimSection6FixedCoreNondegenerateSectionEquivFiberCoord
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c) :
    PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c ≃
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c × (Fin 2 → F) where
  toFun sample :=
    (plowDimSection6FixedCoreNondegenerateFiberMk
      (K := K) (F := F) (m := m) c sample,
      plowDimSection6FixedCoreNondegenerateSectionCoord
        (K := K) (F := F) (m := m) c sect sample)
  invFun sample :=
    plowDimSection6FixedCoreNondegenerateSectionSample
      (K := K) (F := F) (m := m) c sect sample.1 sample.2
  left_inv := by
    intro sample
    apply Subtype.ext
    exact
      (plowDimSection6FixedCoreNondegenerateSection_sample_eq
        (K := K) (F := F) (m := m) c sect sample).symm
  right_inv := by
    intro sample
    apply Prod.ext
    · exact plowDimSection6FixedCoreNondegenerateSectionSample_mk
        (K := K) (F := F) (m := m) c sect sample.1 sample.2
    · exact plowDimSection6FixedCoreNondegenerateSectionCoord_sectionSample
        (K := K) (F := F) (m := m) c sect sample.1 sample.2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Transport a deterministic SpacePoint oracle value across an equality of the
sampled subspace, keeping the ambient point fixed.
-/
theorem DeterministicSpacePointOracle.value_eq_of_subspace_eq
    (A : DeterministicSpacePointOracle K F m d0)
    {S T : SpacePointSubspace K F m} (hST : S = T)
    {x : ManifoldAmbient F m} (hxS : x ∈ S.1) (hxT : x ∈ T.1) :
    A.value S ⟨x, hxS⟩ = A.value T ⟨x, hxT⟩ := by
  subst hST
  congr 1

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Equal SpacePoint spans give equal `SpacePointSubspace` subtype values. -/
theorem spacePointSubspaceOfView_eq_of_span_eq
    {view chart : ManifoldLDTView K F m}
    (hspan :
      spacePointSpanOfView (K := K) (F := F) (m := m) view =
        spacePointSpanOfView (K := K) (F := F) (m := m) chart) :
    spacePointSubspaceOfView (K := K) (F := F) (m := m) view =
      spacePointSubspaceOfView (K := K) (F := F) (m := m) chart := by
  exact Subtype.ext hspan

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The recovered chart of a sample and the section chart of its quotient fiber
index the same SpacePoint subspace.
-/
theorem plowDimSection6FixedCoreNondegenerateSection_recoveredSubspace_eq_chart
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c) :
    spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c sample.1) =
      spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreNondegenerateSectionChart
          (K := K) (F := F) (m := m) c sect
          (plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample)) := by
  apply spacePointSubspaceOfView_eq_of_span_eq
    (K := K) (F := F) (m := m)
  have hsample :=
    plowDimSection6FixedCoreNondegenerateSection_sample_eq
      (K := K) (F := F) (m := m) c sect sample
  rw [hsample]
  exact spacePointSpanOfVectors_planePointBasePointFromQuery_fixedCorePlanePoint_eq
    (K := K) (F := F) (m := m) c
    (plowDimSection6FixedCoreNondegenerateSectionChart
      (K := K) (F := F) (m := m) c sect
      (plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c sample)).1
    (plowDimSection6FixedCoreNondegenerateSectionChart
      (K := K) (F := F) (m := m) c sect
      (plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c sample)).2.1
    (plowDimSection6FixedCoreNondegenerateSectionChart
      (K := K) (F := F) (m := m) c sect
      (plowDimSection6FixedCoreNondegenerateFiberMk
        (K := K) (F := F) (m := m) c sample)).2.2
    (plowDimSection6FixedCoreNondegenerateSectionCoord
      (K := K) (F := F) (m := m) c sect sample)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise form of the fixed-core SpacePoint local restriction: evaluating the
unpatched fixed-core plane oracle at a bivariate offset is the subspace oracle
value at the corresponding point in the recovered fixed-core chart.
-/
theorem deterministicPlanePointOracleOfSpacePointAtCore_eval
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F) :
    MvPolynomial.eval u
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c sample) =
      A.value
        (spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c sample))
        ⟨spacePointLinearCombination (K := K) (F := F)
            (plowDimSection6FixedCoreRecoveredBase
              (K := K) (F := F) (m := m) c sample)
            sample.2.1 sample.2.2
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u),
          spacePointLinearCombination_mem_span (K := K) (F := F)
            (plowDimSection6FixedCoreRecoveredBase
              (K := K) (F := F) (m := m) c sample)
            sample.2.1 sample.2.2
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)⟩ := by
  rw [deterministicPlanePointOracleOfSpacePointAtCore,
    DeterministicSpacePointOracle.eval_coordinatePlanePullback]
  simp [plowDimSection6FixedCoreRecoveredView,
    plowDimSection6FixedCoreRecoveredBase]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise evaluation of a represented plane restriction of a global
polynomial.
-/
theorem eval_plowDimPlanePointGlobalRestriction
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F) :
    MvPolynomial.eval u
        (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) =
      MvPolynomial.eval
        (spacePointLinearCombination (K := K) (F := F)
          sample.1 sample.2.1 sample.2.2
          (spacePointCoordinatePlaneParam (F := F)
            (spacePointBaseCoord F)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)) P := by
  rw [plowDimPlanePointGlobalRestriction, eval_spacePointCoordinatePlanePullback,
    eval_manifoldRestrictionPolynomial]
  rfl

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The stable fixed-core coordinate `(c.2.1, c.2.2)` shifted by the plane variable `v`. -/
def plowDimSection6FixedCoreShiftCoord
    (c : PlanePointFixedCore F) (v : Fin 2 → F) : Fin 2 → F :=
  fun i => if i = 0 then c.2.1 + v 0 else c.2.2 + v 1

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimSection6FixedCoreShiftCoord_zero
    (c : PlanePointFixedCore F) (v : Fin 2 → F) :
    plowDimSection6FixedCoreShiftCoord (F := F) c v 0 = c.2.1 + v 0 := by
  simp [plowDimSection6FixedCoreShiftCoord]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem plowDimSection6FixedCoreShiftCoord_one
    (c : PlanePointFixedCore F) (v : Fin 2 → F) :
    plowDimSection6FixedCoreShiftCoord (F := F) c v 1 = c.2.2 + v 1 := by
  simp [plowDimSection6FixedCoreShiftCoord]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The shifted stable fixed-core point is the point obtained by evaluating the
unpatched fixed-core plane oracle at the plane variable.
-/
theorem plowDimSection6FixedCorePlanePoint_shift_eq_corePlanePoint
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (v : Fin 2 → F) :
    plowDimSection6FixedCorePlanePoint
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample)
        sample.2.1 sample.2.2
        (plowDimSection6FixedCoreShiftCoord (F := F) c v) =
      spacePointLinearCombination (K := K) (F := F)
        (plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample)
        sample.2.1 sample.2.2
        (spacePointCoordinatePlaneParam (F := F)
          (planePointCoreParam (F := F) c)
          (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) v) := by
  ext i
  simp [plowDimSection6FixedCorePlanePoint, spacePointLinearCombination,
    spacePointCoordinatePlaneParam, plowDimSection6FixedCorePlaneOffset,
    planePointCoreParam, spacePointPlaneDirOne, spacePointPlaneDirTwo,
    Pi.add_apply, Pi.smul_apply]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The same shifted stable point is the represented-plane point based at the
queried sample point.
-/
theorem plowDimSection6FixedCorePlanePoint_shift_eq_samplePlanePoint
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (v : Fin 2 → F) :
    plowDimSection6FixedCorePlanePoint
        (K := K) (F := F) (m := m) c
        (plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c sample)
        sample.2.1 sample.2.2
        (plowDimSection6FixedCoreShiftCoord (F := F) c v) =
      spacePointLinearCombination (K := K) (F := F)
        sample.1 sample.2.1 sample.2.2
        (spacePointCoordinatePlaneParam (F := F)
          (spacePointBaseCoord F)
          (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) v) := by
  rw [plowDimSection6FixedCorePlanePoint_shift_eq_corePlanePoint]
  rw [← spacePointLinearCombination_planePointBasePointFromQuery
    (K := K) (F := F) (m := m) sample.1 c sample.2.1 sample.2.2]
  ext i
  simp [plowDimSection6FixedCoreRecoveredBase, spacePointLinearCombination,
    spacePointCoordinatePlaneParam, spacePointBaseCoord, planePointCoreParam,
    spacePointPlaneDirOne, spacePointPlaneDirTwo, Pi.add_apply, Pi.smul_apply]
  ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
On an accepting nondegenerate fixed-core sample, the stable local polynomial
of any section representative evaluates at the sample's section coordinate to
the point word value.
-/
theorem plowDimSection6FixedCoreNondegenerateSection_local_eval_eq_of_accept
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sect :
      PlowDimSection6FixedCoreNondegenerateFiberSection
        (K := K) (F := F) (m := m) c)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c)
    (hAccept :
      plowDimSection6FixedCoreAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample.1) :
    MvPolynomial.eval
        (plowDimSection6FixedCoreNondegenerateSectionCoord
          (K := K) (F := F) (m := m) c sect sample)
        (plowDimSection6FixedCoreStableLocalPlanePolynomial
          (K := K) (F := F) (m := m) (d0 := d0) A c
          (plowDimSection6FixedCoreNondegenerateSectionChart
            (K := K) (F := F) (m := m) c sect
            (plowDimSection6FixedCoreNondegenerateFiberMk
              (K := K) (F := F) (m := m) c sample))) =
      B sample.1.1 := by
  classical
  let fiber :=
    plowDimSection6FixedCoreNondegenerateFiberMk
      (K := K) (F := F) (m := m) c sample
  let chart :=
    plowDimSection6FixedCoreNondegenerateSectionChart
      (K := K) (F := F) (m := m) c sect fiber
  let u :=
    plowDimSection6FixedCoreNondegenerateSectionCoord
      (K := K) (F := F) (m := m) c sect sample
  have hsample :=
    plowDimSection6FixedCoreNondegenerateSection_sample_eq
      (K := K) (F := F) (m := m) c sect sample
  have hpoint :
      plowDimSection6FixedCorePlanePoint
          (K := K) (F := F) (m := m) c chart.1 chart.2.1 chart.2.2 u =
        sample.1.1 := by
    exact (congrArg Prod.fst hsample).symm
  have hsub :
      spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c sample.1) =
        spacePointSubspaceOfView (K := K) (F := F) (m := m) chart := by
    simpa [fiber, chart] using
      plowDimSection6FixedCoreNondegenerateSection_recoveredSubspace_eq_chart
        (K := K) (F := F) (m := m) c sect sample
  let stablePoint :=
    plowDimSection6FixedCorePlanePoint
      (K := K) (F := F) (m := m) c chart.1 chart.2.1 chart.2.2 u
  have hxChart :
      stablePoint ∈ (spacePointSubspaceOfView
        (K := K) (F := F) (m := m) chart).1 := by
    dsimp [stablePoint, plowDimSection6FixedCorePlanePoint]
    exact spacePointLinearCombination_mem_span
      (K := K) (F := F) chart.1 chart.2.1 chart.2.2
      (spacePointCoordinatePlaneParam (F := F)
        (plowDimSection6FixedCorePlaneOffset (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)
  have hxRecoveredStable :
      stablePoint ∈ (spacePointSubspaceOfView
        (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c sample.1)).1 := by
    rw [hsub]
    exact hxChart
  have hxRecoveredSample :
      sample.1.1 ∈ (spacePointSubspaceOfView
        (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c sample.1)).1 := by
    rw [← spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) (m := m) sample.1.1 c sample.1.2.1 sample.1.2.2]
    exact spacePointLinearCombination_mem_span
      (K := K) (F := F)
      (plowDimSection6FixedCoreRecoveredBase
        (K := K) (F := F) (m := m) c sample.1)
      sample.1.2.1 sample.1.2.2 (planePointCoreParam (F := F) c)
  have hstableEval :
      MvPolynomial.eval u
          (plowDimSection6FixedCoreStableLocalPlanePolynomial
            (K := K) (F := F) (m := m) (d0 := d0) A c chart) =
        A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m) chart)
          ⟨stablePoint, hxChart⟩ := by
    simpa [stablePoint] using
      eval_plowDimSection6FixedCoreStableLocalPlanePolynomial
        (K := K) (F := F) (m := m) (d0 := d0) A c chart u
  have htoRecovered :
      A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m) chart)
          ⟨stablePoint, hxChart⟩ =
        A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c sample.1))
          ⟨stablePoint, hxRecoveredStable⟩ :=
    DeterministicSpacePointOracle.value_eq_of_subspace_eq
      (K := K) (F := F) (m := m) (d0 := d0) A hsub.symm hxChart hxRecoveredStable
  have hpointValue :
      A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c sample.1))
          ⟨stablePoint, hxRecoveredStable⟩ =
        A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c sample.1))
          ⟨sample.1.1, hxRecoveredSample⟩ := by
    congr 1
    exact Subtype.ext hpoint
  have hpatched :=
    plowDimSection6FixedCoreAccept_eval_base
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample.1 hAccept
  have hnondep :
      ¬ spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F)
          sample.1.1 c sample.1.2.1 sample.1.2.2)
        sample.1.2.1 sample.1.2.2 := by
    simpa [plowDimSection6FixedCoreSampleNondegenerate] using sample.2
  have hunpatched_eval :
      MvPolynomial.eval (plowDimPlanePointParam F)
          (deterministicPlanePointOracleOfSpacePointAtCore
            (K := K) (F := F) (m := m) (d0 := d0) A c sample.1) =
        B sample.1.1 := by
    simpa [deterministicPlanePointOracleOfSpacePointAtCorePatched, hnondep] using hpatched
  have hunpatched_sem :=
    deterministicPlanePointOracleOfSpacePointAtCore_eval
      (K := K) (F := F) (m := m) (d0 := d0) A c sample.1
      (plowDimPlanePointParam F)
  have hbaseValue :
      A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c sample.1))
          ⟨sample.1.1, hxRecoveredSample⟩ =
        B sample.1.1 := by
    rw [← hunpatched_eval, hunpatched_sem]
    congr 1
    apply Subtype.ext
    rw [show
        spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
            (plowDimPlanePointParam F) =
          planePointCoreParam (F := F) c by
        funext i
        fin_cases i <;>
          simp [spacePointCoordinatePlaneParam, plowDimPlanePointParam,
            spacePointPlaneDirOne, spacePointPlaneDirTwo, planePointCoreParam]]
    exact (spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) (m := m) sample.1.1 c sample.1.2.1 sample.1.2.2).symm
  calc
    MvPolynomial.eval
        (plowDimSection6FixedCoreNondegenerateSectionCoord
          (K := K) (F := F) (m := m) c sect sample)
        (plowDimSection6FixedCoreStableLocalPlanePolynomial
          (K := K) (F := F) (m := m) (d0 := d0) A c
          (plowDimSection6FixedCoreNondegenerateSectionChart
            (K := K) (F := F) (m := m) c sect
            (plowDimSection6FixedCoreNondegenerateFiberMk
              (K := K) (F := F) (m := m) c sample)))
        =
      A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m) chart)
          ⟨stablePoint, hxChart⟩ := by
        simpa [fiber, chart, u] using hstableEval
    _ =
      A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c sample.1))
          ⟨stablePoint, hxRecoveredStable⟩ := htoRecovered
    _ =
      A.value
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c sample.1))
          ⟨sample.1.1, hxRecoveredSample⟩ := hpointValue
    _ = B sample.1.1 := hbaseValue

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
There is a nondegenerate fixed-core sample as soon as the ambient dimension
contains three standard coordinate axes.
-/
theorem plowDimSection6FixedCoreNondegenerateSample_nonempty_of_three_le
    (hm : 3 ≤ m) (c : PlanePointFixedCore F) :
    Nonempty (PlowDimSection6FixedCoreNondegenerateSample
      (K := K) (F := F) (m := m) c) := by
  classical
  let idx : Fin 3 → Fin m := Fin.castLE hm
  let y : Fin 3 → ManifoldDirection K m := fun i => Pi.single (idx i) (1 : K)
  let z : ManifoldAmbient F m := embeddedDirection (F := F) (y 0)
  let y₁ : ManifoldDirection K m := y 1
  let y₂ : ManifoldDirection K m := y 2
  have hind : spacePointIndependent (K := K) (F := F) z y₁ y₂ := by
    have hlin :
        LinearIndependent F
          (fun i : Fin 3 =>
            embeddedSubfieldVector (K := K) (F := F) (y i)) :=
      (linearIndependent_embeddedSubfieldVector_single_one (K := K) (F := F) m).comp
        idx (Fin.castLE_injective hm)
    change LinearIndependent F
      (spacePointGenerator (K := K) (F := F) z y₁ y₂)
    convert hlin using 1
    ext i j
    fin_cases i <;>
      simp [idx, y, z, y₁, y₂, spacePointGenerator,
        embeddedDirection, embeddedSubfieldVector]
  exact
    ⟨⟨plowDimSection6FixedCorePlaneSample
          (K := K) (F := F) (m := m) c z y₁ y₂ 0,
        plowDimSection6FixedCorePlaneSample_nonDegenerate
          (K := K) (F := F) (m := m) c hind 0⟩⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Bad-aware section for the nondegenerate quotient.  If a quotient fiber
contains a fixed-candidate leak, the representative is chosen to be a leaking
sample in that fiber; otherwise it falls back to the canonical representative.
-/
def plowDimSection6FixedCoreNondegenerateBadAwareSection
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) :
    PlowDimSection6FixedCoreNondegenerateFiberSection
      (K := K) (F := F) (m := m) c where
  rep fiber := by
    classical
    by_cases hbad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (plowDimSection6FixedCoreNondegenerateFiberSample
            (K := K) (F := F) (m := m) c fiber u).1
    · exact
        plowDimSection6FixedCoreNondegenerateFiberSample
          (K := K) (F := F) (m := m) c fiber (Classical.choose hbad)
    · exact
        plowDimSection6FixedCoreNondegenerateFiberRep
          (K := K) (F := F) (m := m) c fiber
  rep_mk := by
    classical
    intro fiber
    by_cases hbad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (plowDimSection6FixedCoreNondegenerateFiberSample
            (K := K) (F := F) (m := m) c fiber u).1
    · simp [hbad,
        plowDimSection6FixedCoreNondegenerateFiberSample_mk]
    · simp [hbad,
        plowDimSection6FixedCoreNondegenerateFiberRep_spec]

omit [Fintype K] [Fintype Fˣ] in
/--
If the stable discrepancy vanishes on the recovered chart of a nondegenerate
sample, then the candidate explains the represented plane.

This is the polynomial-identity step of the nondegenerate Section 6
argument.  The proof:

* evaluates the zero stable discrepancy at every shifted coordinate
  `(c₁ + v₀, c₂ + v₁)`;
* uses the `DeterministicSpacePointOracle` evaluation lemmas to identify
  those values with the patched fixed-core local answer and the represented
  global restriction at `v`;
* concludes pointwise agreement of the two bivariate polynomials on all
  `F²`;
* uses the field-size hypothesis and `lowDegree_eq_of_agreement_eventProb_gt` to
  upgrade pointwise agreement to polynomial equality.
-/
theorem plowDimSection6FixedCoreExplains_of_recoveredStableDiscrepancy_eq_zero
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (sample :
      PlowDimSection6FixedCoreNondegenerateSample
        (K := K) (F := F) (m := m) c)
    (hzero :
      plowDimSection6FixedCoreStableCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) A c P
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c sample.1) = 0) :
    plowDimSection6FixedCoreExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A c P sample.1 := by
  classical
  let recView :=
    plowDimSection6FixedCoreRecoveredView
      (K := K) (F := F) (m := m) c sample.1
  let Q :=
    deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample.1
  let Q0 :=
    deterministicPlanePointOracleOfSpacePointAtCore
      (K := K) (F := F) (m := m) (d0 := d0) A c sample.1
  let R :=
    plowDimPlanePointGlobalRestriction
      (K := K) (F := F) (m := m) P sample.1
  have hnondep :
      ¬ spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F)
          sample.1.1 c sample.1.2.1 sample.1.2.2)
        sample.1.2.1 sample.1.2.2 := by
    simpa [plowDimSection6FixedCoreSampleNondegenerate] using sample.2
  have hQ_eq : Q = Q0 := by
    simp [Q, Q0, deterministicPlanePointOracleOfSpacePointAtCorePatched, hnondep]
  have hstable_eq :
      plowDimSection6FixedCoreStableLocalPlanePolynomial
          (K := K) (F := F) (m := m) (d0 := d0) A c recView =
        plowDimSection6FixedCoreStableGlobalPlanePolynomial
          (K := K) (F := F) (m := m) c P recView := by
    exact sub_eq_zero.mp
      (by simpa [recView, plowDimSection6FixedCoreStableCandidateDiscrepancy] using hzero)
  have hagree : ∀ v : Fin 2 → F,
      MvPolynomial.eval v Q0 = MvPolynomial.eval v R := by
    intro v
    let shift := plowDimSection6FixedCoreShiftCoord (F := F) c v
    have hstable_eval :
        MvPolynomial.eval shift
            (plowDimSection6FixedCoreStableLocalPlanePolynomial
              (K := K) (F := F) (m := m) (d0 := d0) A c recView) =
          MvPolynomial.eval shift
            (plowDimSection6FixedCoreStableGlobalPlanePolynomial
              (K := K) (F := F) (m := m) c P recView) := by
      exact congrArg (fun T : MvPolynomial (Fin 2) F => MvPolynomial.eval shift T)
        hstable_eq
    have hlocal_shift :
        MvPolynomial.eval v Q0 =
          MvPolynomial.eval shift
            (plowDimSection6FixedCoreStableLocalPlanePolynomial
              (K := K) (F := F) (m := m) (d0 := d0) A c recView) := by
      rw [deterministicPlanePointOracleOfSpacePointAtCore_eval,
        eval_plowDimSection6FixedCoreStableLocalPlanePolynomial]
      congr 1
      apply Subtype.ext
      exact
        (plowDimSection6FixedCorePlanePoint_shift_eq_corePlanePoint
          (K := K) (F := F) (m := m) c sample.1 v).symm
    have hglobal_shift :
        MvPolynomial.eval v R =
          MvPolynomial.eval shift
            (plowDimSection6FixedCoreStableGlobalPlanePolynomial
              (K := K) (F := F) (m := m) c P recView) := by
      rw [eval_plowDimPlanePointGlobalRestriction,
        eval_plowDimSection6FixedCoreStableGlobalPlanePolynomial]
      exact congrArg (fun x : ManifoldAmbient F m => MvPolynomial.eval x P)
        (plowDimSection6FixedCorePlanePoint_shift_eq_samplePlanePoint
          (K := K) (F := F) (m := m) c sample.1 v).symm
    calc
      MvPolynomial.eval v Q0 =
        MvPolynomial.eval shift
          (plowDimSection6FixedCoreStableLocalPlanePolynomial
            (K := K) (F := F) (m := m) (d0 := d0) A c recView) := hlocal_shift
      _ =
        MvPolynomial.eval shift
          (plowDimSection6FixedCoreStableGlobalPlanePolynomial
            (K := K) (F := F) (m := m) c P recView) := hstable_eval
      _ = MvPolynomial.eval v R := hglobal_shift.symm
  have hQdeg0 : Q0.totalDegree ≤ d0 :=
    (deterministicPlanePointOracleOfSpacePointAtCore
      (K := K) (F := F) (m := m) (d0 := d0) A c).degree_le sample.1
  have hd0_le : d0 ≤ 2 * (m - 1) * d0 := by
    have hcoef : 1 ≤ 2 * (m - 1) := by omega
    simpa using Nat.mul_le_mul_right d0 hcoef
  have hQdeg : Q0.totalDegree ≤ 2 * (m - 1) * d0 :=
    hQdeg0.trans hd0_le
  have hRdeg : R.totalDegree ≤ 2 * (m - 1) * d0 := by
    exact (plowDimPlanePointGlobalRestriction_totalDegree_le
      (K := K) (F := F) (m := m) P sample.1).trans hPdeg
  have hpred :
      (fun v : Fin 2 → F =>
          MvPolynomial.eval v Q0 = MvPolynomial.eval v R) =
        (fun _ : Fin 2 → F => True) := by
    funext v
    exact propext ⟨fun _ => True.intro, fun _ => hagree v⟩
  have hprob :
      eventProb (fun v : Fin 2 → F =>
          MvPolynomial.eval v Q0 = MvPolynomial.eval v R) = 1 := by
    rw [hpred]
    unfold eventProb Probability.avg
    have hcard : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin 2 → F) ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul]
  have hagree_gt :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun v : Fin 2 → F =>
          MvPolynomial.eval v Q0 = MvPolynomial.eval v R) := by
    rw [hprob]
    exact hdegree_lt_one
  have hpoly : Q0 = R :=
    lowDegree_eq_of_agreement_eventProb_gt
      (K := F) (n := 2) (d := 2 * (m - 1) * d0)
      (P := Q0) (Q := R) hQdeg hRdeg hagree_gt
  rw [plowDimSection6FixedCoreExplains, plowDimPlanePointFixedCoreExplains]
  change Q = R
  rw [hQ_eq]
  exact hpoly

omit [Fintype K] [Fintype Fˣ] in
/--
The bad-aware quotient section gives the nonzero stable discrepancy required
by the fiberwise Schwartz--Zippel step.

This is the main geometric statement of the nondegenerate case of Section 6: because the
section chooses a leaking representative on every bad fiber, a zero
stable discrepancy would make the patched local bivariate polynomial and the
candidate restriction agree on every point of that represented plane.  The
field-size hypothesis then upgrades pointwise agreement to polynomial
equality, contradicting the leak's `¬ Explains` clause.
-/
theorem plowDimSection6FixedCoreNondegenerateBadAwareSection_stable_discrepancy_ne
    (hm : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0)
    (fiber :
      PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c)
    (hbad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          ((plowDimSection6FixedCoreNondegenerateSectionEquivFiberCoord
            (K := K) (F := F) (m := m) c
            (plowDimSection6FixedCoreNondegenerateBadAwareSection
              (K := K) (F := F) (m := m) (d0 := d0) B A c P)).symm
              (fiber, u)).1) :
      plowDimSection6FixedCoreStableCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) A c P
        (plowDimSection6FixedCoreNondegenerateSectionChart
          (K := K) (F := F) (m := m) c
          (plowDimSection6FixedCoreNondegenerateBadAwareSection
            (K := K) (F := F) (m := m) (d0 := d0) B A c P)
          fiber) ≠ 0 := by
  classical
  let sect :=
    plowDimSection6FixedCoreNondegenerateBadAwareSection
      (K := K) (F := F) (m := m) (d0 := d0) B A c P
  have hcanonicalBad :
      ∃ u : Fin 2 → F,
        plowDimSection6FixedCoreCandidatePointPlaneLeak
          (K := K) (F := F) (m := m) (d0 := d0) B A c P
          (plowDimSection6FixedCoreNondegenerateFiberSample
            (K := K) (F := F) (m := m) c fiber u).1 := by
    rcases hbad with ⟨u, hleak⟩
    let e :=
      plowDimSection6FixedCoreNondegenerateSectionEquivFiberCoord
        (K := K) (F := F) (m := m) c sect
    let sample :=
      e.symm (fiber, u)
    have hmk :
        plowDimSection6FixedCoreNondegenerateFiberMk
            (K := K) (F := F) (m := m) c sample = fiber := by
      have hright := e.apply_symm_apply (fiber, u)
      exact congrArg Prod.fst hright
    let ucanon :=
      plowDimSection6FixedCoreNondegenerateFiberCoord
        (K := K) (F := F) (m := m) c sample
    have hcanon :
        plowDimSection6FixedCoreNondegenerateFiberSample
            (K := K) (F := F) (m := m) c fiber ucanon = sample := by
      apply Subtype.ext
      have hsampleEq :=
        plowDimSection6FixedCoreNondegenerateFiber_sample_eq
          (K := K) (F := F) (m := m) c sample
      simpa [ucanon, hmk,
        plowDimSection6FixedCoreNondegenerateFiberSample] using hsampleEq.symm
    exact ⟨ucanon, by simpa [sample, hcanon] using hleak⟩
  let ubad := Classical.choose hcanonicalBad
  let badSample :=
    plowDimSection6FixedCoreNondegenerateFiberSample
      (K := K) (F := F) (m := m) c fiber ubad
  have hleakBad :
      plowDimSection6FixedCoreCandidatePointPlaneLeak
        (K := K) (F := F) (m := m) (d0 := d0) B A c P badSample.1 := by
    simpa [ubad, badSample] using Classical.choose_spec hcanonicalBad
  have hrep_bad : sect.rep fiber = badSample := by
    dsimp [sect,
      plowDimSection6FixedCoreNondegenerateBadAwareSection]
    simp [hcanonicalBad, ubad, badSample]
  intro hzero
  have hzero_recovered :
      plowDimSection6FixedCoreStableCandidateDiscrepancy
        (K := K) (F := F) (m := m) (d0 := d0) A c P
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c badSample.1) = 0 := by
    simpa [sect, hrep_bad,
      plowDimSection6FixedCoreNondegenerateSectionChart] using hzero
  have hexpl :=
    plowDimSection6FixedCoreExplains_of_recoveredStableDiscrepancy_eq_zero
      (K := K) (F := F) (m := m) (d0 := d0) hm
      B A c P hdegree_lt_one hPdeg badSample hzero_recovered
  exact hleakBad.2.2 hexpl

omit [Fintype Fˣ] in
/--
The nondegenerate affine-plane fiber quotient of Section 6 for a candidate `P` of degree
`≤ 2(m-1)d0`, built from the bad-aware quotient section; requires `m ≥ 3` and
`2(m-1)d0 / |F| < 1`.
-/
def plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_badAwareSection
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hPdeg : P.totalDegree ≤ 2 * (m - 1) * d0) :
    PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
      (K := K) (F := F) (m := m) (d0 := d0) B A c P := by
  classical
  let sect :=
    plowDimSection6FixedCoreNondegenerateBadAwareSection
      (K := K) (F := F) (m := m) (d0 := d0) B A c P
  refine
    { Fiber := PlowDimSection6FixedCoreNondegenerateFiber
        (K := K) (F := F) (m := m) c
      fiberFintype := by
        exact Quotient.fintype
          (plowDimSection6FixedCoreNondegenerateFiberSetoid
            (K := K) (F := F) (m := m) c)
      fiberNonempty := by
        rcases plowDimSection6FixedCoreNondegenerateSample_nonempty_of_three_le
          (K := K) (F := F) (m := m) hm3 c with ⟨sample⟩
        exact ⟨plowDimSection6FixedCoreNondegenerateFiberMk
          (K := K) (F := F) (m := m) c sample⟩
      sampleEquiv :=
        plowDimSection6FixedCoreNondegenerateSectionEquivFiberCoord
          (K := K) (F := F) (m := m) c sect
      chart :=
        plowDimSection6FixedCoreNondegenerateSectionChart
          (K := K) (F := F) (m := m) c sect
      sample_eq := ?_
      local_eval_eq_of_leak := ?_
      stable_discrepancy_ne_of_leak_fiber := ?_ }
  · intro sample
    exact plowDimSection6FixedCoreNondegenerateSection_sample_eq
      (K := K) (F := F) (m := m) c sect sample
  · intro sample hleak
    exact
      plowDimSection6FixedCoreNondegenerateSection_local_eval_eq_of_accept
        (K := K) (F := F) (m := m) (d0 := d0)
        B A c sect sample hleak.1
  · intro fiber hbad
    exact
      plowDimSection6FixedCoreNondegenerateBadAwareSection_stable_discrepancy_ne
        (K := K) (F := F) (m := m) (d0 := d0) (by omega)
        B A c P hdegree_lt_one hPdeg fiber hbad

omit [Fintype Fˣ] in
/--
The nondegenerate affine-plane fiber quotient for a candidate `P` of the canonical raw list
`plowDimSection6FixedCoreCanonicalRawList`, whose members have the required degree bound.
-/
def plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_mem_canonicalRawList
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hdegree_lt_one :
      ((2 * (m - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (P : MvPolynomial (Fin m) F)
    (hPmem :
      P ∈ (plowDimSection6FixedCoreCanonicalRawList
        (K := K) (F := F) (m := m) (d0 := d0) B hdegree_lt_one).candidates) :
    PlowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient
      (K := K) (F := F) (m := m) (d0 := d0) B A c P := by
  have hPdeg :
      P.totalDegree ≤ 2 * (m - 1) * d0 :=
    ((mem_plowDimSection6FixedCoreCanonicalRawList_iff
      (K := K) (F := F) (m := m) (d0 := d0)
      B hdegree_lt_one P).1 hPmem).1
  exact
    plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_badAwareSection
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 B A c P hdegree_lt_one hPdeg

end

end
end PCP.MRLowDegree
