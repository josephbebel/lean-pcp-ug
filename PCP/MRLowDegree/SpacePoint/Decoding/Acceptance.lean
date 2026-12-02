import PCP.MRLowDegree.SpacePoint.Subspace
import Codes.ListDecoding.LocalDecoding
import PCP.MRLowDegree.Section4.BaseChange
import PCP.MRLowDegree.ManifoldLDT.DegenerateSpan
import PCP.Composition.PaperSoundness

/-!
# Acceptance of the deterministic space-point oracle

For the space-point decoding argument of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*: once the representation polynomial supplied by a deterministic
subspace-indexed space-point oracle is fixed, the space-point accept event is the ordinary
manifold-vs-point accept event, together with automatic acceptance on samples with linearly
dependent directions (`spacePointDependent`).  This file proves that identity and bounds the
dependent event by the degenerate-span surrogate and by `2/|K|^{m-1} + |F|²/|F|^m`, giving
acceptance bounds (overall and outside a candidate list) of the form
"manifold acceptance plus dependent-direction loss".  The decoder for the independent case is
not treated here.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller Codes Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d0 : ℕ}

namespace DeterministicSpacePointOracle

/--
The deterministic space-point predicate is exactly the manifold predicate for
the chosen representation polynomial, or the directions are dependent (where the paper's
tester accepts automatically).
-/
theorem deterministicSpacePointAccepts_iff_dependent_or_manifoldLDTAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (R : ManifoldLDTSample K F m) :
    deterministicSpacePointAccepts (K := K) (F := F) (m := m) B A R ↔
      spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ ∨
        manifoldLDTAccepts B A.toLowDegreeManifoldLDTOracle R := by
  classical
  unfold deterministicSpacePointAccepts manifoldLDTAccepts manifoldOracleValue
  rw [eval_toLowDegreeManifoldLDTOracle]
  cases R
  rfl

/-- Nonzero-sampler form of `deterministicSpacePointAccepts_iff_dependent_or_manifoldLDTAccepts`. -/
theorem deterministicSpacePointNonzeroAccepts_iff_dependent_or_manifoldNonzeroLDTAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (R : ManifoldLDTNonzeroSample K F m) :
    deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ↔
      spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ ∨
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R := by
  classical
  unfold deterministicSpacePointNonzeroAccepts manifoldNonzeroLDTAccepts
    manifoldNonzeroOracleValue manifoldNonzeroParam manifoldNonzeroView
    manifoldNonzeroQuery
  exact deterministicSpacePointAccepts_iff_dependent_or_manifoldLDTAccepts
    (K := K) (F := F) (m := m) B A
    (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)

/--
Dependent space-point directions satisfy the elementary span-degeneracy surrogate
`manifoldDegenerateSpanSurrogate`.
-/
theorem spacePointDependent_imp_manifoldDegenerateSpanSurrogate
    (sample : ManifoldDegenerateSpanSample K F m)
    (hdep : spacePointDependent (K := K) (F := F) sample.1 sample.2.1 sample.2.2) :
    manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m) sample := by
  classical
  by_contra hnot
  unfold manifoldDegenerateSpanSurrogate manifoldDirectionPairBad
    manifoldBasePointInDirectionSpan at hnot
  push Not at hnot
  rcases hnot with ⟨hdir, hz_not_mem⟩
  rcases hdir with ⟨hy₁_ne, hy₂_not_mem⟩
  apply hdep
  let dirs : Fin 2 → ManifoldDirection K m := ![sample.2.1, sample.2.2]
  have hdirsK : LinearIndependent K dirs := by
    rw [LinearIndependent.pair_iff' (x := sample.2.1) (y := sample.2.2) hy₁_ne]
    intro a ha
    apply hy₂_not_mem
    rw [Submodule.mem_span_singleton]
    exact ⟨a, ha⟩
  have hdirsF :
      LinearIndependent F (fun i : Fin 2 => embeddedDirection (F := F) (dirs i)) := by
    change LinearIndependent F (fun i : Fin 2 => embeddedSubfieldVector (K := K) (F := F) (dirs i))
    exact linearIndependent_embeddedSubfieldVector_of_linearIndependent
      (K := K) (F := F) (y := dirs) hdirsK
  have hrange :
      Set.range (fun i : Fin 2 => embeddedDirection (F := F) (dirs i)) =
        ({embeddedDirection (F := F) sample.2.1,
            embeddedDirection (F := F) sample.2.2} : Set (ManifoldAmbient F m)) := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨i, rfl⟩
      fin_cases i <;> simp [dirs]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp [dirs]⟩
      · exact ⟨1, by simp [dirs]⟩
  have hz :
      sample.1 ∉
        Submodule.span F (Set.range fun i : Fin 2 => embeddedDirection (F := F) (dirs i)) := by
    rw [hrange]
    exact hz_not_mem
  have hli :
      LinearIndependent F
        (Fin.cons sample.1 (fun i : Fin 2 => embeddedDirection (F := F) (dirs i))) :=
    hdirsF.finCons hz
  have hgen :
      Fin.cons sample.1 (fun i : Fin 2 => embeddedDirection (F := F) (dirs i)) =
        spacePointGenerator (K := K) (F := F) sample.1 sample.2.1 sample.2.2 := by
    ext i j
    fin_cases i
    · rfl
    · change embeddedDirection (F := F) (dirs 0) j =
        embeddedDirection (F := F) sample.2.1 j
      simp [dirs]
    · change embeddedDirection (F := F) (dirs 1) j =
        embeddedDirection (F := F) sample.2.2 j
      simp [dirs]
  change LinearIndependent F
    (spacePointGenerator (K := K) (F := F) sample.1 sample.2.1 sample.2.2)
  rw [← hgen]
  exact hli

section Probability

variable [Fintype F] [Fintype K]

/--
Probability form of `spacePointDependent_imp_manifoldDegenerateSpanSurrogate`
over the finite `(z,y₁,y₂)` sampler.
-/
theorem eventProb_spacePointDependent_le_manifoldDegenerateSpanSurrogate :
    eventProb (fun sample : ManifoldDegenerateSpanSample K F m =>
        spacePointDependent (K := K) (F := F) sample.1 sample.2.1 sample.2.2) ≤
      eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) := by
  exact eventProb_mono
    (spacePointDependent_imp_manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m))

/--
The manifold rest sampler is a product of the span data `(z,y₁,y₂)` and the
two unused trivariate coordinates.
-/
def manifoldLDTRestDegenerateSpanEquiv :
    ManifoldLDTRest K F m ≃ ManifoldDegenerateSpanSample K F m × (F × F) where
  toFun R := ((R.z, (R.y₁, R.y₂)), (R.t₁, R.t₂))
  invFun P := (P.1.1, P.1.2.1, P.1.2.2, P.2.1, P.2.2)
  left_inv := by
    intro R
    cases R with
    | mk z rest =>
      cases rest with
      | mk y₁ rest =>
        cases rest with
        | mk y₂ rest =>
          cases rest
          rfl
  right_inv := by
    intro P
    cases P with
    | mk sample ts =>
      cases sample with
      | mk z yy =>
        cases yy with
        | mk y₁ y₂ =>
          cases ts
          rfl

/-- Uniform probability of a constant finite event. -/
theorem eventProb_constant {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Prop) :
    eventProb (fun _ : Ω => P) = Agreement.propIndicator P := by
  classical
  by_cases h : P
  · simp [eventProb, Probability.avg, Agreement.propIndicator, h, Finset.sum_const, nsmul_eq_mul]
  · simp [eventProb, Probability.avg, Agreement.propIndicator, h]

/-- Product probability is unchanged by adjoining an unused right coordinate. -/
theorem eventProb_prod_ignore_right {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : A → Prop) :
    eventProb (fun p : A × B => E p.1) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_right]
  change Probability.avg (fun a : A => eventProb (fun _b : B => E a)) = eventProb E
  have hconst : (fun a : A => eventProb (fun _b : B => E a)) =
      fun a : A => Agreement.propIndicator (E a) := by
    funext a
    rw [eventProb_constant (Ω := B) (P := E a)]
  rw [hconst]
  rfl

/-- Product probability is unchanged by adjoining an unused left coordinate. -/
theorem eventProb_prod_ignore_left {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (E : B → Prop) :
    eventProb (fun p : A × B => E p.2) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_left]
  change Probability.avg (fun b : B => eventProb (fun _a : A => E b)) = eventProb E
  have hconst : (fun b : B => eventProb (fun _a : A => E b)) =
      fun b : B => Agreement.propIndicator (E b) := by
    funext b
    rw [eventProb_constant (Ω := A) (P := E b)]
  rw [hconst]
  rfl

/--
The dependent-direction event in the manifold rest sampler is bounded by the
degenerate-span surrogate, after forgetting the unused query coordinates.
-/
theorem eventProb_manifoldLDTRest_spacePointDependent_le_manifoldDegenerateSpanSurrogate :
    eventProb (fun R : ManifoldLDTRest K F m =>
        spacePointDependent (K := K) (F := F) R.z R.y₁ R.y₂) ≤
      eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) := by
  rw [eventProb_equiv (manifoldLDTRestDegenerateSpanEquiv (K := K) (F := F) (m := m))
    (fun R : ManifoldLDTRest K F m =>
      spacePointDependent (K := K) (F := F) R.z R.y₁ R.y₂)
    (fun P : ManifoldDegenerateSpanSample K F m × (F × F) =>
      spacePointDependent (K := K) (F := F) P.1.1 P.1.2.1 P.1.2.2) ?_]
  · have hprod := eventProb_prod_ignore_right
      (A := ManifoldDegenerateSpanSample K F m) (B := F × F)
      (E := fun sample : ManifoldDegenerateSpanSample K F m =>
        spacePointDependent (K := K) (F := F) sample.1 sample.2.1 sample.2.2)
    rw [hprod]
    exact eventProb_spacePointDependent_le_manifoldDegenerateSpanSurrogate
      (K := K) (F := F) (m := m)
  · intro R
    rfl

variable [Fintype Fˣ]

/--
The dependent-direction event in the nonzero space-point sampler is bounded by the
same degenerate-span surrogate: the nonzero `t₀` coordinate is
independent of, and unused by, the span-degeneracy event.
-/
theorem eventProb_manifoldNonzero_spacePointDependent_le_manifoldDegenerateSpanSurrogate :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) ≤
      eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) := by
  have hprod := eventProb_prod_ignore_left
    (A := Fˣ) (B := ManifoldLDTRest K F m)
    (E := fun R : ManifoldLDTRest K F m =>
      spacePointDependent (K := K) (F := F) R.z R.y₁ R.y₂)
  rw [hprod]
  exact eventProb_manifoldLDTRest_spacePointDependent_le_manifoldDegenerateSpanSurrogate
    (K := K) (F := F) (m := m)

/--
For `0 < m`, the dependent-direction event in the nonzero space-point sampler has probability
at most `2/|K|^{m-1} + |F|²/|F|^m`.
-/
theorem eventProb_manifoldNonzero_spacePointDependent_le_two_div_pred
    [DecidableEq K] (hm : 0 < m) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) ≤
      2 / (Fintype.card K : ℝ) ^ (m - 1) +
        (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m := by
  exact
    (eventProb_manifoldNonzero_spacePointDependent_le_manifoldDegenerateSpanSurrogate
      (K := K) (F := F) (m := m)).trans
      (eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
        (K := K) (F := F) (m := m) hm)

/--
The deterministic nonzero space-point accept probability is at most the
manifold-oracle accept probability of the chosen representation plus the probability of
dependent directions.
-/
theorem eventProb_deterministicSpacePointNonzeroAccepts_le_dependent_add_manifold
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) +
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R) := by
  classical
  have hmono :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ ∨
            manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
              A.toLowDegreeManifoldLDTOracle R) := by
    apply eventProb_mono
    intro R hR
    exact
      (deterministicSpacePointNonzeroAccepts_iff_dependent_or_manifoldNonzeroLDTAccepts
        (K := K) (F := F) (m := m) B A R).1 hR
  exact hmono.trans (eventProb_or_le _ _)

/--
The deterministic nonzero accept probability is controlled by the ordinary
manifold accept probability plus the elementary degenerate-span surrogate.
-/
theorem eventProb_deterministicSpacePointNonzeroAccepts_le_degenerateSpan_add_manifold
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤
      eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) +
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R) := by
  have hsplit :=
    eventProb_deterministicSpacePointNonzeroAccepts_le_dependent_add_manifold
      (K := K) (F := F) (m := m) B A
  have hdep :=
    eventProb_manifoldNonzero_spacePointDependent_le_manifoldDegenerateSpanSurrogate
      (K := K) (F := F) (m := m)
  linarith

/--
For `0 < m`, the deterministic nonzero space-point accept probability is at most the
manifold-oracle accept probability plus `2/|K|^{m-1} + |F|²/|F|^m`: the only extra cost of
moving from the represented manifold oracle to the subspace-indexed space-point oracle is the
dependent-direction loss.
-/
theorem eventProb_deterministicSpacePointNonzeroAccepts_le_two_div_pred_add_manifold
    [DecidableEq K] (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤
      (2 / (Fintype.card K : ℝ) ^ (m - 1) +
          (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m) +
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R) := by
  have hsplit :=
    eventProb_deterministicSpacePointNonzeroAccepts_le_degenerateSpan_add_manifold
      (K := K) (F := F) (m := m) B A
  have hdep :=
    eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
      (K := K) (F := F) (m := m) hm
  linarith

/--
Equivalently, after subtracting the dependent-direction probability, deterministic
space-point acceptance is at most the ordinary manifold-vs-point accept
probability for the chosen representation polynomial.
-/
theorem eventProb_deterministicSpacePointNonzeroAccepts_sub_dependent_le_manifold
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) ≤
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R) := by
  have h :=
    eventProb_deterministicSpacePointNonzeroAccepts_le_dependent_add_manifold
      (K := K) (F := F) (m := m) B A
  linarith

/--
Outside-list deterministic space-point acceptance is at most the dependent-direction
probability plus the ordinary outside-list manifold acceptance.
-/
theorem eventProb_deterministicSpacePointNonzeroOutsideList_le_dependent_add_manifold
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) ≤
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) +
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B
        A.toLowDegreeManifoldLDTOracle candidates := by
  classical
  have hmono :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
            outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) ≤
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ ∨
            (manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
                A.toLowDegreeManifoldLDTOracle R ∧
              outsideLowDegreeList
                (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R)) := by
    apply eventProb_mono
    intro R hR
    rcases hR with ⟨haccept, houtside⟩
    rcases
        (deterministicSpacePointNonzeroAccepts_iff_dependent_or_manifoldNonzeroLDTAccepts
          (K := K) (F := F) (m := m) B A R).1 haccept with hdep | hmanifold
    · exact Or.inl hdep
    · exact Or.inr ⟨hmanifold, houtside⟩
  exact hmono.trans (by
    simpa [manifoldNonzeroOutsideListAcceptProb, manifoldNonzeroOutsideList] using eventProb_or_le
      (Ω := ManifoldLDTNonzeroSample K F m)
      (fun R : ManifoldLDTNonzeroSample K F m =>
        spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂)
      (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R))

/--
Outside-list deterministic space-point acceptance is at most the ordinary
outside-list manifold acceptance plus the degenerate-span surrogate mass.
-/
theorem eventProb_deterministicSpacePointNonzeroOutsideList_le_degenerateSpan_add_manifold
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) ≤
      eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) +
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B
        A.toLowDegreeManifoldLDTOracle candidates := by
  have hsplit :=
    eventProb_deterministicSpacePointNonzeroOutsideList_le_dependent_add_manifold
      (K := K) (F := F) (m := m) B A candidates
  have hdep :=
    eventProb_manifoldNonzero_spacePointDependent_le_manifoldDegenerateSpanSurrogate
      (K := K) (F := F) (m := m)
  linarith

/--
For `0 < m`, outside-list deterministic space-point acceptance is at most
`2/|K|^{m-1} + |F|²/|F|^m` plus the outside-list manifold acceptance.
-/
theorem eventProb_deterministicSpacePointNonzeroOutsideList_le_two_div_pred_add_manifold
    [DecidableEq K] (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) ≤
      (2 / (Fintype.card K : ℝ) ^ (m - 1) +
          (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m) +
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) B
        A.toLowDegreeManifoldLDTOracle candidates := by
  have hsplit :=
    eventProb_deterministicSpacePointNonzeroOutsideList_le_degenerateSpan_add_manifold
      (K := K) (F := F) (m := m) B A candidates
  have hdep :=
    eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
      (K := K) (F := F) (m := m) hm
  linarith

end Probability

end DeterministicSpacePointOracle

end

end
end PCP.MRLowDegree
