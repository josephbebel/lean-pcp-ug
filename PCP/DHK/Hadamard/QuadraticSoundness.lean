import PCP.DHK.HadLintest.FoldedCertificate
import Codes.ListDecoding.LocalDecoding

/-!
# Hadamard soundness union bound with the homogeneous linearity-test list

This file combines the folded list certificate for the plane-vs-point linearity test (DHK
Lemma 6.11, Dinur–Harsha–Kindler) with the union bound for the distributional soundness of the
Hadamard decoder (DHK Lemma 6.10). The candidates are the heavy linear maps at threshold `δ³` of a
homogeneous point table `f`; the bounds `δBad` for candidates outside the good sublist and
`δLocal` for the local-bad events of good candidates are hypotheses
(`foldedConcrete_quadraticHadamardError_bound_of_budget`).

The file also shows that two distinct linear maps agree at the queried point of the
plane-vs-point test with probability at most `2 / |F|`, and transports quadratic-Hadamard
codewords to the test's ambient space `F^m` along a linear coordinate equivalence `coord`.
-/

namespace PCP.DHK
namespace Hadamard
open Codes.Hadamard Probability Codes

open scoped BigOperators

noncomputable section

variable {ι F : Type*} {m : ℕ}

/-- The heavy linear maps of the point table `f` at threshold `δ³`, as a subtype; these are the
candidates of the folded list certificate. -/
abbrev FoldedConcreteQuadraticCandidate
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (f : HadLintest.HadAmbient F m → F) (δ : ℝ) :=
  {L : HadLintest.HadAmbient F m →ₗ[F] F //
    L ∈ HadLintest.heavyLinearCandidates f (δ ^ (3 : ℕ))}

/--
The quadratic-Hadamard codeword of `a`, as a linear map on `F^m` via the coordinate equivalence
`coord` from the quadratic query space.
-/
def quadraticHadamardPullbackLinearMap
    [Fintype ι] [Field F]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (a : ι → F) :
    HadLintest.HadAmbient F m →ₗ[F] F where
  toFun x := quadraticHadamard a (coord.symm x)
  map_add' x y := by
    change
      quadraticHadamard a (coord.symm (x + y)) =
        quadraticHadamard a (coord.symm x) + quadraticHadamard a (coord.symm y)
    rw [map_add]
    unfold quadraticHadamard hadamard
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    change
      quadraticHadamard a (coord.symm (c • x)) =
        c * quadraticHadamard a (coord.symm x)
    rw [map_smul]
    unfold quadraticHadamard hadamard
    rw [Fintype.sum_sum_type]
    simp [Pi.smul_apply, mul_add, Finset.mul_sum, mul_assoc]

theorem quadraticHadamardPullbackLinearMap_ne
    [Fintype ι] [DecidableEq ι] [Field F]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {a b : ι → F} (hab : a ≠ b) :
    quadraticHadamardPullbackLinearMap (F := F) (m := m) coord a ≠
      quadraticHadamardPullbackLinearMap (F := F) (m := m) coord b := by
  intro h
  apply hab
  funext i
  have hi := congrArg
    (fun L : HadLintest.HadAmbient F m →ₗ[F] F =>
      L (coord (basisVector (K := F) (Sum.inl i : QuadraticIndex ι)))) h
  simpa [quadraticHadamardPullbackLinearMap, quadraticHadamard_left_basis] using hi

theorem linTestSample_query_linearMap_agreement_eventProb_le_two_div_card
    [Field F] [Fintype F] [DecidableEq F]
    (g h : HadLintest.HadAmbient F m →ₗ[F] F) (hgh : g ≠ h) :
    eventProb (fun R : HadLintest.LinTestSample F m =>
        g (HadLintest.LinTestSample.query R) =
          h (HadLintest.LinTestSample.query R))
      ≤ 2 / (Fintype.card F : ℝ) := by
  classical
  let V := HadLintest.HadAmbient F m
  let T := HadLintest.HadPlaneParam F
  let d : V →ₗ[F] F := g - h
  have : Nonempty V := ⟨0⟩
  have hd : d ≠ 0 := by
    intro hd0
    apply hgh
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun L : V →ₗ[F] F => L x) hd0
    exact sub_eq_zero.mp (by simpa [d] using hx)
  rcases (show ∃ x₀ : V, d x₀ ≠ 0 from by
    by_contra hnone
    apply hd
    apply LinearMap.ext
    intro x
    by_contra hx
    exact hnone ⟨x, hx⟩) with ⟨x₀, hx₀⟩
  let e : HadLintest.LinTestSample F m ≃ T × (V × V) :=
    { toFun := fun R => (R.t, (R.z, R.y))
      invFun := fun R => { z := R.2.1, y := R.2.2, t := R.1 }
      left_inv := by
        intro R
        cases R
        rfl
      right_inv := by
        intro R
        rcases R with ⟨t, z, y⟩
        rfl }
  let E : T × (V × V) → Prop :=
    fun R =>
      g (HadLintest.LinTestSample.planeLinearMap R.2.1 R.2.2 R.1) =
        h (HadLintest.LinTestSample.planeLinearMap R.2.1 R.2.2 R.1)
  have hequiv :
      eventProb (fun R : HadLintest.LinTestSample F m =>
          g (HadLintest.LinTestSample.query R) =
            h (HadLintest.LinTestSample.query R)) =
        eventProb E := by
    exact eventProb_equiv e
      (fun R : HadLintest.LinTestSample F m =>
        g (HadLintest.LinTestSample.query R) =
          h (HadLintest.LinTestSample.query R))
      E
      (fun R => by
        rfl)
  have hfiber :
      ∀ t : T, t ≠ 0 →
        eventProb (fun zy : V × V =>
            d (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2 t) = 0)
          ≤ 1 / (Fintype.card F : ℝ) := by
    intro t ht
    by_cases ht0 : t 0 ≠ 0
    · refine eventProb_prod_le_of_left_fiber_bound
        (A := V) (B := V)
        (E := fun zy : V × V =>
          d (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2 t) = 0) ?_
      intro y
      have hprob := HadLintest.linearMapFiber_eventProb
        (K := F) (V := V) (f := d) (x₀ := x₀) hx₀
        (-(t 1 * d y) / t 0)
      have hevent :
          (fun z : V =>
              d (HadLintest.LinTestSample.planeLinearMap z y t) = 0) =
            (fun z : V => d z = -(t 1 * d y) / t 0) := by
        funext z
        apply propext
        rw [HadLintest.LinTestSample.planeLinearMap_apply, map_add, map_smul, map_smul]
        constructor
        · intro hz
          change t 0 * d z + t 1 * d y = 0 at hz
          have hz' : t 0 * d z = -(t 1 * d y) := by
            exact eq_neg_of_add_eq_zero_left hz
          calc
            d z = (t 0)⁻¹ * (t 0 * d z) := by
              field_simp [ht0]
            _ = (t 0)⁻¹ * (-(t 1 * d y)) := by rw [hz']
            _ = -(t 1 * d y) / t 0 := by
              field_simp [ht0]
        · intro hz
          have hz' : t 0 * d z = -(t 1 * d y) := by
            rw [hz]
            field_simp [ht0]
          change t 0 * d z + t 1 * d y = 0
          rw [hz']
          simp
      rw [hevent]
      exact le_of_eq hprob
    · have ht1 : t 1 ≠ 0 := by
        by_contra ht1
        apply ht
        funext i
        fin_cases i
        · exact not_not.mp ht0
        · exact ht1
      refine eventProb_prod_le_of_right_fiber_bound
        (A := V) (B := V)
        (E := fun zy : V × V =>
          d (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2 t) = 0) ?_
      intro z
      have hprob := HadLintest.linearMapFiber_eventProb
        (K := F) (V := V) (f := d) (x₀ := x₀) hx₀
        (-(t 0 * d z) / t 1)
      have hevent :
          (fun y : V =>
              d (HadLintest.LinTestSample.planeLinearMap z y t) = 0) =
            (fun y : V => d y = -(t 0 * d z) / t 1) := by
        funext y
        apply propext
        rw [HadLintest.LinTestSample.planeLinearMap_apply, map_add, map_smul, map_smul]
        constructor
        · intro hy
          change t 0 * d z + t 1 * d y = 0 at hy
          have hy' : t 1 * d y = -(t 0 * d z) := by
            exact eq_neg_of_add_eq_zero_right hy
          calc
            d y = (t 1)⁻¹ * (t 1 * d y) := by
              field_simp [ht1]
            _ = (t 1)⁻¹ * (-(t 0 * d z)) := by rw [hy']
            _ = -(t 0 * d z) / t 1 := by
              field_simp [ht1]
        · intro hy
          have hy' : t 1 * d y = -(t 0 * d z) := by
            rw [hy]
            field_simp [ht1]
          change t 0 * d z + t 1 * d y = 0
          rw [hy']
          simp
      rw [hevent]
      exact le_of_eq hprob
  have hzeroParam :
      eventProb (fun t : T => t = 0) ≤ 1 / (Fintype.card F : ℝ) := by
    let coord0 : T →ₗ[F] F :=
      { toFun := fun t => t 0
        map_add' := by
          intro t u
          rfl
        map_smul' := by
          intro c t
          rfl }
    have hcoord_ne : coord0 (Pi.single 0 (1 : F) : T) ≠ 0 := by
      simp [coord0]
    have hcoord := HadLintest.linearMapFiber_eventProb
      (K := F) (V := T) (f := coord0) (x₀ := (Pi.single 0 (1 : F) : T))
      hcoord_ne (0 : F)
    have hsub :
        eventProb (fun t : T => t = 0) ≤ eventProb (fun t : T => t 0 = 0) :=
      eventProb_mono fun t ht => by
        rw [ht]
        rfl
    exact hsub.trans_eq hcoord
  rw [hequiv]
  rw [eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun t : T => eventProb (fun zy : V × V => E (t, zy)))
        ≤ Probability.avg
            (fun t : T =>
              Agreement.propIndicator (t = 0) + 1 / (Fintype.card F : ℝ)) := by
          apply Probability.avg_le_avg'
          intro t
          by_cases ht : t = 0
          · have hprob : eventProb (fun zy : V × V => E (t, zy)) ≤ 1 :=
              eventProb_le_one _
            have hnonneg : 0 ≤ 1 / (Fintype.card F : ℝ) :=
              div_nonneg zero_le_one (Nat.cast_nonneg _)
            simpa [Agreement.propIndicator, ht] using
              (le_trans hprob (by linarith : (1 : ℝ) ≤ 1 + 1 / (Fintype.card F : ℝ)))
          · have hevent :
                (fun zy : V × V => E (t, zy)) =
                  (fun zy : V × V =>
                    d (HadLintest.LinTestSample.planeLinearMap zy.1 zy.2 t) = 0) := by
              funext zy
              apply propext
              dsimp [E, d]
              constructor
              · intro hzy
                exact sub_eq_zero.mpr hzy
              · intro hzy
                exact sub_eq_zero.mp hzy
            rw [hevent]
            simpa [Agreement.propIndicator, ht] using hfiber t ht
    _ = eventProb (fun t : T => t = 0) + 1 / (Fintype.card F : ℝ) := by
          rw [avg_add_const]
          rfl
    _ ≤ 1 / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ) := by
          nlinarith
    _ = 2 / (Fintype.card F : ℝ) := by
          ring

theorem linTestSample_query_quadraticHadamard_agreement_eventProb_le_two_div_card
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {a b : ι → F} (hab : a ≠ b) :
    eventProb (fun R : HadLintest.LinTestSample F m =>
        quadraticHadamard a (coord.symm (HadLintest.LinTestSample.query R)) =
          quadraticHadamard b (coord.symm (HadLintest.LinTestSample.query R)))
      ≤ 2 / (Fintype.card F : ℝ) := by
  simpa [quadraticHadamardPullbackLinearMap] using
    linTestSample_query_linearMap_agreement_eventProb_le_two_div_card
      (F := F) (m := m)
      (quadraticHadamardPullbackLinearMap (F := F) (m := m) coord a)
      (quadraticHadamardPullbackLinearMap (F := F) (m := m) coord b)
      (quadraticHadamardPullbackLinearMap_ne (F := F) (m := m) coord hab)

/--
The `⊥` event of the decoder for the heavy linear candidates: the test accepts and the point value
matches no good candidate, or it matches two distinct good candidates.
-/
def foldedConcreteBottomCandidateEvent
    [Field F] [Fintype F]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ : ℝ}
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (R : HadLintest.LinTestSample F m) : Prop :=
  (HadLintest.linTestAccepts f A R ∧
      ListSoundness.missesGood Good
        (fun R : HadLintest.LinTestSample F m =>
          f (HadLintest.LinTestSample.query R))
        (fun i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ =>
          fun R : HadLintest.LinTestSample F m => i.1 (HadLintest.LinTestSample.query R))
        R) ∨
    ListSoundness.multipleGoodMatch Good
      (fun R : HadLintest.LinTestSample F m =>
        f (HadLintest.LinTestSample.query R))
      (fun i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ =>
        fun R : HadLintest.LinTestSample F m => i.1 (HadLintest.LinTestSample.query R))
      R

/--
The union bound of DHK Lemma 6.10 with the folded list certificate, for a homogeneous point table
`f` on `F^m` with `m > 0`, `0 < δ ≤ 1`, `1 / |F| ≤ δ⁸ / 16` and the coordinate-direction bound:
if candidates outside `Good` are accepted and matched with probability at most `δBad` and the
local-bad event of each good candidate has probability at most `δLocal`, then the `⊥` event or a
local-bad event has probability at most

`2δ + (2 / δ³) δBad + (2 / δ³)² · 2 / |F| + (2 / δ³) δLocal`.

The collision term uses that two distinct linear maps agree at the queried point with probability
at most `2 / |F|`.
-/
theorem foldedConcrete_quadraticHadamardError_bound_of_budget
    [Field F] [Fintype F] [DecidableEq F]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δBad δLocal : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (LocalBad :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        HadLintest.LinTestSample F m → Prop)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hLocal : ∀ i, i ∈ Good → eventProb (LocalBad i) ≤ δLocal)
    (hδBad_nonneg : 0 ≤ δBad)
    (hδLocal_nonneg : 0 ≤ δLocal) :
    eventProb (fun R : HadLintest.LinTestSample F m =>
        foldedConcreteBottomCandidateEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good LocalBad R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * δLocal := by
  have hAgree : ∀ i j :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∈ Good → j ∈ Good → i ≠ j →
        eventProb (fun R : HadLintest.LinTestSample F m =>
          i.1 (HadLintest.LinTestSample.query R) =
            j.1 (HadLintest.LinTestSample.query R)) ≤
          2 / (Fintype.card F : ℝ) := by
    intro i j hi hj hij
    have hij' : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    exact
      linTestSample_query_linearMap_agreement_eventProb_le_two_div_card
        (F := F) (m := m) i.1 j.1 hij'
  simpa [foldedConcreteBottomCandidateEvent,
    HadLintest.foldedConcreteHadamardBottomCandidateEvent] using
      HadLintest.foldedConcreteHadamardError_bound_of_budget_fieldPower
        (F := F) (m := m) f A hf hm hδ_pos hδ_le_one hfield_power hDir
        Good LocalBad hBad hAgree hLocal hδBad_nonneg
        (div_nonneg (by norm_num) (Nat.cast_nonneg _)) hδLocal_nonneg

end

end Hadamard
end PCP.DHK
