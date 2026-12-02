import Mathlib
import Gaussian.Anticoncentration.KLS.Defs

/-!
# Log-concave measures (Borell form) and their basic closure properties

`IsLogConcaveMeasure ν` is the set-level Borell inequality `ν(sA + tB) ≥ ν(A)^s ν(B)^t` for compact
`A, B`. Facts proved here, all elementary: restriction to a closed convex set, hyperplanes are
either null or carry the whole measure, closure under weak limits of probability measures, the
equivalence between log-concavity of a measure on `ℝ` and of its pushforward along a line
`lineMap p v` with `v ≠ 0`, and scaling by a positive finite constant.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Pointwise

noncomputable section

/-- The Borell (log-concave measure) inequality for compact sets. -/
def IsLogConcaveMeasure {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E]
    (ν : Measure E) : Prop :=
  ∀ A B : Set E, IsCompact A → IsCompact B → ∀ s t : ℝ, 0 < s → 0 < t → s + t = 1 →
    ν A ^ s * ν B ^ t ≤ ν (s • A + t • B)

/-- Restricting to a closed convex set preserves log-concavity. -/
theorem IsLogConcaveMeasure.restrict_closed_convex {n : ℕ} {ν : Measure (Fin n → ℝ)}
    (hν : IsLogConcaveMeasure ν) {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) (hCc : IsClosed C) :
    IsLogConcaveMeasure (ν.restrict C) := by
  intro A B hA hB s t hs ht hst
  have hCm : MeasurableSet C := hCc.measurableSet
  rw [Measure.restrict_apply' hCm, Measure.restrict_apply' hCm, Measure.restrict_apply' hCm]
  refine (hν (A ∩ C) (B ∩ C) (hA.inter_right hCc) (hB.inter_right hCc) s t hs ht hst).trans ?_
  refine measure_mono ?_
  rintro x ⟨_, ⟨a, ⟨ha, haC⟩, rfl⟩, _, ⟨b, ⟨hb, hbC⟩, rfl⟩, rfl⟩
  exact ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hC haC hbC hs.le ht.le hst⟩

/-- A closed set of positive measure contains a compact set of positive measure. -/
theorem exists_isCompact_pos {n : ℕ} {ν : Measure (Fin n → ℝ)} {S : Set (Fin n → ℝ)}
    (hS : IsClosed S) (h : 0 < ν S) : ∃ A ⊆ S, IsCompact A ∧ 0 < ν A := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ k : ℕ, ν (S ∩ Metric.closedBall 0 (k : ℝ)) = 0 := fun k =>
    le_antisymm (hcon _ Set.inter_subset_left
      ((isCompact_closedBall (0 : Fin n → ℝ) (k : ℝ)).inter_left hS)) zero_le
  have hU : S = ⋃ k : ℕ, S ∩ Metric.closedBall 0 (k : ℝ) := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      exact Set.mem_iUnion.2 ⟨k, hx, by simpa [dist_zero_right] using hk⟩
    · obtain ⟨k, hk, _⟩ := Set.mem_iUnion.1 hx
      exact hk
  have : ν S = 0 := by
    rw [hU]
    exact measure_iUnion_null hall
  exact absurd h (by simp [this])

/-- Auxiliary form of `hyperplane_null`: a compact set of positive measure strictly on the positive
side of the hyperplane `{ℓ = c}` is impossible if the hyperplane has positive measure. -/
theorem IsLogConcaveMeasure.hyperplane_aux {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν]
    (hν : IsLogConcaveMeasure ν) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hpos : 0 < ν {x | ℓ x = c}) (B : Set (Fin n → ℝ)) (hB : IsCompact B) (hBpos : 0 < ν B)
    (hBδ : ∀ x ∈ B, c + δ ≤ ℓ x) : False := by
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  obtain ⟨A, hAsub, hA, hApos⟩ :=
    exists_isCompact_pos (isClosed_eq hℓ continuous_const) hpos
  -- an upper bound `M ≥ δ` for `ℓ x - c` on `B`
  obtain ⟨M0, hM0⟩ := (hB.image hℓ).bddAbove
  set M : ℝ := max M0 (c + δ) - c with hM
  have hMδ : δ ≤ M := by
    have : c + δ ≤ max M0 (c + δ) := le_max_right _ _
    linarith
  have hBM : ∀ x ∈ B, ℓ x - c ≤ M := fun x hx => by
    have : ℓ x ≤ M0 := hM0 ⟨x, hx, rfl⟩
    have : M0 ≤ max M0 (c + δ) := le_max_left _ _
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le hδ hMδ
  set r : ℝ := δ / (2 * M) with hr
  have hrpos : 0 < r := by positivity
  have hrM : r * M = δ / 2 := by rw [hr]; field_simp
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]; linarith
  set u : ℕ → ℝ := fun j => r ^ (j + 1) with hu
  have hu0 : ∀ j, 0 < u j := fun j => pow_pos hrpos _
  have hu1 : ∀ j, u j < 1 := fun j => pow_lt_one₀ hrpos.le hr1 (Nat.succ_ne_zero j)
  set S : ℕ → Set (Fin n → ℝ) := fun j => (1 - u j) • A + u j • B with hS
  have hSc : ∀ j, IsCompact (S j) := fun j => (hA.smul _).add (hB.smul _)
  -- location of `S j`
  have hSloc : ∀ j, ∀ x ∈ S j, u j * δ ≤ ℓ x - c ∧ ℓ x - c ≤ u j * M := by
    intro j x hx
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := hx
    have ha' : ℓ a = c := hAsub ha
    have hlin : ℓ ((1 - u j) • a + u j • b) - c = u j * (ℓ b - c) := by
      simp only [map_add, map_smul, smul_eq_mul, ha']
      ring
    rw [hlin]
    have h1 := hBδ b hb
    have h2 := hBM b hb
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (hu0 j).le,
      mul_le_mul_of_nonneg_left h2 (hu0 j).le⟩
  -- pairwise disjoint
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    have key : ∀ j k : ℕ, j < k → Disjoint (S j) (S k) := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro x hxj hxk
      have h1 := (hSloc j x hxj).1
      have h2 := (hSloc k x hxk).2
      have hle : r ^ (k + 1) ≤ r ^ (j + 2) := pow_le_pow_of_le_one hrpos.le hr1.le (by omega)
      have : u k * M ≤ r ^ (j + 1) * (r * M) := by
        simp only [hu]
        calc r ^ (k + 1) * M ≤ r ^ (j + 2) * M := mul_le_mul_of_nonneg_right hle hMpos.le
          _ = r ^ (j + 1) * (r * M) := by ring
      have hjpos : 0 < r ^ (j + 1) := pow_pos hrpos _
      have : r ^ (j + 1) * (r * M) < u j * δ := by
        rw [hrM]; simp only [hu]; nlinarith
      linarith
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key j k h
    · exact (key k j h).symm
  -- lower bound of the measure of each `S j`
  set m : ENNReal := min (ν A) (ν B) with hm
  have hm0 : m ≠ 0 := by
    exact (lt_min hApos hBpos).ne'

  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top ν A) (min_le_left _ _)
  have hlow : ∀ j, m ≤ ν (S j) := by
    intro j
    have hs : 0 < 1 - u j := by linarith [hu1 j]
    have key := hν A B hA hB (1 - u j) (u j) hs (hu0 j) (by ring)
    refine le_trans ?_ key
    calc m = m ^ (1 - u j) * m ^ (u j) := by
          rw [← ENNReal.rpow_add _ _ hm0 hmtop]; simp
      _ ≤ ν A ^ (1 - u j) * ν B ^ (u j) :=
          mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) hs.le)
            (ENNReal.rpow_le_rpow (min_le_right _ _) (hu0 j).le)
  have hsum : ν (⋃ j, S j) = ∑' j, ν (S j) :=
    measure_iUnion hdisj (fun j => (hSc j).measurableSet)
  have htop : ∑' j : ℕ, ν (S j) = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ENNReal) = ∑' _ : ℕ, m := (ENNReal.tsum_const_eq_top_of_ne_zero hm0).symm
      _ ≤ ∑' j, ν (S j) := ENNReal.tsum_le_tsum hlow
  have : ν (⋃ j, S j) ≠ ⊤ := measure_ne_top ν _
  rw [hsum, htop] at this
  exact this rfl

/-- A hyperplane of positive measure carries the whole (finite) measure. -/
theorem IsLogConcaveMeasure.hyperplane_null {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν]
    (hν : IsLogConcaveMeasure ν) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hpos : 0 < ν {x | ℓ x = c}) : ν {x | ℓ x ≠ c} = 0 := by
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  by_contra hne
  -- pieces `{c + 1/(k+1) ≤ ℓ}` and `{ℓ ≤ c - 1/(k+1)}`
  have hU : {x | ℓ x ≠ c} =
      ⋃ k : ℕ, ({x | c + 1 / ((k : ℝ) + 1) ≤ ℓ x} ∪ {x | ℓ x ≤ c - 1 / ((k : ℝ) + 1)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne hx with h | h
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨k, Or.inr (by linarith)⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨k, Or.inl (by linarith)⟩
    · rintro ⟨k, h | h⟩ <;> intro hx <;>
        · have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith
  have hk : ∃ k : ℕ, ν ({x | c + 1 / ((k : ℝ) + 1) ≤ ℓ x} ∪ {x | ℓ x ≤ c - 1 / ((k : ℝ) + 1)}) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by rw [hU]; exact measure_iUnion_null hall)
  obtain ⟨k, hk⟩ := hk
  have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hcl1 : IsClosed {x : Fin n → ℝ | c + δ ≤ ℓ x} := isClosed_le continuous_const hℓ
  have hcl2 : IsClosed {x : Fin n → ℝ | ℓ x ≤ c - δ} := isClosed_le hℓ continuous_const
  by_cases h1 : ν {x | c + δ ≤ ℓ x} = 0
  · have h2 : ν {x | ℓ x ≤ c - δ} ≠ 0 := by
      intro h2
      exact hk (measure_union_null h1 h2)
    obtain ⟨B, hBsub, hB, hBpos⟩ := exists_isCompact_pos hcl2 (pos_iff_ne_zero.2 h2)
    refine hν.hyperplane_aux (-ℓ) (-c) δ hδ ?_ B hB hBpos ?_
    · have : {x | (-ℓ) x = -c} = {x | ℓ x = c} := by
        ext x; simp [neg_inj]
      rw [this]; exact hpos
    · intro x hx
      have := hBsub hx
      simp only [Set.mem_ofPred_eq] at this
      simp only [LinearMap.neg_apply]
      linarith
  · obtain ⟨B, hBsub, hB, hBpos⟩ := exists_isCompact_pos hcl1 (pos_iff_ne_zero.2 h1)
    exact hν.hyperplane_aux ℓ c δ hδ hpos B hB hBpos hBsub

/-- A convex combination of points within `δ` of `a`, `b` is within `δ` of the combination. -/
theorem convex_comb_mem_closedBall {n : ℕ} {a b a' b' : Fin n → ℝ} {s t δ : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hst : s + t = 1) (ha : a' ∈ Metric.closedBall a δ)
    (hb : b' ∈ Metric.closedBall b δ) :
    s • a' + t • b' ∈ Metric.closedBall (s • a + t • b) δ := by
  rw [mem_closedBall_iff_norm] at ha hb ⊢
  have h : s • a' + t • b' - (s • a + t • b) = s • (a' - a) + t • (b' - b) := by
    simp only [smul_sub]; abel
  rw [h]
  calc ‖s • (a' - a) + t • (b' - b)‖ ≤ ‖s • (a' - a)‖ + ‖t • (b' - b)‖ := norm_add_le _ _
    _ = s * ‖a' - a‖ + t * ‖b' - b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
    _ ≤ s * δ + t * δ := by gcongr
    _ = δ := by rw [← add_mul, hst, one_mul]

/-- The thickened Borell inequality for a limit `ν` of log-concave probability measures along an
ultrafilter: for compact `A, B`, `s, t > 0` with `s + t = 1` and `δ > 0`,
`ν(A_δ)^s ν(B_δ)^t ≤ ν(cthickening δ (s • A + t • B))`, where `A_δ` is the open `δ`-thickening. -/
theorem thickened_inequality_of_ultrafilter {n : ℕ} (ν : ProbabilityMeasure (Fin n → ℝ))
    (F : Ultrafilter (ProbabilityMeasure (Fin n → ℝ))) (hlim : (F : Filter (ProbabilityMeasure (Fin n → ℝ))) ≤ nhds ν)
    (hT : ∀ᶠ μ : ProbabilityMeasure (Fin n → ℝ) in (F : Filter (ProbabilityMeasure (Fin n → ℝ))), IsLogConcaveMeasure (μ : Measure (Fin n → ℝ)))
    {A B : Set (Fin n → ℝ)} (hA : IsCompact A) (hB : IsCompact B) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hst : s + t = 1) {δ : ℝ} (hδ : 0 < δ) :
    (ν : Measure (Fin n → ℝ)) (Metric.thickening δ A) ^ s *
        (ν : Measure (Fin n → ℝ)) (Metric.thickening δ B) ^ t ≤
      (ν : Measure (Fin n → ℝ)) (Metric.cthickening δ (s • A + t • B)) := by
  have hex : ∀ f : ProbabilityMeasure (Fin n → ℝ) → ENNReal, ∃ a, Filter.Tendsto f (F : Filter (ProbabilityMeasure (Fin n → ℝ))) (nhds a) := by
    intro f
    obtain ⟨c, -, h'⟩ := isCompact_univ.ultrafilter_le_nhds (F.map f)
      (by rw [Filter.le_principal_iff]; exact Filter.univ_mem)
    exact ⟨c, by simpa [Filter.Tendsto] using h'⟩
  have htend : Filter.Tendsto id (F : Filter (ProbabilityMeasure (Fin n → ℝ))) (nhds ν) := Filter.tendsto_id'.2 hlim
  set fA : ProbabilityMeasure (Fin n → ℝ) → ENNReal := fun μ => (μ : Measure _) (Metric.thickening δ A)
  set fB : ProbabilityMeasure (Fin n → ℝ) → ENNReal := fun μ => (μ : Measure _) (Metric.thickening δ B)
  set fC : ProbabilityMeasure (Fin n → ℝ) → ENNReal :=
    fun μ => (μ : Measure _) (Metric.cthickening δ (s • A + t • B))
  obtain ⟨a, ha⟩ := hex fA
  obtain ⟨b, hb⟩ := hex fB
  obtain ⟨c, hc⟩ := hex fC
  have hAle : (ν : Measure _) (Metric.thickening δ A) ≤ a := by
    have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := (F : Filter (ProbabilityMeasure (Fin n → ℝ))))
      (μs := fun μ => μ) htend (Metric.isOpen_thickening (δ := δ) (E := A))
    rwa [ha.liminf_eq] at this
  have hBle : (ν : Measure _) (Metric.thickening δ B) ≤ b := by
    have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (L := (F : Filter (ProbabilityMeasure (Fin n → ℝ))))
      (μs := fun μ => μ) htend (Metric.isOpen_thickening (δ := δ) (E := B))
    rwa [hb.liminf_eq] at this
  have hCle : c ≤ (ν : Measure _) (Metric.cthickening δ (s • A + t • B)) := by
    have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (L := (F : Filter (ProbabilityMeasure (Fin n → ℝ))))
      (μs := fun μ => μ) htend (Metric.isClosed_cthickening (δ := δ) (E := s • A + t • B))
    rwa [hc.limsup_eq] at this
  have ha1 : a ≤ 1 := le_of_tendsto ha (Filter.Eventually.of_forall fun μ => prob_le_one)
  have hb1 : b ≤ 1 := le_of_tendsto hb (Filter.Eventually.of_forall fun μ => prob_le_one)
  have hprod : Filter.Tendsto (fun μ => fA μ ^ s * fB μ ^ t) (F : Filter (ProbabilityMeasure (Fin n → ℝ))) (nhds (a ^ s * b ^ t)) := by
    have h1 : Filter.Tendsto (fun μ => fA μ ^ s) (F : Filter (ProbabilityMeasure (Fin n → ℝ))) (nhds (a ^ s)) :=
      ((ENNReal.continuous_rpow_const (y := s)).tendsto a).comp ha
    have h2 : Filter.Tendsto (fun μ => fB μ ^ t) (F : Filter (ProbabilityMeasure (Fin n → ℝ))) (nhds (b ^ t)) :=
      ((ENNReal.continuous_rpow_const (y := t)).tendsto b).comp hb
    have hat : a ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le (ne_top_of_le_ne_top ENNReal.one_ne_top ha1)
    have hbt : b ^ t ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ht.le (ne_top_of_le_ne_top ENNReal.one_ne_top hb1)
    exact ENNReal.Tendsto.mul h1 (Or.inr hbt) h2 (Or.inr hat)
  have hev : ∀ᶠ μ in (F : Filter (ProbabilityMeasure (Fin n → ℝ))), fA μ ^ s * fB μ ^ t ≤ fC μ := by
    filter_upwards [hT] with μ hμ
    have hA' := hA.cthickening (r := δ)
    have hB' := hB.cthickening (r := δ)
    have key := hμ _ _ hA' hB' s t hs ht hst
    refine le_trans ?_ (key.trans (measure_mono ?_))
    · exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono (Metric.thickening_subset_cthickening _ _)) hs.le)
        (ENNReal.rpow_le_rpow (measure_mono (Metric.thickening_subset_cthickening _ _)) ht.le)
    · rintro x ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩
      rw [hA.cthickening_eq_biUnion_closedBall hδ.le, Set.mem_iUnion₂] at ha'
      rw [hB.cthickening_eq_biUnion_closedBall hδ.le, Set.mem_iUnion₂] at hb'
      obtain ⟨a0, ha0, ha'⟩ := ha'
      obtain ⟨b0, hb0, hb'⟩ := hb'
      exact Metric.closedBall_subset_cthickening (E := s • A + t • B)
        (x := s • a0 + t • b0) ⟨_, ⟨a0, ha0, rfl⟩, _, ⟨b0, hb0, rfl⟩, rfl⟩ δ
        (convex_comb_mem_closedBall hs ht hst ha' hb')
  have hmain : a ^ s * b ^ t ≤ c := le_of_tendsto_of_tendsto hprod hc hev
  calc (ν : Measure _) (Metric.thickening δ A) ^ s * (ν : Measure _) (Metric.thickening δ B) ^ t
      ≤ a ^ s * b ^ t :=
        mul_le_mul' (ENNReal.rpow_le_rpow hAle hs.le) (ENNReal.rpow_le_rpow hBle ht.le)
    _ ≤ c := hmain
    _ ≤ _ := hCle

/-- Log-concavity is closed under weak limits of probability measures. -/
theorem isClosed_isLogConcaveMeasure (n : ℕ) :
    IsClosed {ν : ProbabilityMeasure (Fin n → ℝ) | IsLogConcaveMeasure (ν : Measure (Fin n → ℝ))} := by
  refine isClosed_of_closure_subset (fun ν hν => ?_)
  rw [mem_closure_iff_ultrafilter] at hν
  obtain ⟨F, hT, hlim⟩ := hν
  intro A B hA hB s t hs ht hst
  have hAB : IsCompact (s • A + t • B) := (hA.smul s).add (hB.smul t)
  have hT' : ∀ᶠ μ : ProbabilityMeasure (Fin n → ℝ) in (F : Filter (ProbabilityMeasure (Fin n → ℝ))), IsLogConcaveMeasure (μ : Measure (Fin n → ℝ)) := hT
  have hlim' : Filter.Tendsto (fun r : ℝ => (ν : Measure (Fin n → ℝ)) (Metric.cthickening r (s • A + t • B)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ν : Measure (Fin n → ℝ)) (s • A + t • B))) :=
    (tendsto_measure_cthickening_of_isCompact hAB).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  refine le_trans ?_ (thickened_inequality_of_ultrafilter ν F hlim hT' hA hB hs ht hst hδ)
  exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono (Metric.self_subset_thickening hδ A)) hs.le)
    (ENNReal.rpow_le_rpow (measure_mono (Metric.self_subset_thickening hδ B)) ht.le)

/-- `lineMap p v` is a closed embedding when `v ≠ 0`. -/
theorem lineMap_isClosedEmbedding {n : ℕ} (p v : Fin n → ℝ) (hv : v ≠ 0) :
    Topology.IsClosedEmbedding (lineMap p v) := by
  have h : Topology.IsClosedEmbedding fun x : ℝ => x • v := isClosedEmbedding_smul_left hv
  exact (Homeomorph.addLeft p).isClosedEmbedding.comp h

/-- `lineMap p v` is affine: it preserves convex combinations. -/
theorem lineMap_comb {n : ℕ} (p v : Fin n → ℝ) (s t a b : ℝ) (hst : s + t = 1) :
    lineMap p v (s * a + t * b) = s • lineMap p v a + t • lineMap p v b := by
  unfold lineMap
  have : p = (s + t) • p := by rw [hst, one_smul]
  conv_lhs => rw [this]
  simp only [add_smul, smul_add, mul_smul]
  abel

/-- For `v ≠ 0`, a measure `ν₀` on `ℝ` is log-concave if and only if its pushforward
`ν₀.map (lineMap p v)` to the line through `p` with direction `v` is log-concave. -/
theorem isLogConcaveMeasure_map_lineMap_iff {n : ℕ} (p v : Fin n → ℝ) (hv : v ≠ 0)
    (ν₀ : Measure ℝ) :
    IsLogConcaveMeasure ν₀ ↔ IsLogConcaveMeasure (ν₀.map (lineMap p v)) := by
  have hce := lineMap_isClosedEmbedding p v hv
  have hme := hce.measurableEmbedding
  constructor
  · intro h A B hA hB s t hs ht hst
    have hAB : IsCompact (s • A + t • B) := (hA.smul s).add (hB.smul t)
    rw [Measure.map_apply hme.measurable hA.measurableSet,
      Measure.map_apply hme.measurable hB.measurableSet,
      Measure.map_apply hme.measurable hAB.measurableSet]
    refine (h _ _ (hce.isCompact_preimage hA) (hce.isCompact_preimage hB) s t hs ht hst).trans ?_
    refine measure_mono ?_
    rintro x ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    show lineMap p v (s • a + t • b) ∈ s • A + t • B
    rw [smul_eq_mul, smul_eq_mul, lineMap_comb p v s t a b hst]
    exact ⟨_, ⟨_, ha, rfl⟩, _, ⟨_, hb, rfl⟩, rfl⟩
  · intro h A B hA hB s t hs ht hst
    have hcont : Continuous (lineMap p v) := hce.continuous
    have hinj := hce.injective
    have hAc : IsCompact (lineMap p v '' A) := hA.image hcont
    have hBc : IsCompact (lineMap p v '' B) := hB.image hcont
    have hAB : IsCompact (s • lineMap p v '' A + t • lineMap p v '' B) :=
      (hAc.smul s).add (hBc.smul t)
    have key := h _ _ hAc hBc s t hs ht hst
    rw [Measure.map_apply hme.measurable hAc.measurableSet,
      Measure.map_apply hme.measurable hBc.measurableSet,
      Measure.map_apply hme.measurable hAB.measurableSet, Set.preimage_image_eq _ hinj,
      Set.preimage_image_eq _ hinj] at key
    refine key.trans (measure_mono ?_)
    intro τ hτ
    obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hτ'⟩ := hτ
    refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, ?_⟩
    apply hinj
    simp only [smul_eq_mul] at hτ' ⊢
    rw [lineMap_comb p v s t a b hst]
    exact hτ'

/-- Scaling a log-concave measure by a finite nonzero constant keeps it log-concave. -/
theorem IsLogConcaveMeasure.smul {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] {ν : Measure E} (hν : IsLogConcaveMeasure ν) {r : ENNReal} (hr0 : r ≠ 0)
    (hr : r ≠ ⊤) : IsLogConcaveMeasure (r • ν) := by
  intro A B hA hB s t hs ht hst
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  calc r ^ s * ν A ^ s * (r ^ t * ν B ^ t) = (r ^ s * r ^ t) * (ν A ^ s * ν B ^ t) := by ring
    _ = r * (ν A ^ s * ν B ^ t) := by
        rw [← ENNReal.rpow_add _ _ hr0 hr, hst, ENNReal.rpow_one]
    _ ≤ r * ν (s • A + t • B) := by gcongr; exact hν A B hA hB s t hs ht hst

end

end CarberyWright
end
end Gaussian
