import PCP.MRTwoQuery.BipartiteExpanders
import Probability.Events.Averaging
import PCP.Composition.PaperSoundness
import PCP.DinurHarsha.DegreeReduction

/-!
# Section 13: right-degree reduction

The right-degree reduction of Section 13 of Moshkovitz–Raz (MR), "Two Query PCP with
Sub-Constant Error", which proves Lemma 8.5: every right vertex `b` of a reader graph is
replaced by a cloud of `deg(b)` copies, joined to the incoming edges by a Lemma 5.3 bipartite
expander, so that the new graph is right-regular of degree `T(Δ)`.

Lemma 8.5 is stated here for a Lemma 5.3 expander family (`BipartiteExpanderFamily`), not for an
arbitrary numeric `RightDegreeReductionProfile`: the Section 13 proof uses the expander graphs
themselves, not only the numbers `α, T`.  The numeric profile `toRightDegreeReductionProfile`
is what the parameter bounds of the later sections use, and every Lemma 8.5 theorem below takes
the expander family as input.

The reader variants are those of the paper: RM-LR and RM-LPR are Reed-Muller left readers and
left point readers, RM-RR and RM-RPR are Reed-Muller right readers and right point readers, and
RM◇Had-LR is the left reader on the composed Reed-Muller/Hadamard domain.

The file contains:

* Proposition 13.1, the uncovered-label expander-mixing estimate
  (`section13_prop131_uncoveredEventProb_le`);
* the reduced graph `section13ReducedComposableGraph` and its degree and size counts;
* Propositions 13.2 / 13.4 / 13.6 / 13.8, the satisfaction/read identity for the
  reduced graph;
* Lemmas 13.3 / 13.5 / 13.7 / 13.9, the list-decoding property of the reduced readers
  (`section13_listDecodingLift`, `section13_profileListDecodingLift`); and
* the five parts of Lemma 8.5, part (1) in two forms (`section13_rmLRRightDegreeReduction`,
  `section13_rmLRMaxDegreeRightDegreeReduction`, `section13_rmHadRightDegreeReduction`,
  `section13_rmLPRRightDegreeReduction`, `section13_rmRRRightDegreeReduction`,
  `section13_rmRPRRightDegreeReduction`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open scoped BigOperators
open PCP.Dinur.ConstraintGraph

namespace BipartiteExpanderFamily

/-- The numeric right-degree-reduction profile supplied by a Lemma 5.3 expander family. -/
def toRightDegreeReductionProfile (family : BipartiteExpanderFamily) :
    RightDegreeReductionProfile where
  alpha := family.alpha
  alpha_lt_one := family.alpha_lt_one
  T := family.T
  T_pos := family.T_pos
  T_theta_linear := family.T_theta_linear

@[simp]
theorem toRightDegreeReductionProfile_alpha (family : BipartiteExpanderFamily) :
    family.toRightDegreeReductionProfile.alpha = family.alpha :=
  rfl

@[simp]
theorem toRightDegreeReductionProfile_T (family : BipartiteExpanderFamily) :
    family.toRightDegreeReductionProfile.T = family.T :=
  rfl

end BipartiteExpanderFamily

/-! ## Lemma 8.5 quality and structural parameters -/

/-- Lemma 8.5's transformed list-bound profile:
`l_max*(δ) = (1/δ) · l_max(δ^2)`. -/
def rightDegreeReductionListBound (q : LDRCQuality) : ListBoundProfile where
  bound := fun δ => rightDegreeReductionListMax q.listMax.bound δ
  positive := by
    intro δ hδ0 hδ1
    rw [rightDegreeReductionListMax]
    have hsq0 : (0 : ℝ) < δ ^ (2 : ℕ) := by positivity
    have hsq1 : δ ^ (2 : ℕ) < 1 := by nlinarith
    exact mul_pos (by positivity) (q.listMax.positive (δ ^ (2 : ℕ)) hsq0 hsq1)
  decreasing := by
    intro δ₁ δ₂ hδ₁0 hδ₁₂ hδ₂1
    rw [rightDegreeReductionListMax, rightDegreeReductionListMax]
    have hδ₂0 : (0 : ℝ) < δ₂ := lt_of_lt_of_le hδ₁0 hδ₁₂
    have hsq₁0 : (0 : ℝ) < δ₁ ^ (2 : ℕ) := by positivity
    have hsq₂1 : δ₂ ^ (2 : ℕ) < 1 := by nlinarith
    have hsq₁₂ : δ₁ ^ (2 : ℕ) ≤ δ₂ ^ (2 : ℕ) := by nlinarith
    have hlist := q.listMax.decreasing hsq₁0 hsq₁₂ hsq₂1
    have hpos := q.listMax.positive (δ₂ ^ (2 : ℕ)) (by positivity) hsq₂1
    have hinv : (1 : ℝ) / δ₂ ≤ 1 / δ₁ :=
      div_le_div_of_nonneg_left (by norm_num) hδ₁0 hδ₁₂
    calc
      (1 / δ₂) * q.listMax.bound (δ₂ ^ (2 : ℕ))
          ≤ (1 / δ₁) * q.listMax.bound (δ₂ ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hinv (le_of_lt hpos)
      _ ≤ (1 / δ₁) * q.listMax.bound (δ₁ ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left hlist (by positivity)

/-- Lemma 8.5's transformed reader quality. -/
def rightDegreeReductionQuality
    (profile : RightDegreeReductionProfile) (Delta : ℕ)
    (q : LDRCQuality)
    (hlt : rightDegreeReductionDeltaMin profile Delta q.deltaMin < 1) :
    LDRCQuality where
  deltaMin := rightDegreeReductionDeltaMin profile Delta q.deltaMin
  listMax := rightDegreeReductionListBound q
  deltaMin_pos := by
    unfold rightDegreeReductionDeltaMin
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr q.deltaMin_pos) (le_max_left _ _)
  deltaMin_lt_one := hlt

/-- `rightDegreeReductionQuality` is congruent in the original reader quality. -/
theorem rightDegreeReductionQuality_congr
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {q1 q2 : LDRCQuality}
    (h1 : rightDegreeReductionDeltaMin profile Delta q1.deltaMin < 1)
    (h2 : rightDegreeReductionDeltaMin profile Delta q2.deltaMin < 1)
    (hq : q1 = q2) :
    rightDegreeReductionQuality profile Delta q1 h1 =
      rightDegreeReductionQuality profile Delta q2 h2 := by
  subst hq
  rfl

/-- Section 13's edge-reader structural parameters after right-degree reduction. -/
def rightDegreeReducedEdgeParams
    (profile : RightDegreeReductionProfile) (Delta : ℕ)
    (params : EdgeReaderStructuralParameters) :
    EdgeReaderStructuralParameters where
  size := (profile.T Delta + 1) * params.size
  block := params.block
  degLeft := profile.T Delta * params.degLeft
  degRight := profile.T Delta
  size_pos := Nat.mul_pos (Nat.succ_pos _) params.size_pos
  degLeft_pos := Nat.mul_pos (profile.T_pos Delta) params.degLeft_pos
  degRight_pos := profile.T_pos Delta

/-- Section 13's RM-reader structural parameters after right-degree reduction. -/
def rightDegreeReducedRMParams
    (profile : RightDegreeReductionProfile) (Delta : ℕ)
    (params : RMReaderStructuralParameters) :
    RMReaderStructuralParameters where
  size := (profile.T Delta + 1) * params.size
  block := params.block
  degLeft := profile.T Delta * params.degLeft
  degRight := profile.T Delta
  depth := params.depth
  size_pos := Nat.mul_pos (Nat.succ_pos _) params.size_pos
  degLeft_pos := Nat.mul_pos (profile.T_pos Delta) params.degLeft_pos
  degRight_pos := profile.T_pos Delta

/-- The Section 13 parameter-size expression is `O(Δ · size)` using `T(Δ)=Θ(Δ)`. -/
theorem rightDegreeReducedEdgeParams_size_bound
    (profile : RightDegreeReductionProfile) {Delta : ℕ}
    (hDelta : 1 ≤ Delta) (params : EdgeReaderStructuralParameters) :
    ∃ C : ℝ, 0 < C ∧
      (((rightDegreeReducedEdgeParams profile Delta params).size : ℕ) : ℝ) ≤
        C * (Delta : ℝ) * (params.size : ℝ) ∧
      C ≤ rightDegreeReductionSizeConst profile := by
  obtain ⟨hc, hC, hlin⟩ := profile.T_theta_linear.choose_spec.choose_spec
  set C : ℝ := profile.T_theta_linear.choose_spec.choose with hCdef
  refine ⟨C + 1, by linarith, ?_, ?_⟩
  · have hT := (hlin Delta hDelta).2
    have hDelta_real : (1 : ℝ) ≤ (Delta : ℝ) := by exact_mod_cast hDelta
    have hsize_nonneg : (0 : ℝ) ≤ (params.size : ℝ) := by positivity
    have hfactor :
        ((profile.T Delta + 1 : ℕ) : ℝ) ≤ (C + 1) * (Delta : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      calc
        ((profile.T Delta : ℕ) : ℝ) + 1
            ≤ C * (Delta : ℝ) + 1 := by linarith
        _ ≤ C * (Delta : ℝ) + (Delta : ℝ) := by linarith
        _ = (C + 1) * (Delta : ℝ) := by ring
    dsimp [rightDegreeReducedEdgeParams]
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hfactor hsize_nonneg
  · have heq : rightDegreeReductionSizeConst profile = C + 1 := by
      simp only [rightDegreeReductionSizeConst, ← hCdef]
    exact le_of_eq heq.symm

/-- The RM-reader version of the Section 13 parameter-size bound. -/
theorem rightDegreeReducedRMParams_size_bound
    (profile : RightDegreeReductionProfile) {Delta : ℕ}
    (hDelta : 1 ≤ Delta) (params : RMReaderStructuralParameters) :
    ∃ C : ℝ, 0 < C ∧
      (((rightDegreeReducedRMParams profile Delta params).size : ℕ) : ℝ) ≤
        C * (Delta : ℝ) * (params.size : ℝ) ∧
      C ≤ rightDegreeReductionSizeConst profile := by
  obtain ⟨hc, hC, hlin⟩ := profile.T_theta_linear.choose_spec.choose_spec
  set C : ℝ := profile.T_theta_linear.choose_spec.choose with hCdef
  refine ⟨C + 1, by linarith, ?_, ?_⟩
  · have hT := (hlin Delta hDelta).2
    have hDelta_real : (1 : ℝ) ≤ (Delta : ℝ) := by exact_mod_cast hDelta
    have hsize_nonneg : (0 : ℝ) ≤ (params.size : ℝ) := by positivity
    have hfactor :
        ((profile.T Delta + 1 : ℕ) : ℝ) ≤ (C + 1) * (Delta : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      calc
        ((profile.T Delta : ℕ) : ℝ) + 1
            ≤ C * (Delta : ℝ) + 1 := by linarith
        _ ≤ C * (Delta : ℝ) + (Delta : ℝ) := by linarith
        _ = (C + 1) * (Delta : ℝ) := by ring
    dsimp [rightDegreeReducedRMParams]
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hfactor hsize_nonneg
  · have heq : rightDegreeReductionSizeConst profile = C + 1 := by
      simp only [rightDegreeReductionSizeConst, ← hCdef]
    exact le_of_eq heq.symm

/-! ## Proposition 13.1 analytic expander core -/

/-- Embed a subset of the left side `[n]` into the vertex set `Fin n ⊕ Fin n` of the expander. -/
def section13LeftSet {n : ℕ} (X : Finset (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  X.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Embed a subset of the right side `[n]` into the vertex set `Fin n ⊕ Fin n` of the expander. -/
def section13RightSet {n : ℕ} (Y : Finset (Fin n)) : Finset (Fin n ⊕ Fin n) :=
  Y.map ⟨Sum.inr, Sum.inr_injective⟩

theorem section13_prop131_single_label_bound
    {n degree : ℕ} {alpha : ℝ} (H : BipartiteExpander n degree alpha)
    (X Y : Finset (Fin n)) :
    ((edgeCountBetween H.graph (section13LeftSet X) (section13RightSet Y) : ℕ) : ℝ) /
        ((degree : ℝ) * (n : ℝ)) ≤
      ((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ)) +
        Real.rpow (degree : ℝ) (-(1 - alpha)) *
          Real.sqrt (((X.card : ℝ) / (n : ℝ)) * ((Y.card : ℝ) / (n : ℝ))) := by
  have hmix := H.mixing X Y
  have hupper := (abs_le.mp hmix).2
  unfold section13LeftSet section13RightSet
  linarith

/--
Proposition 13.1, analytic expander-sum core.

For one original right vertex `b`, the paper has sets `X_{b,σ}` of incoming
edge-indices voting for `σ` and `Y_{b,σ}` of copies carrying `σ`.  The hypotheses
`hXsum` and `hYsum` are the normalized disjointness bounds
`∑σ |X_{b,σ}|/Δ(b) ≤ 1` and `∑σ |Y_{b,σ}|/Δ(b) ≤ 1`; `hYsmall` is the uncovered
condition `|Y_{b,σ}|/Δ(b) ≤ δ`; and `htau` is the paper threshold
`1/T(Δ)^(1-α) ≤ δ`.

The conclusion is the fixed-`b` bound
`∑σ |E(X_{b,σ},Y_{b,σ})| / (T(Δ)·Δ(b)) ≤ 2δ`.  The blown-up graph and the instantiation of
these finite sets from the reader labels come below.
-/
theorem section13_prop131_analyticCore
    {ι : Type*} {n degree : ℕ} {alpha δ : ℝ}
    (H : BipartiteExpander n degree alpha) (S : Finset ι)
    (X Y : ι → Finset (Fin n))
    (hXsum : (∑ σ ∈ S, ((X σ).card : ℝ) / (n : ℝ)) ≤ 1)
    (hYsum : (∑ σ ∈ S, ((Y σ).card : ℝ) / (n : ℝ)) ≤ 1)
    (hYsmall : ∀ σ ∈ S, ((Y σ).card : ℝ) / (n : ℝ) ≤ δ)
    (htau : Real.rpow (degree : ℝ) (-(1 - alpha)) ≤ δ)
    (hδ_nonneg : 0 ≤ δ) :
    (∑ σ ∈ S,
        ((edgeCountBetween H.graph (section13LeftSet (X σ)) (section13RightSet (Y σ)) :
          ℕ) : ℝ) / ((degree : ℝ) * (n : ℝ))) ≤ 2 * δ := by
  classical
  set x : ι → ℝ := fun σ => ((X σ).card : ℝ) / (n : ℝ) with hx
  set y : ι → ℝ := fun σ => ((Y σ).card : ℝ) / (n : ℝ) with hy
  set τ : ℝ := Real.rpow (degree : ℝ) (-(1 - alpha)) with hτ
  have hx_nonneg : ∀ σ ∈ S, 0 ≤ x σ := by
    intro σ hσ
    rw [hx]
    exact div_nonneg (by positivity) (by exact_mod_cast Nat.zero_le n)
  have hy_nonneg : ∀ σ ∈ S, 0 ≤ y σ := by
    intro σ hσ
    rw [hy]
    exact div_nonneg (by positivity) (by exact_mod_cast Nat.zero_le n)
  have hτ_nonneg : 0 ≤ τ := by
    rw [hτ]
    exact Real.rpow_nonneg (by exact_mod_cast Nat.zero_le degree) _
  have hmix_sum :
      (∑ σ ∈ S,
        ((edgeCountBetween H.graph (section13LeftSet (X σ)) (section13RightSet (Y σ)) :
          ℕ) : ℝ) / ((degree : ℝ) * (n : ℝ))) ≤
        (∑ σ ∈ S, x σ * y σ) +
          τ * (∑ σ ∈ S, Real.sqrt (x σ * y σ)) := by
    calc
      (∑ σ ∈ S,
        ((edgeCountBetween H.graph (section13LeftSet (X σ)) (section13RightSet (Y σ)) :
          ℕ) : ℝ) / ((degree : ℝ) * (n : ℝ)))
          ≤ ∑ σ ∈ S, (x σ * y σ + τ * Real.sqrt (x σ * y σ)) := by
            refine Finset.sum_le_sum ?_
            intro σ hσ
            rw [hx, hy, hτ]
            exact section13_prop131_single_label_bound H (X σ) (Y σ)
      _ = (∑ σ ∈ S, x σ * y σ) +
          τ * (∑ σ ∈ S, Real.sqrt (x σ * y σ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hxy_sum_le : (∑ σ ∈ S, x σ * y σ) ≤ δ := by
    calc
      (∑ σ ∈ S, x σ * y σ) ≤ ∑ σ ∈ S, x σ * δ := by
        refine Finset.sum_le_sum ?_
        intro σ hσ
        exact mul_le_mul_of_nonneg_left
          (by
            rw [hy]
            exact hYsmall σ hσ)
          (hx_nonneg σ hσ)
      _ = (∑ σ ∈ S, x σ) * δ := by
        rw [Finset.sum_mul]
      _ = δ * (∑ σ ∈ S, x σ) := by
        ring
      _ ≤ δ * 1 := by
        exact mul_le_mul_of_nonneg_left (by simpa [hx] using hXsum) hδ_nonneg
      _ = δ := by ring
  have hsqrt_sum_le_one : (∑ σ ∈ S, Real.sqrt (x σ * y σ)) ≤ 1 := by
    have hcs := PCP.DinurHarsha.sum_sqrt_mul_le_sqrt_sum_mul_sqrt_sum
      S x y hx_nonneg hy_nonneg
    have hxsum_nonneg : 0 ≤ ∑ σ ∈ S, x σ := Finset.sum_nonneg hx_nonneg
    have hysum_nonneg : 0 ≤ ∑ σ ∈ S, y σ := Finset.sum_nonneg hy_nonneg
    have hxroot : Real.sqrt (∑ σ ∈ S, x σ) ≤ 1 := by
      calc Real.sqrt (∑ σ ∈ S, x σ)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by simpa [hx] using hXsum)
        _ = 1 := Real.sqrt_one
    have hyroot : Real.sqrt (∑ σ ∈ S, y σ) ≤ 1 := by
      calc Real.sqrt (∑ σ ∈ S, y σ)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by simpa [hy] using hYsum)
        _ = 1 := Real.sqrt_one
    have hroot_nonneg : 0 ≤ Real.sqrt (∑ σ ∈ S, x σ) := Real.sqrt_nonneg _
    calc
      (∑ σ ∈ S, Real.sqrt (x σ * y σ))
          ≤ Real.sqrt (∑ σ ∈ S, x σ) * Real.sqrt (∑ σ ∈ S, y σ) := hcs
      _ ≤ Real.sqrt (∑ σ ∈ S, x σ) * 1 :=
          mul_le_mul_of_nonneg_left hyroot hroot_nonneg
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right hxroot (by norm_num)
      _ = 1 := by ring
  have hτ_sqrt_le : τ * (∑ σ ∈ S, Real.sqrt (x σ * y σ)) ≤ δ := by
    calc
      τ * (∑ σ ∈ S, Real.sqrt (x σ * y σ)) ≤ τ * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_sum_le_one hτ_nonneg
      _ = τ := by ring
      _ ≤ δ := by simpa [hτ] using htau
  linarith

/-- The normalized bad-edge contribution for one original right vertex `b`.

In the paper's Proposition 13.1 notation this is
`∑σ |E(X_{b,σ},Y_{b,σ})| / (T(Δ)·Δ(b))`. -/
def section13FiberBadMass
    {ι : Type*} {n degree : ℕ} {alpha : ℝ}
    (H : BipartiteExpander n degree alpha) (S : Finset ι)
    (X Y : ι → Finset (Fin n)) : ℝ :=
  ∑ σ ∈ S,
    ((edgeCountBetween H.graph (section13LeftSet (X σ)) (section13RightSet (Y σ)) :
      ℕ) : ℝ) / ((degree : ℝ) * (n : ℝ))

/-- The weighted sum of the fixed-`b` Proposition 13.1 bad masses. -/
def section13WeightedBadMass
    {β ι : Type*} [Fintype β] {n degree : β → ℕ} {alpha : ℝ}
    (H : ∀ b : β, BipartiteExpander (n b) (degree b) alpha)
    (weight : β → ℝ) (S : β → Finset ι)
    (X Y : ∀ b : β, ι → Finset (Fin (n b))) : ℝ :=
  ∑ b, weight b * section13FiberBadMass (H b) (S b) (X b) (Y b)

/-! ### Fiber partitions for Proposition 13.1 -/

/--
The fiber of a label assignment on a Section-13 right-vertex cloud.

In the paper's notation this is the finite set of cloud indices carrying label
`σ`, e.g. `X_{b,σ}` or `Y_{b,σ}` after fixing `b`.
-/
def section13CloudFiber {n : ℕ} {ι : Type*} [DecidableEq ι]
    (label : Fin n → ι) (σ : ι) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => label i = σ)

/-- Relabeling a finite cloud by an equivalence preserves each label-fiber size. -/
theorem section13CloudFiber_card_comp_equiv
    {n m : ℕ} {ι : Type*} [DecidableEq ι]
    (e : Fin n ≃ Fin m) (label : Fin m → ι) (σ : ι) :
    (section13CloudFiber (fun i : Fin n => label (e i)) σ).card =
      (section13CloudFiber label σ).card := by
  classical
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simpa [section13CloudFiber] using hi
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, ?_⟩
    · simpa [section13CloudFiber] using hj
    · simp

/-- The labels that actually appear on a Section-13 right-vertex cloud. -/
def section13CloudSupport {n : ℕ} {ι : Type*} [DecidableEq ι]
    (label : Fin n → ι) : Finset ι :=
  (Finset.univ : Finset (Fin n)).image label

/--
The appearing label fibers partition the whole cloud.

This is the finite counting behind the Proposition 13.1 hypotheses
`∑σ |X_{b,σ}|/Δ(b) ≤ 1` and `∑σ |Y_{b,σ}|/Δ(b) ≤ 1`.
-/
theorem section13CloudFiber_support_sum_card
    {n : ℕ} {ι : Type*} [DecidableEq ι] (label : Fin n → ι) :
    (∑ σ ∈ section13CloudSupport label, (section13CloudFiber label σ).card) = n := by
  classical
  unfold section13CloudSupport section13CloudFiber
  rw [← Finset.card_eq_sum_card_fiberwise (f := label)
      (t := (Finset.univ : Finset (Fin n)).image label)]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro i _
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/--
Normalized appearing label fibers have total mass at most `1`.

The `n = 0` case is harmless (`Fin 0` has no cloud vertices); for `n > 0` this
is equality after dividing `section13CloudFiber_support_sum_card` by `n`.
-/
theorem section13CloudFiber_support_normalized_sum_le_one
    {n : ℕ} {ι : Type*} [DecidableEq ι] (label : Fin n → ι) :
    (∑ σ ∈ section13CloudSupport label,
        ((section13CloudFiber label σ).card : ℝ) / (n : ℝ)) ≤ 1 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [section13CloudSupport, section13CloudFiber]
  · have hnpos_nat : 0 < n := Nat.pos_of_ne_zero hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
    calc
      (∑ σ ∈ section13CloudSupport label,
          ((section13CloudFiber label σ).card : ℝ) / (n : ℝ))
          = ((∑ σ ∈ section13CloudSupport label,
              (section13CloudFiber label σ).card : ℕ) : ℝ) / (n : ℝ) := by
            rw [← Finset.sum_div]
            norm_cast
      _ = (n : ℝ) / (n : ℝ) := by
            rw [section13CloudFiber_support_sum_card]
      _ = 1 := div_self (ne_of_gt hnpos)
      _ ≤ 1 := le_rfl

/--
If the ambient label type is finite, summing over all labels also partitions the
cloud; labels outside the support contribute empty fibers.
-/
theorem section13CloudFiber_univ_sum_card
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (label : Fin n → ι) :
    (∑ σ : ι, (section13CloudFiber label σ).card) = n := by
  classical
  unfold section13CloudFiber
  rw [← Finset.card_eq_sum_card_fiberwise (f := label)
      (t := (Finset.univ : Finset ι))]
  · rw [Finset.card_univ, Fintype.card_fin]
  · intro i _
    exact Finset.mem_univ (label i)

/-- Normalized label fibers over a finite ambient label type have total mass at most `1`. -/
theorem section13CloudFiber_univ_normalized_sum_le_one
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (label : Fin n → ι) :
    (∑ σ : ι, ((section13CloudFiber label σ).card : ℝ) / (n : ℝ)) ≤ 1 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [section13CloudFiber]
  · have hnpos_nat : 0 < n := Nat.pos_of_ne_zero hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
    calc
      (∑ σ : ι, ((section13CloudFiber label σ).card : ℝ) / (n : ℝ))
          = ((∑ σ : ι, (section13CloudFiber label σ).card : ℕ) : ℝ) / (n : ℝ) := by
            rw [← Finset.sum_div]
            norm_cast
      _ = (n : ℝ) / (n : ℝ) := by
            rw [section13CloudFiber_univ_sum_card]
      _ = 1 := div_self (ne_of_gt hnpos)
      _ ≤ 1 := le_rfl

/--
Any family of sub-fibers of a label partition has normalized total mass at most
one.  This gives the `X_{b,σ}` and `Y_{b,σ}` hypotheses in Proposition 13.1.
-/
theorem section13_subfibers_normalized_sum_le_one
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (label : Fin n → ι) (Z : ι → Finset (Fin n))
    (hZ : ∀ σ : ι, Z σ ⊆ section13CloudFiber label σ) :
    (∑ σ : ι, ((Z σ).card : ℝ) / (n : ℝ)) ≤ 1 := by
  classical
  calc
    (∑ σ : ι, ((Z σ).card : ℝ) / (n : ℝ))
        ≤ ∑ σ : ι, ((section13CloudFiber label σ).card : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro σ _hσ
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card (hZ σ))
            (by exact_mod_cast Nat.zero_le n)
    _ ≤ 1 := section13CloudFiber_univ_normalized_sum_le_one label

/--
Proposition 13.1, final averaging step.

After the fixed-right-vertex estimate has been proved for every original right
vertex `b`, the paper averages those estimates with weights proportional to the
number of right-degree-reduced edges in the `b`-cloud.  This theorem is that
averaging step: nonnegative weights and a positive total weight turn the
per-`b` bound `≤ 2δ` into the same bound for the global normalized bad mass.
-/
theorem section13_prop131_weightedAnalyticCore
    {β ι : Type*} [Fintype β] {n degree : β → ℕ} {alpha δ : ℝ}
    (H : ∀ b : β, BipartiteExpander (n b) (degree b) alpha)
    (weight : β → ℝ) (S : β → Finset ι)
    (X Y : ∀ b : β, ι → Finset (Fin (n b)))
    (hweight_nonneg : ∀ b : β, 0 ≤ weight b)
    (htotal_pos : 0 < ∑ b : β, weight b)
    (hXsum :
      ∀ b : β, (∑ σ ∈ S b, ((X b σ).card : ℝ) / (n b : ℝ)) ≤ 1)
    (hYsum :
      ∀ b : β, (∑ σ ∈ S b, ((Y b σ).card : ℝ) / (n b : ℝ)) ≤ 1)
    (hYsmall :
      ∀ b : β, ∀ σ ∈ S b, ((Y b σ).card : ℝ) / (n b : ℝ) ≤ δ)
    (htau :
      ∀ b : β, Real.rpow (degree b : ℝ) (-(1 - alpha)) ≤ δ)
    (hδ_nonneg : 0 ≤ δ) :
    section13WeightedBadMass H weight S X Y / (∑ b : β, weight b) ≤ 2 * δ := by
  classical
  have hfiber :
      ∀ b : β, section13FiberBadMass (H b) (S b) (X b) (Y b) ≤ 2 * δ := by
    intro b
    exact section13_prop131_analyticCore (H b) (S b) (X b) (Y b)
      (hXsum b) (hYsum b) (hYsmall b) (htau b) hδ_nonneg
  unfold section13WeightedBadMass
  rw [div_le_iff₀ htotal_pos]
  calc
    (∑ b : β, weight b * section13FiberBadMass (H b) (S b) (X b) (Y b))
        ≤ ∑ b : β, weight b * (2 * δ) := by
          refine Finset.sum_le_sum ?_
          intro b hb
          exact mul_le_mul_of_nonneg_left (hfiber b) (hweight_nonneg b)
    _ = (∑ b : β, weight b) * (2 * δ) := by
          rw [Finset.sum_mul]
    _ = 2 * δ * ∑ b : β, weight b := by ring

/--
The `1/T(Δ)^(1-α)` term of Lemma 8.5's reduced `δ_min` is exactly the
`T(Δ)^{-(1-α)}` error term required by Proposition 13.1.
-/
theorem rightDegreeReduction_tau_le_of_deltaMin_le
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin δ : ℝ}
    (hδ : rightDegreeReductionDeltaMin profile Delta deltaMin ≤ δ) :
    Real.rpow (profile.T Delta : ℝ) (-(1 - profile.alpha)) ≤ δ := by
  have hbranch :
      (1 : ℝ) / Real.rpow (profile.T Delta : ℝ) (1 - profile.alpha) ≤ δ :=
    le_trans (le_max_right _ _) hδ
  have hTpos : 0 < (profile.T Delta : ℝ) := by
    exact_mod_cast profile.T_pos Delta
  simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl] at hbranch ⊢
  rw [Real.rpow_neg (le_of_lt hTpos)]
  simpa [one_div] using hbranch

/--
The `sqrt(δ_min)` term of the reduced Section-13 threshold gives the original reader's
decoder threshold at the paper's `δ' = δ²`.
-/
theorem rightDegreeReduction_deltaMin_le_sq_of_deltaMin_le
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin δ : ℝ}
    (hmin_nonneg : 0 ≤ deltaMin)
    (hδ : rightDegreeReductionDeltaMin profile Delta deltaMin ≤ δ) :
    deltaMin ≤ δ ^ (2 : ℕ) := by
  have hsqrt : Real.sqrt deltaMin ≤ δ :=
    le_trans (le_max_left _ _) hδ
  have hsqrt_nonneg : 0 ≤ Real.sqrt deltaMin := Real.sqrt_nonneg _
  have hδ_nonneg : 0 ≤ δ := le_trans hsqrt_nonneg hsqrt
  have hsq : (Real.sqrt deltaMin) ^ (2 : ℕ) ≤ δ ^ (2 : ℕ) :=
    (sq_le_sq₀ hsqrt_nonneg hδ_nonneg).2 hsqrt
  rwa [Real.sq_sqrt hmin_nonneg] at hsq

/-- The reduced Section-13 threshold forces the list-decoding parameter `δ` positive. -/
theorem rightDegreeReduction_delta_pos_of_deltaMin_le
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin δ : ℝ}
    (hmin_pos : 0 < deltaMin)
    (hδ : rightDegreeReductionDeltaMin profile Delta deltaMin ≤ δ) :
    0 < δ := by
  have hsqrt : Real.sqrt deltaMin ≤ δ :=
    le_trans (le_max_left _ _) hδ
  exact lt_of_lt_of_le (Real.sqrt_pos.2 hmin_pos) hsqrt

/-- If `δ < 1`, then the original reader's decoder parameter `δ²` is still below `1`. -/
theorem rightDegreeReduction_sq_lt_one_of_deltaMin_le
    {profile : RightDegreeReductionProfile} {Delta : ℕ} {deltaMin δ : ℝ}
    (hδ : rightDegreeReductionDeltaMin profile Delta deltaMin ≤ δ)
    (hδ_lt : δ < 1) :
    δ ^ (2 : ℕ) < 1 := by
  have hsqrt : Real.sqrt deltaMin ≤ δ :=
    le_trans (le_max_left _ _) hδ
  have hδ_nonneg : 0 ≤ δ := le_trans (Real.sqrt_nonneg _) hsqrt
  nlinarith

/--
Proposition 13.1, analytic statement specialized to the Lemma 5.3 expander family and the
Lemma 8.5 reduced threshold.

The list-decoding proof applies it after instantiating the vote sets `X_{b,σ}`, the
uncovered-copy sets `Y_{b,σ}` and the cloud weights from the reduced reader; that reader also
supplies the normalized-disjointness and uncovered-label hypotheses.
-/
theorem section13_prop131_familyWeightedAnalyticCore
    {β ι : Type*} [Fintype β] (family : BipartiteExpanderFamily)
    {n Delta : β → ℕ} {deltaMin δ : ℝ}
    (weight : β → ℝ) (S : β → Finset ι)
    (X Y : ∀ b : β, ι → Finset (Fin (n b)))
    (hweight_nonneg : ∀ b : β, 0 ≤ weight b)
    (htotal_pos : 0 < ∑ b : β, weight b)
    (hXsum :
      ∀ b : β, (∑ σ ∈ S b, ((X b σ).card : ℝ) / (n b : ℝ)) ≤ 1)
    (hYsum :
      ∀ b : β, (∑ σ ∈ S b, ((Y b σ).card : ℝ) / (n b : ℝ)) ≤ 1)
    (hYsmall :
      ∀ b : β, ∀ σ ∈ S b, ((Y b σ).card : ℝ) / (n b : ℝ) ≤ δ)
    (hδ_threshold :
      ∀ b : β,
        rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile (Delta b) deltaMin ≤ δ)
    (hδ_nonneg : 0 ≤ δ) :
    section13WeightedBadMass (fun b : β => family.expander (n b) (Delta b))
        weight S X Y / (∑ b : β, weight b) ≤ 2 * δ := by
  refine section13_prop131_weightedAnalyticCore
    (fun b : β => family.expander (n b) (Delta b)) weight S X Y
    hweight_nonneg htotal_pos hXsum hYsum hYsmall ?_ hδ_nonneg
  intro b
  simpa [BipartiteExpanderFamily.toRightDegreeReductionProfile] using
    rightDegreeReduction_tau_le_of_deltaMin_le (hδ_threshold b)

/-! ## The Section 13 blown-up graph operation -/

/-- Incoming edges at a fixed right vertex, indexed as in Section 13. -/
def section13IncomingEdges {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (b : G.B) : Type :=
  {e : G.Edge // G.right e = b}

namespace section13IncomingEdges

variable {SigmaA SigmaB : FunctionDomain}
variable (G : ComposableConstraintGraph SigmaA SigmaB)

noncomputable instance (b : G.B) : Fintype (section13IncomingEdges G b) := by
  classical
  unfold section13IncomingEdges
  infer_instance

end section13IncomingEdges

/-- The canonical finite index of an incoming edge at `b`. -/
noncomputable def section13IncomingIndex {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (b : G.B) :
    section13IncomingEdges G b ≃ Fin (G.rightDegreeAt b) := by
  classical
  unfold ComposableConstraintGraph.rightDegreeAt section13IncomingEdges
  exact Fintype.equivFin _

/-- The new right side `B̄ = Σ b, [deg_G(b)]`. -/
def section13ReducedRight {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) : Type :=
  Σ b : G.B, Fin (G.rightDegreeAt b)

/--
The reduced edges over a fixed copy `⟨b,i⟩`.

For every original incoming edge index `j` at `b` and every expander
left-to-right multiplicity from `j` to `i`, Section 13 inserts one edge from the
same left endpoint to the copy `⟨b,i⟩`.
-/
noncomputable def section13ReducedEdgeOver {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (bi : section13ReducedRight G) : Type :=
  Sigma fun e : section13IncomingEdges G bi.1 =>
    Fin ((family.expander (G.rightDegreeAt bi.1) Delta).leftRightMultiplicity
      (section13IncomingIndex G bi.1 e) bi.2)

/-- The edge type of the Section-13 reduced graph: pairs of a copy `⟨b,i⟩` and a reduced edge
over it. -/
noncomputable def section13ReducedEdge {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) : Type :=
  Sigma fun bi : section13ReducedRight G => section13ReducedEdgeOver family Delta G bi

namespace section13ReducedEdge

variable {SigmaA SigmaB : FunctionDomain}
variable (family : BipartiteExpanderFamily) (Delta : ℕ)
variable (G : ComposableConstraintGraph SigmaA SigmaB)

noncomputable instance reducedRightFintype : Fintype (section13ReducedRight G) := by
  classical
  unfold section13ReducedRight
  infer_instance

noncomputable instance reducedEdgeOverFintype (bi : section13ReducedRight G) :
    Fintype (section13ReducedEdgeOver family Delta G bi) := by
  classical
  unfold section13ReducedEdgeOver
  infer_instance

noncomputable instance reducedEdgeFintype :
    Fintype (section13ReducedEdge family Delta G) := by
  classical
  unfold section13ReducedEdge
  infer_instance

end section13ReducedEdge

/-- The Section-13 right-degree-reduced composable constraint graph. -/
noncomputable def section13ReducedComposableGraph {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) :
    ComposableConstraintGraph SigmaA SigmaB where
  A := G.A
  B := section13ReducedRight G
  Edge := section13ReducedEdge family Delta G
  Omega := G.Omega
  fintypeA := G.fintypeA
  fintypeB := section13ReducedEdge.reducedRightFintype G
  fintypeEdge := section13ReducedEdge.reducedEdgeFintype family Delta G
  fintypeOmega := G.fintypeOmega
  decEqA := G.decEqA
  decEqB := by
    classical
    infer_instance
  left := fun e => G.left e.2.1.1
  right := fun e => e.1
  sat := G.sat
  label := fun e => G.label e.2.1.1
  proj := G.proj

@[simp]
theorem section13ReducedComposableGraph_left {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (e : section13ReducedEdge family Delta G) :
    (section13ReducedComposableGraph family Delta G).left e = G.left e.2.1.1 :=
  rfl

@[simp]
theorem section13ReducedComposableGraph_right {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (e : section13ReducedEdge family Delta G) :
    (section13ReducedComposableGraph family Delta G).right e = e.1 :=
  rfl

@[simp]
theorem section13ReducedComposableGraph_label {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (e : section13ReducedEdge family Delta G) :
    (section13ReducedComposableGraph family Delta G).label e = G.label e.2.1.1 :=
  rfl

/--
Propositions 13.2/13.4/13.6/13.8, satisfaction part:
a reduced edge is satisfied exactly when its corresponding original edge is
satisfied, provided the copied right label agrees with the original right
assignment at that edge's right endpoint.
-/
theorem section13ReducedComposableGraph_satisfies_iff {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CA : G.A → SigmaA.Decoded) (CB : G.B → SigmaB.Decoded)
    (CBbar : section13ReducedRight G → SigmaB.Decoded)
    (e : section13ReducedEdge family Delta G)
    (hCB : CB e.1.1 = CBbar e.1) :
    (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder CA CBbar e ↔
      G.SatisfiesEdgeUnder CA CB e.2.1.1 := by
  rcases e with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
  cases hright
  simp [ComposableConstraintGraph.SatisfiesEdgeUnder,
    ComposableConstraintGraph.SatisfiesEdge, section13ReducedComposableGraph, hCB]

/-- The right-label vote of an incoming edge index at a fixed original right vertex. -/
noncomputable def section13IncomingVoteLabel {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (CA : G.A → SigmaA.Decoded)
    (b : G.B) (j : Fin (G.rightDegreeAt b)) : SigmaB.Decoded :=
  let e := ((section13IncomingIndex G b).symm j).1
  G.proj (G.left e) (CA (G.left e)) (G.label e)

/-- Whether an incoming edge index has a satisfied left endpoint under `CA`. -/
def section13IncomingVoteSat {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (CA : G.A → SigmaA.Decoded)
    (b : G.B) (j : Fin (G.rightDegreeAt b)) : Prop :=
  let e := ((section13IncomingIndex G b).symm j).1
  G.sat (G.left e) (CA (G.left e))

/--
The `X_{b,σ}` vote fiber from Proposition 13.1: incoming
edge indices at `b` whose left constraint is satisfied and whose projection
votes for the right label `σ`.
-/
noncomputable def section13VoteFiber {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (CA : G.A → SigmaA.Decoded)
    (b : G.B) (σ : SigmaB.Decoded) : Finset (Fin (G.rightDegreeAt b)) := by
  classical
  exact (Finset.univ : Finset (Fin (G.rightDegreeAt b))).filter
    (fun j => section13IncomingVoteSat G CA b j ∧
      section13IncomingVoteLabel G CA b j = σ)

/-- The vote fibers are sub-fibers of the incoming-edge projection label map. -/
theorem section13VoteFiber_subset_cloudFiber {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (CA : G.A → SigmaA.Decoded)
    (b : G.B) (σ : SigmaB.Decoded) :
    section13VoteFiber G CA b σ ⊆
      section13CloudFiber (section13IncomingVoteLabel G CA b) σ := by
  classical
  intro j hj
  exact Finset.mem_filter.2
    ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2.2⟩

/-- The `X_{b,σ}` vote fibers have total normalized mass at most one. -/
theorem section13VoteFiber_normalized_sum_le_one {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (CA : G.A → SigmaA.Decoded)
    (b : G.B) :
    (∑ σ : SigmaB.Decoded,
        ((section13VoteFiber G CA b σ).card : ℝ) / (G.rightDegreeAt b : ℝ)) ≤ 1 := by
  classical
  exact section13_subfibers_normalized_sum_le_one
    (section13IncomingVoteLabel G CA b)
    (section13VoteFiber G CA b)
    (section13VoteFiber_subset_cloudFiber G CA b)

/-- The number of reduced edges over a fixed copy `⟨b,i⟩` is `T(Δ)`. -/
theorem section13ReducedEdgeOver_card {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (bi : section13ReducedRight G) :
    Fintype.card (section13ReducedEdgeOver family Delta G bi) = family.T Delta := by
  classical
  unfold section13ReducedEdgeOver
  change Fintype.card (Sigma fun e : section13IncomingEdges G bi.1 =>
      Fin ((family.expander (G.rightDegreeAt bi.1) Delta).leftRightMultiplicity
        (section13IncomingIndex G bi.1 e) bi.2)) = family.T Delta
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum :=
    (family.expander (G.rightDegreeAt bi.1) Delta).rightMultiplicity_sum bi.2
  have hindex := Fintype.sum_equiv (section13IncomingIndex G bi.1)
    (fun e : section13IncomingEdges G bi.1 =>
      (family.expander (G.rightDegreeAt bi.1) Delta).leftRightMultiplicity
        (section13IncomingIndex G bi.1 e) bi.2)
    (fun j : Fin (G.rightDegreeAt bi.1) =>
      (family.expander (G.rightDegreeAt bi.1) Delta).leftRightMultiplicity j bi.2)
    (by intro e; rfl)
  simpa [hindex] using hsum

/-- The Section-13 reduced graph is right-regular with right degree `T(Δ)`. -/
theorem section13ReducedComposableGraph_rightDegree {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (bi : (section13ReducedComposableGraph family Delta G).B) :
    (section13ReducedComposableGraph family Delta G).rightDegreeAt bi = family.T Delta := by
  classical
  unfold ComposableConstraintGraph.rightDegreeAt section13ReducedComposableGraph
  change Fintype.card {e : section13ReducedEdge family Delta G // e.1 = bi} =
    family.T Delta
  rw [← section13ReducedEdgeOver_card family Delta G bi]
  let instOver : Fintype (section13ReducedEdgeOver family Delta G bi) :=
    section13ReducedEdge.reducedEdgeOverFintype family Delta G bi
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x => by
        rcases x with ⟨⟨bi', y⟩, h⟩
        cases h
        exact y
      invFun := fun y => ⟨⟨bi, y⟩, rfl⟩
      left_inv := by
        intro x
        rcases x with ⟨⟨bi', y⟩, h⟩
        cases h
        rfl
      right_inv := by
        intro y
        rfl }

/-- Reduced edges lying over one original edge, with the copy index exposed. -/
noncomputable def section13ReducedEdgeOverOriginal {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (e : G.Edge) : Type :=
  Sigma fun i : Fin (G.rightDegreeAt (G.right e)) =>
    Fin ((family.expander (G.rightDegreeAt (G.right e)) Delta).leftRightMultiplicity
      (section13IncomingIndex G (G.right e) ⟨e, rfl⟩) i)

namespace section13ReducedEdgeOverOriginal

variable {SigmaA SigmaB : FunctionDomain}
variable (family : BipartiteExpanderFamily) (Delta : ℕ)
variable (G : ComposableConstraintGraph SigmaA SigmaB)

noncomputable instance (e : G.Edge) :
    Fintype (section13ReducedEdgeOverOriginal family Delta G e) := by
  classical
  unfold section13ReducedEdgeOverOriginal
  infer_instance

end section13ReducedEdgeOverOriginal

/-- Each original edge fans out to exactly `T(Δ)` reduced edges. -/
theorem section13ReducedEdgeOverOriginal_card {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (e : G.Edge) :
    Fintype.card (section13ReducedEdgeOverOriginal family Delta G e) =
      family.T Delta := by
  classical
  unfold section13ReducedEdgeOverOriginal
  change Fintype.card (Sigma fun i : Fin (G.rightDegreeAt (G.right e)) =>
      Fin ((family.expander (G.rightDegreeAt (G.right e)) Delta).leftRightMultiplicity
        (section13IncomingIndex G (G.right e) ⟨e, rfl⟩) i)) = family.T Delta
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (family.expander (G.rightDegreeAt (G.right e)) Delta).leftMultiplicity_sum
    (section13IncomingIndex G (G.right e) ⟨e, rfl⟩)

/-- The reduced right side has one copy for each original edge. -/
theorem section13ReducedRight_card {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) :
    Fintype.card (section13ReducedRight G) = Fintype.card G.Edge := by
  classical
  calc
    Fintype.card (section13ReducedRight G)
        = Fintype.card (Sigma fun b : G.B => section13IncomingEdges G b) := by
          unfold section13ReducedRight
          exact Fintype.card_congr
            (Equiv.sigmaCongrRight fun b => (section13IncomingIndex G b).symm)
    _ = Fintype.card G.Edge := by
          refine Fintype.card_congr ?_
          exact
            { toFun := fun x => x.2.1
              invFun := fun e => ⟨G.right e, ⟨e, rfl⟩⟩
              left_inv := by
                intro x
                rcases x with ⟨b, e, hright⟩
                cases hright
                rfl
              right_inv := by
                intro e
                rfl }

/-- The canonical equivalence `Σ b, [deg_G(b)] ≃ Edge` for the Section-13 cloud. -/
noncomputable def section13ReducedRightEdgeEquiv {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) :
    section13ReducedRight G ≃ G.Edge :=
  (Equiv.sigmaCongrRight fun b => (section13IncomingIndex G b).symm).trans
    { toFun := fun x => x.2.1
      invFun := fun e => ⟨G.right e, ⟨e, rfl⟩⟩
      left_inv := by
        intro x
        rcases x with ⟨b, e, hright⟩
        cases hright
        rfl
      right_inv := by
        intro e
        rfl }

/-- Reduced edges are exactly `T(Δ)` copies of each original edge. -/
theorem section13ReducedEdge_card {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) :
    Fintype.card (section13ReducedEdge family Delta G) =
      family.T Delta * Fintype.card G.Edge := by
  classical
  unfold section13ReducedEdge
  calc
    Fintype.card (Sigma fun bi : section13ReducedRight G =>
        section13ReducedEdgeOver family Delta G bi)
        = ∑ bi : section13ReducedRight G,
            Fintype.card (section13ReducedEdgeOver family Delta G bi) := Fintype.card_sigma
    _ = ∑ _bi : section13ReducedRight G, family.T Delta := by
          simp [section13ReducedEdgeOver_card]
    _ = family.T Delta * Fintype.card (section13ReducedRight G) := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [mul_comm]
    _ = family.T Delta * Fintype.card G.Edge := by
          rw [section13ReducedRight_card G]

/-- Reduced edges over all copies of a fixed original right vertex. -/
noncomputable def section13ReducedEdgeRightFiberEquiv {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (b : G.B) :
    {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b} ≃
      Sigma fun i : Fin (G.rightDegreeAt b) =>
        section13ReducedEdgeOver family Delta G ⟨b, i⟩ where
  toFun := fun x => by
    rcases x with ⟨⟨⟨b', i⟩, edgeOver⟩, hb⟩
    cases hb
    exact ⟨i, edgeOver⟩
  invFun := fun x => by
    rcases x with ⟨i, edgeOver⟩
    exact ⟨⟨⟨b, i⟩, edgeOver⟩, rfl⟩
  left_inv := by
    intro x
    rcases x with ⟨⟨⟨b', i⟩, edgeOver⟩, hb⟩
    cases hb
    rfl
  right_inv := by
    intro x
    rcases x with ⟨i, edgeOver⟩
    rfl

/-- The fixed-original-right-vertex reduced-edge fiber has size `T(Δ) · deg_G(b)`. -/
theorem section13ReducedEdge_rightVertexFiber_card {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (b : G.B) :
    Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b} =
      family.T Delta * G.rightDegreeAt b := by
  classical
  let instOver : ∀ i : Fin (G.rightDegreeAt b),
      Fintype (section13ReducedEdgeOver family Delta G ⟨b, i⟩) := fun i =>
    section13ReducedEdge.reducedEdgeOverFintype family Delta G ⟨b, i⟩
  calc
    Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b}
        = Fintype.card
            (Sigma fun i : Fin (G.rightDegreeAt b) =>
              section13ReducedEdgeOver family Delta G ⟨b, i⟩) :=
          Fintype.card_congr (section13ReducedEdgeRightFiberEquiv family Delta G b)
    _ = ∑ i : Fin (G.rightDegreeAt b),
          Fintype.card (section13ReducedEdgeOver family Delta G ⟨b, i⟩) :=
          Fintype.card_sigma
    _ = ∑ _i : Fin (G.rightDegreeAt b), family.T Delta :=
          Finset.sum_congr rfl fun i _ =>
            section13ReducedEdgeOver_card family Delta G ⟨b, i⟩
    _ = family.T Delta * G.rightDegreeAt b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [mul_comm]

/--
Reduced edges whose corresponding original edge is a fixed `e` are exactly the
`T(Δ)` expander copies over that original edge.
-/
noncomputable def section13ReducedEdgeOriginalFiberEquiv {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (e : G.Edge) :
    {ebar : section13ReducedEdge family Delta G // ebar.2.1.1 = e} ≃
      section13ReducedEdgeOverOriginal family Delta G e where
  toFun := fun x => by
    rcases x with ⟨⟨⟨b, i⟩, ⟨⟨e', hright⟩, mult⟩⟩, hcorr⟩
    cases hcorr
    cases hright
    exact ⟨i, mult⟩
  invFun := fun x => by
    rcases x with ⟨i, mult⟩
    exact ⟨⟨⟨G.right e, i⟩, ⟨⟨e, rfl⟩, mult⟩⟩, rfl⟩
  left_inv := by
    intro x
    rcases x with ⟨⟨⟨b, i⟩, ⟨⟨e', hright⟩, mult⟩⟩, hcorr⟩
    cases hcorr
    cases hright
    rfl
  right_inv := by
    intro x
    rcases x with ⟨i, mult⟩
    rfl

/-- Each original edge has exactly `T(Δ)` reduced-edge preimages. -/
theorem section13ReducedEdge_originalFiber_card {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) [DecidableEq G.Edge] (e : G.Edge) :
    Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.2.1.1 = e} =
      family.T Delta := by
  classical
  calc
    Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.2.1.1 = e}
        = Fintype.card (section13ReducedEdgeOverOriginal family Delta G e) :=
          Fintype.card_congr (section13ReducedEdgeOriginalFiberEquiv family Delta G e)
    _ = family.T Delta := section13ReducedEdgeOverOriginal_card family Delta G e

/--
For a uniformly random reduced edge, any event depending only on the
corresponding original edge has probability at most the original edge event
probability.  The proof is the constant-fiber uniformity sentence in the proof
of Lemma 13.3.
-/
theorem section13ReducedEdge_eventProb_original_le {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (P : G.Edge → Prop) [DecidablePred P] :
    @Probability.eventProb (section13ReducedEdge family Delta G)
        (section13ReducedEdge.reducedEdgeFintype family Delta G)
        (fun ebar : section13ReducedEdge family Delta G => P ebar.2.1.1) ≤
      @Probability.eventProb G.Edge G.fintypeEdge P := by
  classical
  exact Probability.eventProb_comp_le_of_fiber_card_const
    (f := fun ebar : section13ReducedEdge family Delta G => ebar.2.1.1)
    (P := P) (d := family.T Delta)
    (fun e => section13ReducedEdge_originalFiber_card family Delta G e)

/-- Incidence witnesses counted by the Section-13 expander cuts. -/
def section13CutWitness
    {ι : Type*} {n degree : ℕ} {alpha : ℝ}
    (H : BipartiteExpander n degree alpha)
    (X Y : ι → Finset (Fin n)) :=
  Σ σ : ι,
    Σ j : {j : Fin n // j ∈ X σ},
      Σ i : {i : Fin n // i ∈ Y σ},
        Fin (H.leftRightMultiplicity j.1 i.1)

namespace section13CutWitness

variable {ι : Type*} [Fintype ι]
variable {n degree : ℕ} {alpha : ℝ}
variable (H : BipartiteExpander n degree alpha)
variable (X Y : ι → Finset (Fin n))

noncomputable instance : Fintype (section13CutWitness H X Y) := by
  classical
  unfold section13CutWitness
  infer_instance

end section13CutWitness

/-- Cardinality of the Section-13 cut-witness type is the sum of cut edge counts. -/
theorem section13CutWitness_card
    {ι : Type*} [Fintype ι] {n degree : ℕ} {alpha : ℝ}
    (H : BipartiteExpander n degree alpha)
    (X Y : ι → Finset (Fin n)) :
    Fintype.card (section13CutWitness H X Y) =
      ∑ σ : ι,
        edgeCountBetween H.graph (section13LeftSet (X σ)) (section13RightSet (Y σ)) := by
  classical
  unfold section13CutWitness
  calc
    Fintype.card
        (Sigma fun σ : ι =>
          Sigma fun j : {j : Fin n // j ∈ X σ} =>
            Sigma fun i : {i : Fin n // i ∈ Y σ} =>
              Fin (H.leftRightMultiplicity j.1 i.1))
        = ∑ σ : ι,
            Fintype.card
              (Sigma fun j : {j : Fin n // j ∈ X σ} =>
                Sigma fun i : {i : Fin n // i ∈ Y σ} =>
                  Fin (H.leftRightMultiplicity j.1 i.1)) := Fintype.card_sigma
    _ = ∑ σ : ι, ∑ j ∈ X σ, ∑ i ∈ Y σ, H.leftRightMultiplicity j i := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          calc
            Fintype.card
                (Sigma fun j : {j : Fin n // j ∈ X σ} =>
                  Sigma fun i : {i : Fin n // i ∈ Y σ} =>
                    Fin (H.leftRightMultiplicity j.1 i.1))
                = ∑ j : {j : Fin n // j ∈ X σ},
                    Fintype.card
                      (Sigma fun i : {i : Fin n // i ∈ Y σ} =>
                        Fin (H.leftRightMultiplicity j.1 i.1)) := Fintype.card_sigma
            _ = ∑ j : {j : Fin n // j ∈ X σ},
                    ∑ i : {i : Fin n // i ∈ Y σ}, H.leftRightMultiplicity j.1 i.1 := by
                  refine Finset.sum_congr rfl ?_
                  intro j _hj
                  rw [Fintype.card_sigma]
                  simp
            _ = ∑ j ∈ X σ, ∑ i ∈ Y σ, H.leftRightMultiplicity j i := by
                  rw [← Finset.sum_attach (X σ)
                    (fun j : Fin n => ∑ i ∈ Y σ, H.leftRightMultiplicity j i)]
                  refine Finset.sum_congr rfl ?_
                  intro j _hj
                  simpa using
                    (Finset.sum_attach (Y σ)
                      (fun i : Fin n => H.leftRightMultiplicity j.1 i))
    _ = ∑ σ : ι,
          edgeCountBetween H.graph (section13LeftSet (X σ)) (section13RightSet (Y σ)) := by
          refine Finset.sum_congr rfl ?_
          intro σ _hσ
          exact (H.edgeCount_eq (X σ) (Y σ)).symm

/-! ### List-size and heavy-label counting for Lemmas 13.3, 13.5, 13.7, and 13.9 -/

/--
Length bound for concatenating one list per heavy-copy slot.

This is the finite list arithmetic behind the Section-13 line
`s · l_max(δ²) ≤ (1/δ) · l_max(δ²)`.
-/
theorem section13_finRange_flatMap_length_le
    {α : Type*} {s : ℕ} (L : Fin s → List α) {M K : ℝ}
    (hslot : ∀ j : Fin s, ((L j).length : ℝ) ≤ M)
    (hs : (s : ℝ) ≤ K) (hM : 0 ≤ M) :
    (((List.finRange s).flatMap L).length : ℝ) ≤ K * M := by
  classical
  have hlen :
      (((List.finRange s).flatMap L).length : ℝ) =
        ∑ j : Fin s, ((L j).length : ℝ) := by
    rw [List.length_flatMap]
    rw [← Fin.sum_univ_def (fun j : Fin s => (L j).length)]
    push_cast
    rfl
  rw [hlen]
  calc
    (∑ j : Fin s, ((L j).length : ℝ))
        ≤ ∑ _j : Fin s, M := Finset.sum_le_sum (fun j _ => hslot j)
    _ = (s : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ K * M := mul_le_mul_of_nonneg_right hs hM

/--
Specialized heavy-slot length bound for `s = floor(1/δ)`.

This is the list-size arithmetic used by the four Section-13 list-decoding lifts, once each
list of the original reader has length at most `M`.
-/
theorem section13_floor_inv_flatMap_length_le
    {α : Type*} {δ M : ℝ} (hδ_pos : 0 < δ) (hM : 0 ≤ M)
    (L : Fin (Nat.floor ((1 : ℝ) / δ)) → List α)
    (hslot : ∀ j : Fin (Nat.floor ((1 : ℝ) / δ)), ((L j).length : ℝ) ≤ M) :
    (((List.finRange (Nat.floor ((1 : ℝ) / δ))).flatMap L).length : ℝ) ≤
      (1 / δ) * M := by
  have hs : ((Nat.floor ((1 : ℝ) / δ) : ℕ) : ℝ) ≤ 1 / δ :=
    Nat.floor_le (by positivity)
  exact section13_finRange_flatMap_length_le L hslot hs hM

/-- Heavy labels among the copies of an original right vertex `b`.

This is the explicit Section-13 construction of the values
`σ₁(b), ..., σ_s(b)` before padding: a label is heavy when it appears on at
least a `δ` fraction of the `deg_G(b)` copies.
-/
noncomputable def section13HeavyCopyValues {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) (δ : ℝ) (b : G.B) :
    Finset SigmaB.Decoded := by
  classical
  exact (Finset.univ : Finset SigmaB.Decoded).filter
    (fun σ =>
      δ * (G.rightDegreeAt b : ℝ) ≤
        ((section13CloudFiber (fun i : Fin (G.rightDegreeAt b) => CBbar ⟨b, i⟩)
          σ).card : ℝ))

/-- There are at most `floor(1/δ)` heavy copy-labels at every non-isolated right vertex. -/
theorem section13HeavyCopyValues_card_le_floor {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) {δ : ℝ}
    (hδ : 0 < δ) (b : G.B) (hdeg : 0 < G.rightDegreeAt b) :
    (section13HeavyCopyValues G CBbar δ b).card ≤ Nat.floor ((1 : ℝ) / δ) := by
  classical
  set label : Fin (G.rightDegreeAt b) → SigmaB.Decoded := fun i => CBbar ⟨b, i⟩
  set S : Finset SigmaB.Decoded := section13HeavyCopyValues G CBbar δ b
  have h_each :
      ∀ σ ∈ S, δ * (G.rightDegreeAt b : ℝ) ≤
        ((section13CloudFiber label σ).card : ℝ) := by
    intro σ hσ
    simpa [S, section13HeavyCopyValues, label] using (Finset.mem_filter.mp hσ).2
  have hmass :
      (S.card : ℝ) * (δ * (G.rightDegreeAt b : ℝ)) ≤
        ∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ) := by
    calc
      (S.card : ℝ) * (δ * (G.rightDegreeAt b : ℝ))
          = ∑ _σ ∈ S, δ * (G.rightDegreeAt b : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ) :=
            Finset.sum_le_sum h_each
  have hsum_le :
      (∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ)) ≤
        (G.rightDegreeAt b : ℝ) := by
    calc
      (∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ))
          ≤ ∑ σ : SigmaB.Decoded, ((section13CloudFiber label σ).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ S)
              (fun σ _ _ => by positivity)
      _ = (G.rightDegreeAt b : ℝ) := by
            exact_mod_cast section13CloudFiber_univ_sum_card label
  have hn : 0 < (G.rightDegreeAt b : ℝ) := by exact_mod_cast hdeg
  have hcardδ : (S.card : ℝ) * δ ≤ 1 := by
    have hkey : (S.card : ℝ) * δ * (G.rightDegreeAt b : ℝ) ≤
        1 * (G.rightDegreeAt b : ℝ) := by
      nlinarith [le_trans hmass hsum_le]
    exact le_of_mul_le_mul_right hkey hn
  have hcardle : (S.card : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    exact hcardδ
  exact Nat.le_floor hcardle

/--
The `Y_{b,σ}` copy fiber from Proposition 13.1: copy indices carrying label
`σ`, except that heavy labels are removed.  Thus every remaining label occupies
less than a `δ` fraction of the `b`-cloud.
-/
noncomputable def section13UncoveredCopyFiber {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) (δ : ℝ)
    (b : G.B) (σ : SigmaB.Decoded) : Finset (Fin (G.rightDegreeAt b)) := by
  classical
  exact if σ ∈ section13HeavyCopyValues G CBbar δ b then ∅
    else section13CloudFiber (fun i : Fin (G.rightDegreeAt b) => CBbar ⟨b, i⟩) σ

/-- Uncovered copy fibers are sub-fibers of the cloud label assignment. -/
theorem section13UncoveredCopyFiber_subset_cloudFiber {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) (δ : ℝ)
    (b : G.B) (σ : SigmaB.Decoded) :
    section13UncoveredCopyFiber G CBbar δ b σ ⊆
      section13CloudFiber (fun i : Fin (G.rightDegreeAt b) => CBbar ⟨b, i⟩) σ := by
  classical
  by_cases hheavy : σ ∈ section13HeavyCopyValues G CBbar δ b
  · simp [section13UncoveredCopyFiber, hheavy]
  · simp [section13UncoveredCopyFiber, hheavy]

/-- The `Y_{b,σ}` uncovered copy fibers have total normalized mass at most one. -/
theorem section13UncoveredCopyFiber_normalized_sum_le_one
    {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) (δ : ℝ)
    (b : G.B) :
    (∑ σ : SigmaB.Decoded,
        ((section13UncoveredCopyFiber G CBbar δ b σ).card : ℝ) /
          (G.rightDegreeAt b : ℝ)) ≤ 1 := by
  classical
  exact section13_subfibers_normalized_sum_le_one
    (fun i : Fin (G.rightDegreeAt b) => CBbar ⟨b, i⟩)
    (section13UncoveredCopyFiber G CBbar δ b)
    (section13UncoveredCopyFiber_subset_cloudFiber G CBbar δ b)

/-- Every uncovered copy fiber has normalized mass at most `δ`. -/
theorem section13UncoveredCopyFiber_card_div_le
    {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) {δ : ℝ}
    (hδ_nonneg : 0 ≤ δ) (b : G.B) (σ : SigmaB.Decoded) :
    ((section13UncoveredCopyFiber G CBbar δ b σ).card : ℝ) /
        (G.rightDegreeAt b : ℝ) ≤ δ := by
  classical
  by_cases hn : G.rightDegreeAt b = 0
  · have hcard : (section13UncoveredCopyFiber G CBbar δ b σ).card = 0 := by
      simp [section13UncoveredCopyFiber, section13CloudFiber, section13HeavyCopyValues, hn]
    rw [hcard, hn]
    simp [hδ_nonneg]
  · have hnpos_nat : 0 < G.rightDegreeAt b := Nat.pos_of_ne_zero hn
    have hnpos : (0 : ℝ) < (G.rightDegreeAt b : ℝ) := by exact_mod_cast hnpos_nat
    by_cases hheavy : σ ∈ section13HeavyCopyValues G CBbar δ b
    · simp [section13UncoveredCopyFiber, hheavy, hδ_nonneg]
    · have hnot :
          ¬ δ * (G.rightDegreeAt b : ℝ) ≤
            ((section13CloudFiber
              (fun i : Fin (G.rightDegreeAt b) => CBbar ⟨b, i⟩) σ).card : ℝ) := by
        intro hle
        exact hheavy (by
          simp [section13HeavyCopyValues, hle])
      have hlt :
          ((section13CloudFiber
              (fun i : Fin (G.rightDegreeAt b) => CBbar ⟨b, i⟩) σ).card : ℝ) <
            δ * (G.rightDegreeAt b : ℝ) :=
        lt_of_not_ge hnot
      rw [section13UncoveredCopyFiber, ite_eq_right hheavy]
      rw [div_le_iff₀ hnpos]
      exact le_of_lt hlt

/-- The padded length-`floor(1/δ)` heavy-copy list at a fixed original right vertex. -/
noncomputable def section13HeavyCopyList {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) (δ : ℝ)
    (default : SigmaB.Decoded) (b : G.B) : List SigmaB.Decoded := by
  classical
  exact List.takeD (Nat.floor ((1 : ℝ) / δ))
    (section13HeavyCopyValues G CBbar δ b).toList default

/-- The padded heavy-copy list has exactly `floor(1/δ)` slots. -/
theorem section13HeavyCopyList_length {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) (δ : ℝ)
    (default : SigmaB.Decoded) (b : G.B) :
    (section13HeavyCopyList G CBbar δ default b).length =
      Nat.floor ((1 : ℝ) / δ) := by
  classical
  unfold section13HeavyCopyList
  exact List.takeD_length _ _ _

/-- The `j`-th Section-13 heavy-copy assignment `C_{B,j} : B → Σ_B,dec`. -/
noncomputable def section13HeavyCopyAssignment {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) (δ : ℝ)
    (default : SigmaB.Decoded) (j : Fin (Nat.floor ((1 : ℝ) / δ))) :
    G.B → SigmaB.Decoded :=
  fun b => (section13HeavyCopyList G CBbar δ default b).get
    (j.cast (section13HeavyCopyList_length G CBbar δ default b).symm)

/-- Membership in a list is preserved by `takeD` when the original list fits in the target size. -/
theorem section13_mem_takeD_of_mem_of_length_le {α : Type*} {d : α} :
    ∀ {n : ℕ} {L : List α} {x : α}, x ∈ L → L.length ≤ n → x ∈ List.takeD n L d
  | 0, L, x, hx, hL => by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)] at hx
      exact absurd hx List.not_mem_nil
  | _ + 1, [], x, hx, _ => by
      exact absurd hx List.not_mem_nil
  | n + 1, y :: ys, x, hx, hL => by
      rw [List.takeD_succ]
      simp only [List.head?_cons, Option.getD_some, List.tail_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (section13_mem_takeD_of_mem_of_length_le hx' (by simpa using hL))

/--
Every heavy copy-label appears in some padded Section-13 heavy-copy assignment
slot.
-/
theorem section13_mem_heavyCopyValues_imp_exists_slot {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CBbar : section13ReducedRight G → SigmaB.Decoded) {δ : ℝ} (hδ : 0 < δ)
    (default : SigmaB.Decoded) (b : G.B) (hdeg : 0 < G.rightDegreeAt b)
    {σ : SigmaB.Decoded} (hσ : σ ∈ section13HeavyCopyValues G CBbar δ b) :
    ∃ j : Fin (Nat.floor ((1 : ℝ) / δ)),
      section13HeavyCopyAssignment G CBbar δ default j b = σ := by
  classical
  have hlen_le : (section13HeavyCopyValues G CBbar δ b).toList.length ≤
      Nat.floor ((1 : ℝ) / δ) := by
    rw [Finset.length_toList]
    exact section13HeavyCopyValues_card_le_floor G CBbar hδ b hdeg
  have hmem : σ ∈ section13HeavyCopyList G CBbar δ default b :=
    section13_mem_takeD_of_mem_of_length_le (Finset.mem_toList.2 hσ) hlen_le
  obtain ⟨n, hn⟩ := List.get_of_mem hmem
  refine ⟨n.cast (section13HeavyCopyList_length G CBbar δ default b), ?_⟩
  unfold section13HeavyCopyAssignment
  rw [← hn]
  congr 1

/-- If the reduced right side is empty, every reduced-edge event has probability zero. -/
theorem section13ReducedEdge_eventProb_eq_zero_of_isEmpty_right
    {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    [IsEmpty (section13ReducedRight G)]
    (E : section13ReducedEdge family Delta G → Prop) :
    @Probability.eventProb (section13ReducedEdge family Delta G)
        (section13ReducedEdge.reducedEdgeFintype family Delta G) E = 0 := by
  classical
  have hEdge : IsEmpty (section13ReducedEdge family Delta G) :=
    ⟨fun e => isEmptyElim e.1⟩
  refine le_antisymm ?_ (Probability.eventProb_nonneg E)
  refine le_of_le_of_eq
    (Probability.eventProb_mono (E := E) (F := fun _ : section13ReducedEdge family Delta G => False)
      (fun e _ => hEdge.elim e)) ?_
  exact Probability.eventProb_false

/-- The uncovered satisfied-edge event in Proposition 13.1. -/
def section13UncoveredBadEdge {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CA : G.A → SigmaA.Decoded)
    (CBbar : section13ReducedRight G → SigmaB.Decoded)
    (δ : ℝ) (ebar : section13ReducedEdge family Delta G) : Prop :=
  (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder CA CBbar ebar ∧
    CBbar ebar.1 ∉ section13HeavyCopyValues G CBbar δ ebar.1.1

/--
Every bad reduced edge over a fixed original right vertex produces one
Section-13 cut witness.
-/
noncomputable def section13BadFiberCutWitness {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CA : G.A → SigmaA.Decoded)
    (CBbar : section13ReducedRight G → SigmaB.Decoded)
    (δ : ℝ) (b : G.B)
    (x : {ebar : section13ReducedEdge family Delta G //
      ebar.1.1 = b ∧ section13UncoveredBadEdge family Delta G CA CBbar δ ebar}) :
    section13CutWitness (family.expander (G.rightDegreeAt b) Delta)
      (section13VoteFiber G CA b)
      (section13UncoveredCopyFiber G CBbar δ b) := by
  classical
  rcases x with ⟨⟨⟨b', i⟩, ⟨incoming, mult⟩⟩, hb, hbad⟩
  cases hb
  rcases incoming with ⟨e, hright⟩
  let j : Fin (G.rightDegreeAt b') := section13IncomingIndex G b' ⟨e, hright⟩
  let σ : SigmaB.Decoded := CBbar ⟨b', i⟩
  have hsatOrig :
      G.SatisfiesEdgeUnder CA (fun _b : G.B => σ) e := by
    exact
      (section13ReducedComposableGraph_satisfies_iff family Delta G
        CA (fun _b : G.B => σ) CBbar
        ⟨⟨b', i⟩, ⟨⟨e, hright⟩, mult⟩⟩ rfl).1 hbad.1
  have hj : j ∈ section13VoteFiber G CA b' σ := by
    rcases hsatOrig with ⟨hsat, hproj⟩
    have hright' : G.right e = b' := hright
    have hjdef : j = (section13IncomingIndex G b') ⟨e, hright'⟩ := rfl
    have hE : (section13IncomingIndex G b').symm
        ((section13IncomingIndex G b') ⟨e, hright'⟩) = ⟨e, hright'⟩ :=
      (section13IncomingIndex G b').symm_apply_apply ⟨e, hright'⟩
    rw [hjdef]
    unfold section13VoteFiber
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp only [section13IncomingVoteSat]
      rw [hE]
      exact hsat
    · simp only [section13IncomingVoteLabel]
      rw [hE]
      exact hproj
  have hi : i ∈ section13UncoveredCopyFiber G CBbar δ b' σ := by
    have hnonheavy : σ ∉ section13HeavyCopyValues G CBbar δ b' := by
      simpa [σ] using hbad.2
    simp [section13UncoveredCopyFiber, section13CloudFiber, σ, hnonheavy]
  exact ⟨σ, ⟨j, hj⟩, ⟨i, hi⟩, mult⟩

/-- The bad-edge-to-cut-witness map is injective. -/
theorem section13BadFiberCutWitness_injective {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CA : G.A → SigmaA.Decoded)
    (CBbar : section13ReducedRight G → SigmaB.Decoded)
    (δ : ℝ) (b : G.B) :
    Function.Injective (section13BadFiberCutWitness family Delta G CA CBbar δ b) := by
  classical
  intro x y hxy
  rcases x with ⟨⟨⟨b₁, i₁⟩, ⟨⟨e₁, hright₁⟩, mult₁⟩⟩, hb₁, hbad₁⟩
  rcases y with ⟨⟨⟨b₂, i₂⟩, ⟨⟨e₂, hright₂⟩, mult₂⟩⟩, hb₂, hbad₂⟩
  cases hb₁
  cases hb₂
  have hj :
      (section13IncomingIndex G b₁) ⟨e₁, hright₁⟩ =
        (section13IncomingIndex G b₁) ⟨e₂, hright₂⟩ := by
    simpa [section13BadFiberCutWitness] using
      congrArg
        (fun w : section13CutWitness (family.expander (G.rightDegreeAt b₁) Delta)
          (section13VoteFiber G CA b₁)
          (section13UncoveredCopyFiber G CBbar δ b₁) => w.2.1.1) hxy
  have hi : i₁ = i₂ := by
    simpa [section13BadFiberCutWitness] using
      congrArg
        (fun w : section13CutWitness (family.expander (G.rightDegreeAt b₁) Delta)
          (section13VoteFiber G CA b₁)
          (section13UncoveredCopyFiber G CBbar δ b₁) => w.2.2.1.1) hxy
  have hincoming :
      (⟨e₁, hright₁⟩ : section13IncomingEdges G b₁) =
        ⟨e₂, hright₂⟩ := by
    exact (section13IncomingIndex G b₁).injective hj
  cases hincoming
  cases hi
  have hmult_val : mult₁.val = mult₂.val := by
    simpa [section13BadFiberCutWitness] using
      congrArg
        (fun w : section13CutWitness (family.expander (G.rightDegreeAt b₁) Delta)
          (section13VoteFiber G CA b₁)
          (section13UncoveredCopyFiber G CBbar δ b₁) => w.2.2.2.val) hxy
  have hmult : mult₁ = mult₂ := Fin.ext hmult_val
  cases hmult
  rfl

/-- Bad reduced edges over `b` inject into the Section-13 cut witnesses. -/
theorem section13_badFiber_card_le_cutWitness_card {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CA : G.A → SigmaA.Decoded)
    (CBbar : section13ReducedRight G → SigmaB.Decoded)
    (δ : ℝ) (b : G.B)
    [DecidablePred (fun ebar : section13ReducedEdge family Delta G =>
      ebar.1.1 = b ∧ section13UncoveredBadEdge family Delta G CA CBbar δ ebar)] :
    Fintype.card {ebar : section13ReducedEdge family Delta G //
        ebar.1.1 = b ∧ section13UncoveredBadEdge family Delta G CA CBbar δ ebar} ≤
      Fintype.card
        (section13CutWitness (family.expander (G.rightDegreeAt b) Delta)
          (section13VoteFiber G CA b)
          (section13UncoveredCopyFiber G CBbar δ b)) :=
  Fintype.card_le_of_injective
    (section13BadFiberCutWitness family Delta G CA CBbar δ b)
    (section13BadFiberCutWitness_injective family Delta G CA CBbar δ b)

/--
Proposition 13.1, specialized to the Section 13 right-degree-reduced graph and the
heavy-copy lists constructed above.

For a uniformly random reduced edge, the probability that the edge is satisfied
but the copy label is not among the `floor(1/δ)` heavy labels of its original
right vertex is at most `2δ`.

The analytic expander estimate is `section13_prop131_familyWeightedAnalyticCore`; the proof
here is the finite incidence count identifying the number of bad edges with the
`X_{b,σ}`/`Y_{b,σ}` expander cut count of the paper.
-/
theorem section13_prop131_uncoveredEventProb_le
    {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (CA : G.A → SigmaA.Decoded)
    (CBbar : section13ReducedRight G → SigmaB.Decoded)
    {deltaMin δ : ℝ}
    (hδ : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile
      Delta deltaMin ≤ δ) :
    @Probability.eventProb (section13ReducedEdge family Delta G)
        (section13ReducedEdge.reducedEdgeFintype family Delta G)
        (fun ebar : section13ReducedEdge family Delta G =>
          (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
            CA CBbar ebar ∧
          CBbar ebar.1 ∉ section13HeavyCopyValues G CBbar δ ebar.1.1)
      ≤ 2 * δ := by
  classical
  let Bad : section13ReducedEdge family Delta G → Prop :=
    section13UncoveredBadEdge family Delta G CA CBbar δ
  have hδ_nonneg : 0 ≤ δ :=
    le_trans (rightDegreeReductionDeltaMin_nonneg _ _ _) hδ
  change @Probability.eventProb (section13ReducedEdge family Delta G)
      (section13ReducedEdge.reducedEdgeFintype family Delta G) Bad ≤ 2 * δ
  refine Probability.eventProb_le_of_fiber_card_bound
    (f := fun ebar : section13ReducedEdge family Delta G => ebar.1.1)
    (E := Bad) (δ := 2 * δ) (by nlinarith [hδ_nonneg]) ?_
  intro b
  by_cases hn : G.rightDegreeAt b = 0
  · have hfiber_card :
        Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b} = 0 := by
      simpa [hn] using section13ReducedEdge_rightVertexFiber_card family Delta G b
    have hbad_le_fiber :
        Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b ∧ Bad ebar} ≤
          Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b} := by
      refine Fintype.card_le_of_injective
        (fun x : {ebar : section13ReducedEdge family Delta G //
            ebar.1.1 = b ∧ Bad ebar} =>
          (⟨x.1, x.2.1⟩ :
            {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b})) ?_
      intro x y hxy
      cases x
      cases y
      cases hxy
      rfl
    have hbad_card :
        Fintype.card {ebar : section13ReducedEdge family Delta G //
          ebar.1.1 = b ∧ Bad ebar} = 0 := by
      exact Nat.eq_zero_of_le_zero (by simpa [hfiber_card] using hbad_le_fiber)
    rw [hbad_card, hfiber_card]
    simp
  · have hnpos_nat : 0 < G.rightDegreeAt b := Nat.pos_of_ne_zero hn
    have hnpos : (0 : ℝ) < (G.rightDegreeAt b : ℝ) := by exact_mod_cast hnpos_nat
    have hTpos : (0 : ℝ) < (family.T Delta : ℝ) := by
      exact_mod_cast family.T_pos Delta
    have hden_pos :
        0 < (family.T Delta : ℝ) * (G.rightDegreeAt b : ℝ) :=
      mul_pos hTpos hnpos
    let X : SigmaB.Decoded → Finset (Fin (G.rightDegreeAt b)) :=
      section13VoteFiber G CA b
    let Y : SigmaB.Decoded → Finset (Fin (G.rightDegreeAt b)) :=
      section13UncoveredCopyFiber G CBbar δ b
    have hcore :
        (∑ σ : SigmaB.Decoded,
          ((edgeCountBetween (family.expander (G.rightDegreeAt b) Delta).graph
            (section13LeftSet (X σ)) (section13RightSet (Y σ)) : ℕ) : ℝ) /
              ((family.T Delta : ℝ) * (G.rightDegreeAt b : ℝ))) ≤ 2 * δ := by
      have hraw := section13_prop131_analyticCore
        (family.expander (G.rightDegreeAt b) Delta)
        (Finset.univ : Finset SigmaB.Decoded) X Y
        (by
          simpa [X] using section13VoteFiber_normalized_sum_le_one G CA b)
        (by
          simpa [Y] using section13UncoveredCopyFiber_normalized_sum_le_one G CBbar δ b)
        (by
          intro σ _hσ
          exact section13UncoveredCopyFiber_card_div_le G CBbar hδ_nonneg b σ)
        (by
          simpa [BipartiteExpanderFamily.toRightDegreeReductionProfile] using
            rightDegreeReduction_tau_le_of_deltaMin_le
              (profile := family.toRightDegreeReductionProfile)
              (Delta := Delta) (deltaMin := deltaMin) hδ)
        hδ_nonneg
      simpa using hraw
    have hsum_le :
        (∑ σ : SigmaB.Decoded,
          ((edgeCountBetween (family.expander (G.rightDegreeAt b) Delta).graph
            (section13LeftSet (X σ)) (section13RightSet (Y σ)) : ℕ) : ℝ))
          ≤ (2 * δ) * ((family.T Delta : ℝ) * (G.rightDegreeAt b : ℝ)) := by
      rw [← Finset.sum_div] at hcore
      exact (div_le_iff₀ hden_pos).1 hcore
    have hbad_le_cut_nat :
        Fintype.card {ebar : section13ReducedEdge family Delta G //
            ebar.1.1 = b ∧ Bad ebar} ≤
          ∑ σ : SigmaB.Decoded,
            edgeCountBetween (family.expander (G.rightDegreeAt b) Delta).graph
              (section13LeftSet (X σ)) (section13RightSet (Y σ)) := by
      have hle :=
        section13_badFiber_card_le_cutWitness_card family Delta G CA CBbar δ b
      simpa [Bad, X, Y, section13CutWitness_card] using hle
    have hbad_le_cut :
        (Fintype.card {ebar : section13ReducedEdge family Delta G //
            ebar.1.1 = b ∧ Bad ebar} : ℝ) ≤
          ∑ σ : SigmaB.Decoded,
            ((edgeCountBetween (family.expander (G.rightDegreeAt b) Delta).graph
              (section13LeftSet (X σ)) (section13RightSet (Y σ)) : ℕ) : ℝ) := by
      exact_mod_cast hbad_le_cut_nat
    calc
      (Fintype.card {ebar : section13ReducedEdge family Delta G //
          ebar.1.1 = b ∧ Bad ebar} : ℝ)
          ≤ ∑ σ : SigmaB.Decoded,
              ((edgeCountBetween (family.expander (G.rightDegreeAt b) Delta).graph
                (section13LeftSet (X σ)) (section13RightSet (Y σ)) : ℕ) : ℝ) :=
            hbad_le_cut
      _ ≤ (2 * δ) * ((family.T Delta : ℝ) * (G.rightDegreeAt b : ℝ)) := hsum_le
      _ = (2 * δ) *
            (Fintype.card {ebar : section13ReducedEdge family Delta G // ebar.1.1 = b} : ℝ) := by
            rw [section13ReducedEdge_rightVertexFiber_card family Delta G b]
            norm_num [Nat.cast_mul, mul_assoc]

/--
Common list-decoding lift for Lemmas 13.3, 13.5, 13.7,
and 13.9.

This is the finite counting around Proposition 13.1: build the original-reader
assignments `C_{B,j}` from the heavy labels of every original right vertex,
concatenate the original lists at parameter `δ²`, and split a reduced bad edge into
the uncovered-label event from Proposition 13.1 or a bad event of the original reader.
The read identity used is the relevant one of Propositions 13.2/13.4/13.6/13.8.
-/
theorem section13_listDecodingLift
    {D SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (quality : LDRCQuality)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        quality.deltaMin < 1)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (readOld :
      (G.A → SigmaA.Decoded) → (G.B → SigmaB.Decoded) →
        G.Edge → D.Decoded → Prop)
    (readReduced :
      (G.A → SigmaA.Decoded) →
        (section13ReducedRight G → SigmaB.Decoded) →
        section13ReducedEdge family Delta G → D.Decoded → Prop)
    (oldListDecoding :
      ∀ (CB : G.B → SigmaB.Decoded) {δ : ℝ},
        quality.deltaMin ≤ δ → δ < 1 →
          ∃ messages : List D.Decoded,
            (messages.length : ℝ) ≤ quality.listMax.bound δ ∧
              ∀ CA : G.A → SigmaA.Decoded,
                @Probability.eventProb G.Edge G.fintypeEdge
                  (fun e : G.Edge =>
                    G.SatisfiesEdgeUnder CA CB e ∧
                      ∀ f, f ∈ messages → ¬ readOld CA CB e f)
                  ≤ soundnessConstant * δ)
    (readReduced_iff :
      ∀ (CA : G.A → SigmaA.Decoded) (CB : G.B → SigmaB.Decoded)
        (CBbar : section13ReducedRight G → SigmaB.Decoded)
        (e : section13ReducedEdge family Delta G) (f : D.Decoded),
        CB e.1.1 = CBbar e.1 →
          (readReduced CA CBbar e f ↔ readOld CA CB e.2.1.1 f))
    (CBbar : section13ReducedRight G → SigmaB.Decoded) {δ : ℝ}
    (hδ :
      (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
        quality hlt).deltaMin ≤ δ)
    (hδ_lt : δ < 1) :
    ∃ messages : List D.Decoded,
      (messages.length : ℝ) ≤
        (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
          quality hlt).listMax.bound δ ∧
        ∀ CA : G.A → SigmaA.Decoded,
          @Probability.eventProb (section13ReducedEdge family Delta G)
            (section13ReducedEdge.reducedEdgeFintype family Delta G)
            (fun e : section13ReducedEdge family Delta G =>
              (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
                CA CBbar e ∧
                ∀ f, f ∈ messages → ¬ readReduced CA CBbar e f)
            ≤ (soundnessConstant + 2) * δ := by
  classical
  have hδred :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        quality.deltaMin ≤ δ := by
    simpa [rightDegreeReductionQuality] using hδ
  have hδ_pos : 0 < δ :=
    rightDegreeReduction_delta_pos_of_deltaMin_le quality.deltaMin_pos hδred
  have hmin : quality.deltaMin ≤ δ ^ (2 : ℕ) :=
    rightDegreeReduction_deltaMin_le_sq_of_deltaMin_le
      (le_of_lt quality.deltaMin_pos) hδred
  have hsq : δ ^ (2 : ℕ) < 1 :=
    rightDegreeReduction_sq_lt_one_of_deltaMin_le hδred hδ_lt
  have hbound_nonneg : 0 ≤ quality.listMax.bound (δ ^ (2 : ℕ)) := by
    have hδ2 : 0 < δ ^ (2 : ℕ) := by positivity
    exact le_of_lt (quality.listMax.positive _ hδ2 hsq)
  by_cases hsigmaB : Nonempty SigmaB.Decoded
  · obtain ⟨default⟩ := hsigmaB
    let slotMessages : Fin (Nat.floor ((1 : ℝ) / δ)) → List D.Decoded :=
      fun j =>
        (oldListDecoding
          (section13HeavyCopyAssignment G CBbar δ default j)
          hmin hsq).choose
    let messages : List D.Decoded :=
      (List.finRange (Nat.floor ((1 : ℝ) / δ))).flatMap slotMessages
    refine ⟨messages, ?_, ?_⟩
    · refine section13_floor_inv_flatMap_length_le hδ_pos hbound_nonneg slotMessages ?_
      intro j
      exact (oldListDecoding
        (section13HeavyCopyAssignment G CBbar δ default j)
        hmin hsq).choose_spec.1
    · intro CA
      let uncovered : section13ReducedEdge family Delta G → Prop :=
        fun ebar =>
          (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
            CA CBbar ebar ∧
          CBbar ebar.1 ∉ section13HeavyCopyValues G CBbar δ ebar.1.1
      let oldBad : section13ReducedEdge family Delta G → Prop :=
        fun ebar =>
          ∃ j : Fin (Nat.floor ((1 : ℝ) / δ)),
            G.SatisfiesEdgeUnder CA
                (section13HeavyCopyAssignment G CBbar δ default j)
                ebar.2.1.1 ∧
              ∀ f ∈ slotMessages j,
                ¬ readOld CA
                  (section13HeavyCopyAssignment G CBbar δ default j)
                  ebar.2.1.1 f
      have hsplit : ∀ ebar,
          ((section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
              CA CBbar ebar ∧
            ∀ f, f ∈ messages → ¬ readReduced CA CBbar ebar f) →
          uncovered ebar ∨ oldBad ebar := by
        intro ebar hbad
        rcases hbad with ⟨hsatbar, hnoreadbar⟩
        by_cases hheavy :
            CBbar ebar.1 ∈ section13HeavyCopyValues G CBbar δ ebar.1.1
        · have hdeg : 0 < G.rightDegreeAt ebar.1.1 := by
            rcases ebar with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
            exact Fintype.card_pos_iff.2 ⟨⟨e, hright⟩⟩
          obtain ⟨j, hj⟩ :=
            section13_mem_heavyCopyValues_imp_exists_slot G
              CBbar hδ_pos default ebar.1.1 hdeg hheavy
          refine Or.inr ⟨j, ?_, ?_⟩
          · exact
              (section13ReducedComposableGraph_satisfies_iff family Delta G
                CA
                (section13HeavyCopyAssignment G CBbar δ default j)
                CBbar ebar hj).1 hsatbar
          · intro f hf hread
            exact hnoreadbar f
              (by
                exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, hf⟩)
              ((readReduced_iff CA
                (section13HeavyCopyAssignment G CBbar δ default j)
                CBbar ebar f hj).2 hread)
        · exact Or.inl ⟨hsatbar, hheavy⟩
      have hbad_le :
          @Probability.eventProb (section13ReducedEdge family Delta G)
              (section13ReducedEdge.reducedEdgeFintype family Delta G)
              (fun ebar =>
                (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
                  CA CBbar ebar ∧
                ∀ f, f ∈ messages → ¬ readReduced CA CBbar ebar f)
            ≤ Probability.eventProb uncovered + Probability.eventProb oldBad := by
        calc
          @Probability.eventProb (section13ReducedEdge family Delta G)
              (section13ReducedEdge.reducedEdgeFintype family Delta G)
              (fun ebar =>
                (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
                  CA CBbar ebar ∧
                ∀ f, f ∈ messages → ¬ readReduced CA CBbar ebar f)
              ≤ Probability.eventProb (fun ebar => uncovered ebar ∨ oldBad ebar) :=
                Probability.eventProb_mono hsplit
          _ ≤ Probability.eventProb uncovered + Probability.eventProb oldBad :=
                Probability.eventProb_or_le uncovered oldBad
      have huncovered : Probability.eventProb uncovered ≤ 2 * δ := by
        simpa [uncovered] using
          section13_prop131_uncoveredEventProb_le family Delta G
            CA CBbar (deltaMin := quality.deltaMin) hδred
      have holdBad : Probability.eventProb oldBad ≤ soundnessConstant * δ := by
        calc
          Probability.eventProb oldBad
              ≤ ∑ j : Fin (Nat.floor ((1 : ℝ) / δ)),
                  @Probability.eventProb (section13ReducedEdge family Delta G)
                    (section13ReducedEdge.reducedEdgeFintype family Delta G)
                    (fun ebar =>
                      G.SatisfiesEdgeUnder CA
                          (section13HeavyCopyAssignment G CBbar δ default j)
                          ebar.2.1.1 ∧
                        ∀ f ∈ slotMessages j,
                          ¬ readOld CA
                            (section13HeavyCopyAssignment G CBbar δ default j)
                            ebar.2.1.1 f) := by
                simpa [oldBad] using
                  Probability.eventProb_exists_le_sum
                    (fun j : Fin (Nat.floor ((1 : ℝ) / δ)) =>
                      fun ebar : section13ReducedEdge family Delta G =>
                        G.SatisfiesEdgeUnder CA
                            (section13HeavyCopyAssignment G CBbar δ default j)
                            ebar.2.1.1 ∧
                          ∀ f ∈ slotMessages j,
                            ¬ readOld CA
                              (section13HeavyCopyAssignment G CBbar δ default j)
                              ebar.2.1.1 f)
          _ ≤ ∑ _j : Fin (Nat.floor ((1 : ℝ) / δ)),
                  soundnessConstant * δ ^ (2 : ℕ) := by
                refine Finset.sum_le_sum ?_
                intro j _hj
                exact le_trans
                  (section13ReducedEdge_eventProb_original_le family Delta G
                    (fun e =>
                      G.SatisfiesEdgeUnder CA
                          (section13HeavyCopyAssignment G CBbar δ default j) e ∧
                        ∀ f ∈ slotMessages j,
                          ¬ readOld CA
                            (section13HeavyCopyAssignment G CBbar δ default j)
                            e f))
                  ((oldListDecoding
                    (section13HeavyCopyAssignment G CBbar δ default j)
                    hmin hsq).choose_spec.2 CA)
          _ = (Nat.floor ((1 : ℝ) / δ) : ℝ) *
                  (soundnessConstant * δ ^ (2 : ℕ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (1 / δ) * (soundnessConstant * δ ^ (2 : ℕ)) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (mul_nonneg (le_of_lt hsoundnessConstant_pos) (by positivity))
                exact Nat.floor_le (by positivity)
          _ = soundnessConstant * δ := by
                field_simp [ne_of_gt hδ_pos]
      have htotal : Probability.eventProb uncovered + Probability.eventProb oldBad ≤
          (soundnessConstant + 2) * δ := by
        nlinarith [huncovered, holdBad]
      exact le_trans hbad_le htotal
  · have hEmptySigmaB : IsEmpty SigmaB.Decoded := not_nonempty_iff.1 hsigmaB
    have hEmptyRight : IsEmpty (section13ReducedRight G) :=
      ⟨fun bi => hEmptySigmaB.elim (CBbar bi)⟩
    let : IsEmpty (section13ReducedRight G) := hEmptyRight
    refine ⟨[], ?_, ?_⟩
    · norm_num
      change (0 : ℝ) ≤
        (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
          quality hlt).listMax.bound δ
      dsimp [rightDegreeReductionQuality, rightDegreeReductionListBound,
        rightDegreeReductionListMax]
      positivity
    · intro CA
      have hzero :=
        section13ReducedEdge_eventProb_eq_zero_of_isEmpty_right family Delta G
          (fun ebar : section13ReducedEdge family Delta G =>
            (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
              CA CBbar ebar)
      have hzero' :
          (Probability.eventProb fun e : section13ReducedEdge family Delta G =>
              (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
                CA CBbar e ∧
              ∀ f, f ∈ ([] : List D.Decoded) →
                ¬ readReduced CA CBbar e f) = 0 := by
        simpa using hzero
      exact le_trans (le_of_eq hzero')
        (mul_nonneg (by linarith [hsoundnessConstant_pos]) (le_of_lt hδ_pos))

/-- Reduced edges over a fixed left vertex are `T(Δ)` copies of the original left fiber. -/
theorem section13ReducedComposableGraph_leftDegree {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (a : G.A) :
    (section13ReducedComposableGraph family Delta G).leftDegreeAt a =
      family.T Delta * G.leftDegreeAt a := by
  classical
  unfold ComposableConstraintGraph.leftDegreeAt section13ReducedComposableGraph
  change Fintype.card
      {e : section13ReducedEdge family Delta G // G.left e.2.1.1 = a} =
    family.T Delta * Fintype.card {e : G.Edge // G.left e = a}
  let equiv :
      {e : section13ReducedEdge family Delta G // G.left e.2.1.1 = a} ≃
        Sigma fun e : {e : G.Edge // G.left e = a} =>
          section13ReducedEdgeOverOriginal family Delta G e.1 :=
    { toFun := fun x => by
        rcases x with ⟨⟨bi, incoming, mult⟩, hleft⟩
        rcases bi with ⟨b, i⟩
        rcases incoming with ⟨e, hright⟩
        cases hright
        exact ⟨⟨e, hleft⟩, ⟨i, mult⟩⟩
      invFun := fun x => by
        rcases x with ⟨e, i, mult⟩
        exact ⟨⟨⟨G.right e.1, i⟩, ⟨⟨e.1, rfl⟩, mult⟩⟩, e.2⟩
      left_inv := by
        intro x
        rcases x with ⟨⟨bi, incoming, mult⟩, hleft⟩
        rcases bi with ⟨b, i⟩
        rcases incoming with ⟨e, hright⟩
        cases hright
        rfl
      right_inv := by
        intro x
        rcases x with ⟨e, i, mult⟩
        rfl }
  calc
    Fintype.card {e : section13ReducedEdge family Delta G // G.left e.2.1.1 = a}
        = Fintype.card
            (Sigma fun e : {e : G.Edge // G.left e = a} =>
              section13ReducedEdgeOverOriginal family Delta G e.1) :=
          Fintype.card_congr equiv
    _ = ∑ e : {e : G.Edge // G.left e = a},
          Fintype.card (section13ReducedEdgeOverOriginal family Delta G e.1) :=
          Fintype.card_sigma
    _ = ∑ _e : {e : G.Edge // G.left e = a}, family.T Delta := by
          simp [section13ReducedEdgeOverOriginal_card]
    _ = family.T Delta * Fintype.card {e : G.Edge // G.left e = a} := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [mul_comm]

/--
Reduced edges over a fixed left vertex `a` and a fixed reader label `ξ` are
`T(Δ)` copies of the corresponding original per-label fiber.

Both `left` and `label` of a reduced edge are read off the same underlying
original edge `e.2.1.1`, so the joint `(left = a ∧ label = ξ)` fiber factors as
a `Σ` over the original `(left = a ∧ label = ξ)` fiber, each original edge
contributing exactly `T(Δ)` reduced copies (`section13ReducedEdgeOverOriginal`).
-/
theorem section13ReducedComposableGraph_labelFiberCard {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (a : G.A) (ξ : G.Omega) :
    @Fintype.card
        {e : section13ReducedEdge family Delta G //
          (section13ReducedComposableGraph family Delta G).left e = a ∧
            (section13ReducedComposableGraph family Delta G).label e = ξ}
        (Fintype.ofFinite _) =
      family.T Delta *
        @Fintype.card {e : G.Edge // G.left e = a ∧ G.label e = ξ} (Fintype.ofFinite _) := by
  classical
  let equiv :
      {e : section13ReducedEdge family Delta G //
          (section13ReducedComposableGraph family Delta G).left e = a ∧
            (section13ReducedComposableGraph family Delta G).label e = ξ} ≃
        Sigma fun e : {e : G.Edge // G.left e = a ∧ G.label e = ξ} =>
          section13ReducedEdgeOverOriginal family Delta G e.1 :=
    { toFun := fun x => by
        rcases x with ⟨⟨bi, incoming, mult⟩, hcond⟩
        rcases bi with ⟨b, i⟩
        rcases incoming with ⟨e, hright⟩
        cases hright
        exact ⟨⟨e, hcond⟩, ⟨i, mult⟩⟩
      invFun := fun x => by
        rcases x with ⟨e, i, mult⟩
        exact ⟨⟨⟨G.right e.1, i⟩, ⟨⟨e.1, rfl⟩, mult⟩⟩, e.2⟩
      left_inv := by
        intro x
        rcases x with ⟨⟨bi, incoming, mult⟩, hcond⟩
        rcases bi with ⟨b, i⟩
        rcases incoming with ⟨e, hright⟩
        cases hright
        rfl
      right_inv := by
        intro x
        rcases x with ⟨e, i, mult⟩
        rfl }
  have hcard :
      Fintype.card
          {e : section13ReducedEdge family Delta G //
            (section13ReducedComposableGraph family Delta G).left e = a ∧
              (section13ReducedComposableGraph family Delta G).label e = ξ} =
        family.T Delta *
          Fintype.card {e : G.Edge // G.left e = a ∧ G.label e = ξ} := by
    calc
      Fintype.card
          {e : section13ReducedEdge family Delta G //
            (section13ReducedComposableGraph family Delta G).left e = a ∧
              (section13ReducedComposableGraph family Delta G).label e = ξ}
          = Fintype.card
              (Sigma fun e : {e : G.Edge // G.left e = a ∧ G.label e = ξ} =>
                section13ReducedEdgeOverOriginal family Delta G e.1) :=
            Fintype.card_congr equiv
      _ = ∑ e : {e : G.Edge // G.left e = a ∧ G.label e = ξ},
            Fintype.card (section13ReducedEdgeOverOriginal family Delta G e.1) :=
            Fintype.card_sigma
      _ = ∑ _e : {e : G.Edge // G.left e = a ∧ G.label e = ξ}, family.T Delta := by
            simp [section13ReducedEdgeOverOriginal_card]
      _ = family.T Delta *
            Fintype.card {e : G.Edge // G.left e = a ∧ G.label e = ξ} := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [Subsingleton.elim (Fintype.ofFinite _)
        (id (Subtype.fintype _) :
          Fintype {e : section13ReducedEdge family Delta G //
            (section13ReducedComposableGraph family Delta G).left e = a ∧
              (section13ReducedComposableGraph family Delta G).label e = ξ}),
      Subsingleton.elim (Fintype.ofFinite _)
        (id (Subtype.fintype _) :
          Fintype {e : G.Edge // G.left e = a ∧ G.label e = ξ})]
  exact hcard

/-- Section 13 increases graph size by at most the factor `T(Δ)+1`. -/
theorem section13ReducedComposableGraph_size_le {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) :
    Fintype.card (section13ReducedComposableGraph family Delta G).A +
        Fintype.card (section13ReducedComposableGraph family Delta G).B +
          Fintype.card (section13ReducedComposableGraph family Delta G).Edge
      ≤ (family.T Delta + 1) *
          (Fintype.card G.A + Fintype.card G.B + Fintype.card G.Edge) := by
  classical
  change Fintype.card G.A + Fintype.card (section13ReducedRight G) +
        Fintype.card (section13ReducedEdge family Delta G)
      ≤ (family.T Delta + 1) *
          (Fintype.card G.A + Fintype.card G.B + Fintype.card G.Edge)
  rw [section13ReducedRight_card G, section13ReducedEdge_card family Delta G]
  nlinarith [Nat.zero_le (Fintype.card G.A), Nat.zero_le (Fintype.card G.B),
    Nat.zero_le (Fintype.card G.Edge), family.T_pos Delta]

/-! ## Section 13 reduced reader objects -/

/-- Section 13 right-degree reduction of a left-evaluator graph. -/
noncomputable def section13ReducedLeftEvalGraph
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple) :
    LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple where
  graph := section13ReducedComposableGraph family Delta G.graph
  tupleIndex := G.tupleIndex
  eval := G.eval
  evaluatorDegree := family.T Delta * G.evaluatorDegree
  tupleMultiplicity := G.tupleMultiplicity
  tupleMultiplicity_pos := G.tupleMultiplicity_pos
  evaluatorDegree_eq := by
    intro a
    exact (section13ReducedComposableGraph_leftDegree family Delta G.graph a).trans
      (congrArg (family.T Delta * ·) (G.evaluatorDegree_eq a))
  tupleIndex_regular := G.tupleIndex_regular

/--
Proposition 13.2, read part for left evaluators: the reduced
edge reads exactly what its corresponding original edge reads.  The right label
does not enter the left-evaluator read predicate.
-/
theorem section13ReducedLeftEvalGraph_edgeReads_iff
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : LeftComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (CA : G.graph.A → SigmaA.Decoded) (CB : G.graph.B → SigmaB.Decoded)
    (CBbar : section13ReducedRight G.graph → SigmaB.Decoded)
    (e : section13ReducedEdge family Delta G.graph) (f : D.Decoded) :
    (section13ReducedLeftEvalGraph family Delta G).EdgeReadsUnder CA CBbar e f ↔
      G.EdgeReadsUnder CA CB e.2.1.1 f := by
  rcases e with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
  cases hright
  rfl

/-- The right-evaluator tuple fibers are copied `degright` times by Section 13. -/
theorem section13ReducedRight_tupleIndex_regular
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (i : Fin N) :
    Fintype.card
        {bi : section13ReducedRight G.graph // G.tupleIndex bi.1 = i} =
      G.tupleMultiplicity * G.evaluatorDegree := by
  classical
  let equiv :
      {bi : section13ReducedRight G.graph // G.tupleIndex bi.1 = i} ≃
        Sigma fun b : {b : G.graph.B // G.tupleIndex b = i} =>
          Fin (G.graph.rightDegreeAt b.1) :=
    { toFun := fun x => by
        rcases x with ⟨⟨b, j⟩, htuple⟩
        exact ⟨⟨b, htuple⟩, j⟩
      invFun := fun x => by
        rcases x with ⟨b, j⟩
        exact ⟨⟨b.1, j⟩, b.2⟩
      left_inv := by
        intro x
        rcases x with ⟨⟨b, j⟩, htuple⟩
        rfl
      right_inv := by
        intro x
        rcases x with ⟨b, j⟩
        rfl }
  calc
    Fintype.card {bi : section13ReducedRight G.graph // G.tupleIndex bi.1 = i}
        = Fintype.card
            (Sigma fun b : {b : G.graph.B // G.tupleIndex b = i} =>
              Fin (G.graph.rightDegreeAt b.1)) :=
          Fintype.card_congr equiv
    _ = ∑ b : {b : G.graph.B // G.tupleIndex b = i},
          Fintype.card (Fin (G.graph.rightDegreeAt b.1)) := Fintype.card_sigma
    _ = ∑ _b : {b : G.graph.B // G.tupleIndex b = i}, G.evaluatorDegree := by
          simp [G.evaluatorDegree_eq]
    _ = G.tupleMultiplicity * G.evaluatorDegree := by
          rw [Finset.sum_const, Finset.card_univ, G.tupleIndex_regular i]
          simp [mul_comm]

/-- Section 13 right-degree reduction of a right-evaluator graph. -/
noncomputable def section13ReducedRightEvalGraph
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (hevaluatorOrEmpty : 0 < G.evaluatorDegree ∨ N = 0) :
    RightComposableEvaluationGraph D SigmaA SigmaB k N tuple where
  graph := section13ReducedComposableGraph family Delta G.graph
  tupleIndex := fun bi => G.tupleIndex bi.1
  eval := fun bi => G.eval bi.1
  evaluatorDegree := family.T Delta
  tupleMultiplicity :=
    if N = 0 then 1 else G.tupleMultiplicity * G.evaluatorDegree
  tupleMultiplicity_pos := by
    by_cases hN : N = 0
    · simp [hN]
    · have hevaluator : 0 < G.evaluatorDegree := by
        rcases hevaluatorOrEmpty with hevaluator | hN'
        · exact hevaluator
        · exact False.elim (hN hN')
      simp [hN, Nat.mul_pos G.tupleMultiplicity_pos hevaluator]
  evaluatorDegree_eq := by
    intro bi
    exact section13ReducedComposableGraph_rightDegree family Delta G.graph bi
  tupleIndex_regular := by
    intro i
    by_cases hN : N = 0
    · subst N
      exact Fin.elim0 i
    · rw [ite_eq_right hN]
      exact section13ReducedRight_tupleIndex_regular G i

/--
Proposition 13.6, read part for right evaluators: after
identifying the copied right label with the original one, reduced and original
edge reads coincide.
-/
theorem section13ReducedRightEvalGraph_edgeReads_iff
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : RightComposableEvaluationGraph D SigmaA SigmaB k N tuple)
    (hevaluatorOrEmpty : 0 < G.evaluatorDegree ∨ N = 0)
    (CA : G.graph.A → SigmaA.Decoded) (CB : G.graph.B → SigmaB.Decoded)
    (CBbar : section13ReducedRight G.graph → SigmaB.Decoded)
    (e : section13ReducedEdge family Delta G.graph) (f : D.Decoded)
    (hCB : CB e.1.1 = CBbar e.1) :
    (section13ReducedRightEvalGraph family Delta G hevaluatorOrEmpty).EdgeReadsUnder
        CA CBbar e f ↔
      G.EdgeReadsUnder CA CB e.2.1.1 f := by
  rcases e with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
  cases hright
  simp [RightComposableEvaluationGraph.EdgeReadsUnder,
    RightComposableEvaluationGraph.EdgeReads, RightComposableEvaluationGraph.VertexReads,
    section13ReducedRightEvalGraph, section13ReducedComposableGraph, hCB]

/-- Section 13 reduced left target reader.  The list-decoding field is exactly
Lemma 13.3. -/
noncomputable def section13ReducedLeftTargetReader
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : LeftTargetReaderLDRC D Target k N tuple)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    LeftTargetReaderLDRC D Target k N tuple where
  SigmaA := C.SigmaA
  evalGraph := section13ReducedLeftEvalGraph family Delta C.evalGraph
  quality := rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta C.quality hlt
  soundnessConstant := C.soundnessConstant + 2
  soundnessConstant_pos := by linarith [C.soundnessConstant_pos]
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, fun bi => CB bi.1, ?_⟩
    intro e
    rcases e with ⟨bi, incoming, mult⟩
    rcases bi with ⟨b, i⟩
    rcases incoming with ⟨e, hright⟩
    cases hright
    exact h e
  listDecoding := by
    classical
    intro CBbar δ hδ hδ_lt
    have hδred :
        rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
          C.quality.deltaMin ≤ δ := by
      simpa [rightDegreeReductionQuality] using hδ
    have hδ_pos : 0 < δ :=
      rightDegreeReduction_delta_pos_of_deltaMin_le C.quality.deltaMin_pos hδred
    have hmin : C.quality.deltaMin ≤ δ ^ (2 : ℕ) :=
      rightDegreeReduction_deltaMin_le_sq_of_deltaMin_le
        (le_of_lt C.quality.deltaMin_pos) hδred
    have hsq : δ ^ (2 : ℕ) < 1 :=
      rightDegreeReduction_sq_lt_one_of_deltaMin_le hδred hδ_lt
    have hbound_nonneg : 0 ≤ C.quality.listMax.bound (δ ^ (2 : ℕ)) := by
      have hδ2 : 0 < δ ^ (2 : ℕ) := by positivity
      exact le_of_lt (C.quality.listMax.positive _ hδ2 hsq)
    by_cases htarget : Nonempty Target.Decoded
    · obtain ⟨default⟩ := htarget
      let slotMessages : Fin (Nat.floor ((1 : ℝ) / δ)) → List D.Decoded :=
        fun j =>
          (C.listDecoding
            (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
            hmin hsq).choose
      let messages : List D.Decoded :=
        (List.finRange (Nat.floor ((1 : ℝ) / δ))).flatMap slotMessages
      refine ⟨messages, ?_, ?_⟩
      · refine section13_floor_inv_flatMap_length_le hδ_pos hbound_nonneg slotMessages ?_
        intro j
        exact (C.listDecoding
          (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
          hmin hsq).choose_spec.1
      · intro CA
        let uncovered : section13ReducedEdge family Delta C.evalGraph.graph → Prop :=
          fun ebar =>
            (section13ReducedComposableGraph family Delta C.evalGraph.graph).SatisfiesEdgeUnder
              CA CBbar ebar ∧
            CBbar ebar.1 ∉
              section13HeavyCopyValues C.evalGraph.graph CBbar δ ebar.1.1
        let oldBad : section13ReducedEdge family Delta C.evalGraph.graph → Prop :=
          fun ebar =>
            ∃ j : Fin (Nat.floor ((1 : ℝ) / δ)),
              C.evalGraph.graph.SatisfiesEdgeUnder CA
                  (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                  ebar.2.1.1 ∧
                ∀ f ∈ slotMessages j,
                  ¬ C.evalGraph.EdgeReadsUnder CA
                    (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                    ebar.2.1.1 f
        have hsplit : ∀ ebar,
            ((section13ReducedComposableGraph family Delta C.evalGraph.graph).SatisfiesEdgeUnder
                CA CBbar ebar ∧
              ∀ f, f ∈ messages →
                ¬ (section13ReducedLeftEvalGraph family Delta C.evalGraph).EdgeReadsUnder
                  CA CBbar ebar f) →
            uncovered ebar ∨ oldBad ebar := by
          intro ebar hbad
          rcases hbad with ⟨hsatbar, hnoreadbar⟩
          by_cases hheavy :
              CBbar ebar.1 ∈
                section13HeavyCopyValues C.evalGraph.graph CBbar δ ebar.1.1
          · have hdeg : 0 < C.evalGraph.graph.rightDegreeAt ebar.1.1 := by
              rcases ebar with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
              exact Fintype.card_pos_iff.2 ⟨⟨e, hright⟩⟩
            obtain ⟨j, hj⟩ :=
              section13_mem_heavyCopyValues_imp_exists_slot C.evalGraph.graph
                CBbar hδ_pos default ebar.1.1 hdeg hheavy
            refine Or.inr ⟨j, ?_, ?_⟩
            · exact
                (section13ReducedComposableGraph_satisfies_iff family Delta C.evalGraph.graph
                  CA
                  (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                  CBbar ebar hj).1 hsatbar
            · intro f hf hread
              exact hnoreadbar f
                (by
                  exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, hf⟩)
                ((section13ReducedLeftEvalGraph_edgeReads_iff family Delta C.evalGraph
                  CA
                  (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                  CBbar ebar f).2 hread)
          · exact Or.inl ⟨hsatbar, hheavy⟩
        have hbad_le :
            @Probability.eventProb (section13ReducedEdge family Delta C.evalGraph.graph)
                (section13ReducedEdge.reducedEdgeFintype family Delta C.evalGraph.graph)
                (fun ebar =>
                  (section13ReducedComposableGraph family Delta C.evalGraph.graph).SatisfiesEdgeUnder
                    CA CBbar ebar ∧
                  ∀ f, f ∈ messages →
                    ¬ (section13ReducedLeftEvalGraph family Delta C.evalGraph).EdgeReadsUnder
                      CA CBbar ebar f)
              ≤ Probability.eventProb uncovered + Probability.eventProb oldBad := by
          calc
            @Probability.eventProb (section13ReducedEdge family Delta C.evalGraph.graph)
                (section13ReducedEdge.reducedEdgeFintype family Delta C.evalGraph.graph)
                (fun ebar =>
                  (section13ReducedComposableGraph family Delta C.evalGraph.graph).SatisfiesEdgeUnder
                    CA CBbar ebar ∧
                  ∀ f, f ∈ messages →
                    ¬ (section13ReducedLeftEvalGraph family Delta C.evalGraph).EdgeReadsUnder
                      CA CBbar ebar f)
                ≤ Probability.eventProb (fun ebar => uncovered ebar ∨ oldBad ebar) :=
                  Probability.eventProb_mono hsplit
            _ ≤ Probability.eventProb uncovered + Probability.eventProb oldBad :=
                  Probability.eventProb_or_le uncovered oldBad
        have huncovered : Probability.eventProb uncovered ≤ 2 * δ := by
          simpa [uncovered] using
            section13_prop131_uncoveredEventProb_le family Delta C.evalGraph.graph
              CA CBbar (deltaMin := C.quality.deltaMin) hδred
        have holdBad : Probability.eventProb oldBad ≤ C.soundnessConstant * δ := by
          calc
            Probability.eventProb oldBad
                ≤ ∑ j : Fin (Nat.floor ((1 : ℝ) / δ)),
                    @Probability.eventProb (section13ReducedEdge family Delta C.evalGraph.graph)
                      (section13ReducedEdge.reducedEdgeFintype family Delta C.evalGraph.graph)
                      (fun ebar =>
                        C.evalGraph.graph.SatisfiesEdgeUnder CA
                            (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                            ebar.2.1.1 ∧
                          ∀ f ∈ slotMessages j,
                            ¬ C.evalGraph.EdgeReadsUnder CA
                              (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                              ebar.2.1.1 f) := by
                  simpa [oldBad] using
                    Probability.eventProb_exists_le_sum
                      (fun j : Fin (Nat.floor ((1 : ℝ) / δ)) =>
                        fun ebar : section13ReducedEdge family Delta C.evalGraph.graph =>
                          C.evalGraph.graph.SatisfiesEdgeUnder CA
                              (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                              ebar.2.1.1 ∧
                            ∀ f ∈ slotMessages j,
                              ¬ C.evalGraph.EdgeReadsUnder CA
                                (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                                ebar.2.1.1 f)
            _ ≤ ∑ _j : Fin (Nat.floor ((1 : ℝ) / δ)),
                    C.soundnessConstant * δ ^ (2 : ℕ) := by
                  refine Finset.sum_le_sum ?_
                  intro j _hj
                  exact le_trans
                    (section13ReducedEdge_eventProb_original_le family Delta C.evalGraph.graph
                      (fun e =>
                        C.evalGraph.graph.SatisfiesEdgeUnder CA
                            (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j) e ∧
                          ∀ f ∈ slotMessages j,
                            ¬ C.evalGraph.EdgeReadsUnder CA
                              (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                              e f))
                    ((C.listDecoding
                      (section13HeavyCopyAssignment C.evalGraph.graph CBbar δ default j)
                      hmin hsq).choose_spec.2 CA)
            _ = (Nat.floor ((1 : ℝ) / δ) : ℝ) *
                    (C.soundnessConstant * δ ^ (2 : ℕ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (1 / δ) * (C.soundnessConstant * δ ^ (2 : ℕ)) := by
                  refine mul_le_mul_of_nonneg_right ?_
                    (mul_nonneg (le_of_lt C.soundnessConstant_pos) (by positivity))
                  exact Nat.floor_le (by positivity)
            _ = C.soundnessConstant * δ := by
                  field_simp [ne_of_gt hδ_pos]
        have htotal : Probability.eventProb uncovered + Probability.eventProb oldBad ≤
            (C.soundnessConstant + 2) * δ := by
          nlinarith [huncovered, holdBad]
        exact le_trans hbad_le htotal
    · have hEmptyTarget : IsEmpty Target.Decoded := not_nonempty_iff.1 htarget
      have hEmptyRight : IsEmpty (section13ReducedRight C.evalGraph.graph) :=
        ⟨fun bi => hEmptyTarget.elim (CBbar bi)⟩
      let : IsEmpty (section13ReducedRight C.evalGraph.graph) := hEmptyRight
      refine ⟨[], ?_, ?_⟩
      · norm_num
        change (0 : ℝ) ≤
          (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
            C.quality hlt).listMax.bound δ
        dsimp [rightDegreeReductionQuality, rightDegreeReductionListBound,
          rightDegreeReductionListMax]
        positivity
      · intro CA
        have hzero :=
          section13ReducedEdge_eventProb_eq_zero_of_isEmpty_right family Delta
            C.evalGraph.graph
            (fun ebar : section13ReducedEdge family Delta C.evalGraph.graph =>
              (section13ReducedComposableGraph family Delta C.evalGraph.graph).SatisfiesEdgeUnder
                CA CBbar ebar)
        have hzero' :
            (Probability.eventProb fun e : (section13ReducedLeftEvalGraph family Delta C.evalGraph).graph.Edge =>
                (section13ReducedLeftEvalGraph family Delta C.evalGraph).graph.SatisfiesEdgeUnder
                  CA CBbar e ∧
                ∀ f, f ∈ ([] : List D.Decoded) →
                  ¬ (section13ReducedLeftEvalGraph family Delta C.evalGraph).EdgeReadsUnder
                    CA CBbar e f) = 0 := by
          change
            (Probability.eventProb fun e : section13ReducedEdge family Delta C.evalGraph.graph =>
              (section13ReducedComposableGraph family Delta C.evalGraph.graph).SatisfiesEdgeUnder
                CA CBbar e ∧
              ∀ f, f ∈ ([] : List D.Decoded) →
                ¬ (section13ReducedLeftEvalGraph family Delta C.evalGraph).EdgeReadsUnder
                  CA CBbar e f) = 0
          simpa using hzero
        exact le_trans (le_of_eq hzero')
          (mul_nonneg (by linarith [C.soundnessConstant_pos]) (le_of_lt hδ_pos))

/-- Section 13 right-degree reduction of a left point-evaluator graph. -/
noncomputable def section13ReducedLeftPointEvalGraph
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (hpointDegree : 0 < G.pointDegree) :
    LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple where
  base := section13ReducedLeftEvalGraph family Delta G.base
  point := fun bi => G.point bi.1
  evalPoint := fun bi => G.evalPoint bi.1
  pointDegree := family.T Delta
  pointMultiplicity := G.pointMultiplicity * G.pointDegree
  pointMultiplicity_pos := Nat.mul_pos G.pointMultiplicity_pos hpointDegree
  pointDegree_eq := by
    intro bi
    exact section13ReducedComposableGraph_rightDegree family Delta G.base.graph bi
  point_regular := by
    intro p
    classical
    let equiv :
        {bi : section13ReducedRight G.base.graph // G.point bi.1 = p} ≃
          Sigma fun b : {b : G.base.graph.B // G.point b = p} =>
            Fin (G.base.graph.rightDegreeAt b.1) :=
      { toFun := fun x => by
          rcases x with ⟨⟨b, i⟩, hpoint⟩
          exact ⟨⟨b, hpoint⟩, i⟩
        invFun := fun x => by
          rcases x with ⟨b, i⟩
          exact ⟨⟨b.1, i⟩, b.2⟩
        left_inv := by
          intro x
          rcases x with ⟨⟨b, i⟩, hpoint⟩
          rfl
        right_inv := by
          intro x
          rcases x with ⟨b, i⟩
          rfl }
    calc
      Fintype.card {bi : section13ReducedRight G.base.graph // G.point bi.1 = p}
          = Fintype.card
              (Sigma fun b : {b : G.base.graph.B // G.point b = p} =>
                Fin (G.base.graph.rightDegreeAt b.1)) :=
            Fintype.card_congr equiv
      _ = ∑ b : {b : G.base.graph.B // G.point b = p},
            Fintype.card (Fin (G.base.graph.rightDegreeAt b.1)) := Fintype.card_sigma
      _ = ∑ _b : {b : G.base.graph.B // G.point b = p}, G.pointDegree := by
            simp [G.pointDegree_eq]
      _ = G.pointMultiplicity * G.pointDegree := by
            rw [Finset.sum_const, Finset.card_univ, G.point_regular p]
            simp [mul_comm]

/--
Proposition 13.4, read part for left point-readers.  The
tuple read is the left-evaluator identity and the point read is copied from
`b` to every cloud vertex `⟨b,i⟩`.
-/
theorem section13ReducedLeftPointEvalGraph_edgeReads_iff
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : LeftTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (hpointDegree : 0 < G.pointDegree)
    (CA : G.base.graph.A → SigmaA.Decoded) (CB : G.base.graph.B → SigmaB.Decoded)
    (CBbar : section13ReducedRight G.base.graph → SigmaB.Decoded)
    (e : section13ReducedEdge family Delta G.base.graph) (f : D.Decoded)
    (hCB : CB e.1.1 = CBbar e.1) :
    (section13ReducedLeftPointEvalGraph family Delta G hpointDegree).EdgeReadsUnder
        CA CBbar e f ↔
      G.EdgeReadsUnder CA CB e.2.1.1 f := by
  rcases e with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
  cases hright
  simp [LeftTuplePointEvaluationGraph.EdgeReadsUnder,
    LeftTuplePointEvaluationGraph.EdgeReads,
    LeftTuplePointEvaluationGraph.PointVertexReads,
    LeftComposableEvaluationGraph.EdgeReads,
    LeftComposableEvaluationGraph.VertexReads,
    section13ReducedLeftPointEvalGraph, section13ReducedLeftEvalGraph,
    section13ReducedComposableGraph, hCB]

/-- Section 13 reduced left point reader.  The list-decoding field is exactly
Lemma 13.5. -/
noncomputable def section13ReducedLeftPointReader
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : LeftPointReaderLDRC D Target k N tuple)
    (hpointDegree : 0 < C.evalGraph.pointDegree)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    LeftPointReaderLDRC D Target k N tuple where
  SigmaA := C.SigmaA
  evalGraph := section13ReducedLeftPointEvalGraph family Delta C.evalGraph hpointDegree
  quality := rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta C.quality hlt
  soundnessConstant := C.soundnessConstant + 2
  soundnessConstant_pos := by linarith [C.soundnessConstant_pos]
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, fun bi => CB bi.1, ?_⟩
    intro e
    rcases e with ⟨bi, incoming, mult⟩
    rcases bi with ⟨b, i⟩
    rcases incoming with ⟨e, hright⟩
    cases hright
    exact h e
  listDecoding := by
    intro CBbar δ hδ hδ_lt
    exact section13_listDecodingLift family Delta C.evalGraph.base.graph
      C.quality hlt C.soundnessConstant C.soundnessConstant_pos
      (fun CA CB e f => C.evalGraph.EdgeReadsUnder CA CB e f)
      (fun CA CBbar e f =>
        (section13ReducedLeftPointEvalGraph family Delta C.evalGraph hpointDegree).EdgeReadsUnder
          CA CBbar e f)
      C.listDecoding
      (by
        intro CA CB CBbar e f hCB
        exact section13ReducedLeftPointEvalGraph_edgeReads_iff family Delta
          C.evalGraph hpointDegree CA CB CBbar e f hCB)
      CBbar hδ hδ_lt

/-- Section 13 reduced right reader.  The list-decoding field is exactly
Lemma 13.7. -/
noncomputable def section13ReducedRightReader
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : RightReaderLDRC D Target k N tuple)
    (hevaluatorOrEmpty : 0 < C.evalGraph.evaluatorDegree ∨ N = 0)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    RightReaderLDRC D Target k N tuple where
  SigmaA := C.SigmaA
  evalGraph := section13ReducedRightEvalGraph family Delta C.evalGraph hevaluatorOrEmpty
  quality := rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta C.quality hlt
  soundnessConstant := C.soundnessConstant + 2
  soundnessConstant_pos := by linarith [C.soundnessConstant_pos]
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, fun bi => CB bi.1, ?_⟩
    intro e
    rcases e with ⟨bi, incoming, mult⟩
    rcases bi with ⟨b, i⟩
    rcases incoming with ⟨e, hright⟩
    cases hright
    exact h e
  listDecoding := by
    intro CBbar δ hδ hδ_lt
    exact section13_listDecodingLift family Delta C.evalGraph.graph
      C.quality hlt C.soundnessConstant C.soundnessConstant_pos
      (fun CA CB e f => C.evalGraph.EdgeReadsUnder CA CB e f)
      (fun CA CBbar e f =>
        (section13ReducedRightEvalGraph family Delta C.evalGraph hevaluatorOrEmpty).EdgeReadsUnder
          CA CBbar e f)
      C.listDecoding
      (by
        intro CA CB CBbar e f hCB
        exact section13ReducedRightEvalGraph_edgeReads_iff family Delta
          C.evalGraph hevaluatorOrEmpty CA CB CBbar e f hCB)
      CBbar hδ hδ_lt

/-- Section 13 right-degree reduction of a right point-evaluator graph. -/
noncomputable def section13ReducedRightPointEvalGraph
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (hevaluatorOrZero : 0 < G.base.evaluatorDegree ∨ N = 0) :
    RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple where
  base := section13ReducedRightEvalGraph family Delta G.base hevaluatorOrZero
  point := G.point
  evalPoint := G.evalPoint
  pointDegree := family.T Delta * G.pointDegree
  pointMultiplicity := G.pointMultiplicity
  pointMultiplicity_pos := G.pointMultiplicity_pos
  pointDegree_eq := by
    intro a
    exact (section13ReducedComposableGraph_leftDegree family Delta G.base.graph a).trans
      (congrArg (family.T Delta * ·) (G.pointDegree_eq a))
  point_regular := G.point_regular

/--
Proposition 13.8, read part for right point-readers.  The
right tuple read uses the copied cloud label, while the point read remains on
the unchanged left/query side.
-/
theorem section13ReducedRightPointEvalGraph_edgeReads_iff
    {D SigmaA SigmaB : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : RightTuplePointEvaluationGraph D SigmaA SigmaB k N tuple)
    (hevaluatorOrZero : 0 < G.base.evaluatorDegree ∨ N = 0)
    (CA : G.base.graph.A → SigmaA.Decoded) (CB : G.base.graph.B → SigmaB.Decoded)
    (CBbar : section13ReducedRight G.base.graph → SigmaB.Decoded)
    (e : section13ReducedEdge family Delta G.base.graph) (f : D.Decoded)
    (hCB : CB e.1.1 = CBbar e.1) :
    (section13ReducedRightPointEvalGraph family Delta G hevaluatorOrZero).EdgeReadsUnder
        CA CBbar e f ↔
      G.EdgeReadsUnder CA CB e.2.1.1 f := by
  rcases e with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
  cases hright
  simp [RightTuplePointEvaluationGraph.EdgeReadsUnder,
    RightTuplePointEvaluationGraph.EdgeReads,
    RightTuplePointEvaluationGraph.PointVertexReads,
    RightComposableEvaluationGraph.EdgeReads,
    RightComposableEvaluationGraph.VertexReads,
    section13ReducedRightPointEvalGraph, section13ReducedRightEvalGraph,
    section13ReducedComposableGraph, hCB]

/-- Section 13 reduced right point reader.  The list-decoding field is exactly
Lemma 13.9. -/
noncomputable def section13ReducedRightPointReader
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : RightPointReaderLDRC D Target k N tuple)
    (hevaluatorOrZero : 0 < C.evalGraph.base.evaluatorDegree ∨ N = 0)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    RightPointReaderLDRC D Target k N tuple where
  SigmaA := C.SigmaA
  evalGraph := section13ReducedRightPointEvalGraph family Delta C.evalGraph hevaluatorOrZero
  quality := rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta C.quality hlt
  soundnessConstant := C.soundnessConstant + 2
  soundnessConstant_pos := by linarith [C.soundnessConstant_pos]
  encoding := by
    intro f
    rcases C.encoding f with ⟨CA, CB, h⟩
    refine ⟨CA, fun bi => CB bi.1, ?_⟩
    intro e
    rcases e with ⟨bi, incoming, mult⟩
    rcases bi with ⟨b, i⟩
    rcases incoming with ⟨e, hright⟩
    cases hright
    exact h e
  listDecoding := by
    intro CBbar δ hδ hδ_lt
    exact section13_listDecodingLift family Delta C.evalGraph.base.graph
      C.quality hlt C.soundnessConstant C.soundnessConstant_pos
      (fun CA CB e f => C.evalGraph.EdgeReadsUnder CA CB e f)
      (fun CA CBbar e f =>
        (section13ReducedRightPointEvalGraph family Delta C.evalGraph hevaluatorOrZero).EdgeReadsUnder
          CA CBbar e f)
      C.listDecoding
      (by
        intro CA CB CBbar e f hCB
        exact section13ReducedRightPointEvalGraph_edgeReads_iff family Delta
          C.evalGraph hevaluatorOrZero CA CB CBbar e f hCB)
      CBbar hδ hδ_lt

/-- Graph-size bound for the reduced left target reader. -/
theorem section13ReducedLeftTargetReader_graphSize_le
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : LeftTargetReaderLDRC D Target k N tuple)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    LeftTargetReaderLDRC.graphSize
        (section13ReducedLeftTargetReader family Delta C hlt) ≤
      (family.T Delta + 1) * LeftTargetReaderLDRC.graphSize C := by
  classical
  unfold LeftTargetReaderLDRC.graphSize section13ReducedLeftTargetReader
  exact section13ReducedComposableGraph_size_le family Delta C.evalGraph.graph

/-- Graph-size bound for the reduced left point reader. -/
theorem section13ReducedLeftPointReader_graphSize_le
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : LeftPointReaderLDRC D Target k N tuple)
    (hpointDegree : 0 < C.evalGraph.pointDegree)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    LeftPointReaderLDRC.graphSize
        (section13ReducedLeftPointReader family Delta C hpointDegree hlt) ≤
      (family.T Delta + 1) * LeftPointReaderLDRC.graphSize C := by
  classical
  unfold LeftPointReaderLDRC.graphSize section13ReducedLeftPointReader
  exact section13ReducedComposableGraph_size_le family Delta C.evalGraph.base.graph

/-- Graph-size bound for the reduced right reader. -/
theorem section13ReducedRightReader_graphSize_le
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : RightReaderLDRC D Target k N tuple)
    (hevaluatorOrEmpty : 0 < C.evalGraph.evaluatorDegree ∨ N = 0)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    RightReaderLDRC.graphSize
        (section13ReducedRightReader family Delta C hevaluatorOrEmpty hlt) ≤
      (family.T Delta + 1) * RightReaderLDRC.graphSize C := by
  classical
  unfold RightReaderLDRC.graphSize section13ReducedRightReader
  exact section13ReducedComposableGraph_size_le family Delta C.evalGraph.graph

/-- Graph-size bound for the reduced right point reader. -/
theorem section13ReducedRightPointReader_graphSize_le
    {D Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (C : RightPointReaderLDRC D Target k N tuple)
    (hevaluatorOrZero : 0 < C.evalGraph.base.evaluatorDegree ∨ N = 0)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1) :
    RightPointReaderLDRC.graphSize
        (section13ReducedRightPointReader family Delta C hevaluatorOrZero hlt) ≤
      (family.T Delta + 1) * RightPointReaderLDRC.graphSize C := by
  classical
  unfold RightPointReaderLDRC.graphSize section13ReducedRightPointReader
  exact section13ReducedComposableGraph_size_le family Delta C.evalGraph.base.graph

/-- The tuple-independent right-vertex cloud used by Section 13 after regularization. -/
def section13UniformRightCloud.{u} (B : Type u) (d : ℕ) : Type u :=
  Σ _ : B, Fin d

/-- The tuple-independent non-uniform right-vertex cloud `Σ b, [d(b)]`.

This is the RM◇Had-LR case of Section 13 before right regularization: the
original reader has a tuple-independent right-degree profile, but the
profile need not be constant. -/
def section13ProfileRightCloud.{u} (B : Type u) (degree : B → ℕ) : Type u :=
  Σ b : B, Fin (degree b)

namespace section13ProfileRightCloud

variable {B : Type u}

noncomputable instance [Fintype B] (degree : B → ℕ) :
    Fintype (section13ProfileRightCloud B degree) := by
  dsimp [section13ProfileRightCloud]
  infer_instance

instance [DecidableEq B] (degree : B → ℕ) :
    DecidableEq (section13ProfileRightCloud B degree) := by
  dsimp [section13ProfileRightCloud]
  infer_instance

end section13ProfileRightCloud

/-- Heavy labels in a tuple-independent Section-13 profile cloud `Σ b, [d(b)]`. -/
noncomputable def section13ProfileHeavyCopyValues {B : Type*} {SigmaB : FunctionDomain}
    (degree : B → ℕ)
    (CBbar : section13ProfileRightCloud B degree → SigmaB.Decoded) (δ : ℝ) (b : B) :
    Finset SigmaB.Decoded := by
  classical
  exact (Finset.univ : Finset SigmaB.Decoded).filter
    (fun σ =>
      δ * (degree b : ℝ) ≤
        ((section13CloudFiber (fun i : Fin (degree b) => CBbar ⟨b, i⟩)
          σ).card : ℝ))

/-- There are at most `floor(1/δ)` heavy labels in each nonempty profile cloud. -/
theorem section13ProfileHeavyCopyValues_card_le_floor {B : Type*} {SigmaB : FunctionDomain}
    (degree : B → ℕ)
    (CBbar : section13ProfileRightCloud B degree → SigmaB.Decoded) {δ : ℝ}
    (hδ : 0 < δ) (b : B) (hdeg : 0 < degree b) :
    (section13ProfileHeavyCopyValues degree CBbar δ b).card ≤
      Nat.floor ((1 : ℝ) / δ) := by
  classical
  set label : Fin (degree b) → SigmaB.Decoded := fun i => CBbar ⟨b, i⟩
  set S : Finset SigmaB.Decoded := section13ProfileHeavyCopyValues degree CBbar δ b
  have h_each :
      ∀ σ ∈ S, δ * (degree b : ℝ) ≤
        ((section13CloudFiber label σ).card : ℝ) := by
    intro σ hσ
    simpa [S, section13ProfileHeavyCopyValues, label] using (Finset.mem_filter.mp hσ).2
  have hmass :
      (S.card : ℝ) * (δ * (degree b : ℝ)) ≤
        ∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ) := by
    calc
      (S.card : ℝ) * (δ * (degree b : ℝ))
          = ∑ _σ ∈ S, δ * (degree b : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ) :=
            Finset.sum_le_sum h_each
  have hsum_le :
      (∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ)) ≤
        (degree b : ℝ) := by
    calc
      (∑ σ ∈ S, ((section13CloudFiber label σ).card : ℝ))
          ≤ ∑ σ : SigmaB.Decoded, ((section13CloudFiber label σ).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ S)
              (fun σ _ _ => by positivity)
      _ = (degree b : ℝ) := by
            exact_mod_cast section13CloudFiber_univ_sum_card label
  have hn : 0 < (degree b : ℝ) := by exact_mod_cast hdeg
  have hcardδ : (S.card : ℝ) * δ ≤ 1 := by
    have hkey : (S.card : ℝ) * δ * (degree b : ℝ) ≤
        1 * (degree b : ℝ) := by
      nlinarith [le_trans hmass hsum_le]
    exact le_of_mul_le_mul_right hkey hn
  have hcardle : (S.card : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    exact hcardδ
  exact Nat.le_floor hcardle

/-- The padded heavy-label list for a tuple-independent Section-13 profile cloud. -/
noncomputable def section13ProfileHeavyCopyList {B : Type*} {SigmaB : FunctionDomain}
    (degree : B → ℕ)
    (CBbar : section13ProfileRightCloud B degree → SigmaB.Decoded) (δ : ℝ)
    (default : SigmaB.Decoded) (b : B) : List SigmaB.Decoded := by
  classical
  exact List.takeD (Nat.floor ((1 : ℝ) / δ))
    (section13ProfileHeavyCopyValues degree CBbar δ b).toList default

/-- The profile-cloud heavy-label list has exactly `floor(1/δ)` slots. -/
theorem section13ProfileHeavyCopyList_length {B : Type*} {SigmaB : FunctionDomain}
    (degree : B → ℕ)
    (CBbar : section13ProfileRightCloud B degree → SigmaB.Decoded) (δ : ℝ)
    (default : SigmaB.Decoded) (b : B) :
    (section13ProfileHeavyCopyList degree CBbar δ default b).length =
      Nat.floor ((1 : ℝ) / δ) := by
  classical
  unfold section13ProfileHeavyCopyList
  exact List.takeD_length _ _ _

/--
The `j`-th tuple-independent Section-13 heavy-copy assignment
`C_{B,j} : B → Σ_B,dec`.
-/
noncomputable def section13ProfileHeavyCopyAssignment {B : Type*} {SigmaB : FunctionDomain}
    (degree : B → ℕ)
    (CBbar : section13ProfileRightCloud B degree → SigmaB.Decoded) (δ : ℝ)
    (default : SigmaB.Decoded) (j : Fin (Nat.floor ((1 : ℝ) / δ))) :
    B → SigmaB.Decoded :=
  fun b => (section13ProfileHeavyCopyList degree CBbar δ default b).get
    (j.cast (section13ProfileHeavyCopyList_length degree CBbar δ default b).symm)

/-- Every profile-cloud heavy label appears in some padded heavy-copy slot. -/
theorem section13_mem_profileHeavyCopyValues_imp_exists_slot
    {B : Type*} {SigmaB : FunctionDomain}
    (degree : B → ℕ)
    (CBbar : section13ProfileRightCloud B degree → SigmaB.Decoded)
    {δ : ℝ} (hδ : 0 < δ) (default : SigmaB.Decoded) (b : B)
    (hdeg : 0 < degree b) {σ : SigmaB.Decoded}
    (hσ : σ ∈ section13ProfileHeavyCopyValues degree CBbar δ b) :
    ∃ j : Fin (Nat.floor ((1 : ℝ) / δ)),
      section13ProfileHeavyCopyAssignment degree CBbar δ default j b = σ := by
  classical
  have hlen_le : (section13ProfileHeavyCopyValues degree CBbar δ b).toList.length ≤
      Nat.floor ((1 : ℝ) / δ) := by
    rw [Finset.length_toList]
    exact section13ProfileHeavyCopyValues_card_le_floor degree CBbar hδ b hdeg
  have hmem : σ ∈ section13ProfileHeavyCopyList degree CBbar δ default b :=
    section13_mem_takeD_of_mem_of_length_le (Finset.mem_toList.2 hσ) hlen_le
  obtain ⟨n, hn⟩ := List.get_of_mem hmem
  refine ⟨n.cast (section13ProfileHeavyCopyList_length degree CBbar δ default b), ?_⟩
  unfold section13ProfileHeavyCopyAssignment
  rw [← hn]
  congr 1

namespace section13UniformRightCloud

variable {B : Type u}

noncomputable instance [Fintype B] (d : ℕ) : Fintype (section13UniformRightCloud B d) := by
  dsimp [section13UniformRightCloud]
  infer_instance

instance [DecidableEq B] (d : ℕ) : DecidableEq (section13UniformRightCloud B d) := by
  dsimp [section13UniformRightCloud]
  infer_instance

end section13UniformRightCloud

/--
The Section-13 cloud `Σ b, [deg_G(b)]` is identified with the fixed cloud
`Σ b₀, [d]` whenever the original right degree is uniformly `d`.
-/
noncomputable def section13ReducedRightUniformEquiv {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) {Bfixed : Type*}
    (bEquiv : G.B ≃ Bfixed) (d : ℕ)
    (hdegree : ∀ b : G.B, G.rightDegreeAt b = d) :
    section13ReducedRight G ≃ section13UniformRightCloud Bfixed d :=
by
  show (Σ b : G.B, Fin (G.rightDegreeAt b)) ≃
      (Σ b : Bfixed, Fin d)
  exact Equiv.sigmaCongr bEquiv
    (fun b => (Fin.castOrderIso (hdegree b) : Fin (G.rightDegreeAt b) ≃ Fin d))

@[simp]
theorem section13ReducedRightUniformEquiv_fst {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) {Bfixed : Type*}
    (bEquiv : G.B ≃ Bfixed) (d : ℕ)
    (hdegree : ∀ b : G.B, G.rightDegreeAt b = d)
    (bi : section13ReducedRight G) :
    (section13ReducedRightUniformEquiv G bEquiv d hdegree bi).1 = bEquiv bi.1 :=
  by
    rcases bi with ⟨_, i⟩
    rfl

/--
The Section-13 cloud `Σ b, [deg_G(b)]` is identified with a fixed
non-uniform profile cloud whenever the original right-degree profile is
tuple-independent.
-/
noncomputable def section13ReducedRightProfileEquiv {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (degree : G.B → ℕ)
    (hdegree : ∀ b : G.B, G.rightDegreeAt b = degree b) :
    section13ReducedRight G ≃ section13ProfileRightCloud G.B degree :=
by
  show (Σ b : G.B, Fin (G.rightDegreeAt b)) ≃
      (Σ b : G.B, Fin (degree b))
  exact Equiv.sigmaCongrRight
    (fun b => (Fin.castOrderIso (hdegree b) : Fin (G.rightDegreeAt b) ≃ Fin (degree b)))

@[simp]
theorem section13ReducedRightProfileEquiv_fst {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (degree : G.B → ℕ)
    (hdegree : ∀ b : G.B, G.rightDegreeAt b = degree b)
    (bi : section13ReducedRight G) :
    (section13ReducedRightProfileEquiv G degree hdegree bi).1 = bi.1 := by
  rcases bi with ⟨_, i⟩
  rfl

/--
Transporting a Section-13 cloud to a fixed degree profile preserves
the heavy-label predicate at every original right vertex.
-/
theorem section13HeavyCopyValues_mem_iff_profile {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (degree : G.B → ℕ)
    (hdegree : ∀ b : G.B, G.rightDegreeAt b = degree b)
    (CBprofile : section13ProfileRightCloud G.B degree → SigmaB.Decoded)
    (δ : ℝ) (b : G.B) (σ : SigmaB.Decoded) :
    σ ∈ section13HeavyCopyValues G
        (fun bi => CBprofile (section13ReducedRightProfileEquiv G degree hdegree bi))
        δ b ↔
      σ ∈ section13ProfileHeavyCopyValues degree CBprofile δ b := by
  classical
  let castEquiv : Fin (G.rightDegreeAt b) ≃ Fin (degree b) :=
    (Fin.castOrderIso (hdegree b) : Fin (G.rightDegreeAt b) ≃ Fin (degree b))
  have hcard :
      (section13CloudFiber
          (fun i : Fin (G.rightDegreeAt b) =>
            CBprofile (section13ReducedRightProfileEquiv G degree hdegree ⟨b, i⟩))
          σ).card =
        (section13CloudFiber
          (fun i : Fin (degree b) => CBprofile ⟨b, i⟩) σ).card := by
    change
      (section13CloudFiber
          (fun i : Fin (G.rightDegreeAt b) => CBprofile ⟨b, castEquiv i⟩)
          σ).card =
        (section13CloudFiber
          (fun i : Fin (degree b) => CBprofile ⟨b, i⟩) σ).card
    exact section13CloudFiber_card_comp_equiv castEquiv
      (fun i : Fin (degree b) => CBprofile ⟨b, i⟩) σ
  constructor
  · intro hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, by
      simpa [section13HeavyCopyValues, section13ProfileHeavyCopyValues, hdegree b, hcard]
        using (Finset.mem_filter.mp hσ).2⟩
  · intro hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, by
      simpa [section13HeavyCopyValues, section13ProfileHeavyCopyValues, hdegree b, hcard]
        using (Finset.mem_filter.mp hσ).2⟩

/--
If a transported cloud label is heavy, it appears in a tuple-independent
profile-heavy assignment slot.
-/
theorem section13_mem_heavyCopyValues_imp_profile_slot {SigmaA SigmaB : FunctionDomain}
    (G : ComposableConstraintGraph SigmaA SigmaB) (degree : G.B → ℕ)
    (hdegree : ∀ b : G.B, G.rightDegreeAt b = degree b)
    (CBprofile : section13ProfileRightCloud G.B degree → SigmaB.Decoded)
    {δ : ℝ} (hδ : 0 < δ) (default : SigmaB.Decoded) (b : G.B)
    (hdeg : 0 < G.rightDegreeAt b) {σ : SigmaB.Decoded}
    (hσ : σ ∈ section13HeavyCopyValues G
        (fun bi => CBprofile (section13ReducedRightProfileEquiv G degree hdegree bi))
        δ b) :
    ∃ j : Fin (Nat.floor ((1 : ℝ) / δ)),
      section13ProfileHeavyCopyAssignment degree CBprofile δ default j b = σ := by
  classical
  have hdeg_profile : 0 < degree b := by
    simpa [← hdegree b] using hdeg
  have hσ_profile :
      σ ∈ section13ProfileHeavyCopyValues degree CBprofile δ b :=
    (section13HeavyCopyValues_mem_iff_profile G degree hdegree CBprofile δ b σ).1 hσ
  exact section13_mem_profileHeavyCopyValues_imp_exists_slot
    degree CBprofile hδ default b hdeg_profile hσ_profile

/-- The tuple-independent uniform structure of the Section-13 reduced RM◇Had-LR. -/
noncomputable def section13ReducedUniformLeftReaderStructure
    (algorithm : RMHadLRConstructionAlgorithm) :
    UniformLeftReaderStructure algorithm.sourceDomain algorithm.tupleArity
      algorithm.tupleCount where
  SigmaA := algorithm.uniformStructure.SigmaA
  SigmaB := algorithm.uniformStructure.SigmaB
  A := algorithm.uniformStructure.A
  B := section13ProfileRightCloud algorithm.uniformStructure.B algorithm.rightDegreeProfile
  Omega := algorithm.uniformStructure.Omega
  fintypeA := algorithm.uniformStructure.fintypeA
  fintypeB := by
    classical
    letI := algorithm.uniformStructure.fintypeB
    infer_instance
  fintypeOmega := algorithm.uniformStructure.fintypeOmega
  decEqA := algorithm.uniformStructure.decEqA
  decEqB := by
    classical
    letI := algorithm.uniformStructure.decEqB
    infer_instance
  tupleIndex := algorithm.uniformStructure.tupleIndex
  tupleMultiplicity := algorithm.uniformStructure.tupleMultiplicity
  tupleMultiplicity_pos := algorithm.uniformStructure.tupleMultiplicity_pos
  tupleIndex_regular := algorithm.uniformStructure.tupleIndex_regular

/-- Fixed right-degree-profile equivalence for one RM◇Had-LR instance. -/
noncomputable def section13ReducedUniformRightEquiv
    (algorithm : RMHadLRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point) :
    section13ReducedRight (algorithm.instanceOf tuple).constraintGraph ≃
      (section13ReducedUniformLeftReaderStructure algorithm).B :=
  section13ReducedRightProfileEquiv
    (algorithm.instanceOf tuple).constraintGraph
    algorithm.rightDegreeProfile
    (by
      intro b
      change UniformLeftReaderLDRC.rightDegreeAt (algorithm.instanceOf tuple) b =
        algorithm.rightDegreeProfile b
      exact algorithm.output_rightDegree_profile tuple b)

@[simp]
theorem section13ReducedUniformRightEquiv_fst
    (algorithm : RMHadLRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point)
    (bi : section13ReducedRight (algorithm.instanceOf tuple).constraintGraph) :
    (section13ReducedUniformRightEquiv algorithm tuple bi).1 = bi.1 := by
  unfold section13ReducedUniformRightEquiv
  exact section13ReducedRightProfileEquiv_fst
    (algorithm.instanceOf tuple).constraintGraph
    algorithm.rightDegreeProfile _ bi

/-- Tuple-independent maps for the Section-13 reduced RM◇Had-LR. -/
noncomputable def section13ReducedUniformLeftReaderMaps
    (algorithm : RMHadLRConstructionAlgorithm) :
    UniformLeftReaderMaps algorithm.sourceDomain algorithm.tupleArity
      algorithm.tupleCount (section13ReducedUniformLeftReaderStructure algorithm) where
  rightEncoder := fun f bi => algorithm.uniformMaps.rightEncoder f bi.1
  leftEncoder := algorithm.uniformMaps.leftEncoder
  listDecoder := fun CB δ => by
    classical
    if h : Nonempty algorithm.uniformStructure.SigmaB.Decoded then
      let default : algorithm.uniformStructure.SigmaB.Decoded := Classical.choice h
      exact (List.finRange (Nat.floor ((1 : ℝ) / δ))).flatMap
        (fun j =>
          algorithm.uniformMaps.listDecoder
            (section13ProfileHeavyCopyAssignment
              algorithm.rightDegreeProfile CB δ default j)
            (δ ^ (2 : ℕ)))
    else
      exact []

/--
Section-13 list-decoding lift over a fixed right-degree profile, for construction
algorithms (the RM◇Had-LR case): the reduced right assignment lives on `Σ b, [d(b)]`, while
the original list decoder receives the profile-heavy assignments `C_{B,j} : B → Σ_B,dec`.
-/
theorem section13_profileListDecodingLift
    {D SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB)
    (degree : G.B → ℕ)
    (hdegree : ∀ b : G.B, G.rightDegreeAt b = degree b)
    (quality : LDRCQuality)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        quality.deltaMin < 1)
    (soundnessConstant : ℝ) (hsoundnessConstant_pos : 0 < soundnessConstant)
    (readOld :
      (G.A → SigmaA.Decoded) → (G.B → SigmaB.Decoded) →
        G.Edge → D.Decoded → Prop)
    (readReduced :
      (G.A → SigmaA.Decoded) →
        (section13ReducedRight G → SigmaB.Decoded) →
        section13ReducedEdge family Delta G → D.Decoded → Prop)
    (oldListDecoder : (G.B → SigmaB.Decoded) → ℝ → List D.Decoded)
    (oldUniformListDecoding :
      ∀ (CB : G.B → SigmaB.Decoded) {δ : ℝ},
        quality.deltaMin ≤ δ → δ < 1 →
          ((oldListDecoder CB δ).length : ℝ) ≤ quality.listMax.bound δ ∧
            ∀ CA : G.A → SigmaA.Decoded,
              @Probability.eventProb G.Edge G.fintypeEdge
                (fun e : G.Edge =>
                  G.SatisfiesEdgeUnder CA CB e ∧
                    ∀ f, f ∈ oldListDecoder CB δ → ¬ readOld CA CB e f)
                ≤ soundnessConstant * δ)
    (readReduced_iff :
      ∀ (CA : G.A → SigmaA.Decoded) (CB : G.B → SigmaB.Decoded)
        (CBbar : section13ReducedRight G → SigmaB.Decoded)
        (e : section13ReducedEdge family Delta G) (f : D.Decoded),
        CB e.1.1 = CBbar e.1 →
          (readReduced CA CBbar e f ↔ readOld CA CB e.2.1.1 f))
    (CBprofile : section13ProfileRightCloud G.B degree → SigmaB.Decoded)
    (default : SigmaB.Decoded) {δ : ℝ}
    (hδ :
      (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
        quality hlt).deltaMin ≤ δ)
    (hδ_lt : δ < 1) :
    let CBconcrete : section13ReducedRight G → SigmaB.Decoded :=
      fun bi => CBprofile (section13ReducedRightProfileEquiv G degree hdegree bi)
    let messages : List D.Decoded :=
      (List.finRange (Nat.floor ((1 : ℝ) / δ))).flatMap
        (fun j =>
          oldListDecoder
            (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
            (δ ^ (2 : ℕ)))
    (messages.length : ℝ) ≤
        (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
          quality hlt).listMax.bound δ ∧
      ∀ CA : G.A → SigmaA.Decoded,
        @Probability.eventProb (section13ReducedEdge family Delta G)
          (section13ReducedEdge.reducedEdgeFintype family Delta G)
          (fun e : section13ReducedEdge family Delta G =>
            (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
              CA CBconcrete e ∧
              ∀ f, f ∈ messages → ¬ readReduced CA CBconcrete e f)
          ≤ (soundnessConstant + 2) * δ := by
  classical
  dsimp
  let CBconcrete : section13ReducedRight G → SigmaB.Decoded :=
    fun bi => CBprofile (section13ReducedRightProfileEquiv G degree hdegree bi)
  let slotMessages : Fin (Nat.floor ((1 : ℝ) / δ)) → List D.Decoded :=
    fun j =>
      oldListDecoder
        (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
        (δ ^ (2 : ℕ))
  let messages : List D.Decoded :=
    (List.finRange (Nat.floor ((1 : ℝ) / δ))).flatMap slotMessages
  have hδred :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        quality.deltaMin ≤ δ := by
    simpa [rightDegreeReductionQuality] using hδ
  have hδ_pos : 0 < δ :=
    rightDegreeReduction_delta_pos_of_deltaMin_le quality.deltaMin_pos hδred
  have hmin : quality.deltaMin ≤ δ ^ (2 : ℕ) :=
    rightDegreeReduction_deltaMin_le_sq_of_deltaMin_le
      (le_of_lt quality.deltaMin_pos) hδred
  have hsq : δ ^ (2 : ℕ) < 1 :=
    rightDegreeReduction_sq_lt_one_of_deltaMin_le hδred hδ_lt
  have hbound_nonneg : 0 ≤ quality.listMax.bound (δ ^ (2 : ℕ)) := by
    have hδ2 : 0 < δ ^ (2 : ℕ) := by positivity
    exact le_of_lt (quality.listMax.positive _ hδ2 hsq)
  refine ⟨?_, ?_⟩
  · refine section13_floor_inv_flatMap_length_le hδ_pos hbound_nonneg slotMessages ?_
    intro j
    exact (oldUniformListDecoding
      (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
      hmin hsq).1
  · intro CA
    let uncovered : section13ReducedEdge family Delta G → Prop :=
      fun ebar =>
        (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
          CA CBconcrete ebar ∧
        CBconcrete ebar.1 ∉ section13HeavyCopyValues G CBconcrete δ ebar.1.1
    let oldBad : section13ReducedEdge family Delta G → Prop :=
      fun ebar =>
        ∃ j : Fin (Nat.floor ((1 : ℝ) / δ)),
          G.SatisfiesEdgeUnder CA
              (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
              ebar.2.1.1 ∧
            ∀ f ∈ slotMessages j,
              ¬ readOld CA
                (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
                ebar.2.1.1 f
    have hsplit : ∀ ebar,
        ((section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
            CA CBconcrete ebar ∧
          ∀ f, f ∈ messages → ¬ readReduced CA CBconcrete ebar f) →
        uncovered ebar ∨ oldBad ebar := by
      intro ebar hbad
      rcases hbad with ⟨hsatbar, hnoreadbar⟩
      by_cases hheavy :
          CBconcrete ebar.1 ∈ section13HeavyCopyValues G CBconcrete δ ebar.1.1
      · have hdeg : 0 < G.rightDegreeAt ebar.1.1 := by
          rcases ebar with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
          exact Fintype.card_pos_iff.2 ⟨⟨e, hright⟩⟩
        obtain ⟨j, hj⟩ :=
          section13_mem_heavyCopyValues_imp_profile_slot G degree hdegree
            CBprofile hδ_pos default ebar.1.1 hdeg hheavy
        refine Or.inr ⟨j, ?_, ?_⟩
        · exact
            (section13ReducedComposableGraph_satisfies_iff family Delta G
              CA
              (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
              CBconcrete ebar hj).1 hsatbar
        · intro f hf hread
          exact hnoreadbar f
            (by
              exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, hf⟩)
            ((readReduced_iff CA
              (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
              CBconcrete ebar f hj).2 hread)
      · exact Or.inl ⟨hsatbar, hheavy⟩
    have hbad_le :
        @Probability.eventProb (section13ReducedEdge family Delta G)
            (section13ReducedEdge.reducedEdgeFintype family Delta G)
            (fun ebar =>
              (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
                CA CBconcrete ebar ∧
              ∀ f, f ∈ messages → ¬ readReduced CA CBconcrete ebar f)
          ≤ Probability.eventProb uncovered + Probability.eventProb oldBad := by
      calc
        @Probability.eventProb (section13ReducedEdge family Delta G)
            (section13ReducedEdge.reducedEdgeFintype family Delta G)
            (fun ebar =>
              (section13ReducedComposableGraph family Delta G).SatisfiesEdgeUnder
                CA CBconcrete ebar ∧
              ∀ f, f ∈ messages → ¬ readReduced CA CBconcrete ebar f)
            ≤ Probability.eventProb (fun ebar => uncovered ebar ∨ oldBad ebar) :=
              Probability.eventProb_mono hsplit
        _ ≤ Probability.eventProb uncovered + Probability.eventProb oldBad :=
              Probability.eventProb_or_le uncovered oldBad
    have huncovered : Probability.eventProb uncovered ≤ 2 * δ := by
      simpa [uncovered, CBconcrete] using
        section13_prop131_uncoveredEventProb_le family Delta G
          CA CBconcrete (deltaMin := quality.deltaMin) hδred
    have holdBad : Probability.eventProb oldBad ≤ soundnessConstant * δ := by
      calc
        Probability.eventProb oldBad
            ≤ ∑ j : Fin (Nat.floor ((1 : ℝ) / δ)),
                @Probability.eventProb (section13ReducedEdge family Delta G)
                  (section13ReducedEdge.reducedEdgeFintype family Delta G)
                  (fun ebar =>
                    G.SatisfiesEdgeUnder CA
                        (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
                        ebar.2.1.1 ∧
                      ∀ f ∈ slotMessages j,
                        ¬ readOld CA
                          (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
                          ebar.2.1.1 f) := by
              simpa [oldBad] using
                Probability.eventProb_exists_le_sum
                  (fun j : Fin (Nat.floor ((1 : ℝ) / δ)) =>
                    fun ebar : section13ReducedEdge family Delta G =>
                      G.SatisfiesEdgeUnder CA
                          (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
                          ebar.2.1.1 ∧
                        ∀ f ∈ slotMessages j,
                          ¬ readOld CA
                            (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
                            ebar.2.1.1 f)
        _ ≤ ∑ _j : Fin (Nat.floor ((1 : ℝ) / δ)),
                soundnessConstant * δ ^ (2 : ℕ) := by
              refine Finset.sum_le_sum ?_
              intro j _hj
              exact le_trans
                (section13ReducedEdge_eventProb_original_le family Delta G
                  (fun e =>
                    G.SatisfiesEdgeUnder CA
                        (section13ProfileHeavyCopyAssignment degree CBprofile δ default j) e ∧
                      ∀ f ∈ slotMessages j,
                        ¬ readOld CA
                          (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
                          e f))
                ((oldUniformListDecoding
                  (section13ProfileHeavyCopyAssignment degree CBprofile δ default j)
                  hmin hsq).2 CA)
        _ = (Nat.floor ((1 : ℝ) / δ) : ℝ) *
                (soundnessConstant * δ ^ (2 : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (1 / δ) * (soundnessConstant * δ ^ (2 : ℕ)) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (le_of_lt hsoundnessConstant_pos) (by positivity))
              exact Nat.floor_le (by positivity)
        _ = soundnessConstant * δ := by
              field_simp [ne_of_gt hδ_pos]
    have htotal : Probability.eventProb uncovered + Probability.eventProb oldBad ≤
        (soundnessConstant + 2) * δ := by
      nlinarith [huncovered, holdBad]
    exact le_trans hbad_le htotal

/--
Section 13 right-degree reduction of a uniform left-reader output.

This is the RM◇Had-LR version of the reduced graph: edge/satisfaction
and read predicates are copied from the original reader, while the right side is
transported to the tuple-independent profile cloud `Σ b, [rightDegreeProfile b]`.
-/
noncomputable def section13ReducedUniformLeftReader
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMHadLRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1) :
    UniformLeftReaderLDRC algorithm.sourceDomain algorithm.tupleArity
      algorithm.tupleCount
      (section13ReducedUniformLeftReaderStructure algorithm) tuple where
  Edge := section13ReducedEdge family Delta (algorithm.instanceOf tuple).constraintGraph
  fintypeEdge := section13ReducedEdge.reducedEdgeFintype family Delta
    (algorithm.instanceOf tuple).constraintGraph
  left := fun e =>
    (section13ReducedComposableGraph family Delta
      (algorithm.instanceOf tuple).constraintGraph).left e
  right := fun e => section13ReducedUniformRightEquiv algorithm tuple e.1
  sat := (algorithm.instanceOf tuple).sat
  label := fun e =>
    (section13ReducedComposableGraph family Delta
      (algorithm.instanceOf tuple).constraintGraph).label e
  proj := (algorithm.instanceOf tuple).proj
  eval := (algorithm.instanceOf tuple).eval
  evaluatorDegree := family.T Delta * (algorithm.instanceOf tuple).evaluatorDegree
  evaluatorDegree_eq := by
    intro a
    exact (section13ReducedComposableGraph_leftDegree family Delta
        (algorithm.instanceOf tuple).constraintGraph a).trans
      (congrArg (family.T Delta * ·) ((algorithm.instanceOf tuple).evaluatorDegree_eq a))
  quality := rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
    (algorithm.instanceOf tuple).quality
    (by
      rw [algorithm.output_quality_eq tuple]
      exact hlt)
  soundnessConstant := (algorithm.instanceOf tuple).soundnessConstant + 2
  soundnessConstant_pos := by
    linarith [(algorithm.instanceOf tuple).soundnessConstant_pos]
  encoding := by
    intro f
    refine ⟨algorithm.uniformMaps.leftEncoder tuple f,
      fun bi => algorithm.uniformMaps.rightEncoder f bi.1, ?_⟩
    intro ebar
    rcases ebar with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
    cases hright
    have hout := algorithm.output_uniformEncoding tuple f e
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (algorithm.instanceOf tuple).sat ((algorithm.instanceOf tuple).left e)
        (algorithm.uniformStructure.SigmaA.encodedToDecoded
          (algorithm.uniformMaps.leftEncoder tuple f ((algorithm.instanceOf tuple).left e)))
      exact hout.1.1
    · change (algorithm.instanceOf tuple).proj ((algorithm.instanceOf tuple).left e)
          (algorithm.uniformStructure.SigmaA.encodedToDecoded
            (algorithm.uniformMaps.leftEncoder tuple f ((algorithm.instanceOf tuple).left e)))
          ((algorithm.instanceOf tuple).label e) =
        algorithm.uniformStructure.SigmaB.encodedToDecoded
          (algorithm.uniformMaps.rightEncoder f ((algorithm.instanceOf tuple).right e))
      exact hout.1.2
    · change ∀ j : Fin algorithm.tupleArity,
        (algorithm.instanceOf tuple).eval ((algorithm.instanceOf tuple).left e)
            (algorithm.uniformStructure.SigmaA.encodedToDecoded
              (algorithm.uniformMaps.leftEncoder tuple f ((algorithm.instanceOf tuple).left e))) j =
          (algorithm.sourceDomain.encodedToDecoded f).1
            (tuple (algorithm.uniformStructure.tupleIndex ((algorithm.instanceOf tuple).left e)) j)
      exact hout.2
  listDecoding := by
    intro CBbar δ hδ hδ_lt
    let C := algorithm.instanceOf tuple
    let G := C.constraintGraph
    let hdegree :
        ∀ b : G.B, G.rightDegreeAt b = algorithm.rightDegreeProfile b := by
      intro b
      change UniformLeftReaderLDRC.rightDegreeAt C b = algorithm.rightDegreeProfile b
      exact algorithm.output_rightDegree_profile tuple b
    let CBconcrete : section13ReducedRight G → algorithm.uniformStructure.SigmaB.Decoded :=
      fun bi => CBbar (section13ReducedRightProfileEquiv G algorithm.rightDegreeProfile hdegree bi)
    have hld := section13_listDecodingLift family Delta G
      C.quality
      (by
        rw [algorithm.output_quality_eq tuple]
        exact hlt)
      C.soundnessConstant C.soundnessConstant_pos
      (fun CA _CB e f =>
        ∀ j : Fin algorithm.tupleArity,
          C.eval (C.left e) (CA (C.left e)) j =
            f.1 (tuple (algorithm.uniformStructure.tupleIndex (C.left e)) j))
      (fun CA _CBbar e f =>
        ∀ j : Fin algorithm.tupleArity,
          C.eval (G.left e.2.1.1) (CA (G.left e.2.1.1)) j =
            f.1 (tuple (algorithm.uniformStructure.tupleIndex (G.left e.2.1.1)) j))
      C.listDecoding
      (by
        intro CA CB CBbar' ebar f hCB
        rcases ebar with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
        cases hright
        rfl)
      CBconcrete hδ hδ_lt
    convert hld using 1
    funext messages
    apply propext
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · convert h.1 using 1
      · intro CA
        convert h.2 CA using 1
        congr 1
    · intro h
      refine ⟨?_, ?_⟩
      · convert h.1 using 1
      · intro CA
        convert h.2 CA using 1
        congr 1

/--
The Section-13 reduced uniform reader preserves the uniform encoding on
each reduced edge.  The reduced edge only changes the right-copy coordinate;
the original edge still supplies the satisfaction, projection, and point
evaluation witnesses.
-/
theorem section13ReducedUniformLeftReader_output_uniformEncoding
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMHadLRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1)
    (f : algorithm.sourceDomain.Encoded)
    (ebar : (section13ReducedUniformLeftReader family Delta algorithm tuple hlt).Edge) :
    let R := section13ReducedUniformLeftReader family Delta algorithm tuple hlt
    let U := section13ReducedUniformLeftReaderStructure algorithm
    let maps := section13ReducedUniformLeftReaderMaps algorithm
    ((R.sat (R.left ebar)
          (FunctionDomain.encodedToDecoded U.SigmaA
            (maps.leftEncoder tuple f (R.left ebar))) ∧
        R.proj (R.left ebar)
            (FunctionDomain.encodedToDecoded U.SigmaA
              (maps.leftEncoder tuple f (R.left ebar)))
            (R.label ebar) =
          FunctionDomain.encodedToDecoded U.SigmaB
            (maps.rightEncoder f (R.right ebar))) ∧
      ∀ j : Fin algorithm.tupleArity,
        R.eval (R.left ebar)
            (FunctionDomain.encodedToDecoded U.SigmaA
              (maps.leftEncoder tuple f (R.left ebar))) j =
          (FunctionDomain.encodedToDecoded algorithm.sourceDomain f).1
            (tuple (U.tupleIndex (R.left ebar)) j)) := by
  dsimp
  rcases ebar with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
  cases hright
  have hout := algorithm.output_uniformEncoding tuple f e
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (algorithm.instanceOf tuple).sat ((algorithm.instanceOf tuple).left e)
      (algorithm.uniformStructure.SigmaA.encodedToDecoded
        (algorithm.uniformMaps.leftEncoder tuple f ((algorithm.instanceOf tuple).left e)))
    exact hout.1.1
  · change (algorithm.instanceOf tuple).proj ((algorithm.instanceOf tuple).left e)
        (algorithm.uniformStructure.SigmaA.encodedToDecoded
          (algorithm.uniformMaps.leftEncoder tuple f ((algorithm.instanceOf tuple).left e)))
        ((algorithm.instanceOf tuple).label e) =
      algorithm.uniformStructure.SigmaB.encodedToDecoded
        (algorithm.uniformMaps.rightEncoder f ((algorithm.instanceOf tuple).right e))
    exact hout.1.2
  · change ∀ j : Fin algorithm.tupleArity,
      (algorithm.instanceOf tuple).eval ((algorithm.instanceOf tuple).left e)
          (algorithm.uniformStructure.SigmaA.encodedToDecoded
            (algorithm.uniformMaps.leftEncoder tuple f ((algorithm.instanceOf tuple).left e))) j =
        (algorithm.sourceDomain.encodedToDecoded f).1
          (tuple (algorithm.uniformStructure.tupleIndex ((algorithm.instanceOf tuple).left e)) j)
    exact hout.2

/-- Graph-size bound for the Section-13 reduced uniform left reader. -/
theorem section13ReducedUniformLeftReader_graphSize_le
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMHadLRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1) :
    UniformLeftReaderLDRC.graphSize
        (section13ReducedUniformLeftReader family Delta algorithm tuple hlt) ≤
      (family.T Delta + 1) *
        UniformLeftReaderLDRC.graphSize (algorithm.instanceOf tuple) := by
  classical
  let C := algorithm.instanceOf tuple
  let := C.fintypeEdge
  have hcardB :
      Fintype.card (section13ReducedUniformLeftReaderStructure algorithm).B =
        Fintype.card (section13ReducedRight C.constraintGraph) := by
    exact Fintype.card_congr (section13ReducedUniformRightEquiv algorithm tuple).symm
  unfold UniformLeftReaderLDRC.graphSize section13ReducedUniformLeftReader
    section13ReducedUniformLeftReaderStructure
  change
    Fintype.card algorithm.uniformStructure.A +
        Fintype.card (section13ReducedUniformLeftReaderStructure algorithm).B +
      Fintype.card (section13ReducedEdge family Delta C.constraintGraph) ≤
    (family.T Delta + 1) *
      (Fintype.card algorithm.uniformStructure.A +
        Fintype.card algorithm.uniformStructure.B + Fintype.card C.Edge)
  rw [hcardB]
  exact section13ReducedComposableGraph_size_le family Delta C.constraintGraph

/--
The construction-level uniform list decoder for the Section-13 reduced RM◇Had
left reader is the profile-heavy concatenation from `section13ReducedUniformLeftReaderMaps`.
-/
theorem section13ReducedUniformLeftReader_uniformListDecoding
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMHadLRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1)
    (CB : (section13ReducedUniformLeftReaderStructure algorithm).B →
      (section13ReducedUniformLeftReaderStructure algorithm).SigmaB.Decoded)
    {δ : ℝ}
    (hδ :
      (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
        algorithm.quality hlt).deltaMin ≤ δ)
    (hδ_lt : δ < 1) :
    let R := section13ReducedUniformLeftReader family Delta algorithm tuple hlt
    let maps := section13ReducedUniformLeftReaderMaps algorithm
    ((maps.listDecoder CB δ).length : ℝ) ≤
        (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
          algorithm.quality hlt).listMax.bound δ ∧
      ∀ CA : (section13ReducedUniformLeftReaderStructure algorithm).A →
          (section13ReducedUniformLeftReaderStructure algorithm).SigmaA.Decoded,
        @Probability.eventProb R.Edge R.fintypeEdge
          (fun e : R.Edge =>
            ((R.sat (R.left e) (CA (R.left e)) ∧
              R.proj (R.left e) (CA (R.left e)) (R.label e) =
                CB (R.right e)) ∧
              ∀ f, f ∈ maps.listDecoder CB δ →
                ¬ ∀ j : Fin algorithm.tupleArity,
                  R.eval (R.left e) (CA (R.left e)) j =
                    f.1 (tuple
                      ((section13ReducedUniformLeftReaderStructure algorithm).tupleIndex
                        (R.left e)) j)))
          ≤ R.soundnessConstant * δ := by
  classical
  dsimp
  let C := algorithm.instanceOf tuple
  let G := C.constraintGraph
  let R := section13ReducedUniformLeftReader family Delta algorithm tuple hlt
  let maps := section13ReducedUniformLeftReaderMaps algorithm
  have hq : C.quality = algorithm.quality := by
    exact algorithm.output_quality_eq tuple
  have hltC :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        C.quality.deltaMin < 1 := by
    simpa [C, hq] using hlt
  have hδC :
      (rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
        C.quality hltC).deltaMin ≤ δ := by
    simpa [rightDegreeReductionQuality, C, hq] using hδ
  have hδred :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin ≤ δ := by
    simpa [rightDegreeReductionQuality] using hδ
  have hδ_pos : 0 < δ :=
    rightDegreeReduction_delta_pos_of_deltaMin_le algorithm.quality.deltaMin_pos hδred
  by_cases hsigmaB : Nonempty algorithm.uniformStructure.SigmaB.Decoded
  · let default : algorithm.uniformStructure.SigmaB.Decoded := Classical.choice hsigmaB
    have hdegree :
        ∀ b : G.B, G.rightDegreeAt b = algorithm.rightDegreeProfile b := by
      intro b
      change UniformLeftReaderLDRC.rightDegreeAt C b = algorithm.rightDegreeProfile b
      exact algorithm.output_rightDegree_profile tuple b
    have hdecoder :
        maps.listDecoder CB δ =
          (List.finRange (Nat.floor ((1 : ℝ) / δ))).flatMap
            (fun j =>
              algorithm.uniformMaps.listDecoder
                (section13ProfileHeavyCopyAssignment
                  algorithm.rightDegreeProfile CB δ default j)
                (δ ^ (2 : ℕ))) := by
      simp [maps, section13ReducedUniformLeftReaderMaps, hsigmaB, default]
    have hcore := section13_profileListDecodingLift family Delta G
      algorithm.rightDegreeProfile hdegree C.quality hltC
      C.soundnessConstant C.soundnessConstant_pos
      (fun CA _CB e f =>
        ∀ j : Fin algorithm.tupleArity,
          C.eval (C.left e) (CA (C.left e)) j =
            f.1 (tuple (algorithm.uniformStructure.tupleIndex (C.left e)) j))
      (fun CA _CBbar e f =>
        ∀ j : Fin algorithm.tupleArity,
          C.eval (G.left e.2.1.1) (CA (G.left e.2.1.1)) j =
            f.1 (tuple
              (algorithm.uniformStructure.tupleIndex (G.left e.2.1.1)) j))
      algorithm.uniformMaps.listDecoder
      (by
        intro CBold δ hmin hsq
        have hmin' : algorithm.quality.deltaMin ≤ δ := by
          simpa [C, hq] using hmin
        have hbase := algorithm.output_uniformListDecoding tuple CBold hmin' hsq
        refine ⟨?_, ?_⟩
        · simpa [C, hq] using hbase.1
        · intro CA
          change
            @Probability.eventProb C.Edge C.fintypeEdge
              (fun e =>
                ((C.sat (C.left e) (CA (C.left e)) ∧
                  C.proj (C.left e) (CA (C.left e)) (C.label e) =
                    CBold (C.right e)) ∧
                  ∀ f, f ∈ algorithm.uniformMaps.listDecoder CBold δ →
                    ¬ ∀ j : Fin algorithm.tupleArity,
                      C.eval (C.left e) (CA (C.left e)) j =
                        f.1 (tuple (algorithm.uniformStructure.tupleIndex (C.left e)) j)))
              ≤ C.soundnessConstant * δ
          exact hbase.2 CA)
      (by
        intro CA CBold CBbar ebar f hCB
        rcases ebar with ⟨⟨b, i⟩, ⟨⟨e, hright⟩, mult⟩⟩
        cases hright
        rfl)
      CB default hδC hδ_lt
    refine ⟨?_, ?_⟩
    · rw [hdecoder]
      convert hcore.1 using 1
      · rfl
      · simp [C, hq, rightDegreeReductionQuality]
    · intro CA
      rw [hdecoder]
      convert hcore.2 CA using 1
      · congr 1
      · simp [C, section13ReducedUniformLeftReader]
  · have hEmptySigmaB :
        IsEmpty algorithm.uniformStructure.SigmaB.Decoded := not_nonempty_iff.1 hsigmaB
    have hdecoder : maps.listDecoder CB δ = [] := by
      simp [maps, section13ReducedUniformLeftReaderMaps, hsigmaB]
    have hsq : δ ^ (2 : ℕ) < 1 :=
      rightDegreeReduction_sq_lt_one_of_deltaMin_le hδred hδ_lt
    have hbound_nonneg : 0 ≤ algorithm.quality.listMax.bound (δ ^ (2 : ℕ)) := by
      have hδ2 : 0 < δ ^ (2 : ℕ) := by positivity
      exact le_of_lt (algorithm.quality.listMax.positive _ hδ2 hsq)
    refine ⟨?_, ?_⟩
    · simpa [maps, hdecoder, rightDegreeReductionQuality, rightDegreeReductionListBound,
        rightDegreeReductionListMax]
        using mul_nonneg (by positivity : 0 ≤ (1 : ℝ) / δ) hbound_nonneg
    · intro CA
      have hzero :
          @Probability.eventProb R.Edge R.fintypeEdge
            (fun e : R.Edge =>
              ((R.sat (R.left e) (CA (R.left e)) ∧
                R.proj (R.left e) (CA (R.left e)) (R.label e) =
                  CB (R.right e)) ∧
                ∀ f, f ∈ maps.listDecoder CB δ →
                  ¬ ∀ j : Fin algorithm.tupleArity,
                    R.eval (R.left e) (CA (R.left e)) j =
                      f.1 (tuple
                        ((section13ReducedUniformLeftReaderStructure algorithm).tupleIndex
                          (R.left e)) j))) = 0 := by
        refine le_antisymm ?_ (@Probability.eventProb_nonneg R.Edge R.fintypeEdge _)
        refine le_of_le_of_eq
          (@Probability.eventProb_mono R.Edge R.fintypeEdge
            (E := fun e : R.Edge =>
              ((R.sat (R.left e) (CA (R.left e)) ∧
                R.proj (R.left e) (CA (R.left e)) (R.label e) =
                  CB (R.right e)) ∧
                ∀ f, f ∈ maps.listDecoder CB δ →
                  ¬ ∀ j : Fin algorithm.tupleArity,
                    R.eval (R.left e) (CA (R.left e)) j =
                      f.1 (tuple
                        ((section13ReducedUniformLeftReaderStructure algorithm).tupleIndex
                          (R.left e)) j)))
            (F := fun _ : R.Edge => False)
            (fun e _ => hEmptySigmaB.elim (CB (R.right e)))) ?_
        exact @Probability.eventProb_false R.Edge R.fintypeEdge
      exact le_trans (le_of_eq hzero)
        (mul_nonneg (le_of_lt R.soundnessConstant_pos) (le_of_lt hδ_pos))

/-- The Section-13 reduced RM◇Had uniform reader is right-regular with degree `T(Δ)`. -/
theorem section13ReducedUniformLeftReader_rightDegree_eq
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMHadLRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1)
    (b : (section13ReducedUniformLeftReaderStructure algorithm).B) :
    UniformLeftReaderLDRC.rightDegreeAt
        (section13ReducedUniformLeftReader family Delta algorithm tuple hlt) b =
      family.T Delta := by
  classical
  let C := algorithm.instanceOf tuple
  let equiv := section13ReducedUniformRightEquiv algorithm tuple
  unfold UniformLeftReaderLDRC.rightDegreeAt
  change Fintype.card {e : section13ReducedEdge family Delta C.constraintGraph //
      equiv e.1 = b} = family.T Delta
  rw [← section13ReducedComposableGraph_rightDegree family Delta C.constraintGraph
    (equiv.symm b)]
  change Fintype.card {e : section13ReducedEdge family Delta C.constraintGraph //
      equiv e.1 = b} =
    Fintype.card {e : section13ReducedEdge family Delta C.constraintGraph //
      e.1 = equiv.symm b}
  refine Fintype.card_congr ?_
  exact
    { toFun := fun x => by
        refine ⟨x.1, ?_⟩
        apply equiv.injective
        rw [x.2, Equiv.apply_symm_apply]
      invFun := fun x => by
        refine ⟨x.1, ?_⟩
        rw [x.2, Equiv.apply_symm_apply]
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        rfl }

/-- A reduced-edge copy of a fixed original edge. -/
noncomputable def section13ReducedEdgeOverOriginalWitness {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (e : G.Edge) :
    section13ReducedEdgeOverOriginal family Delta G e := by
  classical
  have hcard := section13ReducedEdgeOverOriginal_card family Delta G e
  have hpos :
      0 < Fintype.card (section13ReducedEdgeOverOriginal family Delta G e) := by
    rw [hcard]
    exact family.T_pos Delta
  exact Classical.choice (Fintype.card_pos_iff.mp hpos)

/-- Lift an original edge to one of its Section-13 reduced copies. -/
noncomputable def section13ReducedCopyOfOriginalEdge {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (e : G.Edge) :
    section13ReducedEdge family Delta G :=
  let x := section13ReducedEdgeOverOriginalWitness family Delta G e
  ⟨⟨G.right e, x.1⟩, ⟨⟨e, rfl⟩, x.2⟩⟩

@[simp]
theorem section13ReducedCopyOfOriginalEdge_left {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (e : G.Edge) :
    (section13ReducedComposableGraph family Delta G).left
        (section13ReducedCopyOfOriginalEdge family Delta G e) = G.left e := by
  simp [section13ReducedCopyOfOriginalEdge, section13ReducedComposableGraph]

@[simp]
theorem section13ReducedCopyOfOriginalEdge_label {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (e : G.Edge) :
    (section13ReducedComposableGraph family Delta G).label
        (section13ReducedCopyOfOriginalEdge family Delta G e) = G.label e := by
  simp [section13ReducedCopyOfOriginalEdge, section13ReducedComposableGraph]

/-- Incoming edges at a right vertex, indexed by a fixed right-regular degree. -/
noncomputable def rightRegularIncomingEquiv
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) :
    section13IncomingEdges G.graph b ≃ Fin d :=
  (section13IncomingIndex G.graph b).trans
    (Fin.castOrderIso (hdegree b) : Fin (G.graph.rightDegreeAt b) ≃ Fin d)

/-- The fixed-degree label of an edge in a right-regular left evaluation graph. -/
noncomputable def rightRegularLabelBar
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (e : G.graph.Edge) : Fin d :=
  rightRegularIncomingEquiv G d hdegree (G.graph.right e) ⟨e, rfl⟩

/-- The edge indexed by a fixed-degree incoming label at `b`. -/
noncomputable def rightRegularIncomingEdge
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) (i : Fin d) : G.graph.Edge :=
  ((rightRegularIncomingEquiv G d hdegree b).symm i).1

@[simp]
theorem rightRegularIncomingEdge_right
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) (i : Fin d) :
    G.graph.right (rightRegularIncomingEdge G d hdegree b i) = b :=
  ((rightRegularIncomingEquiv G d hdegree b).symm i).2

theorem rightRegularLabelBar_eq_of_right
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (e : G.graph.Edge) (b : G.graph.B) (h : G.graph.right e = b) :
    rightRegularLabelBar G d hdegree e =
      rightRegularIncomingEquiv G d hdegree b ⟨e, h⟩ := by
  cases h
  rfl

@[simp]
theorem rightRegularLabelBar_incomingEdge
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (b : G.graph.B) (i : Fin d) :
    rightRegularLabelBar G d hdegree (rightRegularIncomingEdge G d hdegree b i) = i := by
  rw [rightRegularLabelBar_eq_of_right G d hdegree
    (rightRegularIncomingEdge G d hdegree b i) b
    (rightRegularIncomingEdge_right G d hdegree b i)]
  exact Equiv.apply_symm_apply (rightRegularIncomingEquiv G d hdegree b) i

@[simp]
theorem rightRegularIncomingEdge_labelBar
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (e : G.graph.Edge) :
    rightRegularIncomingEdge G d hdegree (G.graph.right e)
        (rightRegularLabelBar G d hdegree e) = e :=
  congrArg Subtype.val (Equiv.symm_apply_apply
    (rightRegularIncomingEquiv G d hdegree (G.graph.right e)) ⟨e, rfl⟩)

/-- The incoming-edge enumeration of a right-regular left evaluation graph. -/
noncomputable def rightRegularSwapEdgeEnum
    {D SigmaA Target : FunctionDomain} {k N : ℕ}
    {tuple : Fin N → Fin k → D.Point}
    (G : LeftComposableEvaluationGraph D SigmaA Target k N tuple)
    (d : ℕ) (hdegree : ∀ b : G.graph.B, G.graph.rightDegreeAt b = d)
    (hpos : 0 < d) :
    SwapEdgeEnum G where
  OmegaBar := Fin d
  omegaFintype := inferInstance
  omegaDecEq := inferInstance
  omegaNonempty := ⟨⟨0, hpos⟩⟩
  labelBar := rightRegularLabelBar G d hdegree
  incomingEdge := rightRegularIncomingEdge G d hdegree
  right_incomingEdge := rightRegularIncomingEdge_right G d hdegree
  label_incomingEdge := rightRegularLabelBar_incomingEdge G d hdegree
  enum_roundtrip := rightRegularIncomingEdge_labelBar G d hdegree

theorem RMRRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
    (algorithm : RMRRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point) :
    0 < (algorithm.instanceOf tuple).evalGraph.evaluatorDegree ∨
      algorithm.tupleCount = 0 := by
  classical
  by_cases hN : algorithm.tupleCount = 0
  · exact Or.inr hN
  · left
    have hNpos : 0 < algorithm.tupleCount := Nat.pos_of_ne_zero hN
    let i : Fin algorithm.tupleCount := ⟨0, hNpos⟩
    have hfiber_pos :
        0 < Fintype.card
          {b : (algorithm.instanceOf tuple).evalGraph.graph.B //
            (algorithm.instanceOf tuple).evalGraph.tupleIndex b = i} := by
      rw [(algorithm.instanceOf tuple).evalGraph.tupleIndex_regular i]
      exact (algorithm.instanceOf tuple).evalGraph.tupleMultiplicity_pos
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp hfiber_pos
    rw [← (algorithm.instanceOf tuple).evalGraph.evaluatorDegree_eq b.1,
      algorithm.output_rightDegree_eq tuple b.1]
    exact algorithm.params.degRight_pos

theorem RMLeftPointReaderConstructionAlgorithm.output_pointDegree_eq_params
    (algorithm : RMLeftPointReaderConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point) :
    (algorithm.instanceOf tuple).evalGraph.pointDegree = algorithm.params.degRight := by
  classical
  rcases algorithm.sourcePointNonempty with ⟨p⟩
  have hfiber_pos :
      0 < Fintype.card
        {b : (algorithm.instanceOf tuple).evalGraph.base.graph.B //
          (algorithm.instanceOf tuple).evalGraph.point b = p} := by
    rw [algorithm.output_pointAssociation_regular tuple p]
    exact algorithm.pointAssociationMultiplicity_pos
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hfiber_pos
  rw [← (algorithm.instanceOf tuple).evalGraph.pointDegree_eq b.1,
    algorithm.output_rightDegree_eq tuple b.1]

theorem RMLeftPointReaderConstructionAlgorithm.output_pointDegree_pos
    (algorithm : RMLeftPointReaderConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point) :
    0 < (algorithm.instanceOf tuple).evalGraph.pointDegree := by
  rw [algorithm.output_pointDegree_eq_params tuple]
  exact algorithm.params.degRight_pos

theorem RMRPRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
    (algorithm : RMRPRConstructionAlgorithm)
    (tuple : Fin algorithm.tupleCount → Fin algorithm.tupleArity →
      algorithm.sourceDomain.Point) :
    0 < (algorithm.instanceOf tuple).evalGraph.base.evaluatorDegree ∨
      algorithm.tupleCount = 0 := by
  classical
  by_cases hN : algorithm.tupleCount = 0
  · exact Or.inr hN
  · left
    have hNpos : 0 < algorithm.tupleCount := Nat.pos_of_ne_zero hN
    let i : Fin algorithm.tupleCount := ⟨0, hNpos⟩
    have hfiber_pos :
        0 < Fintype.card
          {b : (algorithm.instanceOf tuple).evalGraph.base.graph.B //
            (algorithm.instanceOf tuple).evalGraph.base.tupleIndex b = i} := by
      rw [(algorithm.instanceOf tuple).evalGraph.base.tupleIndex_regular i]
      exact (algorithm.instanceOf tuple).evalGraph.base.tupleMultiplicity_pos
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp hfiber_pos
    rw [← (algorithm.instanceOf tuple).evalGraph.base.evaluatorDegree_eq b.1,
      algorithm.output_rightDegree_eq tuple b.1]
    exact algorithm.params.degRight_pos

/-- Uniform-structure transport for the Section-13 right-degree-reduced RM-LPR. -/
noncomputable def section13ReducedLeftPointUniform
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMLeftPointReaderConstructionAlgorithm)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1) :
    RMLeftPointReaderUniformStructure algorithm.sourceDomain algorithm.targetDomain
      algorithm.tupleArity algorithm.tupleCount
      (fun tuple =>
        section13ReducedLeftPointReader family Delta (algorithm.instanceOf tuple)
          (algorithm.output_pointDegree_pos tuple)
          (by
            rw [algorithm.output_quality_eq tuple]
            exact hlt)) where
  sigmaA := algorithm.uniform.sigmaA
  A := algorithm.uniform.A
  B := section13UniformRightCloud algorithm.uniform.B algorithm.params.degRight
  Omega := algorithm.uniform.Omega
  fintypeA := algorithm.uniform.fintypeA
  fintypeB := by
    classical
    letI := algorithm.uniform.fintypeB
    infer_instance
  fintypeOmega := algorithm.uniform.fintypeOmega
  decEqA := algorithm.uniform.decEqA
  decEqB := by
    classical
    letI := algorithm.uniform.decEqB
    infer_instance
  decEqOmega := algorithm.uniform.decEqOmega
  aEquiv := fun tuple => algorithm.uniform.aEquiv tuple
  bEquiv := fun tuple =>
    section13ReducedRightUniformEquiv (algorithm.instanceOf tuple).evalGraph.base.graph
      (algorithm.uniform.bEquiv tuple) algorithm.params.degRight
      (algorithm.output_rightDegree_eq tuple)
  sigmaAEquiv := fun tuple => algorithm.uniform.sigmaAEquiv tuple
  sigmaAEncodedEquiv := fun tuple => algorithm.uniform.sigmaAEncodedEquiv tuple
  sigmaAEncodedEquiv_decoded := algorithm.uniform.sigmaAEncodedEquiv_decoded
  labelEquiv := fun tuple => algorithm.uniform.labelEquiv tuple
  pointAssoc := fun bi => algorithm.uniform.pointAssoc bi.1
  pointAssoc_uniform := by
    intro tuple bi
    change
      (algorithm.instanceOf tuple).evalGraph.point bi.1 =
        algorithm.uniform.pointAssoc
          ((section13ReducedRightUniformEquiv
            (algorithm.instanceOf tuple).evalGraph.base.graph
            (algorithm.uniform.bEquiv tuple) algorithm.params.degRight
            (algorithm.output_rightDegree_eq tuple) bi).1)
    rw [section13ReducedRightUniformEquiv_fst
      (algorithm.instanceOf tuple).evalGraph.base.graph
      (algorithm.uniform.bEquiv tuple) algorithm.params.degRight
      (algorithm.output_rightDegree_eq tuple) bi]
    exact algorithm.uniform.pointAssoc_uniform tuple bi.1
  proj := algorithm.uniform.proj
  proj_uniform := by
    intro tuple a σ ξ
    exact algorithm.uniform.proj_uniform tuple a σ ξ

/-- Uniform-structure transport for the Section-13 right-degree-reduced RM-RPR. -/
noncomputable def section13ReducedRightPointUniform
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMRPRConstructionAlgorithm)
    (hlt :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1) :
    RMRPRUniformStructure algorithm.sourceDomain algorithm.targetDomain
      algorithm.tupleArity algorithm.tupleCount
      (fun tuple =>
        section13ReducedRightPointReader family Delta (algorithm.instanceOf tuple)
          (RMRPRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
            algorithm tuple)
          (by
            rw [algorithm.output_quality_eq tuple]
            exact hlt)) where
  sigmaA := algorithm.uniform.sigmaA
  A := algorithm.uniform.A
  B := section13UniformRightCloud algorithm.uniform.B algorithm.params.degRight
  Omega := algorithm.uniform.Omega
  fintypeA := algorithm.uniform.fintypeA
  fintypeB := by
    classical
    letI := algorithm.uniform.fintypeB
    infer_instance
  fintypeOmega := algorithm.uniform.fintypeOmega
  decEqA := algorithm.uniform.decEqA
  decEqB := by
    classical
    letI := algorithm.uniform.decEqB
    infer_instance
  decEqOmega := algorithm.uniform.decEqOmega
  aEquiv := fun tuple => algorithm.uniform.aEquiv tuple
  bEquiv := fun tuple =>
    section13ReducedRightUniformEquiv (algorithm.instanceOf tuple).evalGraph.base.graph
      (algorithm.uniform.bEquiv tuple) algorithm.params.degRight
      (algorithm.output_rightDegree_eq tuple)
  sigmaAEquiv := fun tuple => algorithm.uniform.sigmaAEquiv tuple
  sigmaAEncodedEquiv := fun tuple => algorithm.uniform.sigmaAEncodedEquiv tuple
  sigmaAEncodedEquiv_decoded := algorithm.uniform.sigmaAEncodedEquiv_decoded
  labelEquiv := fun tuple => algorithm.uniform.labelEquiv tuple
  outEdgeOfLabel := fun tuple a ξ =>
    section13ReducedCopyOfOriginalEdge family Delta
      (algorithm.instanceOf tuple).evalGraph.base.graph
      (algorithm.uniform.outEdgeOfLabel tuple a ξ)
  outEdgeOfLabel_left := by
    intro tuple a ξ
    change
      (section13ReducedComposableGraph family Delta
        (algorithm.instanceOf tuple).evalGraph.base.graph).left
          (section13ReducedCopyOfOriginalEdge family Delta
            (algorithm.instanceOf tuple).evalGraph.base.graph
            (algorithm.uniform.outEdgeOfLabel tuple a ξ)) = a
    rw [section13ReducedCopyOfOriginalEdge_left]
    exact algorithm.uniform.outEdgeOfLabel_left tuple a ξ
  outEdgeOfLabel_label := by
    intro tuple a ξ
    change
      algorithm.uniform.labelEquiv tuple
        ((section13ReducedComposableGraph family Delta
          (algorithm.instanceOf tuple).evalGraph.base.graph).label
            (section13ReducedCopyOfOriginalEdge family Delta
              (algorithm.instanceOf tuple).evalGraph.base.graph
              (algorithm.uniform.outEdgeOfLabel tuple a ξ))) = ξ
    rw [section13ReducedCopyOfOriginalEdge_label]
    exact algorithm.uniform.outEdgeOfLabel_label tuple a ξ
  pointAssoc := algorithm.uniform.pointAssoc
  pointAssoc_uniform := by
    intro tuple a
    exact algorithm.uniform.pointAssoc_uniform tuple a
  proj := algorithm.uniform.proj
  proj_uniform := by
    intro tuple a σ ξ
    exact algorithm.uniform.proj_uniform tuple a σ ξ

/-!
## Lemma 8.5 for a Lemma 5.3 expander family

Each theorem is stated over an input whose numeric profile is the profile induced
by the supplied expander family, matching Section 13: the construction uses the family
graphs `H_n`, not just the asymptotic numbers `α,T`.  Each theorem asserts that an output
record of the corresponding part of Lemma 8.5 exists (a `Nonempty` conclusion).
-/

/--
Lemma 8.5(2), RM◇Had-LR right-degree reduction: for an expander family whose profile is the
input's, there is a right-regular reduced RM◇Had-LR construction with the Lemma 8.5 parameters
(`Lemma85RMHadRightDegreeReductionOutput`), obtained by the Section 13 expander construction.
-/
theorem section13_rmHadRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMHadRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Nonempty (Lemma85RMHadRightDegreeReductionOutput input) := by
  rcases input with ⟨profile, Delta, Delta_pos, algorithm, reduced_deltaMin_lt_one⟩
  dsimp at hprofile ⊢
  cases hprofile
  let reducedQuality :=
    rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
      algorithm.quality reduced_deltaMin_lt_one
  let reducedParams :=
    rightDegreeReducedEdgeParams family.toRightDegreeReductionProfile Delta
      algorithm.params
  let reducedAlgorithm : RightRegularRMHadLRConstructionAlgorithm :=
    { sourceDomain := algorithm.sourceDomain
      source := algorithm.source
      tupleArity := algorithm.tupleArity
      tupleCount := algorithm.tupleCount
      params := reducedParams
      quality := reducedQuality
      soundnessConstant := algorithm.soundnessConstant + 2
      soundnessConstant_pos := by linarith [algorithm.soundnessConstant_pos]
      uniformStructure := section13ReducedUniformLeftReaderStructure algorithm
      uniformMaps := section13ReducedUniformLeftReaderMaps algorithm
      instanceOf := fun tuple =>
        section13ReducedUniformLeftReader family Delta algorithm tuple
          reduced_deltaMin_lt_one
      output_sat_trivial := by
        intro tuple a sigmaA
        change (algorithm.instanceOf tuple).sat a sigmaA
        exact algorithm.output_sat_trivial tuple a sigmaA
      output_uniformEncoding := by
        intro tuple f ebar
        exact
          section13ReducedUniformLeftReader_output_uniformEncoding
            family Delta algorithm tuple reduced_deltaMin_lt_one f ebar
      output_uniformListDecoding := by
        intro tuple CB δ hδ hδ_lt
        exact section13ReducedUniformLeftReader_uniformListDecoding
          family Delta algorithm tuple reduced_deltaMin_lt_one CB hδ hδ_lt
      output_soundnessConstant_le := by
        intro tuple
        dsimp [section13ReducedUniformLeftReader]
        linarith [algorithm.output_soundnessConstant_le tuple]
      rightDegreeProfile := fun _ => family.T Delta
      rightDegreeProfile_le := by
        intro b
        dsimp [reducedParams, rightDegreeReducedEdgeParams]
        exact le_rfl
      output_quality_eq := by
        intro tuple
        apply rightDegreeReductionQuality_congr
        exact algorithm.output_quality_eq tuple
      output_size_le := by
        intro tuple
        dsimp [reducedParams, rightDegreeReducedEdgeParams]
        calc
          UniformLeftReaderLDRC.graphSize
              (section13ReducedUniformLeftReader family Delta algorithm tuple
                reduced_deltaMin_lt_one)
              ≤ (family.T Delta + 1) *
                  UniformLeftReaderLDRC.graphSize (algorithm.instanceOf tuple) :=
                section13ReducedUniformLeftReader_graphSize_le family Delta
                  algorithm tuple reduced_deltaMin_lt_one
          _ ≤ (family.T Delta + 1) * algorithm.params.size :=
                Nat.mul_le_mul_left _ (algorithm.output_size_le tuple)
      output_leftDegree_eq := by
        intro tuple a
        let R := section13ReducedUniformLeftReader family Delta algorithm tuple
          reduced_deltaMin_lt_one
        have hCleft :
            (algorithm.instanceOf tuple).evaluatorDegree = algorithm.params.degLeft := by
          rw [← (algorithm.instanceOf tuple).evaluatorDegree_eq a]
          exact algorithm.output_leftDegree_eq tuple a
        change UniformLeftReaderLDRC.leftDegreeAt R a =
          family.T Delta * algorithm.params.degLeft
        unfold UniformLeftReaderLDRC.leftDegreeAt
        rw [R.evaluatorDegree_eq a]
        dsimp [R, section13ReducedUniformLeftReader]
        rw [hCleft]
      output_rightDegree_profile := by
        intro tuple b
        exact section13ReducedUniformLeftReader_rightDegree_eq
          family Delta algorithm tuple reduced_deltaMin_lt_one b
      output_rightDegree_eq := by
        intro tuple b
        dsimp [reducedParams, rightDegreeReducedEdgeParams]
        exact section13ReducedUniformLeftReader_rightDegree_eq
          family Delta algorithm tuple reduced_deltaMin_lt_one b }
  exact ⟨
    { algorithm := reducedAlgorithm
      sourceDomain_eq := rfl
      source_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      rightAlphabet_card_eq := rfl
      uniformSigmaA_eq := rfl
      block_eq := rfl
      size_bound :=
        rightDegreeReducedEdgeParams_size_bound family.toRightDegreeReductionProfile
          Delta_pos algorithm.params
      degLeft_eq := rfl
      degRight_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun δ => rfl
      soundnessConstant_bound := le_rfl }⟩

/--
Lemma 8.5(1) / Lemma 13.3, RM-LR right-degree reduction: there is a
`Lemma85RMLRRightDegreeReductionOutput` for the input, obtained by the Section 13 expander
construction from Proposition 13.1 together with Proposition 13.2 for left evaluators.
-/
theorem section13_rmLRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMLRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Nonempty (Lemma85RMLRRightDegreeReductionOutput input) := by
  rcases input with ⟨profile, Delta, Delta_pos, algorithm, reduced_deltaMin_lt_one⟩
  dsimp at hprofile ⊢
  cases hprofile
  let reducedQuality :=
    rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
      algorithm.quality reduced_deltaMin_lt_one
  let reducedParams :=
    rightDegreeReducedEdgeParams family.toRightDegreeReductionProfile Delta
      algorithm.params
  let reducedAlgorithm : RMLeftReaderConstructionAlgorithm :=
    { sourceDomain := algorithm.sourceDomain
      targetDomain := algorithm.targetDomain
      source := algorithm.source
      target := algorithm.target
      tupleArity := algorithm.tupleArity
      tupleCount := algorithm.tupleCount
      params := reducedParams
      quality := reducedQuality
      soundnessConstant := algorithm.soundnessConstant + 2
      soundnessConstant_pos := by linarith [algorithm.soundnessConstant_pos]
      instanceOf := fun tuple =>
        section13ReducedLeftTargetReader family Delta
          (algorithm.instanceOf tuple)
          (by
            rw [algorithm.output_quality_eq tuple]
            exact reduced_deltaMin_lt_one)
      leftUniform :=
        { A := algorithm.leftUniform.A
          B := section13UniformRightCloud algorithm.leftUniform.B algorithm.params.degRight
          Omega := algorithm.leftUniform.Omega
          fintypeA := algorithm.leftUniform.fintypeA
          fintypeB := by
            classical
            letI := algorithm.leftUniform.fintypeB
            infer_instance
          fintypeOmega := algorithm.leftUniform.fintypeOmega
          decEqA := algorithm.leftUniform.decEqA
          decEqB := by
            classical
            letI := algorithm.leftUniform.decEqB
            infer_instance
          decEqOmega := algorithm.leftUniform.decEqOmega
          aEquiv := fun tuple => algorithm.leftUniform.aEquiv tuple
          bEquiv := fun tuple =>
            section13ReducedRightUniformEquiv (algorithm.instanceOf tuple).evalGraph.graph
              (algorithm.leftUniform.bEquiv tuple) algorithm.params.degRight
              (algorithm.output_rightDegree_eq tuple)
          labelEquiv := fun tuple => algorithm.leftUniform.labelEquiv tuple
          proj := fun tuple => algorithm.leftUniform.proj tuple
          proj_uniform := by
            intro tuple a σ ξ
            exact algorithm.leftUniform.proj_uniform tuple a σ ξ }
      sigmaAFixed := algorithm.sigmaAFixed
      output_sigmaA_eq := by
        intro tuple
        change (algorithm.instanceOf tuple).SigmaA = algorithm.sigmaAFixed
        exact algorithm.output_sigmaA_eq tuple
      output_sat_trivial := by
        intro tuple a σ
        change (algorithm.instanceOf tuple).evalGraph.graph.sat a σ
        exact algorithm.output_sat_trivial tuple a σ
      -- Def 7.5(4) left tuple evaluation is unchanged: the §13 reduction keeps the left
      -- vertex set `A` and the evaluator (`section13ReducedLeftEvalGraph.eval := G.eval`).
      leftEvalPoints := fun tuple a j => algorithm.leftEvalPoints tuple a j
      leftEvalValueEquiv := fun tuple => algorithm.leftEvalValueEquiv tuple
      eval_leftEvalPoints := fun tuple a σ j =>
        algorithm.eval_leftEvalPoints tuple a σ j
      -- The ancestor points of Def 7.5(5) are unchanged: §13 reduces only the right (B) side,
      -- and `section13ReducedComposableGraph` keeps `A`, `Omega` and `proj` from `G`.
      leftProjPoints := fun tuple a ξ => algorithm.leftProjPoints tuple a ξ
      leftProjEncode := fun tuple => algorithm.leftProjEncode tuple
      proj_leftProjValue := fun tuple a σ ξ => algorithm.proj_leftProjValue tuple a σ ξ
      output_quality_eq := by
        intro tuple
        apply rightDegreeReductionQuality_congr
        exact algorithm.output_quality_eq tuple
      output_size_le := by
        intro tuple
        dsimp [reducedParams, rightDegreeReducedEdgeParams]
        calc
          LeftTargetReaderLDRC.graphSize
              (section13ReducedLeftTargetReader family Delta
                (algorithm.instanceOf tuple)
                (by
                  rw [algorithm.output_quality_eq tuple]
                  exact reduced_deltaMin_lt_one))
              ≤ (family.T Delta + 1) *
                  LeftTargetReaderLDRC.graphSize (algorithm.instanceOf tuple) :=
                section13ReducedLeftTargetReader_graphSize_le family Delta
                  (algorithm.instanceOf tuple) _
          _ ≤ (family.T Delta + 1) * algorithm.params.size :=
                Nat.mul_le_mul_left _ (algorithm.output_size_le tuple)
      output_leftDegree_eq := by
        intro tuple a
        dsimp [reducedParams, rightDegreeReducedEdgeParams,
          section13ReducedLeftTargetReader, section13ReducedLeftEvalGraph]
        exact (section13ReducedComposableGraph_leftDegree family Delta
            (algorithm.instanceOf tuple).evalGraph.graph a).trans
          (congrArg (family.T Delta * ·) (algorithm.output_leftDegree_eq tuple a))
      output_rightDegree_eq := by
        intro tuple b
        dsimp [reducedParams, rightDegreeReducedEdgeParams,
          section13ReducedLeftTargetReader, section13ReducedLeftEvalGraph]
        exact section13ReducedComposableGraph_rightDegree family Delta
          (algorithm.instanceOf tuple).evalGraph.graph b
      output_soundnessConstant_le := by
        intro tuple
        dsimp [section13ReducedLeftTargetReader]
        linarith [algorithm.output_soundnessConstant_le tuple] }
  exact ⟨
    { algorithm := reducedAlgorithm
      sourceDomain_eq := rfl
      targetDomain_eq := rfl
      sigmaAFixed_eq := rfl
      leftEvalValueEquiv_heq := HEq.rfl
      leftProjEncode_heq := HEq.rfl
      source_eq := rfl
      target_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      block_eq := rfl
      size_bound := by
        obtain ⟨C, hC, hsz, _⟩ :=
          rightDegreeReducedEdgeParams_size_bound family.toRightDegreeReductionProfile
            Delta_pos algorithm.params
        exact ⟨C, hC, hsz⟩
      degLeft_eq := rfl
      degRight_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun δ => rfl
      soundnessConstant_bound := le_rfl }⟩

/--
Lemma 8.5(1), max-degree RM-LR right-degree reduction: there is a
`Lemma85MaxDegreeRMLRRightDegreeReductionOutput` for the input, an exactly right-regular
RM-LR.

The input may have tuple-dependent right degrees.  Its field `edgeUniform` (a tuple-uniform
edge type) makes the Section-13 cloud `Σ b, [deg(b)]` tuple-uniform via the canonical
equivalence `Σ b, [deg(b)] ≃ Edge`.
-/
theorem section13_rmLRMaxDegreeRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85MaxDegreeRMLRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Nonempty (Lemma85MaxDegreeRMLRRightDegreeReductionOutput input) := by
  rcases input with
    ⟨profile, Delta, Delta_pos, algorithm, edgeUniform, reduced_deltaMin_lt_one⟩
  dsimp at hprofile ⊢
  cases hprofile
  let reducedQuality :=
    rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
      algorithm.quality reduced_deltaMin_lt_one
  let reducedParams :=
    rightDegreeReducedEdgeParams family.toRightDegreeReductionProfile Delta
      algorithm.params
  let reducedAlgorithm : RMLeftReaderConstructionAlgorithm :=
    { sourceDomain := algorithm.sourceDomain
      targetDomain := algorithm.targetDomain
      source := algorithm.source
      target := algorithm.target
      tupleArity := algorithm.tupleArity
      tupleCount := algorithm.tupleCount
      params := reducedParams
      quality := reducedQuality
      soundnessConstant := algorithm.soundnessConstant + 2
      soundnessConstant_pos := by linarith [algorithm.soundnessConstant_pos]
      instanceOf := fun tuple =>
        section13ReducedLeftTargetReader family Delta
          (algorithm.instanceOf tuple)
          (by
            rw [algorithm.output_quality_eq tuple]
            exact reduced_deltaMin_lt_one)
      leftUniform :=
        { A := algorithm.leftUniform.A
          B := edgeUniform.Edge
          Omega := algorithm.leftUniform.Omega
          fintypeA := algorithm.leftUniform.fintypeA
          fintypeB := edgeUniform.fintypeEdge
          fintypeOmega := algorithm.leftUniform.fintypeOmega
          decEqA := algorithm.leftUniform.decEqA
          decEqB := edgeUniform.decEqEdge
          decEqOmega := algorithm.leftUniform.decEqOmega
          aEquiv := fun tuple => algorithm.leftUniform.aEquiv tuple
          bEquiv := fun tuple =>
            (section13ReducedRightEdgeEquiv
              (algorithm.instanceOf tuple).evalGraph.graph).trans
                (edgeUniform.edgeEquiv tuple)
          labelEquiv := fun tuple => algorithm.leftUniform.labelEquiv tuple
          proj := fun tuple => algorithm.leftUniform.proj tuple
          proj_uniform := by
            intro tuple a σ ξ
            exact algorithm.leftUniform.proj_uniform tuple a σ ξ }
      sigmaAFixed := algorithm.sigmaAFixed
      output_sigmaA_eq := by
        intro tuple
        change (algorithm.instanceOf tuple).SigmaA = algorithm.sigmaAFixed
        exact algorithm.output_sigmaA_eq tuple
      output_sat_trivial := by
        intro tuple a σ
        change (algorithm.instanceOf tuple).evalGraph.graph.sat a σ
        exact algorithm.output_sat_trivial tuple a σ
      leftEvalPoints := fun tuple a j => algorithm.leftEvalPoints tuple a j
      leftEvalValueEquiv := fun tuple => algorithm.leftEvalValueEquiv tuple
      eval_leftEvalPoints := fun tuple a σ j =>
        algorithm.eval_leftEvalPoints tuple a σ j
      leftProjPoints := fun tuple a ξ => algorithm.leftProjPoints tuple a ξ
      leftProjEncode := fun tuple => algorithm.leftProjEncode tuple
      proj_leftProjValue := fun tuple a σ ξ => algorithm.proj_leftProjValue tuple a σ ξ
      output_quality_eq := by
        intro tuple
        apply rightDegreeReductionQuality_congr
        exact algorithm.output_quality_eq tuple
      output_size_le := by
        intro tuple
        dsimp [reducedParams, rightDegreeReducedEdgeParams]
        calc
          LeftTargetReaderLDRC.graphSize
              (section13ReducedLeftTargetReader family Delta
                (algorithm.instanceOf tuple)
                (by
                  rw [algorithm.output_quality_eq tuple]
                  exact reduced_deltaMin_lt_one))
              ≤ (family.T Delta + 1) *
                  LeftTargetReaderLDRC.graphSize (algorithm.instanceOf tuple) :=
                section13ReducedLeftTargetReader_graphSize_le family Delta
                  (algorithm.instanceOf tuple) _
          _ ≤ (family.T Delta + 1) * algorithm.params.size :=
                Nat.mul_le_mul_left _ (algorithm.output_size_le tuple)
      output_leftDegree_eq := by
        intro tuple a
        dsimp [reducedParams, rightDegreeReducedEdgeParams,
          section13ReducedLeftTargetReader, section13ReducedLeftEvalGraph]
        exact (section13ReducedComposableGraph_leftDegree family Delta
            (algorithm.instanceOf tuple).evalGraph.graph a).trans
          (congrArg (family.T Delta * ·) (algorithm.output_leftDegree_eq tuple a))
      output_rightDegree_eq := by
        intro tuple b
        dsimp [reducedParams, rightDegreeReducedEdgeParams,
          section13ReducedLeftTargetReader, section13ReducedLeftEvalGraph]
        exact section13ReducedComposableGraph_rightDegree family Delta
          (algorithm.instanceOf tuple).evalGraph.graph b
      output_soundnessConstant_le := by
        intro tuple
        dsimp [section13ReducedLeftTargetReader]
        linarith [algorithm.output_soundnessConstant_le tuple] }
  exact ⟨
    { algorithm := reducedAlgorithm
      sourceDomain_eq := rfl
      targetDomain_eq := rfl
      sigmaAFixed_eq := rfl
      leftEvalValueEquiv_heq := HEq.rfl
      leftProjEncode_heq := HEq.rfl
      source_eq := rfl
      target_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      block_eq := rfl
      size_bound := by
        obtain ⟨C, hC, hsz, hbd⟩ :=
          rightDegreeReducedEdgeParams_size_bound family.toRightDegreeReductionProfile
            Delta_pos algorithm.params
        exact ⟨C, hC, hsz, hbd⟩
      degLeft_eq := rfl
      degRight_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun δ => rfl
      soundnessConstant_bound := le_rfl }⟩

/--
Lemma 8.5(3) / Lemma 13.5, RM-LPR right-degree reduction: there is a
`Lemma85RMLPRRightDegreeReductionOutput` for the input, obtained from Proposition 13.4 together
with the point-association transport of Section 13.3.
-/
theorem section13_rmLPRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMLPRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Nonempty (Lemma85RMLPRRightDegreeReductionOutput input) := by
  rcases input with ⟨profile, Delta, Delta_pos, algorithm, reduced_deltaMin_lt_one⟩
  dsimp at hprofile ⊢
  cases hprofile
  let reducedQuality :=
    rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
      algorithm.quality reduced_deltaMin_lt_one
  let reducedParams :=
    rightDegreeReducedEdgeParams family.toRightDegreeReductionProfile Delta
      algorithm.params
  let reducedPointMultiplicity :=
    algorithm.pointAssociationMultiplicity * algorithm.params.degRight
  let reducedAlgorithm : RMLeftPointReaderConstructionAlgorithm :=
    { sourceDomain := algorithm.sourceDomain
      targetDomain := algorithm.targetDomain
      source := algorithm.source
      target := algorithm.target
      tupleArity := algorithm.tupleArity
      tupleCount := algorithm.tupleCount
      params := reducedParams
      quality := reducedQuality
      instanceOf := fun tuple =>
        section13ReducedLeftPointReader family Delta
          (algorithm.instanceOf tuple)
          (algorithm.output_pointDegree_pos tuple)
          (by
            rw [algorithm.output_quality_eq tuple]
            exact reduced_deltaMin_lt_one)
      uniform := section13ReducedLeftPointUniform family Delta algorithm reduced_deltaMin_lt_one
      output_sigmaA_eq := by
        intro tuple
        exact algorithm.output_sigmaA_eq tuple
      output_sigmaA_transport_uniform := by
        intro tuple σ
        exact algorithm.output_sigmaA_transport_uniform tuple σ
      output_sat_trivial := by
        intro tuple a σ
        exact algorithm.output_sat_trivial tuple a σ
      soundnessConstant := algorithm.soundnessConstant + 2
      soundnessConstant_nonneg := by linarith [algorithm.soundnessConstant_nonneg]
      output_soundnessConstant_le := by
        intro tuple
        dsimp [section13ReducedLeftPointReader]
        linarith [algorithm.output_soundnessConstant_le tuple]
      sourcePointNonempty := algorithm.sourcePointNonempty
      sourceDecodedNonempty := algorithm.sourceDecodedNonempty
      uniformANonempty := algorithm.uniformANonempty
      sourceCodeRelativeDistance := algorithm.sourceCodeRelativeDistance
      sourceCodeRelativeDistance_nonneg := algorithm.sourceCodeRelativeDistance_nonneg
      sourceCodeRelativeDistance_le := algorithm.sourceCodeRelativeDistance_le
      source_code_relative_distance := algorithm.source_code_relative_distance
      pointAssociationMultiplicity := reducedPointMultiplicity
      pointAssociationMultiplicity_pos := by
        dsimp [reducedPointMultiplicity]
        exact Nat.mul_pos algorithm.pointAssociationMultiplicity_pos algorithm.params.degRight_pos
      output_pointAssociation_regular := by
        intro tuple p
        dsimp [reducedPointMultiplicity, section13ReducedLeftPointReader,
          section13ReducedLeftPointEvalGraph]
        change
          Fintype.card
              {b : (section13ReducedLeftPointEvalGraph family Delta
                (algorithm.instanceOf tuple).evalGraph
                (algorithm.output_pointDegree_pos tuple)).base.graph.B //
                (section13ReducedLeftPointEvalGraph family Delta
                  (algorithm.instanceOf tuple).evalGraph
                  (algorithm.output_pointDegree_pos tuple)).point b = p} =
            algorithm.pointAssociationMultiplicity * algorithm.params.degRight
        rw [(section13ReducedLeftPointEvalGraph family Delta
          (algorithm.instanceOf tuple).evalGraph
          (algorithm.output_pointDegree_pos tuple)).point_regular p]
        dsimp [section13ReducedLeftPointEvalGraph]
        have hconcrete := (algorithm.instanceOf tuple).evalGraph.point_regular p
        have halg := algorithm.output_pointAssociation_regular tuple p
        rw [hconcrete] at halg
        rw [halg, algorithm.output_pointDegree_eq_params tuple]
      output_quality_eq := by
        intro tuple
        apply rightDegreeReductionQuality_congr
        exact algorithm.output_quality_eq tuple
      output_size_le := by
        intro tuple
        dsimp [reducedParams, rightDegreeReducedEdgeParams]
        calc
          LeftPointReaderLDRC.graphSize
              (section13ReducedLeftPointReader family Delta
                (algorithm.instanceOf tuple)
                (algorithm.output_pointDegree_pos tuple)
                (by
                  rw [algorithm.output_quality_eq tuple]
                  exact reduced_deltaMin_lt_one))
              ≤ (family.T Delta + 1) *
                  LeftPointReaderLDRC.graphSize (algorithm.instanceOf tuple) :=
                section13ReducedLeftPointReader_graphSize_le family Delta
                  (algorithm.instanceOf tuple) _ _
          _ ≤ (family.T Delta + 1) * algorithm.params.size :=
                Nat.mul_le_mul_left _ (algorithm.output_size_le tuple)
      output_leftDegree_eq := by
        intro tuple a
        dsimp [reducedParams, rightDegreeReducedEdgeParams,
          section13ReducedLeftPointReader, section13ReducedLeftPointEvalGraph,
          section13ReducedLeftEvalGraph]
        exact (section13ReducedComposableGraph_leftDegree family Delta
            (algorithm.instanceOf tuple).evalGraph.base.graph a).trans
          (congrArg (family.T Delta * ·) (algorithm.output_leftDegree_eq tuple a))
      output_rightDegree_eq := by
        intro tuple b
        dsimp [reducedParams, rightDegreeReducedEdgeParams,
          section13ReducedLeftPointReader, section13ReducedLeftPointEvalGraph,
          section13ReducedLeftEvalGraph]
        exact section13ReducedComposableGraph_rightDegree family Delta
          (algorithm.instanceOf tuple).evalGraph.base.graph b
      -- The Def 7.5(4) left-evaluation law of the RM-LPR is unchanged: §13 reduces only
      -- the right (B) side; the left vertices, `SigmaA` and `base.eval` are unchanged.
      leftEvalPoints := fun tuple a j => algorithm.leftEvalPoints tuple a j
      leftEvalValueEquiv := fun tuple => algorithm.leftEvalValueEquiv tuple
      eval_leftEvalPoints := fun tuple a σ j => algorithm.eval_leftEvalPoints tuple a σ j
      -- The uniformity fields are those of the input (the left side is unchanged).
      leftEvalPoints_aIndep := fun tuple a a' j => algorithm.leftEvalPoints_aIndep tuple a a' j
      leftEvalValueEquiv_uniform := algorithm.leftEvalValueEquiv_uniform
      leftEvalValueEquiv_uniform_eq := fun tuple => algorithm.leftEvalValueEquiv_uniform_eq tuple
      leftProjPoints := fun tuple a ξ => algorithm.leftProjPoints tuple a ξ
      leftProjEncode := fun tuple => algorithm.leftProjEncode tuple
      proj_leftProjValue := fun tuple a σ ξ => algorithm.proj_leftProjValue tuple a σ ξ
      -- The reduced point evaluator reads the original one at the underlying right vertex
      -- (`section13ReducedLeftPointEvalGraph.evalPoint := fun bi => G.evalPoint bi.1`), so
      -- the point-evaluation law applies at `bi.1`.
      pointEvalValueExtract := fun tuple X => algorithm.pointEvalValueExtract tuple X
      evalPoint_pointEvalValue := fun tuple bi X =>
        algorithm.evalPoint_pointEvalValue tuple bi.1 X
      pointEvalValueExtract_inj := fun tuple X X' h =>
        algorithm.pointEvalValueExtract_inj tuple X X' h
      -- `SigmaA`, `leftProjEncode` and `pointEvalValueExtract` are those of `algorithm`.
      pointEvalValueExtract_leftProjEncode := fun tuple v =>
        algorithm.pointEvalValueExtract_leftProjEncode tuple v }
  exact ⟨
    { algorithm := reducedAlgorithm
      sourceDomain_eq := rfl
      targetDomain_eq := rfl
      uniformSigmaA_eq := rfl
      leftEvalValueEquiv_heq := HEq.rfl
      leftEvalPoints_heq := fun _ => HEq.rfl
      leftProjPoints_heq := fun _ => HEq.rfl
      instanceOf_A_eq := fun _ => rfl
      instanceOf_Omega_eq := fun _ => rfl
      leftEvalPoints_pt_heq := fun _ _ _ => HEq.rfl
      leftProjPoints_pt_heq := fun _ _ _ => HEq.rfl
      -- A reduced edge `e` lies over the original edge `e.2.1.1`.
      edgeProj := fun _ e => e.2.1.1
      -- The reduced label is `G.graph.label e.2.1.1` and `Omega` is unchanged.
      label_edgeProj_eq := fun _ _ => rfl
      source_eq := rfl
      target_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      block_eq := rfl
      size_bound := by
        obtain ⟨C, hC, hsz, hbd⟩ :=
          rightDegreeReducedEdgeParams_size_bound family.toRightDegreeReductionProfile
            Delta_pos algorithm.params
        exact ⟨C, hC, hsz, hbd⟩
      degLeft_eq := rfl
      degRight_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun δ => rfl
      soundnessConstant_bound := le_rfl }⟩

/--
The tuple-uniform outer geometry of the §13 right-degree-reduced RM-RR algorithm (§8.5(4)).

It transports `algorithm.outerUniform` along `section13ReducedRightEvalGraph`: the reduced
graph copies the original `A`/`Omega`/`label`/`proj` and only multiplies the right cloud, so
`A`/`Omega`/`aEquiv`/`labelEquiv`/`proj`/`proj_uniform` are those of the input and
`B := section13UniformRightCloud`, with `bEquiv` transported via
`section13ReducedRightUniformEquiv` as in `section13ReducedRightPointUniform`.  The per-label
fiber multiplicity is not part of `RMRROuterUniformStructure`; §9.1 obtains it from the reduced
per-label fiber count `section13ReducedComposableGraph_labelFiberCard`. -/
noncomputable def section13ReducedRightUniform_residual
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMRRConstructionAlgorithm)
    (reduced_deltaMin_lt_one :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1) :
    RMRROuterUniformStructure algorithm.sourceDomain algorithm.targetDomain
      algorithm.tupleArity algorithm.tupleCount
      (fun tuple =>
        section13ReducedRightReader family Delta
          (algorithm.instanceOf tuple)
          (RMRRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
            algorithm tuple)
          (by
            rw [algorithm.output_quality_eq tuple]
            exact reduced_deltaMin_lt_one)) where
  A := algorithm.outerUniform.A
  B := section13UniformRightCloud algorithm.outerUniform.B algorithm.params.degRight
  Omega := algorithm.outerUniform.Omega
  fintypeA := algorithm.outerUniform.fintypeA
  fintypeB := by
    classical
    letI := algorithm.outerUniform.fintypeB
    infer_instance
  fintypeOmega := algorithm.outerUniform.fintypeOmega
  decEqA := algorithm.outerUniform.decEqA
  decEqB := by
    classical
    letI := algorithm.outerUniform.decEqB
    infer_instance
  decEqOmega := algorithm.outerUniform.decEqOmega
  aEquiv := fun tuple => algorithm.outerUniform.aEquiv tuple
  bEquiv := fun tuple =>
    section13ReducedRightUniformEquiv (algorithm.instanceOf tuple).evalGraph.graph
      (algorithm.outerUniform.bEquiv tuple) algorithm.params.degRight
      (algorithm.output_rightDegree_eq tuple)
  labelEquiv := fun tuple => algorithm.outerUniform.labelEquiv tuple
  proj := fun tuple => algorithm.outerUniform.proj tuple
  proj_uniform := by
    intro tuple a σ ξ
    exact algorithm.outerUniform.proj_uniform tuple a σ ξ
  -- Def 7.5(4) is unchanged: the reduced evaluator reads only the underlying right vertex
  -- (`section13ReducedRightEvalGraph.eval := fun bi => G.eval bi.1`), so the evaluation
  -- points and law are the input's at `bi.1`.
  targetEvalValueEquiv := fun tuple => algorithm.outerUniform.targetEvalValueEquiv tuple
  targetEvalPoints := fun tuple b j =>
    algorithm.outerUniform.targetEvalPoints tuple b.1 j
  eval_targetEvalPoints := fun tuple b σ j =>
    algorithm.outerUniform.eval_targetEvalPoints tuple b.1 σ j

/-- The §13 right-degree-reduced RM-RR algorithm, the algorithm of the output returned by
`section13_rmRRRightDegreeReduction`.  It is a `def` so that the §9.1 construction can transport
the geometry data `RMRROuterUniformData` onto it definitionally.  The hypothesis
`Delta_pos` is needed only for the output's `size_bound`, not here. -/
noncomputable def section13RMRRReducedAlgorithm
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMRRConstructionAlgorithm)
    (reduced_deltaMin_lt_one :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1) :
    RMRRConstructionAlgorithm :=
  let reducedQuality :=
    rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
      algorithm.quality reduced_deltaMin_lt_one
  let reducedParams :=
    rightDegreeReducedRMParams family.toRightDegreeReductionProfile Delta
      algorithm.params
  { sourceDomain := algorithm.sourceDomain
    targetDomain := algorithm.targetDomain
    source := algorithm.source
    target := algorithm.target
    tupleArity := algorithm.tupleArity
    tupleCount := algorithm.tupleCount
    params := reducedParams
    quality := reducedQuality
    soundnessConstant := algorithm.soundnessConstant + 2
    soundnessConstant_pos := by linarith [algorithm.soundnessConstant_pos]
    instanceOf := fun tuple =>
      section13ReducedRightReader family Delta
        (algorithm.instanceOf tuple)
        (RMRRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
          algorithm tuple)
        (by
          rw [algorithm.output_quality_eq tuple]
          exact reduced_deltaMin_lt_one)
    outerUniform :=
      section13ReducedRightUniform_residual family Delta algorithm reduced_deltaMin_lt_one
    -- §13 right-degree reduction preserves `targetDomain` and `target`, so the Def 7.5
    -- B-vertex coherence is that of the input algorithm.
    targetDomain_card_coherent := algorithm.targetDomain_card_coherent
    output_quality_eq := by
      intro tuple
      apply rightDegreeReductionQuality_congr
      exact algorithm.output_quality_eq tuple
    output_size_le := by
      intro tuple
      dsimp [reducedParams, rightDegreeReducedRMParams]
      calc
        RightReaderLDRC.graphSize
            (section13ReducedRightReader family Delta
              (algorithm.instanceOf tuple)
              (RMRRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
                algorithm tuple)
              (by
                rw [algorithm.output_quality_eq tuple]
                exact reduced_deltaMin_lt_one))
            ≤ (family.T Delta + 1) *
                RightReaderLDRC.graphSize (algorithm.instanceOf tuple) :=
              section13ReducedRightReader_graphSize_le family Delta
                (algorithm.instanceOf tuple) _ _
        _ ≤ (family.T Delta + 1) * algorithm.params.size :=
              Nat.mul_le_mul_left _ (algorithm.output_size_le tuple)
    output_leftDegree_eq := by
      intro tuple a
      dsimp [reducedParams, rightDegreeReducedRMParams,
        section13ReducedRightReader, section13ReducedRightEvalGraph]
      exact (section13ReducedComposableGraph_leftDegree family Delta
          (algorithm.instanceOf tuple).evalGraph.graph a).trans
        (congrArg (family.T Delta * ·) (algorithm.output_leftDegree_eq tuple a))
    output_rightDegree_eq := by
      intro tuple b
      dsimp [reducedParams, rightDegreeReducedRMParams,
        section13ReducedRightReader, section13ReducedRightEvalGraph]
      exact section13ReducedComposableGraph_rightDegree family Delta
        (algorithm.instanceOf tuple).evalGraph.graph b
    output_soundnessConstant_le := by
      intro tuple
      dsimp [section13ReducedRightReader]
      linarith [algorithm.output_soundnessConstant_le tuple] }

/-- The full §13 RM-RR output over `section13RMRRReducedAlgorithm`, analogous to
`lemma86Output`: a `def` whose `algorithm` is definitionally `section13RMRRReducedAlgorithm`. -/
noncomputable def lemma85RMRROutput
    (family : BipartiteExpanderFamily) (input : Lemma85RMRRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Lemma85RMRRRightDegreeReductionOutput input := by
  rcases input with ⟨profile, Delta, Delta_pos, algorithm, reduced_deltaMin_lt_one⟩
  dsimp at hprofile ⊢
  cases hprofile
  exact
    { algorithm := section13RMRRReducedAlgorithm family Delta algorithm reduced_deltaMin_lt_one
      sourceDomain_eq := rfl
      targetDomain_eq := rfl
      source_eq := rfl
      target_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      block_eq := rfl
      depth_eq := rfl
      size_bound :=
        rightDegreeReducedRMParams_size_bound family.toRightDegreeReductionProfile
          Delta_pos algorithm.params
      degLeft_eq := rfl
      degRight_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun δ => rfl
      soundnessConstant_bound := le_rfl }

/-- The §13 RM-RR output together with the definitional identity
`algorithm = section13RMRRReducedAlgorithm …`, analogous to
`Lemma86SwitchingSidesOutputWithData`. -/
structure Lemma85RMRRRightDegreeReductionOutputWithData
    (family : BipartiteExpanderFamily) (input : Lemma85RMRRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) where
  base : Lemma85RMRRRightDegreeReductionOutput input
  algorithm_eq :
    base.algorithm =
      section13RMRRReducedAlgorithm family input.Delta input.algorithm
        (hprofile ▸ input.reduced_deltaMin_lt_one)

/-- `lemma85RMRROutput` together with its definitional identity. -/
noncomputable def lemma85RMRROutput_withData
    (family : BipartiteExpanderFamily) (input : Lemma85RMRRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Lemma85RMRRRightDegreeReductionOutputWithData family input hprofile := by
  rcases input with ⟨profile, Delta, Delta_pos, algorithm, h⟩
  dsimp at hprofile ⊢
  cases hprofile
  exact
    { base :=
        lemma85RMRROutput family
          { profile := _, Delta := Delta, Delta_pos := Delta_pos, algorithm := algorithm,
            reduced_deltaMin_lt_one := h } rfl
      algorithm_eq := rfl }

/--
Lemma 8.5(4) / Lemma 13.7, RM-RR right-degree reduction: there is a
`Lemma85RMRRRightDegreeReductionOutput` for the input (namely `lemma85RMRROutput`), obtained from
Proposition 13.6 together with preservation of the right-evaluator tuple/eval maps under the
copied `B`-cloud.
-/
theorem section13_rmRRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMRRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Nonempty (Lemma85RMRRRightDegreeReductionOutput input) :=
  ⟨lemma85RMRROutput family input hprofile⟩

/-- The §13 right-degree-reduced RM-RPR algorithm, a `def` analogous to
`section13RMRRReducedAlgorithm`.  It replaces the right side by cloud vertices `bi = ⟨b,i⟩`
that read only `bi.1`, and keeps the target domain, the target points and the RM-RPR
Def 7.5(4) / 7.6(1) laws. -/
noncomputable def section13RMRPRReducedAlgorithm
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (algorithm : RMRPRConstructionAlgorithm)
    (reduced_deltaMin_lt_one :
      rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
        algorithm.quality.deltaMin < 1) :
    RMRPRConstructionAlgorithm :=
  let reducedQuality :=
    rightDegreeReductionQuality family.toRightDegreeReductionProfile Delta
      algorithm.quality reduced_deltaMin_lt_one
  let reducedParams :=
    rightDegreeReducedRMParams family.toRightDegreeReductionProfile Delta
      algorithm.params
  { sourceDomain := algorithm.sourceDomain
    targetDomain := algorithm.targetDomain
    source := algorithm.source
    target := algorithm.target
    tupleArity := algorithm.tupleArity
    tupleCount := algorithm.tupleCount
    params := reducedParams
    depth_eq_one := by
      dsimp [reducedParams, rightDegreeReducedRMParams]
      exact algorithm.depth_eq_one
    quality := reducedQuality
    instanceOf := fun tuple =>
      section13ReducedRightPointReader family Delta
        (algorithm.instanceOf tuple)
        (RMRPRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
          algorithm tuple)
        (by
          rw [algorithm.output_quality_eq tuple]
          exact reduced_deltaMin_lt_one)
    uniform := section13ReducedRightPointUniform family Delta algorithm reduced_deltaMin_lt_one
    soundnessConstant := algorithm.soundnessConstant + 2
    soundnessConstant_nonneg := by linarith [algorithm.soundnessConstant_nonneg]
    output_soundnessConstant_le := by
      intro tuple
      dsimp [section13ReducedRightPointReader]
      linarith [algorithm.output_soundnessConstant_le tuple]
    sourcePointNonempty := algorithm.sourcePointNonempty
    sourceDecodedNonempty := algorithm.sourceDecodedNonempty
    uniformBNonempty := by
      rcases algorithm.uniformBNonempty with ⟨b⟩
      exact ⟨⟨b, ⟨0, algorithm.params.degRight_pos⟩⟩⟩
    sourceCodeRelativeDistance := algorithm.sourceCodeRelativeDistance
    sourceCodeRelativeDistance_nonneg := algorithm.sourceCodeRelativeDistance_nonneg
    sourceCodeRelativeDistance_le := algorithm.sourceCodeRelativeDistance_le
    source_code_relative_distance := algorithm.source_code_relative_distance
    pointAssociationMultiplicity := algorithm.pointAssociationMultiplicity
    pointAssociationMultiplicity_pos := algorithm.pointAssociationMultiplicity_pos
    output_pointAssociation_regular := by
      intro tuple p
      dsimp [section13ReducedRightPointReader, section13ReducedRightPointEvalGraph]
      exact algorithm.output_pointAssociation_regular tuple p
    output_quality_eq := by
      intro tuple
      apply rightDegreeReductionQuality_congr
      exact algorithm.output_quality_eq tuple
    output_size_le := by
      intro tuple
      dsimp [reducedParams, rightDegreeReducedRMParams]
      calc
        RightPointReaderLDRC.graphSize
            (section13ReducedRightPointReader family Delta
              (algorithm.instanceOf tuple)
              (RMRPRConstructionAlgorithm.output_evaluatorDegree_pos_or_tupleCount_zero
                algorithm tuple)
              (by
                rw [algorithm.output_quality_eq tuple]
                exact reduced_deltaMin_lt_one))
            ≤ (family.T Delta + 1) *
                RightPointReaderLDRC.graphSize (algorithm.instanceOf tuple) :=
              section13ReducedRightPointReader_graphSize_le family Delta
                (algorithm.instanceOf tuple) _ _
        _ ≤ (family.T Delta + 1) * algorithm.params.size :=
              Nat.mul_le_mul_left _ (algorithm.output_size_le tuple)
    output_leftDegree_eq := by
      intro tuple a
      dsimp [reducedParams, rightDegreeReducedRMParams,
        section13ReducedRightPointReader, section13ReducedRightPointEvalGraph,
        section13ReducedRightEvalGraph]
      exact (section13ReducedComposableGraph_leftDegree family Delta
          (algorithm.instanceOf tuple).evalGraph.base.graph a).trans
        (congrArg (family.T Delta * ·) (algorithm.output_leftDegree_eq tuple a))
    output_rightDegree_eq := by
      intro tuple b
      dsimp [reducedParams, rightDegreeReducedRMParams,
        section13ReducedRightPointReader, section13ReducedRightPointEvalGraph,
        section13ReducedRightEvalGraph]
      exact section13ReducedComposableGraph_rightDegree family Delta
        (algorithm.instanceOf tuple).evalGraph.base.graph b
    labelFiberMultiplicity := family.T Delta * algorithm.labelFiberMultiplicity
    labelFiberMultiplicity_pos :=
      Nat.mul_pos (family.T_pos Delta) algorithm.labelFiberMultiplicity_pos
    output_labelFiberCard_regular := by
      intro tuple a ξ
      have h13 := section13ReducedComposableGraph_labelFiberCard family Delta
        (algorithm.instanceOf tuple).evalGraph.base.graph a ξ
      have hreg := algorithm.output_labelFiberCard_regular tuple a ξ
      rw [hreg] at h13
      convert h13 using 1
      exact @Fintype.card_congr _ _ (Fintype.ofFinite _) (Fintype.ofFinite _) (Equiv.refl _)
    -- §8.5(5) preserves `targetDomain`/`target`, so the Def 7.5 B-vertex coherence is that
    -- of the input.
    targetDomain_card_coherent := algorithm.targetDomain_card_coherent
    -- The RM-RPR Def 7.5(4) law is unchanged: the reduced evaluator reads only `bi.1`
    -- (`section13ReducedRightEvalGraph.eval := fun bi => G.eval bi.1`), and the target
    -- domain and points are unchanged.
    targetEvalValueEquiv := fun tuple => algorithm.targetEvalValueEquiv tuple
    targetEvalPoints := fun tuple bi j => algorithm.targetEvalPoints tuple bi.1 j
    eval_targetEvalPoints := fun tuple bi σ j =>
      algorithm.eval_targetEvalPoints tuple bi.1 σ j
    -- The uniformity fields are those of the input, evaluated at `bi.1`.
    targetEvalPoints_bIndep := fun tuple bi bi' j =>
      algorithm.targetEvalPoints_bIndep tuple bi.1 bi'.1 j
    targetEvalValueEquiv_tupleIndep := fun tuple tuple' =>
      algorithm.targetEvalValueEquiv_tupleIndep tuple tuple' }

/-- The full §13 RM-RPR output over `section13RMRPRReducedAlgorithm`, analogous to
`lemma85RMRROutput`: a `def` whose `algorithm` is definitionally
`section13RMRPRReducedAlgorithm`. -/
noncomputable def lemma85RMRPROutput
    (family : BipartiteExpanderFamily) (input : Lemma85RMRPRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Lemma85RMRPRRightDegreeReductionOutput input := by
  rcases input with ⟨profile, Delta, Delta_pos, algorithm, reduced_deltaMin_lt_one⟩
  dsimp at hprofile ⊢
  cases hprofile
  exact
    { algorithm :=
        section13RMRPRReducedAlgorithm family Delta algorithm reduced_deltaMin_lt_one
      sourceDomain_eq := rfl
      targetDomain_eq := rfl
      source_eq := rfl
      target_eq := rfl
      tupleArity_eq := rfl
      tupleCount_eq := rfl
      block_eq := rfl
      depth_eq := rfl
      size_bound :=
        rightDegreeReducedRMParams_size_bound family.toRightDegreeReductionProfile
          Delta_pos algorithm.params
      degLeft_eq := rfl
      degRight_eq := rfl
      deltaMin_eq := rfl
      listMax_eq := fun δ => rfl
      soundnessConstant_bound := le_rfl }

/-- The §13 RM-RPR output together with the definitional identity
`algorithm = section13RMRPRReducedAlgorithm …`, analogous to
`Lemma85RMRRRightDegreeReductionOutputWithData`. -/
structure Lemma85RMRPRRightDegreeReductionOutputWithData
    (family : BipartiteExpanderFamily) (input : Lemma85RMRPRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) where
  base : Lemma85RMRPRRightDegreeReductionOutput input
  algorithm_eq :
    base.algorithm =
      section13RMRPRReducedAlgorithm family input.Delta input.algorithm
        (hprofile ▸ input.reduced_deltaMin_lt_one)

/-- `lemma85RMRPROutput` together with its definitional identity. -/
noncomputable def lemma85RMRPROutput_withData
    (family : BipartiteExpanderFamily) (input : Lemma85RMRPRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Lemma85RMRPRRightDegreeReductionOutputWithData family input hprofile := by
  rcases input with ⟨profile, Delta, Delta_pos, algorithm, h⟩
  dsimp at hprofile ⊢
  cases hprofile
  exact
    { base :=
        lemma85RMRPROutput family
          { profile := _, Delta := Delta, Delta_pos := Delta_pos, algorithm := algorithm,
            reduced_deltaMin_lt_one := h } rfl
      algorithm_eq := rfl }

/--
Lemma 8.5(5) / Lemma 13.9, RM-RPR right-degree reduction: there is a
`Lemma85RMRPRRightDegreeReductionOutput` for the input (namely `lemma85RMRPROutput`), obtained
from Proposition 13.8 together with preservation of the right-point-reader point association.
-/
theorem section13_rmRPRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMRPRRightDegreeReductionInput)
    (hprofile : input.profile = family.toRightDegreeReductionProfile) :
    Nonempty (Lemma85RMRPRRightDegreeReductionOutput input) :=
  ⟨lemma85RMRPROutput family input hprofile⟩

end

end
end PCP.MRTwoQuery
