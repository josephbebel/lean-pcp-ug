import PCP.RazSafra.LowDegreeTest
import PCP.RazSafra.ThreeFlat.Bootstrap
import PCP.RazSafra.ThreeFlat.Lift
import PCP.RazSafra.ThreeFlat.Incidence

/-!
# Raz–Safra plane tests in low dimensions

The low-dimensional cases of the plane-versus-plane results, including the single-plane
case and the dimension-three consistency-graph proof. The large-error bounds also apply
in higher dimensions. The all-dimensional bootstrapping theorem is a separate problem.
-/

namespace PCP.RazSafra
section

open scoped BigOperators

noncomputable section

/--
Conditional probability over a finite predicate space is bounded by the unconditional
probability of either missing the conditioning space or satisfying the event. No `Nonempty`
assumption on the ambient type is needed.
-/
lemma conditionalEventProb_le_eventProb_not_space_or_event_noNonempty
    {Ω : Type*} [Fintype Ω] (space event : Ω → Prop) :
    conditionalEventProb space event ≤
      Probability.eventProb (fun x : Ω => ¬ space x ∨ event x) := by
  classical
  unfold conditionalEventProb
  set A := Finset.univ.filter (fun x : Ω => space x ∧ event x) with hA
  set S := Finset.univ.filter space with hS
  set D := Finset.univ.filter (fun x : Ω => ¬ space x) with hD
  set C := Finset.univ.filter (fun x : Ω => ¬ space x ∨ event x) with hC
  have hA_le_S : A.card ≤ S.card := by
    rw [hA, hS]
    exact Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1)
  have hS_add_D : S.card + D.card = Fintype.card Ω := by
    rw [hS, hD]
    simpa using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (p := space)
  have hD_add_A_le_C : D.card + A.card ≤ C.card := by
    have hdisj : Disjoint D A := by
      rw [Finset.disjoint_left]
      intro x hxD hxA
      rw [hD] at hxD
      rw [hA] at hxA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxD hxA
      exact hxD hxA.1
    have hsub : D ∪ A ⊆ C := by
      intro x hx
      rw [Finset.mem_union] at hx
      rw [hD] at hx
      rw [hA] at hx
      rw [hC]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with hDx | hAx
      · exact Or.inl hDx
      · exact Or.inr hAx.2
    have hcard_union : (D ∪ A).card = D.card + A.card := by
      rw [Finset.card_union_of_disjoint hdisj]
    rw [← hcard_union]
    exact Finset.card_le_card hsub
  have hprob :
      Probability.eventProb (fun x : Ω => ¬ space x ∨ event x) =
        (C.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hevent : (fun x : Ω => ¬ space x ∨ event x) = fun x : Ω => x ∈ C := by
      funext x
      rw [hC]
      simp
    rw [hevent]
    exact Probability.eventProb_mem_finset C
  rw [hprob]
  by_cases hS0 : S.card = 0
  · rw [hS0]
    norm_num
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hSpos_nat : 0 < S.card := Nat.pos_of_ne_zero hS0
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos_nat
    have hS_le_N : S.card ≤ Fintype.card Ω := by
      rw [← hS_add_D]
      exact Nat.le_add_right S.card D.card
    have hNpos_nat : 0 < Fintype.card Ω :=
      Nat.lt_of_lt_of_le hSpos_nat hS_le_N
    have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hNpos_nat
    rw [div_le_div_iff₀ hSpos hNpos]
    have hA_le_SR : (A.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hA_le_S
    have hS_add_DR : (S.card : ℝ) + (D.card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hS_add_D
    have hD_add_A_le_CR : (D.card : ℝ) + (A.card : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast hD_add_A_le_C
    nlinarith

/--
The RS97 plane-pair sampler acceptance probability is bounded by the edge probability of the
consistency graph, in every ambient dimension.

This is the counting step of Claim 1: a pair either is not a line-intersection pair or is an
accepting pair, and the RS97 consistency graph contains both kinds of pairs as edges.

For `d = 3`, a pair that does not meet in a line is parallel, and parallel pairs have small mass,
so this is the graph statement used in §5. For `d > 3`, skew pairs may dominate, and this bound
alone does not give an all-dimensional Theorem 10.
-/
theorem rs97PlaneSetPairAcceptProb_le_edgeProb_rs97PlaneSetGraphEdge_allDim
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) :
    rs97PlaneSetPairAcceptProb T ≤ edgeProb (rs97PlaneSetGraphEdge T) := by
  unfold rs97PlaneSetPairAcceptProb
  have hcond :=
    conditionalEventProb_le_eventProb_not_space_or_event_noNonempty
      (space := fun pq : RS97PlaneSet K d × RS97PlaneSet K d =>
        (pq.1.chart : AffPlane K d).intersectByLine (pq.2.chart : AffPlane K d))
      (event := rs97PlaneSetPairAccepts T)
  refine hcond.trans ?_
  rw [edgeProb_eq_eventProb]
  refine Probability.eventProb_mono ?_
  intro pq hpq
  rcases hpq with hnot | haccept
  · exact Or.inr (Or.inl hnot)
  · exact Or.inr (Or.inr haccept)

/--
All-dimensional Claim 1: acceptance probability `≥ gamma` for the RS97 conditional plane-pair
sampler implies `gamma`-pairwise consistency in the consistency-graph form used by Lemma 2.
-/
theorem isPairwiseConsistentAtLeast_rs97PlaneSetTagged_of_pairAcceptProb_allDim
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {gamma : ℝ}
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    IsPairwiseConsistentAtLeast
      (rs97PlaneSetIncidenceStructure (F := K) (d := d))
      (rs97PlaneSetTaggedAgreeLine (F := K) (d := d))
      (rs97PlaneSetTaggedTable T) gamma := by
  unfold IsPairwiseConsistentAtLeast
  rw [rs97PlaneSetTagged_consistencyGraph_eq_rs97PlaneSetGraphEdge]
  exact hpw.trans (rs97PlaneSetPairAcceptProb_le_edgeProb_rs97PlaneSetGraphEdge_allDim T)

/-! ### Dimension-two base case for the all-dimensional bootstrap -/

namespace RS97Plane

/-- The unique plane of `F²`, represented by the coordinate chart. -/
def coordinatePlane2 (K : Type*) [Field K] : RS97Plane K 2 :=
  ⟨{ base := fun _ => 0
     dir1 := fun i => if i = 0 then 1 else 0
     dir2 := fun i => if i = 1 then 1 else 0 }, by
    intro a b h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    exact ⟨h0, h1⟩⟩

end RS97Plane

namespace RS97PlaneSet

/-- The unique plane of `F²` as an element of `RS97PlaneSet K 2`. -/
def coordinatePlane2 (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    RS97PlaneSet K 2 :=
  ⟨(RS97Plane.coordinatePlane2 K : AffPlane K 2).points,
    ⟨RS97Plane.coordinatePlane2 K, rfl⟩⟩

end RS97PlaneSet

/-- An independent affine two-plane in `F²` has full direction span. -/
theorem AffPlane.dirSpan_eq_top_of_indep_dim2
    {K : Type*} [Field K] (p : AffPlane K 2) (hp : p.Indep) :
    p.dirSpan = ⊤ := by
  have hpfin : Module.finrank K p.dirSpan = 2 :=
    p.dirSpan_finrank_eq_of_indep hp
  have hamb : Module.finrank K (Fin 2 → K) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  apply Submodule.eq_top_of_finrank_eq
  rw [hpfin, hamb]

/-- An independent affine two-plane in `F²` contains every ambient point. -/
theorem AffPlane.mem_of_indep_dim2
    {K : Type*} [Field K] (p : AffPlane K 2) (hp : p.Indep) (x : Fin 2 → K) :
    p.mem x := by
  have htop := AffPlane.dirSpan_eq_top_of_indep_dim2 p hp
  exact p.mem_of_sub_mem_dirSpan_of_mem p.base_mem (by
    rw [htop]
    exact Submodule.mem_top)

/-- The point set of an independent affine two-plane in `F²` is all of `F²`. -/
theorem AffPlane.points_eq_univ_of_indep_dim2
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p : AffPlane K 2) (hp : p.Indep) :
    p.points = Finset.univ := by
  ext x
  rw [AffPlane.mem_points]
  constructor
  · intro _hx
    exact Finset.mem_univ x
  · intro _hx
    exact AffPlane.mem_of_indep_dim2 p hp x

namespace RS97PlaneSet

/-- Every plane of `RS97PlaneSet K 2` is the full ambient point set. -/
theorem points_eq_univ_dim2
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (P : RS97PlaneSet K 2) :
    P.1 = Finset.univ := by
  rw [← P.chart_points]
  exact AffPlane.points_eq_univ_of_indep_dim2 (P.chart : AffPlane K 2) P.chart.property

/-- In ambient dimension two, `RS97PlaneSet K 2` has at most one element. -/
theorem subsingleton_dim2
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    Subsingleton (RS97PlaneSet K 2) where
  allEq P Q := by
    apply Subtype.ext
    rw [points_eq_univ_dim2 P, points_eq_univ_dim2 Q]

/--
Two planes in ambient dimension two never form a line-intersection sample. Every independent
affine two-plane is the full ambient space, so the two plane sets are equal, and an independent
plane does not intersect itself in exactly a line.
-/
theorem not_chart_intersectByLine_dim2
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (P Q : RS97PlaneSet K 2) :
    ¬ (P.chart : AffPlane K 2).intersectByLine (Q.chart : AffPlane K 2) := by
  have hsub : Subsingleton (RS97PlaneSet K 2) :=
    RS97PlaneSet.subsingleton_dim2 (K := K)
  have hPQ : P = Q := @Subsingleton.elim _ hsub P Q
  subst Q
  exact AffPlane.not_intersectByLine_self_of_indep P.chart.property

end RS97PlaneSet

/--
The RS97 line-intersection sampler is empty in ambient dimension two.
-/
theorem rs97PlaneSetPairAcceptProb_dim2_eq_zero
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) :
    rs97PlaneSetPairAcceptProb T = 0 := by
  unfold rs97PlaneSetPairAcceptProb
  refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
  intro pq hspace _haccept
  exact RS97PlaneSet.not_chart_intersectByLine_dim2 pq.1 pq.2 hspace

/--
The accepting-impermissible sampled-pair event is empty in ambient dimension
two, because the underlying line-intersection sampler is empty.
-/
theorem rs97PlaneSetImpermissibleAcceptProb_dim2_eq_zero
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {r : ℕ} (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) (delta : ℝ) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta = 0 := by
  unfold rs97PlaneSetImpermissibleAcceptProb
  refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
  intro pq hspace _hbad
  exact RS97PlaneSet.not_chart_intersectByLine_dim2 pq.1 pq.2 hspace

namespace RS97PlaneSet

/--
There are no RS97 planes in ambient dimension below two: an independent affine plane has
two-dimensional direction span, which does not fit in `F^d` when `d < 2`.
-/
theorem isEmpty_of_dim_lt_two
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : d < 2) :
    IsEmpty (RS97PlaneSet K d) := by
  refine ⟨?_⟩
  intro P
  rcases P.property with ⟨p, _hpoints⟩
  have hplane :
      Module.finrank K (p : AffPlane K d).dirSpan = 2 :=
    (p : AffPlane K d).dirSpan_finrank_eq_of_indep p.property
  have hamb :
      Module.finrank K (Fin d → K) = d := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle :
      Module.finrank K (p : AffPlane K d).dirSpan ≤
        Module.finrank K (⊤ : Submodule K (Fin d → K)) :=
    Submodule.finrank_mono (show (p : AffPlane K d).dirSpan ≤
      (⊤ : Submodule K (Fin d → K)) from le_top)
  have htop :
      Module.finrank K (⊤ : Submodule K (Fin d → K)) = d := by
    rw [finrank_top, hamb]
  rw [hplane, htop] at hle
  omega

end RS97PlaneSet

/-- If `RS97PlaneSet K d` is empty, the line-intersection sampler has zero mass. -/
theorem rs97PlaneSetPairAcceptProb_eq_zero_of_isEmpty
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    [IsEmpty (RS97PlaneSet K d)]
    (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) :
    rs97PlaneSetPairAcceptProb T = 0 := by
  unfold rs97PlaneSetPairAcceptProb
  refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
  intro pq _hspace _haccept
  exact isEmptyElim pq.1

/-- If `RS97PlaneSet K d` is empty, the impermissible sampler has zero mass. -/
theorem rs97PlaneSetImpermissibleAcceptProb_eq_zero_of_isEmpty
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d r : ℕ}
    [IsEmpty (RS97PlaneSet K d)]
    (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) (delta : ℝ) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta = 0 := by
  unfold rs97PlaneSetImpermissibleAcceptProb
  refine conditionalEventProb_eq_zero_of_space_imp_not_event ?_
  intro pq _hspace _hbad
  exact isEmptyElim pq.1

/--
Theorem 10 in the degenerate ambient dimensions `d < 2`, for every exponent `c`. The sampler is
empty, so the requested consistency level is nonpositive, and any local extension labelling
witnesses consistency at level `0`.
-/
theorem rs97_theorem10_dimLt2_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : d < 2) (c : ℝ)
    (r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (gamma - 32 * rs97ErrorScalePlus (F := K) d r c) := by
  have : IsEmpty (RS97PlaneSet K d) :=
    RS97PlaneSet.isEmpty_of_dim_lt_two (K := K) hd
  have hprob : rs97PlaneSetPairAcceptProb T = 0 :=
    rs97PlaneSetPairAcceptProb_eq_zero_of_isEmpty T
  have hgamma_nonpos : gamma ≤ 0 := by
    rw [hprob] at hpw
    exact hpw
  have hzero : rs97PlaneSetGloballyConsistentAtLeast (r := r) T 0 :=
    rs97PlaneSetGloballyConsistentAtLeast_zero_of_degreeLE hTdeg
  refine rs97PlaneSetGloballyConsistentAtLeast_mono ?_ hzero
  have hscale_nonneg : 0 ≤ rs97ErrorScalePlus (F := K) d r c :=
    rs97ErrorScalePlus_nonneg (F := K) d r c
  nlinarith

/--
Theorem 9 in the degenerate ambient dimensions `d < 2`.
There are no sampled plane pairs, so the bad accepting-pair mass is
zero.
-/
theorem rs97_theorem9_dimLt2_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : d < 2) (c : ℝ)
    (r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {delta : ℝ}
    (_hTdeg : RS97PlaneSetTableDegreeLE T r) (hdelta : 0 ≤ delta) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
      64 * (rs97ErrorScalePlus (F := K) d r c + delta) := by
  have : IsEmpty (RS97PlaneSet K d) :=
    RS97PlaneSet.isEmpty_of_dim_lt_two (K := K) hd
  rw [rs97PlaneSetImpermissibleAcceptProb_eq_zero_of_isEmpty]
  have hscale_nonneg : 0 ≤ rs97ErrorScalePlus (F := K) d r c :=
    rs97ErrorScalePlus_nonneg (F := K) d r c
  nlinarith

/--
Theorem 10 in dimension two, with loss `rs97ErrorScalePlus 2 r 2`.

All planes in `F²` are the same point set, so one local extension label serves every plane. The
same-label mass of this constant labelling is at least the acceptance mass, so any nonnegative
loss may be subtracted.
-/
theorem rs97_theorem10_dim2_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (gamma - rs97ErrorScalePlus (F := K) 2 r 2) := by
  classical
  let P0 : RS97PlaneSet K 2 := RS97PlaneSet.coordinatePlane2 K
  rcases RS97PlaneSet.exists_restrictsTo hTdeg P0 with ⟨g0, hg0⟩
  let A : RS97PlaneSet K 2 → RS97Encoding K 2 r := fun _ => g0
  have hsub : Subsingleton (RS97PlaneSet K 2) :=
    RS97PlaneSet.subsingleton_dim2 (K := K)
  have hA : ∀ P : RS97PlaneSet K 2, P.restrictsTo T (A P) := by
    intro P
    have hP : P = P0 := @Subsingleton.elim _ hsub P P0
    rw [hP]
    exact hg0
  have haccept_le_same :
      rs97PlaneSetPairAcceptProb T ≤ rs97PlaneSetExtensionSameLabelProb A := by
    unfold rs97PlaneSetPairAcceptProb rs97PlaneSetExtensionSameLabelProb
    refine conditionalEventProb_mono_on ?_
    intro pq _hspace _haccept
    rfl
  have hsame : gamma ≤ rs97PlaneSetExtensionSameLabelProb A :=
    hpw.trans haccept_le_same
  have hloss_nonneg : 0 ≤ rs97ErrorScalePlus (F := K) 2 r 2 :=
    rs97ErrorScalePlus_nonneg (F := K) 2 r 2
  exact ⟨A, hA, by nlinarith⟩

/--
Theorem 10 in dimension two, in the existential form of `rs97_theorem10`: there are `C > 0` and
`c ≥ 2` (here `C = 1`, `c = 2`) such that acceptance probability `≥ gamma` gives global
consistency at level `gamma - C * rs97ErrorScalePlus 2 r c`.
-/
theorem rs97_theorem10_dim2_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (r : ℕ) (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) {gamma : ℝ},
        RS97PlaneSetTableDegreeLE T r →
        gamma ≤ rs97PlaneSetPairAcceptProb T →
        rs97PlaneSetGloballyConsistentAtLeast (r := r) T
          (gamma - C * rs97ErrorScalePlus (F := K) 2 r c) := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ r T gamma hTdeg hpw
  simpa using rs97_theorem10_dim2_errorScalePlus_explicit r T hTdeg hpw

/--
Theorem 10 in dimension three, with loss `(8/3) * rs97ErrorScalePlus 3 r 2`.

This is a restatement of the `d = 3` theorem: with `c = 2` and `C = 8 / 3`,
`C * (3 * (alpha+)^(1/2)) = 8 * sqrt(alpha+)`, the loss proved by
`rs97_theorem10_dim3_strong_explicit`.
-/
theorem rs97_theorem10_dim3_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (T : RS97PlaneSet K 3 → MvPolynomial (Fin 2) K) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (gamma - (8 / 3 : ℝ) * rs97ErrorScalePlus (F := K) 3 r 2) := by
  have hstrong := rs97_theorem10_dim3_strong_explicit (F := K) T r hTdeg hpw
  have hsqrt :
      Real.sqrt (alphaPlus (F := K) r) =
        Real.rpow (alphaPlus (F := K) r) (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_eq_pow]
  have heta :
      gamma - (8 / 3 : ℝ) * rs97ErrorScalePlus (F := K) 3 r 2 =
        gamma - 8 * Real.sqrt (alphaPlus (F := K) r) := by
    rw [rs97ErrorScalePlus, hsqrt]
    ring
  rw [heta]
  exact hstrong

/--
Theorem 10 in dimension three, in the existential form of `rs97_theorem10` (with `C = 8/3`,
`c = 2`).
-/
theorem rs97_theorem10_dim3_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (r : ℕ) (T : RS97PlaneSet K 3 → MvPolynomial (Fin 2) K) {gamma : ℝ},
        RS97PlaneSetTableDegreeLE T r →
        gamma ≤ rs97PlaneSetPairAcceptProb T →
        rs97PlaneSetGloballyConsistentAtLeast (r := r) T
          (gamma - C * rs97ErrorScalePlus (F := K) 3 r c) := by
  refine ⟨8 / 3, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ r T gamma hTdeg hpw
  exact rs97_theorem10_dim3_errorScalePlus_explicit r T hTdeg hpw

/--
Theorem 10 for `d = 2` and `d = 3`, with the common loss `3 * rs97ErrorScalePlus d r 2`.

This combines the single-plane argument for `d = 2` and the graph proof for `d = 3`. The constant
`C = 3` is slightly weaker than the two base constants `1` and `8/3`, so that an induction on the
dimension can start from a uniform base case.
-/
theorem rs97_theorem10_dim2_or_dim3_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : d = 2 ∨ d = 3)
    (r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (gamma - 3 * rs97ErrorScalePlus (F := K) d r 2) := by
  rcases hd with rfl | rfl
  · have hbase := rs97_theorem10_dim2_errorScalePlus_explicit r T hTdeg hpw
    refine rs97PlaneSetGloballyConsistentAtLeast_mono ?_ hbase
    have hscale_nonneg : 0 ≤ rs97ErrorScalePlus (F := K) 2 r 2 :=
      rs97ErrorScalePlus_nonneg (F := K) 2 r 2
    nlinarith
  · have hbase := rs97_theorem10_dim3_errorScalePlus_explicit r T hTdeg hpw
    refine rs97PlaneSetGloballyConsistentAtLeast_mono ?_ hbase
    have hscale_nonneg : 0 ≤ rs97ErrorScalePlus (F := K) 3 r 2 :=
      rs97ErrorScalePlus_nonneg (F := K) 3 r 2
    nlinarith

/--
Theorem 10 for `d = 2` and `d = 3`, in the existential form of `rs97_theorem10` (with `C = 3`,
`c = 2`).
-/
theorem rs97_theorem10_dim2_or_dim3_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (d r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {gamma : ℝ},
        d = 2 ∨ d = 3 →
        RS97PlaneSetTableDegreeLE T r →
        gamma ≤ rs97PlaneSetPairAcceptProb T →
        rs97PlaneSetGloballyConsistentAtLeast (r := r) T
          (gamma - C * rs97ErrorScalePlus (F := K) d r c) := by
  refine ⟨3, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ d r T gamma hd hTdeg hpw
  exact rs97_theorem10_dim2_or_dim3_errorScalePlus_explicit hd r T hTdeg hpw

/--
Theorem 9 in dimension three, with bound `10 * (rs97ErrorScalePlus 3 r 2 + delta)`.

This is the limited-pluralism theorem of the `d = 3` proof
(`rs97_theorem9_dim3_strong_explicit`), with `rs97ErrorScalePlus 3 r 2` unfolded to the paper's
`3 * (alpha+)^(1/2)`.
-/
theorem rs97_theorem9_dim3_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (T : RS97PlaneSet K 3 → MvPolynomial (Fin 2) K) {delta : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (hdelta : 0 ≤ delta) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
      10 * (rs97ErrorScalePlus (F := K) 3 r 2 + delta) := by
  change rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
    10 * (3 * Real.rpow (alphaPlus (F := K) r) (1 / (2 : ℝ)) + delta)
  exact rs97_theorem9_dim3_strong_explicit (F := K) T r hTdeg hdelta

/--
Theorem 9 in dimension three, in the existential form of `rs97_theorem9` (with `C = 10`, `c = 2`).
-/
theorem rs97_theorem9_dim3_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (r : ℕ) (T : RS97PlaneSet K 3 → MvPolynomial (Fin 2) K) {delta : ℝ},
        RS97PlaneSetTableDegreeLE T r →
        0 ≤ delta →
        rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
          C * (rs97ErrorScalePlus (F := K) 3 r c + delta) := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ r T delta hTdeg hdelta
  exact rs97_theorem9_dim3_errorScalePlus_explicit r T hTdeg hdelta

/--
Theorem 9 in dimension two, with bound `10 * (rs97ErrorScalePlus 2 r 2 + delta)`.

The line-intersection sampler has empty support in ambient dimension two, so the impermissible
accepting-pair mass is zero.
-/
theorem rs97_theorem9_dim2_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) {delta : ℝ}
    (_hTdeg : RS97PlaneSetTableDegreeLE T r) (hdelta : 0 ≤ delta) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
      10 * (rs97ErrorScalePlus (F := K) 2 r 2 + delta) := by
  rw [rs97PlaneSetImpermissibleAcceptProb_dim2_eq_zero]
  have hscale_nonneg : 0 ≤ rs97ErrorScalePlus (F := K) 2 r 2 :=
    rs97ErrorScalePlus_nonneg (F := K) 2 r 2
  nlinarith

/--
Theorem 9 in dimension two, in the existential form of `rs97_theorem9` (with `C = 10`, `c = 2`).
-/
theorem rs97_theorem9_dim2_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (r : ℕ) (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) {delta : ℝ},
        RS97PlaneSetTableDegreeLE T r →
        0 ≤ delta →
        rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
          C * (rs97ErrorScalePlus (F := K) 2 r c + delta) := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ r T delta hTdeg hdelta
  exact rs97_theorem9_dim2_errorScalePlus_explicit r T hTdeg hdelta

/--
Theorem 9 for `d = 2` and `d = 3`, with the common bound `10 * (rs97ErrorScalePlus d r 2 + delta)`.

The case `d = 2` holds because the sampler is empty; the case `d = 3` is the limited-pluralism
proof of §5.
-/
theorem rs97_theorem9_dim2_or_dim3_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : d = 2 ∨ d = 3)
    (r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {delta : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (hdelta : 0 ≤ delta) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
      10 * (rs97ErrorScalePlus (F := K) d r 2 + delta) := by
  rcases hd with rfl | rfl
  · exact rs97_theorem9_dim2_errorScalePlus_explicit r T hTdeg hdelta
  · exact rs97_theorem9_dim3_errorScalePlus_explicit r T hTdeg hdelta

/--
Theorem 9 for `d = 2` and `d = 3`, in the existential form of `rs97_theorem9` (with `C = 10`,
`c = 2`).
-/
theorem rs97_theorem9_dim2_or_dim3_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (d r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {delta : ℝ},
        d = 2 ∨ d = 3 →
        RS97PlaneSetTableDegreeLE T r →
        0 ≤ delta →
        rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
          C * (rs97ErrorScalePlus (F := K) d r c + delta) := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ d r T delta hd hTdeg hdelta
  exact rs97_theorem9_dim2_or_dim3_errorScalePlus_explicit hd r T hTdeg hdelta

/--
Theorem 8 in dimension three: if `20 * rs97ErrorScalePlus 3 r 2 < gamma` and the plane-pair
acceptance probability exceeds `gamma`, some degree-`≤ r` encoding has support fraction at least
`gamma / 20`.

This is the plane-vs-plane decoding consequence of the dimension-three limited-pluralism theorem.
-/
theorem rs97_theorem8_dim3_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (T : RS97PlaneSet K 3 → MvPolynomial (Fin 2) K) (gamma : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hthreshold : 20 * rs97ErrorScalePlus (F := K) 3 r 2 < gamma)
    (haccept : gamma < rs97PlaneSetPairAcceptProb T) :
    ∃ g : RS97Encoding K 3 r,
      gamma / 20 ≤ rs97PlaneSetEncodingSupportFraction T g := by
  have hthreshold' :
      20 * 3 * Real.rpow (alphaPlus (F := K) r) (1 / (2 : ℝ)) < gamma := by
    simpa [rs97ErrorScalePlus, mul_assoc] using hthreshold
  exact rs97_theorem8_dim3_strong_explicit (F := K) T r gamma hTdeg hthreshold' haccept

/--
Theorem 8 in dimension three, in the existential form of `rs97_theorem8` (with `C = 20`,
`c = 2`).
-/
theorem rs97_theorem8_dim3_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (r : ℕ) (T : RS97PlaneSet K 3 → MvPolynomial (Fin 2) K) (gamma : ℝ),
        RS97PlaneSetTableDegreeLE T r →
        C * rs97ErrorScalePlus (F := K) 3 r c < gamma →
        gamma < rs97PlaneSetPairAcceptProb T →
        ∃ g : RS97Encoding K 3 r,
          gamma / C ≤ rs97PlaneSetEncodingSupportFraction T g := by
  refine ⟨20, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ r T gamma hTdeg hthreshold haccept
  exact rs97_theorem8_dim3_errorScalePlus_explicit r T gamma hTdeg hthreshold haccept

/--
Theorem 8 in dimension two, in the same form as `rs97_theorem8_dim3_errorScalePlus_explicit`.

The hypotheses are contradictory: in ambient dimension two the line-intersection sampler has
empty support, so the acceptance probability is `0` and cannot exceed a positive threshold.
-/
theorem rs97_theorem8_dim2_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) (gamma : ℝ)
    (_hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hthreshold : 20 * rs97ErrorScalePlus (F := K) 2 r 2 < gamma)
    (haccept : gamma < rs97PlaneSetPairAcceptProb T) :
    ∃ g : RS97Encoding K 2 r,
      gamma / 20 ≤ rs97PlaneSetEncodingSupportFraction T g := by
  rw [rs97PlaneSetPairAcceptProb_dim2_eq_zero] at haccept
  have hscale_nonneg : 0 ≤ rs97ErrorScalePlus (F := K) 2 r 2 :=
    rs97ErrorScalePlus_nonneg (F := K) 2 r 2
  exfalso
  nlinarith

/--
Theorem 8 in dimension two, in the existential form of `rs97_theorem8` (with `C = 20`, `c = 2`).
-/
theorem rs97_theorem8_dim2_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (r : ℕ) (T : RS97PlaneSet K 2 → MvPolynomial (Fin 2) K) (gamma : ℝ),
        RS97PlaneSetTableDegreeLE T r →
        C * rs97ErrorScalePlus (F := K) 2 r c < gamma →
        gamma < rs97PlaneSetPairAcceptProb T →
        ∃ g : RS97Encoding K 2 r,
          gamma / C ≤ rs97PlaneSetEncodingSupportFraction T g := by
  refine ⟨20, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ r T gamma hTdeg hthreshold haccept
  exact rs97_theorem8_dim2_errorScalePlus_explicit r T gamma hTdeg hthreshold haccept

/--
Theorem 8 for `d = 2` and `d = 3`, with the common threshold `20 * rs97ErrorScalePlus d r 2` and
support fraction `gamma / 20`.
-/
theorem rs97_theorem8_dim2_or_dim3_errorScalePlus_explicit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : d = 2 ∨ d = 3)
    (r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) (gamma : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hthreshold : 20 * rs97ErrorScalePlus (F := K) d r 2 < gamma)
    (haccept : gamma < rs97PlaneSetPairAcceptProb T) :
    ∃ g : RS97Encoding K d r,
      gamma / 20 ≤ rs97PlaneSetEncodingSupportFraction T g := by
  rcases hd with rfl | rfl
  · exact rs97_theorem8_dim2_errorScalePlus_explicit r T gamma hTdeg hthreshold haccept
  · exact rs97_theorem8_dim3_errorScalePlus_explicit r T gamma hTdeg hthreshold haccept

/--
Theorem 8 for `d = 2` and `d = 3`, in the existential form of `rs97_theorem8` (with `C = 20`,
`c = 2`).
-/
theorem rs97_theorem8_dim2_or_dim3_errorScalePlus :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
        (d r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) (gamma : ℝ),
        d = 2 ∨ d = 3 →
        RS97PlaneSetTableDegreeLE T r →
        C * rs97ErrorScalePlus (F := K) d r c < gamma →
        gamma < rs97PlaneSetPairAcceptProb T →
        ∃ g : RS97Encoding K d r,
          gamma / C ≤ rs97PlaneSetEncodingSupportFraction T g := by
  refine ⟨20, 2, by norm_num, by norm_num, ?_⟩
  intro K _ _ _ d r T gamma hd hTdeg hthreshold haccept
  exact rs97_theorem8_dim2_or_dim3_errorScalePlus_explicit hd r T gamma hTdeg
    hthreshold haccept

/--
In the regime `1 < alphaPlus`, the Theorem 10 conclusion with loss
`32 * rs97ErrorScalePlus d r 4` holds for every `d ≥ 2`, because the requested consistency level
is nonpositive.
-/
theorem rs97_theorem10_trivialRegime_errorScalePlus_four
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : 2 ≤ d)
    (r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {gamma : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r)
    (hpw : gamma ≤ rs97PlaneSetPairAcceptProb T)
    (halpha : 1 < alphaPlus (F := K) r) :
    rs97PlaneSetGloballyConsistentAtLeast (r := r) T
      (gamma - 32 * rs97ErrorScalePlus (F := K) d r 4) := by
  have hgamma_le_one : gamma ≤ 1 := by
    refine hpw.trans ?_
    unfold rs97PlaneSetPairAcceptProb
    exact conditionalEventProb_le_one _ _
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hscale : (d : ℝ) ≤ rs97ErrorScalePlus (F := K) d r 4 :=
    cast_dim_le_rs97ErrorScalePlus_four_of_one_le_alphaPlus (F := K) d r halpha.le
  have hzero : rs97PlaneSetGloballyConsistentAtLeast (r := r) T 0 :=
    rs97PlaneSetGloballyConsistentAtLeast_zero_of_degreeLE hTdeg
  refine rs97PlaneSetGloballyConsistentAtLeast_mono ?_ hzero
  nlinarith

/--
In the regime `1 < alphaPlus`, the Theorem 9 bound `64 * (rs97ErrorScalePlus d r 4 + delta)` holds
for every `d ≥ 1`, because the right-hand side exceeds `1`.
-/
theorem rs97_theorem9_trivialRegime_errorScalePlus_four
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : 1 ≤ d)
    (r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {delta : ℝ}
    (hdelta : 0 ≤ delta)
    (halpha : 1 < alphaPlus (F := K) r) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤
      64 * (rs97ErrorScalePlus (F := K) d r 4 + delta) := by
  have hle_one : rs97PlaneSetImpermissibleAcceptProb (r := r) T delta ≤ 1 := by
    unfold rs97PlaneSetImpermissibleAcceptProb
    exact conditionalEventProb_le_one _ _
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hscale : (d : ℝ) ≤ rs97ErrorScalePlus (F := K) d r 4 :=
    cast_dim_le_rs97ErrorScalePlus_four_of_one_le_alphaPlus (F := K) d r halpha.le
  nlinarith

end

end
end PCP.RazSafra
