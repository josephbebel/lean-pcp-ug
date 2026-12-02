import PCP.RazSafra.Consolidation.Basic
import PCP.RazSafra.PlaneSetPlanePoint
import PCP.RazSafra.Consolidation.StackGluing

/-!
# Code assignment: certified codewords, part gluing and the flag agreement graph

Hyperplane-level results for extending Theorem 10 of Raz–Safra (RS97, "A Sub-Constant
Error-Probability Low-Degree Test") from dimension `d - 1` to dimension `d`: given a degree-`≤ r`
label (`RS97Encoding F (d - 1) r`) for each plane contained in each hyperplane flat of `F^d`, the
labels are consolidated into ambient degree-`≤ r` codewords.

## Main results

* `HyperplaneFlag`, `shadowsAt`, `flagSupport`: flags (a hyperplane with a plane in it), an
  ambient codeword shadowing a flag's label, and the fraction of flags a codeword shadows.
* `card_restrictAgreementFlats_le`, `eventProb_shadowsAt_and_le`: distinct codewords have equal
  restrictions on at most `r` hyperplanes, so they shadow a common flag with probability at most
  `r / N_H`.
* `card_certifiedCodewords_le`: at most `2/δ` codewords have flag support `≥ δ` when
  `r / N_H ≤ δ²/16`.
* `totalDegree_le_of_wall_agreements`: degree reduction from agreement on more than `2r`
  hyperplanes of distinct directions.
* `exists_partGluing`: a pairwise-agreeing family of hyperplane labels containing `r + 1`
  parallel hyperplanes and `2r + 1` hyperplanes of distinct directions through a common
  transversal vector is explained by one ambient codeword.
* `stitchClaim3_sameFlat_card_le'` and the hyperplane counts: bounds on the hyperplanes on which
  two labels can be stitched, the analogue of Claim 3.
* `card_sameLabel_smallClass_pairs_le` and its probabilistic forms: pairs of planes with equal
  labels from a small label class are rare.
* `flagAgree_almostTransitive`: the flag agreement graph is almost transitive, with the explicit
  bound `flagBetaBound`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Grassmann.Affine

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-! ### Generic finite-probability helpers -/

/-- The event probability of an always-true event on a nonempty space is 1. -/
lemma eventProb_of_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {E : Ω → Prop} (h : ∀ ω, E ω) : Probability.eventProb E = 1 := by
  classical
  have hset : E = fun ω : Ω => ω ∈ (Finset.univ : Finset Ω) := by
    funext ω
    simp [h ω]
  rw [hset, Probability.eventProb_mem_finset, Finset.card_univ, div_self]
  exact_mod_cast Fintype.card_ne_zero

/--
Two multivariate polynomials of total degree below the field size that agree
as functions are equal.
-/
theorem mvPolynomial_eq_of_eval_eq {m : ℕ}
    {G G' : MvPolynomial (Fin m) F}
    (hG : G.totalDegree < Fintype.card F)
    (hG' : G'.totalDegree < Fintype.card F)
    (h : ∀ x : Fin m → F, MvPolynomial.eval x G = MvPolynomial.eval x G') :
    G = G' := by
  by_contra hne
  have hD : G - G' ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (G - G').totalDegree < Fintype.card F := by
    have h1 : (G - G').totalDegree ≤ max G.totalDegree G'.totalDegree := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      rw [MvPolynomial.totalDegree_neg]
    exact lt_of_le_of_lt h1 (max_lt hG hG')
  have hall : ∀ x : Fin m → F, MvPolynomial.eval x (G - G') = 0 := by
    intro x
    rw [map_sub, h x, sub_self]
  have h1 : Probability.eventProb
      (fun x : Fin m → F => MvPolynomial.eval x (G - G') = 0) = 1 :=
    eventProb_of_forall hall
  have hsz := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card
    (G - G') hD
  rw [h1] at hsz
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hq_pos, one_mul] at hsz
  exact absurd (lt_of_le_of_lt hsz (by exact_mod_cast hdeg)) (lt_irrefl _)

/-- Arithmetic core of the pointwise pair count: `k ≤ 1 + k·(k − 1)`. -/
lemma le_one_add_mul_sub_one (k : ℕ) :
    (k : ℝ) ≤ 1 + (k : ℝ) * ((k : ℝ) - 1) := by
  nlinarith [sq_nonneg ((k : ℝ) - 1)]

/--
**Pair-counting upper bound for a family of events.**  The sum of event
probabilities over a finite index set is at most `1` plus the sum of the
pairwise-intersection probabilities over distinct ordered index pairs:
pointwise, if `k` of the events hold then `k ≤ 1 + k·(k-1)`.
-/
theorem sum_eventProb_le_one_add_sum_pairs {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (E : ι → Ω → Prop) :
    ∑ i ∈ S, Probability.eventProb (E i) ≤
      1 + ∑ i ∈ S, ∑ j ∈ S.erase i,
        Probability.eventProb (fun ω => E i ω ∧ E j ω) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- pointwise count via the holding set
  have hpoint : ∀ ω : Ω,
      (∑ i ∈ S, if E i ω then (1 : ℝ) else 0) ≤
        1 + ∑ i ∈ S, ∑ j ∈ S.erase i,
          (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
    intro ω
    set T : Finset ι := S.filter (fun i => E i ω) with hT
    have hLHS : (∑ i ∈ S, if E i ω then (1 : ℝ) else 0) = (T.card : ℝ) := by
      rw [hT, Finset.card_filter]
      push_cast
      rfl
    have hpairs : (T.card : ℝ) * ((T.card : ℝ) - 1) ≤
        ∑ i ∈ S, ∑ j ∈ S.erase i,
          (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
      have hinner : ∀ i ∈ T,
          ((T.card : ℝ) - 1) ≤
            ∑ j ∈ S.erase i, (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
        intro i hi
        have hiE : E i ω := (Finset.mem_filter.mp hi).2
        have hsub : T.erase i ⊆ S.erase i :=
          Finset.erase_subset_erase _ (Finset.filter_subset _ _)
        have hone : ∀ j ∈ T.erase i,
            (1 : ℝ) ≤ (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
          intro j hj
          have hjE : E j ω := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
          simp [hiE, hjE]
        have hcard : ((T.erase i).card : ℝ) = (T.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hi]
          have : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
          push_cast [Nat.cast_sub this]
          ring
        calc ((T.card : ℝ) - 1) = ∑ _j ∈ T.erase i, (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
          _ ≤ ∑ j ∈ T.erase i, (if E i ω ∧ E j ω then (1 : ℝ) else 0) :=
              Finset.sum_le_sum hone
          _ ≤ ∑ j ∈ S.erase i, (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
              intro j _ _
              positivity
      have houter : ∀ i ∈ S \ T, (0 : ℝ) ≤
          ∑ j ∈ S.erase i, (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
        intro i _
        positivity
      calc (T.card : ℝ) * ((T.card : ℝ) - 1)
          = ∑ _i ∈ T, ((T.card : ℝ) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ T, ∑ j ∈ S.erase i,
              (if E i ω ∧ E j ω then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hinner
        _ ≤ ∑ i ∈ S, ∑ j ∈ S.erase i,
              (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) ?_
            intro i _ _
            positivity
    calc (∑ i ∈ S, if E i ω then (1 : ℝ) else 0) = (T.card : ℝ) := hLHS
      _ ≤ 1 + (T.card : ℝ) * ((T.card : ℝ) - 1) := le_one_add_mul_sub_one _
      _ ≤ 1 + ∑ i ∈ S, ∑ j ∈ S.erase i,
            (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
          linarith [hpairs]
  -- assemble through the normalized indicator sums
  unfold Probability.eventProb Probability.avg
  beta_reduce
  rw [← Finset.sum_div]
  have hswap : (∑ i ∈ S, ∑ ω : Ω, if E i ω then (1 : ℝ) else 0) =
      ∑ ω : Ω, ∑ i ∈ S, if E i ω then (1 : ℝ) else 0 :=
    Finset.sum_comm
  have hkey : (∑ ω : Ω, ∑ i ∈ S, if E i ω then (1 : ℝ) else 0) ≤
      (Fintype.card Ω : ℝ) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ ω : Ω,
          (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
    calc (∑ ω : Ω, ∑ i ∈ S, if E i ω then (1 : ℝ) else 0)
        ≤ ∑ ω : Ω, (1 + ∑ i ∈ S, ∑ j ∈ S.erase i,
            (if E i ω ∧ E j ω then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun ω _ => hpoint ω)
      _ = (Fintype.card Ω : ℝ) + ∑ ω : Ω, ∑ i ∈ S, ∑ j ∈ S.erase i,
            (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
      _ = (Fintype.card Ω : ℝ) + ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ ω : Ω,
            (if E i ω ∧ E j ω then (1 : ℝ) else 0) := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have hstep : (∑ i ∈ S, ∑ ω : Ω, if E i ω then (1 : ℝ) else 0) /
        (Fintype.card Ω : ℝ) ≤
      1 + ∑ i ∈ S, ∑ j ∈ S.erase i,
        (∑ ω : Ω, if E i ω ∧ E j ω then (1 : ℝ) else 0) /
          (Fintype.card Ω : ℝ) := by
    calc (∑ i ∈ S, ∑ ω : Ω, if E i ω then (1 : ℝ) else 0) /
          (Fintype.card Ω : ℝ)
        ≤ ((Fintype.card Ω : ℝ) +
            ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ ω : Ω,
              (if E i ω ∧ E j ω then (1 : ℝ) else 0)) /
            (Fintype.card Ω : ℝ) := by
          rw [hswap]
          exact div_le_div_of_nonneg_right hkey hN_pos.le
      _ = 1 + ∑ i ∈ S, ∑ j ∈ S.erase i,
            (∑ ω : Ω, if E i ω ∧ E j ω then (1 : ℝ) else 0) /
              (Fintype.card Ω : ℝ) := by
          rw [add_div, div_self (ne_of_gt hN_pos)]
          congr 1
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_div _ _ _)
  -- the pair-event `Decidable` instances differ; `convert` closes them
  convert hstep using 7

/--
The probability that the first component of a constant-fiber sigma type lies
in a finite set is the relative size of that set.
-/
lemma eventProb_sigma_fst_mem {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] {c : ℕ}
    (hc : ∀ a, Fintype.card (β a) = c) (hc0 : 0 < c) (S : Finset α) :
    Probability.eventProb (fun s : Σ a, β a => s.1 ∈ S) =
      (S.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have hset : (fun s : Σ a, β a => s.1 ∈ S) =
      fun s : Σ a, β a => s ∈ S.sigma (fun a => (Finset.univ : Finset (β a))) := by
    funext s
    simp [Finset.mem_sigma]
  rw [hset, Probability.eventProb_mem_finset]
  have hcard₁ :
      (S.sigma (fun a => (Finset.univ : Finset (β a)))).card = S.card * c := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (fun a _ => by
      rw [Finset.card_univ, hc a])]
    rw [Finset.sum_const, smul_eq_mul]
  have hcard₂ : Fintype.card (Σ a, β a) = Fintype.card α * c := by
    rw [Fintype.card_sigma]
    rw [Finset.sum_congr rfl (fun a _ => hc a)]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hcard₁, hcard₂]
  have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  push_cast
  rw [mul_div_mul_right _ _ hc_ne]

/-! ### Vote conflicts live on agreement varieties

Two codewords that both explain the same table entry of a plane agree on
every point of that plane, so the plane lies inside their agreement variety
`Z(G - G')` — and a uniform plane lies inside a fixed nonzero low-degree
variety with probability at most `deg / q`.
-/

/--
Two codewords explaining the same table entry agree at every point of the
plane: the difference vanishes along the plane's chart.
-/
theorem eval_sub_eq_zero_of_restrictsTo_both {d r : ℕ}
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {P : RS97PlaneSet F d} {G G' : RS97Encoding F d r}
    (h : P.restrictsTo T G) (h' : P.restrictsTo T G') (st : Fin 2 → F) :
    MvPolynomial.eval ((P.chart : AffPlane F d).pointAt st)
      ((G : MvPolynomial (Fin d) F) - (G' : MvPolynomial (Fin d) F)) = 0 := by
  rw [map_sub, h st, h' st, sub_self]

/--
**Planes rarely lie inside a fixed low-degree variety.** A uniform plane is contained in the zero
set of a fixed nonzero polynomial with probability at most `totalDegree / q`, by the uniform point
marginal of the plane-point sampler and the Schwartz–Zippel lemma.
-/
theorem eventProb_plane_subset_zeroSet_le {d : ℕ} [Nonempty (RS97PlaneSet F d)]
    {D : MvPolynomial (Fin d) F} (hD : D ≠ 0) :
    Probability.eventProb (fun P : RS97PlaneSet F d =>
      ∀ st : Fin 2 → F,
        MvPolynomial.eval ((P.chart : AffPlane F d).pointAt st) D = 0) ≤
      (D.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
  have h1 : Probability.eventProb (fun P : RS97PlaneSet F d =>
      ∀ st : Fin 2 → F,
        MvPolynomial.eval ((P.chart : AffPlane F d).pointAt st) D = 0) =
      Probability.eventProb (fun s : RS97PlaneSet F d × (Fin 2 → F) =>
        ∀ st : Fin 2 → F,
          MvPolynomial.eval ((s.1.chart : AffPlane F d).pointAt st) D = 0) :=
    (eventProb_prod_fst _).symm
  have h2 : Probability.eventProb (fun s : RS97PlaneSet F d × (Fin 2 → F) =>
      ∀ st : Fin 2 → F,
        MvPolynomial.eval ((s.1.chart : AffPlane F d).pointAt st) D = 0) ≤
      Probability.eventProb (fun s : RS97PlaneSet F d × (Fin 2 → F) =>
        MvPolynomial.eval ((s.1.chart : AffPlane F d).pointAt s.2) D = 0) :=
    Probability.eventProb_mono (fun s hs => hs s.2)
  have h3 : Probability.eventProb (fun s : RS97PlaneSet F d × (Fin 2 → F) =>
      MvPolynomial.eval ((s.1.chart : AffPlane F d).pointAt s.2) D = 0) =
      Probability.eventProb (fun x : Fin d → F => MvPolynomial.eval x D = 0) :=
    RS97PlaneSet.planePointSample_pointAt_eventProb_eq
      (Q := fun x : Fin d → F => MvPolynomial.eval x D = 0)
  have h4 := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card D hD
  rw [h1]
  exact h2.trans (h3.trans_le h4)

/-! ### Affine pullbacks

Pulling a polynomial back along an affine map `x ↦ b + L x`, which connects the normalized
coordinates of `PCP.RazSafra.Consolidation.StackGluing` with the ambient geometry.
-/

/-- Coordinate polynomials of the affine map `x ↦ b + L x`. -/
noncomputable def affineMapCoordPoly {n k : ℕ} (b : Fin k → F)
    (L : (Fin n → F) →ₗ[F] (Fin k → F)) (j : Fin k) :
    MvPolynomial (Fin n) F :=
  MvPolynomial.C (b j) + affineLinearFormPoly ((LinearMap.proj j).comp L) 0

omit [Fintype F] [DecidableEq F] in
lemma eval_affineMapCoordPoly {n k : ℕ} (b : Fin k → F)
    (L : (Fin n → F) →ₗ[F] (Fin k → F)) (j : Fin k) (x : Fin n → F) :
    MvPolynomial.eval x (affineMapCoordPoly b L j) = b j + L x j := by
  rw [affineMapCoordPoly, map_add, MvPolynomial.eval_C,
    affineLinearFormPoly_eval, sub_zero]
  rfl

omit [Fintype F] [DecidableEq F] in
lemma affineMapCoordPoly_totalDegree_le_one {n k : ℕ} (b : Fin k → F)
    (L : (Fin n → F) →ₗ[F] (Fin k → F)) (j : Fin k) :
    (affineMapCoordPoly b L j).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  · exact affineLinearFormPoly_totalDegree_le_one _ _

/-- The pullback of a polynomial along the affine map `x ↦ b + L x`. -/
noncomputable def affinePullback {n k : ℕ} (b : Fin k → F)
    (L : (Fin n → F) →ₗ[F] (Fin k → F)) (P : MvPolynomial (Fin k) F) :
    MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (affineMapCoordPoly b L) P

omit [Fintype F] [DecidableEq F] in
theorem eval_affinePullback {n k : ℕ} (b : Fin k → F)
    (L : (Fin n → F) →ₗ[F] (Fin k → F)) (P : MvPolynomial (Fin k) F)
    (x : Fin n → F) :
    MvPolynomial.eval x (affinePullback b L P) =
      MvPolynomial.eval (b + L x) P := by
  unfold affinePullback
  rw [show MvPolynomial.eval x (MvPolynomial.aeval (affineMapCoordPoly b L) P) =
      MvPolynomial.eval
        (fun j => MvPolynomial.eval x (affineMapCoordPoly b L j)) P from by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
    congr 1
    ext j
    simp]
  apply congrArg (fun pt : Fin k → F => MvPolynomial.eval pt P)
  funext j
  rw [eval_affineMapCoordPoly]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem affinePullback_totalDegree_le {n k : ℕ} (b : Fin k → F)
    (L : (Fin n → F) →ₗ[F] (Fin k → F)) (P : MvPolynomial (Fin k) F) :
    (affinePullback b L P).totalDegree ≤ P.totalDegree := by
  unfold affinePullback
  refine mvPolynomial_totalDegree_aeval_le_of_totalDegree_le_one P
    (affineMapCoordPoly b L) ?_
  intro j
  exact affineMapCoordPoly_totalDegree_le_one b L j

/-! ### Generic conditional-probability and average helpers -/

/--
Conditional probability bound from instance-free cardinality data: if every
finite set of event witnesses has at most `n` elements and every finite set
enumerating the conditioning space has exactly `m` elements, the conditional
probability is at most `n / m`.  The instance-free hypotheses sidestep
`Decidable`-instance mismatches with `conditionalEventProb`'s classical filters.
-/
lemma conditionalEventProb_le_card_div_card {Ω : Type*} [Fintype Ω]
    (space event : Ω → Prop) (n m : ℕ)
    (hnum : ∀ s : Finset Ω, (∀ x ∈ s, event x) → s.card ≤ n)
    (hden : ∀ s : Finset Ω, (∀ x, x ∈ s ↔ space x) → s.card = m) :
    conditionalEventProb space event ≤ (n : ℝ) / (m : ℝ) := by
  classical
  unfold conditionalEventProb
  have h1 : (Finset.univ.filter (fun x : Ω => space x ∧ event x)).card ≤ n :=
    hnum _ (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have h2 : (Finset.univ.filter space).card = m :=
    hden _ (fun x => by simp)
  rw [h2]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg m)

/-- A finite uniform average of a pointwise-bounded family is bounded by the
same constant. -/
lemma avg_le_const {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c) : Probability.avg f ≤ c := by
  classical
  unfold Probability.avg
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc ∑ x, f x ≤ ∑ _x : α, c := Finset.sum_le_sum fun x _ => h x
    _ = c * (Fintype.card α : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ, mul_comm]

namespace RS97KFlat

/-! ### The hyperplane flag space and shadowing -/

/-- A hyperplane flag: a hyperplane together with a plane contained in it.
The uniform measure on flags is the incidence marginal of the pair sampler. -/
abbrev HyperplaneFlag (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) : Type _ :=
  Σ H : RS97KFlat F d (d - 1), ContainedPlaneSet H

variable {r : ℕ}

/--
An ambient codeword shadows a flag (relative to the slice labelings `A`)
when its restriction to the flag's hyperplane equals the flag's slice label.
-/
def shadowsAt
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (G : RS97Encoding F d r) (u : HyperplaneFlag F d) : Prop :=
  restrictEncodingToFlat u.1 G = A u.1 u.2

/-- The flag support of an ambient codeword: the fraction of flags whose
slice label it shadows. -/
def flagSupport
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (G : RS97Encoding F d r) : ℝ :=
  Probability.eventProb (fun u : HyperplaneFlag F d => shadowsAt A G u)

/--
Distinct codewords have shadow-agreement on at most `r` hyperplanes: each
agreement hyperplane carries a full function agreement, and more than `r` of
those force polynomial equality (`eq_of_eval_eq_on_flats`).
-/
theorem card_restrictAgreementFlats_le [DecidableEq (RS97KFlat F d (d - 1))]
    (hd : 1 ≤ d) (hq : r < Fintype.card F)
    {G G' : RS97Encoding F d r} (hne : G ≠ G')
    [DecidablePred (fun H : RS97KFlat F d (d - 1) =>
      restrictEncodingToFlat H G = restrictEncodingToFlat H G')] :
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H => restrictEncodingToFlat H G = restrictEncodingToFlat H G')).card
      ≤ r := by
  by_contra hgt
  push Not at hgt
  apply hne
  apply Subtype.ext
  refine eq_of_eval_eq_on_flats hd G.property G'.property hq
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H => restrictEncodingToFlat H G = restrictEncodingToFlat H G'))
    hgt ?_
  intro V hV x hx
  have hVa : restrictEncodingToFlat V G = restrictEncodingToFlat V G' :=
    (Finset.mem_filter.mp hV).2
  have h1 := sliceValueAt_restrictEncodingToFlat V G (x := x) hx
  have h2 := sliceValueAt_restrictEncodingToFlat V G' (x := x) hx
  rw [← h1, ← h2, hVa]

/--
**Support overlap bound.**  Distinct codewords simultaneously shadow flags
only over their ≤ r agreement hyperplanes, a `r / N_H` fraction of flags.
-/
theorem eventProb_shadowsAt_and_le
    [Nonempty (RS97PlaneSet F (d - 1))]
    (hd : 1 ≤ d) (hq : r < Fintype.card F)
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    {G G' : RS97Encoding F d r} (hne : G ≠ G') :
    Probability.eventProb (fun u : HyperplaneFlag F d =>
        shadowsAt A G u ∧ shadowsAt A G' u) ≤
      (r : ℝ) / (Fintype.card (RS97KFlat F d (d - 1)) : ℝ) := by
  classical
  set S : Finset (RS97KFlat F d (d - 1)) :=
    (Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H => restrictEncodingToFlat H G = restrictEncodingToFlat H G') with hS
  have hmono : Probability.eventProb (fun u : HyperplaneFlag F d =>
      shadowsAt A G u ∧ shadowsAt A G' u) ≤
      Probability.eventProb (fun u : HyperplaneFlag F d => u.1 ∈ S) := by
    refine Probability.eventProb_mono ?_
    intro u hu
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu.1.trans hu.2.symm
  have hc : ∀ H : RS97KFlat F d (d - 1),
      Fintype.card (ContainedPlaneSet H) =
        Fintype.card (RS97PlaneSet F (d - 1)) := by
    intro H
    exact Fintype.card_congr (containedPlaneEquivLocal H)
  have hc0 : 0 < Fintype.card (RS97PlaneSet F (d - 1)) :=
    Fintype.card_pos
  rw [eventProb_sigma_fst_mem hc hc0 S] at hmono
  refine hmono.trans ?_
  have hcard : S.card ≤ r := card_restrictAgreementFlats_le hd hq hne
  have hN_nonneg : (0 : ℝ) ≤ (Fintype.card (RS97KFlat F d (d - 1)) : ℝ) :=
    Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hN_nonneg

/-! ### The certified codeword list -/

open scoped Classical in
/-- The certified codewords: ambient encodings whose flag support reaches
the threshold `δ`. -/
def certifiedCodewords
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (δ : ℝ) : Finset (RS97Encoding F d r) :=
  Finset.univ.filter (fun G => δ ≤ flagSupport A G)

open scoped Classical in
theorem mem_certifiedCodewords_iff
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (δ : ℝ) (G : RS97Encoding F d r) :
    G ∈ certifiedCodewords A δ ↔ δ ≤ flagSupport A G := by
  unfold certifiedCodewords
  simp

/-- Arithmetic core of the certified-list cardinality bound. -/
lemma certified_card_arith {x : ℝ} (h2 : 2 ≤ x) (h3 : x < 3)
    (hb : x ≤ 1 + x ^ 2 / 16) : False := by
  nlinarith

/--
**Certified codeword list is small.**  When the pairwise support overlap
`r / N_H` is at most `δ²/16`, at most `2/δ` codewords have support ≥ δ.
-/
theorem card_certifiedCodewords_le
    [Nonempty (RS97PlaneSet F (d - 1))]
    [Nonempty (RS97KFlat F d (d - 1))]
    (hd : 1 ≤ d) (hq : r < Fintype.card F)
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    {δ : ℝ} (hδpos : 0 < δ) (hδ1 : δ ≤ 1)
    (hover : (r : ℝ) / (Fintype.card (RS97KFlat F d (d - 1)) : ℝ) ≤ δ ^ 2 / 16) :
    ((certifiedCodewords A δ).card : ℝ) ≤ 2 / δ := by
  classical
  by_contra hgt
  push Not at hgt
  -- pick a sub-list of size exactly ⌈2/δ⌉
  set n : ℕ := ⌈(2 : ℝ) / δ⌉₊ with hn
  have hn_le : n ≤ (certifiedCodewords A δ).card := by
    rw [hn]
    exact Nat.ceil_le.mpr (le_of_lt hgt)
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Finset.exists_subset_card_eq hn_le
  have hnonemptyFlag : Nonempty (HyperplaneFlag F d) := by
    obtain ⟨H⟩ := (inferInstance : Nonempty (RS97KFlat F d (d - 1)))
    obtain ⟨Q⟩ := (inferInstance : Nonempty (RS97PlaneSet F (d - 1)))
    exact ⟨⟨H, (containedPlaneEquivLocal H).symm Q⟩⟩
  -- lower bound: every member has support ≥ δ
  have hlow : (n : ℝ) * δ ≤ ∑ G ∈ S, flagSupport A G := by
    have := Finset.sum_le_sum (f := fun _ : RS97Encoding F d r => δ)
      (g := fun G => flagSupport A G) (s := S)
      (fun G hG => (mem_certifiedCodewords_iff A δ G).mp (hS_sub hG))
    rw [Finset.sum_const, nsmul_eq_mul, hS_card] at this
    exact this
  -- upper bound: pair counting + support overlap
  have hup : ∑ G ∈ S, flagSupport A G ≤ 1 + (n : ℝ) * (n : ℝ) * (δ ^ 2 / 16) := by
    have hpairs := sum_eventProb_le_one_add_sum_pairs
      (Ω := HyperplaneFlag F d) S (fun G u => shadowsAt A G u)
    refine hpairs.trans ?_
    have hinner : ∀ G ∈ S, ∑ G' ∈ S.erase G,
        Probability.eventProb (fun u : HyperplaneFlag F d =>
          shadowsAt A G u ∧ shadowsAt A G' u) ≤ (n : ℝ) * (δ ^ 2 / 16) := by
      intro G hG
      have hbound : ∀ G' ∈ S.erase G,
          Probability.eventProb (fun u : HyperplaneFlag F d =>
            shadowsAt A G u ∧ shadowsAt A G' u) ≤ δ ^ 2 / 16 := by
        intro G' hG'
        have hne : G ≠ G' := (Finset.ne_of_mem_erase hG').symm
        exact (eventProb_shadowsAt_and_le hd hq A hne).trans hover
      calc ∑ G' ∈ S.erase G, Probability.eventProb (fun u : HyperplaneFlag F d =>
            shadowsAt A G u ∧ shadowsAt A G' u)
          ≤ ∑ _G' ∈ S.erase G, (δ ^ 2 / 16) := Finset.sum_le_sum hbound
        _ = ((S.erase G).card : ℝ) * (δ ^ 2 / 16) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (δ ^ 2 / 16) := by
            have h1 : (S.erase G).card ≤ n := by
              rw [← hS_card]
              exact (Finset.card_erase_le).trans (le_refl _)
            have h2 : (0 : ℝ) ≤ δ ^ 2 / 16 := by positivity
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h2
    calc 1 + ∑ G ∈ S, ∑ G' ∈ S.erase G,
          Probability.eventProb (fun u : HyperplaneFlag F d =>
            shadowsAt A G u ∧ shadowsAt A G' u)
        ≤ 1 + ∑ _G ∈ S, (n : ℝ) * (δ ^ 2 / 16) := by
          have := Finset.sum_le_sum hinner
          linarith
      _ = 1 + (n : ℝ) * (n : ℝ) * (δ ^ 2 / 16) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS_card]
          ring
  -- the scaled count x := n·δ satisfies 2 ≤ x < 3 and x ≤ 1 + x²/16
  set x : ℝ := (n : ℝ) * δ with hx
  have h2x : 2 ≤ x := by
    rw [hx, hn]
    have := Nat.le_ceil ((2 : ℝ) / δ)
    calc (2 : ℝ) = (2 / δ) * δ := by field_simp
      _ ≤ (⌈(2 : ℝ) / δ⌉₊ : ℝ) * δ :=
          mul_le_mul_of_nonneg_right this (le_of_lt hδpos)
  have h3x : x < 3 := by
    rw [hx, hn]
    have hceil : (⌈(2 : ℝ) / δ⌉₊ : ℝ) < 2 / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc (⌈(2 : ℝ) / δ⌉₊ : ℝ) * δ < (2 / δ + 1) * δ :=
          mul_lt_mul_of_pos_right hceil hδpos
      _ = 2 + δ := by field_simp
      _ ≤ 3 := by linarith
  have hbx : x ≤ 1 + x ^ 2 / 16 := by
    have : (n : ℝ) * (n : ℝ) * (δ ^ 2 / 16) = x ^ 2 / 16 := by
      rw [hx]
      ring
    rw [hx] at *
    calc (n : ℝ) * δ ≤ ∑ G ∈ S, flagSupport A G := hlow
      _ ≤ 1 + (n : ℝ) * (n : ℝ) * (δ ^ 2 / 16) := hup
      _ = 1 + ((n : ℝ) * δ) ^ 2 / 16 := by ring
  exact certified_card_arith h2x h3x hbx

/-! ### Fiber heights in adapted coordinates

A flat with direction `D` is a level set of the zeroth adapted coordinate;
its height is that coordinate of any representative point.
-/

/--
Membership in a flat with direction `D` is equality of the zeroth adapted
coordinate with the flat's height.
-/
theorem mem_carrier_iff_adaptedCoords_height {m : ℕ}
    {D : Submodule F (Fin (m + 1) → F)} (hD : Module.finrank F D = m)
    {e₀ : Fin (m + 1) → F} (he₀ : e₀ ∉ D)
    {V : RS97KFlat F (m + 1) m} (hdir : (CarrierAffFlat.dir V).carrier = D)
    (x : Fin (m + 1) → F) :
    x ∈ V.carrier ↔
      adaptedCoords hD he₀ x 0 =
        adaptedCoords hD he₀ (CarrierAffFlat.rep V) 0 := by
  have hmem : x ∈ V.carrier ↔ x - CarrierAffFlat.rep V ∈ D := by
    rw [CarrierAffFlat.mem_carrier, ← CarrierAffFlat.mk_rep V,
      Submodule.Quotient.eq, hdir]
  rw [hmem, mem_dir_iff_adaptedCoords_zero hD he₀, map_sub, Pi.sub_apply,
    sub_eq_zero]

/-! ### Degree reduction via walls

A polynomial of degree ≤ 2r that agrees, as a function, with degree-`≤ r`
polynomials on more than `2r` hyperplanes of pairwise distinct directions
has degree ≤ r: either its leading form survives at some wall direction —
then a line inside that wall is a tight-descent witness — or the leading
form vanishes on more than `2r` distinct direction hyperplanes and is
forced to vanish by `eq_of_eval_eq_on_flats`.
-/

/-- The flat through the origin with a given direction. -/
def originFlat {m t : ℕ} (W' : LinFlat F (Fin m → F) t) : RS97KFlat F m t :=
  ⟨W', Submodule.Quotient.mk 0⟩

lemma mem_originFlat_carrier {m t : ℕ} (W' : LinFlat F (Fin m → F) t)
    (x : Fin m → F) :
    x ∈ (originFlat W').carrier ↔ x ∈ W'.carrier := by
  have hcoset : CarrierAffFlat.coset (originFlat W') =
      (0 : (Fin m → F) ⧸ W'.carrier) := by
    show Submodule.Quotient.mk (0 : Fin m → F) = 0
    exact Submodule.Quotient.mk_zero _
  rw [CarrierAffFlat.mem_carrier, hcoset]
  exact Submodule.Quotient.mk_eq_zero _

@[simp] lemma originFlat_dir {m t : ℕ} (W' : LinFlat F (Fin m → F) t) :
    (CarrierAffFlat.dir (originFlat W') : LinFlat F (Fin m → F) t) = W' := rfl

/-- A representative point of a flat lies on the flat. -/
lemma rep_mem_carrier {m t : ℕ} (V : RS97KFlat F m t) :
    CarrierAffFlat.rep V ∈ V.carrier :=
  CarrierAffFlat.mem_carrier.mpr (CarrierAffFlat.mk_rep V)

/-- Lines through a flat point in a flat direction stay on the flat. -/
lemma affLine_pointAt_mem_carrier {m t : ℕ} {V : RS97KFlat F m t}
    {x₀ v : Fin m → F} (hx₀ : x₀ ∈ V.carrier)
    (hv : v ∈ (CarrierAffFlat.dir V).carrier) (s : F) :
    (AffLine.pointAt ⟨x₀, v⟩ s) ∈ V.carrier := by
  have hpt : (AffLine.pointAt ⟨x₀, v⟩ s) = x₀ + s • v := by
    funext i
    simp [AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpt]
  exact (mem_dir_iff_add_mem hx₀ (s • v)).mp
    (Submodule.smul_mem _ s hv)

/--
**Degree reduction via walls.**  If `G` (degree ≤ 2r < q) agrees as a
function with degree-`≤ r` polynomials on more than `2r` hyperplanes of
pairwise distinct directions, then `G` has degree ≤ r.
-/
theorem totalDegree_le_of_wall_agreements
    (hd : 1 ≤ d) (hq2 : 2 * r < Fintype.card F)
    {G : MvPolynomial (Fin d) F} (hGdeg : G.totalDegree ≤ 2 * r)
    {J : Finset (RS97KFlat F d (d - 1))} (hJcard : 2 * r < J.card)
    (hJdirs : ∀ H₁ ∈ J, ∀ H₂ ∈ J, H₁ ≠ H₂ →
      (CarrierAffFlat.dir H₁ : LinFlat F (Fin d → F) (d - 1)) ≠
        CarrierAffFlat.dir H₂)
    {W : RS97KFlat F d (d - 1) → MvPolynomial (Fin d) F}
    (hWdeg : ∀ H ∈ J, (W H).totalDegree ≤ r)
    (hagree : ∀ H ∈ J, ∀ x : Fin d → F, x ∈ H.carrier →
      MvPolynomial.eval x G = MvPolynomial.eval x (W H)) :
    G.totalDegree ≤ r := by
  classical
  by_cases hG0 : G = 0
  · rw [hG0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le r
  by_contra hgt
  push Not at hgt
  by_cases hsurv : ∃ H ∈ J, ∃ v ∈ (CarrierAffFlat.dir H).carrier,
      MvPolynomial.eval v
        (MvPolynomial.homogeneousComponent G.totalDegree G) ≠ 0
  · -- a tight-descent witness inside the surviving wall
    obtain ⟨H, hH, v, hv, hlead⟩ := hsurv
    set ℓ : AffLine F d := ⟨CarrierAffFlat.rep H, v⟩ with hℓ
    have hline : ∀ s : F, ℓ.pointAt s ∈ H.carrier := fun s =>
      affLine_pointAt_mem_carrier (rep_mem_carrier H) hv s
    have hres : restrictToLine G ℓ = restrictToLine (W H) ℓ := by
      refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq
        (Finset.univ : Finset F) ?_ ?_ ?_
      · rw [Finset.card_univ]
        refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
        have h1 : (restrictToLine G ℓ).natDegree ≤ 2 * r :=
          (restrictToLine_natDegree_le G ℓ).trans hGdeg
        exact_mod_cast lt_of_le_of_lt h1 hq2
      · rw [Finset.card_univ]
        refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
        have h1 : (restrictToLine (W H) ℓ).natDegree ≤ r :=
          (restrictToLine_natDegree_le (W H) ℓ).trans (hWdeg H hH)
        exact_mod_cast lt_of_le_of_lt h1 (by omega : r < Fintype.card F)
      · intro s _
        rw [restrictToLine_eval, restrictToLine_eval]
        exact hagree H hH _ (hline s)
    have hdeg : (restrictToLine G ℓ).natDegree ≤ r := by
      rw [hres]
      exact (restrictToLine_natDegree_le (W H) ℓ).trans (hWdeg H hH)
    have := totalDegree_le_of_restrictToLine_natDegree_le G ℓ r hlead hdeg
    omega
  · -- the leading form vanishes on > 2r distinct direction hyperplanes
    push Not at hsurv
    have hlead0 : MvPolynomial.homogeneousComponent G.totalDegree G = 0 := by
      have hzero : (0 : MvPolynomial (Fin d) F).totalDegree ≤ 2 * r := by
        rw [MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
      have hhdeg : (MvPolynomial.homogeneousComponent G.totalDegree G).totalDegree
          ≤ 2 * r :=
        (MvPolynomial.IsHomogeneous.totalDegree_le
          (MvPolynomial.homogeneousComponent_isHomogeneous _ G)).trans hGdeg
      refine eq_of_eval_eq_on_flats hd hhdeg hzero hq2
        (J.image (fun H => originFlat
          (CarrierAffFlat.dir H : LinFlat F (Fin d → F) (d - 1)))) ?_ ?_
      · rw [Finset.card_image_of_injOn]
        · exact hJcard
        · intro H₁ h₁ H₂ h₂ heq
          by_contra hne
          have hfst := congrArg CarrierAffFlat.dir heq
          simp only [originFlat_dir] at hfst
          exact hJdirs H₁ h₁ H₂ h₂ hne hfst
      · intro V hV x hx
        rw [map_zero]
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hV
        exact hsurv H hH x ((mem_originFlat_carrier _ x).mp hx)
    exact absurd hlead0 (homogeneousComponent_totalDegree_ne_zero hG0)

/-! ### Part gluing

A part with pairwise `NodeAgree` labels containing `r + 1` parallel fibers in one direction and
`2r + 1` hyperplanes of distinct directions (walls) through a common transversal vector `e₀`
admits one ambient degree-`≤ r` codeword shadowing every member.

Pairwise distinct wall directions alone do not suffice: the walls of a pencil (all through one
`(d-2)`-flat) pairwise agree only on that flat and overdetermine the glue (three concurrent lines
at `d = 2`). The stack and the `e₀`-walls below avoid this.
-/

/--
**Gluing uniqueness.**  Two ambient codewords with equal shadows on more
than `r` walls are equal.
-/
theorem eq_of_restrictEncodingToFlat_eq_on_walls
    (hd : 1 ≤ d) (hq : r < Fintype.card F)
    {S : Finset (RS97KFlat F d (d - 1))} (hcard : r < S.card)
    {G G' : RS97Encoding F d r}
    (h : ∀ H ∈ S, restrictEncodingToFlat H G = restrictEncodingToFlat H G') :
    G = G' := by
  classical
  by_contra hne
  have hsub : S ⊆ (Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H => restrictEncodingToFlat H G = restrictEncodingToFlat H G') := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h H hH
  have := (Finset.card_le_card hsub).trans
    (card_restrictAgreementFlats_le hd hq hne)
  omega

/-- The chart coordinate of a chart point is itself. -/
lemma pointCoord_pointAt {k : ℕ} (U : RS97KFlat F d k) (a : Fin k → F) :
    pointCoord U (pointAt U a) (pointAt_mem_carrier U a) = a :=
  pointAt_injective U (pointAt_pointCoord U (pointAt_mem_carrier U a))

/--
**Value determination of restrictions.**  An ambient encoding whose values
on a flat match a slice label's values restricts to that label.
-/
theorem restrictEncodingToFlat_eq_of_sliceValueAt {k : ℕ}
    (hq : r < Fintype.card F)
    (H : RS97KFlat F d k) {G : RS97Encoding F d r} {g : RS97Encoding F k r}
    (h : ∀ x : Fin d → F, ∀ hx : x ∈ H.carrier,
      MvPolynomial.eval x (G : MvPolynomial (Fin d) F) =
        sliceValueAt H g hx) :
    restrictEncodingToFlat H G = g := by
  apply Subtype.ext
  refine mvPolynomial_eq_of_eval_eq
    (lt_of_le_of_lt (restrictEncodingToFlat H G).property hq)
    (lt_of_le_of_lt g.property hq) ?_
  intro a
  rw [eval_restrictEncodingToFlat,
    h (pointAt H a) (pointAt_mem_carrier H a)]
  unfold sliceValueAt
  rw [pointCoord_pointAt]

/--
**The value-level interpolant.**  Under the part-gluing resources (an
exactly-(r+1)-fiber stack and `e₀`-walls), there is an ambient polynomial
of degree ≤ 2r whose values on every fiber and every wall agree with the
labels: the normalized stack interpolant, pulled back through the adapted
coordinates; fibers by Lagrange exactness, walls by the `e₀`-line argument.
-/
theorem exists_interpolant_values {m r : ℕ}
    (S : Finset (RS97KFlat F (m + 1) m))
    (W : RS97KFlat F (m + 1) m → RS97Encoding F m r)
    (hagree : ∀ H₁ ∈ S, ∀ H₂ ∈ S, NodeAgree H₁ H₂ (W H₁) (W H₂))
    (T : Finset (RS97KFlat F (m + 1) m)) (hTS : T ⊆ S)
    (hTcard : T.card = r + 1)
    (hTpar : ∀ H₁ ∈ T, ∀ H₂ ∈ T,
      (CarrierAffFlat.dir H₁ : LinFlat F (Fin (m + 1) → F) m) =
        CarrierAffFlat.dir H₂)
    (e₀ : Fin (m + 1) → F)
    (hTe₀ : ∀ H ∈ T, e₀ ∉ (CarrierAffFlat.dir H).carrier)
    (J : Finset (RS97KFlat F (m + 1) m)) (hJS : J ⊆ S)
    (hJe₀ : ∀ H ∈ J, e₀ ∈ (CarrierAffFlat.dir H).carrier) :
    ∃ G₀ : MvPolynomial (Fin (m + 1)) F, G₀.totalDegree ≤ 2 * r ∧
      (∀ H ∈ T, ∀ x : Fin (m + 1) → F, ∀ hx : x ∈ H.carrier,
        MvPolynomial.eval x G₀ = sliceValueAt H (W H) hx) ∧
      (∀ H ∈ J, ∀ x : Fin (m + 1) → F, ∀ hx : x ∈ H.carrier,
        MvPolynomial.eval x G₀ = sliceValueAt H (W H) hx) := by
  classical
  obtain ⟨H₀, hH₀⟩ : ∃ H, H ∈ T := by
    have : 0 < T.card := by omega
    exact Finset.card_pos.mp this
  set D : Submodule F (Fin (m + 1) → F) := (CarrierAffFlat.dir H₀).carrier
    with hD_def
  have hD : Module.finrank F D = m := (CarrierAffFlat.dir H₀).finrank_eq
  have he₀D : e₀ ∉ D := hTe₀ H₀ hH₀
  set φ := adaptedCoords hD he₀D with hφ
  have hdirT : ∀ H ∈ T, (CarrierAffFlat.dir H).carrier = D := by
    intro H hH
    rw [hD_def]
    exact congrArg LinFlat.carrier (hTpar H hH H₀ hH₀)
  -- fiber heights
  set ht : RS97KFlat F (m + 1) m → F :=
    fun H => φ (CarrierAffFlat.rep H) 0 with hht
  have hmemT : ∀ H ∈ T, ∀ x : Fin (m + 1) → F,
      x ∈ H.carrier ↔ φ x 0 = ht H := fun H hH x =>
    mem_carrier_iff_adaptedCoords_height hD he₀D (hdirT H hH) x
  have htinj : ∀ H₁ ∈ T, ∀ H₂ ∈ T, ht H₁ = ht H₂ → H₁ = H₂ := by
    intro H₁ h₁ H₂ h₂ heq
    have hx : CarrierAffFlat.rep H₁ ∈ H₂.carrier := by
      rw [hmemT H₂ h₂, ← heq]
    exact eq_of_dir_eq_of_common_point (hTpar H₁ h₁ H₂ h₂)
      (rep_mem_carrier H₁) hx
  set S₀ : Finset F := T.image ht with hS₀
  have hS₀card : S₀.card = r + 1 := by
    rw [hS₀, Finset.card_image_of_injOn
      (fun H₁ h₁ H₂ h₂ => htinj H₁ h₁ H₂ h₂), hTcard]
  -- choose the fiber at each height
  set fib : F → RS97KFlat F (m + 1) m := fun a =>
    if h : ∃ H, H ∈ T ∧ ht H = a then h.choose else H₀ with hfib_def
  have hfibT : ∀ a ∈ S₀, fib a ∈ T ∧ ht (fib a) = a := by
    intro a ha
    obtain ⟨H, hHT, hHa⟩ := Finset.mem_image.mp ha
    have hex : ∃ H, H ∈ T ∧ ht H = a := ⟨H, hHT, hHa⟩
    show (if h : ∃ H, H ∈ T ∧ ht H = a then h.choose else H₀) ∈ T ∧
      ht (if h : ∃ H, H ∈ T ∧ ht H = a then h.choose else H₀) = a
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hfib_eq : ∀ H ∈ T, fib (ht H) = H := by
    intro H hH
    have haS₀ : ht H ∈ S₀ := Finset.mem_image_of_mem ht hH
    obtain ⟨hT', hht'⟩ := hfibT _ haS₀
    exact htinj _ hT' _ hH hht'
  -- ambient lifts of the labels and their pairwise agreement
  have hWval : ∀ H : RS97KFlat F (m + 1) m, ∀ x : Fin (m + 1) → F,
      ∀ hx : x ∈ H.carrier,
      MvPolynomial.eval x
          ((liftEncoding H (W H) : RS97Encoding F (m + 1) r) :
            MvPolynomial (Fin (m + 1)) F) =
        sliceValueAt H (W H) hx := by
    intro H x hx
    exact eval_liftEncoding_of_mem_carrier H (W H) hx
  have hagree' : ∀ H₁ ∈ S, ∀ H₂ ∈ S, ∀ x : Fin (m + 1) → F,
      ∀ h₁ : x ∈ H₁.carrier, ∀ h₂ : x ∈ H₂.carrier,
      MvPolynomial.eval x
          ((liftEncoding H₁ (W H₁) : RS97Encoding F (m + 1) r) :
            MvPolynomial (Fin (m + 1)) F) =
        MvPolynomial.eval x
          ((liftEncoding H₂ (W H₂) : RS97Encoding F (m + 1) r) :
            MvPolynomial (Fin (m + 1)) F) := by
    intro H₁ h₁ H₂ h₂ x hx₁ hx₂
    rw [hWval H₁ x hx₁, hWval H₂ x hx₂]
    exact hagree H₁ h₁ H₂ h₂ x hx₁ hx₂
  -- coordinate-model fiber data
  set L : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) :=
    (φ.symm : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F)).comp consEmbed
    with hL
  set g : F → MvPolynomial (Fin m) F := fun a =>
    affinePullback (a • e₀) L
      ((liftEncoding (fib a) (W (fib a)) : RS97Encoding F (m + 1) r) :
        MvPolynomial (Fin (m + 1)) F) with hg
  have hg_eval : ∀ (a : F) (y : Fin m → F),
      MvPolynomial.eval y (g a) =
        MvPolynomial.eval (φ.symm (Fin.cons a y))
          ((liftEncoding (fib a) (W (fib a)) : RS97Encoding F (m + 1) r) :
            MvPolynomial (Fin (m + 1)) F) := by
    intro a y
    rw [hg]
    rw [eval_affinePullback]
    apply congrArg (fun pt => MvPolynomial.eval pt
      ((liftEncoding (fib a) (W (fib a)) : RS97Encoding F (m + 1) r) :
        MvPolynomial (Fin (m + 1)) F))
    rw [cons_eq_smul_single_add_consEmbed, map_add, map_smul,
      adaptedCoords_symm_single_zero]
    rfl
  have hg_deg : ∀ a ∈ S₀, (g a).totalDegree ≤ r := by
    intro a _
    rw [hg]
    exact (affinePullback_totalDegree_le _ _ _).trans
      (liftEncoding (fib a) (W (fib a))).property
  -- the pulled-back interpolant
  set G₀ : MvPolynomial (Fin (m + 1)) F :=
    affinePullback 0 (φ : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F))
      (stackInterpolant S₀ g) with hG₀
  have hG₀eval : ∀ x : Fin (m + 1) → F,
      MvPolynomial.eval x G₀ =
        MvPolynomial.eval (φ x) (stackInterpolant S₀ g) := by
    intro x
    rw [hG₀, eval_affinePullback]
    apply congrArg (fun pt => MvPolynomial.eval pt (stackInterpolant S₀ g))
    rw [zero_add]
    rfl
  refine ⟨G₀, ?_, ?_, ?_⟩
  · calc G₀.totalDegree
        ≤ (stackInterpolant S₀ g).totalDegree :=
          affinePullback_totalDegree_le _ _ _
      _ ≤ (S₀.card - 1) + r := stackInterpolant_totalDegree_le S₀ g r hg_deg
      _ ≤ 2 * r := by
          rw [hS₀card]
          omega
  · intro H hHT x hx
    -- fiber case: Lagrange exactness
    have hx0 : φ x 0 = ht H := (hmemT H hHT x).mp hx
    have hhtS₀ : ht H ∈ S₀ := Finset.mem_image_of_mem ht hHT
    rw [hG₀eval]
    rw [eval_stackInterpolant_of_mem S₀ g hhtS₀ hx0]
    rw [hg_eval]
    have hcons : (Fin.cons (ht H)
        (fun i : Fin m => φ x i.succ) : Fin (m + 1) → F) = φ x := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rw [Fin.cons_zero, hx0]
      · intro j
        rw [Fin.cons_succ]
    rw [hcons, φ.symm_apply_apply, hfib_eq H hHT]
    exact hWval H x hx
  · intro H hHJ x hx
    -- wall case: the e₀-line argument
    have hwall := stackInterpolant_eval_eq_on_vertClosed
      (S := S₀) (g := g) (r := r)
      (by rw [hS₀card]; omega)
      (W := affinePullback 0
        (φ.symm : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F))
        ((liftEncoding H (W H) : RS97Encoding F (m + 1) r) :
          MvPolynomial (Fin (m + 1)) F))
      ((affinePullback_totalDegree_le _ _ _).trans
        (liftEncoding H (W H)).property)
      (P := fun z => φ.symm z ∈ H.carrier)
      ?_ ?_ (x := φ x) ?_
    · -- conclude the wall value agreement
      rw [hG₀eval, hwall, eval_affinePullback]
      have hpt : (0 : Fin (m + 1) → F) +
          (φ.symm : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F)) (φ x) = x := by
        rw [zero_add]
        exact φ.symm_apply_apply x
      rw [hpt]
      exact hWval H x hx
    · -- e₀-line closure of the wall
      intro z hz s
      have hstep : φ.symm (Fin.cons s (fun i : Fin m => z i.succ)) =
          φ.symm z + (s - z 0) • e₀ := adaptedCoords_symm_cons hD he₀D z s
      rw [hstep]
      exact (mem_dir_iff_add_mem hz _).mp
        (Submodule.smul_mem _ _ (hJe₀ H hHJ))
    · -- slice data agreement
      intro z hzP hz0
      have hfz := hfibT (z 0) hz0
      have hxz : φ.symm z ∈ (fib (z 0)).carrier := by
        rw [hmemT (fib (z 0)) hfz.1, φ.apply_symm_apply]
        exact hfz.2.symm
      rw [eval_affinePullback]
      have hpt : (0 : Fin (m + 1) → F) +
          (φ.symm : (Fin (m + 1) → F) →ₗ[F] (Fin (m + 1) → F)) z =
          φ.symm z := by
        rw [zero_add]
        rfl
      rw [hpt]
      rw [hagree' H (hJS hHJ) (fib (z 0)) (hTS hfz.1) (φ.symm z) hzP hxz]
      rw [hg_eval (z 0) (fun i => z i.succ)]
      have hcons : (Fin.cons (z 0)
          (fun i : Fin m => z i.succ) : Fin (m + 1) → F) = z := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [Fin.cons_zero]
        · intro j
          rw [Fin.cons_succ]
      rw [hcons]
    · -- the wall point itself
      show φ.symm (φ x) ∈ CarrierAffFlat.carrier H
      rw [φ.symm_apply_apply]
      exact hx

/--
**Coverage via slice flats.**  If an ambient encoding agrees with a flat's
label on more than `r` distinct codimension-one subflats of the flat, it
restricts to that label: the pulled-back subflats are distinct
hyperplane-flats of the chart space, where `eq_of_eval_eq_on_flats`
applies.
-/
theorem restrictEncodingToFlat_eq_of_eval_eq_on_subflats {m : ℕ}
    (hm : 1 ≤ m) (hq : r < Fintype.card F)
    (K : RS97KFlat F (m + 1) m) {G : RS97Encoding F (m + 1) r}
    {g : RS97Encoding F m r}
    {ι : Type*} (s : Finset ι)
    (V : ι → RS97KFlat F (m + 1) (m - 1))
    (hsub : ∀ i, (V i).carrier ⊆ K.carrier)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, V i = V j → i = j)
    (hcard : r < s.card)
    (hval : ∀ i ∈ s, ∀ x : Fin (m + 1) → F, x ∈ (V i).carrier →
      ∀ hxK : x ∈ K.carrier,
      MvPolynomial.eval x (G : MvPolynomial (Fin (m + 1)) F) =
        sliceValueAt K g hxK) :
    restrictEncodingToFlat K G = g := by
  classical
  apply Subtype.ext
  refine eq_of_eval_eq_on_flats hm
    (restrictEncodingToFlat K G).property g.property hq
    (s.image (fun i => pullbackSubflat K (V i) (hsub i))) ?_ ?_
  · -- more than r distinct pulled-back flats
    rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro i hi j hj heq
      have heq' : pullbackSubflat K (V i) (hsub i) =
          pullbackSubflat K (V j) (hsub j) := heq
      apply hinj i hi j hj
      apply eq_of_carrier_eq
      apply Set.eq_of_subset_of_subset
      · intro x hx
        have hxK : x ∈ K.carrier := hsub i hx
        have hmem : pointCoord K x hxK ∈
            (pullbackSubflat K (V i) (hsub i)).carrier := by
          rw [mem_pullbackSubflat_iff, pointAt_pointCoord]
          exact hx
        rw [heq', mem_pullbackSubflat_iff, pointAt_pointCoord] at hmem
        exact hmem
      · intro x hx
        have hxK : x ∈ K.carrier := hsub j hx
        have hmem : pointCoord K x hxK ∈
            (pullbackSubflat K (V j) (hsub j)).carrier := by
          rw [mem_pullbackSubflat_iff, pointAt_pointCoord]
          exact hx
        rw [← heq', mem_pullbackSubflat_iff, pointAt_pointCoord] at hmem
        exact hmem
  · -- agreement on each pulled-back flat
    intro Vc hVc a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hVc
    have hxV : pointAt K a ∈ (V i).carrier := by
      rw [← mem_pullbackSubflat_iff K (V i) (hsub i)]
      exact ha
    rw [eval_restrictEncodingToFlat,
      hval i hi _ hxV (pointAt_mem_carrier K a)]
    unfold sliceValueAt
    rw [pointCoord_pointAt]

/--
**The degree-reduced part interpolant.**  Adding the distinct-direction
hypothesis on more than `2r` walls reduces the interpolant degree to `r`.
-/
theorem exists_encoding_values {m r : ℕ}
    (hq2 : 2 * r < Fintype.card F)
    (S : Finset (RS97KFlat F (m + 1) m))
    (W : RS97KFlat F (m + 1) m → RS97Encoding F m r)
    (hagree : ∀ H₁ ∈ S, ∀ H₂ ∈ S, NodeAgree H₁ H₂ (W H₁) (W H₂))
    (T : Finset (RS97KFlat F (m + 1) m)) (hTS : T ⊆ S)
    (hTcard : T.card = r + 1)
    (hTpar : ∀ H₁ ∈ T, ∀ H₂ ∈ T,
      (CarrierAffFlat.dir H₁ : LinFlat F (Fin (m + 1) → F) m) =
        CarrierAffFlat.dir H₂)
    (e₀ : Fin (m + 1) → F)
    (hTe₀ : ∀ H ∈ T, e₀ ∉ (CarrierAffFlat.dir H).carrier)
    (J : Finset (RS97KFlat F (m + 1) m)) (hJS : J ⊆ S)
    (hJcard : 2 * r < J.card)
    (hJdirs : ∀ H₁ ∈ J, ∀ H₂ ∈ J, H₁ ≠ H₂ →
      (CarrierAffFlat.dir H₁ : LinFlat F (Fin (m + 1) → F) m) ≠
        CarrierAffFlat.dir H₂)
    (hJe₀ : ∀ H ∈ J, e₀ ∈ (CarrierAffFlat.dir H).carrier) :
    ∃ G : RS97Encoding F (m + 1) r,
      (∀ H ∈ T, ∀ x : Fin (m + 1) → F, ∀ hx : x ∈ H.carrier,
        MvPolynomial.eval x (G : MvPolynomial (Fin (m + 1)) F) =
          sliceValueAt H (W H) hx) ∧
      (∀ H ∈ J, ∀ x : Fin (m + 1) → F, ∀ hx : x ∈ H.carrier,
        MvPolynomial.eval x (G : MvPolynomial (Fin (m + 1)) F) =
          sliceValueAt H (W H) hx) := by
  classical
  obtain ⟨G₀, hdeg, hvalT, hvalJ⟩ := exists_interpolant_values
    S W hagree T hTS hTcard hTpar e₀ hTe₀ J hJS hJe₀
  have hdegr : G₀.totalDegree ≤ r := by
    refine totalDegree_le_of_wall_agreements (by omega) hq2 hdeg hJcard hJdirs
      (W := fun H => ((liftEncoding H (W H) : RS97Encoding F (m + 1) r) :
        MvPolynomial (Fin (m + 1)) F))
      (fun H _ => (liftEncoding H (W H)).property) ?_
    intro H hH x hx
    rw [hvalJ H hH x hx]
    exact (eval_liftEncoding_of_mem_carrier H (W H) hx).symm
  exact ⟨⟨G₀, hdegr⟩, hvalT, hvalJ⟩

/-- Wall separation for parallel fibers: a non-parallel hyperplane `K` meets
`H₁` in a point avoiding the distinct parallel hyperplane `H₂`. -/
theorem parallel_fibers_slice_separation {m : ℕ}
    (hm : 1 ≤ m)
    {K H₁ H₂ : RS97KFlat F (m + 1) m}
    (hdir : (CarrierAffFlat.dir H₁ : LinFlat F (Fin (m + 1) → F) m) =
      CarrierAffFlat.dir H₂)
    (hne : H₁ ≠ H₂)
    (hK : (CarrierAffFlat.dir K : LinFlat F (Fin (m + 1) → F) m) ≠
      CarrierAffFlat.dir H₁) :
    ∃ x : Fin (m + 1) → F, x ∈ K.carrier ∧ x ∈ H₁.carrier ∧ x ∉ H₂.carrier := by
  have hd2 : 2 ≤ m + 1 := by omega
  have hcne : (CarrierAffFlat.dir K).carrier ≠ (CarrierAffFlat.dir H₁).carrier :=
    fun h => hK (LinFlat.ext h)
  obtain ⟨x, hxK, hx₁⟩ :=
    exists_mem_inter_of_dir_ne (H₁ := K) (H₂ := H₁) hd2 hcne
  refine ⟨x, hxK, hx₁, fun hx₂ => hne ?_⟩
  exact eq_of_dir_eq_of_common_point hdir hx₁ hx₂

/-- Adjoining the wall direction `e₀` to the slice direction recovers a wall
hyperplane direction. -/
theorem dir_inf_sup_span_e0_eq {m : ℕ} (hm : 1 ≤ m)
    {e₀ : Fin (m + 1) → F} {K H : RS97KFlat F (m + 1) m}
    (he₀K : e₀ ∉ (CarrierAffFlat.dir K).carrier)
    (h : e₀ ∈ (CarrierAffFlat.dir H).carrier) :
    ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H).carrier) ⊔
        Submodule.span F {e₀} = (CarrierAffFlat.dir H).carrier := by
  have hd2 : 2 ≤ m + 1 := by omega
  have hcne : (CarrierAffFlat.dir K).carrier ≠ (CarrierAffFlat.dir H).carrier :=
    fun heq => he₀K (heq ▸ h)
  have hsup := hyperplane_dir_sup_eq_top (H₁ := K) (H₂ := H) hd2 hcne
  have hinf : Module.finrank F
      ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H).carrier :
        Submodule F (Fin (m + 1) → F)) = m - 1 :=
    dir_inf_finrank_of_sup_eq_top hsup (by omega)
  have hle : ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H).carrier) ⊔
      Submodule.span F {e₀} ≤ (CarrierAffFlat.dir H).carrier :=
    sup_le inf_le_right
      ((Submodule.span_le).mpr (Set.singleton_subset_iff.mpr h))
  have he₀inf : e₀ ∉
      ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H).carrier :
        Submodule F (Fin (m + 1) → F)) :=
    fun hmem => he₀K hmem.1
  have hlt : ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H).carrier :
      Submodule F (Fin (m + 1) → F)) <
      ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H).carrier) ⊔
        Submodule.span F {e₀} := by
    refine lt_of_le_of_ne le_sup_left fun heq => he₀inf ?_
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₀)
  have hrank_lt : m - 1 < Module.finrank F
      (((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H).carrier) ⊔
        Submodule.span F {e₀} : Submodule F (Fin (m + 1) → F)) :=
    hinf ▸ Submodule.finrank_lt_finrank_of_lt hlt
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have hH : Module.finrank F (CarrierAffFlat.dir H).carrier = m :=
    (CarrierAffFlat.dir H).finrank_eq
  omega

/-- Wall separation along `e₀`: a fiber hyperplane `K` (with `e₀` outside its
direction) meets the wall `H₁` in a point avoiding the distinct wall `H₂`. -/
theorem e0_walls_slice_separation {m : ℕ}
    (hm : 1 ≤ m)
    {e₀ : Fin (m + 1) → F} {K H₁ H₂ : RS97KFlat F (m + 1) m}
    (he₀K : e₀ ∉ (CarrierAffFlat.dir K).carrier)
    (h₁ : e₀ ∈ (CarrierAffFlat.dir H₁).carrier)
    (h₂ : e₀ ∈ (CarrierAffFlat.dir H₂).carrier)
    (hne : (CarrierAffFlat.dir H₁ : LinFlat F (Fin (m + 1) → F) m) ≠
      CarrierAffFlat.dir H₂) :
    ∃ x : Fin (m + 1) → F, x ∈ K.carrier ∧ x ∈ H₁.carrier ∧ x ∉ H₂.carrier := by
  have hd2 : 2 ≤ m + 1 := by omega
  by_contra hcon
  push Not at hcon
  have hcne₁ : (CarrierAffFlat.dir K).carrier ≠ (CarrierAffFlat.dir H₁).carrier :=
    fun heq => he₀K (heq ▸ h₁)
  obtain ⟨y, hyK, hy₁⟩ :=
    exists_mem_inter_of_dir_ne (H₁ := K) (H₂ := H₁) hd2 hcne₁
  have hy₂ : y ∈ H₂.carrier := hcon y hyK hy₁
  have hsub : ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₁).carrier :
      Submodule F (Fin (m + 1) → F)) ≤ (CarrierAffFlat.dir H₂).carrier := by
    intro a ha
    have haK : y + a ∈ K.carrier := (mem_dir_iff_add_mem hyK a).mp ha.1
    have ha₁ : y + a ∈ H₁.carrier := (mem_dir_iff_add_mem hy₁ a).mp ha.2
    have ha₂ : y + a ∈ H₂.carrier := hcon (y + a) haK ha₁
    exact (mem_dir_iff_add_mem hy₂ a).mpr ha₂
  have hsub' : ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₁).carrier :
      Submodule F (Fin (m + 1) → F)) ≤
      (CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₂).carrier :=
    le_inf inf_le_left hsub
  have hcne₂ : (CarrierAffFlat.dir K).carrier ≠ (CarrierAffFlat.dir H₂).carrier :=
    fun heq => he₀K (heq ▸ h₂)
  have hinf₁ : Module.finrank F
      ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₁).carrier :
        Submodule F (Fin (m + 1) → F)) = m - 1 :=
    dir_inf_finrank_of_sup_eq_top
      (hyperplane_dir_sup_eq_top (H₁ := K) (H₂ := H₁) hd2 hcne₁) (by omega)
  have hinf₂ : Module.finrank F
      ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₂).carrier :
        Submodule F (Fin (m + 1) → F)) = m - 1 :=
    dir_inf_finrank_of_sup_eq_top
      (hyperplane_dir_sup_eq_top (H₁ := K) (H₂ := H₂) hd2 hcne₂) (by omega)
  have heq : ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₁).carrier :
      Submodule F (Fin (m + 1) → F)) =
      (CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₂).carrier :=
    Submodule.eq_of_le_of_finrank_le hsub' (le_of_eq (hinf₂.trans hinf₁.symm))
  refine hne (LinFlat.ext ?_)
  calc (CarrierAffFlat.dir H₁).carrier
      = ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₁).carrier) ⊔
          Submodule.span F {e₀} := (dir_inf_sup_span_e0_eq hm he₀K h₁).symm
    _ = ((CarrierAffFlat.dir K).carrier ⊓ (CarrierAffFlat.dir H₂).carrier) ⊔
          Submodule.span F {e₀} := by rw [heq]
    _ = (CarrierAffFlat.dir H₂).carrier := dir_inf_sup_span_e0_eq hm he₀K h₂

/-- Coverage by slice separation: a hyperplane `K` whose direction differs
from every member of a large agreeing family `T'` with pairwise separating
points inherits the global codeword `G` via its `r + 1` transversal slices. -/
theorem restrictEncodingToFlat_eq_of_slice_separation {m r : ℕ}
    (hm : 1 ≤ m) (hq : r < Fintype.card F)
    {S : Finset (RS97KFlat F (m + 1) m)}
    {W : RS97KFlat F (m + 1) m → RS97Encoding F m r}
    (hagree : ∀ H₁ ∈ S, ∀ H₂ ∈ S, NodeAgree H₁ H₂ (W H₁) (W H₂))
    {T' : Finset (RS97KFlat F (m + 1) m)} (hT'S : T' ⊆ S)
    (hT'card : r < T'.card)
    {G : RS97Encoding F (m + 1) r}
    (hGfib : ∀ H ∈ T', ∀ x : Fin (m + 1) → F, ∀ hx : x ∈ H.carrier,
      MvPolynomial.eval x (G : MvPolynomial (Fin (m + 1)) F) =
        sliceValueAt H (W H) hx)
    {K : RS97KFlat F (m + 1) m} (hKS : K ∈ S)
    (hKdir : ∀ H ∈ T',
      (CarrierAffFlat.dir K : LinFlat F (Fin (m + 1) → F) m) ≠
        CarrierAffFlat.dir H)
    (hsep : ∀ H₁ ∈ T', ∀ H₂ ∈ T', H₁ ≠ H₂ →
      ∃ x : Fin (m + 1) → F, x ∈ K.carrier ∧ x ∈ H₁.carrier ∧ x ∉ H₂.carrier) :
    restrictEncodingToFlat K G = W K := by
  classical
  have hd2 : 2 ≤ m + 1 := by omega
  have harith : m + m = (m + 1) + (m - 1) := by omega
  have hsup : ∀ H' : {H // H ∈ T'},
      (CarrierAffFlat.dir K).carrier ⊔ (CarrierAffFlat.dir H'.1).carrier = ⊤ := by
    intro H'
    refine hyperplane_dir_sup_eq_top (d := m + 1) hd2 ?_
    intro hcar
    exact hKdir H'.1 H'.2 (LinFlat.ext hcar)
  refine restrictEncodingToFlat_eq_of_eval_eq_on_subflats hm hq K
    Finset.univ
    (fun H' : {H // H ∈ T'} => transversalInterFlat (hsup H') harith)
    ?_ ?_ ?_ ?_
  · intro i x hx
    exact ((mem_transversalInterFlat_iff (hsup i) harith x).mp hx).1
  · intro i _ j _ heq
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
    obtain ⟨x, hxK, hxi, hxj⟩ := hsep i.1 i.2 j.1 j.2 hne'
    have heq' : transversalInterFlat (hsup i) harith =
        transversalInterFlat (hsup j) harith := heq
    have hxVi : x ∈ (transversalInterFlat (hsup i) harith).carrier :=
      (mem_transversalInterFlat_iff (hsup i) harith x).mpr ⟨hxK, hxi⟩
    rw [heq'] at hxVi
    exact hxj ((mem_transversalInterFlat_iff (hsup j) harith x).mp hxVi).2
  · rw [Finset.card_univ, Fintype.card_coe]
    exact hT'card
  · intro i _ x hxV hxK
    have hx := (mem_transversalInterFlat_iff (hsup i) harith x).mp hxV
    rw [hGfib i.1 i.2 x hx.2]
    exact hagree i.1 (hT'S i.2) K hKS x hx.2 hxK

/--
**Part gluing.** Let `d ≥ 4` and `2r < q`. A family `S` of hyperplane flats with pairwise
`NodeAgree` labels `W`, containing (i) `r + 1` parallel fibers `T` and (ii) `2r + 1` walls `J` of
pairwise distinct directions, all containing a vector `e₀` transversal to the fibers, admits one
degree-`≤ r` codeword `G` with `restrictEncodingToFlat H G = W H` for every `H ∈ S`.

The proof lifts the `d = 3` argument of Lemma 4
(`rs97_lemma4_largePlaneSetClique_exists_of_density_twoR`). In adapted coordinates the fibers are
`x₀ = const` and `e₀` is a basis vector. Lagrange interpolation of the `r + 1` fibers gives `G₀`
of degree `≤ 2r`, exact on the fibers. On each `e₀`-wall the `e₀`-coordinate lines have constant
fiber coordinates, so `G₀` restricts to univariates of degree `≤ r` that agree with the wall label
at the `r + 1` stack points of each line; hence `G₀` equals the label on the wall
(`exists_interpolant_values`). The `2r + 1` walls of distinct directions then give
`totalDegree G₀ ≤ r` (`totalDegree_le_of_wall_agreements`). Each remaining member is covered by
`restrictEncodingToFlat_eq_of_slice_separation`, through its slices with the fibers (members
transversal to the fibers) or with the `e₀`-walls (members parallel to the fibers).
-/
theorem exists_partGluing
    (hd : 4 ≤ d) (hq2 : 2 * r < Fintype.card F)
    (S : Finset (RS97KFlat F d (d - 1)))
    (W : RS97KFlat F d (d - 1) → RS97Encoding F (d - 1) r)
    (hagree : ∀ H₁ ∈ S, ∀ H₂ ∈ S, NodeAgree H₁ H₂ (W H₁) (W H₂))
    (T : Finset (RS97KFlat F d (d - 1))) (hTS : T ⊆ S)
    (hTcard : r + 1 ≤ T.card)
    (hTpar : ∀ H₁ ∈ T, ∀ H₂ ∈ T,
      (CarrierAffFlat.dir H₁ : LinFlat F (Fin d → F) (d - 1)) =
        CarrierAffFlat.dir H₂)
    (e₀ : Fin d → F)
    (hTe₀ : ∀ H ∈ T, e₀ ∉ (CarrierAffFlat.dir H).carrier)
    (J : Finset (RS97KFlat F d (d - 1))) (hJS : J ⊆ S)
    (hJcard : 2 * r + 1 ≤ J.card)
    (hJdirs : ∀ H₁ ∈ J, ∀ H₂ ∈ J, H₁ ≠ H₂ →
      (CarrierAffFlat.dir H₁ : LinFlat F (Fin d → F) (d - 1)) ≠
        CarrierAffFlat.dir H₂)
    (hJe₀ : ∀ H ∈ J, e₀ ∈ (CarrierAffFlat.dir H).carrier) :
    ∃ G : RS97Encoding F d r, ∀ H ∈ S, restrictEncodingToFlat H G = W H := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hq : r < Fintype.card F := by omega
  obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq hTcard
  have hT'S : T' ⊆ S := hT'T.trans hTS
  obtain ⟨G, hvalT', hvalJ⟩ := exists_encoding_values hq2 S W hagree T' hT'S hT'card
    (fun H₁ h₁ H₂ h₂ => hTpar H₁ (hT'T h₁) H₂ (hT'T h₂)) e₀
    (fun H h => hTe₀ H (hT'T h)) J hJS hJcard hJdirs hJe₀
  obtain ⟨H₀, hH₀⟩ : T'.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨G, ?_⟩
  intro K hKS
  by_cases hKD : (CarrierAffFlat.dir K : LinFlat F (Fin (m + 1) → F) m) =
      CarrierAffFlat.dir H₀
  · -- parallel case: glue along the e₀-walls J
    have he₀K : e₀ ∉ (CarrierAffFlat.dir K).carrier := by
      intro h
      exact hTe₀ H₀ (hT'T hH₀) (congrArg LinFlat.carrier hKD ▸ h)
    have hKdir : ∀ H ∈ J,
        (CarrierAffFlat.dir K : LinFlat F (Fin (m + 1) → F) m) ≠
          CarrierAffFlat.dir H := by
      intro H hH heq
      exact he₀K (congrArg LinFlat.carrier heq ▸ hJe₀ H hH)
    exact restrictEncodingToFlat_eq_of_slice_separation hm hq hagree hJS
      (le_trans (by omega : r + 1 ≤ 2 * r + 1) hJcard) hvalJ hKS hKdir
      (fun H₁ h₁ H₂ h₂ hne => e0_walls_slice_separation hm he₀K (hJe₀ H₁ h₁)
        (hJe₀ H₂ h₂) (hJdirs H₁ h₁ H₂ h₂ hne))
  · -- transversal case: glue along the parallel fibers T'
    have hKdir : ∀ H ∈ T',
        (CarrierAffFlat.dir K : LinFlat F (Fin (m + 1) → F) m) ≠
          CarrierAffFlat.dir H := by
      intro H hH heq
      exact hKD (heq.trans (hTpar H (hT'T hH) H₀ (hT'T hH₀)))
    exact restrictEncodingToFlat_eq_of_slice_separation hm hq hagree hT'S
      (le_of_eq hT'card.symm) hvalT' hKS hKdir
      (fun H₁ h₁ H₂ h₂ hne => parallel_fibers_slice_separation hm
        (hTpar H₁ (hT'T h₁) H₂ (hT'T h₂)) hne (hKdir H₁ h₁))

/-! ### Counting hyperplanes: fixed directions, degenerate directions, and
the same-flat stitching count -/

open scoped Classical in
/-- **Fixed-direction flat count.**  At most `q^(d-k)` affine `k`-flats share
a fixed direction: they inject into the coset quotient of the direction. -/
lemma card_filter_dir_eq_le {d k : ℕ} (L : LinFlat F (Fin d → F) k) :
    ((Finset.univ : Finset (RS97KFlat F d k)).filter
      (fun H => CarrierAffFlat.dir H = L)).card ≤
      Fintype.card F ^ (d - k) := by
  classical
  have hcard : Fintype.card ((Fin d → F) ⧸ L.carrier) =
      Fintype.card F ^ (d - k) := by
    rw [Module.card_eq_pow_finrank (K := F)]
    congr 1
    rw [LinFlat.finrank_quotient L, Module.finrank_fin_fun]
  calc
    ((Finset.univ : Finset (RS97KFlat F d k)).filter
        (fun H => CarrierAffFlat.dir H = L)).card ≤
        (Finset.univ : Finset ((Fin d → F) ⧸ L.carrier)).card := by
      refine Finset.card_le_card_of_injOn
        (fun H => Submodule.Quotient.mk (p := L.carrier)
          (CarrierAffFlat.rep H))
        (fun _ _ => Finset.mem_univ _) ?_
      intro H hH H' hH' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hH hH'
      have hsub : CarrierAffFlat.rep H' - CarrierAffFlat.rep H ∈ L.carrier :=
        (Submodule.Quotient.eq (p := L.carrier)).mp heq.symm
      have hmem : CarrierAffFlat.rep H' ∈ H.carrier := by
        have hw : CarrierAffFlat.rep H' - CarrierAffFlat.rep H ∈
            (CarrierAffFlat.dir H).carrier := by
          rw [hH]
          exact hsub
        have hadd := CarrierAffFlat.add_dir_mem_carrier
          (rep_mem_carrier H) hw
        rwa [show CarrierAffFlat.rep H +
            (CarrierAffFlat.rep H' - CarrierAffFlat.rep H) =
            CarrierAffFlat.rep H' from by abel] at hadd
      exact eq_of_dir_eq_of_common_point (hH.trans hH'.symm) hmem
        (rep_mem_carrier H')
    _ = Fintype.card F ^ (d - k) := by
      rw [Finset.card_univ, hcard]

omit [DecidableEq F] in
/-- **Projective line count.**  A `2`-dimensional space over `F` has at most
`q + 1` lines: the punctured lines partition the punctured space. -/
lemma card_linFlat_one_le {Q : Type*} [AddCommGroup Q] [Module F Q]
    [Fintype Q] [FiniteDimensional F Q]
    (hQ : Module.finrank F Q = 2) :
    Fintype.card (LinFlat F Q 1) ≤ Fintype.card F + 1 := by
  classical
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- any nonzero vector of a line spans it
  have hspan : ∀ (L : LinFlat F Q 1) (x : Q), x ≠ 0 → x ∈ L.carrier →
      L.carrier = Submodule.span F {x} := by
    intro L x hx0 hxL
    have hle : Submodule.span F {x} ≤ L.carrier :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL)
    have hfr : Module.finrank F L.carrier ≤
        Module.finrank F (Submodule.span F {x}) := by
      rw [L.finrank_eq, finrank_span_singleton hx0]
    exact (Submodule.eq_of_le_of_finrank_le hle hfr).symm
  -- punctured lines are pairwise disjoint
  have hdisj : ∀ L ∈ (Finset.univ : Finset (LinFlat F Q 1)),
      ∀ L' ∈ (Finset.univ : Finset (LinFlat F Q 1)), L ≠ L' →
      Disjoint ((Finset.univ.filter (fun x : Q => x ∈ L.carrier)).erase 0)
        ((Finset.univ.filter (fun x : Q => x ∈ L'.carrier)).erase 0) := by
    intro L _ L' _ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hx0, hxL⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, hxL'⟩ := Finset.mem_erase.mp hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxL'
    exact hne (LinFlat.ext ((hspan L x hx0 hxL).trans
      (hspan L' x hx0 hxL').symm))
  -- each punctured line has exactly q - 1 points
  have hper : ∀ L ∈ (Finset.univ : Finset (LinFlat F Q 1)),
      ((Finset.univ.filter (fun x : Q => x ∈ L.carrier)).erase 0).card =
        q - 1 := by
    intro L _
    have h0 : (0 : Q) ∈ Finset.univ.filter (fun x : Q => x ∈ L.carrier) := by
      simp
    rw [Finset.card_erase_of_mem h0]
    congr 1
    have hcardL : Fintype.card {x : Q // x ∈ L.carrier} = q := by
      have hpow := Module.card_eq_pow_finrank (K := F) (V := L.carrier)
      rw [L.finrank_eq, pow_one] at hpow
      exact hpow
    rw [← Fintype.card_subtype]
    exact hcardL
  -- assemble the partition count
  set B : Finset Q := Finset.univ.biUnion
    (fun L : LinFlat F Q 1 =>
      (Finset.univ.filter (fun x : Q => x ∈ L.carrier)).erase 0) with hB
  have hcardB : B.card = Fintype.card (LinFlat F Q 1) * (q - 1) := by
    rw [hB, Finset.card_biUnion hdisj, Finset.sum_congr rfl hper]
    simp [Finset.card_univ]
  have hBsub : B ⊆ Finset.univ.erase (0 : Q) := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxL).1, Finset.mem_univ x⟩
  have hcardQ : (Finset.univ.erase (0 : Q)).card = q ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    congr 1
    rw [Module.card_eq_pow_finrank (K := F) (V := Q), hQ]
  have hmain : Fintype.card (LinFlat F Q 1) * (q - 1) ≤ q ^ 2 - 1 := by
    rw [← hcardB, ← hcardQ]
    exact Finset.card_le_card hBsub
  have hfact : (q + 1) * (q - 1) + 1 = q ^ 2 := by
    obtain ⟨a, ha⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    ring
  have hle2 : Fintype.card (LinFlat F Q 1) * (q - 1) ≤ (q + 1) * (q - 1) :=
    hmain.trans (le_of_eq (Nat.sub_eq_of_eq_add hfact.symm))
  exact Nat.le_of_mul_le_mul_right hle2 (by omega)

omit [DecidableEq F] in
/-- **Degenerate hyperplane directions.**  At most `q + 1` hyperplane
directions contain a fixed `(d-2)`-dimensional subspace: they correspond to
lines of the `2`-dimensional quotient. -/
lemma card_above_hyperplane_le {d : ℕ} (hd : 2 ≤ d)
    (WL : LinFlat F (Fin d → F) (d - 2)) :
    Fintype.card (LinFlat.Above WL (d - 1)) ≤ Fintype.card F + 1 := by
  classical
  rw [LinFlat.card_above_eq_gaussianBinom_quotient (by omega : d - 2 ≤ d - 1) WL]
  have h1 : (d - 1) - (d - 2) = 1 := by omega
  rw [h1]
  have hQ : Module.finrank F ((Fin d → F) ⧸ WL.carrier) = 2 := by
    rw [LinFlat.finrank_quotient WL, Module.finrank_fin_fun]
    omega
  exact card_linFlat_one_le hQ

open scoped Classical in
/-- **Degenerate-direction hyperplane count.**  The hyperplane flats
whose direction contains a fixed `(d-2)`-dimensional subspace number at most
`(q + 1) * q`: at most `q + 1` admissible directions, at most `q` flats per
direction. -/
theorem card_filter_dirContaining_le {d : ℕ} (hd : 2 ≤ d)
    {Wdir : Submodule F (Fin d → F)} (hW : Module.finrank F Wdir = d - 2) :
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H₃ => Wdir ≤ (CarrierAffFlat.dir H₃).carrier)).card ≤
      (Fintype.card F + 1) * Fintype.card F := by
  classical
  set WL : LinFlat F (Fin d → F) (d - 2) := ⟨Wdir, hW⟩ with hWL
  have hmain := Finset.card_le_mul_card_image_of_maps_to
    (f := fun H₃ : RS97KFlat F d (d - 1) => CarrierAffFlat.dir H₃)
    (s := (Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H₃ => Wdir ≤ (CarrierAffFlat.dir H₃).carrier))
    (t := Finset.univ.filter
      (fun L : LinFlat F (Fin d → F) (d - 1) => Wdir ≤ L.carrier))
    (fun H₃ hH₃ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH₃ ⊢
      exact hH₃)
    (Fintype.card F)
    (fun L _hL => by
      refine le_trans (Finset.card_le_card ?_)
        (le_trans (card_filter_dir_eq_le L) ?_)
      · intro H₃ hH₃
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH₃ ⊢
        exact hH₃.2
      · have h1 : d - (d - 1) = 1 := by omega
        rw [h1, pow_one])
  have htcard : (Finset.univ.filter
      (fun L : LinFlat F (Fin d → F) (d - 1) => Wdir ≤ L.carrier)).card ≤
      Fintype.card F + 1 := by
    calc
      (Finset.univ.filter
          (fun L : LinFlat F (Fin d → F) (d - 1) => Wdir ≤ L.carrier)).card =
          Fintype.card {L : LinFlat F (Fin d → F) (d - 1) // Wdir ≤ L.carrier} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card (LinFlat.Above WL (d - 1)) :=
        Fintype.card_congr (Equiv.refl _)
      _ ≤ Fintype.card F + 1 := card_above_hyperplane_le hd WL
  calc
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ => Wdir ≤ (CarrierAffFlat.dir H₃).carrier)).card ≤
        Fintype.card F * (Finset.univ.filter
          (fun L : LinFlat F (Fin d → F) (d - 1) => Wdir ≤ L.carrier)).card :=
      hmain
    _ ≤ Fintype.card F * (Fintype.card F + 1) :=
      Nat.mul_le_mul_left _ htcard
    _ = (Fintype.card F + 1) * Fintype.card F := mul_comm _ _

/-- Any affine flat contains a subflat of any smaller dimension, through a
chosen point: span part of a direction basis inside the direction. -/
lemma exists_subflat_carrier_subset {m t s : ℕ} (hs : s ≤ t)
    (V : RS97KFlat F m t) :
    ∃ V' : RS97KFlat F m s, V'.carrier ⊆ V.carrier := by
  classical
  have hcast : s ≤ Module.finrank F (CarrierAffFlat.dir V).carrier := by
    rw [(CarrierAffFlat.dir V).finrank_eq]
    exact hs
  obtain ⟨Wsub, hWsub_rank⟩ :
      ∃ Wsub : Submodule F (CarrierAffFlat.dir V).carrier,
        Module.finrank F Wsub = s := by
    have hli : LinearIndependent F
        (fun i : Fin s => Module.finBasis F
          ((CarrierAffFlat.dir V).carrier) (Fin.castLE hcast i)) :=
      (Module.finBasis F
        ((CarrierAffFlat.dir V).carrier)).linearIndependent.comp _
        (Fin.castLE_injective hcast)
    refine ⟨Submodule.span F (Set.range (fun i : Fin s => Module.finBasis F
      ((CarrierAffFlat.dir V).carrier) (Fin.castLE hcast i))), ?_⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hWamb_rank : Module.finrank F
      (Wsub.map (CarrierAffFlat.dir V).carrier.subtype) = s := by
    rw [Submodule.finrank_map_subtype_eq]
    exact hWsub_rank
  have hle : Wsub.map (CarrierAffFlat.dir V).carrier.subtype ≤
      (CarrierAffFlat.dir V).carrier :=
    Submodule.map_subtype_le _ _
  refine ⟨⟨⟨Wsub.map (CarrierAffFlat.dir V).carrier.subtype, hWamb_rank⟩,
    Submodule.Quotient.mk (CarrierAffFlat.rep V)⟩, ?_⟩
  intro y hy
  have hquot : Submodule.Quotient.mk
      (p := Wsub.map (CarrierAffFlat.dir V).carrier.subtype) y =
      Submodule.Quotient.mk
        (p := Wsub.map (CarrierAffFlat.dir V).carrier.subtype)
        (CarrierAffFlat.rep V) := hy
  have hsub : y - CarrierAffFlat.rep V ∈
      Wsub.map (CarrierAffFlat.dir V).carrier.subtype :=
    (Submodule.Quotient.eq
      (p := Wsub.map (CarrierAffFlat.dir V).carrier.subtype)).mp hquot
  have hmem := CarrierAffFlat.add_dir_mem_carrier (rep_mem_carrier V)
    (hle hsub)
  rwa [show CarrierAffFlat.rep V + (y - CarrierAffFlat.rep V) = y
    from by abel] at hmem

/-- Containing-flat counts are antitone in the core: flats containing a flat
also contain any of its subflats. -/
lemma card_containing_le_of_carrier_subset {m t s n : ℕ}
    {V : RS97KFlat F m t} {V' : RS97KFlat F m s}
    (hsub : V'.carrier ⊆ V.carrier) :
    Fintype.card (CarrierAffFlat.Containing V n) ≤
      Fintype.card (CarrierAffFlat.Containing V' n) := by
  classical
  refine Fintype.card_le_of_injective
    (fun S => ⟨S.1, fun y hy => S.2 (hsub hy)⟩) ?_
  intro a b hab
  have hval := congrArg Subtype.val hab
  exact Subtype.ext hval

open scoped Classical in
/--
**Stitching count, same flat.**  For two distinct labels on the
same hyperplane, the number of hyperplanes transversal to it on which the
two labels agree at every common point is at most
`r * #directions((d-1)-hyperplanes) * #(flats containing a (d-3)-flat)`.
-/
theorem stitchClaim3_sameFlat_card_le {d r : ℕ} (hd : 4 ≤ d)
    (hq : r < Fintype.card F)
    {H₁ : RS97KFlat F d (d - 1)} {g₁ g₂ : RS97Encoding F (d - 1) r}
    (hne : g₁ ≠ g₂) (V₀ : RS97KFlat F d ((d - 2) - 1)) :
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ : RS97KFlat F d (d - 1) =>
          ¬ (CarrierAffFlat.dir H₁).carrier ≤ (CarrierAffFlat.dir H₃).carrier ∧
          ∀ x : Fin d → F, x ∈ H₃.carrier →
            ∀ hx₁ : x ∈ H₁.carrier,
              sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₁ g₂ hx₁)).card ≤
      r * Fintype.card (LinFlat F (Fin (d - 1) → F) ((d - 1) - 1)) *
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by
  classical
  set Dp : MvPolynomial (Fin (d - 1)) F :=
    (g₁ : MvPolynomial (Fin (d - 1)) F) - (g₂ : MvPolynomial (Fin (d - 1)) F)
    with hDp
  have hDp_deg : Dp.totalDegree ≤ r := by
    rw [hDp, sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le g₁.property ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact g₂.property
  -- a point of nonvanishing for the label difference
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin (d - 1) → F, MvPolynomial.eval x₀ Dp ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply Subtype.ext
    refine mvPolynomial_eq_of_eval_eq (lt_of_le_of_lt g₁.property hq)
      (lt_of_le_of_lt g₂.property hq) ?_
    intro x
    have hx := hcon x
    rw [hDp, map_sub, sub_eq_zero] at hx
    exact hx
  have : Nonempty (RS97KFlat F (d - 1) ((d - 1) - 1)) :=
    rs97KFlat_nonempty (by omega)
  have hdm : (d - 1) + (d - 1) = d + ((d - 1) - 1) := by omega
  -- the H₁-trace map of a transversal hyperplane
  set traceFlat : RS97KFlat F d (d - 1) → RS97KFlat F (d - 1) ((d - 1) - 1) :=
    fun H₃ =>
      if hsup : H₃.dir.carrier ⊔ H₁.dir.carrier = ⊤ then
        pullbackSubflat H₁ (transversalInterFlat hsup hdm)
          (fun y hy =>
            ((mem_transversalInterFlat_iff hsup hdm y).mp hy).2)
      else
        Classical.arbitrary _
    with htraceFlat
  set badSet : Finset (RS97KFlat F d (d - 1)) :=
    (Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H₃ : RS97KFlat F d (d - 1) =>
        ¬ (CarrierAffFlat.dir H₁).carrier ≤ (CarrierAffFlat.dir H₃).carrier ∧
        ∀ x : Fin d → F, x ∈ H₃.carrier →
          ∀ hx₁ : x ∈ H₁.carrier,
            sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₁ g₂ hx₁) with hbadSet
  have hsup_of_mem : ∀ H₃ ∈ badSet, H₃.dir.carrier ⊔ H₁.dir.carrier = ⊤ := by
    intro H₃ hH₃
    simp only [hbadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hH₃
    exact sup_eq_top_of_not_le_hyperplane (by omega) hH₃.1
  -- the trace of a bad hyperplane is a fully-vanishing hyperplane flat
  have htrace_vanishing : ∀ H₃ ∈ badSet,
      ∀ a : Fin (d - 1) → F, a ∈ (traceFlat H₃).carrier →
        MvPolynomial.eval a Dp = 0 := by
    intro H₃ hH₃ a ha
    have hsup := hsup_of_mem H₃ hH₃
    have hagree : ∀ x : Fin d → F, x ∈ H₃.carrier →
        ∀ hx₁ : x ∈ H₁.carrier,
          sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₁ g₂ hx₁ := by
      have hmem := hH₃
      simp only [hbadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.2
    rw [htraceFlat] at ha
    simp only [dite_eq_left hsup] at ha
    have hxV : pointAt H₁ a ∈ (transversalInterFlat hsup hdm).carrier :=
      (mem_pullbackSubflat_iff H₁ _ _ a).mp ha
    have hx3 := (mem_transversalInterFlat_iff hsup hdm (pointAt H₁ a)).mp hxV
    have hx₁ : pointAt H₁ a ∈ H₁.carrier := hx3.2
    have hcoord : pointCoord H₁ (pointAt H₁ a) hx₁ = a := pointCoord_pointAt H₁ a
    have hval := hagree (pointAt H₁ a) hx3.1 hx₁
    have h1 : sliceValueAt H₁ g₁ hx₁ =
        MvPolynomial.eval a (g₁ : MvPolynomial (Fin (d - 1)) F) := by
      unfold sliceValueAt
      rw [hcoord]
    have h2 : sliceValueAt H₁ g₂ hx₁ =
        MvPolynomial.eval a (g₂ : MvPolynomial (Fin (d - 1)) F) := by
      unfold sliceValueAt
      rw [hcoord]
    rw [hDp, map_sub, ← h1, ← h2, hval, sub_self]
  -- fiber bound: hyperplanes with a common trace contain a common (d-2)-flat
  have hfiber : ∀ Vt ∈ badSet.image traceFlat,
      (badSet.filter (fun H₃ => traceFlat H₃ = Vt)).card ≤
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by
    intro Vt hVt
    obtain ⟨H₀, hH₀mem, hH₀tr⟩ := Finset.mem_image.mp hVt
    have hsup₀ := hsup_of_mem H₀ hH₀mem
    set Vam : RS97KFlat F d ((d - 1) - 1) := transversalInterFlat hsup₀ hdm
      with hVam
    have hcontains : ∀ H₃ ∈ badSet.filter (fun H₃ => traceFlat H₃ = Vt),
        CarrierAffFlat.Contains Vam H₃ := by
      intro H₃ hH₃f
      obtain ⟨hH₃mem, hH₃tr⟩ := Finset.mem_filter.mp hH₃f
      have hsup₃ := hsup_of_mem H₃ hH₃mem
      intro y hy
      have hyH₁ : y ∈ H₁.carrier :=
        ((mem_transversalInterFlat_iff hsup₀ hdm y).mp hy).2
      set a : Fin (d - 1) → F := pointCoord H₁ y hyH₁ with ha
      have hya : pointAt H₁ a = y := pointAt_pointCoord H₁ hyH₁
      have haVt : a ∈ Vt.carrier := by
        rw [← hH₀tr, htraceFlat]
        simp only [dite_eq_left hsup₀]
        refine (mem_pullbackSubflat_iff H₁ _ _ a).mpr ?_
        rw [hya]
        exact hy
      have haH₃ : a ∈ (traceFlat H₃).carrier := by
        rw [hH₃tr]
        exact haVt
      rw [htraceFlat] at haH₃
      simp only [dite_eq_left hsup₃] at haH₃
      have hyV₃ : pointAt H₁ a ∈ (transversalInterFlat hsup₃ hdm).carrier :=
        (mem_pullbackSubflat_iff H₁ _ _ a).mp haH₃
      have hmem := ((mem_transversalInterFlat_iff hsup₃ hdm
        (pointAt H₁ a)).mp hyV₃).1
      rwa [hya] at hmem
    obtain ⟨Vsub, hVsub⟩ := exists_subflat_carrier_subset
      (by omega : (d - 2) - 1 ≤ (d - 1) - 1) Vam
    calc
      (badSet.filter (fun H₃ => traceFlat H₃ = Vt)).card ≤
          ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
            (fun H₃ => CarrierAffFlat.Contains Vam H₃)).card := by
            refine Finset.card_le_card ?_
            intro H₃ hH₃f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hcontains H₃ hH₃f
      _ = Fintype.card (CarrierAffFlat.Containing Vam (d - 1)) := by
            unfold CarrierAffFlat.Containing CarrierAffFlat.Contains
            exact (Fintype.card_subtype _).symm
      _ ≤ Fintype.card (CarrierAffFlat.Containing Vsub (d - 1)) :=
            card_containing_le_of_carrier_subset hVsub
      _ = Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) :=
            CarrierAffFlat.card_containing_eq_card_containing
              (by omega : (d - 2) - 1 ≤ d - 1) Vsub V₀
  -- assemble: count through the image and the vanishing-flat bound
  have hmain := Finset.card_le_mul_card_image_of_maps_to
    (f := traceFlat) (s := badSet)
    (t := (Finset.univ : Finset (RS97KFlat F (d - 1) ((d - 1) - 1))).filter
      (fun V : RS97KFlat F (d - 1) ((d - 1) - 1) =>
        ∀ a : Fin (d - 1) → F, a ∈ V.carrier →
          MvPolynomial.eval a Dp = 0))
    (fun H₃ hH₃ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact htrace_vanishing H₃ hH₃)
    (n := Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)))
    (fun Vt _hVt => by
      by_cases hVt : Vt ∈ badSet.image traceFlat
      · exact hfiber Vt hVt
      · have hempty : badSet.filter (fun H₃ => traceFlat H₃ = Vt) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro H₃ hH₃ heq
          exact hVt (Finset.mem_image.mpr ⟨H₃, hH₃, heq⟩)
        rw [hempty]
        simp)
  have hvancount :
      (((Finset.univ : Finset (RS97KFlat F (d - 1) ((d - 1) - 1))).filter
        (fun V : RS97KFlat F (d - 1) ((d - 1) - 1) =>
          ∀ a : Fin (d - 1) → F, a ∈ V.carrier →
            MvPolynomial.eval a Dp = 0)).card) ≤
        r * Fintype.card (LinFlat F (Fin (d - 1) → F) ((d - 1) - 1)) := by
    have hcount := card_vanishing_hyperplaneFlats_le (m := d - 1)
      (by omega : 1 ≤ d - 1) hx₀
    refine le_trans hcount ?_
    exact Nat.mul_le_mul_right _ hDp_deg
  calc
    badSet.card ≤
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) *
          (((Finset.univ : Finset (RS97KFlat F (d - 1) ((d - 1) - 1))).filter
            (fun V : RS97KFlat F (d - 1) ((d - 1) - 1) =>
              ∀ a : Fin (d - 1) → F, a ∈ V.carrier →
                MvPolynomial.eval a Dp = 0)).card) := hmain
    _ ≤ Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) *
          (r * Fintype.card (LinFlat F (Fin (d - 1) → F) ((d - 1) - 1))) :=
        Nat.mul_le_mul_left _ hvancount
    _ = r * Fintype.card (LinFlat F (Fin (d - 1) → F) ((d - 1) - 1)) *
          Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by ring

open scoped Classical in
/--
**Tight vanishing-flat count.**  A nonzero polynomial of total degree below
the field size vanishes identically on at most `totalDegree` hyperplane
flats: agreement with `0` on more flats would force `f = 0` via
`eq_of_eval_eq_on_flats`.  This removes the `#directions` factor of
`card_vanishing_hyperplaneFlats_le`.
-/
theorem card_vanishing_hyperplaneFlats_le_totalDegree {m : ℕ} (hm : 1 ≤ m)
    {f : MvPolynomial (Fin m) F} (hf : f ≠ 0)
    (hdeg : f.totalDegree < Fintype.card F) :
    ((Finset.univ : Finset (RS97KFlat F m (m - 1))).filter
        (fun V : RS97KFlat F m (m - 1) => ∀ a : Fin m → F, a ∈ V.carrier →
          MvPolynomial.eval a f = 0)).card ≤ f.totalDegree := by
  classical
  by_contra hcon
  refine hf (eq_of_eval_eq_on_flats hm le_rfl ?_ hdeg _
    (Nat.lt_of_not_le hcon) ?_)
  · simp
  · intro V hV x hx
    rw [map_zero]
    exact (Finset.mem_filter.mp hV).2 x hx

open scoped Classical in
/--
**Tight same-flat stitching count.**  For two distinct labels on the same
hyperplane, the number of hyperplanes transversal to it on which the two
labels agree at every common point is at most
`r * #(hyperplane flats containing a (d-2)-flat)`: the trace of each such
hyperplane on `H₁` is one of at most `r` vanishing hyperplane flats of the
label difference (the tight count, no `#directions` factor), and the fiber
over each trace is a family of hyperplanes through a common
`(d-2)`-dimensional flat, normalized to the reference `V₀` of equal core
dimension.  This tightens `stitchClaim3_sameFlat_card_le`, whose bound is
`≈ r·N_H` and hence vacuous for the flag graph.
-/
theorem stitchClaim3_sameFlat_card_le' {d r : ℕ} (hd : 4 ≤ d)
    (hq : r < Fintype.card F)
    {H₁ : RS97KFlat F d (d - 1)} {g₁ g₂ : RS97Encoding F (d - 1) r}
    (hne : g₁ ≠ g₂) (V₀ : RS97KFlat F d (d - 2)) :
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ : RS97KFlat F d (d - 1) =>
          ¬ (CarrierAffFlat.dir H₁).carrier ≤ (CarrierAffFlat.dir H₃).carrier ∧
          ∀ x : Fin d → F, x ∈ H₃.carrier →
            ∀ hx₁ : x ∈ H₁.carrier,
              sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₁ g₂ hx₁)).card ≤
      r * Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by
  classical
  set Dp : MvPolynomial (Fin (d - 1)) F :=
    (g₁ : MvPolynomial (Fin (d - 1)) F) - (g₂ : MvPolynomial (Fin (d - 1)) F)
    with hDp
  have hDp_deg : Dp.totalDegree ≤ r := by
    rw [hDp, sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le g₁.property ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact g₂.property
  -- a point of nonvanishing for the label difference
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin (d - 1) → F, MvPolynomial.eval x₀ Dp ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    apply Subtype.ext
    refine mvPolynomial_eq_of_eval_eq (lt_of_le_of_lt g₁.property hq)
      (lt_of_le_of_lt g₂.property hq) ?_
    intro x
    have hx := hcon x
    rw [hDp, map_sub, sub_eq_zero] at hx
    exact hx
  have : Nonempty (RS97KFlat F (d - 1) ((d - 1) - 1)) :=
    rs97KFlat_nonempty (by omega)
  have hdm : (d - 1) + (d - 1) = d + ((d - 1) - 1) := by omega
  -- the H₁-trace map of a transversal hyperplane
  set traceFlat : RS97KFlat F d (d - 1) → RS97KFlat F (d - 1) ((d - 1) - 1) :=
    fun H₃ =>
      if hsup : H₃.dir.carrier ⊔ H₁.dir.carrier = ⊤ then
        pullbackSubflat H₁ (transversalInterFlat hsup hdm)
          (fun y hy =>
            ((mem_transversalInterFlat_iff hsup hdm y).mp hy).2)
      else
        Classical.arbitrary _
    with htraceFlat
  set badSet : Finset (RS97KFlat F d (d - 1)) :=
    (Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H₃ : RS97KFlat F d (d - 1) =>
        ¬ (CarrierAffFlat.dir H₁).carrier ≤ (CarrierAffFlat.dir H₃).carrier ∧
        ∀ x : Fin d → F, x ∈ H₃.carrier →
          ∀ hx₁ : x ∈ H₁.carrier,
            sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₁ g₂ hx₁) with hbadSet
  have hsup_of_mem : ∀ H₃ ∈ badSet, H₃.dir.carrier ⊔ H₁.dir.carrier = ⊤ := by
    intro H₃ hH₃
    simp only [hbadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hH₃
    exact sup_eq_top_of_not_le_hyperplane (by omega) hH₃.1
  -- the trace of a bad hyperplane is a fully-vanishing hyperplane flat
  have htrace_vanishing : ∀ H₃ ∈ badSet,
      ∀ a : Fin (d - 1) → F, a ∈ (traceFlat H₃).carrier →
        MvPolynomial.eval a Dp = 0 := by
    intro H₃ hH₃ a ha
    have hsup := hsup_of_mem H₃ hH₃
    have hagree : ∀ x : Fin d → F, x ∈ H₃.carrier →
        ∀ hx₁ : x ∈ H₁.carrier,
          sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₁ g₂ hx₁ := by
      have hmem := hH₃
      simp only [hbadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.2
    rw [htraceFlat] at ha
    simp only [dite_eq_left hsup] at ha
    have hxV : pointAt H₁ a ∈ (transversalInterFlat hsup hdm).carrier :=
      (mem_pullbackSubflat_iff H₁ _ _ a).mp ha
    have hx3 := (mem_transversalInterFlat_iff hsup hdm (pointAt H₁ a)).mp hxV
    have hx₁ : pointAt H₁ a ∈ H₁.carrier := hx3.2
    have hcoord : pointCoord H₁ (pointAt H₁ a) hx₁ = a := pointCoord_pointAt H₁ a
    have hval := hagree (pointAt H₁ a) hx3.1 hx₁
    have h1 : sliceValueAt H₁ g₁ hx₁ =
        MvPolynomial.eval a (g₁ : MvPolynomial (Fin (d - 1)) F) := by
      unfold sliceValueAt
      rw [hcoord]
    have h2 : sliceValueAt H₁ g₂ hx₁ =
        MvPolynomial.eval a (g₂ : MvPolynomial (Fin (d - 1)) F) := by
      unfold sliceValueAt
      rw [hcoord]
    rw [hDp, map_sub, ← h1, ← h2, hval, sub_self]
  -- fiber bound: hyperplanes with a common trace contain a common (d-2)-flat
  have hfiber : ∀ Vt ∈ badSet.image traceFlat,
      (badSet.filter (fun H₃ => traceFlat H₃ = Vt)).card ≤
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) := by
    intro Vt hVt
    obtain ⟨H₀, hH₀mem, hH₀tr⟩ := Finset.mem_image.mp hVt
    have hsup₀ := hsup_of_mem H₀ hH₀mem
    set Vam : RS97KFlat F d ((d - 1) - 1) := transversalInterFlat hsup₀ hdm
      with hVam
    have hcontains : ∀ H₃ ∈ badSet.filter (fun H₃ => traceFlat H₃ = Vt),
        CarrierAffFlat.Contains Vam H₃ := by
      intro H₃ hH₃f
      obtain ⟨hH₃mem, hH₃tr⟩ := Finset.mem_filter.mp hH₃f
      have hsup₃ := hsup_of_mem H₃ hH₃mem
      intro y hy
      have hyH₁ : y ∈ H₁.carrier :=
        ((mem_transversalInterFlat_iff hsup₀ hdm y).mp hy).2
      set a : Fin (d - 1) → F := pointCoord H₁ y hyH₁ with ha
      have hya : pointAt H₁ a = y := pointAt_pointCoord H₁ hyH₁
      have haVt : a ∈ Vt.carrier := by
        rw [← hH₀tr, htraceFlat]
        simp only [dite_eq_left hsup₀]
        refine (mem_pullbackSubflat_iff H₁ _ _ a).mpr ?_
        rw [hya]
        exact hy
      have haH₃ : a ∈ (traceFlat H₃).carrier := by
        rw [hH₃tr]
        exact haVt
      rw [htraceFlat] at haH₃
      simp only [dite_eq_left hsup₃] at haH₃
      have hyV₃ : pointAt H₁ a ∈ (transversalInterFlat hsup₃ hdm).carrier :=
        (mem_pullbackSubflat_iff H₁ _ _ a).mp haH₃
      have hmem := ((mem_transversalInterFlat_iff hsup₃ hdm
        (pointAt H₁ a)).mp hyV₃).1
      rwa [hya] at hmem
    calc
      (badSet.filter (fun H₃ => traceFlat H₃ = Vt)).card ≤
          ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
            (fun H₃ => CarrierAffFlat.Contains Vam H₃)).card := by
            refine Finset.card_le_card ?_
            intro H₃ hH₃f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hcontains H₃ hH₃f
      _ = Fintype.card (CarrierAffFlat.Containing Vam (d - 1)) := by
            unfold CarrierAffFlat.Containing CarrierAffFlat.Contains
            exact (Fintype.card_subtype _).symm
      _ = Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) :=
            CarrierAffFlat.card_containing_eq_card_containing
              (by omega : (d - 1) - 1 ≤ d - 1) Vam V₀
  -- assemble: count through the image and the tight vanishing-flat bound
  have hmain := Finset.card_le_mul_card_image_of_maps_to
    (f := traceFlat) (s := badSet)
    (t := (Finset.univ : Finset (RS97KFlat F (d - 1) ((d - 1) - 1))).filter
      (fun V : RS97KFlat F (d - 1) ((d - 1) - 1) =>
        ∀ a : Fin (d - 1) → F, a ∈ V.carrier →
          MvPolynomial.eval a Dp = 0))
    (fun H₃ hH₃ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact htrace_vanishing H₃ hH₃)
    (n := Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)))
    (fun Vt _hVt => by
      by_cases hVt : Vt ∈ badSet.image traceFlat
      · exact hfiber Vt hVt
      · have hempty : badSet.filter (fun H₃ => traceFlat H₃ = Vt) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro H₃ hH₃ heq
          exact hVt (Finset.mem_image.mpr ⟨H₃, hH₃, heq⟩)
        rw [hempty]
        simp)
  have hDp_ne : Dp ≠ 0 := fun h => hx₀ (by rw [h, map_zero])
  have hvancount :
      (((Finset.univ : Finset (RS97KFlat F (d - 1) ((d - 1) - 1))).filter
        (fun V : RS97KFlat F (d - 1) ((d - 1) - 1) =>
          ∀ a : Fin (d - 1) → F, a ∈ V.carrier →
            MvPolynomial.eval a Dp = 0)).card) ≤ r :=
    le_trans (card_vanishing_hyperplaneFlats_le_totalDegree (m := d - 1)
      (by omega : 1 ≤ d - 1) hDp_ne (lt_of_le_of_lt hDp_deg hq)) hDp_deg
  calc
    badSet.card ≤
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) *
          (((Finset.univ : Finset (RS97KFlat F (d - 1) ((d - 1) - 1))).filter
            (fun V : RS97KFlat F (d - 1) ((d - 1) - 1) =>
              ∀ a : Fin (d - 1) → F, a ∈ V.carrier →
                MvPolynomial.eval a Dp = 0)).card) := hmain
    _ ≤ Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) * r :=
        Nat.mul_le_mul_left _ hvancount
    _ = r * Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) :=
        Nat.mul_comm _ _

/-! ### Thin-class trap counting -/

/--
**Thin-class fiber bound.**  Any set of contained-plane pairs whose members
all have first coordinate `P`, carry equal labels, and witness a label class
of size at most `t` injects into the label class of `P` via the second
projection; hence it has at most `t` elements.  Stated over an arbitrary
`Finset` with a membership hypothesis to stay independent of `Decidable`
instances.
-/
theorem card_le_of_subset_sameLabel_fiber {d k : ℕ} (H : RS97KFlat F d k)
    {L : Type*} [DecidableEq L] (lab : ContainedPlaneSet H → L) (t : ℕ)
    (P : ContainedPlaneSet H) (s : Finset (ContainedPlanePair H))
    (hmem : ∀ pq ∈ s, (lab pq.1 = lab pq.2 ∧
        ((Finset.univ : Finset (ContainedPlaneSet H)).filter
          (fun Q => lab Q = lab pq.1)).card ≤ t) ∧ pq.1 = P) :
    s.card ≤ t := by
  classical
  rcases Finset.eq_empty_or_nonempty s with hempty | ⟨pq₀, hpq₀⟩
  · simp [hempty]
  · obtain ⟨⟨_hlab₀, hclass₀⟩, hfst₀⟩ := hmem pq₀ hpq₀
    have hclassP : ((Finset.univ : Finset (ContainedPlaneSet H)).filter
        (fun Q => lab Q = lab P)).card ≤ t := by
      rw [← hfst₀]
      exact hclass₀
    have hsub : s ⊆ ((Finset.univ : Finset (ContainedPlaneSet H)).filter
        (fun Q => lab Q = lab P)).image (fun Q => (P, Q)) := by
      intro pq hpq
      obtain ⟨⟨hlab, _⟩, hfst⟩ := hmem pq hpq
      refine Finset.mem_image.mpr ⟨pq.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hfst]
        exact hlab.symm
      · rw [← hfst]
    calc s.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (ContainedPlaneSet H)).filter
            (fun Q => lab Q = lab P)).card := Finset.card_image_le
      _ ≤ t := hclassP

/--
**Thin-class trap counting, pure form.**
For any labeling of the planes contained in a `k`-flat, the ordered
same-label pairs whose label class has at most `t` members number at most
`t` times the number of contained planes.
-/
theorem card_sameLabel_smallClass_pairs_le {d k : ℕ} (H : RS97KFlat F d k)
    {L : Type*} [DecidableEq L] (lab : ContainedPlaneSet H → L) (t : ℕ) :
    ((Finset.univ : Finset (ContainedPlanePair H)).filter
      (fun pq : ContainedPlanePair H => lab pq.1 = lab pq.2 ∧
        ((Finset.univ : Finset (ContainedPlaneSet H)).filter
          (fun P => lab P = lab pq.1)).card ≤ t)).card ≤
      t * Fintype.card (ContainedPlaneSet H) := by
  classical
  have hbound := Finset.card_le_mul_card_image_of_maps_to
    (f := fun pq : ContainedPlanePair H => pq.1)
    (s := ((Finset.univ : Finset (ContainedPlanePair H)).filter
      (fun pq : ContainedPlanePair H => lab pq.1 = lab pq.2 ∧
        ((Finset.univ : Finset (ContainedPlaneSet H)).filter
          (fun P => lab P = lab pq.1)).card ≤ t)))
    (t := (Finset.univ : Finset (ContainedPlaneSet H)))
    (fun pq _ => Finset.mem_univ pq.1) t
    (fun P _ => card_le_of_subset_sameLabel_fiber H lab t P _ (by
      intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      exact hpq))
  simpa [Finset.card_univ] using hbound

/--
**Thin-class trap, conditional form.**  Conditioned on the
line-intersecting sampler, the probability that an ordered contained-plane
pair carries equal labels from a class of size at most `t` is at most
`t * (number of contained planes)` over the (constant) sampler size.
-/
theorem conditional_sameLabel_smallClass_le {d k : ℕ}
    [Nonempty (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k)]
    (H : RS97KFlat F d k) {L : Type*} [DecidableEq L]
    (lab : ContainedPlaneSet H → L) (t : ℕ) :
    conditionalEventProb (containedCoordinatePairSpace H)
      (fun pq : ContainedPlanePair H => lab pq.1 = lab pq.2 ∧
        ((Finset.univ : Finset (ContainedPlaneSet H)).filter
          (fun P => lab P = lab pq.1)).card ≤ t) ≤
      (t * Fintype.card (ContainedPlaneSet H) : ℝ) /
        (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
  classical
  have hmain := conditionalEventProb_le_card_div_card
    (containedCoordinatePairSpace H)
    (fun pq : ContainedPlanePair H => lab pq.1 = lab pq.2 ∧
      ((Finset.univ : Finset (ContainedPlaneSet H)).filter
        (fun P => lab P = lab pq.1)).card ≤ t)
    (t * Fintype.card (ContainedPlaneSet H))
    (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k))
    (fun s hs => by
      have hsub : s ⊆ ((Finset.univ : Finset (ContainedPlanePair H)).filter
          (fun pq : ContainedPlanePair H => lab pq.1 = lab pq.2 ∧
            ((Finset.univ : Finset (ContainedPlaneSet H)).filter
              (fun P => lab P = lab pq.1)).card ≤ t)) := by
        intro pq hpq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ pq, hs pq hpq⟩
      exact (Finset.card_le_card hsub).trans
        (card_sameLabel_smallClass_pairs_le H lab t))
    (fun s hs => by
      have hcoe : s.card =
          Fintype.card {pq : ContainedPlanePair H //
            containedCoordinatePairSpace H pq} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight hs)
      rw [hcoe]
      exact card_containedCoordinateLinePair_eq_globalLinePair H)
  exact_mod_cast hmain

/--
**Thin-class trap on the sampled-pair incidence space.**  Averaged over
all `k`-flats, the probability that a sampled contained-plane pair carries
equal labels from a class of size at most `t` is bounded by `t` times the
(constant) per-flat plane count over the (constant) sampler size.
-/
theorem eventProb_sigma_sameLabel_smallClass_le {d k : ℕ}
    [Nonempty (RS97KFlat F d k)]
    [Nonempty (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k)]
    {L : Type*} [DecidableEq L]
    (lab : ∀ H : RS97KFlat F d k, ContainedPlaneSet H → L) (t : ℕ) :
    Probability.eventProb (fun s : Σ H : RS97KFlat F d k,
        {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq} =>
      lab s.1 s.2.1.1 = lab s.1 s.2.1.2 ∧
        ((Finset.univ : Finset (ContainedPlaneSet s.1)).filter
          (fun P => lab s.1 P = lab s.1 s.2.1.1)).card ≤ t) ≤
      (t * Fintype.card (RS97PlaneSet F k) : ℝ) /
        (Fintype.card (RS97ThreeFlat.GlobalLineIntersectingPlanePair F k) : ℝ) := by
  classical
  have hkey : Probability.avg (fun H : RS97KFlat F d k =>
      conditionalEventProb (containedCoordinatePairSpace H)
        (fun pq : ContainedPlanePair H => lab H pq.1 = lab H pq.2 ∧
          ((Finset.univ : Finset (ContainedPlaneSet H)).filter
            (fun P => lab H P = lab H pq.1)).card ≤ t)) =
      Probability.eventProb (fun s : Σ H : RS97KFlat F d k,
          {pq : ContainedPlanePair H // containedCoordinatePairSpace H pq} =>
        lab s.1 s.2.1.1 = lab s.1 s.2.1.2 ∧
          ((Finset.univ : Finset (ContainedPlaneSet s.1)).filter
            (fun P => lab s.1 P = lab s.1 s.2.1.1)).card ≤ t) :=
    avg_conditional_eq_eventProb_sigma
      (E := fun H pq => lab H pq.1 = lab H pq.2 ∧
        ((Finset.univ : Finset (ContainedPlaneSet H)).filter
          (fun P => lab H P = lab H pq.1)).card ≤ t)
  rw [← hkey]
  apply avg_le_const
  intro H
  have hbound := conditional_sameLabel_smallClass_le H (lab H) t
  have hcardEq : Fintype.card (ContainedPlaneSet H) =
      Fintype.card (RS97PlaneSet F k) :=
    Fintype.card_congr (containedPlaneEquivLocal H)
  rwa [hcardEq] at hbound

/-! ### The flag agreement graph and its beta bound -/

/-! #### Node-agreement relation basics -/

/-- Node agreement is reflexive: slice values do not depend on the membership
proof. -/
lemma nodeAgree_refl {d k r : ℕ} (H : RS97KFlat F d k) (g : RS97Encoding F k r) :
    NodeAgree H H g g :=
  fun _x _hx₁ _hx₂ => rfl

/-- Node agreement is symmetric. -/
lemma nodeAgree_symm {d k r : ℕ} {H₁ H₂ : RS97KFlat F d k}
    {g₁ g₂ : RS97Encoding F k r} (h : NodeAgree H₁ H₂ g₁ g₂) :
    NodeAgree H₂ H₁ g₂ g₁ :=
  fun x hx₂ hx₁ => (h x hx₁ hx₂).symm

/-- Parallel distinct flats have disjoint carriers, so node agreement between
them is vacuous. -/
lemma nodeAgree_of_dir_eq_of_ne {d k r : ℕ} {H₁ H₂ : RS97KFlat F d k}
    (hdir : (CarrierAffFlat.dir H₁).carrier = (CarrierAffFlat.dir H₂).carrier)
    (hne : H₁ ≠ H₂) {g₁ g₂ : RS97Encoding F k r} :
    NodeAgree H₁ H₂ g₁ g₂ := by
  intro x hx₁ hx₂
  exact absurd (eq_of_dir_eq_of_common_point (LinFlat.ext hdir) hx₁ hx₂) hne

/-! #### The flag agreement graph -/

/-- **The flag agreement graph**: two distinct
hyperplane flags are adjacent when their slice labels agree at every common
point of the two hyperplanes.  Distinctness makes the graph loopless; for
parallel distinct hyperplanes the agreement is vacuous, so such flags are
always adjacent. -/
def flagAgree {d r : ℕ}
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (u v : HyperplaneFlag F d) : Prop :=
  u ≠ v ∧ NodeAgree u.1 v.1 (A u.1 u.2) (A v.1 v.2)

/-- The flag agreement graph is symmetric. -/
lemma flagAgree_symm {d r : ℕ}
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r) :
    PCP.Graph.GraphSymmetric (flagAgree A) :=
  fun _u _v huv => ⟨huv.1.symm, nodeAgree_symm huv.2⟩

/-- The flag agreement graph is loopless. -/
lemma flagAgree_loopless {d r : ℕ}
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r) :
    PCP.Graph.GraphAdjLoopless (flagAgree A) := by
  intro v hv
  rcases hv with h | h <;> exact h.1 rfl

/-! #### Counting parallel hyperplanes -/

open scoped Classical in
/-- Hyperplanes with a fixed direction are determined by their coset, so at
most `q` of them exist. -/
lemma card_filter_dir_carrier_eq_le {d : ℕ} (hd : 1 ≤ d)
    (H₀ : RS97KFlat F d (d - 1)) :
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H₃ => (CarrierAffFlat.dir H₃).carrier =
        (CarrierAffFlat.dir H₀).carrier)).card ≤ Fintype.card F := by
  classical
  set S := (Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
      (fun H₃ => (CarrierAffFlat.dir H₃).carrier =
        (CarrierAffFlat.dir H₀).carrier) with hSdef
  have hdir_of_mem : ∀ H₃ ∈ S,
      (CarrierAffFlat.dir H₃).carrier = (CarrierAffFlat.dir H₀).carrier :=
    fun H₃ h => (Finset.mem_filter.mp h).2
  have hcard : S.card ≤
      (Finset.univ :
        Finset ((Fin d → F) ⧸ (CarrierAffFlat.dir H₀).carrier)).card := by
    refine Finset.card_le_card_of_injOn
      (fun H₃ => Submodule.Quotient.mk (p := (CarrierAffFlat.dir H₀).carrier)
        (CarrierAffFlat.rep H₃))
      (fun _ _ => Finset.mem_univ _) ?_
    intro H₃ h₃ H₄ h₄ heq
    have hdiff : CarrierAffFlat.rep H₃ - CarrierAffFlat.rep H₄ ∈
        (CarrierAffFlat.dir H₀).carrier :=
      (Submodule.Quotient.eq _).mp heq
    have hdiff₄ : CarrierAffFlat.rep H₃ - CarrierAffFlat.rep H₄ ∈
        (CarrierAffFlat.dir H₄).carrier := by
      rw [hdir_of_mem H₄ h₄]
      exact hdiff
    have hmem : CarrierAffFlat.rep H₃ ∈ CarrierAffFlat.carrier H₄ := by
      have h := CarrierAffFlat.add_dir_mem_carrier (rep_mem_carrier H₄) hdiff₄
      have hx : CarrierAffFlat.rep H₄ +
          (CarrierAffFlat.rep H₃ - CarrierAffFlat.rep H₄) =
          CarrierAffFlat.rep H₃ := by abel
      rwa [hx] at h
    exact eq_of_dir_eq_of_common_point
      (LinFlat.ext ((hdir_of_mem H₃ h₃).trans (hdir_of_mem H₄ h₄).symm))
      (rep_mem_carrier H₃) hmem
  calc S.card ≤
      (Finset.univ :
        Finset ((Fin d → F) ⧸ (CarrierAffFlat.dir H₀).carrier)).card := hcard
    _ = Fintype.card ((Fin d → F) ⧸ (CarrierAffFlat.dir H₀).carrier) :=
      Finset.card_univ
    _ = Fintype.card F ^ (Module.finrank F (Fin d → F) - (d - 1)) :=
      CarrierAffFlat.quotient_card_eq_pow_finrank_sub (CarrierAffFlat.dir H₀)
    _ = Fintype.card F := by
      rw [Module.finrank_fin_fun]
      have h1 : d - (d - 1) = 1 := by omega
      rw [h1, pow_one]

/-! #### Common-neighbor case analysis -/

/-- A common agreement neighbor of two labels of one hyperplane is either parallel to it, or
transversal to it and forces the two labels to agree on the overlap. -/
lemma sameFlat_common_or {d r : ℕ} {H₁ H₃ : RS97KFlat F d (d - 1)}
    {g₁ g₂ g₃ : RS97Encoding F (d - 1) r}
    (h13 : NodeAgree H₁ H₃ g₁ g₃) (h32 : NodeAgree H₃ H₁ g₃ g₂) :
    (CarrierAffFlat.dir H₃).carrier = (CarrierAffFlat.dir H₁).carrier ∨
      (¬ (CarrierAffFlat.dir H₁).carrier ≤ (CarrierAffFlat.dir H₃).carrier ∧
        ∀ x : Fin d → F, x ∈ H₃.carrier → ∀ hx₁ : x ∈ H₁.carrier,
          sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₁ g₂ hx₁) := by
  by_cases hle : (CarrierAffFlat.dir H₁).carrier ≤ (CarrierAffFlat.dir H₃).carrier
  · left
    exact (Submodule.eq_of_le_of_finrank_le hle
      (le_of_eq ((CarrierAffFlat.dir H₃).finrank_eq.trans
        (CarrierAffFlat.dir H₁).finrank_eq.symm))).symm
  · right
    refine ⟨hle, fun x hx₃ hx₁ => ?_⟩
    exact (h13 x hx₁ hx₃).trans (h32 x hx₃ hx₁)

/-- A common agreement neighbor of two labels on non-parallel hyperplanes
either has direction containing the overlap direction or is transversal to
the overlap and forces the two labels to agree at every common point. -/
lemma diffDir_common_or {d r : ℕ} {H₁ H₂ H₃ : RS97KFlat F d (d - 1)}
    (hd2 : 2 ≤ d)
    (hne : (CarrierAffFlat.dir H₁).carrier ≠ (CarrierAffFlat.dir H₂).carrier)
    {g₁ g₂ g₃ : RS97Encoding F (d - 1) r}
    (h13 : NodeAgree H₁ H₃ g₁ g₃) (h32 : NodeAgree H₃ H₂ g₃ g₂) :
    (CarrierAffFlat.dir (hyperplaneInterFlat hd2 hne)).carrier ≤
        (CarrierAffFlat.dir H₃).carrier ∨
      (¬ (CarrierAffFlat.dir (hyperplaneInterFlat hd2 hne)).carrier ≤
          (CarrierAffFlat.dir H₃).carrier ∧
        ∀ x : Fin d → F, x ∈ H₃.carrier →
          ∀ hx₁ : x ∈ H₁.carrier, ∀ hx₂ : x ∈ H₂.carrier,
            sliceValueAt H₁ g₁ hx₁ = sliceValueAt H₂ g₂ hx₂) := by
  by_cases hle : (CarrierAffFlat.dir (hyperplaneInterFlat hd2 hne)).carrier ≤
      (CarrierAffFlat.dir H₃).carrier
  · exact Or.inl hle
  · exact Or.inr ⟨hle, fun x hx₃ hx₁ hx₂ => (h13 x hx₁ hx₃).trans (h32 x hx₃ hx₂)⟩

/-! #### The measure step -/

/-- If every common agreement neighbor's hyperplane lies in a finite set `S`,
the common-neighbor probability is at most `|S| / N_H` (constant-fiber flag
marginal). -/
lemma commonNeighborProb_flag_le_card_div {d r : ℕ}
    [Nonempty (RS97PlaneSet F (d - 1))]
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (u v : HyperplaneFlag F d) {S : Finset (RS97KFlat F d (d - 1))}
    (hS : ∀ w : HyperplaneFlag F d, flagAgree A u w → flagAgree A w v → w.1 ∈ S) :
    PCP.Graph.commonNeighborProb (flagAgree A) u v ≤
      (S.card : ℝ) / (Fintype.card (RS97KFlat F d (d - 1)) : ℝ) := by
  classical
  have hc : ∀ H : RS97KFlat F d (d - 1),
      Fintype.card (ContainedPlaneSet H) =
        Fintype.card (RS97PlaneSet F (d - 1)) :=
    fun H => Fintype.card_congr (containedPlaneEquivLocal H)
  have hc0 : 0 < Fintype.card (RS97PlaneSet F (d - 1)) := Fintype.card_pos
  have hmono : PCP.Graph.commonNeighborProb (flagAgree A) u v ≤
      Probability.eventProb (fun w : HyperplaneFlag F d => w.1 ∈ S) := by
    refine Probability.eventProb_mono ?_
    intro w hw
    exact hS w hw.1 hw.2
  rwa [eventProb_sigma_fst_mem hc hc0 S] at hmono

/-! #### The explicit beta bound -/

/-- Numerator of the flag graph non-transitivity bound: degenerate-direction
hyperplanes (`(q+1)·q` containing a fixed `(d-2)`-subspace, plus `q`
parallels) plus the two transversal stitching counts (the
different-hyperplane case against the `(d-3)`-dimensional reference `V₀`,
and the same-hyperplane case in the tight form of
`stitchClaim3_sameFlat_card_le'` against the `(d-2)`-dimensional reference
`V₀'`).

Magnitude estimate (`q := #F`, against `N_H ≈ q^d` hyperplane flats): the
four summands are
`(q+1)·q + q + r·#LinFlat(F^(d-2), d-3)·(q²+q+1) + r·(q+1)`
`≈ q² + q + r·q^(d-1) + r·q`,
so `flagBetaBound = O(r/q)·(1+o(1))` for `d ≥ 4` — in particular non-vacuous
(`< 1`) once `r ≪ q`. -/
def flagBetaBoundNum {d : ℕ} (r : ℕ) (V₀ : RS97KFlat F d ((d - 2) - 1))
    (V₀' : RS97KFlat F d (d - 2)) : ℕ :=
  (Fintype.card F + 1) * Fintype.card F
    + Fintype.card F
    + r * Fintype.card (LinFlat F (Fin (d - 2) → F) ((d - 2) - 1)) *
        Fintype.card (CarrierAffFlat.Containing V₀ (d - 1))
    + r * Fintype.card (CarrierAffFlat.Containing V₀' (d - 1))

/-- **The explicit flag graph beta bound**: the
fraction of hyperplanes that can host a common agreement neighbor of two
non-agreeing flags. -/
noncomputable def flagBetaBound (d r : ℕ) (V₀ : RS97KFlat F d ((d - 2) - 1))
    (V₀' : RS97KFlat F d (d - 2)) : ℝ :=
  (flagBetaBoundNum r V₀ V₀' : ℝ) / (Fintype.card (RS97KFlat F d (d - 1)) : ℝ)

/-- The flag beta bound is nonnegative. -/
lemma flagBetaBound_nonneg {d r : ℕ} (V₀ : RS97KFlat F d ((d - 2) - 1))
    (V₀' : RS97KFlat F d (d - 2)) :
    0 ≤ flagBetaBound d r V₀ V₀' := by
  unfold flagBetaBound
  positivity

/-! #### The two nonedge cases -/

open scoped Classical in
/-- **Same-hyperplane case.**  Two non-agreeing flags of one hyperplane have
common-neighbor mass at most the flag beta bound: a common agreement
neighbor is either parallel to the hyperplane (at most `q` flats) or
transversal and counted by the same-flat stitching count. -/
theorem flag_case_sameFlat {d r : ℕ} (hd : 4 ≤ d) (hq : r < Fintype.card F)
    [Nonempty (RS97PlaneSet F (d - 1))]
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (V₀ : RS97KFlat F d ((d - 2) - 1)) (V₀' : RS97KFlat F d (d - 2))
    (u v : HyperplaneFlag F d) (hflat : u.1 = v.1)
    (hnotagree : ¬ NodeAgree u.1 v.1 (A u.1 u.2) (A v.1 v.2)) :
    PCP.Graph.commonNeighborProb (flagAgree A) u v ≤ flagBetaBound d r V₀ V₀' := by
  classical
  set g₁ : RS97Encoding F (d - 1) r := A u.1 u.2 with hg₁
  set g₂ : RS97Encoding F (d - 1) r := A v.1 v.2 with hg₂
  rw [show v.1 = u.1 from hflat.symm] at hnotagree
  have hgne : g₁ ≠ g₂ := fun h => hnotagree (by rw [h]; exact nodeAgree_refl u.1 g₂)
  set S : Finset (RS97KFlat F d (d - 1)) :=
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ => (CarrierAffFlat.dir H₃).carrier =
          (CarrierAffFlat.dir u.1).carrier)) ∪
      ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ => ¬ (CarrierAffFlat.dir u.1).carrier ≤
            (CarrierAffFlat.dir H₃).carrier ∧
          ∀ x : Fin d → F, x ∈ H₃.carrier → ∀ hx₁ : x ∈ u.1.carrier,
            sliceValueAt u.1 g₁ hx₁ = sliceValueAt u.1 g₂ hx₁)) with hSdef
  have hS : ∀ w : HyperplaneFlag F d,
      flagAgree A u w → flagAgree A w v → w.1 ∈ S := by
    intro w hw1 hw2
    have h13 : NodeAgree u.1 w.1 g₁ (A w.1 w.2) := hw1.2
    have h32 : NodeAgree w.1 u.1 (A w.1 w.2) g₂ := by
      have h : NodeAgree w.1 v.1 (A w.1 w.2) g₂ := hw2.2
      rwa [show v.1 = u.1 from hflat.symm] at h
    rw [hSdef, Finset.mem_union]
    rcases sameFlat_common_or h13 h32 with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine (commonNeighborProb_flag_le_card_div A u v hS).trans ?_
  unfold flagBetaBound
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hnat : S.card ≤ flagBetaBoundNum r V₀ V₀' := by
    rw [hSdef]
    calc (((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
          (fun H₃ => (CarrierAffFlat.dir H₃).carrier =
            (CarrierAffFlat.dir u.1).carrier)) ∪
        ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
          (fun H₃ => ¬ (CarrierAffFlat.dir u.1).carrier ≤
              (CarrierAffFlat.dir H₃).carrier ∧
            ∀ x : Fin d → F, x ∈ H₃.carrier → ∀ hx₁ : x ∈ u.1.carrier,
              sliceValueAt u.1 g₁ hx₁ = sliceValueAt u.1 g₂ hx₁))).card ≤ _ + _ :=
        Finset.card_union_le _ _
      _ ≤ Fintype.card F +
          r * Fintype.card (CarrierAffFlat.Containing V₀' (d - 1)) :=
        Nat.add_le_add (card_filter_dir_carrier_eq_le (by omega) u.1)
          (stitchClaim3_sameFlat_card_le' (H₁ := u.1) hd hq hgne V₀')
      _ ≤ flagBetaBoundNum r V₀ V₀' := by
        unfold flagBetaBoundNum
        refine Nat.add_le_add_right ?_ _
        refine le_trans ?_ (Nat.le_add_right _ _)
        exact Nat.le_add_left _ _
  exact_mod_cast hnat

open scoped Classical in
/-- **Different-direction case.**  Two non-agreeing flags on non-parallel
hyperplanes have common-neighbor mass at most the flag beta bound: a common
agreement neighbor's direction either contains the `(d-2)`-dimensional
overlap direction (degenerate-direction count) or is transversal to the
overlap and forces both labels to agree at every common point (transversal
stitching count). -/
theorem flag_case_diffDir {d r : ℕ} (hd : 4 ≤ d)
    [Nonempty (RS97PlaneSet F (d - 1))]
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (V₀ : RS97KFlat F d ((d - 2) - 1)) (V₀' : RS97KFlat F d (d - 2))
    (u v : HyperplaneFlag F d)
    (hdirne : (CarrierAffFlat.dir u.1).carrier ≠ (CarrierAffFlat.dir v.1).carrier)
    (hnotagree : ¬ NodeAgree u.1 v.1 (A u.1 u.2) (A v.1 v.2)) :
    PCP.Graph.commonNeighborProb (flagAgree A) u v ≤ flagBetaBound d r V₀ V₀' := by
  classical
  have hd2 : 2 ≤ d := by omega
  set S : Finset (RS97KFlat F d (d - 1)) :=
    ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ => (CarrierAffFlat.dir (hyperplaneInterFlat hd2 hdirne)).carrier ≤
          (CarrierAffFlat.dir H₃).carrier)) ∪
      ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
        (fun H₃ => ¬ (CarrierAffFlat.dir (hyperplaneInterFlat hd2 hdirne)).carrier ≤
            (CarrierAffFlat.dir H₃).carrier ∧
          ∀ x : Fin d → F, x ∈ H₃.carrier →
            ∀ hx₁ : x ∈ u.1.carrier, ∀ hx₂ : x ∈ v.1.carrier,
              sliceValueAt u.1 (A u.1 u.2) hx₁ =
                sliceValueAt v.1 (A v.1 v.2) hx₂)) with hSdef
  have hS : ∀ w : HyperplaneFlag F d,
      flagAgree A u w → flagAgree A w v → w.1 ∈ S := by
    intro w hw1 hw2
    rw [hSdef, Finset.mem_union]
    rcases diffDir_common_or hd2 hdirne hw1.2 hw2.2 with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine (commonNeighborProb_flag_le_card_div A u v hS).trans ?_
  unfold flagBetaBound
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hnat : S.card ≤ flagBetaBoundNum r V₀ V₀' := by
    rw [hSdef]
    calc (((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
          (fun H₃ => (CarrierAffFlat.dir (hyperplaneInterFlat hd2 hdirne)).carrier ≤
            (CarrierAffFlat.dir H₃).carrier)) ∪
        ((Finset.univ : Finset (RS97KFlat F d (d - 1))).filter
          (fun H₃ => ¬ (CarrierAffFlat.dir (hyperplaneInterFlat hd2 hdirne)).carrier ≤
              (CarrierAffFlat.dir H₃).carrier ∧
            ∀ x : Fin d → F, x ∈ H₃.carrier →
              ∀ hx₁ : x ∈ u.1.carrier, ∀ hx₂ : x ∈ v.1.carrier,
                sliceValueAt u.1 (A u.1 u.2) hx₁ =
                  sliceValueAt v.1 (A v.1 v.2) hx₂))).card ≤ _ + _ :=
        Finset.card_union_le _ _
      _ ≤ (Fintype.card F + 1) * Fintype.card F +
          r * Fintype.card (LinFlat F (Fin (d - 2) → F) ((d - 2) - 1)) *
            Fintype.card (CarrierAffFlat.Containing V₀ (d - 1)) :=
        Nat.add_le_add
          (card_filter_dirContaining_le hd2
            ((CarrierAffFlat.dir (hyperplaneInterFlat hd2 hdirne)).finrank_eq))
          (stitchClaim3_transversal_card_le hd hdirne hnotagree V₀)
      _ ≤ flagBetaBoundNum r V₀ V₀' := by
        unfold flagBetaBoundNum
        refine le_trans ?_ (Nat.le_add_right _ _)
        exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  exact_mod_cast hnat

/-! #### The flag graph main theorem -/

/-- **Flag graph almost-transitivity at the explicit beta bound.**

For every pair of distinct non-adjacent flags, the common-neighbor mass is at
most `flagBetaBound d r V₀ V₀'`.  Stated as `PCP.Graph.AlmostTransitive` rather
than `BetaBoundLe` because the latter also quantifies over diagonal nonedges
`(u, u)`, where the common-neighbor mass is the full agreement neighborhood
of `u` and is not small.  The Lemma 2 partition theorem
`rs97_lemma2_componentPartition_parts_of_almostTransitive` takes exactly
this off-diagonal form (together with `flagAgree_symm`, `flagAgree_loopless`
and `flagBetaBound_nonneg`). -/
theorem flagAgree_almostTransitive {d r : ℕ} (hd : 4 ≤ d) (hq : r < Fintype.card F)
    [Nonempty (RS97PlaneSet F (d - 1))]
    (A : ∀ H : RS97KFlat F d (d - 1), ContainedPlaneSet H → RS97Encoding F (d - 1) r)
    (V₀ : RS97KFlat F d ((d - 2) - 1)) (V₀' : RS97KFlat F d (d - 2)) :
    PCP.Graph.AlmostTransitive (flagAgree A) (flagBetaBound d r V₀ V₀') := by
  intro u v huv hnotedge
  have hnotagree : ¬ NodeAgree u.1 v.1 (A u.1 u.2) (A v.1 v.2) :=
    fun h => hnotedge ⟨huv, h⟩
  by_cases hdir : (CarrierAffFlat.dir u.1).carrier = (CarrierAffFlat.dir v.1).carrier
  · by_cases hflat : u.1 = v.1
    · exact flag_case_sameFlat hd hq A V₀ V₀' u v hflat hnotagree
    · exact absurd (nodeAgree_of_dir_eq_of_ne hdir hflat) hnotagree
  · exact flag_case_diffDir hd A V₀ V₀' u v hdir hnotagree

end RS97KFlat

end

end
end PCP.RazSafra
