import Grassmann.NonExpanding.Weights

/-!
# The Grassmann consistency test: Fact D.1 and Theorem 1.3

This module formalizes the part of Dinur, Khot, Kindler, Minzer and Safra, *On Non-Optimally
Expanding Sets in Grassmann Graphs* (ECCC TR17-094) that concerns *labellings* rather than
sets: Hypothesis 1.1 (§1.1–§1.2), Fact D.1 and Theorem 1.3 (proved in Appendix D).

A labelling assigns to each `ℓ`-space `L` a linear function on `L`; the Grassmann test picks
`L, L'` with `dim(L ∩ L') = ℓ-1` and accepts when the two agree on `L ∩ L'`.  The
`δ`-consistency of `F` is the probability of acceptance.

Fact D.1 bounds the expansion of an arbitrary set directly by the spectral decomposition:
`Φ(S) ≥ 1/2 - δ/2`, from `λ_0 = 1`, `λ_i ≤ λ_1 ≤ 1/2` for `i ≥ 1`, and Parseval.  Theorem 1.3
then uses it, via an averaging argument over `b = ⌊ℓ/10⌋`-dimensional `B ⊆ V` and the
list-decoding theorem [KMS16, Theorem D.1], to show that consistency `δ > 1/2` forces agreement
with a single global linear function.

The docstrings below number the steps of the paper's proof of Theorem 1.3 as follows:
(1) set `ε = δ - 1/2` and `b = ⌊ℓ/10⌋`; (2) sampling `B` and then an edge of the slice
`S[B] = {L : B ⊆ L}` is the uniform edge distribution, so the consistency is the average of the
slice consistencies; (3) an averaging argument gives an `ε`-fraction of `B`'s whose slice
consistency is at least `1/2 + ε/2`; (4) for such `B`, partition `S[B]` by the restricted label
`F[L]|_B`; (5) Fact D.1 inside `S[B]` forces a part of density at least `ε`; (6) the labels of
these parts form an assignment `P` to `b`-spaces that agrees with `F` on an `ε²/2` fraction of
the pairs `B ⊆ L`, and [KMS16, Theorem D.1] turns it into a global linear function.

[KMS16, Theorem D.1] is a result of a different paper (Khot–Minzer–Safra, *On Independent
Sets, 2-to-2 Games and Grassmann Graphs*), which the paper cites and does not prove.
`theorem13` takes it as an explicit hypothesis `hKMS`; `theorem13_unconditional` in
`Grassmann.NonExpanding.Unconditional` discharges it from `UniqueGames.KMS.agreement_ellVsT`.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

/-! ### A double-counting exchange for biregular incidences

Steps 2 and 6 of the proof of Theorem 1.3 both need the same identity: for a biregular
incidence relation, averaging over the left vertices and then over their neighbours is the same
as averaging over the right vertices and then over theirs.  It is stated here in full generality
so that it applies both to the incidence "`B` of dimension `b` inside the edge `L ∩ L'`" and to
"`B ⊆ L`".
-/

/-- An average over a nonempty finite set is the sum divided by the count. -/
theorem avgOn_eq_div {alpha : Type*} [DecidableEq alpha] {s : Finset alpha} (f : alpha → ℝ)
    (hs : s.card ≠ 0) : Probability.avgOn s f = (∑ x ∈ s, f x) / (s.card : ℝ) := by
  unfold Probability.avgOn
  rw [dite_eq_right hs]

/-- **Biregular exchange of averages.**  If `R` and `Rt` are the two neighbourhood maps of an
incidence relation, each of constant degree `da` resp. `db`, then
`E_a E_{b ∈ R a} f = E_b E_{a ∈ Rt b} f`.  Both sides equal the sum of `f` over the incidence
pairs divided by their number, which is `|α|·da = |β|·db` by double counting. -/
theorem avg_avgOn_swap {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [DecidableEq alpha] [DecidableEq beta]
    (R : alpha → Finset beta) (Rt : beta → Finset alpha)
    (hmem : ∀ a b, b ∈ R a ↔ a ∈ Rt b)
    {da db : ℕ} (hda : ∀ a, (R a).card = da) (hdb : ∀ b, (Rt b).card = db)
    (hda0 : 0 < da) (hdb0 : 0 < db) (f : alpha → beta → ℝ) :
    Probability.avg (fun a => Probability.avgOn (R a) (fun b => f a b))
      = Probability.avg (fun b => Probability.avgOn (Rt b) (fun a => f a b)) := by
  classical
  have hswap : ∀ g : alpha → beta → ℝ,
      ∑ a, ∑ b ∈ R a, g a b = ∑ b, ∑ a ∈ Rt b, g a b := fun g =>
    Finset.sum_comm' (by intro x y; simp [hmem x y])
  have hcards : (Fintype.card alpha : ℝ) * da = (Fintype.card beta : ℝ) * db := by
    have h := hswap (fun _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hda, hdb, Finset.sum_const,
      Finset.card_univ] at h
    linarith [h]
  have hdaR : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hda0.ne'
  have hdbR : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdb0.ne'
  have hLa : ∀ a, Probability.avgOn (R a) (fun b => f a b) = (∑ b ∈ R a, f a b) / da := by
    intro a
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hda a]; exact hda0.ne'), hda a]
  have hRb : ∀ b, Probability.avgOn (Rt b) (fun a => f a b) = (∑ a ∈ Rt b, f a b) / db := by
    intro b
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hdb b]; exact hdb0.ne'), hdb b]
  unfold Probability.avg
  simp only [hLa, hRb, ← Finset.sum_div, div_div]
  rw [hswap f]
  congr 1
  linarith [hcards]

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section GrassmannTest

variable [Fintype V] [DecidableEq V]

/-- A labelling of `G(V, ℓ)` by linear functions (§1.1 of the paper): to each `ℓ`-space `L`
it assigns a linear functional on `L`. -/
def Labelling (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] : Type u :=
  ∀ L : GrVertex ell V, (L : Submodule F2 V) →ₗ[F2] F2

/-- The Grassmann test's verdict on the ordered pair `(L, L')`: whether `F L` and `F L'`
agree on `L ∩ L'`. -/
def testAccepts (F : Labelling ell V) (L L' : GrVertex ell V) : Prop :=
  ∀ v : V, v ∈ (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) →
    ∀ (hL : v ∈ (L : Submodule F2 V)) (hL' : v ∈ (L' : Submodule F2 V)),
      F L ⟨v, hL⟩ = F L' ⟨v, hL'⟩

open Classical in
/-- The consistency of `F` (§1.1 of the paper): the probability that the Grassmann test
accepts, i.e. that `F[L]` and `F[L']` agree on `L ∩ L'` for a uniformly random edge. -/
def consistency (ell : ℕ) (F : Labelling ell V) : ℝ :=
  Probability.avg fun L : GrVertex ell V =>
    Probability.avgOn (Finset.univ.filter (GrVertex.Adjacent L)) fun L' =>
      if testAccepts F L L' then 1 else 0

open Boolean
open Classical in
/-- The probability that `F` agrees with the restriction of a global linear function `H`. -/
def globalAgreement (ell : ℕ) (F : Labelling ell V) (H : V →ₗ[F2] F2) : ℝ :=
  grDensity (Finset.univ.filter fun L : GrVertex ell V =>
    ∀ (v : V) (hv : v ∈ (L : Submodule F2 V)), F L ⟨v, hv⟩ = H v)

open Boolean
open Classical in
/-- The consistency of `F` inside the slice above `B`: the acceptance probability of a
uniformly random edge `L ~ L'` with `B ≤ L` and `B ≤ L'`.  Since the slice `S[B]` is itself a
Grassmann graph (`grIntervalEquiv`), it is regular, so picking `L` in the slice and then a
slice-neighbour of `L` gives the uniform edge distribution of the slice. -/
def sliceConsistency (ell : ℕ) (F : Labelling ell V) (B : Submodule F2 V) : ℝ :=
  Probability.avgOn (grSlice ell B ⊤) fun L =>
    Probability.avgOn ((grSlice ell B ⊤).filter (GrVertex.Adjacent L)) fun L' =>
      if testAccepts F L L' then 1 else 0

/-- `L`'s label agrees on `B` with the candidate assignment `P`: `P v = F L v` for every
`v ∈ B ∩ L`.  It does not assume `B ≤ L`, so it can be used inside a `Finset.filter` without a
dependent proof term; it is the predicate of [KMS16, Theorem D.1] in `theorem13`'s `hKMS`. -/
def labelAgrees (F : Labelling ell V) {B : Submodule F2 V} (P : B →ₗ[F2] F2)
    (L : GrVertex ell V) : Prop :=
  ∀ (v : V) (hB : v ∈ B) (hL : v ∈ (L : Submodule F2 V)), P ⟨v, hB⟩ = F L ⟨v, hL⟩

open Boolean
open Classical in
/-- The density, inside the slice `S[B]`, of the `ℓ`-spaces whose label restricts to `P` on
`B`.  The proof of Theorem 1.3 partitions `S[B]` by this label; `exists_heavy_label` finds a
part of density at least `ε`. -/
def sliceLabelDensity (ell : ℕ) (F : Labelling ell V) {B : Submodule F2 V}
    (P : B →ₗ[F2] F2) : ℝ :=
  Probability.avgOn (grSlice ell B ⊤) fun L => if labelAgrees F P L then 1 else 0

omit [Fintype V] [DecidableEq V] in
/-- **The test refines the partition by class label.**  If the Grassmann test accepts the
edge `L ~ L'` and `B ≤ L ∩ L'`, then `L` and `L'` agree with exactly the same candidate
labels on `B`.  So an accepted edge of the slice never leaves its part, which is what lets
`factD1` bound the acceptance probability from above in step 5. -/
theorem labelAgrees_iff_of_testAccepts {F : Labelling ell V} {B : Submodule F2 V}
    (P : B →ₗ[F2] F2) {L L' : GrVertex ell V} (hacc : testAccepts F L L')
    (hB : B ≤ (L : Submodule F2 V) ⊓ (L' : Submodule F2 V)) :
    labelAgrees F P L ↔ labelAgrees F P L' := by
  have key : ∀ (v : V) (hv : v ∈ B), ∀ (hL : v ∈ (L : Submodule F2 V))
      (hL' : v ∈ (L' : Submodule F2 V)), F L ⟨v, hL⟩ = F L' ⟨v, hL'⟩ :=
    fun v hv hL hL' => hacc v (hB hv) hL hL'
  constructor
  · intro h v hv _
    exact (h v hv (hB hv).1).trans (key v hv (hB hv).1 (hB hv).2)
  · intro h v hv _
    exact (h v hv (hB hv).2).trans (key v hv (hB hv).1 (hB hv).2).symm

/-! ## Fact D.1 -/

/-- Fact D.1 of the paper: any set of density `δ` in `G(V, ℓ)` has expansion at least
`1/2 - δ/2`.

The proof follows the paper: `Φ(S) = 1 - ⟨F, A F⟩/δ` (equation (28)); expand `⟨F, A F⟩` in
the eigenbasis; `λ_0 = 1` contributes `δ²`, and every other `λ_i` is at most `λ_1 ≤ 1/2`
(Facts 2.14 and 2.15), so `⟨F, A F⟩ ≤ δ² + (‖F‖₂² - δ²)/2 = (δ² + δ)/2` by Parseval and
`‖F‖₂² = δ`. -/
theorem factD1 {m : ℕ} (hell : 2 ≤ ell) (hk : Module.finrank F2 V = ell + m)
    (hkl : 2 * ell ≤ Module.finrank F2 V)
    (hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {delta : ℝ} (S : Finset (GrVertex ell V)) (hS : grDensity S = delta)
    (hpos : 0 < delta) :
    1 / 2 - delta / 2 ≤ grExpansion m S := by
  classical
  have hm : 0 < m := by omega
  have hmu : grMu (grIndicator S) = delta := by rw [grMu_grIndicator, hS]
  have hnorm : grNormSq (grIndicator S) = delta := by rw [grNormSq_grIndicator, hS]
  -- `S` is nonempty, since its density is positive.
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hS
    simp only [grDensity, Finset.card_empty, Nat.cast_zero, zero_div] at hS
    exact absurd hS.symm (ne_of_gt hpos)
  -- Level decomposition, then the level-zero spectral bound.
  obtain ⟨Fc, hFc1, hFc2⟩ := exists_levelDecomposition (V := V) (ell := ell) (grIndicator S)
  have hform := adjacencyForm_le_levelZero (V := V) (ell := ell) hell hspec
    ⟨hFc1, hFc2⟩ hmu hnorm
  rw [grExpansion_eq_one_sub_adjacencyForm hk hm (by omega : 0 < ell) hSne, hS]
  -- `⟨F, A F⟩/δ ≤ (δ+1)/2`, so `1 - ⟨F, A F⟩/δ ≥ (1-δ)/2`.
  have hdiv : ⟪grIndicator S, grOperator (grIndicator S)⟫ / delta ≤ (delta + 1) / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [hform]
  linarith [hdiv]



/-- The class label of `L` over a subspace `B ≤ L`: the restriction of `F L` to `B`.
Step 4 of the proof of Theorem 1.3 partitions the slice `S[B]` by this label. -/
def restrictLabel (F : Labelling ell V) {B : Submodule F2 V} (L : GrVertex ell V)
    (hBL : B ≤ (L : Submodule F2 V)) : B →ₗ[F2] F2 :=
  (F L).comp (Submodule.inclusion hBL)

omit [Fintype V] [DecidableEq V] in
/-- **The test refines the partition.**  If `F L` and `F L'` agree on `L ∩ L'` (the test
accepts the edge `L ~ L'`), then `L` and `L'` carry the same class label over any
`B ≤ L ∩ L'`.  So an accepted edge never leaves its class (`classOf_eq_of_testAccepts`). -/
theorem restrictLabel_eq_of_agree (F : Labelling ell V) {B : Submodule F2 V}
    {L L' : GrVertex ell V} (hBL : B ≤ (L : Submodule F2 V))
    (hBL' : B ≤ (L' : Submodule F2 V))
    (hB : B ≤ (L : Submodule F2 V) ⊓ (L' : Submodule F2 V))
    (hagree : ∀ v : V, v ∈ (L : Submodule F2 V) ⊓ (L' : Submodule F2 V) →
      ∀ (hL : v ∈ (L : Submodule F2 V)) (hL' : v ∈ (L' : Submodule F2 V)),
        F L ⟨v, hL⟩ = F L' ⟨v, hL'⟩) :
    restrictLabel F L hBL = restrictLabel F L' hBL' := by
  ext v
  exact hagree (v : V) (hB v.2) _ _

open Boolean
open Classical in
/-- The class of `L` over `B`: `F L` restricted to `B` when `B ≤ L`, and the zero
functional otherwise (the value off the slice `S[B]` is never used).  Step 4 of the proof of
Theorem 1.3 partitions `S[B]` into the fibres of this map. -/
def classOf (F : Labelling ell V) (B : Submodule F2 V) (L : GrVertex ell V) :
    B →ₗ[F2] F2 :=
  if h : B ≤ (L : Submodule F2 V) then restrictLabel F L h else 0

omit [Fintype V] [DecidableEq V] in
/-- Inside the slice, agreeing with `P` on `B` is exactly carrying the class `P`. -/
theorem labelAgrees_iff_classOf (F : Labelling ell V) {B : Submodule F2 V}
    (P : B →ₗ[F2] F2) {L : GrVertex ell V} (hBL : B ≤ (L : Submodule F2 V)) :
    labelAgrees F P L ↔ classOf F B L = P := by
  classical
  rw [classOf, dite_eq_left hBL]
  constructor
  · intro h
    ext v
    exact (h (v : V) v.2 (hBL v.2)).symm
  · intro h v hB _
    rw [← h]
    rfl

omit [Fintype V] [DecidableEq V] in
/-- **An accepted edge of the slice stays inside its class.**  This is
`restrictLabel_eq_of_agree` read through `classOf`, and it is the hypothesis
`exists_heavy_class_core` calls `hrefine`. -/
theorem classOf_eq_of_testAccepts (F : Labelling ell V) {B : Submodule F2 V}
    {L L' : GrVertex ell V} (hacc : testAccepts F L L')
    (hBL : B ≤ (L : Submodule F2 V)) (hBL' : B ≤ (L' : Submodule F2 V)) :
    classOf F B L' = classOf F B L := by
  classical
  rw [classOf, classOf, dite_eq_left hBL, dite_eq_left hBL']
  exact (restrictLabel_eq_of_agree F hBL hBL' (le_inf hBL hBL') hacc).symm

omit [Fintype V] [DecidableEq V] in
/-- **Edge counts transport along an adjacency-preserving equivalence.**  The number of
ordered edges inside a set is unchanged when the set is moved across an equivalence that
preserves adjacency.  Applied to `grIntervalEquiv` (with `grIntervalEquiv_adjacent_iff`), this
lets `factD1_retention` be used inside `S[B] ≅ G(intervalAmbient B ⊤, ℓ-b)` rather than in
`G(V, ℓ)`. -/
theorem sum_card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (Ra : α → α → Prop) [DecidableRel Ra]
    (Rb : β → β → Prop) [DecidableRel Rb]
    (hR : ∀ x y, Rb (e x) (e y) ↔ Ra x y) (S : Finset α) :
    ∑ y ∈ S.image e, ((S.image e).filter (Rb y)).card
      = ∑ x ∈ S, (S.filter (Ra x)).card := by
  rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.filter_image, Finset.card_image_of_injective _ e.injective]
  congr 1
  ext y
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact hR x y

/-- **Fact D.1 in retention form.**  A set of density `δ` retains at most a `1/2 + δ/2`
fraction of the edges leaving its vertices.  This is `factD1` read through
`grExpansion = 1 - grInsideMass`, the form used in step 5 of the proof of Theorem 1.3. -/
theorem factD1_retention {m : ℕ} (hell : 2 ≤ ell) (hk : Module.finrank F2 V = ell + m)
    (hkl : 2 * ell ≤ Module.finrank F2 V)
    (hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {delta : ℝ} (S : Finset (GrVertex ell V)) (hS : grDensity S = delta)
    (hpos : 0 < delta) :
    grInsideMass m S ≤ 1 / 2 + delta / 2 := by
  have h := factD1 hell hk hkl hspec S hS hpos
  rw [grExpansion] at h
  linarith

omit [Fintype V] [DecidableEq V] in
/-- **Summing the retention bound over a partition.**  If the parts have densities `d_c`
summing to `1` and each retains at most a `1/2 + d_c/2` fraction of its edges, then a random
edge stays inside its own part with probability at most `1/2 + (1/2)∑ d_c²`.  Together with
`exists_heavy_part` this is what forces a heavy part. -/
theorem retention_sum_bound {ι : Type*} [Fintype ι] (d r : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i = 1) (hr : ∀ i, r i ≤ 1 / 2 + d i / 2) :
    ∑ i, d i * r i ≤ 1 / 2 + (1 / 2) * ∑ i, d i ^ 2 := by
  have hstep : ∀ i, d i * r i ≤ (1 / 2) * d i + (1 / 2) * d i ^ 2 := by
    intro i
    nlinarith [hd i, hr i]
  calc ∑ i, d i * r i ≤ ∑ i, ((1 / 2) * d i + (1 / 2) * d i ^ 2) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = (1 / 2) * (∑ i, d i) + (1 / 2) * ∑ i, d i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 / 2 + (1 / 2) * ∑ i, d i ^ 2 := by rw [hsum]; ring

/-- **Fact D.1 as an edge count.**  A set retains at most `(1/2 + δ/2)` of the `deg·|S|`
ordered edges leaving its vertices.  The empty set is included: both sides vanish. -/
theorem factD1_retention_count {m : ℕ} (hell : 2 ≤ ell) (hk : Module.finrank F2 V = ell + m)
    (hkl : 2 * ell ≤ Module.finrank F2 V)
    (hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V) (hm : 0 < m)
    (S : Finset (GrVertex ell V)) :
    (grInsideCount S : ℝ)
      ≤ (1 / 2 + grDensity S / 2) * ((grDegree ell m : ℝ) * (S.card : ℝ)) := by
  classical
  have hNpos : 0 < Fintype.card (GrVertex ell V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  have hNR : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by exact_mod_cast hNpos
  have hDR : (0 : ℝ) < (grDegree ell m : ℝ) := by
    exact_mod_cast grDegree_pos (by omega) hm
  rcases Finset.eq_empty_or_nonempty S with he | hne
  · rw [he]
    simp
  · have hcpos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hdpos : 0 < grDensity S := div_pos hcpos hNR
    have hmass := factD1_retention hell hk hkl hspec S rfl hdpos
    rw [grInsideMass, div_le_iff₀ (by positivity)] at hmass
    exact hmass

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Fact D.1 inside a slice.**  A subset `S` of the slice `S[A]` retains at most a
`1/2 + (|S|/|S[A]|)/2` fraction of the slice edges leaving its vertices.  Transport `S` to
`G(intervalAmbient A ⊤, t)` with `grIntervalImage`, where `factD1_retention_count` applies,
and pull the edge count and the cardinality back with `grInsideCount_grIntervalImage` and
`card_grIntervalImage`. -/
theorem factD1_retention_count_slice {A : Submodule F2 V} {a t m : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) (ht : 2 ≤ t) (hm : 0 < m)
    (hkk : Module.finrank F2 (intervalAmbient A (⊤ : Submodule F2 V)) = t + m)
    (hkl : 2 * t ≤ Module.finrank F2 (intervalAmbient A (⊤ : Submodule F2 V)))
    (hsp : 7 * t ^ 2 + 1 ≤ Module.finrank F2 (intervalAmbient A (⊤ : Submodule F2 V)))
    {S : Finset (GrVertex ell V)} (hSsub : S ⊆ grSlice ell A (⊤ : Submodule F2 V)) :
    (grInsideCount S : ℝ)
      ≤ (1 / 2 + (S.card : ℝ)
            / ((grSlice ell A (⊤ : Submodule F2 V)).card : ℝ) / 2)
        * ((grDegree t m : ℝ) * (S.card : ℝ)) := by
  have himg := factD1_retention_count (V := intervalAmbient A (⊤ : Submodule F2 V)) (ell := t)
    ht hkk hkl hsp hm (grIntervalImage (le_top : A ≤ ⊤) ha hell S)
  rw [grInsideCount_grIntervalImage le_top ha hell (by omega) hSsub,
    card_grIntervalImage le_top ha hell hSsub] at himg
  have hdens : grDensity (grIntervalImage (le_top : A ≤ ⊤) ha hell S)
      = (S.card : ℝ) / ((grSlice ell A (⊤ : Submodule F2 V)).card : ℝ) := by
    rw [grDensity, card_grIntervalImage le_top ha hell hSsub,
      card_grSlice_eq_card_grVertex (le_top : A ≤ ⊤) ha hell]
  rwa [hdens] at himg

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **The classes' internal edges, counted vertex by vertex.**  Summing each class's internal
ordered-edge count over a vertex set `T` is the same as counting, for every vertex of `T`, the
neighbours in `T` that share its class. -/
theorem sum_grInsideCount_classes {iota : Type*} [Fintype iota] [DecidableEq iota]
    (T : Finset (GrVertex ell V)) (cls : GrVertex ell V → iota) :
    ∑ c : iota, grInsideCount (T.filter fun L => cls L = c)
      = ∑ L ∈ T, ((T.filter (GrVertex.Adjacent L)).filter fun L' => cls L' = cls L).card := by
  classical
  have hpart : ∀ c : iota, grInsideCount (T.filter fun L => cls L = c)
      = ∑ L ∈ T.filter (fun L => cls L = c),
          ((T.filter (GrVertex.Adjacent L)).filter fun L' => cls L' = cls L).card := by
    intro c
    rw [grInsideCount]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hc : cls L = c := (Finset.mem_filter.mp hL).2
    rw [hc, Finset.filter_filter, Finset.filter_filter]
    congr 1
    ext L'
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact and_comm
  simp only [hpart]
  exact Finset.sum_fiberwise T cls _

/-! ### Two combinatorial steps of the proof of Theorem 1.3

The proof averages the consistency over `b`-spaces `B`; on an `ε`-fraction of them the test
still passes with probability `≥ 1/2 + ε/2`; inside such an `S[B] ≅ G(W, ℓ-b)` the partition by
the restricted label must have a heavy part, since by `factD1` a light part cannot retain enough
edges.  This section proves the edge-sampling count and the two arithmetic steps.
-/

omit [DecidableEq V] in
/-- **The edge-sampling count.**  Every edge `L ~ L'` of `G(V, ℓ)` contains exactly
`[ℓ-1, b]` subspaces of dimension `b` inside `L ∩ L'`, a number independent of the edge.
This makes "pick `B` of dimension `b`, then an edge above `B`" the uniform edge distribution
(step 2 of the proof of Theorem 1.3). -/
theorem card_subVertices_inf_adjacent {L L' : GrVertex ell V}
    (hadj : GrVertex.Adjacent L L') (b : ℕ) :
    (subVertices b (⟨(L : Submodule F2 V) ⊓ (L' : Submodule F2 V), hadj⟩ :
        GrVertex (ell - 1) V)).card = gauss2 (ell - 1) b :=
  card_subVertices b _

/-- **Step 3 of the proof of Theorem 1.3, arithmetic part.**  A quantity averaging at least
`1/2 + ε`, bounded by `1`, exceeds `1/2 + ε/2` on at least an `ε`-fraction: if `p` is that
fraction then splitting the average gives `E ≤ p + (1-p)(1/2 + ε/2)`, whence `ε ≤ p`. -/
theorem markov_half_step (p eps EX : ℝ) (h0 : 0 ≤ p) (heps : 0 < eps)
    (havg : 1 / 2 + eps ≤ EX)
    (hsplit : EX ≤ p * 1 + (1 - p) * (1 / 2 + eps / 2)) : eps ≤ p := by
  nlinarith [havg, hsplit, heps, h0]

/-- **Step 5 of the proof of Theorem 1.3, arithmetic part.**  A partition whose densities
have `∑ dᵢ² ≥ ε` has a part of density `≥ ε`, since `∑ dᵢ² ≤ (max dᵢ)·∑ dᵢ = max dᵢ`.  The
bound `∑ dᵢ² ≥ ε` comes from `factD1`: each part `c` retains at most a `1/2 + d_c/2` fraction
of its edges, so a random edge stays inside its part with probability at most
`1/2 + (1/2)∑ d_c²`, and the test's success probability `1/2 + ε/2` is a lower bound for it. -/
theorem exists_heavy_part {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i = 1) (eps : ℝ) (hsq : eps ≤ ∑ i, d i ^ 2) :
    ∃ i, eps ≤ d i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, -, hi0⟩ : ∃ i ∈ Finset.univ, 0 < d i := by
    by_contra h
    push Not at h
    have hnp : ∑ i, d i ≤ 0 := Finset.sum_nonpos fun i _ => h i (Finset.mem_univ i)
    linarith [hsum]
  have hlt : ∑ i, d i ^ 2 < ∑ i, eps * d i :=
    Finset.sum_lt_sum (fun i _ => by nlinarith [hd i, hcon i])
      ⟨i0, Finset.mem_univ _, by nlinarith [hcon i0, hi0]⟩
  rw [← Finset.mul_sum, hsum, mul_one] at hlt
  linarith

open Boolean
open Classical in
omit [Fintype V] [DecidableEq V] in
/-- **The combinatorial core of steps 4 and 5 of the proof of Theorem 1.3.**  On a vertex set
`T` whose induced graph is `D`-regular, let `cls` be a labelling that every accepted edge
preserves, and suppose each class retains at most a `1/2 + d_c/2` fraction of the edges leaving
it (Fact D.1 inside the slice).  Then the acceptance probability is at most
`1/2 + (1/2)∑ d_c²`, so an acceptance probability of `1/2 + ε/2` forces a class of density at
least `ε`. -/
theorem exists_heavy_class_core {iota : Type*} [Fintype iota] [DecidableEq iota]
    (T : Finset (GrVertex ell V)) (hT : 0 < T.card) {D : ℕ} (hD : 0 < D)
    (cls : GrVertex ell V → iota) (acc : GrVertex ell V → GrVertex ell V → Prop)
    (hrefine : ∀ L ∈ T, ∀ L' ∈ T, GrVertex.Adjacent L L' → acc L L' → cls L' = cls L)
    (hret : ∀ c : iota, (grInsideCount (T.filter fun L => cls L = c) : ℝ)
      ≤ (1 / 2 + ((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ) / 2)
          * ((D : ℝ) * ((T.filter fun L => cls L = c).card : ℝ)))
    {eps : ℝ}
    (hacc : 1 / 2 + eps / 2
      ≤ (∑ L ∈ T, ∑ L' ∈ T.filter (GrVertex.Adjacent L),
            (if acc L L' then (1 : ℝ) else 0)) / ((T.card : ℝ) * (D : ℝ))) :
    ∃ c : iota, eps ≤ ((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ) := by
  classical
  have hTR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hcardsum : (∑ c : iota, ((T.filter fun L => cls L = c).card : ℝ)) = (T.card : ℝ) := by
    have h : ∑ c : iota, (T.filter fun L => cls L = c).card = T.card := by
      simpa only [Finset.card_eq_sum_ones] using
        Finset.sum_fiberwise T cls (fun _ => (1 : ℕ))
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) h
  -- An accepted edge stays inside its class, so acceptance is at most same-class incidence.
  have hedge : ∀ L ∈ T,
      (∑ L' ∈ T.filter (GrVertex.Adjacent L), (if acc L L' then (1 : ℝ) else 0))
        ≤ (((T.filter (GrVertex.Adjacent L)).filter fun L' => cls L' = cls L).card : ℝ) := by
    intro L hL
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun L' hL' => ?_
    have hL'T : L' ∈ T := (Finset.mem_filter.mp hL').1
    have hadj : GrVertex.Adjacent L L' := (Finset.mem_filter.mp hL').2
    by_cases hacc' : acc L L'
    · rw [ite_eq_left hacc', ite_eq_left (hrefine L hL L' hL'T hadj hacc')]
    · rw [ite_eq_right hacc']
      split_ifs <;> norm_num
  have hsumedge : (∑ L ∈ T, ∑ L' ∈ T.filter (GrVertex.Adjacent L),
        (if acc L L' then (1 : ℝ) else 0))
      ≤ ∑ c : iota, (grInsideCount (T.filter fun L => cls L = c) : ℝ) := by
    have hfib : (∑ c : iota, (grInsideCount (T.filter fun L => cls L = c) : ℝ))
        = ∑ L ∈ T, (((T.filter (GrVertex.Adjacent L)).filter
            fun L' => cls L' = cls L).card : ℝ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (sum_grInsideCount_classes T cls)
    rw [hfib]
    exact Finset.sum_le_sum hedge
  -- Each class retains at most `1/2 + d_c/2`; summing gives `1/2 + (1/2)∑ d_c²`.
  have hsum1 : (∑ c : iota, ((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) = 1 := by
    rw [← Finset.sum_div, hcardsum, div_self hTR.ne']
  have hkey : ∀ c : iota,
      (1 / 2 + ((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ) / 2)
          * ((D : ℝ) * ((T.filter fun L => cls L = c).card : ℝ))
        = ((T.card : ℝ) * (D : ℝ))
            * ((1 / 2) * (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)))
          + ((T.card : ℝ) * (D : ℝ))
            * ((1 / 2) * (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2) := by
    intro c
    field_simp
  have hret' : (∑ c : iota, (grInsideCount (T.filter fun L => cls L = c) : ℝ))
      ≤ ((T.card : ℝ) * (D : ℝ))
          * (1 / 2 + (1 / 2) * ∑ c : iota,
              (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2) := by
    calc (∑ c : iota, (grInsideCount (T.filter fun L => cls L = c) : ℝ))
        ≤ ∑ c : iota, (1 / 2 + ((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ) / 2)
            * ((D : ℝ) * ((T.filter fun L => cls L = c).card : ℝ)) :=
          Finset.sum_le_sum fun c _ => hret c
      _ = (∑ c : iota, ((T.card : ℝ) * (D : ℝ))
            * ((1 / 2) * (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ))))
          + ∑ c : iota, ((T.card : ℝ) * (D : ℝ))
            * ((1 / 2) * (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => hkey c
      _ = ((T.card : ℝ) * (D : ℝ)) * ((1 / 2)
            * ∑ c : iota, ((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ))
          + ((T.card : ℝ) * (D : ℝ)) * ((1 / 2)
            * ∑ c : iota, (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ((T.card : ℝ) * (D : ℝ))
            * (1 / 2 + (1 / 2) * ∑ c : iota,
                (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2) := by
          rw [hsum1]
          ring
  have hQ : 1 / 2 + eps / 2
      ≤ 1 / 2 + (1 / 2) * ∑ c : iota,
          (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2 := by
    refine le_trans hacc ?_
    rw [div_le_iff₀ (by positivity)]
    calc (∑ L ∈ T, ∑ L' ∈ T.filter (GrVertex.Adjacent L),
            (if acc L L' then (1 : ℝ) else 0))
        ≤ ∑ c : iota, (grInsideCount (T.filter fun L => cls L = c) : ℝ) := hsumedge
      _ ≤ ((T.card : ℝ) * (D : ℝ))
            * (1 / 2 + (1 / 2) * ∑ c : iota,
                (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2) := hret'
      _ = (1 / 2 + (1 / 2) * ∑ c : iota,
              (((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ)) ^ 2)
            * ((T.card : ℝ) * (D : ℝ)) := by ring
  exact exists_heavy_part
    (fun c => ((T.filter fun L => cls L = c).card : ℝ) / (T.card : ℝ))
    (fun c => by positivity) hsum1 eps (by linarith [hQ])

omit [DecidableEq V] in
/-- **The `B ⊆ L` incidence of `G(V, ℓ)` is biregular.**  Each `ℓ`-space contains `[ℓ b]`
subspaces of dimension `b`, and each `b`-space lies in `[k-b, ℓ-b]` of the `ℓ`-spaces.  So
averaging over `L` and then over `B ⊆ L` is the same as averaging over `B` and then over the
slice `S[B]`.  Step 6 of the proof of Theorem 1.3 uses this to rewrite the agreement probability
in the form of `hKMS`. -/
theorem avg_subVertices_swap {b : ℕ} (hb : b ≤ ell) (hell : ell ≤ Module.finrank F2 V)
    (f : GrVertex ell V → GrVertex b V → ℝ) :
    Probability.avg (fun L : GrVertex ell V => Probability.avgOn (subVertices b L) fun B => f L B)
      = Probability.avg fun B : GrVertex b V =>
          Probability.avgOn (grSlice ell (B : Submodule F2 V) ⊤) fun L => f L B := by
  classical
  refine avg_avgOn_swap (da := gauss2 ell b)
    (db := gauss2 (Module.finrank F2 V - b) (ell - b))
    (fun L => subVertices b L) (fun B => grSlice ell (B : Submodule F2 V) ⊤)
    (fun L B => ?_) (fun L => card_subVertices b L) (fun B => ?_)
    (gauss2_pos hb) (gauss2_pos (by omega)) f
  · rw [mem_subVertices, mem_grSlice]
    exact ⟨fun h => ⟨h, le_top⟩, fun h => h.1⟩
  · have h := card_grSlice_eq_gauss2 (le_top : (B : Submodule F2 V) ≤ ⊤) (t := ell)
      (by rw [B.2]; omega)
    rwa [B.2, finrank_top] at h

/-- **Step 3 of the proof of Theorem 1.3.**  A quantity bounded by `1` whose average is at
least `1/2 + ε` is at least `1/2 + ε/2` on a set of density at least `ε`. -/
theorem exists_good_set_density {beta : Type*} [Fintype beta] [DecidableEq beta]
    (h : beta → ℝ) (h1 : ∀ x, h x ≤ 1)
    (eps : ℝ) (heps : 0 < eps) (havg : 1 / 2 + eps ≤ Probability.avg h) :
    eps ≤ ((Finset.univ.filter fun x => 1 / 2 + eps / 2 ≤ h x).card : ℝ)
            / (Fintype.card beta : ℝ) := by
  classical
  set G := Finset.univ.filter fun x => 1 / 2 + eps / 2 ≤ h x with hGdef
  set Gc := Finset.univ.filter fun x => ¬ (1 / 2 + eps / 2 ≤ h x) with hGcdef
  have hNpos : 0 < Fintype.card beta := by
    by_contra hcon
    have hz : Fintype.card beta = 0 := by omega
    have : IsEmpty beta := Fintype.card_eq_zero_iff.mp hz
    have havg0 : Probability.avg h = 0 := by simp [Probability.avg, Finset.univ_eq_empty]
    rw [havg0] at havg
    linarith
  have hNR : (0 : ℝ) < (Fintype.card beta : ℝ) := by exact_mod_cast hNpos
  have hcards : G.card + Gc.card = Fintype.card beta := by
    rw [hGdef, hGcdef, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsumG : ∑ x ∈ G, h x ≤ (G.card : ℝ) := by
    calc ∑ x ∈ G, h x ≤ ∑ _x ∈ G, (1 : ℝ) := Finset.sum_le_sum fun x _ => h1 x
      _ = (G.card : ℝ) := by simp
  have hsumGc : ∑ x ∈ Gc, h x ≤ (Gc.card : ℝ) * (1 / 2 + eps / 2) := by
    calc ∑ x ∈ Gc, h x ≤ ∑ _x ∈ Gc, (1 / 2 + eps / 2) :=
          Finset.sum_le_sum fun x hx => by
            have := (Finset.mem_filter.mp hx).2
            linarith [not_le.mp this]
      _ = (Gc.card : ℝ) * (1 / 2 + eps / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ x, h x ≤ (G.card : ℝ) + (Gc.card : ℝ) * (1 / 2 + eps / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x => 1 / 2 + eps / 2 ≤ h x) h]
    exact add_le_add hsumG hsumGc
  set p : ℝ := (G.card : ℝ) / (Fintype.card beta : ℝ) with hpdef
  have hGcR : (Gc.card : ℝ) = (Fintype.card beta : ℝ) - (G.card : ℝ) := by
    have : ((G.card + Gc.card : ℕ) : ℝ) = (Fintype.card beta : ℝ) := by exact_mod_cast hcards
    push_cast at this
    linarith
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hNR.le
  have hNne : (Fintype.card beta : ℝ) ≠ 0 := ne_of_gt hNR
  have hEX : Probability.avg h ≤ p * 1 + (1 - p) * (1 / 2 + eps / 2) := by
    unfold Probability.avg
    rw [div_le_iff₀ hNR]
    have hrhs : (p * 1 + (1 - p) * (1 / 2 + eps / 2)) * (Fintype.card beta : ℝ)
        = (G.card : ℝ) + (Gc.card : ℝ) * (1 / 2 + eps / 2) := by
      rw [hpdef, hGcR]
      field_simp
    rw [hrhs]
    exact hsplit
  exact markov_half_step p eps (Probability.avg h) hp0 heps havg hEX

omit [Fintype V] [DecidableEq V] in
/-- An average of quantities that are at most `1` is at most `1`. -/
theorem avgOn_le_one {alpha : Type*} [DecidableEq alpha] (s : Finset alpha) (f : alpha → ℝ)
    (hf : ∀ x ∈ s, f x ≤ 1) : Probability.avgOn s f ≤ 1 := by
  unfold Probability.avgOn
  split_ifs with hc
  · norm_num
  · have hcpos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hc
    rw [div_le_one hcpos]
    calc s.sum f ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum hf
      _ = (s.card : ℝ) := by simp

omit [DecidableEq V] in
/-- The slice consistency is a probability: it is non-negative. -/
theorem sliceConsistency_nonneg (F : Labelling ell V) (B : Submodule F2 V) :
    0 ≤ sliceConsistency ell F B := by
  classical
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => ?_
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun L' _ => ?_
  split_ifs <;> norm_num

omit [DecidableEq V] in
/-- The slice consistency is a probability: it is at most `1`. -/
theorem sliceConsistency_le_one (F : Labelling ell V) (B : Submodule F2 V) :
    sliceConsistency ell F B ≤ 1 := by
  classical
  refine avgOn_le_one _ _ fun L _ => ?_
  refine avgOn_le_one _ _ fun L' _ => ?_
  split_ifs <;> norm_num

omit [DecidableEq V] in
/-- A class density is non-negative. -/
theorem sliceLabelDensity_nonneg (F : Labelling ell V) {B : Submodule F2 V}
    (P : B →ₗ[F2] F2) : 0 ≤ sliceLabelDensity ell F P := by
  classical
  refine Probability.avgOn_nonneg_of_nonneg _ _ fun L _ => ?_
  split_ifs <;> norm_num

omit [DecidableEq V] in
/-- **The slice `S[A]` is a regular graph.**  Transporting along `grIntervalEquiv`, which is
a graph isomorphism by `grIntervalEquiv_adjacent_iff`, the slice-neighbours of `L` correspond
exactly to the neighbours of its image in `G(intervalAmbient A ⊤, t)`.  So their number is
`grDegree t mm`, independent of `A` and of `L` — which is what makes "pick `L` in the slice,
then a slice-neighbour" the uniform edge distribution of the slice. -/
theorem card_grSlice_filter_adjacent {A : Submodule F2 V} {a t mm : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t) (ht : 0 < t)
    (hkk : Module.finrank F2 (intervalAmbient A (⊤ : Submodule F2 V)) = t + mm)
    (L : GrVertex ell V) (hL : L ∈ grSlice ell A (⊤ : Submodule F2 V)) :
    ((grSlice ell A (⊤ : Submodule F2 V)).filter (GrVertex.Adjacent L)).card
      = grDegree t mm := by
  classical
  have hLmem : A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ ⊤ := mem_grSlice.mp hL
  set e := grIntervalEquiv (V := V) (ell := ell) (le_top : A ≤ ⊤) ha hell with hedef
  have key : ∀ x : {X : GrVertex ell V //
      A ≤ (X : Submodule F2 V) ∧ (X : Submodule F2 V) ≤ ⊤},
      GrVertex.Adjacent (e ⟨L, hLmem⟩) (e x) ↔ GrVertex.Adjacent L x.1 :=
    fun x => grIntervalEquiv_adjacent_iff le_top ha hell ht ⟨L, hLmem⟩ x
  rw [← card_adjacent_eq_grDegree ht hkk (e ⟨L, hLmem⟩)]
  refine Finset.card_bij'
    (fun L' hL' => e ⟨L', mem_grSlice.mp (Finset.mem_filter.mp hL').1⟩)
    (fun q _ => ((e.symm q).1 : GrVertex ell V)) ?_ ?_ ?_ ?_
  · intro L' hL'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (key _).mpr (Finset.mem_filter.mp hL').2
  · intro q hq
    refine Finset.mem_filter.mpr ⟨mem_grSlice.mpr (e.symm q).2, ?_⟩
    have hadj : GrVertex.Adjacent (e ⟨L, hLmem⟩) (e (e.symm q)) := by
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hq).2
    exact (key _).mp hadj
  · intro L' hL'
    exact congrArg Subtype.val (e.symm_apply_apply ⟨L', _⟩)
  · intro q hq
    have : (⟨((e.symm q).1 : GrVertex ell V), (e.symm q).2⟩ :
        {X : GrVertex ell V // A ≤ (X : Submodule F2 V) ∧ (X : Submodule F2 V) ≤ ⊤})
        = e.symm q := rfl
    rw [this, Equiv.apply_symm_apply]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The `b`-spaces below an edge, counted pointwise.  For an edge `L ~ L'` there are exactly
`[ℓ-1, b]` of them and the weight `x` is picked up that many times; for a non-edge both sides
vanish.  This is `card_subVertices_inf_adjacent` in the form used by `sum_slice_edges_eq`. -/
theorem sum_indicator_b_spaces {b : ℕ} (L L' : GrVertex ell V) (x : ℝ) :
    (∑ B : GrVertex b V, if (B : Submodule F2 V) ≤ (L : Submodule F2 V)
        ∧ (B : Submodule F2 V) ≤ (L' : Submodule F2 V) ∧ GrVertex.Adjacent L L' then x else 0)
      = (gauss2 (ell - 1) b : ℝ) * (if GrVertex.Adjacent L L' then x else 0) := by
  classical
  by_cases hadj : GrVertex.Adjacent L L'
  · have hset : (Finset.univ.filter fun B : GrVertex b V =>
        (B : Submodule F2 V) ≤ (L : Submodule F2 V)
          ∧ (B : Submodule F2 V) ≤ (L' : Submodule F2 V) ∧ GrVertex.Adjacent L L')
        = subVertices b (⟨(L : Submodule F2 V) ⊓ (L' : Submodule F2 V), hadj⟩ :
            GrVertex (ell - 1) V) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => mem_subVertices.mpr (le_inf h.1 h.2.1),
        fun h => ⟨(le_inf_iff.mp (mem_subVertices.mp h)).1,
          (le_inf_iff.mp (mem_subVertices.mp h)).2, hadj⟩⟩
    rw [← Finset.sum_filter, hset, Finset.sum_const,
      card_subVertices_inf_adjacent hadj b, nsmul_eq_mul, ite_eq_left hadj]
  · rw [ite_eq_right hadj, mul_zero]
    exact Finset.sum_eq_zero fun B _ => ite_eq_right fun h => hadj h.2.2

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Summation over the slice above `B`, written as an indicator sum over all `ℓ`-spaces. -/
theorem sum_grSlice_top {b : ℕ} (B : GrVertex b V) (X : GrVertex ell V → ℝ) :
    ∑ L ∈ grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V), X L
      = ∑ L : GrVertex ell V,
          if (B : Submodule F2 V) ≤ (L : Submodule F2 V) then X L else 0 := by
  classical
  rw [grSlice, Finset.sum_filter]
  exact Finset.sum_congr rfl fun L _ => by simp

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The double count behind step 2 of the proof of Theorem 1.3.**  Summing any edge weight
over the edges of every slice counts each edge of `G(V, ℓ)` exactly `[ℓ-1, b]` times, once for
each `b`-space inside `L ∩ L'`. -/
theorem sum_slice_edges_eq {b : ℕ} (g : GrVertex ell V → GrVertex ell V → ℝ) :
    ∑ B : GrVertex b V, ∑ L ∈ grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V),
        ∑ L' ∈ (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
          (GrVertex.Adjacent L), g L L'
      = (gauss2 (ell - 1) b : ℝ)
          * ∑ L : GrVertex ell V,
              ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), g L L' := by
  classical
  have hinner : ∀ (B : GrVertex b V) (L : GrVertex ell V),
      ∑ L' ∈ (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
          (GrVertex.Adjacent L), g L L'
        = ∑ L' : GrVertex ell V,
            if (B : Submodule F2 V) ≤ (L' : Submodule F2 V)
              ∧ GrVertex.Adjacent L L' then g L L' else 0 := by
    intro B L
    rw [grSlice, Finset.filter_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun L' _ => by simp
  have hstep : ∀ B : GrVertex b V,
      ∑ L ∈ grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V),
          ∑ L' ∈ (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
            (GrVertex.Adjacent L), g L L'
        = ∑ L : GrVertex ell V, ∑ L' : GrVertex ell V,
            if (B : Submodule F2 V) ≤ (L : Submodule F2 V)
              ∧ (B : Submodule F2 V) ≤ (L' : Submodule F2 V)
              ∧ GrVertex.Adjacent L L' then g L L' else 0 := by
    intro B
    rw [sum_grSlice_top]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [hinner B L]
    by_cases hBL : (B : Submodule F2 V) ≤ (L : Submodule F2 V)
    · simp [hBL]
    · simp [hBL]
  simp only [hstep]
  rw [Finset.sum_comm]
  have hswap : ∀ L : GrVertex ell V,
      ∑ B : GrVertex b V, ∑ L' : GrVertex ell V,
          (if (B : Submodule F2 V) ≤ (L : Submodule F2 V)
            ∧ (B : Submodule F2 V) ≤ (L' : Submodule F2 V)
            ∧ GrVertex.Adjacent L L' then g L L' else 0)
        = (gauss2 (ell - 1) b : ℝ)
            * ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L), g L L' := by
    intro L
    rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L' _ => sum_indicator_b_spaces L L' (g L L')
  rw [Finset.sum_congr rfl fun L _ => hswap L, ← Finset.mul_sum]

/-- The Grassmann graph has positive degree once `ℓ ≥ 1` and `k > ℓ`. -/
theorem grDegree_pos {t mm : ℕ} (ht : 0 < t) (hmm : 0 < mm) : 0 < grDegree t mm := by
  rw [grDegree]
  have h1 : (2 : ℕ) ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have h2 : (2 : ℕ) ^ 2 ≤ 2 ^ (mm + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h1 h2
  exact Nat.mul_pos (by omega) (by omega)

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The number of `ℓ`-spaces above a fixed `b`-space. -/
theorem card_grSlice_top_b {b : ℕ} (hb : b ≤ ell) (B : GrVertex b V) :
    (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).card
      = gauss2 (Module.finrank F2 V - b) (ell - b) := by
  have h := card_grSlice_eq_gauss2 (le_top : (B : Submodule F2 V) ≤ ⊤) (t := ell)
    (by rw [B.2]; omega)
  rwa [B.2, finrank_top] at h

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The containment incidence, counted both ways.**  `|Gr(V,ℓ)| · [ℓ b] = |Gr(V,b)| ·
[k-b, ℓ-b]`: both sides count the pairs `B ≤ L` with `dim B = b` and `dim L = ℓ`. -/
theorem card_incidence_double {b : ℕ} (hb : b ≤ ell) :
    Fintype.card (GrVertex ell V) * gauss2 ell b
      = Fintype.card (GrVertex b V)
          * gauss2 (Module.finrank F2 V - b) (ell - b) := by
  have hswap : ∑ _L : GrVertex ell V, (subVertices b _L).card
      = ∑ B : GrVertex b V, (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).card := by
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_comm' (by
      intro L B
      simp only [Finset.mem_univ, true_and, and_true, mem_subVertices, mem_grSlice, le_top])
  simpa only [card_subVertices, card_grSlice_top_b hb, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] using hswap

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `consistency` written as the number of accepted ordered edges over the number of ordered
edges: the outer average has `|Gr(V,ℓ)|` terms and each inner one has `grDegree ℓ m`. -/
theorem consistency_eq_div {m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    (hk : Module.finrank F2 V = ell + m) (F : Labelling ell V) :
    consistency ell F
      = (∑ L : GrVertex ell V, ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
            (if testAccepts F L L' then (1 : ℝ) else 0))
          / ((Fintype.card (GrVertex ell V) : ℝ) * (grDegree ell m : ℝ)) := by
  have hDpos : 0 < grDegree ell m := grDegree_pos hell hm
  have hterm : ∀ L : GrVertex ell V,
      Probability.avgOn (Finset.univ.filter (GrVertex.Adjacent L))
          (fun L' => if testAccepts F L L' then (1 : ℝ) else 0)
        = (∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
            if testAccepts F L L' then (1 : ℝ) else 0) / (grDegree ell m : ℝ) := by
    intro L
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [card_adjacent_eq_grDegree hell hk L]; omega),
      card_adjacent_eq_grDegree hell hk L]
  unfold consistency Probability.avg
  simp only [hterm, ← Finset.sum_div, div_div]
  rw [mul_comm]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `sliceConsistency` written the same way, using the slice's own vertex count and its
regularity `card_grSlice_filter_adjacent`. -/
theorem sliceConsistency_eq_div {m b : ℕ} (hb : b < ell) (hm : 0 < m)
    (hk : Module.finrank F2 V = ell + m) (F : Labelling ell V) (B : GrVertex b V) :
    sliceConsistency ell F (B : Submodule F2 V)
      = (∑ L ∈ grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V),
            ∑ L' ∈ (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
              (GrVertex.Adjacent L), (if testAccepts F L L' then (1 : ℝ) else 0))
          / ((gauss2 (Module.finrank F2 V - b) (ell - b) : ℝ)
              * (grDegree (ell - b) m : ℝ)) := by
  have hkk : Module.finrank F2 (intervalAmbient (B : Submodule F2 V)
      (⊤ : Submodule F2 V)) = (ell - b) + m := by
    rw [finrank_intervalAmbient_eq (le_top : (B : Submodule F2 V) ≤ ⊤), finrank_top, B.2]
    omega
  have hDpos : 0 < grDegree (ell - b) m := grDegree_pos (by omega) hm
  have hterm : ∀ L ∈ grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V),
      Probability.avgOn ((grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
          (GrVertex.Adjacent L)) (fun L' => if testAccepts F L L' then (1 : ℝ) else 0)
        = (∑ L' ∈ (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
            (GrVertex.Adjacent L), if testAccepts F L L' then (1 : ℝ) else 0)
              / (grDegree (ell - b) m : ℝ) := by
    intro L hL
    have hcard := card_grSlice_filter_adjacent (V := V) (ell := ell) (A := (B : Submodule F2 V))
      (a := b) (t := ell - b) (mm := m) B.2 (by omega) (by omega) hkk L hL
    rw [avgOn_eq_div _ (by rw [hcard]; omega), hcard]
  have hszne : (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).card ≠ 0 := by
    rw [card_grSlice_top_b (le_of_lt hb) B]
    exact (gauss2_pos (by omega)).ne'
  unfold sliceConsistency
  rw [avgOn_eq_div _ hszne, Finset.sum_congr rfl hterm, ← Finset.sum_div, div_div,
    card_grSlice_top_b (le_of_lt hb) B, mul_comm]

/-- **The degree/count exchange behind step 2.**  `[ℓ b]·deg(Gr_{·,ℓ-b}) = [ℓ-1, b]·deg(Gr_{·,ℓ})`.
The `(2^{m+1}-2)` factor of `grDegree` is common to both sides, and what remains is Fact
2.11's `gauss2_pred_mul`: `[ℓ b](2^{ℓ-b}-1) = [ℓ-1, b](2^ℓ-1)`. -/
theorem gauss2_grDegree_swap {b m : ℕ} (hb : b < ell) :
    (gauss2 ell b : ℝ) * (grDegree (ell - b) m : ℝ)
      = (gauss2 (ell - 1) b : ℝ) * (grDegree ell m : ℝ) := by
  obtain ⟨e, rfl⟩ : ∃ e, ell = e + 1 := ⟨ell - 1, by omega⟩
  have h := gauss2_pred_mul e b
  have hR : (gauss2 e b : ℝ) * (2 : ℝ) ^ (e + 1) + (gauss2 (e + 1) b : ℝ)
      = (gauss2 e b : ℝ) + (gauss2 (e + 1) b : ℝ) * (2 : ℝ) ^ (e + 1 - b) := by
    exact_mod_cast h
  rw [Nat.add_sub_cancel, cast_grDegree, cast_grDegree]
  linear_combination (2 - (2 : ℝ) ^ (m + 1)) * hR

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Step 2 of the proof of Theorem 1.3.**  Sampling a `b`-space `B` uniformly and then an
edge of `G(V, ℓ)` above it is the uniform edge distribution, so the consistency of `F` is the
average over `B` of its consistency inside the slice `S[B]`.

Both sides are written as "accepted ordered edges / ordered edges" by `consistency_eq_div`
and `sliceConsistency_eq_div`; `sum_slice_edges_eq` says the numerators differ by the factor
`[ℓ-1, b]`, and `card_incidence_double` together with `gauss2_grDegree_swap` says the
denominators differ by exactly the same factor. -/
theorem consistency_eq_avg_sliceConsistency {m b : ℕ} (hb : b < ell) (hm : 0 < m)
    (hk : Module.finrank F2 V = ell + m) (F : Labelling ell V) :
    consistency ell F
      = Probability.avg fun B : GrVertex b V => sliceConsistency ell F (B : Submodule F2 V) := by
  have hellpos : 0 < ell := by omega
  have hNpos : 0 < Fintype.card (GrVertex ell V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  have hNbpos : 0 < Fintype.card (GrVertex b V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  have hSzpos : 0 < gauss2 (Module.finrank F2 V - b) (ell - b) := gauss2_pos (by omega)
  have hDpos : 0 < grDegree ell m := grDegree_pos hellpos hm
  have hD'pos : 0 < grDegree (ell - b) m := grDegree_pos (by omega) hm
  have hNR : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by exact_mod_cast hNpos
  have hNbR : (0 : ℝ) < (Fintype.card (GrVertex b V) : ℝ) := by exact_mod_cast hNbpos
  have hSzR : (0 : ℝ) < (gauss2 (Module.finrank F2 V - b) (ell - b) : ℝ) := by
    exact_mod_cast hSzpos
  have hDR : (0 : ℝ) < (grDegree ell m : ℝ) := by exact_mod_cast hDpos
  have hD'R : (0 : ℝ) < (grDegree (ell - b) m : ℝ) := by exact_mod_cast hD'pos
  have hinc : (Fintype.card (GrVertex ell V) : ℝ) * (gauss2 ell b : ℝ)
      = (Fintype.card (GrVertex b V) : ℝ)
          * (gauss2 (Module.finrank F2 V - b) (ell - b) : ℝ) := by
    exact_mod_cast card_incidence_double (le_of_lt hb)
  have hsw : (gauss2 ell b : ℝ) * (grDegree (ell - b) m : ℝ)
      = (gauss2 (ell - 1) b : ℝ) * (grDegree ell m : ℝ) := gauss2_grDegree_swap hb
  have hkey : (gauss2 (Module.finrank F2 V - b) (ell - b) : ℝ)
        * (grDegree (ell - b) m : ℝ) * (Fintype.card (GrVertex b V) : ℝ)
      = (gauss2 (ell - 1) b : ℝ) * (Fintype.card (GrVertex ell V) : ℝ)
          * (grDegree ell m : ℝ) := by
    linear_combination (-(grDegree (ell - b) m : ℝ)) * hinc
      + (Fintype.card (GrVertex ell V) : ℝ) * hsw
  rw [consistency_eq_div hellpos hm hk F]
  unfold Probability.avg
  rw [Finset.sum_congr rfl fun B _ => sliceConsistency_eq_div hb hm hk F B,
    ← Finset.sum_div, sum_slice_edges_eq, div_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (∑ L : GrVertex ell V,
    ∑ L' ∈ Finset.univ.filter (GrVertex.Adjacent L),
      (if testAccepts F L L' then (1 : ℝ) else 0)) * hkey

/-- The dimension bookkeeping for the slice `S[B]` at `b = ⌊ℓ/10⌋`: it is a Grassmann graph
`G(W, ℓ-b)` with `dim W = (ℓ-b) + m`, and the hypotheses of Fact D.1 survive the passage. -/
theorem slice_dim_bounds {b m : ℕ} (hell : 10 < ell) (hbdef : b = ell / 10)
    (hbig : 7 * ell ^ 2 + 1 ≤ ell + m) :
    2 ≤ ell - b ∧ 0 < m ∧ 2 * (ell - b) ≤ (ell - b) + m
      ∧ 7 * (ell - b) ^ 2 + 1 ≤ (ell - b) + m := by
  obtain ⟨t, htd⟩ : ∃ t, ell - b = t := ⟨_, rfl⟩
  have hb : b ≤ ell := by omega
  have hellbt : ell = b + t := by omega
  have hsq : ell ≤ ell ^ 2 := Nat.le_self_pow (by norm_num) ell
  have hm : 0 < m := by nlinarith [hbig, hsq]
  have hellm : ell ≤ m := by nlinarith [hbig, hsq]
  have hexp : ell ^ 2 = b ^ 2 + 2 * b * t + t ^ 2 := by rw [hellbt]; ring
  have hb7 : b ≤ 7 * b ^ 2 + 14 * (b * t) := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · nlinarith
  have hbig' : 7 * (b ^ 2 + 2 * b * t + t ^ 2) + 1 ≤ (b + t) + m := by
    rw [← hexp, ← hellbt]
    exact hbig
  refine ⟨by omega, hm, by omega, ?_⟩
  rw [htd]
  nlinarith [hbig', hb7]

open Boolean
open Classical in
/-- **Steps 4 and 5 of the proof of Theorem 1.3.**  Inside a slice whose consistency is at
least `1/2 + ε/2`, the partition of `S[B]` by the class label `F L |_B` has a part of density at
least `ε`.

`classOf_eq_of_testAccepts` says an accepted edge of the slice never leaves its class,
`factD1_retention_count_slice` is Fact D.1 transported into `S[B] ≅ G(W, ℓ-b)`, and
`exists_heavy_class_core` combines the two: if every class were lighter than `ε`, too few
edges would be accepted. -/
theorem exists_heavy_label {m b : ℕ} (hell : 10 < ell) (hk : Module.finrank F2 V = ell + m)
    (hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V) (hbdef : b = ell / 10)
    (F : Labelling ell V) (B : GrVertex b V) {eps : ℝ}
    (hB : 1 / 2 + eps / 2 ≤ sliceConsistency ell F (B : Submodule F2 V)) :
    ∃ P : (B : Submodule F2 V) →ₗ[F2] F2, eps ≤ sliceLabelDensity ell F P := by
  classical
  have : Fintype ((B : Submodule F2 V) →ₗ[F2] F2) :=
    Fintype.ofInjective (fun f : (B : Submodule F2 V) →ₗ[F2] F2 => ⇑f)
      DFunLike.coe_injective
  have hbig : 7 * ell ^ 2 + 1 ≤ ell + m := hk ▸ hspec
  obtain ⟨ht2, hm, hkl', hsp'⟩ := slice_dim_bounds (ell := ell) hell hbdef hbig
  have hb : b ≤ ell := by omega
  have hblt : b < ell := by omega
  have hellbt : ell = b + (ell - b) := by omega
  have hW : Module.finrank F2 (intervalAmbient (B : Submodule F2 V)
      (⊤ : Submodule F2 V)) = (ell - b) + m := by
    rw [finrank_intervalAmbient_eq (le_top : (B : Submodule F2 V) ≤ ⊤), finrank_top, B.2]
    omega
  have hslicepos : 0 < (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).card := by
    rw [card_grSlice_top_b hb B]
    exact gauss2_pos (by omega)
  have hacc : 1 / 2 + eps / 2
      ≤ (∑ L ∈ grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V),
          ∑ L' ∈ (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
            (GrVertex.Adjacent L), (if testAccepts F L L' then (1 : ℝ) else 0))
        / (((grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).card : ℝ)
            * (grDegree (ell - b) m : ℝ)) := by
    rw [card_grSlice_top_b hb B, ← sliceConsistency_eq_div hblt hm hk F B]
    exact hB
  obtain ⟨P, hP⟩ := exists_heavy_class_core
    (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)) hslicepos
    (D := grDegree (ell - b) m) (grDegree_pos (by omega) hm)
    (fun L => classOf F (B : Submodule F2 V) L) (testAccepts F)
    (fun L hL L' hL' _ hac => classOf_eq_of_testAccepts F hac
      (mem_grSlice.mp hL).1 (mem_grSlice.mp hL').1)
    (fun _ => factD1_retention_count_slice B.2 hellbt ht2 hm hW
      (hW ▸ hkl') (hW ▸ hsp') (Finset.filter_subset _ _))
    hacc
  refine ⟨P, ?_⟩
  have hfil : (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
        (fun L => labelAgrees F P L)
      = (grSlice ell (B : Submodule F2 V) (⊤ : Submodule F2 V)).filter
          (fun L => classOf F (B : Submodule F2 V) L = P) :=
    Finset.filter_congr fun L hL => labelAgrees_iff_classOf F P (mem_grSlice.mp hL).1
  rw [sliceLabelDensity, avgOn_eq_div _ hslicepos.ne', Finset.sum_boole, hfil]
  exact hP

/-! ## Hypothesis 1.1 and Theorem 1.3 -/

open Boolean
open Classical in
/-- Hypothesis 1.1 of the paper, the agreement hypothesis for the Grassmann test.  For every
`δ > 0` there are `ε > 0` and `r` such that, for all large `ℓ` and then all large `m`, every
labelling `F` of `G(W, ℓ)` with `dim W = ℓ + m` and consistency at least `δ` agrees with a linear
function `H` on `B` for at least an `ε` fraction of the `ℓ`-spaces `L` with `Q ≤ L ≤ B`, for some
zoom-in `Q` of dimension `r` and zoom-out `B` of codimension `r` with `Q ≤ B`.

The paper states it as a hypothesis and does not prove it; `UniqueGames.DKKMS.MainHypothesis`
is the same statement in the vocabulary of the 2-to-1 games paper. -/
def Hypothesis11 : Prop :=
  ∀ delta : ℝ, 0 < delta →
    ∃ (eps : ℝ) (r : ℕ), 0 < eps ∧
      ∃ ell0 : ℕ, ∀ ell : ℕ, ell0 ≤ ell →
        ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
          ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W],
            Module.finrank F2 W = ell + m →
            ∀ F : Labelling ell W, delta ≤ consistency ell F →
              ∃ (Q B : Submodule F2 W) (H : B →ₗ[F2] F2),
                Q ≤ B ∧ Module.finrank F2 Q = r ∧ submoduleCodim B = r ∧
                eps ≤ Probability.avgOn (grSlice ell Q B)
                  (fun L => if ∀ (v : W) (hv : v ∈ (L : Submodule F2 W)) (hB : v ∈ B),
                      F L ⟨v, hv⟩ = H ⟨v, hB⟩ then 1 else 0)

open Boolean
open Classical in
/-- Theorem 1.3 of the paper: consistency `δ > 1/2` forces agreement with a single global
linear function, the case `r = 0` of Hypothesis 1.1.  With `ε = δ - 1/2` and `γ = ε²/2`, there is
a linear `H : V → F₂` agreeing with `F` on at least a `γ⁶/2^{12}` fraction of the `ℓ`-spaces,
for `ℓ > 10` and `dim V ≥ 7ℓ² + 1`.

`hKMS` is [KMS16, Theorem D.1], the list-decoding step the paper imports from
Khot–Minzer–Safra: an assignment `P` to `b`-dimensional subspaces (`b = ⌊ℓ/10⌋`) that agrees
with `F`'s restriction on a `γ` fraction of the pairs `B ⊆ L` yields a global linear function
matching `F` on a `γ⁶/2^{12}` fraction of the `ℓ`-spaces.  It is a theorem of a different paper,
so it is a hypothesis here; `theorem13_unconditional` (in
`Grassmann.NonExpanding.Unconditional`) discharges it from `UniqueGames.KMS.agreement_ellVsT`.

`hKMS` is stated only for the single value `γ = ε²/2` that the proof produces.  KMS Theorem D.1
requires `ℓ` large in terms of `γ`, so a form quantifying over every `γ` at fixed `ℓ` would be
stronger than that theorem.  The conclusion is quantitative for the same reason: with `γ` free,
any assignment `P B := F L_B |_B` (for some `L_B ⊇ B`) has positive agreement, so a bare
`∃ ε > 0` conclusion would carry no uniform bound. -/
theorem theorem13 {m : ℕ} (hell : 10 < ell) (hk : Module.finrank F2 V = ell + m)
    (hspec : 7 * ell ^ 2 + 1 ≤ Module.finrank F2 V)
    {delta : ℝ} (hdelta : 1 / 2 < delta)
    (F : Labelling ell V) (hcons : delta ≤ consistency ell F)
    (hKMS : ∀ b : ℕ, b = ell / 10 →
      (∃ P : ∀ B : GrVertex b V, (B : Submodule F2 V) →ₗ[F2] F2,
        (delta - 1 / 2) ^ 2 / 2 ≤ Probability.avg fun L : GrVertex ell V =>
          Probability.avgOn (subVertices b L) fun B =>
            if ∀ (v : V) (hB : v ∈ (B : Submodule F2 V)) (hL : v ∈ (L : Submodule F2 V)),
                P B ⟨v, hB⟩ = F L ⟨v, hL⟩ then 1 else 0) →
      ∃ H : V →ₗ[F2] F2,
        ((delta - 1 / 2) ^ 2 / 2) ^ 6 / (2 : ℝ) ^ (12 : ℕ) ≤ globalAgreement ell F H) :
    ∃ H : V →ₗ[F2] F2,
      ((delta - 1 / 2) ^ 2 / 2) ^ 6 / (2 : ℝ) ^ (12 : ℕ) ≤ globalAgreement ell F H := by
  -- Step 1 sets `b` and `ε`; steps 2-5 are the lemmas above.
  classical
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ, b = ell / 10 := ⟨_, rfl⟩
  set eps := delta - 1 / 2 with hepsdef
  have heps : 0 < eps := by rw [hepsdef]; linarith
  have hb : b ≤ ell := by rw [hbdef]; omega
  have hblt : b < ell := by rw [hbdef]; omega
  have hellk : ell ≤ Module.finrank F2 V := by omega
  have hm : 0 < m := by
    have hsq : ell ≤ ell ^ 2 := Nat.le_self_pow (by norm_num) ell
    omega
  -- Step 2: the consistency of `F` is the average of its slice consistencies.
  have hstep2 : 1 / 2 + eps ≤ Probability.avg fun B : GrVertex b V =>
      sliceConsistency ell F (B : Submodule F2 V) := by
    rw [← consistency_eq_avg_sliceConsistency hblt hm hk F, hepsdef]
    linarith [hcons]
  -- Step 3: on an `ε`-fraction of the `B`'s the slice consistency is at least `1/2 + ε/2`.
  set Bset := Finset.univ.filter fun B : GrVertex b V =>
      1 / 2 + eps / 2 ≤ sliceConsistency ell F (B : Submodule F2 V) with hBset
  have hstep3 : eps ≤ (Bset.card : ℝ) / (Fintype.card (GrVertex b V) : ℝ) :=
    exists_good_set_density _ (fun B => sliceConsistency_le_one F _) eps heps hstep2
  have hNpos : (0 : ℝ) < (Fintype.card (GrVertex b V) : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (GrVertex b V)) with hz | hz
    · exfalso
      rw [hz, Nat.cast_zero, div_zero] at hstep3
      linarith
    · exact_mod_cast hz
  -- Steps 4 and 5: every such `B` carries a class of density at least `ε`.  Off `Bset` the
  -- assignment is arbitrary; the zero functional will do.
  have hchoice : ∀ B : GrVertex b V, ∃ P : (B : Submodule F2 V) →ₗ[F2] F2,
      B ∈ Bset → eps ≤ sliceLabelDensity ell F P := by
    intro B
    by_cases hmem : B ∈ Bset
    · obtain ⟨P, hP⟩ := exists_heavy_label (m := m) hell hk hspec hbdef F B
        (Finset.mem_filter.mp hmem).2
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun hc => absurd hc hmem⟩
  choose P hP using hchoice
  -- Step 6: `P` agrees with `F` on at least an `ε²/2` fraction of the pairs `B ⊆ L`.
  have hg0 : ∀ B : GrVertex b V, 0 ≤ sliceLabelDensity ell F (P B) :=
    fun B => sliceLabelDensity_nonneg F _
  have hsum : (Bset.card : ℝ) * eps ≤ ∑ B, sliceLabelDensity ell F (P B) := by
    calc (Bset.card : ℝ) * eps = ∑ _B ∈ Bset, eps := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ B ∈ Bset, sliceLabelDensity ell F (P B) :=
          Finset.sum_le_sum fun B hBm => hP B hBm
      _ ≤ ∑ B, sliceLabelDensity ell F (P B) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg0 i
  have havgB : eps ^ 2 ≤ Probability.avg fun B : GrVertex b V => sliceLabelDensity ell F (P B) := by
    unfold Probability.avg
    rw [le_div_iff₀ hNpos]
    have hmul : eps * (Fintype.card (GrVertex b V) : ℝ) ≤ (Bset.card : ℝ) :=
      (le_div_iff₀ hNpos).mp hstep3
    nlinarith [hsum, heps, hmul]
  -- `hKMS` states its indicator with the `Fintype` decidability instance; `labelAgrees`
  -- uses the classical one.  The two `ite`s are equal because `Decidable` is a
  -- subsingleton and the propositions are definitionally the same.
  have hinst : ∀ (L : GrVertex ell V) (B : GrVertex b V),
      (if ∀ (v : V) (hB : v ∈ (B : Submodule F2 V)) (hL : v ∈ (L : Submodule F2 V)),
          P B ⟨v, hB⟩ = F L ⟨v, hL⟩ then (1 : ℝ) else 0)
        = if labelAgrees F (P B) L then (1 : ℝ) else 0 :=
    fun L B => if_congr Iff.rfl rfl rfl
  have hswapped : (Probability.avg fun L : GrVertex ell V =>
      Probability.avgOn (subVertices b L) fun B => if labelAgrees F (P B) L then (1 : ℝ) else 0)
      = Probability.avg fun B : GrVertex b V =>
          Probability.avgOn (grSlice ell (B : Submodule F2 V) ⊤) fun L =>
            if labelAgrees F (P B) L then (1 : ℝ) else 0 :=
    avg_subVertices_swap hb hellk _
  have hagree : eps ^ 2 / 2 ≤ Probability.avg fun L : GrVertex ell V =>
      Probability.avgOn (subVertices b L) fun B =>
        if ∀ (v : V) (hB : v ∈ (B : Submodule F2 V)) (hL : v ∈ (L : Submodule F2 V)),
            P B ⟨v, hB⟩ = F L ⟨v, hL⟩ then (1 : ℝ) else 0 := by
    simp only [hinst]
    rw [hswapped]
    have hd : (Probability.avg fun B : GrVertex b V =>
        Probability.avgOn (grSlice ell (B : Submodule F2 V) ⊤) fun L =>
          if labelAgrees F (P B) L then (1 : ℝ) else 0)
        = Probability.avg fun B : GrVertex b V => sliceLabelDensity ell F (P B) := rfl
    rw [hd]
    nlinarith [havgB, sq_nonneg eps]
  obtain ⟨H, hH⟩ := hKMS b hbdef ⟨P, hagree⟩
  exact ⟨H, hH⟩

end GrassmannTest

end Grassmann.NonExpanding
