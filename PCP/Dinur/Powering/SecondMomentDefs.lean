import PCP.Dinur.Powering.HitPredicates
import PCP.Dinur.Preprocess.Expander
import PCP.Dinur.Amplification.KVector
import PCP.Dinur.Amplification.WalkSpectralBridge

/-!
# Second-moment identities for powering in the occurrence model

This file proves the counting identities behind the second-moment estimate of Dinur's powering
lemma (I. Dinur, *The PCP theorem by gap amplification*, §6.2) in the occurrence-walk model of
`PCP.Dinur.Powering.Multiset` (`MultisetPowering`). It is the analogue of the spectral
second-moment identities for `PoweringData` in `PCP.Dinur.Amplification.KVector`. Everything is
stated for an arbitrary assignment `σ`, with rejected-edge density `ρ = G.unsatFracOn σ`.

## Main definitions and results

* `ZhitOn` / `ZiOn` / `ZcountOn`: walk `x` has a `Z`-hit at step `i` when the edge traversed at
  step `i` is rejected by `σ`. This is the first conjunct of `hitByEdgeOn` alone, without the
  opinion and ball conditions, so `NiOn ≤ ZiOn`.
* `NiOn_le_ZiOn` / `NcountOn_le_ZcountOn` / `expectNcountSq_le_expectZcountSq`: the pointwise
  and second-moment comparisons `N ≤ Z`.
* `expectZiOcc` and `expectZiOcc_eq_unsatFracOn`: the diagonal terms. The step-`i` rejection
  indicator has mean `G.unsatFracOn σ`, because the step-`i` dart of a uniform walk is uniform
  over all darts.
* `expectZiZjOcc` and `expectZiZjOcc_eq_pow_inner`: the off-diagonal terms. `E[ZᵢZⱼ]` equals a
  quadratic form of `(normalizedAdj G d)^(j-i-1)` evaluated on the weights counting rejecting
  darts arriving at and leaving each vertex.
* `norm_sq_genVec_fKernelWeightOcc_le` and its analogue for `leftKernelWeightOcc`: norm bounds
  on these weights, used in `PCP.Dinur.Powering.SecondMoment`.

The diagonal identity comes from cutting the walk at step `i` (`sum_walkSpace_stepDart`), the
off-diagonal one from cutting at steps `i` and `j` (`sum_walkSpace_twoStepDart`). The spectral
and geometric-tail bounds built on these identities are in `PCP.Dinur.Powering.SecondMoment`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators RealInnerProductSpace
open Matrix

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The rejection indicators `Z` -/

/-- Walk `x` has a `Z`-hit at step `i` (`1 ≤ i ≤ t`) when the edge of its step-`i` dart is
rejected by `σ`. This is the first conjunct of `hitByEdgeOn` without the orientation-dependent
opinion and ball conditions, so `hitByEdgeOn → ZhitOn` and `NiOn ≤ ZiOn` pointwise. -/
def ZhitOn (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (σ : Assignment V S) (x : WalkIndex V d t) (i : ℕ) : Prop :=
  ∃ hpos : 0 < i, ∃ hle : i ≤ t,
    ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x i hpos hle))

noncomputable instance ZhitOnDecidable (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (x : WalkIndex V d t) (i : ℕ) :
    Decidable (ZhitOn G hreg t σ x i) := by
  unfold ZhitOn
  infer_instance

/-- The `{0,1}` indicator of a `Z`-hit at step `i`. -/
noncomputable def ZiOn (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S)
    (x : WalkIndex V d t) (i : ℕ) : ℕ :=
  if ZhitOn G hreg t σ x i then 1 else 0

/-- The number of `Z`-hits of an occurrence walk at middle-window steps. -/
noncomputable def ZcountOn (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S)
    (x : WalkIndex V d t) : ℕ :=
  ∑ i ∈ PoweringData.middleWindow t, ZiOn G hreg t σ x i

/-! ## The `N ≤ Z` dominations -/

omit [Fintype V] [Fintype S] in
/-- Pointwise `NiOn ≤ ZiOn`: `hitByEdgeOn` implies `ZhitOn`, whose condition is one of its
conjuncts. -/
theorem NiOn_le_ZiOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S) (x : WalkIndex V d t) (i : ℕ) :
    NiOn G hreg t sigmaTilde σ x i ≤ ZiOn G hreg t σ x i := by
  unfold NiOn ZiOn
  by_cases h : hitByEdgeOn G hreg t sigmaTilde σ x i
  · rw [ite_eq_left h, ite_eq_left ?_]
    obtain ⟨hpos, hle, hrej, _⟩ := h
    exact ⟨hpos, hle, hrej⟩
  · rw [ite_eq_right h]
    split <;> norm_num

omit [Fintype V] [Fintype S] in
/-- `NcountOn ≤ ZcountOn` (summing `NiOn_le_ZiOn` over the middle window). -/
theorem NcountOn_le_ZcountOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S) (x : WalkIndex V d t) :
    NcountOn G hreg t sigmaTilde σ x ≤ ZcountOn G hreg t σ x := by
  unfold NcountOn ZcountOn
  exact Finset.sum_le_sum fun i _ => NiOn_le_ZiOn G hreg t sigmaTilde σ x i

omit [Fintype S] in
/-- **Second-moment domination `E[NcountOn²] ≤ E[ZcountOn²]`** over the uniform
occurrence-walk measure (monotonicity of the square on nonnegatives). -/
theorem expectNcountSq_le_expectZcountSq [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S) :
    (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((NcountOn G hreg t sigmaTilde σ x : ℝ)) ^ 2) ≤
      (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((ZcountOn G hreg t σ x : ℝ)) ^ 2) := by
  refine Finset.sum_le_sum fun x _ => ?_
  have hle : (NcountOn G hreg t sigmaTilde σ x : ℝ) ≤ (ZcountOn G hreg t σ x : ℝ) := by
    exact_mod_cast NcountOn_le_ZcountOn G hreg t sigmaTilde σ x
  have hn0 : (0 : ℝ) ≤ (NcountOn G hreg t sigmaTilde σ x : ℝ) := Nat.cast_nonneg _
  have hsq : (NcountOn G hreg t sigmaTilde σ x : ℝ) ^ 2 ≤
      (ZcountOn G hreg t σ x : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ hn0 hle 2
  have hw : (0 : ℝ) ≤ 1 / ((walkSpace G hreg t).card : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left hsq hw

/-! ## Counting lemmas for occurrence walks

The step-`i` dart marginal uses that the walk count `walkCount` has all row and column sums equal
to `d^k`, the partition of rejecting darts by edge occurrence, and the handshake identity. -/

omit [Fintype S] [DecidableEq S] in
/-- The occurrence-walk sample space is all of `WalkIndex`. -/
theorem walkSpace_eq_univ (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    walkSpace G hreg t = (Finset.univ : Finset (WalkIndex V d t)) := by
  classical
  unfold walkSpace
  exact Finset.univ_sigma_univ

omit [Fintype S] [DecidableEq S] in
/-- **Row sum.**  The total length-`k` walk count from a fixed start is `d^k`. -/
theorem walkCount_row_sum (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (k : ℕ) (u : V) :
    (∑ v : V, walkCount G hreg k u v) = d ^ k := by
  classical
  have hfib :
      (Finset.univ : Finset (Fin k → Fin d)).card =
        ∑ v : V,
          ((Finset.univ : Finset (Fin k → Fin d)).filter
            (fun c => walkEnd G hreg k u c = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ _)
  calc (∑ v : V, walkCount G hreg k u v)
      = ∑ v : V, ((Finset.univ : Finset (Fin k → Fin d)).filter
          (fun c => walkEnd G hreg k u c = v)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [walkCount, Fintype.card_subtype]
    _ = (Finset.univ : Finset (Fin k → Fin d)).card := hfib.symm
    _ = d ^ k := by simp [Finset.card_univ]

omit [Fintype S] [DecidableEq S] in
/-- **Symmetry of the walk count** (the occurrence walk operator is symmetric). -/
theorem walkCount_symm (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (k : ℕ) (u v : V) :
    walkCount G hreg k u v = walkCount G hreg k v u := by
  have hsymm : ((G.adjCountMatrix ^ k) u v : ℝ) = (G.adjCountMatrix ^ k) v u := by
    have hs : G.adjCountMatrixᵀ = G.adjCountMatrix := G.isSymm_adjCountMatrix
    have h : (G.adjCountMatrix ^ k)ᵀ = G.adjCountMatrix ^ k := by
      rw [Matrix.transpose_pow, hs]
    calc (G.adjCountMatrix ^ k) u v
        = (G.adjCountMatrix ^ k)ᵀ v u := by rw [Matrix.transpose_apply]
      _ = (G.adjCountMatrix ^ k) v u := by rw [h]
  rw [adjCountMatrix_pow_apply_eq_walkCount G hreg k u v,
    adjCountMatrix_pow_apply_eq_walkCount G hreg k v u] at hsymm
  exact_mod_cast hsymm

omit [Fintype S] [DecidableEq S] in
/-- **Column sum.**  The total length-`k` walk count into a fixed endpoint is
`d^k` (row sum plus symmetry). -/
theorem walkCount_col_sum (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (k : ℕ) (v : V) :
    (∑ u : V, walkCount G hreg k u v) = d ^ k := by
  rw [Finset.sum_congr rfl fun u _ => walkCount_symm G hreg k u v]
  exact walkCount_row_sum G hreg k v

omit [Fintype S] [DecidableEq S] in
/-- Row sum of `adjCount` is the incidence degree. -/
theorem sum_adjCount_eq_degreeOn (G : ConstraintGraph V S) {d : ℕ}
    (_hreg : G.IsRegular d) (u : V) :
    (∑ v : V, G.adjCount u v) = G.degreeOn u := by
  classical
  have h := sum_outgoingDart_by_target G u (fun _ => (1 : ℕ))
  simp only [mul_one] at h
  rw [← h]
  rw [Finset.sum_const, Finset.card_univ, card_outgoingDart G u, smul_eq_mul, mul_one]

omit [Fintype S] [DecidableEq S] in
/-- **Handshake for a regular graph.**  `d · |V| = 2 · numEdges`. -/
theorem handshake_regular (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) :
    d * Fintype.card V = 2 * G.numEdges := by
  have hsum : (∑ v : V, G.degreeOn v) = 2 * G.numEdges := G.sum_degreeOn
  rw [Finset.sum_congr rfl fun v _ => hreg v] at hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  exact hsum

/-! ## The rejecting-dart reject-count and its dart-partition identities -/

/-- The rejection indicator of a dart's edge under `σ`, with values in `{0,1} ⊆ ℕ`. -/
noncomputable def dartRejectIndicator (G : ConstraintGraph V S)
    (σ : Assignment V S) (a : Dart G) : ℕ :=
  if ¬ SatisfiesEdge σ (dartEdge G a) then 1 else 0

/-- **The rejecting darts are `{rejecting occurrences} × Bool`.** A dart is an edge occurrence
with an orientation `Bool`, and its edge does not depend on the orientation, so each rejecting
occurrence gives two rejecting darts. -/
def rejectDartOccEquiv (G : ConstraintGraph V S) (σ : Assignment V S) :
    {a : Dart G // ¬ SatisfiesEdge σ (dartEdge G a)} ≃
      ({r : Occ G // ¬ SatisfiesEdge σ (occAt G r)} × Bool) where
  toFun a := (⟨a.1.1, a.2⟩, a.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2⟩
  left_inv a := by cases a with | mk a ha => cases a with | mk r b => rfl
  right_inv p := by cases p with | mk r b => cases r with | mk r hr => rfl

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- **The rejecting-dart count is `2 · unsatCount`.** -/
theorem card_rejectDart (G : ConstraintGraph V S) (σ : Assignment V S) :
    Fintype.card {a : Dart G // ¬ SatisfiesEdge σ (dartEdge G a)} =
      2 * G.unsatCount σ := by
  classical
  rw [Fintype.card_congr (rejectDartOccEquiv G σ), Fintype.card_prod,
    Fintype.card_bool]
  rw [card_occ_subtype (G := G) (p := fun e => ¬ SatisfiesEdge σ e)]
  unfold unsatCount unsatEdges
  ring

/-! ## The diagonal marginal -/

/-- **Leaving weight** `fKernelWeightOcc σ a`: the number of darts with source `a` whose edge is
rejected by `σ`. -/
noncomputable def fKernelWeightOcc (G : ConstraintGraph V S) {d : ℕ}
    (_hreg : G.IsRegular d) (σ : Assignment V S) (a : V) : ℝ :=
  (Fintype.card
    {δ : Dart G // dartSrc G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)} : ℝ)

/-- **Arriving weight** `leftKernelWeightOcc σ a`: the number of darts with target `a` whose edge
is rejected by `σ`. -/
noncomputable def leftKernelWeightOcc (G : ConstraintGraph V S) {d : ℕ}
    (_hreg : G.IsRegular d) (σ : Assignment V S) (a : V) : ℝ :=
  (Fintype.card
    {δ : Dart G // dartTgt G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)} : ℝ)

/-- The mean `E[Zᵢ]` of the step-`i` rejection indicator under the uniform measure on the walk
space. -/
noncomputable def expectZiOcc (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (i : ℕ) : ℝ :=
  (1 / ((walkSpace G hreg t).card : ℝ)) *
    ∑ x ∈ walkSpace G hreg t, (ZiOn G hreg t σ x i : ℝ)

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Peel the last step.**  Running a length-`n+1` walk whose choices are
`Fin.snoc c x` runs the length-`n` walk `c` and then one more step `x`. -/
theorem walkEnd_snoc (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (n : ℕ) (u : V) (c : Fin n → Fin d) (x : Fin d) :
    walkEnd G hreg (n + 1) u (Fin.snoc c x) =
      dartTgt G (dartAt G hreg (walkEnd G hreg n u c) x) := by
  induction n generalizing u with
  | zero =>
      have hc : c = Fin.elim0 := Subsingleton.elim _ _
      subst hc
      rw [walkEnd_succ, walkEnd_zero, walkEnd_zero]
      exact congrArg (fun w => dartTgt G (dartAt G hreg u w))
        (Fin.snoc_last (α := fun _ => Fin d) x Fin.elim0)
  | succ n ih =>
      rw [walkEnd_succ, Fin.snoc_apply_zero (α := fun _ => Fin d)]
      have htail : (fun j : Fin (n + 1) =>
            (Fin.snoc c x : Fin (n + 2) → Fin d) (Fin.succ j)) =
          Fin.snoc (α := fun _ => Fin d) (fun j : Fin n => c (Fin.succ j)) x := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.succ_last]
        · intro k
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [htail, ih, walkEnd_succ]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Walk composition.**  Running a length-`a+b` walk with the choice sequence
`Fin.append p s` is running the length-`a` prefix `p` from `u` and then the
length-`b` suffix `s` from the reached vertex. -/
theorem walkEnd_append (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (a b : ℕ) (u : V) (p : Fin a → Fin d) (s : Fin b → Fin d) :
    walkEnd G hreg (a + b) u (Fin.append p s) =
      walkEnd G hreg b (walkEnd G hreg a u p) s := by
  induction b with
  | zero =>
      have hs : s = Fin.elim0 := Subsingleton.elim _ _
      subst hs
      simp only [walkEnd_zero]
      congr 1
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  | succ b ih =>
      rw [show s = Fin.snoc (α := fun _ => Fin d) (Fin.init s) (s (Fin.last b)) from
        (Fin.snoc_init_self s).symm]
      rw [Fin.append_snoc]
      show walkEnd G hreg ((a + b) + 1) u
          (Fin.snoc (Fin.append p (Fin.init s)) (s (Fin.last b))) =
        walkEnd G hreg (b + 1) (walkEnd G hreg a u p)
          (Fin.snoc (Fin.init s) (s (Fin.last b)))
      rw [walkEnd_snoc, walkEnd_snoc, ih]

omit [Fintype S] [DecidableEq S] in
/-- **Group choices by endpoint.**  Summing a vertex statistic `g` over the
`walkEnd` of all length-`k` choice sequences from `start` weights each endpoint by
its `walkCount`. -/
theorem sum_choices_by_walkEnd (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (k : ℕ) (start : V) (g : V → ℝ) :
    (∑ p : Fin k → Fin d, g (walkEnd G hreg k start p)) =
      ∑ u : V, (walkCount G hreg k start u : ℝ) * g u := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin k → Fin d)))
    (t := (Finset.univ : Finset V))
    (g := fun p => walkEnd G hreg k start p)
    (f := fun p => g (walkEnd G hreg k start p))
    (fun p _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hval : ∀ p ∈ (Finset.univ.filter (fun p => walkEnd G hreg k start p = u)),
      g (walkEnd G hreg k start p) = g u := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [hp.2]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [walkCount, Fintype.card_subtype]

omit [Fintype S] [DecidableEq S] in
/-- **The prefix collapse (master split).**  Cutting a length-`k+m` walk at
position `k`: the prefix choices collapse to the column-regular factor `d^k`,
leaving a free sum over the endpoint `u` and the length-`m` suffix choices `s`. -/
theorem sum_split_walkEnd (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (k m : ℕ) (F : V → (Fin m → Fin d) → ℝ) :
    (∑ start : V, ∑ c : Fin (k + m) → Fin d,
        F (walkEnd G hreg k start (fun r => c (Fin.castAdd m r)))
          (fun r => c (Fin.natAdd k r)))
      = (d : ℝ) ^ k * ∑ u : V, ∑ s : Fin m → Fin d, F u s := by
  classical
  have hreindex : ∀ start : V,
      (∑ c : Fin (k + m) → Fin d,
          F (walkEnd G hreg k start (fun r => c (Fin.castAdd m r)))
            (fun r => c (Fin.natAdd k r)))
        = ∑ p : Fin k → Fin d, ∑ s : Fin m → Fin d, F (walkEnd G hreg k start p) s := by
    intro start
    rw [← Equiv.sum_comp (Fin.appendEquiv k m)
      (fun c => F (walkEnd G hreg k start (fun r => c (Fin.castAdd m r)))
        (fun r => c (Fin.natAdd k r)))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    have hp : (fun r => (Fin.appendEquiv k m (p, s)) (Fin.castAdd m r)) = p := by
      funext r; rw [Fin.appendEquiv_apply, Fin.append_left]
    have hs : (fun r => (Fin.appendEquiv k m (p, s)) (Fin.natAdd k r)) = s := by
      funext r; rw [Fin.appendEquiv_apply, Fin.append_right]
    rw [hp, hs]
  rw [Finset.sum_congr rfl (fun start _ => hreindex start)]
  have hstep : ∀ start : V,
      (∑ p : Fin k → Fin d, ∑ s : Fin m → Fin d, F (walkEnd G hreg k start p) s)
        = ∑ u : V, (walkCount G hreg k start u : ℝ) * ∑ s : Fin m → Fin d, F u s :=
    fun start => sum_choices_by_walkEnd G hreg k start
      (fun u => ∑ s : Fin m → Fin d, F u s)
  rw [Finset.sum_congr rfl (fun start _ => hstep start)]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, walkCount_col_sum, Nat.cast_pow]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Free head choice.**  A statistic of the first choice, summed over all
length-`m'+1` choice sequences, has the `d^{m'}` free-tail multiplicity. -/
theorem sum_head_choice {d : ℕ} (m' : ℕ) (φ : Fin d → ℝ) :
    (∑ s : Fin (m' + 1) → Fin d, φ (s 0)) = (d : ℝ) ^ m' * ∑ c : Fin d, φ c := by
  classical
  have hcomp : (∑ s : Fin (m' + 1) → Fin d, φ (s 0)) =
      ∑ p : Fin d × (Fin m' → Fin d), φ p.1 := by
    rw [← Equiv.sum_comp (choiceSuccEquiv (n := m') (d := d)) (fun p => φ p.1)]
    rfl
  rw [hcomp, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have hcard : Fintype.card (Fin m' → Fin d) = d ^ m' := by
    simp
  rw [hcard, Nat.cast_pow]

omit [Fintype S] [DecidableEq S] in
/-- **Regroup a dart statistic by source.**  Summing over the regular-walk
enumeration `dartAt u ·` at every vertex `u` recovers the sum over all darts. -/
theorem sum_dartAt_eq_sum_dart (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (w : Dart G → ℝ) :
    (∑ u : V, ∑ c : Fin d, w (dartAt G hreg u c)) = ∑ δ : Dart G, w δ := by
  classical
  have h1 : ∀ u : V, (∑ c : Fin d, w (dartAt G hreg u c)) =
      ∑ δ : OutgoingDart G u, w δ.1 :=
    fun u => Equiv.sum_comp (outgoingDartFinEquiv G hreg u).symm
      (fun δ : OutgoingDart G u => w δ.1)
  simp_rw [h1]
  exact Fintype.sum_fiberwise (fun δ : Dart G => dartSrc G δ) w

omit [Fintype S] [DecidableEq S] in
/-- **The single-dart pushforward count.**  For `1 ≤ i ≤ t`, summing any dart
statistic `w` at the step-`i` dart of a uniform occurrence walk gives every dart
the multiplicity `d^{t-1}` (`d^{i-1}` prefix walks into the source × `d^{t-i}` free
suffix choices). -/
theorem sum_walkSpace_stepDart (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (w : Dart G → ℝ) (i : ℕ)
    (hpos : 0 < i) (hle : i ≤ t) :
    (∑ x ∈ walkSpace G hreg t, w (walkStepDart G hreg x i hpos hle)) =
      (d : ℝ) ^ (t - 1) * ∑ δ : Dart G, w δ := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, t = (i - 1) + m := ⟨t - (i - 1), by omega⟩
  subst hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  subst hm'
  -- rewrite the walk-space sum as a `start`/`choice` double sum
  rw [walkSpace, Finset.sum_sigma]
  -- match each step-`i` dart to the split form
  have hpt : ∀ (start : V) (c : Fin ((i - 1) + (m' + 1)) → Fin d),
      w (walkStepDart G hreg ⟨start, c⟩ i hpos hle) =
        (fun (u : V) (s : Fin (m' + 1) → Fin d) => w (dartAt G hreg u (s 0)))
          (walkEnd G hreg (i - 1) start (fun r => c (Fin.castAdd (m' + 1) r)))
          (fun r => c (Fin.natAdd (i - 1) r)) := by
    intro start c
    rfl
  rw [Finset.sum_congr rfl (fun start _ =>
    Finset.sum_congr rfl (fun c _ => hpt start c))]
  rw [sum_split_walkEnd G hreg (i - 1) (m' + 1)
    (fun u s => w (dartAt G hreg u (s 0)))]
  -- evaluate the free suffix sum via the head split, then regroup by source
  have hsuf : ∀ u : V,
      (∑ s : Fin (m' + 1) → Fin d, w (dartAt G hreg u (s 0))) =
        (d : ℝ) ^ m' * ∑ c : Fin d, w (dartAt G hreg u c) :=
    fun u => sum_head_choice m' (fun c => w (dartAt G hreg u c))
  rw [Finset.sum_congr rfl (fun u _ => hsuf u)]
  rw [← Finset.mul_sum, sum_dartAt_eq_sum_dart G hreg w]
  rw [← mul_assoc, ← pow_add,
    show i - 1 + m' = i - 1 + (m' + 1) - 1 from by omega]

omit [Fintype S] in
/-- **The step-`i` dart marginal (diagonal counting).** For `1 ≤ i ≤ t` the step-`i` dart of a
uniform occurrence walk takes every dart with multiplicity `d^{t-1}` (`d^{i-1}` prefix walks into
the source, one dart choice, `d^{t-i}` free suffix choices), so the rejection indicator sums to
`d^{t-1} · (#rejecting darts) = 2·d^{t-1}·unsatCount σ`. This is the factorization of
`Fin t → Fin d` at position `i-1`. -/
theorem sum_ZiOn_eq (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (i : ℕ)
    (hpos : 0 < i) (hle : i ≤ t) :
    (∑ x ∈ walkSpace G hreg t, (ZiOn G hreg t σ x i : ℝ)) =
      2 * (d : ℝ) ^ (t - 1) * (G.unsatCount σ : ℝ) := by
  classical
  have hiff : ∀ x : WalkIndex V d t,
      ZhitOn G hreg t σ x i ↔
        ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x i hpos hle)) := by
    intro x
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨hpos, hle, h⟩
  have hZ : ∀ x : WalkIndex V d t,
      (ZiOn G hreg t σ x i : ℝ) =
        (dartRejectIndicator G σ (walkStepDart G hreg x i hpos hle) : ℝ) := by
    intro x
    unfold ZiOn dartRejectIndicator
    by_cases h : ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x i hpos hle))
    · rw [ite_eq_left ((hiff x).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hz => h ((hiff x).mp hz)), ite_eq_right h]
  rw [Finset.sum_congr rfl (fun x _ => hZ x)]
  rw [sum_walkSpace_stepDart G hreg t
    (fun δ => (dartRejectIndicator G σ δ : ℝ)) i hpos hle]
  have hnat : (∑ δ : Dart G, dartRejectIndicator G σ δ) = 2 * G.unsatCount σ := by
    unfold dartRejectIndicator
    rw [Finset.sum_boole, ← Fintype.card_subtype, card_rejectDart, Nat.cast_id]
  have hsum : (∑ δ : Dart G, (dartRejectIndicator G σ δ : ℝ)) =
      2 * (G.unsatCount σ : ℝ) := by
    exact_mod_cast hnat
  rw [hsum]; ring

omit [Fintype S] in
/-- **Diagonal.** `E[ZiOn] = G.unsatFracOn σ` for `1 ≤ i ≤ t` and `d > 0`: the step-`i` marginal
`2·d^{t-1}·unsatCount` divided by `|walkSpace| = |V|·d^t`, with the handshake
`d·|V| = 2·numEdges`, is `unsatCount / numEdges = unsatFracOn σ`. -/
theorem expectZiOcc_eq_unsatFracOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (i : ℕ)
    (hd : 0 < d) (hpos : 0 < i) (hle : i ≤ t) [Nonempty V] :
    expectZiOcc G hreg t σ i = G.unsatFracOn σ := by
  classical
  rw [expectZiOcc, sum_ZiOn_eq G hreg t σ i hpos hle, walkSpace_card G hreg t,
    unsatFracOn]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hVR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hhand : (d : ℝ) * (Fintype.card V : ℝ) = 2 * (G.numEdges : ℝ) := by
    have := handshake_regular G hreg
    exact_mod_cast this
  have hpow : (d : ℝ) ^ t = (d : ℝ) ^ (t - 1) * (d : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  have hnpos : (0 : ℝ) < (G.numEdges : ℝ) := by
    have : (0 : ℝ) < 2 * (G.numEdges : ℝ) := by rw [← hhand]; exact mul_pos hdR hVR
    linarith
  have hne : (G.numEdges : ℝ) ≠ 0 := hnpos.ne'
  have hpne : ((d : ℝ) ^ (t - 1)) ≠ 0 := by positivity
  have hden : ((Fintype.card V * d ^ t : ℕ) : ℝ) =
      (d : ℝ) ^ (t - 1) * (2 * (G.numEdges : ℝ)) := by
    push_cast
    rw [hpow, ← hhand]; ring
  rw [hden]
  field_simp

/-! ## The off-diagonal terms -/

/-- The cross moment `E[ZᵢZⱼ]` under the uniform measure on the walk space. -/
noncomputable def expectZiZjOcc (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (i j : ℕ) : ℝ :=
  (1 / ((walkSpace G hreg t).card : ℝ)) *
    ∑ x ∈ walkSpace G hreg t,
      (ZiOn G hreg t σ x i : ℝ) * (ZiOn G hreg t σ x j : ℝ)

omit [Fintype S] [DecidableEq S] in
/-- **Quadratic form of the walk operator as a walk-count sum.** For weights `left, f : V → ℝ`,
`⟪genVec left, (normalizedAdj G d)^k (genVec f)⟫` is `(1/d)^k` times the double sum of
`left u · walkCount k u v · f v`. The occurrence-model analogue of `edge_factor_eq_pow_inner`,
proved from `normalizedAdj_pow_apply_eq` and `adjCountMatrix_pow_apply_eq_walkCount`. -/
theorem factored_eq_pow_inner (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (left f : V → ℝ) (k : ℕ) :
    ⟪genVec left, ((normalizedAdj G d) ^ k) (genVec f)⟫ =
      ((d : ℝ)⁻¹) ^ k *
        ∑ a : V, left a * ∑ q : V, (walkCount G hreg k a q : ℝ) * f q := by
  classical
  rw [inner_eq_sum_coord]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpt : ((normalizedAdj G d ^ k) (genVec f)) a =
      ((d : ℝ)⁻¹) ^ k * ∑ q : V, (walkCount G hreg k a q : ℝ) * f q := by
    rw [normalizedAdj_pow_apply_eq]
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hml : (Matrix.toEuclideanLin (G.adjCountMatrix ^ k) (genVec f)) a =
        (G.adjCountMatrix ^ k *ᵥ (WithLp.equiv 2 (V → ℝ)) (genVec f)) a := rfl
    rw [hml]
    rw [show (WithLp.equiv 2 (V → ℝ)) (genVec f) = f from rfl]
    rw [mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [adjCountMatrix_pow_apply_eq_walkCount G hreg k a q]
  rw [genVec_apply, hpt]
  ring

omit [Fintype S] [DecidableEq S] in
/-- **Step-`ℓ` dart from a fixed start.** From a fixed start `v`, the source of the step-`ℓ` dart
is distributed according to `walkCount (ℓ-1) v ·` (not uniformly); the free suffix contributes
`d^{n-ℓ}`. -/
theorem sum_fixedStart_stepDart (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (v : V) (n : ℕ) (w : Dart G → ℝ) (ℓ : ℕ)
    (hpos : 0 < ℓ) (hle : ℓ ≤ n) :
    (∑ c : Fin n → Fin d, w (walkStepDart G hreg ⟨v, c⟩ ℓ hpos hle)) =
      (d : ℝ) ^ (n - ℓ) *
        ∑ u : V, (walkCount G hreg (ℓ - 1) v u : ℝ) *
          ∑ c₀ : Fin d, w (dartAt G hreg u c₀) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, n = (ℓ - 1) + m := ⟨n - (ℓ - 1), by omega⟩
  subst hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  subst hm'
  rw [show (ℓ - 1) + (m' + 1) - ℓ = m' from by omega]
  rw [← Equiv.sum_comp (Fin.appendEquiv (ℓ - 1) (m' + 1))
    (fun c => w (walkStepDart G hreg ⟨v, c⟩ ℓ hpos hle))]
  rw [Fintype.sum_prod_type]
  have hpt : ∀ (p : Fin (ℓ - 1) → Fin d) (s : Fin (m' + 1) → Fin d),
      w (walkStepDart G hreg ⟨v, Fin.appendEquiv (ℓ - 1) (m' + 1) (p, s)⟩ ℓ hpos hle) =
        w (dartAt G hreg (walkEnd G hreg (ℓ - 1) v p) (s 0)) := by
    intro p s
    congr 1
    unfold walkStepDart walkVertex
    dsimp only
    have hchoice : (Fin.appendEquiv (ℓ - 1) (m' + 1) (p, s)) ⟨ℓ - 1, by omega⟩ = s 0 := by
      rw [Fin.appendEquiv_apply,
        show (⟨ℓ - 1, by omega⟩ : Fin ((ℓ - 1) + (m' + 1))) = Fin.natAdd (ℓ - 1) 0 from by
          apply Fin.ext; simp,
        Fin.append_right]
    have hvertex : (fun r : Fin (ℓ - 1) =>
          (Fin.appendEquiv (ℓ - 1) (m' + 1) (p, s)) ⟨r.1, by omega⟩) = p := by
      funext r
      rw [Fin.appendEquiv_apply,
        show (⟨r.1, by omega⟩ : Fin ((ℓ - 1) + (m' + 1))) = Fin.castAdd (m' + 1) r from by
          apply Fin.ext; simp,
        Fin.append_left]
    rw [hvertex, hchoice]
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun s _ => hpt p s))]
  have hhead : ∀ p : Fin (ℓ - 1) → Fin d,
      (∑ s : Fin (m' + 1) → Fin d,
          w (dartAt G hreg (walkEnd G hreg (ℓ - 1) v p) (s 0))) =
        (d : ℝ) ^ m' *
          ∑ c₀ : Fin d, w (dartAt G hreg (walkEnd G hreg (ℓ - 1) v p) c₀) :=
    fun p => sum_head_choice m'
      (fun c₀ => w (dartAt G hreg (walkEnd G hreg (ℓ - 1) v p) c₀))
  rw [Finset.sum_congr rfl (fun p _ => hhead p)]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_choices_by_walkEnd G hreg (ℓ - 1) v
    (fun u => ∑ c₀ : Fin d, w (dartAt G hreg u c₀))

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Last-step target.**  The target of the final (`n`-th) dart of a length-`n`
walk is the walk endpoint. -/
theorem dartTgt_stepDart_last (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (n : ℕ) (x : WalkIndex V d n) (hpos : 0 < n) (hle : n ≤ n) :
    dartTgt G (walkStepDart G hreg x n hpos hle) = walkEnd G hreg n x.1 x.2 := by
  obtain ⟨s, p⟩ := x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold walkStepDart walkVertex
  dsimp only
  conv_rhs => rw [show p = Fin.snoc (α := fun _ => Fin d) (Fin.init p) (p (Fin.last m)) from
    (Fin.snoc_init_self p).symm]
  rw [walkEnd_snoc]
  congr 2

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Prefix stability.**  A step within the prefix `p` (index `ℓ ≤ a`) is
unaffected by appending the suffix `q`. -/
theorem walkStepDart_append_prefix (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {a b : ℕ} (s : V) (p : Fin a → Fin d) (q : Fin b → Fin d)
    (ℓ : ℕ) (hpos : 0 < ℓ) (hℓa : ℓ ≤ a) :
    walkStepDart G hreg ⟨s, Fin.append p q⟩ ℓ hpos (by omega) =
      walkStepDart G hreg ⟨s, p⟩ ℓ hpos hℓa := by
  unfold walkStepDart walkVertex
  dsimp only
  congr 2
  · funext r
    rw [show (⟨r.1, by omega⟩ : Fin (a + b)) = Fin.castAdd b ⟨r.1, by omega⟩ from by
      apply Fin.ext; simp, Fin.append_left]
  · rw [show (⟨ℓ - 1, by omega⟩ : Fin (a + b)) = Fin.castAdd b ⟨ℓ - 1, by omega⟩ from by
      apply Fin.ext; simp, Fin.append_left]

/-- Restricting `Fin.append p q` to its first `a + g` coordinates keeps `p` and
uses only the first `g` coordinates of `q`. -/
theorem append_restrict {d a b g : ℕ} (p : Fin a → Fin d) (q : Fin b → Fin d)
    (hg : g ≤ b) :
    (fun r : Fin (a + g) => Fin.append p q ⟨r.1, by omega⟩) =
      Fin.append p (fun r : Fin g => q ⟨r.1, by omega⟩) := by
  funext r
  refine Fin.addCases ?_ ?_ r
  · intro r'
    rw [show (⟨(Fin.castAdd g r').1, by omega⟩ : Fin (a + b)) = Fin.castAdd b r' from by
      apply Fin.ext; simp, Fin.append_left, Fin.append_left]
  · intro r'
    rw [show (⟨(Fin.natAdd a r').1, by omega⟩ : Fin (a + b)) =
        Fin.natAdd a ⟨r'.1, by omega⟩ from by
      apply Fin.ext; simp, Fin.append_right, Fin.append_right]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Suffix shift.**  A step `a + g + 1` (in the suffix `q`) of the appended walk
is the step `g + 1` of the suffix walk started from the prefix endpoint. -/
theorem walkStepDart_append_suffix (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) {a b : ℕ} (s : V) (p : Fin a → Fin d) (q : Fin b → Fin d)
    (g : ℕ) (hle : a + g + 1 ≤ a + b) :
    walkStepDart G hreg ⟨s, Fin.append p q⟩ (a + g + 1) (by omega) hle =
      walkStepDart G hreg ⟨walkEnd G hreg a s p, q⟩ (g + 1) (by omega) (by omega) := by
  unfold walkStepDart walkVertex
  dsimp only
  congr 1
  · show walkEnd G hreg (a + g) s (fun r : Fin (a + g) => Fin.append p q ⟨r.1, by omega⟩) =
        walkEnd G hreg g (walkEnd G hreg a s p) (fun r : Fin g => q ⟨r.1, by omega⟩)
    rw [append_restrict p q (by omega)]
    exact walkEnd_append G hreg a g s p (fun r : Fin g => q ⟨r.1, by omega⟩)
  · show Fin.append p q ⟨a + g, by omega⟩ = q ⟨g, by omega⟩
    rw [show (⟨a + g, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨g, by omega⟩ from by
      apply Fin.ext; simp, Fin.append_right]

omit [Fintype S] [DecidableEq S] in
/-- **Two-dart count.** For `1 ≤ i < j ≤ t`, the sum over the walk space of a product of dart
statistics at the step-`i` and step-`j` darts factors into `d^{i-1}` prefix walks into the
step-`i` dart, a gap walk of length `j-i-1` to the source of the step-`j` dart, and `d^{t-j}` free
suffix choices. -/
theorem sum_walkSpace_twoStepDart (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (w₁ w₂ : Dart G → ℝ) (i j : ℕ)
    (hpos : 0 < i) (hij : i < j) (hjle : j ≤ t) :
    (∑ x ∈ walkSpace G hreg t,
        w₁ (walkStepDart G hreg x i hpos (by omega)) *
          w₂ (walkStepDart G hreg x j (by omega) hjle))
      = (d : ℝ) ^ ((i - 1) + (t - j)) *
          ∑ δ : Dart G, w₁ δ *
            ∑ u : V, (walkCount G hreg (j - i - 1) (dartTgt G δ) u : ℝ) *
              ∑ c₀ : Fin d, w₂ (dartAt G hreg u c₀) := by
  classical
  obtain ⟨Su, rfl⟩ : ∃ Su, t = i + Su := ⟨t - i, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, j = i + g + 1 := ⟨j - i - 1, by omega⟩
  set W : Dart G → ℝ := fun δ => w₁ δ *
    ((d : ℝ) ^ (Su - (g + 1)) *
      ∑ u : V, (walkCount G hreg g (dartTgt G δ) u : ℝ) *
        ∑ c₀ : Fin d, w₂ (dartAt G hreg u c₀)) with hW
  have hreduce : (∑ x ∈ walkSpace G hreg (i + Su),
        w₁ (walkStepDart G hreg x i hpos (by omega)) *
          w₂ (walkStepDart G hreg x (i + g + 1) (by omega) (by omega)))
      = ∑ x ∈ walkSpace G hreg i, W (walkStepDart G hreg x i hpos (le_refl i)) := by
    rw [walkSpace, Finset.sum_sigma, walkSpace, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun start _ => ?_
    rw [← Equiv.sum_comp (Fin.appendEquiv i Su)
      (fun c => w₁ (walkStepDart G hreg ⟨start, c⟩ i hpos (by omega)) *
        w₂ (walkStepDart G hreg ⟨start, c⟩ (i + g + 1) (by omega) (by omega)))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pre _ => ?_
    have hpt : ∀ suffix : Fin Su → Fin d,
        w₁ (walkStepDart G hreg ⟨start, Fin.appendEquiv i Su (pre, suffix)⟩ i hpos
              (by omega)) *
          w₂ (walkStepDart G hreg ⟨start, Fin.appendEquiv i Su (pre, suffix)⟩ (i + g + 1)
              (by omega) (by omega)) =
          w₁ (walkStepDart G hreg ⟨start, pre⟩ i hpos (le_refl i)) *
            w₂ (walkStepDart G hreg ⟨walkEnd G hreg i start pre, suffix⟩ (g + 1)
              (by omega) (by omega)) := by
      intro suffix
      have happ : (Fin.appendEquiv i Su (pre, suffix)) = Fin.append pre suffix := by
        funext a; rw [Fin.appendEquiv_apply]
      rw [happ, walkStepDart_append_prefix G hreg start pre suffix i hpos (le_refl i),
        walkStepDart_append_suffix G hreg start pre suffix g (by omega)]
    rw [Finset.sum_congr rfl (fun suffix _ => hpt suffix), ← Finset.mul_sum,
      sum_fixedStart_stepDart G hreg (walkEnd G hreg i start pre) Su w₂ (g + 1)
        (by omega) (by omega), hW]
    dsimp only
    rw [dartTgt_stepDart_last G hreg i ⟨start, pre⟩ hpos (le_refl i)]
    rfl
  rw [hreduce, sum_walkSpace_stepDart G hreg i W i hpos (le_refl i), hW]
  -- simplify the exponents and reorder the sum
  rw [show i + Su - (i + g + 1) = Su - (g + 1) from by omega,
    show i + g + 1 - i - 1 = g from by omega]
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [pow_add]
  ring

omit [Fintype V] [Fintype S] in
/-- Rejecting outgoing darts from `u`, enumerated by the regular dart index,
sum to the leaving rejecting-dart weight `fKernelWeightOcc σ u`. -/
theorem sum_dartAt_reject_eq_fKernelWeightOcc (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (u : V) :
    (∑ c : Fin d, (dartRejectIndicator G σ (dartAt G hreg u c) : ℝ)) =
      fKernelWeightOcc G hreg σ u := by
  classical
  unfold fKernelWeightOcc
  have hcard :
      Fintype.card {c : Fin d // ¬ SatisfiesEdge σ (dartEdge G (dartAt G hreg u c))} =
        Fintype.card {δ : Dart G // dartSrc G δ = u ∧
          ¬ SatisfiesEdge σ (dartEdge G δ)} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun c =>
          ⟨dartAt G hreg u c.1, dartAt_src G hreg u c.1, c.2⟩
        invFun := fun δ =>
          ⟨outgoingDartFinEquiv G hreg u ⟨δ.1, δ.2.1⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have hδ :
          dartAt G hreg u (outgoingDartFinEquiv G hreg u ⟨δ.1, δ.2.1⟩) = δ.1 := by
        simp [dartAt]
      simpa [hδ] using δ.2.2
    · intro c
      apply Subtype.ext
      simp [dartAt]
    · intro δ
      apply Subtype.ext
      simp [dartAt]
  have hsumNat :
      (∑ c : Fin d, dartRejectIndicator G σ (dartAt G hreg u c)) =
        Fintype.card {c : Fin d // ¬ SatisfiesEdge σ (dartEdge G (dartAt G hreg u c))} := by
    unfold dartRejectIndicator
    rw [Finset.sum_boole, Fintype.card_subtype]
    simp
  calc
    (∑ c : Fin d, (dartRejectIndicator G σ (dartAt G hreg u c) : ℝ))
        = (Fintype.card {c : Fin d //
            ¬ SatisfiesEdge σ (dartEdge G (dartAt G hreg u c))} : ℝ) := by
          exact_mod_cast hsumNat
    _ = (Fintype.card {δ : Dart G // dartSrc G δ = u ∧
          ¬ SatisfiesEdge σ (dartEdge G δ)} : ℝ) := by rw [hcard]

omit [Fintype S] in
/-- Rejecting darts grouped by target produce the arriving rejecting-dart weight. -/
theorem sum_rejectDart_by_target (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (F : V → ℝ) :
    (∑ δ : Dart G, (dartRejectIndicator G σ δ : ℝ) * F (dartTgt G δ)) =
      ∑ a : V, leftKernelWeightOcc G hreg σ a * F a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Dart G)))
    (t := (Finset.univ : Finset V))
    (g := fun δ => dartTgt G δ)
    (f := fun δ => (dartRejectIndicator G σ δ : ℝ) * F (dartTgt G δ))
    (fun δ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hconst : ∀ δ ∈ (Finset.univ.filter (fun δ : Dart G => dartTgt G δ = a)),
      (dartRejectIndicator G σ δ : ℝ) * F (dartTgt G δ) =
        (dartRejectIndicator G σ δ : ℝ) * F a := by
    intro δ hδ
    rw [Finset.mem_filter] at hδ
    rw [hδ.2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  congr 1
  unfold leftKernelWeightOcc
  have hcard :
      (∑ δ ∈ Finset.univ.filter (fun δ : Dart G => dartTgt G δ = a),
          dartRejectIndicator G σ δ) =
        Fintype.card {δ : Dart G // dartTgt G δ = a ∧
          ¬ SatisfiesEdge σ (dartEdge G δ)} := by
    unfold dartRejectIndicator
    rw [Finset.sum_boole, Fintype.card_subtype]
    apply congrArg Finset.card
    ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact_mod_cast hcard

omit [Fintype S] in
/-- **Off-diagonal factorization (two cuts).** For window indices `1 ≤ i < j ≤ t`, the cross sum
factors at the cut positions `i-1` and `j-1`: `d^{i-1}` prefix walks into the step-`i` source, a
rejecting step-`i` dart, a gap walk of length `j-i-1`, a rejecting step-`j` dart, and `d^{t-j}`
free suffix choices. Grouping the two rejecting darts by the target of the first and the source
of the second gives the weights `leftKernelWeightOcc` and `fKernelWeightOcc` around the gap walk
count:

  `∑_x ZiOn·ZjOn
     = d^{(i-1)+(t-j)} · ∑_a leftKernelWeightOcc σ a
         · ∑_q #(len-(j-i-1) walks a→q) · fKernelWeightOcc σ q`. -/
theorem sum_ZiZjOn_eq_factored (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (i j : ℕ)
    (hpos : 0 < i) (hij : i < j) (hjle : j ≤ t) :
    (∑ x ∈ walkSpace G hreg t,
        (ZiOn G hreg t σ x i : ℝ) * (ZiOn G hreg t σ x j : ℝ)) =
      (d : ℝ) ^ ((i - 1) + (t - j)) *
        ∑ a : V, leftKernelWeightOcc G hreg σ a *
          ∑ q : V, (walkCount G hreg (j - i - 1) a q : ℝ) *
            fKernelWeightOcc G hreg σ q := by
  classical
  let R : Dart G → ℝ := fun δ => (dartRejectIndicator G σ δ : ℝ)
  have hile : i ≤ t := by omega
  have hjpos : 0 < j := by omega
  have hZi : ∀ x : WalkIndex V d t,
      (ZiOn G hreg t σ x i : ℝ) =
        R (walkStepDart G hreg x i hpos hile) := by
    intro x
    have hiff : ZhitOn G hreg t σ x i ↔
        ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x i hpos hile)) := by
      constructor
      · rintro ⟨_, _, h⟩
        exact h
      · intro h
        exact ⟨hpos, hile, h⟩
    unfold ZiOn R dartRejectIndicator
    by_cases h : ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x i hpos hile))
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hz => h (hiff.mp hz)), ite_eq_right h]
  have hZj : ∀ x : WalkIndex V d t,
      (ZiOn G hreg t σ x j : ℝ) =
        R (walkStepDart G hreg x j hjpos hjle) := by
    intro x
    have hiff : ZhitOn G hreg t σ x j ↔
        ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x j hjpos hjle)) := by
      constructor
      · rintro ⟨_, _, h⟩
        exact h
      · intro h
        exact ⟨hjpos, hjle, h⟩
    unfold ZiOn R dartRejectIndicator
    by_cases h : ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x j hjpos hjle))
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hz => h (hiff.mp hz)), ite_eq_right h]
  rw [Finset.sum_congr rfl (fun x _ => by rw [hZi x, hZj x])]
  rw [sum_walkSpace_twoStepDart G hreg t R R i j hpos hij hjle]
  dsimp only [R]
  congr 1
  rw [Finset.sum_congr rfl (fun δ _ => ?_)]
  · exact sum_rejectDart_by_target G hreg σ
      (fun a => ∑ q : V, (walkCount G hreg (j - i - 1) a q : ℝ) *
        fKernelWeightOcc G hreg σ q)
  · rw [Finset.sum_congr rfl (fun q _ => ?_)]
    rw [sum_dartAt_reject_eq_fKernelWeightOcc G hreg σ q]

omit [Fintype S] in
/-- **Off-diagonal terms as a quadratic form.** For window indices `1 ≤ i < j ≤ t` (with
`2 ≤ t`) and `d > 0`, `E[ZᵢZⱼ]` is a quadratic form of the `(j-i-1)`-th power of the
`d`-regular walk operator `normalizedAdj G d` on the arriving and leaving weights:

  `E[ZᵢZⱼ] = (d^{t-2}/|walkSpace|)
       · ⟪genVec leftKernelWeightOcc σ, (normalizedAdj G d)^{j-i-1}
             (genVec fKernelWeightOcc σ)⟫`.

The proof combines `sum_ZiZjOn_eq_factored` with `factored_eq_pow_inner`; the powers combine as
`d^{(i-1)+(t-j)} · d^{j-i-1} = d^{t-2}`. -/
theorem expectZiZjOcc_eq_pow_inner (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (σ : Assignment V S) (i j : ℕ)
    (hd : 0 < d) (hpos : 0 < i) (hij : i < j) (hjle : j ≤ t) (ht : 2 ≤ t)
    [Nonempty V] :
    expectZiZjOcc G hreg t σ i j =
      ((d : ℝ) ^ (t - 2) / ((walkSpace G hreg t).card : ℝ)) *
        ⟪genVec (leftKernelWeightOcc G hreg σ),
          ((normalizedAdj G d) ^ (j - i - 1))
            (genVec (fKernelWeightOcc G hreg σ))⟫ := by
  classical
  rw [expectZiZjOcc, sum_ZiZjOn_eq_factored G hreg t σ i j hpos hij hjle,
    factored_eq_pow_inner G hreg (leftKernelWeightOcc G hreg σ)
      (fKernelWeightOcc G hreg σ) (j - i - 1)]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hcardne : ((walkSpace G hreg t).card : ℝ) ≠ 0 := by
    rw [walkSpace_card G hreg t]
    have : 0 < Fintype.card V * d ^ t := Nat.mul_pos Fintype.card_pos (pow_pos hd t)
    positivity
  -- `d^{t-2} = d^{(i-1)+(t-j)} · d^{j-i-1}`
  rw [show ((d : ℝ) ^ (t - 2)) =
      (d : ℝ) ^ ((i - 1) + (t - j)) * (d : ℝ) ^ (j - i - 1) by
    rw [← pow_add]; congr 1; omega]
  rw [inv_pow]
  field_simp

/-! ## Norm bounds -/

omit [Fintype S] [Fintype V] in
/-- `0 ≤ fKernelWeightOcc σ a`. -/
theorem fKernelWeightOcc_nonneg (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (a : V) :
    0 ≤ fKernelWeightOcc G hreg σ a := by
  rw [fKernelWeightOcc]; positivity

omit [Fintype S] [Fintype V] in
/-- `0 ≤ leftKernelWeightOcc σ a`. -/
theorem leftKernelWeightOcc_nonneg (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (a : V) :
    0 ≤ leftKernelWeightOcc G hreg σ a := by
  rw [leftKernelWeightOcc]; positivity

omit [Fintype S] [Fintype V] in
/-- **Coordinate bound.**  `fKernelWeightOcc σ a ≤ d` (rejecting outgoing darts at
`a` are at most the outgoing degree `d`). -/
theorem fKernelWeightOcc_le_d (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (a : V) :
    fKernelWeightOcc G hreg σ a ≤ (d : ℝ) := by
  classical
  rw [fKernelWeightOcc]
  have hsub : Fintype.card
      {δ : Dart G // dartSrc G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)} ≤
      Fintype.card (OutgoingDart G a) := by
    apply Fintype.card_le_of_injective
      (fun x => (⟨x.1, x.2.1⟩ : OutgoingDart G a))
    intro x y hxy
    simp only [Subtype.mk.injEq] at hxy
    exact Subtype.ext hxy
  rw [card_outgoingDart G a, hreg a] at hsub
  exact_mod_cast hsub

omit [Fintype S] in
/-- **Coordinate bound (arriving).**  `leftKernelWeightOcc σ a ≤ d`. -/
theorem leftKernelWeightOcc_le_d (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (a : V) :
    leftKernelWeightOcc G hreg σ a ≤ (d : ℝ) := by
  classical
  rw [leftKernelWeightOcc]
  -- rejecting arriving darts ≤ arriving darts; arriving degree = d by symmetry.
  have hsub : Fintype.card
      {δ : Dart G // dartTgt G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)} ≤
      Fintype.card {δ : Dart G // dartTgt G δ = a} :=
    Fintype.card_le_of_injective
      (fun x => (⟨x.1, x.2.1⟩ : {δ : Dart G // dartTgt G δ = a}))
      (by intro x y hxy; simp only [Subtype.mk.injEq] at hxy; exact Subtype.ext hxy)
  have hin : Fintype.card {δ : Dart G // dartTgt G δ = a} = G.degreeOn a := by
    rw [← sum_adjCount_eq_degreeOn G hreg a, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise
        (f := fun δ => dartSrc G δ) (t := (Finset.univ : Finset V))
        (fun δ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [G.adjCount_symm a p, ← card_dartFromTo G p a, Fintype.card_subtype]
    congr 1
    ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hin, hreg a] at hsub
  exact_mod_cast hsub

omit [Fintype S] in
/-- **Total leaving weight.** `∑_a fKernelWeightOcc σ a = 2·unsatCount σ` (the rejecting darts
partitioned by source). -/
theorem sum_fKernelWeightOcc (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) :
    (∑ a : V, fKernelWeightOcc G hreg σ a) = 2 * (G.unsatCount σ : ℝ) := by
  classical
  rw [show (∑ a : V, fKernelWeightOcc G hreg σ a) =
      ∑ a : V, (Fintype.card
        {δ : Dart G // dartSrc G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)} : ℝ) from rfl]
  rw [← Nat.cast_sum]
  have hcard : (∑ a : V, Fintype.card
      {δ : Dart G // dartSrc G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)}) =
      Fintype.card {δ : Dart G // ¬ SatisfiesEdge σ (dartEdge G δ)} := by
    rw [Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun δ => dartSrc G δ) (t := (Finset.univ : Finset V))
      (fun δ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.card_subtype]
    congr 1
    ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hcard, card_rejectDart G σ]
  push_cast
  ring

omit [Fintype S] in
/-- **Total arriving weight.** `∑_a leftKernelWeightOcc σ a = 2·unsatCount σ` (the rejecting
darts partitioned by target). -/
theorem sum_leftKernelWeightOcc (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) :
    (∑ a : V, leftKernelWeightOcc G hreg σ a) = 2 * (G.unsatCount σ : ℝ) := by
  classical
  rw [show (∑ a : V, leftKernelWeightOcc G hreg σ a) =
      ∑ a : V, (Fintype.card
        {δ : Dart G // dartTgt G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)} : ℝ) from rfl]
  rw [← Nat.cast_sum]
  have hcard : (∑ a : V, Fintype.card
      {δ : Dart G // dartTgt G δ = a ∧ ¬ SatisfiesEdge σ (dartEdge G δ)}) =
      Fintype.card {δ : Dart G // ¬ SatisfiesEdge σ (dartEdge G δ)} := by
    rw [Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun δ => dartTgt G δ) (t := (Finset.univ : Finset V))
      (fun δ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.card_subtype]
    congr 1
    ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hcard, card_rejectDart G σ]
  push_cast
  ring

omit [Fintype S] in
/-- **Total leaving weight as a density.** For `d > 0`, `∑_a fKernelWeightOcc σ a` equals
`unsatFracOn σ` times the number `d·|V|` of darts. -/
theorem sum_fKernelWeightOcc_eq_unsatFracOn (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (hd : 0 < d) [Nonempty V] :
    (∑ a : V, fKernelWeightOcc G hreg σ a) =
      G.unsatFracOn σ * ((d : ℝ) * (Fintype.card V : ℝ)) := by
  rw [sum_fKernelWeightOcc G hreg σ, unsatFracOn]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hVR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hhand : (d : ℝ) * (Fintype.card V : ℝ) = 2 * (G.numEdges : ℝ) := by
    have := handshake_regular G hreg; exact_mod_cast this
  rw [hhand]
  have hne : (G.numEdges : ℝ) ≠ 0 := by
    have h2 : (0 : ℝ) < 2 * (G.numEdges : ℝ) := by rw [← hhand]; exact mul_pos hdR hVR
    have : (0 : ℝ) < (G.numEdges : ℝ) := by linarith
    exact this.ne'
  field_simp

omit [Fintype S] in
theorem sum_leftKernelWeightOcc_eq_unsatFracOn (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (hd : 0 < d) [Nonempty V] :
    (∑ a : V, leftKernelWeightOcc G hreg σ a) =
      G.unsatFracOn σ * ((d : ℝ) * (Fintype.card V : ℝ)) := by
  rw [sum_leftKernelWeightOcc G hreg σ, unsatFracOn]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hVR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hhand : (d : ℝ) * (Fintype.card V : ℝ) = 2 * (G.numEdges : ℝ) := by
    have := handshake_regular G hreg; exact_mod_cast this
  rw [hhand]
  have hne : (G.numEdges : ℝ) ≠ 0 := by
    have h2 : (0 : ℝ) < 2 * (G.numEdges : ℝ) := by rw [← hhand]; exact mul_pos hdR hVR
    have : (0 : ℝ) < (G.numEdges : ℝ) := by linarith
    exact this.ne'
  field_simp

omit [Fintype S] in
/-- **Norm bound (leaving weight).** `‖genVec (fKernelWeightOcc σ)‖² ≤ unsatFracOn σ · d²·|V|`,
from the coordinate bound `≤ d`, nonnegativity, and the total weight, via `∑ g² ≤ d·∑ g`. -/
theorem norm_sq_genVec_fKernelWeightOcc_le (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (hd : 0 < d) [Nonempty V] :
    ‖genVec (fKernelWeightOcc G hreg σ)‖ ^ 2 ≤
      G.unsatFracOn σ * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [norm_sq_genVec]
  have hsq : ∑ a : V, (fKernelWeightOcc G hreg σ a) ^ 2 ≤
      (d : ℝ) * ∑ a : V, fKernelWeightOcc G hreg σ a :=
    sum_sq_le_bound_mul_sum (fKernelWeightOcc G hreg σ) (d : ℝ)
      (fKernelWeightOcc_nonneg G hreg σ) (fKernelWeightOcc_le_d G hreg σ)
  rw [sum_fKernelWeightOcc_eq_unsatFracOn G hreg σ hd] at hsq
  refine le_trans hsq ?_
  apply le_of_eq
  ring

omit [Fintype S] in
/-- **Norm bound (arriving weight).**  `‖genVec (leftKernelWeightOcc σ)‖² ≤
unsatFracOn σ · d²·|V|`. -/
theorem norm_sq_genVec_leftKernelWeightOcc_le (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (hd : 0 < d) [Nonempty V] :
    ‖genVec (leftKernelWeightOcc G hreg σ)‖ ^ 2 ≤
      G.unsatFracOn σ * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) := by
  rw [norm_sq_genVec]
  have hsq : ∑ a : V, (leftKernelWeightOcc G hreg σ a) ^ 2 ≤
      (d : ℝ) * ∑ a : V, leftKernelWeightOcc G hreg σ a :=
    sum_sq_le_bound_mul_sum (leftKernelWeightOcc G hreg σ) (d : ℝ)
      (leftKernelWeightOcc_nonneg G hreg σ) (leftKernelWeightOcc_le_d G hreg σ)
  rw [sum_leftKernelWeightOcc_eq_unsatFracOn G hreg σ hd] at hsq
  refine le_trans hsq ?_
  apply le_of_eq
  ring

omit [Fintype S] in
/-- **Norm bound for the orthogonal part.** `‖perpVec (fKernelWeightOcc σ)‖² ≤
unsatFracOn σ · d²·|V|`, by Pythagoras from the bound on the full vector. -/
theorem norm_sq_perpVec_fKernelWeightOcc_le (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (σ : Assignment V S) (hd : 0 < d) [Nonempty V] :
    ‖perpVec (fKernelWeightOcc G hreg σ)‖ ^ 2 ≤
      G.unsatFracOn σ * ((d : ℝ) ^ 2 * (Fintype.card V : ℝ)) :=
  le_trans (norm_sq_perpVec_le_norm_sq_genVec (fKernelWeightOcc G hreg σ))
    (norm_sq_genVec_fKernelWeightOcc_le G hreg σ hd)

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
