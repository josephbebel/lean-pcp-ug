import Slice.LowDegreeTest.Matching.CompletionFibers
import Slice.LowDegreeTest.BooleanCube.Junta
import Slice.LowDegreeTest.Lemma62.Claim65GlobalPolynomial
import Slice.LowDegreeTest.AssGraphExtraction
import Slice.LowDegreeTest.AssSmallDistance
import Slice.LowDegreeTest.UniformSlicePermutation
import Probability.Events.Basic
import Probability.Events.ProductConditioning
import PCP.ALMSS.Plurality
import PCP.RobustLTC.Amplify
import Probability.Average.Fubini
import Probability.Average.L2Triangle
import Slice.Harmonic.CharacterNorm.Hypergeometric
import Boolean.Hypercontractivity.BonamiBeckner
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The low-degree tester on the Boolean cube

This file first records the semantics of a randomized nonadaptive tester
(`FiniteQueryTest`): a finite seed space, a query tuple for each seed, and an
acceptance predicate applied to the answers returned by the oracle.  Completeness and
soundness are propositions about this object.

It then formalizes the low-degree tester for functions on the Boolean cube with values in an
abelian group, following the recursive restriction test of Amireddy, Srinivasan and Sudan
[ASS23]: the constant-function pair test, the exhaustive terminal test, one recursive
restriction step, the small-distance analysis (which uses estimates of Polyanskiy on the
Hamming sphere), and the high/middle/low distance recursion.  The main result is TR26-152
Theorem 2.1 (`exists_gridTester`), with an explicit exponential query bound, and its lift to
perfect-matching completions used by Algorithm 1 (`exists_matchingLiftTester`).

## References

* [ASS23] P. Amireddy, S. Srinivasan, M. Sudan, *Low-Degree Testing over Grids*.
* [TR26-152] Amireddy, Behera, Srinivasan, Sudan, Willumsgaard, *Low-Degree Testing Over
  Boolean Slices*.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- A finite randomized nonadaptive query test from `D` to `G` using `q` queries.

The query tuple is kept explicit, including its dependence on the random seed.
This permits repeated query locations and leaves the eventual cube-test
acceptance predicate independent of the oracle being tested.
-/
structure FiniteQueryTest (D G : Type*) (q : ℕ) where
  Seed : Type*
  seedFintype : Fintype Seed
  seedNonempty : Nonempty Seed
  query : Seed → Fin q → D
  accepts : Seed → (Fin q → G) → Prop

namespace FiniteQueryTest

/-- The tuple of answers returned by an oracle on a fixed random seed. -/
def oracleView (T : FiniteQueryTest D G q) (f : D → G) (r : T.Seed) : Fin q → G :=
  fun i => f (T.query r i)

/-- The acceptance event induced by the tester and an oracle. -/
def acceptanceEvent (T : FiniteQueryTest D G q) (f : D → G) (r : T.Seed) : Prop :=
  T.accepts r (T.oracleView f r)

/-- The rejection event induced by the tester and an oracle. -/
def rejectionEvent (T : FiniteQueryTest D G q) (f : D → G) (r : T.Seed) : Prop :=
  ¬ T.acceptanceEvent f r

/-- Rejection probability under the uniform distribution on the seed space. -/
noncomputable def rejectionProbability (T : FiniteQueryTest D G q) (f : D → G) : ℝ := by
  letI : Fintype T.Seed := T.seedFintype
  exact Probability.eventProb (T.rejectionEvent f)

/-- The paper's perfect-completeness property for an arbitrary valid-function
predicate. -/
def PerfectCompleteness (T : FiniteQueryTest D G q)
    (valid : (D → G) → Prop) : Prop :=
  ∀ f, valid f → ∀ r, T.acceptanceEvent f r

@[simp]
theorem oracleView_apply (T : FiniteQueryTest D G q) (f : D → G)
    (r : T.Seed) (i : Fin q) : T.oracleView f r i = f (T.query r i) :=
  rfl

@[simp]
theorem acceptanceEvent_apply (T : FiniteQueryTest D G q) (f : D → G)
    (r : T.Seed) : T.acceptanceEvent f r = T.accepts r (fun i => f (T.query r i)) :=
  rfl

@[simp]
theorem rejectionEvent_apply (T : FiniteQueryTest D G q) (f : D → G)
    (r : T.Seed) : T.rejectionEvent f r = ¬ T.accepts r (fun i => f (T.query r i)) :=
  rfl

/-- Independent OR repetition of a finite query test.  A repeated seed is a
tuple of independent base seeds, and the repeated test accepts exactly when
every base execution accepts. -/
noncomputable abbrev independentOrRepeat {D G : Type*} {q : ℕ}
    (T : FiniteQueryTest D G q) (c : ℕ) :
    FiniteQueryTest D G (c * q) := by
  letI : Fintype T.Seed := T.seedFintype
  exact
    { Seed := Fin c → T.Seed
      seedFintype := inferInstance
      seedNonempty := ⟨fun _ => Classical.choice T.seedNonempty⟩
      query := fun seeds index =>
        let pair := finProdFinEquiv.symm index
        T.query (seeds pair.1) pair.2
      accepts := fun seeds answers =>
        ∀ j : Fin c, T.accepts (seeds j)
          (fun i => answers (finProdFinEquiv (j, i))) }

lemma independentOrRepeat_acceptanceEvent {D G : Type*} {q c : ℕ}
    (T : FiniteQueryTest D G q) (f : D → G)
    (seeds : (independentOrRepeat T c).Seed) :
    (independentOrRepeat T c).acceptanceEvent f seeds ↔
      ∀ j : Fin c, T.acceptanceEvent f (seeds j) := by
  simp only [FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView]
  constructor
  · intro h j
    change T.accepts (seeds j) (fun i => f (T.query (seeds j) i))
    simpa only [Equiv.symm_apply_apply] using h j
  · intro h j
    change ∀ j : Fin c,
      T.accepts (seeds j) (fun i => f (T.query (seeds j) i)) at h
    simpa only [Equiv.symm_apply_apply] using h j

/-- Exact rejection probability under independent OR repetition. -/
lemma independentOrRepeat_rejectionProbability {D G : Type*} {q c : ℕ}
    (T : FiniteQueryTest D G q) (f : D → G) :
    (independentOrRepeat T c).rejectionProbability f =
      1 - (1 - T.rejectionProbability f) ^ c := by
  let : Fintype T.Seed := T.seedFintype
  let : Nonempty T.Seed := T.seedNonempty
  let Accept : T.Seed → Prop := T.acceptanceEvent f
  let AllAccept : (Fin c → T.Seed) → Prop := fun seeds =>
    ∀ j : Fin c, Accept (seeds j)
  have hevent :
      (independentOrRepeat T c).rejectionEvent f =
        (fun seeds : Fin c → T.Seed => ¬ AllAccept seeds) := by
    funext seeds
    exact propext (not_congr (independentOrRepeat_acceptanceEvent T f seeds))
  change Probability.eventProb ((independentOrRepeat T c).rejectionEvent f) =
    1 - (1 - Probability.eventProb (T.rejectionEvent f)) ^ c
  rw [hevent]
  have hcompAll := Probability.eventProb_not_eq_one_sub AllAccept
  have hall :=
    PCP.HitterSampler.independent_all_eventProb_eq_pow
      (Rand := T.Seed) (A := Accept) c
  have hcompAccept := Probability.eventProb_not_eq_one_sub Accept
  have hrejection : T.rejectionEvent f = fun seed => ¬ Accept seed := by rfl
  rw [hcompAll, hall, hrejection, hcompAccept]
  ring

lemma independentOrRepeat_perfectCompleteness {D G : Type*} {q c : ℕ}
    (T : FiniteQueryTest D G q) {valid : (D → G) → Prop}
    (hT : T.PerfectCompleteness valid) :
    (independentOrRepeat T c).PerfectCompleteness valid := by
  intro f hf seeds
  rw [independentOrRepeat_acceptanceEvent]
  intro j
  exact hT f hf (seeds j)

/-- The amplification step used by ASS23: if one execution
rejects with probability at least `delta/c`, then `c` independent executions
reject with probability at least `delta/2`. -/
lemma independentOrRepeat_rejectionProbability_ge_half
    {D G : Type*} {q c : ℕ} (T : FiniteQueryTest D G q)
    (hc : 0 < c) (f : D → G) {delta : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hbase : delta / (c : ℝ) ≤ T.rejectionProbability f) :
    delta / 2 ≤ (independentOrRepeat T c).rejectionProbability f := by
  let p := T.rejectionProbability f
  let : Fintype T.Seed := T.seedFintype
  have hp0 : 0 ≤ p := by
    dsimp [p, FiniteQueryTest.rejectionProbability]
    exact Probability.eventProb_nonneg _
  have hp1 : p ≤ 1 := by
    dsimp [p, FiniteQueryTest.rejectionProbability]
    exact Probability.eventProb_le_one _
  have hbase' : 1 - p ≤ 1 - delta / (c : ℝ) := by linarith
  have hpow : (1 - p) ^ c ≤ (1 - delta / (c : ℝ)) ^ c :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp1) hbase' c
  calc
    delta / 2 ≤ 1 - (1 - delta / (c : ℝ)) ^ c :=
      PCP.RobustLTC.Amplify.one_sub_pow_le_one_sub_half_mul
        hc hdelta0 hdelta1
    _ ≤ 1 - (1 - p) ^ c := by linarith
    _ = (independentOrRepeat T c).rejectionProbability f := by
      rw [independentOrRepeat_rejectionProbability]

end FiniteQueryTest

/-! ### Constant-function pair test

The degree-zero case of ASS23 is handled directly: two independent cube
points are queried and the test accepts exactly when their values agree.  The
plurality value gives the closest constant candidate, and pair disagreement
dominates disagreement from that plurality value.
-/

/-- A function's disagreement from its plurality value is at most the
disagreement probability of two independent samples. -/
lemma eventProb_ne_pluralityValue_le_pair
    {Omega Alpha : Type*} [Fintype Omega] [Nonempty Omega]
    (f : Omega → Alpha) :
    Probability.eventProb (fun a : Omega =>
        f a ≠ PCP.ALMSS.pluralityValue f) ≤
      Probability.eventProb (fun p : Omega × Omega => f p.1 ≠ f p.2) := by
  classical
  let : DecidableEq Alpha := Classical.decEq Alpha
  have hpoint : ∀ b : Omega,
      Probability.eventProb (fun a : Omega =>
          f a ≠ PCP.ALMSS.pluralityValue f) ≤
        Probability.eventProb (fun a : Omega => f a ≠ f b) := by
    intro b
    have hmax := PCP.ALMSS.fiber_card_le_pluralityValue f (f b)
    have hmaxprob :
        Probability.eventProb (fun a : Omega => f a = f b) ≤
          Probability.eventProb
            (fun a : Omega => f a = PCP.ALMSS.pluralityValue f) := by
      rw [Probability.eventProb_eq_filter_card_div,
        Probability.eventProb_eq_filter_card_div]
      have hmax' :
          (((Finset.univ.filter
              (fun a : Omega => f a = f b)).card : ℝ)) ≤
            (((Finset.univ.filter (fun a : Omega =>
              f a = PCP.ALMSS.pluralityValue f)).card : ℝ)) := by
        exact_mod_cast hmax
      exact (div_le_div_iff_of_pos_right (by positivity :
        (Fintype.card Omega : ℝ) > 0)).2 hmax'
    rw [Probability.eventProb_not_eq_one_sub,
      Probability.eventProb_not_eq_one_sub]
    linarith
  calc
    Probability.eventProb (fun a : Omega =>
        f a ≠ PCP.ALMSS.pluralityValue f) ≤
        Probability.avg (fun b : Omega =>
          Probability.eventProb (fun a : Omega => f a ≠ f b)) := by
      calc
        Probability.eventProb (fun a : Omega =>
            f a ≠ PCP.ALMSS.pluralityValue f) =
            Probability.avg (fun _b : Omega =>
              Probability.eventProb (fun a : Omega =>
                f a ≠ PCP.ALMSS.pluralityValue f)) := by
          exact (Probability.avg_const _).symm
        _ ≤ _ := Probability.avg_le_avg hpoint
    _ = Probability.eventProb
        (fun p : Omega × Omega => f p.1 ≠ f p.2) := by
      rw [Probability.eventProb_prod_eq_avg_left]

/-- The dimension-independent two-query tester for degree-zero cube
functions. -/
noncomputable def constantPairCubeTest {m : ℕ} {G : Type*} :
    FiniteQueryTest (BooleanCube m) G 2 :=
  { Seed := BooleanCube m × BooleanCube m
    seedFintype := inferInstance
    seedNonempty := inferInstance
    query := fun r i => if i = 0 then r.1 else r.2
    accepts := fun _ answers => answers 0 = answers 1 }

@[simp]
lemma constantPairCubeTest_rejectionEvent
    {m : ℕ} {G : Type*} (f : BooleanCube m → G)
    (r : (constantPairCubeTest (m := m) (G := G)).Seed) :
    (constantPairCubeTest (m := m) (G := G)).rejectionEvent f r ↔
      f r.1 ≠ f r.2 := by
  simp [constantPairCubeTest, FiniteQueryTest.rejectionEvent,
    FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView]

theorem constantPairCubeTest_perfectCompleteness
    {m : ℕ} {G : Type*} [AddCommGroup G] :
    (constantPairCubeTest (m := m) (G := G)).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) 0 f) := by
  intro f hf r
  rcases hf with ⟨p, hp, hrepr⟩
  change f r.1 = f r.2
  rw [← hrepr r.1, ← hrepr r.2]
  exact eval_cube_degree_zero_eq p hp r.1 r.2

/-- Pair disagreement dominates normalized distance to degree zero because
the plurality value supplies a degree-zero polynomial candidate. -/
theorem constantPairCubeTest_rejectionProbability_ge_degreeZeroDistance
    {m : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube m → G) :
    cubeDegreeDistance (d := 0) f ≤
      (constantPairCubeTest (m := m) (G := G)).rejectionProbability f := by
  classical
  let : DecidableEq G := Classical.decEq G
  let c : G := PCP.ALMSS.pluralityValue f
  let p : GroupPolynomial (Fin m) G := ⟨[(c, ∅)]⟩
  have hp : p.HasDegreeAtMost 0 := by
    intro term hterm
    simp [p] at hterm
    subst term
    simp
  have heval : ∀ x : BooleanCube m,
      GroupPolynomial.eval p (fun b k => b k) x = c := by
    intro x
    simp [p, GroupPolynomial.eval, GroupPolynomial.monomialEval]
  have hcount :
      cubeMismatchCount f p =
        (Finset.univ.filter
          (fun x : BooleanCube m => ¬ f x = c)).card := by
    unfold cubeMismatchCount
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heval x]
  have hcount_le :
      cubeMismatchCount f p ≤ Fintype.card (BooleanCube m) := by
    simpa [cubeMismatchCount] using
      (Finset.card_filter_le
        (s := (Finset.univ : Finset (BooleanCube m)))
        (p := fun x =>
          f x ≠ GroupPolynomial.eval p (fun b k => b k) x))
  have hmem : cubeMismatchCount f p ∈ cubeDistanceCounts 0 f := by
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by omega)
    · exact ⟨p, hp, rfl⟩
  have hmin :
      (cubeDistanceCounts 0 f).min' (cubeDistanceCounts_nonempty f) ≤
        cubeMismatchCount f p :=
    Finset.min'_le _ _ hmem
  have hdistance :
      cubeDegreeDistance (d := 0) f ≤
        Probability.eventProb (fun x : BooleanCube m => f x ≠ c) := by
    unfold cubeDegreeDistance
    dsimp
    rw [Probability.eventProb_eq_filter_card_div,
      Finset.filter_congr_decidable]
    apply (div_le_div_iff_of_pos_right (by positivity :
      (Fintype.card (BooleanCube m) : ℝ) > 0)).2
    calc
      ((cubeDistanceCounts 0 f).min'
          (cubeDistanceCounts_nonempty f) : ℝ) ≤
          (cubeMismatchCount f p : ℝ) := by exact_mod_cast hmin
      _ = ((Finset.univ.filter
          (fun x : BooleanCube m => ¬ f x = c)).card : ℝ) := by
        exact_mod_cast hcount
  calc
    cubeDegreeDistance (d := 0) f ≤
        Probability.eventProb (fun x : BooleanCube m => f x ≠ c) := hdistance
    _ ≤ Probability.eventProb
        (fun r : BooleanCube m × BooleanCube m => f r.1 ≠ f r.2) := by
      simpa [c] using eventProb_ne_pluralityValue_le_pair f
    _ = (constantPairCubeTest (m := m) (G := G)).rejectionProbability f := by
      unfold FiniteQueryTest.rejectionProbability
      apply congrArg Probability.eventProb
      funext r
      exact propext (constantPairCubeTest_rejectionEvent f r).symm

/-! ### Exhaustive terminal cube test

The terminal step of the ASS recursion reads the whole restricted cube and
accepts exactly when the resulting function has junta-degree at most `d`.
The query tuple has the paper's exact Boolean query count `2^m`; a finite
equivalence identifies its query indices with the cube points.
-/

theorem booleanCube_card (m : ℕ) : Fintype.card (BooleanCube m) = 2 ^ m := by
  simp [BooleanCube]

/-- An enumeration of `BooleanCube m` by `Fin (2 ^ m)`. -/
noncomputable def booleanCubeFinEquiv (m : ℕ) : BooleanCube m ≃ Fin (2 ^ m) := by
  rw [← booleanCube_card m]
  exact Fintype.equivFin (BooleanCube m)

/-- The exhaustive terminal test: a single seed, one query at every point of
`BooleanCube m` (`2 ^ m` queries), accepting exactly when the answers form a function of
junta-degree at most `d`. -/
noncomputable def exhaustiveCubeTest {G : Type*} [AddCommGroup G]
    (d m : ℕ) :
    FiniteQueryTest (BooleanCube m) G (2 ^ m) :=
  { Seed := Unit
    seedFintype := inferInstance
    seedNonempty := ⟨()⟩
    query := fun _ i => (booleanCubeFinEquiv m).symm i
    accepts := fun _ answers =>
      BooleanJuntaDegreeAtMost d
        (fun b => answers (booleanCubeFinEquiv m b)) }

theorem exhaustiveCubeTest_perfectCompleteness
    {d m : ℕ} {G : Type*} [AddCommGroup G]
    : (exhaustiveCubeTest (G := G) d m).PerfectCompleteness
      (fun g => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d g) := by
  intro f hf r
  simpa [exhaustiveCubeTest, FiniteQueryTest.acceptanceEvent,
    FiniteQueryTest.oracleView] using
    (isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost hf)

lemma cubeDegreeDistance_eq_zero_of_isPolynomial
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    {f : BooleanCube n → G}
    (hf : GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d f) :
    cubeDegreeDistance (d := d) f = 0 := by
  classical
  rcases hf with ⟨p, hp, heval⟩
  have hcount : cubeMismatchCount f p = 0 := by
    unfold cubeMismatchCount
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x _hx
    exact fun h => h (heval x).symm
  have hmem : 0 ∈ cubeDistanceCounts d f := by
    apply Finset.mem_filter.mpr
    constructor
    · simp
    · exact ⟨p, hp, hcount⟩
  have hmin_le :
      (cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) ≤ 0 := by
    exact Finset.min'_le (cubeDistanceCounts d f) 0 hmem
  have hmin : (cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) = 0 :=
    Nat.eq_zero_of_le_zero hmin_le
  unfold cubeDegreeDistance
  dsimp
  rw [hmin]
  simp

lemma cubeDegreeDistance_le_one
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) :
    cubeDegreeDistance (d := d) f ≤ 1 := by
  classical
  unfold cubeDegreeDistance
  dsimp
  have hmem := Finset.min'_mem
    (cubeDistanceCounts d f)
    (cubeDistanceCounts_nonempty f)
  have hrange := (Finset.mem_filter.mp hmem).1
  have hcount :
      (cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) ≤ Fintype.card (BooleanCube n) := by
    have hlt : (cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) <
        Fintype.card (BooleanCube n) + 1 := by
      exact Finset.mem_range.mp hrange
    omega
  have hcard_pos : (0 : ℝ) < Fintype.card (BooleanCube n) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hcard_pos).2
  simpa using (show
    ((cubeDistanceCounts d f).min'
      (cubeDistanceCounts_nonempty f) : ℝ) ≤
        (Fintype.card (BooleanCube n) : ℝ) by
    exact_mod_cast hcount)

/-- The exhaustive terminal test rejects with probability one outside the
degree-`d` family, and therefore dominates normalized cube distance. -/
theorem exhaustiveCubeTest_rejectionProbability_ge_cubeDegreeDistance
    {d m : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube m → G) :
    cubeDegreeDistance (d := d) f ≤
      (exhaustiveCubeTest (G := G) d m).rejectionProbability f := by
  classical
  by_cases hvalid :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d f
  · have hzero :
        cubeDegreeDistance (d := d) f = 0 :=
      cubeDegreeDistance_eq_zero_of_isPolynomial hvalid
    rw [hzero]
    have hreject :
        (exhaustiveCubeTest (G := G) d m).rejectionProbability f = 0 := by
      unfold FiniteQueryTest.rejectionProbability
      change Probability.eventProb (fun r : Unit =>
        ¬ (exhaustiveCubeTest (G := G) d m).acceptanceEvent f r) = 0
      have hevent :
          (fun r : Unit =>
            ¬ (exhaustiveCubeTest (G := G) d m).acceptanceEvent f r) =
            (fun _ : Unit => False) := by
        funext r
        simp [exhaustiveCubeTest_perfectCompleteness
          (G := G) (d := d) (m := m) f hvalid r]
      rw [hevent, Probability.eventProb_false]
    exact le_of_eq hreject.symm
  · have hjnot : ¬ BooleanJuntaDegreeAtMost d f := by
      intro hj
      exact hvalid (booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost hj)
    have hle := cubeDegreeDistance_le_one (d := d) f
    have hone :
        (exhaustiveCubeTest (G := G) d m).rejectionProbability f = 1 := by
      unfold FiniteQueryTest.rejectionProbability
      change Probability.eventProb (fun r : Unit =>
        ¬ (exhaustiveCubeTest (G := G) d m).acceptanceEvent f r) = 1
      simp [exhaustiveCubeTest, FiniteQueryTest.acceptanceEvent,
        FiniteQueryTest.oracleView, hjnot, Probability.eventProb, Probability.avg]
    rw [hone]
    exact hle

/-! ### One recursive ASS restriction

The restriction used by ASS maps each current coordinate to one retained
coordinate and applies a coordinatewise permutation of the Boolean alphabet.
The support-image proof below is the junta-degree completeness step needed by
one recursive call.
-/

/-- The coordinate substitution `BooleanCube m → BooleanCube n` sending `x` to the point
whose coordinate `i` is `π i (x (φ i))`. -/
def booleanCubeCoordinateSubstitution {n m : ℕ}
    (φ : Fin n → Fin m) (π : Fin n → (Bool ≃ Bool))
    (x : BooleanCube m) : BooleanCube n :=
  fun i => π i (x (φ i))

theorem booleanJuntaDegreeAtMost_coordinateSubstitution
    {n m d : ℕ} {G : Type*} [AddCommGroup G]
    {φ : Fin n → Fin m} {π : Fin n → (Bool ≃ Bool)}
    {f : BooleanCube n → G}
    (hf : BooleanJuntaDegreeAtMost d f) :
    BooleanJuntaDegreeAtMost d
      (fun x => f (booleanCubeCoordinateSubstitution φ π x)) := by
  rcases hf with ⟨terms, hterms, heval⟩
  let newTerm : BooleanJuntaTerm n G → BooleanJuntaTerm m G :=
    fun t =>
      { support := t.support.image φ
        value := fun x => t.value (booleanCubeCoordinateSubstitution φ π x)
        dependsOn := by
          intro x y hxy
          apply t.dependsOn
          intro i hi
          exact congrArg (π i)
            (hxy (φ i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)) }
  refine ⟨terms.map newTerm, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    exact Finset.card_image_le.trans (hterms u hu)
  · intro x
    change f (booleanCubeCoordinateSubstitution φ π x) = _
    rw [heval (booleanCubeCoordinateSubstitution φ π x), List.map_map]
    rfl

theorem isPolynomialOfDegreeAtMost_coordinateSubstitution
    {n m d : ℕ} {G : Type*} [AddCommGroup G]
    {φ : Fin n → Fin m} {π : Fin n → (Bool ≃ Bool)}
    {f : BooleanCube n → G}
    (hf : GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d f) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d
      (fun x => f (booleanCubeCoordinateSubstitution φ π x)) := by
  apply booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost
  apply booleanJuntaDegreeAtMost_coordinateSubstitution
  exact isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost hf

/-! ### ASS small-distance tester

In the small-distance case the terminal test uses the direct balanced code of ASS23
Claim 3.7.  It accepts precisely when the sampled values extend to a degree-`d`
function on the code's ambient Boolean cube.
-/

/-- XOR by one Boolean value, regarded as an equivalence. -/
def assBoolXorEquiv (b : Bool) : Bool ≃ Bool where
  toFun x := Bool.xor b x
  invFun x := Bool.xor b x
  left_inv x := by cases b <;> cases x <;> rfl
  right_inv x := by cases b <;> cases x <;> rfl

/-- Translation by a Boolean-cube point. -/
def assCubeTranslation {m : ℕ} (a : BooleanCube m) :
    BooleanCube m ≃ BooleanCube m where
  toFun x := PCP.BoolCube.mul x a
  invFun x := PCP.BoolCube.mul x a
  left_inv x := by
    change PCP.BoolCube.mul (PCP.BoolCube.mul x a) a = x
    rw [PCP.BoolCube.mul_assoc, PCP.BoolCube.mul_self,
      PCP.BoolCube.mul_one]
  right_inv x := by
    change PCP.BoolCube.mul (PCP.BoolCube.mul x a) a = x
    rw [PCP.BoolCube.mul_assoc, PCP.BoolCube.mul_self,
      PCP.BoolCube.mul_one]

/-- The fixed terminal test associated with an ASS23 Claim 3.7 direct code. -/
noncomputable def assFixedCodeTest
    {D d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S] :
    FiniteQueryTest (BooleanCube D) G (Fintype.card S) :=
  { Seed := Unit
    seedFintype := inferInstance
    seedNonempty := ⟨()⟩
    query := fun _ i =>
      assDirectCodeQuery ((Fintype.equivFin S).symm i).1
    accepts := fun _ answers =>
      ∃ h : BooleanCube D → G,
        BooleanJuntaDegreeAtMost d h ∧
        ∀ u : S,
          answers (Fintype.equivFin S u) = h (assDirectCodeQuery u.1) }

/-- The fixed Claim-3.5 code test accepts every degree-`d` cube function. -/
theorem assFixedCodeTest_perfectCompleteness
    {D d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S] :
    (assFixedCodeTest (G := G) (d := d) S).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f) := by
  intro f hf seed
  rcases seed with ⟨⟩
  refine ⟨f, isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost hf, ?_⟩
  intro u
  simp [assFixedCodeTest]

/-- Claim 3.5's hitting property as a terminal-test rejection statement:
exactly one disagreement from a degree-`d` function on the fixed code queries
forces rejection. -/
theorem assFixedCodeTest_rejects_of_exactlyOne_disagreement
    {D d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S]
    (eta : Module.Dual (ZMod 2) S)
    (heta : eta ∉ assLowCoordinateCharacters S d)
    (f p : BooleanCube D → G)
    (hp : GroupPolynomial.IsPolynomialOfDegreeAtMost
      (fun b k => b k) d p)
    (hexact : ((Finset.univ : Finset S).filter fun u =>
      f (assDirectCodeQuery u.1) ≠ p (assDirectCodeQuery u.1)).card = 1) :
    (assFixedCodeTest (G := G) (d := d) S).rejectionEvent f () := by
  classical
  simp only [FiniteQueryTest.rejectionEvent,
    FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView,
    assFixedCodeTest, Equiv.symm_apply_apply]
  rintro ⟨h, hh, hvalues⟩
  obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hexact
  have hu0mem : u0 ∈
      (Finset.univ : Finset S).filter (fun u =>
        f (assDirectCodeQuery u.1) ≠ p (assDirectCodeQuery u.1)) := by
    rw [hu0]
    simp
  have hu0err :
      f (assDirectCodeQuery u0.1) ≠ p (assDirectCodeQuery u0.1) :=
    (Finset.mem_filter.mp hu0mem).2
  have hother (u : S) (hu : u ≠ u0) :
      f (assDirectCodeQuery u.1) = p (assDirectCodeQuery u.1) := by
    apply not_ne_iff.mp
    intro huerr
    have humem : u ∈
        (Finset.univ : Finset S).filter (fun v =>
          f (assDirectCodeQuery v.1) ≠ p (assDirectCodeQuery v.1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huerr⟩
    rw [hu0] at humem
    exact hu (Finset.mem_singleton.mp humem)
  have hhpoly : GroupPolynomial.IsPolynomialOfDegreeAtMost
      (fun b k => b k) d h :=
    booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost hh
  rcases hhpoly with ⟨q, hq, hqeval⟩
  rcases hp with ⟨r, hr, hreval⟩
  have hdiffPoly : GroupPolynomial.IsPolynomialOfDegreeAtMost
      (fun b k => b k) d (fun z => h z - p z) := by
    refine ⟨groupPolynomialAdd q (groupPolynomialNeg r),
      groupPolynomialAdd_hasDegreeAtMost q (groupPolynomialNeg r) hq
        (groupPolynomialNeg_hasDegreeAtMost r hr), ?_⟩
    intro z
    rw [eval_groupPolynomialAdd_cube, eval_groupPolynomialNeg_cube,
      hqeval z, hreval z]
    simp only [sub_eq_add_neg]
  apply ass_junta_not_singleton_on_directCode S eta heta
    (fun z => h z - p z)
    (isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost hdiffPoly) u0
  · apply sub_ne_zero.mpr
    rw [← hvalues u0]
    exact hu0err
  · intro u hu
    apply sub_eq_zero.mpr
    rw [← hvalues u]
    exact hother u hu

/-- The concrete ASS23 Lemma-15 test associated with a padded code. -/
noncomputable def assSmallDistanceTest
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n)
    (S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2)) [Fintype S] :
    FiniteQueryTest (BooleanCube m) G (Fintype.card S) :=
  { Seed := BooleanCube m × (Fin m → Fin (4 * (10 * n)))
    seedFintype := inferInstance
    seedNonempty := by
      have : Nonempty (Fin (4 * (10 * n))) := ⟨⟨0, by omega⟩⟩
      infer_instance
    query := fun seed i =>
      PCP.BoolCube.mul seed.1 (fun j =>
        assCodeQuery ((Fintype.equivFin S).symm i).1 (seed.2 j))
    accepts := fun _ answers =>
      ∃ h : BooleanCube (4 * (10 * n)) → G,
        BooleanJuntaDegreeAtMost d h ∧
        ∀ u : S,
          answers (Fintype.equivFin S u) = h (assCodeQuery u.1) }

theorem assSmallDistanceTest_perfectCompleteness
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n)
    (S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2)) [Fintype S] :
    (assSmallDistanceTest (m := m) (G := G) (d := d) hn S).PerfectCompleteness
      (fun f : BooleanCube m → G =>
        GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun b k => b k) d f) := by
  intro f hf seed
  let h : BooleanCube (4 * (10 * n)) → G := fun z =>
    f (booleanCubeCoordinateSubstitution seed.2
      (fun j => assBoolXorEquiv (seed.1 j)) z)
  have hhpoly :
      GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d h := by
    exact isPolynomialOfDegreeAtMost_coordinateSubstitution hf
  refine ⟨h,
    isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost hhpoly, ?_⟩
  intro u
  change f (PCP.BoolCube.mul seed.1 (fun j =>
      assCodeQuery ((Fintype.equivFin S).symm (Fintype.equivFin S u)).1
        (seed.2 j))) = h (assCodeQuery u.1)
  simp only [Equiv.symm_apply_apply]
  rfl

/-- Translating by the first sampled code query turns a distinct pair into
the pair-noise expression bounded by ASS23 Claim 19. -/
theorem ass_sampledCodeQuery_pair_le
    {m n : ℕ} (hn : 1 ≤ n)
    (S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2))
    (hdist : ∀ z ∈ S, z ≠ 0 →
      2 * (n + 1) ≤ PCP.DinurReingold.gvWeight (assPaddedWord z) ∧
      PCP.DinurReingold.gvWeight (assPaddedWord z) ≤ 20 * n)
    (u v : S) (huv : u ≠ v)
    (A : Finset (BooleanCube m)) (δ : ℝ)
    (hδ : Boolean.Cube.measure A = δ) (hδ_pos : 0 < δ) :
    Probability.avg (fun x : BooleanCube m =>
      Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
        Boolean.Cube.indicator A
            (PCP.BoolCube.mul x (fun j => assCodeQuery u.1 (φ j))) *
          Boolean.Cube.indicator A
            (PCP.BoolCube.mul x (fun j => assCodeQuery v.1 (φ j))))) ≤
      δ ^ (20 / 19 : ℝ) := by
  have hN : Nonempty (Fin (4 * (10 * n))) := ⟨⟨0, by omega⟩⟩
  calc
    Probability.avg (fun x : BooleanCube m =>
        Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
          Boolean.Cube.indicator A
              (PCP.BoolCube.mul x (fun j => assCodeQuery u.1 (φ j))) *
            Boolean.Cube.indicator A
              (PCP.BoolCube.mul x (fun j => assCodeQuery v.1 (φ j))))) =
        Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
          Probability.avg (fun x : BooleanCube m =>
            Boolean.Cube.indicator A
                (PCP.BoolCube.mul x (fun j => assCodeQuery u.1 (φ j))) *
              Boolean.Cube.indicator A
                (PCP.BoolCube.mul x (fun j => assCodeQuery v.1 (φ j))))) := by
      exact Probability.avg_avg_comm _
    _ = Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
          Probability.avg (fun x : BooleanCube m =>
            Boolean.Cube.indicator A x *
              Boolean.Cube.indicator A
                (PCP.BoolCube.mul x (fun j =>
                  Bool.xor (assCodeQuery u.1 (φ j))
                    (assCodeQuery v.1 (φ j)))))) := by
      apply congrArg Probability.avg
      funext φ
      let a : BooleanCube m := fun j => assCodeQuery u.1 (φ j)
      let b : BooleanCube m := fun j => assCodeQuery v.1 (φ j)
      let F : BooleanCube m → ℝ := fun x =>
        Boolean.Cube.indicator A (PCP.BoolCube.mul x a) *
          Boolean.Cube.indicator A (PCP.BoolCube.mul x b)
      calc
        Probability.avg (fun x : BooleanCube m =>
            Boolean.Cube.indicator A
                (PCP.BoolCube.mul x (fun j => assCodeQuery u.1 (φ j))) *
              Boolean.Cube.indicator A
                (PCP.BoolCube.mul x (fun j => assCodeQuery v.1 (φ j)))) =
            Probability.avg F := rfl
        _ = Probability.avg (fun x => F (assCubeTranslation a x)) := by
          exact (Probability.avg_equiv (assCubeTranslation a) F).symm
        _ = Probability.avg (fun x : BooleanCube m =>
            Boolean.Cube.indicator A x *
              Boolean.Cube.indicator A
                (PCP.BoolCube.mul x (fun j =>
                  Bool.xor (assCodeQuery u.1 (φ j))
                    (assCodeQuery v.1 (φ j))))) := by
          apply congrArg Probability.avg
          funext x
          have hfirst : PCP.BoolCube.mul
              (PCP.BoolCube.mul x a) a = x := by
            rw [PCP.BoolCube.mul_assoc, PCP.BoolCube.mul_self,
              PCP.BoolCube.mul_one]
          have hsecond : PCP.BoolCube.mul
              (PCP.BoolCube.mul x a) b =
                PCP.BoolCube.mul x (fun j =>
                  Bool.xor (assCodeQuery u.1 (φ j))
                    (assCodeQuery v.1 (φ j))) := by
            rw [PCP.BoolCube.mul_assoc]
            rfl
          change Boolean.Cube.indicator A
              (PCP.BoolCube.mul (PCP.BoolCube.mul x a) a) *
            Boolean.Cube.indicator A
              (PCP.BoolCube.mul (PCP.BoolCube.mul x a) b) = _
          rw [hfirst, hsecond]
    _ = Probability.avg (fun x : BooleanCube m =>
          Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
            Boolean.Cube.indicator A x *
              Boolean.Cube.indicator A
                (PCP.BoolCube.mul x (fun j =>
                  Bool.xor (assCodeQuery u.1 (φ j))
                    (assCodeQuery v.1 (φ j)))))) := by
      exact (Probability.avg_avg_comm _).symm
    _ ≤ δ ^ (20 / 19 : ℝ) :=
      ass_distinct_codeQuery_pair_le hn S hdist u v huv A δ hδ hδ_pos

/-- Each translated code query is exactly uniform on the ambient cube. -/
theorem ass_sampledCodeQuery_marginal_eq
    {m n : ℕ} (hn : 1 ≤ n)
    (u : Fin (10 * n) → ZMod 2)
    (A : Finset (BooleanCube m)) :
    Probability.avg (fun x : BooleanCube m =>
      Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
        Boolean.Cube.indicator A
          (PCP.BoolCube.mul x (fun j => assCodeQuery u (φ j))))) =
      Boolean.Cube.measure A := by
  have hN : Nonempty (Fin (4 * (10 * n))) := ⟨⟨0, by omega⟩⟩
  calc
    Probability.avg (fun x : BooleanCube m =>
        Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
          Boolean.Cube.indicator A
            (PCP.BoolCube.mul x (fun j => assCodeQuery u (φ j))))) =
        Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
          Probability.avg (fun x : BooleanCube m =>
            Boolean.Cube.indicator A
              (PCP.BoolCube.mul x (fun j => assCodeQuery u (φ j))))) := by
      exact Probability.avg_avg_comm _
    _ = Probability.avg (fun _ : Fin m → Fin (4 * (10 * n)) =>
          Boolean.Cube.measure A) := by
      apply congrArg Probability.avg
      funext φ
      let a : BooleanCube m := fun j => assCodeQuery u (φ j)
      calc
        Probability.avg (fun x : BooleanCube m =>
            Boolean.Cube.indicator A
              (PCP.BoolCube.mul x (fun j => assCodeQuery u (φ j)))) =
            Probability.avg (fun x : BooleanCube m =>
              Boolean.Cube.indicator A (assCubeTranslation a x)) := rfl
        _ = Probability.avg (Boolean.Cube.indicator A) :=
          Probability.avg_equiv (assCubeTranslation a) (Boolean.Cube.indicator A)
        _ = Boolean.Cube.measure A := by
          rw [← Boolean.Cube.avg_eq_UST_avg]
          exact Boolean.Cube.avg_indicator A
    _ = Boolean.Cube.measure A := Probability.avg_const _

/-- ASS23 Lemma 15 before the final small-distance comparison.  The
rejection mass is bounded below by its exact marginal contribution minus the
ordered distinct-pair contribution. -/
theorem assSmallDistanceTest_rejectionProbability_ge
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n)
    (S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2)) [Fintype S]
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (hdist : ∀ z ∈ S, z ≠ 0 →
      2 * (n + 1) ≤ PCP.DinurReingold.gvWeight (assPaddedWord z) ∧
      PCP.DinurReingold.gvWeight (assPaddedWord z) ≤ 20 * n)
    (f : BooleanCube m → G)
    (hδ_pos : 0 < cubeDegreeDistance (d := d) f) :
    (Fintype.card S : ℝ) * cubeDegreeDistance (d := d) f -
        ((Finset.univ : Finset S).offDiag.card : ℝ) *
          cubeDegreeDistance (d := d) f ^ (20 / 19 : ℝ) ≤
      (assSmallDistanceTest (G := G) (d := d) hn S).rejectionProbability f := by
  classical
  obtain ⟨p, hp, hpmin⟩ := cube_exists_closestPolynomial (d := d) f
  let A : Finset (BooleanCube m) :=
    Finset.univ.filter (fun x =>
      f x ≠ GroupPolynomial.eval p (fun b k => b k) x)
  let δ : ℝ := cubeDegreeDistance (d := d) f
  let pred : S →
      (BooleanCube m × (Fin m → Fin (4 * (10 * n)))) → Prop :=
    fun u seed =>
      PCP.BoolCube.mul seed.1
        (fun j => assCodeQuery u.1 (seed.2 j)) ∈ A
  have hmeasure : Boolean.Cube.measure A = δ := by
    simpa [A, δ, Boolean.Cube.measure, cubeMismatchCount] using
      cube_closestPolynomial_distance_eq f p hpmin
  have hmarginal (u : S) :
      Probability.eventProb (pred u) = δ := by
    rw [Probability.eventProb_prod_eq_avg_right]
    calc
      Probability.avg (fun x : BooleanCube m =>
          Probability.eventProb (fun φ : Fin m → Fin (4 * (10 * n)) =>
            pred u (x, φ))) =
          Probability.avg (fun x : BooleanCube m =>
            Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
              Boolean.Cube.indicator A
                (PCP.BoolCube.mul x
                  (fun j => assCodeQuery u.1 (φ j))))) := by
        apply congrArg Probability.avg
        funext x
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext φ
        by_cases hmem : pred u (x, φ) <;>
          simp [pred, Boolean.Cube.indicator, hmem]
      _ = δ := (ass_sampledCodeQuery_marginal_eq hn u.1 A).trans hmeasure
  have hpair (u v : S) (huv : u ≠ v) :
      Probability.eventProb (fun seed => pred u seed ∧ pred v seed) ≤
        δ ^ (20 / 19 : ℝ) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    calc
      Probability.avg (fun x : BooleanCube m =>
          Probability.eventProb (fun φ : Fin m → Fin (4 * (10 * n)) =>
            pred u (x, φ) ∧ pred v (x, φ))) =
          Probability.avg (fun x : BooleanCube m =>
            Probability.avg (fun φ : Fin m → Fin (4 * (10 * n)) =>
              Boolean.Cube.indicator A
                  (PCP.BoolCube.mul x
                    (fun j => assCodeQuery u.1 (φ j))) *
                Boolean.Cube.indicator A
                  (PCP.BoolCube.mul x
                    (fun j => assCodeQuery v.1 (φ j))))) :=
        by
          apply congrArg Probability.avg
          funext x
          unfold Probability.eventProb
          apply congrArg Probability.avg
          funext φ
          by_cases hu : pred u (x, φ) <;>
            by_cases hv : pred v (x, φ) <;>
              simp [pred, Boolean.Cube.indicator, hu, hv]
      _ ≤ δ ^ (20 / 19 : ℝ) :=
        ass_sampledCodeQuery_pair_le hn S hdist u v huv A δ
          hmeasure hδ_pos
  have hexactOne_le_reject :
      Probability.eventProb (fun seed :
          BooleanCube m × (Fin m → Fin (4 * (10 * n))) =>
        ((Finset.univ : Finset S).filter fun u => pred u seed).card = 1) ≤
        (assSmallDistanceTest (G := G) (d := d) hn S).rejectionProbability f := by
    unfold FiniteQueryTest.rejectionProbability
    apply Probability.eventProb_mono
    intro seed hone
    simp only [FiniteQueryTest.rejectionEvent,
      FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView,
      assSmallDistanceTest, Equiv.symm_apply_apply]
    rintro ⟨h, hh, hvalues⟩
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hone
    have hu₀mem : u₀ ∈
        (Finset.univ : Finset S).filter (fun u => pred u seed) := by
      rw [hu₀]
      simp
    have hu₀err : pred u₀ seed := (Finset.mem_filter.mp hu₀mem).2
    have hotherErr (u : S) (hu : u ≠ u₀) : ¬pred u seed := by
      intro huerr
      have humem : u ∈
          (Finset.univ : Finset S).filter (fun v => pred v seed) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huerr⟩
      rw [hu₀] at humem
      exact hu (Finset.mem_singleton.mp humem)
    let pfun : BooleanCube m → G := fun x =>
      GroupPolynomial.eval p (fun b k => b k) x
    let ppull : BooleanCube (4 * (10 * n)) → G := fun z =>
      pfun (booleanCubeCoordinateSubstitution seed.2
        (fun j => assBoolXorEquiv (seed.1 j)) z)
    have hpfun : GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d pfun := by
      exact ⟨p, hp, fun _ => rfl⟩
    have hppull : GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d ppull :=
      isPolynomialOfDegreeAtMost_coordinateSubstitution hpfun
    have hhpoly : GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d h :=
      booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost hh
    rcases hhpoly with ⟨q, hq, hqeval⟩
    rcases hppull with ⟨r, hr, hreval⟩
    have hdiffPoly : GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d (fun z => h z - ppull z) := by
      refine ⟨groupPolynomialAdd q (groupPolynomialNeg r),
        groupPolynomialAdd_hasDegreeAtMost q (groupPolynomialNeg r) hq
          (groupPolynomialNeg_hasDegreeAtMost r hr), ?_⟩
      intro z
      rw [eval_groupPolynomialAdd_cube, eval_groupPolynomialNeg_cube,
        hqeval z, hreval z]
      simp only [sub_eq_add_neg]
    have hppull_code (u : S) :
        ppull (assCodeQuery u.1) =
          GroupPolynomial.eval p (fun b k => b k)
            (PCP.BoolCube.mul seed.1
              (fun j => assCodeQuery u.1 (seed.2 j))) := by
      change GroupPolynomial.eval p (fun b k => b k)
          (booleanCubeCoordinateSubstitution seed.2
            (fun j => assBoolXorEquiv (seed.1 j)) (assCodeQuery u.1)) = _
      congr 1
    apply ass_junta_not_singleton_on_code S η hη
      (fun z => h z - ppull z)
      (isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost hdiffPoly) u₀
    · apply sub_ne_zero.mpr
      have hu₀err' :
          f (PCP.BoolCube.mul seed.1
              (fun j => assCodeQuery u₀.1 (seed.2 j))) ≠
            GroupPolynomial.eval p (fun b k => b k)
              (PCP.BoolCube.mul seed.1
                (fun j => assCodeQuery u₀.1 (seed.2 j))) := by
        simpa [pred, A] using hu₀err
      rw [hvalues u₀] at hu₀err'
      rw [hppull_code]
      exact hu₀err'
    · intro u hu
      apply sub_eq_zero.mpr
      have huEq :
          f (PCP.BoolCube.mul seed.1
              (fun j => assCodeQuery u.1 (seed.2 j))) =
            GroupPolynomial.eval p (fun b k => b k)
              (PCP.BoolCube.mul seed.1
                (fun j => assCodeQuery u.1 (seed.2 j))) := by
        simpa [pred, A] using hotherErr u hu
      rw [hvalues u] at huEq
      rw [hppull_code]
      exact huEq
  have hbonf := ass_eventProb_exactlyOne_ge_sum_sub_offDiag
    (s := (Finset.univ : Finset S)) pred
  have hsingle :
      (∑ u ∈ (Finset.univ : Finset S), Probability.eventProb (pred u)) =
        (Fintype.card S : ℝ) * δ := by
    simp [hmarginal]
  have hoff :
      (∑ uv ∈ (Finset.univ : Finset S).offDiag,
        Probability.eventProb (fun seed => pred uv.1 seed ∧ pred uv.2 seed)) ≤
      ((Finset.univ : Finset S).offDiag.card : ℝ) *
        δ ^ (20 / 19 : ℝ) := by
    calc
      (∑ uv ∈ (Finset.univ : Finset S).offDiag,
          Probability.eventProb (fun seed => pred uv.1 seed ∧ pred uv.2 seed)) ≤
          ∑ _uv ∈ (Finset.univ : Finset S).offDiag,
            δ ^ (20 / 19 : ℝ) := by
        apply Finset.sum_le_sum
        intro uv huv
        exact hpair uv.1 uv.2 (Finset.mem_offDiag.mp huv).2.2
      _ = ((Finset.univ : Finset S).offDiag.card : ℝ) *
          δ ^ (20 / 19 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  change (Fintype.card S : ℝ) * δ -
      ((Finset.univ : Finset S).offDiag.card : ℝ) *
        δ ^ (20 / 19 : ℝ) ≤ _
  calc
    (Fintype.card S : ℝ) * δ -
        ((Finset.univ : Finset S).offDiag.card : ℝ) *
          δ ^ (20 / 19 : ℝ) ≤
        (∑ u ∈ (Finset.univ : Finset S), Probability.eventProb (pred u)) -
          (∑ uv ∈ (Finset.univ : Finset S).offDiag,
            Probability.eventProb
              (fun seed => pred uv.1 seed ∧ pred uv.2 seed)) := by
      rw [hsingle]
      linarith
    _ ≤ Probability.eventProb (fun seed =>
        ((Finset.univ : Finset S).filter fun u => pred u seed).card = 1) :=
      hbonf
    _ ≤ (assSmallDistanceTest (G := G) (d := d) hn S).rejectionProbability f :=
      hexactOne_le_reject

/-- ASS23 Lemma 15 in its small-distance range. -/
theorem assSmallDistanceTest_rejectionProbability_ge_half
    {m n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n)
    (S : Submodule (ZMod 2) (Fin (10 * n) → ZMod 2)) [Fintype S]
    (η : Module.Dual (ZMod 2) S)
    (hη : η ∉ assLowCoordinateCharacters S d)
    (hdist : ∀ z ∈ S, z ≠ 0 →
      2 * (n + 1) ≤ PCP.DinurReingold.gvWeight (assPaddedWord z) ∧
      PCP.DinurReingold.gvWeight (assPaddedWord z) ≤ 20 * n)
    (f : BooleanCube m → G)
    (hδ_pos : 0 < cubeDegreeDistance (d := d) f)
    (hsmall : cubeDegreeDistance (d := d) f ^ (1 / 19 : ℝ) ≤
      1 / (2 * (Fintype.card S : ℝ))) :
    (1 / 2 : ℝ) * cubeDegreeDistance (d := d) f ≤
      (assSmallDistanceTest (G := G) (d := d) hn S).rejectionProbability f := by
  let δ : ℝ := cubeDegreeDistance (d := d) f
  let q : ℝ := Fintype.card S
  let c : ℝ := ((Finset.univ : Finset S).offDiag.card : ℝ)
  have hq_nat : 0 < Fintype.card S := Fintype.card_pos
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast hq_nat
  have hq_one : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_iff.mpr hq_nat)
  have hq_nonneg : 0 ≤ q := hq_pos.le
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hr_nonneg : 0 ≤ δ ^ (1 / 19 : ℝ) :=
    Real.rpow_nonneg hδ_nonneg _
  have hc_le : c ≤ q * q := by
    dsimp [c, q]
    rw [Finset.offDiag_card]
    exact_mod_cast Nat.sub_le (Fintype.card S * Fintype.card S)
      (Fintype.card S)
  have hfactor :
      δ ^ (20 / 19 : ℝ) = δ * δ ^ (1 / 19 : ℝ) := by
    calc
      δ ^ (20 / 19 : ℝ) = δ ^ ((1 : ℝ) + 1 / 19) := by
        congr 1
        norm_num
      _ = δ ^ (1 : ℝ) * δ ^ (1 / 19 : ℝ) :=
        Real.rpow_add hδ_pos 1 (1 / 19)
      _ = δ * δ ^ (1 / 19 : ℝ) := by rw [Real.rpow_one]
  have hsmall' : δ ^ (1 / 19 : ℝ) * (2 * q) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * q)).mp
    simpa [δ, q] using hsmall
  have hqr : q * δ ^ (1 / 19 : ℝ) ≤ 1 / 2 := by
    nlinarith
  have hcollision :
      c * δ ^ (20 / 19 : ℝ) ≤ q * δ / 2 := by
    rw [hfactor]
    have hfirst :
        c * (δ * δ ^ (1 / 19 : ℝ)) ≤
          (q * q) * (δ * δ ^ (1 / 19 : ℝ)) :=
      mul_le_mul_of_nonneg_right hc_le
        (mul_nonneg hδ_nonneg hr_nonneg)
    have hprod :
        0 ≤ q * δ * (1 / 2 - q * δ ^ (1 / 19 : ℝ)) :=
      mul_nonneg (mul_nonneg hq_nonneg hδ_nonneg) (sub_nonneg.mpr hqr)
    nlinarith
  have hbase :=
    assSmallDistanceTest_rejectionProbability_ge hn S η hη hdist f hδ_pos
  change (1 / 2 : ℝ) * δ ≤ _
  change q * δ - c * δ ^ (20 / 19 : ℝ) ≤ _ at hbase
  nlinarith

/-- The test on `BooleanCube n` obtained from a test `T` on `BooleanCube m` by sending every
query through `ρ : BooleanCube m → BooleanCube n`.  Seeds and acceptance predicate are
those of `T`. -/
def pullbackCubeTest {n m q : ℕ} {G : Type*}
    (T : FiniteQueryTest (BooleanCube m) G q)
    (ρ : BooleanCube m → BooleanCube n) :
    FiniteQueryTest (BooleanCube n) G q :=
  { Seed := T.Seed
    seedFintype := T.seedFintype
    seedNonempty := T.seedNonempty
    query := fun r i => ρ (T.query r i)
    accepts := T.accepts }

theorem pullbackCubeTest_perfectCompleteness
    {n m q : ℕ} {G : Type*}
    {validSmall : (BooleanCube m → G) → Prop}
    {validLarge : (BooleanCube n → G) → Prop}
    (T : FiniteQueryTest (BooleanCube m) G q)
    (ρ : BooleanCube m → BooleanCube n)
    (hT : T.PerfectCompleteness validSmall)
    (hρ : ∀ f, validLarge f → validSmall (fun x => f (ρ x))) :
    (pullbackCubeTest T ρ).PerfectCompleteness
      validLarge := by
  intro f hf r
  exact hT _ (hρ f hf) r

/-- Repeat every coordinate of a Boolean cube point in `R` identical blocks.
This is the paper's freedom to enlarge the terminal constant while retaining
the same direct code and query count. -/
def assRepeatCubeCoordinates (R : ℕ) {D : ℕ}
    (x : BooleanCube D) : BooleanCube (R * D) :=
  fun i => x (finProdFinEquiv.symm i).2

/-- Repeating direct-code coordinates multiplies every pair distance by the
block factor exactly. -/
theorem assRepeatDirectCodeQuery_xor_true_card
    {R D : ℕ} (x y : Fin D → ZMod 2) :
    (Finset.univ.filter fun i : Fin (R * D) =>
      Bool.xor
        (assRepeatCubeCoordinates R (assDirectCodeQuery x) i)
        (assRepeatCubeCoordinates R (assDirectCodeQuery y) i) = true).card =
      R * PCP.DinurReingold.gvWeight (x - y) := by
  have hbase :
      (Finset.univ.filter fun j : Fin D =>
        Bool.xor (assDirectCodeQuery x j)
          (assDirectCodeQuery y j) = true).card =
        ∑ j : Fin D,
          if Bool.xor (assDirectCodeQuery x j)
              (assDirectCodeQuery y j) = true then 1 else 0 := by
    rw [Finset.card_filter]
  have hrepeat :
      (Finset.univ.filter fun i : Fin (R * D) =>
        Bool.xor
          (assRepeatCubeCoordinates R (assDirectCodeQuery x) i)
          (assRepeatCubeCoordinates R (assDirectCodeQuery y) i) = true).card =
        ∑ i : Fin (R * D),
          if Bool.xor
              (assDirectCodeQuery x (finProdFinEquiv.symm i).2)
              (assDirectCodeQuery y (finProdFinEquiv.symm i).2) = true then
            1 else 0 := by
    unfold assRepeatCubeCoordinates
    rw [Finset.card_filter]
  calc
    _ = ∑ i : Fin (R * D),
        if Bool.xor
            (assDirectCodeQuery x (finProdFinEquiv.symm i).2)
            (assDirectCodeQuery y (finProdFinEquiv.symm i).2) = true then
          1 else 0 := hrepeat
    _ = ∑ p : Fin R × Fin D,
        if Bool.xor (assDirectCodeQuery x p.2)
            (assDirectCodeQuery y p.2) = true then 1 else 0 := by
      apply Fintype.sum_equiv finProdFinEquiv.symm
      intro i
      rfl
    _ = ∑ _a : Fin R, ∑ j : Fin D,
        if Bool.xor (assDirectCodeQuery x j)
            (assDirectCodeQuery y j) = true then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = R * (∑ j : Fin D,
        if Bool.xor (assDirectCodeQuery x j)
            (assDirectCodeQuery y j) = true then 1 else 0) := by
      simp [Finset.sum_const, Finset.card_univ]
    _ = R * (Finset.univ.filter fun j : Fin D =>
        Bool.xor (assDirectCodeQuery x j)
          (assDirectCodeQuery y j) = true).card := by rw [← hbase]
    _ = _ := by rw [assDirectCodeQuery_xor_true_card]

/-- The fixed Claim-3.7 terminal test after enlarging the terminal cube by
coordinate repetition.  Its query count is still exactly `card S`. -/
noncomputable def assRepeatedFixedCodeTest
    {R D d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S] :
    FiniteQueryTest (BooleanCube (R * D)) G (Fintype.card S) :=
  pullbackCubeTest (assFixedCodeTest (G := G) (d := d) S)
    (assRepeatCubeCoordinates R)

theorem assRepeatedFixedCodeTest_perfectCompleteness
    {R D d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S] :
    (assRepeatedFixedCodeTest (R := R) (G := G) (d := d) S).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f) := by
  apply pullbackCubeTest_perfectCompleteness
    (assFixedCodeTest (G := G) (d := d) S)
    (assRepeatCubeCoordinates R)
    (assFixedCodeTest_perfectCompleteness S)
  intro f hf
  have hpull :=
    isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun i : Fin (R * D) => (finProdFinEquiv.symm i).2)
      (π := fun _ => Equiv.refl Bool) hf
  change GroupPolynomial.IsPolynomialOfDegreeAtMost
    (fun b k => b k) d (fun x => f (assRepeatCubeCoordinates R x)) at hpull
  exact hpull

/-- Rejection by the repeated fixed-code test implies rejection by the
paper's exhaustive terminal test.  Indeed, exhaustive acceptance gives a
degree-`d` polynomial, which the fixed-code test accepts by perfect
completeness. -/
theorem assRepeatedFixedCodeTest_rejectionEvent_imp_exhaustive
    {R D d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S]
    (g : BooleanCube (R * D) → G) :
    (assRepeatedFixedCodeTest (R := R) (G := G) (d := d) S).rejectionEvent
        g () →
      (exhaustiveCubeTest (G := G) d (R * D)).rejectionEvent g () := by
  intro hfixed hexhaustive
  apply hfixed
  have hjunta : BooleanJuntaDegreeAtMost d g := by
    simpa [exhaustiveCubeTest, FiniteQueryTest.acceptanceEvent,
      FiniteQueryTest.oracleView] using hexhaustive
  exact assRepeatedFixedCodeTest_perfectCompleteness S g
    (booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost hjunta) ()

/-- Coordinate repetition preserves Claim 3.5's exact-one rejection law: a
degree-`d` function on the enlarged cube pulls back to a degree-`d` function
on the original direct-code coordinates. -/
theorem assRepeatedFixedCodeTest_rejects_of_exactlyOne_disagreement
    {R D d : ℕ} {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S]
    (eta : Module.Dual (ZMod 2) S)
    (heta : eta ∉ assLowCoordinateCharacters S d)
    (f p : BooleanCube (R * D) → G)
    (hp : GroupPolynomial.IsPolynomialOfDegreeAtMost
      (fun b k => b k) d p)
    (hexact : ((Finset.univ : Finset S).filter fun u =>
      f (assRepeatCubeCoordinates R (assDirectCodeQuery u.1)) ≠
        p (assRepeatCubeCoordinates R (assDirectCodeQuery u.1))).card = 1) :
    (assRepeatedFixedCodeTest (R := R) (G := G) (d := d) S).rejectionEvent
      f () := by
  have hpull :=
    isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun i : Fin (R * D) => (finProdFinEquiv.symm i).2)
      (π := fun _ => Equiv.refl Bool) hp
  change GroupPolynomial.IsPolynomialOfDegreeAtMost
    (fun b k => b k) d (fun x => p (assRepeatCubeCoordinates R x)) at hpull
  change (assFixedCodeTest (G := G) (d := d) S).rejectionEvent
    (fun x => f (assRepeatCubeCoordinates R x)) ()
  exact assFixedCodeTest_rejects_of_exactlyOne_disagreement
    S eta heta
    (fun x => f (assRepeatCubeCoordinates R x))
    (fun x => p (assRepeatCubeCoordinates R x))
    hpull hexact

theorem pullbackExhaustiveCubeTest_perfectCompleteness
    {n m d : ℕ} {G : Type*} [AddCommGroup G]
    (φ : Fin n → Fin m) (π : Fin n → (Bool ≃ Bool)) :
    (pullbackCubeTest (exhaustiveCubeTest (G := G) d m)
      (booleanCubeCoordinateSubstitution φ π)).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d f) := by
  apply pullbackCubeTest_perfectCompleteness
    (exhaustiveCubeTest (G := G) d m)
    (booleanCubeCoordinateSubstitution φ π)
    exhaustiveCubeTest_perfectCompleteness
  intro f hf
  exact isPolynomialOfDegreeAtMost_coordinateSubstitution hf

/-! ### Concrete ASS deletion and identification

We now use the `Fin` insertion map to represent the paper's
`I' = I \\ {j}` step.  The deleted coordinate is assigned the retained
coordinate `i`, while all other coordinates use the inverse of the insertion
map.
-/

/-- The position in `Fin r` of a coordinate `k ≠ j` of `Fin (r + 1)` after deleting `j`:
`k` if `k < j`, and `k - 1` otherwise.  It is a left inverse of `j.succAbove`
(`assDeleteIndex_succAbove`). -/
def assDeleteIndex {r : ℕ} (hr : 0 < r)
    (j k : Fin (r + 1)) : Fin r :=
  if hlt : k < j then
    ⟨k.1, by omega⟩
  else
    ⟨k.1 - 1, by omega⟩

lemma assDeleteIndex_succAbove {r : ℕ} (hr : 0 < r)
    {j : Fin (r + 1)} (k : Fin r) :
    assDeleteIndex hr j (j.succAbove k) = k := by
  unfold assDeleteIndex
  by_cases h : k.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt j k h]
    simp [h]
  · have hj : j ≤ k.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc j k hj]
    have hnot : ¬k.succ < j :=
      not_lt_of_ge (le_trans hj (Fin.castSucc_le_succ k))
    simp [hnot]

/-- The coordinate map of the ASS identification of `x_j` with `x_i`: coordinate `j` goes
to the position of `i` after deleting `j`, and every other coordinate to its own position
after deleting `j`. -/
def assIdentifyIndex {r : ℕ} (hr : 0 < r)
    (i j : Fin (r + 1)) (_hij : i ≠ j) (k : Fin (r + 1)) : Fin r :=
  if k = j then
    assDeleteIndex hr j i
  else
    assDeleteIndex hr j k

lemma assIdentifyIndex_deleted {r : ℕ} (hr : 0 < r)
    {i j : Fin (r + 1)} (hij : i ≠ j) :
    assIdentifyIndex hr i j hij j = assDeleteIndex hr j i := by
  simp [assIdentifyIndex]

lemma assIdentifyIndex_retained {r : ℕ} (hr : 0 < r)
    {i j : Fin (r + 1)} (hij : i ≠ j) :
    assIdentifyIndex hr i j hij i = assDeleteIndex hr j i := by
  simp [assIdentifyIndex, hij]

lemma assIdentifyIndex_succAbove {r : ℕ} (hr : 0 < r)
    {i j : Fin (r + 1)} (hij : i ≠ j) (k : Fin r) :
    assIdentifyIndex hr i j hij (j.succAbove k) = k := by
  simp [assIdentifyIndex, Fin.succAbove_ne,
    assDeleteIndex_succAbove (j := j) hr k]

/-- The ASS restriction `BooleanCube r → BooleanCube (r + 1)` identifying coordinate `j`
with coordinate `i` up to the Boolean permutation `π`.  The image point `y` satisfies
`y j = π (y i)`, and its coordinates other than `j` are those of the input, in order; the
range is the hyperplane `y j = π (y i)` (`assRestriction_range_eq`). -/
def assRestriction {r : ℕ} (hr : 0 < r)
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool) :
    BooleanCube r → BooleanCube (r + 1) :=
  booleanCubeCoordinateSubstitution
    (fun k => assIdentifyIndex hr i j hij k)
    (fun k => if k = j then π else Equiv.refl Bool)

lemma assRestriction_congr_endpoints {r : ℕ} (hr : 0 < r)
    {i j i' j' : Fin (r + 1)} (hij : i ≠ j) (hij' : i' ≠ j')
    (hi : i = i') (hj : j = j') (π : Bool ≃ Bool) :
    assRestriction hr i j hij π = assRestriction hr i' j' hij' π := by
  subst i'
  subst j'
  rfl

lemma assRestriction_apply_deleted {r : ℕ} (hr : 0 < r)
    {i j : Fin (r + 1)} (hij : i ≠ j) (π : Bool ≃ Bool)
    (x : BooleanCube r) :
    assRestriction hr i j hij π x j =
      π (x (assDeleteIndex hr j i)) := by
  simp [assRestriction, booleanCubeCoordinateSubstitution,
    assIdentifyIndex]

lemma assRestriction_apply_retained {r : ℕ} (hr : 0 < r)
    {i j : Fin (r + 1)} (hij : i ≠ j) (π : Bool ≃ Bool)
    (x : BooleanCube r) :
    assRestriction hr i j hij π x i =
      x (assDeleteIndex hr j i) := by
  simp [assRestriction, booleanCubeCoordinateSubstitution,
    assIdentifyIndex, hij]

lemma assRestriction_apply_succAbove {r : ℕ} (hr : 0 < r)
    {i j : Fin (r + 1)} (hij : i ≠ j) (π : Bool ≃ Bool)
    (x : BooleanCube r) (k : Fin r) :
    assRestriction hr i j hij π x (j.succAbove k) = x k := by
  simp [assRestriction, booleanCubeCoordinateSubstitution,
    assIdentifyIndex, Fin.succAbove_ne,
    assDeleteIndex_succAbove (j := j) hr k]

/-! The restriction coordinates are kept explicit here because the ASS
hyperplane is later compared with intersections of other restrictions. -/

/-- An ASS restriction has no collisions: the retained `succAbove` coordinates
recover the point in the smaller cube. -/
lemma assRestriction_injective {r : ℕ} (hr : 0 < r)
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool) :
    Function.Injective (assRestriction hr i j hij π) := by
  intro x y hxy
  funext k
  have hcoord := congrFun hxy (j.succAbove k)
  simpa only [assRestriction_apply_succAbove hr hij π x k,
    assRestriction_apply_succAbove hr hij π y k] using hcoord

/-- The deletion map inverts `Fin.succAbove` away from the deleted index. -/
lemma assDeleteIndex_succAbove_inv {r : ℕ} (hr : 0 < r)
    {i j : Fin (r + 1)} (hij : i ≠ j) :
    j.succAbove (assDeleteIndex hr j i) = i := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  have hdel : assDeleteIndex hr j i = k := by
    rw [← hk]
    exact assDeleteIndex_succAbove hr k
  rw [hdel]
  exact hk

/-- The image of an ASS restriction is exactly its Boolean hyperplane. -/
lemma assRestriction_range_eq {r : ℕ} (hr : 0 < r)
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool) :
    Set.range (assRestriction hr i j hij π) =
      {y | y j = π (y i)} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change (assRestriction hr i j hij π x) j =
      π ((assRestriction hr i j hij π x) i)
    rw [assRestriction_apply_deleted hr hij π,
      assRestriction_apply_retained hr hij π]
  · intro hy
    change y j = π (y i) at hy
    let x : BooleanCube r := fun k => y (j.succAbove k)
    refine ⟨x, ?_⟩
    funext k
    by_cases hkj : k = j
    · subst k
      calc
        assRestriction hr i j hij π x j =
            π (x (assDeleteIndex hr j i)) :=
          assRestriction_apply_deleted hr hij π x
        _ = π (y i) := by
          congr 1
          change y (j.succAbove (assDeleteIndex hr j i)) = y i
          rw [assDeleteIndex_succAbove_inv hr hij]
        _ = y j := hy.symm
    · obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hkj
      rw [← hk']
      rw [assRestriction_apply_succAbove hr hij π x k']

/-- Counting a predicate on an ASS restriction is the same as counting the
ambient points satisfying that predicate and the defining hyperplane
equation. -/
lemma assRestriction_filter_card_eq_hyperplane
    {r : ℕ} (hr : 0 < r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (π : Bool ≃ Bool) (pred : BooleanCube (r + 1) → Prop)
    [DecidablePred pred] :
    (Finset.univ.filter (fun x : BooleanCube r =>
      pred (assRestriction hr i j hij π x))).card =
      (Finset.univ.filter (fun y : BooleanCube (r + 1) =>
        y j = π (y i) ∧ pred y)).card := by
  classical
  let localSet : Finset (BooleanCube r) :=
    Finset.univ.filter (fun x => pred (assRestriction hr i j hij π x))
  let ambientSet : Finset (BooleanCube (r + 1)) :=
    Finset.univ.filter (fun y => y j = π (y i) ∧ pred y)
  let restrictionEmbedding : BooleanCube r ↪ BooleanCube (r + 1) :=
    ⟨assRestriction hr i j hij π,
      assRestriction_injective hr i j hij π⟩
  have hsets : localSet.map restrictionEmbedding = ambientSet := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      simp only [localSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      simp only [ambientSet, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨?_, hx⟩
      change assRestriction hr i j hij π x j =
        π (assRestriction hr i j hij π x i)
      rw [assRestriction_apply_deleted hr hij π,
        assRestriction_apply_retained hr hij π]
    · intro hy
      simp only [ambientSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy
      have hyrange : y ∈ Set.range (assRestriction hr i j hij π) := by
        rw [assRestriction_range_eq hr i j hij π]
        exact hy.1
      rcases hyrange with ⟨x, rfl⟩
      apply Finset.mem_map.mpr
      refine ⟨x, ?_, rfl⟩
      simpa [localSet] using hy.2
  change localSet.card = ambientSet.card
  rw [← hsets, Finset.card_map]

/-- Reversing a Boolean ASS edge does not change the number of restricted
points satisfying an ambient predicate. -/
lemma assRestriction_filter_card_eq_reverse
    {r : ℕ} (hr : 0 < r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (π : Bool ≃ Bool) (pred : BooleanCube (r + 1) → Prop)
    [DecidablePred pred] :
    (Finset.univ.filter (fun x : BooleanCube r =>
      pred (assRestriction hr i j hij π x))).card =
      (Finset.univ.filter (fun x : BooleanCube r =>
        pred (assRestriction hr j i hij.symm π x))).card := by
  classical
  rw [assRestriction_filter_card_eq_hyperplane hr i j hij π pred,
    assRestriction_filter_card_eq_hyperplane hr j i hij.symm π pred]
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnot : ∀ b : Bool, π (!b) = !(π b) := by
    intro b
    apply Bool.eq_not_of_ne
    intro h
    have hb := π.injective h
    exact (Bool.not_eq_self b).mp hb
  have hππ : ∀ b : Bool, π (π b) = b := by
    intro b
    cases b <;> cases h : π false <;> simp_all
  constructor
  · rintro ⟨hedge, hpred⟩
    refine ⟨?_, hpred⟩
    have h := congrArg π hedge
    rw [hππ] at h
    exact h.symm
  · rintro ⟨hedge, hpred⟩
    refine ⟨?_, hpred⟩
    have h := congrArg π hedge
    rw [hππ] at h
    exact h.symm

/-- The image of an ASS restriction is the expected Boolean hyperplane size. -/
lemma assRestriction_range_card {r : ℕ} (hr : 0 < r)
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool) :
    Fintype.card (Set.range (assRestriction hr i j hij π)) = 2 ^ r := by
  rw [Set.card_range_of_injective (assRestriction_injective hr i j hij π)]
  simp

/-- Boolean negation, as a permutation of `Bool`. -/
def assComplementPermutation : Bool ≃ Bool :=
  { toFun := Bool.not
    invFun := Bool.not
    left_inv := by intro b; cases b <;> rfl
    right_inv := by intro b; cases b <;> rfl }

lemma boolEquiv_symm_eq_self (π : Bool ≃ Bool) : π.symm = π := by
  have hnot : ∀ b : Bool, π (!b) = !(π b) := by
    intro b
    apply Bool.eq_not_of_ne
    intro h
    have hb := π.injective h
    exact (Bool.not_eq_self b).mp hb
  have hinv : ∀ b : Bool, π (π b) = b := by
    intro b
    cases b <;> cases h : π false <;> simp_all
  ext b
  apply π.injective
  rw [π.apply_symm_apply]
  exact (hinv b).symm

/-- The additive-group polynomial for the Boolean complement factor
`c * (x_j + x_i - 1)`. -/
def assComplementFactorTerm
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin n) (t : G × Finset (Fin n)) :
    List (G × Finset (Fin n)) :=
  [(t.1, insert i t.2), (t.1, insert j t.2), (-t.1, t.2)]

/-- Multiplication of a group polynomial by the complement factor `x_i + x_j - 1`, term
by term (`assComplementFactorTerm`). -/
def assMultiplyByComplementFactor
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin n) (p : GroupPolynomial (Fin n) G) :
    GroupPolynomial (Fin n) G :=
  ⟨p.terms.flatMap (assComplementFactorTerm i j)⟩

/-- The polynomial `c * (x_i + x_j - 1)`, which vanishes on the complement hyperplane
`x_j = ¬ x_i` (`eval_assComplementFactorPolynomial_on_assRestriction`). -/
def assComplementFactorPolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (c : G) (i j : Fin n) : GroupPolynomial (Fin n) G :=
  ⟨assComplementFactorTerm i j (c, ∅)⟩

lemma eval_assComplementFactorPolynomial_on_assRestriction
    {r : ℕ} {G : Type*} [AddCommGroup G]
    (hr : 0 < r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (c : G) (x : BooleanCube r) :
    GroupPolynomial.eval
        (assComplementFactorPolynomial c i j)
        (fun b k => b k)
        (assRestriction hr i j hij assComplementPermutation x) = 0 := by
  let π := assComplementPermutation
  change GroupPolynomial.eval
      (assComplementFactorPolynomial c i j)
      (fun b k => b k)
      (assRestriction hr i j hij π x) = 0
  unfold assComplementFactorPolynomial assComplementFactorTerm GroupPolynomial.eval
  simp only [List.map_cons, List.sum_cons]
  simp [GroupPolynomial.monomialEval,
    assRestriction_apply_deleted hr hij π x,
    assRestriction_apply_retained hr hij π x]
  by_cases hv : x (assDeleteIndex hr j i) = true
  · simp [hv, π, assComplementPermutation]
  · have hv' : x (assDeleteIndex hr j i) = false :=
      Bool.eq_false_of_ne_true hv
    simp [hv', π, assComplementPermutation]

lemma assMultiplyByComplementFactor_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (i j : Fin n) (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d) :
    (assMultiplyByComplementFactor i j p).HasDegreeAtMost (d + 1) := by
  intro t ht
  change t ∈ p.terms.flatMap (assComplementFactorTerm i j) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have huDegree := hp u hu
  have htu' :
      t = (u.1, insert i u.2) ∨
      t = (u.1, insert j u.2) ∨
      t = (-u.1, u.2) := by
    simpa [assComplementFactorTerm] using htu
  rcases htu' with htu | htu
  · subst t
    change (insert i u.2).card ≤ d + 1
    exact (Finset.card_insert_le i u.2).trans
      (Nat.add_le_add_right huDegree 1)
  · rcases htu with htu | htu
    · subst t
      change (insert j u.2).card ≤ d + 1
      exact (Finset.card_insert_le j u.2).trans
        (Nat.add_le_add_right huDegree 1)
    · subst t
      change u.2.card ≤ d + 1
      omega

lemma eval_assMultiplyByComplementFactor
    {n : ℕ} {X G : Type*} [AddCommGroup G]
    (i j : Fin n) (p : GroupPolynomial (Fin n) G)
    (coordinate : X → Fin n → Bool) (x : X) :
    GroupPolynomial.eval
        (assMultiplyByComplementFactor i j p) coordinate x =
      ((if coordinate x i = true then (1 : ℤ) else 0) +
        (if coordinate x j = true then (1 : ℤ) else 0) - 1) •
          GroupPolynomial.eval p coordinate x := by
  cases p with
  | mk terms =>
      simp only [assMultiplyByComplementFactor, GroupPolynomial.eval]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          simp only [assComplementFactorTerm]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [monomialEval_insert, monomialEval_insert, monomialEval_neg]
          rw [ih]
          by_cases hi : coordinate x i = true
          · by_cases hj : coordinate x j = true <;>
              simp [hi, hj, sub_eq_add_neg]
          · by_cases hj : coordinate x j = true <;>
              simp [hi, hj, sub_eq_add_neg]

/-- Multiplication of one term `c * x^S` by the coordinate `x_i`, giving `c * x^(S ∪ {i})`. -/
def assCoordinateFactorTerm
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (i : Fin n) (t : G × Finset (Fin n)) :
    List (G × Finset (Fin n)) :=
  [(t.1, insert i t.2)]

/-- Multiplication of a group polynomial by the coordinate `x_i`, term by term. -/
def assMultiplyByCoordinateFactor
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (i : Fin n) (p : GroupPolynomial (Fin n) G) :
    GroupPolynomial (Fin n) G :=
  ⟨p.terms.flatMap (assCoordinateFactorTerm i)⟩

lemma assMultiplyByCoordinateFactor_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (i : Fin n) (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d) :
    (assMultiplyByCoordinateFactor i p).HasDegreeAtMost (d + 1) := by
  intro t ht
  change t ∈ p.terms.flatMap (assCoordinateFactorTerm i) at ht
  rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
  have huDegree := hp u hu
  have htu' : t = (u.1, insert i u.2) := by
    simpa [assCoordinateFactorTerm] using htu
  subst t
  change (insert i u.2).card ≤ d + 1
  exact (Finset.card_insert_le i u.2).trans
    (Nat.add_le_add_right huDegree 1)

lemma eval_assMultiplyByCoordinateFactor
    {n : ℕ} {X G : Type*} [AddCommGroup G]
    (i : Fin n) (p : GroupPolynomial (Fin n) G)
    (coordinate : X → Fin n → Bool) (x : X) :
    GroupPolynomial.eval
        (assMultiplyByCoordinateFactor i p) coordinate x =
      (if coordinate x i = true then (1 : ℤ) else 0) •
        GroupPolynomial.eval p coordinate x := by
  cases p with
  | mk terms =>
      simp only [assMultiplyByCoordinateFactor, GroupPolynomial.eval]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          simp only [assCoordinateFactorTerm]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [monomialEval_insert, ih]
          by_cases hi : coordinate x i = true
          · simp [hi]
          · simp [hi]

/-- The integer `1` or `0` encoded by a Boolean value. -/
def assBooleanIndicatorInt (b : Bool) : ℤ :=
  if b = true then 1 else 0

/-- The integer value at `x` of one factor of the star basis of equation (41):
`x_center + x_a - 1` for a leaf `a`, and `x_a` for any other coordinate. -/
def assStarFactorValue
    {n : ℕ} (center : Fin n) (leaves : Finset (Fin n))
    (a : Fin n) (x : BooleanCube n) : ℤ :=
  if a ∈ leaves then
    assBooleanIndicatorInt (x center) +
      assBooleanIndicatorInt (x a) - 1
  else
    assBooleanIndicatorInt (x a)

/-- The expanded additive-group polynomial for one star-basis support. -/
noncomputable def assStarBasisPolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c : G) (S : Finset (Fin n)) : GroupPolynomial (Fin n) G :=
  S.toList.foldr
    (fun a p =>
      if a ∈ leaves then
        assMultiplyByComplementFactor center a p
      else
        assMultiplyByCoordinateFactor a p)
    ⟨[(c, ∅)]⟩

/-- The value at `x` of the star-basis function with coefficient `c` and support `S`,
namely `(∏ a ∈ S, assStarFactorValue center leaves a x) • c`.  `assStarBasisPolynomial`
evaluates to it (`eval_assStarBasisPolynomial`). -/
noncomputable def assStarBasisValue
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c : G) (S : Finset (Fin n)) (x : BooleanCube n) : G :=
  S.toList.foldr
    (fun a z => assStarFactorValue center leaves a x • z)
    c

lemma eval_assStarBasisPolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c : G) (S : Finset (Fin n)) (x : BooleanCube n) :
    GroupPolynomial.eval
        (assStarBasisPolynomial center leaves c S)
        (fun b k => b k) x =
      assStarBasisValue center leaves c S x := by
  classical
  unfold assStarBasisPolynomial assStarBasisValue
  have hfold : ∀ as : List (Fin n),
      GroupPolynomial.eval
          (as.foldr
            (fun a p =>
              if a ∈ leaves then
                assMultiplyByComplementFactor center a p
              else
                assMultiplyByCoordinateFactor a p)
            ⟨[(c, ∅)]⟩)
          (fun b k => b k) x =
        as.foldr (fun a z => assStarFactorValue center leaves a x • z) c := by
    intro as
    induction as with
    | nil =>
        simp [GroupPolynomial.eval, GroupPolynomial.monomialEval]
    | cons a as ih =>
        by_cases ha : a ∈ leaves
        · simp only [List.foldr, ha, ite_eq_left]
          rw [eval_assMultiplyByComplementFactor, ih]
          simp [assStarFactorValue, assBooleanIndicatorInt, ha]
        · simp only [List.foldr, ha, ite_false]
          rw [eval_assMultiplyByCoordinateFactor, ih]
          simp [assStarFactorValue, assBooleanIndicatorInt, ha]
  exact hfold S.toList

lemma assStarBasisPolynomial_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c : G) (S : Finset (Fin n))
    (hS : S.card ≤ d) :
    (assStarBasisPolynomial center leaves c S).HasDegreeAtMost d := by
  classical
  unfold assStarBasisPolynomial
  have hfold : ∀ as : List (Fin n),
      (as.foldr
          (fun a p =>
            if a ∈ leaves then
              assMultiplyByComplementFactor center a p
            else
              assMultiplyByCoordinateFactor a p)
          ⟨[(c, ∅)]⟩).HasDegreeAtMost as.length := by
    intro as
    induction as with
    | nil =>
        intro t ht
        have ht' : t = (c, ∅) := by simpa using ht
        subst t
        simp
    | cons a as ih =>
        by_cases ha : a ∈ leaves
        · simpa [List.foldr, ha, Nat.succ_eq_add_one] using
            assMultiplyByComplementFactor_hasDegreeAtMost center a _ ih
        · simpa [List.foldr, ha, Nat.succ_eq_add_one] using
            assMultiplyByCoordinateFactor_hasDegreeAtMost a _ ih
  intro t ht
  exact (hfold S.toList t ht).trans (by simpa using hS)

lemma eval_assStarBasisPolynomial_on_assRestriction_eq_zero
    {r : ℕ} {G : Type*} [AddCommGroup G]
    (hr : 0 < r) (center a : Fin (r + 1))
    (hca : center ≠ a) (leaves S : Finset (Fin (r + 1)))
    (c : G) (haS : a ∈ S) (haLeaves : a ∈ leaves)
    (x : BooleanCube r) :
    GroupPolynomial.eval
        (assStarBasisPolynomial center leaves c S)
        (fun b k => b k)
        (assRestriction hr center a hca assComplementPermutation x) = 0 := by
  rw [eval_assStarBasisPolynomial]
  let y : BooleanCube (r + 1) :=
    assRestriction hr center a hca assComplementPermutation x
  have hfactor :
      assStarFactorValue center leaves a y = 0 := by
    unfold assStarFactorValue
    rw [ite_eq_left haLeaves]
    dsimp [y]
    rw [assRestriction_apply_retained hr hca assComplementPermutation x,
      assRestriction_apply_deleted hr hca assComplementPermutation x]
    cases h : x (assDeleteIndex hr a center) <;>
      simp [assBooleanIndicatorInt, assComplementPermutation]
  have hfold : ∀ as : List (Fin (r + 1)), a ∈ as →
      as.foldr (fun b z => assStarFactorValue center leaves b y • z) c = 0 := by
    intro as
    induction as with
    | nil =>
        intro ha
        simp at ha
    | cons b bs ih =>
        intro ha
        simp only [List.mem_cons] at ha
        simp only [List.foldr]
        rcases ha with hba | ha
        · subst b
          simp [hfactor]
        · rw [ih ha]
          simp
  change S.toList.foldr
      (fun b z => assStarFactorValue center leaves b y • z) c = 0
  exact hfold S.toList (by simpa using haS)

/-- Realize a finite coefficient family in the star basis from equation (41). -/
noncomputable def assStarBasisRealization
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (q : GroupPolynomial (Fin n) G) : GroupPolynomial (Fin n) G :=
  ⟨q.terms.flatMap (fun u =>
    (assStarBasisPolynomial center leaves u.1 u.2).terms)⟩

lemma eval_assStarBasisRealization
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (q : GroupPolynomial (Fin n) G) (x : BooleanCube n) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves q)
        (fun b k => b k) x =
      (q.terms.map fun u =>
        assStarBasisValue center leaves u.1 u.2 x).sum := by
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          simp [assStarBasisRealization, GroupPolynomial.eval]
      | cons u us ih =>
          simp only [assStarBasisRealization, GroupPolynomial.eval,
            List.flatMap_cons, List.map_append, List.sum_append,
            List.map_cons, List.sum_cons]
          have hhead :
              (List.map (fun t =>
                GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 x)
                (assStarBasisPolynomial center leaves u.1 u.2).terms).sum =
              assStarBasisValue center leaves u.1 u.2 x := by
            simpa only [GroupPolynomial.eval] using
              eval_assStarBasisPolynomial center leaves u.1 u.2 x
          have htail :
              (List.map (fun t =>
                GroupPolynomial.monomialEval (fun b k => b k) t.1 t.2 x)
                (List.flatMap (fun u =>
                  (assStarBasisPolynomial center leaves u.1 u.2).terms) us)).sum =
              (List.map (fun u =>
                assStarBasisValue center leaves u.1 u.2 x) us).sum := by
            simpa only [assStarBasisRealization,
              GroupPolynomial.eval] using ih
          exact congrArg₂ (· + ·) hhead htail

lemma assStarBasisRealization_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (q : GroupPolynomial (Fin n) G) (hq : q.HasDegreeAtMost d) :
    (assStarBasisRealization center leaves q).HasDegreeAtMost d := by
  intro u hu
  change u ∈ q.terms.flatMap (fun v =>
    (assStarBasisPolynomial center leaves v.1 v.2).terms) at hu
  rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
  exact assStarBasisPolynomial_hasDegreeAtMost
    center leaves v.1 v.2 (hq v hv) u huv

/-- The support choices in the equation-(41) star-basis expansion: `R`
records leaf factors replaced by the center coordinate and `D` records leaf
factors replaced by the constant term. -/
def assStarExpansionRelation
    {n : ℕ} (center : Fin n) (leaves S U : Finset (Fin n)) : Prop :=
  ∃ R D : Finset (Fin n),
    R ⊆ S ∩ leaves ∧
    D ⊆ S ∩ leaves ∧
    Disjoint R D ∧
    U = (S \ (R ∪ D)) ∪ if R.Nonempty then {center} else ∅

lemma assStarBasisFold_relation
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves) (c : G)
    (as : List (Fin n)) (hnodup : as.Nodup)
    (u : G × Finset (Fin n))
    (hu : u ∈
      (as.foldr
        (fun a p =>
          if a ∈ leaves then
            assMultiplyByComplementFactor center a p
          else
            assMultiplyByCoordinateFactor a p)
        ⟨[(c, ∅)]⟩).terms) :
    assStarExpansionRelation center leaves as.toFinset u.2 := by
  induction as generalizing u with
  | nil =>
      have hu' : u = (c, ∅) := by simpa using hu
      subst u
      exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
  | cons a as ih =>
      have haas : a ∉ as := List.nodup_cons.mp hnodup |>.1
      have htailNodup : as.Nodup := List.nodup_cons.mp hnodup |>.2
      by_cases haleaf : a ∈ leaves
      · simp only [List.foldr, haleaf, ite_eq_left,
          assMultiplyByComplementFactor] at hu
        rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
        rcases ih htailNodup v hv with ⟨R, D, hR, hD, hRD, hform⟩
        have haR : a ∉ R := by
          intro ha
          exact haas (by
            have := hR ha
            simpa using (Finset.mem_inter.mp this).1)
        have haD : a ∉ D := by
          intro ha
          exact haas (by
            have := hD ha
            simpa using (Finset.mem_inter.mp this).1)
        have huv' :
            u = (v.1, insert center v.2) ∨
            u = (v.1, insert a v.2) ∨
            u = (-v.1, v.2) := by
          simpa [assComplementFactorTerm] using huv
        rcases huv' with rfl | rfl | rfl
        · refine ⟨insert a R, D, ?_, ?_, ?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · simp [haleaf]
            · have hz' := hR hz
              simp only [List.toFinset_cons, Finset.mem_inter,
                Finset.mem_insert]
              exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
                (Finset.mem_inter.mp hz').2⟩
          · intro z hz
            have hz' := hD hz
            simp only [List.toFinset_cons, Finset.mem_inter,
              Finset.mem_insert]
            exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
              (Finset.mem_inter.mp hz').2⟩
          · exact Finset.disjoint_left.mpr (by
              intro z hzR hzD
              rcases Finset.mem_insert.mp hzR with rfl | hzR
              · exact haD hzD
              · exact (Finset.disjoint_left.mp hRD) hzR hzD)
          · rw [hform]
            ext z
            simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
              Finset.insert_nonempty, if_true, Finset.mem_singleton]
            by_cases hzc : z = center
            · simp only [hzc, true_or, or_true]
            · have hnot : z ∉ (if R.Nonempty then {center} else ∅ : Finset (Fin n)) := by
                split <;> simp [hzc]
              simp only [hzc, hnot, false_or, or_false]
              by_cases hza : z = a
              · subst z
                have ha' : a ∉ as.toFinset := fun h => haas (List.mem_toFinset.mp h)
                simp only [ha', false_and, eq_self, true_or, or_true, not_true_eq_false, and_false]
              · simp only [hza, false_or]
        · refine ⟨R, D, ?_, ?_, hRD, ?_⟩
          · intro z hz
            have hz' := hR hz
            simp only [List.toFinset_cons, Finset.mem_inter,
              Finset.mem_insert]
            exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
              (Finset.mem_inter.mp hz').2⟩
          · intro z hz
            have hz' := hD hz
            simp only [List.toFinset_cons, Finset.mem_inter,
              Finset.mem_insert]
            exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
              (Finset.mem_inter.mp hz').2⟩
          · rw [hform]
            ext z
            simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
            by_cases hza : z = a
            · subst z
              simp only [true_or, haR, haD, or_self, not_false_eq_true, and_true]
            · simp only [hza, false_or]
        · refine ⟨R, insert a D, ?_, ?_, ?_, ?_⟩
          · intro z hz
            have hz' := hR hz
            simp only [List.toFinset_cons, Finset.mem_inter,
              Finset.mem_insert]
            exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
              (Finset.mem_inter.mp hz').2⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · simp [haleaf]
            · have hz' := hD hz
              simp only [List.toFinset_cons, Finset.mem_inter,
                Finset.mem_insert]
              exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
                (Finset.mem_inter.mp hz').2⟩
          · exact Finset.disjoint_left.mpr (by
              intro z hzR hzD
              rcases Finset.mem_insert.mp hzD with rfl | hzD
              · exact haR hzR
              · exact (Finset.disjoint_left.mp hRD) hzR hzD)
          · rw [hform]
            ext z
            simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
            by_cases hza : z = a
            · subst z
              have ha' : a ∉ as.toFinset := fun h => haas (List.mem_toFinset.mp h)
              simp only [ha', false_and, false_or, eq_self, true_or, or_true, not_true_eq_false,
                and_false]
            · simp only [hza, false_or]
      · simp only [List.foldr, haleaf, ite_false,
          assMultiplyByCoordinateFactor] at hu
        rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
        have huv' : u = (v.1, insert a v.2) := by
          simpa [assCoordinateFactorTerm] using huv
        subst u
        rcases ih htailNodup v hv with ⟨R, D, hR, hD, hRD, hform⟩
        have haR : a ∉ R := by
          intro ha
          exact haleaf (Finset.mem_inter.mp (hR ha)).2
        have haD : a ∉ D := by
          intro ha
          exact haleaf (Finset.mem_inter.mp (hD ha)).2
        refine ⟨R, D, ?_, ?_, hRD, ?_⟩
        · intro z hz
          have hz' := hR hz
          simp only [List.toFinset_cons, Finset.mem_inter,
            Finset.mem_insert]
          exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
            (Finset.mem_inter.mp hz').2⟩
        · intro z hz
          have hz' := hD hz
          simp only [List.toFinset_cons, Finset.mem_inter,
            Finset.mem_insert]
          exact ⟨Or.inr (Finset.mem_inter.mp hz').1,
            (Finset.mem_inter.mp hz').2⟩
        · rw [hform]
          ext z
          simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
          by_cases hza : z = a
          · subst z
            simp only [true_or, haR, haD, or_self, not_false_eq_true, and_true]
          · simp only [hza, false_or]

lemma assStarBasisPolynomial_relation
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves) (c : G) (S : Finset (Fin n))
    (u : G × Finset (Fin n))
    (hu : u ∈ (assStarBasisPolynomial center leaves c S).terms) :
    assStarExpansionRelation center leaves S u.2 := by
  unfold assStarBasisPolynomial at hu
  simpa using assStarBasisFold_relation center leaves hcenter c S.toList
    (Finset.nodup_toList S) u hu

theorem assStarExpansionRelation_eq_or_paperGradedLexLt
    {n : ℕ} (center : Fin n) (leaves S U : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (horder : ∀ a ∈ leaves, center < a)
    (hrel : assStarExpansionRelation center leaves S U) :
    U = S ∨ paperGradedLexLt U S := by
  classical
  rcases hrel with ⟨R, D, hR, hD, hRD, hform⟩
  let K := R ∪ D
  change U = (S \ K) ∪ if R.Nonempty then {center} else ∅ at hform
  have hKsub : K ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_inter.mp (hR hz)).1
    · exact (Finset.mem_inter.mp (hD hz)).1
  have hcenterK : center ∉ K := by
    intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hcenter (Finset.mem_inter.mp (hR hz)).2
    · exact hcenter (Finset.mem_inter.mp (hD hz)).2
  by_cases hRne : R.Nonempty
  · rw [ite_eq_left hRne] at hform
    have hKne : K.Nonempty := by
      rcases hRne with ⟨a, ha⟩
      exact ⟨a, Finset.mem_union_left D ha⟩
    by_cases hcenterS : center ∈ S
    · have hcenterDiff : center ∈ S \ K :=
        Finset.mem_sdiff.mpr ⟨hcenterS, hcenterK⟩
      have hU : U = S \ K := by
        rw [hform]
        exact Finset.union_eq_left.mpr (by simp [hcenterDiff])
      apply Or.inr
      apply Or.inl
      rw [hU]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hKsub hKne)
    · have hcenterDiff : center ∉ S \ K := by
        intro hz
        exact hcenterS (Finset.mem_sdiff.mp hz).1
      have hcardU : U.card = (S \ K).card + 1 := by
        rw [hform, Finset.card_union_of_disjoint]
        · simp
        · exact Finset.disjoint_singleton_right.mpr hcenterDiff
      have hcardS : (S \ K).card + K.card = S.card :=
        Finset.card_sdiff_add_card_eq_card hKsub
      by_cases hKcard : K.card = 1
      · have hRcard : R.card = 1 := by
          have hKsum := Finset.card_union_of_disjoint hRD
          rw [hKcard] at hKsum
          have hRpos := Finset.card_pos.mpr hRne
          omega
        have hDempty : D = ∅ := by
          apply Finset.card_eq_zero.mp
          have hKsum := Finset.card_union_of_disjoint hRD
          rw [hKcard, hRcard] at hKsum
          omega
        obtain ⟨a, haR⟩ := hRne
        have hReq : R = {a} := by
          obtain ⟨b, hRb⟩ := Finset.card_eq_one.mp hRcard
          have hab : a = b := by simpa [hRb] using haR
          simpa [hab] using hRb
        have haS : a ∈ S := (Finset.mem_inter.mp (hR haR)).1
        have haLeaf : a ∈ leaves := (Finset.mem_inter.mp (hR haR)).2
        have hca : center ≠ a := ne_of_lt (horder a haLeaf)
        have hU : U = (S \ {a}) ∪ {center} := by
          simpa [K, hReq, hDempty] using hform
        have hUS : U \ S = {center} := by
          ext z
          simp
          aesop
        have hSU : S \ U = {a} := by
          ext z
          simp
          aesop
        apply Or.inr
        apply Or.inr
        constructor
        · omega
        · unfold paperColexLt
          refine ⟨a, ?_, ?_, ?_⟩
          · rw [hUS, hSU]
            simp
          · intro z hz
            rw [hUS, hSU] at hz
            simp only [Finset.mem_union, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (horder a haLeaf).le
            · exact le_rfl
          · rw [hSU]
            simp
      · apply Or.inr
        apply Or.inl
        have hKpos := Finset.card_pos.mpr hKne
        omega
  · have hRempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    rw [ite_eq_right hRne] at hform
    have hK : K = D := by simp [K, hRempty]
    rw [hK] at hform
    simp only [Finset.union_empty] at hform
    by_cases hDne : D.Nonempty
    · apply Or.inr
      apply Or.inl
      rw [hform]
      have hDsub : D ⊆ S := by
        intro z hz
        exact (Finset.mem_inter.mp (hD hz)).1
      exact Finset.card_lt_card (Finset.sdiff_ssubset hDsub hDne)
    · apply Or.inl
      have hDempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDne
      simpa [hDempty] using hform

lemma assMultiplyByCoordinateFactor_coeff_insert
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (a : Fin n) (T : Finset (Fin n))
    (p : GroupPolynomial (Fin n) G)
    (haT : a ∉ T) (hp : ∀ u ∈ p.terms, a ∉ u.2) :
    GroupPolynomial.coeff
        (assMultiplyByCoordinateFactor a p) (insert a T) =
      GroupPolynomial.coeff p T := by
  cases p with
  | mk terms =>
      induction terms with
      | nil =>
          simp [assMultiplyByCoordinateFactor, GroupPolynomial.coeff]
      | cons u us ih =>
          have hau : a ∉ u.2 := hp u (by simp)
          have htail : ∀ v ∈ us, a ∉ v.2 := by
            intro v hv
            exact hp v (by simp [hv])
          have hins : insert a u.2 = insert a T ↔ u.2 = T := by
            constructor
            · intro hEq
              ext z
              by_cases hza : z = a
              · subst z
                simp [hau, haT]
              · simpa [hza] using Finset.ext_iff.mp hEq z
            · intro hEq
              rw [hEq]
          have iht := ih htail
          simp only [assMultiplyByCoordinateFactor,
            GroupPolynomial.coeff] at iht
          simp only [assMultiplyByCoordinateFactor, List.flatMap_cons,
            assCoordinateFactorTerm, GroupPolynomial.coeff,
            List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil]
          rw [if_congr hins rfl rfl, iht]
          simp

lemma assMultiplyByComplementFactor_coeff_insert_leaf
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center a : Fin n) (T : Finset (Fin n))
    (p : GroupPolynomial (Fin n) G)
    (hca : center ≠ a) (hcenterT : center ∉ T) (haT : a ∉ T)
    (hp : ∀ u ∈ p.terms, a ∉ u.2) :
    GroupPolynomial.coeff
        (assMultiplyByComplementFactor center a p) (insert a T) =
      GroupPolynomial.coeff p T := by
  cases p with
  | mk terms =>
      induction terms with
      | nil =>
          simp [assMultiplyByComplementFactor, GroupPolynomial.coeff]
      | cons u us ih =>
          have hau : a ∉ u.2 := hp u (by simp)
          have htail : ∀ v ∈ us, a ∉ v.2 := by
            intro v hv
            exact hp v (by simp [hv])
          have hcenterTarget : center ∉ insert a T := by
            simp [hca, hcenterT]
          have hreplace :
              insert center u.2 ≠ insert a T := by
            intro hEq
            exact hcenterTarget (hEq ▸ Finset.mem_insert_self center u.2)
          have hdelete : u.2 ≠ insert a T := by
            intro hEq
            exact hau (hEq ▸ Finset.mem_insert_self a T)
          have hins : insert a u.2 = insert a T ↔ u.2 = T := by
            constructor
            · intro hEq
              ext z
              by_cases hza : z = a
              · subst z
                simp [hau, haT]
              · simpa [hza] using Finset.ext_iff.mp hEq z
            · intro hEq
              rw [hEq]
          have iht := ih htail
          simp only [assMultiplyByComplementFactor,
            GroupPolynomial.coeff] at iht
          simp only [assMultiplyByComplementFactor, List.flatMap_cons,
            assComplementFactorTerm, GroupPolynomial.coeff,
            List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil]
          rw [ite_eq_right hreplace, if_congr hins rfl rfl, ite_eq_right hdelete, iht]
          simp

lemma assStarBasisFold_coeff_self_of_center_not_mem
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves) (c : G)
    (as : List (Fin n)) (hnodup : as.Nodup)
    (hcenterAs : center ∉ as) :
    GroupPolynomial.coeff
        (as.foldr
          (fun a p =>
            if a ∈ leaves then
              assMultiplyByComplementFactor center a p
            else
              assMultiplyByCoordinateFactor a p)
          ⟨[(c, ∅)]⟩)
        as.toFinset = c := by
  induction as with
  | nil =>
      simp [GroupPolynomial.coeff]
  | cons a as ih =>
      have haas : a ∉ as := List.nodup_cons.mp hnodup |>.1
      have htailNodup : as.Nodup := List.nodup_cons.mp hnodup |>.2
      have hca : center ≠ a := by
        intro hEq
        exact hcenterAs (by simp [hEq])
      have hcenterTail : center ∉ as := by
        intro hmem
        exact hcenterAs (by simp [hmem])
      let p : GroupPolynomial (Fin n) G :=
        as.foldr
          (fun b q =>
            if b ∈ leaves then
              assMultiplyByComplementFactor center b q
            else
              assMultiplyByCoordinateFactor b q)
          ⟨[(c, ∅)]⟩
      have haSupport : ∀ u ∈ p.terms, a ∉ u.2 := by
        intro u hu hau
        have hrel := assStarBasisFold_relation
          center leaves hcenter c as htailNodup u hu
        rcases hrel with ⟨R, D, hR, hD, hRD, hform⟩
        rw [hform] at hau
        have hcenterNe : a ≠ center := hca.symm
        by_cases hRne : R.Nonempty
        · simp [haas, hRne] at hau
          exact hcenterNe hau
        · simp [haas, hRne] at hau
      have htail :
          GroupPolynomial.coeff p as.toFinset = c := by
        exact ih htailNodup hcenterTail
      simp only [List.foldr, List.toFinset_cons]
      by_cases haleaf : a ∈ leaves
      · rw [ite_eq_left haleaf,
          assMultiplyByComplementFactor_coeff_insert_leaf
            center a as.toFinset p hca
            (by simpa using hcenterTail)
            (by simpa using haas) haSupport]
        exact htail
      · rw [ite_eq_right haleaf,
          assMultiplyByCoordinateFactor_coeff_insert
            a as.toFinset p (by simpa using haas) haSupport]
        exact htail

lemma assStarBasisPolynomial_coeff_self_of_center_not_mem
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves) (c : G) (S : Finset (Fin n))
    (hcenterS : center ∉ S) :
    GroupPolynomial.coeff
        (assStarBasisPolynomial center leaves c S) S = c := by
  unfold assStarBasisPolynomial
  simpa using assStarBasisFold_coeff_self_of_center_not_mem
    center leaves hcenter c S.toList (Finset.nodup_toList S)
      (by simpa using hcenterS)

lemma assStarBasisValue_eq_monomialEval_of_center_mem
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves) (c : G) (S : Finset (Fin n))
    (hcenterS : center ∈ S) (x : BooleanCube n) :
    assStarBasisValue center leaves c S x =
      GroupPolynomial.monomialEval (fun b k => b k) c S x := by
  unfold assStarBasisValue
  by_cases hx : x center = true
  · have hfactor : ∀ a,
        assStarFactorValue center leaves a x =
          if x a = true then 1 else 0 := by
      intro a
      unfold assStarFactorValue
      by_cases haleaf : a ∈ leaves <;>
        simp [haleaf, assBooleanIndicatorInt, hx]
    have hfold : ∀ as : List (Fin n),
        as.foldr (fun a z => assStarFactorValue center leaves a x • z) c =
          if ∀ a ∈ as, x a = true then c else 0 := by
      intro as
      induction as with
      | nil => simp
      | cons a as ih =>
          rw [List.foldr, hfactor, ih]
          by_cases ha : x a = true
          · by_cases hall : ∀ b ∈ as, x b = true <;>
              simp [ha, hall]
          · simp [ha]
    rw [hfold S.toList]
    unfold GroupPolynomial.monomialEval
    simp
  · have hfactor :
        assStarFactorValue center leaves center x = 0 := by
      simp [assStarFactorValue, hcenter, assBooleanIndicatorInt, hx]
    have hfold : ∀ as : List (Fin n), center ∈ as →
        as.foldr (fun a z => assStarFactorValue center leaves a x • z) c = 0 := by
      intro as
      induction as with
      | nil =>
          intro hmem
          simp at hmem
      | cons a as ih =>
          intro hmem
          simp only [List.mem_cons] at hmem
          simp only [List.foldr]
          rcases hmem with hac | htail
          · subst a
            simp [hfactor]
          · rw [ih htail]
            simp
    rw [hfold S.toList (by simpa using hcenterS)]
    unfold GroupPolynomial.monomialEval
    rw [ite_eq_right]
    intro hall
    exact hx (hall center hcenterS)

lemma assStarBasisPolynomial_coeff_self_of_center_mem
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves) (c : G) (S : Finset (Fin n))
    (hcenterS : center ∈ S) :
    GroupPolynomial.coeff
        (assStarBasisPolynomial center leaves c S) S = c := by
  have heval : ∀ x : BooleanCube n,
      GroupPolynomial.eval
          (assStarBasisPolynomial center leaves c S)
          (fun b k => b k) x =
        GroupPolynomial.eval
          (⟨[(c, S)]⟩ : GroupPolynomial (Fin n) G)
          (fun b k => b k) x := by
    intro x
    rw [eval_assStarBasisPolynomial,
      assStarBasisValue_eq_monomialEval_of_center_mem
        center leaves hcenter c S hcenterS x]
    simp [GroupPolynomial.eval]
  have hcoeff := coeff_booleanCube_eq_of_eval_eq
    (assStarBasisPolynomial center leaves c S)
    (⟨[(c, S)]⟩ : GroupPolynomial (Fin n) G) heval S
  simpa [GroupPolynomial.coeff] using hcoeff

lemma assStarBasisPolynomial_coeff_self
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves) (c : G) (S : Finset (Fin n)) :
    GroupPolynomial.coeff
        (assStarBasisPolynomial center leaves c S) S = c := by
  by_cases hcenterS : center ∈ S
  · exact assStarBasisPolynomial_coeff_self_of_center_mem
      center leaves hcenter c S hcenterS
  · exact assStarBasisPolynomial_coeff_self_of_center_not_mem
      center leaves hcenter c S hcenterS

lemma assStarBasisPolynomial_coeff_zero_of_not_eq_or_lt
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (horder : ∀ a ∈ leaves, center < a)
    (U T : Finset (Fin n)) (c : G)
    (hne : T ≠ U) (hnotlt : ¬paperGradedLexLt T U) :
    GroupPolynomial.coeff
        (assStarBasisPolynomial center leaves c U) T = 0 := by
  have hlist : ∀ (terms : List (G × Finset (Fin n))),
      (∀ v ∈ terms, assStarExpansionRelation center leaves U v.2) →
      GroupPolynomial.coeff
          ({terms := terms} : GroupPolynomial (Fin n) G) T = 0 := by
    intro terms hterms
    induction terms with
    | nil =>
        simp [GroupPolynomial.coeff]
    | cons v vs ih =>
        simp only [GroupPolynomial.coeff, List.map_cons, List.sum_cons]
        by_cases hvT : v.2 = T
        · have hshape := assStarExpansionRelation_eq_or_paperGradedLexLt
            center leaves U T hcenter horder (hvT ▸ hterms v (by simp))
          rcases hshape with hEq | hLex
          · exact False.elim (hne hEq)
          · exact False.elim (hnotlt hLex)
        · have htail : ∀ w ∈ vs,
              assStarExpansionRelation center leaves U w.2 := by
            intro w hw
            exact hterms w (by simp [hw])
          rw [ite_eq_right hvT]
          simpa [GroupPolynomial.coeff] using ih htail
  apply hlist (assStarBasisPolynomial center leaves c U).terms
  intro v hv
  exact assStarBasisPolynomial_relation center leaves hcenter c U v hv

lemma assStarBasisValue_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (S : Finset (Fin n)) (x : BooleanCube n) :
    assStarBasisValue center leaves (0 : G) S x = 0 := by
  unfold assStarBasisValue
  induction S.toList with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldr]
      rw [ih]
      simp

lemma assStarBasisValue_add
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c e : G) (S : Finset (Fin n)) (x : BooleanCube n) :
    assStarBasisValue center leaves (c + e) S x =
      assStarBasisValue center leaves c S x +
        assStarBasisValue center leaves e S x := by
  unfold assStarBasisValue
  induction S.toList with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldr]
      rw [ih, smul_add]

lemma assStarBasisPolynomial_coeff_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves S T : Finset (Fin n)) :
    GroupPolynomial.coeff
        (assStarBasisPolynomial center leaves (0 : G) S) T = 0 := by
  have heval : ∀ x : BooleanCube n,
      GroupPolynomial.eval
          (assStarBasisPolynomial center leaves (0 : G) S)
          (fun b k => b k) x =
        GroupPolynomial.eval
          (⟨[]⟩ : GroupPolynomial (Fin n) G)
          (fun b k => b k) x := by
    intro x
    rw [eval_assStarBasisPolynomial,
      assStarBasisValue_zero center leaves S x]
    simp [GroupPolynomial.eval]
  have hcoeff := coeff_booleanCube_eq_of_eval_eq
    (assStarBasisPolynomial center leaves (0 : G) S)
    (⟨[]⟩ : GroupPolynomial (Fin n) G) heval T
  simpa [GroupPolynomial.coeff] using hcoeff

lemma assStarBasisPolynomial_coeff_add
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (S : Finset (Fin n)) (c e : G) (T : Finset (Fin n)) :
    GroupPolynomial.coeff
        (assStarBasisPolynomial center leaves (c + e) S) T =
      GroupPolynomial.coeff
          (assStarBasisPolynomial center leaves c S) T +
        GroupPolynomial.coeff
          (assStarBasisPolynomial center leaves e S) T := by
  have heval : ∀ x : BooleanCube n,
      GroupPolynomial.eval
          (assStarBasisPolynomial center leaves (c + e) S)
          (fun b k => b k) x =
        GroupPolynomial.eval
            ({terms :=
              (assStarBasisPolynomial center leaves c S).terms ++
                (assStarBasisPolynomial center leaves e S).terms} :
              GroupPolynomial (Fin n) G)
            (fun b k => b k) x := by
    intro x
    calc
      GroupPolynomial.eval
          (assStarBasisPolynomial center leaves (c + e) S)
          (fun b k => b k) x =
          assStarBasisValue center leaves (c + e) S x :=
        eval_assStarBasisPolynomial center leaves (c + e) S x
      _ = assStarBasisValue center leaves c S x +
          assStarBasisValue center leaves e S x :=
        assStarBasisValue_add center leaves c e S x
      _ = GroupPolynomial.eval
            (assStarBasisPolynomial center leaves c S)
            (fun b k => b k) x +
          GroupPolynomial.eval
            (assStarBasisPolynomial center leaves e S)
            (fun b k => b k) x := by
        rw [eval_assStarBasisPolynomial, eval_assStarBasisPolynomial]
      _ = GroupPolynomial.eval
            ({terms :=
              (assStarBasisPolynomial center leaves c S).terms ++
                (assStarBasisPolynomial center leaves e S).terms} :
              GroupPolynomial (Fin n) G)
            (fun b k => b k) x := by
        simp [GroupPolynomial.eval]
  have hcoeff := coeff_booleanCube_eq_of_eval_eq
    (assStarBasisPolynomial center leaves (c + e) S)
    ({terms :=
      (assStarBasisPolynomial center leaves c S).terms ++
        (assStarBasisPolynomial center leaves e S).terms} :
      GroupPolynomial (Fin n) G) heval T
  simpa [GroupPolynomial.coeff, List.map_append, List.sum_append] using hcoeff

lemma assStarBasisRealization_coeff_eq_sum_coeff
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (q : GroupPolynomial (Fin n) G) (T : Finset (Fin n)) :
    GroupPolynomial.coeff
        (assStarBasisRealization center leaves q) T =
      ∑ S : Finset (Fin n),
        GroupPolynomial.coeff
          (assStarBasisPolynomial center leaves
            (GroupPolynomial.coeff q S) S) T := by
  classical
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          symm
          apply Finset.sum_eq_zero
          intro S hS
          exact assStarBasisPolynomial_coeff_zero center leaves S T
      | cons u us ih =>
          rcases u with ⟨c, S⟩
          have hsplit : ∀ U : Finset (Fin n),
              GroupPolynomial.coeff
                  (assStarBasisPolynomial center leaves
                    ((if S = U then c else 0) +
                      GroupPolynomial.coeff
                        ({terms := us} : GroupPolynomial (Fin n) G) U) U) T =
                GroupPolynomial.coeff
                    (assStarBasisPolynomial center leaves
                      (if S = U then c else 0) U) T +
                  GroupPolynomial.coeff
                    (assStarBasisPolynomial center leaves
                      (GroupPolynomial.coeff
                        ({terms := us} : GroupPolynomial (Fin n) G) U) U) T := by
            intro U
            exact assStarBasisPolynomial_coeff_add
              center leaves U _ _ T
          have hcoeff_cons : ∀ U : Finset (Fin n),
              GroupPolynomial.coeff
                  ({terms := (c, S) :: us} :
                    GroupPolynomial (Fin n) G) U =
                (if S = U then c else 0) +
                  GroupPolynomial.coeff
                    ({terms := us} : GroupPolynomial (Fin n) G) U := by
            intro U
            simp [GroupPolynomial.coeff]
          have hright :
              (∑ U : Finset (Fin n),
                GroupPolynomial.coeff
                  (assStarBasisPolynomial center leaves
                    (GroupPolynomial.coeff
                      ({terms := (c, S) :: us} :
                        GroupPolynomial (Fin n) G) U) U) T) =
                ∑ U : Finset (Fin n),
                  GroupPolynomial.coeff
                    (assStarBasisPolynomial center leaves
                      ((if S = U then c else 0) +
                        GroupPolynomial.coeff
                          ({terms := us} :
                            GroupPolynomial (Fin n) G) U) U) T := by
            apply Finset.sum_congr rfl
            intro U hU
            rw [hcoeff_cons U]
          have hsplitSum :
              (∑ U : Finset (Fin n),
                GroupPolynomial.coeff
                  (assStarBasisPolynomial center leaves
                    ((if S = U then c else 0) +
                      GroupPolynomial.coeff
                        ({terms := us} :
                          GroupPolynomial (Fin n) G) U) U) T) =
                ∑ U : Finset (Fin n),
                  (GroupPolynomial.coeff
                    (assStarBasisPolynomial center leaves
                      (if S = U then c else 0) U) T +
                    GroupPolynomial.coeff
                      (assStarBasisPolynomial center leaves
                        (GroupPolynomial.coeff
                          ({terms := us} :
                            GroupPolynomial (Fin n) G) U) U) T) := by
            apply Finset.sum_congr rfl
            intro U hU
            exact hsplit U
          have hhead :
              (∑ U : Finset (Fin n),
                GroupPolynomial.coeff
                  (assStarBasisPolynomial center leaves
                    (if S = U then c else 0) U) T) =
                GroupPolynomial.coeff
                  (assStarBasisPolynomial center leaves c S) T := by
            have hhead' := Finset.sum_eq_single S
              (f := fun U : Finset (Fin n) =>
                GroupPolynomial.coeff
                  (assStarBasisPolynomial center leaves
                    (if S = U then c else 0) U) T)
              (s := (Finset.univ : Finset (Finset (Fin n))))
              (by
                intro U hU hne
                have hne' : S ≠ U := Ne.symm hne
                simpa [hne'] using
                  (assStarBasisPolynomial_coeff_zero
                    center leaves U T))
              (by
                intro hnot
                exact (hnot (Finset.mem_univ S)).elim)
            simpa using hhead'
          have hleft :
              GroupPolynomial.coeff
                  (assStarBasisRealization center leaves
                    ({terms := (c, S) :: us} :
                      GroupPolynomial (Fin n) G)) T =
                GroupPolynomial.coeff
                    (assStarBasisPolynomial center leaves c S) T +
                  GroupPolynomial.coeff
                    (assStarBasisRealization center leaves
                      ({terms := us} : GroupPolynomial (Fin n) G)) T := by
            simp [assStarBasisRealization, GroupPolynomial.coeff,
              List.flatMap_cons, List.map_append, List.sum_append]
          rw [hleft, ih, hright, hsplitSum,
            Finset.sum_add_distrib, hhead]

lemma eval_assStarBasisRealization_eq_sum_coeff
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (q : GroupPolynomial (Fin n) G) (x : BooleanCube n) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves q)
        (fun b k => b k) x =
      ∑ S : Finset (Fin n),
        assStarBasisValue center leaves
          (GroupPolynomial.coeff q S) S x := by
  classical
  rw [eval_assStarBasisRealization]
  cases q with
  | mk terms =>
      induction terms with
      | nil =>
          simp [GroupPolynomial.coeff, assStarBasisValue_zero]
      | cons u us ih =>
          rcases u with ⟨c, T⟩
          have hsplit : ∀ S : Finset (Fin n),
              assStarBasisValue center leaves
                  ((if T = S then c else 0) +
                    GroupPolynomial.coeff
                      ({terms := us} : GroupPolynomial (Fin n) G) S)
                  S x =
                assStarBasisValue center leaves
                  (if T = S then c else 0) S x +
                assStarBasisValue center leaves
                  (GroupPolynomial.coeff
                    ({terms := us} : GroupPolynomial (Fin n) G) S)
                  S x := by
            intro S
            exact assStarBasisValue_add center leaves _ _ S x
          have hcoeff_cons : ∀ S : Finset (Fin n),
              GroupPolynomial.coeff
                  ({terms := (c, T) :: us} :
                    GroupPolynomial (Fin n) G) S =
                (if T = S then c else 0) +
                  GroupPolynomial.coeff
                    ({terms := us} : GroupPolynomial (Fin n) G) S := by
            intro S
            simp [GroupPolynomial.coeff]
          have hright :
              (∑ S : Finset (Fin n),
                assStarBasisValue center leaves
                  (GroupPolynomial.coeff
                    ({terms := (c, T) :: us} :
                      GroupPolynomial (Fin n) G) S) S x) =
                ∑ S : Finset (Fin n),
                  assStarBasisValue center leaves
                    ((if T = S then c else 0) +
                      GroupPolynomial.coeff
                        ({terms := us} :
                          GroupPolynomial (Fin n) G) S) S x := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [hcoeff_cons S]
          have hsplitSum :
              (∑ S : Finset (Fin n),
                assStarBasisValue center leaves
                  ((if T = S then c else 0) +
                    GroupPolynomial.coeff
                      ({terms := us} :
                        GroupPolynomial (Fin n) G) S) S x) =
                ∑ S : Finset (Fin n),
                  (assStarBasisValue center leaves
                    (if T = S then c else 0) S x +
                  assStarBasisValue center leaves
                    (GroupPolynomial.coeff
                      ({terms := us} :
                        GroupPolynomial (Fin n) G) S) S x) := by
            apply Finset.sum_congr rfl
            intro S hS
            exact hsplit S
          have hhead :
              (∑ S : Finset (Fin n),
                assStarBasisValue center leaves
                  (if T = S then c else 0) S x) =
                assStarBasisValue center leaves c T x := by
            have hhead' := Finset.sum_eq_single T
              (f := fun S : Finset (Fin n) =>
                assStarBasisValue center leaves
                  (if T = S then c else 0) S x)
              (s := (Finset.univ : Finset (Finset (Fin n))))
              (by
                intro S hS hne
                have hne' : T ≠ S := Ne.symm hne
                simp [hne', assStarBasisValue_zero])
              (by
                intro hnot
                exact (hnot (Finset.mem_univ T)).elim)
            simpa using hhead'
          simp only [List.map_cons, List.sum_cons]
          rw [hright, hsplitSum, Finset.sum_add_distrib, hhead, ih]

theorem assStarBasisCoeff_eq_of_eval_eq
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (horder : ∀ a ∈ leaves, center < a)
    (p q : GroupPolynomial (Fin n) G)
    (hEq : ∀ x : BooleanCube n,
      GroupPolynomial.eval
          (assStarBasisRealization center leaves p)
          (fun b k => b k) x =
        GroupPolynomial.eval
          (assStarBasisRealization center leaves q)
          (fun b k => b k) x) :
    ∀ S, GroupPolynomial.coeff p S = GroupPolynomial.coeff q S := by
  classical
  have hrawCoeff : ∀ T : Finset (Fin n),
      GroupPolynomial.coeff
          (assStarBasisRealization center leaves p) T =
        GroupPolynomial.coeff
          (assStarBasisRealization center leaves q) T := by
    intro T
    exact coeff_booleanCube_eq_of_eval_eq
      (assStarBasisRealization center leaves p)
      (assStarBasisRealization center leaves q) hEq T
  by_contra hnot
  push Not at hnot
  obtain ⟨T, hTdiff⟩ := hnot
  let D : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter
      (fun U => GroupPolynomial.coeff p U ≠ GroupPolynomial.coeff q U)
  have hD : D.Nonempty := by
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTdiff⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ :=
    exists_paperGradedLex_max_finset D hD
  have hTdiff' :
      GroupPolynomial.coeff p T ≠ GroupPolynomial.coeff q T :=
    (Finset.mem_filter.mp hTmem).2
  let fp : Finset (Fin n) → G := fun U =>
    GroupPolynomial.coeff
      (assStarBasisPolynomial center leaves
        (GroupPolynomial.coeff p U) U) T
  let fq : Finset (Fin n) → G := fun U =>
    GroupPolynomial.coeff
      (assStarBasisPolynomial center leaves
        (GroupPolynomial.coeff q U) U) T
  have htail : ∀ U ∈
      (Finset.univ : Finset (Finset (Fin n))).erase T, fp U = fq U := by
    intro U hU
    have hne : T ≠ U := (Finset.mem_erase.mp hU).1.symm
    by_cases hUD : U ∈ D
    · have hnotlt : ¬paperGradedLexLt T U := by
        intro hlex
        exact hTmax U hUD hlex
      have hzeroP : fp U = 0 := by
        dsimp [fp]
        exact assStarBasisPolynomial_coeff_zero_of_not_eq_or_lt
          center leaves hcenter horder U T
            (GroupPolynomial.coeff p U) hne hnotlt
      have hzeroQ : fq U = 0 := by
        dsimp [fq]
        exact assStarBasisPolynomial_coeff_zero_of_not_eq_or_lt
          center leaves hcenter horder U T
            (GroupPolynomial.coeff q U) hne hnotlt
      rw [hzeroP, hzeroQ]
    · have hcoef :
          GroupPolynomial.coeff p U = GroupPolynomial.coeff q U := by
        by_contra hne'
        exact hUD
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      dsimp [fp, fq]
      rw [hcoef]
  have htailSum :
      (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).erase T, fp U) =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).erase T, fq U := by
    apply Finset.sum_congr rfl
    intro U hU
    exact htail U hU
  have hdecompP :
      (∑ U : Finset (Fin n),
        GroupPolynomial.coeff
          (assStarBasisPolynomial center leaves
            (GroupPolynomial.coeff p U) U) T) =
        fp T + ∑ U ∈
          (Finset.univ : Finset (Finset (Fin n))).erase T, fp U := by
    dsimp [fp]
    rw [← Finset.sum_erase_add
      (Finset.univ : Finset (Finset (Fin n))) _
        (Finset.mem_univ T), add_comm]
  have hdecompQ :
      (∑ U : Finset (Fin n),
        GroupPolynomial.coeff
          (assStarBasisPolynomial center leaves
            (GroupPolynomial.coeff q U) U) T) =
        fq T + ∑ U ∈
          (Finset.univ : Finset (Finset (Fin n))).erase T, fq U := by
    dsimp [fq]
    rw [← Finset.sum_erase_add
      (Finset.univ : Finset (Finset (Fin n))) _
        (Finset.mem_univ T), add_comm]
  have hrawAtT := hrawCoeff T
  rw [assStarBasisRealization_coeff_eq_sum_coeff
      center leaves p T,
    assStarBasisRealization_coeff_eq_sum_coeff
      center leaves q T,
    hdecompP, hdecompQ, htailSum] at hrawAtT
  have hfp : fp T = fq T := add_right_cancel hrawAtT
  have htopP : fp T = GroupPolynomial.coeff p T := by
    dsimp [fp]
    exact assStarBasisPolynomial_coeff_self
      center leaves hcenter (GroupPolynomial.coeff p T) T
  have htopQ : fq T = GroupPolynomial.coeff q T := by
    dsimp [fq]
    exact assStarBasisPolynomial_coeff_self
      center leaves hcenter (GroupPolynomial.coeff q T) T
  exact hTdiff' (by rw [← htopP, hfp, htopQ])

/-- The part of a polynomial consisting of its terms whose support avoids `E`. -/
noncomputable def assStarBasisRestrict
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G) (E : Finset (Fin n)) :
    GroupPolynomial (Fin n) G :=
  ⟨p.terms.filter (fun u => Disjoint u.2 E)⟩

/-- The point obtained from `x` by setting every coordinate in `E` to the negation of the
center coordinate `x center`. -/
def assStarRestrictionPoint
    {n : ℕ} (center : Fin n) (E : Finset (Fin n))
    (x : BooleanCube n) : BooleanCube n :=
  fun k => if k ∈ E then !x center else x k

/-- The point obtained from `x` by setting every coordinate in `E` to `π (x center)`. -/
def assStarPermutationRestrictionPoint
    {n : ℕ} (center : Fin n) (E : Finset (Fin n))
    (π : Bool ≃ Bool) (x : BooleanCube n) : BooleanCube n :=
  fun k => if k ∈ E then π (x center) else x k

/-- Relabelling of coordinates by `σ`: coordinate `k` of the result is `x (σ k)`. -/
def assCoordinateRelabelPoint
    {n : ℕ} (σ : Fin n ≃ Fin n) (x : BooleanCube n) : BooleanCube n :=
  booleanCubeCoordinateSubstitution σ (fun _ => Equiv.refl Bool) x

lemma assCoordinateRelabelPoint_inverse
    {n : ℕ} (σ : Fin n ≃ Fin n) (x : BooleanCube n) :
    assCoordinateRelabelPoint σ
        (assCoordinateRelabelPoint σ.symm x) = x := by
  funext k
  simp [assCoordinateRelabelPoint, booleanCubeCoordinateSubstitution]

lemma assCoordinateRelabelPoint_starPermutationRestrictionPoint
    {n : ℕ} (σ : Fin n ≃ Fin n) (center : Fin n)
    (E : Finset (Fin n)) (π : Bool ≃ Bool) (x : BooleanCube n) :
    assCoordinateRelabelPoint σ
        (assStarPermutationRestrictionPoint (σ center) (E.image σ) π x) =
      assStarPermutationRestrictionPoint center E π
        (assCoordinateRelabelPoint σ x) := by
  funext k
  have hmem : σ k ∈ E.image σ ↔ k ∈ E := by
    constructor
    · intro hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, hσ⟩
      exact (σ.injective hσ).symm ▸ hj
    · intro hk
      exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  simp only [assCoordinateRelabelPoint, booleanCubeCoordinateSubstitution,
    assStarPermutationRestrictionPoint]
  by_cases hk : k ∈ E
  · rw [ite_eq_left (hmem.mpr hk), ite_eq_left hk]
    rfl
  · rw [ite_eq_right (fun h => hk (hmem.mp h)), ite_eq_right hk]

lemma assCoordinateRelabelPoint_symm_starPermutationRestrictionPoint
    {n : ℕ} (σ : Fin n ≃ Fin n) (center : Fin n)
    (E : Finset (Fin n)) (π : Bool ≃ Bool) (x : BooleanCube n) :
    assCoordinateRelabelPoint σ.symm
        (assStarPermutationRestrictionPoint center E π x) =
      assStarPermutationRestrictionPoint (σ center) (E.image σ) π
        (assCoordinateRelabelPoint σ.symm x) := by
  apply_fun assCoordinateRelabelPoint σ using
    Function.LeftInverse.injective
      (assCoordinateRelabelPoint_inverse σ.symm)
  rw [assCoordinateRelabelPoint_inverse]
  rw [assCoordinateRelabelPoint_starPermutationRestrictionPoint]
  rw [assCoordinateRelabelPoint_inverse]

/-- The coordinatewise Boolean permutation relating the two kinds of star hyperplanes:
`b ↦ π (¬ b)` at a leaf and the identity elsewhere.  Applied coordinatewise
(`assStarNormalizePoint`), it maps the complement hyperplanes `x_k = ¬ x_center` onto the
hyperplanes `x_k = π (x_center)`. -/
def assStarNormalizationPermutation
    {n : ℕ} (leaves : Finset (Fin n)) (π : Bool ≃ Bool)
    (k : Fin n) : Bool ≃ Bool :=
  if k ∈ leaves then assComplementPermutation.trans π else Equiv.refl Bool

/-- Apply `assStarNormalizationPermutation leaves π` at every coordinate. -/
def assStarNormalizePoint
    {n : ℕ} (leaves : Finset (Fin n)) (π : Bool ≃ Bool)
    (x : BooleanCube n) : BooleanCube n :=
  booleanCubeCoordinateSubstitution id
    (assStarNormalizationPermutation leaves π) x

/-- The inverse of `assStarNormalizePoint`. -/
def assStarDenormalizePoint
    {n : ℕ} (leaves : Finset (Fin n)) (π : Bool ≃ Bool)
    (x : BooleanCube n) : BooleanCube n :=
  booleanCubeCoordinateSubstitution id
    (fun k => (assStarNormalizationPermutation leaves π k).symm) x

lemma assStarDenormalizePoint_normalizePoint
    {n : ℕ} (leaves : Finset (Fin n)) (π : Bool ≃ Bool)
    (x : BooleanCube n) :
    assStarDenormalizePoint leaves π (assStarNormalizePoint leaves π x) = x := by
  funext k
  simp [assStarDenormalizePoint, assStarNormalizePoint,
    booleanCubeCoordinateSubstitution]

lemma assStarNormalizePoint_denormalizePoint
    {n : ℕ} (leaves : Finset (Fin n)) (π : Bool ≃ Bool)
    (x : BooleanCube n) :
    assStarNormalizePoint leaves π (assStarDenormalizePoint leaves π x) = x := by
  funext k
  simp [assStarDenormalizePoint, assStarNormalizePoint,
    booleanCubeCoordinateSubstitution]

lemma assStarNormalizePoint_injective
    {n : ℕ} (leaves : Finset (Fin n)) (π : Bool ≃ Bool) :
    Function.Injective (assStarNormalizePoint leaves π) :=
  Function.LeftInverse.injective
    (assStarDenormalizePoint_normalizePoint leaves π)

lemma assStarNormalizePoint_restrictionPoint
    {n : ℕ} (center : Fin n) (leaves E : Finset (Fin n))
    (hcenter : center ∉ leaves) (hE : E ⊆ leaves)
    (π : Bool ≃ Bool) (x : BooleanCube n) :
    assStarNormalizePoint leaves π (assStarRestrictionPoint center E x) =
      assStarPermutationRestrictionPoint center E π
        (assStarNormalizePoint leaves π x) := by
  funext k
  by_cases hkE : k ∈ E
  · have hkLeaves : k ∈ leaves := hE hkE
    simp [assStarNormalizePoint, assStarNormalizationPermutation,
      booleanCubeCoordinateSubstitution, assStarRestrictionPoint,
      assStarPermutationRestrictionPoint, hkE, hkLeaves, hcenter,
      assComplementPermutation]
  · simp [assStarNormalizePoint, assStarNormalizationPermutation,
      booleanCubeCoordinateSubstitution, assStarRestrictionPoint,
      assStarPermutationRestrictionPoint, hkE]

lemma assStarDenormalizePoint_permutationRestrictionPoint
    {n : ℕ} (center : Fin n) (leaves E : Finset (Fin n))
    (hcenter : center ∉ leaves) (hE : E ⊆ leaves)
    (π : Bool ≃ Bool) (x : BooleanCube n) :
    assStarDenormalizePoint leaves π
        (assStarPermutationRestrictionPoint center E π x) =
      assStarRestrictionPoint center E
        (assStarDenormalizePoint leaves π x) := by
  apply_fun assStarNormalizePoint leaves π using
    assStarNormalizePoint_injective leaves π
  rw [assStarNormalizePoint_denormalizePoint]
  rw [assStarNormalizePoint_restrictionPoint center leaves E hcenter hE]
  rw [assStarNormalizePoint_denormalizePoint]

/-- The point obtained from `x` by overwriting coordinate `b` with `¬ x a`. -/
def assMatchingComplementRestrictionPoint
    {N : ℕ} (a b : Fin N) (x : BooleanCube N) : BooleanCube N :=
  fun k => if k = b then !x a else x k

/-- The point obtained from `x` by overwriting coordinate `b` with `π (x a)`. -/
def assMatchingPermutationRestrictionPoint
    {N : ℕ} (a b : Fin N) (π : Bool ≃ Bool)
    (x : BooleanCube N) : BooleanCube N :=
  fun k => if k = b then π (x a) else x k

/-- Overwriting one ambient coordinate is the ASS restriction applied to the
point obtained by deleting that coordinate. -/
lemma assMatchingPermutationRestrictionPoint_eq_assRestriction_removeNth
    {r : ℕ} (hr : 0 < r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (π : Bool ≃ Bool) (x : BooleanCube (r + 1)) :
    assMatchingPermutationRestrictionPoint i j π x =
      assRestriction hr i j hij π (fun k => x (j.succAbove k)) := by
  funext k
  by_cases hkj : k = j
  · subst k
    rw [assRestriction_apply_deleted hr hij π]
    simp [assMatchingPermutationRestrictionPoint,
      assDeleteIndex_succAbove_inv hr hij]
  · obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hkj
    rw [← hk', assRestriction_apply_succAbove hr hij π]
    simp [assMatchingPermutationRestrictionPoint, Fin.succAbove_ne]

/-- An arbitrary predicate pulled back through a full-cube ASS overwrite has
exactly two preimages for every point in the canonical restriction domain. -/
lemma assMatchingPermutationRestrictionPoint_filter_card_eq_two
    {r : ℕ} (hr : 0 < r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (π : Bool ≃ Bool) (pred : BooleanCube (r + 1) → Prop)
    [DecidablePred pred] :
    (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
      pred (assMatchingPermutationRestrictionPoint i j π x))).card =
      2 * (Finset.univ.filter (fun y : BooleanCube r =>
        pred (assRestriction hr i j hij π y))).card := by
  classical
  have hcard := Finset.card_insertNthEquiv_filter_piFinset
    (S := fun _ : Fin (r + 1) => (Finset.univ : Finset Bool))
    (p := j)
    (fun y : BooleanCube r => pred (assRestriction hr i j hij π y))
  have hremove :
      j.removeNth
          (fun _ : Fin (r + 1) => (Finset.univ : Finset Bool)) =
        (fun _ : Fin r => (Finset.univ : Finset Bool)) := rfl
  have hpi :
      Fintype.piFinset
          (fun _ : Fin r => (Finset.univ : Finset Bool)) =
        (Finset.univ : Finset (BooleanCube r)) := by
    ext y
    simp
  rw [hremove, Fintype.piFinset_univ, hpi] at hcard
  unfold Fin.removeNth at hcard
  simpa [assMatchingPermutationRestrictionPoint_eq_assRestriction_removeNth
    hr i j hij π] using hcard

/-- The endpoints of a family of `t` edges `(a i, b i)`, indexed by `Fin t ⊕ Fin t`
(left endpoints on the left summand, right endpoints on the right). -/
def assMatchingEndpoint
    {N t : ℕ} (a b : Fin t → Fin N) : Fin t ⊕ Fin t → Fin N
  | Sum.inl i => a i
  | Sum.inr i => b i

lemma assMatchingEndpoint_injective
    {N t : ℕ} (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j})) :
    Function.Injective (assMatchingEndpoint a b) := by
  intro u v huv
  cases u with
  | inl i =>
      cases v with
      | inl j =>
          congr
          by_contra hij
          have hi : a i ∈ ({a i, b i} : Finset (Fin N)) := by simp
          have hj : a i ∈ ({a j, b j} : Finset (Fin N)) := by
            have haij : a i = a j := by
              simpa [assMatchingEndpoint] using huv
            simp [haij]
          exact (Finset.disjoint_left.mp (hdisjoint i j hij)) hi hj
      | inr j =>
          exfalso
          by_cases hij : i = j
          · subst j
            exact hedge i huv
          · have hi : a i ∈ ({a i, b i} : Finset (Fin N)) := by simp
            have hj : a i ∈ ({a j, b j} : Finset (Fin N)) := by
              have haibj : a i = b j := by
                simpa [assMatchingEndpoint] using huv
              simp [haibj]
            exact (Finset.disjoint_left.mp (hdisjoint i j hij)) hi hj
  | inr i =>
      cases v with
      | inl j =>
          exfalso
          by_cases hij : i = j
          · subst j
            exact hedge i huv.symm
          · have hi : b i ∈ ({a i, b i} : Finset (Fin N)) := by simp
            have hj : b i ∈ ({a j, b j} : Finset (Fin N)) := by
              have hbiaj : b i = a j := by
                simpa [assMatchingEndpoint] using huv
              simp [hbiaj]
            exact (Finset.disjoint_left.mp (hdisjoint i j hij)) hi hj
      | inr j =>
          congr
          by_contra hij
          have hi : b i ∈ ({a i, b i} : Finset (Fin N)) := by simp
          have hj : b i ∈ ({a j, b j} : Finset (Fin N)) := by
            have hbibj : b i = b j := by
              simpa [assMatchingEndpoint] using huv
            simp [hbibj]
          exact (Finset.disjoint_left.mp (hdisjoint i j hij)) hi hj

/-- The endpoints of the canonical matching with edges `(i, t + i)`, `i < t`, in `Fin N`,
indexed as in `assMatchingEndpoint`. -/
def assCanonicalMatchingEndpoint
    {N t : ℕ} (hN : 2 * t ≤ N) : Fin t ⊕ Fin t → Fin N
  | Sum.inl i => ⟨i, by omega⟩
  | Sum.inr i => ⟨t + i, by omega⟩

lemma assCanonicalMatchingEndpoint_injective
    {N t : ℕ} (hN : 2 * t ≤ N) :
    Function.Injective (assCanonicalMatchingEndpoint hN) := by
  intro u v huv
  cases u with
  | inl i =>
      cases v with
      | inl j =>
          congr
          apply Fin.ext
          simpa [assCanonicalMatchingEndpoint] using congrArg Fin.val huv
      | inr j =>
          exfalso
          have hval := congrArg Fin.val huv
          simp [assCanonicalMatchingEndpoint] at hval
          omega
  | inr i =>
      cases v with
      | inl j =>
          exfalso
          have hval := congrArg Fin.val huv
          simp [assCanonicalMatchingEndpoint] at hval
          omega
      | inr j =>
          congr
          have hval := congrArg Fin.val huv
          simp [assCanonicalMatchingEndpoint] at hval
          omega

lemma assCoordinateRelabelPoint_matchingPermutationRestrictionPoint
    {N : ℕ} (σ : Fin N ≃ Fin N) (a b : Fin N)
    (π : Bool ≃ Bool) (x : BooleanCube N) :
    assCoordinateRelabelPoint σ
        (assMatchingPermutationRestrictionPoint (σ a) (σ b) π x) =
      assMatchingPermutationRestrictionPoint a b π
        (assCoordinateRelabelPoint σ x) := by
  funext k
  by_cases hkb : k = b
  · subst k
    simp [assCoordinateRelabelPoint, booleanCubeCoordinateSubstitution,
      assMatchingPermutationRestrictionPoint]
  · have hσkb : σ k ≠ σ b := fun h => hkb (σ.injective h)
    simp [assCoordinateRelabelPoint, booleanCubeCoordinateSubstitution,
      assMatchingPermutationRestrictionPoint, hkb, hσkb]

lemma assCoordinateRelabelPoint_symm_matchingPermutationRestrictionPoint
    {N : ℕ} (σ : Fin N ≃ Fin N) (a b : Fin N)
    (π : Bool ≃ Bool) (x : BooleanCube N) :
    assCoordinateRelabelPoint σ.symm
        (assMatchingPermutationRestrictionPoint a b π x) =
      assMatchingPermutationRestrictionPoint (σ a) (σ b) π
        (assCoordinateRelabelPoint σ.symm x) := by
  apply_fun assCoordinateRelabelPoint σ using
    Function.LeftInverse.injective
      (assCoordinateRelabelPoint_inverse σ.symm)
  rw [assCoordinateRelabelPoint_inverse]
  rw [assCoordinateRelabelPoint_matchingPermutationRestrictionPoint]
  rw [assCoordinateRelabelPoint_inverse]

lemma assMatchingComplementRestrictionPoint_eq_affine
    {N : ℕ} (a b : Fin N) (x : BooleanCube N) :
    assMatchingComplementRestrictionPoint a b x =
      affinePairSubstituteCoordinate (fun z k => z k)
        (claim65_edgeCollapse a b) b x := by
  funext k
  by_cases hkb : k = b
  · subst k
    simp [assMatchingComplementRestrictionPoint,
      affinePairSubstituteCoordinate, claim65_edgeCollapse]
  · simp [assMatchingComplementRestrictionPoint,
      affinePairSubstituteCoordinate, claim65_edgeCollapse, hkb]

lemma assStarNormalizePoint_matchingRestrictionPoint
    {N : ℕ} (rightEndpoints : Finset (Fin N))
    (a b : Fin N) (ha : a ∉ rightEndpoints) (hb : b ∈ rightEndpoints)
    (π : Bool ≃ Bool) (x : BooleanCube N) :
    assStarNormalizePoint rightEndpoints π
        (assMatchingComplementRestrictionPoint a b x) =
      assMatchingPermutationRestrictionPoint a b π
        (assStarNormalizePoint rightEndpoints π x) := by
  funext k
  by_cases hkb : k = b
  · subst k
    simp [assStarNormalizePoint, assStarNormalizationPermutation,
      booleanCubeCoordinateSubstitution, assMatchingComplementRestrictionPoint,
      assMatchingPermutationRestrictionPoint, ha, hb,
      assComplementPermutation]
  · simp [assStarNormalizePoint, assStarNormalizationPermutation,
      booleanCubeCoordinateSubstitution, assMatchingComplementRestrictionPoint,
      assMatchingPermutationRestrictionPoint, hkb]

lemma assStarDenormalizePoint_matchingPermutationRestrictionPoint
    {N : ℕ} (rightEndpoints : Finset (Fin N))
    (a b : Fin N) (ha : a ∉ rightEndpoints) (hb : b ∈ rightEndpoints)
    (π : Bool ≃ Bool) (x : BooleanCube N) :
    assStarDenormalizePoint rightEndpoints π
        (assMatchingPermutationRestrictionPoint a b π x) =
      assMatchingComplementRestrictionPoint a b
        (assStarDenormalizePoint rightEndpoints π x) := by
  apply_fun assStarNormalizePoint rightEndpoints π using
    assStarNormalizePoint_injective rightEndpoints π
  rw [assStarNormalizePoint_denormalizePoint]
  rw [assStarNormalizePoint_matchingRestrictionPoint
    rightEndpoints a b ha hb]
  rw [assStarNormalizePoint_denormalizePoint]

/-- The set of right endpoints `b i` of a family of edges. -/
def assMatchingRightEndpoints
    {N t : ℕ} (b : Fin t → Fin N) : Finset (Fin N) :=
  Finset.univ.image b

lemma assMatchingRightEndpoint_mem
    {N t : ℕ} (b : Fin t → Fin N) (i : Fin t) :
    b i ∈ assMatchingRightEndpoints b := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma assMatchingLeftEndpoint_not_mem
    {N t : ℕ} (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (i : Fin t) :
    a i ∉ assMatchingRightEndpoints b := by
  intro hai
  rcases Finset.mem_image.mp hai with ⟨j, _hj, hbj⟩
  by_cases hji : j = i
  · subst j
    exact hedge i hbj.symm
  · have hmemj : b j ∈ ({a j, b j} : Finset (Fin N)) := by simp
    have hmemi : b j ∈ ({a i, b i} : Finset (Fin N)) := by
      rw [hbj]
      simp
    exact (Finset.disjoint_left.mp (hdisjoint j i hji)) hmemj hmemi

lemma claim65_edge_eval_eq_matchingRestrictionPoint
    {N : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin N) (hedge : a ≠ b)
    (p : GroupPolynomial (Fin N) G) (x : BooleanCube N) :
    GroupPolynomial.eval (claim65_edgeSubstitute a b p)
        (fun z k => z k) x =
      GroupPolynomial.eval p (fun z k => z k)
        (assMatchingComplementRestrictionPoint a b x) := by
  rw [claim65_edgeSubstitute, eval_affinePairSubstitutePolynomial]
  · rw [assMatchingComplementRestrictionPoint_eq_affine]
    rfl
  · exact hedge.symm
  · simp [claim65_edgeCollapse, hedge]

lemma claim65_twoEdge_eval_eq_matchingRestrictionPoint
    {N t : ℕ} {G : Type*} [AddCommGroup G]
    (a b : Fin t → Fin N) (hedge : ∀ i, a i ≠ b i)
    (i j : Fin t) (p : GroupPolynomial (Fin N) G) (x : BooleanCube N) :
    GroupPolynomial.eval
        (claim65_twoEdgeSubstitute (a i) (b i) (a j) (b j) p)
        (fun z k => z k) x =
      GroupPolynomial.eval p (fun z k => z k)
        (assMatchingComplementRestrictionPoint (a i) (b i)
          (assMatchingComplementRestrictionPoint (a j) (b j) x)) := by
  rw [claim65_twoEdge_eval_eq_nested a b i j hedge p x]
  rw [assMatchingComplementRestrictionPoint_eq_affine]
  rw [assMatchingComplementRestrictionPoint_eq_affine]

lemma assStarRestrictionPoint_apply_center
    {n : ℕ} (center : Fin n) (E : Finset (Fin n))
    (hcenterE : center ∉ E) (x : BooleanCube n) :
    assStarRestrictionPoint center E x center = x center := by
  simp [assStarRestrictionPoint, hcenterE]

lemma assStarRestrictionPoint_apply_of_not_mem
    {n : ℕ} (center : Fin n) (E : Finset (Fin n))
    (x : BooleanCube n) (k : Fin n) (hk : k ∉ E) :
    assStarRestrictionPoint center E x k = x k := by
  simp [assStarRestrictionPoint, hk]

lemma assStarFactorValue_restrictionPoint_eq_zero
    {n : ℕ} (center : Fin n) (leaves E : Finset (Fin n))
    (hcenterE : center ∉ E) (x : BooleanCube n)
    (a : Fin n) (haE : a ∈ E) (haLeaves : a ∈ leaves) :
    assStarFactorValue center leaves a
        (assStarRestrictionPoint center E x) = 0 := by
  unfold assStarFactorValue
  rw [ite_eq_left haLeaves, assStarRestrictionPoint_apply_center
    center E hcenterE x]
  simp only [assStarRestrictionPoint, ite_eq_left haE]
  cases h : x center <;>
    simp [assBooleanIndicatorInt]

lemma assStarFactorValue_restrictionPoint_eq_of_not_mem
    {n : ℕ} (center : Fin n) (leaves E : Finset (Fin n))
    (hcenterE : center ∉ E) (x : BooleanCube n)
    (a : Fin n) (haE : a ∉ E) :
    assStarFactorValue center leaves a
        (assStarRestrictionPoint center E x) =
      assStarFactorValue center leaves a x := by
  unfold assStarFactorValue
  rw [assStarRestrictionPoint_apply_of_not_mem center E x a haE]
  by_cases haLeaves : a ∈ leaves
  · rw [ite_eq_left haLeaves, ite_eq_left haLeaves,
      assStarRestrictionPoint_apply_center center E hcenterE x]
  · rw [ite_eq_right haLeaves, ite_eq_right haLeaves]

lemma assStarBasisValue_eq_zero_of_not_disjoint
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c : G) (S E : Finset (Fin n)) (x : BooleanCube n)
    (hzero : ∀ a ∈ E, assStarFactorValue center leaves a x = 0)
    (hnot : ¬Disjoint S E) :
    assStarBasisValue center leaves c S x = 0 := by
  rcases Finset.not_disjoint_iff.mp hnot with ⟨a, haS, haE⟩
  unfold assStarBasisValue
  have hfold : ∀ as : List (Fin n), a ∈ as →
      as.foldr (fun b z => assStarFactorValue center leaves b x • z) c = 0 := by
    intro as
    induction as with
    | nil =>
        intro hmem
        simp at hmem
    | cons b as ih =>
        intro hmem
        simp only [List.mem_cons] at hmem
        simp only [List.foldr]
        rcases hmem with hba | htail
        · subst b
          simp [hzero a haE]
        · rw [ih htail]
          simp
  exact hfold S.toList (by simpa using haS)

lemma assStarBasisValue_restrictionPoint_eq_of_disjoint
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c : G) (S E : Finset (Fin n))
    (hcenterE : center ∉ E) (hdis : Disjoint S E)
    (x : BooleanCube n) :
    assStarBasisValue center leaves c S
        (assStarRestrictionPoint center E x) =
      assStarBasisValue center leaves c S x := by
  unfold assStarBasisValue
  have hfold : ∀ as : List (Fin n), (∀ a ∈ as, a ∉ E) →
      as.foldr
          (fun a z => assStarFactorValue center leaves a
            (assStarRestrictionPoint center E x) • z) c =
        as.foldr (fun a z => assStarFactorValue center leaves a x • z) c := by
    intro as
    induction as with
    | nil =>
        simp
    | cons a as ih =>
        intro havoid
        simp only [List.foldr]
        rw [assStarFactorValue_restrictionPoint_eq_of_not_mem
          center leaves E hcenterE x a (havoid a (by simp)),
          ih (by
            intro b hb
            exact havoid b (by simp [hb]))]
  apply hfold S.toList
  intro a ha
  exact fun haE =>
    (Finset.disjoint_left.mp hdis) (by simpa using ha) haE

lemma eval_assStarBasisRealization_restrict_of_zero
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (p : GroupPolynomial (Fin n) G) (E : Finset (Fin n))
    (x : BooleanCube n)
    (hzero : ∀ a ∈ E, assStarFactorValue center leaves a x = 0) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves
          (assStarBasisRestrict p E))
        (fun b k => b k) x =
      GroupPolynomial.eval
        (assStarBasisRealization center leaves p)
        (fun b k => b k) x := by
  have hfilter : ∀ (terms : List (G × Finset (Fin n))),
      (List.map (fun u =>
        assStarBasisValue center leaves u.1 u.2 x)
        (terms.filter (fun u => Disjoint u.2 E))).sum =
      (List.map (fun u =>
        assStarBasisValue center leaves u.1 u.2 x) terms).sum := by
    intro terms
    induction terms with
    | nil =>
        simp
    | cons u us ih =>
        rcases u with ⟨c, S⟩
        by_cases hdis : Disjoint S E
        · simp [hdis, ih]
        · have hz := assStarBasisValue_eq_zero_of_not_disjoint
            center leaves c S E x hzero hdis
          simp [hdis, hz, ih]
  cases p with
  | mk terms =>
      rw [eval_assStarBasisRealization,
        eval_assStarBasisRealization]
      simpa [assStarBasisRestrict] using hfilter terms

lemma eval_assStarBasisRealization_restrict_restrictionPoint
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (p : GroupPolynomial (Fin n) G) (E : Finset (Fin n))
    (hcenterE : center ∉ E) (x : BooleanCube n) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves
          (assStarBasisRestrict p E))
        (fun b k => b k) (assStarRestrictionPoint center E x) =
      GroupPolynomial.eval
        (assStarBasisRealization center leaves
          (assStarBasisRestrict p E))
        (fun b k => b k) x := by
  have hfilter : ∀ (terms : List (G × Finset (Fin n))),
      (List.map (fun u =>
        assStarBasisValue center leaves u.1 u.2
          (assStarRestrictionPoint center E x))
        (terms.filter (fun u => Disjoint u.2 E))).sum =
      (List.map (fun u =>
        assStarBasisValue center leaves u.1 u.2 x)
        (terms.filter (fun u => Disjoint u.2 E))).sum := by
    intro terms
    induction terms with
    | nil =>
        simp
    | cons u us ih =>
        rcases u with ⟨c, S⟩
        by_cases hdis : Disjoint S E
        · have hvalue :=
            assStarBasisValue_restrictionPoint_eq_of_disjoint
              center leaves c S E hcenterE hdis x
          simp [hdis, hvalue, ih]
        · simp [hdis, ih]
  cases p with
  | mk terms =>
      rw [eval_assStarBasisRealization,
        eval_assStarBasisRealization]
      simpa [assStarBasisRestrict] using hfilter terms

lemma assStarBasisRestrict_coeff_of_disjoint
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (p : GroupPolynomial (Fin n) G)
    (E S : Finset (Fin n)) (hdis : Disjoint S E) :
    GroupPolynomial.coeff (assStarBasisRestrict p E) S =
      GroupPolynomial.coeff p S := by
  classical
  have hfilter : ∀ (terms : List (G × Finset (Fin n))),
      GroupPolynomial.coeff
          ({terms := terms.filter (fun u => Disjoint u.2 E)} :
            GroupPolynomial (Fin n) G) S =
        GroupPolynomial.coeff
          ({terms := terms} : GroupPolynomial (Fin n) G) S := by
    intro terms
    induction terms with
    | nil =>
        simp [GroupPolynomial.coeff]
    | cons u us ih =>
        rcases u with ⟨c, T⟩
        by_cases hT : T = S
        · subst T
          by_cases hTE : Disjoint S E
          · simpa [GroupPolynomial.coeff, hTE] using ih
          · exact (hTE hdis).elim
        · by_cases hTE : Disjoint T E
          · simpa [GroupPolynomial.coeff, hT, hTE] using ih
          · simpa [GroupPolynomial.coeff, hT, hTE] using ih
  cases p with
  | mk terms =>
      simpa [assStarBasisRestrict] using hfilter terms

theorem assStarBasisCoeff_eq_of_twoRestrictionCompatibility
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (horder : ∀ a ∈ leaves, center < a)
    (a b : Fin n) (haLeaves : a ∈ leaves) (hbLeaves : b ∈ leaves)
    (q₁ q₂ : GroupPolynomial (Fin n) G)
    (hcompat : ∀ x : BooleanCube n,
      GroupPolynomial.eval
          (assStarBasisRealization center leaves q₁)
          (fun z k => z k)
          (assStarRestrictionPoint center {a, b} x) =
        GroupPolynomial.eval
          (assStarBasisRealization center leaves q₂)
          (fun z k => z k)
          (assStarRestrictionPoint center {a, b} x)) :
    ∀ S, a ∉ S → b ∉ S →
      GroupPolynomial.coeff q₁ S = GroupPolynomial.coeff q₂ S := by
  let E : Finset (Fin n) := {a, b}
  have hcenterE : center ∉ E := by
    simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hcenter (h ▸ haLeaves),
      fun h => hcenter (h ▸ hbLeaves)⟩
  have hzero : ∀ x : BooleanCube n, ∀ k ∈ E,
      assStarFactorValue center leaves k
        (assStarRestrictionPoint center E x) = 0 := by
    intro x k hk
    have hkLeaves : k ∈ leaves := by
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact haLeaves
      · exact hbLeaves
    exact assStarFactorValue_restrictionPoint_eq_zero
      center leaves E hcenterE x k hk hkLeaves
  have hEq : ∀ x : BooleanCube n,
      GroupPolynomial.eval
          (assStarBasisRealization center leaves
            (assStarBasisRestrict q₁ E))
          (fun z k => z k) x =
        GroupPolynomial.eval
          (assStarBasisRealization center leaves
            (assStarBasisRestrict q₂ E))
          (fun z k => z k) x := by
    intro x
    calc
      GroupPolynomial.eval
          (assStarBasisRealization center leaves
            (assStarBasisRestrict q₁ E))
          (fun z k => z k) x =
          GroupPolynomial.eval
            (assStarBasisRealization center leaves
              (assStarBasisRestrict q₁ E))
            (fun z k => z k)
            (assStarRestrictionPoint center E x) := by
              symm
              exact eval_assStarBasisRealization_restrict_restrictionPoint
                center leaves q₁ E hcenterE x
      _ = GroupPolynomial.eval
            (assStarBasisRealization center leaves q₁)
            (fun z k => z k)
            (assStarRestrictionPoint center E x) :=
              eval_assStarBasisRealization_restrict_of_zero
                center leaves q₁ E
                  (assStarRestrictionPoint center E x) (hzero x)
      _ = GroupPolynomial.eval
            (assStarBasisRealization center leaves q₂)
            (fun z k => z k)
            (assStarRestrictionPoint center E x) := by
              simpa [E] using hcompat x
      _ = GroupPolynomial.eval
            (assStarBasisRealization center leaves
              (assStarBasisRestrict q₂ E))
            (fun z k => z k)
            (assStarRestrictionPoint center E x) := by
              symm
              exact eval_assStarBasisRealization_restrict_of_zero
                center leaves q₂ E
                  (assStarRestrictionPoint center E x) (hzero x)
      _ = GroupPolynomial.eval
            (assStarBasisRealization center leaves
              (assStarBasisRestrict q₂ E))
            (fun z k => z k) x :=
              eval_assStarBasisRealization_restrict_restrictionPoint
                center leaves q₂ E hcenterE x
  have hcoeff := assStarBasisCoeff_eq_of_eval_eq
    center leaves hcenter horder
      (assStarBasisRestrict q₁ E) (assStarBasisRestrict q₂ E) hEq
  intro S haS hbS
  have hdis : Disjoint S E := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkE
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hkE
    rcases hkE with rfl | rfl
    · exact haS hkS
    · exact hbS hkS
  calc
    GroupPolynomial.coeff q₁ S =
        GroupPolynomial.coeff (assStarBasisRestrict q₁ E) S := by
          symm
          exact assStarBasisRestrict_coeff_of_disjoint q₁ E S hdis
    _ = GroupPolynomial.coeff (assStarBasisRestrict q₂ E) S :=
      hcoeff S
    _ = GroupPolynomial.coeff q₂ S :=
      assStarBasisRestrict_coeff_of_disjoint q₂ E S hdis

theorem assStar_globalPolynomial_of_pairwiseRestriction
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (horder : ∀ a ∈ leaves, center < a)
    (hdt : d + 2 ≤ leaves.card)
    (Q : {a // a ∈ leaves} → GroupPolynomial (Fin n) G)
    (hQ : ∀ i, (Q i).HasDegreeAtMost d)
    (hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube n,
        GroupPolynomial.eval
            (assStarBasisRealization center leaves (Q i))
            (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x) =
          GroupPolynomial.eval
            (assStarBasisRealization center leaves (Q j))
            (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x)) :
    ∃ globalPoly : GroupPolynomial (Fin n) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i,
        ∀ x : BooleanCube n,
          GroupPolynomial.eval globalPoly (fun z k => z k)
              (assStarRestrictionPoint center {i.1} x) =
            GroupPolynomial.eval
              (assStarBasisRealization center leaves (Q i))
              (fun z k => z k)
              (assStarRestrictionPoint center {i.1} x) := by
  classical
  have havoid :
      ∀ S : Finset (Fin n), S.card ≤ d →
        ∃ i : {a // a ∈ leaves}, i.1 ∉ S := by
    intro S hS
    by_contra hnone
    push Not at hnone
    have hsub : leaves ⊆ S := by
      intro a ha
      exact hnone ⟨a, ha⟩
    have hcard := Finset.card_le_card hsub
    omega
  let commonCoeff : Finset (Fin n) → G := fun S =>
    if h : ∃ i : {a // a ∈ leaves}, i.1 ∉ S then
      GroupPolynomial.coeff (Q (Classical.choose h)) S
    else 0
  have hcommon :
      ∀ (i : {a // a ∈ leaves}) (S : Finset (Fin n)),
        S.card ≤ d → i.1 ∉ S →
        commonCoeff S = GroupPolynomial.coeff (Q i) S := by
    intro i S hS hiS
    dsimp [commonCoeff]
    split
    · rename_i hex
      have hk := Classical.choose_spec hex
      by_cases hki : Classical.choose hex = i
      · subst i
        rfl
      · exact assStarBasisCoeff_eq_of_twoRestrictionCompatibility
          center leaves hcenter horder
          (Classical.choose hex).1 i.1
          (Classical.choose hex).2 i.2
          (Q (Classical.choose hex)) (Q i)
          (hcompat (Classical.choose hex) i hki)
          S hk hiS
    · rename_i hex
      exact (hex (havoid S hS)).elim
  let A := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card ≤ d)
  let q : GroupPolynomial (Fin n) G :=
    ⟨A.toList.map (fun S => (commonCoeff S, S))⟩
  have hqcoeff :
      ∀ S : Finset (Fin n),
        GroupPolynomial.coeff q S =
          if S.card ≤ d then commonCoeff S else 0 := by
    dsimp [q, A]
    intro S
    simp [GroupPolynomial.coeff]
  have hqdegree : q.HasDegreeAtMost d := by
    intro u hu
    change u ∈ A.toList.map (fun S => (commonCoeff S, S)) at hu
    rcases List.mem_map.mp hu with ⟨S, hS, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2
  let globalPoly := assStarBasisRealization center leaves q
  have hglobalDegree : globalPoly.HasDegreeAtMost d :=
    assStarBasisRealization_hasDegreeAtMost center leaves q hqdegree
  have hqmatch :
      ∀ (i : {a // a ∈ leaves}) (x : BooleanCube n),
        GroupPolynomial.eval
            (assStarBasisRealization center leaves q)
            (fun z k => z k)
            (assStarRestrictionPoint center {i.1} x) =
          GroupPolynomial.eval
            (assStarBasisRealization center leaves (Q i))
            (fun z k => z k)
            (assStarRestrictionPoint center {i.1} x) := by
    intro i x
    let y := assStarRestrictionPoint center {i.1} x
    rw [eval_assStarBasisRealization_eq_sum_coeff
      center leaves q y,
      eval_assStarBasisRealization_eq_sum_coeff
        center leaves (Q i) y]
    apply Finset.sum_congr rfl
    intro S hsum
    by_cases hiS : i.1 ∈ S
    · have hcenterSingleton : center ∉ ({i.1} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]
        intro hEq
        exact hcenter (hEq ▸ i.2)
      have hfactor :
          assStarFactorValue center leaves i.1 y = 0 := by
        exact assStarFactorValue_restrictionPoint_eq_zero
          center leaves {i.1} hcenterSingleton x i.1
            (by simp) i.2
      have hnot : ¬Disjoint S ({i.1} : Finset (Fin n)) := by
        exact Finset.not_disjoint_iff.mpr ⟨i.1, hiS, by simp⟩
      have hzeroQ := assStarBasisValue_eq_zero_of_not_disjoint
        center leaves (GroupPolynomial.coeff q S) S {i.1} y
          (by
            intro a ha
            have hai : a = i.1 := by simpa using ha
            simpa [hai] using hfactor) hnot
      have hzeroQi := assStarBasisValue_eq_zero_of_not_disjoint
        center leaves (GroupPolynomial.coeff (Q i) S) S {i.1} y
          (by
            intro a ha
            have hai : a = i.1 := by simpa using ha
            simpa [hai] using hfactor) hnot
      rw [hzeroQ, hzeroQi]
    · by_cases hS : S.card ≤ d
      · have hc := hcommon i S hS hiS
        rw [hqcoeff S, ite_eq_left hS, hc]
      · have hzero := coeff_eq_zero_of_hasDegreeAtMost_generic
          (Q i) (hQ i) S (Nat.lt_of_not_ge hS)
        rw [hqcoeff S, ite_eq_right hS, hzero]
  exact ⟨globalPoly, hglobalDegree, hqmatch⟩

lemma assStarBasisValue_eq_prod
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (c : G) (S : Finset (Fin n)) (x : BooleanCube n) :
    assStarBasisValue center leaves c S x =
      (∏ a ∈ S, assStarFactorValue center leaves a x) • c := by
  unfold assStarBasisValue
  have hfold : ∀ as : List (Fin n),
      as.foldr
          (fun a z => assStarFactorValue center leaves a x • z) c =
        (as.map (fun a => assStarFactorValue center leaves a x)).prod • c := by
    intro as
    induction as with
    | nil =>
        simp
    | cons a as ih =>
        simp only [List.foldr, List.map_cons, List.prod_cons, ih]
        rw [mul_zsmul]
  simpa using hfold S.toList

lemma assStar_prod_union_singleton
    {n : ℕ} (f : Fin n → ℤ) (T : Finset (Fin n)) (k : Fin n)
    (hk : f k = 0 ∨ f k = 1) :
    (∏ a ∈ T ∪ {k}, f a) = f k * (∏ a ∈ T, f a) := by
  by_cases hmem : k ∈ T
  · rw [Finset.union_singleton, Finset.insert_eq_of_mem hmem]
    rcases hk with hk | hk
    · have hz : (∏ a ∈ T, f a) = 0 :=
        Finset.prod_eq_zero hmem hk
      rw [hz]
      simp
    · simp [hk]
  · rw [Finset.prod_union (Finset.disjoint_singleton_right.mpr hmem)]
    simp [mul_comm]

/-- The coordinate `x_k`, with coefficient `c`, written as coefficients on star-basis
supports.  For a leaf `k`, `c • x_k = c • (x_center + x_k - 1) - c • x_center + c`, which
puts `c`, `-c`, `c` on the supports `{k}`, `{center}`, `∅`; for any other `k` it is the
single coefficient `c` on `{k}`. -/
noncomputable def assStarStandardFactor
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (k : Fin n) (c : G) : GroupPolynomial (Fin n) G :=
  if k ∈ leaves then
    ⟨[(c, {k}), (-c, {center}), (c, ∅)]⟩
  else
    ⟨[(c, {k})]⟩

/-- Multiplication by `x_k` on star-basis coefficient families: each term `(c', U)` is
replaced by the terms `(c'', U ∪ V)` for the terms `(c'', V)` of
`assStarStandardFactor center leaves k c'`. -/
noncomputable def assStarStandardFactorMultiply
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (k : Fin n) (p : GroupPolynomial (Fin n) G) :
    GroupPolynomial (Fin n) G :=
  ⟨p.terms.flatMap (fun t =>
    (assStarStandardFactor center leaves k t.1).terms.map
      (fun u => (u.1, t.2 ∪ u.2)))⟩

lemma assStarStandardFactorMultiply_monomial_eval
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (k : Fin n) (c : G) (T : Finset (Fin n))
    (x : BooleanCube n) (hkT : k ∈ leaves → k ∉ T) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves
          (assStarStandardFactorMultiply center leaves k ⟨[(c, T)]⟩))
        (fun z a => z a) x =
      assBooleanIndicatorInt (x k) •
        assStarBasisValue center leaves c T x := by
  classical
  rw [eval_assStarBasisRealization]
  unfold assStarStandardFactorMultiply
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.map_nil, List.sum_append, List.sum_nil]
  by_cases hkleaf : k ∈ leaves
  · rw [show assStarStandardFactor center leaves k c =
      ⟨[(c, {k}), (-c, {center}), (c, ∅)]⟩ by
        simp [assStarStandardFactor, hkleaf]]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [assStarBasisValue_eq_prod, assStarBasisValue_eq_prod,
      assStarBasisValue_eq_prod, assStarBasisValue_eq_prod]
    have hkprod :
        (∏ a ∈ T ∪ {k}, assStarFactorValue center leaves a x) =
          assStarFactorValue center leaves k x *
            (∏ a ∈ T, assStarFactorValue center leaves a x) := by
      rw [Finset.prod_union
        (Finset.disjoint_singleton_right.mpr (hkT hkleaf))]
      simp [mul_comm]
    have hcenterBool :
        assStarFactorValue center leaves center x = 0 ∨
          assStarFactorValue center leaves center x = 1 := by
      simp [assStarFactorValue, hcenter, assBooleanIndicatorInt]
    have hcenterProd :
        (∏ a ∈ T ∪ {center}, assStarFactorValue center leaves a x) =
          assStarFactorValue center leaves center x *
            (∏ a ∈ T, assStarFactorValue center leaves a x) :=
      assStar_prod_union_singleton
        (assStarFactorValue center leaves · x) T center hcenterBool
    simp only [Finset.union_empty]
    rw [hkprod, hcenterProd]
    unfold assStarFactorValue
    rw [ite_eq_left hkleaf, ite_eq_right hcenter]
    simp only [smul_neg]
    cases hk : x k <;> cases hc : x center <;>
      simp [assBooleanIndicatorInt, sub_eq_add_neg]
  · rw [show assStarStandardFactor center leaves k c =
      ⟨[(c, {k})]⟩ by
        simp [assStarStandardFactor, hkleaf]]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [assStarBasisValue_eq_prod, assStarBasisValue_eq_prod]
    have hkBool :
        assStarFactorValue center leaves k x = 0 ∨
          assStarFactorValue center leaves k x = 1 := by
      simp [assStarFactorValue, hkleaf, assBooleanIndicatorInt]
    rw [assStar_prod_union_singleton
      (assStarFactorValue center leaves · x) T k hkBool]
    simp only [assStarFactorValue, hkleaf, ite_false]
    cases h : x k <;> simp [assBooleanIndicatorInt]

lemma assStarStandardFactorMultiply_eval
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (k : Fin n) (p : GroupPolynomial (Fin n) G)
    (x : BooleanCube n)
    (hk : ∀ u ∈ p.terms, k ∈ leaves → k ∉ u.2) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves
          (assStarStandardFactorMultiply center leaves k p))
        (fun z a => z a) x =
      assBooleanIndicatorInt (x k) •
        GroupPolynomial.eval
          (assStarBasisRealization center leaves p)
          (fun z a => z a) x := by
  cases p with
  | mk terms =>
      induction terms with
      | nil =>
          simp [assStarStandardFactorMultiply,
            assStarBasisRealization, GroupPolynomial.eval]
      | cons u us ih =>
          have hhead := assStarStandardFactorMultiply_monomial_eval
            center leaves hcenter k u.1 u.2 x (hk u (by simp))
          have htail : ∀ v ∈ us, k ∈ leaves → k ∉ v.2 := by
            intro v hv
            exact hk v (by simp [hv])
          have ih' := ih htail
          calc
            GroupPolynomial.eval
                (assStarBasisRealization center leaves
                  (assStarStandardFactorMultiply center leaves k
                    ({terms := u :: us} :
                      GroupPolynomial (Fin n) G)))
                (fun z a => z a) x =
                GroupPolynomial.eval
                    (assStarBasisRealization center leaves
                      (assStarStandardFactorMultiply center leaves k
                        (⟨[u]⟩ : GroupPolynomial (Fin n) G)))
                    (fun z a => z a) x +
                  GroupPolynomial.eval
                    (assStarBasisRealization center leaves
                      (assStarStandardFactorMultiply center leaves k
                        ({terms := us} : GroupPolynomial (Fin n) G)))
                    (fun z a => z a) x := by
                      simp [assStarStandardFactorMultiply,
                        assStarBasisRealization, GroupPolynomial.eval,
                        List.flatMap_cons, List.map_append, List.sum_append]
            _ = assBooleanIndicatorInt (x k) •
                  assStarBasisValue center leaves u.1 u.2 x +
                assBooleanIndicatorInt (x k) •
                  GroupPolynomial.eval
                    (assStarBasisRealization center leaves
                      ({terms := us} : GroupPolynomial (Fin n) G))
                    (fun z a => z a) x := by
                      rw [hhead, ih']
            _ = assBooleanIndicatorInt (x k) •
                GroupPolynomial.eval
                  (assStarBasisRealization center leaves
                    ({terms := u :: us} : GroupPolynomial (Fin n) G))
                  (fun z a => z a) x := by
                    rw [eval_assStarBasisRealization center leaves
                      ({terms := u :: us} :
                        GroupPolynomial (Fin n) G) x,
                      eval_assStarBasisRealization center leaves
                        ({terms := us} :
                          GroupPolynomial (Fin n) G) x]
                    simp [smul_add]

lemma assStarStandardFactorMultiply_support
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (k : Fin n) (p : GroupPolynomial (Fin n) G)
    (T : Finset (Fin n))
    (hp : ∀ u ∈ p.terms, u.2 ⊆ T ∪ {center})
    (u : G × Finset (Fin n))
    (hu : u ∈ (assStarStandardFactorMultiply center leaves k p).terms) :
    u.2 ⊆ insert k T ∪ {center} := by
  classical
  simp only [assStarStandardFactorMultiply] at hu
  rcases List.mem_flatMap.mp hu with ⟨v, hv, hu⟩
  rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
  have hvsub := hp v hv
  have hwsub : w.2 ⊆ ({k, center} : Finset (Fin n)) := by
    by_cases hkleaf : k ∈ leaves
    · have hwcases :
          w = (v.1, {k}) ∨ w = (-v.1, {center}) ∨
            w = (v.1, ∅) := by
        simpa [assStarStandardFactor, hkleaf] using hw
      rcases hwcases with rfl | rfl | rfl <;> simp
    · have hwcase : w = (v.1, {k}) := by
        simpa [assStarStandardFactor, hkleaf] using hw
      subst w
      simp
  intro z hz
  rcases Finset.mem_union.mp hz with hzv | hzw
  · have hz' := hvsub hzv
    rcases Finset.mem_union.mp hz' with hzT | hzc
    · exact Finset.mem_union_left _
        (Finset.mem_insert.mpr (Or.inr hzT))
    · exact Finset.mem_union_right _ hzc
  · have hz' := hwsub hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with hzk | hzc
    · exact Finset.mem_union_left _
        (Finset.mem_insert.mpr (Or.inl hzk))
    · exact Finset.mem_union_right _
        (Finset.mem_singleton.mpr hzc)

lemma assStarStandardFactorMultiply_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (k : Fin n) (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d) :
    (assStarStandardFactorMultiply center leaves k p).HasDegreeAtMost
      (d + 1) := by
  intro u hu
  simp only [assStarStandardFactorMultiply] at hu
  rcases List.mem_flatMap.mp hu with ⟨v, hv, hu⟩
  rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
  have hvDegree := hp v hv
  have hwcard : w.2.card ≤ 1 := by
    by_cases hkleaf : k ∈ leaves
    · have hwcases :
          w = (v.1, {k}) ∨ w = (-v.1, {center}) ∨
            w = (v.1, ∅) := by
        simpa [assStarStandardFactor, hkleaf] using hw
      rcases hwcases with rfl | rfl | rfl <;> simp
    · have hwcase : w = (v.1, {k}) := by
        simpa [assStarStandardFactor, hkleaf] using hw
      subst w
      simp
  exact (Finset.card_union_le v.2 w.2).trans (by omega)

/-- The star-basis coefficient family of the monomial `c * x^S`, built by applying
`assStarStandardFactorMultiply` for each `k ∈ S` to the constant `c`. -/
noncomputable def assStarStandardBasisMonomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (S : Finset (Fin n)) (c : G) : GroupPolynomial (Fin n) G :=
  S.toList.foldr
    (fun k p => assStarStandardFactorMultiply center leaves k p)
    ⟨[(c, ∅)]⟩

lemma assStarStandardBasisFold_support
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n)) (c : G) :
    ∀ (as : List (Fin n)) (u : G × Finset (Fin n)),
      u ∈
        (as.foldr
          (fun k p => assStarStandardFactorMultiply center leaves k p)
          ⟨[(c, ∅)]⟩).terms →
      u.2 ⊆ as.toFinset ∪ {center} := by
  intro as
  induction as with
  | nil =>
      intro u hu
      have hu' : u = (c, ∅) := by simpa using hu
      subst u
      simp
  | cons k as ih =>
      intro u hu
      simpa only [List.toFinset_cons] using
        assStarStandardFactorMultiply_support
        center leaves k
        (as.foldr
          (fun a p => assStarStandardFactorMultiply center leaves a p)
          ⟨[(c, ∅)]⟩)
        as.toFinset (fun v hv => ih v hv) u (by simpa using hu)

lemma assStarStandardBasisMonomial_eval
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (S : Finset (Fin n)) (c : G) (x : BooleanCube n) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves
          (assStarStandardBasisMonomial center leaves S c))
        (fun z k => z k) x =
      GroupPolynomial.monomialEval (fun z k => z k) c S x := by
  unfold assStarStandardBasisMonomial
  have hfold : ∀ (as : List (Fin n)), as.Nodup →
      GroupPolynomial.eval
          (assStarBasisRealization center leaves
            (as.foldr
              (fun k p =>
                assStarStandardFactorMultiply center leaves k p)
              ⟨[(c, ∅)]⟩))
          (fun z k => z k) x =
        GroupPolynomial.monomialEval
          (fun z k => z k) c as.toFinset x := by
    intro as
    induction as with
    | nil =>
        intro hnodup
        rw [eval_assStarBasisRealization]
        simp [assStarBasisValue, GroupPolynomial.monomialEval]
    | cons k as ih =>
        intro hnodup
        have hka : k ∉ as := List.nodup_cons.mp hnodup |>.1
        have htailNodup : as.Nodup := List.nodup_cons.mp hnodup |>.2
        let p : GroupPolynomial (Fin n) G :=
          as.foldr
            (fun a q =>
              assStarStandardFactorMultiply center leaves a q)
            ⟨[(c, ∅)]⟩
        have hkSupport : ∀ u ∈ p.terms, k ∈ leaves → k ∉ u.2 := by
          intro u hu hkleaf hku
          have hsub := assStarStandardBasisFold_support
            center leaves c as u hu hku
          rcases Finset.mem_union.mp hsub with hkas | hkc
          · exact hka (by simpa using hkas)
          · have hkc' : k = center := Finset.mem_singleton.mp hkc
            exact hcenter (hkc' ▸ hkleaf)
        simp only [List.foldr, List.toFinset_cons]
        rw [assStarStandardFactorMultiply_eval
          center leaves hcenter k p x hkSupport, ih htailNodup,
          monomialEval_insert]
        cases hkx : x k <;>
          simp [assBooleanIndicatorInt]
  simpa using hfold S.toList (Finset.nodup_toList S)

lemma assStarStandardBasisMonomial_hasDegreeAtMost
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (S : Finset (Fin n)) (c : G) :
    (assStarStandardBasisMonomial center leaves S c).HasDegreeAtMost
      S.card := by
  unfold assStarStandardBasisMonomial
  have hfold : ∀ as : List (Fin n),
      (as.foldr
        (fun k p => assStarStandardFactorMultiply center leaves k p)
        ⟨[(c, ∅)]⟩).HasDegreeAtMost as.length := by
    intro as
    induction as with
    | nil =>
        intro u hu
        have hu' : u = (c, ∅) := by simpa using hu
        subst u
        simp
    | cons k as ih =>
        simpa [Nat.succ_eq_add_one] using
          assStarStandardFactorMultiply_hasDegreeAtMost
            center leaves k _ ih
  simpa using hfold S.toList

/-- The star-basis coefficient family of a polynomial given in the standard monomial
basis, expanding each monomial with `assStarStandardBasisMonomial`.  When
`center ∉ leaves` its realization evaluates to the original polynomial
(`assStarStandardBasisExpansion_eval`). -/
noncomputable def assStarStandardBasisExpansion
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (p : GroupPolynomial (Fin n) G) : GroupPolynomial (Fin n) G :=
  ⟨p.terms.flatMap (fun u =>
    (assStarStandardBasisMonomial center leaves u.2 u.1).terms)⟩

lemma assStarStandardBasisExpansion_eval
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (p : GroupPolynomial (Fin n) G) (x : BooleanCube n) :
    GroupPolynomial.eval
        (assStarBasisRealization center leaves
          (assStarStandardBasisExpansion center leaves p))
        (fun z k => z k) x =
      GroupPolynomial.eval p (fun z k => z k) x := by
  cases p with
  | mk terms =>
      induction terms with
      | nil =>
          simp [assStarStandardBasisExpansion,
            assStarBasisRealization, GroupPolynomial.eval]
      | cons u us ih =>
          have hhead := assStarStandardBasisMonomial_eval
            center leaves hcenter u.2 u.1 x
          have htail := ih
          rw [eval_assStarBasisRealization] at hhead htail ⊢
          simp only [assStarStandardBasisExpansion,
            List.flatMap_cons, List.map_append, List.sum_append] at htail ⊢
          rw [hhead, htail]
          simp [GroupPolynomial.eval]

lemma assStarStandardBasisExpansion_hasDegreeAtMost
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (p : GroupPolynomial (Fin n) G) (hp : p.HasDegreeAtMost d) :
    (assStarStandardBasisExpansion center leaves p).HasDegreeAtMost d := by
  intro u hu
  change u ∈ p.terms.flatMap (fun v =>
    (assStarStandardBasisMonomial center leaves v.2 v.1).terms) at hu
  rcases List.mem_flatMap.mp hu with ⟨v, hv, huv⟩
  exact (assStarStandardBasisMonomial_hasDegreeAtMost
    center leaves v.2 v.1 u huv).trans (hp v hv)

/-! ### TR26-152 Claim 6.9 / ASS23 Claim 3.8, star case -/

theorem assStar_globalPolynomial_of_pairwiseSubstitution
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (horder : ∀ a ∈ leaves, center < a)
    (hdt : d + 2 ≤ leaves.card)
    (R : {a // a ∈ leaves} → GroupPolynomial (Fin n) G)
    (hR : ∀ i, (R i).HasDegreeAtMost d)
    (hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube n,
        GroupPolynomial.eval (R i) (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x) =
          GroupPolynomial.eval (R j) (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x)) :
    ∃ globalPoly : GroupPolynomial (Fin n) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i,
        ∀ x : BooleanCube n,
          GroupPolynomial.eval globalPoly (fun z k => z k)
              (assStarRestrictionPoint center {i.1} x) =
            GroupPolynomial.eval (R i) (fun z k => z k)
              (assStarRestrictionPoint center {i.1} x) := by
  let Q : {a // a ∈ leaves} → GroupPolynomial (Fin n) G := fun i =>
    assStarStandardBasisExpansion center leaves (R i)
  have hQ : ∀ i, (Q i).HasDegreeAtMost d := by
    intro i
    exact assStarStandardBasisExpansion_hasDegreeAtMost
      center leaves (R i) (hR i)
  have hcompatQ : ∀ i j, i ≠ j →
      ∀ x : BooleanCube n,
        GroupPolynomial.eval
            (assStarBasisRealization center leaves (Q i))
            (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x) =
          GroupPolynomial.eval
            (assStarBasisRealization center leaves (Q j))
            (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x) := by
    intro i j hij x
    rw [assStarStandardBasisExpansion_eval
      center leaves hcenter (R i),
      assStarStandardBasisExpansion_eval
        center leaves hcenter (R j)]
    exact hcompat i j hij x
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    assStar_globalPolynomial_of_pairwiseRestriction
      center leaves hcenter horder hdt Q hQ hcompatQ
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i x
  calc
    GroupPolynomial.eval globalPoly (fun z k => z k)
        (assStarRestrictionPoint center {i.1} x) =
        GroupPolynomial.eval
          (assStarBasisRealization center leaves (Q i))
          (fun z k => z k)
          (assStarRestrictionPoint center {i.1} x) :=
      hglobal i x
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarRestrictionPoint center {i.1} x) :=
      assStarStandardBasisExpansion_eval
        center leaves hcenter (R i)
          (assStarRestrictionPoint center {i.1} x)

/-- The star case of ASS Claim 3.8 for one fixed Boolean permutation.  A
coordinatewise alphabet change sends the fixed-permutation hyperplanes to the
complement hyperplanes used by the equation-(41) basis theorem. -/
theorem assStar_globalPolynomial_of_pairwisePermutation
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (horder : ∀ a ∈ leaves, center < a)
    (hdt : d + 2 ≤ leaves.card)
    (π : Bool ≃ Bool)
    (R : {a // a ∈ leaves} → GroupPolynomial (Fin n) G)
    (hR : ∀ i, (R i).HasDegreeAtMost d)
    (hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube n,
        GroupPolynomial.eval (R i) (fun z k => z k)
            (assStarPermutationRestrictionPoint center {i.1, j.1} π x) =
          GroupPolynomial.eval (R j) (fun z k => z k)
            (assStarPermutationRestrictionPoint center {i.1, j.1} π x)) :
    ∃ globalPoly : GroupPolynomial (Fin n) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i,
        ∀ x : BooleanCube n,
          GroupPolynomial.eval globalPoly (fun z k => z k)
              (assStarPermutationRestrictionPoint center {i.1} π x) =
            GroupPolynomial.eval (R i) (fun z k => z k)
              (assStarPermutationRestrictionPoint center {i.1} π x) := by
  classical
  have hnormalized : ∀ i,
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarNormalizePoint leaves π x)) := by
    intro i
    apply isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := id) (π := assStarNormalizationPermutation leaves π)
    exact ⟨R i, hR i, fun _ => rfl⟩
  let Q : {a // a ∈ leaves} → GroupPolynomial (Fin n) G := fun i =>
    Classical.choose (hnormalized i)
  have hQ : ∀ i, (Q i).HasDegreeAtMost d := by
    intro i
    exact (Classical.choose_spec (hnormalized i)).1
  have hQeval : ∀ i x,
      GroupPolynomial.eval (Q i) (fun z k => z k) x =
        GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarNormalizePoint leaves π x) := by
    intro i x
    exact (Classical.choose_spec (hnormalized i)).2 x
  have hcompatQ : ∀ i j, i ≠ j →
      ∀ x : BooleanCube n,
        GroupPolynomial.eval (Q i) (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x) =
          GroupPolynomial.eval (Q j) (fun z k => z k)
            (assStarRestrictionPoint center {i.1, j.1} x) := by
    intro i j hij x
    rw [hQeval i, hQeval j]
    have hpair : ({i.1, j.1} : Finset (Fin n)) ⊆ leaves := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact i.2
      · exact j.2
    rw [assStarNormalizePoint_restrictionPoint
      center leaves {i.1, j.1} hcenter hpair]
    exact hcompat i j hij (assStarNormalizePoint leaves π x)
  obtain ⟨normalizedGlobal, hnormalizedDegree, hnormalizedGlobal⟩ :=
    assStar_globalPolynomial_of_pairwiseSubstitution
      center leaves hcenter horder hdt Q hQ hcompatQ
  have hdenormalized :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assStarDenormalizePoint leaves π x)) := by
    apply isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := id)
      (π := fun k => (assStarNormalizationPermutation leaves π k).symm)
    exact ⟨normalizedGlobal, hnormalizedDegree, fun _ => rfl⟩
  rcases hdenormalized with ⟨globalPoly, hglobalDegree, hglobalEval⟩
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i x
  have hsingle : ({i.1} : Finset (Fin n)) ⊆ leaves := by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    subst k
    exact i.2
  calc
    GroupPolynomial.eval globalPoly (fun z k => z k)
        (assStarPermutationRestrictionPoint center {i.1} π x) =
        GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assStarDenormalizePoint leaves π
            (assStarPermutationRestrictionPoint center {i.1} π x)) :=
      hglobalEval _
    _ = GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assStarRestrictionPoint center {i.1}
            (assStarDenormalizePoint leaves π x)) := by
      rw [assStarDenormalizePoint_permutationRestrictionPoint
        center leaves {i.1} hcenter hsingle]
    _ = GroupPolynomial.eval (Q i) (fun z k => z k)
          (assStarRestrictionPoint center {i.1}
            (assStarDenormalizePoint leaves π x)) :=
      hnormalizedGlobal i (assStarDenormalizePoint leaves π x)
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarNormalizePoint leaves π
            (assStarRestrictionPoint center {i.1}
              (assStarDenormalizePoint leaves π x))) :=
      hQeval i _
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarPermutationRestrictionPoint center {i.1} π x) := by
      rw [assStarNormalizePoint_restrictionPoint
        center leaves {i.1} hcenter hsingle]
      rw [assStarNormalizePoint_denormalizePoint]

/-- The matching case of ASS Claim 3.8 for one fixed Boolean permutation.
The right endpoints are changed coordinatewise so that every selected
restriction becomes a complement restriction, after which the normalized
matching theorem applies. -/
theorem assMatching_globalPolynomial_of_pairwisePermutation
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (hdt : d + 2 ≤ t)
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (horder : ∀ i, a i < b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (π : Bool ≃ Bool)
    (R : Fin t → GroupPolynomial (Fin N) G)
    (hR : ∀ i, (R i).HasDegreeAtMost d)
    (hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube N,
        GroupPolynomial.eval (R i) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint (a i) (b i) π
              (assMatchingPermutationRestrictionPoint (a j) (b j) π x)) =
          GroupPolynomial.eval (R j) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint (a j) (b j) π
              (assMatchingPermutationRestrictionPoint (a i) (b i) π x))) :
    ∃ globalPoly : GroupPolynomial (Fin N) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i,
        ∀ x : BooleanCube N,
          GroupPolynomial.eval globalPoly (fun z k => z k)
              (assMatchingPermutationRestrictionPoint (a i) (b i) π x) =
            GroupPolynomial.eval (R i) (fun z k => z k)
              (assMatchingPermutationRestrictionPoint (a i) (b i) π x) := by
  classical
  let rightEndpoints := assMatchingRightEndpoints b
  have ha : ∀ i, a i ∉ rightEndpoints := by
    intro i
    exact assMatchingLeftEndpoint_not_mem a b hedge hdisjoint i
  have hb : ∀ i, b i ∈ rightEndpoints := by
    intro i
    exact assMatchingRightEndpoint_mem b i
  have hnormalized : ∀ i,
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarNormalizePoint rightEndpoints π x)) := by
    intro i
    apply isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := id) (π := assStarNormalizationPermutation rightEndpoints π)
    exact ⟨R i, hR i, fun _ => rfl⟩
  let Q : Fin t → GroupPolynomial (Fin N) G := fun i =>
    Classical.choose (hnormalized i)
  have hQ : ∀ i, (Q i).HasDegreeAtMost d := by
    intro i
    exact (Classical.choose_spec (hnormalized i)).1
  have hQeval : ∀ i x,
      GroupPolynomial.eval (Q i) (fun z k => z k) x =
        GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarNormalizePoint rightEndpoints π x) := by
    intro i x
    exact (Classical.choose_spec (hnormalized i)).2 x
  have hcompatQ : ∀ i j, i ≠ j →
      ∀ x : BooleanCube N,
        GroupPolynomial.eval
            (claim65_twoEdgeSubstitute (a i) (b i) (a j) (b j) (Q i))
            (fun z k => z k) x =
          GroupPolynomial.eval
            (claim65_twoEdgeSubstitute (a j) (b j) (a i) (b i) (Q j))
            (fun z k => z k) x := by
    intro i j hij x
    rw [claim65_twoEdge_eval_eq_matchingRestrictionPoint a b hedge,
      claim65_twoEdge_eval_eq_matchingRestrictionPoint a b hedge]
    rw [hQeval i, hQeval j]
    rw [assStarNormalizePoint_matchingRestrictionPoint
      rightEndpoints (a i) (b i) (ha i) (hb i)]
    rw [assStarNormalizePoint_matchingRestrictionPoint
      rightEndpoints (a j) (b j) (ha j) (hb j)]
    rw [assStarNormalizePoint_matchingRestrictionPoint
      rightEndpoints (a j) (b j) (ha j) (hb j)]
    rw [assStarNormalizePoint_matchingRestrictionPoint
      rightEndpoints (a i) (b i) (ha i) (hb i)]
    exact hcompat i j hij (assStarNormalizePoint rightEndpoints π x)
  obtain ⟨normalizedGlobal, hnormalizedDegree, hnormalizedGlobal⟩ :=
    claim65_matching_globalPolynomial_of_pairwiseSubstitution
      hdt a b hedge horder hdisjoint Q hQ hcompatQ
  have hdenormalized :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assStarDenormalizePoint rightEndpoints π x)) := by
    apply isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := id)
      (π := fun k =>
        (assStarNormalizationPermutation rightEndpoints π k).symm)
    exact ⟨normalizedGlobal, hnormalizedDegree, fun _ => rfl⟩
  rcases hdenormalized with ⟨globalPoly, hglobalDegree, hglobalEval⟩
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i x
  calc
    GroupPolynomial.eval globalPoly (fun z k => z k)
        (assMatchingPermutationRestrictionPoint (a i) (b i) π x) =
        GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assStarDenormalizePoint rightEndpoints π
            (assMatchingPermutationRestrictionPoint (a i) (b i) π x)) :=
      hglobalEval _
    _ = GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assMatchingComplementRestrictionPoint (a i) (b i)
            (assStarDenormalizePoint rightEndpoints π x)) := by
      rw [assStarDenormalizePoint_matchingPermutationRestrictionPoint
        rightEndpoints (a i) (b i) (ha i) (hb i)]
    _ = GroupPolynomial.eval
          (claim65_edgeSubstitute (a i) (b i) normalizedGlobal)
          (fun z k => z k) (assStarDenormalizePoint rightEndpoints π x) := by
      symm
      exact claim65_edge_eval_eq_matchingRestrictionPoint
        (a i) (b i) (hedge i) normalizedGlobal _
    _ = GroupPolynomial.eval
          (claim65_edgeSubstitute (a i) (b i) (Q i))
          (fun z k => z k) (assStarDenormalizePoint rightEndpoints π x) :=
      hnormalizedGlobal i (assStarDenormalizePoint rightEndpoints π x)
    _ = GroupPolynomial.eval (Q i) (fun z k => z k)
          (assMatchingComplementRestrictionPoint (a i) (b i)
            (assStarDenormalizePoint rightEndpoints π x)) :=
      claim65_edge_eval_eq_matchingRestrictionPoint
        (a i) (b i) (hedge i) (Q i) _
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarNormalizePoint rightEndpoints π
            (assMatchingComplementRestrictionPoint (a i) (b i)
              (assStarDenormalizePoint rightEndpoints π x))) :=
      hQeval i _
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint (a i) (b i) π x) := by
      rw [assStarNormalizePoint_matchingRestrictionPoint
        rightEndpoints (a i) (b i) (ha i) (hb i)]
      rw [assStarNormalizePoint_denormalizePoint]

/-- Coordinate-order-free star form of ASS Claim 3.8.  Swapping the center to
the first coordinate makes every image leaf larger, so the triangular
equation-(41) theorem applies without imposing an order on the original
star. -/
theorem assStar_globalPolynomial_of_pairwisePermutation_unordered
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (center : Fin n) (leaves : Finset (Fin n))
    (hcenter : center ∉ leaves)
    (hdt : d + 2 ≤ leaves.card)
    (π : Bool ≃ Bool)
    (R : {a // a ∈ leaves} → GroupPolynomial (Fin n) G)
    (hR : ∀ i, (R i).HasDegreeAtMost d)
    (hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube n,
        GroupPolynomial.eval (R i) (fun z k => z k)
            (assStarPermutationRestrictionPoint center {i.1, j.1} π x) =
          GroupPolynomial.eval (R j) (fun z k => z k)
            (assStarPermutationRestrictionPoint center {i.1, j.1} π x)) :
    ∃ globalPoly : GroupPolynomial (Fin n) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i,
        ∀ x : BooleanCube n,
          GroupPolynomial.eval globalPoly (fun z k => z k)
              (assStarPermutationRestrictionPoint center {i.1} π x) =
            GroupPolynomial.eval (R i) (fun z k => z k)
              (assStarPermutationRestrictionPoint center {i.1} π x) := by
  classical
  let first : Fin n := ⟨0, Nat.zero_lt_of_lt center.isLt⟩
  let σ : Fin n ≃ Fin n := Equiv.swap center first
  have hσcenter : σ center = first := by
    simp [σ]
  let mappedLeaves : Finset (Fin n) := leaves.image σ
  have hfirst : first ∉ mappedLeaves := by
    intro h
    rcases Finset.mem_image.mp h with ⟨a, ha, hσa⟩
    have hac : a = center := by
      apply σ.injective
      exact hσa.trans hσcenter.symm
    exact hcenter (hac ▸ ha)
  have horder : ∀ a ∈ mappedLeaves, first < a := by
    intro a ha
    have hane : a ≠ first := by
      intro h
      exact hfirst (h ▸ ha)
    have haval : a.val ≠ 0 := by
      intro h
      apply hane
      apply Fin.ext
      simpa [first] using h
    exact Nat.pos_of_ne_zero haval
  have hmappedCard : mappedLeaves.card = leaves.card := by
    exact Finset.card_image_of_injective leaves σ.injective
  have hdtMapped : d + 2 ≤ mappedLeaves.card := by
    rw [hmappedCard]
    exact hdt
  let e : {a // a ∈ leaves} ≃ {a // a ∈ mappedLeaves} :=
    { toFun := fun i =>
        ⟨σ i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun := fun j =>
        ⟨σ.symm j.1, by
          rcases Finset.mem_image.mp j.2 with ⟨i, hi, hσi⟩
          rw [← hσi]
          simpa using hi⟩
      left_inv := by
        intro i
        apply Subtype.ext
        simp
      right_inv := by
        intro j
        apply Subtype.ext
        simp }
  have hnormalized : ∀ j,
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval (R (e.symm j)) (fun z k => z k)
          (assCoordinateRelabelPoint σ x)) := by
    intro j
    have hpoly := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := σ) (π := fun _ => Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube n) (k : Fin n) => z k) d
          (fun x : BooleanCube n =>
            GroupPolynomial.eval (R (e.symm j)) (fun z k => z k) x)
        from ⟨R (e.symm j), hR (e.symm j), fun _ => rfl⟩)
    simpa [assCoordinateRelabelPoint,
      booleanCubeCoordinateSubstitution] using hpoly
  let Q : {a // a ∈ mappedLeaves} → GroupPolynomial (Fin n) G := fun j =>
    Classical.choose (hnormalized j)
  have hQ : ∀ j, (Q j).HasDegreeAtMost d := by
    intro j
    exact (Classical.choose_spec (hnormalized j)).1
  have hQeval : ∀ j x,
      GroupPolynomial.eval (Q j) (fun z k => z k) x =
        GroupPolynomial.eval (R (e.symm j)) (fun z k => z k)
          (assCoordinateRelabelPoint σ x) := by
    intro j x
    exact (Classical.choose_spec (hnormalized j)).2 x
  have hcompatQ : ∀ i j, i ≠ j →
      ∀ x : BooleanCube n,
        GroupPolynomial.eval (Q i) (fun z k => z k)
            (assStarPermutationRestrictionPoint first {i.1, j.1} π x) =
          GroupPolynomial.eval (Q j) (fun z k => z k)
            (assStarPermutationRestrictionPoint first {i.1, j.1} π x) := by
    intro i j hij x
    rw [hQeval i, hQeval j]
    let i' := e.symm i
    let j' := e.symm j
    have hi : σ i'.1 = i.1 := congrArg Subtype.val (e.apply_symm_apply i)
    have hj : σ j'.1 = j.1 := congrArg Subtype.val (e.apply_symm_apply j)
    have hpair : ({i'.1, j'.1} : Finset (Fin n)).image σ = {i.1, j.1} := by
      ext k
      simp [hi, hj]
    have hpoint :
        assCoordinateRelabelPoint σ
            (assStarPermutationRestrictionPoint first {i.1, j.1} π x) =
          assStarPermutationRestrictionPoint center {i'.1, j'.1} π
            (assCoordinateRelabelPoint σ x) := by
      rw [← hσcenter, ← hpair]
      exact assCoordinateRelabelPoint_starPermutationRestrictionPoint
        σ center {i'.1, j'.1} π x
    rw [hpoint]
    have hij' : i' ≠ j' := by
      intro h
      apply hij
      apply e.symm.injective
      simpa [i', j'] using h
    exact hcompat i' j' hij' (assCoordinateRelabelPoint σ x)
  obtain ⟨normalizedGlobal, hnormalizedDegree, hnormalizedGlobal⟩ :=
    assStar_globalPolynomial_of_pairwisePermutation
      first mappedLeaves hfirst horder hdtMapped π Q hQ hcompatQ
  have hdenormalized :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assCoordinateRelabelPoint σ.symm x)) := by
    have hpoly := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := σ.symm) (π := fun _ => Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube n) (k : Fin n) => z k) d
          (fun x : BooleanCube n =>
            GroupPolynomial.eval normalizedGlobal (fun z k => z k) x)
        from ⟨normalizedGlobal, hnormalizedDegree, fun _ => rfl⟩)
    simpa [assCoordinateRelabelPoint,
      booleanCubeCoordinateSubstitution] using hpoly
  rcases hdenormalized with ⟨globalPoly, hglobalDegree, hglobalEval⟩
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i x
  let j := e i
  have hj : σ i.1 = j.1 := rfl
  have hsingle : ({i.1} : Finset (Fin n)).image σ = {j.1} := by
    ext k
    simp [hj]
  calc
    GroupPolynomial.eval globalPoly (fun z k => z k)
        (assStarPermutationRestrictionPoint center {i.1} π x) =
        GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assCoordinateRelabelPoint σ.symm
            (assStarPermutationRestrictionPoint center {i.1} π x)) :=
      hglobalEval _
    _ = GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assStarPermutationRestrictionPoint first {j.1} π
            (assCoordinateRelabelPoint σ.symm x)) := by
      rw [assCoordinateRelabelPoint_symm_starPermutationRestrictionPoint]
      rw [hσcenter, hsingle]
    _ = GroupPolynomial.eval (Q j) (fun z k => z k)
          (assStarPermutationRestrictionPoint first {j.1} π
            (assCoordinateRelabelPoint σ.symm x)) :=
      hnormalizedGlobal j (assCoordinateRelabelPoint σ.symm x)
    _ = GroupPolynomial.eval (R (e.symm j)) (fun z k => z k)
          (assCoordinateRelabelPoint σ
            (assStarPermutationRestrictionPoint first {j.1} π
              (assCoordinateRelabelPoint σ.symm x))) :=
      hQeval j _
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarPermutationRestrictionPoint center {i.1} π x) := by
      have hpoint := assCoordinateRelabelPoint_starPermutationRestrictionPoint
        σ center {i.1} π (assCoordinateRelabelPoint σ.symm x)
      rw [hσcenter, hsingle] at hpoint
      rw [hpoint, assCoordinateRelabelPoint_inverse]
      simp [j]

/-- Coordinate-order-free matching form of ASS Claim 3.8.  A finite
permutation sends the disjoint endpoints to the canonical ordered pairs
`(i, t + i)`, where the fixed-permutation matching theorem applies. -/
theorem assMatching_globalPolynomial_of_pairwisePermutation_unordered
    {N t d : ℕ} {G : Type*} [AddCommGroup G]
    (hN : 2 * t ≤ N) (hdt : d + 2 ≤ t)
    (a b : Fin t → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (π : Bool ≃ Bool)
    (R : Fin t → GroupPolynomial (Fin N) G)
    (hR : ∀ i, (R i).HasDegreeAtMost d)
    (hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube N,
        GroupPolynomial.eval (R i) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint (a i) (b i) π
              (assMatchingPermutationRestrictionPoint (a j) (b j) π x)) =
          GroupPolynomial.eval (R j) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint (a j) (b j) π
              (assMatchingPermutationRestrictionPoint (a i) (b i) π x))) :
    ∃ globalPoly : GroupPolynomial (Fin N) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i,
        ∀ x : BooleanCube N,
          GroupPolynomial.eval globalPoly (fun z k => z k)
              (assMatchingPermutationRestrictionPoint (a i) (b i) π x) =
            GroupPolynomial.eval (R i) (fun z k => z k)
              (assMatchingPermutationRestrictionPoint (a i) (b i) π x) := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (assMatchingEndpoint a b) (assCanonicalMatchingEndpoint hN)
    (assMatchingEndpoint_injective a b hedge hdisjoint)
    (assCanonicalMatchingEndpoint_injective hN)
  let a' : Fin t → Fin N := fun i =>
    assCanonicalMatchingEndpoint hN (Sum.inl i)
  let b' : Fin t → Fin N := fun i =>
    assCanonicalMatchingEndpoint hN (Sum.inr i)
  have hσa : ∀ i, σ (a i) = a' i := by
    intro i
    simpa [assMatchingEndpoint, a'] using hσ (Sum.inl i)
  have hσb : ∀ i, σ (b i) = b' i := by
    intro i
    simpa [assMatchingEndpoint, b'] using hσ (Sum.inr i)
  have horder' : ∀ i, a' i < b' i := by
    intro i
    simp [a', b', assCanonicalMatchingEndpoint]
    omega
  have hedge' : ∀ i, a' i ≠ b' i := by
    intro i
    exact ne_of_lt (horder' i)
  have hdisjoint' : ∀ i j, i ≠ j →
      Disjoint ({a' i, b' i} : Finset (Fin N))
        ({a' j, b' j} : Finset (Fin N)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzi hzj
    rcases hzi with hzia | hzib <;> rcases hzj with hzja | hzjb
    · subst z
      apply hij
      apply Fin.ext
      simpa [a', assCanonicalMatchingEndpoint] using congrArg Fin.val hzja
    · subst z
      have hval := congrArg Fin.val hzjb
      simp [a', b', assCanonicalMatchingEndpoint] at hval
      omega
    · subst z
      have hval := congrArg Fin.val hzja
      simp [a', b', assCanonicalMatchingEndpoint] at hval
      omega
    · subst z
      apply hij
      apply Fin.ext
      have hval := congrArg Fin.val hzjb
      simpa [b', assCanonicalMatchingEndpoint] using Nat.add_left_cancel hval
  have hnormalized : ∀ i,
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval (R i) (fun z k => z k)
          (assCoordinateRelabelPoint σ x)) := by
    intro i
    have hpoly := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := σ) (π := fun _ => Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube N) (k : Fin N) => z k) d
          (fun x : BooleanCube N =>
            GroupPolynomial.eval (R i) (fun z k => z k) x)
        from ⟨R i, hR i, fun _ => rfl⟩)
    simpa [assCoordinateRelabelPoint,
      booleanCubeCoordinateSubstitution] using hpoly
  let Q : Fin t → GroupPolynomial (Fin N) G := fun i =>
    Classical.choose (hnormalized i)
  have hQ : ∀ i, (Q i).HasDegreeAtMost d := by
    intro i
    exact (Classical.choose_spec (hnormalized i)).1
  have hQeval : ∀ i x,
      GroupPolynomial.eval (Q i) (fun z k => z k) x =
        GroupPolynomial.eval (R i) (fun z k => z k)
          (assCoordinateRelabelPoint σ x) := by
    intro i x
    exact (Classical.choose_spec (hnormalized i)).2 x
  have hcompatQ : ∀ i j, i ≠ j →
      ∀ x : BooleanCube N,
        GroupPolynomial.eval (Q i) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint (a' i) (b' i) π
              (assMatchingPermutationRestrictionPoint (a' j) (b' j) π x)) =
          GroupPolynomial.eval (Q j) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint (a' j) (b' j) π
              (assMatchingPermutationRestrictionPoint (a' i) (b' i) π x)) := by
    intro i j hij x
    rw [hQeval i, hQeval j]
    rw [← hσa i, ← hσb i]
    rw [assCoordinateRelabelPoint_matchingPermutationRestrictionPoint]
    rw [← hσa j, ← hσb j]
    rw [assCoordinateRelabelPoint_matchingPermutationRestrictionPoint]
    rw [assCoordinateRelabelPoint_matchingPermutationRestrictionPoint]
    rw [assCoordinateRelabelPoint_matchingPermutationRestrictionPoint]
    exact hcompat i j hij (assCoordinateRelabelPoint σ x)
  obtain ⟨normalizedGlobal, hnormalizedDegree, hnormalizedGlobal⟩ :=
    assMatching_globalPolynomial_of_pairwisePermutation
      hdt a' b' hedge' horder' hdisjoint' π Q hQ hcompatQ
  have hdenormalized :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assCoordinateRelabelPoint σ.symm x)) := by
    have hpoly := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := σ.symm) (π := fun _ => Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube N) (k : Fin N) => z k) d
          (fun x : BooleanCube N =>
            GroupPolynomial.eval normalizedGlobal (fun z k => z k) x)
        from ⟨normalizedGlobal, hnormalizedDegree, fun _ => rfl⟩)
    simpa [assCoordinateRelabelPoint,
      booleanCubeCoordinateSubstitution] using hpoly
  rcases hdenormalized with ⟨globalPoly, hglobalDegree, hglobalEval⟩
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro i x
  calc
    GroupPolynomial.eval globalPoly (fun z k => z k)
        (assMatchingPermutationRestrictionPoint (a i) (b i) π x) =
        GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assCoordinateRelabelPoint σ.symm
            (assMatchingPermutationRestrictionPoint (a i) (b i) π x)) :=
      hglobalEval _
    _ = GroupPolynomial.eval normalizedGlobal (fun z k => z k)
          (assMatchingPermutationRestrictionPoint (a' i) (b' i) π
            (assCoordinateRelabelPoint σ.symm x)) := by
      rw [assCoordinateRelabelPoint_symm_matchingPermutationRestrictionPoint]
      rw [hσa, hσb]
    _ = GroupPolynomial.eval (Q i) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint (a' i) (b' i) π
            (assCoordinateRelabelPoint σ.symm x)) :=
      hnormalizedGlobal i (assCoordinateRelabelPoint σ.symm x)
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assCoordinateRelabelPoint σ
            (assMatchingPermutationRestrictionPoint (a' i) (b' i) π
              (assCoordinateRelabelPoint σ.symm x))) :=
      hQeval i _
    _ = GroupPolynomial.eval (R i) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint (a i) (b i) π x) := by
      rw [← hσa i, ← hσb i]
      rw [assCoordinateRelabelPoint_matchingPermutationRestrictionPoint]
      rw [assCoordinateRelabelPoint_inverse]

/-- Polynomial evaluation depends only on the Boolean coordinate values at the
evaluation point, even when the point types are different. -/
lemma eval_groupPolynomial_congr_point
    {X Y ι G : Type*} [AddCommGroup G] [DecidableEq ι]
    (p : GroupPolynomial ι G)
    (coordinate₁ : X → ι → Bool) (coordinate₂ : Y → ι → Bool)
    (x : X) (y : Y)
    (hcoord : ∀ i, coordinate₁ x i = coordinate₂ y i) :
    GroupPolynomial.eval p coordinate₁ x =
      GroupPolynomial.eval p coordinate₂ y := by
  cases p with
  | mk terms =>
      induction terms with
      | nil => simp [GroupPolynomial.eval]
      | cons t ts ih =>
          simp only [GroupPolynomial.eval, List.map_cons, List.sum_cons]
          have hmono :
              GroupPolynomial.monomialEval coordinate₁ t.1 t.2 x =
                GroupPolynomial.monomialEval coordinate₂ t.1 t.2 y := by
            unfold GroupPolynomial.monomialEval
            by_cases htrue : ∀ i ∈ t.2, coordinate₁ x i = true
            · have htrue' : ∀ i ∈ t.2, coordinate₂ y i = true := by
                intro i hi
                rw [← hcoord i]
                exact htrue i hi
              rw [ite_eq_left htrue, ite_eq_left htrue']
            · have htrue' : ¬∀ i ∈ t.2, coordinate₂ y i = true := by
                intro h'
                apply htrue
                intro i hi
                rw [hcoord i]
                exact h' i hi
              rw [ite_eq_right htrue, ite_eq_right htrue']
          have htail :
              (List.map (fun t => GroupPolynomial.monomialEval coordinate₁
                t.1 t.2 x) ts).sum =
                (List.map (fun t => GroupPolynomial.monomialEval coordinate₂
                  t.1 t.2 y) ts).sum := by
            simpa only [GroupPolynomial.eval] using ih
          rw [hmono, htail]

/-- Extend a polynomial on the deleted-coordinate cube by ignoring the
deleted ambient coordinate. -/
noncomputable def assExtendPolynomial {r : ℕ} {G : Type*} [AddCommGroup G]
    (j : Fin (r + 1)) (p : GroupPolynomial (Fin r) G) :
    GroupPolynomial (Fin (r + 1)) G :=
  groupPolynomialMap j.succAbove p

lemma assExtendPolynomial_hasDegreeAtMost
    {r d : ℕ} {G : Type*} [AddCommGroup G]
    (j : Fin (r + 1)) (p : GroupPolynomial (Fin r) G)
    (hp : p.HasDegreeAtMost d) :
    (assExtendPolynomial j p).HasDegreeAtMost d := by
  simpa [assExtendPolynomial] using
    hasDegreeAtMost_groupPolynomialMap (j.succAbove) p d hp

lemma eval_assExtendPolynomial_on_assRestriction
    {r : ℕ} {G : Type*} [AddCommGroup G]
    (hr : 0 < r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (π : Bool ≃ Bool) (p : GroupPolynomial (Fin r) G)
    (x : BooleanCube r) :
    GroupPolynomial.eval (assExtendPolynomial j p) (fun b k => b k)
        (assRestriction hr i j hij π x) =
      GroupPolynomial.eval p (fun b k => b k) x := by
  have hpoint := eval_groupPolynomial_congr_point
    (p := assExtendPolynomial j p)
    (coordinate₁ := fun b k => b k)
    (coordinate₂ := fun z k => assRestriction hr i j hij π z k)
    (x := assRestriction hr i j hij π x) (y := x)
    (by intro k; rfl)
  have hmap := eval_groupPolynomialMap
    (fun z k => assRestriction hr i j hij π z k)
    j.succAbove p x
  calc
    GroupPolynomial.eval (assExtendPolynomial j p) (fun b k => b k)
        (assRestriction hr i j hij π x) =
        GroupPolynomial.eval (assExtendPolynomial j p)
          (fun z k => assRestriction hr i j hij π z k) x := by
            exact hpoint
    _ = GroupPolynomial.eval p
          (fun z k => assRestriction hr i j hij π z (j.succAbove k)) x := by
          change GroupPolynomial.eval (groupPolynomialMap j.succAbove p)
            (fun z k => assRestriction hr i j hij π z k) x =
            GroupPolynomial.eval p
              (fun z k => assRestriction hr i j hij π z (j.succAbove k)) x
          exact hmap
    _ = GroupPolynomial.eval p (fun b k => b k) x := by
      apply eval_groupPolynomial_congr_point
      intro k
      exact assRestriction_apply_succAbove hr hij π x k

/-- An ambient extension ignores the coordinate overwritten by its own ASS
restriction. -/
lemma eval_assExtendPolynomial_on_assMatchingPermutationRestrictionPoint
    {r : ℕ} {G : Type*} [AddCommGroup G]
    (hr : 0 < r) (i j : Fin (r + 1)) (hij : i ≠ j)
    (π : Bool ≃ Bool) (p : GroupPolynomial (Fin r) G)
    (x : BooleanCube (r + 1)) :
    GroupPolynomial.eval (assExtendPolynomial j p) (fun z k => z k)
        (assMatchingPermutationRestrictionPoint i j π x) =
      GroupPolynomial.eval (assExtendPolynomial j p) (fun z k => z k) x := by
  rw [assMatchingPermutationRestrictionPoint_eq_assRestriction_removeNth
    hr i j hij π x]
  rw [eval_assExtendPolynomial_on_assRestriction hr i j hij π p]
  symm
  have hmap := eval_groupPolynomialMap (fun z k => z k) j.succAbove p x
  have hpoint := eval_groupPolynomial_congr_point
    (p := p)
    (coordinate₁ := fun z k => z (j.succAbove k))
    (coordinate₂ := fun z k => z k)
    (x := x) (y := fun k => x (j.succAbove k))
    (by intro k; rfl)
  change GroupPolynomial.eval (groupPolynomialMap j.succAbove p)
      (fun z k => z k) x =
    GroupPolynomial.eval p (fun z k => z k)
      (fun k => x (j.succAbove k))
  exact hmap.trans hpoint

/-- Orient a local polynomial from the leaf-to-center parameterization of a
star edge to the canonical center-to-leaf overwrite, preserving its exact
restricted mismatch count and degree. -/
theorem assReverseStar_exists_orientedPolynomial
    {r d : ℕ} (hr : 0 < r) {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G)
    (center leaf : Fin (r + 1)) (hcenterLeaf : center ≠ leaf)
    (π : Bool ≃ Bool) (p : GroupPolynomial (Fin r) G)
    (hp : p.HasDegreeAtMost d) :
    ∃ R : GroupPolynomial (Fin (r + 1)) G,
      R.HasDegreeAtMost d ∧
      cubeMismatchCount
          (fun x => f (assMatchingPermutationRestrictionPoint
            center leaf π x)) R =
        2 * cubeMismatchCount
          (fun y => f (assRestriction hr leaf center
            hcenterLeaf.symm π y)) p ∧
      ∀ x : BooleanCube (r + 1),
        GroupPolynomial.eval R (fun z k => z k)
            (assMatchingPermutationRestrictionPoint center leaf π x) =
          GroupPolynomial.eval R (fun z k => z k) x := by
  let Rbase := assExtendPolynomial center p
  have hRbase : Rbase.HasDegreeAtMost d :=
    assExtendPolynomial_hasDegreeAtMost center p hp
  have hpoly :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval Rbase (fun z k => z k)
          (assMatchingPermutationRestrictionPoint center leaf π x)) := by
    have hoverwrite (x : BooleanCube (r + 1)) :
        booleanCubeCoordinateSubstitution
            (fun k => if k = leaf then center else k)
            (fun k => if k = leaf then π else Equiv.refl Bool) x =
          assMatchingPermutationRestrictionPoint center leaf π x := by
      funext k
      by_cases hkleaf : k = leaf <;>
        simp [booleanCubeCoordinateSubstitution,
          assMatchingPermutationRestrictionPoint, hkleaf]
    have hsub := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun k => if k = leaf then center else k)
      (π := fun k => if k = leaf then π else Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube (r + 1)) (k : Fin (r + 1)) => z k) d
          (fun x => GroupPolynomial.eval Rbase
            (fun (z : BooleanCube (r + 1)) k => z k) x)
        from ⟨Rbase, hRbase, fun _ => rfl⟩)
    simpa only [hoverwrite] using hsub
  rcases hpoly with ⟨R, hRDegree, hREval⟩
  refine ⟨R, hRDegree, ?_, ?_⟩
  · let pred : BooleanCube (r + 1) → Prop := fun z =>
      f z ≠ GroupPolynomial.eval Rbase (fun w k => w k) z
    have hfiber :=
      assMatchingPermutationRestrictionPoint_filter_card_eq_two
        hr center leaf hcenterLeaf π pred
    have hreverse := assRestriction_filter_card_eq_reverse
      hr center leaf hcenterLeaf π pred
    calc
      cubeMismatchCount
          (fun x => f (assMatchingPermutationRestrictionPoint
            center leaf π x)) R =
          (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
            pred (assMatchingPermutationRestrictionPoint
              center leaf π x))).card := by
        unfold cubeMismatchCount
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hREval x]
      _ = 2 * (Finset.univ.filter (fun y : BooleanCube r =>
          pred (assRestriction hr center leaf hcenterLeaf π y))).card :=
        hfiber
      _ = 2 * (Finset.univ.filter (fun y : BooleanCube r =>
          pred (assRestriction hr leaf center hcenterLeaf.symm π y))).card := by
        rw [hreverse]
      _ = 2 * cubeMismatchCount
          (fun y => f (assRestriction hr leaf center
            hcenterLeaf.symm π y)) p := by
        congr 1
        unfold cubeMismatchCount
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [pred]
        rw [show Rbase = assExtendPolynomial center p from rfl,
          eval_assExtendPolynomial_on_assRestriction
            hr leaf center hcenterLeaf.symm π p y]
  · intro x
    calc
      GroupPolynomial.eval R (fun z k => z k)
          (assMatchingPermutationRestrictionPoint center leaf π x) =
          GroupPolynomial.eval Rbase (fun z k => z k)
            (assMatchingPermutationRestrictionPoint center leaf π
              (assMatchingPermutationRestrictionPoint center leaf π x)) :=
        hREval _
      _ = GroupPolynomial.eval Rbase (fun z k => z k)
          (assMatchingPermutationRestrictionPoint center leaf π x) := by
        congr 1
        funext k
        by_cases hkleaf : k = leaf
        · subst k
          simp [assMatchingPermutationRestrictionPoint, hcenterLeaf]
        · simp [assMatchingPermutationRestrictionPoint, hkleaf]
      _ = GroupPolynomial.eval R (fun z k => z k) x := (hREval x).symm

/-- Pulling a local mismatch set back to the ambient cube through one ASS
overwrite doubles its cardinality, once for each value of the deleted Boolean
coordinate. -/
lemma cubeMismatchCount_assMatchingPermutationRestrictionPoint
    {r : ℕ} {G : Type*} [AddCommGroup G]
    (hr : 0 < r) (f : BooleanCube (r + 1) → G)
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool)
    (p : GroupPolynomial (Fin r) G) :
    cubeMismatchCount
        (fun x => f (assMatchingPermutationRestrictionPoint i j π x))
        (assExtendPolynomial j p) =
      2 * cubeMismatchCount
        (fun y => f (assRestriction hr i j hij π y)) p := by
  classical
  have heval (x : BooleanCube (r + 1)) :
      GroupPolynomial.eval (assExtendPolynomial j p) (fun b k => b k) x =
        GroupPolynomial.eval p (fun b k => b k)
          (fun k => x (j.succAbove k)) := by
    have hmap :=
      eval_groupPolynomialMap (fun b k => b k) j.succAbove p x
    have hpoint := eval_groupPolynomial_congr_point
      (p := p)
      (coordinate₁ := fun z k => z (j.succAbove k))
      (coordinate₂ := fun b k => b k)
      (x := x) (y := fun k => x (j.succAbove k))
      (by intro k; rfl)
    change GroupPolynomial.eval (groupPolynomialMap j.succAbove p)
        (fun b k => b k) x =
      GroupPolynomial.eval p (fun b k => b k)
        (fun k => x (j.succAbove k))
    exact hmap.trans hpoint
  have hcard := Finset.card_insertNthEquiv_filter_piFinset
    (S := fun _ : Fin (r + 1) => (Finset.univ : Finset Bool))
    (p := j)
    (fun y : BooleanCube r =>
      f (assRestriction hr i j hij π y) ≠
        GroupPolynomial.eval p (fun b k => b k) y)
  have hremove :
      j.removeNth
          (fun _ : Fin (r + 1) => (Finset.univ : Finset Bool)) =
        (fun _ : Fin r => (Finset.univ : Finset Bool)) := rfl
  have hpi :
      Fintype.piFinset
          (fun _ : Fin r => (Finset.univ : Finset Bool)) =
        (Finset.univ : Finset (BooleanCube r)) := by
    ext y
    simp
  rw [hremove, Fintype.piFinset_univ, hpi] at hcard
  unfold Fin.removeNth at hcard
  simpa [cubeMismatchCount, Fin.removeNth, heval,
    assMatchingPermutationRestrictionPoint_eq_assRestriction_removeNth
      hr i j hij π] using hcard

/-- Pulling an ambient mismatch set through one ASS overwrite increases its
cardinality by at most the two-element deleted-coordinate fiber. -/
lemma cubeMismatchCount_comp_assMatchingPermutationRestrictionPoint_le
    {r : ℕ} {G : Type*} [AddCommGroup G]
    (hr : 0 < r) (f : BooleanCube (r + 1) → G)
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool)
    (q q' : GroupPolynomial (Fin (r + 1)) G)
    (hq' : ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval q' (fun b k => b k) x =
        GroupPolynomial.eval q (fun b k => b k)
          (assMatchingPermutationRestrictionPoint i j π x)) :
    cubeMismatchCount
        (fun x => f (assMatchingPermutationRestrictionPoint i j π x)) q' ≤
      2 * cubeMismatchCount f q := by
  classical
  let localBad : Finset (BooleanCube r) :=
    Finset.univ.filter (fun y =>
      f (assRestriction hr i j hij π y) ≠
        GroupPolynomial.eval q (fun b k => b k)
          (assRestriction hr i j hij π y))
  let globalBad : Finset (BooleanCube (r + 1)) :=
    Finset.univ.filter (fun x =>
      f x ≠ GroupPolynomial.eval q (fun b k => b k) x)
  have hcard := Finset.card_insertNthEquiv_filter_piFinset
    (S := fun _ : Fin (r + 1) => (Finset.univ : Finset Bool))
    (p := j)
    (fun y : BooleanCube r =>
      f (assRestriction hr i j hij π y) ≠
        GroupPolynomial.eval q (fun b k => b k)
          (assRestriction hr i j hij π y))
  have hremove :
      j.removeNth
          (fun _ : Fin (r + 1) => (Finset.univ : Finset Bool)) =
        (fun _ : Fin r => (Finset.univ : Finset Bool)) := rfl
  have hpi :
      Fintype.piFinset
          (fun _ : Fin r => (Finset.univ : Finset Bool)) =
        (Finset.univ : Finset (BooleanCube r)) := by
    ext y
    simp
  rw [hremove, Fintype.piFinset_univ, hpi] at hcard
  unfold Fin.removeNth at hcard
  have hpreimage :
      cubeMismatchCount
          (fun x => f (assMatchingPermutationRestrictionPoint i j π x)) q' =
        2 * localBad.card := by
    unfold cubeMismatchCount
    simpa [localBad, hq',
      assMatchingPermutationRestrictionPoint_eq_assRestriction_removeNth
        hr i j hij π] using hcard
  let restrictionEmbedding : BooleanCube r ↪ BooleanCube (r + 1) :=
    ⟨assRestriction hr i j hij π,
      assRestriction_injective hr i j hij π⟩
  have hsub : localBad.map restrictionEmbedding ⊆ globalBad := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    simp only [localBad, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    simpa [globalBad, restrictionEmbedding] using hy
  have hlocal : localBad.card ≤ globalBad.card := by
    calc
      localBad.card = (localBad.map restrictionEmbedding).card := by
        rw [Finset.card_map]
      _ ≤ globalBad.card := Finset.card_le_card hsub
  rw [hpreimage]
  simpa [globalBad, cubeMismatchCount] using Nat.mul_le_mul_left 2 hlocal

/-- Two close local degree-`d` cube polynomials agree once their combined
mismatch count is below the cube minimum-distance threshold. -/
lemma cube_localPolynomials_eq_of_mismatch_add_lt
    {n d a b : ℕ} (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G)
    (p q : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d) (hq : q.HasDegreeAtMost d)
    (hpf : cubeMismatchCount f p ≤ a)
    (hqf : cubeMismatchCount f q ≤ b)
    (hab : a + b < 2 ^ (n - d)) :
    ∀ x : BooleanCube n,
      GroupPolynomial.eval p (fun b k => b k) x =
        GroupPolynomial.eval q (fun b k => b k) x := by
  apply cube_eq_of_disagreement_card_lt hd p q hp hq
  let A : Finset (BooleanCube n) :=
    Finset.univ.filter (fun x =>
      f x ≠ GroupPolynomial.eval p (fun b k => b k) x)
  let B : Finset (BooleanCube n) :=
    Finset.univ.filter (fun x =>
      f x ≠ GroupPolynomial.eval q (fun b k => b k) x)
  have hsub : cubeDisagreement p q ⊆ A ∪ B := by
    intro x hx
    simp only [cubeDisagreement, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    by_cases hpx :
        f x ≠ GroupPolynomial.eval p (fun b k => b k) x
    · exact Finset.mem_union.mpr (Or.inl (by simp [A, hpx]))
    · by_cases hqx :
          f x ≠ GroupPolynomial.eval q (fun b k => b k) x
      · exact Finset.mem_union.mpr (Or.inr (by simp [B, hqx]))
      · exfalso
        apply hx
        exact (not_ne_iff.mp hpx).symm.trans (not_ne_iff.mp hqx)
  have hcard : (cubeDisagreement p q).card < 2 ^ (n - d) := by
    calc
      (cubeDisagreement p q).card ≤ (A ∪ B).card :=
        Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le _ _
      _ = cubeMismatchCount f p + cubeMismatchCount f q := by
        rfl
      _ ≤ a + b := Nat.add_le_add hpf hqf
      _ < 2 ^ (n - d) := hab
  exact hcard

/-- Two selected ASS local polynomials agree on their common restriction once
the two twice-pulled-back local error sets lie below cube minimum distance. -/
lemma assPairwiseExtendedPolynomials_eq_of_localMismatch
    {r d a b : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G)
    (i₁ j₁ i₂ j₂ : Fin (r + 1))
    (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂) (π : Bool ≃ Bool)
    (p₁ p₂ : GroupPolynomial (Fin r) G)
    (hp₁ : p₁.HasDegreeAtMost d) (hp₂ : p₂.HasDegreeAtMost d)
    (hmismatch₁ : cubeMismatchCount
      (fun y => f (assRestriction hr i₁ j₁ hij₁ π y)) p₁ ≤ a)
    (hmismatch₂ : cubeMismatchCount
      (fun y => f (assRestriction hr i₂ j₂ hij₂ π y)) p₂ ≤ b)
    (hcommute : ∀ x : BooleanCube (r + 1),
      assMatchingPermutationRestrictionPoint i₁ j₁ π
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x) =
        assMatchingPermutationRestrictionPoint i₂ j₂ π
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x))
    (hab : 4 * a + 4 * b < 2 ^ (r + 1 - d)) :
    ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval (assExtendPolynomial j₁ p₁) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₁ j₁ π
            (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) =
        GroupPolynomial.eval (assExtendPolynomial j₂ p₂) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₂ j₂ π
            (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) := by
  let R₁ := assExtendPolynomial j₁ p₁
  let R₂ := assExtendPolynomial j₂ p₂
  have hR₁ : R₁.HasDegreeAtMost d :=
    assExtendPolynomial_hasDegreeAtMost j₁ p₁ hp₁
  have hR₂ : R₂.HasDegreeAtMost d :=
    assExtendPolynomial_hasDegreeAtMost j₂ p₂ hp₂
  have hpoly₁ :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval R₁ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) := by
    have hoverwrite (x : BooleanCube (r + 1)) :
        booleanCubeCoordinateSubstitution
            (fun k => if k = j₂ then i₂ else k)
            (fun k => if k = j₂ then π else Equiv.refl Bool) x =
          assMatchingPermutationRestrictionPoint i₂ j₂ π x := by
      funext k
      by_cases hkj : k = j₂ <;>
        simp [booleanCubeCoordinateSubstitution,
          assMatchingPermutationRestrictionPoint, hkj]
    have hsub := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun k => if k = j₂ then i₂ else k)
      (π := fun k => if k = j₂ then π else Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube (r + 1)) (k : Fin (r + 1)) => z k) d
          (fun x => GroupPolynomial.eval R₁
            (fun (z : BooleanCube (r + 1)) k => z k) x)
        from ⟨R₁, hR₁, fun _ => rfl⟩)
    simpa only [hoverwrite] using hsub
  have hpoly₂ :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval R₂ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) := by
    have hoverwrite (x : BooleanCube (r + 1)) :
        booleanCubeCoordinateSubstitution
            (fun k => if k = j₁ then i₁ else k)
            (fun k => if k = j₁ then π else Equiv.refl Bool) x =
          assMatchingPermutationRestrictionPoint i₁ j₁ π x := by
      funext k
      by_cases hkj : k = j₁ <;>
        simp [booleanCubeCoordinateSubstitution,
          assMatchingPermutationRestrictionPoint, hkj]
    have hsub := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun k => if k = j₁ then i₁ else k)
      (π := fun k => if k = j₁ then π else Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube (r + 1)) (k : Fin (r + 1)) => z k) d
          (fun x => GroupPolynomial.eval R₂
            (fun (z : BooleanCube (r + 1)) k => z k) x)
        from ⟨R₂, hR₂, fun _ => rfl⟩)
    simpa only [hoverwrite] using hsub
  rcases hpoly₁ with ⟨q₁, hq₁Degree, hq₁Eval⟩
  rcases hpoly₂ with ⟨q₂, hq₂Degree, hq₂Eval⟩
  let commonF : BooleanCube (r + 1) → G := fun x =>
    f (assMatchingPermutationRestrictionPoint i₁ j₁ π
      (assMatchingPermutationRestrictionPoint i₂ j₂ π x))
  have hbase₁ :
      cubeMismatchCount
          (fun x => f (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) R₁ =
        2 * cubeMismatchCount
          (fun y => f (assRestriction hr i₁ j₁ hij₁ π y)) p₁ := by
    exact cubeMismatchCount_assMatchingPermutationRestrictionPoint
      hr f i₁ j₁ hij₁ π p₁
  have hbase₂ :
      cubeMismatchCount
          (fun x => f (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) R₂ =
        2 * cubeMismatchCount
          (fun y => f (assRestriction hr i₂ j₂ hij₂ π y)) p₂ := by
    exact cubeMismatchCount_assMatchingPermutationRestrictionPoint
      hr f i₂ j₂ hij₂ π p₂
  have hq₁Mismatch : cubeMismatchCount commonF q₁ ≤ 4 * a := by
    calc
      cubeMismatchCount commonF q₁ ≤
          2 * cubeMismatchCount
            (fun x => f
              (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) R₁ := by
        exact cubeMismatchCount_comp_assMatchingPermutationRestrictionPoint_le
          hr (fun x => f
            (assMatchingPermutationRestrictionPoint i₁ j₁ π x))
          i₂ j₂ hij₂ π R₁ q₁ hq₁Eval
      _ = 4 * cubeMismatchCount
          (fun y => f (assRestriction hr i₁ j₁ hij₁ π y)) p₁ := by
        rw [hbase₁]
        omega
      _ ≤ 4 * a := Nat.mul_le_mul_left 4 hmismatch₁
  have hq₂Mismatch : cubeMismatchCount commonF q₂ ≤ 4 * b := by
    have hpull :=
      cubeMismatchCount_comp_assMatchingPermutationRestrictionPoint_le
        hr (fun x => f
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x))
        i₁ j₁ hij₁ π R₂ q₂ hq₂Eval
    have hpull' : cubeMismatchCount commonF q₂ ≤
        2 * cubeMismatchCount
          (fun x => f
            (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) R₂ := by
      simpa [commonF, hcommute] using hpull
    calc
      cubeMismatchCount commonF q₂ ≤
          2 * cubeMismatchCount
            (fun x => f
              (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) R₂ :=
        hpull'
      _ = 4 * cubeMismatchCount
          (fun y => f (assRestriction hr i₂ j₂ hij₂ π y)) p₂ := by
        rw [hbase₂]
        omega
      _ ≤ 4 * b := Nat.mul_le_mul_left 4 hmismatch₂
  have hqEqual : ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval q₁ (fun z k => z k) x =
        GroupPolynomial.eval q₂ (fun z k => z k) x :=
    cube_localPolynomials_eq_of_mismatch_add_lt hd commonF q₁ q₂
      hq₁Degree hq₂Degree hq₁Mismatch hq₂Mismatch hab
  have hext : ∀ (i j : Fin (r + 1)) (hij : i ≠ j)
      (p : GroupPolynomial (Fin r) G) (x : BooleanCube (r + 1)),
      GroupPolynomial.eval (assExtendPolynomial j p) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i j π x) =
        GroupPolynomial.eval (assExtendPolynomial j p) (fun z k => z k) x := by
    intro i j hij p x
    rw [assMatchingPermutationRestrictionPoint_eq_assRestriction_removeNth
      hr i j hij π x]
    rw [eval_assExtendPolynomial_on_assRestriction hr i j hij π p]
    symm
    have hmap :=
      eval_groupPolynomialMap (fun z k => z k) j.succAbove p x
    have hpoint := eval_groupPolynomial_congr_point
      (p := p)
      (coordinate₁ := fun z k => z (j.succAbove k))
      (coordinate₂ := fun z k => z k)
      (x := x) (y := fun k => x (j.succAbove k))
      (by intro k; rfl)
    change GroupPolynomial.eval (groupPolynomialMap j.succAbove p)
        (fun z k => z k) x =
      GroupPolynomial.eval p (fun z k => z k)
        (fun k => x (j.succAbove k))
    exact hmap.trans hpoint
  intro x
  calc
    GroupPolynomial.eval (assExtendPolynomial j₁ p₁) (fun z k => z k)
        (assMatchingPermutationRestrictionPoint i₁ j₁ π
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) =
        GroupPolynomial.eval R₁ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x) := by
      exact hext i₁ j₁ hij₁ p₁ _
    _ = GroupPolynomial.eval q₁ (fun z k => z k) x := (hq₁Eval x).symm
    _ = GroupPolynomial.eval q₂ (fun z k => z k) x := hqEqual x
    _ = GroupPolynomial.eval R₂ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x) := hq₂Eval x
    _ = GroupPolynomial.eval (assExtendPolynomial j₂ p₂) (fun z k => z k)
        (assMatchingPermutationRestrictionPoint i₂ j₂ π
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) := by
      exact (hext i₂ j₂ hij₂ p₂ _).symm

/-- Pairwise ASS compatibility for ambient polynomials already normalized to
their selected overwrite maps. -/
lemma assPairwiseInvariantPolynomials_eq_of_mismatch
    {r d a b : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G)
    (i₁ j₁ i₂ j₂ : Fin (r + 1))
    (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂) (π : Bool ≃ Bool)
    (R₁ R₂ : GroupPolynomial (Fin (r + 1)) G)
    (hR₁ : R₁.HasDegreeAtMost d) (hR₂ : R₂.HasDegreeAtMost d)
    (hmismatch₁ : cubeMismatchCount
      (fun x => f (assMatchingPermutationRestrictionPoint i₁ j₁ π x))
        R₁ ≤ a)
    (hmismatch₂ : cubeMismatchCount
      (fun x => f (assMatchingPermutationRestrictionPoint i₂ j₂ π x))
        R₂ ≤ b)
    (hinvariant₁ : ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval R₁ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x) =
        GroupPolynomial.eval R₁ (fun z k => z k) x)
    (hinvariant₂ : ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval R₂ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x) =
        GroupPolynomial.eval R₂ (fun z k => z k) x)
    (hcommute : ∀ x : BooleanCube (r + 1),
      assMatchingPermutationRestrictionPoint i₁ j₁ π
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x) =
        assMatchingPermutationRestrictionPoint i₂ j₂ π
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x))
    (hab : 2 * a + 2 * b < 2 ^ (r + 1 - d)) :
    ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval R₁ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₁ j₁ π
            (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) =
        GroupPolynomial.eval R₂ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₂ j₂ π
            (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) := by
  have hpoly₁ :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval R₁ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) := by
    have hoverwrite (x : BooleanCube (r + 1)) :
        booleanCubeCoordinateSubstitution
            (fun k => if k = j₂ then i₂ else k)
            (fun k => if k = j₂ then π else Equiv.refl Bool) x =
          assMatchingPermutationRestrictionPoint i₂ j₂ π x := by
      funext k
      by_cases hkj : k = j₂ <;>
        simp [booleanCubeCoordinateSubstitution,
          assMatchingPermutationRestrictionPoint, hkj]
    have hsub := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun k => if k = j₂ then i₂ else k)
      (π := fun k => if k = j₂ then π else Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube (r + 1)) (k : Fin (r + 1)) => z k) d
          (fun x => GroupPolynomial.eval R₁
            (fun (z : BooleanCube (r + 1)) k => z k) x)
        from ⟨R₁, hR₁, fun _ => rfl⟩)
    simpa only [hoverwrite] using hsub
  have hpoly₂ :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun z k => z k) d
        (fun x => GroupPolynomial.eval R₂ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) := by
    have hoverwrite (x : BooleanCube (r + 1)) :
        booleanCubeCoordinateSubstitution
            (fun k => if k = j₁ then i₁ else k)
            (fun k => if k = j₁ then π else Equiv.refl Bool) x =
          assMatchingPermutationRestrictionPoint i₁ j₁ π x := by
      funext k
      by_cases hkj : k = j₁ <;>
        simp [booleanCubeCoordinateSubstitution,
          assMatchingPermutationRestrictionPoint, hkj]
    have hsub := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun k => if k = j₁ then i₁ else k)
      (π := fun k => if k = j₁ then π else Equiv.refl Bool)
      (show GroupPolynomial.IsPolynomialOfDegreeAtMost
          (fun (z : BooleanCube (r + 1)) (k : Fin (r + 1)) => z k) d
          (fun x => GroupPolynomial.eval R₂
            (fun (z : BooleanCube (r + 1)) k => z k) x)
        from ⟨R₂, hR₂, fun _ => rfl⟩)
    simpa only [hoverwrite] using hsub
  rcases hpoly₁ with ⟨q₁, hq₁Degree, hq₁Eval⟩
  rcases hpoly₂ with ⟨q₂, hq₂Degree, hq₂Eval⟩
  let commonF : BooleanCube (r + 1) → G := fun x =>
    f (assMatchingPermutationRestrictionPoint i₁ j₁ π
      (assMatchingPermutationRestrictionPoint i₂ j₂ π x))
  have hq₁Mismatch : cubeMismatchCount commonF q₁ ≤ 2 * a := by
    exact (cubeMismatchCount_comp_assMatchingPermutationRestrictionPoint_le
      hr (fun x => f
        (assMatchingPermutationRestrictionPoint i₁ j₁ π x))
      i₂ j₂ hij₂ π R₁ q₁ hq₁Eval).trans
        (Nat.mul_le_mul_left 2 hmismatch₁)
  have hq₂Mismatch : cubeMismatchCount commonF q₂ ≤ 2 * b := by
    have hpull :=
      cubeMismatchCount_comp_assMatchingPermutationRestrictionPoint_le
        hr (fun x => f
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x))
        i₁ j₁ hij₁ π R₂ q₂ hq₂Eval
    have hpull' : cubeMismatchCount commonF q₂ ≤
        2 * cubeMismatchCount
          (fun x => f
            (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) R₂ := by
      simpa [commonF, hcommute] using hpull
    exact hpull'.trans (Nat.mul_le_mul_left 2 hmismatch₂)
  have hqEqual : ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval q₁ (fun z k => z k) x =
        GroupPolynomial.eval q₂ (fun z k => z k) x :=
    cube_localPolynomials_eq_of_mismatch_add_lt hd commonF q₁ q₂
      hq₁Degree hq₂Degree hq₁Mismatch hq₂Mismatch hab
  intro x
  calc
    GroupPolynomial.eval R₁ (fun z k => z k)
        (assMatchingPermutationRestrictionPoint i₁ j₁ π
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x)) =
        GroupPolynomial.eval R₁ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₂ j₂ π x) :=
      hinvariant₁ _
    _ = GroupPolynomial.eval q₁ (fun z k => z k) x := (hq₁Eval x).symm
    _ = GroupPolynomial.eval q₂ (fun z k => z k) x := hqEqual x
    _ = GroupPolynomial.eval R₂ (fun z k => z k)
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x) := hq₂Eval x
    _ = GroupPolynomial.eval R₂ (fun z k => z k)
        (assMatchingPermutationRestrictionPoint i₂ j₂ π
          (assMatchingPermutationRestrictionPoint i₁ j₁ π x)) :=
      (hinvariant₂ _).symm

/-- The disjoint-matching case of ASS Claim 3.8, with compatibility derived
directly from the selected local mismatch bounds. -/
theorem assMatching_globalPolynomial_of_localMismatch
    {r L d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (hN : 2 * L ≤ r + 1) (hdt : d + 2 ≤ L)
    (f : BooleanCube (r + 1) → G)
    (a b : Fin L → Fin (r + 1)) (hedge : ∀ i, a i ≠ b i)
    (π : Bool ≃ Bool)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin (r + 1)))
        ({a j, b j} : Finset (Fin (r + 1))))
    (p : Fin L → GroupPolynomial (Fin r) G)
    (hp : ∀ i, (p i).HasDegreeAtMost d)
    (hmismatch : ∀ i, cubeMismatchCount
      (fun y => f (assRestriction hr (a i) (b i) (hedge i) π y))
        (p i) ≤ e)
    (hsmall : 8 * e < 2 ^ (r + 1 - d)) :
    ∃ globalPoly : GroupPolynomial (Fin (r + 1)) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ i, ∀ x : BooleanCube (r + 1),
        GroupPolynomial.eval globalPoly (fun z k => z k)
            (assMatchingPermutationRestrictionPoint
              (a i) (b i) π x) =
          GroupPolynomial.eval
            (assExtendPolynomial (b i) (p i))
            (fun z k => z k)
            (assMatchingPermutationRestrictionPoint
              (a i) (b i) π x) := by
  let R : Fin L → GroupPolynomial (Fin (r + 1)) G := fun i =>
    assExtendPolynomial (b i) (p i)
  have hR : ∀ i, (R i).HasDegreeAtMost d := by
    intro i
    exact assExtendPolynomial_hasDegreeAtMost _ _ (hp i)
  have hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube (r + 1),
        GroupPolynomial.eval (R i) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint
              (a i) (b i) π
              (assMatchingPermutationRestrictionPoint
                (a j) (b j) π x)) =
          GroupPolynomial.eval (R j) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint
              (a j) (b j) π
              (assMatchingPermutationRestrictionPoint
                (a i) (b i) π x)) := by
    intro i j hij
    have hdis := hdisjoint i j hij
    have hcross : ∀ u ∈
        ({a i, b i} : Finset (Fin (r + 1))),
        ∀ v ∈ ({a j, b j} : Finset (Fin (r + 1))),
          u ≠ v := by
      intro u hu v hv huv
      subst v
      exact (Finset.disjoint_left.mp hdis) hu hv
    have hi₁j₂ : a i ≠ b j :=
      hcross _ (by simp) _ (by simp)
    have hj₁j₂ : b i ≠ b j :=
      hcross _ (by simp) _ (by simp)
    have hi₂j₁ : a j ≠ b i :=
      (hcross _ (by simp) _ (by simp)).symm
    have hcommute : ∀ x : BooleanCube (r + 1),
        assMatchingPermutationRestrictionPoint
            (a i) (b i) π
            (assMatchingPermutationRestrictionPoint
              (a j) (b j) π x) =
          assMatchingPermutationRestrictionPoint
            (a j) (b j) π
            (assMatchingPermutationRestrictionPoint
              (a i) (b i) π x) := by
      intro x
      funext k
      by_cases hk₁ : k = b i
      · subst k
        simp [assMatchingPermutationRestrictionPoint, hi₁j₂, hj₁j₂]
      · by_cases hk₂ : k = b j
        · subst k
          simp [assMatchingPermutationRestrictionPoint, hi₂j₁, hk₁]
        · simp [assMatchingPermutationRestrictionPoint, hk₁, hk₂]
    apply assPairwiseExtendedPolynomials_eq_of_localMismatch
      hr hd f (a i) (b i) (a j) (b j)
        (hedge i) (hedge j) π
        (p i) (p j) (hp i) (hp j)
    · exact hmismatch i
    · exact hmismatch j
    · exact hcommute
    · omega
  simpa [R] using
    (assMatching_globalPolynomial_of_pairwisePermutation_unordered
      hN hdt a b hedge hdisjoint π R hR hcompat)

/-- One recursive ASS step: the test `T` on `BooleanCube r` pulled back along the
restriction `assRestriction hr i j hij π`. -/
def assOneStepCubeTest {r q : ℕ} {G : Type*}
    (hr : 0 < r) (T : FiniteQueryTest (BooleanCube r) G q)
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool) :
    FiniteQueryTest (BooleanCube (r + 1)) G q :=
  pullbackCubeTest T (assRestriction hr i j hij π)

theorem assOneStepCubeTest_perfectCompleteness
    {r q d : ℕ} {G : Type*} [AddCommGroup G]
    (hr : 0 < r) (T : FiniteQueryTest (BooleanCube r) G q)
    (hT : T.PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f))
    (i j : Fin (r + 1)) (hij : i ≠ j) (π : Bool ≃ Bool) :
    (assOneStepCubeTest hr T i j hij π).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f) := by
  apply pullbackCubeTest_perfectCompleteness T
    (assRestriction hr i j hij π) hT
  intro f hf
  simpa [assRestriction] using
      (isPolynomialOfDegreeAtMost_coordinateSubstitution (φ :=
      fun k => assIdentifyIndex hr i j hij k) (π :=
      fun k => if k = j then π else Equiv.refl Bool) hf)

/-! ### Finite composition of the ASS recursion

For a terminal dimension `k` and `t` recursive levels, the seed is a product
of one legal coordinate-identification choice at each level.  The recursion is
represented in the same order as the paper: the head choice lowers the
current dimension by one, and the tail supplies the remaining restriction
path.
-/

/-- One choice of the ASS recursion on `BooleanCube (r + 1)`: distinct coordinates `i ≠ j`
and a Boolean permutation, specifying the restriction `x_j = permutation (x_i)`
(`assRestriction`). -/
structure AssChoice (r : ℕ) where
  i : Fin (r + 1)
  j : Fin (r + 1)
  different : i ≠ j
  permutation : Bool ≃ Bool
deriving Fintype

/-- The directed edge `(i, j)` of an ASS choice. -/
def assChoiceEndpoint {r : ℕ} (choice : AssChoice r) :
    Fin (r + 1) × Fin (r + 1) :=
  (choice.i, choice.j)

/-- The set of directed edges of a set of ASS choices. -/
def assChoiceDirectedEdges {r : ℕ} (B : Finset (AssChoice r)) :
    Finset (Fin (r + 1) × Fin (r + 1)) :=
  B.image assChoiceEndpoint

lemma assChoiceEndpoint_injOn_of_fixedPermutation
    {r : ℕ} (B : Finset (AssChoice r)) (π : Bool ≃ Bool)
    (hπ : ∀ choice ∈ B, choice.permutation = π) :
    Set.InjOn assChoiceEndpoint (↑B : Set (AssChoice r)) := by
  intro choice hchoice choice' hchoice' hendpoint
  cases choice with
  | mk i j hd permutation =>
      cases choice' with
      | mk i' j' hd' permutation' =>
          have hi : i = i' := congrArg Prod.fst hendpoint
          have hj : j = j' := congrArg Prod.snd hendpoint
          subst i'
          subst j'
          have hp : permutation = permutation' :=
            (hπ ⟨i, j, hd, permutation⟩ hchoice).trans
              (hπ ⟨i, j, hd', permutation'⟩ hchoice').symm
          subst permutation'
          rfl

lemma assChoiceDirectedEdges_card_of_fixedPermutation
    {r : ℕ} (B : Finset (AssChoice r)) (π : Bool ≃ Bool)
    (hπ : ∀ choice ∈ B, choice.permutation = π) :
    (assChoiceDirectedEdges B).card = B.card := by
  exact Finset.card_image_iff.mpr
    (assChoiceEndpoint_injOn_of_fixedPermutation B π hπ)

lemma assChoiceDirectedEdges_loopless
    {r : ℕ} (B : Finset (AssChoice r)) :
    ∀ e ∈ assChoiceDirectedEdges B, e.1 ≠ e.2 := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨choice, hchoice, rfl⟩
  exact choice.different

/-- ASS Lemma 16's graph extraction specialized to one fixed Boolean
permutation class of bad recursive choices. -/
theorem assChoice_exists_matching_or_star
    {r L : ℕ} (B : Finset (AssChoice r)) (π : Bool ≃ Bool)
    (hπ : ∀ choice ∈ B, choice.permutation = π)
    (hlarge : 8 * (L - 1) * (L - 1) < B.card) :
    (∃ a b : Fin L → Fin (r + 1),
      (∀ i, a i ≠ b i) ∧
      (∀ i, ({a i, b i} : Finset (Fin (r + 1))) ∈
        assUndirectedEdges (assChoiceDirectedEdges B)) ∧
      ∀ i j, i ≠ j →
        Disjoint ({a i, b i} : Finset (Fin (r + 1))) ({a j, b j})) ∨
      ∃ center : Fin (r + 1), ∃ leaves : Finset (Fin (r + 1)),
        center ∉ leaves ∧ leaves.card = L ∧
          ∀ leaf ∈ leaves,
            ({center, leaf} : Finset (Fin (r + 1))) ∈
              assUndirectedEdges (assChoiceDirectedEdges B) := by
  have hcard := assChoiceDirectedEdges_card_of_fixedPermutation B π hπ
  apply ass_exists_indexed_matching_or_star_of_directed
    (assChoiceDirectedEdges B) L (assChoiceDirectedEdges_loopless B)
  simpa [hcard] using hlarge

lemma assUndirectedEdge_exists_assChoice
    {r : ℕ} (B : Finset (AssChoice r))
    {e : Finset (Fin (r + 1))}
    (he : e ∈ assUndirectedEdges (assChoiceDirectedEdges B)) :
    ∃ choice ∈ B,
      assUndirectedEdge (assChoiceEndpoint choice) = e := by
  rcases Finset.mem_image.mp he with ⟨directed, hdirected, hedge⟩
  rcases Finset.mem_image.mp hdirected with ⟨choice, hchoice, hdirected⟩
  refine ⟨choice, hchoice, ?_⟩
  rw [← hedge, ← hdirected]

/-- The graph extraction lifted back from endpoint finsets to bad
ASS choices in the matching and star shapes used by Claim 3.8. -/
theorem assChoice_exists_selected_matching_or_star
    {r L : ℕ} (B : Finset (AssChoice r)) (π : Bool ≃ Bool)
    (hπ : ∀ choice ∈ B, choice.permutation = π)
    (hlarge : 8 * (L - 1) * (L - 1) < B.card) :
    (∃ selected : Fin L → AssChoice r,
      (∀ i, selected i ∈ B) ∧
      (∀ i, (selected i).permutation = π) ∧
      ∀ i j, i ≠ j →
        Disjoint ({(selected i).i, (selected i).j} :
          Finset (Fin (r + 1)))
          ({(selected j).i, (selected j).j} : Finset (Fin (r + 1)))) ∨
      ∃ center : Fin (r + 1), ∃ leaves : Finset (Fin (r + 1)),
        ∃ selected : {leaf // leaf ∈ leaves} → AssChoice r,
          center ∉ leaves ∧ leaves.card = L ∧
          (∀ leaf, selected leaf ∈ B) ∧
          (∀ leaf, (selected leaf).permutation = π) ∧
          ∀ leaf,
            ({(selected leaf).i, (selected leaf).j} :
              Finset (Fin (r + 1))) = {center, leaf.1} := by
  classical
  rcases assChoice_exists_matching_or_star B π hπ hlarge with
    hmatching | hstar
  · left
    rcases hmatching with ⟨a, b, hedge, hedgeMem, hdisjoint⟩
    have hchoiceData : ∀ i, ∃ choice ∈ B,
        assUndirectedEdge (assChoiceEndpoint choice) = {a i, b i} := by
      intro i
      exact assUndirectedEdge_exists_assChoice B (hedgeMem i)
    let selected : Fin L → AssChoice r := fun i =>
      Classical.choose (hchoiceData i)
    have hselectedMem : ∀ i, selected i ∈ B := by
      intro i
      exact (Classical.choose_spec (hchoiceData i)).1
    have hselectedEdge : ∀ i,
        ({(selected i).i, (selected i).j} : Finset (Fin (r + 1))) =
          {a i, b i} := by
      intro i
      exact (Classical.choose_spec (hchoiceData i)).2
    refine ⟨selected, hselectedMem, fun i => hπ _ (hselectedMem i), ?_⟩
    intro i j hij
    rw [hselectedEdge i, hselectedEdge j]
    exact hdisjoint i j hij
  · right
    rcases hstar with ⟨center, leaves, hcenter, hleavesCard, hleaves⟩
    have hchoiceData : ∀ leaf : {leaf // leaf ∈ leaves},
        ∃ choice ∈ B,
          assUndirectedEdge (assChoiceEndpoint choice) =
            {center, leaf.1} := by
      intro leaf
      exact assUndirectedEdge_exists_assChoice B (hleaves leaf.1 leaf.2)
    let selected : {leaf // leaf ∈ leaves} → AssChoice r := fun leaf =>
      Classical.choose (hchoiceData leaf)
    have hselectedMem : ∀ leaf, selected leaf ∈ B := by
      intro leaf
      exact (Classical.choose_spec (hchoiceData leaf)).1
    have hselectedEdge : ∀ leaf,
        ({(selected leaf).i, (selected leaf).j} : Finset (Fin (r + 1))) =
          {center, leaf.1} := by
      intro leaf
      exact (Classical.choose_spec (hchoiceData leaf)).2
    exact ⟨center, leaves, selected, hcenter, hleavesCard,
      hselectedMem, fun leaf => hπ _ (hselectedMem leaf), hselectedEdge⟩

/-- The common-center star case of ASS Claim 3.8.  Directed selected edges
are first normalized to the canonical center-to-leaf hyperplanes, after which
pairwise minimum-distance uniqueness supplies the star-stitch compatibility. -/
theorem assStar_globalPolynomial_of_selected_localMismatch
    {r d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G)
    (center : Fin (r + 1)) (leaves : Finset (Fin (r + 1)))
    (hcenter : center ∉ leaves) (hdt : d + 2 ≤ leaves.card)
    (π : Bool ≃ Bool)
    (selected : {leaf // leaf ∈ leaves} → AssChoice r)
    (hπ : ∀ leaf, (selected leaf).permutation = π)
    (hedge : ∀ leaf,
      ({(selected leaf).i, (selected leaf).j} : Finset (Fin (r + 1))) =
        {center, leaf.1})
    (p : {leaf // leaf ∈ leaves} → GroupPolynomial (Fin r) G)
    (hp : ∀ leaf, (p leaf).HasDegreeAtMost d)
    (hmismatch : ∀ leaf, cubeMismatchCount
      (fun y => f (assRestriction hr (selected leaf).i (selected leaf).j
        (selected leaf).different (selected leaf).permutation y))
      (p leaf) ≤ e)
    (hsmall : 8 * e < 2 ^ (r + 1 - d)) :
    ∃ globalPoly : GroupPolynomial (Fin (r + 1)) G,
      globalPoly.HasDegreeAtMost d ∧
      ∀ leaf : {leaf // leaf ∈ leaves},
        (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
        f (assMatchingPermutationRestrictionPoint center leaf.1 π x) ≠
          GroupPolynomial.eval globalPoly (fun z k => z k)
            (assMatchingPermutationRestrictionPoint center leaf.1 π x))).card ≤
        2 * e := by
  have orientedData : ∀ leaf : {leaf // leaf ∈ leaves},
      ∃ R : GroupPolynomial (Fin (r + 1)) G,
        R.HasDegreeAtMost d ∧
        cubeMismatchCount
            (fun x => f (assMatchingPermutationRestrictionPoint
              center leaf.1 π x)) R ≤ 2 * e ∧
        ∀ x : BooleanCube (r + 1),
          GroupPolynomial.eval R (fun z k => z k)
              (assMatchingPermutationRestrictionPoint center leaf.1 π x) =
            GroupPolynomial.eval R (fun z k => z k) x := by
    intro leaf
    have hcenterLeaf : center ≠ leaf.1 := by
      intro h
      exact hcenter (h ▸ leaf.2)
    have hiMem : (selected leaf).i = center ∨
        (selected leaf).i = leaf.1 := by
      have hi : (selected leaf).i ∈ ({center, leaf.1} :
          Finset (Fin (r + 1))) := by
        rw [← hedge leaf]
        simp
      simpa using hi
    have hjMem : (selected leaf).j = center ∨
        (selected leaf).j = leaf.1 := by
      have hj : (selected leaf).j ∈ ({center, leaf.1} :
          Finset (Fin (r + 1))) := by
        rw [← hedge leaf]
        simp
      simpa using hj
    rcases hiMem with hiCenter | hiLeaf
    · rcases hjMem with hjCenter | hjLeaf
      · exact False.elim ((selected leaf).different
          (hiCenter.trans hjCenter.symm))
      · have hm : cubeMismatchCount
            (fun y => f (assRestriction hr center leaf.1
              hcenterLeaf π y)) (p leaf) ≤ e := by
          have hm' := hmismatch leaf
          rw [hπ leaf] at hm'
          have hfun :
              (fun y => f (assRestriction hr center leaf.1
                hcenterLeaf π y)) =
                (fun y => f (assRestriction hr (selected leaf).i
                  (selected leaf).j (selected leaf).different π y)) := by
            funext y
            congr 1
            exact congrFun (assRestriction_congr_endpoints hr
              hcenterLeaf (selected leaf).different hiCenter.symm
                hjLeaf.symm π) y
          rw [hfun]
          exact hm'
        refine ⟨assExtendPolynomial leaf.1 (p leaf),
          assExtendPolynomial_hasDegreeAtMost _ _ (hp leaf), ?_, ?_⟩
        · rw [cubeMismatchCount_assMatchingPermutationRestrictionPoint
            hr f center leaf.1 hcenterLeaf π (p leaf)]
          exact Nat.mul_le_mul_left 2 hm
        · intro x
          exact eval_assExtendPolynomial_on_assMatchingPermutationRestrictionPoint
            hr center leaf.1 hcenterLeaf π (p leaf) x
    · rcases hjMem with hjCenter | hjLeaf
      · have hm : cubeMismatchCount
            (fun y => f (assRestriction hr leaf.1 center
              hcenterLeaf.symm π y)) (p leaf) ≤ e := by
          have hm' := hmismatch leaf
          rw [hπ leaf] at hm'
          have hfun :
              (fun y => f (assRestriction hr leaf.1 center
                hcenterLeaf.symm π y)) =
                (fun y => f (assRestriction hr (selected leaf).i
                  (selected leaf).j (selected leaf).different π y)) := by
            funext y
            congr 1
            exact congrFun (assRestriction_congr_endpoints hr
              hcenterLeaf.symm (selected leaf).different hiLeaf.symm
                hjCenter.symm π) y
          rw [hfun]
          exact hm'
        obtain ⟨R, hRDegree, hRCount, hRInvariant⟩ :=
          assReverseStar_exists_orientedPolynomial
            hr f center leaf.1 hcenterLeaf π (p leaf) (hp leaf)
        refine ⟨R, hRDegree, ?_, hRInvariant⟩
        rw [hRCount]
        exact Nat.mul_le_mul_left 2 hm
      · exact False.elim ((selected leaf).different
          (hiLeaf.trans hjLeaf.symm))
  let R : {leaf // leaf ∈ leaves} → GroupPolynomial (Fin (r + 1)) G :=
    fun leaf => Classical.choose (orientedData leaf)
  have hR : ∀ leaf, (R leaf).HasDegreeAtMost d := by
    intro leaf
    exact (Classical.choose_spec (orientedData leaf)).1
  have hRCount : ∀ leaf, cubeMismatchCount
      (fun x => f (assMatchingPermutationRestrictionPoint
        center leaf.1 π x)) (R leaf) ≤ 2 * e := by
    intro leaf
    exact (Classical.choose_spec (orientedData leaf)).2.1
  have hRInvariant : ∀ leaf, ∀ x : BooleanCube (r + 1),
      GroupPolynomial.eval (R leaf) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint center leaf.1 π x) =
        GroupPolynomial.eval (R leaf) (fun z k => z k) x := by
    intro leaf x
    exact (Classical.choose_spec (orientedData leaf)).2.2 x
  have hcompat : ∀ i j, i ≠ j →
      ∀ x : BooleanCube (r + 1),
        GroupPolynomial.eval (R i) (fun z k => z k)
            (assStarPermutationRestrictionPoint center {i.1, j.1} π x) =
          GroupPolynomial.eval (R j) (fun z k => z k)
            (assStarPermutationRestrictionPoint center {i.1, j.1} π x) := by
    intro i j hij x
    have hijVal : i.1 ≠ j.1 := by
      intro h
      apply hij
      exact Subtype.ext h
    have hcenterI : center ≠ i.1 := by
      intro h
      exact hcenter (h ▸ i.2)
    have hcenterJ : center ≠ j.1 := by
      intro h
      exact hcenter (h ▸ j.2)
    have hcommute : ∀ y : BooleanCube (r + 1),
        assMatchingPermutationRestrictionPoint center i.1 π
            (assMatchingPermutationRestrictionPoint center j.1 π y) =
          assMatchingPermutationRestrictionPoint center j.1 π
            (assMatchingPermutationRestrictionPoint center i.1 π y) := by
      intro y
      funext k
      by_cases hki : k = i.1
      · subst k
        simp [assMatchingPermutationRestrictionPoint, hijVal, hcenterJ]
      · by_cases hkj : k = j.1
        · subst k
          simp [assMatchingPermutationRestrictionPoint, hki, hcenterI]
        · simp [assMatchingPermutationRestrictionPoint, hki, hkj]
    have hpair := assPairwiseInvariantPolynomials_eq_of_mismatch
      hr hd f center i.1 center j.1 hcenterI hcenterJ π
        (R i) (R j) (hR i) (hR j) (hRCount i) (hRCount j)
        (hRInvariant i) (hRInvariant j) hcommute
        (show 2 * (2 * e) + 2 * (2 * e) < 2 ^ (r + 1 - d) by omega)
        x
    have hleft :
        assMatchingPermutationRestrictionPoint center i.1 π
            (assMatchingPermutationRestrictionPoint center j.1 π x) =
          assStarPermutationRestrictionPoint center {i.1, j.1} π x := by
      funext k
      by_cases hki : k = i.1
      · subst k
        simp [assMatchingPermutationRestrictionPoint,
          assStarPermutationRestrictionPoint, hijVal, hcenterJ]
      · by_cases hkj : k = j.1
        · subst k
          simp [assMatchingPermutationRestrictionPoint,
            assStarPermutationRestrictionPoint, hki]
        · simp [assMatchingPermutationRestrictionPoint,
            assStarPermutationRestrictionPoint, hki, hkj]
    have hright :
        assMatchingPermutationRestrictionPoint center j.1 π
            (assMatchingPermutationRestrictionPoint center i.1 π x) =
          assStarPermutationRestrictionPoint center {i.1, j.1} π x := by
      rw [← hleft]
      exact (hcommute x).symm
    calc
      GroupPolynomial.eval (R i) (fun z k => z k)
          (assStarPermutationRestrictionPoint center {i.1, j.1} π x) =
          GroupPolynomial.eval (R i) (fun z k => z k)
            (assMatchingPermutationRestrictionPoint center i.1 π
              (assMatchingPermutationRestrictionPoint center j.1 π x)) := by
        rw [hleft]
      _ = GroupPolynomial.eval (R j) (fun z k => z k)
          (assMatchingPermutationRestrictionPoint center j.1 π
            (assMatchingPermutationRestrictionPoint center i.1 π x)) := hpair
      _ = GroupPolynomial.eval (R j) (fun z k => z k)
          (assStarPermutationRestrictionPoint center {i.1, j.1} π x) := by
        rw [hright]
  obtain ⟨globalPoly, hglobalDegree, hglobalAgree⟩ :=
    assStar_globalPolynomial_of_pairwisePermutation_unordered
      center leaves hcenter hdt π R hR hcompat
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  intro leaf
  have hsingle : ∀ x : BooleanCube (r + 1),
      assStarPermutationRestrictionPoint center {leaf.1} π x =
        assMatchingPermutationRestrictionPoint center leaf.1 π x := by
    intro x
    funext k
    simp [assStarPermutationRestrictionPoint,
      assMatchingPermutationRestrictionPoint]
  calc
    (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
        f (assMatchingPermutationRestrictionPoint center leaf.1 π x) ≠
          GroupPolynomial.eval globalPoly (fun z k => z k)
            (assMatchingPermutationRestrictionPoint center leaf.1 π x))).card =
        cubeMismatchCount
          (fun x => f (assMatchingPermutationRestrictionPoint
            center leaf.1 π x)) (R leaf) := by
      unfold cubeMismatchCount
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hagree := hglobalAgree leaf x
      rw [hsingle x] at hagree
      rw [hagree, hRInvariant leaf x]
    _ ≤ 2 * e := hRCount leaf

/-- ASS Lemma 16, equation (14): if selected hyperplanes leave at most `u`
ambient points uncovered and the global polynomial has at most `e` errors on
each selected hyperplane, then its total ambient error is at most
`u + L * e`. -/
lemma cubeMismatchCount_le_uncovered_add_selected
    {N u e : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube N → G) (p : GroupPolynomial (Fin N) G)
    (uncovered : Finset (BooleanCube N))
    (selectedError : ι → Finset (BooleanCube N))
    (huncovered : uncovered.card ≤ u)
    (hselected : ∀ i, (selectedError i).card ≤ e)
    (hcover : ∀ x,
      f x ≠ GroupPolynomial.eval p (fun z k => z k) x →
        x ∈ uncovered ∨ ∃ i, x ∈ selectedError i) :
    cubeMismatchCount f p ≤ u + Fintype.card ι * e := by
  classical
  have hsubset :
      Finset.univ.filter (fun x : BooleanCube N =>
        f x ≠ GroupPolynomial.eval p (fun z k => z k) x) ⊆
        uncovered ∪ Finset.univ.biUnion selectedError := by
    intro x hx
    have hbad := (Finset.mem_filter.mp hx).2
    rcases hcover x hbad with hxUncovered | ⟨i, hxi⟩
    · exact Finset.mem_union_left _ hxUncovered
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩
  calc
    cubeMismatchCount f p ≤
        (uncovered ∪ Finset.univ.biUnion selectedError).card := by
      exact Finset.card_le_card hsubset
    _ ≤ uncovered.card + (Finset.univ.biUnion selectedError).card :=
      Finset.card_union_le _ _
    _ ≤ u + Fintype.card ι * e := by
      apply Nat.add_le_add huncovered
      simpa using
        (Finset.card_biUnion_le_card_mul
          (Finset.univ : Finset ι) selectedError e
          (fun i _ => hselected i))

/-- Fixing the values of a finite set of Boolean coordinates leaves exactly
one Boolean choice for every other coordinate. -/
lemma booleanCube_fixedCoordinates_card
    {N : ℕ} (B : Finset (Fin N)) (v : Fin N → Bool) :
    (Finset.univ.filter (fun x : BooleanCube N =>
      ∀ k ∈ B, x k = v k)).card = 2 ^ (N - B.card) := by
  classical
  let S : Fin N → Finset Bool := fun k =>
    if k ∈ B then {v k} else Finset.univ
  have hset :
      Finset.univ.filter (fun x : BooleanCube N =>
        ∀ k ∈ B, x k = v k) = Fintype.piFinset S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    constructor
    · intro hx k
      by_cases hk : k ∈ B
      · simp [S, hk, hx k hk]
      · simp [S, hk]
    · intro hx k hk
      simpa [S, hk] using hx k
  rw [hset, Fintype.card_piFinset]
  have hfactor : (fun k => (S k).card) =
      (fun k => if k ∈ B then 1 else 2) := by
    funext k
    by_cases hk : k ∈ B <;> simp [S, hk]
  rw [hfactor]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, one_mul]
  rw [show (Finset.univ.filter fun x : Fin N => x ∉ B) = Bᶜ by
    ext x
    simp]
  simp [Finset.card_compl]

/-- A family of Boolean equations is independent when its target coordinates
are distinct and none is used as a source.  The points failing every equation
then have the exact cardinality `2^(N-|ι|)`. -/
lemma booleanCube_independentEquationFailures_card
    {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (source target : ι → Fin N) (π : Bool ≃ Bool)
    (htarget : Function.Injective target)
    (hsource : ∀ i j, source i ≠ target j) :
    (Finset.univ.filter (fun x : BooleanCube N =>
      ∀ i, x (target i) ≠ π (x (source i)))).card =
      2 ^ (N - Fintype.card ι) := by
  classical
  let B : Finset (Fin N) := Finset.univ.image target
  let idx : ∀ k : Fin N, k ∈ B → ι := fun k hk =>
    Classical.choose (Finset.mem_image.mp hk)
  have hidx : ∀ k (hk : k ∈ B), target (idx k hk) = k := by
    intro k hk
    exact (Classical.choose_spec (Finset.mem_image.mp hk)).2
  have hsourceB : ∀ i, source i ∉ B := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _hj, hj⟩
    exact hsource i j hj.symm
  have htargetB : ∀ i, target i ∈ B := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let forward : BooleanCube N → BooleanCube N := fun x k =>
    if hk : k ∈ B then x k == π (x (source (idx k hk))) else x k
  let backward : BooleanCube N → BooleanCube N := fun y k =>
    if hk : k ∈ B then
      if y k then π (y (source (idx k hk)))
      else !π (y (source (idx k hk)))
    else y k
  have hforwardTarget : ∀ x i,
      forward x (target i) = (x (target i) == π (x (source i))) := by
    intro x i
    have hi := htargetB i
    have hidxi : idx (target i) hi = i :=
      htarget (hidx (target i) hi)
    simp [forward, hi, hidxi]
  have hbackwardTarget : ∀ y i,
      backward y (target i) =
        if y (target i) then π (y (source i))
        else !π (y (source i)) := by
    intro y i
    have hi := htargetB i
    have hidxi : idx (target i) hi = i :=
      htarget (hidx (target i) hi)
    simp [backward, hi, hidxi]
  have hbackwardSource : ∀ y i,
      backward y (source i) = y (source i) := by
    intro y i
    simp [backward, hsourceB]
  have hleft : Function.LeftInverse backward forward := by
    intro x
    funext k
    by_cases hk : k ∈ B
    · simp only [forward, backward, hk, ↓reduceDIte]
      simp only [hsourceB, ↓reduceDIte]
      cases hx : x k <;>
        cases hp : π (x (source (idx k hk))) <;> simp
    · simp [forward, backward, hk]
  have hright : Function.RightInverse backward forward := by
    intro y
    funext k
    by_cases hk : k ∈ B
    · simp only [forward, backward, hk, ↓reduceDIte]
      simp only [hsourceB, ↓reduceDIte]
      cases hy : y k <;>
        cases hp : π (y (source (idx k hk))) <;> simp
    · simp [forward, backward, hk]
  let uncovered : Finset (BooleanCube N) :=
    Finset.univ.filter (fun x => ∀ i,
      x (target i) ≠ π (x (source i)))
  let fixed : Finset (BooleanCube N) :=
    Finset.univ.filter (fun y => ∀ k ∈ B, y k = false)
  have himage : uncovered.image forward = fixed := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro k hk
      have hne := (Finset.mem_filter.mp hx).2 (idx k hk)
      have hkEq := hidx k hk
      rw [← hkEq, hforwardTarget]
      cases hxval : x (target (idx k hk)) <;>
        cases hpval : π (x (source (idx k hk))) <;> simp_all
    · intro hy
      have hyfixed := (Finset.mem_filter.mp hy).2
      apply Finset.mem_image.mpr
      refine ⟨backward y, ?_, hright y⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i
      rw [hbackwardTarget, hbackwardSource]
      have hyi := hyfixed (target i) (htargetB i)
      rw [hyi]
      cases hpval : π (y (source i)) <;> simp
  have hcardImage : (uncovered.image forward).card = uncovered.card := by
    apply Finset.card_image_iff.mpr
    intro _ _ _ _ h
    exact hleft.injective h
  have hBcard : B.card = Fintype.card ι := by
    rw [Finset.card_image_iff.mpr]
    · simp
    · intro i _ j _ hij
      exact htarget hij
  calc
    (Finset.univ.filter (fun x : BooleanCube N =>
      ∀ i, x (target i) ≠ π (x (source i)))).card = uncovered.card := rfl
    _ = fixed.card := by rw [← himage, hcardImage]
    _ = 2 ^ (N - B.card) :=
      booleanCube_fixedCoordinates_card B (fun _ => false)
    _ = 2 ^ (N - Fintype.card ι) := by rw [hBcard]

/-- Exact uncovered count for the disjoint-matching case of ASS Lemma 16. -/
lemma assMatching_uncovered_card
    {N L : ℕ} (a b : Fin L → Fin N)
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin N)) ({a j, b j}))
    (π : Bool ≃ Bool) :
    (Finset.univ.filter (fun x : BooleanCube N =>
      ∀ i, x (b i) ≠ π (x (a i)))).card = 2 ^ (N - L) := by
  have htarget : Function.Injective b := by
    intro i j hij
    have hendpoint : assMatchingEndpoint a b (Sum.inr i) =
        assMatchingEndpoint a b (Sum.inr j) := by
      simpa [assMatchingEndpoint] using hij
    have := assMatchingEndpoint_injective a b hedge hdisjoint hendpoint
    simpa using this
  have hsource : ∀ i j, a i ≠ b j := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact hedge i
    · intro haibj
      have hai : a i ∈ ({a i, b i} : Finset (Fin N)) := by simp
      have haj : a i ∈ ({a j, b j} : Finset (Fin N)) := by
        simp [haibj]
      exact (Finset.disjoint_left.mp (hdisjoint i j hij)) hai haj
  simpa using
    (booleanCube_independentEquationFailures_card a b π htarget hsource)

/-- Exact uncovered count for the common-center star case of ASS Lemma 16. -/
lemma assStar_uncovered_card
    {N : ℕ} (center : Fin N) (leaves : Finset (Fin N))
    (hcenter : center ∉ leaves) (π : Bool ≃ Bool) :
    (Finset.univ.filter (fun x : BooleanCube N =>
      ∀ leaf : {leaf // leaf ∈ leaves},
        x leaf.1 ≠ π (x center))).card = 2 ^ (N - leaves.card) := by
  have htarget : Function.Injective
      (fun leaf : {leaf // leaf ∈ leaves} => leaf.1) := by
    intro i j hij
    exact Subtype.ext hij
  have hsource : ∀ (_i j : {leaf // leaf ∈ leaves}),
      center ≠ j.1 := by
    intro _i j h
    exact hcenter (h.symm ▸ j.2)
  simpa using
    (booleanCube_independentEquationFailures_card
      (fun _ : {leaf // leaf ∈ leaves} => center)
      (fun leaf => leaf.1) π htarget hsource)

/-- The matching case of the ASS Lemma 16 contradiction: the
stitched polynomial has at most one local error budget on each selected
hyperplane, plus the exact uncovered mass. -/
theorem assMatching_globalPolynomial_with_ambientMismatch
    {r L d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (hN : 2 * L ≤ r + 1) (hdt : d + 2 ≤ L)
    (f : BooleanCube (r + 1) → G)
    (a b : Fin L → Fin (r + 1)) (hedge : ∀ i, a i ≠ b i)
    (π : Bool ≃ Bool)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin (r + 1)))
        ({a j, b j} : Finset (Fin (r + 1))))
    (p : Fin L → GroupPolynomial (Fin r) G)
    (hp : ∀ i, (p i).HasDegreeAtMost d)
    (hmismatch : ∀ i, cubeMismatchCount
      (fun y => f (assRestriction hr (a i) (b i) (hedge i) π y))
        (p i) ≤ e)
    (hsmall : 8 * e < 2 ^ (r + 1 - d)) :
    ∃ globalPoly : GroupPolynomial (Fin (r + 1)) G,
      globalPoly.HasDegreeAtMost d ∧
      cubeMismatchCount f globalPoly ≤ 2 ^ (r + 1 - L) + L * e := by
  classical
  obtain ⟨globalPoly, hglobalDegree, hglobalAgree⟩ :=
    assMatching_globalPolynomial_of_localMismatch
      hr hd hN hdt f a b hedge π hdisjoint p hp hmismatch hsmall
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  let uncovered : Finset (BooleanCube (r + 1)) :=
    Finset.univ.filter (fun x => ∀ i, x (b i) ≠ π (x (a i)))
  let selectedError : Fin L → Finset (BooleanCube (r + 1)) := fun i =>
    Finset.univ.filter (fun x => x (b i) = π (x (a i)) ∧
      f x ≠ GroupPolynomial.eval globalPoly (fun z k => z k) x)
  have huncovered : uncovered.card ≤ 2 ^ (r + 1 - L) := by
    exact le_of_eq (assMatching_uncovered_card a b hedge hdisjoint π)
  have hselected : ∀ i, (selectedError i).card ≤ e := by
    intro i
    have hlocal :
        (Finset.univ.filter (fun y : BooleanCube r =>
          f (assRestriction hr (a i) (b i) (hedge i) π y) ≠
            GroupPolynomial.eval globalPoly (fun z k => z k)
              (assRestriction hr (a i) (b i) (hedge i) π y))).card =
          cubeMismatchCount
            (fun y => f (assRestriction hr (a i) (b i) (hedge i) π y))
            (p i) := by
      unfold cubeMismatchCount
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hoverwrite :
          assMatchingPermutationRestrictionPoint (a i) (b i) π
              (assRestriction hr (a i) (b i) (hedge i) π y) =
            assRestriction hr (a i) (b i) (hedge i) π y := by
        funext k
        by_cases hkb : k = b i
        · subst k
          simp [assMatchingPermutationRestrictionPoint,
            assRestriction_apply_deleted hr (hedge i) π]
          rw [assRestriction_apply_retained hr (hedge i) π]
        · simp [assMatchingPermutationRestrictionPoint, hkb]
      have hagree := hglobalAgree i
        (assRestriction hr (a i) (b i) (hedge i) π y)
      rw [hoverwrite] at hagree
      rw [hagree,
        eval_assExtendPolynomial_on_assRestriction
          hr (a i) (b i) (hedge i) π (p i) y]
    change (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
      x (b i) = π (x (a i)) ∧
        f x ≠ GroupPolynomial.eval globalPoly (fun z k => z k) x)).card ≤ e
    rw [← assRestriction_filter_card_eq_hyperplane
      hr (a i) (b i) (hedge i) π
      (fun x => f x ≠
        GroupPolynomial.eval globalPoly (fun z k => z k) x)]
    rw [hlocal]
    exact hmismatch i
  have hcover : ∀ x : BooleanCube (r + 1),
      f x ≠ GroupPolynomial.eval globalPoly (fun z k => z k) x →
        x ∈ uncovered ∨ ∃ i, x ∈ selectedError i := by
    intro x hx
    by_cases hall : ∀ i, x (b i) ≠ π (x (a i))
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
    · push Not at hall
      rcases hall with ⟨i, hi⟩
      exact Or.inr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hi, hx⟩⟩
  simpa using (cubeMismatchCount_le_uncovered_add_selected
    (ι := Fin L) (u := 2 ^ (r + 1 - L)) (e := e)
    f globalPoly uncovered selectedError huncovered hselected hcover)

/-- The common-center star case of the ASS Lemma 16 contradiction, with the
same ambient mismatch bound as the matching case. -/
theorem assStar_globalPolynomial_with_ambientMismatch
    {r d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G)
    (center : Fin (r + 1)) (leaves : Finset (Fin (r + 1)))
    (hcenter : center ∉ leaves) (hdt : d + 2 ≤ leaves.card)
    (π : Bool ≃ Bool)
    (selected : {leaf // leaf ∈ leaves} → AssChoice r)
    (hπ : ∀ leaf, (selected leaf).permutation = π)
    (hedge : ∀ leaf,
      ({(selected leaf).i, (selected leaf).j} :
        Finset (Fin (r + 1))) = {center, leaf.1})
    (p : {leaf // leaf ∈ leaves} → GroupPolynomial (Fin r) G)
    (hp : ∀ leaf, (p leaf).HasDegreeAtMost d)
    (hmismatch : ∀ leaf, cubeMismatchCount
      (fun y => f (assRestriction hr (selected leaf).i (selected leaf).j
        (selected leaf).different (selected leaf).permutation y))
      (p leaf) ≤ e)
    (hsmall : 8 * e < 2 ^ (r + 1 - d)) :
    ∃ globalPoly : GroupPolynomial (Fin (r + 1)) G,
      globalPoly.HasDegreeAtMost d ∧
      cubeMismatchCount f globalPoly ≤
        2 ^ (r + 1 - leaves.card) + leaves.card * e := by
  classical
  obtain ⟨globalPoly, hglobalDegree, hglobalSelected⟩ :=
    assStar_globalPolynomial_of_selected_localMismatch
      hr hd f center leaves hcenter hdt π selected hπ hedge
        p hp hmismatch hsmall
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  let Leaf := {leaf // leaf ∈ leaves}
  let uncovered : Finset (BooleanCube (r + 1)) :=
    Finset.univ.filter (fun x => ∀ leaf : Leaf,
      x leaf.1 ≠ π (x center))
  let selectedError : Leaf → Finset (BooleanCube (r + 1)) := fun leaf =>
    Finset.univ.filter (fun x => x leaf.1 = π (x center) ∧
      f x ≠ GroupPolynomial.eval globalPoly (fun z k => z k) x)
  have huncovered : uncovered.card ≤ 2 ^ (r + 1 - leaves.card) := by
    exact le_of_eq (assStar_uncovered_card center leaves hcenter π)
  have hselected : ∀ leaf : Leaf, (selectedError leaf).card ≤ e := by
    intro leaf
    have hcenterLeaf : center ≠ leaf.1 := by
      intro h
      exact hcenter (h ▸ leaf.2)
    let pred : BooleanCube (r + 1) → Prop := fun x =>
      f x ≠ GroupPolynomial.eval globalPoly (fun z k => z k) x
    have hpull := hglobalSelected leaf
    have hpullFiber :=
      assMatchingPermutationRestrictionPoint_filter_card_eq_two
        hr center leaf.1 hcenterLeaf π pred
    have hlocalAmbient := assRestriction_filter_card_eq_hyperplane
      hr center leaf.1 hcenterLeaf π pred
    have htwice : 2 * (selectedError leaf).card =
        (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
          pred (assMatchingPermutationRestrictionPoint
            center leaf.1 π x))).card := by
      calc
        2 * (selectedError leaf).card =
            2 * (Finset.univ.filter (fun y : BooleanCube (r + 1) =>
              y leaf.1 = π (y center) ∧ pred y)).card := by rfl
        _ = 2 * (Finset.univ.filter (fun y : BooleanCube r =>
              pred (assRestriction hr center leaf.1
                hcenterLeaf π y))).card := by rw [hlocalAmbient]
        _ = (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
              pred (assMatchingPermutationRestrictionPoint
                center leaf.1 π x))).card := hpullFiber.symm
    change (selectedError leaf).card ≤ e
    change (Finset.univ.filter (fun x : BooleanCube (r + 1) =>
      pred (assMatchingPermutationRestrictionPoint
        center leaf.1 π x))).card ≤ 2 * e at hpull
    omega
  have hcover : ∀ x : BooleanCube (r + 1),
      f x ≠ GroupPolynomial.eval globalPoly (fun z k => z k) x →
        x ∈ uncovered ∨ ∃ leaf : Leaf, x ∈ selectedError leaf := by
    intro x hx
    by_cases hall : ∀ leaf : Leaf, x leaf.1 ≠ π (x center)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall⟩)
    · push Not at hall
      rcases hall with ⟨leaf, hleaf⟩
      exact Or.inr ⟨leaf, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hleaf, hx⟩⟩
  simpa [Leaf] using (cubeMismatchCount_le_uncovered_add_selected
    (ι := Leaf) (u := 2 ^ (r + 1 - leaves.card)) (e := e)
    f globalPoly uncovered selectedError huncovered hselected hcover)

/-- The Boolean ASS choice space has one permutation for each ordered
distinct pair of current coordinates. -/
lemma assChoice_card (r : ℕ) :
    Fintype.card (AssChoice r) = 2 * (r + 1) * r := by
  classical
  let e : AssChoice r ≃
      Σ i : Fin (r + 1), {j : Fin (r + 1) // i ≠ j} × (Bool ≃ Bool) :=
    { toFun := fun x =>
        ⟨x.i, ⟨⟨x.j, x.different⟩, x.permutation⟩⟩
      invFun := fun y =>
        ⟨y.1, y.2.1.1, y.2.1.2, y.2.2⟩
      left_inv := by
        intro x
        cases x
        rfl
      right_inv := by
        rintro ⟨i, ⟨j, π⟩⟩
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  have hsub :
      ∀ i : Fin (r + 1),
        Fintype.card {j : Fin (r + 1) // i ≠ j} = r := by
    intro i
    rw [Fintype.card_subtype]
    rw [Finset.filter_ne]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hequiv : Fintype.card (Bool ≃ Bool) = 2 := by
    rw [Fintype.card_equiv (Equiv.refl Bool)]
    norm_num
  simp [hsub, hequiv]
  ring

/-- Pigeonholing the two Boolean alphabet permutations in ASS Lemma 16. -/
lemma assChoice_exists_large_fixedPermutation
    {r t : ℕ} (B : Finset (AssChoice r))
    (hlarge : 2 * t < B.card) :
    ∃ π : Bool ≃ Bool,
      t < (B.filter (fun choice => choice.permutation = π)).card := by
  classical
  by_contra h
  push Not at h
  let fibers : (Bool ≃ Bool) → Finset (AssChoice r) := fun π =>
    B.filter (fun choice => choice.permutation = π)
  have hsubset : B ⊆
      (Finset.univ : Finset (Bool ≃ Bool)).biUnion fibers := by
    intro choice hchoice
    apply Finset.mem_biUnion.mpr
    refine ⟨choice.permutation, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hchoice, rfl⟩
  have hfibers :
      ((Finset.univ : Finset (Bool ≃ Bool)).biUnion fibers).card ≤
        Fintype.card (Bool ≃ Bool) * t :=
    Finset.card_biUnion_le_card_mul
      (Finset.univ : Finset (Bool ≃ Bool)) fibers t
      (fun π _ => h π)
  have hpermutations : Fintype.card (Bool ≃ Bool) = 2 := by
    rw [Fintype.card_equiv (Equiv.refl Bool)]
    norm_num
  have hBcard : B.card ≤ 2 * t := by
    calc
      B.card ≤ ((Finset.univ : Finset (Bool ≃ Bool)).biUnion fibers).card :=
        Finset.card_le_card hsubset
      _ ≤ Fintype.card (Bool ≃ Bool) * t := hfibers
      _ = 2 * t := by rw [hpermutations]
  omega

/-- The exact finite event that one ASS recursive restriction is within the
natural mismatch budget `e` of a degree-`d` cube polynomial. -/
noncomputable def assCloseChoices
    {r d e : ℕ} (hr : 0 < r) {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G) : Finset (AssChoice r) := by
  classical
  exact Finset.univ.filter (fun choice =>
    ∃ p : GroupPolynomial (Fin r) G,
      p.HasDegreeAtMost d ∧
      cubeMismatchCount
        (fun y => f (assRestriction hr choice.i choice.j
          choice.different choice.permutation y)) p ≤ e)

/-- Natural-count contrapositive of ASS Lemma 16.  Many close recursive
restrictions force one ambient degree-`d` polynomial within the paper's
coverage/error bound. -/
theorem ass_exists_globalPolynomial_of_many_closeRestrictions
    {r L d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (hN : 2 * L ≤ r + 1) (hdt : d + 2 ≤ L)
    (f : BooleanCube (r + 1) → G)
    (hsmall : 8 * e < 2 ^ (r + 1 - d))
    (hlarge : 16 * (L - 1) * (L - 1) <
      (assCloseChoices hr (d := d) (e := e) f).card) :
    ∃ globalPoly : GroupPolynomial (Fin (r + 1)) G,
      globalPoly.HasDegreeAtMost d ∧
      cubeMismatchCount f globalPoly ≤ 2 ^ (r + 1 - L) + L * e := by
  classical
  let B := assCloseChoices hr (d := d) (e := e) f
  obtain ⟨π, hπlarge⟩ := assChoice_exists_large_fixedPermutation
    B (t := 8 * (L - 1) * (L - 1)) (by
      have heq : 2 * (8 * (L - 1) * (L - 1)) =
          16 * (L - 1) * (L - 1) := by ring
      rw [heq]
      simpa [B] using hlarge)
  let Bπ : Finset (AssChoice r) :=
    B.filter (fun choice => choice.permutation = π)
  have hBπlarge : 8 * (L - 1) * (L - 1) < Bπ.card := hπlarge
  have hBπperm : ∀ choice ∈ Bπ, choice.permutation = π := by
    intro choice hchoice
    exact (Finset.mem_filter.mp hchoice).2
  have hwitness : ∀ choice : {choice // choice ∈ Bπ},
      ∃ p : GroupPolynomial (Fin r) G,
        p.HasDegreeAtMost d ∧
        cubeMismatchCount
          (fun y => f (assRestriction hr choice.1.i choice.1.j
            choice.1.different choice.1.permutation y)) p ≤ e := by
    intro choice
    have hchoiceB : choice.1 ∈ B :=
      (Finset.mem_filter.mp choice.2).1
    simpa [B, assCloseChoices] using (Finset.mem_filter.mp hchoiceB).2
  choose localPoly hlocalPoly using hwitness
  rcases assChoice_exists_selected_matching_or_star
      Bπ π hBπperm hBπlarge with hmatching | hstar
  · rcases hmatching with
      ⟨selected, hselectedMem, hselectedPermutation, hdisjoint⟩
    let p : Fin L → GroupPolynomial (Fin r) G := fun i =>
      localPoly ⟨selected i, hselectedMem i⟩
    have hp : ∀ i, (p i).HasDegreeAtMost d := by
      intro i
      exact (hlocalPoly ⟨selected i, hselectedMem i⟩).1
    have hmismatch : ∀ i, cubeMismatchCount
        (fun y => f (assRestriction hr (selected i).i (selected i).j
          (selected i).different π y)) (p i) ≤ e := by
      intro i
      have hm := (hlocalPoly ⟨selected i, hselectedMem i⟩).2
      simpa [hselectedPermutation i] using hm
    exact assMatching_globalPolynomial_with_ambientMismatch
      hr hd hN hdt f (fun i => (selected i).i)
        (fun i => (selected i).j) (fun i => (selected i).different)
        π hdisjoint p hp hmismatch hsmall
  · rcases hstar with
      ⟨center, leaves, selected, hcenter, hleavesCard,
        hselectedMem, hselectedPermutation, hedge⟩
    let p : {leaf // leaf ∈ leaves} → GroupPolynomial (Fin r) G := fun leaf =>
      localPoly ⟨selected leaf, hselectedMem leaf⟩
    have hp : ∀ leaf, (p leaf).HasDegreeAtMost d := by
      intro leaf
      exact (hlocalPoly ⟨selected leaf, hselectedMem leaf⟩).1
    have hmismatch : ∀ leaf, cubeMismatchCount
        (fun y => f (assRestriction hr (selected leaf).i (selected leaf).j
          (selected leaf).different (selected leaf).permutation y))
        (p leaf) ≤ e := by
      intro leaf
      exact (hlocalPoly ⟨selected leaf, hselectedMem leaf⟩).2
    have hdtLeaves : d + 2 ≤ leaves.card := by
      rw [hleavesCard]
      exact hdt
    obtain ⟨globalPoly, hglobalDegree, hglobalMismatch⟩ :=
      assStar_globalPolynomial_with_ambientMismatch
        hr hd f center leaves hcenter hdtLeaves π selected
          hselectedPermutation hedge p hp hmismatch hsmall
    refine ⟨globalPoly, hglobalDegree, ?_⟩
    simpa [hleavesCard] using hglobalMismatch

/-- Cardinal form of ASS Lemma 16: if the ambient function is farther than
the matching/star coverage bound from every degree-`d` polynomial, only
`16(L-1)^2` recursive choices can have local mismatch at most `e`. -/
theorem assCloseChoices_card_le_of_ambientMismatch
    {r L d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (hN : 2 * L ≤ r + 1) (hdt : d + 2 ≤ L)
    (f : BooleanCube (r + 1) → G)
    (hsmall : 8 * e < 2 ^ (r + 1 - d))
    (hfar : ∀ p : GroupPolynomial (Fin (r + 1)) G,
      p.HasDegreeAtMost d →
        2 ^ (r + 1 - L) + L * e < cubeMismatchCount f p) :
    (assCloseChoices hr (d := d) (e := e) f).card ≤
      16 * (L - 1) * (L - 1) := by
  by_contra hcard
  have hlarge : 16 * (L - 1) * (L - 1) <
      (assCloseChoices hr (d := d) (e := e) f).card := by omega
  obtain ⟨globalPoly, hglobalDegree, hglobalMismatch⟩ :=
    ass_exists_globalPolynomial_of_many_closeRestrictions
      hr hd hN hdt f hsmall hlarge
  exact (not_lt_of_ge hglobalMismatch) (hfar globalPoly hglobalDegree)

/-- The paper's `k^2` bound, written from the matching/star size relation
`4L ≤ k`. -/
theorem assCloseChoices_card_le_square
    {r L k d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (hN : 2 * L ≤ r + 1) (hdt : d + 2 ≤ L) (hLk : 4 * L ≤ k)
    (f : BooleanCube (r + 1) → G)
    (hsmall : 8 * e < 2 ^ (r + 1 - d))
    (hfar : ∀ p : GroupPolynomial (Fin (r + 1)) G,
      p.HasDegreeAtMost d →
        2 ^ (r + 1 - L) + L * e < cubeMismatchCount f p) :
    (assCloseChoices hr (d := d) (e := e) f).card ≤ k ^ 2 := by
  have hcard := assCloseChoices_card_le_of_ambientMismatch
    hr hd hN hdt f hsmall hfar
  calc
    (assCloseChoices hr (d := d) (e := e) f).card ≤
        16 * (L - 1) * (L - 1) := hcard
    _ ≤ 16 * L * L := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.sub_le L 1))
        (Nat.sub_le L 1)
    _ = (4 * L) * (4 * L) := by ring
    _ ≤ k * k := Nat.mul_le_mul hLk hLk
    _ = k ^ 2 := by ring

/-- A normalized local distance bound produces a member of the
natural-count close-choice carrier by choosing a closest polynomial and
clearing the cube cardinality. -/
lemma assChoice_mem_assCloseChoices_of_cubeDegreeDistance_le
    {r d e : ℕ} (hr : 0 < r) {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G) (choice : AssChoice r)
    (hlocal : cubeDegreeDistance (d := d)
      (fun y => f (assRestriction hr choice.i choice.j
        choice.different choice.permutation y)) ≤
      (e : ℝ) / (2 ^ r : ℝ)) :
    choice ∈ assCloseChoices hr (d := d) (e := e) f := by
  classical
  let localF : BooleanCube r → G := fun y =>
    f (assRestriction hr choice.i choice.j
      choice.different choice.permutation y)
  obtain ⟨p, hp, hpmin⟩ := cube_exists_closestPolynomial (d := d) localF
  have hdistance := cube_closestPolynomial_distance_eq localF p hpmin
  have hfraction :
      (cubeMismatchCount localF p : ℝ) / (2 ^ r : ℝ) =
        cubeDegreeDistance (d := d) localF := by
    simpa [booleanCube_card] using hdistance
  have hfractionLe :
      (cubeMismatchCount localF p : ℝ) / (2 ^ r : ℝ) ≤
        (e : ℝ) / (2 ^ r : ℝ) := by
    rw [hfraction]
    exact hlocal
  have hcountReal : (cubeMismatchCount localF p : ℝ) ≤ e :=
    (div_le_div_iff_of_pos_right (show (0 : ℝ) < 2 ^ r by positivity)).mp
      hfractionLe
  have hcount : cubeMismatchCount localF p ≤ e := by
    exact_mod_cast hcountReal
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ choice, p, hp, ?_⟩
  simpa [localF, assCloseChoices] using hcount

/-- If normalized cube distance is larger than `E / 2^n`, every
degree-`d` polynomial has more than `E` mismatch points. -/
lemma cubeMismatchCount_gt_of_cubeDegreeDistance_gt
    {n d E : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G) (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d)
    (hfar : (E : ℝ) / (2 ^ n : ℝ) < cubeDegreeDistance (d := d) f) :
    E < cubeMismatchCount f p := by
  classical
  have hcountLe : cubeMismatchCount f p ≤ Fintype.card (BooleanCube n) := by
    simpa [cubeMismatchCount] using
      (Finset.card_filter_le
        (s := (Finset.univ : Finset (BooleanCube n)))
        (p := fun x =>
          f x ≠ GroupPolynomial.eval p (fun b k => b k) x))
  have hmem : cubeMismatchCount f p ∈ cubeDistanceCounts d f := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), p, hp, rfl⟩
  have hminLe :
      (cubeDistanceCounts d f).min' (cubeDistanceCounts_nonempty f) ≤
        cubeMismatchCount f p :=
    Finset.min'_le _ _ hmem
  have hfarCount : E <
      (cubeDistanceCounts d f).min' (cubeDistanceCounts_nonempty f) := by
    unfold cubeDegreeDistance at hfar
    dsimp at hfar
    rw [booleanCube_card] at hfar
    norm_num at hfar
    have hcast : (E : ℝ) <
        ((cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) : ℝ) :=
      (div_lt_div_iff_of_pos_right
        (show (0 : ℝ) < 2 ^ n by positivity)).mp hfar
    exact_mod_cast hcast
  exact hfarCount.trans_le hminLe

/-- ASS Lemma 16 in its exact finite-probability form.  If the ambient
function is farther than the matching/star bound, the probability that a
uniform recursive restriction has normalized degree distance at most
`e / 2^r` is at most the paper's `k^2 / (2(r+1)r)`. -/
theorem ass_oneStep_close_eventProb_le
    {r L k d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (hN : 2 * L ≤ r + 1) (hdt : d + 2 ≤ L) (hLk : 4 * L ≤ k)
    (f : BooleanCube (r + 1) → G)
    (hsmall : 8 * e < 2 ^ (r + 1 - d))
    (hambient :
      ((2 ^ (r + 1 - L) + L * e : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ) <
        cubeDegreeDistance (d := d) f) :
    Probability.eventProb (fun choice : AssChoice r =>
      cubeDegreeDistance (d := d)
        (fun y => f (assRestriction hr choice.i choice.j
          choice.different choice.permutation y)) ≤
      (e : ℝ) / (2 ^ r : ℝ)) ≤
      (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ) := by
  classical
  let B := assCloseChoices hr (d := d) (e := e) f
  have hfar : ∀ p : GroupPolynomial (Fin (r + 1)) G,
      p.HasDegreeAtMost d →
        2 ^ (r + 1 - L) + L * e < cubeMismatchCount f p := by
    intro p hp
    exact cubeMismatchCount_gt_of_cubeDegreeDistance_gt f p hp hambient
  have hcard : B.card ≤ k ^ 2 := by
    simpa [B] using assCloseChoices_card_le_square
      hr hd hN hdt hLk f hsmall hfar
  calc
    Probability.eventProb (fun choice : AssChoice r =>
        cubeDegreeDistance (d := d)
          (fun y => f (assRestriction hr choice.i choice.j
            choice.different choice.permutation y)) ≤
        (e : ℝ) / (2 ^ r : ℝ)) ≤
        Probability.eventProb (fun choice : AssChoice r => choice ∈ B) := by
      apply Probability.eventProb_mono
      intro choice hchoice
      simpa [B] using
        assChoice_mem_assCloseChoices_of_cubeDegreeDistance_le
          hr f choice hchoice
    _ = (B.card : ℝ) / (Fintype.card (AssChoice r) : ℝ) := by
      rw [Probability.eventProb_eq_filter_card_div]
      rw [Finset.filter_congr_decidable]
      simp
    _ ≤ (k ^ 2 : ℝ) / (Fintype.card (AssChoice r) : ℝ) := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast hcard
      · positivity
    _ = (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ) := by
      rw [assChoice_card]

/-- Complementary survival form of `ass_oneStep_close_eventProb_le`, used
when composing ASS restrictions down to the terminal exhaustive test. -/
theorem ass_oneStep_far_eventProb_ge
    {r L k d e : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    {G : Type*} [AddCommGroup G]
    (hN : 2 * L ≤ r + 1) (hdt : d + 2 ≤ L) (hLk : 4 * L ≤ k)
    (f : BooleanCube (r + 1) → G)
    (hsmall : 8 * e < 2 ^ (r + 1 - d))
    (hambient :
      ((2 ^ (r + 1 - L) + L * e : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ) <
        cubeDegreeDistance (d := d) f) :
    1 - (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ) ≤
      Probability.eventProb (fun choice : AssChoice r =>
        (e : ℝ) / (2 ^ r : ℝ) <
          cubeDegreeDistance (d := d)
            (fun y => f (assRestriction hr choice.i choice.j
              choice.different choice.permutation y))) := by
  classical
  let Close : AssChoice r → Prop := fun choice =>
    cubeDegreeDistance (d := d)
      (fun y => f (assRestriction hr choice.i choice.j
        choice.different choice.permutation y)) ≤
      (e : ℝ) / (2 ^ r : ℝ)
  have hcardpos : 0 < Fintype.card (AssChoice r) := by
    rw [assChoice_card]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos r)) hr
  let _ : Nonempty (AssChoice r) := Fintype.card_pos_iff.mp hcardpos
  have hclose : Probability.eventProb Close ≤
      (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ) := by
    simpa [Close] using ass_oneStep_close_eventProb_le
      hr hd hN hdt hLk f hsmall hambient
  have hcomplement := Probability.eventProb_not_eq_one_sub Close
  calc
    1 - (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ) ≤
        1 - Probability.eventProb Close := by linarith
    _ = Probability.eventProb (fun choice : AssChoice r =>
        (e : ℝ) / (2 ^ r : ℝ) <
          cubeDegreeDistance (d := d)
            (fun y => f (assRestriction hr choice.i choice.j
              choice.different choice.permutation y))) := by
      rw [← hcomplement]
      congr 1
      funext choice
      simp [Close]

/-! ### ASS high/middle/low recursion -/

/-- The fixed low-distance threshold used throughout the ASS recursion when
the terminal dimension is `k`. -/
noncomputable def assLowDistanceThreshold (k : ℕ) : ℝ :=
  1 / (2 ^ k : ℝ)

/-- The fixed ambient high-distance threshold obtained from Lemma 16 with
`e_r = 2^(r-k)`. -/
noncomputable def assHighDistanceThreshold (k L : ℕ) : ℝ :=
  ((2 ^ (k + 1 - L) + L : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ)

/-- When the ASS terminal dimension is at least four times the radius
parameter, the exact high threshold is bounded by the simpler power-of-two
threshold with exponent `L - 1`. -/
theorem assHighDistanceThreshold_le_lowDistanceThreshold_pred
    {k L : ℕ} (hL : 1 ≤ L) (hfour : 4 * L ≤ k) :
    assHighDistanceThreshold k L ≤ assLowDistanceThreshold (L - 1) := by
  have hexp : L ≤ k + 1 - L := by omega
  have hLpow : L ≤ 2 ^ (k + 1 - L) := by
    calc
      L ≤ 2 ^ L := by
        induction L with
        | zero => simp
        | succ L ih =>
            rw [pow_succ]
            have hone : 1 ≤ 2 ^ L := Nat.one_le_two_pow
            omega
      _ ≤ 2 ^ (k + 1 - L) :=
        Nat.pow_le_pow_right (by decide) hexp
  have hnum :
      2 ^ (k + 1 - L) + L ≤ 2 ^ (k + 2 - L) := by
    calc
      2 ^ (k + 1 - L) + L ≤
          2 ^ (k + 1 - L) + 2 ^ (k + 1 - L) := by omega
      _ = 2 ^ (k + 2 - L) := by
        rw [show k + 2 - L = (k + 1 - L) + 1 by omega, pow_succ]
        omega
  rw [assHighDistanceThreshold, assLowDistanceThreshold]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (k + 1))).2
  calc
    ((2 ^ (k + 1 - L) + L : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (k + 2 - L) := by exact_mod_cast hnum
    _ = (1 / (2 : ℝ) ^ (L - 1)) * (2 : ℝ) ^ (k + 1) := by
      rw [show k + 1 = (L - 1) + (k + 2 - L) by omega, pow_add]
      field_simp

/-- The one-step survival factor in ASS23 Theorem 3.3. -/
noncomputable def assStepSurvivalFactor (k r : ℕ) : ℝ :=
  1 - (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ)

theorem ass_scaledLowDistanceThreshold {k r : ℕ} (hkr : k ≤ r) :
    ((2 ^ (r - k) : ℕ) : ℝ) / (2 ^ r : ℝ) =
      assLowDistanceThreshold k := by
  rw [assLowDistanceThreshold]
  apply (div_eq_iff (by positivity : (2 ^ r : ℝ) ≠ 0)).2
  rw [one_div, inv_mul_eq_div]
  apply (eq_div_iff (by positivity : (2 ^ k : ℝ) ≠ 0)).2
  exact_mod_cast Nat.pow_sub_mul_pow 2 hkr

theorem ass_scaledHighDistanceThreshold {k L r : ℕ}
    (hL : L ≤ k + 1) (hkr : k ≤ r) :
    ((2 ^ (r + 1 - L) + L * 2 ^ (r - k) : ℕ) : ℝ) /
        (2 ^ (r + 1) : ℝ) = assHighDistanceThreshold k L := by
  have hexpL : r + 1 - L = (r - k) + (k + 1 - L) := by omega
  have hexp : r + 1 = (r - k) + (k + 1) := by omega
  rw [hexpL, hexp, pow_add, pow_add]
  push_cast
  rw [show
      (2 : ℝ) ^ (r - k) * (2 : ℝ) ^ (k + 1 - L) +
          (L : ℝ) * (2 : ℝ) ^ (r - k) =
        (2 : ℝ) ^ (r - k) *
          ((2 : ℝ) ^ (k + 1 - L) + (L : ℝ)) by ring]
  rw [mul_div_mul_left _ _ (by positivity :
    (2 : ℝ) ^ (r - k) ≠ 0)]
  simp [assHighDistanceThreshold]

theorem ass_scaledError_small {k r d : ℕ}
    (hkd : d + 3 ≤ k) (hkr : k ≤ r) :
    8 * 2 ^ (r - k) < 2 ^ (r + 1 - d) := by
  have hdr : d ≤ r + 1 := by omega
  rw [show r + 1 - d = (r - k) + (k + 1 - d) by omega, pow_add]
  have hpow : 8 < 2 ^ (k + 1 - d) := by
    have : 4 ≤ k + 1 - d := by omega
    calc
      8 < 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 1 - d) := Nat.pow_le_pow_right (by decide) this
  nlinarith [show 0 < 2 ^ (r - k) by positivity]

/-- ASS23 Lemma 3.2 with the paper's fixed high and low thresholds.  A high
state at dimension `r+1` avoids a direct jump to the low region with the
paper's one-step survival probability. -/
theorem ass_oneStep_not_low_eventProb_ge
    {k L r d : ℕ} (hk : 0 < k) (hd : 1 ≤ d)
    (hN : 2 * L ≤ k + 1) (hdt : d + 2 ≤ L) (hLk : 4 * L ≤ k)
    (hkd : d + 3 ≤ k) (hkr : k ≤ r)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (r + 1) → G)
    (hhigh : assHighDistanceThreshold k L <
      cubeDegreeDistance (d := d) f) :
    assStepSurvivalFactor k r ≤
      Probability.eventProb (fun choice : AssChoice r =>
        assLowDistanceThreshold k <
          cubeDegreeDistance (d := d)
            (fun y => f (assRestriction (lt_of_lt_of_le hk hkr)
              choice.i choice.j choice.different choice.permutation y))) := by
  have hr : 0 < r := lt_of_lt_of_le hk hkr
  have hN' : 2 * L ≤ r + 1 := hN.trans (by omega)
  have hsmall : 8 * 2 ^ (r - k) < 2 ^ (r + 1 - d) :=
    ass_scaledError_small hkd hkr
  have hL : L ≤ k + 1 := by omega
  have hambient :
      ((2 ^ (r + 1 - L) + L * 2 ^ (r - k) : ℕ) : ℝ) /
          (2 ^ (r + 1) : ℝ) <
        cubeDegreeDistance (d := d) f := by
    rw [ass_scaledHighDistanceThreshold hL hkr]
    exact hhigh
  have h := ass_oneStep_far_eventProb_ge
    hr hd hN' hdt hLk f hsmall hambient
  rw [ass_scaledLowDistanceThreshold hkr] at h
  simpa [assStepSurvivalFactor] using h

/-- The seed space of `t` recursive ASS steps from `BooleanCube (k + t)` down to
`BooleanCube k`: one `AssChoice` per dimension, the head acting on the top cube
`BooleanCube (k + t)`. -/
def AssSeed (k t : ℕ) : Type :=
  match t with
  | 0 => Unit
  | t + 1 => AssChoice (k + t) × AssSeed k t

instance assSeedFintype (k t : ℕ) : Fintype (AssSeed k t) := by
  induction t with
  | zero =>
      change Fintype Unit
      infer_instance
  | succ t iht =>
      change Fintype (AssChoice (k + t) × AssSeed k t)
      letI : Fintype (AssSeed k t) := iht
      infer_instance

theorem assSeed_nonempty {k t : ℕ} (hk : 0 < k) :
    Nonempty (AssSeed k t) := by
  induction t with
  | zero =>
      exact ⟨()⟩
  | succ t iht =>
      let i : Fin (k + t + 1) := ⟨0, by omega⟩
      let j : Fin (k + t + 1) := ⟨1, by omega⟩
      let choice : AssChoice (k + t) :=
        { i := i
          j := j
          different := by simp [i, j]
          permutation := Equiv.refl Bool }
      exact ⟨(choice, Classical.choice iht)⟩

/-- Along an ASS seed, every high-distance state avoids a direct transition
to the low-distance region.  Once the path reaches the middle region, the
remaining tail is deliberately left unconstrained. -/
def assPathAvoidsHighToLow {G : Type*} [AddCommGroup G]
    {k : ℕ} (hk : 0 < k) (L d : ℕ) :
    ∀ t, (BooleanCube (k + t) → G) → AssSeed k t → Prop
  | 0, _f, _seed => True
  | t + 1, f, seed =>
      let g : BooleanCube (k + t) → G := fun y =>
        f (assRestriction (Nat.add_pos_left hk t)
          seed.1.i seed.1.j seed.1.different seed.1.permutation y)
      if assHighDistanceThreshold k L <
          cubeDegreeDistance (d := d) f then
        assLowDistanceThreshold k < cubeDegreeDistance (d := d) g ∧
          assPathAvoidsHighToLow hk L d t g seed.2
      else True

/-- Product of the ASS one-step survival factors from dimension `k+t` down
to the terminal dimension `k`. -/
noncomputable def assPathSurvivalFactor (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
      assStepSurvivalFactor k (k + t) * assPathSurvivalFactor k t

theorem assStepSurvivalFactor_ge_half {k r : ℕ}
    (hk : 0 < k) (hkr : k ≤ r) :
    (1 / 2 : ℝ) ≤ assStepSurvivalFactor k r := by
  have hr : 0 < r := lt_of_lt_of_le hk hkr
  have hden : (0 : ℝ) < ((2 * (r + 1) * r : ℕ) : ℝ) := by positivity
  have hsq : k ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hkr 2
  have hsqR : (k : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by exact_mod_cast hsq
  have hq : (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hden).2
    push_cast
    nlinarith
  rw [assStepSurvivalFactor]
  linarith

theorem assPathSurvivalFactor_pos {k t : ℕ} (hk : 0 < k) :
    0 < assPathSurvivalFactor k t := by
  induction t with
  | zero => simp [assPathSurvivalFactor]
  | succ t iht =>
      rw [assPathSurvivalFactor]
      exact mul_pos (lt_of_lt_of_le (by norm_num)
        (assStepSurvivalFactor_ge_half hk (Nat.le_add_right k t))) iht

theorem assPathSurvivalFactor_le_one {k t : ℕ} (hk : 0 < k) :
    assPathSurvivalFactor k t ≤ 1 := by
  induction t with
  | zero => simp [assPathSurvivalFactor]
  | succ t iht =>
      rw [assPathSurvivalFactor]
      have hstep_le : assStepSurvivalFactor k (k + t) ≤ 1 := by
        rw [assStepSurvivalFactor]
        have : 0 ≤ (k ^ 2 : ℝ) /
            ((2 * (k + t + 1) * (k + t) : ℕ) : ℝ) := by positivity
        linarith
      calc
        assStepSurvivalFactor k (k + t) * assPathSurvivalFactor k t ≤ 1 * 1 :=
          mul_le_mul hstep_le iht (assPathSurvivalFactor_pos hk).le (by norm_num)
        _ = 1 := by norm_num

/-- The elementary convexity estimate used in ASS23 Theorem 3.3 to control
the product of one-step survival factors. -/
lemma four_rpow_neg_le_one_sub_of_le_half {z : ℝ}
    (hz0 : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    (4 : ℝ) ^ (-z) ≤ 1 - z := by
  have hc : ConvexOn ℝ Set.univ (fun y : ℝ => (4 : ℝ) ^ y) :=
    convexOn_rpow_left (by positivity)
  rcases hc with ⟨_hset, hconv⟩
  have h := hconv
    (x := (0 : ℝ)) (by simp)
    (y := (-1 / 2 : ℝ)) (by simp)
    (a := 1 - 2 * z) (b := 2 * z)
    (by linarith) (by positivity) (by ring)
  have hhalf : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by norm_num)]
    have hsqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hsqrt]
    norm_num
  calc
    (4 : ℝ) ^ (-z) =
        (4 : ℝ) ^ ((1 - 2 * z) • (0 : ℝ) + (2 * z) • (-1 / 2 : ℝ)) := by
      congr 1
      simp only [smul_eq_mul]
      ring
    _ ≤ (1 - 2 * z) • (4 : ℝ) ^ (0 : ℝ) +
        (2 * z) • (4 : ℝ) ^ (-1 / 2 : ℝ) := h
    _ = 1 - z := by
      rw [Real.rpow_zero, hhalf]
      simp only [smul_eq_mul]
      ring

/-- The exponent accumulated by the ASS23 survival product.  Its summands
are the one-step jump-loss terms before applying `4 ^ (-·)`. -/
noncomputable def assPathSurvivalLoss (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      (k ^ 2 : ℝ) / ((2 * (k + t + 1) * (k + t) : ℕ) : ℝ) +
        assPathSurvivalLoss k t

/-- The reciprocal sum in the ASS23 survival exponent telescopes exactly. -/
lemma assPathSurvivalLoss_eq_telescope {k t : ℕ} (hk : 0 < k) :
    assPathSurvivalLoss k t =
      (k ^ 2 : ℝ) / 2 *
        (1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ)) := by
  induction t with
  | zero => simp [assPathSurvivalLoss]
  | succ t iht =>
      rw [assPathSurvivalLoss, iht]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hktR : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by positivity
      have hktsR : (0 : ℝ) < ((k + t + 1 : ℕ) : ℝ) := by positivity
      push_cast
      field_simp
      ring

/-- The complete ASS23 survival loss is at most `k/2`, uniformly in the
ambient path length. -/
lemma assPathSurvivalLoss_le_half {k t : ℕ} (hk : 0 < k) :
    assPathSurvivalLoss k t ≤ (k : ℝ) / 2 := by
  rw [assPathSurvivalLoss_eq_telescope hk]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkt : 0 ≤ (1 / ((k + t : ℕ) : ℝ)) := by positivity
  calc
    (k ^ 2 : ℝ) / 2 *
          (1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ)) ≤
        (k ^ 2 : ℝ) / 2 * (1 / (k : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (k : ℝ) / 2 := by
      field_simp

/-- Each ASS23 one-step factor dominates its exponential majorant. -/
lemma four_rpow_neg_stepLoss_le_assStepSurvivalFactor
    {k r : ℕ} (hk : 0 < k) (hkr : k ≤ r) :
    (4 : ℝ) ^ (-((k ^ 2 : ℝ) /
        ((2 * (r + 1) * r : ℕ) : ℝ))) ≤
      assStepSurvivalFactor k r := by
  let z : ℝ := (k ^ 2 : ℝ) / ((2 * (r + 1) * r : ℕ) : ℝ)
  have hz0 : 0 ≤ z := by
    dsimp [z]
    positivity
  have hstep := assStepSurvivalFactor_ge_half hk hkr
  have hzhalf : z ≤ 1 / 2 := by
    dsimp [z]
    rw [assStepSurvivalFactor] at hstep
    linarith
  simpa [z, assStepSurvivalFactor] using
    four_rpow_neg_le_one_sub_of_le_half hz0 hzhalf

/-- Multiplying the one-step convexity estimates gives the paper's
finite-product lower bound. -/
lemma four_rpow_neg_assPathSurvivalLoss_le
    {k t : ℕ} (hk : 0 < k) :
    (4 : ℝ) ^ (-assPathSurvivalLoss k t) ≤
      assPathSurvivalFactor k t := by
  induction t with
  | zero => simp [assPathSurvivalLoss, assPathSurvivalFactor]
  | succ t iht =>
      rw [assPathSurvivalLoss, assPathSurvivalFactor]
      rw [neg_add, Real.rpow_add (by norm_num)]
      have hstep := four_rpow_neg_stepLoss_le_assStepSurvivalFactor
        hk (Nat.le_add_right k t)
      have htail0 : 0 ≤ (4 : ℝ) ^ (-assPathSurvivalLoss k t) :=
        Real.rpow_nonneg (by norm_num) _
      have hfactor0 : 0 ≤ assStepSurvivalFactor k (k + t) :=
        le_trans (by norm_num) (assStepSurvivalFactor_ge_half hk
          (Nat.le_add_right k t))
      exact mul_le_mul hstep iht htail0 hfactor0

lemma two_pow_inv_eq_four_rpow_neg_half (k : ℕ) :
    1 / (2 : ℝ) ^ k = (4 : ℝ) ^ (-(k : ℝ) / 2) := by
  symm
  calc
    (4 : ℝ) ^ (-(k : ℝ) / 2) =
        ((2 : ℝ) ^ (2 : ℕ)) ^ (-(k : ℝ) / 2) := by norm_num
    _ = (2 : ℝ) ^ ((2 : ℝ) * (-(k : ℝ) / 2)) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul (by positivity) (2 : ℝ) (-(k : ℝ) / 2)).symm
    _ = (2 : ℝ) ^ (-(k : ℝ)) := by
      congr 1
      ring
    _ = ((2 : ℝ) ^ (k : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
    _ = ((2 : ℝ) ^ k)⁻¹ := by rw [Real.rpow_natCast]
    _ = 1 / (2 : ℝ) ^ k := by rw [one_div]

/-- ASS23 Theorem 3.3's dimension-independent survival bound.  Although
the recursive path may be arbitrarily long, its survival probability loses
only the terminal-dimension factor `2^(-k)`. -/
theorem assPathSurvivalFactor_ge_inv_two_pow {k t : ℕ} (hk : 0 < k) :
    1 / (2 : ℝ) ^ k ≤ assPathSurvivalFactor k t := by
  calc
    1 / (2 : ℝ) ^ k = (4 : ℝ) ^ (-(k : ℝ) / 2) :=
      two_pow_inv_eq_four_rpow_neg_half k
    _ ≤ (4 : ℝ) ^ (-assPathSurvivalLoss k t) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [assPathSurvivalLoss_le_half (t := t) hk]
    _ ≤ assPathSurvivalFactor k t :=
      four_rpow_neg_assPathSurvivalLoss_le hk

/-- ASS23 Theorem 3.3's finite stopping-event estimate.  With at least the
product of the one-step factors, a recursive path never jumps directly from
the high-distance region to the low-distance region. -/
theorem assPathSurvivalFactor_le_eventProb
    {k L d : ℕ} (hk : 0 < k) (hd : 1 ≤ d)
    (hN : 2 * L ≤ k + 1) (hdt : d + 2 ≤ L) (hLk : 4 * L ≤ k)
    (hkd : d + 3 ≤ k)
    {G : Type*} [AddCommGroup G]
    (t : ℕ) (f : BooleanCube (k + t) → G) :
    assPathSurvivalFactor k t ≤
      Probability.eventProb (assPathAvoidsHighToLow hk L d t f) := by
  induction t with
  | zero =>
      change 1 ≤ Probability.eventProb (fun _ : Unit => True)
      simp [Probability.eventProb, Probability.avg]
  | succ t iht =>
      let : Nonempty (AssSeed k t) := assSeed_nonempty hk
      let r := k + t
      let g : AssChoice r → BooleanCube r → G := fun choice y =>
        f (assRestriction (Nat.add_pos_left hk t)
          choice.i choice.j choice.different choice.permutation y)
      by_cases hhigh :
          assHighDistanceThreshold k L <
            cubeDegreeDistance (d := d) f
      · have hstep :
            assStepSurvivalFactor k r ≤
              Probability.eventProb (fun choice : AssChoice r =>
                assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (g choice)) := by
          simpa [r, g] using ass_oneStep_not_low_eventProb_ge
            hk hd hN hdt hLk hkd (Nat.le_add_right k t) f hhigh
        have htail_nonneg : 0 ≤ assPathSurvivalFactor k t :=
          (assPathSurvivalFactor_pos hk).le
        have hmul :
            assStepSurvivalFactor k r * assPathSurvivalFactor k t ≤
              assPathSurvivalFactor k t *
                Probability.eventProb (fun choice : AssChoice r =>
                  assLowDistanceThreshold k <
                    cubeDegreeDistance (d := d) (g choice)) := by
          have := mul_le_mul_of_nonneg_right hstep htail_nonneg
          nlinarith
        have havg :
            assPathSurvivalFactor k t *
                Probability.eventProb (fun choice : AssChoice r =>
                  assLowDistanceThreshold k <
                    cubeDegreeDistance (d := d) (g choice)) =
              Probability.avg (fun choice : AssChoice r =>
                if assLowDistanceThreshold k <
                    cubeDegreeDistance (d := d) (g choice) then
                  assPathSurvivalFactor k t
                else 0) := by
          unfold Probability.eventProb
          rw [← Probability.avg_mul_left]
          apply congrArg Probability.avg
          funext choice
          by_cases hgood : assLowDistanceThreshold k <
              cubeDegreeDistance (d := d) (g choice) <;> simp [hgood]
        have hfiber (choice : AssChoice r) :
            (if assLowDistanceThreshold k <
                cubeDegreeDistance (d := d) (g choice) then
              assPathSurvivalFactor k t
            else 0) ≤
              Probability.eventProb (fun tail : AssSeed k t =>
                assLowDistanceThreshold k <
                    cubeDegreeDistance (d := d) (g choice) ∧
                  assPathAvoidsHighToLow hk L d t (g choice) tail) := by
          by_cases hgood : assLowDistanceThreshold k <
              cubeDegreeDistance (d := d) (g choice)
          · simp only [hgood, ite_true]
            simpa [hgood] using iht (g choice)
          · simp only [hgood, ite_false]
            exact Probability.eventProb_nonneg _
        rw [assPathSurvivalFactor]
        calc
          assStepSurvivalFactor k (k + t) * assPathSurvivalFactor k t =
              assStepSurvivalFactor k r * assPathSurvivalFactor k t := by rfl
          _ ≤ assPathSurvivalFactor k t *
              Probability.eventProb (fun choice : AssChoice r =>
                assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (g choice)) := hmul
          _ = Probability.avg (fun choice : AssChoice r =>
                if assLowDistanceThreshold k <
                    cubeDegreeDistance (d := d) (g choice) then
                  assPathSurvivalFactor k t
                else 0) := havg
          _ ≤ Probability.avg (fun choice : AssChoice r =>
              Probability.eventProb (fun tail : AssSeed k t =>
                assLowDistanceThreshold k <
                    cubeDegreeDistance (d := d) (g choice) ∧
                  assPathAvoidsHighToLow hk L d t (g choice) tail)) :=
            Probability.avg_le_avg hfiber
          _ = Probability.eventProb
              (assPathAvoidsHighToLow hk L d (t + 1) f) := by
            let E : AssChoice (k + t) × AssSeed k t → Prop := fun seed =>
              assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (fun y =>
                    f (assRestriction (Nat.add_pos_left hk t)
                      seed.1.i seed.1.j seed.1.different
                        seed.1.permutation y)) ∧
                assPathAvoidsHighToLow hk L d t
                  (fun y => f (assRestriction (Nat.add_pos_left hk t)
                    seed.1.i seed.1.j seed.1.different
                      seed.1.permutation y)) seed.2
            have hevent : assPathAvoidsHighToLow hk L d (t + 1) f = E := by
              funext seed
              simp [assPathAvoidsHighToLow, E, hhigh]
            have hprod := (Probability.eventProb_prod_eq_avg_right E).symm
            rw [hevent]
            exact hprod
      · calc
          assPathSurvivalFactor k (t + 1) ≤ 1 :=
            assPathSurvivalFactor_le_one hk
          _ = Probability.eventProb
              (assPathAvoidsHighToLow hk L d (t + 1) f) := by
            have hevent : assPathAvoidsHighToLow hk L d (t + 1) f =
                (fun _ : AssChoice (k + t) × AssSeed k t => True) := by
              funext seed
              simp [assPathAvoidsHighToLow, hhigh]
            rw [hevent]
            have hnonempty :
                Nonempty (AssChoice (k + t) × AssSeed k t) :=
              assSeed_nonempty (t := t + 1) hk
            let : Nonempty (AssChoice (k + t)) := ⟨hnonempty.some.1⟩
            let : Nonempty (AssSeed k t) := ⟨hnonempty.some.2⟩
            have htrue : Probability.eventProb
                (fun _ : AssChoice (k + t) × AssSeed k t => True) = 1 := by
              unfold Probability.eventProb Probability.avg
              simp [Fintype.card_ne_zero]
            exact htrue.symm

/-- The composite of the ASS restrictions along a seed, a map
`BooleanCube k → BooleanCube (k + t)`. -/
def assPathRestriction {k : ℕ} (hk : 0 < k) :
    ∀ t, AssSeed k t → BooleanCube k → BooleanCube (k + t)
  | 0, (), x => x
  | t + 1, (choice, tail), x =>
      assRestriction (Nat.add_pos_left hk t) choice.i choice.j
        choice.different choice.permutation
        (assPathRestriction hk t tail x)

/-- The terminal coordinate on which an ambient coordinate depends after an
ASS restriction path.  Its fibers are the blocks of the paper's recursive
partition. -/
def assPathCoordinate {k : ℕ} (hk : 0 < k) :
    ∀ t, AssSeed k t → Fin (k + t) → Fin k
  | 0, (), j => j
  | t + 1, (choice, tail), j =>
      assPathCoordinate hk t tail
        (assIdentifyIndex (Nat.add_pos_left hk t)
          choice.i choice.j choice.different j)

/-- The Boolean alphabet equivalence accumulated along one dependency path. -/
def assPathPermutation {k : ℕ} (hk : 0 < k) :
    ∀ t, (seed : AssSeed k t) → Fin (k + t) → (Bool ≃ Bool)
  | 0, (), _j => Equiv.refl Bool
  | t + 1, (choice, tail), j =>
      (assPathPermutation hk t tail
          (assIdentifyIndex (Nat.add_pos_left hk t)
            choice.i choice.j choice.different j)).trans
        (if j = choice.j then choice.permutation else Equiv.refl Bool)

/-- An unrolled ASS restriction is coordinatewise: every ambient coordinate
reads its terminal dependency coordinate and then applies the equivalence
accumulated along that path. -/
theorem assPathRestriction_apply
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (x : BooleanCube k) (j : Fin (k + t)) :
    assPathRestriction hk t seed x j =
      assPathPermutation hk t seed j
        (x (assPathCoordinate hk t seed j)) := by
  induction t with
  | zero =>
      cases seed
      rfl
  | succ t iht =>
      rcases seed with ⟨choice, tail⟩
      simp only [assPathRestriction, assRestriction,
        booleanCubeCoordinateSubstitution, assPathCoordinate,
        assPathPermutation, Equiv.trans_apply]
      rw [iht]

/-- The ASS23 Lemma 3.1 query point after independently randomizing ambient
coordinate names and Boolean values. -/
def assRandomizedPathPoint {k : ℕ} (hk : 0 < k) (t : ℕ)
    (seed : AssSeed k t) (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool)) (x : BooleanCube k) :
    BooleanCube (k + t) :=
  fun j => τ j (assPathRestriction hk t seed x (μ.symm j))

/-- Pulling a degree-`d` polynomial through the complete randomized ASS path
preserves degree.  The accumulated path dependency and Boolean permutation
form one coordinate substitution. -/
theorem isPolynomialOfDegreeAtMost_assRandomizedPathPoint
    {k t d : ℕ} (hk : 0 < k) (seed : AssSeed k t)
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool))
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (k + t) → G)
    (hf : GroupPolynomial.IsPolynomialOfDegreeAtMost
      (fun b i => b i) d f) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost
      (fun b i => b i) d
      (fun x => f (assRandomizedPathPoint hk t seed μ τ x)) := by
  let φ : Fin (k + t) → Fin k := fun j =>
    assPathCoordinate hk t seed (μ.symm j)
  let π : Fin (k + t) → (Bool ≃ Bool) := fun j =>
    (assPathPermutation hk t seed (μ.symm j)).trans (τ j)
  have h := isPolynomialOfDegreeAtMost_coordinateSubstitution
    (φ := φ) (π := π) hf
  convert h using 1
  funext x
  congr 1
  funext j
  simp [assRandomizedPathPoint, assPathRestriction_apply,
    booleanCubeCoordinateSubstitution, φ, π, Equiv.trans_apply]

/-- Evaluating a Boolean permutation at one fixed input is a bijection onto
the Boolean alphabet. -/
noncomputable def assBoolEquivApplyEquiv (b : Bool) :
    (Bool ≃ Bool) ≃ Bool :=
  Equiv.ofBijective (fun e : Bool ≃ Bool => e b)
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨by
      intro c
      refine ⟨assBoolXorEquiv (Bool.xor c b), ?_⟩
      cases c <;> cases b <;> rfl, by decide⟩)

/-- Coordinatewise Boolean value permutations identify their complete seed
space with the Boolean cube once the unpermuted point is fixed. -/
noncomputable def assCoordinatewiseBoolEquiv {m : ℕ}
    (z : BooleanCube m) :
    (Fin m → (Bool ≃ Bool)) ≃ BooleanCube m :=
  Equiv.piCongrRight (fun j => assBoolEquivApplyEquiv (z j))

@[simp]
theorem assCoordinatewiseBoolEquiv_apply {m : ℕ}
    (z : BooleanCube m) (τ : Fin m → (Bool ≃ Bool)) :
    assCoordinatewiseBoolEquiv z τ = fun j => τ j (z j) :=
  rfl

/-- Independent uniform Boolean value permutations make any fixed Boolean
cube point uniform. -/
theorem avg_coordinatewiseBoolEquiv {m : ℕ} (z : BooleanCube m)
    (F : BooleanCube m → ℝ) :
    Probability.avg (fun τ : Fin m → (Bool ≃ Bool) => F (fun j => τ j (z j))) =
      Probability.avg F := by
  simpa only [assCoordinatewiseBoolEquiv_apply] using
    Probability.avg_equiv (assCoordinatewiseBoolEquiv z) F

/-- One ASS23 Lemma 3.1 query is exactly uniform under the paper's common
ambient-coordinate permutation and independent Boolean value permutations. -/
theorem avg_assRandomizedPathPoint
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (x : BooleanCube k) (F : BooleanCube (k + t) → ℝ) :
    Probability.avg (fun r :
        Equiv.Perm (Fin (k + t)) × (Fin (k + t) → (Bool ≃ Bool)) =>
      F (assRandomizedPathPoint hk t seed r.1 r.2 x)) =
      Probability.avg F := by
  calc
    Probability.avg (fun r :
        Equiv.Perm (Fin (k + t)) × (Fin (k + t) → (Bool ≃ Bool)) =>
      F (assRandomizedPathPoint hk t seed r.1 r.2 x)) =
        Probability.avg (fun mu : Equiv.Perm (Fin (k + t)) =>
          Probability.avg (fun tau : Fin (k + t) → (Bool ≃ Bool) =>
            F (assRandomizedPathPoint hk t seed mu tau x))) :=
      Probability.avg_prod_eq_avg_avg (fun mu tau =>
        F (assRandomizedPathPoint hk t seed mu tau x))
    _ = Probability.avg (fun _mu : Equiv.Perm (Fin (k + t)) => Probability.avg F) := by
      apply congrArg Probability.avg
      funext mu
      change Probability.avg (fun tau : Fin (k + t) → (Bool ≃ Bool) =>
          F (fun j => tau j
            (assPathRestriction hk t seed x (mu.symm j)))) = Probability.avg F
      exact avg_coordinatewiseBoolEquiv
        (fun j => assPathRestriction hk t seed x (mu.symm j)) F
    _ = Probability.avg F := Probability.avg_const _

/-- Ambient coordinates on which two terminal queries differ before the
paper's random coordinate permutation. -/
def assPathDifferenceCoordinates {k : ℕ} (hk : 0 < k) (t : ℕ)
    (seed : AssSeed k t) (x y : BooleanCube k) : Finset (Fin (k + t)) :=
  Finset.univ.filter fun j =>
    x (assPathCoordinate hk t seed j) ≠
      y (assPathCoordinate hk t seed j)

/-- The coordinatewise Boolean permutations preserve differences, while the
ambient permutation sends the complete union of dependency fibers to its
image.  This is the finite pair law preceding spherical noise in ASS23
Claim 3.6. -/
theorem assRandomizedPathPoint_differenceCoordinates
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool)) (x y : BooleanCube k) :
    (Finset.univ.filter fun j =>
      assRandomizedPathPoint hk t seed μ τ x j ≠
        assRandomizedPathPoint hk t seed μ τ y j) =
      (assPathDifferenceCoordinates hk t seed x y).image μ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · intro h
    refine ⟨μ.symm j, ?_, μ.apply_symm_apply j⟩
    simp only [assRandomizedPathPoint] at h
    have hpath : assPathRestriction hk t seed x (μ.symm j) ≠
        assPathRestriction hk t seed y (μ.symm j) := by
      exact fun heq => h (congrArg (τ j) heq)
    rw [assPathRestriction_apply, assPathRestriction_apply] at hpath
    have hterminal :
        x (assPathCoordinate hk t seed (μ.symm j)) ≠
          y (assPathCoordinate hk t seed (μ.symm j)) := by
      exact fun heq => hpath
        (congrArg (assPathPermutation hk t seed (μ.symm j)) heq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hterminal⟩
  · rintro ⟨i, hi, rfl⟩
    have hterminal :
        x (assPathCoordinate hk t seed i) ≠
          y (assPathCoordinate hk t seed i) :=
      (Finset.mem_filter.mp hi).2
    simp only [assRandomizedPathPoint, Equiv.symm_apply_apply]
    rw [assPathRestriction_apply, assPathRestriction_apply]
    exact fun heq => hterminal
      ((assPathPermutation hk t seed i).injective
        ((τ (μ i)).injective heq))

theorem assRandomizedPathPoint_differenceCount
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool)) (x y : BooleanCube k) :
    (Finset.univ.filter fun j =>
      assRandomizedPathPoint hk t seed μ τ x j ≠
        assRandomizedPathPoint hk t seed μ τ y j).card =
      (assPathDifferenceCoordinates hk t seed x y).card := by
  rw [assRandomizedPathPoint_differenceCoordinates]
  exact Finset.card_image_of_injective _ μ.injective

/-- Flip exactly the coordinates in `D`. -/
def assFlipCoordinates {m : ℕ} (D : Finset (Fin m))
    (z : BooleanCube m) : BooleanCube m :=
  fun j => if j ∈ D then !z j else z j

/-- Flipping a coordinate carrier multiplies a Walsh character by the signed
parity of its intersection with that carrier. -/
theorem ass_chi_flipCoordinates {m : ℕ}
    (S D : Finset (Fin m)) (z : BooleanCube m) :
    Boolean.Cube.χ S (assFlipCoordinates D z) =
      (-1 : ℝ) ^ (S ∩ D).card * Boolean.Cube.χ S z := by
  classical
  unfold Boolean.Cube.χ assFlipCoordinates
  calc
    (∏ i ∈ S, Boolean.Cube.sgn (if i ∈ D then !z i else z i)) =
        ∏ i ∈ S,
          (if i ∈ D then (-1 : ℝ) else 1) * Boolean.Cube.sgn (z i) := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hiD : i ∈ D
      · simp only [hiD, ↓reduceIte, Boolean.Cube.sgn_not]
        ring
      · simp only [hiD, ↓reduceIte, one_mul]
    _ = (∏ i ∈ S, if i ∈ D then (-1 : ℝ) else 1) *
          ∏ i ∈ S, Boolean.Cube.sgn (z i) := by
      rw [Finset.prod_mul_distrib]
    _ = (-1 : ℝ) ^ (S ∩ D).card * ∏ i ∈ S, Boolean.Cube.sgn (z i) := by
      rw [Finset.prod_ite]
      simp only [Finset.filter_mem_eq_inter, Finset.prod_const, one_pow,
        mul_one]

/-- Averaging over the Hamming sphere of radius `h` around a Boolean point. -/
def assSphericalAverage {m : ℕ} (h : ℕ)
    (f : BooleanCube m → ℝ) (z : BooleanCube m) : ℝ :=
  Probability.avg (fun C : Slice m h => f (assFlipCoordinates C.1 z))

/-- The exact signed fixed-layer multiplier of a Walsh character. -/
def assSphericalEigenvalue {m : ℕ} (h : ℕ)
    (S : Finset (Fin m)) : ℝ :=
  Probability.avg (fun C : Slice m h => (-1 : ℝ) ^ (S ∩ C.1).card)

/-- Uniform fixed-cardinality noise diagonalizes on the Walsh basis. -/
theorem assSphericalAverage_chi {m h : ℕ}
    (S : Finset (Fin m)) (z : BooleanCube m) :
    assSphericalAverage h (Boolean.Cube.χ S) z =
      assSphericalEigenvalue h S * Boolean.Cube.χ S z := by
  unfold assSphericalAverage assSphericalEigenvalue
  calc
    Probability.avg (fun C : Slice m h =>
        Boolean.Cube.χ S (assFlipCoordinates C.1 z)) =
        Probability.avg (fun C : Slice m h =>
          (-1 : ℝ) ^ (S ∩ C.1).card * Boolean.Cube.χ S z) := by
      apply Probability.avg_eq_of_const
      intro C
      exact ass_chi_flipCoordinates S C.1 z
    _ = Probability.avg (fun C : Slice m h =>
          Boolean.Cube.χ S z * (-1 : ℝ) ^ (S ∩ C.1).card) := by
      apply Probability.avg_eq_of_const
      intro C
      ring
    _ = Boolean.Cube.χ S z *
        Probability.avg (fun C : Slice m h =>
          (-1 : ℝ) ^ (S ∩ C.1).card) := by
      rw [Probability.avg_mul_left]
    _ = Probability.avg (fun C : Slice m h =>
          (-1 : ℝ) ^ (S ∩ C.1).card) * Boolean.Cube.χ S z := by
      ring

/-- The fixed-Hamming-layer operator acts diagonally on the complete Walsh
expansion of an arbitrary real-valued cube function. -/
theorem assSphericalAverage_fourier {m h : ℕ}
    (f : BooleanCube m → ℝ) (z : BooleanCube m) :
    assSphericalAverage h f z =
      ∑ S : Finset (Fin m),
        assSphericalEigenvalue h S * Boolean.Cube.fhat f S * Boolean.Cube.χ S z := by
  have hf : ∀ x : BooleanCube m,
      f x = ∑ S : Finset (Fin m), Boolean.Cube.fhat f S * Boolean.Cube.χ S x :=
    fun x => congrFun (Boolean.Cube.fourier_expand f) x
  unfold assSphericalAverage
  calc
    Probability.avg (fun C : Slice m h => f (assFlipCoordinates C.1 z)) =
        Probability.avg (fun C : Slice m h =>
          ∑ S : Finset (Fin m),
            Boolean.Cube.fhat f S * Boolean.Cube.χ S (assFlipCoordinates C.1 z)) := by
      apply Probability.avg_eq_of_const
      intro C
      rw [hf]
    _ = ∑ S : Finset (Fin m),
        Probability.avg (fun C : Slice m h =>
          Boolean.Cube.fhat f S * Boolean.Cube.χ S (assFlipCoordinates C.1 z)) := by
      rw [Probability.avg_sum_comm]
    _ = ∑ S : Finset (Fin m),
        Boolean.Cube.fhat f S * assSphericalAverage h (Boolean.Cube.χ S) z := by
      apply Finset.sum_congr rfl
      intro S hS
      unfold assSphericalAverage
      rw [Probability.avg_mul_left]
    _ = ∑ S : Finset (Fin m),
        assSphericalEigenvalue h S * Boolean.Cube.fhat f S * Boolean.Cube.χ S z := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [assSphericalAverage_chi]
      ring

/-- The exact signed Fourier formula for fixed-layer pair correlation. -/
theorem assSpherical_pairCorrelation_eq_fourier {m h : ℕ}
    (f : BooleanCube m → ℝ) :
    Probability.avg (fun z : BooleanCube m =>
      f z * assSphericalAverage h f z) =
      ∑ S : Finset (Fin m),
        assSphericalEigenvalue h S * (Boolean.Cube.fhat f S) ^ 2 := by
  calc
    Probability.avg (fun z : BooleanCube m =>
        f z * assSphericalAverage h f z) =
        Probability.avg (fun z : BooleanCube m =>
          ∑ S : Finset (Fin m),
            assSphericalEigenvalue h S * Boolean.Cube.fhat f S *
              (f z * Boolean.Cube.χ S z)) := by
      apply Probability.avg_eq_of_const
      intro z
      rw [assSphericalAverage_fourier]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      ring
    _ = ∑ S : Finset (Fin m),
        Probability.avg (fun z : BooleanCube m =>
          assSphericalEigenvalue h S * Boolean.Cube.fhat f S *
            (f z * Boolean.Cube.χ S z)) := by
      rw [Probability.avg_sum_comm]
    _ = ∑ S : Finset (Fin m),
        assSphericalEigenvalue h S * Boolean.Cube.fhat f S *
          Probability.avg (fun z : BooleanCube m => f z * Boolean.Cube.χ S z) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Probability.avg_mul_left]
    _ = ∑ S : Finset (Fin m),
        assSphericalEigenvalue h S * (Boolean.Cube.fhat f S) ^ 2 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Boolean.Cube.avg_eq_UST_avg]
      change assSphericalEigenvalue h S * Boolean.Cube.fhat f S *
          Boolean.Cube.fhat f S = _
      ring

/-- Taking a Fourier coefficient of the spherical average multiplies it by
the corresponding fixed-layer eigenvalue. -/
theorem assSphericalAverage_fhat {m h : ℕ}
    (f : BooleanCube m → ℝ) (S : Finset (Fin m)) :
    Boolean.Cube.fhat (assSphericalAverage h f) S =
      assSphericalEigenvalue h S * Boolean.Cube.fhat f S := by
  unfold Boolean.Cube.fhat Boolean.Cube.ip
  rw [Boolean.Cube.avg_eq_UST_avg]
  calc
    Probability.avg (fun z : BooleanCube m =>
        assSphericalAverage h f z * Boolean.Cube.χ S z) =
        Probability.avg (fun z : BooleanCube m =>
          ∑ T : Finset (Fin m),
            assSphericalEigenvalue h T * Boolean.Cube.fhat f T *
              (Boolean.Cube.χ T z * Boolean.Cube.χ S z)) := by
      apply Probability.avg_eq_of_const
      intro z
      rw [assSphericalAverage_fourier]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      ring
    _ = ∑ T : Finset (Fin m),
        Probability.avg (fun z : BooleanCube m =>
          assSphericalEigenvalue h T * Boolean.Cube.fhat f T *
            (Boolean.Cube.χ T z * Boolean.Cube.χ S z)) := by
      rw [Probability.avg_sum_comm]
    _ = ∑ T : Finset (Fin m),
        assSphericalEigenvalue h T * Boolean.Cube.fhat f T *
          Probability.avg (fun z : BooleanCube m =>
            Boolean.Cube.χ T z * Boolean.Cube.χ S z) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Probability.avg_mul_left]
    _ = ∑ T : Finset (Fin m),
        assSphericalEigenvalue h T * Boolean.Cube.fhat f T *
          (if T = S then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro T hT
      have horth :
          Probability.avg (fun z : BooleanCube m =>
            Boolean.Cube.χ T z * Boolean.Cube.χ S z) =
            if T = S then 1 else 0 := by
        rw [← Boolean.Cube.avg_eq_UST_avg]
        simpa [Boolean.Cube.ip] using
          (Boolean.Cube.chi_orthonormal (S := T) (T := S))
      rw [horth]
    _ = assSphericalEigenvalue h S * Boolean.Cube.fhat f S := by
      simp

/-- Polyanskiy equation (3.4): the squared spherical `L²` norm is the complete
sum of the squared Fourier coefficients weighted by squared fixed-layer
eigenvalues. -/
theorem assSphericalAverage_sq_avg_eq_fourier {m h : ℕ}
    (f : BooleanCube m → ℝ) :
    Probability.avg (fun z : BooleanCube m =>
      (assSphericalAverage h f z) ^ 2) =
      ∑ S : Finset (Fin m),
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat f S) ^ 2 := by
  calc
    Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h f z) ^ 2) =
        Boolean.Cube.ip (assSphericalAverage h f)
          (assSphericalAverage h f) := by
      rw [Boolean.Cube.ip, Boolean.Cube.avg_eq_UST_avg]
      apply Probability.avg_eq_of_const
      intro z
      rw [sq]
    _ = ∑ S : Finset (Fin m),
        (Boolean.Cube.fhat (assSphericalAverage h f) S) ^ 2 := by
      exact (Boolean.Cube.parseval_coeffs (assSphericalAverage h f)).symm
    _ = ∑ S : Finset (Fin m),
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat f S) ^ 2 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [assSphericalAverage_fhat]
      ring

/-- Complementary Walsh frequencies differ pointwise by the global
Hamming-weight parity character. -/
theorem ass_chi_frequencyComplement {m : ℕ}
    (S : Finset (Fin m)) (z : BooleanCube m) :
    Boolean.Cube.χ (Finset.univ \ S) z =
      (-1 : ℝ) ^ (booleanCubeSupport z).card * Boolean.Cube.χ S z := by
  let zero : BooleanCube m := fun _ => false
  have hflip :
      assFlipCoordinates (booleanCubeSupport z) zero = z := by
    funext i
    by_cases hi : z i = true
    · simp [assFlipCoordinates, booleanCubeSupport, zero, hi]
    · have hfalse : z i = false := by
        cases hzi : z i with
        | false => rfl
        | true => exact (hi hzi).elim
      simp [assFlipCoordinates, booleanCubeSupport, zero, hi]
  have hglobal :
      Boolean.Cube.χ (Finset.univ : Finset (Fin m)) z =
        (-1 : ℝ) ^ (booleanCubeSupport z).card := by
    have hchi := ass_chi_flipCoordinates
      (Finset.univ : Finset (Fin m)) (booleanCubeSupport z) zero
    have hzero :
        Boolean.Cube.χ (Finset.univ : Finset (Fin m)) zero = 1 := by
      simp [Boolean.Cube.χ, zero]
    rw [hflip, hzero, mul_one] at hchi
    simpa using hchi
  have hdisj : Disjoint (Finset.univ \ S) S := by
    exact Finset.sdiff_disjoint
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ := by
    ext i
    simp
  have hmul :
      Boolean.Cube.χ (Finset.univ \ S) z * Boolean.Cube.χ S z =
        Boolean.Cube.χ (Finset.univ : Finset (Fin m)) z := by
    unfold Boolean.Cube.χ
    rw [← Finset.prod_union hdisj, hunion]
  calc
    Boolean.Cube.χ (Finset.univ \ S) z =
        Boolean.Cube.χ (Finset.univ \ S) z * 1 := by ring
    _ = Boolean.Cube.χ (Finset.univ \ S) z *
        (Boolean.Cube.χ S z * Boolean.Cube.χ S z) := by
      rw [Boolean.Cube.chi_self_prod]
    _ = (Boolean.Cube.χ (Finset.univ \ S) z * Boolean.Cube.χ S z) *
        Boolean.Cube.χ S z := by ring
    _ = Boolean.Cube.χ (Finset.univ : Finset (Fin m)) z *
        Boolean.Cube.χ S z := by rw [hmul]
    _ = (-1 : ℝ) ^ (booleanCubeSupport z).card *
        Boolean.Cube.χ S z := by rw [hglobal]

/-- The complementary-frequency identity used before Polyanskiy equation
(3.7): a function supported on one Hamming-weight parity has Fourier
coefficients paired up to that parity sign. -/
theorem ass_fhat_frequencyComplement_of_paritySupport
    {m : ℕ} (f : BooleanCube m → ℝ) (ε : ℝ)
    (hparity : ∀ z, f z ≠ 0 →
      (-1 : ℝ) ^ (booleanCubeSupport z).card = ε)
    (S : Finset (Fin m)) :
    Boolean.Cube.fhat f (Finset.univ \ S) = ε * Boolean.Cube.fhat f S := by
  have hpoint : ∀ z : BooleanCube m,
      f z * Boolean.Cube.χ (Finset.univ \ S) z =
        ε * (f z * Boolean.Cube.χ S z) := by
    intro z
    by_cases hfz : f z = 0
    · simp [hfz]
    · rw [ass_chi_frequencyComplement, hparity z hfz]
      ring
  unfold Boolean.Cube.fhat Boolean.Cube.ip
  rw [Boolean.Cube.avg_eq_UST_avg, Boolean.Cube.avg_eq_UST_avg]
  calc
    Probability.avg (fun z : BooleanCube m =>
        f z * Boolean.Cube.χ (Finset.univ \ S) z) =
        Probability.avg (fun z : BooleanCube m =>
          ε * (f z * Boolean.Cube.χ S z)) := by
      apply Probability.avg_eq_of_const
      exact hpoint
    _ = ε * Probability.avg (fun z : BooleanCube m =>
        f z * Boolean.Cube.χ S z) := by
      rw [Probability.avg_mul_left]

/-- Complementing a Walsh frequency multiplies the signed fixed-layer
eigenvalue by the parity of the layer radius. -/
theorem assSphericalEigenvalue_frequencyComplement
    {m h : ℕ} (S : Finset (Fin m)) :
    assSphericalEigenvalue h (Finset.univ \ S) =
      (-1 : ℝ) ^ h * assSphericalEigenvalue h S := by
  unfold assSphericalEigenvalue
  calc
    Probability.avg (fun C : Slice m h =>
        (-1 : ℝ) ^ ((Finset.univ \ S) ∩ C.1).card) =
        Probability.avg (fun C : Slice m h =>
          (-1 : ℝ) ^ h * (-1 : ℝ) ^ (S ∩ C.1).card) := by
      apply Probability.avg_eq_of_const
      intro C
      have hinter :
          (Finset.univ \ S) ∩ C.1 = C.1 \ S := by
        ext i
        simp [and_comm]
      have hle : (C.1 ∩ S).card ≤ C.1.card :=
        Finset.card_le_card Finset.inter_subset_left
      have hpow :
          (-1 : ℝ) ^ (C.1.card - (C.1 ∩ S).card) =
            (-1 : ℝ) ^ C.1.card * (-1 : ℝ) ^ (C.1 ∩ S).card := by
        have hsum :
            (-1 : ℝ) ^ (C.1.card - (C.1 ∩ S).card) *
                (-1 : ℝ) ^ (C.1 ∩ S).card =
              (-1 : ℝ) ^ C.1.card := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hsq :
            (-1 : ℝ) ^ (C.1 ∩ S).card *
                (-1 : ℝ) ^ (C.1 ∩ S).card = 1 := by
          rw [← pow_add]
          norm_num
        calc
          (-1 : ℝ) ^ (C.1.card - (C.1 ∩ S).card) =
              (-1 : ℝ) ^ (C.1.card - (C.1 ∩ S).card) * 1 := by
            ring
          _ = (-1 : ℝ) ^ (C.1.card - (C.1 ∩ S).card) *
              ((-1 : ℝ) ^ (C.1 ∩ S).card *
                (-1 : ℝ) ^ (C.1 ∩ S).card) := by
            rw [hsq]
          _ = ((-1 : ℝ) ^ (C.1.card - (C.1 ∩ S).card) *
              (-1 : ℝ) ^ (C.1 ∩ S).card) *
                (-1 : ℝ) ^ (C.1 ∩ S).card := by
            ring
          _ = (-1 : ℝ) ^ C.1.card *
              (-1 : ℝ) ^ (C.1 ∩ S).card := by
            rw [hsum]
      rw [hinter, Finset.card_sdiff]
      rw [Finset.inter_comm S C.1]
      rw [hpow, C.2]
    _ = (-1 : ℝ) ^ h *
        Probability.avg (fun C : Slice m h =>
          (-1 : ℝ) ^ (S ∩ C.1).card) := by
      rw [Probability.avg_mul_left]

/-- Polyanskiy equation (3.7): for a function supported on one Hamming-weight
parity, complementary frequencies bound the complete spherical `L²` mass by
twice its degree-at-most-`m/2` part. -/
theorem assSphericalAverage_sq_avg_le_two_lowFrequencies_of_paritySupport
    {m h : ℕ} (f : BooleanCube m → ℝ) (ε : ℝ)
    (hεsq : ε ^ 2 = 1)
    (hparity : ∀ z, f z ≠ 0 →
      (-1 : ℝ) ^ (booleanCubeSupport z).card = ε) :
    Probability.avg (fun z : BooleanCube m =>
      (assSphericalAverage h f z) ^ 2) ≤
      2 * (∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => 2 * S.card ≤ m)),
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat f S) ^ 2) := by
  rw [assSphericalAverage_sq_avg_eq_fourier]
  let w : Finset (Fin m) → ℝ := fun S =>
    (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2
  let low : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S => 2 * S.card ≤ m)
  let high : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S => m < 2 * S.card)
  let strictLow : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S => 2 * S.card < m)
  change (∑ S : Finset (Fin m), w S) ≤ 2 * (∑ S ∈ low, w S)
  have hcomp_involutive :
      Function.Involutive
        (fun S : Finset (Fin m) => Finset.univ \ S) := by
    intro S
    ext i
    simp
  let e : Finset (Fin m) ≃ Finset (Fin m) :=
    Equiv.ofBijective
      (fun S : Finset (Fin m) => Finset.univ \ S)
      hcomp_involutive.bijective
  have he_apply (S : Finset (Fin m)) :
      e S = Finset.univ \ S := rfl
  have hcard (S : Finset (Fin m)) :
      (Finset.univ \ S).card = m - S.card := by
    rw [Finset.card_sdiff]
    simp
  have hw_compl (S : Finset (Fin m)) :
      w (e S) = w S := by
    rw [he_apply]
    dsimp only [w]
    rw [assSphericalEigenvalue_frequencyComplement,
      ass_fhat_frequencyComplement_of_paritySupport f ε hparity]
    have hsign_sq : ((-1 : ℝ) ^ h) ^ 2 = 1 := by
      rw [sq, ← mul_pow]
      norm_num
    calc
      (((-1 : ℝ) ^ h * assSphericalEigenvalue h S) ^ 2) *
          ((ε * Boolean.Cube.fhat f S) ^ 2) =
          (((-1 : ℝ) ^ h) ^ 2) * (ε ^ 2) * w S := by
        simp only [w]
        ring
      _ = w S := by rw [hsign_sq, hεsq]; ring
  have hhigh_eq_strictLow :
      (∑ S ∈ high, w S) = ∑ S ∈ strictLow, w S := by
    apply Finset.sum_equiv e
    · intro S
      have hSle : S.card ≤ m := by
        calc
          S.card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_le_card (Finset.subset_univ S)
          _ = m := by simp
      rw [he_apply]
      simp only [high, strictLow, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rw [hcard]
      omega
    · intro S hS
      exact (hw_compl S).symm
  have hstrictLow_subset : strictLow ⊆ low := by
    intro S hS
    simp only [strictLow, low, Finset.mem_filter, Finset.mem_univ,
      true_and] at hS ⊢
    omega
  have hstrictLow_le_low :
      (∑ S ∈ strictLow, w S) ≤ ∑ S ∈ low, w S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hstrictLow_subset
    intro S hSlow hSstrict
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsplit :
      (∑ S : Finset (Fin m), w S) =
        (∑ S ∈ low, w S) + ∑ S ∈ high, w S := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Finset (Fin m)))
      (fun S : Finset (Fin m) => 2 * S.card ≤ m) w
    rw [show
      (Finset.univ.filter (fun S : Finset (Fin m) =>
        2 * S.card ≤ m)) = low by rfl] at h
    have hnot :
        (Finset.univ.filter (fun S : Finset (Fin m) =>
          ¬2 * S.card ≤ m)) = high := by
      ext S
      simp [high]
    rw [hnot] at h
    exact h.symm
  rw [hsplit]
  have hhigh_le_low :
      (∑ S ∈ high, w S) ≤ ∑ S ∈ low, w S := by
    rw [hhigh_eq_strictLow]
    exact hstrictLow_le_low
  linarith

/-- Polyanskiy equation (2.7): the signed fixed-layer eigenvalue is the
normalized Krawtchouk sum obtained by conditioning on the intersection size
with the Walsh frequency. -/
theorem assSphericalEigenvalue_eq_normalizedKrawtchouk
    {m h : ℕ} (S : Finset (Fin m)) :
    assSphericalEigenvalue h S =
      (∑ j : Fin (min S.card h + 1),
        (-1 : ℝ) ^ j.1 *
          ((Nat.choose S.card j.1 *
            Nat.choose (m - S.card) (h - j.1) : ℕ) : ℝ)) /
        ((Nat.choose m h : ℕ) : ℝ) := by
  have hslice : Fintype.card (Slice m h) = Nat.choose m h := by
    exact slice_card_eq_choose
  have hsum :
      (∑ T : Slice m h, (-1 : ℝ) ^ (S ∩ T.1).card) =
        ∑ j : Fin (min S.card h + 1),
          (-1 : ℝ) ^ j.1 *
            ((Nat.choose S.card j.1 *
              Nat.choose (m - S.card) (h - j.1) : ℕ) : ℝ) := by
    let q := min S.card h
    let g : Slice m h → Fin (q + 1) := fun T =>
      ⟨(T.1 ∩ S).card, by
        have hS : (T.1 ∩ S).card ≤ S.card :=
          Finset.card_le_card Finset.inter_subset_right
        have hT' : (T.1 ∩ S).card ≤ T.1.card :=
          Finset.card_le_card Finset.inter_subset_left
        have hT : (T.1 ∩ S).card ≤ h := by
          rw [T.2] at hT'
          exact hT'
        dsimp [q]
        omega⟩
    rw [← Finset.sum_fiberwise
      (s := (Finset.univ : Finset (Slice m h)))
      (g := g)
      (f := fun T => (-1 : ℝ) ^ (S ∩ T.1).card)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjS : j.1 ≤ S.card := by
      have := j.2
      dsimp [g, q] at this
      omega
    have hjh : j.1 ≤ h := by
      have := j.2
      dsimp [g, q] at this
      omega
    have hfilter :
        (Finset.univ : Finset (Slice m h)).filter (fun T => g T = j) =
          (Finset.univ : Finset (Slice m h)).filter
            (fun T => (T.1 ∩ S).card = j.1) := by
      ext T
      simp [g, Fin.ext_iff]
    rw [hfilter]
    have hconst :
        ∀ T ∈ (Finset.univ : Finset (Slice m h)).filter
            (fun T => (T.1 ∩ S).card = j.1),
          (-1 : ℝ) ^ (S ∩ T.1).card = (-1 : ℝ) ^ j.1 := by
      intro T hT
      have hTcard := (Finset.mem_filter.mp hT).2
      rw [Finset.inter_comm] at hTcard
      rw [hTcard]
    rw [Finset.sum_congr rfl hconst]
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [_root_.Slice.card_filter_slice_inter_eq_choose_mul_choose S hjh]
    dsimp [q] at *
    norm_num [Nat.cast_mul]
    ring
  unfold assSphericalEigenvalue Probability.avg
  rw [hslice, hsum]

/-- The spherical multiplier depends on a Walsh frequency only through its
cardinality. -/
theorem assSphericalEigenvalue_eq_of_card_eq
    {m h : ℕ} {S T : Finset (Fin m)} (hcard : S.card = T.card) :
    assSphericalEigenvalue h S = assSphericalEigenvalue h T := by
  rw [assSphericalEigenvalue_eq_normalizedKrawtchouk,
    assSphericalEigenvalue_eq_normalizedKrawtchouk, hcard]

/-- The exact multiplier mass behind the oscillating-strip estimate in
Polyanskiy Lemma 2.9.  Summing over every Walsh frequency turns the two
fixed-layer averages into the Walsh Dirichlet kernel, whose diagonal has one
term for each member of `Slice m h`. -/
theorem assSphericalEigenvalue_sq_sum {m h : ℕ} (hh : h ≤ m) :
    (∑ S : Finset (Fin m),
      (assSphericalEigenvalue h S) ^ 2) =
      (2 : ℝ) ^ m / (Nat.choose m h : ℝ) := by
  classical
  have hcard : 0 < Fintype.card (Slice m h) := by
    rw [slice_card_eq_choose]
    exact Nat.choose_pos hh
  let point : Slice m h → BooleanCube m :=
    fun C i => decide (i ∈ C.1)
  have hpoint_inj : Function.Injective point := by
    intro C D hCD
    apply Subtype.ext
    ext i
    have hi := congrFun hCD i
    simpa [point] using hi
  have hparity (S : Finset (Fin m)) (C : Slice m h) :
      Boolean.Cube.χ S (point C) = (-1 : ℝ) ^ (S ∩ C.1).card := by
    let zero : BooleanCube m := fun _ => false
    have hpoint :
        assFlipCoordinates C.1 zero = point C := by
      funext i
      by_cases hi : i ∈ C.1
      · simp [assFlipCoordinates, zero, point, hi]
      · simp [assFlipCoordinates, zero, point, hi]
    have h := ass_chi_flipCoordinates S C.1 zero
    rw [hpoint] at h
    simpa [zero, Boolean.Cube.χ] using h
  let N : ℝ := Fintype.card (Slice m h)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hsquare (S : Finset (Fin m)) :
      ((∑ C : Slice m h, (-1 : ℝ) ^ (S ∩ C.1).card) / N) ^ 2 =
        (1 / N ^ 2) *
          ∑ C : Slice m h, ∑ D : Slice m h,
            Boolean.Cube.χ S (point C) * Boolean.Cube.χ S (point D) := by
    simp_rw [← hparity S]
    rw [div_pow]
    have hmul :
        (∑ C : Slice m h, Boolean.Cube.χ S (point C)) ^ 2 =
          ∑ C : Slice m h, ∑ D : Slice m h,
            Boolean.Cube.χ S (point C) * Boolean.Cube.χ S (point D) := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro C hC
      rw [Finset.mul_sum]
    rw [hmul]
    ring
  unfold assSphericalEigenvalue Probability.avg
  change
    (∑ S : Finset (Fin m),
      ((∑ C : Slice m h, (-1 : ℝ) ^ (S ∩ C.1).card) / N) ^ 2) =
      (2 : ℝ) ^ m / (Nat.choose m h : ℝ)
  calc
    (∑ S : Finset (Fin m),
      ((∑ C : Slice m h, (-1 : ℝ) ^ (S ∩ C.1).card) / N) ^ 2) =
        (1 / N ^ 2) *
          ∑ S : Finset (Fin m), ∑ C : Slice m h, ∑ D : Slice m h,
            Boolean.Cube.χ S (point C) * Boolean.Cube.χ S (point D) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      exact hsquare S
    _ = (1 / N ^ 2) *
          ∑ C : Slice m h, ∑ D : Slice m h, ∑ S : Finset (Fin m),
            Boolean.Cube.χ S (point C) * Boolean.Cube.χ S (point D) := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C hC
      rw [Finset.sum_comm]
    _ = (1 / N ^ 2) *
          ∑ C : Slice m h, ∑ D : Slice m h,
            (if C = D then (2 : ℝ) ^ m else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro C hC
      apply Finset.sum_congr rfl
      intro D hD
      rw [Boolean.Cube.dirichlet_kernel]
      by_cases hCD : C = D
      · subst D
        simp
      · have hp : point C ≠ point D := fun hp => hCD (hpoint_inj hp)
        simp [hCD, hp]
    _ = (1 / N ^ 2) *
          (Fintype.card (Slice m h) : ℝ) * (2 : ℝ) ^ m := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ = (2 : ℝ) ^ m / (Nat.choose m h : ℝ) := by
      rw [← slice_card_eq_choose]
      dsimp [N]
      field_simp

/-- The levelwise consequence of the exact multiplier mass: all frequencies
of one cardinality have the same spherical eigenvalue, so their common square
times `choose m t` is bounded by the complete multiplier mass. -/
theorem assSphericalEigenvalue_sq_mul_choose_le
    {m h : ℕ} (hh : h ≤ m) (S : Finset (Fin m)) :
    (Nat.choose m S.card : ℝ) *
        (assSphericalEigenvalue h S) ^ 2 ≤
      (2 : ℝ) ^ m / (Nat.choose m h : ℝ) := by
  let level : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun T : Finset (Fin m) => T.card = S.card)
  have hlevel :
      (∑ T ∈ level, (assSphericalEigenvalue h T) ^ 2) =
        (Nat.choose m S.card : ℝ) *
          (assSphericalEigenvalue h S) ^ 2 := by
    calc
      (∑ T ∈ level, (assSphericalEigenvalue h T) ^ 2) =
          ∑ _T ∈ level, (assSphericalEigenvalue h S) ^ 2 := by
        apply Finset.sum_congr rfl
        intro T hT
        have hcard : T.card = S.card :=
          (Finset.mem_filter.mp hT).2
        rw [assSphericalEigenvalue_eq_of_card_eq hcard]
      _ = (level.card : ℝ) *
          (assSphericalEigenvalue h S) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.choose m S.card : ℝ) *
          (assSphericalEigenvalue h S) ^ 2 := by
        congr 1
        norm_cast
        dsimp [level]
        rw [show Finset.univ.filter
            (fun T : Finset (Fin m) => T.card = S.card) =
            (Finset.univ : Finset (Fin m)).powersetCard S.card by
          ext T
          simp [Finset.mem_powersetCard]]
        simp [Finset.card_powersetCard]
  calc
    (Nat.choose m S.card : ℝ) *
        (assSphericalEigenvalue h S) ^ 2 =
        ∑ T ∈ level, (assSphericalEigenvalue h T) ^ 2 := hlevel.symm
    _ ≤ ∑ T : Finset (Fin m),
        (assSphericalEigenvalue h T) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro T hTuniv hTlevel
      exact sq_nonneg _
    _ = (2 : ℝ) ^ m / (Nat.choose m h : ℝ) :=
      assSphericalEigenvalue_sq_sum hh

/-- Summing all one-coordinate insertions and erasures gives the signed
neighbor form of Polyanskiy's Krawtchouk recurrence (2.26). -/
theorem assSphericalEigenvalue_neighbor_sum_recurrence
    {m h : ℕ} (S : Finset (Fin m)) :
    (∑ i ∈ (Finset.univ : Finset (Fin m)) \ S,
        assSphericalEigenvalue h (insert i S)) +
      (∑ i ∈ S, assSphericalEigenvalue h (S.erase i)) =
        ((m : ℝ) - 2 * (h : ℝ)) * assSphericalEigenvalue h S := by
  classical
  have hpoint (C : Slice m h) :
      (∑ i ∈ (Finset.univ : Finset (Fin m)) \ S,
          (-1 : ℝ) ^ ((insert i S) ∩ C.1).card) +
        (∑ i ∈ S, (-1 : ℝ) ^ ((S.erase i) ∩ C.1).card) =
          ((m : ℝ) - 2 * (h : ℝ)) *
            (-1 : ℝ) ^ (S ∩ C.1).card := by
    have hinsert (i : Fin m) (hi : i ∉ S) :
        (-1 : ℝ) ^ ((insert i S) ∩ C.1).card =
          (-1 : ℝ) ^ (S ∩ C.1).card *
            (if i ∈ C.1 then -1 else 1) := by
      by_cases hiC : i ∈ C.1
      · have hiSC : i ∉ S ∩ C.1 := by simp [hi]
        rw [show insert i S ∩ C.1 = insert i (S ∩ C.1) by
          ext x
          simp [hiC]]
        rw [Finset.card_insert_of_notMem hiSC, pow_succ]
        simp [hiC]
      · have hinter : insert i S ∩ C.1 = S ∩ C.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hxi : x = i
          · subst x
            simp [hiC]
          · simp [hxi]
        rw [hinter]
        simp [hiC]
    have herase (i : Fin m) (hi : i ∈ S) :
        (-1 : ℝ) ^ ((S.erase i) ∩ C.1).card =
          (-1 : ℝ) ^ (S ∩ C.1).card *
            (if i ∈ C.1 then -1 else 1) := by
      by_cases hiC : i ∈ C.1
      · have hiSC : i ∈ S ∩ C.1 := by simp [hi, hiC]
        have hinter : (S.erase i) ∩ C.1 = (S ∩ C.1).erase i := by
          ext x
          simp
        rw [hinter]
        have hcard := Finset.card_erase_add_one hiSC
        rw [show (S ∩ C.1).card = ((S ∩ C.1).erase i).card + 1 by omega]
        rw [pow_succ]
        simp [hiC]
      · have hinter : (S.erase i) ∩ C.1 = S ∩ C.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          by_cases hxi : x = i
          · subst x
            simp [hiC]
          · simp [hxi]
        rw [hinter]
        simp [hiC]
    have hleft :
        (∑ i ∈ (Finset.univ : Finset (Fin m)) \ S,
          (-1 : ℝ) ^ ((insert i S) ∩ C.1).card) =
        ∑ i ∈ (Finset.univ : Finset (Fin m)) \ S,
          (-1 : ℝ) ^ (S ∩ C.1).card *
            (if i ∈ C.1 then -1 else 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hinsert i (Finset.mem_sdiff.mp hi).2
    have hright :
        (∑ i ∈ S, (-1 : ℝ) ^ ((S.erase i) ∩ C.1).card) =
        ∑ i ∈ S, (-1 : ℝ) ^ (S ∩ C.1).card *
          (if i ∈ C.1 then -1 else 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact herase i hi
    rw [hleft, hright]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    rw [← Finset.sum_union Finset.sdiff_disjoint]
    have hunion :
        ((Finset.univ : Finset (Fin m)) \ S) ∪ S = Finset.univ := by
      ext i
      simp
    rw [hunion]
    have hsum :
        (∑ i : Fin m, if i ∈ C.1 then (-1 : ℝ) else 1) =
          (m : ℝ) - 2 * (h : ℝ) := by
      rw [Finset.sum_ite]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      have hcomp :
          ((Finset.univ.filter fun i : Fin m => ¬i ∈ C.1).card : ℝ) =
            (m : ℝ) - (h : ℝ) := by
        rw [show (Finset.univ.filter fun i : Fin m => ¬i ∈ C.1) =
            Finset.univ \ C.1 by ext i; simp]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C.1)]
        rw [Finset.card_univ, Fintype.card_fin, C.2]
        rw [Nat.cast_sub (by
          have := Finset.card_le_card (Finset.subset_univ C.1)
          simpa [C.2] using this)]
      rw [hcomp, C.2]
      simp
      ring
    rw [hsum]
    ring
  unfold assSphericalEigenvalue Probability.avg
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  have hout :
      (∑ i ∈ (Finset.univ : Finset (Fin m)) \ S,
          ∑ C : Slice m h,
            (-1 : ℝ) ^ ((insert i S) ∩ C.1).card) =
        ∑ C : Slice m h,
          ∑ i ∈ (Finset.univ : Finset (Fin m)) \ S,
            (-1 : ℝ) ^ ((insert i S) ∩ C.1).card := by
    rw [Finset.sum_comm]
  have hin :
      (∑ i ∈ S, ∑ C : Slice m h,
          (-1 : ℝ) ^ ((S.erase i) ∩ C.1).card) =
        ∑ C : Slice m h,
          ∑ i ∈ S, (-1 : ℝ) ^ ((S.erase i) ∩ C.1).card := by
    rw [Finset.sum_comm]
  rw [hout, hin, ← Finset.sum_add_distrib]
  have hnum :
      (∑ C : Slice m h,
        ((∑ i ∈ (Finset.univ : Finset (Fin m)) \ S,
            (-1 : ℝ) ^ ((insert i S) ∩ C.1).card) +
          ∑ i ∈ S, (-1 : ℝ) ^ ((S.erase i) ∩ C.1).card)) =
        ((m : ℝ) - 2 * (h : ℝ)) *
          ∑ C : Slice m h, (-1 : ℝ) ^ (S ∩ C.1).card := by
    calc
      _ = ∑ C : Slice m h,
          ((m : ℝ) - 2 * (h : ℝ)) *
            (-1 : ℝ) ^ (S ∩ C.1).card := by
        apply Finset.sum_congr rfl
        intro C hC
        exact hpoint C
      _ = _ := by rw [Finset.mul_sum]
  rw [hnum]
  ring

/-- Polyanskiy equation (2.26), specialized to the normalized spherical
multiplier. -/
theorem assSphericalEigenvalue_three_term_recurrence
    {m h : ℕ} (S : Finset (Fin m)) {i j : Fin m}
    (hi : i ∉ S) (hj : j ∈ S) :
    ((m : ℝ) - (S.card : ℝ)) *
          assSphericalEigenvalue h (insert i S) -
        ((m : ℝ) - 2 * (h : ℝ)) * assSphericalEigenvalue h S +
        (S.card : ℝ) * assSphericalEigenvalue h (S.erase j) = 0 := by
  classical
  have hScard : S.card ≤ m := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hout :
      (∑ k ∈ (Finset.univ : Finset (Fin m)) \ S,
          assSphericalEigenvalue h (insert k S)) =
        ((m : ℝ) - (S.card : ℝ)) *
          assSphericalEigenvalue h (insert i S) := by
    calc
      _ = ∑ k ∈ (Finset.univ : Finset (Fin m)) \ S,
          assSphericalEigenvalue h (insert i S) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply assSphericalEigenvalue_eq_of_card_eq
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hk).2,
          Finset.card_insert_of_notMem hi]
      _ = (((Finset.univ : Finset (Fin m)) \ S).card : ℝ) *
          assSphericalEigenvalue h (insert i S) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub hScard]
  have hin :
      (∑ k ∈ S, assSphericalEigenvalue h (S.erase k)) =
        (S.card : ℝ) * assSphericalEigenvalue h (S.erase j) := by
    calc
      _ = ∑ k ∈ S, assSphericalEigenvalue h (S.erase j) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply assSphericalEigenvalue_eq_of_card_eq
        rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hsum := assSphericalEigenvalue_neighbor_sum_recurrence (h := h) S
  rw [hout, hin] at hsum
  linarith

/-- The discriminant controlling the real fixed points in Polyanskiy's
Krawtchouk ratio recurrence. -/
def assKrawtchoukDiscriminant (m h a : ℕ) : ℝ :=
  ((m : ℝ) - 2 * (h : ℝ)) ^ 2 -
    4 * (a : ℝ) * ((m : ℝ) - (a : ℝ))

/-- The upper fixed point of the one-step Krawtchouk ratio recurrence. -/
def assKrawtchoukUpperRatioRoot (m h a : ℕ) : ℝ :=
  (((m : ℝ) - 2 * (h : ℝ)) +
      Real.sqrt (assKrawtchoukDiscriminant m h a)) /
    (2 * ((m : ℝ) - (a : ℝ)))

/-- The upper ratio root satisfies the quadratic fixed-point equation. -/
lemma assKrawtchoukUpperRatioRoot_equation {m h a : ℕ}
    (ham : a < m)
    (hdisc : 0 ≤ assKrawtchoukDiscriminant m h a) :
    ((m : ℝ) - (a : ℝ)) * assKrawtchoukUpperRatioRoot m h a ^ 2 -
      ((m : ℝ) - 2 * (h : ℝ)) * assKrawtchoukUpperRatioRoot m h a +
      (a : ℝ) = 0 := by
  have hamR : (a : ℝ) < (m : ℝ) := by exact_mod_cast ham
  have hden : (0 : ℝ) < (m : ℝ) - (a : ℝ) := by linarith
  have hsqrt := Real.sq_sqrt hdisc
  unfold assKrawtchoukUpperRatioRoot assKrawtchoukDiscriminant
  dsimp [assKrawtchoukDiscriminant] at hsqrt
  field_simp [ne_of_gt hden]
  ring_nf at hsqrt ⊢
  nlinarith [hsqrt]

/-- The upper ratio root is nonnegative when the layer radius is at most half. -/
lemma assKrawtchoukUpperRatioRoot_nonneg {m h a : ℕ}
    (ham : a < m) (hh : 2 * h ≤ m) :
    0 ≤ assKrawtchoukUpperRatioRoot m h a := by
  have hamR : (a : ℝ) < (m : ℝ) := by exact_mod_cast ham
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  unfold assKrawtchoukUpperRatioRoot
  positivity

/-- The upper ratio root is at most one in the lower half of the spectrum. -/
lemma assKrawtchoukUpperRatioRoot_le_one {m h a : ℕ}
    (ham : a < m) (hh : 2 * h ≤ m) (hhalf : 2 * a ≤ m) :
    assKrawtchoukUpperRatioRoot m h a ≤ 1 := by
  have hamR : (a : ℝ) < (m : ℝ) := by exact_mod_cast ham
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hhalfR : (2 : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhalf
  let c : ℝ := (m : ℝ) - 2 * (h : ℝ)
  let A : ℝ := (m : ℝ) - (a : ℝ)
  let D : ℝ := assKrawtchoukDiscriminant m h a
  have hA : 0 < A := by dsimp [A]; linarith
  have ht : 0 ≤ 2 * A - c := by
    dsimp [A, c]
    linarith
  have hDsquare : D ≤ (2 * A - c) ^ 2 := by
    dsimp [D, assKrawtchoukDiscriminant, A, c]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ h by positivity)
      (show (0 : ℝ) ≤ (m : ℝ) - (a : ℝ) by linarith)]
  have hsqrt : Real.sqrt D ≤ 2 * A - c := by
    rw [Real.sqrt_le_iff]
    exact ⟨ht, hDsquare⟩
  unfold assKrawtchoukUpperRatioRoot
  change (c + Real.sqrt D) / (2 * A) ≤ 1
  apply (div_le_iff₀ (by positivity : 0 < 2 * A)).2
  nlinarith

set_option maxHeartbeats 500000 in
/-- Polyanskiy Lemma 2.2 root-location step: the upper fixed root decreases
through the critical range. -/
lemma assKrawtchoukUpperRatioRoot_succ_le {m h a : ℕ}
    (hh : 2 * h ≤ m)
    (hhalf : 2 * (a + 1) ≤ m)
    (hdiscNext : 0 ≤ assKrawtchoukDiscriminant m h (a + 1)) :
    assKrawtchoukUpperRatioRoot m h (a + 1) ≤ assKrawtchoukUpperRatioRoot m h a := by
  have haNextLt : a + 1 < m := by omega
  have haLt : a < m := by omega
  have hhalfA : 2 * a ≤ m := by omega
  have hamR : (a : ℝ) < (m : ℝ) := by exact_mod_cast haLt
  have haNextR : ((a + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast haNextLt
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hhalfR : (2 : ℝ) * ((a + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hhalf
  norm_num [Nat.cast_add] at hhalfR
  let c : ℝ := (m : ℝ) - 2 * (h : ℝ)
  let A : ℝ := (m : ℝ) - (a : ℝ)
  let B : ℝ := (m : ℝ) - ((a + 1 : ℕ) : ℝ)
  let D : ℝ := assKrawtchoukDiscriminant m h a
  let Dnext : ℝ := assKrawtchoukDiscriminant m h (a + 1)
  let ra : ℝ := assKrawtchoukUpperRatioRoot m h a
  let rb : ℝ := assKrawtchoukUpperRatioRoot m h (a + 1)
  change 0 ≤ Dnext at hdiscNext
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hAB : A = B + 1 := by
    dsimp [A, B]
    norm_num [Nat.cast_add]
    ring
  have hdiscDiff : Dnext + 4 ≤ D := by
    dsimp [D, Dnext, assKrawtchoukDiscriminant]
    norm_num [Nat.cast_add]
    nlinarith
  have hdisc : 0 ≤ D := by linarith
  have hDA4 : 4 ≤ D := by linarith
  have hsqrtSq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hdisc
  have hsqrt2 : 2 ≤ Real.sqrt D := by
    have hsqrt0 := Real.sqrt_nonneg D
    nlinarith
  have hra0 : 0 ≤ ra := by
    dsimp [ra]
    exact assKrawtchoukUpperRatioRoot_nonneg haLt hh
  have hrb0 : 0 ≤ rb := by
    dsimp [rb]
    exact assKrawtchoukUpperRatioRoot_nonneg haNextLt hh
  have hra1 : ra ≤ 1 := by
    dsimp [ra]
    exact assKrawtchoukUpperRatioRoot_le_one haLt hh hhalfA
  have hrootA :
      A * ra ^ 2 - c * ra + (a : ℝ) = 0 := by
    dsimp [A, c, ra]
    exact assKrawtchoukUpperRatioRoot_equation haLt hdisc
  have hrootB :
      B * rb ^ 2 - c * rb + ((a + 1 : ℕ) : ℝ) = 0 := by
    dsimp [B, c, rb]
    exact assKrawtchoukUpperRatioRoot_equation haNextLt hdiscNext
  have hraFormula :
      2 * A * ra = c + Real.sqrt D := by
    change 2 * A *
        ((c + Real.sqrt D) / (2 * A)) =
      c + Real.sqrt D
    field_simp [ne_of_gt hA]
  have hrbFormula :
      2 * B * rb = c + Real.sqrt Dnext := by
    change 2 * B *
        ((c + Real.sqrt Dnext) / (2 * B)) =
      c + Real.sqrt Dnext
    field_simp [ne_of_gt hB]
  have htwoB : (m : ℝ) ≤ 2 * B := by
    dsimp [B]
    norm_num [Nat.cast_add]
    linarith
  have hBsqrt : c ≤ B * Real.sqrt D := by
    have hB0 : 0 ≤ B := le_of_lt hB
    nlinarith [mul_le_mul hB0 hsqrt2 (by norm_num : (0 : ℝ) ≤ 2) hB0]
  have hraFormulaMul := congrArg (fun x : ℝ => B * x) hraFormula
  have hraVertex : c ≤ 2 * B * ra := by
    nlinarith [hraFormulaMul, hBsqrt, hAB]
  have hrbVertex : c ≤ 2 * B * rb := by
    have hs0 := Real.sqrt_nonneg Dnext
    nlinarith [hrbFormula, hs0]
  have hpra :
      0 ≤ B * ra ^ 2 - c * ra + (a : ℝ) + 1 := by
    have hprod : 0 ≤ ra * (1 - ra) :=
      mul_nonneg hra0 (sub_nonneg.mpr hra1)
    nlinarith [hrootA, hprod, hAB]
  by_contra hnot
  have hlt : ra < rb := lt_of_not_ge hnot
  have hmulpos : 0 < B * (rb - ra) :=
    mul_pos hB (sub_pos.mpr hlt)
  have hfac : 0 < B * (ra + rb) - c := by
    nlinarith [hraVertex, hmulpos]
  have hdiff :
      (B * ra ^ 2 - c * ra + (a : ℝ) + 1) -
          (B * rb ^ 2 - c * rb + (a : ℝ) + 1) =
        (ra - rb) * (B * (ra + rb) - c) := by
    ring
  have hneg : (ra - rb) * (B * (ra + rb) - c) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hfac
  have hrootB' :
      B * rb ^ 2 - c * rb + (a : ℝ) + 1 = 0 := by
    calc
      B * rb ^ 2 - c * rb + (a : ℝ) + 1 =
          B * rb ^ 2 - c * rb + ((a + 1 : ℕ) : ℝ) := by
        norm_num [Nat.cast_add]
        ring
      _ = 0 := hrootB
  have hdiffNonneg :
      0 ≤
        (B * ra ^ 2 - c * ra + (a : ℝ) + 1) -
          (B * rb ^ 2 - c * rb + (a : ℝ) + 1) := by
    rw [hrootB', sub_zero]
    exact hpra
  rw [hdiff] at hdiffNonneg
  exact (not_lt_of_ge hdiffNonneg) hneg

/-- The normalized fixed-layer multiplier at frequency zero is one. -/
lemma assSphericalEigenvalue_empty {m h : ℕ} (hh : h ≤ m) :
    assSphericalEigenvalue h (∅ : Finset (Fin m)) = 1 := by
  have hcard : 0 < Fintype.card (Slice m h) := by
    rw [slice_card_eq_choose]
    exact Nat.choose_pos hh
  let : Nonempty (Slice m h) := Fintype.card_pos_iff.mp hcard
  unfold assSphericalEigenvalue
  calc
    Probability.avg (fun T : Slice m h =>
        (-1 : ℝ) ^ ((∅ : Finset (Fin m)) ∩ T.1).card) =
        Probability.avg (fun _ : Slice m h => (1 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro T
      simp
    _ = 1 := Probability.avg_const 1

/-- The normalized fixed-layer multiplier at frequency one is the first
Bernoulli-noise ratio. -/
lemma assSphericalEigenvalue_singleton {m h : ℕ}
    (hm : 0 < m) (hh : h ≤ m) (i : Fin m) :
    assSphericalEigenvalue h ({i} : Finset (Fin m)) =
      ((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ) := by
  classical
  have hsum :
      (∑ k : Fin m, assSphericalEigenvalue h ({k} : Finset (Fin m))) =
        (m : ℝ) * assSphericalEigenvalue h ({i} : Finset (Fin m)) := by
    calc
      _ = ∑ _k : Fin m,
          assSphericalEigenvalue h ({i} : Finset (Fin m)) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply assSphericalEigenvalue_eq_of_card_eq
        simp
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hrec :=
    assSphericalEigenvalue_neighbor_sum_recurrence
      (h := h) (∅ : Finset (Fin m))
  simp only [Finset.sdiff_empty, Finset.sum_empty, add_zero] at hrec
  change (∑ k : Fin m,
      assSphericalEigenvalue h ({k} : Finset (Fin m))) =
    ((m : ℝ) - 2 * (h : ℝ)) *
      assSphericalEigenvalue h (∅ : Finset (Fin m)) at hrec
  rw [hsum, assSphericalEigenvalue_empty hh] at hrec
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  apply (eq_div_iff (ne_of_gt hmR)).2
  linarith

/-- The Krawtchouk discriminant stays nonnegative when moving downward
inside the lower half of the spectrum. -/
lemma assKrawtchoukDiscriminant_mono_of_le {m h a b : ℕ}
    (hab : a ≤ b) (hhalf : 2 * b ≤ m)
    (hdisc : 0 ≤ assKrawtchoukDiscriminant m h b) :
    0 ≤ assKrawtchoukDiscriminant m h a := by
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hhalfR : (2 : ℝ) * (b : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hhalf
  have hleft : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr habR
  have hright : 0 ≤ (m : ℝ) - (a : ℝ) - (b : ℝ) := by
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := by positivity
    linarith
  have hprod := mul_nonneg hleft hright
  dsimp [assKrawtchoukDiscriminant] at hdisc ⊢
  nlinarith [hprod]

/-- At frequency zero, the upper fixed root is the Bernoulli-noise ratio. -/
lemma assKrawtchoukUpperRatioRoot_zero {m h : ℕ} (hm : 0 < m) (hh : 2 * h ≤ m) :
    assKrawtchoukUpperRatioRoot m h 0 =
      ((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hc0 : 0 ≤ (m : ℝ) - 2 * (h : ℝ) := by linarith
  unfold assKrawtchoukUpperRatioRoot assKrawtchoukDiscriminant
  norm_num
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hc0]
  field_simp
  ring

/-- Polyanskiy equations (2.27)--(2.28): one recurrence step propagates
the lower fixed-root ratio and the upper Bernoulli ratio. -/
lemma assKrawtchouk_ratio_step {m h a : ℕ}
    {pPrev p pNext : ℝ}
    (hm : 0 < m) (ha : 0 < a)
    (hh : 2 * h ≤ m) (hhalf : 2 * a ≤ m)
    (hdisc : 0 ≤ assKrawtchoukDiscriminant m h a)
    (hrec :
      ((m : ℝ) - (a : ℝ)) * pNext -
          ((m : ℝ) - 2 * (h : ℝ)) * p +
          (a : ℝ) * pPrev = 0)
    (hprev0 : 0 ≤ pPrev) (hp0 : 0 ≤ p)
    (hlower :
      assKrawtchoukUpperRatioRoot m h a * pPrev ≤ p)
    (hupper :
      p ≤ (((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ)) * pPrev) :
    assKrawtchoukUpperRatioRoot m h a * p ≤ pNext ∧
      pNext ≤ (((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ)) * p := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have haLt : a < m := by omega
  have hamR : (a : ℝ) < (m : ℝ) := by exact_mod_cast haLt
  let c : ℝ := (m : ℝ) - 2 * (h : ℝ)
  let A : ℝ := (m : ℝ) - (a : ℝ)
  let R : ℝ := assKrawtchoukUpperRatioRoot m h a
  let θ : ℝ := c / (m : ℝ)
  have hA : 0 < A := by dsimp [A]; linarith
  have hc0 : 0 ≤ c := by
    have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
    dsimp [c]
    linarith
  have hcM : c ≤ (m : ℝ) := by
    dsimp [c]
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := by positivity
    linarith
  have hθ0 : 0 ≤ θ := div_nonneg hc0 (le_of_lt hmR)
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    apply (div_le_one₀ hmR).2
    exact hcM
  have hmθ : (m : ℝ) * θ = c := by
    dsimp [θ]
    field_simp
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact assKrawtchoukUpperRatioRoot_nonneg haLt hh
  have hR1 : R ≤ 1 := by
    dsimp [R]
    exact assKrawtchoukUpperRatioRoot_le_one haLt hh hhalf
  have hroot :
      A * R ^ 2 - c * R + (a : ℝ) = 0 := by
    dsimp [A, c, R]
    exact assKrawtchoukUpperRatioRoot_equation haLt hdisc
  have hrootProd : R * (c - A * R) = (a : ℝ) := by
    nlinarith [hroot]
  have hcoefPos : 0 < c - A * R := by
    by_contra hnot
    have hcoefNonpos : c - A * R ≤ 0 := le_of_not_gt hnot
    have hprodNonpos :=
      mul_nonpos_of_nonneg_of_nonpos hR0 hcoefNonpos
    nlinarith [hrootProd, hprodNonpos]
  have hmulLower :=
    mul_le_mul_of_nonneg_left hlower (le_of_lt hcoefPos)
  have hrec' : A * pNext - c * p + (a : ℝ) * pPrev = 0 := by
    exact hrec
  have hnextLower : R * p ≤ pNext := by
    have hAineq : A * (R * p) ≤ A * pNext := by
      nlinarith [hmulLower, hrootProd, hrec']
    nlinarith [hAineq, hA]
  have hpPrev : p ≤ pPrev := by
    calc
      p ≤ θ * pPrev := hupper
      _ ≤ 1 * pPrev := mul_le_mul_of_nonneg_right hθ1 hprev0
      _ = pPrev := one_mul _
  have hcp : c * p ≤ (m : ℝ) * pPrev := by
    calc
      c * p ≤ (m : ℝ) * p :=
        mul_le_mul_of_nonneg_right hcM hp0
      _ ≤ (m : ℝ) * pPrev :=
        mul_le_mul_of_nonneg_left hpPrev (le_of_lt hmR)
  have hstepIdentity :
      A * ((m : ℝ) * pNext - c * p) =
        (a : ℝ) * (c * p - (m : ℝ) * pPrev) := by
    calc
      A * ((m : ℝ) * pNext - c * p) =
          (m : ℝ) * (A * pNext) - A * c * p := by ring
      _ = (m : ℝ) * (c * p - (a : ℝ) * pPrev) -
          A * c * p := by
        have hApnext :
            A * pNext = c * p - (a : ℝ) * pPrev := by
          linarith [hrec']
        rw [hApnext]
      _ = (a : ℝ) * (c * p - (m : ℝ) * pPrev) := by
        dsimp [A]
        ring
  have hstepNonpos :
      A * ((m : ℝ) * pNext - c * p) ≤ 0 := by
    rw [hstepIdentity]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt haR)
      (sub_nonpos.mpr hcp)
  have hmUpper : (m : ℝ) * pNext ≤ c * p := by
    nlinarith [hstepNonpos, hA]
  have hnextUpper : pNext ≤ θ * p := by
    calc
      pNext = ((m : ℝ) * pNext) / (m : ℝ) := by
        field_simp
      _ ≤ (c * p) / (m : ℝ) :=
        (div_le_div_iff_of_pos_right hmR).2 hmUpper
      _ = θ * p := by
        dsimp [θ]
        ring
  exact ⟨hnextLower, hnextUpper⟩


set_option maxHeartbeats 800000 in
/-- The simultaneous positivity, power, and deletion-ratio induction behind
Polyanskiy Lemma 2.2. -/
theorem assSphericalEigenvalue_critical_ratio_induction {m h : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m) (S : Finset (Fin m))
    (hhalf : 2 * S.card ≤ m)
    (hdisc : 0 ≤ assKrawtchoukDiscriminant m h S.card) :
    0 ≤ assSphericalEigenvalue h S ∧
      assSphericalEigenvalue h S ≤
        (((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ)) ^ S.card ∧
      ∀ j ∈ S,
        assKrawtchoukUpperRatioRoot m h (S.card - 1) *
            assSphericalEigenvalue h (S.erase j) ≤
          assSphericalEigenvalue h S ∧
        assSphericalEigenvalue h S ≤
          (((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ)) *
            assSphericalEigenvalue h (S.erase j) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hh_le : h ≤ m := by omega
    let θ : ℝ := ((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ)
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
    have hθ0 : 0 ≤ θ := by
      dsimp [θ]
      positivity
    by_cases hSempty : S = ∅
    · subst S
      refine ⟨?_, ?_, ?_⟩
      · rw [assSphericalEigenvalue_empty hh_le]
        norm_num
      · rw [assSphericalEigenvalue_empty hh_le]
        norm_num
      · intro j hj
        simp at hj
    by_cases hScardOne : S.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hScardOne
      have heigen := assSphericalEigenvalue_singleton hm hh_le j
      have hroot := assKrawtchoukUpperRatioRoot_zero hm hh
      have hempty := assSphericalEigenvalue_empty hh_le
      simp only [Finset.card_singleton, pow_one, Nat.sub_self]
      rw [heigen]
      change 0 ≤ θ ∧ θ ≤ θ ∧
        ∀ k ∈ ({j} : Finset (Fin m)),
          assKrawtchoukUpperRatioRoot m h 0 *
              assSphericalEigenvalue h
                (({j} : Finset (Fin m)).erase k) ≤ θ ∧
            θ ≤ θ *
              assSphericalEigenvalue h
                (({j} : Finset (Fin m)).erase k)
      refine ⟨hθ0, le_rfl, ?_⟩
      intro k hk
      have hkj : k = j := by simpa using hk
      subst k
      simp only [Finset.erase_singleton]
      rw [hroot, hempty]
      change θ * 1 ≤ θ ∧ θ ≤ θ * 1
      simp
    have hScardTwo : 2 ≤ S.card := by
      have hSpos : 0 < S.card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hSempty)
      omega
    have hSnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    have hratio :
        ∀ j ∈ S,
          assKrawtchoukUpperRatioRoot m h (S.card - 1) *
              assSphericalEigenvalue h (S.erase j) ≤
            assSphericalEigenvalue h S ∧
          assSphericalEigenvalue h S ≤
            θ * assSphericalEigenvalue h (S.erase j) := by
      intro j hj
      let T : Finset (Fin m) := S.erase j
      have hTsub : T ⊂ S := by
        dsimp [T]
        exact Finset.erase_ssubset hj
      have hTcard : T.card = S.card - 1 := by
        dsimp [T]
        exact Finset.card_erase_of_mem hj
      have hTpos : 0 < T.card := by omega
      have hTle : T.card ≤ S.card := by omega
      have hhalfT : 2 * T.card ≤ m := by omega
      have hdiscT :
          0 ≤ assKrawtchoukDiscriminant m h T.card :=
        assKrawtchoukDiscriminant_mono_of_le hTle hhalf hdisc
      have ihT := ih T hTsub hhalfT hdiscT
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hTpos
      let U : Finset (Fin m) := T.erase k
      have hUsubT : U ⊂ T := by
        dsimp [U]
        exact Finset.erase_ssubset hk
      have hUsub : U ⊂ S := hUsubT.trans hTsub
      have hUcard : U.card = T.card - 1 := by
        dsimp [U]
        exact Finset.card_erase_of_mem hk
      have hUle : U.card ≤ S.card := by
        rw [hUcard, hTcard]
        omega
      have hhalfU : 2 * U.card ≤ m := by omega
      have hdiscU :
          0 ≤ assKrawtchoukDiscriminant m h U.card :=
        assKrawtchoukDiscriminant_mono_of_le hUle hhalf hdisc
      have ihU := ih U hUsub hhalfU hdiscU
      have hTpred : T.card - 1 + 1 = T.card := Nat.sub_add_cancel (by omega)
      have hrootMono :
          assKrawtchoukUpperRatioRoot m h T.card ≤
            assKrawtchoukUpperRatioRoot m h (T.card - 1) := by
        have hhalfRoot : 2 * (T.card - 1 + 1) ≤ m := by
          simpa [hTpred] using hhalfT
        have hdiscRoot :
            0 ≤ assKrawtchoukDiscriminant m h (T.card - 1 + 1) := by
          simpa [hTpred] using hdiscT
        simpa [hTpred] using
          (assKrawtchoukUpperRatioRoot_succ_le
            (m := m) (h := h) (a := T.card - 1)
            hh hhalfRoot hdiscRoot)
      have hrootLower :
          assKrawtchoukUpperRatioRoot m h T.card *
              assSphericalEigenvalue h U ≤
            assKrawtchoukUpperRatioRoot m h (T.card - 1) *
              assSphericalEigenvalue h U :=
        mul_le_mul_of_nonneg_right hrootMono ihU.1
      have hprevious := (ihT.2.2 k hk)
      have hlower :
          assKrawtchoukUpperRatioRoot m h T.card *
              assSphericalEigenvalue h U ≤
            assSphericalEigenvalue h T := by
        exact hrootLower.trans (by
          simpa [U] using hprevious.1)
      have hupper :
          assSphericalEigenvalue h T ≤
            θ * assSphericalEigenvalue h U := by
        simpa [U] using hprevious.2
      have hjT : j ∉ T := by simp [T]
      have hrec :=
        assSphericalEigenvalue_three_term_recurrence
          (h := h) T (i := j) (j := k) hjT hk
      have hrec' :
          ((m : ℝ) - (T.card : ℝ)) *
                assSphericalEigenvalue h S -
              ((m : ℝ) - 2 * (h : ℝ)) *
                assSphericalEigenvalue h T +
              (T.card : ℝ) * assSphericalEigenvalue h U = 0 := by
        simpa [T, U, Finset.insert_erase hj] using hrec
      have hstep :=
        assKrawtchouk_ratio_step
          (m := m) (h := h) (a := T.card)
          (pPrev := assSphericalEigenvalue h U)
          (p := assSphericalEigenvalue h T)
          (pNext := assSphericalEigenvalue h S)
          hm hTpos hh hhalfT hdiscT hrec'
          ihU.1 ihT.1 hlower (by simpa [θ] using hupper)
      simpa [T, hTcard, θ] using hstep
    obtain ⟨j, hj⟩ := hSnonempty
    let T : Finset (Fin m) := S.erase j
    have hTsub : T ⊂ S := by
      dsimp [T]
      exact Finset.erase_ssubset hj
    have hTcard : T.card = S.card - 1 := by
      dsimp [T]
      exact Finset.card_erase_of_mem hj
    have hTle : T.card ≤ S.card := by omega
    have hhalfT : 2 * T.card ≤ m := by omega
    have hdiscT :
        0 ≤ assKrawtchoukDiscriminant m h T.card :=
      assKrawtchoukDiscriminant_mono_of_le hTle hhalf hdisc
    have ihT := ih T hTsub hhalfT hdiscT
    have hroot0 :
        0 ≤ assKrawtchoukUpperRatioRoot m h (S.card - 1) := by
      apply assKrawtchoukUpperRatioRoot_nonneg
      · have hScardLe : S.card ≤ m := by omega
        omega
      · exact hh
    have hS0 : 0 ≤ assSphericalEigenvalue h S := by
      exact (mul_nonneg hroot0 ihT.1).trans ((hratio j hj).1)
    have hpowT :
        θ * assSphericalEigenvalue h T ≤ θ * θ ^ T.card :=
      mul_le_mul_of_nonneg_left (by simpa [θ] using ihT.2.1) hθ0
    have hSpow :
        assSphericalEigenvalue h S ≤ θ ^ S.card := by
      calc
        assSphericalEigenvalue h S ≤
            θ * assSphericalEigenvalue h T := by
          simpa [T] using (hratio j hj).2
        _ ≤ θ * θ ^ T.card := hpowT
        _ = θ ^ (T.card + 1) := by
          rw [pow_succ]
          ring
        _ = θ ^ S.card := by
          congr 1
          rw [hTcard]
          omega
    exact ⟨hS0, by simpa [θ] using hSpow, by simpa [θ] using hratio⟩

/-- Polyanskiy Lemma 2.2 in squared-discriminant form: before the first
Krawtchouk root, the normalized spherical multiplier is nonnegative and is
bounded by the corresponding Bernoulli-noise multiplier. -/
theorem assSphericalEigenvalue_critical_bound {m h : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m) (S : Finset (Fin m))
    (hhalf : 2 * S.card ≤ m)
    (hdisc : 0 ≤ assKrawtchoukDiscriminant m h S.card) :
    0 ≤ assSphericalEigenvalue h S ∧
      assSphericalEigenvalue h S ≤
        (((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ)) ^ S.card := by
  have hbound :=
    assSphericalEigenvalue_critical_ratio_induction hm hh S hhalf hdisc
  exact ⟨hbound.1, hbound.2.1⟩

/-- The paper's first-root threshold implies both lower-half frequency and
nonnegative Krawtchouk discriminant. -/
lemma assKrawtchoukDiscriminant_nonneg_of_le_firstRoot {m h a : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m)
    (hcritical :
      (a : ℝ) ≤ (m : ℝ) / 2 -
        Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ)))) :
    2 * a ≤ m ∧ 0 ≤ assKrawtchoukDiscriminant m h a := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := by positivity
  have hhm : (h : ℝ) ≤ (m : ℝ) := by linarith
  have hq0 :
      0 ≤ (h : ℝ) * ((m : ℝ) - (h : ℝ)) :=
    mul_nonneg hh0 (sub_nonneg.mpr hhm)
  have hsqrt0 :=
    Real.sqrt_nonneg ((h : ℝ) * ((m : ℝ) - (h : ℝ)))
  have hhalfR : (2 : ℝ) * (a : ℝ) ≤ (m : ℝ) := by
    linarith
  have hhalf : 2 * a ≤ m := by exact_mod_cast hhalfR
  have hsqrtSq :=
    Real.sq_sqrt hq0
  have hgap :
      Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))) ≤
        (m : ℝ) / 2 - (a : ℝ) := by
    linarith
  have hgap0 : 0 ≤ (m : ℝ) / 2 - (a : ℝ) := by
    linarith
  have hsquare :
      (h : ℝ) * ((m : ℝ) - (h : ℝ)) ≤
        ((m : ℝ) / 2 - (a : ℝ)) ^ 2 := by
    nlinarith
  refine ⟨hhalf, ?_⟩
  dsimp [assKrawtchoukDiscriminant]
  nlinarith [hsquare]

/-- Polyanskiy Lemma 2.2: before the first Krawtchouk root, the normalized
spherical multiplier is nonnegative and bounded by the Bernoulli multiplier. -/
theorem assSphericalEigenvalue_critical_bound_of_le_firstRoot {m h : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m) (S : Finset (Fin m))
    (hcritical :
      (S.card : ℝ) ≤ (m : ℝ) / 2 -
        Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ)))) :
    0 ≤ assSphericalEigenvalue h S ∧
      assSphericalEigenvalue h S ≤
        (1 - 2 * (h : ℝ) / (m : ℝ)) ^ S.card := by
  obtain ⟨hhalf, hdisc⟩ :=
    assKrawtchoukDiscriminant_nonneg_of_le_firstRoot hm hh hcritical
  have hbound :=
    assSphericalEigenvalue_critical_bound hm hh S hhalf hdisc
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hratio :
      ((m : ℝ) - 2 * (h : ℝ)) / (m : ℝ) =
        1 - 2 * (h : ℝ) / (m : ℝ) := by
    field_simp
  rw [hratio] at hbound
  exact hbound

/-- Polyanskiy Lemma 2.3: once `theta1` majorizes the normalized radius,
the spherical multiplier decays geometrically up to the paper's cutoff.

The recurrence proof only needs `theta1 > 0`; the paper's extra
`theta1 < 1/2` restriction is specific to its later near-half application. -/
theorem assSphericalEigenvalue_nearHalf_bound {m h : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m)
    (theta1 : ℝ) (htheta0 : 0 < theta1)
    (hradius : (m : ℝ) - 2 * (h : ℝ) ≤ (m : ℝ) * theta1)
    (S : Finset (Fin m))
    (hcut : (S.card : ℝ) ≤ 1 + theta1 / (1 + theta1 ^ 2) *
      ((m : ℝ) * theta1 - ((m : ℝ) - 2 * (h : ℝ)))) :
    |assSphericalEigenvalue h S| ≤ theta1 ^ S.card := by
  classical
  have hhle : h ≤ m := by omega
  let cutoff : ℝ :=
    1 + theta1 / (1 + theta1 ^ 2) *
      ((m : ℝ) * theta1 - ((m : ℝ) - 2 * (h : ℝ)))
  have hmain : ∀ n : ℕ, ∀ A : Finset (Fin m), A.card = n →
      (A.card : ℝ) ≤ cutoff →
      |assSphericalEigenvalue h A| ≤ theta1 ^ A.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro A hAcard hAcut
        by_cases hn0 : n = 0
        · have hAempty : A = ∅ :=
            Finset.card_eq_zero.mp (hAcard.trans hn0)
          subst A
          rw [assSphericalEigenvalue_empty hhle]
          simp
        by_cases hn1 : n = 1
        · obtain ⟨i, rfl⟩ :=
            Finset.card_eq_one.mp (hAcard.trans hn1)
          rw [assSphericalEigenvalue_singleton hm hhle]
          simp only [Finset.card_singleton, pow_one]
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hhR : 2 * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
          rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hhR) hmR.le)]
          apply (div_le_iff₀ hmR).2
          linarith
        have hn2 : 2 ≤ n := by omega
        have hApos : 0 < A.card := by omega
        obtain ⟨i, hiA⟩ := Finset.card_pos.mp hApos
        let T := A.erase i
        have hiT : i ∉ T := Finset.notMem_erase i A
        have hinsert : insert i T = A := Finset.insert_erase hiA
        have hTcard : T.card = n - 1 := by
          dsimp [T]
          rw [Finset.card_erase_of_mem hiA, hAcard]
        have hTpos : 0 < T.card := by omega
        obtain ⟨j, hjT⟩ := Finset.card_pos.mp hTpos
        let U := T.erase j
        have hUcard : U.card = n - 2 := by
          dsimp [U]
          rw [Finset.card_erase_of_mem hjT, hTcard]
          omega
        have hTlt : T.card < n := by omega
        have hUlt : U.card < n := by omega
        have hTcut : (T.card : ℝ) ≤ cutoff := by
          have hsub : T ⊆ A := Finset.erase_subset i A
          have hcast : (T.card : ℝ) ≤ (A.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact hcast.trans hAcut
        have hUcut : (U.card : ℝ) ≤ cutoff := by
          have hsub : U ⊆ A := (Finset.erase_subset j T).trans
            (Finset.erase_subset i A)
          have hcast : (U.card : ℝ) ≤ (A.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact hcast.trans hAcut
        have ihT :
            |assSphericalEigenvalue h T| ≤ theta1 ^ T.card :=
          ih T.card hTlt T rfl hTcut
        have ihU :
            |assSphericalEigenvalue h U| ≤ theta1 ^ U.card :=
          ih U.card hUlt U rfl hUcut
        have hScardLe : A.card ≤ m := by
          simpa [Finset.card_univ, Fintype.card_fin] using
            Finset.card_le_card (Finset.subset_univ A)
        have hTltm : T.card < m := by omega
        have hhR : 2 * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
        have hc0 : 0 ≤ (m : ℝ) - 2 * (h : ℝ) := by linarith
        have ht0 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg T.card
        have hTltmR : (T.card : ℝ) < (m : ℝ) := by
          exact_mod_cast hTltm
        have hcoefPos : 0 < (m : ℝ) - (T.card : ℝ) := by linarith
        have hrec :
            ((m : ℝ) - (T.card : ℝ)) * assSphericalEigenvalue h A =
              ((m : ℝ) - 2 * (h : ℝ)) * assSphericalEigenvalue h T -
                (T.card : ℝ) * assSphericalEigenvalue h U := by
          have hraw :=
            assSphericalEigenvalue_three_term_recurrence
              (h := h) T hiT hjT
          rw [hinsert] at hraw
          dsimp [U]
          linarith
        have habs :
            ((m : ℝ) - (T.card : ℝ)) *
                |assSphericalEigenvalue h A| ≤
              ((m : ℝ) - 2 * (h : ℝ)) *
                  |assSphericalEigenvalue h T| +
                (T.card : ℝ) * |assSphericalEigenvalue h U| := by
          calc
            ((m : ℝ) - (T.card : ℝ)) *
                |assSphericalEigenvalue h A| =
                |((m : ℝ) - (T.card : ℝ)) *
                  assSphericalEigenvalue h A| := by
                    rw [abs_mul, abs_of_pos hcoefPos]
            _ = |((m : ℝ) - 2 * (h : ℝ)) *
                  assSphericalEigenvalue h T -
                (T.card : ℝ) * assSphericalEigenvalue h U| := by
                    rw [hrec]
            _ ≤ |((m : ℝ) - 2 * (h : ℝ)) *
                  assSphericalEigenvalue h T| +
                |(T.card : ℝ) * assSphericalEigenvalue h U| := by
                  simpa [sub_eq_add_neg] using
                    (abs_add_le
                      (((m : ℝ) - 2 * (h : ℝ)) *
                        assSphericalEigenvalue h T)
                      (-((T.card : ℝ) *
                        assSphericalEigenvalue h U)))
            _ = ((m : ℝ) - 2 * (h : ℝ)) *
                  |assSphericalEigenvalue h T| +
                (T.card : ℝ) * |assSphericalEigenvalue h U| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg hc0,
                      abs_of_nonneg ht0]
        have hlevel :
            ((m : ℝ) - 2 * (h : ℝ)) *
                |assSphericalEigenvalue h T| +
              (T.card : ℝ) * |assSphericalEigenvalue h U| ≤
            ((m : ℝ) - 2 * (h : ℝ)) * theta1 ^ (n - 1) +
              (T.card : ℝ) * theta1 ^ (n - 2) := by
          have hsum := add_le_add
            (mul_le_mul_of_nonneg_left ihT hc0)
            (mul_le_mul_of_nonneg_left ihU ht0)
          simpa [hTcard, hUcard] using hsum
        have hcardNat : A.card = T.card + 1 := by
          rw [← hinsert, Finset.card_insert_of_notMem hiT]
        have hcardRelation :
            (A.card : ℝ) = (T.card : ℝ) + 1 := by
          exact_mod_cast hcardNat
        have hfrac :
            (T.card : ℝ) ≤ theta1 / (1 + theta1 ^ 2) *
              ((m : ℝ) * theta1 -
                ((m : ℝ) - 2 * (h : ℝ))) := by
          dsimp [cutoff] at hAcut
          linarith
        have hden : 0 < 1 + theta1 ^ 2 := by positivity
        have hfrac' :
            (T.card : ℝ) ≤
              theta1 * ((m : ℝ) * theta1 -
                ((m : ℝ) - 2 * (h : ℝ))) /
                  (1 + theta1 ^ 2) := by
          calc
            (T.card : ℝ) ≤ theta1 / (1 + theta1 ^ 2) *
                ((m : ℝ) * theta1 -
                  ((m : ℝ) - 2 * (h : ℝ))) := hfrac
            _ = theta1 * ((m : ℝ) * theta1 -
                ((m : ℝ) - 2 * (h : ℝ))) /
                  (1 + theta1 ^ 2) := by field_simp
        have hcross := (le_div_iff₀ hden).1 hfrac'
        have hkey :
            ((m : ℝ) - 2 * (h : ℝ)) * theta1 +
                (T.card : ℝ) ≤
              ((m : ℝ) - (T.card : ℝ)) * theta1 ^ 2 := by
          nlinarith
        have hnSplit : n = (n - 2) + 2 := by omega
        have hpowNm1 :
            theta1 ^ (n - 1) = theta1 ^ (n - 2) * theta1 := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
        have hpowN :
            theta1 ^ n = theta1 ^ (n - 2) * theta1 ^ 2 := by
          calc
            theta1 ^ n = theta1 ^ ((n - 2) + 2) :=
              congrArg (fun q : ℕ => theta1 ^ q) hnSplit
            _ = theta1 ^ (n - 2) * theta1 ^ 2 := pow_add _ _ _
        have hpowLeft :
            ((m : ℝ) - 2 * (h : ℝ)) * theta1 ^ (n - 1) +
                (T.card : ℝ) * theta1 ^ (n - 2) =
              theta1 ^ (n - 2) *
                (((m : ℝ) - 2 * (h : ℝ)) * theta1 +
                  (T.card : ℝ)) := by
          rw [hpowNm1]
          ring
        have hpowRight :
            ((m : ℝ) - (T.card : ℝ)) * theta1 ^ n =
              theta1 ^ (n - 2) *
                (((m : ℝ) - (T.card : ℝ)) * theta1 ^ 2) := by
          rw [hpowN]
          ring
        have hpower :
            ((m : ℝ) - 2 * (h : ℝ)) * theta1 ^ (n - 1) +
                (T.card : ℝ) * theta1 ^ (n - 2) ≤
              ((m : ℝ) - (T.card : ℝ)) * theta1 ^ n := by
          rw [hpowLeft, hpowRight]
          exact mul_le_mul_of_nonneg_left hkey
            (pow_nonneg htheta0.le (n - 2))
        have htotal :
            ((m : ℝ) - (T.card : ℝ)) *
                |assSphericalEigenvalue h A| ≤
              ((m : ℝ) - (T.card : ℝ)) * theta1 ^ n :=
          habs.trans (hlevel.trans hpower)
        have hresult :
            |assSphericalEigenvalue h A| ≤ theta1 ^ n :=
          (mul_le_mul_iff_of_pos_left hcoefPos).mp htotal
        simpa [hAcard] using hresult
  exact hmain S.card S rfl (by simpa [cutoff] using hcut)

/-- Polyanskiy S2, equation (p.8): Lemma 2.3 majorizes the near-half
low-frequency spherical mass by Boolean-noise `L²` mass. -/
theorem assSpherical_nearHalf_lowFrequency_fourier_le_noiseL2
    {m h : ℕ} (hm : 0 < m) (hh : 2 * h ≤ m)
    (theta1 : ℝ) (htheta0 : 0 < theta1)
    (hradius : (m : ℝ) - 2 * (h : ℝ) ≤ (m : ℝ) * theta1)
    (f : BooleanCube m → ℝ) :
    (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
        (S.card : ℝ) ≤ 1 + theta1 / (1 + theta1 ^ 2) *
          ((m : ℝ) * theta1 - ((m : ℝ) - 2 * (h : ℝ))))),
      (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
      Boolean.Cube.ip (Boolean.Cube.Tρ theta1 f) (Boolean.Cube.Tρ theta1 f) := by
  classical
  let low : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) =>
      (S.card : ℝ) ≤ 1 + theta1 / (1 + theta1 ^ 2) *
        ((m : ℝ) * theta1 - ((m : ℝ) - 2 * (h : ℝ))))
  change (∑ S ∈ low,
      (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
    Boolean.Cube.ip (Boolean.Cube.Tρ theta1 f) (Boolean.Cube.Tρ theta1 f)
  rw [Boolean.Cube.ip_Tρ_eq_sum]
  calc
    (∑ S ∈ low,
        (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
        ∑ S ∈ low,
          theta1 ^ (2 * S.card) * (Boolean.Cube.fhat f S) ^ 2 := by
      apply Finset.sum_le_sum
      intro S hS
      have hcut :
          (S.card : ℝ) ≤ 1 + theta1 / (1 + theta1 ^ 2) *
            ((m : ℝ) * theta1 - ((m : ℝ) - 2 * (h : ℝ))) :=
        (Finset.mem_filter.mp hS).2
      have hbound :=
        assSphericalEigenvalue_nearHalf_bound
          hm hh theta1 htheta0 hradius S hcut
      have hpow0 : 0 ≤ theta1 ^ S.card :=
        pow_nonneg htheta0.le _
      have hsquare :
          (assSphericalEigenvalue h S) ^ 2 ≤
            (theta1 ^ S.card) ^ 2 := by
        exact (sq_le_sq).2 (by
          simpa [abs_of_nonneg hpow0] using hbound)
      have hpow :
          (theta1 ^ S.card) ^ 2 = theta1 ^ (2 * S.card) := by
        calc
          (theta1 ^ S.card) ^ 2 = theta1 ^ (S.card * 2) := by
            rw [pow_mul]
          _ = theta1 ^ (2 * S.card) := by
            congr 1
            omega
      rw [← hpow]
      exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin m),
        theta1 ^ (2 * S.card) * (Boolean.Cube.fhat f S) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro S hSuniv hSlow
      exact mul_nonneg (pow_nonneg htheta0.le _) (sq_nonneg _)

/-- Polyanskiy equations (3.11)--(3.12), low-frequency part: Lemma 2.2
majorizes the spherical Fourier mass by Boolean-noise `L²` mass. -/
theorem assSpherical_lowFrequency_fourier_le_noiseL2 {m h : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m)
    (f : BooleanCube m → ℝ) :
    (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
        (S.card : ℝ) ≤ (m : ℝ) / 2 -
          Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))),
      (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
      Boolean.Cube.ip
        (Boolean.Cube.Tρ (1 - 2 * (h : ℝ) / (m : ℝ)) f)
        (Boolean.Cube.Tρ (1 - 2 * (h : ℝ) / (m : ℝ)) f) := by
  classical
  let ρ : ℝ := 1 - 2 * (h : ℝ) / (m : ℝ)
  let low : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) =>
      (S.card : ℝ) ≤ (m : ℝ) / 2 -
        Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    apply sub_nonneg.mpr
    apply (div_le_one₀ hmR).2
    exact hhR
  change (∑ S ∈ low,
      (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
    Boolean.Cube.ip (Boolean.Cube.Tρ ρ f) (Boolean.Cube.Tρ ρ f)
  rw [Boolean.Cube.ip_Tρ_eq_sum]
  calc
    (∑ S ∈ low,
        (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
        ∑ S ∈ low, ρ ^ (2 * S.card) * (Boolean.Cube.fhat f S) ^ 2 := by
      apply Finset.sum_le_sum
      intro S hS
      have hcritical :
          (S.card : ℝ) ≤ (m : ℝ) / 2 -
            Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))) := by
        exact (Finset.mem_filter.mp hS).2
      have hbound :=
        assSphericalEigenvalue_critical_bound_of_le_firstRoot
          hm hh S hcritical
      have hpow0 : 0 ≤ ρ ^ S.card := pow_nonneg hρ0 _
      have hsquare :
          (assSphericalEigenvalue h S) ^ 2 ≤ (ρ ^ S.card) ^ 2 := by
        have hupper : assSphericalEigenvalue h S ≤ ρ ^ S.card := by
          simpa [ρ] using hbound.2
        nlinarith [hbound.1, hpow0]
      have hpow :
          (ρ ^ S.card) ^ 2 = ρ ^ (2 * S.card) := by
        calc
          (ρ ^ S.card) ^ 2 = ρ ^ (S.card * 2) := by
            rw [pow_mul]
          _ = ρ ^ (2 * S.card) := by
            congr 1
            omega
      rw [← hpow]
      exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin m),
        ρ ^ (2 * S.card) * (Boolean.Cube.fhat f S) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro S hSuniv hSlow
      exact mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)

/-- The low-frequency spherical mass is bounded by the Bonami--Beckner
bound appearing in Polyanskiy equation (3.10). -/
theorem assSpherical_lowFrequency_fourier_le_bonami {m h : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m)
    (f : BooleanCube m → ℝ) :
    (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
        (S.card : ℝ) ≤ (m : ℝ) / 2 -
          Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))),
      (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
      (Boolean.Cube.avg (fun z : BooleanCube m =>
        |f z| ^ (1 + (1 - 2 * (h : ℝ) / (m : ℝ)) ^ 2))) ^
          (2 / (1 + (1 - 2 * (h : ℝ) / (m : ℝ)) ^ 2)) := by
  let ρ : ℝ := 1 - 2 * (h : ℝ) / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    apply sub_nonneg.mpr
    apply (div_le_one₀ hmR).2
    exact hhR
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    apply sub_le_self
    positivity
  calc
    _ ≤ Boolean.Cube.ip (Boolean.Cube.Tρ ρ f) (Boolean.Cube.Tρ ρ f) := by
      simpa [ρ] using assSpherical_lowFrequency_fourier_le_noiseL2 hm hh f
    _ ≤ (Boolean.Cube.avg (fun z : BooleanCube m => |f z| ^ (1 + ρ ^ 2))) ^
        (2 / (1 + ρ ^ 2)) :=
      Boolean.Cube.bonami_beckner ρ hρ0 hρ1 f
    _ = _ := by rfl

/-- Polyanskiy Lemma 2.7, equation (2.47), in the squared level-energy form
used by the critical-strip estimate: Boolean noise damps the exact
Fourier level by `ρ ^ (2 * t)`, and Bonami--Beckner controls the full noisy
energy. -/
theorem assFourierExactLevel_weightedEnergy_le_bonami
    {m t : ℕ} (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : BooleanCube m → ℝ) :
    ρ ^ (2 * t) *
        (∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)),
          (Boolean.Cube.fhat f S) ^ 2) ≤
      (Boolean.Cube.avg (fun z : BooleanCube m =>
        |f z| ^ (1 + ρ ^ 2))) ^ (2 / (1 + ρ ^ 2)) := by
  calc
    ρ ^ (2 * t) *
        (∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)),
          (Boolean.Cube.fhat f S) ^ 2) =
        ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)),
          ρ ^ (2 * S.card) * (Boolean.Cube.fhat f S) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hcard : S.card = t := (Finset.mem_filter.mp hS).2
      rw [hcard]
    _ ≤ ∑ S : Finset (Fin m),
        ρ ^ (2 * S.card) * (Boolean.Cube.fhat f S) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro S hSuniv hSfilter
      exact mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)
    _ = Boolean.Cube.ip (Boolean.Cube.Tρ ρ f) (Boolean.Cube.Tρ ρ f) := by
      rw [Boolean.Cube.ip_Tρ_eq_sum]
    _ ≤ (Boolean.Cube.avg (fun z : BooleanCube m =>
        |f z| ^ (1 + ρ ^ 2))) ^ (2 / (1 + ρ ^ 2)) :=
      Boolean.Cube.bonami_beckner ρ hρ0 hρ1 f

/-- Every normalized Walsh coefficient is bounded by the Boolean-cube `L¹`
norm.  This is the coefficient estimate in the `L¹ → L²` endpoint of
Polyanskiy equation (2.48). -/
lemma ass_fhat_abs_le_avg_abs {m : ℕ}
    (f : BooleanCube m → ℝ) (S : Finset (Fin m)) :
    |Boolean.Cube.fhat f S| ≤ Boolean.Cube.avg (fun z => |f z|) := by
  unfold Boolean.Cube.fhat Boolean.Cube.ip
  rw [Boolean.Cube.avg_eq_UST_avg, Boolean.Cube.avg_eq_UST_avg]
  calc
    |Probability.avg (fun z : BooleanCube m => f z * Boolean.Cube.χ S z)| ≤
        Probability.avg (fun z : BooleanCube m => |f z * Boolean.Cube.χ S z|) :=
      Probability.abs_avg_le_avg_abs _
    _ = Probability.avg (fun z : BooleanCube m => |f z|) := by
      apply Probability.avg_eq_of_const
      intro z
      rw [abs_mul]
      have hχsq : Boolean.Cube.χ S z ^ 2 = (1 : ℝ) := Boolean.Cube.χ_sq S z
      have hχabssq : |Boolean.Cube.χ S z| ^ 2 = (1 : ℝ) := by
        rw [sq_abs, hχsq]
      have hχabs : |Boolean.Cube.χ S z| = (1 : ℝ) := by
        nlinarith [abs_nonneg (Boolean.Cube.χ S z)]
      rw [hχabs, mul_one]

/-- Polyanskiy equation (2.48), `L¹ → L²` endpoint: the energy on the exact
Fourier level `t` is at most `choose m t` times the squared `L¹` norm. -/
theorem assFourierExactLevel_energy_le_choose_mul_avgAbs_sq
    {m t : ℕ} (f : BooleanCube m → ℝ) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat f S) ^ 2) ≤
      (Nat.choose m t : ℝ) *
        (Boolean.Cube.avg (fun z : BooleanCube m => |f z|)) ^ 2 := by
  let level : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) => S.card = t)
  have havg0 : 0 ≤ Boolean.Cube.avg (fun z : BooleanCube m => |f z|) := by
    unfold Boolean.Cube.avg
    positivity
  have hterm : ∀ S ∈ level,
      (Boolean.Cube.fhat f S) ^ 2 ≤
        (Boolean.Cube.avg (fun z : BooleanCube m => |f z|)) ^ 2 := by
    intro S hS
    have habs := ass_fhat_abs_le_avg_abs f S
    have habssq : |Boolean.Cube.fhat f S| ^ 2 = (Boolean.Cube.fhat f S) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (Boolean.Cube.fhat f S)]
  change (∑ S ∈ level, (Boolean.Cube.fhat f S) ^ 2) ≤ _
  calc
    (∑ S ∈ level, (Boolean.Cube.fhat f S) ^ 2) ≤
        ∑ S ∈ level,
          (Boolean.Cube.avg (fun z : BooleanCube m => |f z|)) ^ 2 := by
      exact Finset.sum_le_sum (fun S hS => hterm S hS)
    _ = (level.card : ℝ) *
        (Boolean.Cube.avg (fun z : BooleanCube m => |f z|)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose m t : ℝ) *
        (Boolean.Cube.avg (fun z : BooleanCube m => |f z|)) ^ 2 := by
      congr 1
      norm_cast
      dsimp [level]
      rw [show Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t) =
          (Finset.univ : Finset (Fin m)).powersetCard t by
        ext S
        simp [Finset.mem_powersetCard]]
      simp [Finset.card_powersetCard]

/-- Scalar interpolation between the two endpoint estimates used for an
indicator Fourier level.  The split at `N * δ = 1` is the finite form of the
geometric interpolation in Polyanskiy equation (2.48). -/
lemma ass_min_endpoint_interpolation
    (E N δ θ : ℝ)
    (hE0 : 0 ≤ E) (hN0 : 0 ≤ N) (hδ0 : 0 ≤ δ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hEδ : E ≤ δ) (hENδ : E ≤ N * δ ^ 2) :
    E ≤ N ^ θ * δ ^ (1 + θ) := by
  by_cases hδ : δ = 0
  · subst δ
    have hE : E = 0 := le_antisymm (by simpa using hEδ) hE0
    subst E
    positivity
  by_cases hN : N = 0
  · subst N
    have hE : E = 0 := le_antisymm (by simpa using hENδ) hE0
    subst E
    positivity
  have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
  have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hN)
  let x : ℝ := N * δ
  have hxpos : 0 < x := mul_pos hNpos hδpos
  have hδone : δ ^ (1 : ℝ) = δ := Real.rpow_one δ
  have hrhs :
      N ^ θ * δ ^ (1 + θ) = δ * x ^ θ := by
    calc
      N ^ θ * δ ^ (1 + θ) =
          N ^ θ * (δ ^ (1 : ℝ) * δ ^ θ) := by
        rw [Real.rpow_add hδpos]
      _ = δ * (N ^ θ * δ ^ θ) := by
        rw [hδone]
        ring
      _ = δ * x ^ θ := by
        rw [show x = N * δ by rfl, Real.mul_rpow hN0 hδ0]
  rw [hrhs]
  by_cases hx : x ≤ 1
  · have hxpow : x ≤ x ^ θ := by
      simpa using
        (Real.rpow_le_rpow_of_exponent_ge hxpos hx hθ1)
    calc
      E ≤ N * δ ^ 2 := hENδ
      _ = δ * x := by
        dsimp [x]
        ring
      _ ≤ δ * x ^ θ := mul_le_mul_of_nonneg_left hxpow hδ0
  · have hxone : 1 ≤ x := le_of_not_ge hx
    have hxpow : 1 ≤ x ^ θ := by
      have h :=
        Real.rpow_le_rpow_of_exponent_le hxone hθ0
      simpa using h
    calc
      E ≤ δ := hEδ
      _ = δ * 1 := by ring
      _ ≤ δ * x ^ θ := mul_le_mul_of_nonneg_left hxpow hδ0

/-- Parseval's `L² → L²` endpoint for one exact Fourier level of an
indicator. -/
lemma assIndicatorExactLevel_energy_le_measure
    {m t : ℕ} (A : Finset (BooleanCube m)) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
      Boolean.Cube.measure A := by
  calc
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        ∑ S : Finset (Fin m),
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
      intro S hSuniv hSfilter
      exact sq_nonneg _
    _ = Boolean.Cube.ip (Boolean.Cube.indicator A) (Boolean.Cube.indicator A) := by
      rw [Boolean.Cube.parseval_coeffs]
    _ = Boolean.Cube.avg (Boolean.Cube.indicator A) := by
      unfold Boolean.Cube.ip
      congr 1
      funext z
      by_cases hz : z ∈ A <;> simp [Boolean.Cube.indicator, hz]
    _ = Boolean.Cube.measure A := Boolean.Cube.avg_indicator A

/-- Polyanskiy equation (2.48), specialized to the indicator input used
by the ASS23 small-set estimate.  The exact level energy interpolates between
its Parseval bound and its `choose m t` coefficient-counting bound. -/
theorem assIndicatorExactLevel_energy_interpolated
    {m t : ℕ} (A : Finset (BooleanCube m)) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
      (Nat.choose m t : ℝ) ^ θ *
        (Boolean.Cube.measure A) ^ (1 + θ) := by
  let E : ℝ :=
    ∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2
  have hE0 : 0 ≤ E := by
    dsimp [E]
    positivity
  have hmeasure0 : 0 ≤ Boolean.Cube.measure A := by
    unfold Boolean.Cube.measure
    exact div_nonneg (by exact_mod_cast Nat.zero_le A.card)
      (by exact_mod_cast Nat.zero_le (Fintype.card (BooleanCube m)))
  have hEmeasure : E ≤ Boolean.Cube.measure A := by
    exact assIndicatorExactLevel_energy_le_measure A
  have havgabs :
      Boolean.Cube.avg (fun z : BooleanCube m => |Boolean.Cube.indicator A z|) =
        Boolean.Cube.measure A := by
    calc
      Boolean.Cube.avg (fun z : BooleanCube m => |Boolean.Cube.indicator A z|) =
          Boolean.Cube.avg (Boolean.Cube.indicator A) := by
        congr 1
        funext z
        by_cases hz : z ∈ A <;> simp [Boolean.Cube.indicator, hz]
      _ = Boolean.Cube.measure A := Boolean.Cube.avg_indicator A
  have hEchoose :
      E ≤ (Nat.choose m t : ℝ) * (Boolean.Cube.measure A) ^ 2 := by
    have h :=
      assFourierExactLevel_energy_le_choose_mul_avgAbs_sq
        (m := m) (t := t) (Boolean.Cube.indicator A)
    rwa [havgabs] at h
  exact ass_min_endpoint_interpolation E (Nat.choose m t : ℝ)
    (Boolean.Cube.measure A) θ hE0 (by positivity) hmeasure0 hθ0 hθ1
    hEmeasure hEchoose

/-- Geometric interpolation of two nonnegative scalar bounds.  This is the
finite action-level replacement for the Riesz--Thorin step in Polyanskiy
Lemma 2.7 when the only input used downstream is an indicator. -/
lemma ass_geometric_interpolation_of_two_bounds
    (E A B s : ℝ)
    (hE0 : 0 ≤ E) (hEA : E ≤ A) (hEB : E ≤ B)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    E ≤ A ^ (1 - s) * B ^ s := by
  have hA0 : 0 ≤ A := hE0.trans hEA
  have hB0 : 0 ≤ B := hE0.trans hEB
  by_cases hEz : E = 0
  · rw [hEz]
    exact mul_nonneg (Real.rpow_nonneg hA0 _)
      (Real.rpow_nonneg hB0 _)
  · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hEz)
    have hleft : E ^ (1 - s) ≤ A ^ (1 - s) :=
      Real.rpow_le_rpow hE0 hEA (sub_nonneg.mpr hs1)
    have hright : E ^ s ≤ B ^ s :=
      Real.rpow_le_rpow hE0 hEB hs0
    calc
      E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
      _ = E ^ (1 - s + s) := by
        congr 1
        ring
      _ = E ^ (1 - s) * E ^ s := Real.rpow_add hEpos _ _
      _ ≤ A ^ (1 - s) * B ^ s :=
        mul_le_mul hleft hright (Real.rpow_nonneg hE0 _)
          (Real.rpow_nonneg hA0 _)

/-- Polyanskiy equation (2.47) specialized to the indicator action used in
ASS23: after dividing by the positive exact-level damping factor, the level
energy is bounded by the corresponding power of the set measure. -/
theorem assIndicatorExactLevel_energy_le_bonami
    {m t : ℕ} (A : Finset (BooleanCube m))
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
      (Boolean.Cube.measure A) ^ (2 / (1 + ρ ^ 2)) / ρ ^ (2 * t) := by
  have havg :
      Boolean.Cube.avg (fun z : BooleanCube m =>
        |Boolean.Cube.indicator A z| ^ (1 + ρ ^ 2)) =
        Boolean.Cube.measure A := by
    rw [← Boolean.Cube.avg_indicator]
    congr 1
    funext z
    by_cases hz : z ∈ A
    · simp [Boolean.Cube.indicator, hz]
    · have hexp : 1 + ρ ^ 2 ≠ 0 := by positivity
      simp [Boolean.Cube.indicator, hz, hexp]
  have h := assFourierExactLevel_weightedEnergy_le_bonami
    (t := t) ρ hρ0.le hρ1 (Boolean.Cube.indicator A)
  rw [havg] at h
  apply (le_div_iff₀ (pow_pos hρ0 (2 * t))).2
  simpa [mul_comm] using h

/-- Polyanskiy Lemma 2.7, equation (2.46), at the indicator action used by
Lemma 2.9.  The exact Fourier level is bounded by the geometric interpolation
of its KKL/Bonami endpoint and its exact `L¹ → L²` coefficient-count endpoint. -/
theorem assIndicatorExactLevel_energy_convexified
    {m t : ℕ} (A : Finset (BooleanCube m))
    (ρ s : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
      ((Boolean.Cube.measure A) ^ (2 / (1 + ρ ^ 2)) /
          ρ ^ (2 * t)) ^ (1 - s) *
        ((Nat.choose m t : ℝ) * (Boolean.Cube.measure A) ^ 2) ^ s := by
  let E : ℝ :=
    ∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2
  have hE0 : 0 ≤ E := by
    dsimp [E]
    positivity
  have hKKL :
      E ≤ (Boolean.Cube.measure A) ^ (2 / (1 + ρ ^ 2)) /
        ρ ^ (2 * t) := by
    exact assIndicatorExactLevel_energy_le_bonami A ρ hρ0 hρ1
  have havgabs :
      Boolean.Cube.avg (fun z : BooleanCube m => |Boolean.Cube.indicator A z|) =
        Boolean.Cube.measure A := by
    calc
      Boolean.Cube.avg (fun z : BooleanCube m => |Boolean.Cube.indicator A z|) =
          Boolean.Cube.avg (Boolean.Cube.indicator A) := by
        congr 1
        funext z
        by_cases hz : z ∈ A <;> simp [Boolean.Cube.indicator, hz]
      _ = Boolean.Cube.measure A := Boolean.Cube.avg_indicator A
  have hL1 :
      E ≤ (Nat.choose m t : ℝ) * (Boolean.Cube.measure A) ^ 2 := by
    have h :=
      assFourierExactLevel_energy_le_choose_mul_avgAbs_sq
        (m := m) (t := t) (Boolean.Cube.indicator A)
    rwa [havgabs] at h
  exact ass_geometric_interpolation_of_two_bounds
    E _ _ s hE0 hKKL hL1 hs0 hs1

/-- The finite multiplier-times-action estimate in Polyanskiy Lemma 2.9.
The complete exact Fourier level remains summed while the common spherical
multiplier bound is factored out, after which the indicator-action
convexification is applied. -/
theorem assSphericalIndicator_exactLevel_le_convexified
    {m h t : ℕ} (hh : h ≤ m) (ht : t ≤ m)
    (A : Finset (BooleanCube m))
    (ρ s : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (assSphericalEigenvalue h S) ^ 2 *
        (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
      (((2 : ℝ) ^ m / (Nat.choose m h : ℝ)) /
          (Nat.choose m t : ℝ)) *
        (((Boolean.Cube.measure A) ^ (2 / (1 + ρ ^ 2)) /
            ρ ^ (2 * t)) ^ (1 - s) *
          ((Nat.choose m t : ℝ) * (Boolean.Cube.measure A) ^ 2) ^ s) := by
  let level : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) => S.card = t)
  let M : ℝ := (2 : ℝ) ^ m / (Nat.choose m h : ℝ)
  let N : ℝ := Nat.choose m t
  let E : ℝ :=
    ∑ S ∈ level, (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.choose_pos ht
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact div_nonneg (by positivity)
      (by exact_mod_cast Nat.zero_le (Nat.choose m h))
  have hmultiplier (S : Finset (Fin m)) (hS : S ∈ level) :
      (assSphericalEigenvalue h S) ^ 2 ≤ M / N := by
    have hcard : S.card = t := (Finset.mem_filter.mp hS).2
    apply (le_div_iff₀ hNpos).2
    have h := assSphericalEigenvalue_sq_mul_choose_le hh S
    dsimp [M, N]
    rw [hcard] at h
    simpa [mul_comm] using h
  have hweighted :
      (∑ S ∈ level,
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        (M / N) * E := by
    calc
      (∑ S ∈ level,
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
          ∑ S ∈ level, (M / N) *
            (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2 := by
        apply Finset.sum_le_sum
        intro S hS
        exact mul_le_mul_of_nonneg_right
          (hmultiplier S hS) (sq_nonneg _)
      _ = (M / N) * E := by
        dsimp [E]
        rw [Finset.mul_sum]
  have hE :
      E ≤ ((Boolean.Cube.measure A) ^ (2 / (1 + ρ ^ 2)) /
            ρ ^ (2 * t)) ^ (1 - s) *
          ((Nat.choose m t : ℝ) * (Boolean.Cube.measure A) ^ 2) ^ s := by
    exact assIndicatorExactLevel_energy_convexified
      A ρ s hρ0 hρ1 hs0 hs1
  calc
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (assSphericalEigenvalue h S) ^ 2 *
        (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        (M / N) * E := hweighted
    _ ≤ (M / N) *
        (((Boolean.Cube.measure A) ^ (2 / (1 + ρ ^ 2)) /
            ρ ^ (2 * t)) ^ (1 - s) *
          ((Nat.choose m t : ℝ) * (Boolean.Cube.measure A) ^ 2) ^ s) := by
      exact mul_le_mul_of_nonneg_left hE
        (div_nonneg hM0 hNpos.le)
    _ = _ := by rfl

/-- The exact entropy normalization in the binomial estimate (2.6) used by
Polyanskiy Lemma 2.9.  At the empirical density `x = k/m`, the two binomial
weight powers are precisely `exp (-m * binEntropy x)`. -/
theorem ass_binomialWeight_eq_exp_neg_binEntropy
    {m k : ℕ} (hm : 0 < m) (hk0 : 0 < k) (hkm : k < m) :
    let x : ℝ := (k : ℝ) / (m : ℝ)
    x ^ k * (1 - x) ^ (m - k) =
      Real.exp (-(m : ℝ) * Real.binEntropy x) := by
  dsimp
  let x : ℝ := (k : ℝ) / (m : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkmR : (k : ℝ) < m := by exact_mod_cast hkm
  have hx0 : 0 < x := div_pos hkR hmR
  have hx1 : x < 1 := (div_lt_one hmR).2 hkmR
  have hmx : (m : ℝ) * x = k := by
    dsimp [x]
    field_simp
  have hmone : (m : ℝ) * (1 - x) = (m - k : ℕ) := by
    rw [Nat.cast_sub hkm.le]
    linarith
  have hexponent :
      -(m : ℝ) * Real.binEntropy x =
        (k : ℝ) * Real.log x +
          (m - k : ℕ) * Real.log (1 - x) := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    rw [← hmx, ← hmone]
    ring
  rw [hexponent, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hx0, Real.exp_log (sub_pos.mpr hx1)]

/-- The `j`th probability mass in the binomial distribution with `m` trials
and success probability `p`. -/
noncomputable def assBinomialMass (m j : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)

/-- The adjacent cross-multiplied recurrence for binomial probability masses.
This is the exact finite recurrence used to locate the mode at `k` when
`p = k / m`. -/
theorem assBinomialMass_succ_cross {m j : ℕ} (hj : j < m) (p : ℝ) :
    assBinomialMass m (j + 1) p *
        (((j + 1 : ℕ) : ℝ) * (1 - p)) =
      assBinomialMass m j p * (((m - j : ℕ) : ℝ) * p) := by
  have hsub : m - j = (m - (j + 1)) + 1 := by omega
  have hchoose :
      (Nat.choose m (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m j
  unfold assBinomialMass
  calc
    (Nat.choose m (j + 1) : ℝ) * p ^ (j + 1) *
          (1 - p) ^ (m - (j + 1)) *
          (((j + 1 : ℕ) : ℝ) * (1 - p)) =
        ((Nat.choose m (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          (p ^ j * p *
            ((1 - p) ^ (m - (j + 1)) * (1 - p))) := by
      rw [pow_succ]
      ring
    _ = ((Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ)) *
          (p ^ j * p *
            ((1 - p) ^ (m - (j + 1)) * (1 - p))) := by
      rw [hchoose]
    _ = (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j) *
          (((m - j : ℕ) : ℝ) * p) := by
      rw [hsub, pow_succ]
      ring

/-- At the empirical parameter `p = k/m`, the `k`th binomial mass majorizes
every mass in the complete support `0, ..., m`. -/
theorem assBinomialMass_le_mode {m k j : ℕ}
    (hm : 0 < m) (hk0 : 0 < k) (hkm : k < m) (hjm : j ≤ m) :
    assBinomialMass m j ((k : ℝ) / m) ≤
      assBinomialMass m k ((k : ℝ) / m) := by
  have hincreasing {i : ℕ} (hi : i < k) :
      assBinomialMass m i ((k : ℝ) / m) ≤
        assBinomialMass m (i + 1) ((k : ℝ) / m) := by
    let p : ℝ := (k : ℝ) / m
    change assBinomialMass m i p ≤ assBinomialMass m (i + 1) p
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hkmR : (k : ℝ) < m := by exact_mod_cast hkm
    have hp0 : 0 ≤ p := (div_pos hkR hmR).le
    have hp1 : p < 1 := (div_lt_one hmR).2 hkmR
    have him : i < m := lt_trans hi hkm
    have hmass0 : 0 ≤ assBinomialMass m i p := by
      unfold assBinomialMass
      positivity
    have hfactorPos :
        0 < (((i + 1 : ℕ) : ℝ) * (1 - p)) := by positivity
    have hfactor :
        (((i + 1 : ℕ) : ℝ) * (1 - p)) ≤
          (((m - i : ℕ) : ℝ) * p) := by
      have hik : (i + 1 : ℕ) ≤ k := by omega
      have hikR : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hik
      have himR : (i : ℝ) < m := by exact_mod_cast him
      have hgap : 0 ≤ (k : ℝ) - (i : ℝ) - 1 := by
        norm_num at hikR ⊢
        linarith
      have hprod :
          0 ≤ (m : ℝ) * ((k : ℝ) - (i : ℝ) - 1) :=
        mul_nonneg hmR.le hgap
      dsimp [p]
      rw [Nat.cast_sub him.le]
      field_simp
      nlinarith
    apply le_of_mul_le_mul_right _ hfactorPos
    calc
      assBinomialMass m i p * (((i + 1 : ℕ) : ℝ) * (1 - p)) ≤
          assBinomialMass m i p * (((m - i : ℕ) : ℝ) * p) :=
        mul_le_mul_of_nonneg_left hfactor hmass0
      _ = assBinomialMass m (i + 1) p *
          (((i + 1 : ℕ) : ℝ) * (1 - p)) :=
        (assBinomialMass_succ_cross him p).symm
  have hdecreasing {i : ℕ} (hki : k ≤ i) (him : i < m) :
      assBinomialMass m (i + 1) ((k : ℝ) / m) ≤
        assBinomialMass m i ((k : ℝ) / m) := by
    let p : ℝ := (k : ℝ) / m
    change assBinomialMass m (i + 1) p ≤ assBinomialMass m i p
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hkmR : (k : ℝ) < m := by exact_mod_cast hkm
    have hp0 : 0 ≤ p := (div_pos hkR hmR).le
    have hp1 : p < 1 := (div_lt_one hmR).2 hkmR
    have hmass0 : 0 ≤ assBinomialMass m i p := by
      unfold assBinomialMass
      positivity
    have hfactorPos :
        0 < (((i + 1 : ℕ) : ℝ) * (1 - p)) := by positivity
    have hfactor :
        (((m - i : ℕ) : ℝ) * p) ≤
          (((i + 1 : ℕ) : ℝ) * (1 - p)) := by
      have hkiR : (k : ℝ) ≤ i := by exact_mod_cast hki
      have himR : (i : ℝ) < m := by exact_mod_cast him
      have hgapOne : 1 ≤ (i : ℝ) + 1 - (k : ℝ) := by linarith
      have hprod :
          (k : ℝ) ≤ (m : ℝ) * ((i : ℝ) + 1 - (k : ℝ)) := by
        calc
          (k : ℝ) ≤ (m : ℝ) := hkmR.le
          _ = (m : ℝ) * 1 := by ring
          _ ≤ (m : ℝ) * ((i : ℝ) + 1 - (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hgapOne hmR.le
      dsimp [p]
      rw [Nat.cast_sub him.le, Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith
    apply le_of_mul_le_mul_right _ hfactorPos
    calc
      assBinomialMass m (i + 1) p *
          (((i + 1 : ℕ) : ℝ) * (1 - p)) =
          assBinomialMass m i p * (((m - i : ℕ) : ℝ) * p) :=
        assBinomialMass_succ_cross him p
      _ ≤ assBinomialMass m i p *
          (((i + 1 : ℕ) : ℝ) * (1 - p)) :=
        mul_le_mul_of_nonneg_left hfactor hmass0
  by_cases hjk : j ≤ k
  · let modeProp : ∀ n : ℕ, j ≤ n → Prop := fun n _ =>
      n ≤ k →
        assBinomialMass m j ((k : ℝ) / m) ≤
          assBinomialMass m n ((k : ℝ) / m)
    have hmode : modeProp k hjk := Nat.le_induction (m := j)
      (by intro _; exact le_rfl)
      (by
        intro n hjn ih hn1k
        exact (ih (by omega)).trans (hincreasing (by omega)))
      k hjk
    exact hmode le_rfl
  · have hkj : k ≤ j := by omega
    let modeProp : ∀ n : ℕ, k ≤ n → Prop := fun n _ =>
      n ≤ m →
        assBinomialMass m n ((k : ℝ) / m) ≤
          assBinomialMass m k ((k : ℝ) / m)
    have hmode : modeProp j hkj := Nat.le_induction (m := k)
      (by intro _; exact le_rfl)
      (by
        intro n hkn ih hn1m
        exact (hdecreasing hkn (by omega)).trans (ih (by omega)))
      j hkj
    exact hmode hjm

/-- The modal binomial mass at the empirical parameter `k/m` is at least the
reciprocal of the support size.  This is the polynomial-loss finite form of
the lower estimate in Polyanskiy equation (2.6). -/
theorem assBinomialMode_mass_ge_inv_succ {m k : ℕ}
    (hm : 0 < m) (hk0 : 0 < k) (hkm : k < m) :
    1 / ((m + 1 : ℕ) : ℝ) ≤
      assBinomialMass m k ((k : ℝ) / m) := by
  let p : ℝ := (k : ℝ) / m
  have hsum :
      ∑ j ∈ Finset.range (m + 1), assBinomialMass m j p = 1 := by
    have h := add_pow p (1 - p) m
    rw [show p + (1 - p) = (1 : ℝ) by ring, one_pow] at h
    calc
      ∑ j ∈ Finset.range (m + 1), assBinomialMass m j p =
          ∑ j ∈ Finset.range (m + 1),
            p ^ j * (1 - p) ^ (m - j) *
              (Nat.choose m j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold assBinomialMass
        ring
      _ = 1 := h.symm
  have hsumle :
      1 ≤ ((m + 1 : ℕ) : ℝ) * assBinomialMass m k p := by
    rw [← hsum]
    calc
      (∑ j ∈ Finset.range (m + 1), assBinomialMass m j p) ≤
          ∑ _j ∈ Finset.range (m + 1), assBinomialMass m k p := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : j ≤ m := by
          rw [Finset.mem_range] at hj
          omega
        simpa [p] using assBinomialMass_le_mode hm hk0 hkm hjm
      _ = ((m + 1 : ℕ) : ℝ) * assBinomialMass m k p := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  apply (div_le_iff₀
    (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).2
  simpa [mul_comm] using hsumle

/-- Polyanskiy equation (2.6), with a sufficient polynomial prefactor: the
binomial coefficient dominates its binary-entropy exponential divided by
`m+1`. -/
theorem ass_exp_binEntropy_div_succ_le_choose {m k : ℕ}
    (hm : 0 < m) (hk0 : 0 < k) (hkm : k < m) :
    let x : ℝ := (k : ℝ) / (m : ℝ)
    Real.exp ((m : ℝ) * Real.binEntropy x) /
        ((m + 1 : ℕ) : ℝ) ≤ (Nat.choose m k : ℝ) := by
  dsimp
  let x : ℝ := (k : ℝ) / (m : ℝ)
  have hmode :
      1 / ((m + 1 : ℕ) : ℝ) ≤ assBinomialMass m k x := by
    simpa [x] using assBinomialMode_mass_ge_inv_succ hm hk0 hkm
  have hweight :
      x ^ k * (1 - x) ^ (m - k) =
        Real.exp (-(m : ℝ) * Real.binEntropy x) := by
    simpa [x] using
      ass_binomialWeight_eq_exp_neg_binEntropy hm hk0 hkm
  have hEpos :
      0 < Real.exp ((m : ℝ) * Real.binEntropy x) := Real.exp_pos _
  calc
    Real.exp ((m : ℝ) * Real.binEntropy x) /
          ((m + 1 : ℕ) : ℝ) =
        Real.exp ((m : ℝ) * Real.binEntropy x) *
          (1 / ((m + 1 : ℕ) : ℝ)) := by ring
    _ ≤ Real.exp ((m : ℝ) * Real.binEntropy x) *
          assBinomialMass m k x :=
      mul_le_mul_of_nonneg_left hmode hEpos.le
    _ = Real.exp ((m : ℝ) * Real.binEntropy x) *
          ((Nat.choose m k : ℝ) *
            (x ^ k * (1 - x) ^ (m - k))) := by
      unfold assBinomialMass
      ring
    _ = Real.exp ((m : ℝ) * Real.binEntropy x) *
          ((Nat.choose m k : ℝ) *
            Real.exp (-(m : ℝ) * Real.binEntropy x)) := by
      rw [hweight]
    _ = (Nat.choose m k : ℝ) *
          (Real.exp ((m : ℝ) * Real.binEntropy x) *
            Real.exp (-(m : ℝ) * Real.binEntropy x)) := by ring
    _ = (Nat.choose m k : ℝ) *
          Real.exp ((m : ℝ) * Real.binEntropy x +
            (-(m : ℝ) * Real.binEntropy x)) := by
      rw [Real.exp_add]
    _ = (Nat.choose m k : ℝ) := by simp

/-- Binary Shannon entropy is strictly larger than collision entropy away
from the uniform and degenerate Bernoulli distributions.  This is the strict
entropy gap used in Polyanskiy's analysis for Lemma 2.9. -/
lemma ass_binEntropy_add_log_collision_pos (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδhalf : δ ≠ 1 / 2) :
    0 < Real.binEntropy δ + Real.log (δ ^ 2 + (1 - δ) ^ 2) := by
  have hcomp0 : 0 < 1 - δ := sub_pos.mpr hδ1
  have hne : δ ≠ 1 - δ := by
    intro h
    apply hδhalf
    linarith
  have hgm :
      δ ^ δ * (1 - δ) ^ (1 - δ) <
        δ * δ + (1 - δ) * (1 - δ) := by
    exact (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos
      hδ0 hcomp0 hδ0.le hcomp0.le (by ring)).2 hne
  have hprod0 :
      0 < δ ^ δ * (1 - δ) ^ (1 - δ) :=
    mul_pos (Real.rpow_pos_of_pos hδ0 _)
      (Real.rpow_pos_of_pos hcomp0 _)
  have hcollision0 :
      0 < δ ^ 2 + (1 - δ) ^ 2 := by positivity
  have hlog :
      Real.log (δ ^ δ * (1 - δ) ^ (1 - δ)) <
        Real.log (δ ^ 2 + (1 - δ) ^ 2) := by
    have hlt : δ ^ δ * (1 - δ) ^ (1 - δ) < δ ^ 2 + (1 - δ) ^ 2 := by
      simp only [pow_two]
      exact hgm
    exact Real.log_lt_log hprod0 hlt
  have hlogprod :
      Real.log (δ ^ δ * (1 - δ) ^ (1 - δ)) =
        -Real.binEntropy δ := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hδ0 _).ne'
      (Real.rpow_pos_of_pos hcomp0 _).ne',
      Real.log_rpow hδ0, Real.log_rpow hcomp0,
      Real.binEntropy, Real.log_inv, Real.log_inv]
    ring
  rw [hlogprod] at hlog
  linarith

/-- The stationary-point value considered in Polyanskiy equations
(tg.3a)--(tg.3b) is strictly negative at `xi = 1 - 1 / p`. -/
theorem ass_polyanskiy_stationaryExponent_neg
    (δ : ℝ) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    let theta : ℝ := 1 - 2 * δ
    let p : ℝ := 1 + theta ^ 2
    let xi : ℝ := 1 - 1 / p
    (-(xi / 2) * Real.log (p - 1) +
        (Real.log 2 - Real.binEntropy xi - Real.binEntropy δ) / 2 < 0) := by
  dsimp
  let theta : ℝ := 1 - 2 * δ
  let p : ℝ := 1 + theta ^ 2
  let xi : ℝ := 1 - 1 / p
  change -(xi / 2) * Real.log (p - 1) +
      (Real.log 2 - Real.binEntropy xi - Real.binEntropy δ) / 2 < 0
  have hδ1 : δ < 1 := by linarith
  have hδne : δ ≠ 1 / 2 := ne_of_lt hδhalf
  have hgap := ass_binEntropy_add_log_collision_pos δ hδ0 hδ1 hδne
  have htheta0 : 0 < theta := by
    dsimp [theta]
    linarith
  have hp1 : 1 < p := by
    dsimp [p]
    nlinarith [sq_pos_of_pos htheta0]
  have hp0 : 0 < p := lt_trans (by norm_num) hp1
  have hpm0 : 0 < p - 1 := sub_pos.mpr hp1
  have hxi : xi = (p - 1) / p := by
    dsimp [xi]
    field_simp
  have hone : 1 - xi = 1 / p := by
    dsimp [xi]
    ring
  have hxiInv : xi⁻¹ = p / (p - 1) := by
    rw [hxi]
    field_simp
  have honeInv : (1 - xi)⁻¹ = p := by
    rw [hone]
    field_simp
  have hHxi :
      Real.binEntropy xi =
        Real.log p - xi * Real.log (p - 1) := by
    rw [Real.binEntropy, hxiInv, honeInv,
      Real.log_div hp0.ne' hpm0.ne']
    rw [hxi]
    field_simp
    ring
  have hcollision :
      δ ^ 2 + (1 - δ) ^ 2 = p / 2 := by
    dsimp [p, theta]
    ring
  have hexpr :
      -(xi / 2) * Real.log (p - 1) +
          (Real.log 2 - Real.binEntropy xi - Real.binEntropy δ) / 2 =
        -(Real.binEntropy δ +
          Real.log (δ ^ 2 + (1 - δ) ^ 2)) / 2 := by
    rw [hHxi, hcollision, Real.log_div hp0.ne' (by norm_num)]
    ring
  rw [hexpr]
  linarith

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 15000 in
/-- Exact rational entropy anchors for the split of the spectrum into the two
Polyanskiy low-frequency regions and their complement.  They are the three boxes left
after combining the Lemma 2.2 critical cutoff with the Lemma 2.3 cutoff at
`theta1 = 99/100`. -/
theorem ass_polyanskiy_unionSplit_entropy_anchors :
    (Real.log 2 <
      Real.binEntropy (1 / 16 : ℝ) +
        (199 / 200 : ℝ) * Real.binEntropy (1 / 5 : ℝ)) ∧
    (Real.log 2 <
      Real.binEntropy (3 / 32 : ℝ) +
        (199 / 200 : ℝ) * Real.binEntropy (1 / 6 : ℝ)) ∧
    (Real.log 2 <
      Real.binEntropy (1 / 8 : ℝ) +
        (199 / 200 : ℝ) * Real.binEntropy (1 / 8 : ℝ)) := by
  have hlogPowMul (a b c e i j k m : ℕ)
      (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
      (h : a ^ i * b ^ j < c ^ k * e ^ m) :
      (i : ℝ) * Real.log a + j * Real.log b <
        (k : ℝ) * Real.log c + m * Real.log e := by
    have hR : ((a ^ i * b ^ j : ℕ) : ℝ) < ((c ^ k * e ^ m : ℕ) : ℝ) :=
      Nat.cast_lt.mpr h
    have hpos : (0 : ℝ) < ((a ^ i * b ^ j : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (mul_pos (pow_pos ha _) (pow_pos hb _))
    have hlog := Real.log_lt_log hpos hR
    simp only [Nat.cast_mul, Nat.cast_pow] at hlog
    have hne (x : ℕ) (hx : 0 < x) (t : ℕ) : (x : ℝ) ^ t ≠ 0 :=
      (pow_pos (Nat.cast_pos.mpr hx) t).ne'
    rw [Real.log_mul (hne a ha i) (hne b hb j),
      Real.log_mul (hne c hc k) (hne e he m),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    exact hlog
  have hfirst :
      Real.log 2 <
        Real.binEntropy (1 / 16 : ℝ) +
          (199 / 200 : ℝ) * Real.binEntropy (1 / 5 : ℝ) := by
    have hnat : 3 ^ 1875 < 2 ^ 2816 * 5 ^ 115 := by decide
    have hlog := hlogPowMul 3 1 2 5 1875 0 2816 115 (by decide) (by decide)
      (by decide) (by decide) (by simpa only [pow_zero, mul_one] using hnat)
    norm_num at hlog
    have hlog16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have hlog15 : Real.log 15 = Real.log 3 + Real.log 5 := by
      rw [show (15 : ℝ) = 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [Real.binEntropy, Real.binEntropy]
    norm_num [Real.log_inv]
    rw [hlog16, Real.log_div (by norm_num : (16 : ℝ) ≠ 0)
        (by norm_num : (15 : ℝ) ≠ 0), hlog16, hlog15,
      Real.log_div (by norm_num : (5 : ℝ) ≠ 0)
        (by norm_num : (4 : ℝ) ≠ 0), hlog4]
    linarith
  have hsecond :
      Real.log 2 <
        Real.binEntropy (3 / 32 : ℝ) +
          (199 / 200 : ℝ) * Real.binEntropy (1 / 6 : ℝ) := by
    have hnat : 29 ^ 2175 * 5 ^ 1990 < 2 ^ 11988 * 3 ^ 2163 := by
      decide
    have hlog := hlogPowMul 29 5 2 3 2175 1990 11988 2163 (by decide) (by decide)
      (by decide) (by decide) hnat
    norm_num at hlog
    have hlog32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      norm_num
    have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    rw [Real.binEntropy, Real.binEntropy]
    norm_num [Real.log_inv]
    rw [Real.log_div (by norm_num : (32 : ℝ) ≠ 0)
        (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (32 : ℝ) ≠ 0)
        (by norm_num : (29 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (6 : ℝ) ≠ 0)
        (by norm_num : (5 : ℝ) ≠ 0),
      hlog32, hlog6]
    linarith
  have hthird :
      Real.log 2 <
        Real.binEntropy (1 / 8 : ℝ) +
          (199 / 200 : ℝ) * Real.binEntropy (1 / 8 : ℝ) := by
    have hnat : 7 ^ 2793 < 2 ^ 7976 := by decide
    have hlog := hlogPowMul 7 1 2 1 2793 0 7976 0 (by decide) (by decide)
      (by decide) (by decide) (by simpa only [pow_zero, mul_one] using hnat)
    norm_num at hlog
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    simp only [Real.binEntropy]
    norm_num [Real.log_inv]
    rw [Real.log_div (by norm_num : (8 : ℝ) ≠ 0)
        (by norm_num : (7 : ℝ) ≠ 0),
      hlog8]
    linarith
  exact ⟨hfirst, hsecond, hthird⟩

/-- The explicit uniform margin left by the three rational boxes of
`ass_polyanskiy_unionSplit_entropy_anchors`. -/
noncomputable def assPolyanskiyUnionEntropyGap : ℝ :=
  min
    (Real.binEntropy (1 / 16 : ℝ) +
      (199 / 200 : ℝ) * Real.binEntropy (1 / 5 : ℝ) - Real.log 2)
    (min
      (Real.binEntropy (3 / 32 : ℝ) +
        (199 / 200 : ℝ) * Real.binEntropy (1 / 6 : ℝ) - Real.log 2)
      (Real.binEntropy (1 / 8 : ℝ) +
        (199 / 200 : ℝ) * Real.binEntropy (1 / 8 : ℝ) - Real.log 2))

/-- The margin `assPolyanskiyUnionEntropyGap` is positive; it does not depend
on the dimension. -/
theorem assPolyanskiyUnionEntropyGap_pos :
    0 < assPolyanskiyUnionEntropyGap := by
  rcases ass_polyanskiy_unionSplit_entropy_anchors with
    ⟨hfirst, hsecond, hthird⟩
  dsimp [assPolyanskiyUnionEntropyGap]
  apply lt_min
  · linarith
  · apply lt_min <;> linarith

/-- The uniform entropy gap on the complement of the combined Lemma 2.2 and
Lemma 2.3 low-frequency regions.  The coefficient `199/200` leaves the strict
power slack needed to absorb the finite binomial prefactor. -/
theorem ass_polyanskiy_unionSplit_entropy_gap
    (r xi : ℝ)
    (hr0 : 1 / 16 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hxi0 : 0 ≤ xi) (hxihalf : xi ≤ 1 / 2)
    (hcritical : 1 / 2 - Real.sqrt (r * (1 - r)) < xi)
    (hnear :
      (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
        ((99 / 100 : ℝ) - (1 - 2 * r)) < xi) :
    Real.log 2 + assPolyanskiyUnionEntropyGap ≤
      Real.binEntropy r + (199 / 200 : ℝ) * Real.binEntropy xi := by
  have hanchorOne :
      Real.log 2 + assPolyanskiyUnionEntropyGap ≤
        Real.binEntropy (1 / 16 : ℝ) +
          (199 / 200 : ℝ) * Real.binEntropy (1 / 5 : ℝ) := by
    have hmin :
        assPolyanskiyUnionEntropyGap ≤
          Real.binEntropy (1 / 16 : ℝ) +
            (199 / 200 : ℝ) * Real.binEntropy (1 / 5 : ℝ) -
              Real.log 2 := by
      exact min_le_left _ _
    linarith
  have hanchorTwo :
      Real.log 2 + assPolyanskiyUnionEntropyGap ≤
        Real.binEntropy (3 / 32 : ℝ) +
          (199 / 200 : ℝ) * Real.binEntropy (1 / 6 : ℝ) := by
    have hmin :
        assPolyanskiyUnionEntropyGap ≤
          Real.binEntropy (3 / 32 : ℝ) +
            (199 / 200 : ℝ) * Real.binEntropy (1 / 6 : ℝ) -
              Real.log 2 := by
      calc
        assPolyanskiyUnionEntropyGap ≤
            min
              (Real.binEntropy (3 / 32 : ℝ) +
                (199 / 200 : ℝ) * Real.binEntropy (1 / 6 : ℝ) -
                  Real.log 2)
              (Real.binEntropy (1 / 8 : ℝ) +
                (199 / 200 : ℝ) * Real.binEntropy (1 / 8 : ℝ) -
                  Real.log 2) := min_le_right _ _
        _ ≤ _ := min_le_left _ _
    linarith
  have hanchorThree :
      Real.log 2 + assPolyanskiyUnionEntropyGap ≤
        Real.binEntropy (1 / 8 : ℝ) +
          (199 / 200 : ℝ) * Real.binEntropy (1 / 8 : ℝ) := by
    have hmin :
        assPolyanskiyUnionEntropyGap ≤
          Real.binEntropy (1 / 8 : ℝ) +
            (199 / 200 : ℝ) * Real.binEntropy (1 / 8 : ℝ) -
              Real.log 2 := by
      calc
        assPolyanskiyUnionEntropyGap ≤
            min
              (Real.binEntropy (3 / 32 : ℝ) +
                (199 / 200 : ℝ) * Real.binEntropy (1 / 6 : ℝ) -
                  Real.log 2)
              (Real.binEntropy (1 / 8 : ℝ) +
                (199 / 200 : ℝ) * Real.binEntropy (1 / 8 : ℝ) -
                  Real.log 2) := min_le_right _ _
        _ ≤ _ := min_le_right _ _
    linarith
  have hrNonneg : 0 ≤ r := by linarith
  have hrOne : r ≤ 1 := by linarith
  have hxiOne : xi ≤ 1 := by linarith
  have hrMem : r ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
    norm_num
    exact ⟨hrNonneg, hrhalf⟩
  have hxiMem : xi ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
    norm_num
    exact ⟨hxi0, hxihalf⟩
  have hweight : 0 ≤ (199 / 200 : ℝ) := by norm_num
  by_cases hrFirst : r ≤ 3 / 32
  · have hgap :
        0 ≤ (3 / 32 - r) * (1 - 3 / 32 - r) := by
      apply mul_nonneg
      · linarith
      · linarith
    have hprod : r * (1 - r) ≤ (3 / 32 : ℝ) * (1 - 3 / 32) := by
      nlinarith
    have hprodBound : r * (1 - r) ≤ (3 / 10 : ℝ) ^ 2 := by
      norm_num at hprod ⊢
      linarith
    have hprodNonneg : 0 ≤ r * (1 - r) :=
      mul_nonneg hrNonneg (by linarith)
    have hsqrt : Real.sqrt (r * (1 - r)) ≤ 3 / 10 := by
      have hsquare := Real.sq_sqrt hprodNonneg
      nlinarith [Real.sqrt_nonneg (r * (1 - r))]
    have hxiLower : (1 / 5 : ℝ) ≤ xi := by
      linarith
    have hrAnchorMem : (1 / 16 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
      norm_num
    have hxiAnchorMem : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
      norm_num
    have hentropyR :
        Real.binEntropy (1 / 16 : ℝ) ≤ Real.binEntropy r :=
      Real.binEntropy_strictMonoOn.monotoneOn hrAnchorMem hrMem hr0
    have hentropyXi :
        Real.binEntropy (1 / 5 : ℝ) ≤ Real.binEntropy xi :=
      Real.binEntropy_strictMonoOn.monotoneOn
        hxiAnchorMem hxiMem hxiLower
    exact hanchorOne.trans
      (add_le_add hentropyR
        (mul_le_mul_of_nonneg_left hentropyXi hweight))
  · have hrLower : (3 / 32 : ℝ) ≤ r := by linarith
    by_cases hrSecond : r ≤ 1 / 8
    · have hgap :
          0 ≤ (1 / 8 - r) * (1 - 1 / 8 - r) := by
        apply mul_nonneg
        · linarith
        · linarith
      have hprod : r * (1 - r) ≤ (1 / 8 : ℝ) * (1 - 1 / 8) := by
        nlinarith
      have hprodBound : r * (1 - r) ≤ (1 / 3 : ℝ) ^ 2 := by
        norm_num at hprod ⊢
        linarith
      have hprodNonneg : 0 ≤ r * (1 - r) :=
        mul_nonneg hrNonneg (by linarith)
      have hsqrt : Real.sqrt (r * (1 - r)) ≤ 1 / 3 := by
        have hsquare := Real.sq_sqrt hprodNonneg
        nlinarith [Real.sqrt_nonneg (r * (1 - r))]
      have hxiLower : (1 / 6 : ℝ) ≤ xi := by
        linarith
      have hrAnchorMem : (3 / 32 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
        norm_num
      have hxiAnchorMem : (1 / 6 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
        norm_num
      have hentropyR :
          Real.binEntropy (3 / 32 : ℝ) ≤ Real.binEntropy r :=
        Real.binEntropy_strictMonoOn.monotoneOn
          hrAnchorMem hrMem hrLower
      have hentropyXi :
          Real.binEntropy (1 / 6 : ℝ) ≤ Real.binEntropy xi :=
        Real.binEntropy_strictMonoOn.monotoneOn
          hxiAnchorMem hxiMem hxiLower
      exact hanchorTwo.trans
        (add_le_add hentropyR
          (mul_le_mul_of_nonneg_left hentropyXi hweight))
    · have hrLower' : (1 / 8 : ℝ) ≤ r := by linarith
      have hxiLower : (1 / 8 : ℝ) ≤ xi := by
        by_cases hrThird : r ≤ 3 / 20
        · have hgap :
              0 ≤ (3 / 20 - r) * (1 - 3 / 20 - r) := by
            apply mul_nonneg
            · linarith
            · linarith
          have hprod :
              r * (1 - r) ≤ (3 / 20 : ℝ) * (1 - 3 / 20) := by
            nlinarith
          have hprodBound : r * (1 - r) ≤ (3 / 8 : ℝ) ^ 2 := by
            norm_num at hprod ⊢
            linarith
          have hprodNonneg : 0 ≤ r * (1 - r) :=
            mul_nonneg hrNonneg (by linarith)
          have hsqrt : Real.sqrt (r * (1 - r)) ≤ 3 / 8 := by
            have hsquare := Real.sq_sqrt hprodNonneg
            nlinarith [Real.sqrt_nonneg (r * (1 - r))]
          linarith
        · norm_num at hnear
          have hrThirdLower : (3 / 20 : ℝ) < r := lt_of_not_ge hrThird
          linarith
      have hanchorMem : (1 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
        norm_num
      have hentropyR :
          Real.binEntropy (1 / 8 : ℝ) ≤ Real.binEntropy r :=
        Real.binEntropy_strictMonoOn.monotoneOn
          hanchorMem hrMem hrLower'
      have hentropyXi :
          Real.binEntropy (1 / 8 : ℝ) ≤ Real.binEntropy xi :=
        Real.binEntropy_strictMonoOn.monotoneOn
          hanchorMem hxiMem hxiLower
      exact hanchorThree.trans
        (add_le_add hentropyR
          (mul_le_mul_of_nonneg_left hentropyXi hweight))

/-- A fixed positive exponential gap absorbs every real polynomial prefactor
on the natural dimensions.  This is the finite uniform-bound corollary of
Mathlib's power-versus-exponential asymptotic used after the Polyanskiy level
sum. -/
theorem ass_exists_rpow_succ_mul_exp_neg_bound
    (a ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (((n + 1 : ℕ) : ℝ) ^ a) *
        Real.exp (-ε * (n : ℝ)) ≤ C := by
  let u : ℕ → ℝ := fun n =>
    (((n + 1 : ℕ) : ℝ) ^ a) * Real.exp (-ε * (n : ℝ))
  have hx :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1)
        Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1
      tendsto_natCast_atTop_atTop
  have hdecay :
      Filter.Tendsto
        (fun n : ℕ =>
          (((n : ℝ) + 1) ^ a) *
            Real.exp (-ε * ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a ε hε).comp hx
  have hscaled := hdecay.const_mul (Real.exp ε)
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    convert hscaled using 1
    · funext n
      dsimp [u]
      push_cast
      symm
      calc
        Real.exp ε *
            (((n : ℝ) + 1) ^ a *
              Real.exp (-ε * ((n : ℝ) + 1))) =
            ((n : ℝ) + 1) ^ a *
              (Real.exp ε *
                Real.exp (-ε * ((n : ℝ) + 1))) := by ring
        _ = ((n : ℝ) + 1) ^ a *
              Real.exp (ε + (-ε * ((n : ℝ) + 1))) := by
            rw [Real.exp_add]
        _ = ((n : ℝ) + 1) ^ a *
              Real.exp (-ε * (n : ℝ)) := by
            congr 2
            ring
    · simp
  have hbounded := Metric.isBounded_range_of_tendsto u hu
  obtain ⟨C, hC0, hC⟩ :=
    (Metric.isBounded_iff_exists_ge (s := Set.range u) 0).mp hbounded
  refine ⟨u 0 + C + 1, ?_, ?_⟩
  · have hu0 : 0 ≤ u 0 := by
      dsimp [u]
      positivity
    linarith
  · intro n
    have hd : dist (u n) (u 0) ≤ C :=
      hC (Set.mem_range_self n) (Set.mem_range_self 0)
    rw [Real.dist_eq] at hd
    have hdiff : u n - u 0 ≤ C :=
      (le_abs_self (u n - u 0)).trans hd
    dsimp [u] at hdiff ⊢
    linarith

/-- On every exact level outside both Polyanskiy low-frequency regions, the
two entropy lower bounds absorb the spherical multiplier prefactor.  The
remaining polynomial loss is explicit and the exponential rate is the
uniform union-split margin. -/
theorem ass_polyanskiy_unionSplit_binomial_prefactor_le
    {m h t : ℕ}
    (hm : 0 < m) (hm16 : m ≤ 16 * h)
    (hhhalf : 2 * h ≤ m) (ht0 : 0 < t) (hthalf : 2 * t ≤ m)
    (hcritical :
      1 / 2 - Real.sqrt
          (((h : ℝ) / (m : ℝ)) * (1 - (h : ℝ) / (m : ℝ))) <
        (t : ℝ) / (m : ℝ))
    (hnear :
      (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((99 / 100 : ℝ) -
            (1 - 2 * ((h : ℝ) / (m : ℝ)))) <
        (t : ℝ) / (m : ℝ)) :
    ((2 : ℝ) ^ m / (Nat.choose m h : ℝ)) *
        (Nat.choose m t : ℝ) ^ (-(199 / 200 : ℝ)) ≤
      ((((m + 1 : ℕ) : ℝ) : ℝ) ^ (399 / 200 : ℝ)) *
        Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ)) := by
  let r : ℝ := (h : ℝ) / (m : ℝ)
  let xi : ℝ := (t : ℝ) / (m : ℝ)
  let Hr : ℝ := Real.binEntropy r
  let Ht : ℝ := Real.binEntropy xi
  let Ch : ℝ := Nat.choose m h
  let Ct : ℝ := Nat.choose m t
  let q : ℝ := ((m + 1 : ℕ) : ℝ)
  let α : ℝ := 199 / 200
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hh0 : 0 < h := by omega
  have hhm : h < m := by omega
  have htm : t < m := by omega
  have hr0 : (1 / 16 : ℝ) ≤ r := by
    have hm16R : (m : ℝ) ≤ 16 * (h : ℝ) := by exact_mod_cast hm16
    dsimp [r]
    apply (le_div_iff₀ hmR).2
    linarith
  have hrhalf : r ≤ 1 / 2 := by
    have hhhalfR : 2 * (h : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hhhalf
    dsimp [r]
    apply (div_le_iff₀ hmR).2
    linarith
  have hxi0 : 0 ≤ xi := by
    dsimp [xi]
    positivity
  have hxihalf : xi ≤ 1 / 2 := by
    have hthalfR : 2 * (t : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hthalf
    dsimp [xi]
    apply (div_le_iff₀ hmR).2
    linarith
  have hentropy :
      Real.log 2 + assPolyanskiyUnionEntropyGap ≤ Hr + α * Ht := by
    have hgap := ass_polyanskiy_unionSplit_entropy_gap
      r xi hr0 hrhalf hxi0 hxihalf
      (by simpa [r, xi] using hcritical)
      (by simpa [r, xi] using hnear)
    simpa [Hr, Ht, α] using hgap
  have hCh : 0 < Ch := by
    dsimp [Ch]
    exact_mod_cast Nat.choose_pos hhm.le
  have hCt : 0 < Ct := by
    dsimp [Ct]
    exact_mod_cast Nat.choose_pos htm.le
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hchooseH :
      Real.exp ((m : ℝ) * Hr) / q ≤ Ch := by
    simpa [Hr, r, q, Ch] using
      ass_exp_binEntropy_div_succ_le_choose hm hh0 hhm
  have hchooseT :
      Real.exp ((m : ℝ) * Ht) / q ≤ Ct := by
    simpa [Ht, xi, q, Ct] using
      ass_exp_binEntropy_div_succ_le_choose hm ht0 htm
  have hlowH : 0 < Real.exp ((m : ℝ) * Hr) / q := by positivity
  have hlowT : 0 < Real.exp ((m : ℝ) * Ht) / q := by positivity
  have hChInv :
      Ch⁻¹ ≤ q * Real.exp (-((m : ℝ) * Hr)) := by
    have hi := one_div_le_one_div_of_le hlowH hchooseH
    calc
      Ch⁻¹ = 1 / Ch := by ring
      _ ≤ 1 / (Real.exp ((m : ℝ) * Hr) / q) := hi
      _ = q * Real.exp (-((m : ℝ) * Hr)) := by
        rw [Real.exp_neg]
        field_simp
  have hCtInv :
      Ct⁻¹ ≤ q * Real.exp (-((m : ℝ) * Ht)) := by
    have hi := one_div_le_one_div_of_le hlowT hchooseT
    calc
      Ct⁻¹ = 1 / Ct := by ring
      _ ≤ 1 / (Real.exp ((m : ℝ) * Ht) / q) := hi
      _ = q * Real.exp (-((m : ℝ) * Ht)) := by
        rw [Real.exp_neg]
        field_simp
  have hCtRpow :
      Ct ^ (-α) ≤
        (q * Real.exp (-((m : ℝ) * Ht))) ^ α := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hCt.le) hCtInv (by
      dsimp [α]
      norm_num)
  have hbase0 : 0 ≤ (2 : ℝ) ^ m / Ch := by positivity
  have hexp :
      Real.exp (Real.log 2 * (m : ℝ)) *
          Real.exp (-((m : ℝ) * Hr)) *
          Real.exp (-((m : ℝ) * Ht) * α) =
        Real.exp ((m : ℝ) *
          (Real.log 2 - Hr - α * Ht)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    ((2 : ℝ) ^ m / (Nat.choose m h : ℝ)) *
          (Nat.choose m t : ℝ) ^ (-(199 / 200 : ℝ)) =
        ((2 : ℝ) ^ m / Ch) * Ct ^ (-α) := by rfl
    _ ≤ ((2 : ℝ) ^ m / Ch) *
        (q * Real.exp (-((m : ℝ) * Ht))) ^ α :=
      mul_le_mul_of_nonneg_left hCtRpow hbase0
    _ = ((2 : ℝ) ^ m) * Ch⁻¹ *
        (q * Real.exp (-((m : ℝ) * Ht))) ^ α := by
      ring
    _ ≤ ((2 : ℝ) ^ m) *
          (q * Real.exp (-((m : ℝ) * Hr))) *
          (q * Real.exp (-((m : ℝ) * Ht))) ^ α := by
      gcongr
    _ = q ^ (1 + α) *
        Real.exp ((m : ℝ) *
          (Real.log 2 - Hr - α * Ht)) := by
      rw [Real.mul_rpow hq.le (Real.exp_pos _).le]
      rw [Real.rpow_def_of_pos (Real.exp_pos _)]
      rw [Real.log_exp]
      rw [← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.rpow_add hq 1 α, Real.rpow_one]
      rw [← hexp]
      ring
    _ ≤ q ^ (1 + α) *
        Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · rw [Real.exp_le_exp]
        have hcore :
            Real.log 2 - Hr - α * Ht ≤
              -assPolyanskiyUnionEntropyGap := by
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hcore hmR.le]
      · positivity
    _ = ((((m + 1 : ℕ) : ℝ) : ℝ) ^ (399 / 200 : ℝ)) *
        Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ)) := by
      dsimp [q, α]
      norm_num

/-- The exact spherical Fourier level outside both low-frequency regions is
bounded by the entropy-decaying prefactor times density to the power
`201/200`.  The interpolation parameter is `1/200`; the complementary
binomial exponent is therefore `199/200`. -/
theorem assSphericalIndicator_exactLevel_high_le
    {m h t : ℕ}
    (hm : 0 < m) (hm16 : m ≤ 16 * h)
    (hhhalf : 2 * h ≤ m) (ht0 : 0 < t) (hthalf : 2 * t ≤ m)
    (hcritical :
      1 / 2 - Real.sqrt
          (((h : ℝ) / (m : ℝ)) * (1 - (h : ℝ) / (m : ℝ))) <
        (t : ℝ) / (m : ℝ))
    (hnear :
      (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((99 / 100 : ℝ) -
            (1 - 2 * ((h : ℝ) / (m : ℝ)))) <
        (t : ℝ) / (m : ℝ))
    (A : Finset (BooleanCube m)) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (assSphericalEigenvalue h S) ^ 2 *
        (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
      (((((m + 1 : ℕ) : ℝ) : ℝ) ^ (399 / 200 : ℝ)) *
        Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ))) *
        (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by
  let level : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) => S.card = t)
  let M : ℝ := (2 : ℝ) ^ m / (Nat.choose m h : ℝ)
  let N : ℝ := Nat.choose m t
  let E : ℝ :=
    ∑ S ∈ level, (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2
  let θ : ℝ := 1 / 200
  let α : ℝ := 199 / 200
  have hhle : h ≤ m := by omega
  have ht : t ≤ m := by omega
  have hNpos : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.choose_pos ht
  have hM0 : 0 ≤ M := by
    dsimp [M]
    positivity
  have hmultiplier (S : Finset (Fin m)) (hS : S ∈ level) :
      (assSphericalEigenvalue h S) ^ 2 ≤ M / N := by
    have hcard : S.card = t := (Finset.mem_filter.mp hS).2
    apply (le_div_iff₀ hNpos).2
    have hmass := assSphericalEigenvalue_sq_mul_choose_le hhle S
    dsimp [M, N]
    rw [hcard] at hmass
    simpa [mul_comm] using hmass
  have hweighted :
      (∑ S ∈ level,
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        (M / N) * E := by
    calc
      (∑ S ∈ level,
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
          ∑ S ∈ level, (M / N) *
            (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2 := by
        apply Finset.sum_le_sum
        intro S hS
        exact mul_le_mul_of_nonneg_right
          (hmultiplier S hS) (sq_nonneg _)
      _ = (M / N) * E := by
        dsimp [E]
        rw [Finset.mul_sum]
  have hE :
      E ≤ N ^ θ * (Boolean.Cube.measure A) ^ (1 + θ) := by
    have hinterpolation := assIndicatorExactLevel_energy_interpolated
      (m := m) (t := t) A θ (by
        dsimp [θ]
        norm_num) (by
        dsimp [θ]
        norm_num)
    simpa [E, level, N] using hinterpolation
  have hpow :
      N ^ (-α) = N ^ θ / N := by
    calc
      N ^ (-α) = N ^ (θ - 1) := by
        congr 1
        dsimp [α, θ]
        norm_num
      _ = N ^ θ / N ^ (1 : ℝ) := Real.rpow_sub hNpos θ 1
      _ = N ^ θ / N := by rw [Real.rpow_one]
  have hprefactor :
      M * N ^ (-α) ≤
        ((((m + 1 : ℕ) : ℝ) : ℝ) ^ (399 / 200 : ℝ)) *
          Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ)) := by
    simpa [M, N, α] using
      ass_polyanskiy_unionSplit_binomial_prefactor_le
        hm hm16 hhhalf ht0 hthalf hcritical hnear
  have hmeasureBase0 : 0 ≤ Boolean.Cube.measure A := by
    unfold Boolean.Cube.measure
    positivity
  have hmeasure0 : 0 ≤ (Boolean.Cube.measure A) ^ (1 + θ) :=
    Real.rpow_nonneg hmeasureBase0 _
  calc
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => S.card = t)),
      (assSphericalEigenvalue h S) ^ 2 *
        (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        (M / N) * E := hweighted
    _ ≤ (M / N) *
        (N ^ θ * (Boolean.Cube.measure A) ^ (1 + θ)) := by
      exact mul_le_mul_of_nonneg_left hE
        (div_nonneg hM0 hNpos.le)
    _ = (M * N ^ (-α)) *
        (Boolean.Cube.measure A) ^ (1 + θ) := by
      rw [hpow]
      ring
    _ ≤ (((((m + 1 : ℕ) : ℝ) : ℝ) ^ (399 / 200 : ℝ)) *
          Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ))) *
        (Boolean.Cube.measure A) ^ (1 + θ) :=
      mul_le_mul_of_nonneg_right hprefactor hmeasure0
    _ = (((((m + 1 : ℕ) : ℝ) : ℝ) ^ (399 / 200 : ℝ)) *
          Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ))) *
        (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by
      dsimp [θ]
      norm_num

/-- The exact set of retained cardinality levels outside both Polyanskiy
low-frequency regions, after normalizing the radius and frequency by the cube
dimension. -/
noncomputable def assPolyanskiyHighLevels (m h : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun t =>
    0 < t ∧ 2 * t ≤ m ∧
      1 / 2 - Real.sqrt
          (((h : ℝ) / (m : ℝ)) * (1 - (h : ℝ) / (m : ℝ))) <
        (t : ℝ) / (m : ℝ) ∧
      (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((99 / 100 : ℝ) -
            (1 - 2 * ((h : ℝ) / (m : ℝ)))) <
        (t : ℝ) / (m : ℝ))

/-- The complete high-frequency spherical spectrum (the levels in
`assPolyanskiyHighLevels`) is uniformly bounded by density to the power `201/200`.
This is the summed form of the level-wise bound `assSphericalIndicator_exactLevel_high_le`. -/
theorem exists_assSphericalIndicator_highFrequency_sum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → m ≤ 16 * h → 2 * h ≤ m →
        ∀ A : Finset (BooleanCube m),
          (∑ S ∈ (Finset.univ.filter
              (fun S : Finset (Fin m) =>
                S.card ∈ assPolyanskiyHighLevels m h)),
            (assSphericalEigenvalue h S) ^ 2 *
              (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
            C * (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by
  obtain ⟨C, hC, hCbound⟩ :=
    ass_exists_rpow_succ_mul_exp_neg_bound
      (599 / 200 : ℝ) assPolyanskiyUnionEntropyGap
      assPolyanskiyUnionEntropyGap_pos
  refine ⟨C, hC, ?_⟩
  intro m h hm hm16 hhhalf A
  let levels := assPolyanskiyHighLevels m h
  let weight : Finset (Fin m) → ℝ := fun S =>
    (assSphericalEigenvalue h S) ^ 2 *
      (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2
  let levelBound : ℝ :=
    (((m + 1 : ℕ) : ℝ) ^ (399 / 200 : ℝ)) *
      Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ)) *
      (Boolean.Cube.measure A) ^ (201 / 200 : ℝ)
  have hpartition :
      (∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card ∈ levels)), weight S) =
        ∑ t ∈ levels, ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)), weight S := by
    classical
    rw [Finset.sum_filter]
    calc
      (∑ S ∈ Finset.univ,
          if S.card ∈ levels then weight S else 0) =
          ∑ S ∈ Finset.univ, ∑ t ∈ levels,
            if S.card = t then weight S else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hcard : S.card ∈ levels
        · rw [Finset.sum_eq_single S.card]
          · simp [hcard]
          · intro b hb hne
            simp [hne.symm]
          · exact fun hnot => (hnot hcard).elim
        · rw [Finset.sum_eq_zero]
          · simp [hcard]
          · intro t ht
            have hne : S.card ≠ t := fun heq => hcard (heq ▸ ht)
            simp [hne]
      _ = ∑ t ∈ levels, ∑ S ∈ Finset.univ,
          if S.card = t then weight S else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ t ∈ levels, ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)), weight S := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.sum_filter]
  have hlevel (t : ℕ) (ht : t ∈ levels) :
      (∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)), weight S) ≤
        levelBound := by
    have htdata := (Finset.mem_filter.mp ht).2
    rcases htdata with ⟨ht0, hthalf, hcritical, hnear⟩
    dsimp [weight, levelBound]
    exact assSphericalIndicator_exactLevel_high_le
      hm hm16 hhhalf ht0 hthalf hcritical hnear A
  have hsum :
      (∑ t ∈ levels, ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)), weight S) ≤
        (levels.card : ℝ) * levelBound := by
    calc
      (∑ t ∈ levels, ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)), weight S) ≤
          ∑ _t ∈ levels, levelBound := by
        apply Finset.sum_le_sum
        intro t ht
        exact hlevel t ht
      _ = (levels.card : ℝ) * levelBound := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hsubset : levels ⊆ Finset.range (m + 1) := by
    dsimp [levels, assPolyanskiyHighLevels]
    exact Finset.filter_subset _ _
  have hcard : levels.card ≤ m + 1 :=
    (Finset.card_le_card hsubset).trans_eq (Finset.card_range _)
  have hcardR : (levels.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hmeasureBase0 : 0 ≤ Boolean.Cube.measure A := by
    unfold Boolean.Cube.measure
    positivity
  have hmeasure0 :
      0 ≤ (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) :=
    Real.rpow_nonneg hmeasureBase0 _
  have hq : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlevelBound0 : 0 ≤ levelBound := by
    dsimp [levelBound]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hq.le _) (Real.exp_pos _).le)
      hmeasure0
  have hsum' :
      (∑ t ∈ levels, ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)), weight S) ≤
        ((m + 1 : ℕ) : ℝ) * levelBound :=
    hsum.trans (mul_le_mul_of_nonneg_right hcardR hlevelBound0)
  have hrefold :
      ((m + 1 : ℕ) : ℝ) * levelBound =
        ((((m + 1 : ℕ) : ℝ) ^ (599 / 200 : ℝ)) *
          Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ))) *
          (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by
    dsimp [levelBound]
    rw [show (599 / 200 : ℝ) = 1 + 399 / 200 by norm_num,
      Real.rpow_add hq, Real.rpow_one]
    ring
  have hpoly :
      (((m + 1 : ℕ) : ℝ) ^ (599 / 200 : ℝ)) *
        Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ)) ≤ C :=
    hCbound m
  calc
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) =>
          S.card ∈ assPolyanskiyHighLevels m h)),
      (assSphericalEigenvalue h S) ^ 2 *
        (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) =
        ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card ∈ levels)), weight S := by
      rfl
    _ = ∑ t ∈ levels, ∑ S ∈ (Finset.univ.filter
          (fun S : Finset (Fin m) => S.card = t)), weight S := hpartition
    _ ≤ ((m + 1 : ℕ) : ℝ) * levelBound := hsum'
    _ = ((((m + 1 : ℕ) : ℝ) ^ (599 / 200 : ℝ)) *
          Real.exp (-assPolyanskiyUnionEntropyGap * (m : ℝ))) *
          (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := hrefold
    _ ≤ C * (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) :=
      mul_le_mul_of_nonneg_right hpoly hmeasure0

/-- A retained half-spectrum level outside both Polyanskiy low regions lies in
the normalized high region.  This is the pointwise partition step preceding
the low/high Fourier sum. -/
theorem assPolyanskiy_mem_highLevels_of_not_low {m h t : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m) (htHalf : 2 * t ≤ m)
    (hnotCritical :
      ¬ (t : ℝ) ≤ (m : ℝ) / 2 -
        Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))
    (hnotNear :
      ¬ (t : ℝ) ≤ 1 +
        (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((m : ℝ) * (99 / 100 : ℝ) -
            ((m : ℝ) - 2 * (h : ℝ)))) :
    t ∈ assPolyanskiyHighLevels m h := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hmh0 : 0 ≤ (m : ℝ) - (h : ℝ) := by linarith
  have hprod0 : 0 ≤ (h : ℝ) * ((m : ℝ) - (h : ℝ)) := by
    positivity
  have hsqrtSq :
      (Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ)))) ^ 2 =
        (h : ℝ) * ((m : ℝ) - (h : ℝ)) := by
    rw [Real.sq_sqrt hprod0]
  have hsqrtLe :
      Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))) ≤ (m : ℝ) / 2 := by
    have hsqrt0 :
        0 ≤ Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))) :=
      Real.sqrt_nonneg _
    nlinarith [sq_nonneg ((m : ℝ) - 2 * (h : ℝ))]
  have htPos : 0 < t := by
    by_contra ht
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos ht
    subst t
    apply hnotCritical
    simpa only [Nat.cast_zero] using sub_nonneg.mpr hsqrtLe
  have hnormSqrt :
      Real.sqrt
          (((h : ℝ) / (m : ℝ)) * (1 - (h : ℝ) / (m : ℝ))) =
        Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))) / (m : ℝ) := by
    have hnorm :
        ((h : ℝ) / (m : ℝ)) * (1 - (h : ℝ) / (m : ℝ)) =
          ((h : ℝ) * ((m : ℝ) - (h : ℝ))) / ((m : ℝ) ^ 2) := by
      field_simp
    rw [hnorm, Real.sqrt_div hprod0, Real.sqrt_sq hmR.le]
  have hcritical :
      (m : ℝ) / 2 -
          Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))) < (t : ℝ) :=
    lt_of_not_ge hnotCritical
  have hcriticalNorm :
      1 / 2 - Real.sqrt
          (((h : ℝ) / (m : ℝ)) * (1 - (h : ℝ) / (m : ℝ))) <
        (t : ℝ) / (m : ℝ) := by
    rw [hnormSqrt]
    calc
      1 / 2 -
          Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))) / (m : ℝ) =
          ((m : ℝ) / 2 -
            Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ)))) / (m : ℝ) := by
            field_simp
      _ < (t : ℝ) / (m : ℝ) :=
        (div_lt_div_iff_of_pos_right hmR).2 hcritical
  have hnear :
      1 + (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((m : ℝ) * (99 / 100 : ℝ) -
            ((m : ℝ) - 2 * (h : ℝ))) < (t : ℝ) :=
    lt_of_not_ge hnotNear
  have hnearRaw :
      (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((m : ℝ) * (99 / 100 : ℝ) -
            ((m : ℝ) - 2 * (h : ℝ))) < (t : ℝ) := by
    linarith
  have hnearNorm :
      (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((99 / 100 : ℝ) -
            (1 - 2 * ((h : ℝ) / (m : ℝ)))) <
        (t : ℝ) / (m : ℝ) := by
    calc
      (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((99 / 100 : ℝ) -
            (1 - 2 * ((h : ℝ) / (m : ℝ)))) =
          ((99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
            ((m : ℝ) * (99 / 100 : ℝ) -
              ((m : ℝ) - 2 * (h : ℝ)))) / (m : ℝ) := by
            field_simp
      _ < (t : ℝ) / (m : ℝ) :=
        (div_lt_div_iff_of_pos_right hmR).2 hnearRaw
  rw [assPolyanskiyHighLevels, Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr (by omega), htPos, htHalf, ?_, ?_⟩
  · exact hcriticalNorm
  · exact hnearNorm

/-- The retained half-spectrum is covered by the two Polyanskiy low regions
and their normalized high complement.  The two low regions may overlap; the
inequality does not need them to be disjoint. -/
theorem assPolyanskiy_halfSpectrum_fourier_le_threeRegions {m h : ℕ}
    (hm : 0 < m) (hh : 2 * h ≤ m) (f : BooleanCube m → ℝ) :
    (∑ S ∈ (Finset.univ.filter
        (fun S : Finset (Fin m) => 2 * S.card ≤ m)),
      (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) ≤
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
          (S.card : ℝ) ≤ (m : ℝ) / 2 -
            Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))),
        (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) +
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
          (S.card : ℝ) ≤ 1 +
            (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
              ((m : ℝ) * (99 / 100 : ℝ) -
                ((m : ℝ) - 2 * (h : ℝ))))),
        (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) +
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
          S.card ∈ assPolyanskiyHighLevels m h)),
        (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2) := by
  classical
  let half : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m)
  let critical : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) =>
      (S.card : ℝ) ≤ (m : ℝ) / 2 -
        Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))
  let near : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) =>
      (S.card : ℝ) ≤ 1 +
        (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
          ((m : ℝ) * (99 / 100 : ℝ) -
            ((m : ℝ) - 2 * (h : ℝ))))
  let high : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun S : Finset (Fin m) =>
      S.card ∈ assPolyanskiyHighLevels m h)
  let weight : Finset (Fin m) → ℝ := fun S =>
    (assSphericalEigenvalue h S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2
  have hweight0 (S : Finset (Fin m)) : 0 ≤ weight S := by
    dsimp [weight]
    positivity
  have hcover : half ⊆ (critical ∪ near) ∪ high := by
    intro S hS
    have hhalf : 2 * S.card ≤ m :=
      (Finset.mem_filter.mp hS).2
    by_cases hcritical :
        (S.card : ℝ) ≤ (m : ℝ) / 2 -
          Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ)))
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcritical⟩
    by_cases hnear :
        (S.card : ℝ) ≤ 1 +
          (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
            ((m : ℝ) * (99 / 100 : ℝ) -
              ((m : ℝ) - 2 * (h : ℝ)))
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩
    have hhigh := assPolyanskiy_mem_highLevels_of_not_low
      hm hh hhalf hcritical hnear
    rw [Finset.mem_union]
    right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhigh⟩
  have hsubset :
      (∑ S ∈ half, weight S) ≤
        ∑ S ∈ (critical ∪ near) ∪ high, weight S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hcover
    intro S hSunion hShalf
    exact hweight0 S
  have hcriticalNear :
      (∑ S ∈ critical ∪ near, weight S) ≤
        (∑ S ∈ critical, weight S) + ∑ S ∈ near, weight S := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun S hS => hweight0 S)
  have hthree :
      (∑ S ∈ (critical ∪ near) ∪ high, weight S) ≤
        (∑ S ∈ critical ∪ near, weight S) + ∑ S ∈ high, weight S := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun S hS => hweight0 S)
  change (∑ S ∈ half, weight S) ≤
    (∑ S ∈ critical, weight S) +
      (∑ S ∈ near, weight S) + ∑ S ∈ high, weight S
  calc
    (∑ S ∈ half, weight S) ≤
        ∑ S ∈ (critical ∪ near) ∪ high, weight S := hsubset
    _ ≤ (∑ S ∈ critical ∪ near, weight S) +
        ∑ S ∈ high, weight S := hthree
    _ ≤ ((∑ S ∈ critical, weight S) + ∑ S ∈ near, weight S) +
        ∑ S ∈ high, weight S :=
      add_le_add hcriticalNear le_rfl
    _ = _ := by ring

/-- Polyanskiy's low/high split gives a dimension-independent squared `L²`
bound for an indicator supported on one Hamming-weight parity. -/
theorem exists_assSphericalIndicator_parity_sq_avg_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → m ≤ 16 * h → 2 * h ≤ m →
        ∀ (A : Finset (BooleanCube m)) (ε : ℝ),
          0 < Boolean.Cube.measure A → ε ^ 2 = 1 →
          (∀ z ∈ A,
            (-1 : ℝ) ^ (booleanCubeSupport z).card = ε) →
          Probability.avg (fun z : BooleanCube m =>
            (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2) ≤
            C * (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by
  obtain ⟨Chigh, hChighPos, hChigh⟩ :=
    exists_assSphericalIndicator_highFrequency_sum_bound
  refine ⟨2 * (2 + Chigh), by positivity, ?_⟩
  intro m h hm hm16 hh A ε hδpos hεsq hparity
  let ρ : ℝ := 1 - 2 * (h : ℝ) / (m : ℝ)
  let theta1 : ℝ := 99 / 100
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhR : (2 : ℝ) * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hh
  have hm16R : (m : ℝ) ≤ 16 * (h : ℝ) := by exact_mod_cast hm16
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    apply sub_nonneg.mpr
    apply (div_le_one₀ hmR).2
    exact hhR
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    apply sub_le_self
    positivity
  have hratio : (1 / 8 : ℝ) ≤ 2 * (h : ℝ) / (m : ℝ) := by
    apply (le_div_iff₀ hmR).2
    nlinarith
  have hρle : ρ ≤ 7 / 8 := by
    dsimp [ρ]
    linarith
  have hρsq : ρ ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
    nlinarith
  have hcriticalExponent :
      (201 / 200 : ℝ) ≤ 2 / (1 + ρ ^ 2) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ρ ^ 2)).2
    nlinarith
  have htheta0 : 0 < theta1 := by
    dsimp [theta1]
    norm_num
  have htheta1 : theta1 ≤ 1 := by
    dsimp [theta1]
    norm_num
  have hradius :
      (m : ℝ) - 2 * (h : ℝ) ≤ (m : ℝ) * theta1 := by
    dsimp [theta1]
    nlinarith
  have hnearExponent :
      (201 / 200 : ℝ) ≤ 2 / (1 + theta1 ^ 2) := by
    dsimp [theta1]
    norm_num
  have hcardR :
      (A.card : ℝ) ≤ (Fintype.card (BooleanCube m) : ℝ) := by
    exact_mod_cast Finset.card_le_univ A
  have hcubeCardPos :
      (0 : ℝ) < (Fintype.card (BooleanCube m) : ℝ) := by
    positivity
  have hδle : Boolean.Cube.measure A ≤ 1 := by
    unfold Boolean.Cube.measure
    exact (div_le_one₀ hcubeCardPos).2 hcardR
  have hcritical :
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
          (S.card : ℝ) ≤ (m : ℝ) / 2 -
            Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))),
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by
    calc
      _ ≤ Boolean.Cube.ip
          (Boolean.Cube.Tρ ρ (Boolean.Cube.indicator A))
          (Boolean.Cube.Tρ ρ (Boolean.Cube.indicator A)) := by
        simpa [ρ] using
          assSpherical_lowFrequency_fourier_le_noiseL2
            hm hh (Boolean.Cube.indicator A)
      _ ≤ (Boolean.Cube.measure A) ^ (2 / (1 + ρ ^ 2)) :=
        Boolean.Cube.bonami_beckner_indicator
          ρ hρ0 hρ1 A (Boolean.Cube.measure A) rfl hδpos
      _ ≤ (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge
          hδpos hδle hcriticalExponent
  have hnear :
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
          (S.card : ℝ) ≤ 1 +
            (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
              ((m : ℝ) * (99 / 100 : ℝ) -
                ((m : ℝ) - 2 * (h : ℝ))))),
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by
    calc
      _ ≤ Boolean.Cube.ip
          (Boolean.Cube.Tρ theta1 (Boolean.Cube.indicator A))
          (Boolean.Cube.Tρ theta1 (Boolean.Cube.indicator A)) := by
        simpa [theta1] using
          assSpherical_nearHalf_lowFrequency_fourier_le_noiseL2
            hm hh theta1 htheta0 hradius (Boolean.Cube.indicator A)
      _ ≤ (Boolean.Cube.measure A) ^ (2 / (1 + theta1 ^ 2)) :=
        Boolean.Cube.bonami_beckner_indicator
          theta1 htheta0.le htheta1 A (Boolean.Cube.measure A) rfl hδpos
      _ ≤ (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge
          hδpos hδle hnearExponent
  have hhigh :
      (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
          S.card ∈ assPolyanskiyHighLevels m h)),
        (assSphericalEigenvalue h S) ^ 2 *
          (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) ≤
        Chigh * (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) :=
    hChigh hm hm16 hh A
  have hpartition :=
    assPolyanskiy_halfSpectrum_fourier_le_threeRegions
      hm hh (Boolean.Cube.indicator A)
  have hparityIndicator :
      ∀ z, Boolean.Cube.indicator A z ≠ 0 →
        (-1 : ℝ) ^ (booleanCubeSupport z).card = ε := by
    intro z hz
    have hzA : z ∈ A := by
      by_contra hznot
      apply hz
      simp [Boolean.Cube.indicator, hznot]
    exact hparity z hzA
  have hhalf :=
    assSphericalAverage_sq_avg_le_two_lowFrequencies_of_paritySupport
      (h := h) (Boolean.Cube.indicator A) ε hεsq hparityIndicator
  calc
    Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2) ≤
        2 * (∑ S ∈ (Finset.univ.filter
            (fun S : Finset (Fin m) => 2 * S.card ≤ m)),
          (assSphericalEigenvalue h S) ^ 2 *
            (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) := hhalf
    _ ≤ 2 * (
        (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
            (S.card : ℝ) ≤ (m : ℝ) / 2 -
              Real.sqrt ((h : ℝ) * ((m : ℝ) - (h : ℝ))))),
          (assSphericalEigenvalue h S) ^ 2 *
            (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) +
        (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
            (S.card : ℝ) ≤ 1 +
              (99 / 100 : ℝ) / (1 + (99 / 100 : ℝ) ^ 2) *
                ((m : ℝ) * (99 / 100 : ℝ) -
                  ((m : ℝ) - 2 * (h : ℝ))))),
          (assSphericalEigenvalue h S) ^ 2 *
            (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2) +
        (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin m) =>
            S.card ∈ assPolyanskiyHighLevels m h)),
          (assSphericalEigenvalue h S) ^ 2 *
            (Boolean.Cube.fhat (Boolean.Cube.indicator A) S) ^ 2)) :=
      mul_le_mul_of_nonneg_left hpartition (by norm_num)
    _ ≤ 2 * (
        (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) +
        (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) +
        Chigh * (Boolean.Cube.measure A) ^ (201 / 200 : ℝ)) := by
      gcongr
    _ = (2 * (2 + Chigh)) *
        (Boolean.Cube.measure A) ^ (201 / 200 : ℝ) := by ring

/-- Square-root form of the parity-supported spherical estimate, with exponent
strictly larger than `1/2`. -/
theorem exists_assSphericalIndicator_parity_l2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → m ≤ 16 * h → 2 * h ≤ m →
        ∀ (A : Finset (BooleanCube m)) (ε : ℝ),
          0 < Boolean.Cube.measure A → ε ^ 2 = 1 →
          (∀ z ∈ A,
            (-1 : ℝ) ^ (booleanCubeSupport z).card = ε) →
          Real.sqrt (Probability.avg (fun z : BooleanCube m =>
            (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) ≤
            C * (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) := by
  obtain ⟨Csq, hCsqPos, hCsq⟩ :=
    exists_assSphericalIndicator_parity_sq_avg_bound
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.2 hCsqPos, ?_⟩
  intro m h hm hm16 hh A ε hδpos hεsq hparity
  have hbound := hCsq hm hm16 hh A ε hδpos hεsq hparity
  calc
    Real.sqrt (Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) ≤
        Real.sqrt
          (Csq * (Boolean.Cube.measure A) ^ (201 / 200 : ℝ)) :=
      Real.sqrt_le_sqrt hbound
    _ = Real.sqrt Csq *
        Real.sqrt ((Boolean.Cube.measure A) ^ (201 / 200 : ℝ)) :=
      Real.sqrt_mul hCsqPos.le _
    _ = Real.sqrt Csq *
        (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) := by
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδpos.le]
      norm_num

/-- Cauchy--Schwarz turns an `L²` spherical bound for an indicator into the
small-set pair exponent used in ASS23 Lemma 3.1. -/
theorem assSpherical_indicator_pair_le_of_l2_bound {m h : ℕ}
    (A : Finset (BooleanCube m)) (δ C a : ℝ)
    (hδ : Boolean.Cube.measure A = δ) (hδ_pos : 0 < δ)
    (hbound :
      Real.sqrt (Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) ≤
        C * δ ^ a) :
    Probability.avg (fun z : BooleanCube m =>
      Boolean.Cube.indicator A z *
        assSphericalAverage h (Boolean.Cube.indicator A) z) ≤
      C * δ ^ (1 / 2 + a) := by
  have hindicator_sq :
      Probability.avg (fun z : BooleanCube m => (Boolean.Cube.indicator A z) ^ 2) = δ := by
    calc
      Probability.avg (fun z : BooleanCube m => (Boolean.Cube.indicator A z) ^ 2) =
          Probability.avg (Boolean.Cube.indicator A) := by
        apply Probability.avg_eq_of_const
        intro z
        by_cases hz : z ∈ A <;> simp [Boolean.Cube.indicator, hz]
      _ = Boolean.Cube.avg (Boolean.Cube.indicator A) :=
        (Boolean.Cube.avg_eq_UST_avg (Boolean.Cube.indicator A)).symm
      _ = δ := by rw [Boolean.Cube.avg_indicator, hδ]
  have hcs := Boolean.Cube.avg_mul_le_sqrt_mul_sqrt
    (Boolean.Cube.indicator A)
    (assSphericalAverage h (Boolean.Cube.indicator A))
  rw [hindicator_sq] at hcs
  calc
    Probability.avg (fun z : BooleanCube m =>
        Boolean.Cube.indicator A z *
          assSphericalAverage h (Boolean.Cube.indicator A) z) ≤
        Real.sqrt δ *
          Real.sqrt (Probability.avg (fun z : BooleanCube m =>
            (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) := hcs
    _ ≤ Real.sqrt δ * (C * δ ^ a) := by
      exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg δ)
    _ = C * δ ^ (1 / 2 + a) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hδ_pos]
      ring

/-- Pair-event form of the Polyanskiy estimate for a set supported on one
Hamming-weight parity.  The density exponent is `1 + 1/400`. -/
theorem exists_assSphericalIndicator_parity_pair_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → m ≤ 16 * h → 2 * h ≤ m →
        ∀ (A : Finset (BooleanCube m)) (ε : ℝ),
          0 < Boolean.Cube.measure A → ε ^ 2 = 1 →
          (∀ z ∈ A,
            (-1 : ℝ) ^ (booleanCubeSupport z).card = ε) →
          Probability.avg (fun z : BooleanCube m =>
            Boolean.Cube.indicator A z *
              assSphericalAverage h (Boolean.Cube.indicator A) z) ≤
            C * (Boolean.Cube.measure A) ^ (401 / 400 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_assSphericalIndicator_parity_l2_bound
  refine ⟨C, hCpos, ?_⟩
  intro m h hm hm16 hh A ε hδpos hεsq hparity
  have hl2 := hC hm hm16 hh A ε hδpos hεsq hparity
  have hpair :=
    assSpherical_indicator_pair_le_of_l2_bound
      A (Boolean.Cube.measure A) C (201 / 400 : ℝ)
      rfl hδpos hl2
  simpa only [show (1 / 2 + 201 / 400 : ℝ) = 401 / 400 by norm_num]
    using hpair

/-- Splitting an arbitrary indicator into its two Hamming-weight parities and
using the finite `L²` triangle inequality gives the full spherical norm bound. -/
theorem exists_assSphericalIndicator_l2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → m ≤ 16 * h → 2 * h ≤ m →
        ∀ A : Finset (BooleanCube m),
          Real.sqrt (Probability.avg (fun z : BooleanCube m =>
            (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) ≤
            C * (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) := by
  obtain ⟨Cpar, hCparPos, hCpar⟩ :=
    exists_assSphericalIndicator_parity_l2_bound
  refine ⟨2 * Cpar, by positivity, ?_⟩
  intro m h hm hm16 hh A
  let Apos : Finset (BooleanCube m) :=
    A.filter (fun z =>
      (-1 : ℝ) ^ (booleanCubeSupport z).card = 1)
  let Aneg : Finset (BooleanCube m) :=
    A.filter (fun z =>
      (-1 : ℝ) ^ (booleanCubeSupport z).card = -1)
  have hindicator (z : BooleanCube m) :
      Boolean.Cube.indicator A z =
        Boolean.Cube.indicator Apos z + Boolean.Cube.indicator Aneg z := by
    dsimp [Apos, Aneg]
    by_cases hz : z ∈ A
    · rcases neg_one_pow_eq_or ℝ (booleanCubeSupport z).card with hpos | hneg
      · simp [Boolean.Cube.indicator, hz, hpos]
        norm_num
      · simp [Boolean.Cube.indicator, hz, hneg]
        norm_num
    · simp [Boolean.Cube.indicator, hz]
  have hposParity :
      ∀ z ∈ Apos,
        (-1 : ℝ) ^ (booleanCubeSupport z).card = 1 := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hnegParity :
      ∀ z ∈ Aneg,
        (-1 : ℝ) ^ (booleanCubeSupport z).card = -1 := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hpartL2 (B : Finset (BooleanCube m)) (ε : ℝ)
      (hεsq : ε ^ 2 = 1)
      (hparity : ∀ z ∈ B,
        (-1 : ℝ) ^ (booleanCubeSupport z).card = ε) :
      Real.sqrt (Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h (Boolean.Cube.indicator B) z) ^ 2)) ≤
        Cpar * (Boolean.Cube.measure B) ^ (201 / 400 : ℝ) := by
    by_cases hBempty : B = ∅
    · subst B
      simp [Boolean.Cube.indicator, Boolean.Cube.measure, assSphericalAverage, Probability.avg]
    · apply hCpar hm hm16 hh B ε
      · unfold Boolean.Cube.measure
        have hcardPos : 0 < B.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBempty)
        positivity
      · exact hεsq
      · exact hparity
  have hposL2 := hpartL2 Apos 1 (by norm_num) hposParity
  have hnegL2 := hpartL2 Aneg (-1) (by norm_num) hnegParity
  have hposMeasure0 : 0 ≤ Boolean.Cube.measure Apos := by
    unfold Boolean.Cube.measure
    positivity
  have hnegMeasure0 : 0 ≤ Boolean.Cube.measure Aneg := by
    unfold Boolean.Cube.measure
    positivity
  have hposMeasureLe : Boolean.Cube.measure Apos ≤ Boolean.Cube.measure A := by
    have hcard : Apos.card ≤ A.card := by
      apply Finset.card_le_card
      dsimp [Apos]
      exact Finset.filter_subset _ _
    unfold Boolean.Cube.measure
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast hcard)
      (by positivity)
  have hnegMeasureLe : Boolean.Cube.measure Aneg ≤ Boolean.Cube.measure A := by
    have hcard : Aneg.card ≤ A.card := by
      apply Finset.card_le_card
      dsimp [Aneg]
      exact Finset.filter_subset _ _
    unfold Boolean.Cube.measure
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast hcard)
      (by positivity)
  have hexponent0 : (0 : ℝ) ≤ 201 / 400 := by norm_num
  have hposPow :
      (Boolean.Cube.measure Apos) ^ (201 / 400 : ℝ) ≤
        (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) :=
    Real.rpow_le_rpow hposMeasure0 hposMeasureLe hexponent0
  have hnegPow :
      (Boolean.Cube.measure Aneg) ^ (201 / 400 : ℝ) ≤
        (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) :=
    Real.rpow_le_rpow hnegMeasure0 hnegMeasureLe hexponent0
  let u : BooleanCube m → ℝ := fun z =>
    assSphericalAverage h (Boolean.Cube.indicator Apos) z
  let v : BooleanCube m → ℝ := fun z =>
    assSphericalAverage h (Boolean.Cube.indicator Aneg) z
  let apos : ℝ := Cpar * (Boolean.Cube.measure Apos) ^ (201 / 400 : ℝ)
  let aneg : ℝ := Cpar * (Boolean.Cube.measure Aneg) ^ (201 / 400 : ℝ)
  have hapos0 : 0 ≤ apos := by
    dsimp [apos]
    positivity
  have haneg0 : 0 ≤ aneg := by
    dsimp [aneg]
    positivity
  have hposAvg0 : 0 ≤ Probability.avg (fun z => (u z) ^ 2) :=
    Probability.avg_nonneg (fun z => sq_nonneg (u z))
  have hnegAvg0 : 0 ≤ Probability.avg (fun z => (v z) ^ 2) :=
    Probability.avg_nonneg (fun z => sq_nonneg (v z))
  have hposMoment :
      Probability.avg (fun z => (u z) ^ 2) ≤ apos ^ 2 := by
    have hsqrt0 := Real.sqrt_nonneg (Probability.avg (fun z => (u z) ^ 2))
    have hsqrtSq := Real.sq_sqrt hposAvg0
    have hbound : Real.sqrt (Probability.avg (fun z => (u z) ^ 2)) ≤ apos := by
      simpa [u, apos] using hposL2
    nlinarith [sq_nonneg
      (apos - Real.sqrt (Probability.avg (fun z => (u z) ^ 2)))]
  have hnegMoment :
      Probability.avg (fun z => (v z) ^ 2) ≤ aneg ^ 2 := by
    have hsqrt0 := Real.sqrt_nonneg (Probability.avg (fun z => (v z) ^ 2))
    have hsqrtSq := Real.sq_sqrt hnegAvg0
    have hbound : Real.sqrt (Probability.avg (fun z => (v z) ^ 2)) ≤ aneg := by
      simpa [v, aneg] using hnegL2
    nlinarith [sq_nonneg
      (aneg - Real.sqrt (Probability.avg (fun z => (v z) ^ 2)))]
  have hspherical (z : BooleanCube m) :
      assSphericalAverage h (Boolean.Cube.indicator A) z = u z + v z := by
    unfold assSphericalAverage
    dsimp [u, v]
    calc
      Probability.avg (fun C : Slice m h =>
          Boolean.Cube.indicator A (assFlipCoordinates C.1 z)) =
          Probability.avg (fun C : Slice m h =>
            Boolean.Cube.indicator Apos (assFlipCoordinates C.1 z) +
              Boolean.Cube.indicator Aneg (assFlipCoordinates C.1 z)) := by
        apply congrArg Probability.avg
        funext C
        exact hindicator _
      _ = Probability.avg (fun C : Slice m h =>
            Boolean.Cube.indicator Apos (assFlipCoordinates C.1 z)) +
          Probability.avg (fun C : Slice m h =>
            Boolean.Cube.indicator Aneg (assFlipCoordinates C.1 z)) := by
        rw [Probability.avg_add]
  have htriangle :=
    Probability.avg_sq_add_le_sq_add_bounds
      u v apos aneg hapos0 haneg0 hposMoment hnegMoment
  have hmoment :
      Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2) ≤
        (apos + aneg) ^ 2 := by
    calc
      Probability.avg (fun z : BooleanCube m =>
          (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2) =
          Probability.avg (fun z : BooleanCube m => (u z + v z) ^ 2) := by
        apply congrArg Probability.avg
        funext z
        rw [hspherical]
      _ ≤ (apos + aneg) ^ 2 := htriangle
  have hl2 :
      Real.sqrt (Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) ≤
        apos + aneg := by
    calc
      _ ≤ Real.sqrt ((apos + aneg) ^ 2) :=
        Real.sqrt_le_sqrt hmoment
      _ = apos + aneg := Real.sqrt_sq (add_nonneg hapos0 haneg0)
  calc
    Real.sqrt (Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) ≤
        apos + aneg := hl2
    _ ≤ Cpar * (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) +
        Cpar * (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) := by
      dsimp [apos, aneg]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hposPow hCparPos.le)
        (mul_le_mul_of_nonneg_left hnegPow hCparPos.le)
    _ = (2 * Cpar) *
        (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) := by ring

/-- ASS23 Lemma 3.1 in pair-event form: a fixed-Hamming-layer pair lands in
an arbitrary small set with density exponent `1 + 1/400`. -/
theorem exists_assSphericalIndicator_pair_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → m ≤ 16 * h → 2 * h ≤ m →
        ∀ A : Finset (BooleanCube m),
          Probability.avg (fun z : BooleanCube m =>
            Boolean.Cube.indicator A z *
              assSphericalAverage h (Boolean.Cube.indicator A) z) ≤
            C * (Boolean.Cube.measure A) ^ (401 / 400 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := exists_assSphericalIndicator_l2_bound
  refine ⟨C, hCpos, ?_⟩
  intro m h hm hm16 hh A
  have hmeasure0 : 0 ≤ Boolean.Cube.measure A := by
    unfold Boolean.Cube.measure
    positivity
  by_cases hmeasurePos : 0 < Boolean.Cube.measure A
  · have hl2 := hC hm hm16 hh A
    have hpair :=
      assSpherical_indicator_pair_le_of_l2_bound
        A (Boolean.Cube.measure A) C (201 / 400 : ℝ)
        rfl hmeasurePos hl2
    simpa only [show (1 / 2 + 201 / 400 : ℝ) = 401 / 400 by norm_num]
      using hpair
  · have hmeasureZero : Boolean.Cube.measure A = 0 :=
      le_antisymm (le_of_not_gt hmeasurePos) hmeasure0
    have hdenPos :
        (0 : ℝ) < (Fintype.card (BooleanCube m) : ℝ) := by
      positivity
    have hcardCast : (A.card : ℝ) = 0 := by
      unfold Boolean.Cube.measure at hmeasureZero
      exact (div_eq_zero_iff).mp hmeasureZero |>.resolve_right hdenPos.ne'
    have hcard : A.card = 0 := by
      exact_mod_cast hcardCast
    have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
    subst A
    simp [Boolean.Cube.indicator, Boolean.Cube.measure, assSphericalAverage, Probability.avg]

/-- Flipping the complement carrier is the same as first complementing the
cube point and then flipping the original carrier. -/
theorem assFlipCoordinates_sliceCompl {m h : ℕ} (C : Slice m h)
    (z : BooleanCube m) :
    assFlipCoordinates (_root_.Slice.compl C).1 z =
      assFlipCoordinates C.1 (fun j => !z j) := by
  funext j
  simp only [assFlipCoordinates, _root_.Slice.compl]
  by_cases hj : j ∈ C.1
  · simp [hj]
  · simp [hj]

/-- Spherical averages at complementary radii differ only by complementing
the base cube point. -/
theorem assSphericalAverage_complement_radius {m h : ℕ}
    (hhm : h ≤ m) (f : BooleanCube m → ℝ) (z : BooleanCube m) :
    assSphericalAverage (m - h) f z =
      assSphericalAverage h f (fun j => !z j) := by
  unfold assSphericalAverage
  calc
    Probability.avg (fun D : Slice m (m - h) =>
        f (assFlipCoordinates D.1 z)) =
        Probability.avg (fun C : Slice m h =>
          f (assFlipCoordinates (_root_.Slice.compl C).1 z)) := by
      exact (Probability.avg_equiv (_root_.Slice.complEquiv hhm)
        (fun D : Slice m (m - h) =>
          f (assFlipCoordinates D.1 z))).symm
    _ = Probability.avg (fun C : Slice m h =>
        f (assFlipCoordinates C.1 (fun j => !z j))) := by
      apply Probability.avg_eq_of_const
      intro C
      rw [assFlipCoordinates_sliceCompl]

/-- Complementary Hamming radii have the same spherical `L²` norm. -/
theorem assSphericalAverage_sq_avg_complement_radius {m h : ℕ}
    (hhm : h ≤ m) (f : BooleanCube m → ℝ) :
    Probability.avg (fun z : BooleanCube m =>
      (assSphericalAverage (m - h) f z) ^ 2) =
      Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h f z) ^ 2) := by
  let e : BooleanCube m ≃ BooleanCube m :=
    Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have he (z : BooleanCube m) : e z = fun j => !z j := rfl
  calc
    Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage (m - h) f z) ^ 2) =
        Probability.avg (fun z : BooleanCube m =>
          (assSphericalAverage h f (e z)) ^ 2) := by
      apply Probability.avg_eq_of_const
      intro z
      rw [assSphericalAverage_complement_radius hhm, he]
    _ = Probability.avg (fun z : BooleanCube m =>
        (assSphericalAverage h f z) ^ 2) := by
      exact Probability.avg_equiv e
        (fun z : BooleanCube m => (assSphericalAverage h f z) ^ 2)

/-- Symmetric-radius form of the spherical indicator norm estimate.  Both the
flipped layer and its complement occupy at least one sixteenth of the cube. -/
theorem exists_assSphericalIndicator_balancedRadius_l2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → h ≤ m →
        m ≤ 16 * h → m ≤ 16 * (m - h) →
        ∀ A : Finset (BooleanCube m),
          Real.sqrt (Probability.avg (fun z : BooleanCube m =>
            (assSphericalAverage h (Boolean.Cube.indicator A) z) ^ 2)) ≤
            C * (Boolean.Cube.measure A) ^ (201 / 400 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := exists_assSphericalIndicator_l2_bound
  refine ⟨C, hCpos, ?_⟩
  intro m h hm hhm hm16h hm16comp A
  by_cases hh : 2 * h ≤ m
  · exact hC hm hm16h hh A
  · have hcompHalf : 2 * (m - h) ≤ m := by omega
    have hcomp := hC (h := m - h) hm hm16comp hcompHalf A
    rw [assSphericalAverage_sq_avg_complement_radius hhm] at hcomp
    exact hcomp

/-- Symmetric-radius ASS23 Lemma 3.1 pair-event estimate. -/
theorem exists_assSphericalIndicator_balancedRadius_pair_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m h : ℕ}, 0 < m → h ≤ m →
        m ≤ 16 * h → m ≤ 16 * (m - h) →
        ∀ A : Finset (BooleanCube m),
          Probability.avg (fun z : BooleanCube m =>
            Boolean.Cube.indicator A z *
              assSphericalAverage h (Boolean.Cube.indicator A) z) ≤
            C * (Boolean.Cube.measure A) ^ (401 / 400 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_assSphericalIndicator_balancedRadius_l2_bound
  refine ⟨C, hCpos, ?_⟩
  intro m h hm hhm hm16h hm16comp A
  have hmeasure0 : 0 ≤ Boolean.Cube.measure A := by
    unfold Boolean.Cube.measure
    positivity
  by_cases hmeasurePos : 0 < Boolean.Cube.measure A
  · have hl2 := hC hm hhm hm16h hm16comp A
    have hpair :=
      assSpherical_indicator_pair_le_of_l2_bound
        A (Boolean.Cube.measure A) C (201 / 400 : ℝ)
        rfl hmeasurePos hl2
    simpa only [show (1 / 2 + 201 / 400 : ℝ) = 401 / 400 by norm_num]
      using hpair
  · have hmeasureZero : Boolean.Cube.measure A = 0 :=
      le_antisymm (le_of_not_gt hmeasurePos) hmeasure0
    have hdenPos :
        (0 : ℝ) < (Fintype.card (BooleanCube m) : ℝ) := by
      positivity
    have hcardCast : (A.card : ℝ) = 0 := by
      unfold Boolean.Cube.measure at hmeasureZero
      exact (div_eq_zero_iff).mp hmeasureZero |>.resolve_right hdenPos.ne'
    have hcard : A.card = 0 := by
      exact_mod_cast hcardCast
    have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
    subst A
    simp [Boolean.Cube.indicator, Boolean.Cube.measure, assSphericalAverage, Probability.avg]

/-- The second randomized path point is obtained from the first by flipping
exactly the permuted disagreement coordinates. -/
theorem assRandomizedPathPoint_pair_eq_flip
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool)) (x y : BooleanCube k) :
    assRandomizedPathPoint hk t seed μ τ y =
      assFlipCoordinates
        ((assPathDifferenceCoordinates hk t seed x y).image μ)
        (assRandomizedPathPoint hk t seed μ τ x) := by
  funext j
  have hmem :
      j ∈ (assPathDifferenceCoordinates hk t seed x y).image μ ↔
        assRandomizedPathPoint hk t seed μ τ x j ≠
          assRandomizedPathPoint hk t seed μ τ y j := by
    rw [← assRandomizedPathPoint_differenceCoordinates
      (hk := hk) (t := t) (seed := seed) (μ := μ) (τ := τ)
      (x := x) (y := y)]
    simp
  simp only [assFlipCoordinates]
  by_cases hj :
      j ∈ (assPathDifferenceCoordinates hk t seed x y).image μ
  · simp only [hj, ↓reduceIte]
    exact Bool.eq_not_of_ne (hmem.mp hj).symm
  · simp only [hj, ↓reduceIte]
    apply Eq.symm
    by_contra hne
    exact hj (hmem.mpr hne)

/-- For fixed ambient-coordinate permutation, averaging the Boolean value
permutations gives a uniform first point and flips its exact disagreement
set to obtain the second. -/
theorem avg_assRandomizedPathPoint_pair_tau
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (μ : Equiv.Perm (Fin (k + t))) (x y : BooleanCube k)
    (F : BooleanCube (k + t) → BooleanCube (k + t) → ℝ) :
    Probability.avg (fun τ : Fin (k + t) → (Bool ≃ Bool) =>
      F (assRandomizedPathPoint hk t seed μ τ x)
        (assRandomizedPathPoint hk t seed μ τ y)) =
      Probability.avg (fun z : BooleanCube (k + t) =>
        F z (assFlipCoordinates
          ((assPathDifferenceCoordinates hk t seed x y).image μ) z)) := by
  calc
    Probability.avg (fun τ : Fin (k + t) → (Bool ≃ Bool) =>
        F (assRandomizedPathPoint hk t seed μ τ x)
          (assRandomizedPathPoint hk t seed μ τ y)) =
        Probability.avg (fun τ : Fin (k + t) → (Bool ≃ Bool) =>
          F (assRandomizedPathPoint hk t seed μ τ x)
            (assFlipCoordinates
              ((assPathDifferenceCoordinates hk t seed x y).image μ)
              (assRandomizedPathPoint hk t seed μ τ x))) := by
      apply Probability.avg_eq_of_const
      intro τ
      rw [assRandomizedPathPoint_pair_eq_flip
        (hk := hk) (t := t) (seed := seed) (μ := μ) (τ := τ)
        (x := x) (y := y)]
    _ = Probability.avg (fun z : BooleanCube (k + t) =>
        F z (assFlipCoordinates
          ((assPathDifferenceCoordinates hk t seed x y).image μ) z)) := by
      change Probability.avg (fun τ : Fin (k + t) → (Bool ≃ Bool) =>
        F (fun j => τ j (assPathRestriction hk t seed x (μ.symm j)))
          (assFlipCoordinates
            ((assPathDifferenceCoordinates hk t seed x y).image μ)
            (fun j => τ j
              (assPathRestriction hk t seed x (μ.symm j))))) = _
      exact avg_coordinatewiseBoolEquiv
        (fun j => assPathRestriction hk t seed x (μ.symm j))
        (fun z => F z (assFlipCoordinates
          ((assPathDifferenceCoordinates hk t seed x y).image μ) z))

/-- A uniformly random ambient permutation sends any fixed coordinate set to
the uniform slice of sets with the same cardinality. -/
theorem ass_avg_perm_finset_image_eq_slice {n : ℕ}
    (D : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    Probability.avg (fun μ : Equiv.Perm (Fin n) => f (D.image μ)) =
      Probability.avg (fun C : Slice n D.card => f C.1) := by
  have hDn : D.card ≤ n := by
    simpa using Finset.card_le_univ D
  let C0 : Slice n D.card := ⟨D, rfl⟩
  have hnonempty :
      Nonempty {p : Equiv.Perm (Fin n) //
        matchingPrefixSlice hDn p = C0} := by
    rw [← Fintype.card_pos_iff]
    rw [matchingPrefixFiber_card hDn C0]
    positivity
  let p0Data : {p : Equiv.Perm (Fin n) //
      matchingPrefixSlice hDn p = C0} := Classical.choice hnonempty
  let p0 : Equiv.Perm (Fin n) := p0Data.1
  have hp0 : (matchingPrefixCarrier hDn).image p0 = D := by
    have h := congrArg Subtype.val p0Data.2
    simpa [matchingPrefixSlice, C0, p0] using h
  let comp : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun μ => p0.trans μ
      invFun := fun μ => p0.symm.trans μ
      left_inv := by
        intro μ
        apply Equiv.ext
        intro j
        simp [Equiv.trans_apply]
      right_inv := by
        intro μ
        apply Equiv.ext
        intro j
        simp [Equiv.trans_apply] }
  have himage (μ : Equiv.Perm (Fin n)) :
      D.image μ =
        (matchingPrefixCarrier hDn).image (p0.trans μ) := by
    calc
      D.image μ =
          ((matchingPrefixCarrier hDn).image p0).image μ :=
        congrArg (fun E : Finset (Fin n) => E.image μ) hp0.symm
      _ = (matchingPrefixCarrier hDn).image (p0.trans μ) := by
        rw [Finset.image_image]
        rfl
  calc
    Probability.avg (fun μ : Equiv.Perm (Fin n) => f (D.image μ)) =
        Probability.avg (fun μ : Equiv.Perm (Fin n) =>
          f ((matchingPrefixSlice hDn (comp μ)).1)) := by
      apply Probability.avg_eq_of_const
      intro μ
      rw [himage]
      rfl
    _ = Probability.avg (fun p : Equiv.Perm (Fin n) =>
        f ((matchingPrefixSlice hDn p).1)) :=
      Probability.avg_equiv comp
        (fun p : Equiv.Perm (Fin n) =>
          f ((matchingPrefixSlice hDn p).1))
    _ = Probability.avg (fun C : Slice n D.card => f C.1) :=
      (matchingPrefix_avg_eq_perm hDn (fun C => f C.1)).symm

/-- ASS23 Lemma 3.1 finite pair law: after averaging the paper's joint
ambient-coordinate and Boolean-value randomization, the first query is
uniform and the second flips a uniform fixed-cardinality coordinate slice. -/
theorem avg_assRandomizedPathPoint_pair
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (x y : BooleanCube k)
    (F : BooleanCube (k + t) → BooleanCube (k + t) → ℝ) :
    Probability.avg (fun r :
        Equiv.Perm (Fin (k + t)) × (Fin (k + t) → (Bool ≃ Bool)) =>
      F (assRandomizedPathPoint hk t seed r.1 r.2 x)
        (assRandomizedPathPoint hk t seed r.1 r.2 y)) =
      Probability.avg (fun C :
          Slice (k + t) (assPathDifferenceCoordinates hk t seed x y).card =>
        Probability.avg (fun z : BooleanCube (k + t) =>
          F z (assFlipCoordinates C.1 z))) := by
  calc
    Probability.avg (fun r :
        Equiv.Perm (Fin (k + t)) × (Fin (k + t) → (Bool ≃ Bool)) =>
      F (assRandomizedPathPoint hk t seed r.1 r.2 x)
        (assRandomizedPathPoint hk t seed r.1 r.2 y)) =
        Probability.avg (fun μ : Equiv.Perm (Fin (k + t)) =>
          Probability.avg (fun τ : Fin (k + t) → (Bool ≃ Bool) =>
            F (assRandomizedPathPoint hk t seed μ τ x)
              (assRandomizedPathPoint hk t seed μ τ y))) :=
      Probability.avg_prod_eq_avg_avg (fun μ τ =>
        F (assRandomizedPathPoint hk t seed μ τ x)
          (assRandomizedPathPoint hk t seed μ τ y))
    _ = Probability.avg (fun μ : Equiv.Perm (Fin (k + t)) =>
          Probability.avg (fun z : BooleanCube (k + t) =>
            F z (assFlipCoordinates
              ((assPathDifferenceCoordinates hk t seed x y).image μ) z))) := by
      apply Probability.avg_eq_of_const
      intro μ
      exact avg_assRandomizedPathPoint_pair_tau hk t seed μ x y F
    _ = Probability.avg (fun C :
          Slice (k + t) (assPathDifferenceCoordinates hk t seed x y).card =>
        Probability.avg (fun z : BooleanCube (k + t) =>
          F z (assFlipCoordinates C.1 z))) := by
      exact ass_avg_perm_finset_image_eq_slice
        (assPathDifferenceCoordinates hk t seed x y)
        (fun D => Probability.avg (fun z : BooleanCube (k + t) =>
          F z (assFlipCoordinates D z)))

/-- The size of one terminal-coordinate block in the partition induced by an
ASS path. -/
def assPathFiberSize {k : ℕ} (hk : 0 < k) (t : ℕ)
    (seed : AssSeed k t) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun j => assPathCoordinate hk t seed j = a).card

/-- One ASS deletion adds the deleted coordinate to exactly the terminal
block containing the retained coordinate. -/
theorem assPathFiberSize_succ
    {k : ℕ} (hk : 0 < k) (t : ℕ)
    (choice : AssChoice (k + t)) (tail : AssSeed k t) (a : Fin k) :
    assPathFiberSize hk (t + 1) (choice, tail) a =
      assPathFiberSize hk t tail a +
        if assPathCoordinate hk t tail
            (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i) = a then
          1
        else 0 := by
  change
    (Finset.univ.filter fun j : Fin (k + t + 1) =>
      assPathCoordinate hk t tail
        (assIdentifyIndex (Nat.add_pos_left hk t)
          choice.i choice.j choice.different j) = a).card =
      (Finset.univ.filter fun j : Fin (k + t) =>
        assPathCoordinate hk t tail j = a).card +
        if assPathCoordinate hk t tail
            (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i) = a then
          1
        else 0
  classical
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ choice.j]
  simp only [assIdentifyIndex_deleted, assIdentifyIndex_succAbove]
  simp [add_comm]

/-- A one-step ASS choice is equivalently its deleted coordinate, the retained
coordinate after deletion, and its Boolean permutation.  This is the exact
parameterization used in the Pólya block-count recurrence. -/
def assChoiceDeleteEquiv {r : ℕ} (hr : 0 < r) :
    AssChoice r ≃ Fin (r + 1) × Fin r × (Bool ≃ Bool) :=
  { toFun := fun choice =>
      (choice.j, assDeleteIndex hr choice.j choice.i, choice.permutation)
    invFun := fun data =>
      { i := data.1.succAbove data.2.1
        j := data.1
        different := Fin.succAbove_ne data.1 data.2.1
        permutation := data.2.2 }
    left_inv := by
      intro choice
      cases choice with
      | mk i j different permutation =>
          have hi : j.succAbove (assDeleteIndex hr j i) = i :=
            assDeleteIndex_succAbove_inv hr different
          simp only [AssChoice.mk.injEq]
          exact ⟨hi, trivial, trivial⟩
    right_inv := by
      rintro ⟨j, u, permutation⟩
      simp only
      rw [assDeleteIndex_succAbove hr u] }

/-- Among all one-step choices, a terminal block is selected in proportion to
its current size: every retained coordinate has `r + 1` deleted-coordinate
choices and two Boolean permutations. -/
theorem assChoice_selectedBlock_card
    {k r : ℕ} (hr : 0 < r)
    (phi : Fin r → Fin k) (a : Fin k) :
    (Finset.univ.filter fun choice : AssChoice r =>
      phi (assDeleteIndex hr choice.j choice.i) = a).card =
        2 * (r + 1) *
          (Finset.univ.filter fun u : Fin r => phi u = a).card := by
  classical
  let e :
      {choice : AssChoice r //
        phi (assDeleteIndex hr choice.j choice.i) = a} ≃
        Fin (r + 1) × {u : Fin r // phi u = a} × (Bool ≃ Bool) :=
    { toFun := fun choice =>
        (choice.1.j,
          ⟨assDeleteIndex hr choice.1.j choice.1.i, choice.2⟩,
          choice.1.permutation)
      invFun := fun data =>
        ⟨{ i := data.1.succAbove data.2.1
           j := data.1
           different := Fin.succAbove_ne data.1 data.2.1
           permutation := data.2.2 }, by
          rw [assDeleteIndex_succAbove hr data.2.1]
          exact data.2.1.2⟩
      left_inv := by
        rintro ⟨⟨i, j, different, permutation⟩, hblock⟩
        apply Subtype.ext
        simp only [AssChoice.mk.injEq]
        exact ⟨assDeleteIndex_succAbove_inv hr different, trivial, trivial⟩
      right_inv := by
        rintro ⟨j, ⟨u, hu⟩, permutation⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · apply Subtype.ext
            exact assDeleteIndex_succAbove hr u
          · rfl }
  have hpermutations : Fintype.card (Bool ≃ Bool) = 2 := by
    rw [Fintype.card_equiv (Equiv.refl Bool)]
    norm_num
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  rw [Fintype.card_fin, hpermutations, Fintype.card_subtype]
  ring

/-- The exact Pólya transition law for one ASS step: a dependency block is
selected with probability equal to its current relative size. -/
theorem assChoice_selectedBlock_eventProb
    {k r : ℕ} (hr : 0 < r) (phi : Fin r → Fin k) (a : Fin k) :
    Probability.eventProb (fun choice : AssChoice r =>
      phi (assDeleteIndex hr choice.j choice.i) = a) =
        ((Finset.univ.filter fun u : Fin r => phi u = a).card : ℝ) / r := by
  rw [Probability.eventProb_eq_filter_card_div]
  rw [show
      ((@Finset.filter (AssChoice r)
        (fun choice : AssChoice r =>
          phi (assDeleteIndex hr choice.j choice.i) = a)
        (Classical.decPred _) Finset.univ).card : ℝ) =
          2 * (r + 1) *
            (Finset.univ.filter fun u : Fin r => phi u = a).card by
      rw [Finset.filter_congr_decidable]
      norm_cast
      simpa only using assChoice_selectedBlock_card hr phi a]
  rw [show (Fintype.card (AssChoice r) : ℝ) = 2 * (r + 1) * r by
      exact_mod_cast assChoice_card r]
  field_simp

/-- Sum form of the exact Pólya block-selection law. -/
theorem sum_assChoice_selectedBlock
    {k r : ℕ} (hr : 0 < r) (phi : Fin r → Fin k) (F : Fin k → ℝ) :
    (∑ choice : AssChoice r,
        F (phi (assDeleteIndex hr choice.j choice.i))) =
      (2 * (r + 1) : ℝ) * ∑ a : Fin k,
        ((Finset.univ.filter fun u : Fin r => phi u = a).card : ℝ) * F a := by
  classical
  let selected : AssChoice r → Fin k := fun choice =>
    phi (assDeleteIndex hr choice.j choice.i)
  calc
    (∑ choice : AssChoice r,
        F (phi (assDeleteIndex hr choice.j choice.i))) =
        ∑ a : Fin k, ∑ choice ∈ (Finset.univ.filter fun choice : AssChoice r =>
          selected choice = a), F a := by
      simpa [selected] using
        (Finset.sum_fiberwise' (Finset.univ : Finset (AssChoice r)) selected F).symm
    _ = ∑ a : Fin k,
        ((Finset.univ.filter fun choice : AssChoice r =>
          selected choice = a).card : ℝ) * F a := by
      apply Finset.sum_congr rfl
      intro a _
      simp
    _ = ∑ a : Fin k,
        ((2 * (r + 1) *
          (Finset.univ.filter fun u : Fin r => phi u = a).card : ℕ) : ℝ) * F a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show (Finset.univ.filter fun choice : AssChoice r =>
          selected choice = a).card =
            2 * (r + 1) *
              (Finset.univ.filter fun u : Fin r => phi u = a).card by
        simpa [selected] using assChoice_selectedBlock_card hr phi a]
    _ = (2 * (r + 1) : ℝ) * ∑ a : Fin k,
        ((Finset.univ.filter fun u : Fin r => phi u = a).card : ℝ) * F a := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- Every terminal coordinate occurs in the dependency map of an ASS path. -/
theorem assPathCoordinate_surjective
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t) :
    Function.Surjective (assPathCoordinate hk t seed) := by
  induction t with
  | zero =>
      intro a
      cases seed
      exact ⟨a, rfl⟩
  | succ t iht =>
      rcases seed with ⟨choice, tail⟩
      intro a
      obtain ⟨u, hu⟩ := iht tail a
      refine ⟨choice.j.succAbove u, ?_⟩
      simp only [assPathCoordinate, assIdentifyIndex_succAbove]
      exact hu

/-- Every block of the partition induced by an ASS path is nonempty. -/
theorem assPathFiberSize_pos
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t) (a : Fin k) :
    0 < assPathFiberSize hk t seed a := by
  obtain ⟨j, hj⟩ := assPathCoordinate_surjective hk t seed a
  apply Finset.card_pos.mpr
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

/-- The terminal dependency blocks partition all `k + t` ambient
coordinates. -/
theorem sum_assPathFiberSize
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t) :
    ∑ a : Fin k, assPathFiberSize hk t seed a = k + t := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin (k + t))))
    (t := (Finset.univ : Finset (Fin k)))
    (f := assPathCoordinate hk t seed)
    (fun _ _ => Finset.mem_univ _)
  simpa [assPathFiberSize] using h.symm

/-- If a set contains at least one quarter of the terminal coordinates and
every dependency fiber is well spread, then its complete fiber union contains
at least one sixteenth of the ambient coordinates. -/
theorem assPath_total_le_sixteen_mul_fiberSum
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (A : Finset (Fin k))
    (hspread : ∀ a : Fin k,
      k + t ≤ 4 * k * assPathFiberSize hk t seed a)
    (hA : k ≤ 4 * A.card) :
    k + t ≤ 16 * ∑ a ∈ A, assPathFiberSize hk t seed a := by
  have hsum :
      A.card * (k + t) ≤
        4 * k * ∑ a ∈ A, assPathFiberSize hk t seed a := by
    calc
      A.card * (k + t) = ∑ _a ∈ A, (k + t) := by simp
      _ ≤ ∑ a ∈ A, 4 * k * assPathFiberSize hk t seed a :=
        Finset.sum_le_sum fun a _ => hspread a
      _ = 4 * k * ∑ a ∈ A, assPathFiberSize hk t seed a := by
        rw [Finset.mul_sum]
  have hleft : k * (k + t) ≤ 4 * (A.card * (k + t)) := by
    have h := Nat.mul_le_mul_right (k + t) hA
    nlinarith
  have hscaled := Nat.mul_le_mul_left 4 hsum
  have hcombined :
      k * (k + t) ≤
        k * (16 * ∑ a ∈ A, assPathFiberSize hk t seed a) := by
    calc
      k * (k + t) ≤ 4 * (A.card * (k + t)) := hleft
      _ ≤ 4 * (4 * k * ∑ a ∈ A, assPathFiberSize hk t seed a) := hscaled
      _ = k * (16 * ∑ a ∈ A, assPathFiberSize hk t seed a) := by ring
  exact Nat.le_of_mul_le_mul_left hcombined hk

/-- The Hamming distance of two unrolled terminal queries is the sum of the
complete dependency-fiber sizes over their differing terminal coordinates. -/
theorem assPathDifferenceCoordinates_card_eq_sum_fibers
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (x y : BooleanCube k) :
    (assPathDifferenceCoordinates hk t seed x y).card =
      ∑ a ∈ (Finset.univ.filter fun a : Fin k => x a ≠ y a),
        assPathFiberSize hk t seed a := by
  classical
  let s := assPathDifferenceCoordinates hk t seed x y
  let A := Finset.univ.filter fun a : Fin k => x a ≠ y a
  have hmap : Set.MapsTo (assPathCoordinate hk t seed)
      (s : Set (Fin (k + t))) (A : Set (Fin k)) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
  calc
    s.card =
        ∑ a ∈ A,
          (s.filter fun j => assPathCoordinate hk t seed j = a).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ a ∈ A, assPathFiberSize hk t seed a := by
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hcoord⟩
        exact ⟨Finset.mem_univ _, hcoord⟩
      · rintro ⟨_, hcoord⟩
        refine ⟨?_, hcoord⟩
        have haDiff : x a ≠ y a := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [hcoord] using haDiff⟩
    _ = _ := rfl

/-- Extra block sizes above the one coordinate initially present in every
terminal block. -/
def assPathExtraSize {k : ℕ} (hk : 0 < k) (t : ℕ)
    (seed : AssSeed k t) (a : Fin k) : ℕ :=
  assPathFiberSize hk t seed a - 1

/-- The extra block sizes form a weak `k`-composition of the number of ASS
steps. -/
theorem sum_assPathExtraSize
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t) :
    ∑ a : Fin k, assPathExtraSize hk t seed a = t := by
  have hpoint : ∀ a : Fin k,
      assPathFiberSize hk t seed a = assPathExtraSize hk t seed a + 1 := by
    intro a
    unfold assPathExtraSize
    have hpos := assPathFiberSize_pos hk t seed a
    omega
  have hsum := sum_assPathFiberSize hk t seed
  calc
    ∑ a : Fin k, assPathExtraSize hk t seed a =
        (∑ a : Fin k, assPathFiberSize hk t seed a) - k := by
      rw [show (∑ a : Fin k, assPathFiberSize hk t seed a) =
          (∑ a : Fin k, assPathExtraSize hk t seed a) + k by
        calc
          ∑ a : Fin k, assPathFiberSize hk t seed a =
              ∑ a : Fin k, (assPathExtraSize hk t seed a + 1) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hpoint a
          _ = (∑ a : Fin k, assPathExtraSize hk t seed a) + k := by
            rw [Finset.sum_add_distrib]
            simp]
      omega
    _ = t := by rw [hsum]; omega

/-- One ASS step increments exactly the extra-size coordinate of the selected
terminal block. -/
theorem assPathExtraSize_succ
    {k : ℕ} (hk : 0 < k) (t : ℕ)
    (choice : AssChoice (k + t)) (tail : AssSeed k t) (a : Fin k) :
    assPathExtraSize hk (t + 1) (choice, tail) a =
      assPathExtraSize hk t tail a +
        if assPathCoordinate hk t tail
            (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i) = a then
          1
        else 0 := by
  unfold assPathExtraSize
  rw [assPathFiberSize_succ]
  have hpos := assPathFiberSize_pos hk t tail a
  by_cases hselected : assPathCoordinate hk t tail
      (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i) = a
  · simp [hselected]
    omega
  · simp [hselected]

/-- Weak `k`-compositions of `t`, represented by mathlib's stars-and-bars
antidiagonal carrier. -/
def AssPathComposition (k t : ℕ) : Type :=
  {v : Fin k → ℕ // v ∈ Finset.Nat.antidiagonalTuple k t}

instance assPathCompositionFintype (k t : ℕ) :
    Fintype (AssPathComposition k t) :=
  FinsetCoe.fintype _

/-- The extra-size vector of an ASS path, as a weak composition of the number
of recursive steps. -/
def assPathComposition {k : ℕ} (hk : 0 < k) (t : ℕ)
    (seed : AssSeed k t) : AssPathComposition k t :=
  ⟨assPathExtraSize hk t seed,
    Finset.Nat.mem_antidiagonalTuple.mpr (sum_assPathExtraSize hk t seed)⟩

/-- Increment one coordinate of a weak composition. -/
def assPathCompositionIncrement {k t : ℕ}
    (v : AssPathComposition k t) (a : Fin k) : AssPathComposition k (t + 1) :=
  ⟨fun b => v.1 b + if b = a then 1 else 0, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    rw [Finset.sum_add_distrib]
    have hv := Finset.Nat.mem_antidiagonalTuple.mp v.2
    simp [hv]⟩

/-- The composition induced by a successor seed is obtained by incrementing
the block selected by its retained coordinate. -/
theorem assPathComposition_succ
    {k : ℕ} (hk : 0 < k) (t : ℕ)
    (choice : AssChoice (k + t)) (tail : AssSeed k t) :
    assPathComposition hk (t + 1) (choice, tail) =
      assPathCompositionIncrement (assPathComposition hk t tail)
        (assPathCoordinate hk t tail
          (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i)) := by
  apply Subtype.ext
  funext a
  change assPathExtraSize hk (t + 1) (choice, tail) a =
    assPathExtraSize hk t tail a +
      if a = assPathCoordinate hk t tail
          (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i) then
        1
      else 0
  rw [assPathExtraSize_succ]
  by_cases h : a = assPathCoordinate hk t tail
      (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i)
  · simp [h]
  · have h' : assPathCoordinate hk t tail
        (assDeleteIndex (Nat.add_pos_left hk t) choice.j choice.i) ≠ a := Ne.symm h
    simp [h, h']

/-- Mathlib's multiset stars-and-bars model of the ASS weak-composition
carrier. -/
noncomputable def assPathCompositionEquivSym (k t : ℕ) :
    AssPathComposition k t ≃ Sym (Fin k) t :=
  let e : AssPathComposition k t ≃
      {v : Fin k → ℕ // ∑ a, v a = t} :=
    { toFun := fun v =>
        ⟨v.1, Finset.Nat.mem_antidiagonalTuple.mp v.2⟩
      invFun := fun v =>
        ⟨v.1, Finset.Nat.mem_antidiagonalTuple.mpr v.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  e.trans (Sym.equivNatSumOfFintype (Fin k) t).symm

/-- Stars and bars counts the ASS weak-composition carrier. -/
theorem assPathComposition_card (k t : ℕ) :
    Fintype.card (AssPathComposition k t) = Nat.choose (k + t - 1) t := by
  rw [Fintype.card_congr (assPathCompositionEquivSym k t)]
  simpa only [Fintype.card_fin] using
    (Sym.card_sym_eq_choose (α := Fin k) t)

/-- Consecutive weak-composition cardinalities satisfy the normalization
identity required by the Pólya transition. -/
theorem assPathComposition_card_mul_dimension
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    Fintype.card (AssPathComposition k t) * (k + t) =
      Fintype.card (AssPathComposition k (t + 1)) * (t + 1) := by
  rw [assPathComposition_card, assPathComposition_card]
  have h := Nat.add_one_mul_choose_eq (k + t - 1) t
  have htop : k + t - 1 + 1 = k + t := by omega
  have hsucc : k + (t + 1) - 1 = k + t := by omega
  rw [htop] at h
  rw [hsucc]
  simpa [mul_comm] using h

/-- Comparing stars-and-bars counts when the available mass grows by at most
a factor `q`. -/
theorem choose_add_le_pow_mul_choose_add
    {u t q : ℕ} (hq : 1 ≤ q) (htu : t ≤ q * u) :
    ∀ j : ℕ, Nat.choose (t + j) j ≤ q ^ j * Nat.choose (u + j) j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      have htop : t + j + 1 ≤ q * (u + j + 1) := by
        calc
          t + j + 1 ≤ q * u + (j + 1) := Nat.add_le_add_right htu (j + 1)
          _ ≤ q * u + q * (j + 1) := by
            apply Nat.add_le_add_left
            simpa [mul_comm] using Nat.mul_le_mul_right (j + 1) hq
          _ = q * (u + j + 1) := by ring
      have hmul := Nat.mul_le_mul htop ih
      have htChoose := Nat.add_one_mul_choose_eq (t + j) j
      have huChoose := Nat.add_one_mul_choose_eq (u + j) j
      have hscaled :
          Nat.choose (t + (j + 1)) (j + 1) * (j + 1) ≤
            (q ^ (j + 1) * Nat.choose (u + (j + 1)) (j + 1)) *
              (j + 1) := by
        calc
          Nat.choose (t + (j + 1)) (j + 1) * (j + 1) =
              (t + j + 1) * Nat.choose (t + j) j := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              htChoose.symm
          _ ≤ (q * (u + j + 1)) *
              (q ^ j * Nat.choose (u + j) j) := hmul
          _ = (q ^ (j + 1) * Nat.choose (u + (j + 1)) (j + 1)) *
              (j + 1) := by
            calc
              (q * (u + j + 1)) *
                  (q ^ j * Nat.choose (u + j) j) =
                  q ^ (j + 1) *
                    ((u + j + 1) * Nat.choose (u + j) j) := by
                simp only [pow_succ]
                ring
              _ = q ^ (j + 1) *
                  (Nat.choose (u + (j + 1)) (j + 1) * (j + 1)) := by
                rw [show (u + j + 1) * Nat.choose (u + j) j =
                    Nat.choose (u + (j + 1)) (j + 1) * (j + 1) by
                  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                    huChoose]
              _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hscaled (by omega)

/-- Remove one unit from a positive coordinate of a successor composition. -/
def assPathCompositionDecrement {k t : ℕ}
    (v : AssPathComposition k (t + 1)) (a : Fin k) (ha : 0 < v.1 a) :
    AssPathComposition k t :=
  ⟨fun b => if b = a then v.1 b - 1 else v.1 b, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    cases k with
    | zero => exact Fin.elim0 a
    | succ k =>
        have hv := Finset.Nat.mem_antidiagonalTuple.mp v.2
        rw [Fin.sum_univ_succAbove (fun b : Fin (k + 1) => v.1 b) a] at hv
        rw [Fin.sum_univ_succAbove
          (fun b : Fin (k + 1) => if b = a then v.1 b - 1 else v.1 b) a]
        simp only [ite_eq_left, Fin.succAbove_ne, ite_false]
        omega⟩

theorem assPathCompositionDecrement_increment
    {k t : ℕ} (v : AssPathComposition k t) (a : Fin k) :
    assPathCompositionDecrement (assPathCompositionIncrement v a) a (by
      simp [assPathCompositionIncrement]) = v := by
  apply Subtype.ext
  funext b
  by_cases h : b = a
  · subst b
    simp [assPathCompositionDecrement, assPathCompositionIncrement]
  · simp [assPathCompositionDecrement, assPathCompositionIncrement, h]

theorem assPathCompositionIncrement_decrement
    {k t : ℕ} (v : AssPathComposition k (t + 1)) (a : Fin k)
    (ha : 0 < v.1 a) :
    assPathCompositionIncrement (assPathCompositionDecrement v a ha) a = v := by
  apply Subtype.ext
  funext b
  by_cases h : b = a
  · subst b
    simp [assPathCompositionDecrement, assPathCompositionIncrement]
    omega
  · simp [assPathCompositionDecrement, assPathCompositionIncrement, h]

/-- Pointing the increment in a predecessor composition is equivalent to
pointing a positive coordinate in the successor composition. -/
noncomputable def assPathCompositionPointedEquiv {k t : ℕ} :
    AssPathComposition k t × Fin k ≃
      {p : AssPathComposition k (t + 1) × Fin k // 0 < p.1.1 p.2} :=
  { toFun := fun p =>
      ⟨(assPathCompositionIncrement p.1 p.2, p.2), by
        simp [assPathCompositionIncrement]⟩
    invFun := fun p =>
      (assPathCompositionDecrement p.1.1 p.1.2 p.2, p.1.2)
    left_inv := by
      rintro ⟨v, a⟩
      apply Prod.ext
      · exact assPathCompositionDecrement_increment v a
      · rfl
    right_inv := by
      intro p
      apply Subtype.ext
      apply Prod.ext
      · exact assPathCompositionIncrement_decrement p.1.1 p.1.2 p.2
      · rfl }

/-- Weighted predecessor increments reindex to successor compositions.  The
sum of the successor-coordinate weights is exactly `t + 1`. -/
theorem assPathComposition_weighted_sum_increment
    {k t : ℕ} (F : AssPathComposition k (t + 1) → ℝ) :
    (∑ v : AssPathComposition k t, ∑ a : Fin k,
        (v.1 a + 1 : ℝ) * F (assPathCompositionIncrement v a)) =
      (t + 1 : ℝ) * ∑ w : AssPathComposition k (t + 1), F w := by
  classical
  calc
    (∑ v : AssPathComposition k t, ∑ a : Fin k,
        (v.1 a + 1 : ℝ) * F (assPathCompositionIncrement v a)) =
        ∑ p : AssPathComposition k t × Fin k,
          (p.1.1 p.2 + 1 : ℝ) *
            F (assPathCompositionIncrement p.1 p.2) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ p : {p : AssPathComposition k (t + 1) × Fin k //
          0 < p.1.1 p.2},
        (p.1.1.1 p.1.2 : ℝ) * F p.1.1 := by
      apply Fintype.sum_equiv assPathCompositionPointedEquiv
      intro p
      simp [assPathCompositionPointedEquiv, assPathCompositionIncrement]
    _ = ∑ p : AssPathComposition k (t + 1) × Fin k,
        (p.1.1 p.2 : ℝ) * F p.1 := by
      rw [← Finset.sum_subtype
        (s := (Finset.univ.filter fun p :
          AssPathComposition k (t + 1) × Fin k => 0 < p.1.1 p.2))
        (f := fun p : AssPathComposition k (t + 1) × Fin k =>
          (p.1.1 p.2 : ℝ) * F p.1)]
      · simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : 0 < p.1.1 p.2
        · simp [hp]
        · have hz : p.1.1 p.2 = 0 := by omega
          simp [hz]
      · intro p
        simp
    _ = ∑ w : AssPathComposition k (t + 1),
        (∑ a : Fin k, (w.1 a : ℝ)) * F w := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_mul]
    _ = (t + 1 : ℝ) * ∑ w : AssPathComposition k (t + 1), F w := by
      have hsum (w : AssPathComposition k (t + 1)) :
          ∑ a : Fin k, (w.1 a : ℝ) = (t + 1 : ℝ) := by
        exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp w.2
      simp_rw [hsum]
      rw [Finset.mul_sum]

/-- Common multiplicity of every weak composition in the complete ASS seed
space. -/
def assPathCompositionMultiplicity (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
      (2 * (k + t + 1) : ℝ) * (t + 1) *
        assPathCompositionMultiplicity k t

/-- The complete ASS seed pushes forward uniformly to weak compositions of
the extra fiber sizes. -/
theorem sum_assPathComposition_eq_uniform
    {k : ℕ} (hk : 0 < k) (t : ℕ) (F : AssPathComposition k t → ℝ) :
    (∑ seed : AssSeed k t, F (assPathComposition hk t seed)) =
      assPathCompositionMultiplicity k t *
        ∑ v : AssPathComposition k t, F v := by
  induction t with
  | zero =>
      let base : AssPathComposition k 0 := assPathComposition hk 0 ()
      have hall : ∀ v : AssPathComposition k 0, v = base := by
        intro v
        apply Subtype.ext
        have hvMem : v.1 ∈ ({0} : Finset (Fin k → ℕ)) := by
          rw [← Finset.Nat.antidiagonalTuple_zero_right k]
          exact v.2
        have hbMem : base.1 ∈ ({0} : Finset (Fin k → ℕ)) := by
          rw [← Finset.Nat.antidiagonalTuple_zero_right k]
          exact base.2
        exact (Finset.mem_singleton.mp hvMem).trans
          (Finset.mem_singleton.mp hbMem).symm
      have hsum : (∑ v : AssPathComposition k 0, F v) = F base := by
        calc
          (∑ v : AssPathComposition k 0, F v) =
              ∑ _v : AssPathComposition k 0, F base := by
            apply Finset.sum_congr rfl
            intro v _
            rw [hall v]
          _ = F base := by
            rw [Finset.sum_const]
            simp [assPathComposition_card]
      rw [show (∑ seed : AssSeed k 0,
          F (assPathComposition hk 0 seed)) = F base by
        change (∑ seed : Unit, F (assPathComposition hk 0 seed)) = F base
        simp [base]]
      simp only [assPathCompositionMultiplicity, one_mul]
      exact hsum.symm
  | succ t iht =>
      let H : AssPathComposition k t → ℝ := fun v =>
        ∑ a : Fin k, (v.1 a + 1 : ℝ) *
          F (assPathCompositionIncrement v a)
      have hchoice (tail : AssSeed k t) :
          (∑ choice : AssChoice (k + t),
            F (assPathComposition hk (t + 1) (choice, tail))) =
            (2 * (k + t + 1) : ℝ) * H (assPathComposition hk t tail) := by
        rw [show (∑ choice : AssChoice (k + t),
            F (assPathComposition hk (t + 1) (choice, tail))) =
            ∑ choice : AssChoice (k + t),
              F (assPathCompositionIncrement (assPathComposition hk t tail)
                (assPathCoordinate hk t tail
                  (assDeleteIndex (Nat.add_pos_left hk t)
                    choice.j choice.i))) by
          apply Finset.sum_congr rfl
          intro choice _
          rw [assPathComposition_succ]]
        rw [sum_assChoice_selectedBlock (Nat.add_pos_left hk t)
          (assPathCoordinate hk t tail)
          (fun a => F (assPathCompositionIncrement
            (assPathComposition hk t tail) a))]
        unfold H
        push_cast
        apply congrArg ((2 * (k + t + 1) : ℝ) * ·)
        apply Finset.sum_congr rfl
        intro a _
        have hpos := assPathFiberSize_pos hk t tail a
        change (assPathFiberSize hk t tail a : ℝ) *
            F (assPathCompositionIncrement (assPathComposition hk t tail) a) =
          (assPathExtraSize hk t tail a + 1 : ℝ) *
            F (assPathCompositionIncrement (assPathComposition hk t tail) a)
        congr 1
        norm_cast
        unfold assPathExtraSize
        omega
      change (∑ seed : AssChoice (k + t) × AssSeed k t,
          F (assPathComposition hk (t + 1) seed)) = _
      rw [Fintype.sum_prod_type]
      calc
        (∑ choice : AssChoice (k + t), ∑ tail : AssSeed k t,
            F (assPathComposition hk (t + 1) (choice, tail))) =
            ∑ tail : AssSeed k t, ∑ choice : AssChoice (k + t),
              F (assPathComposition hk (t + 1) (choice, tail)) := by
          rw [Finset.sum_comm]
        _ = ∑ tail : AssSeed k t,
            (2 * (k + t + 1) : ℝ) * H (assPathComposition hk t tail) := by
          apply Finset.sum_congr rfl
          intro tail _
          exact hchoice tail
        _ = (2 * (k + t + 1) : ℝ) *
            ∑ tail : AssSeed k t, H (assPathComposition hk t tail) := by
          rw [Finset.mul_sum]
        _ = (2 * (k + t + 1) : ℝ) *
            (assPathCompositionMultiplicity k t *
              ∑ v : AssPathComposition k t, H v) := by rw [iht H]
        _ = (2 * (k + t + 1) : ℝ) *
            (assPathCompositionMultiplicity k t *
              ((t + 1 : ℝ) *
                ∑ w : AssPathComposition k (t + 1), F w)) := by
          rw [assPathComposition_weighted_sum_increment F]
        _ = assPathCompositionMultiplicity k (t + 1) *
            ∑ w : AssPathComposition k (t + 1), F w := by
          simp only [assPathCompositionMultiplicity]
          ring

theorem assPathCompositionMultiplicity_pos
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    0 < assPathCompositionMultiplicity k t := by
  induction t with
  | zero => simp [assPathCompositionMultiplicity]
  | succ t iht =>
      simp only [assPathCompositionMultiplicity]
      positivity

theorem assSeed_card_eq_compositionMultiplicity_mul_card
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (Fintype.card (AssSeed k t) : ℝ) =
      assPathCompositionMultiplicity k t *
        Fintype.card (AssPathComposition k t) := by
  have h := sum_assPathComposition_eq_uniform hk t (fun _ => (1 : ℝ))
  simpa using h

/-- Uniform averaging over the recursive seed is exactly uniform
averaging over its weak-composition fiber-size vector. -/
theorem avg_assPathComposition_eq_uniform
    {k : ℕ} (hk : 0 < k) (t : ℕ) (F : AssPathComposition k t → ℝ) :
    Probability.avg (fun seed : AssSeed k t => F (assPathComposition hk t seed)) =
      Probability.avg F := by
  unfold Probability.avg
  rw [sum_assPathComposition_eq_uniform hk t F]
  rw [assSeed_card_eq_compositionMultiplicity_mul_card hk t]
  have hm : assPathCompositionMultiplicity k t ≠ 0 :=
    ne_of_gt (assPathCompositionMultiplicity_pos hk t)
  have hc : (Fintype.card (AssPathComposition k t) : ℝ) ≠ 0 := by
    have hcPos : 0 < Fintype.card (AssPathComposition k t) :=
      Fintype.card_pos_iff.mpr
        ⟨assPathComposition hk t (Classical.choice (assSeed_nonempty hk))⟩
    exact_mod_cast Nat.ne_of_gt hcPos
  field_simp

/-- The paper's well-spread event for a terminal fiber composition. -/
def assPathCompositionWellSpread (k t : ℕ) (v : AssPathComposition k t) : Prop :=
  ∀ a : Fin k, k + t ≤ 4 * k * (v.1 a + 1)

theorem assPathCompositionWellSpread_iff_fibers
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t) :
    assPathCompositionWellSpread k t (assPathComposition hk t seed) ↔
      ∀ a : Fin k, k + t ≤ 4 * k * assPathFiberSize hk t seed a := by
  have hfiber (a : Fin k) :
      assPathExtraSize hk t seed a + 1 = assPathFiberSize hk t seed a := by
    unfold assPathExtraSize
    have hpos := assPathFiberSize_pos hk t seed a
    omega
  constructor
  · intro h a
    have ha := h a
    change k + t ≤ 4 * k * (assPathExtraSize hk t seed a + 1) at ha
    rwa [hfiber a] at ha
  · intro h a
    change k + t ≤ 4 * k * (assPathExtraSize hk t seed a + 1)
    rw [hfiber a]
    exact h a

/-- Under a good recursive partition, terminal queries separated on at least
one quarter of the terminal coordinates induce an ambient Hamming distance at
least one sixteenth of the ambient dimension. -/
theorem assPathDifferenceCoordinates_lower_of_wellSpread
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (x y : BooleanCube k)
    (hgood : assPathCompositionWellSpread k t
      (assPathComposition hk t seed))
    (hlower : k ≤ 4 *
      (Finset.univ.filter fun a : Fin k => x a ≠ y a).card) :
    k + t ≤ 16 * (assPathDifferenceCoordinates hk t seed x y).card := by
  rw [assPathDifferenceCoordinates_card_eq_sum_fibers]
  exact assPath_total_le_sixteen_mul_fiberSum hk t seed _
    ((assPathCompositionWellSpread_iff_fibers hk t seed).mp hgood) hlower

/-- The symmetric upper-distance half of ASS23 Claim 3.6: if two terminal
queries agree on at least one quarter of the terminal coordinates, then their
ambient images also agree on at least one sixteenth of the coordinates. -/
theorem assPathDifferenceCoordinates_complement_lower_of_wellSpread
    {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t)
    (x y : BooleanCube k)
    (hgood : assPathCompositionWellSpread k t
      (assPathComposition hk t seed))
    (hupper : 4 *
      (Finset.univ.filter fun a : Fin k => x a ≠ y a).card ≤ 3 * k) :
    k + t ≤
      16 * ((k + t) - (assPathDifferenceCoordinates hk t seed x y).card) := by
  classical
  let D := Finset.univ.filter fun a : Fin k => x a ≠ y a
  let E := Finset.univ.filter fun a : Fin k => x a = y a
  have hcardPartition : D.card + E.card = k := by
    simpa [D, E] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (fun a => x a ≠ y a))
  have hE : k ≤ 4 * E.card := by
    change 4 * D.card ≤ 3 * k at hupper
    omega
  have hsumPartition :
      (∑ a ∈ D, assPathFiberSize hk t seed a) +
          ∑ a ∈ E, assPathFiberSize hk t seed a = k + t := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin k)) (fun a => x a ≠ y a)
      (assPathFiberSize hk t seed)
    simpa [D, E, sum_assPathFiberSize hk t seed] using h
  have hdiff := assPathDifferenceCoordinates_card_eq_sum_fibers
    hk t seed x y
  have hsumE :
      (∑ a ∈ E, assPathFiberSize hk t seed a) =
        (k + t) - (assPathDifferenceCoordinates hk t seed x y).card := by
    change (assPathDifferenceCoordinates hk t seed x y).card =
        ∑ a ∈ D, assPathFiberSize hk t seed a at hdiff
    omega
  have hbound := assPath_total_le_sixteen_mul_fiberSum hk t seed E
    ((assPathCompositionWellSpread_iff_fibers hk t seed).mp hgood) hE
  rwa [hsumE] at hbound

/-- At a well-spread recursive seed, every terminal query pair separated by
between one quarter and three quarters has the ASS23 small-set pair bound after
the paper's ambient permutation and coordinatewise Boolean randomization. -/
theorem exists_assRandomizedPathPoint_pair_bound_of_wellSpread :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (hk : 0 < k) (t : ℕ) (seed : AssSeed k t),
        assPathCompositionWellSpread k t
          (assPathComposition hk t seed) →
        ∀ (x y : BooleanCube k),
          k ≤ 4 *
            (Finset.univ.filter fun a : Fin k => x a ≠ y a).card →
          4 * (Finset.univ.filter fun a : Fin k => x a ≠ y a).card ≤
            3 * k →
          ∀ A : Finset (BooleanCube (k + t)),
            Probability.avg (fun r :
                Equiv.Perm (Fin (k + t)) ×
                  (Fin (k + t) → (Bool ≃ Bool)) =>
              Boolean.Cube.indicator A
                  (assRandomizedPathPoint hk t seed r.1 r.2 x) *
                Boolean.Cube.indicator A
                  (assRandomizedPathPoint hk t seed r.1 r.2 y)) ≤
              C * (Boolean.Cube.measure A) ^ (401 / 400 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_assSphericalIndicator_balancedRadius_pair_bound
  refine ⟨C, hCpos, ?_⟩
  intro k hk t seed hgood x y hlower hupper A
  let D := assPathDifferenceCoordinates hk t seed x y
  have hm : 0 < k + t := Nat.add_pos_left hk t
  have hDle : D.card ≤ k + t := by
    calc
      D.card ≤ (Finset.univ : Finset (Fin (k + t))).card :=
        Finset.card_le_card (Finset.subset_univ D)
      _ = k + t := by simp
  have hsliceCard :
      0 < Fintype.card (Slice (k + t) D.card) := by
    rw [slice_card_eq_choose]
    exact Nat.choose_pos hDle
  let : Nonempty (Slice (k + t) D.card) :=
    Fintype.card_pos_iff.mp hsliceCard
  have hlowerAmbient : k + t ≤ 16 * D.card := by
    dsimp [D]
    exact assPathDifferenceCoordinates_lower_of_wellSpread
      hk t seed x y hgood hlower
  have hupperAmbient :
      k + t ≤ 16 * ((k + t) - D.card) := by
    dsimp [D]
    exact assPathDifferenceCoordinates_complement_lower_of_wellSpread
      hk t seed x y hgood hupper
  have hspherical :=
    hC hm hDle hlowerAmbient hupperAmbient A
  have hpairLaw :=
    avg_assRandomizedPathPoint_pair hk t seed x y
      (fun z w => Boolean.Cube.indicator A z * Boolean.Cube.indicator A w)
  have hfold :
      Probability.avg (fun C : Slice (k + t) D.card =>
        Probability.avg (fun z : BooleanCube (k + t) =>
          Boolean.Cube.indicator A z *
            Boolean.Cube.indicator A (assFlipCoordinates C.1 z))) =
      Probability.avg (fun z : BooleanCube (k + t) =>
        Boolean.Cube.indicator A z *
          assSphericalAverage D.card (Boolean.Cube.indicator A) z) := by
    calc
      _ = Probability.avg (fun z : BooleanCube (k + t) =>
          Probability.avg (fun C : Slice (k + t) D.card =>
            Boolean.Cube.indicator A z *
              Boolean.Cube.indicator A (assFlipCoordinates C.1 z))) :=
        Probability.avg_avg_comm _
      _ = Probability.avg (fun z : BooleanCube (k + t) =>
          Boolean.Cube.indicator A z *
            Probability.avg (fun C : Slice (k + t) D.card =>
              Boolean.Cube.indicator A (assFlipCoordinates C.1 z))) := by
        apply congrArg Probability.avg
        funext z
        rw [Probability.avg_mul_left]
      _ = _ := by rfl
  calc
    Probability.avg (fun r :
        Equiv.Perm (Fin (k + t)) ×
          (Fin (k + t) → (Bool ≃ Bool)) =>
      Boolean.Cube.indicator A
          (assRandomizedPathPoint hk t seed r.1 r.2 x) *
        Boolean.Cube.indicator A
          (assRandomizedPathPoint hk t seed r.1 r.2 y)) =
      Probability.avg (fun C : Slice (k + t) D.card =>
        Probability.avg (fun z : BooleanCube (k + t) =>
          Boolean.Cube.indicator A z *
            Boolean.Cube.indicator A (assFlipCoordinates C.1 z))) := by
      simpa [D] using hpairLaw
    _ = Probability.avg (fun z : BooleanCube (k + t) =>
        Boolean.Cube.indicator A z *
          assSphericalAverage D.card (Boolean.Cube.indicator A) z) := hfold
    _ ≤ C * (Boolean.Cube.measure A) ^ (401 / 400 : ℝ) := hspherical

/-- The well-spread pair bound specialized to the repeated direct balanced
code from ASS23 Claim 3.7. -/
theorem exists_assRandomizedPathPoint_repeatedDirectCode_pair_bound_of_wellSpread :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
        (t : ℕ) (seed : AssSeed (R * (128 * n)) t),
          assPathCompositionWellSpread (R * (128 * n)) t
            (assPathComposition (by positivity) t seed) →
          ∀ (S : Submodule (ZMod 2)
              (Fin (128 * n) → ZMod 2)),
            (∀ z ∈ S, z ≠ 0 →
              32 * n ≤ PCP.DinurReingold.gvWeight z ∧
                PCP.DinurReingold.gvWeight z ≤ 96 * n) →
            ∀ (u v : S), u ≠ v →
              ∀ A : Finset (BooleanCube (R * (128 * n) + t)),
                Probability.avg (fun r :
                    Equiv.Perm (Fin (R * (128 * n) + t)) ×
                      (Fin (R * (128 * n) + t) → (Bool ≃ Bool)) =>
                  Boolean.Cube.indicator A
                      (assRandomizedPathPoint (by positivity) t seed r.1 r.2
                        (assRepeatCubeCoordinates R
                          (assDirectCodeQuery u.1))) *
                    Boolean.Cube.indicator A
                      (assRandomizedPathPoint (by positivity) t seed r.1 r.2
                        (assRepeatCubeCoordinates R
                          (assDirectCodeQuery v.1)))) ≤
                  C * (Boolean.Cube.measure A) ^ (401 / 400 : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_assRandomizedPathPoint_pair_bound_of_wellSpread
  refine ⟨C, hCpos, ?_⟩
  intro R n hR hn t seed hgood S hdist u v huv A
  have hk : 0 < R * (128 * n) := by positivity
  have hval : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  have hdiffMem : u.1 - v.1 ∈ S := S.sub_mem u.2 v.2
  have hdiffNe : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr hval
  obtain ⟨hlower, hupper⟩ := hdist (u.1 - v.1) hdiffMem hdiffNe
  have hcard :
      (Finset.univ.filter fun a : Fin (R * (128 * n)) =>
        assRepeatCubeCoordinates R (assDirectCodeQuery u.1) a ≠
          assRepeatCubeCoordinates R (assDirectCodeQuery v.1) a).card =
        R * PCP.DinurReingold.gvWeight (u.1 - v.1) := by
    rw [← assRepeatDirectCodeQuery_xor_true_card
      (R := R) u.1 v.1]
    congr 1
  apply hC hk t seed hgood
    (assRepeatCubeCoordinates R (assDirectCodeQuery u.1))
    (assRepeatCubeCoordinates R (assDirectCodeQuery v.1))
  · rw [hcard]
    calc
      R * (128 * n) = 4 * (R * (32 * n)) := by ring
      _ ≤ 4 * (R * PCP.DinurReingold.gvWeight (u.1 - v.1)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left R hlower)
  · rw [hcard]
    calc
      4 * (R * PCP.DinurReingold.gvWeight (u.1 - v.1)) ≤
          4 * (R * (96 * n)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left R hupper)
      _ = 3 * (R * (128 * n)) := by ring

/-- ASS23 Lemma 3.1 at one fixed well-spread recursive seed.  The exact
marginals and ordered distinct-pair bound force the repeated terminal test to
reject under the paper's common ambient-coordinate and Boolean-value
randomization. -/
theorem exists_assRepeatedFixedCodeTest_randomizedPath_rejection_ge_of_wellSpread :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R n d t : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
        {G : Type*} [AddCommGroup G]
        (seed : AssSeed (R * (128 * n)) t),
          assPathCompositionWellSpread (R * (128 * n)) t
            (assPathComposition (by positivity) t seed) →
          ∀ (S : Submodule (ZMod 2)
              (Fin (128 * n) → ZMod 2)) [Fintype S],
            ∀ (η : Module.Dual (ZMod 2) S),
              η ∉ assLowCoordinateCharacters S d →
            (∀ z ∈ S, z ≠ 0 →
              32 * n ≤ PCP.DinurReingold.gvWeight z ∧
                PCP.DinurReingold.gvWeight z ≤ 96 * n) →
            ∀ f : BooleanCube (R * (128 * n) + t) → G,
              (Fintype.card S : ℝ) * cubeDegreeDistance (d := d) f -
                  ((Finset.univ : Finset S).offDiag.card : ℝ) * C *
                    cubeDegreeDistance (d := d) f ^ (401 / 400 : ℝ) ≤
                Probability.eventProb (fun r :
                    Equiv.Perm (Fin (R * (128 * n) + t)) ×
                      (Fin (R * (128 * n) + t) → (Bool ≃ Bool)) =>
                  (assRepeatedFixedCodeTest (R := R)
                      (G := G) (d := d) S).rejectionEvent
                    (fun x => f (assRandomizedPathPoint
                      (by positivity) t seed r.1 r.2 x)) ()) := by
  classical
  obtain ⟨C, hCpos, hC⟩ :=
    exists_assRandomizedPathPoint_repeatedDirectCode_pair_bound_of_wellSpread
  refine ⟨C, hCpos, ?_⟩
  intro R n d t hR hn G inst seed hgood S instS η hη hdist f
  let hk : 0 < R * (128 * n) := by positivity
  obtain ⟨p, hp, hpmin⟩ := cube_exists_closestPolynomial (d := d) f
  let A : Finset (BooleanCube (R * (128 * n) + t)) :=
    Finset.univ.filter (fun x =>
      f x ≠ GroupPolynomial.eval p (fun b i => b i) x)
  let δ : ℝ := cubeDegreeDistance (d := d) f
  let pred : S →
      (Equiv.Perm (Fin (R * (128 * n) + t)) ×
        (Fin (R * (128 * n) + t) → (Bool ≃ Bool))) → Prop :=
    fun u r =>
      assRandomizedPathPoint hk t seed r.1 r.2
        (assRepeatCubeCoordinates R (assDirectCodeQuery u.1)) ∈ A
  have hmeasure : Boolean.Cube.measure A = δ := by
    simpa [A, δ, Boolean.Cube.measure, cubeMismatchCount] using
      cube_closestPolynomial_distance_eq f p hpmin
  have hmarginal (u : S) : Probability.eventProb (pred u) = δ := by
    calc
      Probability.eventProb (pred u) =
        Probability.avg (fun r :
              Equiv.Perm (Fin (R * (128 * n) + t)) ×
                (Fin (R * (128 * n) + t) → (Bool ≃ Bool)) =>
            Boolean.Cube.indicator A
              (assRandomizedPathPoint hk t seed r.1 r.2
                (assRepeatCubeCoordinates R
                  (assDirectCodeQuery u.1)))) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext r
        by_cases hmem : pred u r <;>
          simp [pred, Boolean.Cube.indicator, hmem]
      _ = Probability.avg (Boolean.Cube.indicator A) :=
        avg_assRandomizedPathPoint hk t seed
          (assRepeatCubeCoordinates R (assDirectCodeQuery u.1))
          (Boolean.Cube.indicator A)
      _ = Boolean.Cube.measure A := by
        rw [← Boolean.Cube.avg_eq_UST_avg]
        exact Boolean.Cube.avg_indicator A
      _ = δ := hmeasure
  have hpair (u v : S) (huv : u ≠ v) :
      Probability.eventProb (fun r => pred u r ∧ pred v r) ≤
        C * δ ^ (401 / 400 : ℝ) := by
    calc
      Probability.eventProb (fun r => pred u r ∧ pred v r) =
        Probability.avg (fun r :
              Equiv.Perm (Fin (R * (128 * n) + t)) ×
                (Fin (R * (128 * n) + t) → (Bool ≃ Bool)) =>
            Boolean.Cube.indicator A
                (assRandomizedPathPoint hk t seed r.1 r.2
                  (assRepeatCubeCoordinates R
                    (assDirectCodeQuery u.1))) *
              Boolean.Cube.indicator A
                (assRandomizedPathPoint hk t seed r.1 r.2
                  (assRepeatCubeCoordinates R
                    (assDirectCodeQuery v.1)))) := by
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext r
        by_cases hu : pred u r <;>
          by_cases hv : pred v r <;>
            simp [pred, Boolean.Cube.indicator, hu, hv]
      _ ≤ C * (Boolean.Cube.measure A) ^ (401 / 400 : ℝ) :=
        hC hR hn t seed hgood S hdist u v huv A
      _ = C * δ ^ (401 / 400 : ℝ) := by rw [hmeasure]
  have hexactOne_le_reject :
      Probability.eventProb (fun r :
          Equiv.Perm (Fin (R * (128 * n) + t)) ×
            (Fin (R * (128 * n) + t) → (Bool ≃ Bool)) =>
        ((Finset.univ : Finset S).filter fun u => pred u r).card = 1) ≤
      Probability.eventProb (fun r :
          Equiv.Perm (Fin (R * (128 * n) + t)) ×
            (Fin (R * (128 * n) + t) → (Bool ≃ Bool)) =>
        (assRepeatedFixedCodeTest (R := R)
            (G := G) (d := d) S).rejectionEvent
          (fun x => f (assRandomizedPathPoint hk t seed r.1 r.2 x)) ()) := by
    apply Probability.eventProb_mono
    intro r hone
    have hpfun : GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun (b : BooleanCube (R * (128 * n) + t)) i => b i) d
        (fun z => GroupPolynomial.eval p
          (fun (b : BooleanCube (R * (128 * n) + t)) i => b i) z) :=
      ⟨p, hp, fun _ => rfl⟩
    have hppull := isPolynomialOfDegreeAtMost_assRandomizedPathPoint
      hk seed r.1 r.2
      (fun z => GroupPolynomial.eval p
        (fun (b : BooleanCube (R * (128 * n) + t)) i => b i) z) hpfun
    apply assRepeatedFixedCodeTest_rejects_of_exactlyOne_disagreement
      (R := R) S η hη
      (fun x => f (assRandomizedPathPoint hk t seed r.1 r.2 x))
      (fun x => GroupPolynomial.eval p
        (fun (b : BooleanCube (R * (128 * n) + t)) i => b i)
        (assRandomizedPathPoint hk t seed r.1 r.2 x))
      hppull
    simpa [pred, A] using hone
  have hbonf := ass_eventProb_exactlyOne_ge_sum_sub_offDiag
    (s := (Finset.univ : Finset S)) pred
  have hsingle :
      (∑ u ∈ (Finset.univ : Finset S), Probability.eventProb (pred u)) =
        (Fintype.card S : ℝ) * δ := by
    simp [hmarginal]
  have hoff :
      (∑ uv ∈ (Finset.univ : Finset S).offDiag,
        Probability.eventProb (fun r => pred uv.1 r ∧ pred uv.2 r)) ≤
      ((Finset.univ : Finset S).offDiag.card : ℝ) *
        (C * δ ^ (401 / 400 : ℝ)) := by
    calc
      _ ≤ ∑ _uv ∈ (Finset.univ : Finset S).offDiag,
          C * δ ^ (401 / 400 : ℝ) := by
        apply Finset.sum_le_sum
        intro uv huv
        exact hpair uv.1 uv.2 (Finset.mem_offDiag.mp huv).2.2
      _ = ((Finset.univ : Finset S).offDiag.card : ℝ) *
          (C * δ ^ (401 / 400 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  change (Fintype.card S : ℝ) * δ -
      ((Finset.univ : Finset S).offDiag.card : ℝ) * C *
        δ ^ (401 / 400 : ℝ) ≤ _
  calc
    _ = (Fintype.card S : ℝ) * δ -
        ((Finset.univ : Finset S).offDiag.card : ℝ) *
          (C * δ ^ (401 / 400 : ℝ)) := by ring
    _ ≤ (∑ u ∈ (Finset.univ : Finset S), Probability.eventProb (pred u)) -
        (∑ uv ∈ (Finset.univ : Finset S).offDiag,
          Probability.eventProb (fun r => pred uv.1 r ∧ pred uv.2 r)) := by
      rw [hsingle]
      linarith
    _ ≤ Probability.eventProb (fun r =>
        ((Finset.univ : Finset S).filter fun u => pred u r).card = 1) :=
      hbonf
    _ ≤ _ := hexactOne_le_reject

/-- Add the same baseline `s` to every coordinate of a weak composition. -/
def assPathCompositionShift {k t s : ℕ} (hle : k * s ≤ t)
    (v : AssPathComposition k (t - k * s)) : AssPathComposition k t :=
  ⟨fun a => v.1 a + s, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    rw [Finset.sum_add_distrib]
    have hv := Finset.Nat.mem_antidiagonalTuple.mp v.2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
    rw [hv]
    simpa [mul_comm] using Nat.sub_add_cancel hle⟩

theorem assPathCompositionShift_injective
    {k t s : ℕ} (hle : k * s ≤ t) :
    Function.Injective (assPathCompositionShift hle) := by
  intro v w hvw
  apply Subtype.ext
  funext a
  have ha := congrArg (fun z : AssPathComposition k t => z.1 a) hvw
  change v.1 a + s = w.1 a + s at ha
  omega

theorem assPathCompositionShift_wellSpread
    {k t s : ℕ} (hle : k * s ≤ t)
    (hbound : k + t < 4 * k * (s + 1))
    (v : AssPathComposition k (t - k * s)) :
    assPathCompositionWellSpread k t (assPathCompositionShift hle v) := by
  intro a
  unfold assPathCompositionShift
  dsimp only
  have : s + 1 ≤ v.1 a + s + 1 := by omega
  nlinarith

/-- Uniform baseline shifting injects the reduced composition carrier into
the well-spread event. -/
theorem assPathComposition_card_le_wellSpread
    {k t s : ℕ} (hle : k * s ≤ t)
    (hbound : k + t < 4 * k * (s + 1)) :
    Fintype.card (AssPathComposition k (t - k * s)) ≤
      (Finset.univ.filter
        (assPathCompositionWellSpread k t)).card := by
  classical
  let lift : AssPathComposition k (t - k * s) →
      {v : AssPathComposition k t // assPathCompositionWellSpread k t v} :=
    fun v => ⟨assPathCompositionShift hle v,
      assPathCompositionShift_wellSpread hle hbound v⟩
  have hinj : Function.Injective lift := by
    intro v w h
    apply assPathCompositionShift_injective hle
    exact congrArg Subtype.val h
  rw [← Fintype.card_subtype]
  exact Fintype.card_le_of_injective lift hinj

/-- A uniformly random positive ASS fiber composition is well spread with
probability at least `2 ^ (-(k - 1))`, in finite-cardinality form. -/
theorem assPathComposition_card_le_pow_mul_wellSpread
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    Fintype.card (AssPathComposition k t) ≤
      2 ^ (k - 1) *
        (Finset.univ.filter
          (assPathCompositionWellSpread k t)).card := by
  classical
  by_cases htk : t < k
  · have hall : ∀ v : AssPathComposition k t,
        assPathCompositionWellSpread k t v := by
      intro v a
      have hright : 4 * k ≤ 4 * k * (v.1 a + 1) := by
        nlinarith
      omega
    have hfilter :
        Finset.univ.filter (assPathCompositionWellSpread k t) =
          (Finset.univ : Finset (AssPathComposition k t)) :=
      Finset.filter_eq_self.mpr (fun v _ => hall v)
    rw [hfilter, Finset.card_univ]
    have hp : 1 ≤ 2 ^ (k - 1) := one_le_pow₀ (by omega)
    simpa using Nat.mul_le_mul_right
      (Fintype.card (AssPathComposition k t)) hp
  · have hkt : k ≤ t := le_of_not_gt htk
    let s := (k + t) / (4 * k)
    have hden : 0 < 4 * k := by positivity
    have hdiv : 4 * (k * s) ≤ k + t := by
      calc
        4 * (k * s) = s * (4 * k) := by ring
        _ ≤ k + t := Nat.div_mul_le_self (k + t) (4 * k)
    have hle : k * s ≤ t := by omega
    have htwice : 2 * (k * s) ≤ t := by omega
    have htu : t ≤ 2 * (t - k * s) := by omega
    have hbound : k + t < 4 * k * (s + 1) := by
      exact Nat.lt_mul_div_succ (k + t) hden
    have hshift := assPathComposition_card_le_wellSpread hle hbound
    have hcard (u : ℕ) :
        Fintype.card (AssPathComposition k u) =
          Nat.choose (u + (k - 1)) (k - 1) := by
      rw [assPathComposition_card]
      have htop : k + u - 1 = u + (k - 1) := by omega
      rw [htop]
      have hsmall : k - 1 ≤ u + (k - 1) := by omega
      have hsym := Nat.choose_symm hsmall
      have hsub : u + (k - 1) - (k - 1) = u := by omega
      simpa [hsub] using hsym
    calc
      Fintype.card (AssPathComposition k t) =
          Nat.choose (t + (k - 1)) (k - 1) := hcard t
      _ ≤ 2 ^ (k - 1) *
          Nat.choose ((t - k * s) + (k - 1)) (k - 1) :=
        choose_add_le_pow_mul_choose_add (q := 2) (by omega) htu (k - 1)
      _ = 2 ^ (k - 1) *
          Fintype.card (AssPathComposition k (t - k * s)) := by
        rw [hcard]
      _ ≤ 2 ^ (k - 1) *
          (Finset.univ.filter
            (assPathCompositionWellSpread k t)).card :=
        Nat.mul_le_mul_left _ hshift

/-- The recursive ASS seed produces a well-spread terminal partition
with probability at least `2 ^ (-(k - 1))`, uniformly in the path length. -/
theorem assPathCompositionWellSpread_eventProb_ge
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    1 / (2 : ℝ) ^ (k - 1) ≤
      Probability.eventProb (fun seed : AssSeed k t =>
        assPathCompositionWellSpread k t (assPathComposition hk t seed)) := by
  classical
  change 1 / (2 : ℝ) ^ (k - 1) ≤
    Probability.avg (fun seed : AssSeed k t =>
      if assPathCompositionWellSpread k t (assPathComposition hk t seed) then
        (1 : ℝ) else 0)
  rw [avg_assPathComposition_eq_uniform hk t
    (fun v => if assPathCompositionWellSpread k t v then (1 : ℝ) else 0)]
  rw [Probability.avg_dite_indicator]
  have hcount := assPathComposition_card_le_pow_mul_wellSpread hk t
  have hp : 0 < (2 : ℝ) ^ (k - 1) := by positivity
  have hcNat : 0 < Fintype.card (AssPathComposition k t) :=
    Fintype.card_pos_iff.mpr
      ⟨assPathComposition hk t (Classical.choice (assSeed_nonempty hk))⟩
  have hc : (0 : ℝ) < Fintype.card (AssPathComposition k t) := by
    exact_mod_cast hcNat
  apply (div_le_div_iff₀ hp hc).2
  norm_num
  have hcount' :
      Fintype.card (AssPathComposition k t) ≤
        (Finset.univ.filter (assPathCompositionWellSpread k t)).card *
          2 ^ (k - 1) := by
    simpa [mul_comm] using hcount
  exact_mod_cast hcount'

/-- A recursive ASS path visits the middle-distance region at some dimension,
including possibly the terminal dimension. -/
def assPathReachesMiddle {G : Type*} [AddCommGroup G]
    {k : ℕ} (hk : 0 < k) (L d : ℕ) :
    ∀ t, (BooleanCube (k + t) → G) → AssSeed k t → Prop
  | 0, f, _seed =>
      assLowDistanceThreshold k < cubeDegreeDistance (d := d) f ∧
        cubeDegreeDistance (d := d) f ≤ assHighDistanceThreshold k L
  | t + 1, f, seed =>
      let g : BooleanCube (k + t) → G := fun y =>
        f (assRestriction (Nat.add_pos_left hk t)
          seed.1.i seed.1.j seed.1.different seed.1.permutation y)
      (assLowDistanceThreshold k < cubeDegreeDistance (d := d) g ∧
          cubeDegreeDistance (d := d) g ≤ assHighDistanceThreshold k L) ∨
        assPathReachesMiddle hk L d t g seed.2

/-- The terminal function reached by an ASS path remains in the high-distance
region. -/
def assTerminalHigh {G : Type*} [AddCommGroup G]
    {k : ℕ} (hk : 0 < k) (L d t : ℕ)
    (f : BooleanCube (k + t) → G) (seed : AssSeed k t) : Prop :=
  assHighDistanceThreshold k L <
    cubeDegreeDistance (d := d)
      (fun x => f (assPathRestriction hk t seed x))

theorem assPathAvoidsHighToLow_imp_terminalHigh_or_reachesMiddle
    {k L d t : ℕ} (hk : 0 < k)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (k + t) → G) (seed : AssSeed k t)
    (hhigh : assHighDistanceThreshold k L <
      cubeDegreeDistance (d := d) f)
    (hsurv : assPathAvoidsHighToLow hk L d t f seed) :
    assTerminalHigh hk L d t f seed ∨
      assPathReachesMiddle hk L d t f seed := by
  induction t with
  | zero =>
      left
      cases seed
      simpa [assTerminalHigh, assPathRestriction] using hhigh
  | succ t iht =>
      rcases seed with ⟨choice, tail⟩
      let g : BooleanCube (k + t) → G := fun y =>
        f (assRestriction (Nat.add_pos_left hk t)
          choice.i choice.j choice.different choice.permutation y)
      have hstep :
          assLowDistanceThreshold k < cubeDegreeDistance (d := d) g ∧
            assPathAvoidsHighToLow hk L d t g tail := by
        simpa [assPathAvoidsHighToLow, hhigh, g] using hsurv
      by_cases hg : assHighDistanceThreshold k L <
          cubeDegreeDistance (d := d) g
      · rcases iht g tail hg hstep.2 with hterminal | hmiddle
        · left
          simpa [assTerminalHigh, assPathRestriction, g] using hterminal
        · right
          simpa [assPathReachesMiddle, g] using Or.inr hmiddle
      · right
        have hmiddle :
            assLowDistanceThreshold k < cubeDegreeDistance (d := d) g ∧
              cubeDegreeDistance (d := d) g ≤ assHighDistanceThreshold k L :=
          ⟨hstep.1, le_of_not_gt hg⟩
        simpa [assPathReachesMiddle, g] using Or.inl hmiddle

/-- ASS23 Theorem 3.3's high/middle stopping event.  Starting from a high
state, with at least the recursive survival factor the path either stays high
through the terminal restriction or visits the middle-distance region. -/
theorem assPathSurvivalFactor_le_terminalHigh_or_middle_eventProb
    {k L d : ℕ} (hk : 0 < k) (hd : 1 ≤ d)
    (hN : 2 * L ≤ k + 1) (hdt : d + 2 ≤ L) (hLk : 4 * L ≤ k)
    (hkd : d + 3 ≤ k)
    {G : Type*} [AddCommGroup G]
    (t : ℕ) (f : BooleanCube (k + t) → G)
    (hhigh : assHighDistanceThreshold k L <
      cubeDegreeDistance (d := d) f) :
    assPathSurvivalFactor k t ≤
      Probability.eventProb (fun seed : AssSeed k t =>
        assTerminalHigh hk L d t f seed ∨
          assPathReachesMiddle hk L d t f seed) := by
  calc
    assPathSurvivalFactor k t ≤
        Probability.eventProb (assPathAvoidsHighToLow hk L d t f) :=
      assPathSurvivalFactor_le_eventProb hk hd hN hdt hLk hkd t f
    _ ≤ Probability.eventProb (fun seed : AssSeed k t =>
        assTerminalHigh hk L d t f seed ∨
          assPathReachesMiddle hk L d t f seed) := by
      apply Probability.eventProb_mono
      intro seed hsurv
      exact assPathAvoidsHighToLow_imp_terminalHigh_or_reachesMiddle
        hk f seed hhigh hsurv

/-- The original recursive ASS tester: its seed is exactly one legal
identification choice at each dimension, followed by the terminal tester
seed.  This is `T_(I,r)` in ASS23. -/
def assRecursiveCubeTest {k t q : ℕ} {G : Type*}
    (hk : 0 < k) (T : FiniteQueryTest (BooleanCube k) G q) :
    FiniteQueryTest (BooleanCube (k + t)) G q := by
  letI : Fintype (AssSeed k t) := assSeedFintype k t
  let : Fintype T.Seed := T.seedFintype
  exact
    { Seed := AssSeed k t × T.Seed
      seedFintype := inferInstance
      seedNonempty :=
        ⟨(Classical.choice (assSeed_nonempty hk),
          Classical.choice T.seedNonempty)⟩
      query := fun r i => assPathRestriction hk t r.1 (T.query r.2 i)
      accepts := fun r answers => T.accepts r.2 answers }

/-- Exposing the first recursive ASS choice rewrites rejection probability as
the average rejection probability of the recursive tail. -/
theorem assRecursiveCubeTest_rejectionProbability_eq_avg_step
    {k t q : ℕ} (hk : 0 < k)
    {G : Type*} (T : FiniteQueryTest (BooleanCube k) G q)
    (f : BooleanCube (k + (t + 1)) → G) :
    (assRecursiveCubeTest (t := t + 1) hk T).rejectionProbability f =
      Probability.avg (fun choice : AssChoice (k + t) =>
        (assRecursiveCubeTest (t := t) hk T).rejectionProbability
          (fun y => f (assRestriction (Nat.add_pos_left hk t)
            choice.i choice.j choice.different choice.permutation y))) := by
  classical
  let : Fintype T.Seed := T.seedFintype
  let Eold : (AssChoice (k + t) × AssSeed k t) × T.Seed → Prop :=
    fun z => T.rejectionEvent
      (fun x => f (assPathRestriction hk (t + 1) z.1 x)) z.2
  let Enew : AssChoice (k + t) × (AssSeed k t × T.Seed) → Prop :=
    fun z => T.rejectionEvent
      (fun x => f (assRestriction (Nat.add_pos_left hk t)
        z.1.i z.1.j z.1.different z.1.permutation
        (assPathRestriction hk t z.2.1 x))) z.2.2
  change Probability.eventProb Eold =
    Probability.avg (fun choice : AssChoice (k + t) =>
      Probability.eventProb (fun z : AssSeed k t × T.Seed =>
        T.rejectionEvent
          (fun x => f (assPathRestriction hk (t + 1)
            (choice, z.1) x)) z.2))
  have hreindex : Probability.eventProb Eold = Probability.eventProb Enew := by
    apply Probability.eventProb_equiv
      (Equiv.prodAssoc (AssChoice (k + t)) (AssSeed k t) T.Seed)
    intro z
    rfl
  rw [hreindex, Probability.eventProb_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro choice
  rfl

/-- On a path whose terminal restriction remains above the high-distance
threshold, the exhaustive terminal test of the recursive ASS tester rejects. -/
theorem assRecursiveExhaustiveCubeTest_rejects_of_terminalHigh
    {k L d t : ℕ} (hk : 0 < k)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (k + t) → G) (seed : AssSeed k t)
    (hterminal : assTerminalHigh hk L d t f seed) :
    (assRecursiveCubeTest (t := t) hk
      (exhaustiveCubeTest (G := G) d k)).rejectionEvent f (seed, ()) := by
  intro haccept
  have hjunta : BooleanJuntaDegreeAtMost d
      (fun x => f (assPathRestriction hk t seed x)) := by
    simpa [assRecursiveCubeTest, exhaustiveCubeTest,
      FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView] using haccept
  have hzero :
      cubeDegreeDistance (d := d)
          (fun x => f (assPathRestriction hk t seed x)) = 0 :=
    cubeDegreeDistance_eq_zero_of_isPolynomial
      (booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost hjunta)
  have hthreshold : 0 < assHighDistanceThreshold k L := by
    unfold assHighDistanceThreshold
    positivity
  unfold assTerminalHigh at hterminal
  rw [hzero] at hterminal
  exact (not_lt_of_ge hthreshold.le) hterminal

/-- ASS23 Theorem 3.3's stopping composition.  At a high-distance parent,
the one-step estimate leaves the low region with the paper's survival factor.
High children continue recursively, while middle children use the
uniform tail soundness bound `hsmall`; terminal-high paths reject
exhaustively. -/
theorem assRecursiveExhaustiveCubeTest_rejectionProbability_ge_of_high
    {k L d : ℕ} (hk : 0 < k) (hd : 1 ≤ d)
    (hN : 2 * L ≤ k + 1) (hdt : d + 2 ≤ L)
    (hLk : 4 * L ≤ k) (hkd : d + 3 ≤ k)
    {β : ℝ} (hβnonneg : 0 ≤ β) (hβone : β ≤ 1)
    {G : Type*} [AddCommGroup G]
    (hsmall : ∀ {t : ℕ} (g : BooleanCube (k + t) → G),
      assLowDistanceThreshold k < cubeDegreeDistance (d := d) g →
      cubeDegreeDistance (d := d) g ≤ assHighDistanceThreshold k L →
      β ≤ (assRecursiveCubeTest (t := t) hk
        (exhaustiveCubeTest (G := G) d k)).rejectionProbability g)
    (t : ℕ) (f : BooleanCube (k + t) → G)
    (hhigh : assHighDistanceThreshold k L <
      cubeDegreeDistance (d := d) f) :
    β * assPathSurvivalFactor k t ≤
      (assRecursiveCubeTest (t := t) hk
        (exhaustiveCubeTest (G := G) d k)).rejectionProbability f := by
  induction t with
  | zero =>
      have hterminal : assTerminalHigh hk L d 0 f () := by
        simpa [assTerminalHigh, assPathRestriction] using hhigh
      have hreject :=
        assRecursiveExhaustiveCubeTest_rejects_of_terminalHigh
          hk f () hterminal
      have hrejection :
          (assRecursiveCubeTest (t := 0) hk
            (exhaustiveCubeTest (G := G) d k)).rejectionProbability f = 1 := by
        unfold FiniteQueryTest.rejectionProbability
        change Probability.eventProb (fun z : Unit × Unit =>
          (assRecursiveCubeTest (t := 0) hk
            (exhaustiveCubeTest (G := G) d k)).rejectionEvent f z) = 1
        have hevent : (fun z : Unit × Unit =>
            (assRecursiveCubeTest (t := 0) hk
              (exhaustiveCubeTest (G := G) d k)).rejectionEvent f z) =
            (fun _ : Unit × Unit => True) := by
          funext z
          rcases z with ⟨z₁, z₂⟩
          cases z₁
          cases z₂
          exact propext ⟨fun _ => True.intro, fun _ => hreject⟩
        rw [hevent]
        unfold Probability.eventProb Probability.avg
        simp
      rw [assPathSurvivalFactor, hrejection]
      simpa using hβone
  | succ t iht =>
      let r := k + t
      let g : AssChoice r → BooleanCube r → G := fun choice y =>
        f (assRestriction (Nat.add_pos_left hk t)
          choice.i choice.j choice.different choice.permutation y)
      have hstep :
          assStepSurvivalFactor k r ≤
            Probability.eventProb (fun choice : AssChoice r =>
              assLowDistanceThreshold k <
                cubeDegreeDistance (d := d) (g choice)) := by
        simpa [r, g] using ass_oneStep_not_low_eventProb_ge
          hk hd hN hdt hLk hkd (Nat.le_add_right k t) f hhigh
      have hscaleNonneg :
          0 ≤ β * assPathSurvivalFactor k t :=
        mul_nonneg hβnonneg (assPathSurvivalFactor_pos hk).le
      have hmul :
          β * (assStepSurvivalFactor k r *
              assPathSurvivalFactor k t) ≤
            (β * assPathSurvivalFactor k t) *
              Probability.eventProb (fun choice : AssChoice r =>
                assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (g choice)) := by
        have h := mul_le_mul_of_nonneg_left hstep hscaleNonneg
        nlinarith
      have havg :
          (β * assPathSurvivalFactor k t) *
              Probability.eventProb (fun choice : AssChoice r =>
                assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (g choice)) =
            Probability.avg (fun choice : AssChoice r =>
              if assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (g choice) then
                β * assPathSurvivalFactor k t
              else 0) := by
        unfold Probability.eventProb
        rw [← Probability.avg_mul_left]
        apply congrArg Probability.avg
        funext choice
        by_cases hgood : assLowDistanceThreshold k <
            cubeDegreeDistance (d := d) (g choice) <;> simp [hgood]
      have hfiber (choice : AssChoice r) :
          (if assLowDistanceThreshold k <
              cubeDegreeDistance (d := d) (g choice) then
            β * assPathSurvivalFactor k t
          else 0) ≤
            (assRecursiveCubeTest (t := t) hk
              (exhaustiveCubeTest (G := G) d k)).rejectionProbability
                (g choice) := by
        by_cases hgood : assLowDistanceThreshold k <
            cubeDegreeDistance (d := d) (g choice)
        · simp only [hgood, ite_true]
          by_cases hchildHigh : assHighDistanceThreshold k L <
              cubeDegreeDistance (d := d) (g choice)
          · exact iht (g choice) hchildHigh
          · have hsurvivalLe :
                β * assPathSurvivalFactor k t ≤ β :=
              mul_le_of_le_one_right hβnonneg
                (assPathSurvivalFactor_le_one hk)
            exact hsurvivalLe.trans
              (hsmall (g choice) hgood (le_of_not_gt hchildHigh))
        · simp only [hgood, ite_false]
          let Ttail := assRecursiveCubeTest (t := t) hk
            (exhaustiveCubeTest (G := G) d k)
          let : Fintype Ttail.Seed := Ttail.seedFintype
          unfold FiniteQueryTest.rejectionProbability
          exact Probability.eventProb_nonneg _
      rw [assPathSurvivalFactor,
        assRecursiveCubeTest_rejectionProbability_eq_avg_step]
      calc
        β * (assStepSurvivalFactor k (k + t) *
            assPathSurvivalFactor k t) =
            β * (assStepSurvivalFactor k r *
              assPathSurvivalFactor k t) := by rfl
        _ ≤ (β * assPathSurvivalFactor k t) *
              Probability.eventProb (fun choice : AssChoice r =>
                assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (g choice)) := hmul
        _ = Probability.avg (fun choice : AssChoice r =>
              if assLowDistanceThreshold k <
                  cubeDegreeDistance (d := d) (g choice) then
                β * assPathSurvivalFactor k t
              else 0) := havg
        _ ≤ Probability.avg (fun choice : AssChoice r =>
            (assRecursiveCubeTest (t := t) hk
              (exhaustiveCubeTest (G := G) d k)).rejectionProbability
                (g choice)) :=
          Probability.avg_le_avg hfiber

/-- The original ASS recursive tester preserves perfect completeness: every
path is a coordinate substitution of the tested function. -/
theorem assRecursiveCubeTest_perfectCompleteness
    {k t q d : ℕ} {G : Type*} [AddCommGroup G]
    (hk : 0 < k) (T : FiniteQueryTest (BooleanCube k) G q)
    (hT : T.PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f)) :
    (assRecursiveCubeTest (t := t) hk T).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f) := by
  intro f hf r
  rcases r with ⟨seed, rT⟩
  change T.acceptanceEvent
    (fun b => f (assPathRestriction hk t seed b)) rT
  apply hT
  have hpath := isPolynomialOfDegreeAtMost_assRandomizedPathPoint
    hk seed (Equiv.refl _) (fun _ => Equiv.refl Bool) f hf
  convert hpath using 1
  funext b
  rfl

/-- Transport one recursive ASS choice through an ambient Boolean-cube
automorphism.  The edge endpoints are renamed by `μ`, while the edge's
Boolean equivalence is conjugated by the endpoint value permutations. -/
def assChoiceAutomorphismMap {r : ℕ}
    (μ : Equiv.Perm (Fin (r + 1)))
    (τ : Fin (r + 1) → (Bool ≃ Bool))
    (choice : AssChoice r) : AssChoice r :=
  { i := μ choice.i
    j := μ choice.j
    different := fun h => choice.different (μ.injective h)
    permutation :=
      ((τ (μ choice.i)).symm.trans choice.permutation).trans
        (τ (μ choice.j)) }

lemma assChoiceAutomorphismMap_injective {r : ℕ}
    (μ : Equiv.Perm (Fin (r + 1)))
    (τ : Fin (r + 1) → (Bool ≃ Bool)) :
    Function.Injective (assChoiceAutomorphismMap μ τ) := by
  intro c₁ c₂ h
  have hi : c₁.i = c₂.i := μ.injective
    (congrArg AssChoice.i h)
  have hj : c₁.j = c₂.j := μ.injective
    (congrArg AssChoice.j h)
  have hp : c₁.permutation = c₂.permutation := by
    apply Equiv.ext
    intro b
    have hperm := congrArg AssChoice.permutation h
    have hvalue := DFunLike.congr_fun hperm
      ((τ (μ c₁.i)) b)
    have hout :
        (τ (μ c₁.j)) (c₁.permutation b) =
          (τ (μ c₁.j)) (c₂.permutation b) := by
      simpa only [assChoiceAutomorphismMap, Equiv.trans_apply,
        Equiv.symm_apply_apply, hi, hj] using hvalue
    exact (τ (μ c₁.j)).injective hout
  cases c₁
  cases c₂
  simp_all

/-- The coordinate permutation induced on the retained `r` coordinates after
transporting a deletion through an ambient permutation. -/
noncomputable def assChildCoordinatePermutation {r : ℕ}
    (hr : 0 < r) (μ : Equiv.Perm (Fin (r + 1))) (j : Fin (r + 1)) :
    Equiv.Perm (Fin r) := by
  let f : Fin r → Fin r := fun a =>
    assDeleteIndex hr (μ j) (μ (j.succAbove a))
  have hf : Function.Injective f := by
    intro a b hab
    have ha : μ (j.succAbove a) ≠ μ j :=
      μ.injective.ne (Fin.succAbove_ne j a)
    have hb : μ (j.succAbove b) ≠ μ j :=
      μ.injective.ne (Fin.succAbove_ne j b)
    have hs := congrArg (μ j).succAbove hab
    rw [assDeleteIndex_succAbove_inv hr ha,
      assDeleteIndex_succAbove_inv hr hb] at hs
    exact Fin.succAbove_right_injective (μ.injective hs)
  exact Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, rfl⟩)

@[simp]
lemma assChildCoordinatePermutation_apply {r : ℕ}
    (hr : 0 < r) (μ : Equiv.Perm (Fin (r + 1))) (j : Fin (r + 1))
    (a : Fin r) :
    assChildCoordinatePermutation hr μ j a =
      assDeleteIndex hr (μ j) (μ (j.succAbove a)) := by
  rfl

lemma assChildCoordinatePermutation_succAbove {r : ℕ}
    (hr : 0 < r) (μ : Equiv.Perm (Fin (r + 1))) (j : Fin (r + 1))
    (a : Fin r) :
    (μ j).succAbove (assChildCoordinatePermutation hr μ j a) =
      μ (j.succAbove a) := by
  rw [assChildCoordinatePermutation_apply,
    assDeleteIndex_succAbove_inv]
  exact μ.injective.ne (Fin.succAbove_ne j a)

lemma assChildCoordinatePermutation_retained {r : ℕ}
    (hr : 0 < r) (μ : Equiv.Perm (Fin (r + 1)))
    {i j : Fin (r + 1)} (hij : i ≠ j) :
    assChildCoordinatePermutation hr μ j
        (assDeleteIndex hr j i) =
      assDeleteIndex hr (μ j) (μ i) := by
  rw [assChildCoordinatePermutation_apply,
    assDeleteIndex_succAbove_inv hr hij]

/-- The Boolean value permutations induced on the retained child cube. -/
def assChildValuePermutation {r : ℕ}
    (μ : Equiv.Perm (Fin (r + 1)))
    (τ : Fin (r + 1) → (Bool ≃ Bool))
    (j : Fin (r + 1)) : Fin r → (Bool ≃ Bool) :=
  fun b => τ ((μ j).succAbove b)

/-- One recursive ASS restriction is covariant under Boolean-cube
automorphisms.  The ambient automorphism transports the head choice and leaves
an induced automorphism on the retained child cube. -/
theorem assRestriction_automorphism_conjugation
    {r : ℕ} (hr : 0 < r)
    (μ : Equiv.Perm (Fin (r + 1)))
    (τ : Fin (r + 1) → (Bool ≃ Bool))
    (choice : AssChoice r) (x : BooleanCube r) :
    booleanCubeCoordinateSubstitution μ.symm τ
        (assRestriction hr choice.i choice.j choice.different
          choice.permutation x) =
      assRestriction hr
        (assChoiceAutomorphismMap μ τ choice).i
        (assChoiceAutomorphismMap μ τ choice).j
        (assChoiceAutomorphismMap μ τ choice).different
        (assChoiceAutomorphismMap μ τ choice).permutation
        (booleanCubeCoordinateSubstitution
          (assChildCoordinatePermutation hr μ choice.j).symm
          (assChildValuePermutation μ τ choice.j) x) := by
  funext l
  by_cases hl : l = μ choice.j
  · subst l
    simp only [booleanCubeCoordinateSubstitution, Equiv.symm_apply_apply]
    rw [assRestriction_apply_deleted hr choice.different]
    simp only [assChoiceAutomorphismMap]
    rw [assRestriction_apply_deleted]
    simp only [Equiv.trans_apply]
    have hret :=
      assChildCoordinatePermutation_retained hr μ choice.different
    have hchild :
        (assChildCoordinatePermutation hr μ choice.j).symm
            (assDeleteIndex hr (μ choice.j) (μ choice.i)) =
          assDeleteIndex hr choice.j choice.i := by
      rw [← hret, Equiv.symm_apply_apply]
    simp only [booleanCubeCoordinateSubstitution]
    rw [hchild]
    have hsucc :=
      assDeleteIndex_succAbove_inv hr
        (μ.injective.ne choice.different)
    simp only [assChildValuePermutation]
    rw [hsucc]
    simp
  · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hl
    subst l
    simp only [booleanCubeCoordinateSubstitution]
    simp only [assChoiceAutomorphismMap]
    rw [assRestriction_apply_succAbove]
    have hcoord :
        μ.symm ((μ choice.j).succAbove b) =
          choice.j.succAbove
            ((assChildCoordinatePermutation hr μ choice.j).symm b) := by
      apply μ.injective
      rw [μ.apply_symm_apply,
        ← assChildCoordinatePermutation_succAbove hr μ choice.j
          ((assChildCoordinatePermutation hr μ choice.j).symm b),
        Equiv.apply_symm_apply]
    rw [hcoord, assRestriction_apply_succAbove]
    rfl

/-- Transport a complete staged ASS path through an ambient cube
automorphism.  Besides the reindexed path seed, the construction returns the
terminal cube automorphism induced after all restrictions. -/
def assSeedAutomorphismData {k : ℕ} (hk : 0 < k) :
    ∀ t : ℕ,
      Equiv.Perm (Fin (k + t)) →
      (Fin (k + t) → (Bool ≃ Bool)) →
      AssSeed k t →
      AssSeed k t ×
        (Equiv.Perm (Fin k) × (Fin k → (Bool ≃ Bool)))
  | 0, μ, τ, () => ((), (μ, τ))
  | t + 1, μ, τ, (choice, tail) =>
      let child :=
        assSeedAutomorphismData hk t
          (assChildCoordinatePermutation (Nat.add_pos_left hk t) μ choice.j)
          (assChildValuePermutation μ τ choice.j) tail
      ((assChoiceAutomorphismMap μ τ choice, child.1), child.2)

/-- Complete ASS path covariance, obtained by iterating the one-step
restriction law while retaining the terminal automorphism. -/
theorem assPathRestriction_automorphism_conjugation
    {k : ℕ} (hk : 0 < k) (t : ℕ)
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool))
    (seed : AssSeed k t) (x : BooleanCube k) :
    booleanCubeCoordinateSubstitution μ.symm τ
        (assPathRestriction hk t seed x) =
      assPathRestriction hk t
        (assSeedAutomorphismData hk t μ τ seed).1
        (booleanCubeCoordinateSubstitution
          (assSeedAutomorphismData hk t μ τ seed).2.1.symm
          (assSeedAutomorphismData hk t μ τ seed).2.2 x) := by
  induction t with
  | zero =>
      cases seed
      rfl
  | succ t iht =>
      rcases seed with ⟨choice, tail⟩
      simp only [assPathRestriction, assSeedAutomorphismData]
      rw [assRestriction_automorphism_conjugation]
      congr 1
      exact iht
        (assChildCoordinatePermutation (Nat.add_pos_left hk t) μ choice.j)
        (assChildValuePermutation μ τ choice.j) tail

/-- For each fixed ambient automorphism, transport acts injectively on the
complete recursive path seed. -/
theorem assSeedAutomorphismData_injective
    {k : ℕ} (hk : 0 < k) :
    ∀ (t : ℕ) (μ : Equiv.Perm (Fin (k + t)))
      (τ : Fin (k + t) → (Bool ≃ Bool)),
      Function.Injective
        (fun seed : AssSeed k t =>
          (assSeedAutomorphismData hk t μ τ seed).1) := by
  intro t
  induction t with
  | zero =>
      intro μ τ a b _h
      cases a
      cases b
      rfl
  | succ t iht =>
      intro μ τ s₁ s₂ h
      rcases s₁ with ⟨choice₁, tail₁⟩
      rcases s₂ with ⟨choice₂, tail₂⟩
      simp only [assSeedAutomorphismData] at h
      have hchoiceMap :
          assChoiceAutomorphismMap μ τ choice₁ =
            assChoiceAutomorphismMap μ τ choice₂ :=
        congrArg Prod.fst h
      have hchoice :=
        assChoiceAutomorphismMap_injective μ τ hchoiceMap
      subst choice₂
      have htailMap :
          (assSeedAutomorphismData hk t
            (assChildCoordinatePermutation (Nat.add_pos_left hk t)
              μ choice₁.j)
            (assChildValuePermutation μ τ choice₁.j) tail₁).1 =
          (assSeedAutomorphismData hk t
            (assChildCoordinatePermutation (Nat.add_pos_left hk t)
              μ choice₁.j)
            (assChildValuePermutation μ τ choice₁.j) tail₂).1 :=
        congrArg Prod.snd h
      have htail := iht
        (assChildCoordinatePermutation (Nat.add_pos_left hk t) μ choice₁.j)
        (assChildValuePermutation μ τ choice₁.j) htailMap
      subst tail₂
      rfl

/-- The complete path-seed permutation induced by one fixed ambient cube
automorphism. -/
noncomputable def assSeedAutomorphismEquiv
    {k : ℕ} (hk : 0 < k) (t : ℕ)
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool)) :
    AssSeed k t ≃ AssSeed k t :=
  Equiv.ofBijective
    (fun seed => (assSeedAutomorphismData hk t μ τ seed).1)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨assSeedAutomorphismData_injective hk t μ τ, rfl⟩)

@[simp]
theorem assSeedAutomorphismEquiv_apply
    {k : ℕ} (hk : 0 < k) (t : ℕ)
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool))
    (seed : AssSeed k t) :
    assSeedAutomorphismEquiv hk t μ τ seed =
      (assSeedAutomorphismData hk t μ τ seed).1 := by
  rfl

/-- Exhaustive degree testing is invariant under coordinate renaming and
independent Boolean value permutations. -/
theorem exhaustiveCubeTest_rejectionEvent_automorphism_iff
    {m d : ℕ} {G : Type*} [AddCommGroup G]
    (μ : Equiv.Perm (Fin m))
    (τ : Fin m → (Bool ≃ Bool))
    (f : BooleanCube m → G) :
    (exhaustiveCubeTest (G := G) d m).rejectionEvent
        (fun x => f (booleanCubeCoordinateSubstitution μ.symm τ x)) () ↔
      (exhaustiveCubeTest (G := G) d m).rejectionEvent f () := by
  simp only [FiniteQueryTest.rejectionEvent,
    FiniteQueryTest.acceptanceEvent, FiniteQueryTest.oracleView,
    exhaustiveCubeTest, Equiv.symm_apply_apply]
  have hforward : BooleanJuntaDegreeAtMost d f →
      BooleanJuntaDegreeAtMost d
        (fun x => f (booleanCubeCoordinateSubstitution μ.symm τ x)) := by
    intro hf
    exact isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost
      (isPolynomialOfDegreeAtMost_coordinateSubstitution
        (booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost hf))
  have hbackward : BooleanJuntaDegreeAtMost d
      (fun x => f (booleanCubeCoordinateSubstitution μ.symm τ x)) →
      BooleanJuntaDegreeAtMost d f := by
    intro hf
    let τinv : Fin m → (Bool ≃ Bool) := fun i => (τ (μ i)).symm
    have hpull := isPolynomialOfDegreeAtMost_coordinateSubstitution
      (φ := fun i : Fin m => μ i) (π := τinv)
      (booleanJuntaDegreeAtMost_imp_isPolynomialOfDegreeAtMost hf)
    apply isPolynomialOfDegreeAtMost_imp_booleanJuntaDegreeAtMost
    convert hpull using 1
    funext x
    congr 1
    funext j
    simp [booleanCubeCoordinateSubstitution, τinv]
  exact not_congr ⟨hbackward, hforward⟩

/-- For a fixed ambient automorphism, complete path transport and terminal
degree invariance identify the unrolled exhaustive rejection event with the
original recursive event. -/
theorem fixedOuterExhaustiveRejection_eventProb_eq
    {k t d : ℕ} (hk : 0 < k)
    {G : Type*} [AddCommGroup G]
    (μ : Equiv.Perm (Fin (k + t)))
    (τ : Fin (k + t) → (Bool ≃ Bool))
    (f : BooleanCube (k + t) → G) :
    Probability.eventProb (fun z : AssSeed k t × Unit =>
      (exhaustiveCubeTest (G := G) d k).rejectionEvent
        (fun x => f (assRandomizedPathPoint hk t z.1 μ τ x)) z.2) =
      Probability.eventProb (fun z : AssSeed k t × Unit =>
        (exhaustiveCubeTest (G := G) d k).rejectionEvent
          (fun x => f (assPathRestriction hk t z.1 x)) z.2) := by
  apply Probability.eventProb_equiv
    ((assSeedAutomorphismEquiv hk t μ τ).prodCongr
      (Equiv.refl Unit))
  intro z
  rcases z with ⟨seed, rT⟩
  cases rT
  have hquery :
      (fun x => f (assRandomizedPathPoint hk t seed μ τ x)) =
        (fun x => f (assPathRestriction hk t
          (assSeedAutomorphismData hk t μ τ seed).1
          (booleanCubeCoordinateSubstitution
            (assSeedAutomorphismData hk t μ τ seed).2.1.symm
            (assSeedAutomorphismData hk t μ τ seed).2.2 x))) := by
    funext x
    congr 1
    exact assPathRestriction_automorphism_conjugation
      hk t μ τ seed x
  rw [hquery]
  simpa only [Equiv.prodCongr_apply, Prod.map_apply,
    assSeedAutomorphismEquiv_apply, Equiv.refl_apply] using
    (exhaustiveCubeTest_rejectionEvent_automorphism_iff
      (d := d)
      (assSeedAutomorphismData hk t μ τ seed).2.1
      (assSeedAutomorphismData hk t μ τ seed).2.2
      (fun x => f (assPathRestriction hk t
        (assSeedAutomorphismData hk t μ τ seed).1 x)))

/-- ASS23 Lemma 15's alternate unrolled description of the recursive test.
It exposes an ambient coordinate permutation and independent alphabet
permutations before the complete identification path. -/
def assUnrolledCubeTest {k t q : ℕ} {G : Type*}
    (hk : 0 < k) (T : FiniteQueryTest (BooleanCube k) G q) :
    FiniteQueryTest (BooleanCube (k + t)) G q := by
  letI : Fintype (AssSeed k t) := assSeedFintype k t
  letI : Fintype T.Seed := T.seedFintype
  exact
    { Seed :=
        (Equiv.Perm (Fin (k + t)) × (Fin (k + t) → (Bool ≃ Bool))) ×
          (AssSeed k t × T.Seed)
      seedFintype := inferInstance
      seedNonempty := by
        exact ⟨((Equiv.refl _, fun _ => Equiv.refl Bool),
          (Classical.choice (assSeed_nonempty hk),
            Classical.choice T.seedNonempty))⟩
      query := fun r i =>
        assRandomizedPathPoint hk t r.2.1 r.1.1 r.1.2 (T.query r.2.2 i)
      accepts := fun r answers => T.accepts r.2.2 answers }

/-- ASS23 Lemma 15's alternate unrolled exhaustive test has exactly the same
rejection probability as the original recursive test.  For each fixed outer
automorphism the complete path-seed action is a bijection, and the remaining
terminal automorphism preserves exhaustive degree testing. -/
theorem assUnrolledExhaustiveCubeTest_rejectionProbability_eq_recursive
    {k t d : ℕ} (hk : 0 < k)
    {G : Type*} [AddCommGroup G]
    (f : BooleanCube (k + t) → G) :
    (assUnrolledCubeTest (t := t) hk
      (exhaustiveCubeTest (G := G) d k)).rejectionProbability f =
      (assRecursiveCubeTest (t := t) hk
        (exhaustiveCubeTest (G := G) d k)).rejectionProbability f := by
  classical
  let O :=
    Equiv.Perm (Fin (k + t)) ×
      (Fin (k + t) → (Bool ≃ Bool))
  change
    Probability.eventProb (fun z : O × (AssSeed k t × Unit) =>
      (exhaustiveCubeTest (G := G) d k).rejectionEvent
        (fun x => f (assRandomizedPathPoint
          hk t z.2.1 z.1.1 z.1.2 x)) z.2.2) =
      Probability.eventProb (fun z : AssSeed k t × Unit =>
        (exhaustiveCubeTest (G := G) d k).rejectionEvent
          (fun x => f (assPathRestriction hk t z.1 x)) z.2)
  rw [Probability.eventProb_prod_eq_avg_right]
  rw [← Probability.avg_const (α := O)
    (Probability.eventProb (fun z : AssSeed k t × Unit =>
      (exhaustiveCubeTest (G := G) d k).rejectionEvent
        (fun x => f (assPathRestriction hk t z.1 x)) z.2))]
  apply Probability.avg_eq_of_const
  intro outer
  exact fixedOuterExhaustiveRejection_eventProb_eq
    hk outer.1 outer.2 f

/-- The fixed-code terminal test is pointwise dominated by the exhaustive
terminal test after composing both with the same recursive ASS path. -/
theorem assRecursiveRepeatedFixedCodeTest_rejectionProbability_le_exhaustive
    {R D t d : ℕ} (hk : 0 < R * D)
    {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S]
    (f : BooleanCube (R * D + t) → G) :
    (assUnrolledCubeTest (t := t) hk
        (assRepeatedFixedCodeTest (R := R)
          (G := G) (d := d) S)).rejectionProbability f ≤
      (assUnrolledCubeTest (t := t) hk
        (exhaustiveCubeTest (G := G) d (R * D))).rejectionProbability f := by
  classical
  let : Fintype (AssSeed (R * D) t) := assSeedFintype (R * D) t
  let O :=
    Equiv.Perm (Fin (R * D + t)) ×
      (Fin (R * D + t) → (Bool ≃ Bool))
  change
    Probability.eventProb (fun z : O × (AssSeed (R * D) t × Unit) =>
      (assRepeatedFixedCodeTest (R := R)
          (G := G) (d := d) S).rejectionEvent
        (fun x => f (assRandomizedPathPoint
          hk t z.2.1 z.1.1 z.1.2 x)) z.2.2) ≤
      Probability.eventProb (fun z : O × (AssSeed (R * D) t × Unit) =>
        (exhaustiveCubeTest (G := G) d (R * D)).rejectionEvent
          (fun x => f (assRandomizedPathPoint
            hk t z.2.1 z.1.1 z.1.2 x)) z.2.2)
  apply Probability.eventProb_mono
  intro z hz
  exact assRepeatedFixedCodeTest_rejectionEvent_imp_exhaustive S _ hz

/-- The finite Fubini reindex for the recursive ASS test with the repeated
direct terminal code test.  It first exposes the recursive path seed and then
averages the common ambient-coordinate and Boolean-value randomization. -/
theorem assRecursiveRepeatedFixedCodeTest_rejectionProbability_eq_avg_path
    {R D t d : ℕ} (hk : 0 < R * D)
    {G : Type*} [AddCommGroup G]
    (S : Submodule (ZMod 2) (Fin D → ZMod 2)) [Fintype S]
    (f : BooleanCube (R * D + t) → G) :
    (assUnrolledCubeTest (t := t) hk
      (assRepeatedFixedCodeTest (R := R)
        (G := G) (d := d) S)).rejectionProbability f =
      Probability.avg (fun seed : AssSeed (R * D) t =>
        Probability.eventProb (fun r :
            Equiv.Perm (Fin (R * D + t)) ×
              (Fin (R * D + t) → (Bool ≃ Bool)) =>
          (assRepeatedFixedCodeTest (R := R)
              (G := G) (d := d) S).rejectionEvent
            (fun x => f (assRandomizedPathPoint
              hk t seed r.1 r.2 x)) ())) := by
  classical
  let : Fintype (AssSeed (R * D) t) := assSeedFintype (R * D) t
  let : Nonempty (AssSeed (R * D) t) := assSeed_nonempty hk
  let O :=
    Equiv.Perm (Fin (R * D + t)) ×
      (Fin (R * D + t) → (Bool ≃ Bool))
  let e : O × (AssSeed (R * D) t × Unit) ≃ AssSeed (R * D) t × O :=
    { toFun := fun z => (z.2.1, z.1)
      invFun := fun z => (z.2, (z.1, ()))
      left_inv := by
        intro z
        rcases z with ⟨o, seed, u⟩
        cases u
        rfl
      right_inv := by
        intro z
        rfl }
  change
    Probability.eventProb (fun z : O × (AssSeed (R * D) t × Unit) =>
      (assRepeatedFixedCodeTest (R := R)
          (G := G) (d := d) S).rejectionEvent
        (fun x => f (assRandomizedPathPoint
          hk t z.2.1 z.1.1 z.1.2 x)) z.2.2) =
      Probability.avg (fun seed : AssSeed (R * D) t =>
        Probability.eventProb (fun r : O =>
          (assRepeatedFixedCodeTest (R := R)
              (G := G) (d := d) S).rejectionEvent
            (fun x => f (assRandomizedPathPoint
              hk t seed r.1 r.2 x)) ()))
  let E : O × (AssSeed (R * D) t × Unit) → Prop := fun z =>
    (assRepeatedFixedCodeTest (R := R)
        (G := G) (d := d) S).rejectionEvent
      (fun x => f (assRandomizedPathPoint
        hk t z.2.1 z.1.1 z.1.2 x)) z.2.2
  let F : AssSeed (R * D) t × O → Prop := fun z =>
    (assRepeatedFixedCodeTest (R := R)
        (G := G) (d := d) S).rejectionEvent
      (fun x => f (assRandomizedPathPoint
        hk t z.1 z.2.1 z.2.2 x)) ()
  calc
    Probability.eventProb E = Probability.eventProb F :=
      Probability.eventProb_equiv e E F (fun z => by
        rcases z with ⟨o, seed, u⟩
        cases u
        rfl)
    _ = Probability.avg (fun seed : AssSeed (R * D) t =>
        Probability.eventProb (fun r : O => F (seed, r))) :=
      Probability.eventProb_prod_eq_avg_right F
    _ = _ := rfl

/-- ASS23 Lemma 3.1 after averaging over the recursive path seed.  A
nonnegative repeated-terminal Bonferroni bracket survives with the paper's
uniform well-spread factor. -/
theorem exists_assRecursiveRepeatedFixedCodeTest_rejection_ge_of_wellSpread :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R n d t : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
        {G : Type*} [AddCommGroup G]
        (S : Submodule (ZMod 2)
          (Fin (128 * n) → ZMod 2)) [Fintype S]
        (η : Module.Dual (ZMod 2) S),
          η ∉ assLowCoordinateCharacters S d →
        (∀ z ∈ S, z ≠ 0 →
          32 * n ≤ PCP.DinurReingold.gvWeight z ∧
            PCP.DinurReingold.gvWeight z ≤ 96 * n) →
        ∀ f : BooleanCube (R * (128 * n) + t) → G,
          0 ≤
            (Fintype.card S : ℝ) * cubeDegreeDistance (d := d) f -
              ((Finset.univ : Finset S).offDiag.card : ℝ) * C *
                cubeDegreeDistance (d := d) f ^ (401 / 400 : ℝ) →
          (1 / (2 : ℝ) ^ (R * (128 * n) - 1)) *
              ((Fintype.card S : ℝ) * cubeDegreeDistance (d := d) f -
                ((Finset.univ : Finset S).offDiag.card : ℝ) * C *
                  cubeDegreeDistance (d := d) f ^ (401 / 400 : ℝ)) ≤
            (assUnrolledCubeTest (t := t) (by positivity)
              (assRepeatedFixedCodeTest (R := R)
                (G := G) (d := d) S)).rejectionProbability f := by
  classical
  obtain ⟨C, hCpos, hfixed⟩ :=
    exists_assRepeatedFixedCodeTest_randomizedPath_rejection_ge_of_wellSpread
  refine ⟨C, hCpos, ?_⟩
  intro R n d t hR hn G instG S instS η hη hdist f hB
  let hk : 0 < R * (128 * n) := by positivity
  let good : AssSeed (R * (128 * n)) t → Prop := fun seed =>
    assPathCompositionWellSpread (R * (128 * n)) t
      (assPathComposition hk t seed)
  let B : ℝ :=
    (Fintype.card S : ℝ) * cubeDegreeDistance (d := d) f -
      ((Finset.univ : Finset S).offDiag.card : ℝ) * C *
        cubeDegreeDistance (d := d) f ^ (401 / 400 : ℝ)
  let rejectProb : AssSeed (R * (128 * n)) t → ℝ := fun seed =>
    Probability.eventProb (fun r :
        Equiv.Perm (Fin (R * (128 * n) + t)) ×
          (Fin (R * (128 * n) + t) → (Bool ≃ Bool)) =>
      (assRepeatedFixedCodeTest (R := R)
          (G := G) (d := d) S).rejectionEvent
        (fun x => f (assRandomizedPathPoint
          hk t seed r.1 r.2 x)) ())
  let : Fintype (AssSeed (R * (128 * n)) t) :=
    assSeedFintype (R * (128 * n)) t
  let : Nonempty (AssSeed (R * (128 * n)) t) := assSeed_nonempty hk
  have hpoint (seed : AssSeed (R * (128 * n)) t) :
      (if good seed then B else 0) ≤ rejectProb seed := by
    by_cases hgood : good seed
    · simp only [hgood, ↓reduceIte]
      exact hfixed hR hn seed hgood S η hη hdist f
    · simp only [hgood, ↓reduceIte]
      exact Probability.eventProb_nonneg _
  have havg :
      Probability.avg (fun seed : AssSeed (R * (128 * n)) t =>
        if good seed then B else 0) ≤ Probability.avg rejectProb :=
    Probability.avg_le_avg hpoint
  have hleft :
      Probability.avg (fun seed : AssSeed (R * (128 * n)) t =>
        if good seed then B else 0) =
        Probability.eventProb good * B := by
    calc
      _ = Probability.avg (fun seed : AssSeed (R * (128 * n)) t =>
          B * (if good seed then (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro seed
        by_cases hgood : good seed <;> simp [hgood]
      _ = B * Probability.avg (fun seed : AssSeed (R * (128 * n)) t =>
          if good seed then (1 : ℝ) else 0) := Probability.avg_mul_left B _
      _ = Probability.eventProb good * B := by
        unfold Probability.eventProb
        ring
  have hgoodProb :
      1 / (2 : ℝ) ^ (R * (128 * n) - 1) ≤ Probability.eventProb good := by
    exact assPathCompositionWellSpread_eventProb_ge hk t
  have hB' : 0 ≤ B := by
    simpa [B] using hB
  have hscale :
      (1 / (2 : ℝ) ^ (R * (128 * n) - 1)) * B ≤
        Probability.eventProb good * B :=
    mul_le_mul_of_nonneg_right hgoodProb hB'
  have hrec :=
    assRecursiveRepeatedFixedCodeTest_rejectionProbability_eq_avg_path
      (R := R) (D := 128 * n) (d := d) hk S f
  change (1 / (2 : ℝ) ^ (R * (128 * n) - 1)) * B ≤ _
  rw [hrec]
  calc
    _ ≤ Probability.eventProb good * B := hscale
    _ = Probability.avg (fun seed : AssSeed (R * (128 * n)) t =>
        if good seed then B else 0) := hleft.symm
    _ ≤ Probability.avg rejectProb := havg
    _ = _ := rfl

/-- The deterministic `401/400` step in ASS23 Lemma 3.1.  Once the
ordered-pair correction is at most one half per query, the signed Bonferroni
bracket retains at least one half of the ambient disagreement density. -/
theorem assBonferroniBracket_ge_half_of_small
    {S : Type*} [Fintype S] [Nonempty S]
    (C δ : ℝ) (hC_pos : 0 < C) (hδ_pos : 0 < δ)
    (hsmall :
      C * (Fintype.card S : ℝ) * δ ^ (1 / 400 : ℝ) ≤ 1 / 2) :
    (1 / 2 : ℝ) * δ ≤
      (Fintype.card S : ℝ) * δ -
        ((Finset.univ : Finset S).offDiag.card : ℝ) * C *
          δ ^ (401 / 400 : ℝ) := by
  let q : ℝ := Fintype.card S
  let c : ℝ := ((Finset.univ : Finset S).offDiag.card : ℝ)
  have hq_nat : 0 < Fintype.card S := Fintype.card_pos
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast hq_nat
  have hq_one : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_iff.mpr hq_nat)
  have hq_nonneg : 0 ≤ q := hq_pos.le
  have hC_nonneg : 0 ≤ C := hC_pos.le
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hr_nonneg : 0 ≤ δ ^ (1 / 400 : ℝ) :=
    Real.rpow_nonneg hδ_nonneg _
  have hc_le : c ≤ q * q := by
    dsimp [c, q]
    rw [Finset.offDiag_card]
    exact_mod_cast Nat.sub_le (Fintype.card S * Fintype.card S)
      (Fintype.card S)
  have hfactor :
      δ ^ (401 / 400 : ℝ) = δ * δ ^ (1 / 400 : ℝ) := by
    calc
      δ ^ (401 / 400 : ℝ) = δ ^ ((1 : ℝ) + 1 / 400) := by
        congr 1
        norm_num
      _ = δ ^ (1 : ℝ) * δ ^ (1 / 400 : ℝ) :=
        Real.rpow_add hδ_pos 1 (1 / 400)
      _ = δ * δ ^ (1 / 400 : ℝ) := by rw [Real.rpow_one]
  have hcollision :
      c * C * δ ^ (401 / 400 : ℝ) ≤ q * δ / 2 := by
    rw [hfactor]
    have hfirst :
        c * (C * (δ * δ ^ (1 / 400 : ℝ))) ≤
          (q * q) * (C * (δ * δ ^ (1 / 400 : ℝ))) :=
      mul_le_mul_of_nonneg_right hc_le
        (mul_nonneg hC_nonneg (mul_nonneg hδ_nonneg hr_nonneg))
    have hprod :
        0 ≤ q * δ * (1 / 2 - C * q * δ ^ (1 / 400 : ℝ)) :=
      mul_nonneg (mul_nonneg hq_nonneg hδ_nonneg)
        (sub_nonneg.mpr hsmall)
    nlinarith
  change (1 / 2 : ℝ) * δ ≤
    q * δ - c * C * δ ^ (401 / 400 : ℝ)
  nlinarith

/-- ASS23 Lemma 15 for the recursive tester, under the exact
Bonferroni smallness condition.  Coordinate repetition enters through the
terminal dimension in the well-spread factor while leaving the query count
unchanged. -/
theorem exists_assRecursiveRepeatedFixedCodeTest_rejection_ge_half_of_small :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R n d t : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n)
        {G : Type*} [AddCommGroup G]
        (S : Submodule (ZMod 2)
          (Fin (128 * n) → ZMod 2)) [Fintype S]
        (η : Module.Dual (ZMod 2) S),
          η ∉ assLowCoordinateCharacters S d →
        (∀ z ∈ S, z ≠ 0 →
          32 * n ≤ PCP.DinurReingold.gvWeight z ∧
            PCP.DinurReingold.gvWeight z ≤ 96 * n) →
        ∀ f : BooleanCube (R * (128 * n) + t) → G,
          0 < cubeDegreeDistance (d := d) f →
          C * (Fintype.card S : ℝ) *
              cubeDegreeDistance (d := d) f ^ (1 / 400 : ℝ) ≤ 1 / 2 →
          (1 / (2 : ℝ) ^ (R * (128 * n) - 1)) *
              ((1 / 2 : ℝ) * cubeDegreeDistance (d := d) f) ≤
            (assUnrolledCubeTest (t := t) (by positivity)
              (assRepeatedFixedCodeTest (R := R)
                (G := G) (d := d) S)).rejectionProbability f := by
  obtain ⟨C, hCpos, hrec⟩ :=
    exists_assRecursiveRepeatedFixedCodeTest_rejection_ge_of_wellSpread
  refine ⟨C, hCpos, ?_⟩
  intro R n d t hR hn G instG S instS η hη hdist f hδpos hsmall
  let _ : Nonempty S := ⟨0⟩
  let δ : ℝ := cubeDegreeDistance (d := d) f
  let B : ℝ :=
    (Fintype.card S : ℝ) * δ -
      ((Finset.univ : Finset S).offDiag.card : ℝ) * C *
        δ ^ (401 / 400 : ℝ)
  let α : ℝ := 1 / (2 : ℝ) ^ (R * (128 * n) - 1)
  have hhalf : (1 / 2 : ℝ) * δ ≤ B := by
    apply assBonferroniBracket_ge_half_of_small C δ hCpos
    · simpa [δ] using hδpos
    · simpa [δ] using hsmall
  have hB : 0 ≤ B := by
    have hδnonneg : 0 ≤ δ := le_of_lt (by simpa [δ] using hδpos)
    nlinarith
  have hα : 0 ≤ α := by positivity
  have hrecursive := hrec hR hn S η hη hdist f
    (by simpa [B, δ] using hB)
  change α * ((1 / 2 : ℝ) * δ) ≤ _
  calc
    α * ((1 / 2 : ℝ) * δ) ≤ α * B :=
      mul_le_mul_of_nonneg_left hhalf hα
    _ ≤ _ := by simpa [α, B, δ] using hrecursive

/-- The `1/400` gain in the pair estimate exactly removes a terminal
dimension block of size `400`. -/
theorem assLowDistanceThreshold_rpow_one_div_400 (N : ℕ) :
    (assLowDistanceThreshold (400 * N)) ^ (1 / 400 : ℝ) =
      1 / (2 : ℝ) ^ N := by
  rw [assLowDistanceThreshold]
  have hx : 0 ≤ 1 / (2 : ℝ) ^ N := by positivity
  calc
    (1 / (2 : ℝ) ^ (400 * N)) ^ (1 / 400 : ℝ) =
        ((1 / (2 : ℝ) ^ N) ^ (400 : ℕ)) ^ (1 / 400 : ℝ) := by
      apply congrArg (fun z : ℝ => z ^ (1 / 400 : ℝ))
      rw [Nat.mul_comm 400 N, pow_mul]
      exact (one_div_pow ((2 : ℝ) ^ N) 400).symm
    _ = ((1 / (2 : ℝ) ^ N) ^ (400 : ℝ)) ^ (1 / 400 : ℝ) := by
      exact congrArg (fun z : ℝ => z ^ (1 / 400 : ℝ))
        (Real.rpow_natCast (1 / (2 : ℝ) ^ N) 400).symm
    _ = (1 / (2 : ℝ) ^ N) ^ ((400 : ℝ) * (1 / 400 : ℝ)) := by
      rw [Real.rpow_mul hx]
    _ = 1 / (2 : ℝ) ^ N := by norm_num [Real.rpow_one]

/-- Choose the terminal repetition factor so that every distance below the
recursive low threshold satisfies the exact Bonferroni smallness condition.
The factor is independent of `n`, `d`, the code, and the tested function. -/
theorem exists_assTerminalRepeatFactor (C : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ (S : Submodule (ZMod 2) (Fin (128 * n) → ZMod 2)) [Fintype S],
          Module.finrank (ZMod 2) S = 12 * n →
          ∀ δ : ℝ, 0 ≤ δ →
            δ ≤ assLowDistanceThreshold (R * (128 * n)) →
            C * (Fintype.card S : ℝ) * δ ^ (1 / 400 : ℝ) ≤ 1 / 2 := by
  have nat_le_two_pow : ∀ b : ℕ, b ≤ 2 ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
        rw [pow_succ]
        have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        omega
  obtain ⟨a, ha⟩ := exists_nat_ge C
  refine ⟨400 * (a + 1), by omega, ?_⟩
  intro n hn S instS hdim δ hδ hδsmall
  let N : ℕ := (a + 1) * (128 * n)
  have hk : (400 * (a + 1)) * (128 * n) = 400 * N := by
    simp [N, mul_assoc]
  let moduleFn : Module (ZMod 2) (Fin (128 * n) → ZMod 2) := inferInstance
  let groupS := @Submodule.addCommGroup (ZMod 2) (Fin (128 * n) → ZMod 2)
    inferInstance inferInstance moduleFn S
  let : AddCommGroup S := { groupS with toAddCommMonoid := S.addCommMonoid }
  let : AddCommMonoid S := S.addCommMonoid
  let : Module (ZMod 2) S := S.module
  have hcardNat : Fintype.card S = 2 ^ (12 * n) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := S), ZMod.card,
      hdim]
  have hcardReal : (Fintype.card S : ℝ) = (2 : ℝ) ^ (12 * n) := by
    exact_mod_cast hcardNat
  have hroot :
      δ ^ (1 / 400 : ℝ) ≤ 1 / (2 : ℝ) ^ N := by
    calc
      δ ^ (1 / 400 : ℝ) ≤
          (assLowDistanceThreshold ((400 * (a + 1)) * (128 * n))) ^
            (1 / 400 : ℝ) :=
        Real.rpow_le_rpow hδ hδsmall (by positivity)
      _ = 1 / (2 : ℝ) ^ N := by
        rw [hk, assLowDistanceThreshold_rpow_one_div_400]
  have hCPow : C ≤ (2 : ℝ) ^ a := by
    calc
      C ≤ (a : ℝ) := ha
      _ ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast nat_le_two_pow a
      _ = (2 : ℝ) ^ a := by norm_num
  have hexp : a + 12 * n + 1 ≤ N := by
    dsimp [N]
    nlinarith [hn]
  have hpowNat : 2 ^ (a + 12 * n + 1) ≤ 2 ^ N :=
    Nat.pow_le_pow_right (by decide) hexp
  have hpowReal :
      (2 : ℝ) ^ (a + 12 * n + 1) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast hpowNat
  have hmajor :
      C * (Fintype.card S : ℝ) * δ ^ (1 / 400 : ℝ) ≤
        (2 : ℝ) ^ a * (2 : ℝ) ^ (12 * n) *
          (1 / (2 : ℝ) ^ N) := by
    rw [hcardReal]
    gcongr
  calc
    C * (Fintype.card S : ℝ) * δ ^ (1 / 400 : ℝ) ≤
        (2 : ℝ) ^ a * (2 : ℝ) ^ (12 * n) *
          (1 / (2 : ℝ) ^ N) := hmajor
    _ ≤ 1 / 2 := by
      rw [← pow_add, one_div]
      apply (mul_inv_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).2
      rw [show a + 12 * n + 1 = (a + 12 * n) + 1 by omega,
        pow_add] at hpowReal
      norm_num at hpowReal ⊢
      nlinarith

/-- Choose the terminal repetition factor and ASS radius parameter together
so every distance in the paper's middle region satisfies the exact
Bonferroni smallness condition.  The same choice also supplies all arithmetic
hypotheses used by the high-to-low stopping estimate. -/
theorem exists_assTerminalHighThresholdParameters (C : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ {n d : ℕ}, 1 ≤ n → d ≤ n →
        ∃ L : ℕ,
          2 * L ≤ R * (128 * n) + 1 ∧
          d + 2 ≤ L ∧
          4 * L ≤ R * (128 * n) ∧
          d + 3 ≤ R * (128 * n) ∧
          ∀ (S : Submodule (ZMod 2)
              (Fin (128 * n) → ZMod 2)) [Fintype S],
            Module.finrank (ZMod 2) S = 12 * n →
            ∀ δ : ℝ, 0 ≤ δ →
              δ ≤ assHighDistanceThreshold (R * (128 * n)) L →
              C * (Fintype.card S : ℝ) * δ ^ (1 / 400 : ℝ) ≤
                1 / 2 := by
  have nat_le_two_pow : ∀ b : ℕ, b ≤ 2 ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
        rw [pow_succ]
        have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        omega
  obtain ⟨a, ha⟩ := exists_nat_ge C
  let R : ℕ := 400 * (a + 14)
  refine ⟨R, by dsimp [R]; omega, ?_⟩
  intro n d hn hd
  let N : ℕ := a + 12 * n + 1
  let L : ℕ := 400 * N + 1
  have han : a ≤ a * n := by
    simpa using Nat.mul_le_mul_left a hn
  have hNle : N ≤ (a + 13) * n := by
    dsimp [N]
    calc
      a + 12 * n + 1 ≤ a * n + 12 * n + n := by omega
      _ = (a + 13) * n := by ring
  have hgap : 1 ≤ 400 * n := by omega
  have hLle : L ≤ R * n := by
    dsimp [L, R]
    calc
      400 * N + 1 ≤ 400 * ((a + 13) * n) + 1 := by omega
      _ ≤ 400 * ((a + 13) * n) + 400 * n := by omega
      _ = 400 * (a + 14) * n := by ring
  have hfour : 4 * L ≤ R * (128 * n) := by
    calc
      4 * L ≤ 4 * (R * n) := Nat.mul_le_mul_left 4 hLle
      _ ≤ 128 * (R * n) :=
        Nat.mul_le_mul_right (R * n) (by omega)
      _ = R * (128 * n) := by ring
  have hL : 1 ≤ L := by
    dsimp [L]
    omega
  have hNn : n ≤ N := by
    dsimp [N]
    omega
  have hNpos : 1 ≤ N := hn.trans hNn
  have hdt : d + 2 ≤ L := by
    calc
      d + 2 ≤ n + 2 := Nat.add_le_add_right hd 2
      _ ≤ N + 2 := Nat.add_le_add_right hNn 2
      _ ≤ 3 * N := by omega
      _ ≤ 400 * N := Nat.mul_le_mul_right N (by norm_num)
      _ ≤ 400 * N + 1 := Nat.le_add_right _ _
      _ = L := by simp [L]
  have hN : 2 * L ≤ R * (128 * n) + 1 := by
    calc
      2 * L ≤ 4 * L := Nat.mul_le_mul_right L (by norm_num)
      _ ≤ R * (128 * n) := hfour
      _ ≤ R * (128 * n) + 1 := Nat.le_add_right _ _
  have hd3 : d + 3 ≤ L + 1 := by omega
  have hLfour : L + 1 ≤ 4 * L := by omega
  have hkd : d + 3 ≤ R * (128 * n) :=
    hd3.trans (hLfour.trans hfour)
  refine ⟨L, hN, hdt, hfour, hkd, ?_⟩
  intro S instS hdim δ hδ hδhigh
  have hδlow : δ ≤ assLowDistanceThreshold (L - 1) :=
    hδhigh.trans
      (assHighDistanceThreshold_le_lowDistanceThreshold_pred hL hfour)
  have hroot :
      δ ^ (1 / 400 : ℝ) ≤ 1 / (2 : ℝ) ^ N := by
    calc
      δ ^ (1 / 400 : ℝ) ≤
          (assLowDistanceThreshold (L - 1)) ^ (1 / 400 : ℝ) :=
        Real.rpow_le_rpow hδ hδlow (by positivity)
      _ = 1 / (2 : ℝ) ^ N := by
        rw [show L - 1 = 400 * N by simp [L],
          assLowDistanceThreshold_rpow_one_div_400]
  let moduleFn : Module (ZMod 2) (Fin (128 * n) → ZMod 2) := inferInstance
  let groupS := @Submodule.addCommGroup (ZMod 2) (Fin (128 * n) → ZMod 2)
    inferInstance inferInstance moduleFn S
  let : AddCommGroup S := { groupS with toAddCommMonoid := S.addCommMonoid }
  let : AddCommMonoid S := S.addCommMonoid
  let : Module (ZMod 2) S := S.module
  have hcardNat : Fintype.card S = 2 ^ (12 * n) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := S), ZMod.card,
      hdim]
  have hcardReal : (Fintype.card S : ℝ) = (2 : ℝ) ^ (12 * n) := by
    exact_mod_cast hcardNat
  have hCPow : C ≤ (2 : ℝ) ^ a := by
    calc
      C ≤ (a : ℝ) := ha
      _ ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast nat_le_two_pow a
      _ = (2 : ℝ) ^ a := by norm_num
  calc
    C * (Fintype.card S : ℝ) * δ ^ (1 / 400 : ℝ) ≤
        (2 : ℝ) ^ a * (2 : ℝ) ^ (12 * n) *
          (1 / (2 : ℝ) ^ N) := by
      rw [hcardReal]
      gcongr
    _ = 1 / 2 := by
      dsimp [N]
      rw [← pow_add,
        show a + 12 * n + 1 = (a + 12 * n) + 1 by omega, pow_succ]
      field_simp

/-- The Boolean terminal query cost is bounded by the exponential bound
required once the terminal dimension is at most `C * (d + 1)`. -/
theorem ass_boolean_queryCount_le_of_terminalDimension_le
    {k C d : ℕ} (hk : k ≤ C * (d + 1)) :
    2 ^ k ≤ 2 ^ (C * (d + 1)) := by
  exact Nat.pow_le_pow_right (by decide) hk

theorem assUnrolledCubeTest_perfectCompleteness
    {k t q d : ℕ} {G : Type*} [AddCommGroup G]
    (hk : 0 < k) (T : FiniteQueryTest (BooleanCube k) G q)
    (hT : T.PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f)) :
    (assUnrolledCubeTest (t := t) hk T).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
        (fun b k => b k) d f) := by
  have hpath : ∀ {u : ℕ} (s : AssSeed k u)
      (f : BooleanCube (k + u) → G),
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d f →
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d
        (fun x => f (assPathRestriction hk u s x)) := by
    intro u
    induction u with
    | zero =>
        intro s f hf
        cases s
        simpa only [assPathRestriction, Nat.add_zero] using hf
    | succ u ihu =>
        intro s f hf
        rcases s with ⟨choice, tail⟩
        have hku : 0 < k + u := Nat.add_pos_left hk u
        have hstep :
            GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d
              (fun y => f (assRestriction hku choice.i choice.j
                choice.different choice.permutation y)) :=
          isPolynomialOfDegreeAtMost_coordinateSubstitution hf
        have htail := ihu tail
          (fun y => f (assRestriction hku choice.i choice.j
            choice.different choice.permutation y)) hstep
        simpa [assPathRestriction] using htail
  intro f hf r
  rcases r with ⟨⟨μ, τ⟩, s, rT⟩
  let fOuter : BooleanCube (k + t) → G := fun z =>
    f (booleanCubeCoordinateSubstitution μ.symm τ z)
  have hfOuter :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d fOuter :=
    isPolynomialOfDegreeAtMost_coordinateSubstitution hf
  change T.acceptanceEvent
    (fun b => f (assRandomizedPathPoint hk t s μ τ b)) rT
  apply hT
  have hfinal := hpath s fOuter hfOuter
  convert hfinal using 1
  funext b
  rfl

universe u

/-- The ASS recursive construction with the paper's exhaustive terminal test
and no residual coding or smallness hypotheses.  Below the recursive
high-distance threshold, the repeated fixed-code test transfers its
degree-dependent rejection factor to this exhaustive tester.  The returned
radius parameter also satisfies every arithmetic hypothesis used by the
high/middle stopping theorem. -/
theorem exists_assRecursiveRepeatedSmallDistanceTester :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ {n d : ℕ} (_hn : 1 ≤ n) (_hd : d ≤ n)
        {G : Type u} [AddCommGroup G]
        (hk : 0 < R * (128 * n)),
        ∃ L : ℕ,
          2 * L ≤ R * (128 * n) + 1 ∧
          d + 2 ≤ L ∧
          4 * L ≤ R * (128 * n) ∧
          d + 3 ≤ R * (128 * n) ∧
          ∀ t : ℕ,
            (assRecursiveCubeTest (t := t)
                hk
                (exhaustiveCubeTest (G := G) d
                  (R * (128 * n)))).PerfectCompleteness
              (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
                (fun b k => b k) d f) ∧
            ∀ f : BooleanCube (R * (128 * n) + t) → G,
              cubeDegreeDistance (d := d) f ≤
                  assHighDistanceThreshold (R * (128 * n)) L →
              (1 / (2 : ℝ) ^ (R * (128 * n) - 1)) *
                  ((1 / 2 : ℝ) * cubeDegreeDistance (d := d) f) ≤
                (assRecursiveCubeTest (t := t)
                  hk
                  (exhaustiveCubeTest (G := G) d
                    (R * (128 * n)))).rejectionProbability f := by
  obtain ⟨C, _hCpos, hsmallRec⟩ :=
    exists_assRecursiveRepeatedFixedCodeTest_rejection_ge_half_of_small
  obtain ⟨R, hR, hparameters⟩ :=
    exists_assTerminalHighThresholdParameters C
  refine ⟨R, hR, ?_⟩
  intro n d hn hd G instG hk
  obtain ⟨L, hN, hdt, hfour, hkd, hselect⟩ := hparameters hn hd
  refine ⟨L, hN, hdt, hfour, hkd, ?_⟩
  intro t
  obtain ⟨S, hdim, hdist, η, hη⟩ :=
    exists_assBalancedCodeWithHittingCharacter hn hd
  let T := assRecursiveCubeTest (t := t) hk
    (exhaustiveCubeTest (G := G) d (R * (128 * n)))
  refine ⟨?_, ?_⟩
  · exact assRecursiveCubeTest_perfectCompleteness
      hk (exhaustiveCubeTest (G := G) d (R * (128 * n)))
      exhaustiveCubeTest_perfectCompleteness
  · intro f hδhigh
    have hδnonneg : 0 ≤ cubeDegreeDistance (d := d) f := by
      unfold cubeDegreeDistance
      positivity
    by_cases hδzero : cubeDegreeDistance (d := d) f = 0
    · let : Fintype T.Seed := T.seedFintype
      have hrejection : 0 ≤ T.rejectionProbability f := by
        unfold FiniteQueryTest.rejectionProbability
        exact Probability.eventProb_nonneg _
      simpa [hδzero] using hrejection
    · have hδpos : 0 < cubeDegreeDistance (d := d) f :=
        lt_of_le_of_ne hδnonneg (Ne.symm hδzero)
      have hsmall := hselect S hdim
        (cubeDegreeDistance (d := d) f) hδnonneg hδhigh
      have hfixed := hsmallRec (R := R) (n := n) (d := d) (t := t)
        hR hn S η hη hdist f hδpos hsmall
      calc
        (1 / (2 : ℝ) ^ (R * (128 * n) - 1)) *
              ((1 / 2 : ℝ) * cubeDegreeDistance (d := d) f) ≤
            (assUnrolledCubeTest (t := t) hk
              (assRepeatedFixedCodeTest (R := R)
                (G := G) (d := d) S)).rejectionProbability f := hfixed
        _ ≤ T.rejectionProbability f := by
          calc
            (assUnrolledCubeTest (t := t) hk
                (assRepeatedFixedCodeTest (R := R)
                  (G := G) (d := d) S)).rejectionProbability f ≤
                (assUnrolledCubeTest (t := t) hk
                  (exhaustiveCubeTest (G := G) d
                    (R * (128 * n)))).rejectionProbability f :=
              assRecursiveRepeatedFixedCodeTest_rejectionProbability_le_exhaustive
                (R := R) (D := 128 * n) (t := t) (d := d) hk S f
            _ = T.rejectionProbability f := by
              simpa [T] using
                assUnrolledExhaustiveCubeTest_rejectionProbability_eq_recursive
                  (k := R * (128 * n)) (t := t) (d := d) hk f

lemma inv_two_pow_mul (a b : ℕ) :
    (1 / (2 : ℝ) ^ a) * (1 / (2 : ℝ) ^ b) =
      1 / (2 : ℝ) ^ (a + b) := by
  rw [pow_add]
  field_simp

/-- The small-distance coefficient returned by ASS23 Lemma 3.1 is exactly
`2^(-k)` once the terminal dimension is positive. -/
lemma assSmallDistanceCoefficient_eq_inv_two_pow {k : ℕ} (hk : 0 < k) :
    (1 / (2 : ℝ) ^ (k - 1)) * (1 / 2 : ℝ) =
      1 / (2 : ℝ) ^ k := by
  calc
    (1 / (2 : ℝ) ^ (k - 1)) * (1 / 2 : ℝ) =
        (1 / (2 : ℝ) ^ (k - 1)) * (1 / (2 : ℝ) ^ 1) := by norm_num
    _ = 1 / (2 : ℝ) ^ ((k - 1) + 1) := inv_two_pow_mul _ _
    _ = 1 / (2 : ℝ) ^ k := by
      congr 2
      omega

/-- The three independent `2^(-k)` losses in the raw ASS bound are the
small-distance coefficient, the low threshold, and path survival. -/
lemma inv_two_pow_cube (k : ℕ) :
    (1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) *
        (1 / (2 : ℝ) ^ k) =
      1 / (2 : ℝ) ^ (3 * k) := by
  rw [inv_two_pow_mul, inv_two_pow_mul]
  congr 2
  omega

lemma inv_two_pow_le_one (k : ℕ) : 1 / (2 : ℝ) ^ k ≤ 1 := by
  rw [one_div, inv_le_one₀ (by positivity)]
  simpa using pow_le_pow_left₀ (a := (1 : ℝ)) (b := 2)
    (by norm_num) (by norm_num) k

/-- ASS23 Theorem 3.3 after combining the low, middle, and high initial
distance regimes.  Before amplification, the recursive exhaustive
tester rejects with coefficient `2^(-3k)`, uniformly in the ambient path
length. -/
theorem exists_assRecursiveExhaustiveCubeTest_rawSoundness :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ {n d t : ℕ}, 1 ≤ n → 1 ≤ d → d ≤ n →
        ∀ {G : Type u} [AddCommGroup G]
          (hk : 0 < R * (128 * n)),
          (assRecursiveCubeTest (t := t) hk
              (exhaustiveCubeTest (G := G) d
                (R * (128 * n)))).PerfectCompleteness
            (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
              (fun b k => b k) d f) ∧
          ∀ f : BooleanCube (R * (128 * n) + t) → G,
            (1 / (2 : ℝ) ^ (3 * (R * (128 * n)))) *
                cubeDegreeDistance (d := d) f ≤
              (assRecursiveCubeTest (t := t) hk
                (exhaustiveCubeTest (G := G) d
                  (R * (128 * n)))).rejectionProbability f := by
  obtain ⟨R, hR, hbase⟩ := exists_assRecursiveRepeatedSmallDistanceTester
  refine ⟨R, hR, ?_⟩
  intro n d t hn hdpos hdle G instG hk
  obtain ⟨L, hN, hdt, hLk, hkd, hfamily⟩ :=
    hbase (G := G) (n := n) (d := d) hn hdle hk
  obtain ⟨hcomplete, hsmall⟩ := hfamily t
  refine ⟨hcomplete, ?_⟩
  intro f
  let k := R * (128 * n)
  let a : ℝ := 1 / (2 : ℝ) ^ k
  have ha0 : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ 1 := inv_two_pow_le_one k
  have hδ0 : 0 ≤ cubeDegreeDistance (d := d) f := by
    unfold cubeDegreeDistance
    positivity
  have hδ1 : cubeDegreeDistance (d := d) f ≤ 1 :=
    cubeDegreeDistance_le_one f
  have hcoef :
      (1 / (2 : ℝ) ^ (k - 1)) * (1 / 2 : ℝ) = a :=
    assSmallDistanceCoefficient_eq_inv_two_pow hk
  have hcube : a * a * a = 1 / (2 : ℝ) ^ (3 * k) :=
    inv_two_pow_cube k
  by_cases hhigh : assHighDistanceThreshold k L <
      cubeDegreeDistance (d := d) f
  · let beta : ℝ := a * a
    have hbeta0 : 0 ≤ beta := mul_nonneg ha0 ha0
    have hbeta1 : beta ≤ 1 := by
      calc
        beta = a * a := rfl
        _ ≤ 1 * a := mul_le_mul_of_nonneg_right ha1 ha0
        _ = a := one_mul a
        _ ≤ 1 := ha1
    have hmiddle : ∀ {t' : ℕ} (g : BooleanCube (k + t') → G),
        assLowDistanceThreshold k < cubeDegreeDistance (d := d) g →
        cubeDegreeDistance (d := d) g ≤ assHighDistanceThreshold k L →
        beta ≤ (assRecursiveCubeTest (t := t') hk
          (exhaustiveCubeTest (G := G) d k)).rejectionProbability g := by
      intro t' g hlow hghigh
      have hg := (hfamily t').2 g hghigh
      calc
        beta = a * assLowDistanceThreshold k := by
          simp [beta, a, assLowDistanceThreshold]
        _ ≤ a * cubeDegreeDistance (d := d) g :=
          mul_le_mul_of_nonneg_left (le_of_lt hlow) ha0
        _ = (1 / (2 : ℝ) ^ (k - 1)) *
              ((1 / 2 : ℝ) * cubeDegreeDistance (d := d) g) := by
          rw [← hcoef]
          ring
        _ ≤ (assRecursiveCubeTest (t := t') hk
              (exhaustiveCubeTest (G := G) d k)).rejectionProbability g := hg
    have hstop :=
      assRecursiveExhaustiveCubeTest_rejectionProbability_ge_of_high
        hk hdpos hN hdt hLk hkd hbeta0 hbeta1 hmiddle t f hhigh
    have hsurvival := assPathSurvivalFactor_ge_inv_two_pow (t := t) hk
    have hraw : a * a * a ≤
        beta * assPathSurvivalFactor k t := by
      calc
        a * a * a = beta * a := by simp [beta, mul_assoc]
        _ ≤ beta * assPathSurvivalFactor k t :=
          mul_le_mul_of_nonneg_left hsurvival hbeta0
    calc
      (1 / (2 : ℝ) ^ (3 * (R * (128 * n)))) *
          cubeDegreeDistance (d := d) f =
          (a * a * a) * cubeDegreeDistance (d := d) f := by
        rw [hcube]
      _ ≤ a * a * a := mul_le_of_le_one_right (by positivity) hδ1
      _ ≤ beta * assPathSurvivalFactor k t := hraw
      _ ≤ (assRecursiveCubeTest (t := t) hk
            (exhaustiveCubeTest (G := G) d k)).rejectionProbability f := hstop
  · have hsmallf := hsmall f (le_of_not_gt hhigh)
    have hcub_le_a : a * a * a ≤ a := by
      calc
        a * a * a ≤ 1 * a * a := by gcongr
        _ = a * a := by ring
        _ ≤ 1 * a := by gcongr
        _ = a := by ring
    calc
      (1 / (2 : ℝ) ^ (3 * (R * (128 * n)))) *
          cubeDegreeDistance (d := d) f =
          (a * a * a) * cubeDegreeDistance (d := d) f := by
        rw [hcube]
      _ ≤ a * cubeDegreeDistance (d := d) f :=
        mul_le_mul_of_nonneg_right hcub_le_a hδ0
      _ = (1 / (2 : ℝ) ^ (k - 1)) *
            ((1 / 2 : ℝ) * cubeDegreeDistance (d := d) f) := by
        rw [← hcoef]
        ring
      _ ≤ (assRecursiveCubeTest (t := t) hk
            (exhaustiveCubeTest (G := G) d k)).rejectionProbability f := hsmallf

/-- ASS23 Theorem 3.3 after independent amplification.  Repeating the raw
tester `2^(3*k)` times raises its rejection probability to at least half the
distance while using `2^(3*k) * 2^k` queries. -/
theorem exists_assAmplifiedCubeTest :
    ∃ R : ℕ, 1 ≤ R ∧
      ∀ {n d t : ℕ}, 1 ≤ n → 1 ≤ d → d ≤ n →
        ∀ {G : Type u} [AddCommGroup G]
          (_hk : 0 < R * (128 * n)),
          ∃ T : FiniteQueryTest.{0, u, 0}
              (BooleanCube (R * (128 * n) + t)) G
              (2 ^ (3 * (R * (128 * n))) * 2 ^ (R * (128 * n))),
            T.PerfectCompleteness
              (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
                (fun b k => b k) d f) ∧
            ∀ f : BooleanCube (R * (128 * n) + t) → G,
              cubeDegreeDistance (d := d) f / 2 ≤
                T.rejectionProbability f := by
  obtain ⟨R, hR, hraw⟩ :=
    exists_assRecursiveExhaustiveCubeTest_rawSoundness
  refine ⟨R, hR, ?_⟩
  intro n d t hn hdpos hdle G instG hk
  let Tbase :=
    assRecursiveCubeTest (t := t) hk
      (exhaustiveCubeTest (G := G) d (R * (128 * n)))
  let T := FiniteQueryTest.independentOrRepeat Tbase
    (2 ^ (3 * (R * (128 * n))))
  refine ⟨T, ?_, ?_⟩
  · exact FiniteQueryTest.independentOrRepeat_perfectCompleteness Tbase
      (hraw hn hdpos hdle hk).1
  · intro f
    have hδ0 : 0 ≤ cubeDegreeDistance (d := d) f := by
      unfold cubeDegreeDistance
      positivity
    have hδ1 : cubeDegreeDistance (d := d) f ≤ 1 :=
      cubeDegreeDistance_le_one f
    have hbase :
        cubeDegreeDistance (d := d) f /
            ((2 ^ (3 * (R * (128 * n))) : ℕ) : ℝ) ≤
          Tbase.rejectionProbability f := by
      have hbase' := (hraw hn hdpos hdle hk).2 f
      change cubeDegreeDistance (d := d) f /
          ((2 ^ (3 * (R * (128 * n))) : ℕ) : ℝ) ≤
        (assRecursiveCubeTest (t := t) hk
          (exhaustiveCubeTest (G := G) d
            (R * (128 * n)))).rejectionProbability f
      norm_num only [Nat.cast_pow, Nat.cast_ofNat]
      calc
        cubeDegreeDistance (d := d) f /
            (2 : ℝ) ^ (3 * (R * (128 * n))) =
            (1 / (2 : ℝ) ^ (3 * (R * (128 * n)))) *
              cubeDegreeDistance (d := d) f := by ring
        _ ≤ _ := hbase'
    exact FiniteQueryTest.independentOrRepeat_rejectionProbability_ge_half
      Tbase (Nat.two_pow_pos _) f hδ0 hδ1 hbase

/-- Lift a cube tester to the slice tester from Algorithm 1 by sampling a
perfect matching and then applying the cube tester to the matching completion
of every queried cube point. -/
noncomputable def matchingLift {n q : ℕ} {G : Type*}
    (T : FiniteQueryTest (BooleanCube n) G q) :
    FiniteQueryTest (Slice (2 * n) n) G q := by
  letI : Fintype T.Seed := T.seedFintype
  exact
    { Seed := PerfectMatching n × T.Seed
      seedFintype := inferInstance
      seedNonempty := by
        exact ⟨(Classical.choice (perfectMatching_nonempty n),
          Classical.choice T.seedNonempty)⟩
      query := fun r i => matchingCompletion r.1 (T.query r.2 i)
      accepts := fun r answers => T.accepts r.2 answers }

@[simp]
theorem matchingLift_acceptanceEvent {n q : ℕ} {G : Type*}
    (T : FiniteQueryTest (BooleanCube n) G q)
    (f : Slice (2 * n) n → G)
    (r : (matchingLift T).Seed) :
    (matchingLift T).acceptanceEvent f r =
      T.acceptanceEvent (fun b => f (matchingCompletion r.1 b)) r.2 := by
  rfl

@[simp]
theorem matchingLift_rejectionEvent {n q : ℕ} {G : Type*}
    (T : FiniteQueryTest (BooleanCube n) G q)
    (f : Slice (2 * n) n → G)
    (r : (matchingLift T).Seed) :
    (matchingLift T).rejectionEvent f r =
      T.rejectionEvent (fun b => f (matchingCompletion r.1 b)) r.2 := by
  rfl

theorem matchingLift_perfectCompleteness {n q d : ℕ} {G : Type*}
    [AddCommGroup G]
    (T : FiniteQueryTest (BooleanCube n) G q)
    (hT : T.PerfectCompleteness
      (fun g => GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d g)) :
    (matchingLift T).PerfectCompleteness
      (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate d f) := by
  intro f hf r
  rcases hf with ⟨p, hp, hrepr⟩
  have hrepr' : ∀ S : Slice (2 * n) n,
      GroupPolynomial.eval p
        (fun (T : Slice (2 * n) n) v =>
          if v ∈ T.1 then true else false) S = f S := by
    intro S
    exact hrepr S
  have hcube :
      GroupPolynomial.IsPolynomialOfDegreeAtMost (fun b k => b k) d
        (fun b => f (matchingCompletion r.1 b)) :=
    isPolynomialOfDegreeAtMost_matchingRestriction r.1 f p hp hrepr'
  simpa only [matchingLift_acceptanceEvent] using hT _ hcube r.2

/-- Rejection probability of the grid test after fixing the matching sampled
by Algorithm 1. -/
noncomputable def matchingFiberRejectionProbability {n q : ℕ} {G : Type*}
    (T : FiniteQueryTest (BooleanCube n) G q)
    (f : Slice (2 * n) n → G) (M : PerfectMatching n) : ℝ := by
  letI : Fintype T.Seed := T.seedFintype
  exact Probability.eventProb (fun r : T.Seed =>
    T.rejectionEvent (fun b => f (matchingCompletion M b)) r)

/- The product-average identity is the finite Fubini step in Algorithm 1. -/
theorem matchingLift_rejectionProbability_eq_avg_fiber {n q : ℕ} {G : Type*}
    (T : FiniteQueryTest (BooleanCube n) G q)
    (f : Slice (2 * n) n → G) :
    (matchingLift T).rejectionProbability f =
      Probability.avg (fun M : PerfectMatching n =>
        matchingFiberRejectionProbability T f M) := by
  let : Fintype T.Seed := T.seedFintype
  let : Nonempty T.Seed := T.seedNonempty
  let : Nonempty (PerfectMatching n) := perfectMatching_nonempty n
  change
    Probability.avg (fun r : PerfectMatching n × T.Seed =>
      if T.rejectionEvent (fun b => f (matchingCompletion r.1 b)) r.2 then
        (1 : ℝ) else 0) =
      Probability.avg (fun M : PerfectMatching n =>
        Probability.avg (fun r : T.Seed =>
          if T.rejectionEvent (fun b => f (matchingCompletion M b)) r then
            (1 : ℝ) else 0))
  exact Probability.avg_prod_eq_avg_avg (fun M r =>
    if T.rejectionEvent (fun b => f (matchingCompletion M b)) r then
      (1 : ℝ) else 0)

/-- Algorithm 1 soundness averaging step: a pointwise lower bound on the
grid-test rejection probability for every matching lifts to the overall
matching-lift rejection probability. -/
theorem matchingLift_rejectionProbability_ge_avg_cubeDistance
    {n q d : ℕ} {G : Type*} [AddCommGroup G]
    (T : FiniteQueryTest (BooleanCube n) G q)
    (f : Slice (2 * n) n → G) (c : ℝ)
    (hgrid : ∀ M : PerfectMatching n,
      c * cubeDegreeDistance (d := d)
          (fun b => f (matchingCompletion M b)) ≤
        matchingFiberRejectionProbability T f M) :
    c * Probability.avg (fun M : PerfectMatching n =>
      cubeDegreeDistance (d := d)
        (fun b => f (matchingCompletion M b))) ≤
      (matchingLift T).rejectionProbability f := by
  calc
    c * Probability.avg (fun M : PerfectMatching n =>
        cubeDegreeDistance (d := d)
          (fun b => f (matchingCompletion M b))) =
        Probability.avg (fun M : PerfectMatching n =>
          c * cubeDegreeDistance (d := d)
            (fun b => f (matchingCompletion M b))) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun M : PerfectMatching n =>
        matchingFiberRejectionProbability T f M) :=
      Probability.avg_le_avg hgrid
    _ = (matchingLift T).rejectionProbability f :=
      matchingLift_rejectionProbability_eq_avg_fiber T f |>.symm

/-- Theorem 2.1 of TR26-152, with the asymptotic query bound written as an
explicit absolute exponential bound. -/
theorem exists_gridTester :
    ∃ C : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (G : Type u) [AddCommGroup G] (d m : ℕ), 1 ≤ m →
        ∃ q : ℕ, ∃ T : FiniteQueryTest.{0, u, 0} (BooleanCube m) G q,
          q ≤ 2 ^ (C * (d + 1)) ∧
          T.PerfectCompleteness
            (fun g => GroupPolynomial.IsPolynomialOfDegreeAtMost
              (fun b k => b k) d g) ∧
          ∀ f, c * cubeDegreeDistance (d := d) f ≤
            T.rejectionProbability f := by
  obtain ⟨R, hR, hamp⟩ := exists_assAmplifiedCubeTest
  refine ⟨512 * R + 1, (1 / 2 : ℝ), by norm_num, ?_⟩
  intro G instG d m hm
  by_cases hd0 : d = 0
  · subst d
    refine ⟨2, constantPairCubeTest, ?_, ?_, ?_⟩
    · calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ((512 * R + 1) * (0 + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
    · exact constantPairCubeTest_perfectCompleteness
    · intro f
      have hδ0 : 0 ≤ cubeDegreeDistance (d := 0) f := by
        unfold cubeDegreeDistance
        positivity
      calc
        (1 / 2 : ℝ) * cubeDegreeDistance (d := 0) f ≤
            cubeDegreeDistance (d := 0) f := by nlinarith
        _ ≤ (constantPairCubeTest
              (m := m) (G := G)).rejectionProbability f :=
          constantPairCubeTest_rejectionProbability_ge_degreeZeroDistance f
  · have hdpos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let k := R * (128 * d)
    have hk : 0 < k := by
      dsimp [k]
      positivity
    have hexp : 4 * k ≤ (512 * R + 1) * (d + 1) := by
      dsimp [k]
      nlinarith
    by_cases hkm : k ≤ m
    · have hdim :
          R * (128 * d) + (m - R * (128 * d)) = m := by
        change k + (m - k) = m
        exact Nat.add_sub_of_le hkm
      have htest :=
        hamp (G := G) (n := d) (d := d)
          (t := m - R * (128 * d))
          hdpos hdpos (le_refl d) (by simpa [k] using hk)
      rw [hdim] at htest
      obtain ⟨T, hcomplete, hsound⟩ := htest
      refine ⟨2 ^ (3 * (R * (128 * d))) * 2 ^ (R * (128 * d)),
        T, ?_, hcomplete, ?_⟩
      · change 2 ^ (3 * k) * 2 ^ k ≤
          2 ^ ((512 * R + 1) * (d + 1))
        calc
          2 ^ (3 * k) * 2 ^ k = 2 ^ (4 * k) := by
            rw [← pow_add]
            congr 1
            omega
          _ ≤ 2 ^ ((512 * R + 1) * (d + 1)) :=
            Nat.pow_le_pow_right (by decide) hexp
      · intro f
        calc
          (1 / 2 : ℝ) * cubeDegreeDistance (d := d) f =
              cubeDegreeDistance (d := d) f / 2 := by ring
          _ ≤ T.rejectionProbability f := hsound f
    · have hmk : m < k := lt_of_not_ge hkm
      refine ⟨2 ^ m, exhaustiveCubeTest d m, ?_,
        exhaustiveCubeTest_perfectCompleteness, ?_⟩
      · apply Nat.pow_le_pow_right (by decide)
        calc
          m ≤ k := Nat.le_of_lt hmk
          _ ≤ 4 * k := by omega
          _ ≤ (512 * R + 1) * (d + 1) := hexp
      · intro f
        have hδ0 : 0 ≤ cubeDegreeDistance (d := d) f := by
          unfold cubeDegreeDistance
          positivity
        calc
          (1 / 2 : ℝ) * cubeDegreeDistance (d := d) f ≤
              cubeDegreeDistance (d := d) f := by nlinarith
          _ ≤ (exhaustiveCubeTest
                (G := G) d m).rejectionProbability f :=
            exhaustiveCubeTest_rejectionProbability_ge_cubeDegreeDistance f

/-- Algorithm 1 instantiated with the grid tester from Theorem 2.1. -/
theorem exists_matchingLiftTester :
    ∃ C : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (G : Type u) [AddCommGroup G] (d n : ℕ), 1 ≤ n →
        ∃ q : ℕ, ∃ T : FiniteQueryTest.{0, u, 0} (BooleanCube n) G q,
          q ≤ 2 ^ (C * (d + 1)) ∧
          (matchingLift T).PerfectCompleteness
            (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost sliceCoordinate d f) ∧
          ∀ f : Slice (2 * n) n → G,
            c * Probability.avg (fun M : PerfectMatching n =>
              cubeDegreeDistance (d := d)
                (fun b => f (matchingCompletion M b))) ≤
              (matchingLift T).rejectionProbability f := by
  obtain ⟨C, c, hc, hgrid⟩ := exists_gridTester
  refine ⟨C, c, hc, ?_⟩
  intro G inst d n hn
  obtain ⟨q, T, hq, hcomplete, hsound⟩ := hgrid G d n hn
  refine ⟨q, T, hq, matchingLift_perfectCompleteness T hcomplete, ?_⟩
  intro f
  apply matchingLift_rejectionProbability_ge_avg_cubeDistance T f c
  intro M
  change c * cubeDegreeDistance (d := d)
      (fun b => f (matchingCompletion M b)) ≤
    T.rejectionProbability (fun b => f (matchingCompletion M b))
  exact hsound (fun b => f (matchingCompletion M b))

end

end Slice.LowDegreeTest
