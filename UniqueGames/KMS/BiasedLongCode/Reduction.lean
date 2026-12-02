import UniqueGames.KMS.Reduction
import UniqueGames.KMS.BiasedLongCode.Promise

/-!
# KMS Appendix: the weighted Biased Long Code graph as a reduction target

The appendix of Khot–Minzer–Safra proves completeness and soundness for the Biased Long Code
(BLC) graph, a finite product of game clouds and Boolean-cube labels. This file packages that
product as a weighted graph `BLCGraph` with an explicit conflict table, bounds the size of the
table for the concrete KMS map, and combines completeness and soundness into `GapReduces`
statements, from the 2-to-2 game promise (`gapReduces_of_biasedLongCode`) and from `Gap3Lin`
hardness (`gapReduces_of_gap3LinHardness_biasedLongCode`). The reductions are mathematical
only: `UniqueGames.DKKMS.GapReduces` contains no polynomial-time or encoding field.
-/

noncomputable section

namespace UniqueGames.KMS
namespace BiasedLongCodeReduction

open Classical
open DKKMS
open DKKMS.ThreeLin
open ConstantRegime
open GlobalColoring
open OuterPoints
open Games
open Grassmann.Pseudorandom
open Reduction
open TransitiveGame

open BiasedLongCodeGraph
open BiasedLongCodePromise
open scoped BigOperators

/-! ## The finite weighted graph -/

/-- The weighted BLC graph of a finite transitive game at a bias: the data are the game and the
bias `p` of the vertex weights. -/
structure BLCGraph where
  game : TransitiveGame.BundledGame
  bias : ℝ

/-- The product vertex type of the weighted BLC graph. -/
def BLCVertex (H : BLCGraph) : Type :=
  Fin H.game.vertexCard × Boolean.BooleanCube H.game.alphabetCard

/-- The BLC vertex type is finite. -/
noncomputable instance blcVertexFintype (H : BLCGraph) : Fintype (BLCVertex H) := by
  unfold BLCVertex
  infer_instance

/-- The finite BLC product has one cube fiber over every game vertex. -/
theorem blcVertex_card (H : BLCGraph) :
    Fintype.card (BLCVertex H) = H.game.vertexCard * 2 ^ H.game.alphabetCard := by
  simp [BLCVertex, Boolean.BooleanCube]

/-- The concrete KMS game followed by BLC has fixed-exponent polynomial carrier size in the
equation count.  This is the cardinality part of the paper's Section 4 size claim. -/
theorem globalBLCVertex_card_le_pow
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (DKKMS.ThreeLin.Space ι)]
    [Module.Finite Boolean.F2 (DKKMS.ThreeLin.Space ι)]
    {inst : DKKMS.ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) (p : ℝ) :
    Fintype.card
        (BLCVertex
          (BLCGraph.mk
            (TransitiveGame.bundleGame
              (OuterPoints.globalBlockGame (inst := inst) (ell := ell) (k := k)
                hthin hell))
            p)) ≤
      (Fintype.card E) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := by
  rw [blcVertex_card]
  change
    Fintype.card (OuterPoints.GlobalBlockVertex inst ell k) * 2 ^ (2 ^ ell) ≤
      (Fintype.card E) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)
  exact Nat.mul_le_mul_right _
    (OuterPoints.globalBlockVertex_card_le_pow (inst := inst) (ell := ell) (k := k))

/-! The paper presents the graph by its table of ordered vertex pairs. -/

/-- An explicit relation table on BLC vertices has at most one entry per ordered vertex pair. -/
theorem blcOrderedPair_card_le (H : BLCGraph) {N : ℕ}
    (hcard : Fintype.card (BLCVertex H) ≤ N) :
    Fintype.card (BLCVertex H × BLCVertex H) ≤ N ^ 2 := by
  rw [Fintype.card_prod, pow_two]
  exact Nat.mul_le_mul hcard hcard

/-- The ordered-pair table for the concrete KMS followed by BLC has fixed-exponent polynomial
size in the equation count.  This is the edge-table size part of the paper's Section 4 claim. -/
theorem globalBLCOrderedPair_card_le_pow
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    [Fintype (DKKMS.ThreeLin.Space ι)]
    [Module.Finite Boolean.F2 (DKKMS.ThreeLin.Space ι)]
    {inst : DKKMS.ThreeLin ι E} {ell k : ℕ}
    (hthin : inst.PairwiseThin) (hell : 1 ≤ ell) (p : ℝ) :
    Fintype.card
        (BLCVertex
            (BLCGraph.mk
              (TransitiveGame.bundleGame
                (OuterPoints.globalBlockGame (inst := inst) (ell := ell) (k := k)
                  hthin hell))
              p) ×
          BLCVertex
            (BLCGraph.mk
              (TransitiveGame.bundleGame
                (OuterPoints.globalBlockGame (inst := inst) (ell := ell) (k := k)
                  hthin hell))
              p)) ≤
      ((Fintype.card E) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)) ^ 2 := by
  apply blcOrderedPair_card_le
  exact globalBLCVertex_card_le_pow hthin hell p

/-- The concrete copied KMS game has a carrier bound expressed directly in the original equation
count and the explicit copy count `r`. -/
theorem disjointCopyBLCVertex_card_le_pow
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    {inst : DKKMS.ThreeLin ι E} {r ell k : ℕ}
    (hreg : inst.IsRegular) (hell : 1 ≤ ell) (p : ℝ) :
    Fintype.card
        (BLCVertex
          (BLCGraph.mk
            (TransitiveGame.bundleGame
              (OuterPoints.globalBlockGame
                (inst := SourceBlowup.disjointCopy r inst) (ell := ell) (k := k)
                (SourceBlowup.disjointCopy_isRegular hreg).thin hell))
            p)) ≤
      (r * Fintype.card E) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := by
  simpa [Fintype.card_prod, Fintype.card_fin] using
    (globalBLCVertex_card_le_pow
      (inst := SourceBlowup.disjointCopy r inst)
      (ell := ell) (k := k)
      (SourceBlowup.disjointCopy_isRegular hreg).thin hell p)

/-- The ordered relation table for the copied KMS game is bounded by the square of its explicit
carrier bound. -/
theorem disjointCopyBLCOrderedPair_card_le_pow
    {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
    {inst : DKKMS.ThreeLin ι E} {r ell k : ℕ}
    (hreg : inst.IsRegular) (hell : 1 ≤ ell) (p : ℝ) :
    Fintype.card
        (BLCVertex
          (BLCGraph.mk
            (TransitiveGame.bundleGame
              (OuterPoints.globalBlockGame
                (inst := SourceBlowup.disjointCopy r inst) (ell := ell) (k := k)
                (SourceBlowup.disjointCopy_isRegular hreg).thin hell))
            p) ×
          BLCVertex
            (BLCGraph.mk
              (TransitiveGame.bundleGame
                (OuterPoints.globalBlockGame
                  (inst := SourceBlowup.disjointCopy r inst) (ell := ell) (k := k)
                  (SourceBlowup.disjointCopy_isRegular hreg).thin hell))
              p)) ≤
      ((r * Fintype.card E) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)) ^ 2 := by
  apply blcOrderedPair_card_le
  exact disjointCopyBLCVertex_card_le_pow hreg hell p

/-- The paper's conflict relation on product vertices. -/
def conflict (H : BLCGraph) (p q : BLCVertex H) : Prop :=
  BiasedLongCodeGraph.conflict H.game.game p q

/-- A finite independent set in the weighted BLC graph. -/
def independentSet (H : BLCGraph) (I : Finset (BLCVertex H)) : Prop :=
  BiasedLongCodeGraph.independentSet H.game.game I

/-! The paper presents the BLC graph by its finite relation table. -/

/-- The ordered conflict table of the finite weighted BLC target.

The table records ordered pairs of vertices, including the diagonal conflicts `(v, v)` of a
vertex with empty label set. This is why it is represented as an ordered finite relation rather
than as a loopless `SimpleGraph`. -/
def relationTable (H : BLCGraph) : Finset (BLCVertex H × BLCVertex H) :=
  Finset.univ.filter (fun z => conflict H z.1 z.2)

@[simp] theorem mem_relationTable_iff (H : BLCGraph)
    (z : BLCVertex H × BLCVertex H) :
    z ∈ relationTable H ↔ conflict H z.1 z.2 := by
  simp [relationTable]

/-- The finite conflict table is symmetric, as required by the paper's undirected edge set. -/
theorem mem_relationTable_swap_iff (H : BLCGraph)
    (p q : BLCVertex H) :
    (p, q) ∈ relationTable H ↔ (q, p) ∈ relationTable H := by
  constructor
  · intro h
    exact (mem_relationTable_iff H (q, p)).2
      (BiasedLongCodeGraph.conflict_symm H.game.game
        ((mem_relationTable_iff H (p, q)).1 h))
  · intro h
    exact (mem_relationTable_iff H (p, q)).2
      (BiasedLongCodeGraph.conflict_symm H.game.game
        ((mem_relationTable_iff H (q, p)).1 h))

/-- The explicit conflict table is no larger than the full table of ordered vertex pairs. -/
theorem relationTable_card_le (H : BLCGraph) :
    (relationTable H).card ≤ Fintype.card (BLCVertex H × BLCVertex H) := by
  simpa [relationTable] using
    (Finset.card_filter_le (Finset.univ : Finset (BLCVertex H × BLCVertex H))
      (fun z => conflict H z.1 z.2))

/-- Independence stated directly against the finite conflict table. -/
def relationTableIndependentSet (H : BLCGraph) (I : Finset (BLCVertex H)) : Prop :=
  ∀ ⦃p q : BLCVertex H⦄, p ∈ I → q ∈ I → (p, q) ∉ relationTable H

/-- Independence against the conflict table is the same as independence in the conflict relation
used by the BLC completeness and soundness lemmas. -/
theorem relationTableIndependentSet_iff_independentSet
    (H : BLCGraph) (I : Finset (BLCVertex H)) :
    relationTableIndependentSet H I ↔ independentSet H I := by
  constructor
  · intro hI p q hp hq hconflict
    exact hI hp hq ((mem_relationTable_iff H (p, q)).2 hconflict)
  · intro hI p q hp hq htable
    apply hI hp hq
    exact (mem_relationTable_iff H (p, q)).1 htable

/-- The normalized biased weight of one BLC vertex. -/
def vertexWeight (H : BLCGraph) (z : BLCVertex H) : ℝ :=
  Boolean.MultilinearPoly.cubeWeight H.game.alphabetCard H.bias z.2

/-- The normalized mass of a finite BLC independent set. -/
def independentSetMass (H : BLCGraph) (I : Finset (BLCVertex H)) : ℝ :=
  (∑ z ∈ I, vertexWeight H z) / (H.game.vertexCard : ℝ)

theorem independentSetMass_eq_weightedIndependentSetMass
    (H : BLCGraph) (I : Finset (BLCVertex H)) :
    independentSetMass H I =
      BiasedLongCodeGraph.weightedIndependentSetMass H.bias I := by
  simp [independentSetMass, vertexWeight,
    BiasedLongCodeGraph.weightedIndependentSetMass]; rfl

/-- The YES promise for the weighted BLC graph: some conflict-free vertex set has weight at least
`a`. -/
def HasIndependentSetAt (a : ℝ) (H : BLCGraph) : Prop :=
  ∃ I : Finset (BLCVertex H),
    relationTableIndependentSet H I ∧ a ≤ independentSetMass H I

/-- The NO promise for the weighted BLC graph: every conflict-free vertex set has weight less than
`b`. -/
def HasNoIndependentSetAt (b : ℝ) (H : BLCGraph) : Prop :=
  ∀ I : Finset (BLCVertex H), relationTableIndependentSet H I →
    independentSetMass H I < b

/-- The BLC graph obtained from a finite transitive game at a prescribed bias. -/
def ofGame (p : ℝ) (G : TransitiveGame.BundledGame) : BLCGraph :=
  ⟨G, p⟩

/-! ## Size of the concrete KMS map -/

/-- A fixed-parameter bound on the number of BLC vertices produced by the KMS map
`Reduction.kmsMap_of_copyCount`, as a function of the source equation count `n`.

The summand `2` covers the trivial game returned on sources that are not regular and nonempty
(its BLC graph has two vertices); on regular sources the bound uses `max k m₀ * (n + 1)`. -/
def kmsBLCSizeBound (m₀ ell k n : ℕ) : ℕ :=
  2 + (max k m₀ * (n + 1)) ^ k *
    Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell)

/-- The canonical KMS map has a BLC vertex set bounded by `kmsBLCSizeBound` of its source
equation count. -/
theorem kmsMapBLCVertex_card_le_sizeBound
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (p : ℝ) (I : BundledThreeLin) :
    Fintype.card
        (BLCVertex
          (ofGame p (Reduction.kmsMap_of_copyCount m₀ ell k hell I))) ≤
      kmsBLCSizeBound m₀ ell k I.m := by
  by_cases hI : Reduction.RegularNonempty I
  · have hcopy :=
      disjointCopyBLCVertex_card_le_pow
        (inst := I.inst) (r := max k m₀) (ell := ell) (k := k)
        hI.1 hell p
    have hmul : max k m₀ * I.m ≤ max k m₀ * (I.m + 1) := by
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hpow :
        (max k m₀ * I.m) ^ k ≤ (max k m₀ * (I.m + 1)) ^ k := by
      exact Nat.pow_le_pow_left hmul k
    have hprod :
        (max k m₀ * I.m) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) ≤
          (max k m₀ * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
    have hcopy' :
        Fintype.card
            (BLCVertex
              (ofGame p (Reduction.kmsMap_of_copyCount m₀ ell k hell I))) ≤
          (max k m₀ * I.m) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := by
      simpa [Reduction.kmsMap_of_copyCount, ofGame, hI, Fintype.card_fin] using hcopy
    dsimp [kmsBLCSizeBound]
    calc
      Fintype.card
          (BLCVertex
            (ofGame p (Reduction.kmsMap_of_copyCount m₀ ell k hell I))) ≤
          (max k m₀ * I.m) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := hcopy'
      _ ≤ (max k m₀ * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := hprod
      _ ≤ 2 + (max k m₀ * (I.m + 1)) ^ k * Grassmann.grCard (2 * k) ell * 2 ^ (2 ^ ell) := by
        omega
  · have htriv :
        Fintype.card
          (BLCVertex
            (ofGame p (Reduction.kmsMap_of_copyCount m₀ ell k hell I))) = 2 := by
      have hI' : ¬ (I.inst.IsRegular ∧ 0 < I.m) := by
        simpa [Reduction.RegularNonempty] using hI
      have hmap :
          Reduction.kmsMap_of_copyCount m₀ ell k hell I = trivialBundledGame := by
        unfold Reduction.kmsMap_of_copyCount
        split
        · next h => exact (hI' h).elim
        · next h => rfl
      rw [hmap]
      rw [blcVertex_card]
      simp [ofGame, trivialBundledGame]
    rw [htriv]
    dsimp [kmsBLCSizeBound]
    omega

/-- The BLC vertex bound `kmsBLCSizeBound` grows polynomially, with fixed exponent, in the source
equation count. -/
theorem kmsBLCSizeBound_polyInN (m₀ ell k : ℕ) :
    PCP.SlidingScale.PolyInN (fun n => (kmsBLCSizeBound m₀ ell k n : ℝ)) := by
  let A : ℕ := max k m₀
  let B : ℕ := Grassmann.grCard (2 * k) ell
  let D : ℕ := 2 ^ (2 ^ ell)
  refine ⟨(2 + 2 ^ k * A ^ k * B * D : ℕ), (k : ℝ), ?_, ?_, ?_⟩
  · exact_mod_cast (show 0 < 2 + 2 ^ k * A ^ k * B * D by omega)
  · exact_mod_cast (Nat.zero_le k)
  · intro n hn
    have hn1 : n + 1 ≤ 2 * n := by omega
    have hpow : (n + 1) ^ k ≤ (2 * n) ^ k := by
      exact Nat.pow_le_pow_left hn1 k
    have hprod :
        (A * (n + 1)) ^ k * B * D ≤
          2 ^ k * A ^ k * B * D * n ^ k := by
      calc
        (A * (n + 1)) ^ k * B * D =
            A ^ k * (n + 1) ^ k * B * D := by rw [Nat.mul_pow]
        _ ≤ A ^ k * (2 * n) ^ k * B * D :=
          Nat.mul_le_mul_right D
            (Nat.mul_le_mul_right B (Nat.mul_le_mul_left (A ^ k) hpow))
        _ = 2 ^ k * A ^ k * B * D * n ^ k := by
          rw [Nat.mul_pow]
          ac_rfl
    have hnPow : 1 ≤ n ^ k := by
      exact one_le_pow_of_one_le' (by omega) k
    have htwo : 2 ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 hnPow
    have hnat :
        2 + (A * (n + 1)) ^ k * B * D ≤
          (2 + 2 ^ k * A ^ k * B * D) * n ^ k := by
      calc
        2 + (A * (n + 1)) ^ k * B * D ≤
            2 * n ^ k + 2 ^ k * A ^ k * B * D * n ^ k :=
          Nat.add_le_add htwo hprod
        _ = (2 + 2 ^ k * A ^ k * B * D) * n ^ k := by ring
    have hcast : (kmsBLCSizeBound m₀ ell k n : ℝ) ≤
        ((2 + 2 ^ k * A ^ k * B * D : ℕ) : ℝ) * (n : ℝ) ^ (k : ℝ) := by
      exact_mod_cast hnat
    simpa [kmsBLCSizeBound, A, B, D, Real.rpow_natCast] using hcast

/-- A bound on the ordered pair table of the canonical weighted BLC graph: the square of
`kmsBLCSizeBound`. -/
def kmsBLCOrderedPairSizeBound (m₀ ell k n : ℕ) : ℕ :=
  kmsBLCSizeBound m₀ ell k n ^ 2

/-- The canonical KMS map's ordered BLC relation table is bounded by the squared carrier bound. -/
theorem kmsMapBLCOrderedPair_card_le_sizeBound
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (p : ℝ) (I : BundledThreeLin) :
    Fintype.card
        (BLCVertex
            (ofGame p (Reduction.kmsMap_of_copyCount m₀ ell k hell I)) ×
          BLCVertex
            (ofGame p (Reduction.kmsMap_of_copyCount m₀ ell k hell I))) ≤
      kmsBLCOrderedPairSizeBound m₀ ell k I.m := by
  apply blcOrderedPair_card_le
  exact kmsMapBLCVertex_card_le_sizeBound hell p I

/-- The conflict table of the canonical weighted BLC graph has the same polynomial size bound as
the ordered pair table. -/
theorem kmsMapBLCRelationTable_card_le_sizeBound
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (p : ℝ) (I : BundledThreeLin) :
    (relationTable
        (ofGame p (Reduction.kmsMap_of_copyCount m₀ ell k hell I))).card ≤
      kmsBLCOrderedPairSizeBound m₀ ell k I.m := by
  exact (relationTable_card_le _).trans
    (kmsMapBLCOrderedPair_card_le_sizeBound hell p I)

/-- The ordered BLC relation-table bound has fixed-exponent polynomial growth in source size. -/
theorem kmsBLCOrderedPairSizeBound_polyInN (m₀ ell k : ℕ) :
    PCP.SlidingScale.PolyInN
      (fun n => (kmsBLCOrderedPairSizeBound m₀ ell k n : ℝ)) := by
  obtain ⟨C, p, hC, hp, hbound⟩ := kmsBLCSizeBound_polyInN m₀ ell k
  refine ⟨C ^ 2, 2 * p, by positivity, ?_, ?_⟩
  · positivity
  · intro n hn
    have hnonneg : 0 ≤ (kmsBLCSizeBound m₀ ell k n : ℝ) := by
      positivity
    have hupper : 0 ≤ C * (n : ℝ) ^ p := by
      positivity
    have hsq :
        (kmsBLCSizeBound m₀ ell k n : ℝ) ^ 2 ≤
          (C * (n : ℝ) ^ p) ^ 2 := by
      nlinarith [hbound n hn]
    calc
      (kmsBLCOrderedPairSizeBound m₀ ell k n : ℝ) =
          (kmsBLCSizeBound m₀ ell k n : ℝ) ^ 2 := by
        simp [kmsBLCOrderedPairSizeBound]
      _ ≤ (C * (n : ℝ) ^ p) ^ 2 := hsq
      _ = C ^ 2 * (n : ℝ) ^ (2 * p) := by
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
        congr 2
        ring

/-! ## Completeness and soundness -/

/-- Completeness: if `G` satisfies `JDeltaYes` (it is nonempty and has a `(1, 1 - δ)` colouring),
the BLC graph of `G` at bias `1 - 1/√2 - δ` has an independent set of weight at least
`1 - 1/√2 - 2δ`. -/
theorem hasIndependentSet_of_JDeltaYes
    {ell : ℕ} {δ : ℝ} (G : TransitiveGame.BundledGame)
    (hδ0 : 0 ≤ δ)
    (hδbase : δ ≤ 1 - 1 / Real.sqrt 2)
    (hyes : JDeltaYes ell δ G) :
    HasIndependentSetAt
      (1 - 1 / Real.sqrt 2 - 2 * δ)
      (ofGame (1 - 1 / Real.sqrt 2 - δ) G) := by
  have hvertex : 0 < G.vertexCard := hyes.1
  have : Nonempty (Fin G.vertexCard) := Fin.pos_iff_nonempty.mp hvertex
  have hcolorBundle : BundledHasJDeltaColoring G 1 (1 - δ) := hyes.2.2.2
  rcases hcolorBundle with ⟨X, A, hcolor⟩
  change JDeltaColoring G.game X A 1 (1 - δ) at hcolor
  obtain ⟨I, hI, hmass⟩ :=
    exists_weightedIndependentSet_of_JDeltaColoring_one_at_bLCBias
      G.game X A δ hδ0 hδbase hcolor
  let I' : Finset (BLCVertex (ofGame (1 - 1 / Real.sqrt 2 - δ) G)) := by
    simpa only [BLCVertex, ofGame] using I
  have hIeq : I' = I := by
    ext z
    simp [I', BLCVertex, ofGame]
  refine ⟨I', ?_, ?_⟩
  · exact (relationTableIndependentSet_iff_independentSet _ _).2 hI
  · rw [independentSetMass_eq_weightedIndependentSetMass]
    rw [hIeq]
    change 1 - 1 / Real.sqrt 2 - 2 * δ ≤
      BiasedLongCodeGraph.weightedIndependentSetMass
        (1 - 1 / Real.sqrt 2 - δ) I
    exact hmass

/-- Soundness: if the game has no `(j, δ)` colouring, every finite weighted BLC independent set has
weight below `ε`. -/
theorem hasNoIndependentSetAt_of_JDeltaNo
    {ell : ℕ} {δ ε p : ℝ} {j : ℕ}
    (G : TransitiveGame.BundledGame)
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : δ ≤ ε / 4)
    (hjn : j ≤ G.alphabetCard)
    (huniformj : OuterSelection.uniformBLCListSize δ ε ≤ j)
    (hno : JDeltaNo ell j δ G) :
    HasNoIndependentSetAt ε (ofGame p G) := by
  have hvertex : 0 < G.vertexCard := hno.1
  have : Nonempty (Fin G.vertexCard) := Fin.pos_iff_nonempty.mp hvertex
  have hnoBundle : BundledHasNoJDeltaColoring G j δ := hno.2.2.2
  change ¬ ∃ Y : Finset (Fin G.vertexCard),
    ∃ A : Fin G.vertexCard → Finset (Fin G.alphabetCard),
      JDeltaColoring G.game Y A j δ at hnoBundle
  have hnoUniform : ¬ ∃ Y : Finset (Fin G.vertexCard),
      ∃ A : Fin G.vertexCard → Finset (Fin G.alphabetCard),
        JDeltaColoring G.game Y A (OuterSelection.uniformBLCListSize δ ε) δ := by
    intro hcolor
    rcases hcolor with ⟨Y, A, hY⟩
    rcases hY with ⟨hdensity, hcard, htwo, hone⟩
    have hAtMost : AtMostJDeltaColoring G.game Y A j δ := by
      refine ⟨hdensity, ?_, htwo, hone⟩
      intro x hx
      exact (hcard x hx).le.trans huniformj
    obtain ⟨A', hExact⟩ :=
      exists_exactJDeltaColoring_of_atMostJDeltaColoring
        G.game Y A j δ hjn hAtMost
    exact hnoBundle ⟨Y, A', hExact⟩
  intro I hI
  have hmass :=
    weightedIndependentSetMass_lt_of_noUniformJDeltaColoring_of_bLC
      G.game p δ ε hp0 hpδ hpquarter hpq_upper hδ hε hsmall
        (le_trans huniformj hjn) hnoUniform
  rw [independentSetMass_eq_weightedIndependentSetMass]
  exact hmass I ((relationTableIndependentSet_iff_independentSet _ _).1 hI)

/-! ## The finite mathematical reduction -/

/-- The YES promise on the source game: `JDeltaYes`. It includes that the game has at least one
vertex, which the normalized BLC weight needs since it divides by the number of clouds. -/
def NonemptyJDeltaYes (ell : ℕ) (δ : ℝ) (G : TransitiveGame.BundledGame) : Prop :=
  JDeltaYes ell δ G

/-- The NO promise on the source game: `JDeltaNo`, which includes that the game has at least one
vertex. -/
def NonemptyJDeltaNo (ell j : ℕ) (δ : ℝ) (G : TransitiveGame.BundledGame) : Prop :=
  JDeltaNo ell j δ G

/-- The appendix BLC reduction, with its list size `j` chosen before the independent set.

The theorem is the finite weighted `GapIS` statement: YES games map to graphs with an
independent set of weight at least `1 - 1/√2 - 2δ`, NO games to graphs whose independent sets
all weigh less than `ε`. Polynomial-time encoding of the game and of the product graph is not
part of `GapReduces`, as in `UniqueGames.DKKMS.Statements`. -/
theorem gapReduces_of_biasedLongCode
    {ell j : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hδbase : δ ≤ 1 - 1 / Real.sqrt 2)
    (hδquarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - δ)
    (hsmall : δ ≤ ε / 4)
    (huniformj : OuterSelection.uniformBLCListSize δ ε ≤ j)
    (hjpow : j ≤ 2 ^ ell) :
    GapReduces
      (NonemptyJDeltaYes ell δ)
    (NonemptyJDeltaNo ell j δ)
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧
        HasIndependentSetAt (1 - 1 / Real.sqrt 2 - 2 * δ) H)
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasNoIndependentSetAt ε H) := by
  let p : ℝ := 1 - 1 / Real.sqrt 2 - δ
  have hinv_nonneg : 0 ≤ 1 / Real.sqrt (2 : ℝ) := by positivity
  have hp0 : 0 ≤ p := by
    dsimp [p]
    linarith
  have hpδ : p + δ ≤ 1 := by
    dsimp [p]
    linarith
  have hpquarter : (1 : ℝ) / 4 ≤ p := by
    dsimp [p]
    exact hδquarter
  have hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2 := by
    dsimp [p]
    linarith
  -- the reduction chooses the bias, and `hδquarter` pins it into `[1/4, 1]`
  have hp1 : p ≤ 1 := by linarith
  refine ⟨fun G => ofGame p G, ?_, ?_⟩
  · intro G hG
    exact ⟨⟨hp0, hp1⟩, hasIndependentSet_of_JDeltaYes G (le_of_lt hδ) hδbase hG⟩
  · intro G hG
    have hjn : j ≤ G.alphabetCard := by
      rw [hG.2.1]
      exact hjpow
    exact ⟨⟨hp0, hp1⟩, hasNoIndependentSetAt_of_JDeltaNo G hp0 hpδ hpquarter hpq_upper
      hδ hε hsmall hjn huniformj hG⟩

/-! ## The finite size-aware KMS-to-BLC reduction -/

open Boolean Grassmann Games.Rao
open Classical in
/-- The KMS-to-BLC reduction for fixed KMS parameters, as a `SizedGapReduction` that keeps the
canonical KMS map and the bound `kmsBLCOrderedPairSizeBound` on the size of the conflict table.
Unlike `gapReduces_of_biasedLongCode`, it records this size estimate; it still makes no claim
about an encoding or running time. -/
noncomputable def sizedGapReduction_of_kms_parameters_biasedLongCode
    {ε s β : ℝ} {j ell k q : ℕ} {δ : ℝ} {C : ℝ} {α : ℕ → ℝ}
    (hs1 : s < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβpos : 0 < β)
    (hj : 1 ≤ j) (hδ : 0 < δ) (hk : 1 ≤ k)
    (hC0 : 0 < C) (hC1 : C < 1)
    (hα : ∀ ell', 0 < α ell' ∧ α ell' ≤ 1)
    (hell : 1 ≤ ell) (hellk : ell ≤ k)
    (hscaleHalf :
      Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2)
    (hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24)
    (hNum :
      (1 ≤ ell ∧ q < ell ∧
          (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32) ∧
        ((2 : ℝ) ^ ell * β ≤ 1 / 8 ∧
          (2 : ℝ) ^ (k + ell + 1) / 2 ^ (3 * k) +
              2 * (Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) *
                2 ^ (ell + 5)) ≤ C / 2 ∧
          α ell / 2 ≤
            (((α ell - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) +
                ((1 - Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1) +
              (((1 - (2 : ℝ) ^ (k + q) / 2 ^ (3 * k)) -
                  2 * (β * Real.sqrt k * 2 ^ (q + 4)) -
                  (2 : ℝ) ^ q / 2 ^ k) - 1))))
    (nMain : ℕ) (hNMain : nMain ≤ 2 * k)
    (hMainAtGeneric :
      ∀ n ≥ nMain, ∀ (V : Type)
        [AddCommGroup V] [Module F2 V] [Finite V] [Fintype V]
        [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ (S : Finset (GrVertex ell V)) (F : ListAssignment ell V),
          IsGrassmannListAssignment ell j (δ / 2) S F →
          α ell ≤ Probability.avg (fun Q : GrVertex q V =>
            if ∃ g : V →ₗ[F2] F2,
              C ≤ conditionalListAgreement F Q g then (1 : ℝ) else 0))
    (hBlockExp :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen β q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4)
    (m₀ : ℕ)
    (hm₀ : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < kmsPointsLowerEndpointHalf δ α C j ell / 8)
    (hε : 0 ≤ ε) (hεloss : ε * 227 * k ≤ δ)
    {εB : ℝ} (hεB : 0 < εB) (hsmall : δ ≤ εB / 4)
    (huniformj : OuterSelection.uniformBLCListSize δ εB ≤ j)
    (hjpow : j ≤ 2 ^ ell)
    (hδbase : δ ≤ 1 - 1 / Real.sqrt 2)
    (hδquarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - δ) :
    PCP.SlidingScale.SizedGapReduction
      (fun I : BundledThreeLin => I.m)
      (fun H : BLCGraph => (relationTable H).card)
      (Reduction.Gap3LinYes ε)
      (Reduction.Gap3LinNo s)
      (HasIndependentSetAt (1 - 1 / Real.sqrt 2 - 2 * δ))
      (HasNoIndependentSetAt εB)
      (kmsBLCOrderedPairSizeBound m₀ ell k) := by
  let R :=
    Reduction.sizedGapReduction_of_kms_parameters
      hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk
      hscaleHalf hPow hNum nMain hNMain hMainAtGeneric hBlockExp
      m₀ hm₀ hε hεloss
  have hinv_nonneg : 0 ≤ 1 / Real.sqrt (2 : ℝ) := by positivity
  have hp0 : 0 ≤ 1 - 1 / Real.sqrt 2 - δ := by
    linarith
  have hpδ : (1 - 1 / Real.sqrt 2 - δ) + δ ≤ 1 := by
    linarith
  have hpq_upper :
      (1 - 1 / Real.sqrt 2 - δ) + δ ≤ 1 - 1 / Real.sqrt 2 := by
    linarith
  refine
    { reduce := fun I => ofGame (1 - 1 / Real.sqrt 2 - δ) (R.reduce I)
      size_le := ?_
      completeness := ?_
      soundness := ?_ }
  · intro I
    exact kmsMapBLCRelationTable_card_le_sizeBound hell
      (1 - 1 / Real.sqrt 2 - δ) I
  · intro I hI
    have hG := R.completeness I hI
    exact hasIndependentSet_of_JDeltaYes (R.reduce I) hδ.le hδbase hG
  · intro I hI
    have hG := R.soundness I hI
    have hjn : j ≤ (R.reduce I).alphabetCard := by
      rw [hG.2.1]
      exact hjpow
    exact hasNoIndependentSetAt_of_JDeltaNo (R.reduce I)
      hp0 hpδ hδquarter hpq_upper hδ hεB hsmall hjn huniformj hG

/-! ## The KMS-to-BLC reduction with parameters selected in advance -/

open Games.Rao
open Classical in
/-- Select the paper's KMS parameters before the source instance and retain the finite size data.

This is the size-aware counterpart of `Reduction.exists_kms_gap_reduction_of_GrassmannMain2`.
The selected copy threshold, list dimension, and repetition exponent remain in the returned
relation-table bound; the theorem makes no claim about an encoding or running time. -/
theorem exists_sizedGapReduction_of_GrassmannMain2_biasedLongCode
    (hMain2 : GrassmannMain2.{0}) {s δ εB : ℝ}
    (hs1 : s < 1) (hδ : 0 < δ) (hεB : 0 < εB) (hsmall : δ ≤ εB / 4)
    (hδbase : δ ≤ 1 - 1 / Real.sqrt 2)
    (hδquarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - δ)
    (ellMin : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ ell : ℕ, ellMin ≤ ell ∧ ∃ k m₀ : ℕ,
      Nonempty (PCP.SlidingScale.SizedGapReduction
        (fun I : BundledThreeLin => I.m)
        (fun H : BLCGraph => (relationTable H).card)
        (Reduction.Gap3LinYes ε)
        (Reduction.Gap3LinNo s)
        (HasIndependentSetAt (1 - 1 / Real.sqrt 2 - 2 * δ))
        (HasNoIndependentSetAt εB)
        (kmsBLCOrderedPairSizeBound m₀ ell k)) ∧
      PCP.SlidingScale.PolyInN
        (fun n => (kmsBLCOrderedPairSizeBound m₀ ell k n : ℝ)) := by
  let j : ℕ := max 1 (OuterSelection.uniformBLCListSize δ εB)
  have hj : 1 ≤ j := by
    dsimp [j]
    exact le_max_left _ _
  have huniformj : OuterSelection.uniformBLCListSize δ εB ≤ j := by
    dsimp [j]
    exact le_max_right _ _
  have hδhalf : 0 < δ / 2 := by linarith
  obtain ⟨q, C, hC0, hC1, α, hα, ellMain, hMainN⟩ :=
    exists_commonGrassmann_parameters
      (hMain2 := hMain2) (j := j) (δ := δ / 2) hj hδhalf
  obtain ⟨ellNum, hellNum⟩ :=
    exists_kms_list_decoding_regime hC0 j q
  let ellFloor : ℕ := max ellMin j
  let ell : ℕ := max ellFloor (max ellMain ellNum)
  have hEllFloor : ellFloor ≤ ell := by
    exact le_max_left _ _
  have hEllMin : ellMin ≤ ell := by
    exact le_trans (le_max_left _ _) hEllFloor
  have hjell : j ≤ ell := by
    exact le_trans (le_max_right _ _) hEllFloor
  have hEllMain : ellMain ≤ ell := by
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hEllNum : ellNum ≤ ell := by
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hell, hqell, hden⟩ := hellNum ell hEllNum
  obtain ⟨nMain, hMainAtGeneric⟩ := hMainN ell hEllMain
  have hαell : 0 < α ell := (hα ell).1
  obtain ⟨θRaw, hθRaw, kNum, hNum⟩ :=
    exists_kms_soundness_numeric_regime
      (α := α ell) (C := C) hαell hC0 hC1 q ell
  let θ : ℝ := min θRaw (1 / 2)
  have hθ : 0 < θ := by
    dsimp [θ]
    exact lt_min hθRaw (by norm_num)
  obtain ⟨kPow, hkPow⟩ :=
    exists_pow_div_le 0 (ε := α ell / 24) (by positivity)
  let p₀ : ℝ := kmsPointsLowerEndpointHalf δ α C j ell
  have hp₀ : 0 < p₀ := by
    dsimp [p₀, kmsPointsLowerEndpointHalf]
    have hjpos : 0 < j := by omega
    have hjreal : 0 < (j : ℝ) := by exact_mod_cast hjpos
    positivity
  let ε₀ : ℝ := (1 - s) / 6
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    linarith
  obtain ⟨T, -, kBeta, hkBeta, hJoint⟩ :=
    exists_kms_joint_beta_regime hp₀ hε₀ hθ q ell
  let k : ℕ := max nMain (max kNum (max kPow kBeta))
  have hkMain : nMain ≤ k := by
    dsimp [k]
    exact le_max_left _ _
  have hkNum' : kNum ≤ k := by
    dsimp [k]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hkPowBound : kPow ≤ k := by
    dsimp [k]
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkBeta' : kBeta ≤ k := by
    dsimp [k]
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hβpos, hβ1, -, hscale, hellk, -, -, hBlockExp⟩ :=
    hJoint k hkBeta'
  have hβ0 : 0 ≤ T / (k : ℝ) := hβpos.le
  have hscaleRaw :
      Real.sqrt (T / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ θRaw := by
    exact hscale.trans (min_le_left _ _)
  have hscaleHalf :
      Real.sqrt (T / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / 2 := by
    exact hscale.trans (min_le_right _ _)
  have hPow : (2 : ℝ) ^ k / 2 ^ (3 * k) ≤ α ell / 24 := by
    have hpow := hkPow k hkPowBound
    have hdenpow : (2 : ℝ) ^ k ≤ 2 ^ (2 * k) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2 : ℝ) ^ k / 2 ^ (3 * k) = 1 / 2 ^ (2 * k) := by
        rw [show 3 * k = k + 2 * k by omega, pow_add]
        field_simp
      _ ≤ 1 / 2 ^ k := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        simpa using hdenpow
      _ = (2 : ℝ) ^ 0 / 2 ^ k := by norm_num
      _ ≤ α ell / 24 := hpow
  have hNum' := And.intro (show 1 ≤ ell ∧ q < ell ∧
      (j : ℝ) * (1 / 2 ^ (ell - q)) ≤ C ^ 2 / 32 from
      ⟨hell, hqell, hden⟩)
    (hNum k hkNum' (T / (k : ℝ)) hβ0 hβ1 hscaleRaw)
  have hk : 1 ≤ k := by omega
  have hNMain : nMain ≤ 2 * k := by omega
  have hBlockExp' :
      Real.exp (-(raoTheorem4RealAlpha * ((1 - s) / 6) ^ 2 / 2) *
          ((k / outerBlockLen (T / (k : ℝ)) q : ℕ) : ℝ)) <
        kmsPointsLowerEndpointHalf δ α C j ell / 4 := by
    simpa [ε₀, p₀, kmsPointsLowerEndpointHalf] using hBlockExp
  let ε : ℝ := δ / ((227 : ℝ) * (k : ℝ))
  have hkpos : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεloss : ε * 227 * k ≤ δ := by
    have heq : ε * (227 : ℝ) * (k : ℝ) = δ := by
      dsimp [ε]
      field_simp [ne_of_gt hkpos]
    simpa using heq.le
  obtain ⟨m₀, hm₀⟩ :=
    exists_kms_source_cardinality_threshold hs1 hp₀ k
  have hm₀' : ∀ m : ℕ, m₀ ≤ m →
      (482 : ℝ) * (k : ℝ) ≤ (1 - s) * (m : ℝ) ∧
        kmsLegitimacyLoss k m < kmsPointsLowerEndpointHalf δ α C j ell / 8 := by
    simpa [p₀] using hm₀
  have huniformEll : OuterSelection.uniformBLCListSize δ εB ≤ ell := by
    exact huniformj.trans hjell
  have huniformPow : OuterSelection.uniformBLCListSize δ εB ≤ 2 ^ ell :=
    OuterSelection.uniformBLCListSize_le_two_pow_of_le huniformEll
  have honePow : 1 ≤ (2 : ℕ) ^ ell := by
    exact Nat.one_le_pow ell 2 (by norm_num)
  have hjPow : j ≤ 2 ^ ell := by
    dsimp [j]
    exact max_le honePow huniformPow
  let R :=
    sizedGapReduction_of_kms_parameters_biasedLongCode
      (ε := ε) (s := s) (β := T / (k : ℝ)) (j := j) (ell := ell) (k := k)
      (q := q) (δ := δ) (C := C) (α := α)
      hs1 hβ0 hβ1 hβpos hj hδ hk hC0 hC1 hα hell hellk
      hscaleHalf hPow hNum' nMain hNMain hMainAtGeneric hBlockExp'
      m₀ hm₀' hε.le hεloss hεB hsmall huniformj
      hjPow
      hδbase hδquarter
  refine ⟨ε, hε, ell, hEllMin, k, m₀, ⟨R⟩, ?_⟩
  exact kmsBLCOrderedPairSizeBound_polyInN m₀ ell k

/-! ## The KMS-to-BLC composition -/

/-- From regular `Gap3Lin` hardness and `GrassmannMain2`, the KMS game reduction composed with the
weighted BLC graph gives a `GapReduces` statement to the BLC independent-set problem, with
completeness `1 - 1/√2 - 2δ` and soundness `4δ`.

The BLC list parameter is fixed first as `max 1 (uniformBLCListSize δ (4 * δ))`. The KMS
exponent is then chosen at least as large as that list parameter, so that the exact-list
no-colouring promise of the KMS game is the hypothesis of the BLC soundness statement. This is
the mathematical composition only; encoding and polynomial-time bounds are not part of
`GapReduces`. -/
theorem gapReduces_of_regularGap3Lin_biasedLongCode
    {S : Type*} {srcYes srcNo : S → Prop} {s δ : ℝ}
    (h3 : RegularGap3LinHardness srcYes srcNo s)
    (hMain2 : GrassmannMain2.{0})
    (hδ : 0 < δ)
    (hδbase : δ ≤ 1 - 1 / Real.sqrt 2)
    (hδquarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - δ) :
    GapReduces
      srcYes srcNo
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧
        HasIndependentSetAt (1 - 1 / Real.sqrt 2 - 2 * δ) H)
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasNoIndependentSetAt (4 * δ) H) := by
  let εB : ℝ := 4 * δ
  have hεB : 0 < εB := by
    dsimp [εB]
    positivity
  have hsmallB : δ ≤ εB / 4 := by
    dsimp [εB]
    linarith
  let j : ℕ := max 1 (OuterSelection.uniformBLCListSize δ εB)
  have hj : 1 ≤ j := by
    dsimp [j]
    exact le_max_left _ _
  have huniformj : OuterSelection.uniformBLCListSize δ εB ≤ j := by
    dsimp [j]
    exact le_max_right _ _
  obtain ⟨ell, hjell, hKMS⟩ :=
    kms_main_hardness_of_regularGap3Lin h3 hMain2 j j hj δ hδ
  have huniformEll : OuterSelection.uniformBLCListSize δ εB ≤ ell := by
    exact huniformj.trans hjell
  have huniformPow : OuterSelection.uniformBLCListSize δ εB ≤ 2 ^ ell :=
    OuterSelection.uniformBLCListSize_le_two_pow_of_le huniformEll
  have honePow : 1 ≤ (2 : ℕ) ^ ell := by
    exact Nat.one_le_pow ell 2 (by norm_num)
  have hjPow : j ≤ 2 ^ ell := by
    dsimp [j]
    exact max_le honePow huniformPow
  have hBLC :=
    gapReduces_of_biasedLongCode
      (ell := ell) (j := j) (δ := δ) (ε := εB)
      hδ hεB hδbase hδquarter hsmallB huniformj hjPow
  have hBLC' :
      GapReduces
        (fun G => JDeltaYes ell δ G)
        (fun G => JDeltaNo ell j δ G)
        (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧
          HasIndependentSetAt (1 - 1 / Real.sqrt 2 - 2 * δ) H)
        (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasNoIndependentSetAt εB H) := by
    exact hBLC
  exact by simpa [εB] using hKMS.trans hBLC'

/-- The KMS-to-BLC composition of `gapReduces_of_regularGap3Lin_biasedLongCode`, starting from
the `Gap3Lin` hardness hypothesis `DKKMS.Gap3LinHardness`.
`regularGap3LinHardness_of_gap3LinHardness` supplies the regular nonempty promise and raises the
soundness threshold of the source only to `max s (24/25)`; no NP-hardness or running-time claim
is added here. -/
theorem gapReduces_of_gap3LinHardness_biasedLongCode
    {S : Type*} {srcYes srcNo : S → Prop} {s δ : ℝ}
    (h3 : DKKMS.Gap3LinHardness srcYes srcNo s)
    (hMain2 : GrassmannMain2.{0})
    (hδ : 0 < δ)
    (hδbase : δ ≤ 1 - 1 / Real.sqrt 2)
    (hδquarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - δ) :
    GapReduces
      srcYes srcNo
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧
        HasIndependentSetAt (1 - 1 / Real.sqrt 2 - 2 * δ) H)
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasNoIndependentSetAt (4 * δ) H) := by
  exact gapReduces_of_regularGap3Lin_biasedLongCode
    (regularGap3LinHardness_of_gap3LinHardness h3) hMain2 hδ hδbase hδquarter

end BiasedLongCodeReduction
end UniqueGames.KMS
