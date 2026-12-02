import UniqueGames.KMS.BiasedLongCode.Reduction
import Hardness.IndependentSet
import Hardness.IndependentSetPoly

/-!
# The Independent Set and Vertex Cover consequences of Khot–Minzer–Safra

Corollary 1.9 of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, states that, assuming the paper's main hypothesis on the Grassmann graph (§2.3.1),
`GapIS(1 - 1/√2 - ε, ε)` is NP-hard for every `ε > 0` and Vertex Cover is NP-hard to approximate
within `√2 - ε`.  The paper derives it from Theorem 1.7, proved in its appendix from the Biased
Long Code (BLC) together with the theorems of Russo–Margulis and Friedgut.

That appendix is formalized in
`UniqueGames.KMS.BiasedLongCodeReduction.gapReduces_of_gap3LinHardness_biasedLongCode`, which,
from `UniqueGames.DKKMS.Gap3LinHardness` and `GrassmannMain2` and for `δ` in a fixed window,
proves

```text
GapReduces srcYes srcNo
  (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasIndependentSetAt (1 - 1/√2 - 2δ) H)
  (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasNoIndependentSetAt (4δ) H).
```

Its target is a weighted BLC graph whose vertex mass is `cubeWeight`, while
`Hardness.IndependentSetStatement` uses the unweighted vertex density `|S| / n` of a
`BundledGraph`.

This file proves the weighted-to-unweighted transfer, monotonicity of the gap predicates in their
thresholds, and the arithmetic converting the `δ`-parameterized statement into the `∀ ε > 0`
form; it ends with the Independent Set and Vertex Cover parts of Corollary 1.9.

The transfer is the standard "replace each vertex by a number of copies proportional to its
weight" argument, which papers dispatch in a line ("we may assume the weights are rational").  It
is done here in two halves:

* the blow-up graph and both directions of its independent-set correspondence (`blowup`,
  `isIndependent_copySet`, `card_le_of_isIndependent`, and the two promises `gapISYes_blowup` /
  `gapISNo_blowup`), for an arbitrary copy count;
* the copy count itself (`exists_copyCount_of_bias_mem_Icc`): `⌈K · w z⌉ + T` copies inside a
  witnessing independent set and `⌊K · w z⌋` copies elsewhere.  The rounding error is absorbed by
  taking `K` large, which the *strict* NO promise permits, and the extra self-looped vertex is
  paid for by `T`, which needs `a < 1`.

## The bias outside `[0,1]`

`exists_copyCount_of_bias_mem_Icc` assumes `0 ≤ H.bias ≤ 1`, and that assumption cannot be removed
from it.  `cubeWeight` is a probability measure exactly then; for a bias outside `[0,1]` the
weights change sign, `independentSetMass` (which divides by the game's vertex count, not by the
total weight) is not a density at all, and blow-up density and mass decouple in both directions
(the instance `bias = -3` is worked out at `exists_copyCount`).  So no proportional copy count
works there.

That case does not need the weights at all.  Once the copy count may ignore them, the blow-up's
density is a free parameter, and only the combinatorics of the conflict table matters:

* `exists_selfConflict`: every BLC graph on a nonempty game has a vertex in no independent set.
  `TransitiveGame.Game.diagonal` puts the identity constraint on every self-edge, and the identity
  demands a coordinate held by both labels, so the all-false cloud label conflicts with itself.
  This is the paper's optional within-cloud Kneser edge.
* `exists_copyCount_singleVertex`: `N` copies of one vertex of the YES witness give blow-up
  density `N / (N + 1)`.  That clears any `a < 1` for large `N` and never exceeds a threshold
  `b ≥ 1`, so it settles both promises when the NO threshold is trivial, and the YES promise alone
  when the NO promise fails.
* `exists_copyCount_ballast`: otherwise `S` copies of a YES-witness vertex and `P` copies of the
  self-conflicting vertex pin the density to exactly `S / (S + P + 1)`, since no independent set
  can touch the ballast.  The two promises straddle the witness' mass, `a ≤ mass I₀ < b`, so the
  window `[a·D, b·D]` has length at least one for `D ≥ 1 / (b - a)` and contains `S = ⌈a·D⌉₊`.

The reduction chooses a bias in `[1/4, 1]`
(`UniqueGames.KMS.BiasedLongCodeReduction.gapReduces_of_biasedLongCode`), and the corollaries are
derived through `gapReduces_blcIndependentSet_gapIS_of_bias`, which uses the proportional count;
the three lemmas above give the general statement `gapReduces_blcIndependentSet_gapIS`, for every
bias.

## The transfer is false at density `1`

The transfer cannot be stated for every `0 ≤ a`, because in that form it is false:
`not_gapReduces_blcIndependentSet_gapIS_of_one_le` refutes it for every `1 ≤ a`.  `GapISYes a G`
asks for an independent set of size `a · G.n`, and a `BundledGraph` has a nonempty edge set, so no
independent set is everything and `GapISYes a` holds of no graph once `1 ≤ a`.  Meanwhile
`independentSetMass` normalizes by the game's vertex count and not by the total weight, and
`BLCGraph.bias` is an arbitrary real rather than a probability, so a single BLC vertex can carry
any mass: `unitBLC p`, the one-vertex, one-letter trivial game at bias `p`, has an independent set
of mass exactly `p` (`independentSetMass_unitBLC`).  The source promise is therefore satisfiable at
every threshold while the target promise is satisfiable at none.

So the transfer is stated with the extra hypothesis `a < 1`, which holds where it is applied
(`a = 1 - 1/√2 - 2δ`).

With it, `independentSetStatement_of_gap3Lin` derives the paper's Independent Set consequence from
the two hypotheses the paper assumes: `Gap3Lin` hardness and the Grassmann hypothesis
`GrassmannMain2`.
-/

namespace UniqueGames.KMS
open Hardness

open DKKMS
open OuterPoints

noncomputable section

/-! ## Numeric bounds on `1/√2`

The reduction's parameter window is pinned by where `1 - 1/√2 ≈ 0.293` sits relative to `1/4` and
`1/2`, so those two comparisons are isolated here. -/

theorem sqrt_two_pos' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt_two_lower : (1.4 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem sqrt_two_upper : Real.sqrt 2 < 1.5 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- `1 - 1/√2` is above `1/4`: the reduction's parameter window is nonempty. -/
theorem quarter_lt_one_sub_inv_sqrt_two : (1 : ℝ) / 4 < 1 - 1 / Real.sqrt 2 := by
  have h : 1 / Real.sqrt 2 < 3 / 4 := by
    rw [div_lt_iff₀ sqrt_two_pos']
    nlinarith [sqrt_two_lower]
  linarith

/-- `1 - 1/√2` is at most `1/2`; this is what bounds `δ` below `1/4` in the window. -/
theorem one_sub_inv_sqrt_two_le_half : 1 - 1 / Real.sqrt 2 ≤ (1 : ℝ) / 2 := by
  have h : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ sqrt_two_pos']
    nlinarith [sqrt_two_upper]
  linarith

/-! ## Monotonicity of the gap predicates

A larger YES threshold is a stronger promise, and a larger NO threshold is a weaker one, so both
predicates relax as the gap widens.  This is what lets a result proved at one `ε` be reported at
every larger `ε`. -/

theorem gapISYes_mono {α₁ α₂ : ℝ} (h : α₂ ≤ α₁) {G : BundledGraph}
    (hG : GapISYes α₁ G) : GapISYes α₂ G := by
  obtain ⟨S, hS, hcard⟩ := hG
  refine ⟨S, hS, le_trans ?_ hcard⟩
  have hn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right h hn

theorem gapISNo_mono {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) {G : BundledGraph}
    (hG : GapISNo β₁ G) : GapISNo β₂ G := by
  intro S hS
  refine le_trans (hG S hS) ?_
  have hn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_right h hn

/-- Relaxing both thresholds relaxes a `GapReduces` into the Independent Set promises. -/
theorem gapISHardness_mono {S : Type*} {srcYes srcNo : S → Prop} {α₁ α₂ β₁ β₂ : ℝ}
    (hα : α₂ ≤ α₁) (hβ : β₁ ≤ β₂) (h : GapISHardness srcYes srcNo α₁ β₁) :
    GapISHardness srcYes srcNo α₂ β₂ := by
  obtain ⟨f, hy, hn⟩ := h
  exact ⟨f, fun s hs => gapISYes_mono hα (hy s hs), fun s hs => gapISNo_mono hβ (hn s hs)⟩

/-! ## The transfer is false at density `1`: the source mass is not a density

`GapISYes α G` asks for an independent set of size at least `α * G.n`, and every
`UniqueGames.DKKMS.BundledGraph` carries at least one edge, so no independent set is all of
`Fin G.n`; hence `GapISYes α G` is unsatisfiable for every `G` as soon as `1 ≤ α`
(`not_gapISYes_of_one_le`).

On the source side, `independentSetMass` divides the summed `cubeWeight` by the game's vertex
count only; it is not normalized by the total weight, and `BLCGraph.bias` is an arbitrary real,
not a probability.  So the mass of a single BLC vertex is `bias ^ alphabetCard`, which takes every
real value: the one-vertex, one-letter trivial game at bias `p` has an independent set of mass
exactly `p` (`hasIndependentSetAt_unitBLC`).

Consequently `GapReduces (HasIndependentSetAt a) _ (GapISYes a) _` is false for every `1 ≤ a`
(`not_gapReduces_blcIndependentSet_gapIS_of_one_le`), which is why the transfer below assumes
`a < 1`.  Even for `bias ∈ [0,1]` the mass reaches `1` (at `bias = 1`), where the unweighted side
has no room left. -/

/-- No `BundledGraph` has an independent set of density `1`: its edge set is nonempty, so an edge
forbids the full vertex set.  Hence `GapISYes α` is unsatisfiable for `1 ≤ α`. -/
theorem not_gapISYes_of_one_le {α : ℝ} (hα : 1 ≤ α) (G : BundledGraph) : ¬ GapISYes α G := by
  classical
  rintro ⟨S, hS, hcard⟩
  obtain ⟨e, he⟩ := G.edges_nonempty
  have hn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hSle : S.card ≤ G.n := by simpa using S.card_le_univ
  have hge : (G.n : ℝ) ≤ (S.card : ℝ) := by nlinarith
  have hcardEq : S.card = G.n := le_antisymm hSle (by exact_mod_cast hge)
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcardEq)
  exact hS e he ⟨by simp [hSuniv], by simp [hSuniv]⟩

open BiasedLongCodeReduction in
/-- The one-game-vertex, one-letter BLC graph at a prescribed bias. -/
def unitBLC (p : ℝ) : BLCGraph :=
  ⟨TransitiveGame.trivialBundledGame, p⟩

@[simp] theorem unitBLC_vertexCard (p : ℝ) : (unitBLC p).game.vertexCard = 1 := rfl

@[simp] theorem unitBLC_alphabetCard (p : ℝ) : (unitBLC p).game.alphabetCard = 1 := rfl

@[simp] theorem unitBLC_quotientCard (p : ℝ) : (unitBLC p).game.quotientCard = 1 := rfl

/-- The single game vertex of `unitBLC`. -/
theorem unitBLC_vertex_subsingleton (p : ℝ) (x y : Fin (unitBLC p).game.vertexCard) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hcard : (unitBLC p).game.vertexCard = 1 := rfl
  exact Fin.ext (by omega)

/-- The single alphabet letter of `unitBLC`. -/
theorem unitBLC_letter_subsingleton (p : ℝ) (x y : Fin (unitBLC p).game.alphabetCard) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hcard : (unitBLC p).game.alphabetCard = 1 := rfl
  exact Fin.ext (by omega)

/-- The single quotient letter of `unitBLC`. -/
theorem unitBLC_quotient_subsingleton (p : ℝ) (x y : Fin (unitBLC p).game.quotientCard) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hcard : (unitBLC p).game.quotientCard = 1 := rfl
  exact Fin.ext (by omega)

open BiasedLongCodeReduction in
/-- The all-ones cloud label over the single game vertex of `unitBLC`. -/
def unitBLCVertex (p : ℝ) : BLCVertex (unitBLC p) :=
  ((0 : Fin 1), (fun _ => true : Boolean.BooleanCube 1))

open BiasedLongCodeReduction in
/-- The all-ones label is compatible with itself, so it is a one-element independent set. -/
theorem relationTableIndependentSet_unitBLC (p : ℝ) :
    relationTableIndependentSet (unitBLC p) {unitBLCVertex p} := by
  classical
  intro q q' hq hq' hmem
  have hq0 : q = unitBLCVertex p := Finset.mem_singleton.mp hq
  have hq0' : q' = unitBLCVertex p := Finset.mem_singleton.mp hq'
  subst hq0; subst hq0'
  obtain ⟨c, _, hnot⟩ := (mem_relationTable_iff _ _).1 hmem
  refine hnot ⟨(0 : Fin 1), rfl, (0 : Fin 1), rfl, ?_⟩
  cases c with
  | oneToOne σ => exact unitBLC_letter_subsingleton p _ _
  | twoToTwo π₁ π₂ => exact unitBLC_quotient_subsingleton p _ _

open BiasedLongCodeReduction in
/-- The single BLC vertex of `unitBLC p` has mass exactly `p`, for every real `p`. -/
theorem independentSetMass_unitBLC (p : ℝ) :
    independentSetMass (unitBLC p) {unitBLCVertex p} = p := by
  have hw : vertexWeight (unitBLC p) (unitBLCVertex p) = p := by
    unfold vertexWeight Boolean.MultilinearPoly.cubeWeight
    have hif : ∀ i : Fin (unitBLC p).game.alphabetCard,
        (if (unitBLCVertex p).2 i = true then (unitBLC p).bias else 1 - (unitBLC p).bias) = p := by
      intro _
      show (if true = true then p else 1 - p) = p
      simp
    rw [Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => hif i), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    show p ^ (1 : ℕ) = p
    exact pow_one p
  rw [independentSetMass, Finset.sum_singleton, hw]
  show p / ((1 : ℕ) : ℝ) = p
  norm_num

open BiasedLongCodeReduction in
/-- Every real is the mass of a BLC independent set: the source promise `HasIndependentSetAt a`
is satisfiable for every `a`, in particular for `a > 1`. -/
theorem hasIndependentSetAt_unitBLC (p : ℝ) : HasIndependentSetAt p (unitBLC p) :=
  ⟨{unitBLCVertex p}, relationTableIndependentSet_unitBLC p,
    le_of_eq (independentSetMass_unitBLC p).symm⟩

open BiasedLongCodeReduction in
/-- The transfer is false at density `1`.  For `1 ≤ a` there is no map at all: the source
promise is satisfied by `unitBLC a`, while the target promise `GapISYes a` holds of no graph. -/
theorem not_gapReduces_blcIndependentSet_gapIS_of_one_le {a b : ℝ} (ha : 1 ≤ a) :
    ¬ GapReduces (HasIndependentSetAt a) (HasNoIndependentSetAt b) (GapISYes a) (GapISNo b) := by
  rintro ⟨f, hyes, -⟩
  exact not_gapISYes_of_one_le ha _ (hyes _ (hasIndependentSetAt_unitBLC a))

/-! ## The blow-up graph

This is the graph the weighted BLC instance is unweighted into: `c z` copies of each BLC vertex
`z`, copies of `z` and `z'` joined exactly when `(z, z')` is in the conflict table, plus one extra
self-looped vertex so that the edge set is nonempty (as `UniqueGames.DKKMS.BundledGraph` demands) and so that
`GapISYes 1` stays unsatisfiable, as it must.

The construction is stated for an *arbitrary* copy-count function `c`, and the two directions of
the independent-set correspondence are proved for an arbitrary `c`.  Which `c` makes the *density*
arithmetic come out — the one place where the biased weights, and the irrationality of the bias,
enter — is isolated as `exists_copyCount`. -/

section Blowup

open BiasedLongCodeReduction
open scoped Classical

variable (H : BLCGraph) (c : BLCVertex H → ℕ)

/-- The vertices of the blow-up other than the extra self-looped one: `c z` copies of `z`. -/
abbrev CopyVertex : Type := Σ z : BLCVertex H, Fin (c z)

/-- The number of copies. -/
def copyCard : ℕ := ∑ z, c z

theorem card_copyVertex : Fintype.card (CopyVertex H c) = copyCard H c := by
  unfold copyCard
  simp

/-- The copies, enumerated. -/
def copyEquiv : CopyVertex H c ≃ Fin (copyCard H c) :=
  Fintype.equivFinOfCardEq (card_copyVertex H c)

/-- A copy, as a vertex of the blow-up; the extra self-looped vertex is `Fin.last`. -/
def copyEmbed (x : CopyVertex H c) : Fin (copyCard H c + 1) :=
  (copyEquiv H c x).castSucc

theorem copyEmbed_injective : Function.Injective (copyEmbed H c) := by
  intro x y hxy
  exact (copyEquiv H c).injective (Fin.castSucc_injective _ hxy)

theorem copyEmbed_ne_last (x : CopyVertex H c) : copyEmbed H c x ≠ Fin.last _ :=
  (Fin.castSucc_lt_last _).ne

/-- **The blow-up graph**: `c z` copies of the BLC vertex `z`, joined across conflicting pairs,
together with one extra self-looped vertex. -/
def blowup : BundledGraph where
  n := copyCard H c + 1
  edges :=
    insert (Fin.last (copyCard H c), Fin.last (copyCard H c))
      ((Finset.univ.filter
        (fun q : CopyVertex H c × CopyVertex H c => conflict H q.1.1 q.2.1)).image
          (fun q => (copyEmbed H c q.1, copyEmbed H c q.2)))
  edges_nonempty := ⟨_, Finset.mem_insert_self _ _⟩

@[simp] theorem blowup_n : (blowup H c).n = copyCard H c + 1 := rfl

theorem last_mem_blowup_edges :
    (Fin.last (copyCard H c), Fin.last (copyCard H c)) ∈ (blowup H c).edges :=
  Finset.mem_insert_self _ _

theorem conflict_mem_blowup_edges {x y : CopyVertex H c} (h : conflict H x.1 y.1) :
    (copyEmbed H c x, copyEmbed H c y) ∈ (blowup H c).edges :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), by simpa using h, rfl⟩)

/-- The extra vertex is in no independent set: it carries a self-loop. -/
theorem last_notMem_of_isIndependent {S : Finset (Fin (blowup H c).n)}
    (hS : IsIndependent (blowup H c) S) : Fin.last (copyCard H c) ∉ S := by
  intro hmem
  exact hS _ (last_mem_blowup_edges H c) ⟨hmem, hmem⟩

/-! ### From an independent set of `H` to one of the blow-up -/

/-- All copies of the BLC vertices in `I`. -/
def copySet (I : Finset (BLCVertex H)) : Finset (Fin (copyCard H c + 1)) :=
  (I.sigma (fun z => (Finset.univ : Finset (Fin (c z))))).image (copyEmbed H c)

theorem mem_copySet_iff (I : Finset (BLCVertex H)) (v : Fin (copyCard H c + 1)) :
    v ∈ copySet H c I ↔ ∃ x : CopyVertex H c, x.1 ∈ I ∧ copyEmbed H c x = v := by
  constructor
  · intro hv
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
    exact ⟨x, (Finset.mem_sigma.mp hx).1, hxv⟩
  · rintro ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sigma.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩

theorem card_copySet (I : Finset (BLCVertex H)) :
    (copySet H c I).card = ∑ z ∈ I, c z := by
  rw [copySet, Finset.card_image_of_injective _ (copyEmbed_injective H c), Finset.card_sigma]
  simp

theorem isIndependent_copySet {I : Finset (BLCVertex H)}
    (hI : relationTableIndependentSet H I) : IsIndependent (blowup H c) (copySet H c I) := by
  rintro e he ⟨h1, h2⟩
  rcases Finset.mem_insert.mp he with hlast | himg
  · obtain ⟨x, -, hx⟩ := (mem_copySet_iff H c I e.1).1 h1
    exact copyEmbed_ne_last H c x (by rw [hx, hlast])
  · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp himg
    have hconf : conflict H q.1.1 q.2.1 := by simpa using (Finset.mem_filter.mp hq).2
    obtain ⟨x, hxI, hx⟩ := (mem_copySet_iff H c I e.1).1 h1
    obtain ⟨y, hyI, hy⟩ := (mem_copySet_iff H c I e.2).1 h2
    have hx' : x = q.1 :=
      copyEmbed_injective H c (by rw [hx, ← hqe])
    have hy' : y = q.2 :=
      copyEmbed_injective H c (by rw [hy, ← hqe])
    subst hx'; subst hy'
    exact hI hxI hyI ((mem_relationTable_iff H (q.1.1, q.2.1)).2 hconf)

/-! ### From an independent set of the blow-up back to one of `H` -/

/-- The BLC vertices at least one of whose copies lies in `S`. -/
def projSet (S : Finset (Fin (copyCard H c + 1))) : Finset (BLCVertex H) :=
  Finset.univ.filter (fun z => ∃ i : Fin (c z), copyEmbed H c ⟨z, i⟩ ∈ S)

theorem mem_projSet_iff (S : Finset (Fin (copyCard H c + 1))) (z : BLCVertex H) :
    z ∈ projSet H c S ↔ ∃ i : Fin (c z), copyEmbed H c ⟨z, i⟩ ∈ S := by
  simp [projSet]

theorem relationTableIndependentSet_projSet {S : Finset (Fin (copyCard H c + 1))}
    (hS : IsIndependent (blowup H c) S) :
    relationTableIndependentSet H (projSet H c S) := by
  intro z z' hz hz' htab
  obtain ⟨i, hi⟩ := (mem_projSet_iff H c S z).1 hz
  obtain ⟨j, hj⟩ := (mem_projSet_iff H c S z').1 hz'
  have hconf : conflict H z z' := (mem_relationTable_iff H (z, z')).1 htab
  exact hS _ (conflict_mem_blowup_edges H c (x := ⟨z, i⟩) (y := ⟨z', j⟩) hconf) ⟨hi, hj⟩

theorem subset_copySet_projSet {S : Finset (Fin (copyCard H c + 1))}
    (hS : IsIndependent (blowup H c) S) : S ⊆ copySet H c (projSet H c S) := by
  intro v hv
  have hvlast : v ≠ Fin.last (copyCard H c) := by
    rintro rfl
    exact last_notMem_of_isIndependent H c hS hv
  obtain ⟨w, hw⟩ := Fin.exists_castSucc_eq.mpr hvlast
  set x : CopyVertex H c := (copyEquiv H c).symm w with hxdef
  have hx : copyEmbed H c x = v := by
    rw [copyEmbed, hxdef, Equiv.apply_symm_apply, hw]
  refine (mem_copySet_iff H c _ v).2 ⟨x, ?_, hx⟩
  refine (mem_projSet_iff H c S x.1).2 ⟨x.2, ?_⟩
  have hmem : copyEmbed H c x ∈ S := by rw [hx]; exact hv
  exact hmem

theorem card_le_of_isIndependent {S : Finset (Fin (copyCard H c + 1))}
    (hS : IsIndependent (blowup H c) S) : S.card ≤ ∑ z ∈ projSet H c S, c z := by
  calc S.card ≤ (copySet H c (projSet H c S)).card :=
        Finset.card_le_card (subset_copySet_projSet H c hS)
    _ = ∑ z ∈ projSet H c S, c z := card_copySet H c _

/-! ### The two gap promises for the blow-up -/

theorem gapISYes_blowup {a : ℝ} {I : Finset (BLCVertex H)}
    (hI : relationTableIndependentSet H I)
    (hcard : a * ((copyCard H c : ℝ) + 1) ≤ ∑ z ∈ I, (c z : ℝ)) :
    GapISYes a (blowup H c) := by
  refine ⟨copySet H c I, isIndependent_copySet H c hI, ?_⟩
  have hcard' : ((copySet H c I).card : ℝ) = ∑ z ∈ I, (c z : ℝ) := by
    rw [card_copySet]
    push_cast
    ring
  simp only [blowup_n, hcard']
  push_cast
  linarith [hcard]

theorem gapISNo_blowup {b : ℝ}
    (hb : ∀ I : Finset (BLCVertex H), relationTableIndependentSet H I →
      (∑ z ∈ I, (c z : ℝ)) ≤ b * ((copyCard H c : ℝ) + 1)) :
    GapISNo b (blowup H c) := by
  intro S hS
  have h1 : (S.card : ℝ) ≤ ((∑ z ∈ projSet H c S, c z : ℕ) : ℝ) := by
    exact_mod_cast card_le_of_isIndependent H c hS
  have h2 := hb _ (relationTableIndependentSet_projSet H c hS)
  simp only [blowup_n]
  push_cast at h1 h2 ⊢
  exact h1.trans h2

end Blowup

/-! ## Choosing the copy counts, when the bias is a probability

The weighted mass is a *density* exactly when `cubeWeight` is a probability measure, i.e. when
`0 ≤ H.bias ≤ 1`: then the weights are nonnegative and, over the whole BLC vertex set, sum to the
game's vertex count `N`.  That is what makes the copy counts `⌈K · w z⌉` reproduce the mass as an
unweighted density, and the whole of this section assumes it.  (For a bias outside `[0,1]` the
mass is not a density; see the discussion at `exists_copyCount`.) -/

section CopyCount

open BiasedLongCodeReduction
open scoped Classical

variable (H : BLCGraph)

theorem vertexWeight_nonneg (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1) (z : BLCVertex H) :
    0 ≤ vertexWeight H z :=
  Boolean.MultilinearPoly.cubeWeight_nonneg _ hp0 hp1 _

/-- The BLC weights sum to the game's vertex count: one unit of mass per game vertex. -/
theorem sum_vertexWeight : ∑ z : BLCVertex H, vertexWeight H z = (H.game.vertexCard : ℝ) := by
  have h : ∑ z : Fin H.game.vertexCard × Boolean.BooleanCube H.game.alphabetCard,
      Boolean.MultilinearPoly.cubeWeight H.game.alphabetCard H.bias z.2
        = (H.game.vertexCard : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [Boolean.MultilinearPoly.sum_cubeWeight_eq_one]
  exact h

theorem sum_vertexWeight_compl (I : Finset (BLCVertex H)) :
    ∑ z ∈ Iᶜ, vertexWeight H z
      = (H.game.vertexCard : ℝ) - ∑ z ∈ I, vertexWeight H z := by
  have h := Finset.sum_add_sum_compl I (fun z => vertexWeight H z)
  rw [sum_vertexWeight] at h
  linarith

/-- A mass bound is a bound on the summed weights: the YES direction. -/
theorem le_sum_vertexWeight_of_le_mass {a : ℝ} {I : Finset (BLCVertex H)}
    (hN : 0 < H.game.vertexCard) (h : a ≤ independentSetMass H I) :
    a * (H.game.vertexCard : ℝ) ≤ ∑ z ∈ I, vertexWeight H z := by
  have hNpos : (0 : ℝ) < (H.game.vertexCard : ℝ) := by exact_mod_cast hN
  rw [independentSetMass, le_div_iff₀ hNpos] at h
  exact h

/-- A mass bound is a bound on the summed weights: the NO direction. -/
theorem sum_vertexWeight_lt_of_mass_lt {b : ℝ} {I : Finset (BLCVertex H)}
    (hN : 0 < H.game.vertexCard) (h : independentSetMass H I < b) :
    ∑ z ∈ I, vertexWeight H z < b * (H.game.vertexCard : ℝ) := by
  have hNpos : (0 : ℝ) < (H.game.vertexCard : ℝ) := by exact_mod_cast hN
  rw [independentSetMass, div_lt_iff₀ hNpos] at h
  exact h

/-! ### The copy count -/

/-- The copy count of the blow-up: `⌈K · w z⌉ + T` copies of the vertices of the chosen
independent set `I`, and `⌊K · w z⌋` copies of every other vertex. -/
def blowupCount (I : Finset (BLCVertex H)) (K T : ℕ) (z : BLCVertex H) : ℕ :=
  if z ∈ I then ⌈(K : ℝ) * vertexWeight H z⌉₊ + T else ⌊(K : ℝ) * vertexWeight H z⌋₊

theorem le_blowupCount_of_mem {I : Finset (BLCVertex H)} {K T : ℕ} {z : BLCVertex H}
    (hz : z ∈ I) :
    (K : ℝ) * vertexWeight H z + T ≤ (blowupCount H I K T z : ℝ) := by
  have h : ((⌈(K : ℝ) * vertexWeight H z⌉₊ : ℕ) : ℝ) ≥ (K : ℝ) * vertexWeight H z :=
    Nat.le_ceil _
  simp only [blowupCount, hz, ↓reduceIte, Nat.cast_add]
  linarith

theorem blowupCount_le_of_notMem (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    {I : Finset (BLCVertex H)} {K T : ℕ} {z : BLCVertex H} (hz : z ∉ I) :
    (blowupCount H I K T z : ℝ) ≤ (K : ℝ) * vertexWeight H z := by
  have hw : 0 ≤ (K : ℝ) * vertexWeight H z :=
    mul_nonneg (Nat.cast_nonneg _) (vertexWeight_nonneg H hp0 hp1 z)
  simp only [blowupCount, hz, ↓reduceIte]
  exact Nat.floor_le hw

theorem sub_one_le_blowupCount (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    (I : Finset (BLCVertex H)) (K T : ℕ) (z : BLCVertex H) :
    (K : ℝ) * vertexWeight H z - 1 ≤ (blowupCount H I K T z : ℝ) := by
  by_cases hz : z ∈ I
  · have h := le_blowupCount_of_mem H (I := I) (K := K) (T := T) hz
    have : (0 : ℝ) ≤ (T : ℕ) := Nat.cast_nonneg _
    linarith
  · have hw : 0 ≤ (K : ℝ) * vertexWeight H z :=
      mul_nonneg (Nat.cast_nonneg _) (vertexWeight_nonneg H hp0 hp1 z)
    have h : (K : ℝ) * vertexWeight H z < (⌊(K : ℝ) * vertexWeight H z⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    simp only [blowupCount, hz, ↓reduceIte]
    linarith

theorem blowupCount_le (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    (I : Finset (BLCVertex H)) (K T : ℕ) (z : BLCVertex H) :
    (blowupCount H I K T z : ℝ) ≤ (K : ℝ) * vertexWeight H z + (1 + T) := by
  have hw : 0 ≤ (K : ℝ) * vertexWeight H z :=
    mul_nonneg (Nat.cast_nonneg _) (vertexWeight_nonneg H hp0 hp1 z)
  by_cases hz : z ∈ I
  · have h : (⌈(K : ℝ) * vertexWeight H z⌉₊ : ℝ) < (K : ℝ) * vertexWeight H z + 1 :=
      Nat.ceil_lt_add_one hw
    simp only [blowupCount, hz, ↓reduceIte, Nat.cast_add]
    linarith
  · have h : (⌊(K : ℝ) * vertexWeight H z⌋₊ : ℝ) ≤ (K : ℝ) * vertexWeight H z :=
      Nat.floor_le hw
    have : (0 : ℝ) ≤ (T : ℕ) := Nat.cast_nonneg _
    simp only [blowupCount, hz, ↓reduceIte]
    linarith

/-! ### The three sums -/

theorem sum_blowupCount_mem_ge (I : Finset (BLCVertex H)) (K T : ℕ) :
    (K : ℝ) * (∑ z ∈ I, vertexWeight H z) + (T : ℝ) * (I.card : ℝ)
      ≤ ∑ z ∈ I, (blowupCount H I K T z : ℝ) := by
  have h : ∀ z ∈ I, (K : ℝ) * vertexWeight H z + T ≤ (blowupCount H I K T z : ℝ) :=
    fun z hz => le_blowupCount_of_mem H hz
  calc (K : ℝ) * (∑ z ∈ I, vertexWeight H z) + (T : ℝ) * (I.card : ℝ)
      = ∑ z ∈ I, ((K : ℝ) * vertexWeight H z + T) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ z ∈ I, (blowupCount H I K T z : ℝ) := Finset.sum_le_sum h

theorem sum_blowupCount_compl_le (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    (I : Finset (BLCVertex H)) (K T : ℕ) :
    ∑ z ∈ Iᶜ, (blowupCount H I K T z : ℝ)
      ≤ (K : ℝ) * ((H.game.vertexCard : ℝ) - ∑ z ∈ I, vertexWeight H z) := by
  have h : ∀ z ∈ Iᶜ, (blowupCount H I K T z : ℝ) ≤ (K : ℝ) * vertexWeight H z := by
    intro z hz
    exact blowupCount_le_of_notMem H hp0 hp1 (Finset.mem_compl.mp hz)
  calc ∑ z ∈ Iᶜ, (blowupCount H I K T z : ℝ)
      ≤ ∑ z ∈ Iᶜ, (K : ℝ) * vertexWeight H z := Finset.sum_le_sum h
    _ = (K : ℝ) * ∑ z ∈ Iᶜ, vertexWeight H z := by rw [Finset.mul_sum]
    _ = _ := by rw [sum_vertexWeight_compl]

theorem copyCard_eq_add (I : Finset (BLCVertex H)) (K T : ℕ) :
    ((copyCard H (blowupCount H I K T) : ℕ) : ℝ)
      = (∑ z ∈ I, (blowupCount H I K T z : ℝ)) + ∑ z ∈ Iᶜ, (blowupCount H I K T z : ℝ) := by
  have h := Finset.sum_add_sum_compl I (fun z => (blowupCount H I K T z : ℝ))
  rw [copyCard]
  push_cast
  linarith

theorem copyCard_ge (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1) (I : Finset (BLCVertex H)) (K T : ℕ) :
    (K : ℝ) * (H.game.vertexCard : ℝ) - (Fintype.card (BLCVertex H) : ℝ)
      ≤ ((copyCard H (blowupCount H I K T) : ℕ) : ℝ) := by
  have h : ∀ z ∈ (Finset.univ : Finset (BLCVertex H)),
      (K : ℝ) * vertexWeight H z - 1 ≤ (blowupCount H I K T z : ℝ) :=
    fun z _ => sub_one_le_blowupCount H hp0 hp1 I K T z
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vertexWeight] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
  rw [copyCard]
  push_cast
  exact hsum

theorem sum_blowupCount_le (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    (I J : Finset (BLCVertex H)) (K T : ℕ) :
    ∑ z ∈ J, (blowupCount H I K T z : ℝ)
      ≤ (K : ℝ) * (∑ z ∈ J, vertexWeight H z)
        + (1 + T) * (Fintype.card (BLCVertex H) : ℝ) := by
  have h : ∀ z ∈ J, (blowupCount H I K T z : ℝ) ≤ (K : ℝ) * vertexWeight H z + (1 + T) :=
    fun z _ => blowupCount_le H hp0 hp1 I K T z
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (J.card : ℝ) ≤ (Fintype.card (BLCVertex H) : ℝ) := by
    exact_mod_cast Finset.card_le_univ J
  have hT : (0 : ℝ) ≤ 1 + (T : ℝ) := by positivity
  nlinarith [hsum, mul_le_mul_of_nonneg_left hcard hT]

/-! ### The two arithmetic steps

`a < 1` is used in the YES step and nowhere else; the NO step is where the scale `K` has to be
large, which is possible because the source's NO promise is a *strict* inequality. -/

/-- The YES inequality `a · n ≤ M`, in the form `a · (M + R + 1) ≤ M`. -/
theorem copyCount_yes_arith {a K N S T R M : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hK : 0 ≤ K) (hS : a * N ≤ S) (hT : a ≤ (1 - a) * T)
    (hR : R ≤ K * (N - S)) (hM : K * S + T ≤ M) : a * (M + R + 1) ≤ M := by
  have h1 : a * R ≤ a * (K * (N - S)) := mul_le_mul_of_nonneg_left hR ha
  have h2 : 0 ≤ K * (S - a * N) := mul_nonneg hK (by linarith)
  have h3 : (1 - a) * (K * S + T) ≤ (1 - a) * M := mul_le_mul_of_nonneg_left hM (by linarith)
  nlinarith [h1, h2, h3]

/-- The NO inequality `C ≤ b · n`, once the scale `K` is large enough to swallow the rounding. -/
theorem copyCount_no_arith {b K N m V T C n : ℝ} (hb : 0 ≤ b)
    (hC : C ≤ K * m + (1 + T) * V) (hn : K * N - V ≤ n)
    (hKbig : (1 + T + b) * V ≤ K * (b * N - m)) : C ≤ b * n := by
  have h := mul_le_mul_of_nonneg_left hn hb
  nlinarith [h, hC, hKbig]

/-! ### The two clauses -/

theorem copyCount_yes (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    {I : Finset (BLCVertex H)} (hcard : 1 ≤ (I.card : ℝ))
    (hS : a * (H.game.vertexCard : ℝ) ≤ ∑ z ∈ I, vertexWeight H z)
    {T : ℕ} (hT : a ≤ (1 - a) * T) (K : ℕ) :
    a * ((copyCard H (blowupCount H I K T) : ℝ) + 1)
      ≤ ∑ z ∈ I, (blowupCount H I K T z : ℝ) := by
  have hcopy := copyCard_eq_add H I K T
  have hmem := sum_blowupCount_mem_ge H I K T
  have hcompl := sum_blowupCount_compl_le H hp0 hp1 I K T
  have hTnn : (0 : ℝ) ≤ (T : ℕ) := Nat.cast_nonneg _
  have hTcard : (T : ℝ) * 1 ≤ (T : ℝ) * (I.card : ℝ) := mul_le_mul_of_nonneg_left hcard hTnn
  have hM : (K : ℝ) * (∑ z ∈ I, vertexWeight H z) + T
      ≤ ∑ z ∈ I, (blowupCount H I K T z : ℝ) := by linarith
  rw [hcopy]
  exact copyCount_yes_arith ha ha1 (Nat.cast_nonneg K) hS hT hcompl hM

theorem copyCount_no (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1) {b m : ℝ} (hb : 0 ≤ b)
    (I : Finset (BLCVertex H)) {K T : ℕ}
    (hm : ∀ J : Finset (BLCVertex H), relationTableIndependentSet H J →
      ∑ z ∈ J, vertexWeight H z ≤ m)
    (hKbig : (1 + T + b) * (Fintype.card (BLCVertex H) : ℝ)
      ≤ (K : ℝ) * (b * (H.game.vertexCard : ℝ) - m)) :
    ∀ J : Finset (BLCVertex H), relationTableIndependentSet H J →
      ∑ z ∈ J, (blowupCount H I K T z : ℝ)
        ≤ b * ((copyCard H (blowupCount H I K T) : ℝ) + 1) := by
  intro J hJ
  have hsum := sum_blowupCount_le H hp0 hp1 I J K T
  have hmJ : (K : ℝ) * (∑ z ∈ J, vertexWeight H z) ≤ (K : ℝ) * m :=
    mul_le_mul_of_nonneg_left (hm J hJ) (Nat.cast_nonneg _)
  have hC : ∑ z ∈ J, (blowupCount H I K T z : ℝ)
      ≤ (K : ℝ) * m + (1 + T) * (Fintype.card (BLCVertex H) : ℝ) := by linarith
  have hn := copyCard_ge H hp0 hp1 I K T
  refine copyCount_no_arith hb hC ?_ hKbig
  linarith

/-! ### Assembling the copy count -/

theorem relationTableIndependentSet_empty : relationTableIndependentSet H ∅ := by
  intro p q hp _
  simp at hp

theorem independentSetMass_empty : independentSetMass H ∅ = 0 := by
  simp [independentSetMass]

/-- The degenerate copy count: no copies at all.  It witnesses the statement whenever the YES
promise forces `a ≤ 0` — in particular when the YES promise fails outright. -/
theorem exists_copyCount_zero {a b : ℝ} (hb : 0 ≤ b)
    (hdeg : HasIndependentSetAt a H → a ≤ 0) :
    ∃ c : BLCVertex H → ℕ,
      (HasIndependentSetAt a H → ∃ I : Finset (BLCVertex H),
          relationTableIndependentSet H I ∧
            a * ((copyCard H c : ℝ) + 1) ≤ ∑ z ∈ I, (c z : ℝ)) ∧
      (HasNoIndependentSetAt b H → ∀ I : Finset (BLCVertex H),
          relationTableIndependentSet H I →
            (∑ z ∈ I, (c z : ℝ)) ≤ b * ((copyCard H c : ℝ) + 1)) := by
  have h0 : copyCard H (fun _ => 0) = 0 := by simp [copyCard]
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro hyes
    refine ⟨∅, relationTableIndependentSet_empty H, ?_⟩
    rw [h0]
    simpa using hdeg hyes
  · intro _ I _
    rw [h0]
    simpa using hb

/-- **The empty cloud label conflicts with itself.**

`TransitiveGame.Game.diagonal` puts the identity constraint on every self-edge — this is the
paper's optional within-cloud Kneser edge — and `cloudCompatible` at the identity asks for a
coordinate held by *both* labels.  The all-false label holds none, so it is incompatible with
itself.

Such a vertex lies in no independent set whatever, which makes it usable as **ballast**: copies of
it inflate the blow-up without enlarging any independent set.  This is the one structural fact
that lets the copy count be built without looking at the weights at all. -/
theorem exists_selfConflict (hN : 0 < H.game.vertexCard) :
    ∃ u : BLCVertex H, (u, u) ∈ relationTable H := by
  refine ⟨(⟨0, hN⟩, fun _ => false), ?_⟩
  rw [mem_relationTable_iff]
  refine ⟨.oneToOne 1, H.game.game.diagonal _, ?_⟩
  rintro ⟨i, hi, -⟩
  exact absurd hi (by simp)

/-- A vertex carrying a self-conflict belongs to no independent set. -/
theorem not_mem_of_selfConflict {u : BLCVertex H} (hu : (u, u) ∈ relationTable H)
    {I : Finset (BLCVertex H)} (hI : relationTableIndependentSet H I) : u ∉ I :=
  fun h => hI h h hu

/-- The single-vertex copy count: `N` copies of one vertex `z₀` of a witnessing independent set,
and none of anything else.

Its blow-up is a graph on `N + 1` vertices — the `N` mutually non-adjacent copies of `z₀`, plus
the extra self-looped vertex — so its largest independent set has density `N / (N + 1)`.  That is
at least `a` once `N ≥ a / (1 - a)`, which is the only place `a < 1` is used, and it is at most
`b` as soon as `1 ≤ b`.

Note this count says nothing about the weights, and so needs no hypothesis on the bias.  It
therefore settles both promises whenever the NO threshold is trivial, and the YES promise alone
whenever the NO promise fails; the hypothesis is stated in the weak form
`HasNoIndependentSetAt b H → 1 ≤ b` so that one lemma covers both. -/
theorem exists_copyCount_singleVertex {a b : ℝ} (ha1 : a < 1) (hb : 0 ≤ b)
    (hbig : HasNoIndependentSetAt b H → 1 ≤ b) :
    ∃ c : BLCVertex H → ℕ,
      (HasIndependentSetAt a H → ∃ I : Finset (BLCVertex H),
          relationTableIndependentSet H I ∧
            a * ((copyCard H c : ℝ) + 1) ≤ ∑ z ∈ I, (c z : ℝ)) ∧
      (HasNoIndependentSetAt b H → ∀ I : Finset (BLCVertex H),
          relationTableIndependentSet H I →
            (∑ z ∈ I, (c z : ℝ)) ≤ b * ((copyCard H c : ℝ) + 1)) := by
  classical
  by_cases hyes : HasIndependentSetAt a H
  swap
  · exact exists_copyCount_zero H hb (fun h => absurd h hyes)
  by_cases hapos : 0 < a
  swap
  · exact exists_copyCount_zero H hb (fun _ => not_lt.1 hapos)
  obtain ⟨I₀, hI₀, hmass⟩ := hyes
  -- the witness is nonempty: the empty set has mass `0`, which is below `a`
  have hne : I₀.Nonempty := by
    rcases I₀.eq_empty_or_nonempty with rfl | h
    · rw [independentSetMass_empty] at hmass; linarith
    · exact h
  obtain ⟨z₀, hz₀⟩ := hne
  -- `N` copies of `z₀`, taken large enough that `N / (N + 1) ≥ a`
  obtain ⟨N, hNge⟩ := exists_nat_ge (a / (1 - a))
  have hN : a * ((N : ℝ) + 1) ≤ (N : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - a)] at hNge
    nlinarith
  have hcard : copyCard H (fun z => if z = z₀ then N else 0) = N := by
    simp [copyCard]
  refine ⟨fun z => if z = z₀ then N else 0, ?_, ?_⟩
  · intro _
    refine ⟨{z₀}, ?_, ?_⟩
    · intro p q hp hq
      rw [Finset.mem_singleton] at hp hq
      subst hp; subst hq
      exact hI₀ hz₀ hz₀
    · rw [hcard]
      simpa using hN
  · intro hno I hI
    have hbone : (1 : ℝ) ≤ b := hbig hno
    have hsum : ∑ z ∈ I, ((if z = z₀ then N else 0 : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      rw [Finset.sum_ite_eq' I z₀ (fun _ => (N : ℝ))]
      split <;> simp
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    rw [hcard]
    nlinarith

/-- **The ballast copy count**, which needs no hypothesis on the bias at all.

When the weights are useless — outside `[0,1]` the mass is not a density — the count can be built
from the *combinatorics* instead.  `exists_selfConflict` supplies a vertex `u` lying in no
independent set, so `P` copies of `u` inflate the blow-up without enlarging any independent set,
while `S` copies of a single vertex `z₀` of the YES witness supply one large independent set.
Every independent set of the blow-up then meets at most the `S` copies of `z₀`, out of
`D = S + P + 1` vertices, so the blow-up's density is pinned to exactly `S / D` — with `S` and `D`
free.

Both promises therefore reduce to finding integers `a·D ≤ S ≤ b·D` with `S < D`.  The two
promises give `a ≤ independentSetMass H I₀ < b`, so the window `[a·D, b·D]` has length
`(b - a)·D ≥ 1` once `D ≥ 1 / (b - a)`, and then it contains `S = ⌈a·D⌉₊`; `b < 1` gives
`S ≤ b·D < D`. -/
theorem exists_copyCount_ballast {a b : ℝ} (hapos : 0 < a) (hb1 : b < 1)
    (hyes : HasIndependentSetAt a H) (hno : HasNoIndependentSetAt b H) :
    ∃ c : BLCVertex H → ℕ,
      (HasIndependentSetAt a H → ∃ I : Finset (BLCVertex H),
          relationTableIndependentSet H I ∧
            a * ((copyCard H c : ℝ) + 1) ≤ ∑ z ∈ I, (c z : ℝ)) ∧
      (HasNoIndependentSetAt b H → ∀ I : Finset (BLCVertex H),
          relationTableIndependentSet H I →
            (∑ z ∈ I, (c z : ℝ)) ≤ b * ((copyCard H c : ℝ) + 1)) := by
  classical
  obtain ⟨I₀, hI₀, hmass⟩ := hyes
  -- the two promises straddle the witness' mass, so the window is nonempty
  have hab : a < b := lt_of_le_of_lt hmass (hno I₀ hI₀)
  -- the game has a vertex, else every mass is `0`
  have hN : 0 < H.game.vertexCard := by
    rcases Nat.eq_zero_or_pos H.game.vertexCard with h0 | h
    · exfalso
      have hzero : independentSetMass H I₀ = 0 := by simp [independentSetMass, h0]
      rw [hzero] at hmass
      linarith
    · exact h
  obtain ⟨u, hu⟩ := exists_selfConflict H hN
  -- the witness is nonempty, since the empty set has mass `0`
  have hne : I₀.Nonempty := by
    rcases I₀.eq_empty_or_nonempty with rfl | h
    · rw [independentSetMass_empty] at hmass; linarith
    · exact h
  obtain ⟨z₀, hz₀⟩ := hne
  have hz₀u : z₀ ≠ u := fun h => hI₀ hz₀ hz₀ (h ▸ hu)
  -- `D` large enough that the window `[a·D, b·D]` has length at least one
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (1 / (b - a))
  obtain ⟨D, hDpos, hDge⟩ : ∃ D : ℕ, 0 < (D : ℝ) ∧ 1 / (b - a) ≤ (D : ℝ) :=
    ⟨D₀ + 1, by positivity, by push_cast; linarith⟩
  have hwin : 1 ≤ (b - a) * (D : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < b - a)] at hDge
    linarith
  -- the integer in the window
  have haD : (0 : ℝ) ≤ a * (D : ℝ) := by positivity
  have hSge : a * (D : ℝ) ≤ ((⌈a * (D : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hSlt : ((⌈a * (D : ℝ)⌉₊ : ℕ) : ℝ) < a * (D : ℝ) + 1 := Nat.ceil_lt_add_one haD
  have hSle : ((⌈a * (D : ℝ)⌉₊ : ℕ) : ℝ) ≤ b * (D : ℝ) := by nlinarith
  have hSltD : ⌈a * (D : ℝ)⌉₊ < D := by
    have h : ((⌈a * (D : ℝ)⌉₊ : ℕ) : ℝ) < (D : ℝ) := by nlinarith
    exact_mod_cast h
  set S : ℕ := ⌈a * (D : ℝ)⌉₊ with hSdef
  set P : ℕ := D - S - 1 with hPdef
  have hsum : S + P + 1 = D := by omega
  have hDeq : (S : ℝ) + (P : ℝ) + 1 = (D : ℝ) := by exact_mod_cast congrArg Nat.cast hsum
  -- the count: `S` copies of `z₀`, `P` copies of the ballast vertex `u`, nothing else
  set c : BLCVertex H → ℕ := fun z => if z = z₀ then S else if z = u then P else 0 with hcdef
  have hsplit : ∀ z, (c z : ℝ)
      = ((if z = z₀ then S else 0 : ℕ) : ℝ) + ((if z = u then P else 0 : ℕ) : ℝ) := by
    intro z
    by_cases h1 : z = z₀
    · subst h1; simp [hcdef, hz₀u]
    · by_cases h2 : z = u <;> simp [hcdef, h1, h2, Ne.symm hz₀u]
  have hcard : ((copyCard H c : ℕ) : ℝ) = (S : ℝ) + (P : ℝ) := by
    rw [copyCard]
    push_cast
    simp only [hsplit, Finset.sum_add_distrib]
    simp
  refine ⟨c, ?_, ?_⟩
  · intro _
    refine ⟨{z₀}, ?_, ?_⟩
    · intro p q hp hq
      rw [Finset.mem_singleton] at hp hq
      subst hp; subst hq
      exact hI₀ hz₀ hz₀
    · rw [hcard, Finset.sum_singleton]
      have hcz₀ : (c z₀ : ℝ) = (S : ℝ) := by simp [hcdef]
      rw [hcz₀, hDeq]
      nlinarith
  · intro hno' I hI
    -- the ballast vertex is in no independent set, so `I` sees only the copies of `z₀`
    have huI : u ∉ I := not_mem_of_selfConflict H hu hI
    have hIle : ∑ z ∈ I, (c z : ℝ) ≤ (S : ℝ) := by
      simp only [hsplit, Finset.sum_add_distrib]
      push_cast
      rw [Finset.sum_ite_eq' I z₀ (fun _ => ((S : ℕ) : ℝ)),
        Finset.sum_ite_eq' I u (fun _ => ((P : ℕ) : ℝ))]
      have hSnn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
      simp only [huI, ite_false, add_zero]
      split <;> simp [hSnn]
    rw [hcard, hDeq]
    linarith

/-- **The copy count exists when the bias is a probability.**  This is the mathematical heart of
the unweighting: `⌈K · w z⌉ + T` copies inside a witnessing independent set and `⌊K · w z⌋`
elsewhere reproduce the weighted mass as an unweighted density.  `T` pays for the extra
self-looped vertex on the YES side (this is where `a < 1` is used), and `K` is taken large on the
NO side, which the *strict* source inequality makes possible. -/
theorem exists_copyCount_of_bias_mem_Icc (hp0 : 0 ≤ H.bias) (hp1 : H.bias ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) :
    ∃ c : BLCVertex H → ℕ,
      (HasIndependentSetAt a H → ∃ I : Finset (BLCVertex H),
          relationTableIndependentSet H I ∧
            a * ((copyCard H c : ℝ) + 1) ≤ ∑ z ∈ I, (c z : ℝ)) ∧
      (HasNoIndependentSetAt b H → ∀ I : Finset (BLCVertex H),
          relationTableIndependentSet H I →
            (∑ z ∈ I, (c z : ℝ)) ≤ b * ((copyCard H c : ℝ) + 1)) := by
  by_cases hyes : HasIndependentSetAt a H
  swap
  · exact exists_copyCount_zero H hb (fun h => absurd h hyes)
  rcases eq_or_lt_of_le ha with hazero | hapos
  · exact exists_copyCount_zero H hb (fun _ => le_of_eq hazero.symm)
  obtain ⟨I₀, hI₀, hmass⟩ := hyes
  -- the game has at least one vertex, else every mass is `0`
  have hN : 0 < H.game.vertexCard := by
    rcases Nat.eq_zero_or_pos H.game.vertexCard with h0 | h
    · exfalso
      have hzero : independentSetMass H I₀ = 0 := by simp [independentSetMass, h0]
      rw [hzero] at hmass
      linarith
    · exact h
  have hNpos : (0 : ℝ) < (H.game.vertexCard : ℝ) := by exact_mod_cast hN
  have hS : a * (H.game.vertexCard : ℝ) ≤ ∑ z ∈ I₀, vertexWeight H z :=
    le_sum_vertexWeight_of_le_mass H hN hmass
  have hSpos : 0 < ∑ z ∈ I₀, vertexWeight H z := by nlinarith
  have hcard : 1 ≤ (I₀.card : ℝ) := by
    have hne : I₀.Nonempty := by
      rcases I₀.eq_empty_or_nonempty with rfl | h
      · simp at hSpos
      · exact h
    exact_mod_cast Finset.card_pos.mpr hne
  -- the inflation `T`, which pays for the extra self-looped vertex
  obtain ⟨T, hTge⟩ := exists_nat_ge (a / (1 - a))
  have hT : a ≤ (1 - a) * T := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - a)] at hTge
    nlinarith
  by_cases hno : HasNoIndependentSetAt b H
  · -- the NO promise holds: its strictness gives a uniform slack, so a large `K` works
    have hbpos : 0 < b := by
      have h := hno ∅ (relationTableIndependentSet_empty H)
      rwa [independentSetMass_empty] at h
    classical
    set 𝓘 : Finset (Finset (BLCVertex H)) :=
      Finset.univ.filter (fun J => relationTableIndependentSet H J) with h𝓘
    have hne : 𝓘.Nonempty := ⟨∅, by simp [h𝓘, relationTableIndependentSet_empty H]⟩
    set m : ℝ := 𝓘.sup' hne (fun J => ∑ z ∈ J, vertexWeight H z) with hmdef
    have hmle : ∀ J : Finset (BLCVertex H), relationTableIndependentSet H J →
        ∑ z ∈ J, vertexWeight H z ≤ m := by
      intro J hJ
      exact Finset.le_sup' (f := fun J => ∑ z ∈ J, vertexWeight H z) (by simp [h𝓘, hJ])
    have hmlt : m < b * (H.game.vertexCard : ℝ) := by
      obtain ⟨J, hJ, hJeq⟩ :=
        Finset.exists_mem_eq_sup' hne (fun J => ∑ z ∈ J, vertexWeight H z)
      rw [hmdef, hJeq]
      exact sum_vertexWeight_lt_of_mass_lt H hN (hno J (by simpa [h𝓘] using hJ))
    obtain ⟨K, hK⟩ :=
      exists_nat_ge (((1 + T + b) * (Fintype.card (BLCVertex H) : ℝ))
        / (b * (H.game.vertexCard : ℝ) - m))
    have hKbig : (1 + T + b) * (Fintype.card (BLCVertex H) : ℝ)
        ≤ (K : ℝ) * (b * (H.game.vertexCard : ℝ) - m) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < b * (H.game.vertexCard : ℝ) - m)] at hK
      linarith
    exact ⟨blowupCount H I₀ K T,
      fun _ => ⟨I₀, hI₀, copyCount_yes H hp0 hp1 ha ha1 hcard hS hT K⟩,
      fun _ => copyCount_no H hp0 hp1 hb I₀ hmle hKbig⟩
  · exact ⟨blowupCount H I₀ 0 T,
      fun _ => ⟨I₀, hI₀, copyCount_yes H hp0 hp1 ha ha1 hcard hS hT 0⟩,
      fun h => absurd h hno⟩

end CopyCount

/-! ## The weighted-to-unweighted transfer

With the blow-up in hand the transfer is a question about counts only: how many copies of each BLC
vertex to take.  That is `exists_copyCount`, which mentions no graphs, only the biased weights and
two sums. -/

open BiasedLongCodeReduction in
/-- A copy count for the blow-up whose two totals reproduce the two sides of the weighted gap.

For a bias in `[0,1]` this is `exists_copyCount_of_bias_mem_Icc`, the proportional count, and it is
the only case the reduction produces
(`UniqueGames.KMS.BiasedLongCodeReduction.gapReduces_of_biasedLongCode` maps `G ↦ ofGame p G` with
`p = 1 - 1/√2 - δ ∈ [1/4, 1]`).

For a bias outside `[0,1]` no proportional count works.  `BLCGraph.bias` is an unconstrained real,
and `independentSetMass` divides by the game's vertex count `N` rather than by the total weight, so
outside `[0,1]` the mass is not a density and the two quantities decouple in both directions:

* Mass too large for the density.  At `alphabetCard = 2`, `bias = -3` the fibre weights are
  `9, -12, -12, 16` (they sum to `1`, for every real bias).  The `16` sits on the empty cloud
  label, which conflicts with itself under the diagonal edge and so lies in no independent set,
  yet its `16 K` copies still swell the blow-up.  With `N = 1` the best independent set has mass
  `9` but blow-up density `9/25 = 0.36`, so the YES transfer fails at any `a ∈ (0.36, 1)`.
* Density too large for the mass.  Heavy positive weight on unusable vertices and small positive
  weight on usable ones make the blow-up density exceed the mass, breaking the NO transfer.

That case is settled without the weights.  The empty cloud label lies in no independent set
(`exists_selfConflict`), so copies of it are ballast that inflate the blow-up without enlarging
any independent set.  Three weight-free cases then cover everything outside `[0,1]`:

* `b ≥ 1`, or the NO promise failing: `exists_copyCount_singleVertex`, at density `N / (N + 1)`;
* the YES promise failing, or `a ≤ 0`: `exists_copyCount_zero`;
* otherwise `exists_copyCount_ballast`, which pins the density to `S / (S + P + 1)` and lands it
  in the window `[a, b]` left open by `a ≤ independentSetMass H I₀ < b`. -/
theorem exists_copyCount (H : BLCGraph) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) :
    ∃ c : BLCVertex H → ℕ,
      (HasIndependentSetAt a H → ∃ I : Finset (BLCVertex H),
          relationTableIndependentSet H I ∧
            a * ((copyCard H c : ℝ) + 1) ≤ ∑ z ∈ I, (c z : ℝ)) ∧
      (HasNoIndependentSetAt b H → ∀ I : Finset (BLCVertex H),
          relationTableIndependentSet H I →
            (∑ z ∈ I, (c z : ℝ)) ≤ b * ((copyCard H c : ℝ) + 1)) := by
  by_cases hbias : 0 ≤ H.bias ∧ H.bias ≤ 1
  · exact exists_copyCount_of_bias_mem_Icc H hbias.1 hbias.2 ha ha1 hb
  by_cases hbone : (1 : ℝ) ≤ b
  · -- a trivial NO threshold: the single-vertex count carries both promises, whatever the bias
    exact exists_copyCount_singleVertex H ha1 hb (fun _ => hbone)
  by_cases hno : HasNoIndependentSetAt b H
  swap
  · -- the NO promise fails, so only the YES side has to be met
    exact exists_copyCount_singleVertex H ha1 hb (fun h => absurd h hno)
  by_cases hyes : HasIndependentSetAt a H
  swap
  · exact exists_copyCount_zero H hb (fun h => absurd h hyes)
  by_cases hapos : 0 < a
  swap
  · exact exists_copyCount_zero H hb (fun _ => not_lt.1 hapos)
  -- the ballast count, built from the conflict structure rather than the weights
  exact exists_copyCount_ballast H hapos (not_le.1 hbone) hyes hno

open BiasedLongCodeReduction in
/-- **The weighted-to-unweighted transfer**: for `0 ≤ a < 1` and `0 ≤ b`, the map
`H ↦ blowup H c`, with `c` the copy count of `exists_copyCount`, reduces the weighted BLC promises
`HasIndependentSetAt a` / `HasNoIndependentSetAt b` to `GapISYes a` / `GapISNo b`, for every bias.

`HasIndependentSetAt a` measures an independent set by `independentSetMass`, the biased product
measure `cubeWeight` summed over the set and normalized by the game's vertex count; `GapISYes a`
measures it by plain density `|S| / n`.

The hypothesis `a < 1` is necessary: without it the statement is false, by
`not_gapReduces_blcIndependentSet_gapIS_of_one_le`.  The reduction is applied at
`a = 1 - 1/√2 - 2δ < 1`. -/
theorem gapReduces_blcIndependentSet_gapIS {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) :
    GapReduces (HasIndependentSetAt a) (HasNoIndependentSetAt b) (GapISYes a) (GapISNo b) := by
  refine ⟨fun H => blowup H (exists_copyCount H ha ha1 hb).choose, ?_, ?_⟩
  · intro H hH
    obtain ⟨I, hI, hcard⟩ := (exists_copyCount H ha ha1 hb).choose_spec.1 hH
    exact gapISYes_blowup H _ hI hcard
  · intro H hH
    exact gapISNo_blowup H _ ((exists_copyCount H ha ha1 hb).choose_spec.2 hH)

open BiasedLongCodeReduction in
/-- The weighted-to-unweighted transfer for BLC graphs whose bias is a probability, the graphs
the reduction produces (`gapReduces_of_biasedLongCode` picks `p = 1 - 1/√2 - δ ∈ [1/4, 1]`).

Both promises include `0 ≤ H.bias ≤ 1`.  On such graphs the map is the blow-up at the
proportional count of `exists_copyCount_of_bias_mem_Icc`; a graph with a bias outside `[0,1]`
satisfies neither promise and is sent to the blow-up with no copies.  The Independent Set
corollary goes through this statement, since
`UniqueGames.KMS.BiasedLongCodeReduction.gapReduces_of_gap3LinHardness_biasedLongCode` records
the bias condition in its target promises. -/
theorem gapReduces_blcIndependentSet_gapIS_of_bias {a b : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) :
    GapReduces
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasIndependentSetAt a H)
      (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasNoIndependentSetAt b H)
      (GapISYes a) (GapISNo b) := by
  classical
  refine ⟨fun H =>
    if h : 0 ≤ H.bias ∧ H.bias ≤ 1 then
      blowup H (exists_copyCount_of_bias_mem_Icc H h.1 h.2 ha ha1 hb).choose
    else blowup H (fun _ => 0), ?_, ?_⟩
  · rintro H ⟨hbias, hH⟩
    simp only [hbias]
    obtain ⟨I, hI, hcard⟩ :=
      (exists_copyCount_of_bias_mem_Icc H hbias.1 hbias.2 ha ha1 hb).choose_spec.1 hH
    exact gapISYes_blowup H _ hI hcard
  · rintro H ⟨hbias, hH⟩
    simp only [hbias]
    exact gapISNo_blowup H _
      ((exists_copyCount_of_bias_mem_Icc H hbias.1 hbias.2 ha ha1 hb).choose_spec.2 hH)

/-! ## The paper's Independent Set and Vertex Cover consequences -/

open BiasedLongCodeReduction in
/-- The Biased Long Code reduction at parameter `δ`, composed with the transfer: `Gap3Lin`
hardness and `GrassmannMain2` give `GapIS(1 - 1/√2 - 2δ, 4δ)` hardness for `δ` with
`0 < δ ≤ 1 - 1/√2` and `1/4 ≤ 1 - 1/√2 - δ`. -/
theorem gapISHardness_of_gap3Lin_at {S : Type*} {srcYes srcNo : S → Prop} {s δ : ℝ}
    (h3 : DKKMS.Gap3LinHardness srcYes srcNo s) (hMain2 : GrassmannMain2.{0})
    (hδ : 0 < δ) (hδbase : δ ≤ 1 - 1 / Real.sqrt 2)
    (hδquarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - δ) :
    GapISHardness srcYes srcNo (1 - 1 / Real.sqrt 2 - 2 * δ) (4 * δ) := by
  have hblc :=
    gapReduces_of_gap3LinHardness_biasedLongCode h3 hMain2 hδ hδbase hδquarter
  -- The transfer `_of_bias` applies because the bias `1 - 1/√2 - δ` lies in `[0,1]`.
  have hbridge :
      GapReduces
        (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧
          HasIndependentSetAt (1 - 1 / Real.sqrt 2 - 2 * δ) H)
        (fun H => (0 ≤ H.bias ∧ H.bias ≤ 1) ∧ HasNoIndependentSetAt (4 * δ) H)
        (GapISYes (1 - 1 / Real.sqrt 2 - 2 * δ)) (GapISNo (4 * δ)) := by
    refine gapReduces_blcIndependentSet_gapIS_of_bias ?_ ?_ ?_
    · have hhalf := one_sub_inv_sqrt_two_le_half
      linarith
    · have hpos : 0 < 1 / Real.sqrt 2 := div_pos one_pos sqrt_two_pos'
      linarith
    · linarith
  exact hblc.trans hbridge

open BiasedLongCodeReduction in
/-- **Independent Set hardness** (Corollary 1.9 of KMS, second bullet), from the two hypotheses
the paper assumes: `Gap3Lin` hardness and `GrassmannMain2`.

For `ε` small the reduction is applied at `δ = ε / 4`, which gives NO threshold `4δ = ε` and YES
threshold `1 - 1/√2 - ε/2`, stronger than required; `gapISHardness_mono` reports it at `ε`.  For
`ε` large the same instance is reused, since both predicates relax as the gap widens. -/
theorem independentSetStatement_of_gap3Lin {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : DKKMS.Gap3LinHardness srcYes srcNo s) (hMain2 : GrassmannMain2.{0}) :
    IndependentSetStatement srcYes srcNo := by
  have hroot : (1 : ℝ) / 4 < 1 - 1 / Real.sqrt 2 := quarter_lt_one_sub_inv_sqrt_two
  -- a single small parameter at which the reduction applies
  set δ₀ : ℝ := (1 - 1 / Real.sqrt 2 - 1 / 4) / 2 with hδ₀
  have hδ₀pos : 0 < δ₀ := by rw [hδ₀]; linarith
  have hδ₀base : δ₀ ≤ 1 - 1 / Real.sqrt 2 := by rw [hδ₀]; linarith
  have hδ₀quarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - δ₀ := by rw [hδ₀]; linarith
  intro ε hε
  by_cases hsmall : ε / 4 ≤ δ₀
  · -- small `ε`: apply the reduction at `δ = ε / 4`
    have hδ : 0 < ε / 4 := by linarith
    have hδbase : ε / 4 ≤ 1 - 1 / Real.sqrt 2 := le_trans hsmall hδ₀base
    have hδquarter : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 - ε / 4 := by
      have := hδ₀quarter
      linarith
    have hat := gapISHardness_of_gap3Lin_at h3 hMain2 hδ hδbase hδquarter
    refine gapISHardness_mono ?_ ?_ hat
    · linarith
    · linarith
  · -- large `ε`: reuse the instance at `δ₀`, both predicates having relaxed
    push Not at hsmall
    have hat := gapISHardness_of_gap3Lin_at h3 hMain2 hδ₀pos hδ₀base hδ₀quarter
    refine gapISHardness_mono ?_ ?_ hat
    · linarith
    · linarith


/-! ## The Vertex Cover consequence

The third bullet of Corollary 1.9 is Vertex Cover hardness within `√2 - ε`.  It follows from the
Independent Set bullet by complementation: `Hardness.gapVCYes_of_gapISYes` for the
YES side, and `gapVCNo_of_gapISNo` below for the NO side. -/

/-- Complementation carries "every independent set is small" to "every vertex cover is large":
`GapISNo β G` implies `GapVCNo (1 - β) G`.  This is the NO side of the passage from Independent
Set hardness to Vertex Cover hardness. -/
theorem gapVCNo_of_gapISNo {β : ℝ} {G : BundledGraph} (h : GapISNo β G) :
    GapVCNo (1 - β) G := by
  classical
  intro C hC
  have hcov : IsVertexCover G (Cᶜ)ᶜ := by simpa using hC
  have hindep : IsIndependent G Cᶜ := (isVertexCover_compl_iff G Cᶜ).mp hcov
  have hle := h Cᶜ hindep
  have hCle : C.card ≤ G.n := by simpa using Finset.card_le_univ C
  have hcompl : (Cᶜ.card : ℝ) = (G.n : ℝ) - (C.card : ℝ) := by
    have hc := Finset.card_compl C
    rw [hc]
    simp only [Fintype.card_fin]
    exact Nat.cast_sub hCle
  rw [hcompl] at hle
  rw [sub_mul, one_mul]
  linarith

/-- **Vertex Cover hardness** (Corollary 1.9 of KMS, third bullet), from the same two
hypotheses.

At threshold `ε` the Independent Set hardness `GapIS(1 - 1/√2 - ε, ε)` complements to
`GapVC(1/√2 + ε, 1 - ε)`, whose ratio `(1 - ε)/(1/√2 + ε)` tends to `√2`; the `ε = 0` value is
`Hardness.vertexCoverRatio_at_zero`. -/
theorem vertexCoverStatement_of_gap3Lin {S : Type*} {srcYes srcNo : S → Prop} {s : ℝ}
    (h3 : DKKMS.Gap3LinHardness srcYes srcNo s) (hMain2 : GrassmannMain2.{0}) :
    ∀ ε : ℝ, 0 < ε →
      GapReduces srcYes srcNo
        (GapVCYes (1 / Real.sqrt 2 + ε)) (GapVCNo (1 - ε)) := by
  intro ε hε
  obtain ⟨f, hy, hn⟩ := independentSetStatement_of_gap3Lin h3 hMain2 ε hε
  refine ⟨f, fun x hx => ?_, fun x hx => ?_⟩
  · have hvc := gapVCYes_of_gapISYes (hy x hx)
    have hthr : 1 - (1 - 1 / Real.sqrt 2 - ε) = 1 / Real.sqrt 2 + ε := by ring
    rwa [hthr] at hvc
  · exact gapVCNo_of_gapISNo (hn x hx)

end

end UniqueGames.KMS
