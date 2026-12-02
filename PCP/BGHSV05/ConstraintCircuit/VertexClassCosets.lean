import PCP.BGHSV05.ConstraintCircuit.NodalSubspace
import PCP.BGHSV05.CSP.LowPowerCarrier
import PCP.BGHSV05.Coloring.DeBruijnEmbedding
import PCP.BGHSV05.CSP.ConcreteFrame
import Mathlib.Algebra.Algebra.ZMod

/-!
# Coset classes for the `Σ_{v : V}` collapse (Theorem 2.6 of Ben-Sasson et al.)

`PCP.BGHSV05.ConstraintCircuit.NodalSubspace` builds a polynomial-size `AlgCircuit` for a sum of
`nodalPolynomial`-terms over any *explicit list* of `W`-coset classes
(`sum_over_coset_classes_circuit_exists`), where each class is `binarySpanFinset (v i) (m i)`
translated by `c i`, sitting inside the fixed ambient `binarySpanFinset (v i) (m i + d i)`. This
file shows that the vertex set `V` of `𝒢_t`, sliced by `embed`, decomposes into `O(t^2)` such cosets
on which the per-vertex local factor (`P.vType t v, extraInputVertex v, selectorZero v, selectorOne
v`) is constant, and aggregates the resulting circuits family by family. This is part of the
constraint-circuit construction for Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*.

## The two structural facts

**(a) Fixing a set of word bits gives a subspace coset under `deBruijnFieldEmbedding`.**
`deBruijnFieldEmbedding_eq_sum` below proves that

`deBruijnFieldEmbedding (s:=s) S q w i = (AdjoinRoot.mk q (wordRemainder S i)) +
    ∑ j : Fin k, (if w j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0)`,

i.e. the embedding is an additive constant depending only on the layer index `i` (through
`wordRemainder S i`, of degree `< s`, hence in the span of `root^0, …, root^{s-1}`) plus a
GF(2)-linear combination of the word bits `w j`, each hitting its *own, distinct* basis coordinate
`root^{j+1+s}` (`j = 0, …, k-1`). No two word bits collide with each other or with the layer term,
because the layer term has degree `< s` and the word-bit terms have distinct degrees `s+1, …, s+k`.
Consequently fixing any subset of word-bit positions to constants fixes exactly the corresponding
subset of `root`-power coordinates. Combined with `binarySpanMember_iff_mem_span` (which shows
`binarySpanFinset` depends on an enumerator `v` only through the *set* `v '' (Fin j)`, not its
order; `Hset` itself is `Finset.univ.image (fun z : lowPowerSubmodule q carrierDim => (z:AdjoinRoot
q))`, the span of `root^0, …, root^{carrierDim-1}`, `PCP.BGHSV05.CSP.LowPowerCarrier`), this gives a
coset `c + W` of a sub-`Hset` for *any* subset of fixed coordinates, not just a contiguous
prefix/suffix: `reorderEnum` builds the reordering enumerator explicitly, via
`Finset.orderEmbOfFin`, for an arbitrary `Finset (Fin d)` of free coordinates.

**(b) A threshold `{w : bitField w lo n ≥ N}` decomposes into `O(n)` prefix-fixed blocks.**
`bitField_ge_iff_or` below proves the recursive step: peeling the top bit of an `(n+1)`-bit field
against the top bit of a threshold `N < 2^(n+1)`,

* if `N`'s top bit is `0`: `bitField w lo (n+1) ≥ N ↔ w`'s top bit `= 1 ∨ bitField w lo n ≥ N`, an
  **OR**, contributing one new coset (top bit fixed to `1`, everything below free) plus recursing;
* if `N`'s top bit is `1`: `bitField w lo (n+1) ≥ N ↔ w`'s top bit
  `= 1 ∧ bitField w lo n ≥ N % 2^n`, an **AND**, contributing no new coset, just constraining one
  more bit and recursing.

Unrolled over `n` levels, this produces at most `n` branch cosets (one per `0`-bit of `N`) plus the
final "matched exactly" leaf. The "not all zero" case `N = 1` is `bitField_ne_zero_iff_exists`,
refined to a partition by the leftmost set bit (`existsUnique_leftmostSetBit`).

## The word-dependence of the local data

At a *fixed* layer `(i, i')` (`i := layer/(t+3)`, `i' := layer % (t+3)`), every field of
`vTypeOf v` and both of `neighborIndex v false/true` depend on `v`'s word `w` only through:

* `selectorZero`/`selectorOne` (`FixedAffineEmbedding.affineNeighborIndex`, via `concreteFrame`'s
  `frameCoord i lastBit = i % k = i'`): exactly one bit, `bitAt w i'`, at *every* layer;
* `vTypeOf`'s `transport` field: constant, except at the (at most one) layer with `i' ∈ [t-i,
  t-i+2]` (the "block" sub-case), where it is `bitAt w i'`, the same bit the selectors need;
* `vTypeOf`'s `arrival` field: constant (`inert`/`leaf`) unless `i' = 0`, in which case: at `i = 0`
  it is `rootPos t w`, a 3-way split of the full-word threshold `bitField w 0 (t+3)` against
  `2^(t+1)` (`O(t)` cosets); at `1 ≤ i ≤ t` it is an exact fix of the 3 bits `t-i+1, t-i+2, t-i+3`
  (`≤ 8` cosets); at `i = t+1` it is constant (`leaf`);
* `vTypeOf`'s `blankBranch` field: constant (`none`) unless `i = 0`, in which case it is the "all
  zero" test `bitField w 0 i' = 0` on the low `i'` bits (`O(i')` cosets);
* `vTypeOf`'s `blankCheck` field: constant (`none`) unless `(i, i') = (1, 0)` (a single
  layer), where it is the full-word threshold `bitField w 0 (t+3) ≥ 2^(t+1)+2` (`O(t)` cosets)
  together with (when true) the same 3 bits `t, t+1, t+2` as the `arrival` field at `i = 1` needs;
* `extraInputVertex` (`PCP.BGHSV05.CSP.Universality`): `False` unless `i = i' = 0` (the same single
  layer as `rootPos`), where it is another full-word threshold `bitField w 0 (t+3) ≥ 3·2^t` (`O(t)`
  cosets, on the same full word already split by `rootPos`).

This gives `O(1)` classes at all but `O(t)` layers and `O(t)` classes at the remaining ones, for an
`O(t^2)` total.

## Main results

* Part A: `binarySpanMember_iff_mem_span`, `binarySpanFinset_eq_of_range_eq` (`binarySpanFinset v j`
  depends on `v` only through the set `{v i : i < j}`); `binarySpanFinset_card_of_not_mem` (a
  full-size criterion from a one-step non-membership condition); `reorderEnum` and its range lemmas;
  `reorderEnum_binarySpanFinset_card` (the cardinality hypotheses `hcardH`/`hcardW`, for any
  `reorderEnum` reordering of a `ZMod 2`-linearly-independent basis such as
  `lowPower_linearIndependent`).
* Part B: `deBruijnFieldEmbedding_eq_sum`, `wordBitCoordinate_injective`: claim (a).
* Part C: `bitField_ge_iff_or`, `bitField_ne_zero_iff_exists`: claim (b).
* Part D: `embed_class_eq_coset`, `sum_over_wordBitClass_eq_coset_sum`: for any fixed layer `i` and
  any `Fixed : Finset (Fin k)` / `val : Fin k → Bool`, the vertices whose word agrees with `val` on
  `Fixed` embed onto exactly the coset `c + W` (`W` the span of the complementary word-bit
  coordinates), with the embedding injective on that class.
* Parts E–N: the class lists for the six layer families (generic layers `i ≠ 0, i' ≠ 0`;
  node-special layers `i' = 0, 2 ≤ i ≤ t`; `Family1`, `i' = 0, i ∈ {t+1, t+2}`; `Family2`, the
  single layer `i = 1, i' = 0`, with its node and residual pieces; `Family3Root`, the layer
  `i = i' = 0`;
  `Family3Other`, the layers `i = 0, i' ≠ 0`), each with a partition proof and constancy of
  `vTypeOf`/`extraInputVertexOf`/`neighborIndexOf`, a per-family circuit at arity `1` and at ambient
  arity `N` (`…_nodalPolynomial_circuit_exists[_weighted]`), and `layerFamily_covers` (every layer
  lies in exactly one family).
* Part O: the per-family circuits combined into one `Σ_v`-contribution circuit
  (`genericNodeSpecialFamily1Family2Family3RootFamily3Other_circuit_exists[_weighted]`).
* Part P: `sigmaV_nodalPolynomial_circuit_exists`, a circuit for the unweighted `Σ_v` sum of
  `nodalPolynomial` evaluations.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Polynomial
open PCP.BenSassonSudan

/-! ## Part A: `binarySpanFinset` depends only on the enumerated set -/

section SpanChar

variable {F : Type} [Field F] [CharP F 2]

local instance : Algebra (ZMod 2) F := ZMod.algebra F 2

/-- Local copy of `PCP.BGHSV05.zmod2_eq_zero_or_one` (`PCP.BGHSV05.AdditiveFFT.FieldMul`), so this
file does not need to import that module. -/
theorem zmod2_eq_zero_or_one' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- **The span characterization.** `binarySpanMember v j x` holds exactly when `x` lies in the
GF(2)-linear span of `v 0, …, v (j-1)`. Proved by induction on `j`, matching `binarySpanMember`'s
own recursive definition against `Submodule.mem_span_insert`. -/
theorem binarySpanMember_iff_mem_span (v : ℕ → F) (j : ℕ) (x : F) :
    binarySpanMember v j x ↔
      x ∈ Submodule.span (ZMod 2) (Set.range (fun i : Fin j => v i)) := by
  induction j generalizing x with
  | zero =>
      have hrange : (Set.range (fun i : Fin 0 => v i)) = (∅ : Set F) := by
        ext y; simp
      rw [hrange, Submodule.span_empty]
      simp only [binarySpanMember, Submodule.mem_bot]
  | succ j ih =>
      rw [binarySpanMember]
      have hrange : (Set.range (fun i : Fin (j + 1) => v i)) =
          insert (v j) (Set.range (fun i : Fin j => v i)) := by
        ext y
        simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with h | h
          · exact Or.inr ⟨⟨i.val, h⟩, rfl⟩
          · exact Or.inl (by rw [show i = (⟨j, by omega⟩ : Fin (j + 1)) from Fin.ext h])
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨⟨j, by omega⟩, rfl⟩
          · exact ⟨⟨i.val, by omega⟩, rfl⟩
      rw [hrange, Submodule.mem_span_insert]
      constructor
      · rintro (h1 | h2)
        · exact ⟨0, x, (ih x).mp h1, by simp⟩
        · refine ⟨1, x - v j, (ih (x - v j)).mp h2, ?_⟩
          simp
      · rintro ⟨a, z, hz, hxeq⟩
        rcases zmod2_eq_zero_or_one' a with rfl | rfl
        · left
          have hxz : x = z := by rw [hxeq]; simp
          rw [hxz]; exact (ih z).mpr hz
        · right
          have hxz : x - v j = z := by rw [hxeq, one_smul]; abel
          rw [hxz]; exact (ih z).mpr hz

/-- **Corollary: reordering invariance.** If two enumerators agree as *sets* on their first `j`
values, they generate the same `binarySpanFinset`. This is what lets us realize a coset for an
*arbitrary* subset of "free" coordinates, not just an initial segment of some fixed enumeration. -/
theorem binarySpanFinset_eq_of_range_eq [DecidableEq F] (v v' : ℕ → F) (j : ℕ)
    (h : Set.range (fun i : Fin j => v i) = Set.range (fun i : Fin j => v' i)) :
    binarySpanFinset v j = binarySpanFinset v' j := by
  ext x
  rw [binarySpanFinset_mem_iff, binarySpanFinset_mem_iff,
    binarySpanMember_iff_mem_span, binarySpanMember_iff_mem_span, h]

/-- **Full-size cardinality from a one-step non-membership condition.** If no `v i` lies in the
span of the earlier ones (the standard linear-independence condition, stated without any
`Submodule`/`Module.rank` machinery), `binarySpanFinset v j` has the full size `2 ^ j`: the
successor step's translate `binarySpanFinset v j + v j` is disjoint from `binarySpanFinset v j`
itself (else `v j` would already be a difference of two span members, hence in the span, by
`binarySpanMember_add` and `CharTwo.sub_eq_add`), so the union in `binarySpanFinset_succ_eq`
doubles the count at each step. -/
theorem binarySpanFinset_card_of_not_mem [DecidableEq F] (v : ℕ → F) (j : ℕ)
    (hind : ∀ i < j, ¬ binarySpanMember v i (v i)) :
    (binarySpanFinset v j).card = 2 ^ j := by
  induction j with
  | zero => simp [binarySpanFinset_zero]
  | succ j ih =>
      have hcardj : (binarySpanFinset v j).card = 2 ^ j := ih (fun i hi => hind i (by omega))
      have hnotmem : ¬ binarySpanMember v j (v j) := hind j (by omega)
      have hnotmemFinset : v j ∉ binarySpanFinset v j := by
        rw [binarySpanFinset_mem_iff]; exact hnotmem
      have hdisj : Disjoint (binarySpanFinset v j)
          ((binarySpanFinset v j).image (fun a => v j + a)) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        simp only [Finset.mem_image] at hx2
        obtain ⟨w, hw, hweq⟩ := hx2
        apply hnotmemFinset
        rw [binarySpanFinset_mem_iff] at hx hw ⊢
        have hvj : v j = x - w := by rw [← hweq]; ring
        rw [hvj, CharTwo.sub_eq_add]
        exact binarySpanMember_add v j hx hw
      rw [binarySpanFinset_succ_eq]
      have hinter : ((binarySpanFinset v j) ∩
          (binarySpanFinset v j).image (fun a => v j + a)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
      have hcu := Finset.card_union_add_card_inter (binarySpanFinset v j)
        ((binarySpanFinset v j).image (fun a => v j + a))
      rw [hinter] at hcu
      have himg : ((binarySpanFinset v j).image (fun a => v j + a)).card =
          (binarySpanFinset v j).card :=
        Finset.card_image_of_injective _ (add_right_injective (v j))
      rw [himg, hcardj] at hcu
      have hpow : (2:ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
      omega

end SpanChar

/-! ## Part A, continued: an explicit coset for an arbitrary set of free coordinates -/

section CosetBuilder

variable {F : Type} [Field F] [DecidableEq F] [CharP F 2]

theorem card_compl_eq {d : ℕ} (T : Finset (Fin d)) : Tᶜ.card = d - T.card := by
  simpa using Finset.card_compl T

/-- The enumerator realizing the coordinate subset `T : Finset (Fin d)` as an *initial segment*:
its first `T.card` values enumerate `{basis i : i ∈ T}` (via `Finset.orderEmbOfFin`), and the next
`Tᶜ.card` values enumerate the complementary coordinates `{basis i : i ∉ T}`. Beyond index `d` the
enumerator is irrelevant to any `binarySpanFinset` we take at level `≤ d` and is set to `0`. -/
noncomputable def reorderEnum (basis : ℕ → F) (d : ℕ) (T : Finset (Fin d)) : ℕ → F :=
  fun n =>
    if h : n < T.card then
      basis (T.orderEmbOfFin rfl ⟨n, h⟩ : Fin d).val
    else if h2 : n < d then
      basis (Tᶜ.orderEmbOfFin (card_compl_eq T) ⟨n - T.card, by omega⟩ : Fin d).val
    else 0

omit [DecidableEq F] [CharP F 2] in
theorem range_reorderEnum_free (basis : ℕ → F) (d : ℕ) (T : Finset (Fin d)) :
    Set.range (fun i : Fin T.card => reorderEnum basis d T i) =
      (fun i : Fin d => basis i.val) '' (↑T : Set (Fin d)) := by
  have heq : (fun i : Fin T.card => reorderEnum basis d T i) =
      (fun i : Fin d => basis i.val) ∘ (T.orderEmbOfFin (rfl : T.card = T.card)) := by
    funext i
    simp only [Function.comp_apply, reorderEnum, dite_eq_left i.isLt]
  rw [heq, Set.range_comp, Finset.range_orderEmbOfFin]

omit [DecidableEq F] [CharP F 2] in
theorem range_reorderEnum_all (basis : ℕ → F) (d : ℕ) (T : Finset (Fin d)) :
    Set.range (fun i : Fin d => reorderEnum basis d T i) =
      Set.range (fun i : Fin d => basis i.val) := by
  apply Set.Subset.antisymm
  · rintro y ⟨i, rfl⟩
    by_cases h : i.val < T.card
    · exact ⟨T.orderEmbOfFin rfl ⟨i.val, h⟩, by simp only [reorderEnum, dite_eq_left h]⟩
    · have h2 : i.val < d := i.isLt
      have hlt : i.val - T.card < d - T.card := by omega
      exact ⟨Tᶜ.orderEmbOfFin (card_compl_eq T) ⟨i.val - T.card, hlt⟩,
        by simp only [reorderEnum, dite_eq_right h, dite_eq_left h2]⟩
  · rintro y ⟨i, rfl⟩
    by_cases hT : i ∈ T
    · have hmemrange : i ∈ (Set.range (T.orderEmbOfFin (rfl : T.card = T.card)) : Set (Fin d)) := by
        rw [Finset.range_orderEmbOfFin]; exact hT
      obtain ⟨j, hj⟩ := hmemrange
      have hjlt : j.val < d := lt_of_lt_of_le j.isLt (by simpa using Finset.card_le_univ T)
      exact ⟨⟨j.val, hjlt⟩, by simp only [reorderEnum, dite_eq_left j.isLt, hj]⟩
    · have hTc : i ∈ Tᶜ := Finset.mem_compl.mpr hT
      have hmemrange : i ∈ (Set.range (Tᶜ.orderEmbOfFin (card_compl_eq T)) : Set (Fin d)) := by
        rw [Finset.range_orderEmbOfFin]; exact hTc
      obtain ⟨j, hj⟩ := hmemrange
      have hidx : T.card + j.val < d := by have := j.isLt; omega
      have hnot : ¬ T.card + j.val < T.card := by omega
      have heqj : (⟨T.card + j.val - T.card, by omega⟩ : Fin (d - T.card)) = j := by
        apply Fin.ext; show T.card + j.val - T.card = j.val; omega
      exact ⟨⟨T.card + j.val, hidx⟩, by
        simp only [reorderEnum, dite_eq_right hnot, dite_eq_left hidx]
        rw [heqj, hj]⟩

end CosetBuilder

/-! ## Part A, continued: the cardinality hypothesis from linear independence

`binarySpanFinset_card_of_not_mem` needs, as its hypothesis, that no `v i` lies in the span of the
earlier ones. For the reordered enumerator `reorderEnum basis d T` this is the standard fact that a
linearly independent family has this property in *any* ordering of its index set. This section
derives it from linear independence, e.g. `lowPower_linearIndependent`
(`PCP.BGHSV05.CSP.LowPowerCarrier`). -/

section CardinalityBridge

variable {F : Type} [Field F] [DecidableEq F] [CharP F 2]

local instance : Algebra (ZMod 2) F := ZMod.algebra F 2

omit [DecidableEq F] in
/-- **Linear independence gives the one-step non-membership condition, for any ℕ-indexed
enumerator.** If `v`'s first `d` values are linearly independent over `ZMod 2`, none of them lies in
the span of the earlier ones — exactly `binarySpanFinset_card_of_not_mem`'s hypothesis. Proved via
`linearIndependent_finSucc'` applied to the length-`(i+1)` restriction of `v`. -/
theorem binarySpanMember_not_mem_of_linearIndependent
    (v : ℕ → F) (d : ℕ) (hli : LinearIndependent (ZMod 2) (fun i : Fin d => v i.val)) :
    ∀ i < d, ¬ binarySpanMember v i (v i) := by
  intro i hid
  rw [binarySpanMember_iff_mem_span]
  have hinj : Function.Injective (fun k : Fin (i + 1) => (⟨k.val, by omega⟩ : Fin d)) := by
    intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hli' : LinearIndependent (ZMod 2) (fun k : Fin (i + 1) => v k.val) :=
    hli.comp (fun k : Fin (i + 1) => (⟨k.val, by omega⟩ : Fin d)) hinj
  have hiff := linearIndependent_finSucc'.mp hli'
  have hinit : Fin.init (fun k : Fin (i + 1) => v k.val) = fun k : Fin i => v k.val := by
    funext k
    simp [Fin.init]
  rw [hinit] at hiff
  simpa using hiff.2

/-- The reordering index function underlying `reorderEnum`: for `T : Finset (Fin d)`, `σ` sends
`[0, T.card)` to `T`'s elements (in order) and `[T.card, d)` to `Tᶜ`'s elements (in order). Exactly
the index-level shadow of `reorderEnum`, without the `basis` application, so that `reorderEnum basis
d T i.val = basis (reorderSigma d T i).val` for `i : Fin d`. -/
noncomputable def reorderSigma (d : ℕ) (T : Finset (Fin d)) : Fin d → Fin d :=
  fun i =>
    if h : i.val < T.card then T.orderEmbOfFin rfl ⟨i.val, h⟩
    else Tᶜ.orderEmbOfFin (card_compl_eq T) ⟨i.val - T.card, by omega⟩

theorem reorderSigma_injective (d : ℕ) (T : Finset (Fin d)) :
    Function.Injective (reorderSigma d T) := by
  intro i j hij
  simp only [reorderSigma] at hij
  by_cases hi : i.val < T.card <;> by_cases hj : j.val < T.card
  · rw [dite_eq_left hi, dite_eq_left hj] at hij
    have := (T.orderEmbOfFin rfl).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · exfalso
    rw [dite_eq_left hi, dite_eq_right hj] at hij
    have hmemT : (T.orderEmbOfFin rfl ⟨i.val, hi⟩ : Fin d) ∈ T := T.orderEmbOfFin_mem rfl _
    have hmemTc : (Tᶜ.orderEmbOfFin (card_compl_eq T) ⟨j.val - T.card, by omega⟩ : Fin d) ∈ Tᶜ :=
      Tᶜ.orderEmbOfFin_mem (card_compl_eq T) _
    rw [hij] at hmemT
    exact (Finset.mem_compl.mp hmemTc) hmemT
  · exfalso
    rw [dite_eq_right hi, dite_eq_left hj] at hij
    have hmemT : (T.orderEmbOfFin rfl ⟨j.val, hj⟩ : Fin d) ∈ T := T.orderEmbOfFin_mem rfl _
    have hmemTc : (Tᶜ.orderEmbOfFin (card_compl_eq T) ⟨i.val - T.card, by omega⟩ : Fin d) ∈ Tᶜ :=
      Tᶜ.orderEmbOfFin_mem (card_compl_eq T) _
    rw [← hij] at hmemT
    exact (Finset.mem_compl.mp hmemTc) hmemT
  · rw [dite_eq_right hi, dite_eq_right hj] at hij
    have := (Tᶜ.orderEmbOfFin (card_compl_eq T)).injective hij
    have hval : i.val - T.card = j.val - T.card := by simpa using congrArg Fin.val this
    exact Fin.ext (by omega)

omit [DecidableEq F] [CharP F 2] in
theorem reorderEnum_eq_comp_reorderSigma (basis : ℕ → F) (d : ℕ) (T : Finset (Fin d)) (i : Fin d) :
    reorderEnum basis d T i.val = basis (reorderSigma d T i).val := by
  simp only [reorderEnum, reorderSigma]
  by_cases h : i.val < T.card
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_left i.isLt]

/-- **The cardinality hypothesis.** For any `T : Finset (Fin d)` and any basis whose first `d`
values are linearly independent over `ZMod 2`, the reordered enumerator's level-`j` binary span has
the full size `2 ^ j`, for every `j ≤ d`. This is what `sum_over_coset_classes_circuit_exists`'s
`hcardH`/`hcardW` hypotheses need, for enumerators built by `reorderEnum` from
`lowPower_linearIndependent`. -/
theorem reorderEnum_binarySpanFinset_card
    (basis : ℕ → F) (d : ℕ) (T : Finset (Fin d))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin d => basis i.val)) (j : ℕ) (hjd : j ≤ d) :
    (binarySpanFinset (reorderEnum basis d T) j).card = 2 ^ j := by
  have hli' : LinearIndependent (ZMod 2) (fun i : Fin d => reorderEnum basis d T i.val) := by
    have heq : (fun i : Fin d => reorderEnum basis d T i.val) =
        (fun i : Fin d => basis i.val) ∘ reorderSigma d T := by
      funext i; exact reorderEnum_eq_comp_reorderSigma basis d T i
    rw [heq]
    exact hli.comp (reorderSigma d T) (reorderSigma_injective d T)
  apply binarySpanFinset_card_of_not_mem
  intro i hi
  exact binarySpanMember_not_mem_of_linearIndependent (reorderEnum basis d T) d hli' i
    (lt_of_lt_of_le hi hjd)

end CardinalityBridge

/-! ## Part B: the GF(2)-linear coordinate decomposition of `deBruijnFieldEmbedding` -/

section EmbedLinear

/-- **The exact coordinate decomposition of the field embedding.** `deBruijnFieldEmbedding` is a
constant depending only on the layer index `i` (through `wordRemainder S i`, of degree `< s`, so
living entirely in the coordinates `root^0, …, root^{s-1}`) plus a GF(2)-linear combination of the
word bits `w j`, each hitting its own coordinate `root^{j+1+s}` — the `k` coordinates `root^{s+1},
…, root^{s+k}`, disjoint from the layer term's and from each other. Proved by pushing the ring
homomorphism `AdjoinRoot.mk q` through the `Finset.sum` defining `wordSum`, using no more than
`map_add`/`map_sum`/`AdjoinRoot.mk_C`/`AdjoinRoot.mk_X`. -/
theorem deBruijnFieldEmbedding_eq_sum {s k : ℕ} (S q : Polynomial (ZMod 2))
    (w : Fin k → Bool) (i : ℕ) :
    deBruijnFieldEmbedding (s := s) S q w i =
      (∑ j : Fin k, (if w j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0)) +
        AdjoinRoot.mk q (wordRemainder S i) := by
  unfold deBruijnFieldEmbedding quotientRepresentative
  rw [map_add]
  congr 1
  unfold wordPolynomial wordSum
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (Polynomial.X : Polynomial (ZMod 2)) ^ s *
        (Polynomial.C (boolCoefficient (w j)) * Polynomial.X ^ (j.val + 1)) =
      Polynomial.C (boolCoefficient (w j)) * Polynomial.X ^ (j.val + 1 + s) from by ring]
  rw [map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X]
  cases w j with
  | false => simp [boolCoefficient]
  | true => simp [boolCoefficient]

/-- **Corollary: the word-bit coordinates are exactly the `k` basis vectors `root^{s+1}, …,
root^{s+k}`, disjoint from each other and from the layer term.** This is the "linearity" half of
claim (a): fixing any subset of word-bit positions to constants is exactly fixing the
corresponding subset of `root`-power coordinates, since distinct `j` give distinct exponents
`j + 1 + s` (`Fin.val` injective) and the layer term never touches these coordinates (its degree is
`< s ≤ s + 1 ≤ j + 1 + s`). No two word bits, nor the layer term, can collide. -/
theorem wordBitCoordinate_injective {s k : ℕ} :
    Function.Injective (fun j : Fin k => j.val + 1 + s) := by
  intro a b hab
  simp only at hab
  apply Fin.ext
  omega

end EmbedLinear

/-! ## Part C: the dyadic threshold recursion (claim (b)) -/

section ThresholdRecursion

/-- **The dyadic recursion behind claim (b).** Peeling the top bit of an `(n+1)`-bit field
against the top bit of a threshold `N < 2 ^ (n + 1)`: if `N`'s own top bit (`N / 2 ^ n`) is `0`,
matching or exceeding `N` is an **OR**: either `w`'s top bit is `1` (in which case the field is
automatically `≥ 2 ^ n > N`, regardless of the lower bits, a coset by itself with that one bit fixed
and the rest free) or the top bit is `0` and everything reduces to the same threshold one level
down. If `N`'s top bit is `1`, matching or exceeding `N` is an **AND**: `w`'s top bit is forced to
`1` (else the field is `< 2 ^ n ≤ N`) and the *remainder* `N % 2 ^ n` must be matched one level
down, with no branching and no new coset. Unrolled over `n` levels this produces at most `n`
"branch" cosets (one per `0`-bit of `N` on the way down) plus the final exactly-matched leaf. -/
theorem bitField_ge_iff_or {k : ℕ} (w : Fin k → Bool) (lo n N : ℕ) (_hN : N < 2 ^ (n + 1)) :
    bitField w lo (n + 1) ≥ N ↔
      (N < 2 ^ n ∧ (bitAt w (lo + n) = 1 ∨ bitField w lo n ≥ N)) ∨
      (2 ^ n ≤ N ∧ bitAt w (lo + n) = 1 ∧ bitField w lo n ≥ N - 2 ^ n) := by
  have hb := bitAt_le_one w (lo + n)
  have hfield := bitField_lt w lo n
  rw [bitField_succ]
  have hbcases : bitAt w (lo + n) = 0 ∨ bitAt w (lo + n) = 1 := by omega
  rcases hbcases with hb0 | hb1
  · rw [hb0]; omega
  · rw [hb1]; omega

/-- **The leaf case, `N = 1`: "not all zero" is the union of `n` "leftmost `1`-bit" cosets.**
A corollary of `bitField_ge_iff_or` unrolled to `N = 1` throughout the recursion (since
`1 < 2 ^ n` keeps every intermediate threshold in the "OR" branch until the field collapses to
`0`): `bitField w lo n ≠ 0` iff some bit in the range is `1`. This is `blankBranch`'s "not all
zero" case, realized concretely by the `n` cosets "bits `lo, …, lo+r-1` are `0` and bit `lo+r` is
`1`" for `r = 0, …, n-1`. -/
theorem bitField_ne_zero_iff_exists {k : ℕ} (w : Fin k → Bool) (lo n : ℕ) :
    bitField w lo n ≠ 0 ↔ ∃ r < n, bitAt w (lo + r) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hb := bitAt_le_one w (lo + n)
      rw [bitField_succ]
      constructor
      · intro hne
        by_cases hb0 : bitAt w (lo + n) = 0
        · rw [hb0, Nat.mul_zero, Nat.add_zero] at hne
          obtain ⟨r, hr, hbr⟩ := ih.mp hne
          exact ⟨r, by omega, hbr⟩
        · have hb1 : bitAt w (lo + n) = 1 := by omega
          exact ⟨n, by omega, hb1⟩
      · rintro ⟨r, hr, hbr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | hr'
        · have hne : bitField w lo n ≠ 0 := ih.mpr ⟨r, hr', hbr⟩
          omega
        · rw [hr'] at hbr
          have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
          rw [hbr]
          omega

/-- **A range is all-zero iff every bit in it is `0`.** The direct complement of
`bitField_ne_zero_iff_exists`, needed for the "coset" side of every leftmost-bit split (where the
*complementary* pattern — no set bit at all — is itself a plain bit-fixing class). -/
theorem bitField_eq_zero_iff_forall {k : ℕ} (w : Fin k → Bool) (lo n : ℕ) :
    bitField w lo n = 0 ↔ ∀ j < n, bitAt w (lo + j) = 0 := by
  constructor
  · intro h j hj
    by_contra hne
    have hb1 : bitAt w (lo + j) = 1 := by
      have := bitAt_le_one w (lo + j); omega
    exact absurd h ((bitField_ne_zero_iff_exists w lo n).mpr ⟨j, hj, hb1⟩)
  · intro h
    by_contra hne
    obtain ⟨j, hj, hb⟩ := (bitField_ne_zero_iff_exists w lo n).mp hne
    exact absurd (h j hj) (by omega)

/-- **The leftmost set bit, when the range is not all zero.** Refines `bitField_ne_zero_iff_exists`
(*some* bit in the range is `1`) to pin down the *unique* smallest such position `r`: bit `r` is `1`
and every bit below it (within the range) is `0`. This is the "leftmost-1-bit" pattern needed to
turn a single "not all zero" condition into a *partition* into `n` disjoint bit-fixing
cosets (as opposed to `bitField_ne_zero_iff_exists`'s bare existential, whose witnesses overlap). -/
theorem existsUnique_leftmostSetBit {k : ℕ} (w : Fin k → Bool) (lo n : ℕ)
    (h : bitField w lo n ≠ 0) :
    ∃! r, r < n ∧ bitAt w (lo + r) = 1 ∧ ∀ j < r, bitAt w (lo + j) = 0 := by
  classical
  obtain ⟨r0, hr0n, hr0⟩ := (bitField_ne_zero_iff_exists w lo n).mp h
  have hex : ∃ r, bitAt w (lo + r) = 1 ∧ r < n := ⟨r0, hr0, hr0n⟩
  set r0' := Nat.find hex with hr0'_def
  have hspec := Nat.find_spec hex
  have hmin : ∀ r < r0', ¬ (bitAt w (lo + r) = 1 ∧ r < n) := fun r hr => Nat.find_min hex hr
  refine ⟨r0', ⟨hspec.2, hspec.1, ?_⟩, ?_⟩
  · intro j hj
    by_contra hne
    have hb1 : bitAt w (lo + j) = 1 := by
      have := bitAt_le_one w (lo + j); omega
    exact hmin j hj ⟨hb1, by omega⟩
  · rintro r1 ⟨hr1n, hb1, hmin1⟩
    rcases lt_trichotomy r1 r0' with hlt | heq | hgt
    · exact absurd ⟨hb1, hr1n⟩ (hmin r1 hlt)
    · exact heq
    · exfalso
      have hz := hmin1 r0' hgt
      rw [hspec.1] at hz
      exact absurd hz (by decide)

end ThresholdRecursion

/-! ## Part D: from word-bit-fixing to an explicit coset

For a *fixed* layer and any subset of "fixed" word-bit positions, the vertices agreeing with a given
assignment on the fixed positions embed onto *exactly* a coset of a sub-`Hset`, with the embedding
injective on that class. This section proves that, combining the span-membership characterization
from Part A (`binarySpanMember_iff_mem_span`, `range_reorderEnum_free`) with the GF(2)-linear
decomposition from Part B (`deBruijnFieldEmbedding_eq_sum`) and the injectivity of
`deBruijnFieldEmbedding` in the word argument at a fixed layer (a corollary of
`PCP.BenSassonSudan.deBruijnFieldEmbedding_eq_iff`, without the `PrimitivePolynomial` hypothesis
`PCP.BenSassonSudan.deBruijnFieldEmbedding_injective` needs to separate *different* layers). Which
fixed-bit-sets the local data needs, and the partition of `V`, are Parts E–N. -/

section WordBitCoset

variable {F : Type} [Field F] [DecidableEq F] [CharP F 2]

local instance : Algebra (ZMod 2) F := ZMod.algebra F 2

omit [DecidableEq F] in
/-- **Span membership as a subset sum, in characteristic two.** In a `ZMod 2`-vector space, an
element of the span of `f '' Free` (`Free` a `Finset`) is exactly a sum of `f j` over some *subset*
of `Free`: a GF(2)-linear combination, whose coefficients are forced to be `0`/`1`, is a Boolean
bit-mask sum. This is the generic engine behind "fixing word bits gives a coset". -/
theorem mem_span_image_iff_exists_bits {ι : Type*} (Free : Finset ι) (f : ι → F) (x : F) :
    x ∈ Submodule.span (ZMod 2) (f '' (↑Free : Set ι)) ↔
      ∃ bits : ι → Bool, x = ∑ j ∈ Free, (if bits j then f j else 0) := by
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => decide (c j = 1), ?_⟩
    rw [← hc]
    apply Finset.sum_congr rfl
    intro j _
    rcases zmod2_eq_zero_or_one' (c j) with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨bits, hbits⟩
    refine ⟨fun j => if bits j then 1 else 0, ?_⟩
    rw [hbits]
    apply Finset.sum_congr rfl
    intro j _
    rcases Bool.eq_false_or_eq_true (bits j) with h | h <;> simp [h]

/-- **The coset membership criterion, via `reorderEnum`.** For any injective `absMap : Fin k → Fin
carrierDim` picking out the coordinates a `Finset (Fin k)` `Free` uses, membership in the level-
`Free.card` binary span of the reordering realizing `Free.image absMap` as an initial segment is
exactly "expressible as a bit-mask sum over `Free` through `absMap`". -/
theorem binarySpanFinset_mem_iff_exists_bits
    (basis : ℕ → F) (carrierDim : ℕ) {k : ℕ} (Free : Finset (Fin k)) (absMap : Fin k → Fin carrierDim)
    (habsInj : Function.Injective absMap) (x : F) :
    x ∈ binarySpanFinset (reorderEnum basis carrierDim (Free.image absMap)) Free.card
      ↔ ∃ bits : Fin k → Bool, x = ∑ j ∈ Free, (if bits j then basis (absMap j).val else 0) := by
  have hcard : (Free.image absMap).card = Free.card := Finset.card_image_of_injective Free habsInj
  rw [← hcard, binarySpanFinset_mem_iff, binarySpanMember_iff_mem_span,
    range_reorderEnum_free, Finset.coe_image, Set.image_image]
  exact mem_span_image_iff_exists_bits Free (fun j => basis (absMap j).val) x

end WordBitCoset

section DeBruijnWordBitCoset

/-- **Injectivity of the field embedding in the word argument, at a fixed layer.** Weaker than
`PCP.BenSassonSudan.deBruijnFieldEmbedding_injective` (which additionally separates different
layers under a `PrimitivePolynomial` hypothesis): at one fixed layer `i`, injectivity in `w` alone
needs only the degree bookkeeping of `PCP.BenSassonSudan.deBruijnFieldEmbedding_eq_iff`. -/
theorem deBruijnFieldEmbedding_injective_of_layer
    {s k : ℕ} {S q : Polynomial (ZMod 2)}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic) (hqdeg : s + k < q.natDegree)
    (i : ℕ) :
    Function.Injective (fun w : Fin k → Bool => deBruijnFieldEmbedding (s := s) S q w i) := by
  intro w w' hww'
  have heq := (deBruijnFieldEmbedding_eq_iff hS hSdeg hs hq hqdeg w w' i i).mp hww'
  exact wordPolynomial_injective (quotientRepresentative_eq_components hS hSdeg hs w w' i i heq).1

/-- **The three-way split of the embedding sum**, isolating the layer constant, the contribution of
a fixed coordinate set, and the contribution of its complement. Pure `Finset.sum` bookkeeping on top
of `deBruijnFieldEmbedding_eq_sum`. -/
theorem deBruijnFieldEmbedding_eq_sum_split {s k : ℕ} (S q : Polynomial (ZMod 2))
    (Fixed : Finset (Fin k)) (w : Fin k → Bool) (i : ℕ) :
    deBruijnFieldEmbedding (s := s) S q w i =
      AdjoinRoot.mk q (wordRemainder S i) +
        (∑ j ∈ Fixed, if w j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0) +
        (∑ j ∈ Fixedᶜ, if w j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0) := by
  rw [deBruijnFieldEmbedding_eq_sum]
  have h1 : Finset.univ.filter (· ∈ Fixed) = Fixed := by ext y; simp
  have h2 : Finset.univ.filter (fun j => j ∉ Fixed) = Fixedᶜ := by
    ext y; simp [Finset.mem_compl]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Fixed)
    (fun j => if w j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0), h1, h2]
  ring

/-- **A word-bit-fixed vertex class is exactly a coset, at every fixed layer.**
The vertices (at a fixed layer `i`) agreeing with `val` on `Fixed` embed onto *exactly* the coset
`c + W`, where `W` is the level-`Fixedᶜ.card` binary span of the reordering realizing `Fixedᶜ`'s
absolute root-power coordinates (`j ↦ j + 1 + s`) as an initial segment, and `c` is the embedding of
the "canonical" representative that is `val` on `Fixed` and `false` elsewhere. Proved by an explicit
two-way construction (no cardinality counting): every such `w` differs from the representative only
in its `Fixedᶜ`-part, whose bit-mask is exactly a `binarySpanFinset` witness, and conversely. -/
theorem embed_class_eq_coset
    {s k carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (hcarrier : s + k + 1 ≤ carrierDim)
    (i : ℕ) (Fixed : Finset (Fin k)) (val : Fin k → Bool) :
    (Finset.univ.filter (fun w : Fin k → Bool => ∀ j ∈ Fixed, w j = val j)).image
        (fun w => deBruijnFieldEmbedding (s := s) S q w i) =
      (binarySpanFinset
          (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
            (Fixedᶜ.image (fun j : Fin k => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
          (Fixedᶜ : Finset (Fin k)).card).image
        (fun a => deBruijnFieldEmbedding (s := s) S q
            (fun j => if j ∈ Fixed then val j else false) i + a) := by
  have : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  have habsInj : Function.Injective
      (fun j : Fin k => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) := by
    intro a b hab
    apply Fin.ext
    simpa using congrArg Fin.val hab
  set w0 : Fin k → Bool := fun j => if j ∈ Fixed then val j else false with hw0_def
  have hc0 : (∑ j ∈ Fixed, if w0 j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0) =
      ∑ j ∈ Fixed, if val j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hw0_def]
    simp [hj]
  have hc1 : (∑ j ∈ Fixedᶜ, if w0 j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hw0_def]
    simp [Finset.mem_compl.mp hj]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨∑ j ∈ Fixedᶜ, if w j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0, ?_, ?_⟩
    · rw [binarySpanFinset_mem_iff_exists_bits (fun n => (AdjoinRoot.root q) ^ n) carrierDim Fixedᶜ
        _ habsInj]
      exact ⟨w, rfl⟩
    · rw [deBruijnFieldEmbedding_eq_sum_split S q Fixed w i,
        deBruijnFieldEmbedding_eq_sum_split S q Fixed w0 i, hc0, hc1]
      have hFixedTerm : (∑ j ∈ Fixed, if w j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0) =
          ∑ j ∈ Fixed, if val j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0 :=
        Finset.sum_congr rfl (fun j hj => by rw [hw j hj])
      rw [hFixedTerm]
      ring
  · rintro ⟨a, ha, rfl⟩
    rw [binarySpanFinset_mem_iff_exists_bits (fun n => (AdjoinRoot.root q) ^ n) carrierDim Fixedᶜ _
      habsInj] at ha
    obtain ⟨bits, rfl⟩ := ha
    refine ⟨fun j => if j ∈ Fixed then val j else bits j, fun j hj => by simp [hj], ?_⟩
    rw [deBruijnFieldEmbedding_eq_sum_split S q Fixed
      (fun j => if j ∈ Fixed then val j else bits j) i,
      deBruijnFieldEmbedding_eq_sum_split S q Fixed w0 i, hc0, hc1]
    have hFixedTerm : (∑ j ∈ Fixed,
        if (if j ∈ Fixed then val j else bits j) then (AdjoinRoot.root q) ^ (j.val + 1 + s)
        else 0) = ∑ j ∈ Fixed, if val j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0 :=
      Finset.sum_congr rfl (fun j hj => by simp [hj])
    have hFreeTerm : (∑ j ∈ Fixedᶜ,
        if (if j ∈ Fixed then val j else bits j) then (AdjoinRoot.root q) ^ (j.val + 1 + s)
        else 0) = ∑ j ∈ Fixedᶜ, if bits j then (AdjoinRoot.root q) ^ (j.val + 1 + s) else 0 :=
      Finset.sum_congr rfl (fun j hj => by simp [Finset.mem_compl.mp hj])
    rw [hFixedTerm, hFreeTerm]
    ring

/-- **The sum identity feeding `sum_over_coset_classes_circuit_exists`.** Summing any function `g`
over the word-bit-fixed vertex class (at a fixed layer) equals summing `g` over the coset
`embed_class_eq_coset` identifies it with — the exact form the `Σ_v` regrouping needs, combined with
`coset_nodalPolynomial_sum_circuit_exists` for `g = nodalPolynomial Hset`. Uses
`deBruijnFieldEmbedding_injective_of_layer` (not mere `Set.InjOn`) so it applies uniformly to any
`Fixed`/`val`. -/
theorem sum_over_wordBitClass_eq_coset_sum
    {s k carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    {M : Type*} [AddCommMonoid M]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic) (hqdeg : s + k < q.natDegree)
    (hcarrier : s + k + 1 ≤ carrierDim)
    (i : ℕ) (Fixed : Finset (Fin k)) (val : Fin k → Bool) (g : AdjoinRoot q → M) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin k → Bool => ∀ j ∈ Fixed, w j = val j),
        g (deBruijnFieldEmbedding (s := s) S q w i) =
      ∑ a ∈ (binarySpanFinset
          (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
            (Fixedᶜ.image (fun j : Fin k => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
          (Fixedᶜ : Finset (Fin k)).card).image
        (fun a => deBruijnFieldEmbedding (s := s) S q
            (fun j => if j ∈ Fixed then val j else false) i + a), g a := by
  rw [← embed_class_eq_coset hcarrier i Fixed val]
  symm
  apply Finset.sum_image
  intro w1 _ w2 _ hw12
  exact deBruijnFieldEmbedding_injective_of_layer hS hSdeg hs hq hqdeg i hw12

end DeBruijnWordBitCoset

/-! ## Part E: the generic-layer class list for `vTypeOf`/`selectorZero`/`selectorOne`

A concrete `Fixed`/`val` class list for `vTypeOf`'s fields, `extraInputVertex`, and the selectors
on the generic layers, together with a partition proof and constancy proofs.

A layer `L : Fin ((t+3)^2)`, read as `(i,i') = (L.val/(t+3), L.val%(t+3))`, is called *generic*
when `i ≠ 0` and `i' ≠ 0`. This covers all but `O(t)` of the `(t+3)^2` layers
(`card_special_layers_le` below bounds the complement by `2*(t+3)`). On every generic layer, fixing
the **single** word bit at the layer's own flip index `i'` (the same bit `concreteFrame`'s
`affineNeighborIndex` reads at `lastBit`, via `concreteFrame_lastBit_eq`) makes `vTypeOf`, the
(locally restated) `extraInputVertex`, and both selector values constant on the resulting
**two**-element class family (`b = true`/`false`), with no further case split, because:

* `arrivalOf`, `blankBranch`, `blankCheck` (`vTypeOf`'s fields depending on layer alone beyond
  `transport`) are each forced to their "inert"/`none` value once `i ≠ 0` and `i' ≠ 0`,
  regardless of the word (`vTypeOf_eq_of_generic`);
* `transportOf`'s only word-dependence is through `bitAt w i'` (`transportOf_eq_of_bit_eq`), the
  *same* bit fixed by the class, whether or not `i'` sits in the three "block" positions;
* `affineNeighborIndex`'s only word-dependence, at *any* layer, is through `concreteFrame`'s value at
  `lastBit`, which `concreteFrame_lastBit_eq` identifies with `w`'s bit at the flip index `i'`, so
  the selectors are constant on the class at *every* layer, not just generic ones;
* `extraInputVertex`'s defining equation pins the vertex to layer `0` (`deBruijnVertexOfIndex`
  always returns layer `0`), so it is `False` throughout any layer with `i ≠ 0`
  (`not_extraInputVertexOf_of_layer_ne_zero`).

The `O(t)` special layers (`i = 0`, or `i' = 0` with `i ≤ t+1`) are treated in Parts H–L. -/

section GenericLayerClass

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- The flip index of a layer `L`: `L`'s value reduced mod `t+3`. This is `vTypeOf`'s own `i'`,
and (via `concreteFrame_lastBit_eq`) the bit `affineNeighborIndex` reads. -/
def flipIdxOf {l : ℕ} (L : Fin l) : Fin (t + 3) :=
  ⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩

/-- A layer is *generic* when neither `vTypeOf`'s `i` nor its `i'` is zero. -/
def isGenericLayer (L : Fin ((t + 3) ^ 2)) : Prop :=
  L.val / (t + 3) ≠ 0 ∧ L.val % (t + 3) ≠ 0

instance instDecidablePredIsGenericLayer : DecidablePred (isGenericLayer t) := by
  unfold isGenericLayer; infer_instance

/-- `DeBruijnVertex` is reducibly a product type, but its `Fintype`/`DecidableEq` instances do not
transfer automatically across the `def`; these local instances supply them once for this section's
`Finset`s. -/
instance instFintypeDeBruijnVertexGLC : Fintype (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
  unfold DeBruijnVertex; infer_instance

instance instDecidableEqDeBruijnVertexGLC : DecidableEq (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
  unfold DeBruijnVertex; infer_instance

/-- A generic layer's own value is not `0` (needed to rule out `extraInputVertex`, which is pinned
to layer `0`). -/
theorem layer_val_ne_zero_of_generic {L : Fin ((t + 3) ^ 2)} (hi : L.val / (t + 3) ≠ 0) :
    L.val ≠ 0 := by
  intro h; exact hi (by rw [h]; simp)

/-- **`concreteFrame` at `lastBit` reads exactly the flip-index bit.** The word-dependence of
`affineNeighborIndex` (hence of the selectors) is, at *every* layer, through this single bit. -/
theorem concreteFrame_lastBit_eq {l : ℕ} (i : Fin l) (w : Fin (t + 3) → Bool) :
    concreteFrame (k := t + 3) l i w (lastBit : Fin (t + 3)) = w (flipIdxOf t i) := by
  show w (frameCoord i.val (lastBit : Fin (t + 3))) = w (flipIdxOf t i)
  congr 1
  apply Fin.ext
  simp [frameCoord, lastBit, flipIdxOf]

/-- `transportOf`'s only word-dependence is through the bit at its own flip index `i'`. -/
theorem transportOf_eq_of_bit_eq (i i' : ℕ) (w w' : Fin (t + 3) → Bool) (hi' : i' < t + 3)
    (hbit : w ⟨i', hi'⟩ = w' ⟨i', hi'⟩) :
    transportOf t i i' w = transportOf t i i' w' := by
  have hb : bitAt w i' = bitAt w' i' := by
    rw [bitAt_of_lt w hi', bitAt_of_lt w' hi', hbit]
  unfold transportOf
  split_ifs with h1 h2 <;> simp [hb]

/-- `vTypeOf` as a pure function of `(i, i', w)`, avoiding any need to destructure the
`DeBruijnVertex` product type (which is a `def`, not an `abbrev`, and whose reducibility otherwise
trips up `rw`/`simp` congruence closures). `vTypeOf_eq_vTypeFields` identifies it with `vTypeOf`. -/
def vTypeFields (i i' : ℕ) (w : Fin (t + 3) → Bool) : L47VType :=
  { arrival := arrivalOf t i i' w
    transport := if i ≤ t then transportOf t i i' w else TransportKind.inert
    blankSrc := decide (i' = 0)
    blankBranch := if i = 0 then some (decide (bitField w 0 i' = 0)) else none
    blankCheck :=
      if i = 1 ∧ i' = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some ⟨bitField w t 3, bitField_lt _ _ _⟩
      else none }

theorem vTypeOf_eq_vTypeFields (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    vTypeOf t v = vTypeFields t (v.layer.val / (t + 3)) (v.layer.val % (t + 3)) v.bits := rfl

/-- **The generic-layer `vTypeFields` constancy lemma.** At any layer with `i ≠ 0` and `i' ≠ 0`,
`vTypeFields` depends on the word only through the single bit at the flip index `i'`. -/
theorem vTypeFields_eq_of_generic (i i' : ℕ) (w w' : Fin (t + 3) → Bool)
    (hi : i ≠ 0) (hi' : i' ≠ 0) (hi'lt : i' < t + 3) (hbit : w ⟨i', hi'lt⟩ = w' ⟨i', hi'lt⟩) :
    vTypeFields t i i' w = vTypeFields t i i' w' := by
  have harr : arrivalOf t i i' w = arrivalOf t i i' w' := by
    unfold arrivalOf; simp [hi']
  have htra : transportOf t i i' w = transportOf t i i' w' :=
    transportOf_eq_of_bit_eq t i i' w w' hi'lt hbit
  have hbb : (if i = 0 then some (decide (bitField w 0 i' = 0)) else none) =
      (if i = 0 then some (decide (bitField w' 0 i' = 0)) else none) := by simp [hi]
  have hbc : (if i = 1 ∧ i' = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some (⟨bitField w t 3, bitField_lt _ _ _⟩ : Fin 8) else none) =
      (if i = 1 ∧ i' = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3) then
        some (⟨bitField w' t 3, bitField_lt _ _ _⟩ : Fin 8) else none) := by simp [hi']
  have htra2 : (if i ≤ t then transportOf t i i' w else TransportKind.inert) =
      (if i ≤ t then transportOf t i i' w' else TransportKind.inert) := by
    by_cases h : i ≤ t
    · rw [ite_eq_left h, ite_eq_left h]; exact htra
    · rw [ite_eq_right h, ite_eq_right h]
  unfold vTypeFields
  rw [harr, htra2, hbb, hbc]

/-- **The generic-layer `vTypeOf` constancy lemma.** At any layer with `i ≠ 0` and `i' ≠ 0`,
`vTypeOf` depends on the vertex only through the layer and the single bit at the flip index. -/
theorem vTypeOf_eq_of_generic (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hlayer : v.layer = v'.layer)
    (hi : v'.layer.val / (t + 3) ≠ 0) (hi' : v'.layer.val % (t + 3) ≠ 0)
    (hbit : v.bits (flipIdxOf t v'.layer) = v'.bits (flipIdxOf t v'.layer)) :
    vTypeOf t v = vTypeOf t v' := by
  rw [vTypeOf_eq_vTypeFields, vTypeOf_eq_vTypeFields, hlayer]
  exact vTypeFields_eq_of_generic t _ _ v.bits v'.bits hi hi' _ hbit

/-- The local restatement of `extraInputVertex` (a local definition inside
`PCP.BGHSV05.CSP.Universality`): the vertices carrying the "extra" tail of the blank-suffix input
region. -/
def extraInputVertexOf (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Prop :=
  ∃ m : ℕ, 2 ^ t - 1 ≤ m ∧ 2 * 2 ^ t + 1 + m < 8 * 2 ^ t ∧
    v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)

/-- `extraInputVertex` is pinned to layer `0` (`deBruijnVertexOfIndex` always returns layer `0`),
so it is simply `False` at every other layer. -/
theorem not_extraInputVertexOf_of_layer_ne_zero (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v.layer.val ≠ 0) : ¬ extraInputVertexOf t v := by
  rintro ⟨m, -, -, rfl⟩
  simp [deBruijnVertexOfIndex, DeBruijnVertex.layer] at hv

/-- The local restatement of `neighborIndex`/`selectorZero`/`selectorOne` (local definitions inside
`PCP.BGHSV05.CSP.Universality`), instantiated at the concrete word frame the construction uses. -/
noncomputable def neighborIndexOf (S : Polynomial (ZMod 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) : Fin 16 :=
  affineNeighborIndex (concreteFrame ((t + 3) ^ 2)) S v.layer v.bits branch

/-- **The closed form of `neighborIndexOf`**: its only word-dependence is through the single bit
at the layer's flip index. -/
theorem neighborIndexOf_eq (S : Polynomial (ZMod 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) :
    neighborIndexOf t S v branch =
      affineIndex (remainderCarryBit S v.layer.val)
        (deBruijnAffineSecondBit (v.bits (flipIdxOf t v.layer)) branch)
        (v.bits (flipIdxOf t v.layer))
        (decide (v.layer.val + 1 = (t + 3) ^ 2)) := by
  unfold neighborIndexOf affineNeighborIndex
  rw [concreteFrame_lastBit_eq]

/-- **The selector constancy lemma, at every layer (not just generic ones).** `neighborIndexOf`
(hence `selectorZero`/`selectorOne`) depends on the vertex only through the layer and the single
bit at the flip index. -/
theorem neighborIndexOf_eq_of_bit_eq (S : Polynomial (ZMod 2))
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool)
    (hlayer : v.layer = v'.layer)
    (hbit : v.bits (flipIdxOf t v'.layer) = v'.bits (flipIdxOf t v'.layer)) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch := by
  rw [neighborIndexOf_eq, neighborIndexOf_eq, hlayer, hbit]

/-- **The generic class**, at layer `L`, fixing the single bit at `L`'s own flip index to `b`. -/
def genericClassOf (L : Fin ((t + 3) ^ 2)) (b : Bool) :
    Finset (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :=
  Finset.univ.filter (fun v => v.layer = L ∧ v.bits (flipIdxOf t L) = b)

theorem mem_genericClassOf_iff (L : Fin ((t + 3) ^ 2)) (b : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    v ∈ genericClassOf t L b ↔ v.layer = L ∧ v.bits (flipIdxOf t L) = b := by
  simp [genericClassOf]

/-- **The partition proof.** Every vertex of layer `L` lies in *exactly one* of the two generic
classes at `L`, namely the one matching its own flip-index bit. -/
theorem existsUnique_genericClassOf (L : Fin ((t + 3) ^ 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hv : v.layer = L) :
    ∃! b : Bool, v ∈ genericClassOf t L b := by
  refine ⟨v.bits (flipIdxOf t L), by simp [genericClassOf, hv], fun b hb => ?_⟩
  dsimp only at hb
  rw [mem_genericClassOf_iff] at hb
  exact hb.2.symm

/-- The partition proof, packaged as a `Finset` identity: the two classes at a layer are disjoint
and their union is exactly that layer's vertex set. -/
theorem genericClassOf_disjUnion (L : Fin ((t + 3) ^ 2)) :
    Disjoint (genericClassOf t L true) (genericClassOf t L false) ∧
      genericClassOf t L true ∪ genericClassOf t L false =
        Finset.univ.filter (fun v => v.layer = L) := by
  constructor
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_genericClassOf_iff] at hv1 hv2
    exact absurd (hv1.2.symm.trans hv2.2) (by decide)
  · ext v
    simp only [Finset.mem_union, mem_genericClassOf_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact h1
    · intro h
      cases hb : v.bits (flipIdxOf t L) with
      | false => exact Or.inr ⟨h, rfl⟩
      | true => exact Or.inl ⟨h, rfl⟩

/-- **`vTypeOf` is constant on a generic class.** -/
theorem vTypeOf_const_on_genericClassOf (L : Fin ((t + 3) ^ 2)) (hL : isGenericLayer t L)
    (b : Bool) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ genericClassOf t L b) (hv' : v' ∈ genericClassOf t L b) :
    vTypeOf t v = vTypeOf t v' := by
  rw [mem_genericClassOf_iff] at hv hv'
  apply vTypeOf_eq_of_generic t v v' (hv.1.trans hv'.1.symm)
  · rw [hv'.1]; exact hL.1
  · rw [hv'.1]; exact hL.2
  · rw [hv'.1, hv.2, hv'.2]

/-- **`extraInputVertexOf` is constant (`False`) on a generic class.** -/
theorem not_extraInputVertexOf_on_genericClassOf (L : Fin ((t + 3) ^ 2))
    (hL : isGenericLayer t L) (b : Bool) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ genericClassOf t L b) : ¬ extraInputVertexOf t v := by
  rw [mem_genericClassOf_iff] at hv
  apply not_extraInputVertexOf_of_layer_ne_zero
  rw [hv.1]
  exact layer_val_ne_zero_of_generic t hL.1

/-- **`neighborIndexOf` (hence `selectorZero`/`selectorOne`) is constant on a generic class** —
in fact on *any* class at *any* layer, since the selectors' word-dependence is unconditional. -/
theorem neighborIndexOf_const_on_genericClassOf (S : Polynomial (ZMod 2))
    (L : Fin ((t + 3) ^ 2)) (b : Bool) (branch : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ genericClassOf t L b) (hv' : v' ∈ genericClassOf t L b) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch := by
  rw [mem_genericClassOf_iff] at hv hv'
  apply neighborIndexOf_eq_of_bit_eq t S v v' branch (hv.1.trans hv'.1.symm)
  rw [hv'.1, hv.2, hv'.2]

/-- **The class-count bound.** The special layers (`i = 0` or `i' = 0`) number at most `2*(t+3)`,
so the generic layers number at least `(t+3)^2 - 2*(t+3)`, and the generic classes (two per generic
layer) number at least `2*((t+3)^2 - 2*(t+3))`. -/
theorem card_special_layers_le (t : ℕ) :
    (Finset.univ.filter (fun L : Fin ((t + 3) ^ 2) => ¬ isGenericLayer t L)).card ≤
      2 * (t + 3) := by
  have hsub : Finset.univ.filter (fun L : Fin ((t + 3) ^ 2) => ¬ isGenericLayer t L) ⊆
      Finset.univ.filter (fun L : Fin ((t + 3) ^ 2) => L.val / (t + 3) = 0) ∪
        Finset.univ.filter (fun L : Fin ((t + 3) ^ 2) => L.val % (t + 3) = 0) := by
    intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGenericLayer, not_and_or,
      not_not] at hL
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hL
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  have h1 : (Finset.univ.filter
      (fun L : Fin ((t + 3) ^ 2) => L.val / (t + 3) = 0)).card ≤
      (Finset.univ : Finset (Fin (t + 3))).card :=
    Finset.card_le_card_of_injOn
      (fun L : Fin ((t + 3) ^ 2) => (⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩ : Fin (t + 3)))
      (fun L _ => Finset.mem_univ _)
      (by
        intro L1 hL1 L2 hL2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hL1 hL2
        have hlt1 : L1.val < t + 3 := (Nat.div_eq_zero_iff_lt (by omega)).mp hL1
        have hlt2 : L2.val < t + 3 := (Nat.div_eq_zero_iff_lt (by omega)).mp hL2
        have e1 : L1.val % (t + 3) = L1.val := Nat.mod_eq_of_lt hlt1
        have e2 : L2.val % (t + 3) = L2.val := Nat.mod_eq_of_lt hlt2
        have hv : L1.val % (t + 3) = L2.val % (t + 3) := congrArg Fin.val heq
        exact Fin.ext (by omega))
  have h2 : (Finset.univ.filter
      (fun L : Fin ((t + 3) ^ 2) => L.val % (t + 3) = 0)).card ≤
      (Finset.univ : Finset (Fin (t + 3))).card :=
    Finset.card_le_card_of_injOn
      (fun L : Fin ((t + 3) ^ 2) =>
        (⟨L.val / (t + 3), by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          calc L.val < (t + 3) ^ 2 := L.isLt
            _ = (t + 3) * (t + 3) := by ring⟩ : Fin (t + 3)))
      (fun L _ => Finset.mem_univ _)
      (by
        intro L1 hL1 L2 hL2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hL1 hL2
        have hv : L1.val / (t + 3) = L2.val / (t + 3) := congrArg Fin.val heq
        have e1 := Nat.div_add_mod L1.val (t + 3)
        have e2 := Nat.div_add_mod L2.val (t + 3)
        rw [hv] at e1
        exact Fin.ext (by omega))
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- **The generic-layer count.** At least `(t+3)^2 - 2*(t+3)` layers are generic, so the generic
classes (`genericClassOf`, two per generic layer) number `Θ(t^2)`; a corollary of
`card_special_layers_le`. -/
theorem card_genericLayer_ge (t : ℕ) :
    (Finset.univ.filter (isGenericLayer t)).card ≥ (t + 3) ^ 2 - 2 * (t + 3) := by
  have hsum : (Finset.univ.filter (isGenericLayer t)).card +
      (Finset.univ.filter (fun L : Fin ((t + 3) ^ 2) => ¬ isGenericLayer t L)).card =
      (t + 3) ^ 2 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [Finset.card_univ, Fintype.card_fin]
  have h := card_special_layers_le t
  omega

end GenericLayerClass

/-! ## Part F: the generic-layer classes as cosets for `sum_over_coset_classes_circuit_exists'`

`concreteFrame l i` (`PCP.BGHSV05.CSP.ConcreteFrame`) is, for a fixed layer `i`, precomposition by
the coordinate permutation `frameCoord i.val : Fin (t+3) → Fin (t+3)` (`j ↦ ⟨(i+(k-1-j))%k, _⟩`);
this section proves that permutation bijective, and uses it to reindex the sum over a
`genericClassOf` (a set of *vertices*) into a sum over a *word*-indexed filter at the fixed layer,
which is what `sum_over_wordBitClass_eq_coset_sum` (Part D) accepts. Composed with the coset
descriptor built from `embed_class_eq_coset`, this produces, for every generic class, the coset data
`sum_over_coset_classes_circuit_exists'` needs, and hence a circuit and size bound for the `Σ_v`
sum restricted to the generic vertices. -/

section GenericVertexCosetWiring

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- **`frameCoord i` is bijective** (finite domain = codomain), from
`PCP.BGHSV05.frameCoord_injective` (`PCP.BGHSV05.CSP.Universality`). -/
theorem frameCoord_bijective' (i : ℕ) :
    Function.Bijective (FixedAffineEmbedding.frameCoord (k := t + 3) i) :=
  Finite.injective_iff_bijective.mp (frameCoord_injective i)

/-- The `Equiv` realized by `frameCoord i`. -/
noncomputable def frameCoordEquiv (i : ℕ) : Fin (t + 3) ≃ Fin (t + 3) :=
  Equiv.ofBijective (FixedAffineEmbedding.frameCoord (k := t + 3) i) (frameCoord_bijective' t i)

/-- Precomposition by a self-`Equiv` of `Fin (t+3)`, on Boolean words: the `Equiv` underlying
`concreteFrame`'s word-coordinate permutation. -/
def wordPrecompEquiv (σ : Fin (t + 3) ≃ Fin (t + 3)) :
    (Fin (t + 3) → Bool) ≃ (Fin (t + 3) → Bool) where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := by funext j; simp
  right_inv w := by funext j; simp

/-- **`concreteFrame` at a fixed layer is exactly `wordPrecompEquiv` of `frameCoordEquiv`.** -/
theorem concreteFrame_eq_wordPrecompEquiv {l : ℕ} (i : Fin l) (w : Fin (t + 3) → Bool) :
    concreteFrame (k := t + 3) l i w = wordPrecompEquiv t (frameCoordEquiv t i.val) w := by
  funext j
  simp [concreteFrame, wordPrecompEquiv, frameCoordEquiv]

/-- **`frameCoordEquiv` at a layer's own flip index sends `lastBit` to that flip index.**
Corollary of `concreteFrame_lastBit_eq`, packaged at the `Equiv` level. -/
theorem frameCoordEquiv_lastBit {l : ℕ} (i : Fin l) :
    frameCoordEquiv t i.val (lastBit : Fin (t + 3)) = flipIdxOf t i := by
  apply Fin.ext
  show (FixedAffineEmbedding.frameCoord (k := t + 3) i.val (lastBit : Fin (t + 3))).val =
    (flipIdxOf t i).val
  simp [FixedAffineEmbedding.frameCoord, lastBit, flipIdxOf]

/-- A vertex at layer `L` with word bits `bits`. Packaged as its own top-level `def` (rather than an
anonymous-constructor literal `(L, bits)`) so that the *elaborated* type of an application
`vertexOfLayerBits L bits` is literally `DeBruijnVertex (t + 3) ((t + 3) ^ 2)` — matching
`genericClassOf`'s own `Finset` element type on the nose, which an anonymous-constructor literal
(whose elaborated type is the underlying `Prod`) does not, tripping up membership-instance
resolution downstream. -/
def vertexOfLayerBits (L : Fin ((t + 3) ^ 2)) (bits : Fin (t + 3) → Bool) :
    DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
  (L, bits)

@[simp] theorem vertexOfLayerBits_layer (L : Fin ((t + 3) ^ 2)) (bits : Fin (t + 3) → Bool) :
    (vertexOfLayerBits t L bits).layer = L := rfl

@[simp] theorem vertexOfLayerBits_bits (L : Fin ((t + 3) ^ 2)) (bits : Fin (t + 3) → Bool) :
    (vertexOfLayerBits t L bits).bits = bits := rfl

/-- **The vertex-embedding sum, reindexed through `concreteFrame` to a sum over raw word bits.**
At any layer `L`, summing `g` over `vertexEmbed` restricted to the class `genericClassOf t L b`
(vertices whose `flipIdxOf`-bit equals `b`) is the same as summing `g ∘ deBruijnFieldEmbedding`
over words whose `lastBit` equals `b` — the exact shape `sum_over_wordBitClass_eq_coset_sum`
(Part D) needs, with `Fixed = {lastBit}` a *fixed* coordinate set, independent of the layer `L`. The
bijection realizing the reindexing is exactly `wordPrecompEquiv t (frameCoordEquiv t L.val)`. -/
theorem vertexEmbed_sum_genericClassOf_eq_sum_lastBitClass
    {s : ℕ} (S q : Polynomial (ZMod 2)) (L : Fin ((t + 3) ^ 2)) (b : Bool)
    {M : Type*} [AddCommMonoid M] (g : AdjoinRoot q → M) :
    ∑ v ∈ genericClassOf t L b,
        g (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2)) S q v) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 3) → Bool => w (lastBit : Fin (t + 3)) = b),
        g (deBruijnFieldEmbedding (s := s) S q w L.val) := by
  set E : (Fin (t + 3) → Bool) ≃ (Fin (t + 3) → Bool) :=
    wordPrecompEquiv t (frameCoordEquiv t L.val) with hE_def
  have hElast : ∀ bits : Fin (t + 3) → Bool, E bits (lastBit : Fin (t + 3)) =
      bits (flipIdxOf t L) := by
    intro bits
    show (bits ∘ (frameCoordEquiv t L.val)) (lastBit : Fin (t + 3)) = bits (flipIdxOf t L)
    rw [Function.comp_apply, frameCoordEquiv_lastBit]
  have hEsymmlast : ∀ w : Fin (t + 3) → Bool, E.symm w (flipIdxOf t L) = w (lastBit : Fin (t + 3)) := by
    intro w
    have h := hElast (E.symm w)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hEeq : ∀ bits : Fin (t + 3) → Bool,
      concreteFrame (k := t + 3) ((t + 3) ^ 2) L bits = E bits := by
    intro bits
    rw [hE_def, concreteFrame_eq_wordPrecompEquiv]
  refine Finset.sum_nbij'
    (i := fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => E v.bits)
    (j := fun w : Fin (t + 3) → Bool => vertexOfLayerBits t L (E.symm w))
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_genericClassOf_iff] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hElast, hv.2]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [mem_genericClassOf_iff, vertexOfLayerBits_layer, vertexOfLayerBits_bits]
    exact ⟨rfl, by rw [hEsymmlast]; exact hw⟩
  · intro v hv
    rw [mem_genericClassOf_iff] at hv
    show vertexOfLayerBits t L (E.symm (E v.bits)) = v
    rw [Equiv.symm_apply_apply, ← hv.1]
    rfl
  · intro w _
    show E (vertexOfLayerBits t L (E.symm w)).bits = w
    rw [vertexOfLayerBits_bits, Equiv.apply_symm_apply]
  · intro v hv
    rw [mem_genericClassOf_iff] at hv
    show g (deBruijnFieldEmbedding (s := s) S q
        (concreteFrame ((t + 3) ^ 2) v.layer v.bits) v.layer.val) =
      g (deBruijnFieldEmbedding (s := s) S q (E v.bits) L.val)
    rw [hv.1, hEeq]

/-- **The per-generic-class coset-sum identity, feeding `coset_nodalPolynomial_sum_circuit_exists`
directly.** Composes `vertexEmbed_sum_genericClassOf_eq_sum_lastBitClass` (reindex vertices to raw
words) with `sum_over_wordBitClass_eq_coset_sum` (Part D: raw words on a fixed coordinate form a
coset), at `Fixed = {lastBit}`, `val = fun _ => b` — the *same* fixed coordinate set for every layer
`L`, so only the layer index `i = L.val` (through `wordRemainder S i`) and the class bit `b` move the
coset's representative. -/
theorem genericClassOf_nodalPolynomial_sum_eq_coset_sum
    {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (L : Fin ((t + 3) ^ 2)) (b : Bool) (H : Finset (AdjoinRoot q)) :
    ∑ v ∈ genericClassOf t L b,
        nodalPolynomial H
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2)) S q v) =
      ∑ a ∈ (binarySpanFinset
          (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
            (({lastBit} : Finset (Fin (t + 3)))ᶜ.image
              (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
          (({lastBit} : Finset (Fin (t + 3)))ᶜ : Finset (Fin (t + 3))).card).image
        (fun a => deBruijnFieldEmbedding (s := s) S q
            (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
              else false) L.val + a),
        nodalPolynomial H a := by
  rw [vertexEmbed_sum_genericClassOf_eq_sum_lastBitClass t S q L b (nodalPolynomial H)]
  have hfilt : Finset.univ.filter (fun w : Fin (t + 3) → Bool => w (lastBit : Fin (t + 3)) = b) =
      Finset.univ.filter (fun w : Fin (t + 3) → Bool =>
        ∀ j ∈ ({lastBit} : Finset (Fin (t + 3))), w j = (fun _ : Fin (t + 3) => b) j) := by
    apply Finset.filter_congr
    intro w _
    simp
  rw [hfilt]
  exact sum_over_wordBitClass_eq_coset_sum hS hSdeg hs hq hqdeg hcarrier L.val
    ({lastBit} : Finset (Fin (t + 3))) (fun _ => b) (nodalPolynomial H)

/-! ### A sub-section pinning one `Algebra (ZMod 2) (AdjoinRoot q)` instance

`reorderEnum_binarySpanFinset_card` (Part A's `CardinalityBridge`) needs `LinearIndependent (ZMod 2)
…`, which is stated relative to *whatever* `Module (ZMod 2) F` structure is in scope when `F` gets
specialized. `CardinalityBridge` supplies its own via a `local instance : Algebra (ZMod 2) F :=
ZMod.algebra F 2`; `AdjoinRoot q` also carries its *own*, differently-constructed, ambient `Algebra
(ZMod 2) (AdjoinRoot q)`. These are propositionally but not definitionally equal, and asking the
elaborator to unify a `hli` built under one against a call needing the other makes `whnf` time
out. Fixing *this section's* `Algebra (ZMod 2) (AdjoinRoot q)` to `ZMod.algebra (AdjoinRoot q) 2`
(the one `CardinalityBridge` uses) makes both the theorem's own statement (`hli`'s type) and its
internal call agree on one instance. -/

section GenericClassCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

noncomputable local instance instCharPGenericClassCircuit : CharP (AdjoinRoot q) 2 :=
  charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2

noncomputable local instance instAlgebraGenericClassCircuit : Algebra (ZMod 2) (AdjoinRoot q) :=
  ZMod.algebra (AdjoinRoot q) 2

set_option maxHeartbeats 1000000 in
/-- **A polynomial-size circuit for one generic class's `Σ_v`-contribution.** Combines
`genericClassOf_nodalPolynomial_sum_eq_coset_sum` (reindex the class to a coset) with
`coset_nodalPolynomial_sum_circuit_exists` (`PCP.BGHSV05.ConstraintCircuit.NodalSubspace`: a coset
sum of nodal polynomials has an `O(m + d²)` circuit), instantiated at `m = t+2` (the free
coordinates, `Fixedᶜ.card`) and `d = carrierDim - (t+2)` (the fixed/layer coordinates). `hli`
(linear independence of the first `carrierDim` powers of `root q`, discharged by the caller e.g.
from `lowPower_linearIndependent`) and `hc` (that the class's representative lies in the ambient
span) are hypotheses, matching `coset_nodalPolynomial_sum_circuit_exists`'s own interface. -/
theorem genericClassOf_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (b : Bool)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ genericClassOf t L b,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set basis : ℕ → AdjoinRoot q := fun n => (AdjoinRoot.root q) ^ n with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := ({lastBit} : Finset (Fin (t + 3))) with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = t + 2 := by
    rw [hm_def, hFixed_def]
    have := Finset.card_compl ({lastBit} : Finset (Fin (t + 3)))
    simpa using this
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then (fun _ : Fin (t + 3) => b) j
        else false) L.val)
    hcardH hcardW (by rw [heqdim, hHeqCarrier]; exact hc)
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  refine ⟨C, ?_, fun x => ?_⟩
  · rw [hTcard] at hCsize; exact hCsize
  · rw [hCeval, hHeq, ← genericClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L b (binarySpanFinset basis carrierDim)]

set_option maxHeartbeats 1000000 in
/-- **A circuit for the generic-vertex part of `Σ_v`.** Applies
`sum_over_coset_classes_circuit_exists'` (`PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) over the
Fintype `Fin ((t+3)^2) × Bool`, one class per layer and bit (the coset descriptor
`v0`/`m`/`carrierDim-m` from `genericClassOf_nodalPolynomial_circuit_exists`'s proof is the *same*
for every layer, since `Fixed = {lastBit}` never depends on the layer; only the representative `c`
moves), combined with `genericClassOf_nodalPolynomial_sum_eq_coset_sum` to identify each term with
the class sum. `factor L b` is an arbitrary caller-supplied circuit for the (assumed
per-class-constant) local color-constraint factor of class `(L, b)`, as in
`sum_over_coset_classes_circuit_exists`. Setting `factor L b := 0` at every *special* layer (`¬
isGenericLayer t L`) makes this the generic-vertex part of the bundled `Σ_v` constraint. Size:
`(2(t+3)²) · (max_i (factor i).size + 7(t+2) + 4(carrierDim-(t+2))² + 4(carrierDim-(t+2)) + 2 + 1) +
2(t+3)² + 1`, polynomial in `t`, `carrierDim`, and the per-class factor-circuit size, for `2(t+3)²`
classes total. -/
theorem genericLayers_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hc : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factor : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ (2 * (t + 3) ^ 2) *
          ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
            (fun i => (factor i.1 i.2).size +
              (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1))
        + 2 * (t + 3) ^ 2 + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factor L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x := by
  set basis : ℕ → AdjoinRoot q := fun n => (AdjoinRoot.root q) ^ n with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := ({lastBit} : Finset (Fin (t + 3))) with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = t + 2 := by
    rw [hm_def, hFixed_def]
    have := Finset.card_compl ({lastBit} : Finset (Fin (t + 3)))
    simpa using this
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  obtain ⟨C, hCsize, hCeval⟩ := sum_over_coset_classes_circuit_exists'
    (ι := Fin ((t + 3) ^ 2) × Bool)
    (fun _ => v0) (fun _ => m) (fun _ => carrierDim - m)
    (fun i => deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then (fun _ : Fin (t + 3) => i.2) j else false) i.1.val)
    (fun _ => hcardH) (fun _ => hcardW)
    (fun i => by rw [heqdim, hHeqCarrier]; exact hc i.1 i.2)
    (fun i => factor i.1 i.2)
  refine ⟨C, ?_, fun x => ?_⟩
  · refine hCsize.trans ?_
    have hcard : Fintype.card (Fin ((t + 3) ^ 2) × Bool) = 2 * (t + 3) ^ 2 := by
      simp [Fintype.card_prod, mul_comm]
    rw [hcard, hTcard]
  · rw [hCeval, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro L _
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    rw [hHeq, ← genericClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L b (binarySpanFinset basis carrierDim)]

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `genericLayers_nodalPolynomial_circuit_exists`.** Same
generic-layer aggregation, but via `sum_over_coset_classes_circuit_exists_weighted'`: `factor`
now lives at ambient arity `N` (e.g. the local color-constraint factor circuit, which reads other
query coordinates too) and the nodal-polynomial content is evaluated at the nodal sample coordinate
`z emb0` rather than at a bare `x`. This is the shape
`bundledConstraint_term1_eq_weighted_class_sum` needs. -/
theorem genericLayers_nodalPolynomial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hc : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (emb0 : Fin N)
    (factor : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤ (2 * (t + 3) ^ 2) *
          ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
            (fun i => (factor i.1 i.2).size +
              (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1))
        + 2 * (t + 3) ^ 2 + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factor L b).eval z *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0) := by
  set basis : ℕ → AdjoinRoot q := fun n => (AdjoinRoot.root q) ^ n with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := ({lastBit} : Finset (Fin (t + 3))) with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = t + 2 := by
    rw [hm_def, hFixed_def]
    have := Finset.card_compl ({lastBit} : Finset (Fin (t + 3)))
    simpa using this
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  obtain ⟨C, hCsize, hCeval⟩ := sum_over_coset_classes_circuit_exists_weighted'
    (ι := Fin ((t + 3) ^ 2) × Bool)
    (fun _ => v0) (fun _ => m) (fun _ => carrierDim - m)
    (fun i => deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then (fun _ : Fin (t + 3) => i.2) j else false) i.1.val)
    (fun _ => hcardH) (fun _ => hcardW)
    (fun i => by rw [heqdim, hHeqCarrier]; exact hc i.1 i.2)
    emb0
    (fun i => factor i.1 i.2)
  refine ⟨C, ?_, fun z => ?_⟩
  · refine hCsize.trans ?_
    have hcard : Fintype.card (Fin ((t + 3) ^ 2) × Bool) = 2 * (t + 3) ^ 2 := by
      simp [Fintype.card_prod, mul_comm]
    rw [hcard, hTcard]
  · rw [hCeval, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro L _
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    rw [hHeq, ← genericClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L b (binarySpanFinset basis carrierDim)]


end GenericClassCircuit

end GenericVertexCosetWiring

/-! ## Part M: cosets for general fixed-bit classes

`vertexEmbed_sum_genericClassOf_eq_sum_lastBitClass` is specific to fixing the single flip-index
bit. This section generalizes it to fixing an *arbitrary* finite set `P` of original bit positions
to arbitrary values, which is exactly the shape `nodeClassOf`/`family2ResidualClassOf`/etc. use —
letting every finer special-layer class reuse the *same* coset reindexing as the generic
classes did. -/

section GeneralBitClassCosetWiring

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- **The vertex-embedding sum, reindexed through `concreteFrame` to a sum over raw word bits, for
an arbitrary fixed bit-set `P`.** Generalizes `vertexEmbed_sum_genericClassOf_eq_sum_lastBitClass`
(`P = {flipIdxOf t L}`) to any `P : Finset (Fin (t+3))`, `val : Fin (t+3) → Bool`. The reindexed
fixed set on the word side is `P.image (frameCoordEquiv t L.val).symm`. -/
theorem vertexEmbed_sum_bitClassOf_eq_sum_wordBitClass
    {s : ℕ} (S q : Polynomial (ZMod 2)) (L : Fin ((t + 3) ^ 2))
    (P : Finset (Fin (t + 3))) (val : Fin (t + 3) → Bool)
    {M : Type*} [AddCommMonoid M] (g : AdjoinRoot q → M) :
    ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ ∀ p ∈ P, v.bits p = val p),
        g (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2)) S q v) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (t + 3) → Bool =>
          ∀ q' ∈ P.image (fun p => (frameCoordEquiv t L.val).symm p),
            w q' = val ((frameCoordEquiv t L.val) q')),
        g (deBruijnFieldEmbedding (s := s) S q w L.val) := by
  set σ : Fin (t + 3) ≃ Fin (t + 3) := frameCoordEquiv t L.val with hσ_def
  set E : (Fin (t + 3) → Bool) ≃ (Fin (t + 3) → Bool) := wordPrecompEquiv t σ with hE_def
  have hEeq : ∀ bits : Fin (t + 3) → Bool,
      concreteFrame (k := t + 3) ((t + 3) ^ 2) L bits = E bits := by
    intro bits
    rw [hE_def, hσ_def, concreteFrame_eq_wordPrecompEquiv]
  have hEapp : ∀ bits : Fin (t + 3) → Bool, ∀ q' : Fin (t + 3), E bits q' = bits (σ q') := by
    intro bits q'; rfl
  refine Finset.sum_nbij'
    (i := fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => E v.bits)
    (j := fun w : Fin (t + 3) → Bool => vertexOfLayerBits t L (E.symm w))
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro q' hq'
    rw [Finset.mem_image] at hq'
    obtain ⟨p, hp, hqp⟩ := hq'
    rw [hEapp, ← hqp, Equiv.apply_symm_apply]
    exact hv.2 p hp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertexOfLayerBits_layer,
      vertexOfLayerBits_bits]
    intro p hp
    have hmem : σ.symm p ∈ P.image (fun p => σ.symm p) := Finset.mem_image_of_mem _ hp
    have h := hw (σ.symm p) hmem
    rwa [Equiv.apply_symm_apply] at h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    show vertexOfLayerBits t L (E.symm (E v.bits)) = v
    rw [Equiv.symm_apply_apply, ← hv.1]
    rfl
  · intro w _
    show E (vertexOfLayerBits t L (E.symm w)).bits = w
    rw [vertexOfLayerBits_bits, Equiv.apply_symm_apply]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    show g (deBruijnFieldEmbedding (s := s) S q
        (concreteFrame ((t + 3) ^ 2) v.layer v.bits) v.layer.val) =
      g (deBruijnFieldEmbedding (s := s) S q (E v.bits) L.val)
    rw [hv.1, hEeq]

/-- **The image-level companion to `vertexEmbed_sum_bitClassOf_eq_sum_wordBitClass`.** The same
reindexing bijection (`E`/`E.symm`, transported through `vertexOfLayerBits`) carries the
vertex-class `Finset` onto the raw-word-class `Finset`, as a `Finset.image` equality rather than a
`Σ`-equality: the shape `hClassImg` (in `PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) needs, since
a weighted circuit's local factor is evaluated once per class, not summed away. -/
theorem vertexEmbed_image_bitClassOf_eq_image_wordBitClass
    {s : ℕ} (S q : Polynomial (ZMod 2)) (L : Fin ((t + 3) ^ 2))
    (P : Finset (Fin (t + 3))) (val : Fin (t + 3) → Bool) :
    (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ ∀ p ∈ P, v.bits p = val p)).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (Finset.univ.filter (fun w : Fin (t + 3) → Bool =>
        ∀ q' ∈ P.image (fun p => (frameCoordEquiv t L.val).symm p),
          w q' = val ((frameCoordEquiv t L.val) q'))).image
      (fun w => deBruijnFieldEmbedding (s := s) S q w L.val) := by
  set σ : Fin (t + 3) ≃ Fin (t + 3) := frameCoordEquiv t L.val with hσ_def
  set E : (Fin (t + 3) → Bool) ≃ (Fin (t + 3) → Bool) := wordPrecompEquiv t σ with hE_def
  have hEeq : ∀ bits : Fin (t + 3) → Bool,
      concreteFrame (k := t + 3) ((t + 3) ^ 2) L bits = E bits := by
    intro bits
    rw [hE_def, hσ_def, concreteFrame_eq_wordPrecompEquiv]
  have hEapp : ∀ bits : Fin (t + 3) → Bool, ∀ q' : Fin (t + 3), E bits q' = bits (σ q') := by
    intro bits q'; rfl
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hLv, hP⟩ := hv
    rw [Finset.mem_image]
    refine ⟨E v.bits, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro q' hq'
      rw [Finset.mem_image] at hq'
      obtain ⟨p, hp, hqp⟩ := hq'
      rw [hEapp, ← hqp, Equiv.apply_symm_apply]
      exact hP p hp
    · show deBruijnFieldEmbedding (s := s) S q (E v.bits) L.val =
        deBruijnFieldEmbedding (s := s) S q (concreteFrame ((t + 3) ^ 2) v.layer v.bits) v.layer.val
      rw [hLv, hEeq]
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_image]
    refine ⟨vertexOfLayerBits t L (E.symm w), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨rfl, fun p hp => ?_⟩
      show (E.symm w) p = val p
      have hmem : σ.symm p ∈ P.image (fun p => σ.symm p) := Finset.mem_image_of_mem _ hp
      have h := hw (σ.symm p) hmem
      rwa [Equiv.apply_symm_apply] at h
    · show deBruijnFieldEmbedding (s := s) S q (concreteFrame ((t + 3) ^ 2) L (E.symm w)) L.val =
        deBruijnFieldEmbedding (s := s) S q w L.val
      rw [hEeq, Equiv.apply_symm_apply]

/-- **The general per-fixed-bit-set coset-sum identity.** Generalizes
`genericClassOf_nodalPolynomial_sum_eq_coset_sum` (`P = {lastBit}`, constant `val`) to an *arbitrary*
fixed bit-set `P : Finset (Fin (t+3))` and assignment `val : Fin (t+3) → Bool`, composing
`vertexEmbed_sum_bitClassOf_eq_sum_wordBitClass` (reindex vertices to raw words) with
`sum_over_wordBitClass_eq_coset_sum` (Part D: raw words on a fixed coordinate set form a coset). The
finer special-layer classes (`nodeClassOf`, `family2ResidualClassOf`, `family3RootClassOf`,
`family3OtherClassOf`) all go through this lemma. -/
theorem bitClassOf_nodalPolynomial_sum_eq_coset_sum
    {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) (val : Fin (t + 3) → Bool)
    (H : Finset (AdjoinRoot q)) :
    ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ ∀ p ∈ P, v.bits p = val p),
        nodalPolynomial H
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2)) S q v) =
      ∑ a ∈ (binarySpanFinset
          (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
            ((P.image (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
              (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
          ((P.image (fun p => (frameCoordEquiv t L.val).symm p))ᶜ : Finset (Fin (t + 3))).card).image
        (fun a => deBruijnFieldEmbedding (s := s) S q
            (fun j => if j ∈ P.image (fun p => (frameCoordEquiv t L.val).symm p)
              then val ((frameCoordEquiv t L.val) j) else false) L.val + a),
        nodalPolynomial H a := by
  rw [vertexEmbed_sum_bitClassOf_eq_sum_wordBitClass t S q L P val (nodalPolynomial H)]
  exact sum_over_wordBitClass_eq_coset_sum hS hSdeg hs hq hqdeg hcarrier L.val
    (P.image (fun p => (frameCoordEquiv t L.val).symm p))
    (fun j => val ((frameCoordEquiv t L.val) j)) (nodalPolynomial H)

/-- **The image-level analogue of `bitClassOf_nodalPolynomial_sum_eq_coset_sum`**: any
fixed-bit-set vertex class's *image* under `vertexEmbed` is exactly the literal `binarySpanFinset`
coset, not merely equal to it as a sum target. Composes
`vertexEmbed_image_bitClassOf_eq_image_wordBitClass` with `embed_class_eq_coset`. This is the
`hClassImg`-shaped identity `bundledConstraint_circuit_exists`
(`PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) needs for every one of the seven per-family vertex
classes, once each is rewritten to this `P`/`val` shape by its own `..._eq_bitFix` lemma. -/
theorem bitClassOf_image_eq_coset
    {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) (val : Fin (t + 3) → Bool) :
    (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ ∀ p ∈ P, v.bits p = val p)).image
      (fun v => FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
        S q v) =
    (binarySpanFinset
        (reorderEnum (fun n => (AdjoinRoot.root q) ^ n) carrierDim
          ((P.image (fun p => (frameCoordEquiv t L.val).symm p))ᶜ.image
            (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim))))
        ((P.image (fun p => (frameCoordEquiv t L.val).symm p))ᶜ : Finset (Fin (t + 3))).card).image
      (fun a => deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ P.image (fun p => (frameCoordEquiv t L.val).symm p)
            then val ((frameCoordEquiv t L.val) j) else false) L.val + a) := by
  rw [vertexEmbed_image_bitClassOf_eq_image_wordBitClass t S q L P val]
  exact embed_class_eq_coset hcarrier L.val (P.image (fun p => (frameCoordEquiv t L.val).symm p))
    (fun j => val ((frameCoordEquiv t L.val) j))

section BitClassCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

noncomputable local instance instCharPBitClassCircuit : CharP (AdjoinRoot q) 2 :=
  charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2

noncomputable local instance instAlgebraBitClassCircuit : Algebra (ZMod 2) (AdjoinRoot q) :=
  ZMod.algebra (AdjoinRoot q) 2

set_option maxHeartbeats 1000000 in
/-- **A polynomial-size circuit for one arbitrary fixed-bit-set class's `Σ_v`-contribution.**
Generalizes `genericClassOf_nodalPolynomial_circuit_exists` (`P = {lastBit}`) to any `P`/`val`,
using `bitClassOf_nodalPolynomial_sum_eq_coset_sum` in place of
`genericClassOf_nodalPolynomial_sum_eq_coset_sum`. The free-coordinate count is `m = (t+3) - P.card`
(via `card_compl_eq` and the bijection `frameCoordEquiv`), so the circuit has size `O(m +
(carrierDim - m)^2)`, matching `coset_nodalPolynomial_sum_circuit_exists`'s bound at that `m`. -/
theorem bitClassOf_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) (val : Fin (t + 3) → Bool)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ P.image (fun p => (frameCoordEquiv t L.val).symm p)
          then val ((frameCoordEquiv t L.val) j) else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * ((t + 3) - P.card) + 4 * (carrierDim - ((t + 3) - P.card)) ^ 2 +
          4 * (carrierDim - ((t + 3) - P.card)) + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ ∀ p ∈ P, v.bits p = val p),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set basis : ℕ → AdjoinRoot q := fun n => (AdjoinRoot.root q) ^ n with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (by rw [heqdim, hHeqCarrier]; exact hc)
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  refine ⟨C, ?_, fun x => ?_⟩
  · rw [hTcard] at hCsize; exact hCsize
  · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P val (binarySpanFinset basis carrierDim)]

end BitClassCircuit

end GeneralBitClassCosetWiring

/-! ## Part H: the `i' = 0`, `2 ≤ i ≤ t` special-layer class list (`arrival = node`)

The special layers (`¬ isGenericLayer`) split into several sub-families with different
word-dependence (see the module docstring). This part treats the largest sub-family requiring no
dyadic recursion: layers with `i' = 0` and `2 ≤ i ≤ t`. At such a layer, `blankBranch` and
`blankCheck` are forced to `none` (`i ≠ 0`, `i ≠ 1`), `blankSrc` is the constant `true`, and the
only two word-dependent fields are

* `transport`: `transportOf_eq_of_bit_eq` (Part E) shows it depends on the word only through
  the bit at `i' = 0`;
* `arrival = ArrivalKind.node (…, bitField w (t-i+1) 2)`: depends on exactly two more bits, `t-i+1,
  t-i+2` (the two-bit field), plus the single bit `t-i+3` (the `tau` flag): three bits, none
  colliding with bit `0` (since `i ≤ t` gives `t - i + 1 ≥ 1`).

So fixing the four bits `{0, t-i+1, t-i+2, t-i+3}` (an *exact* fix, no dyadic threshold) makes
`vTypeOf` constant, giving `16` classes per layer for the `t - 1` layers `i = 2, …, t`, `O(t)`
classes total.

The remaining special layers are treated in Parts I (`i' = 0`, `i ∈ {t+1, t+2}`), J and K
(`i = 1, i' = 0`), and L (`i = 0`). -/

section NodeSpecialLayerClass

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- Two words agreeing on the natural-number `bitAt` value at an in-range position agree on the
underlying `Bool`. The converse half of `bitAt_of_lt`/`bitAt_eq_one_iff`, needed to convert a
`bitAt`-level class-membership condition into the `Bool`-level hypothesis
`transportOf_eq_of_bit_eq`/`neighborIndexOf_eq_of_bit_eq` want. -/
theorem bits_eq_of_bitAt_eq {k : ℕ} (w w' : Fin k → Bool) (q : ℕ) (hq : q < k)
    (h : bitAt w q = bitAt w' q) : w ⟨q, hq⟩ = w' ⟨q, hq⟩ := by
  rw [bitAt_of_lt w hq, bitAt_of_lt w' hq] at h
  cases hw : w ⟨q, hq⟩ <;> cases hw' : w' ⟨q, hq⟩ <;> simp_all

/-- **`bitAt`-level class membership is exactly `Bool`-level bit-fixing.** Every
`nodeClassOf`/`family2ResidualClassOf`/`family3RootClassOf`/`family3OtherClassOf` uses it to convert
its own `bitAt _ = ite b _` filter shape into the `∀ p ∈ P, v.bits p = val p` shape
`bitClassOf_nodalPolynomial_sum_eq_coset_sum`/`bitClassOf_nodalPolynomial_circuit_exists` want. -/
theorem bitAt_eq_ite_iff {k : ℕ} (w : Fin k → Bool) {q : ℕ} (hq : q < k) (b : Bool) :
    bitAt w q = (if b then 1 else 0) ↔ w ⟨q, hq⟩ = b := by
  rw [bitAt_of_lt w hq]
  cases w ⟨q, hq⟩ <;> cases b <;> simp

/-- Every `bitAt` value (being `≤ 1`) is recovered from the `Bool` deciding whether it equals
`1`. -/
theorem eq_ite_decide_eq_one_of_le_one {n : ℕ} (h : n ≤ 1) :
    n = if decide (n = 1) then 1 else 0 := by
  interval_cases n <;> simp

/-- The converse direction: an `ite`-shaped equation pins down the deciding `Bool`. -/
theorem decide_eq_one_of_ite {b : Bool} {n : ℕ} (h : n = if b then 1 else 0) :
    b = decide (n = 1) := by
  cases b <;> simp_all

/-- A layer with `i' = 0` and `2 ≤ i ≤ t`: `arrival` is a `node` (needing three extra bits),
`transport` depends only on the flip bit (already handled by `transportOf_eq_of_bit_eq`), and
`blankBranch`/`blankCheck` are already forced to `none` (`i ≠ 0`, `i ≠ 1`). -/
def isNodeSpecialLayer (L : Fin ((t + 3) ^ 2)) : Prop :=
  L.val % (t + 3) = 0 ∧ 2 ≤ L.val / (t + 3) ∧ L.val / (t + 3) ≤ t

instance instDecidablePredIsNodeSpecialLayer : DecidablePred (isNodeSpecialLayer t) := by
  unfold isNodeSpecialLayer; infer_instance

/-- **The `vTypeFields` constancy lemma for the `i' = 0`, `2 ≤ i ≤ t` family.** Fixing the bit at
`0` (the flip index) and the three bits `t-i+1, t-i+2, t-i+3` that `arrival`'s `node` case reads
already makes `vTypeFields t i 0` constant. -/
theorem vTypeFields_eq_of_nodeSpecial (i : ℕ) (w w' : Fin (t + 3) → Bool)
    (hi2 : 2 ≤ i) (hit : i ≤ t)
    (hbit0 : w (⟨0, by omega⟩ : Fin (t + 3)) = w' (⟨0, by omega⟩ : Fin (t + 3)))
    (hbit1 : bitAt w (t - i + 1) = bitAt w' (t - i + 1))
    (hbit2 : bitAt w (t - i + 2) = bitAt w' (t - i + 2))
    (hbit3 : bitAt w (t - i + 3) = bitAt w' (t - i + 3)) :
    vTypeFields t i 0 w = vTypeFields t i 0 w' := by
  have hi0 : i ≠ 0 := by omega
  have hi1 : i ≠ 1 := by omega
  have hbf : bitField w (t - i + 1) 2 = bitField w' (t - i + 1) 2 := by
    apply bitField_congr
    intro r hr
    interval_cases r
    · simpa using hbit1
    · have heq : t - i + 1 + 1 = t - i + 2 := by omega
      rw [heq]; exact hbit2
  have harr : arrivalOf t i 0 w = arrivalOf t i 0 w' := by
    unfold arrivalOf
    simp only [ite_eq_right (show ¬ (0:ℕ) ≠ 0 by omega), ite_eq_right hi0, ite_eq_left hit]
    congr 1
    · rw [hbit3]
    · exact Fin.ext hbf
  have htra : transportOf t i 0 w = transportOf t i 0 w' :=
    transportOf_eq_of_bit_eq t i 0 w w' (by omega) hbit0
  have htra2 : (if i ≤ t then transportOf t i 0 w else TransportKind.inert) =
      (if i ≤ t then transportOf t i 0 w' else TransportKind.inert) := by
    simp only [ite_eq_left hit]; exact htra
  have hbb : (if i = 0 then some (decide (bitField w 0 0 = 0)) else none) =
      (if i = 0 then some (decide (bitField w' 0 0 = 0)) else none) := by simp [hi0]
  have hbc : (if i = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some (⟨bitField w t 3, bitField_lt _ _ _⟩ : Fin 8) else none) =
      (if i = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3) then
        some (⟨bitField w' t 3, bitField_lt _ _ _⟩ : Fin 8) else none) := by simp [hi1]
  unfold vTypeFields
  rw [harr, htra2, hbb, hbc]

/-- **The class**, at a layer `L`, fixing the flip bit `0` and the three `arrival`-bits
`t - i + 1, t - i + 2, t - i + 3` (`i := L.val / (t+3)`) to `b0, b1, b2, b3` respectively. -/
def nodeClassOf (L : Fin ((t + 3) ^ 2)) (b0 b1 b2 b3 : Bool) :
    Finset (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :=
  Finset.univ.filter (fun v => v.layer = L ∧
    bitAt v.bits 0 = (if b0 then 1 else 0) ∧
    bitAt v.bits (t - (L.val / (t + 3)) + 1) = (if b1 then 1 else 0) ∧
    bitAt v.bits (t - (L.val / (t + 3)) + 2) = (if b2 then 1 else 0) ∧
    bitAt v.bits (t - (L.val / (t + 3)) + 3) = (if b3 then 1 else 0))

theorem mem_nodeClassOf_iff (L : Fin ((t + 3) ^ 2)) (b0 b1 b2 b3 : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    v ∈ nodeClassOf t L b0 b1 b2 b3 ↔ v.layer = L ∧
      bitAt v.bits 0 = (if b0 then 1 else 0) ∧
      bitAt v.bits (t - (L.val / (t + 3)) + 1) = (if b1 then 1 else 0) ∧
      bitAt v.bits (t - (L.val / (t + 3)) + 2) = (if b2 then 1 else 0) ∧
      bitAt v.bits (t - (L.val / (t + 3)) + 3) = (if b3 then 1 else 0) := by
  simp [nodeClassOf]

/-- **`nodeClassOf` is a fixed-bit-set class.** Converts `nodeClassOf`'s `bitAt _ = ite _`
membership shape into the `∀ p ∈ P, v.bits p = val p` shape
`bitClassOf_nodalPolynomial_sum_eq_coset_sum` needs, at `P = {0, t-i+1, t-i+2, t-i+3}` (`i := L.val
/ (t+3)`). Needs `1 ≤ i ≤ t` (satisfied by both `isNodeSpecialLayer` and, via its own `1 ≤ t`
hypothesis, `isFamily2Layer`) purely to keep the four positions inside `Fin (t+3)` and past position
`0`. -/
theorem nodeClassOf_eq_bitFix (L : Fin ((t + 3) ^ 2)) (i : ℕ) (hL : L.val / (t + 3) = i)
    (hi1 : 1 ≤ i) (hit : i ≤ t) (b0 b1 b2 b3 : Bool) :
    nodeClassOf t L b0 b1 b2 b3 =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t - i + 1, by omega⟩,
            ⟨t - i + 2, by omega⟩, ⟨t - i + 3, by omega⟩} :
            Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then b0
            else if p.val = t - i + 1 then b1
            else if p.val = t - i + 2 then b2 else b3)) := by
  ext v
  rw [mem_nodeClassOf_iff, hL]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, h0, h1, h2, h3⟩
    refine ⟨hLv, ?_⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp <;> subst hp
    · simp only []
      exact (bitAt_eq_ite_iff v.bits (by omega) b0).mp h0
    · simp only [ite_eq_right (by omega : t - i + 1 ≠ 0)]
      exact (bitAt_eq_ite_iff v.bits (by omega) b1).mp h1
    · simp only [ite_eq_right (by omega : t - i + 2 ≠ 0),
      ite_eq_right (by omega : t - i + 2 ≠ t - i + 1)]
      exact (bitAt_eq_ite_iff v.bits (by omega) b2).mp h2
    · simp only [ite_eq_right (by omega : t - i + 3 ≠ 0),
      ite_eq_right (by omega : t - i + 3 ≠ t - i + 1),
      ite_eq_right (by omega : t - i + 3 ≠ t - i + 2)]
      exact (bitAt_eq_ite_iff v.bits (by omega) b3).mp h3
  · rintro ⟨hLv, hall⟩
    have h0 := hall ⟨0, by omega⟩ (by simp)
    have h1 := hall ⟨t - i + 1, by omega⟩ (by simp)
    have h2 := hall ⟨t - i + 2, by omega⟩ (by simp)
    have h3 := hall ⟨t - i + 3, by omega⟩ (by simp)
    simp only [] at h0
    simp only [ite_eq_right (by omega : t - i + 1 ≠ 0)] at h1
    simp only [ite_eq_right (by omega : t - i + 2 ≠ 0),
      ite_eq_right (by omega : t - i + 2 ≠ t - i + 1)] at h2
    simp only [ite_eq_right (by omega : t - i + 3 ≠ 0),
      ite_eq_right (by omega : t - i + 3 ≠ t - i + 1),
      ite_eq_right (by omega : t - i + 3 ≠ t - i + 2)] at h3
    exact ⟨hLv, (bitAt_eq_ite_iff v.bits (by omega) b0).mpr h0,
      (bitAt_eq_ite_iff v.bits (by omega) b1).mpr h1,
      (bitAt_eq_ite_iff v.bits (by omega) b2).mpr h2,
      (bitAt_eq_ite_iff v.bits (by omega) b3).mpr h3⟩

/-- **The partition proof.** Every vertex of layer `L` lies in exactly one of the `16` classes at
`L`, namely the one recording its own four bits. -/
theorem existsUnique_nodeClassOf (L : Fin ((t + 3) ^ 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hv : v.layer = L) :
    ∃! p : Bool × Bool × Bool × Bool,
      v ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine ⟨(decide (bitAt v.bits 0 = 1),
      decide (bitAt v.bits (t - (L.val / (t + 3)) + 1) = 1),
      decide (bitAt v.bits (t - (L.val / (t + 3)) + 2) = 1),
      decide (bitAt v.bits (t - (L.val / (t + 3)) + 3) = 1)), ?_, ?_⟩
  · dsimp only
    rw [mem_nodeClassOf_iff]
    exact ⟨hv, eq_ite_decide_eq_one_of_le_one (bitAt_le_one _ _),
      eq_ite_decide_eq_one_of_le_one (bitAt_le_one _ _),
      eq_ite_decide_eq_one_of_le_one (bitAt_le_one _ _),
      eq_ite_decide_eq_one_of_le_one (bitAt_le_one _ _)⟩
  · rintro ⟨p0, p1, p2, p3⟩ hp
    rw [mem_nodeClassOf_iff] at hp
    obtain ⟨-, h0, h1, h2, h3⟩ := hp
    simp only [Prod.mk.injEq]
    exact ⟨decide_eq_one_of_ite h0, decide_eq_one_of_ite h1, decide_eq_one_of_ite h2,
      decide_eq_one_of_ite h3⟩

/-- **Generic layer-partition-sum lemma.** Given *any* class-index type `κ` and *any*
`classOf : κ → Finset (DeBruijnVertex …)` family (parametrized by a fixed layer `L`) such that
membership implies `v.layer = L` and every `v` of layer `L` lies in a *unique* class (an
`existsUnique` fact, the shape `existsUnique_genericClassOf`, `existsUnique_family3RootClassOf`,
`existsUnique_family3OtherClassOf` and `existsUnique_nodeClassOf` provide), the classes partition
the whole layer's `Σ_v`. `sum_layer_eq_sum_nodeClassOf` and `sum_layer_eq_sum_genericClassOf`
below are instances. -/
theorem sum_layer_eq_sum_classOf {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Type*}
    [AddCommMonoid M] (L : Fin ((t + 3) ^ 2))
    (classOf : κ → Finset (DeBruijnVertex (t + 3) ((t + 3) ^ 2)))
    (hsub : ∀ p (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)), v ∈ classOf p → v.layer = L)
    (hex : ∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2), v.layer = L → ∃! p : κ, v ∈ classOf p)
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v ∈ Finset.univ.filter (fun v => v.layer = L), g v = ∑ p : κ, ∑ v ∈ classOf p, g v := by
  classical
  have hunion : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L) =
      (Finset.univ : Finset κ).biUnion classOf := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hv
      obtain ⟨p, hp⟩ := (hex v hv).exists
      exact ⟨p, hp⟩
    · rintro ⟨p, hp⟩
      exact hsub p v hp
  rw [hunion, Finset.sum_biUnion]
  intro p _ p' _ hpp'
  simp only [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  exact hpp' ((hex v (hsub p v hv)).unique hv hv')

/-- **`nodeClassOf`'s `16` classes partition an entire layer's sum**, for any `M`-valued `g` and
*any* layer `L` (no `isNodeSpecialLayer`/`isFamily2Layer` hypothesis needed, since
`existsUnique_nodeClassOf` holds unconditionally). `Family2`'s aggregation uses this to refine the
single `T = 2` pattern into `family2ResidualClassOf`'s finer classes without double-counting or
dropping vertices. -/
theorem sum_layer_eq_sum_nodeClassOf {M : Type*} [AddCommMonoid M] (L : Fin ((t + 3) ^ 2))
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v ∈ Finset.univ.filter (fun v => v.layer = L), g v =
      ∑ p : Bool × Bool × Bool × Bool, ∑ v ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2, g v := by
  classical
  have hunion : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L) =
      (Finset.univ : Finset (Bool × Bool × Bool × Bool)).biUnion
        (fun p => nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hv
      obtain ⟨p, hp⟩ := (existsUnique_nodeClassOf t L v hv).exists
      exact ⟨p, hp⟩
    · rintro ⟨p, hp⟩
      rw [mem_nodeClassOf_iff] at hp
      exact hp.1
  rw [hunion, Finset.sum_biUnion]
  intro p _ p' _ hpp'
  simp only [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  apply hpp'
  have hLv : v.layer = L := (mem_nodeClassOf_iff t L p.1 p.2.1 p.2.2.1 p.2.2.2 v).mp hv |>.1
  exact (existsUnique_nodeClassOf t L v hLv).unique hv hv'

/-- **`genericClassOf`'s two classes partition an entire layer's sum**, for any `M`-valued `g` and
*any* layer `L` (no genericity hypothesis needed, since `existsUnique_genericClassOf` holds
unconditionally). Used for both the generic-layer family and the `Family1` family, since both use
`genericClassOf` as their fine partition. -/
theorem sum_layer_eq_sum_genericClassOf {M : Type*} [AddCommMonoid M] (L : Fin ((t + 3) ^ 2))
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v ∈ Finset.univ.filter (fun v => v.layer = L), g v =
      ∑ b : Bool, ∑ v ∈ genericClassOf t L b, g v :=
  sum_layer_eq_sum_classOf t L (genericClassOf t L)
    (fun p v hv => ((mem_genericClassOf_iff t L p v).mp hv).1)
    (fun v hv => existsUnique_genericClassOf t L v hv) g

/-- **`vTypeOf` is constant on a node-special class.** -/
theorem vTypeOf_const_on_nodeClassOf (L : Fin ((t + 3) ^ 2)) (hL : isNodeSpecialLayer t L)
    (b0 b1 b2 b3 : Bool) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ nodeClassOf t L b0 b1 b2 b3) (hv' : v' ∈ nodeClassOf t L b0 b1 b2 b3) :
    vTypeOf t v = vTypeOf t v' := by
  rw [mem_nodeClassOf_iff] at hv hv'
  obtain ⟨hLv, h0, h1, h2, h3⟩ := hv
  obtain ⟨hLv', h0', h1', h2', h3'⟩ := hv'
  rw [vTypeOf_eq_vTypeFields, vTypeOf_eq_vTypeFields, hLv, hLv', hL.1]
  exact vTypeFields_eq_of_nodeSpecial t (L.val / (t + 3)) v.bits v'.bits hL.2.1 hL.2.2
    (bits_eq_of_bitAt_eq v.bits v'.bits 0 (by omega) (h0.trans h0'.symm))
    (h1.trans h1'.symm) (h2.trans h2'.symm) (h3.trans h3'.symm)

/-- **`extraInputVertexOf` is constant (`False`) on a node-special class**, by
`not_extraInputVertexOf_of_layer_ne_zero` (general to any layer `≠ 0`). -/
theorem not_extraInputVertexOf_on_nodeClassOf (L : Fin ((t + 3) ^ 2))
    (hL : isNodeSpecialLayer t L) (b0 b1 b2 b3 : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ nodeClassOf t L b0 b1 b2 b3) : ¬ extraInputVertexOf t v := by
  rw [mem_nodeClassOf_iff] at hv
  apply not_extraInputVertexOf_of_layer_ne_zero
  rw [hv.1]
  have h2 := hL.2.1
  exact layer_val_ne_zero_of_generic t (by omega)

/-- **`neighborIndexOf` (hence `selectorZero`/`selectorOne`) is constant on a node-special
class.** -/
theorem neighborIndexOf_const_on_nodeClassOf (S : Polynomial (ZMod 2))
    (L : Fin ((t + 3) ^ 2)) (hL : isNodeSpecialLayer t L) (b0 b1 b2 b3 : Bool) (branch : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ nodeClassOf t L b0 b1 b2 b3) (hv' : v' ∈ nodeClassOf t L b0 b1 b2 b3) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch := by
  rw [mem_nodeClassOf_iff] at hv hv'
  obtain ⟨hLv, h0, -, -, -⟩ := hv
  obtain ⟨hLv', h0', -, -, -⟩ := hv'
  apply neighborIndexOf_eq_of_bit_eq t S v v' branch (hLv.trans hLv'.symm)
  have hlt : v'.layer.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
  have hbAt : bitAt v.bits (v'.layer.val % (t + 3)) = bitAt v'.bits (v'.layer.val % (t + 3)) := by
    rw [hLv', hL.1]
    exact h0.trans h0'.symm
  exact bits_eq_of_bitAt_eq v.bits v'.bits (v'.layer.val % (t + 3)) hlt hbAt

/-- **The class-count bound.** The node-special layers number at most `t`. -/
theorem card_isNodeSpecialLayer_le (t : ℕ) :
    (Finset.univ.filter (isNodeSpecialLayer t)).card ≤ t := by
  have hle : (Finset.univ.filter (isNodeSpecialLayer t)).card ≤ (Finset.Icc 2 t).card :=
    Finset.card_le_card_of_injOn (fun L : Fin ((t + 3) ^ 2) => L.val / (t + 3))
      (fun L hL => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isNodeSpecialLayer] at hL
        simp only [Finset.mem_coe, Finset.mem_Icc]
        exact hL.2)
      (fun L1 hL1 L2 hL2 heq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isNodeSpecialLayer] at hL1 hL2
        have heq' : L1.val / (t + 3) = L2.val / (t + 3) := heq
        have e1 := Nat.div_add_mod L1.val (t + 3)
        have e2 := Nat.div_add_mod L2.val (t + 3)
        rw [hL1.1] at e1
        rw [hL2.1] at e2
        rw [heq'] at e1
        apply Fin.ext
        rw [← e1]; exact e2)
  refine hle.trans (by rw [Nat.card_Icc]; omega)

section NodeClassCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

noncomputable local instance instCharPNodeClassCircuit : CharP (AdjoinRoot q) 2 :=
  charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2

noncomputable local instance instAlgebraNodeClassCircuit : Algebra (ZMod 2) (AdjoinRoot q) :=
  ZMod.algebra (AdjoinRoot q) 2

set_option maxHeartbeats 1000000 in
/-- **A polynomial-size circuit for one `nodeClassOf` class's `Σ_v`-contribution.** Combines
`nodeClassOf_eq_bitFix` (recognize the class as a `4`-bit fixed-bit-set class) with
`bitClassOf_nodalPolynomial_circuit_exists` (`Part M`'s general fixed-bit-set circuit). Covers both
`isNodeSpecialLayer` (`i` ranging over `2, …, t`) and, via its own `1 ≤ t` hypothesis, `14` of the
`16` `isFamily2Layer` patterns (`i = 1`) — the same class list serves both families since
`nodeClassOf` does not care which family its layer belongs to. -/
theorem nodeClassOf_nodalPolynomial_circuit_exists
    {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (i : ℕ) (hL : L.val / (t + 3) = i) (hi1 : 1 ≤ i) (hit : i ≤ t)
    (b0 b1 b2 b3 : Bool)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, by omega⟩, ⟨t - i + 2, by omega⟩,
              ⟨t - i + 3, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then b0
            else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
            else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ nodeClassOf t L b0 b1 b2 b3,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  have h01 : (⟨0, by omega⟩ : Fin (t + 3)) ≠ ⟨t - i + 1, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  have h02 : (⟨0, by omega⟩ : Fin (t + 3)) ≠ ⟨t - i + 2, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  have h03 : (⟨0, by omega⟩ : Fin (t + 3)) ≠ ⟨t - i + 3, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  have h12 : (⟨t - i + 1, by omega⟩ : Fin (t + 3)) ≠ ⟨t - i + 2, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  have h13 : (⟨t - i + 1, by omega⟩ : Fin (t + 3)) ≠ ⟨t - i + 3, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  have h23 : (⟨t - i + 2, by omega⟩ : Fin (t + 3)) ≠ ⟨t - i + 3, by omega⟩ := by
    simp only [ne_eq, Fin.mk.injEq]; omega
  have hPcard : (({⟨0, by omega⟩, ⟨t - i + 1, by omega⟩, ⟨t - i + 2, by omega⟩,
      ⟨t - i + 3, by omega⟩} : Finset (Fin (t + 3)))).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp []),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  rw [nodeClassOf_eq_bitFix t L i hL hi1 hit]
  set P : Finset (Fin (t + 3)) := {⟨0, by omega⟩, ⟨t - i + 1, by omega⟩, ⟨t - i + 2, by omega⟩,
      ⟨t - i + 3, by omega⟩} with hP_def
  set val : Fin (t + 3) → Bool := fun j => if j.val = 0 then b0
    else if j.val = t - i + 1 then b1 else if j.val = t - i + 2 then b2 else b3 with hval_def
  set basis : ℕ → AdjoinRoot q := fun n => (AdjoinRoot.root q) ^ n with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (by rw [heqdim, hHeqCarrier]; exact hc)
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  refine ⟨C, ?_, fun x => ?_⟩
  · rw [hTcard, hPcard] at hCsize
    refine hCsize.trans_eq ?_
    congr 2
  · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P val (binarySpanFinset basis carrierDim)]

/-- A `Fin (t+3)` bound proof that does not depend on any bound on `i`: `t - i + 1` (respectively
`+2`) never reaches `t + 3` regardless of `i`. These are named helpers rather than `by omega`
inlined into a nested `∀`-type, because an inlined tactic block there does not see hypotheses bound
earlier in the same `∀`-chain; any needed hypothesis (like `hi1` below) is passed explicitly. -/
private theorem tsub_one_lt_add_three (t i : ℕ) : t - i + 1 < t + 3 := by omega

private theorem tsub_two_lt_add_three (t i : ℕ) : t - i + 2 < t + 3 := by omega

/-- Unlike the `+1`/`+2` cases, `t - i + 3 < t + 3` needs `1 ≤ i ≤ t`. -/
private theorem tsub_three_lt_add_three (t i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ t) :
    t - i + 3 < t + 3 := by omega

set_option maxHeartbeats 1000000 in
/-- **The node-special-layer family's aggregated `Σ_v`-contribution.** Combines
`nodeClassOf_nodalPolynomial_circuit_exists` (one circuit per `(L, b0, b1, b2, b3)` class, at every
`L` with `isNodeSpecialLayer t L`) with `sum_circuit_exists_of_fintype`
(`PCP.BGHSV05.ConstraintCircuit.NodalSubspace`), over all `≤ t` node-special layers times all `16`
bit-patterns. `factor` is the caller-supplied per-class local-constraint circuit, as in
`genericLayers_nodalPolynomial_circuit_exists`. -/
theorem nodeSpecialLayers_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hc : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factor : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool → Bool →
      AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ (t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
            isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
          (fun i => (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
        (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1) + 1)
        + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factor L b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x := by
  classical
  set Bsup : ℕ := (Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ×
      Bool × Bool × Bool × Bool)).sup
    (fun i => (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) with hBsup_def
  set B0 : ℕ := 7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2
    with hB0_def
  have hcard : Fintype.card {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ≤ t := by
    rw [Fintype.card_subtype]; exact card_isNodeSpecialLayer_le t
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype
    (ι := {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)
    (fun i x => (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).eval (fun _ => x) *
      (∑ v ∈ nodeClassOf t i.1.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval x)
    (Bsup + B0 + 1)
    (fun i => by
      obtain ⟨L, hL⟩ := i.1
      obtain ⟨b0, b1, b2, b3⟩ := i.2
      obtain ⟨hLmod, hLlo, hLhi⟩ := hL
      have hi1 : 1 ≤ L.val / (t + 3) := by omega
      obtain ⟨D, hDsize, hDeval⟩ := nodeClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq
        hqdeg hcarrier hli L (L.val / (t + 3)) rfl hi1 hLhi b0 b1 b2 b3
        (hc L (L.val / (t + 3)) rfl hi1 hLhi b0 b1 b2 b3)
      refine ⟨AlgCircuit.mul (factor ⟨L, hLmod, hLlo, hLhi⟩ b0 b1 b2 b3) D, ?_, fun x => ?_⟩
      · have hle : (factor ⟨L, hLmod, hLlo, hLhi⟩ b0 b1 b2 b3).size ≤ Bsup :=
          Finset.le_sup (f := fun i : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ×
              Bool × Bool × Bool × Bool =>
            (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size)
            (Finset.mem_univ (⟨⟨L, hLmod, hLlo, hLhi⟩, b0, b1, b2, b3⟩ :
              {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool))
        simp only [AlgCircuit.size]
        omega
      · simp only [AlgCircuit.eval]
        rw [hDeval])
  refine ⟨C, ?_, fun x => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card ({L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ×
        Bool × Bool × Bool × Bool) =
        Fintype.card {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} * 16 := by
      simp [Fintype.card_prod]
    rw [h1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 16 hcard)) 1
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `nodeSpecialLayers_nodalPolynomial_circuit_exists`.** Same
node-special-layer aggregation, but via `sum_circuit_exists_of_fintype_weighted` (arity-`N` generic
sum-of-circuits) with each per-class content circuit `D` (still built at arity `1` by
`nodeClassOf_nodalPolynomial_circuit_exists`) lifted into the ambient arity via
`AlgCircuit.mapVar (fun _ : Fin 1 => emb0)` before multiplying by the ambient-arity `factor`,
as in `sum_over_coset_classes_circuit_exists_weighted`. -/
theorem nodeSpecialLayers_nodalPolynomial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hc : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (emb0 : Fin N)
    (factor : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool → Bool →
      AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤ (t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
            isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
          (fun i => (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
        (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1) + 1)
        + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factor L b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0) := by
  classical
  set Bsup : ℕ := (Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ×
      Bool × Bool × Bool × Bool)).sup
    (fun i => (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) with hBsup_def
  set B0 : ℕ := 7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2
    with hB0_def
  have hcard : Fintype.card {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ≤ t := by
    rw [Fintype.card_subtype]; exact card_isNodeSpecialLayer_le t
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype_weighted
    (ι := {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)
    (N := N)
    (fun i z => (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).eval z *
      (∑ v ∈ nodeClassOf t i.1.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval (z emb0))
    (Bsup + B0 + 1)
    (fun i => by
      obtain ⟨L, hL⟩ := i.1
      obtain ⟨b0, b1, b2, b3⟩ := i.2
      obtain ⟨hLmod, hLlo, hLhi⟩ := hL
      have hi1 : 1 ≤ L.val / (t + 3) := by omega
      obtain ⟨D, hDsize, hDeval⟩ := nodeClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq
        hqdeg hcarrier hli L (L.val / (t + 3)) rfl hi1 hLhi b0 b1 b2 b3
        (hc L (L.val / (t + 3)) rfl hi1 hLhi b0 b1 b2 b3)
      refine ⟨AlgCircuit.mul (factor ⟨L, hLmod, hLlo, hLhi⟩ b0 b1 b2 b3)
        (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D), ?_, fun z => ?_⟩
      · have hle : (factor ⟨L, hLmod, hLlo, hLhi⟩ b0 b1 b2 b3).size ≤ Bsup :=
          Finset.le_sup (f := fun i : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ×
              Bool × Bool × Bool × Bool =>
            (factor i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size)
            (Finset.mem_univ (⟨⟨L, hLmod, hLlo, hLhi⟩, b0, b1, b2, b3⟩ :
              {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool))
        simp only [AlgCircuit.size, AlgCircuit.size_mapVar]
        omega
      · simp only [AlgCircuit.eval]
        rw [AlgCircuit.eval_mapVar]
        exact congrArg (fun w => (factor ⟨L, hLmod, hLlo, hLhi⟩ b0 b1 b2 b3).eval z * w)
          (hDeval (z emb0)))
  refine ⟨C, ?_, fun z => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card ({L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} ×
        Bool × Bool × Bool × Bool) =
        Fintype.card {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} * 16 := by
      simp [Fintype.card_prod]
    rw [h1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 16 hcard)) 1
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

end NodeClassCircuit

end NodeSpecialLayerClass

/-! ## Part I: the `i' = 0`, `i ∈ {t+1, t+2}` special-layer class list (`vTypeOf` fully constant)

At such a layer `arrival` is `leaf` (`i = t+1`) or `inert` (`i = t+2`) regardless of `w`;
`transport` is `inert` since `i ≤ t` fails; `blankBranch` is `none` since `i ≠ 0`; and `blankCheck`
is `none` *provided* `i ≠ 1` (needed to rule out the `t = 0` collision, where `i = t+1 = 1` would
coincide with Part J's family below; `isFamily1Layer` assumes `i ≠ 1` explicitly). So `vTypeOf` is
constant on the **whole fiber** of such a layer, with no bit-fixing at all; the only reason to still
split by the flip bit `0` (reusing `genericClassOf`, valid at any layer per
`neighborIndexOf_const_on_genericClassOf`) is to keep `selectorZero`/`selectorOne` constant too. -/

section Family1Layer

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- A layer with `i' = 0`, `i > t` (hence `i ∈ {t+1, t+2}`, the only values `< t + 3`), and `i ≠ 1`
(ruling out the `t = 0` collision with Part J's single layer). -/
def isFamily1Layer (L : Fin ((t + 3) ^ 2)) : Prop :=
  L.val % (t + 3) = 0 ∧ t < L.val / (t + 3) ∧ L.val / (t + 3) ≠ 1

instance instDecidablePredIsFamily1Layer : DecidablePred (isFamily1Layer t) := by
  unfold isFamily1Layer; infer_instance

/-- **The `vTypeFields` constancy lemma for the `i' = 0`, `i > t`, `i ≠ 1` family.** Every field is
independent of `w` entirely (not merely constant across a bit-fixed class). -/
theorem vTypeFields_eq_of_family1 (i : ℕ) (w w' : Fin (t + 3) → Bool)
    (ht : t < i) (hi1 : i ≠ 1) :
    vTypeFields t i 0 w = vTypeFields t i 0 w' := by
  have hi0 : i ≠ 0 := by omega
  have hnle : ¬ i ≤ t := by omega
  have harr : arrivalOf t i 0 w = arrivalOf t i 0 w' := by
    unfold arrivalOf
    simp [hi0, hnle]
  have htra2 : (if i ≤ t then transportOf t i 0 w else TransportKind.inert) =
      (if i ≤ t then transportOf t i 0 w' else TransportKind.inert) := by
    simp [hnle]
  have hbb : (if i = 0 then some (decide (bitField w 0 0 = 0)) else none) =
      (if i = 0 then some (decide (bitField w' 0 0 = 0)) else none) := by simp [hi0]
  have hbc : (if i = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some (⟨bitField w t 3, bitField_lt _ _ _⟩ : Fin 8) else none) =
      (if i = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3) then
        some (⟨bitField w' t 3, bitField_lt _ _ _⟩ : Fin 8) else none) := by simp [hi1]
  unfold vTypeFields
  rw [harr, htra2, hbb, hbc]

/-- **`vTypeOf` is constant on a `family1` layer's generic (flip-bit) class.** -/
theorem vTypeOf_const_on_genericClassOf_family1 (L : Fin ((t + 3) ^ 2)) (hL : isFamily1Layer t L)
    (b : Bool) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ genericClassOf t L b) (hv' : v' ∈ genericClassOf t L b) :
    vTypeOf t v = vTypeOf t v' := by
  rw [mem_genericClassOf_iff] at hv hv'
  rw [vTypeOf_eq_vTypeFields, vTypeOf_eq_vTypeFields, hv.1, hv'.1, hL.1]
  exact vTypeFields_eq_of_family1 t (L.val / (t + 3)) v.bits v'.bits hL.2.1 hL.2.2

/-- **`extraInputVertexOf` is constant (`False`) on a `family1` layer's generic class.** -/
theorem not_extraInputVertexOf_on_genericClassOf_family1 (L : Fin ((t + 3) ^ 2))
    (hL : isFamily1Layer t L) (b : Bool) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ genericClassOf t L b) : ¬ extraInputVertexOf t v := by
  rw [mem_genericClassOf_iff] at hv
  apply not_extraInputVertexOf_of_layer_ne_zero
  rw [hv.1]
  exact layer_val_ne_zero_of_generic t (by have := hL.2.1; omega)

/-- **`neighborIndexOf` is constant on a `family1` layer's generic class**: this is just
`neighborIndexOf_const_on_genericClassOf`, valid at *any* layer, restated here for discoverability
alongside this family's other constancy lemmas. -/
theorem neighborIndexOf_const_on_genericClassOf_family1 (S : Polynomial (ZMod 2))
    (L : Fin ((t + 3) ^ 2)) (b branch : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ genericClassOf t L b) (hv' : v' ∈ genericClassOf t L b) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch :=
  neighborIndexOf_const_on_genericClassOf t S L b branch v v' hv hv'

/-- **The class-count bound.** The `family1` layers number at most `2`. -/
theorem card_isFamily1Layer_le (t : ℕ) :
    (Finset.univ.filter (isFamily1Layer t)).card ≤ 2 := by
  have hle : (Finset.univ.filter (isFamily1Layer t)).card ≤ (Finset.Icc (t + 1) (t + 2)).card :=
    Finset.card_le_card_of_injOn (fun L : Fin ((t + 3) ^ 2) => L.val / (t + 3))
      (fun L hL => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isFamily1Layer] at hL
        simp only [Finset.mem_coe, Finset.mem_Icc]
        have h3 : 0 < t + 3 := by omega
        have hlt : L.val < (t + 3) * (t + 3) := by
          have := L.isLt; simpa [pow_two] using this
        have hdiv : L.val / (t + 3) < t + 3 := (Nat.div_lt_iff_lt_mul h3).mpr hlt
        exact ⟨hL.2.1, by omega⟩)
      (fun L1 hL1 L2 hL2 heq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isFamily1Layer] at hL1 hL2
        have heq' : L1.val / (t + 3) = L2.val / (t + 3) := heq
        have e1 := Nat.div_add_mod L1.val (t + 3)
        have e2 := Nat.div_add_mod L2.val (t + 3)
        rw [hL1.1] at e1
        rw [hL2.1] at e2
        rw [heq'] at e1
        apply Fin.ext
        rw [← e1]; exact e2)
  refine hle.trans (by rw [Nat.card_Icc]; omega)

section Family1Circuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

noncomputable local instance instCharPFamily1Circuit : CharP (AdjoinRoot q) 2 :=
  charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2

noncomputable local instance instAlgebraFamily1Circuit : Algebra (ZMod 2) (AdjoinRoot q) :=
  ZMod.algebra (AdjoinRoot q) 2

set_option maxHeartbeats 1000000 in
/-- **A polynomial-size circuit for one `family1` layer's generic class's `Σ_v`-contribution.**
`genericClassOf_nodalPolynomial_circuit_exists` is already unconditional in `L` (fixing only the
flip bit needs no genericity hypothesis), so this is a restatement under the `family1` name. -/
theorem family1ClassOf_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (b : Bool)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ genericClassOf t L b,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x :=
  genericClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli L b hc

set_option maxHeartbeats 1000000 in
/-- **The `Family1` family's aggregated `Σ_v`-contribution.** Combines
`family1ClassOf_nodalPolynomial_circuit_exists` (one circuit per `(L, b)` class, at every `L`
with `isFamily1Layer t L`) with `sum_circuit_exists_of_fintype`, over all `≤ 2` `Family1` layers
times both bits. -/
theorem family1Layers_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hc : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factor : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ (2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
            isFamily1Layer t L} × Bool)).sup (fun i => (factor i.1 i.2).size) +
        (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1) + 1)
        + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factor L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x := by
  classical
  set Bsup : ℕ := (Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool)).sup
    (fun i => (factor i.1 i.2).size) with hBsup_def
  set B0 : ℕ := 7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2
    with hB0_def
  have hcard : Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} ≤ 2 := by
    rw [Fintype.card_subtype]; exact card_isFamily1Layer_le t
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype
    (ι := {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool)
    (fun i x => (factor i.1 i.2).eval (fun _ => x) *
      (∑ v ∈ genericClassOf t i.1.1 i.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval x)
    (Bsup + B0 + 1)
    (fun i => by
      obtain ⟨L, hL⟩ := i.1
      obtain ⟨D, hDsize, hDeval⟩ := family1ClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq
        hqdeg hcarrier hli L i.2 (hc L hL i.2)
      refine ⟨AlgCircuit.mul (factor ⟨L, hL⟩ i.2) D, ?_, fun x => ?_⟩
      · have hle : (factor ⟨L, hL⟩ i.2).size ≤ Bsup :=
          Finset.le_sup (f := fun i : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool =>
            (factor i.1 i.2).size) (Finset.mem_univ (⟨L, hL⟩, i.2))
        simp only [AlgCircuit.size]
        omega
      · simp only [AlgCircuit.eval]
        rw [hDeval])
  refine ⟨C, ?_, fun x => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card ({L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool) =
        Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} * 2 := by
      simp [Fintype.card_prod]
    rw [h1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hcard)) 1
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `family1Layers_nodalPolynomial_circuit_exists`.** Same
`Family1`-layer aggregation, but via `sum_circuit_exists_of_fintype_weighted` with the per-class
content circuit lifted into the ambient arity via `AlgCircuit.mapVar (fun _ : Fin 1 => emb0)`. -/
theorem family1Layers_nodalPolynomial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hc : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (emb0 : Fin N)
    (factor : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤ (2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
            isFamily1Layer t L} × Bool)).sup (fun i => (factor i.1 i.2).size) +
        (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1) + 1)
        + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factor L b).eval z *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0) := by
  classical
  set Bsup : ℕ := (Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool)).sup
    (fun i => (factor i.1 i.2).size) with hBsup_def
  set B0 : ℕ := 7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2
    with hB0_def
  have hcard : Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} ≤ 2 := by
    rw [Fintype.card_subtype]; exact card_isFamily1Layer_le t
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype_weighted
    (ι := {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool)
    (N := N)
    (fun i z => (factor i.1 i.2).eval z *
      (∑ v ∈ genericClassOf t i.1.1 i.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval (z emb0))
    (Bsup + B0 + 1)
    (fun i => by
      obtain ⟨L, hL⟩ := i.1
      obtain ⟨D, hDsize, hDeval⟩ := family1ClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq
        hqdeg hcarrier hli L i.2 (hc L hL i.2)
      refine ⟨AlgCircuit.mul (factor ⟨L, hL⟩ i.2) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
        ?_, fun z => ?_⟩
      · have hle : (factor ⟨L, hL⟩ i.2).size ≤ Bsup :=
          Finset.le_sup (f := fun i : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool =>
            (factor i.1 i.2).size) (Finset.mem_univ (⟨L, hL⟩, i.2))
        simp only [AlgCircuit.size, AlgCircuit.size_mapVar]
        omega
      · simp only [AlgCircuit.eval]
        rw [AlgCircuit.eval_mapVar]
        exact congrArg (fun w => (factor ⟨L, hL⟩ i.2).eval z * w) (hDeval (z emb0)))
  refine ⟨C, ?_, fun z => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card ({L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} × Bool) =
        Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} * 2 := by
      simp [Fintype.card_prod]
    rw [h1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hcard)) 1
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

end Family1Circuit

end Family1Layer

/-! ## Part J: the `i = 1 ∧ i' = 0` special-layer class list (Part H's bits, plus `blankCheck`)

At this single layer `arrival` is `ArrivalKind.node` reading the *same* three bits `t, t+1, t+2`
Part H's family reads (with `i = 1`: `t - i + 1 = t`, etc.), and `transport`/`blankBranch` behave
exactly as in Part H. The one new field is `blankCheck`, forced to `none` everywhere else but live
here: it fires when `2^(t+1)+2 ≤ bitField w 0 (t+3)`. Writing `T := bitField w t 3` (the same
`arrival` value) and `K := bitField w 0 t` (the complementary low bits, `bitField_split`), the
threshold reduces (`family2_threshold_iff_T_ge_three`, given `1 ≤ t`) to *exactly* `3 ≤ T`, with
**no** residual dependence on `K`, in every case except `T = 2`, where it depends on `K ≥ 2`. This
section treats the `14` of `16` bit-patterns with `T ≠ 2`; the remaining `2` (`b0 ∈ {true,false}`,
`(b1,b2,b3) = (false,true,false)`) are treated in Part K (`Family2ResidualLayer`), via the further
split on `bitField w 1 (t-1)`. -/

section Family2Layer

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- The `3`-bit field `bitField w lo 3` written out as its three bits, least-significant first. -/
theorem bitField_three_eq {k : ℕ} (w : Fin k → Bool) (lo : ℕ) :
    bitField w lo 3 = bitAt w lo + 2 * bitAt w (lo + 1) + 4 * bitAt w (lo + 2) := by
  have h1 : bitField w lo 1 = bitAt w lo := bitField_one w lo
  have h2 : bitField w lo 2 = bitField w lo 1 + 2 ^ 1 * bitAt w (lo + 1) := bitField_succ w lo 1
  have h3 : bitField w lo 3 = bitField w lo 2 + 2 ^ 2 * bitAt w (lo + 2) := bitField_succ w lo 2
  rw [h3, h2, h1]; ring

/-- The `T = 2` pattern is exactly `(b1, b2, b3) = (false, true, false)`. -/
theorem bitField_three_ne_two_of_ne_pattern {b1 b2 b3 : Bool}
    (h : ¬ (b1 = false ∧ b2 = true ∧ b3 = false)) :
    (if b1 then 1 else 0) + 2 * (if b2 then 1 else 0) + 4 * (if b3 then 1 else 0) ≠ 2 := by
  cases b1 <;> cases b2 <;> cases b3 <;> revert h <;> decide

/-- **`blankCheck`'s threshold, given `T ≠ 2` and `1 ≤ t`, reduces to `3 ≤ T`.** No dependence on
the complementary bits `K := bitField w 0 t` survives once `T ≠ 2` is excluded. -/
theorem family2_threshold_iff_T_ge_three (w : Fin (t + 3) → Bool) (ht : 1 ≤ t)
    (hT2 : bitField w t 3 ≠ 2) :
    (2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)) ↔ 3 ≤ bitField w t 3 := by
  have hsplit : bitField w 0 (t + 3) = bitField w 0 t + 2 ^ t * bitField w t 3 := by
    simpa using bitField_split w 0 t 3
  have hK : bitField w 0 t < 2 ^ t := bitField_lt w 0 t
  have hT : bitField w t 3 < 2 ^ 3 := bitField_lt w t 3
  have h2t : 2 ≤ 2 ^ t := by
    calc (2:ℕ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hpow : (2:ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  rw [hsplit, hpow]
  set T := bitField w t 3
  set K := bitField w 0 t
  interval_cases T <;> omega

/-- A layer with `i = 1`, `i' = 0` (a single layer). -/
def isFamily2Layer (L : Fin ((t + 3) ^ 2)) : Prop :=
  L.val % (t + 3) = 0 ∧ L.val / (t + 3) = 1

instance instDecidablePredIsFamily2Layer : DecidablePred (isFamily2Layer t) := by
  unfold isFamily2Layer; infer_instance

/-- **The `vTypeFields` constancy lemma for `i = 1, i' = 0`, `T ≠ 2` family.** Fixing the flip bit
`0` and the three `arrival` bits `t, t+1, t+2` makes `vTypeFields t 1 0` constant, provided the
resulting arrival value `T := bitField w t 3` is not `2`. -/
theorem vTypeFields_eq_of_family2 (w w' : Fin (t + 3) → Bool) (ht : 1 ≤ t)
    (hbit0 : w (⟨0, by omega⟩ : Fin (t + 3)) = w' (⟨0, by omega⟩ : Fin (t + 3)))
    (hbit1 : bitAt w t = bitAt w' t)
    (hbit2 : bitAt w (t + 1) = bitAt w' (t + 1))
    (hbit3 : bitAt w (t + 2) = bitAt w' (t + 2))
    (hT2 : bitField w t 3 ≠ 2) :
    vTypeFields t 1 0 w = vTypeFields t 1 0 w' := by
  have hbf : bitField w t 3 = bitField w' t 3 := by
    apply bitField_congr
    intro r hr
    interval_cases r
    · simpa using hbit1
    · simpa using hbit2
    · simpa using hbit3
  have hT2' : bitField w' t 3 ≠ 2 := hbf ▸ hT2
  have harr : arrivalOf t 1 0 w = arrivalOf t 1 0 w' := by
    unfold arrivalOf
    simp only [ite_eq_right (show ¬ (0:ℕ) ≠ 0 by omega), ite_eq_right (show ¬ (1:ℕ) = 0 by omega),
      ite_eq_left ht]
    have e1 : t - 1 + 1 = t := by omega
    have e2 : t - 1 + 1 + 1 = t + 1 := by omega
    have e3 : t - 1 + 3 = t + 2 := by omega
    have hbf2 : bitField w (t - 1 + 1) 2 = bitField w' (t - 1 + 1) 2 := by
      apply bitField_congr
      intro r hr
      interval_cases r
      · simpa [e1] using hbit1
      · rw [e2]; exact hbit2
    have hbit3' : bitAt w (t - 1 + 3) = bitAt w' (t - 1 + 3) := by rw [e3]; exact hbit3
    congr 1
    · rw [hbit3']
    · exact Fin.ext hbf2
  have htra : transportOf t 1 0 w = transportOf t 1 0 w' :=
    transportOf_eq_of_bit_eq t 1 0 w w' (by omega) hbit0
  have htra2 : (if (1:ℕ) ≤ t then transportOf t 1 0 w else TransportKind.inert) =
      (if (1:ℕ) ≤ t then transportOf t 1 0 w' else TransportKind.inert) := by
    rw [ite_eq_left ht, ite_eq_left ht]; exact htra
  have hbb : (if (1:ℕ) = 0 then some (decide (bitField w 0 0 = 0)) else none) =
      (if (1:ℕ) = 0 then some (decide (bitField w' 0 0 = 0)) else none) := by simp
  have hw : (2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)) ↔ 3 ≤ bitField w t 3 :=
    family2_threshold_iff_T_ge_three t w ht hT2
  have hw' : (2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3)) ↔ 3 ≤ bitField w' t 3 :=
    family2_threshold_iff_T_ge_three t w' ht hT2'
  have hthresh : (2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)) ↔
      (2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3)) := by rw [hw, hw', hbf]
  have hbc : (if (1:ℕ) = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some (⟨bitField w t 3, bitField_lt _ _ _⟩ : Fin 8) else none) =
      (if (1:ℕ) = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3) then
        some (⟨bitField w' t 3, bitField_lt _ _ _⟩ : Fin 8) else none) := by
    by_cases hth : 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)
    · rw [ite_eq_left ⟨rfl, rfl, hth⟩, ite_eq_left ⟨rfl, rfl, hthresh.mp hth⟩]
      congr 1; exact Fin.ext hbf
    · rw [ite_eq_right (fun h => hth h.2.2), ite_eq_right (fun h => hth (hthresh.mpr h.2.2))]
  unfold vTypeFields
  rw [harr, htra2, hbb, hbc]

/-- **`vTypeOf` is constant on the `family2` layer's `nodeClassOf` class**, for the `14` bit
patterns with `(b1, b2, b3) ≠ (false, true, false)`. -/
theorem vTypeOf_const_on_nodeClassOf_family2 (L : Fin ((t + 3) ^ 2)) (hL : isFamily2Layer t L)
    (ht : 1 ≤ t) (b0 b1 b2 b3 : Bool) (hT2 : ¬ (b1 = false ∧ b2 = true ∧ b3 = false))
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ nodeClassOf t L b0 b1 b2 b3) (hv' : v' ∈ nodeClassOf t L b0 b1 b2 b3) :
    vTypeOf t v = vTypeOf t v' := by
  rw [mem_nodeClassOf_iff] at hv hv'
  obtain ⟨hLv, h0, h1, h2, h3⟩ := hv
  obtain ⟨hLv', h0', h1', h2', h3'⟩ := hv'
  rw [hL.2] at h1 h2 h3 h1' h2' h3'
  have e1 : t - 1 + 1 = t := by omega
  have e2 : t - 1 + 2 = t + 1 := by omega
  have e3 : t - 1 + 3 = t + 2 := by omega
  rw [e1] at h1 h1'
  rw [e2] at h2 h2'
  rw [e3] at h3 h3'
  rw [vTypeOf_eq_vTypeFields, vTypeOf_eq_vTypeFields, hLv, hLv', hL.1, hL.2]
  apply vTypeFields_eq_of_family2 t v.bits v'.bits ht
    (bits_eq_of_bitAt_eq v.bits v'.bits 0 (by omega) (h0.trans h0'.symm))
    (h1.trans h1'.symm) (h2.trans h2'.symm) (h3.trans h3'.symm)
  rw [bitField_three_eq, h1, h2, h3]
  exact bitField_three_ne_two_of_ne_pattern hT2

/-- **`extraInputVertexOf` is constant (`False`) on the `family2` layer's class.** -/
theorem not_extraInputVertexOf_on_nodeClassOf_family2 (L : Fin ((t + 3) ^ 2))
    (hL : isFamily2Layer t L) (b0 b1 b2 b3 : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ nodeClassOf t L b0 b1 b2 b3) : ¬ extraInputVertexOf t v := by
  rw [mem_nodeClassOf_iff] at hv
  apply not_extraInputVertexOf_of_layer_ne_zero
  rw [hv.1]
  exact layer_val_ne_zero_of_generic t (by rw [hL.2]; omega)

/-- **`neighborIndexOf` is constant on the `family2` layer's class.** -/
theorem neighborIndexOf_const_on_nodeClassOf_family2 (S : Polynomial (ZMod 2))
    (L : Fin ((t + 3) ^ 2)) (hL : isFamily2Layer t L) (b0 b1 b2 b3 branch : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ nodeClassOf t L b0 b1 b2 b3) (hv' : v' ∈ nodeClassOf t L b0 b1 b2 b3) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch := by
  rw [mem_nodeClassOf_iff] at hv hv'
  obtain ⟨hLv, h0, -, -, -⟩ := hv
  obtain ⟨hLv', h0', -, -, -⟩ := hv'
  apply neighborIndexOf_eq_of_bit_eq t S v v' branch (hLv.trans hLv'.symm)
  have hlt : v'.layer.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
  have hbAt : bitAt v.bits (v'.layer.val % (t + 3)) = bitAt v'.bits (v'.layer.val % (t + 3)) := by
    rw [hLv', hL.1]
    exact h0.trans h0'.symm
  exact bits_eq_of_bitAt_eq v.bits v'.bits (v'.layer.val % (t + 3)) hlt hbAt

/-- **The class-count bound.** The `family2` layer is unique. -/
theorem card_isFamily2Layer_le (t : ℕ) :
    (Finset.univ.filter (isFamily2Layer t)).card ≤ 1 := by
  have hle : (Finset.univ.filter (isFamily2Layer t)).card ≤ (Finset.Icc 1 1).card :=
    Finset.card_le_card_of_injOn (fun L : Fin ((t + 3) ^ 2) => L.val / (t + 3))
      (fun L hL => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isFamily2Layer] at hL
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega)
      (fun L1 hL1 L2 hL2 heq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isFamily2Layer] at hL1 hL2
        have heq' : L1.val / (t + 3) = L2.val / (t + 3) := heq
        have e1 := Nat.div_add_mod L1.val (t + 3)
        have e2 := Nat.div_add_mod L2.val (t + 3)
        rw [hL1.1] at e1
        rw [hL2.1] at e2
        rw [heq'] at e1
        apply Fin.ext
        rw [← e1]; exact e2)
  refine hle.trans (by rw [Nat.card_Icc])

end Family2Layer

/-! ## Part K-0: the leftmost-1-bit split, at the vertex-class level

The tool behind every "one side of the split is a plain coset, the other side needs the
leftmost-1-bit decomposition" family (`family2ResidualClassOf`'s `bK = false`,
`family3OtherClassOf`'s `bZ = false`, `family3RootClassOf`'s `r = 2, bFlip = false`):
`existsUnique_leftmostSetBit` refines "not all zero" into a partition, and this section lifts that
refinement to a sum identity over `DeBruijnVertex` classes, so each of the `n` pieces can be handled
by `bitClassOf_nodalPolynomial_circuit_exists` directly (the pieces are pure bit-fixing classes once
the leftmost-bit position `r` is fixed). -/

section LeftmostBitSplit

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- **Splitting a "range not all zero" vertex-class sum into leftmost-bit-coset pieces.** -/
theorem sum_bitField_ne_zero_eq_sum_leftmost
    {M : Type*} [AddCommMonoid M] (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3)))
    (val : Fin (t + 3) → Bool) (lo n : ℕ) (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧ bitField v.bits lo n ≠ 0), g v =
      ∑ r ∈ Finset.range n,
        ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r) = 1 ∧ ∀ j < r, bitAt v.bits (lo + j) = 0), g v := by
  have hset : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧ bitField v.bits lo n ≠ 0) =
      (Finset.range n).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r) = 1 ∧ ∀ j < r, bitAt v.bits (lo + j) = 0)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨hLv, hP, hne⟩
      obtain ⟨r, ⟨hrn, hr1, hr0⟩, -⟩ := existsUnique_leftmostSetBit v.bits lo n hne
      exact ⟨r, hrn, hLv, hP, hr1, hr0⟩
    · rintro ⟨r, hrn, hLv, hP, hr1, hr0⟩
      refine ⟨hLv, hP, ?_⟩
      rw [bitField_ne_zero_iff_exists]
      exact ⟨r, hrn, hr1⟩
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun r =>
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
          bitAt v.bits (lo + r) = 1 ∧ ∀ j < r, bitAt v.bits (lo + j) = 0)) := by
    intro r1 hr1 r2 hr2 hne
    simp only [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    rw [Function.onFun, Finset.disjoint_left]
    rintro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨hLv1, hP1, hb1, hj1⟩ := hv1
    obtain ⟨-, -, hb2, hj2⟩ := hv2
    have hne' : bitField v.bits lo n ≠ 0 := by
      rw [bitField_ne_zero_iff_exists]; exact ⟨r1, hr1, hb1⟩
    obtain ⟨r0, -, huniq⟩ := existsUnique_leftmostSetBit v.bits lo n hne'
    have e1 : r1 = r0 := huniq r1 ⟨hr1, hb1, hj1⟩
    have e2 : r2 = r0 := huniq r2 ⟨hr2, hb2, hj2⟩
    exact hne (e1.trans e2.symm)
  rw [hset, Finset.sum_biUnion hdisj]

/-- **A fixed leftmost-bit piece is itself a fixed-bit-set class**: bit `r` is `1` and bits
`0, …, r-1` (within the range starting at `lo`) are `0`, fixing `r + 1` new positions beyond `P`.
This puts the piece in the `∀ p ∈ P, v.bits p = val p` shape of
`bitClassOf_nodalPolynomial_sum_eq_coset_sum` and `bitClassOf_nodalPolynomial_circuit_exists`,
as `nodeClassOf_eq_bitFix` does for `nodeClassOf` (here with a variable-length, rather than fixed
`4`-element, position set). -/
theorem leftmostBit_class_eq_bitFix (t lo n : ℕ) (hlton : lo + n ≤ t + 3) (r : ℕ) (hr : r < n)
    (P : Finset (Fin (t + 3))) (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (val : Fin (t + 3) → Bool) (L : Fin ((t + 3) ^ 2)) :
    Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
        bitAt v.bits (lo + r) = 1 ∧ ∀ j < r, bitAt v.bits (lo + j) = 0) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ P ∪ (Finset.univ : Finset (Fin (r + 1))).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))),
          v.bits p = (if p ∈ P then val p else decide (p.val = lo + r))) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, hP, hb1, hj0⟩
    refine ⟨hLv, ?_⟩
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rw [ite_eq_left hp]; exact hP p hp
    · rw [Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      have hpnP : (⟨lo + i.val, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj i.val (by omega)
      rw [ite_eq_right hpnP]
      have hile : i.val ≤ r := by omega
      rcases hile.lt_or_eq with hilt | hieq
      · have hz : bitAt v.bits (lo + i.val) = 0 := hj0 i.val hilt
        have hb : v.bits (⟨lo + i.val, by omega⟩ : Fin (t + 3)) = false :=
          (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using hz)
        rw [hb]
        symm
        simp only [decide_eq_false_iff_not]
        omega
      · have heqf : (⟨lo + i.val, by omega⟩ : Fin (t + 3)) = (⟨lo + r, by omega⟩ : Fin (t + 3)) :=
          Fin.ext (show lo + i.val = lo + r from by omega)
        rw [heqf]
        have hone : v.bits (⟨lo + r, by omega⟩ : Fin (t + 3)) = true :=
          (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using hb1)
        rw [hone]
        symm
        simp only [decide_eq_true_eq]
  · rintro ⟨hLv, hall⟩
    have hP : ∀ p ∈ P, v.bits p = val p := by
      intro p hp
      have hh := hall p (Finset.mem_union_left _ hp)
      rwa [ite_eq_left hp] at hh
    have hmemR : (⟨lo + r, by omega⟩ : Fin (t + 3)) ∈
        P ∪ (Finset.univ : Finset (Fin (r + 1))).image
          (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hnPr : (⟨lo + r, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj r hr
    have hb1 : bitAt v.bits (lo + r) = 1 := by
      have hh := hall _ hmemR
      rw [ite_eq_right hnPr] at hh
      simp only [] at hh
      exact (bitAt_eq_ite_iff v.bits (by omega) true).mpr hh
    have hj0 : ∀ j < r, bitAt v.bits (lo + j) = 0 := by
      intro j hj
      have hmemJ : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∈
          P ∪ (Finset.univ : Finset (Fin (r + 1))).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hnPj : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj j (by omega)
      have hh := hall _ hmemJ
      rw [ite_eq_right hnPj] at hh
      have hdec : decide ((⟨lo + j, by omega⟩ : Fin (t + 3)).val = lo + r) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hdec] at hh
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mpr hh
    exact ⟨hLv, hP, hb1, hj0⟩

/-- **The complementary "coset" side: an all-zero range, together with a given bit-fix `P`, is
itself one bigger bit-fixing class.** Pins the `n` positions of the range to `false`, with no case
split needed (unlike `leftmostBit_class_eq_bitFix`, since "all zero" is already a single pattern).
-/
theorem allZeroRange_class_eq_bitFix (t lo n : ℕ) (hlton : lo + n ≤ t + 3)
    (P : Finset (Fin (t + 3))) (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (val : Fin (t + 3) → Bool) (L : Fin ((t + 3) ^ 2)) :
    Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧ ∀ j < n, bitAt v.bits (lo + j) = 0) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ P ∪ (Finset.univ : Finset (Fin n)).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))),
          v.bits p = (if p ∈ P then val p else false)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, hP, hj0⟩
    refine ⟨hLv, ?_⟩
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rw [ite_eq_left hp]; exact hP p hp
    · rw [Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      have hpnP : (⟨lo + i.val, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj i.val (by omega)
      rw [ite_eq_right hpnP]
      have hz : bitAt v.bits (lo + i.val) = 0 := hj0 i.val (by omega)
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using hz)
  · rintro ⟨hLv, hall⟩
    have hP : ∀ p ∈ P, v.bits p = val p := by
      intro p hp
      have hh := hall p (Finset.mem_union_left _ hp)
      rwa [ite_eq_left hp] at hh
    have hj0 : ∀ j < n, bitAt v.bits (lo + j) = 0 := by
      intro j hj
      have hmemJ : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∈
          P ∪ (Finset.univ : Finset (Fin n)).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      have hnPj : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj j hj
      have hh := hall _ hmemJ
      rw [ite_eq_right hnPj] at hh
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mpr hh
    exact ⟨hLv, hP, hj0⟩

/-- **`bitAt`-level agreement between two words at an in-range position, as a `Bool`-level `Iff`.**
Both directions of `bits_eq_of_bitAt_eq`, packaged as an `Iff` so it transports along `≠` too (via
`not_congr`) — needed to compare `v.bits` against an arbitrary `target` word rather than against the
constant `0`/`1` patterns `bitAt_eq_ite_iff` handles. -/
theorem bitAt_eq_iff_bits_eq {k : ℕ} (w w' : Fin k → Bool) (q : ℕ) (hq : q < k) :
    bitAt w q = bitAt w' q ↔ w ⟨q, hq⟩ = w' ⟨q, hq⟩ := by
  constructor
  · exact bits_eq_of_bitAt_eq w w' q hq
  · intro h; rw [bitAt_of_lt w hq, bitAt_of_lt w' hq, h]

/-- **`leftmostBit_class_eq_bitFix`, generalized from an all-zero target (`bitAt _ = 1`/`= 0`) to
disagreement/agreement with an arbitrary `target : Fin (t + 3) → Bool`.** Recovers
`leftmostBit_class_eq_bitFix` as the special case `target = fun _ => false`. Used to peel a single
point (e.g. `headVertex`'s bit pattern) off a coset as a disjoint union of `O(t)` cosets, rather
than only the zero vector. -/
theorem leftmostBit_class_eq_bitFix_target (t lo n : ℕ) (hlton : lo + n ≤ t + 3) (r : ℕ) (hr : r < n)
    (P : Finset (Fin (t + 3))) (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (val target : Fin (t + 3) → Bool) (L : Fin ((t + 3) ^ 2)) :
    Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
        bitAt v.bits (lo + r) ≠ bitAt target (lo + r) ∧
        ∀ j < r, bitAt v.bits (lo + j) = bitAt target (lo + j)) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ P ∪ (Finset.univ : Finset (Fin (r + 1))).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))),
          v.bits p = (if p ∈ P then val p
            else if p.val = lo + r then !(target p) else target p)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, hP, hbne, hj0⟩
    refine ⟨hLv, ?_⟩
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rw [ite_eq_left hp]; exact hP p hp
    · rw [Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      have hpnP : (⟨lo + i.val, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj i.val (by omega)
      rw [ite_eq_right hpnP]
      have hile : i.val ≤ r := by omega
      rcases hile.lt_or_eq with hilt | hieq
      · have hz : bitAt v.bits (lo + i.val) = bitAt target (lo + i.val) := hj0 i.val hilt
        have hb : v.bits (⟨lo + i.val, by omega⟩ : Fin (t + 3)) =
            target (⟨lo + i.val, by omega⟩ : Fin (t + 3)) :=
          (bitAt_eq_iff_bits_eq v.bits target (lo + i.val) (by omega)).mp hz
        rw [hb]
        have hne : ¬ ((⟨lo + i.val, by omega⟩ : Fin (t + 3)).val = lo + r) := by
          simp only []; omega
        rw [ite_eq_right hne]
      · have heqf : (⟨lo + i.val, by omega⟩ : Fin (t + 3)) = (⟨lo + r, by omega⟩ : Fin (t + 3)) :=
          Fin.ext (show lo + i.val = lo + r from by omega)
        rw [heqf]
        have hbne' : v.bits (⟨lo + r, by omega⟩ : Fin (t + 3)) ≠
            target (⟨lo + r, by omega⟩ : Fin (t + 3)) :=
          (not_congr (bitAt_eq_iff_bits_eq v.bits target (lo + r) (by omega))).mp hbne
        rw [ite_eq_left rfl]
        cases hbb : v.bits (⟨lo + r, by omega⟩ : Fin (t + 3)) <;>
          cases hbt : target (⟨lo + r, by omega⟩ : Fin (t + 3)) <;> simp_all
  · rintro ⟨hLv, hall⟩
    have hP : ∀ p ∈ P, v.bits p = val p := by
      intro p hp
      have hh := hall p (Finset.mem_union_left _ hp)
      rwa [ite_eq_left hp] at hh
    have hmemR : (⟨lo + r, by omega⟩ : Fin (t + 3)) ∈
        P ∪ (Finset.univ : Finset (Fin (r + 1))).image
          (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hnPr : (⟨lo + r, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj r hr
    have hbne' : v.bits (⟨lo + r, by omega⟩ : Fin (t + 3)) ≠
        target (⟨lo + r, by omega⟩ : Fin (t + 3)) := by
      have hh := hall _ hmemR
      rw [ite_eq_right hnPr, ite_eq_left rfl] at hh
      cases hbb : v.bits (⟨lo + r, by omega⟩ : Fin (t + 3)) <;>
        cases hbt : target (⟨lo + r, by omega⟩ : Fin (t + 3)) <;> simp_all
    have hbne : bitAt v.bits (lo + r) ≠ bitAt target (lo + r) :=
      (not_congr (bitAt_eq_iff_bits_eq v.bits target (lo + r) (by omega))).mpr hbne'
    have hj0 : ∀ j < r, bitAt v.bits (lo + j) = bitAt target (lo + j) := by
      intro j hj
      have hmemJ : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∈
          P ∪ (Finset.univ : Finset (Fin (r + 1))).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hnPj : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj j (by omega)
      have hh := hall _ hmemJ
      rw [ite_eq_right hnPj] at hh
      have hne : ¬ ((⟨lo + j, by omega⟩ : Fin (t + 3)).val = lo + r) := by
        simp only []; omega
      rw [ite_eq_right hne] at hh
      exact (bitAt_eq_iff_bits_eq v.bits target (lo + j) (by omega)).mpr hh
    exact ⟨hLv, hP, hbne, hj0⟩

/-- **`allZeroRange_class_eq_bitFix`, generalized from an all-zero target (`bitAt _ = 0`) to
agreement with an arbitrary `target : Fin (t + 3) → Bool`.** Recovers `allZeroRange_class_eq_bitFix`
as the special case `target = fun _ => false`. The complementary "coset" side of
`leftmostBit_class_eq_bitFix_target`: agreeing with `target` on the whole range, together with a
given bit-fix `P`, is itself one bigger bit-fixing class. -/
theorem allZeroRange_class_eq_bitFix_target (t lo n : ℕ) (hlton : lo + n ≤ t + 3)
    (P : Finset (Fin (t + 3))) (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (val target : Fin (t + 3) → Bool) (L : Fin ((t + 3) ^ 2)) :
    Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
        ∀ j < n, bitAt v.bits (lo + j) = bitAt target (lo + j)) =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ P ∪ (Finset.univ : Finset (Fin n)).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))),
          v.bits p = (if p ∈ P then val p else target p)) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, hP, hj0⟩
    refine ⟨hLv, ?_⟩
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rw [ite_eq_left hp]; exact hP p hp
    · rw [Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      have hpnP : (⟨lo + i.val, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj i.val (by omega)
      rw [ite_eq_right hpnP]
      have hz : bitAt v.bits (lo + i.val) = bitAt target (lo + i.val) := hj0 i.val (by omega)
      exact (bitAt_eq_iff_bits_eq v.bits target (lo + i.val) (by omega)).mp hz
  · rintro ⟨hLv, hall⟩
    have hP : ∀ p ∈ P, v.bits p = val p := by
      intro p hp
      have hh := hall p (Finset.mem_union_left _ hp)
      rwa [ite_eq_left hp] at hh
    have hj0 : ∀ j < n, bitAt v.bits (lo + j) = bitAt target (lo + j) := by
      intro j hj
      have hmemJ : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∈
          P ∪ (Finset.univ : Finset (Fin n)).image
            (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
      have hnPj : (⟨lo + j, by omega⟩ : Fin (t + 3)) ∉ P := hPdisj j hj
      have hh := hall _ hmemJ
      rw [ite_eq_right hnPj] at hh
      exact (bitAt_eq_iff_bits_eq v.bits target (lo + j) (by omega)).mpr hh
    exact ⟨hLv, hP, hj0⟩

/-- **`bitAt`-disagreement with a `target`, recast as a `bitAt = 1` statement on the pointwise
"disagreement word".** This lets `existsUnique_leftmostSetBit` (proved only for the
plain `bitAt _ = 1` pattern) drive the `target`-generalized leftmost-*disagreement* statement
`existsUnique_leftmostDisagree` below, exactly as `bitAt_eq_iff_bits_eq` does for the coset-level
identities. -/
theorem bitAt_ne_target_iff_bitAt_diffWord_eq_one {k : ℕ} (w target : Fin k → Bool) (q : ℕ) :
    bitAt w q ≠ bitAt target q ↔ bitAt (fun j => decide (w j ≠ target j)) q = 1 := by
  by_cases hq : q < k
  · rw [bitAt_of_lt w hq, bitAt_of_lt target hq,
      bitAt_of_lt (fun j => decide (w j ≠ target j)) hq]
    cases hw : w ⟨q, hq⟩ <;> cases ht : target ⟨q, hq⟩ <;> simp_all
  · simp [bitAt, hq]

/-- **`existsUnique_leftmostSetBit`, generalized from "leftmost `1`-bit" to "leftmost position
disagreeing with an arbitrary `target`".** Recovers `existsUnique_leftmostSetBit` as the special
case `target = fun _ => false`. Splits "disagrees with `target` somewhere in the range" into a
partition of `n` disjoint leftmost-disagreement pieces, as `existsUnique_leftmostSetBit` does for
the all-zero target. -/
theorem existsUnique_leftmostDisagree {k : ℕ} (w target : Fin k → Bool) (lo n : ℕ)
    (h : ∃ j < n, bitAt w (lo + j) ≠ bitAt target (lo + j)) :
    ∃! r, r < n ∧ bitAt w (lo + r) ≠ bitAt target (lo + r) ∧
      ∀ j < r, bitAt w (lo + j) = bitAt target (lo + j) := by
  have hne : bitField (fun j => decide (w j ≠ target j)) lo n ≠ 0 := by
    rw [bitField_ne_zero_iff_exists]
    obtain ⟨j, hj, hb⟩ := h
    exact ⟨j, hj, (bitAt_ne_target_iff_bitAt_diffWord_eq_one w target (lo + j)).mp hb⟩
  obtain ⟨r0, ⟨hr0n, hr01, hr00⟩, huniq⟩ :=
    existsUnique_leftmostSetBit (fun j => decide (w j ≠ target j)) lo n hne
  refine ⟨r0, ⟨hr0n, (bitAt_ne_target_iff_bitAt_diffWord_eq_one w target (lo + r0)).mpr hr01, ?_⟩,
    ?_⟩
  · intro j hj
    have hz := hr00 j hj
    by_contra hc
    have h1 := (bitAt_ne_target_iff_bitAt_diffWord_eq_one w target (lo + j)).mp hc
    omega
  · rintro r1 ⟨hr1n, hb1, hmin1⟩
    apply huniq
    refine ⟨hr1n, (bitAt_ne_target_iff_bitAt_diffWord_eq_one w target (lo + r1)).mp hb1, ?_⟩
    intro j hj
    have heq := hmin1 j hj
    by_contra hc
    have hle := bitAt_le_one (fun j => decide (w j ≠ target j)) (lo + j)
    have hbeq1 : bitAt (fun j => decide (w j ≠ target j)) (lo + j) = 1 := by omega
    exact ((bitAt_ne_target_iff_bitAt_diffWord_eq_one w target (lo + j)).mpr hbeq1) heq

/-- **`sum_bitField_ne_zero_eq_sum_leftmost`, generalized from an all-zero target to an arbitrary
`target : Fin (t + 3) → Bool`.** Recovers `sum_bitField_ne_zero_eq_sum_leftmost` as the special case
`target = fun _ => false`. Splits a "disagrees with `target` somewhere in the range" vertex-class sum
into the `n` leftmost-disagreement pieces, as `sum_bitField_ne_zero_eq_sum_leftmost` does for
"not all zero"; used to peel a single point (`headVertex`'s bit pattern) off a coset as a disjoint
union of `O(t)` cosets. -/
theorem sum_bitField_ne_zero_eq_sum_leftmost_target
    {M : Type*} [AddCommMonoid M] (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3)))
    (val target : Fin (t + 3) → Bool) (lo n : ℕ) (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
        ¬ (∀ j < n, bitAt v.bits (lo + j) = bitAt target (lo + j))), g v =
      ∑ r ∈ Finset.range n,
        ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r) ≠ bitAt target (lo + r) ∧
            ∀ j < r, bitAt v.bits (lo + j) = bitAt target (lo + j)), g v := by
  have hset : Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
        v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
        ¬ (∀ j < n, bitAt v.bits (lo + j) = bitAt target (lo + j))) =
      (Finset.range n).biUnion (fun r =>
        Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r) ≠ bitAt target (lo + r) ∧
            ∀ j < r, bitAt v.bits (lo + j) = bitAt target (lo + j))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · rintro ⟨hLv, hP, hne⟩
      push Not at hne
      obtain ⟨r, ⟨hrn, hr1, hr0⟩, -⟩ := existsUnique_leftmostDisagree v.bits target lo n hne
      exact ⟨r, hrn, hLv, hP, hr1, hr0⟩
    · rintro ⟨r, hrn, hLv, hP, hr1, hr0⟩
      refine ⟨hLv, hP, ?_⟩
      push Not
      exact ⟨r, hrn, hr1⟩
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun r =>
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
          v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
          bitAt v.bits (lo + r) ≠ bitAt target (lo + r) ∧
          ∀ j < r, bitAt v.bits (lo + j) = bitAt target (lo + j))) := by
    intro r1 hr1 r2 hr2 hne
    simp only [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    rw [Function.onFun, Finset.disjoint_left]
    rintro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨hLv1, hP1, hb1, hj1⟩ := hv1
    obtain ⟨-, -, hb2, hj2⟩ := hv2
    have hne' : ∃ j < n, bitAt v.bits (lo + j) ≠ bitAt target (lo + j) := ⟨r1, hr1, hb1⟩
    obtain ⟨r0, -, huniq⟩ := existsUnique_leftmostDisagree v.bits target lo n hne'
    have e1 : r1 = r0 := huniq r1 ⟨hr1, hb1, hj1⟩
    have e2 : r2 = r0 := huniq r2 ⟨hr2, hb2, hj2⟩
    exact hne (e1.trans e2.symm)
  rw [hset, Finset.sum_biUnion hdisj]

section LeftmostBitSplitCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

noncomputable local instance instCharPLeftmostSplit : CharP (AdjoinRoot q) 2 :=
  charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2

noncomputable local instance instAlgebraLeftmostSplit : Algebra (ZMod 2) (AdjoinRoot q) :=
  ZMod.algebra (AdjoinRoot q) 2

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for a "range not all zero" bit-fixed class's `Σ_v`-contribution.**
Combines `sum_bitField_ne_zero_eq_sum_leftmost` (split into `n` leftmost-bit pieces) with
`leftmostBit_class_eq_bitFix` (recognize each piece as a bigger fixed-bit-set class) and
`bitClassOf_nodalPolynomial_circuit_exists` (circuit per piece), summed via `sumAlgCircuit`. Every
"one side of the split is a coset, the other needs the leftmost-1-bit decomposition" family
(`family2ResidualClassOf`, `family3OtherClassOf`, `family3RootClassOf`'s `r = 2`) uses this for its
non-coset side. The per-piece size bound is a uniform one (`7(t+3) + 4·carrierDim² +
4·carrierDim + 2`, valid for any fixed-position count between `0` and `t+3`) rather than the exact
(smaller) count per piece. -/
theorem bitField_ne_zero_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) (val : Fin (t + 3) → Bool) (lo n : ℕ)
    (hlton : lo + n ≤ t + 3)
    (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (hc : ∀ r (hr : r < n), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((P ∪ (Finset.univ : Finset (Fin (r + 1))).image
              (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j) ∈ P then val (frameCoordEquiv t L.val j)
            else decide ((frameCoordEquiv t L.val j).val = lo + r))
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ n * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + n + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧ bitField v.bits lo n ≠ 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  have hCi : ∀ r : Fin n, ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (lo + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
    intro r
    -- This does not call `bitClassOf_nodalPolynomial_circuit_exists`: calling a
    -- circuit-existence lemma proved under a *different* section's
    -- local `Algebra (ZMod 2) (AdjoinRoot q)` instance causes a `whnf` blow-up. So this inlines
    -- `bitClassOf_nodalPolynomial_circuit_exists`'s own proof (itself mirroring
    -- `nodeClassOf_nodalPolynomial_circuit_exists`'s pattern) under *this* section's local
    -- instances instead, calling only `coset_nodalPolynomial_sum_circuit_exists`
    -- (module `NodalSubspace`, no `Algebra` dependency) and the *sum*-level identity
    -- `bitClassOf_nodalPolynomial_sum_eq_coset_sum` (no `AlgCircuit`, safe across sections).
    set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
      (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
    set val' : Fin (t + 3) → Bool := fun p => if p ∈ P then val p else decide (p.val = lo + r.val)
      with hval'_def
    set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
    set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
      with hFixed_def
    set T' : Finset (Fin carrierDim) := Fixedᶜ.image
        (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
    set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
    set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
    have hTcard : m = (t + 3) - P'.card := by
      rw [hm_def, hFixed_def, card_compl_eq]
      congr 1
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hle : m ≤ carrierDim := by rw [hTcard]; omega
    have heqdim : m + (carrierDim - m) = carrierDim := by omega
    have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
    have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
        2 ^ (m + (carrierDim - m)) := by
      rw [heqdim]; exact hcardCarrier
    have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
    have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
      rw [hv0_def]
      exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
    obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
      (carrierDim - m)
      (deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
      hcardH hcardW (by rw [heqdim, hHeqCarrier]; exact hc r.val r.isLt)
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    refine ⟨C, ?_, fun x => ?_⟩
    · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
      have hcm : carrierDim - m ≤ carrierDim := by omega
      have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
      omega
    · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
        hcarrier L P' val' (binarySpanFinset basis carrierDim),
        ← leftmostBit_class_eq_bitFix t lo n hlton r.val r.isLt P hPdisj val L]
  choose Ci hCisize hCieval using hCi
  refine ⟨sumAlgCircuit Ci, ?_, fun x => ?_⟩
  · exact size_sumAlgCircuit_le Ci hCisize
  · rw [eval_sumAlgCircuit]
    have e1 : ∑ r : Fin n, (Ci r).eval (fun _ => x) =
        ∑ r : Fin n, (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (lo + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x :=
      Finset.sum_congr rfl (fun r _ => hCieval r x)
    rw [e1, ← Polynomial.eval_finsetSum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun m =>
        ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + m) = 1 ∧ ∀ j < m, bitAt v.bits (lo + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v))]
    exact (sum_bitField_ne_zero_eq_sum_leftmost t L P val lo n
      (fun v => nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
        (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
          S q v))).symm

set_option maxHeartbeats 4000000 in
/-- **The complementary "coset" side, as a circuit**: an all-zero range together with `P` is one
bigger fixed-bit-set class (`allZeroRange_class_eq_bitFix`), inlined under this section's own local
instances exactly as `bitField_ne_zero_nodalPolynomial_circuit_exists` does. -/
theorem bitField_eq_zero_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) (val : Fin (t + 3) → Bool) (lo n : ℕ)
    (hlton : lo + n ≤ t + 3)
    (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((P ∪ (Finset.univ : Finset (Fin n)).image
              (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j) ∈ P then val (frameCoordEquiv t L.val j) else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧ ∀ j < n, bitAt v.bits (lo + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin n)).image
    (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
  set val' : Fin (t + 3) → Bool := fun p => if p ∈ P then val p else false with hval'_def
  set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P'.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (by rw [heqdim, hHeqCarrier]; exact hc)
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  refine ⟨C, ?_, fun x => ?_⟩
  · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
    have hcm : carrierDim - m ≤ carrierDim := by omega
    have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
    omega
  · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P' val' (binarySpanFinset basis carrierDim),
      ← allZeroRange_class_eq_bitFix t lo n hlton P hPdisj val L]

set_option maxHeartbeats 4000000 in
/-- **`bitField_ne_zero_nodalPolynomial_circuit_exists`, generalized from an all-zero target to an
arbitrary `target : Fin (t + 3) → Bool`.** Recovers `bitField_ne_zero_nodalPolynomial_circuit_exists`
as the special case `target = fun _ => false`. Combines `sum_bitField_ne_zero_eq_sum_leftmost_target`
with `leftmostBit_class_eq_bitFix_target` and `bitClassOf_nodalPolynomial_circuit_exists` (inlined
under this section's own local instances, as in the untargeted version); used to peel a single point
(e.g. `headVertex`'s bit pattern) off a coset as a disjoint union of `O(t)` cosets. -/
theorem bitField_ne_zero_nodalPolynomial_circuit_exists_target
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) (val target : Fin (t + 3) → Bool) (lo n : ℕ)
    (hlton : lo + n ≤ t + 3)
    (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (hc : ∀ r (hr : r < n), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((P ∪ (Finset.univ : Finset (Fin (r + 1))).image
              (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j) ∈ P then val (frameCoordEquiv t L.val j)
            else if (frameCoordEquiv t L.val j).val = lo + r
              then !(target (frameCoordEquiv t L.val j))
              else target (frameCoordEquiv t L.val j))
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ n * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + n + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            ¬ (∀ j < n, bitAt v.bits (lo + j) = bitAt target (lo + j))),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  have hCi : ∀ r : Fin n, ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r.val) ≠ bitAt target (lo + r.val) ∧
            ∀ j < r.val, bitAt v.bits (lo + j) = bitAt target (lo + j)),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
    intro r
    set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
      (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
    set val' : Fin (t + 3) → Bool := fun p => if p ∈ P then val p
      else if p.val = lo + r.val then !(target p) else target p with hval'_def
    set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
    set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
      with hFixed_def
    set T' : Finset (Fin carrierDim) := Fixedᶜ.image
        (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
    set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
    set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
    have hTcard : m = (t + 3) - P'.card := by
      rw [hm_def, hFixed_def, card_compl_eq]
      congr 1
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hle : m ≤ carrierDim := by rw [hTcard]; omega
    have heqdim : m + (carrierDim - m) = carrierDim := by omega
    have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
    have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
        2 ^ (m + (carrierDim - m)) := by
      rw [heqdim]; exact hcardCarrier
    have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
    have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
      rw [hv0_def]
      exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
    obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
      (carrierDim - m)
      (deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
      hcardH hcardW (by rw [heqdim, hHeqCarrier]; exact hc r.val r.isLt)
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    refine ⟨C, ?_, fun x => ?_⟩
    · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
      have hcm : carrierDim - m ≤ carrierDim := by omega
      have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
      omega
    · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
        hcarrier L P' val' (binarySpanFinset basis carrierDim),
        ← leftmostBit_class_eq_bitFix_target t lo n hlton r.val r.isLt P hPdisj val target L]
  choose Ci hCisize hCieval using hCi
  refine ⟨sumAlgCircuit Ci, ?_, fun x => ?_⟩
  · exact size_sumAlgCircuit_le Ci hCisize
  · rw [eval_sumAlgCircuit]
    have e1 : ∑ r : Fin n, (Ci r).eval (fun _ => x) =
        ∑ r : Fin n, (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + r.val) ≠ bitAt target (lo + r.val) ∧
            ∀ j < r.val, bitAt v.bits (lo + j) = bitAt target (lo + j)),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x :=
      Finset.sum_congr rfl (fun r _ => hCieval r x)
    rw [e1, ← Polynomial.eval_finsetSum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun m =>
        ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (lo + m) ≠ bitAt target (lo + m) ∧
            ∀ j < m, bitAt v.bits (lo + j) = bitAt target (lo + j)),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v))]
    exact (sum_bitField_ne_zero_eq_sum_leftmost_target t L P val target lo n
      (fun v => nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
        (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
          S q v))).symm

set_option maxHeartbeats 4000000 in
/-- **`bitField_eq_zero_nodalPolynomial_circuit_exists`, generalized from an all-zero target to an
arbitrary `target : Fin (t + 3) → Bool`.** Recovers `bitField_eq_zero_nodalPolynomial_circuit_exists`
as the special case `target = fun _ => false`. The complementary "coset" side of
`bitField_ne_zero_nodalPolynomial_circuit_exists_target`: agreeing with `target` on the whole range,
together with `P`, is itself one bigger fixed-bit-set class (`allZeroRange_class_eq_bitFix_target`),
inlined under this section's own local instances as in the untargeted version. -/
theorem bitField_eq_zero_nodalPolynomial_circuit_exists_target
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (P : Finset (Fin (t + 3))) (val target : Fin (t + 3) → Bool) (lo n : ℕ)
    (hlton : lo + n ≤ t + 3)
    (hPdisj : ∀ i (hi : i < n), (⟨lo + i, by omega⟩ : Fin (t + 3)) ∉ P)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((P ∪ (Finset.univ : Finset (Fin n)).image
              (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j) ∈ P then val (frameCoordEquiv t L.val j)
            else target (frameCoordEquiv t L.val j))
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            ∀ j < n, bitAt v.bits (lo + j) = bitAt target (lo + j)),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin n)).image
    (fun i => (⟨lo + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
  set val' : Fin (t + 3) → Bool := fun p => if p ∈ P then val p else target p with hval'_def
  set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P'.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (by rw [heqdim, hHeqCarrier]; exact hc)
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  refine ⟨C, ?_, fun x => ?_⟩
  · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
    have hcm : carrierDim - m ≤ carrierDim := by omega
    have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
    omega
  · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P' val' (binarySpanFinset basis carrierDim),
      ← allZeroRange_class_eq_bitFix_target t lo n hlton P hPdisj val target L]

/-! ## Part K: the `family2` residual (`T = 2`): the last two `nodeClassOf` patterns

`vTypeOf_const_on_nodeClassOf_family2` covers `14` of the `16` bit-patterns at the `i = 1, i' = 0`
layer, excluding `(b1,b2,b3) = (false,true,false)` (i.e. `T := bitField w t 3 = 2`), where the
`blankCheck` threshold `2^(t+1)+2 ≤ bitField w 0 (t+3)` reduces (given `T = 2`) to `K ≥ 2` on the
complementary bits `K := bitField w 0 t`, i.e. (via `bitField_split` on `K` itself) to whether the
*further* complementary bits `bitField w 1 (t-1)` vanish. This section treats those `2` patterns by
splitting on that one further Boolean, `bK`. -/

section Family2ResidualLayer

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- **The `blankCheck` threshold, given `T = 2`, reduces to `K ≠ 0` on the bits `1, …, t-1`.** -/
theorem family2_threshold_iff_K_ne_zero_of_T_eq_two (w : Fin (t + 3) → Bool) (ht : 1 ≤ t)
    (hT : bitField w t 3 = 2) :
    (2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)) ↔ bitField w 1 (t - 1) ≠ 0 := by
  have hsplit : bitField w 0 (t + 3) = bitField w 0 t + 2 ^ t * bitField w t 3 := by
    simpa using bitField_split w 0 t 3
  have hzt : bitField w 0 t = bitAt w 0 + 2 * bitField w 1 (t - 1) := by
    have h := bitField_split w 0 1 (t - 1)
    simpa [show 1 + (t - 1) = t from by omega, bitField_one] using h
  have h0 := bitAt_le_one w 0
  have hpow : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  rw [hsplit, hT, hzt, hpow]
  constructor
  · intro h hz
    rw [hz] at h
    omega
  · intro h
    have h1 : 1 ≤ bitField w 1 (t - 1) := Nat.one_le_iff_ne_zero.mpr h
    omega

/-- **The `vTypeFields` constancy lemma for the `T = 2` residual.** Fixing the flip bit `0`, the
three `arrival` bits `t, t+1, t+2` (pinned to the `T = 2` pattern), and whether the complementary
bits `1, …, t-1` vanish (`bK`), makes `vTypeFields t 1 0` constant. -/
theorem vTypeFields_eq_of_family2_residual (w w' : Fin (t + 3) → Bool) (ht : 1 ≤ t)
    (hbit0 : w (⟨0, by omega⟩ : Fin (t + 3)) = w' (⟨0, by omega⟩ : Fin (t + 3)))
    (hbit1 : bitAt w t = bitAt w' t)
    (hbit2 : bitAt w (t + 1) = bitAt w' (t + 1))
    (hbit3 : bitAt w (t + 2) = bitAt w' (t + 2))
    (hT2 : bitField w t 3 = 2)
    (hKiff : bitField w 1 (t - 1) = 0 ↔ bitField w' 1 (t - 1) = 0) :
    vTypeFields t 1 0 w = vTypeFields t 1 0 w' := by
  have hbf : bitField w t 3 = bitField w' t 3 := by
    apply bitField_congr
    intro r hr
    interval_cases r
    · simpa using hbit1
    · simpa using hbit2
    · simpa using hbit3
  have hT2' : bitField w' t 3 = 2 := hbf ▸ hT2
  have harr : arrivalOf t 1 0 w = arrivalOf t 1 0 w' := by
    unfold arrivalOf
    simp only [ite_eq_right (show ¬ (0:ℕ) ≠ 0 by omega), ite_eq_right (show ¬ (1:ℕ) = 0 by omega),
      ite_eq_left ht]
    have e1 : t - 1 + 1 = t := by omega
    have e2 : t - 1 + 1 + 1 = t + 1 := by omega
    have e3 : t - 1 + 3 = t + 2 := by omega
    have hbf2 : bitField w (t - 1 + 1) 2 = bitField w' (t - 1 + 1) 2 := by
      apply bitField_congr
      intro r hr
      interval_cases r
      · simpa [e1] using hbit1
      · rw [e2]; exact hbit2
    have hbit3' : bitAt w (t - 1 + 3) = bitAt w' (t - 1 + 3) := by rw [e3]; exact hbit3
    congr 1
    · rw [hbit3']
    · exact Fin.ext hbf2
  have htra : transportOf t 1 0 w = transportOf t 1 0 w' :=
    transportOf_eq_of_bit_eq t 1 0 w w' (by omega) hbit0
  have htra2 : (if (1:ℕ) ≤ t then transportOf t 1 0 w else TransportKind.inert) =
      (if (1:ℕ) ≤ t then transportOf t 1 0 w' else TransportKind.inert) := by
    rw [ite_eq_left ht, ite_eq_left ht]; exact htra
  have hbb : (if (1:ℕ) = 0 then some (decide (bitField w 0 0 = 0)) else none) =
      (if (1:ℕ) = 0 then some (decide (bitField w' 0 0 = 0)) else none) := by simp
  have hw : (2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)) ↔ bitField w 1 (t - 1) ≠ 0 :=
    family2_threshold_iff_K_ne_zero_of_T_eq_two t w ht hT2
  have hw' : (2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3)) ↔ bitField w' 1 (t - 1) ≠ 0 :=
    family2_threshold_iff_K_ne_zero_of_T_eq_two t w' ht hT2'
  have hKne : bitField w 1 (t - 1) ≠ 0 ↔ bitField w' 1 (t - 1) ≠ 0 := not_congr hKiff
  have hthresh : (2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)) ↔
      (2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3)) := hw.trans (hKne.trans hw'.symm)
  have hbc : (if (1:ℕ) = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some (⟨bitField w t 3, bitField_lt _ _ _⟩ : Fin 8) else none) =
      (if (1:ℕ) = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3) then
        some (⟨bitField w' t 3, bitField_lt _ _ _⟩ : Fin 8) else none) := by
    by_cases hth : 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3)
    · rw [ite_eq_left ⟨rfl, rfl, hth⟩, ite_eq_left ⟨rfl, rfl, hthresh.mp hth⟩]
      congr 1; exact Fin.ext hbf
    · rw [ite_eq_right (fun h => hth h.2.2), ite_eq_right (fun h => hth (hthresh.mpr h.2.2))]
  unfold vTypeFields
  rw [harr, htra2, hbb, hbc]

/-- **The residual class**, at the `family2` layer `L`: fixes the flip bit `0` (`b0`), the `T = 2`
pattern on bits `t, t+1, t+2`, and whether the complementary bits `1, …, t-1` vanish (`bK`). -/
def family2ResidualClassOf (L : Fin ((t + 3) ^ 2)) (b0 bK : Bool) :
    Finset (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :=
  Finset.univ.filter (fun v => v.layer = L ∧
    bitAt v.bits 0 = (if b0 then 1 else 0) ∧
    bitAt v.bits t = 0 ∧ bitAt v.bits (t + 1) = 1 ∧ bitAt v.bits (t + 2) = 0 ∧
    decide (bitField v.bits 1 (t - 1) = 0) = bK)

theorem mem_family2ResidualClassOf_iff (L : Fin ((t + 3) ^ 2)) (b0 bK : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    v ∈ family2ResidualClassOf t L b0 bK ↔ v.layer = L ∧
      bitAt v.bits 0 = (if b0 then 1 else 0) ∧
      bitAt v.bits t = 0 ∧ bitAt v.bits (t + 1) = 1 ∧ bitAt v.bits (t + 2) = 0 ∧
      decide (bitField v.bits 1 (t - 1) = 0) = bK := by
  simp [family2ResidualClassOf]

/-- **The partition proof.** Every vertex of layer `L` matching the `T = 2` pattern lies in
*exactly one* residual class, namely the one matching its own `b0`/`bK`. -/
theorem existsUnique_family2ResidualClassOf (L : Fin ((t + 3) ^ 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hv : v.layer = L)
    (hT : bitAt v.bits t = 0 ∧ bitAt v.bits (t + 1) = 1 ∧ bitAt v.bits (t + 2) = 0) :
    ∃! p : Bool × Bool, v ∈ family2ResidualClassOf t L p.1 p.2 := by
  refine ⟨(decide (bitAt v.bits 0 = 1), decide (bitField v.bits 1 (t - 1) = 0)), ?_, ?_⟩
  · show v ∈ family2ResidualClassOf t L (decide (bitAt v.bits 0 = 1))
      (decide (bitField v.bits 1 (t - 1) = 0))
    rw [mem_family2ResidualClassOf_iff]
    exact ⟨hv, eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0), hT.1, hT.2.1, hT.2.2, rfl⟩
  · rintro ⟨b0, bK⟩ hmem
    rw [mem_family2ResidualClassOf_iff] at hmem
    obtain ⟨-, h0, -, -, -, hK⟩ := hmem
    exact Prod.ext (decide_eq_one_of_ite h0) hK.symm

/-- **`vTypeOf` is constant on the residual class.** -/
theorem vTypeOf_const_on_family2ResidualClassOf (L : Fin ((t + 3) ^ 2)) (hL : isFamily2Layer t L)
    (ht : 1 ≤ t) (b0 bK : Bool) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family2ResidualClassOf t L b0 bK) (hv' : v' ∈ family2ResidualClassOf t L b0 bK) :
    vTypeOf t v = vTypeOf t v' := by
  rw [mem_family2ResidualClassOf_iff] at hv hv'
  obtain ⟨hLv, h0, h1, h2, h3, hK⟩ := hv
  obtain ⟨hLv', h0', h1', h2', h3', hK'⟩ := hv'
  rw [vTypeOf_eq_vTypeFields, vTypeOf_eq_vTypeFields, hLv, hLv', hL.1, hL.2]
  have hT2 : bitField v.bits t 3 = 2 := by rw [bitField_three_eq, h1, h2, h3]
  apply vTypeFields_eq_of_family2_residual t v.bits v'.bits ht
    (bits_eq_of_bitAt_eq v.bits v'.bits 0 (by omega) (h0.trans h0'.symm))
    (h1.trans h1'.symm) (h2.trans h2'.symm) (h3.trans h3'.symm) hT2
  have hd : decide (bitField v.bits 1 (t - 1) = 0) = decide (bitField v'.bits 1 (t - 1) = 0) := by
    rw [hK, hK']
  exact decide_eq_decide.mp hd

/-- **`extraInputVertexOf` is constant (`False`) on the residual class.** -/
theorem not_extraInputVertexOf_on_family2ResidualClassOf (L : Fin ((t + 3) ^ 2))
    (hL : isFamily2Layer t L) (b0 bK : Bool) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family2ResidualClassOf t L b0 bK) : ¬ extraInputVertexOf t v := by
  rw [mem_family2ResidualClassOf_iff] at hv
  apply not_extraInputVertexOf_of_layer_ne_zero
  rw [hv.1]
  exact layer_val_ne_zero_of_generic t (by rw [hL.2]; omega)

/-- **`neighborIndexOf` is constant on the residual class.** -/
theorem neighborIndexOf_const_on_family2ResidualClassOf (S : Polynomial (ZMod 2))
    (L : Fin ((t + 3) ^ 2)) (hL : isFamily2Layer t L) (b0 bK branch : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family2ResidualClassOf t L b0 bK) (hv' : v' ∈ family2ResidualClassOf t L b0 bK) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch := by
  rw [mem_family2ResidualClassOf_iff] at hv hv'
  obtain ⟨hLv, h0, -, -, -, -⟩ := hv
  obtain ⟨hLv', h0', -, -, -, -⟩ := hv'
  apply neighborIndexOf_eq_of_bit_eq t S v v' branch (hLv.trans hLv'.symm)
  have hlt : v'.layer.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
  have hbAt : bitAt v.bits (v'.layer.val % (t + 3)) = bitAt v'.bits (v'.layer.val % (t + 3)) := by
    rw [hLv', hL.1]
    exact h0.trans h0'.symm
  exact bits_eq_of_bitAt_eq v.bits v'.bits (v'.layer.val % (t + 3)) hlt hbAt

/-- **`family2ResidualClassOf`, as a single fixed-bit-set-plus-range condition**: the four positions
`0, t, t+1, t+2` fixed to the given pattern, plus the `K`-condition on `bitField _ 1 (t-1)`. Pure
repackaging of `mem_family2ResidualClassOf_iff` in `bitClassOf`'s `∀ p ∈ P, v.bits p = val p` shape
(no dependence on `isFamily2Layer` — `family2ResidualClassOf` already fixes absolute positions). -/
theorem family2ResidualClassOf_eq_bitFix (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) (b0 bK : Bool) :
    family2ResidualClassOf t L b0 bK =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
            Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then b0
            else if p.val = t then false
            else if p.val = t + 1 then true else false)) ∧
        decide (bitField v.bits 1 (t - 1) = 0) = bK) := by
  ext v
  rw [mem_family2ResidualClassOf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, h0, h1, h2, h3, hK⟩
    refine ⟨hLv, ?_, hK⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp <;> subst hp
    · simpa using (bitAt_eq_ite_iff v.bits (by omega) b0).mp h0
    · simp only [ite_eq_right (by omega : t ≠ 0)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h1)
    · simp only [ite_eq_right (by omega : t + 1 ≠ 0),
      ite_eq_right (by omega : t + 1 ≠ t)]
      exact (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using h2)
    · simp only [ite_eq_right (by omega : t + 2 ≠ 0),
      ite_eq_right (by omega : t + 2 ≠ t),
      ite_eq_right (by omega : t + 2 ≠ t + 1)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h3)
  · rintro ⟨hLv, hall, hK⟩
    have h0 := hall ⟨0, by omega⟩ (by simp)
    have h1 := hall ⟨t, by omega⟩ (by simp)
    have h2 := hall ⟨t + 1, by omega⟩ (by simp)
    have h3 := hall ⟨t + 2, by omega⟩ (by simp)
    simp only [] at h0
    simp only [ite_eq_right (by omega : t ≠ 0)] at h1
    simp only [ite_eq_right (by omega : t + 1 ≠ 0),
      ite_eq_right (by omega : t + 1 ≠ t)] at h2
    simp only [ite_eq_right (by omega : t + 2 ≠ 0),
      ite_eq_right (by omega : t + 2 ≠ t),
      ite_eq_right (by omega : t + 2 ≠ t + 1)] at h3
    exact ⟨hLv, (bitAt_eq_ite_iff v.bits (by omega) b0).mpr h0,
      (bitAt_eq_ite_iff v.bits (by omega) false).mpr h1,
      (bitAt_eq_ite_iff v.bits (by omega) true).mpr h2,
      (bitAt_eq_ite_iff v.bits (by omega) false).mpr h3, hK⟩

/-- **The `T = 2` `nodeClassOf` pattern is exactly the disjoint union of the two
`family2ResidualClassOf` classes.** `nodeClassOf`'s four fixed positions at `i = 1`
(`0` and `t - 1 + 1, t - 1 + 2, t - 1 + 3 = t, t + 1, t + 2`) are exactly the positions
`family2ResidualClassOf` also fixes, so the two definitions agree on the same base set;
`family2ResidualClassOf` only adds the further `bK` split. `Family2`'s aggregation uses this
to refine `nodeClassOf`'s coarse `16`-way partition (`sum_layer_eq_sum_nodeClassOf`) into the finer
`14 + 2×2` list its circuits are built from. -/
theorem nodeClassOf_T2_eq_union_family2Residual (L : Fin ((t + 3) ^ 2)) (hL : L.val / (t + 3) = 1)
    (ht : 1 ≤ t) (b0 : Bool) :
    nodeClassOf t L b0 false true false =
      family2ResidualClassOf t L b0 true ∪ family2ResidualClassOf t L b0 false := by
  ext v
  rw [mem_nodeClassOf_iff, Finset.mem_union, mem_family2ResidualClassOf_iff,
    mem_family2ResidualClassOf_iff]
  rw [hL]
  have e1 : t - 1 + 1 = t := by omega
  have e2 : t - 1 + 2 = t + 1 := by omega
  have e3 : t - 1 + 3 = t + 2 := by omega
  rw [e1, e2, e3]
  constructor
  · rintro ⟨hLv, h0, h1, h2, h3⟩
    rcases Bool.eq_false_or_eq_true (decide (bitField v.bits 1 (t - 1) = 0)) with hK | hK
    · exact Or.inl ⟨hLv, h0, h1, h2, h3, hK⟩
    · exact Or.inr ⟨hLv, h0, h1, h2, h3, hK⟩
  · rintro (⟨hLv, h0, h1, h2, h3, -⟩ | ⟨hLv, h0, h1, h2, h3, -⟩) <;> exact ⟨hLv, h0, h1, h2, h3⟩

section Family2ResidualCircuit

-- `{s carrierDim S q}`/`[Fact (Irreducible q)]` and the `AdjoinRoot q` `CharP`/`Algebra` instances
-- are in scope from the enclosing `LeftmostBitSplitCircuit` section (this section is
-- nested inside it, not a sibling); redeclaring them here would shadow them with fresh variables
-- the calls below cannot use, and a second local instance would reintroduce the instance mismatch
-- described at `GenericClassCircuit`.

/-- The four bits `family2ResidualClassOf` fixes directly (before the `K`-range), for `t ≥ 1`. -/
private theorem family2Residual_hPdisj (ht : 1 ≤ t) :
    ∀ i (_hi : i < t - 1), (⟨1 + i, by omega⟩ : Fin (t + 3)) ∉
      ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
        Finset (Fin (t + 3))) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family2ResidualClassOf L b0 true`'s `Σ_v`-contribution**
(the "coset" side: `K = 0`, i.e. bits `1, …, t-1` all vanish). -/
theorem family2ResidualClassOf_true_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) (b0 : Bool)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t - 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then b0
            else if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family2ResidualClassOf t L b0 true,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  -- Inlined rather than applying
  -- `bitField_eq_zero_nodalPolynomial_circuit_exists` at this family's concrete `P`/`val` times out
  -- at `whnf`: the cost is in substituting these concrete (nested
  -- `if`/`Finset.image`) arguments into the generic circuit theorem, not in the local
  -- instances. So this redoes the low-level derivation directly, as
  -- `nodeClassOf_nodalPolynomial_circuit_exists` does relative to `bitClassOf_...`.
  set P : Finset (Fin (t + 3)) := ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
      ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun p => if p.val = 0 then b0
      else if p.val = t then false else if p.val = t + 1 then true else false with hval_def
  have hPdisj := family2Residual_hPdisj t ht
  set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (t - 1))).image
    (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
  set val' : Fin (t + 3) → Bool := fun p => if p.val = 0 then b0
      else if p.val = t + 1 then true else false with hval'_def
  set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P'.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (hHeq ▸ hc)
  refine ⟨C, ?_, fun x => ?_⟩
  · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
    have hcm : carrierDim - m ≤ carrierDim := by omega
    have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
    omega
  · have hvaleq : val' = (fun p : Fin (t + 3) => if p ∈ P then val p else false) := by
      funext p
      by_cases h0 : p.val = 0
      · have hp0 : p = (⟨0, by omega⟩ : Fin (t + 3)) := Fin.ext h0
        simp [hval'_def, hval_def, hP_def, hp0]
      · by_cases h1 : p.val = t + 1
        · have hp1 : p = (⟨t + 1, by omega⟩ : Fin (t + 3)) := Fin.ext h1
          simp [hval'_def, hval_def, hP_def, hp1]
        · by_cases hpt : p.val = t
          · have hpt' : p = (⟨t, by omega⟩ : Fin (t + 3)) := Fin.ext hpt
            simp [hval'_def, hval_def, hP_def, hpt']
          · by_cases hpt2 : p.val = t + 2
            · have hpt2' : p = (⟨t + 2, by omega⟩ : Fin (t + 3)) := Fin.ext hpt2
              simp [hval'_def, hval_def, hP_def, hpt2']
            · have hnotin : p ∉ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                  ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                push Not
                exact ⟨h0, hpt, h1, hpt2⟩
              rw [← hP_def] at hnotin
              rw [hval'_def, ite_eq_right hnotin]
              simp [h0, h1]
    rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P' val' (binarySpanFinset basis carrierDim)]
    congr 2
    rw [hvaleq, ← allZeroRange_class_eq_bitFix t 1 (t - 1) (by omega) P hPdisj val L,
      family2ResidualClassOf_eq_bitFix t L ht b0 true]
    ext v
    simp only [decide_eq_true_eq, bitField_eq_zero_iff_forall]
    tauto

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family2ResidualClassOf L b0 false`'s `Σ_v`-contribution**
(the "not a coset" side: `K ≠ 0`, needing the leftmost-1-bit split). Inlined (not called via
`bitField_ne_zero_nodalPolynomial_circuit_exists`) for the same reason as the `true` case: a flat
numeral-comparison value function avoids the concrete-`Finset`-membership `whnf` blow-up. -/
theorem family2ResidualClassOf_false_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) (b0 : Bool)
    (hc : ∀ r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then b0
            else if (frameCoordEquiv t L.val j).val = t + 1 then true
            else if (frameCoordEquiv t L.val j).val = 1 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ (t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family2ResidualClassOf t L b0 false,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P : Finset (Fin (t + 3)) := ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
      ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun p => if p.val = 0 then b0
      else if p.val = t then false else if p.val = t + 1 then true else false with hval_def
  have hPdisj := family2Residual_hPdisj t ht
  have hCi : ∀ r : Fin (t - 1), ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
    intro r
    set val' : Fin (t + 3) → Bool := fun p => if p.val = 0 then b0
        else if p.val = t + 1 then true else if p.val = 1 + r.val then true else false
      with hval'_def
    set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
      (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
    set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
    set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
      with hFixed_def
    set T' : Finset (Fin carrierDim) := Fixedᶜ.image
        (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
    set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
    set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
    have hTcard : m = (t + 3) - P'.card := by
      rw [hm_def, hFixed_def, card_compl_eq]
      congr 1
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hle : m ≤ carrierDim := by rw [hTcard]; omega
    have heqdim : m + (carrierDim - m) = carrierDim := by omega
    have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
    have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
        2 ^ (m + (carrierDim - m)) := by
      rw [heqdim]; exact hcardCarrier
    have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
    have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
      rw [hv0_def]
      exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
      (carrierDim - m)
      (deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
      hcardH hcardW (hHeq ▸ hc r.val r.isLt)
    refine ⟨C, ?_, fun x => ?_⟩
    · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
      have hcm : carrierDim - m ≤ carrierDim := by omega
      have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
      omega
    · have hvaleq : val' = (fun p : Fin (t + 3) => if p ∈ P then val p else decide (p.val = 1 + r.val)) := by
        funext p
        by_cases h0 : p.val = 0
        · have hp0 : p = (⟨0, by omega⟩ : Fin (t + 3)) := Fin.ext h0
          simp [hval'_def, hval_def, hP_def, hp0]
        · by_cases h1 : p.val = t + 1
          · have hp1 : p = (⟨t + 1, by omega⟩ : Fin (t + 3)) := Fin.ext h1
            simp [hval'_def, hval_def, hP_def, hp1]
          · by_cases hpt : p.val = t
            · have hpt' : p = (⟨t, by omega⟩ : Fin (t + 3)) := Fin.ext hpt
              have hinP : p ∈ P := by rw [hP_def]; simp [hpt']
              have hne : p.val ≠ 1 + r.val := by omega
              rw [hval'_def, hval_def]
              dsimp only
              rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hne, ite_eq_left hinP, ite_eq_right h0, ite_eq_left hpt]
            · by_cases hpt2 : p.val = t + 2
              · have hpt2' : p = (⟨t + 2, by omega⟩ : Fin (t + 3)) := Fin.ext hpt2
                have hinP : p ∈ P := by rw [hP_def]; simp [hpt2']
                have hne : p.val ≠ 1 + r.val := by omega
                rw [hval'_def, hval_def]
                dsimp only
                rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hne, ite_eq_left hinP, ite_eq_right h0,
                  ite_eq_right hpt, ite_eq_right h1]
              · have hnotin : p ∉ P := by
                  rw [hP_def]
                  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                  push Not
                  exact ⟨h0, hpt, h1, hpt2⟩
                rw [hval'_def, ite_eq_right hnotin]
                simp [h0, h1]
      rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
        hcarrier L P' val' (binarySpanFinset basis carrierDim)]
      congr 2
      rw [hvaleq,
        ← leftmostBit_class_eq_bitFix t 1 (t - 1) (by omega) r.val r.isLt P hPdisj val L]
  choose Ci hCisize hCieval using hCi
  refine ⟨sumAlgCircuit Ci, ?_, fun x => ?_⟩
  · exact size_sumAlgCircuit_le Ci hCisize
  · rw [eval_sumAlgCircuit]
    have e1 : ∑ r : Fin (t - 1), (Ci r).eval (fun _ => x) =
        ∑ r : Fin (t - 1), (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x :=
      Finset.sum_congr rfl (fun r _ => hCieval r x)
    rw [e1, ← Polynomial.eval_finsetSum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k =>
        ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (1 + k) = 1 ∧ ∀ j < k, bitAt v.bits (1 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v))]
    rw [← sum_bitField_ne_zero_eq_sum_leftmost t L P val 1 (t - 1)
      (fun v => nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
        (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
          S q v))]
    rw [family2ResidualClassOf_eq_bitFix t L ht b0 false]
    congr 1

set_option maxHeartbeats 1000000 in
/-- **All `16` `nodeClassOf` patterns at the `Family2` layer, aggregated into one circuit.**
This covers *every* bit-pattern uniformly (`nodeClassOf_nodalPolynomial_circuit_exists` holds at
`i = 1`). For the whole layer's `Σ_v` contribution, `factor` is taken to be `0` at the single
`T = 2` bit-pattern (`(b1, b2, b3) = (false, true, false)`) and
`family2Residual_nodalPolynomial_circuit_exists`'s finer circuit is added instead, as with
`genericLayers_nodalPolynomial_circuit_exists`'s `factor := 0` exclusion
(`nodeClassOf_T2_eq_union_family2Residual` / `sum_layer_eq_sum_nodeClassOf` show this recovers
the whole layer, with no double-counting). -/
theorem family2NodeClassOf_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (hL : isFamily2Layer t L) (ht : 1 ≤ t)
    (hc : ∀ b0 b1 b2 b3 : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - 1 + 1, tsub_one_lt_add_three t 1⟩,
                ⟨t - 1 + 2, tsub_two_lt_add_three t 1⟩,
                ⟨t - 1 + 3, tsub_three_lt_add_three t 1 (by norm_num) ht⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - 1 + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - 1 + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factor : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 16 * (((Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
          (fun p => (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size) +
        (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1) + 1)
        + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (factor b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x := by
  classical
  set Bsup : ℕ := (Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
    (fun p => (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size) with hBsup_def
  set B0 : ℕ := 7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2
    with hB0_def
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype (ι := Bool × Bool × Bool × Bool)
    (fun p x => (factor p.1 p.2.1 p.2.2.1 p.2.2.2).eval (fun _ => x) *
      (∑ v ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval x)
    (Bsup + B0 + 1)
    (fun p => by
      obtain ⟨D, hDsize, hDeval⟩ := nodeClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq
        hqdeg hcarrier hli L 1 hL.2 (le_refl 1) ht p.1 p.2.1 p.2.2.1 p.2.2.2
        (hc p.1 p.2.1 p.2.2.1 p.2.2.2)
      refine ⟨AlgCircuit.mul (factor p.1 p.2.1 p.2.2.1 p.2.2.2) D, ?_, fun x => ?_⟩
      · have hle : (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size ≤ Bsup :=
          Finset.le_sup (f := fun p : Bool × Bool × Bool × Bool =>
            (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size) (Finset.mem_univ p)
        simp only [AlgCircuit.size]
        omega
      · simp only [AlgCircuit.eval]
        rw [hDeval])
  refine ⟨C, ?_, fun x => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by simp [Fintype.card_prod]
    rw [h1]
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
/-- **`Family2`'s residual `T = 2` classes, aggregated into one circuit.** Combines
`family2ResidualClassOf_true_nodalPolynomial_circuit_exists` and `..._false_...` over both `b0`
and both `bK`, into one circuit for the residual `Σ_v`-contribution, added alongside
`family2NodeClassOf_nodalPolynomial_circuit_exists` (with `factor := 0` there at the `T = 2`
pattern). -/
theorem family2Residual_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t)
    (hcT : ∀ b0 : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t - 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then b0
            else if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hcF : ∀ (b0 : Bool) r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then b0
            else if (frameCoordEquiv t L.val j).val = t + 1 then true
            else if (frameCoordEquiv t L.val j).val = 1 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factor : Bool → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 4 * ((max (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2)
            ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1) +
          (Finset.univ : Finset (Bool × Bool)).sup (fun i => (factor i.1 i.2).size) + 1) + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ b0 : Bool, ∑ bK : Bool,
          (factor b0 bK).eval (fun _ => x) *
            (∑ v ∈ family2ResidualClassOf t L b0 bK,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x := by
  classical
  set BT : ℕ := 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 with hBT_def
  set BF : ℕ := (t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1
    with hBF_def
  set Bsup : ℕ := (Finset.univ : Finset (Bool × Bool)).sup (fun i => (factor i.1 i.2).size)
    with hBsup_def
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype (ι := Bool × Bool)
    (fun i x => (factor i.1 i.2).eval (fun _ => x) *
      (∑ v ∈ family2ResidualClassOf t L i.1 i.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval x)
    (max BT BF + Bsup + 1)
    (fun i => by
      obtain ⟨b0, bK⟩ := i
      have hle : (factor b0 bK).size ≤ Bsup :=
        Finset.le_sup (f := fun i : Bool × Bool => (factor i.1 i.2).size) (Finset.mem_univ (b0, bK))
      cases bK with
      | true =>
        obtain ⟨D, hDsize, hDeval⟩ := family2ResidualClassOf_true_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L ht b0 (hcT b0)
        refine ⟨AlgCircuit.mul (factor b0 true) D, ?_, fun x => ?_⟩
        · simp only [AlgCircuit.size]
          have : D.size ≤ max BT BF := hDsize.trans (le_max_left _ _)
          omega
        · simp only [AlgCircuit.eval]; rw [hDeval]
      | false =>
        obtain ⟨D, hDsize, hDeval⟩ := family2ResidualClassOf_false_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L ht b0 (hcF b0)
        refine ⟨AlgCircuit.mul (factor b0 false) D, ?_, fun x => ?_⟩
        · simp only [AlgCircuit.size]
          have : D.size ≤ max BT BF := hDsize.trans (le_max_right _ _)
          omega
        · simp only [AlgCircuit.eval]; rw [hDeval])
  refine ⟨C, ?_, fun x => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card (Bool × Bool) = 4 := by simp [Fintype.card_prod]
    rw [h1]
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `family2NodeClassOf_nodalPolynomial_circuit_exists`.** Same
16-bit-pattern aggregation at the `Family2` layer, via `sum_circuit_exists_of_fintype_weighted`
with the per-pattern content circuit lifted into the ambient arity via
`AlgCircuit.mapVar (fun _ : Fin 1 => emb0)`. -/
theorem family2NodeClassOf_nodalPolynomial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (hL : isFamily2Layer t L) (ht : 1 ≤ t)
    (hc : ∀ b0 b1 b2 b3 : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - 1 + 1, tsub_one_lt_add_three t 1⟩,
                ⟨t - 1 + 2, tsub_two_lt_add_three t 1⟩,
                ⟨t - 1 + 3, tsub_three_lt_add_three t 1 (by norm_num) ht⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - 1 + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - 1 + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (emb0 : Fin N)
    (factor : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤ 16 * (((Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
          (fun p => (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size) +
        (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1) + 1)
        + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (factor b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0) := by
  classical
  set Bsup : ℕ := (Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
    (fun p => (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size) with hBsup_def
  set B0 : ℕ := 7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2
    with hB0_def
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype_weighted (ι := Bool × Bool × Bool × Bool)
    (N := N)
    (fun p z => (factor p.1 p.2.1 p.2.2.1 p.2.2.2).eval z *
      (∑ v ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval (z emb0))
    (Bsup + B0 + 1)
    (fun p => by
      obtain ⟨D, hDsize, hDeval⟩ := nodeClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq
        hqdeg hcarrier hli L 1 hL.2 (le_refl 1) ht p.1 p.2.1 p.2.2.1 p.2.2.2
        (hc p.1 p.2.1 p.2.2.1 p.2.2.2)
      refine ⟨AlgCircuit.mul (factor p.1 p.2.1 p.2.2.1 p.2.2.2)
        (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D), ?_, fun z => ?_⟩
      · have hle : (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size ≤ Bsup :=
          Finset.le_sup (f := fun p : Bool × Bool × Bool × Bool =>
            (factor p.1 p.2.1 p.2.2.1 p.2.2.2).size) (Finset.mem_univ p)
        simp only [AlgCircuit.size, AlgCircuit.size_mapVar]
        omega
      · simp only [AlgCircuit.eval]
        rw [AlgCircuit.eval_mapVar]
        exact congrArg (fun w => (factor p.1 p.2.1 p.2.2.1 p.2.2.2).eval z * w) (hDeval (z emb0)))
  refine ⟨C, ?_, fun z => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by simp [Fintype.card_prod]
    rw [h1]
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `family2Residual_nodalPolynomial_circuit_exists`.** Same
`T = 2` residual-class aggregation over `(b0, bK)`, via `sum_circuit_exists_of_fintype_weighted`
with each per-class content circuit lifted into the ambient arity via
`AlgCircuit.mapVar (fun _ : Fin 1 => emb0)`. -/
theorem family2Residual_nodalPolynomial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t)
    (hcT : ∀ b0 : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t - 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then b0
            else if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hcF : ∀ (b0 : Bool) r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then b0
            else if (frameCoordEquiv t L.val j).val = t + 1 then true
            else if (frameCoordEquiv t L.val j).val = 1 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (emb0 : Fin N)
    (factor : Bool → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤ 4 * ((max (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2)
            ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1) +
          (Finset.univ : Finset (Bool × Bool)).sup (fun i => (factor i.1 i.2).size) + 1) + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ∑ b0 : Bool, ∑ bK : Bool,
          (factor b0 bK).eval z *
            (∑ v ∈ family2ResidualClassOf t L b0 bK,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0) := by
  classical
  set BT : ℕ := 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 with hBT_def
  set BF : ℕ := (t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1
    with hBF_def
  set Bsup : ℕ := (Finset.univ : Finset (Bool × Bool)).sup (fun i => (factor i.1 i.2).size)
    with hBsup_def
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype_weighted (ι := Bool × Bool)
    (N := N)
    (fun i z => (factor i.1 i.2).eval z *
      (∑ v ∈ family2ResidualClassOf t L i.1 i.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval (z emb0))
    (max BT BF + Bsup + 1)
    (fun i => by
      obtain ⟨b0, bK⟩ := i
      have hle : (factor b0 bK).size ≤ Bsup :=
        Finset.le_sup (f := fun i : Bool × Bool => (factor i.1 i.2).size) (Finset.mem_univ (b0, bK))
      cases bK with
      | true =>
        obtain ⟨D, hDsize, hDeval⟩ := family2ResidualClassOf_true_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L ht b0 (hcT b0)
        refine ⟨AlgCircuit.mul (factor b0 true) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
          ?_, fun z => ?_⟩
        · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]
          have : D.size ≤ max BT BF := hDsize.trans (le_max_left _ _)
          omega
        · simp only [AlgCircuit.eval]
          rw [AlgCircuit.eval_mapVar]
          exact congrArg (fun w => (factor b0 true).eval z * w) (hDeval (z emb0))
      | false =>
        obtain ⟨D, hDsize, hDeval⟩ := family2ResidualClassOf_false_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L ht b0 (hcF b0)
        refine ⟨AlgCircuit.mul (factor b0 false) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
          ?_, fun z => ?_⟩
        · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]
          have : D.size ≤ max BT BF := hDsize.trans (le_max_right _ _)
          omega
        · simp only [AlgCircuit.eval]
          rw [AlgCircuit.eval_mapVar]
          exact congrArg (fun w => (factor b0 false).eval z * w) (hDeval (z emb0)))
  refine ⟨C, ?_, fun z => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card (Bool × Bool) = 4 := by simp [Fintype.card_prod]
    rw [h1]
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

end Family2ResidualCircuit

end Family2ResidualLayer

/-! ## Part L: the `i = 0` layers (Family 3)

The last special-layer family: `i = 0` (`t+3` layers). `extraInputVertexOf` is *not* automatically
`False` here (it is pinned to layer `0`, and `L.val = 0` exactly when `i = i' = 0`), so this is the
only family needing a direct analysis of `extraInputVertexOf` itself. Two sub-cases:

* `i' ≠ 0` (`Family3OtherLayer`, `t+2` layers): `arrival = inert` (`w`-independent), `transport`
  depends only on the bit at `i'` itself (already `t-i+2 ≥ i'` since `i=0`), and `blankBranch`
  depends on whether the *complementary* low bits `bitField w 0 i'` vanish. Fixing both (`bFlip`,
  `bZ`) gives `4` classes/layer.
* `i = i' = 0` (`Family3RootLayer`, the single root layer): `arrival = root(rootPos t w)` and
  `extraInputVertexOf` are *both* full-word dyadic tests on `bitField w 0 (t+3)`, against `2^(t+1)`
  (3-way) and `3·2^t` (2-way) respectively; since `2^(t+1) < 3·2^t` these combine into exactly `4`
  disjoint ranges (`family3RootCond`), each also split by the flip bit `0` for the selectors, `8`
  classes total for this one layer. -/

section Family3RootLayer

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- **`extraInputVertexOf`, characterized at layer `0`**: exactly the vertices whose full word
value is `≥ 3·2^t` (`deBruijnVertexOfIndex`'s numbering makes `m ↦ 2·2^t+1+m` a bijection onto
`[2·2^t+1, 8·2^t)`, and `2^t - 1 ≤ m` cuts this down to `[3·2^t, 8·2^t)`, which is already all of
`[3·2^t, 2^(t+3))` since `bitField` values are always `< 2^(t+3) = 8·2^t`). -/
theorem extraInputVertexOf_iff_of_layer_zero (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv0 : v.layer.val = 0) :
    extraInputVertexOf t v ↔ 3 * 2 ^ t ≤ bitField v.bits 0 (t + 3) := by
  have h8 : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 from by norm_num, mul_comm]
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  unfold extraInputVertexOf
  constructor
  · rintro ⟨m, hm1, hm2, hveq⟩
    have hbits : v.bits = natToDeBruijnBits (t + 3) (2 * 2 ^ t + 1 + m) := by
      rw [hveq]; rfl
    have hn : 2 * 2 ^ t + 1 + m < 2 ^ (t + 3) := by rw [h8]; omega
    have hbf : bitField v.bits 0 (t + 3) = 2 * 2 ^ t + 1 + m := by
      rw [hbits, bitField_natToDeBruijnBits_full (t + 3) (2 * 2 ^ t + 1 + m) hn]
    omega
  · intro hge
    set n := bitField v.bits 0 (t + 3) with hn_def
    have hlt : n < 2 ^ (t + 3) := bitField_lt v.bits 0 (t + 3)
    refine ⟨n - (2 * 2 ^ t + 1), by omega, by omega, ?_⟩
    have hveq : v = deBruijnVertexOfIndex t n := by
      have hL : v.layer = (⟨0, by positivity⟩ : Fin ((t + 3) ^ 2)) := Fin.ext hv0
      have hB : v.bits = natToDeBruijnBits (t + 3) n := (natToDeBruijnBits_bitField v.bits).symm
      unfold deBruijnVertexOfIndex
      exact Prod.ext hL hB
    rw [hveq]
    congr 1
    omega

/-- The `4`-way case split combining `rootPos`'s `3`-way threshold against `2^(t+1)` with
`extraInputVertexOf`'s own threshold against `3·2^t`. -/
def family3RootCond (t : ℕ) (r : Fin 4) (w : Fin (t + 3) → Bool) : Prop :=
  if r.val = 0 then bitField w 0 (t + 3) < 2 ^ (t + 1)
  else if r.val = 1 then bitField w 0 (t + 3) = 2 ^ (t + 1)
  else if r.val = 2 then 2 ^ (t + 1) < bitField w 0 (t + 3) ∧ bitField w 0 (t + 3) < 3 * 2 ^ t
  else 3 * 2 ^ t ≤ bitField w 0 (t + 3)

instance instDecidableFamily3RootCond (r : Fin 4) (w : Fin (t + 3) → Bool) :
    Decidable (family3RootCond t r w) := by
  unfold family3RootCond
  infer_instance

/-- `2^(t+1) < 3·2^t`, so `family3RootCond`'s four ranges are disjoint. -/
theorem two_pow_succ_lt_three_mul_two_pow (t : ℕ) : (2 : ℕ) ^ (t + 1) < 3 * 2 ^ t := by
  have hpow : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

/-- **The partition proof for `family3RootCond`.** -/
theorem existsUnique_family3RootCond (w : Fin (t + 3) → Bool) : ∃! r : Fin 4, family3RootCond t r w := by
  have h2lt3 := two_pow_succ_lt_three_mul_two_pow t
  rcases lt_trichotomy (bitField w 0 (t + 3)) (2 ^ (t + 1)) with h1 | h1 | h1
  · refine ⟨0, h1, ?_⟩
    rintro r hr
    fin_cases r <;> simp [family3RootCond] at hr <;> first | rfl | (exfalso; omega)
  · refine ⟨1, h1, ?_⟩
    rintro r hr
    fin_cases r <;> simp [family3RootCond] at hr <;> first | rfl | (exfalso; omega)
  · rcases lt_or_ge (bitField w 0 (t + 3)) (3 * 2 ^ t) with h2 | h2
    · refine ⟨2, ⟨h1, h2⟩, ?_⟩
      rintro r hr
      fin_cases r <;> simp [family3RootCond] at hr <;> first | rfl | (exfalso; omega)
    · refine ⟨3, h2, ?_⟩
      rintro r hr
      fin_cases r <;> simp [family3RootCond] at hr <;> first | rfl | (exfalso; omega)

/-- **`rootPos` is constant across a fixed `family3RootCond` range.** -/
theorem rootPos_eq_of_family3RootCond (r : Fin 4) (w w' : Fin (t + 3) → Bool)
    (hw : family3RootCond t r w) (hw' : family3RootCond t r w') :
    rootPos t w = rootPos t w' := by
  have h2lt3 := two_pow_succ_lt_three_mul_two_pow t
  unfold rootPos
  fin_cases r <;> simp [family3RootCond] at hw hw'
  · rw [ite_eq_left hw, ite_eq_left hw']
  · have h1 : ¬ bitField w 0 (t + 3) < 2 ^ (t + 1) := by omega
    have h1' : ¬ bitField w' 0 (t + 3) < 2 ^ (t + 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h1', ite_eq_left hw, ite_eq_left hw']
  · obtain ⟨hlo, hhi⟩ := hw
    obtain ⟨hlo', hhi'⟩ := hw'
    have h1 : ¬ bitField w 0 (t + 3) < 2 ^ (t + 1) := by omega
    have h1' : ¬ bitField w' 0 (t + 3) < 2 ^ (t + 1) := by omega
    have h2 : bitField w 0 (t + 3) ≠ 2 ^ (t + 1) := by omega
    have h2' : bitField w' 0 (t + 3) ≠ 2 ^ (t + 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h1', ite_eq_right h2, ite_eq_right h2']
  · have h1 : ¬ bitField w 0 (t + 3) < 2 ^ (t + 1) := by omega
    have h1' : ¬ bitField w' 0 (t + 3) < 2 ^ (t + 1) := by omega
    have h2 : bitField w 0 (t + 3) ≠ 2 ^ (t + 1) := by omega
    have h2' : bitField w' 0 (t + 3) ≠ 2 ^ (t + 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h1', ite_eq_right h2, ite_eq_right h2']

/-- The single root layer `i = i' = 0`. -/
def isFamily3RootLayer (t : ℕ) (L : Fin ((t + 3) ^ 2)) : Prop := L.val = 0

instance instDecidablePredIsFamily3RootLayer : DecidablePred (isFamily3RootLayer t) := by
  unfold isFamily3RootLayer; infer_instance

/-- **The `vTypeFields` constancy lemma for the root layer.** Fixing the `family3RootCond` range
`r` already makes `vTypeFields t 0 0` constant (the flip bit `0` is *not* needed for `vTypeOf`
itself — only for the selectors, exactly as in `Family1Layer`), given `1 ≤ t`. -/
theorem vTypeFields_eq_of_family3Root (w w' : Fin (t + 3) → Bool) (ht : 1 ≤ t) (r : Fin 4)
    (hw : family3RootCond t r w) (hw' : family3RootCond t r w') :
    vTypeFields t 0 0 w = vTypeFields t 0 0 w' := by
  have harrPos : rootPos t w = rootPos t w' := rootPos_eq_of_family3RootCond t r w w' hw hw'
  have harr : arrivalOf t 0 0 w = arrivalOf t 0 0 w' := by
    unfold arrivalOf
    rw [ite_eq_right (show ¬ ((0:ℕ) ≠ 0) by omega), ite_eq_right (show ¬ ((0:ℕ) ≠ 0) by omega),
      ite_eq_left (rfl : (0:ℕ) = 0), ite_eq_left (rfl : (0:ℕ) = 0)]
    congr 1
  have htra : transportOf t 0 0 w = transportOf t 0 0 w' := by
    unfold transportOf
    rw [dite_eq_left (show (0:ℕ) < t - 0 by omega), dite_eq_left (show (0:ℕ) < t - 0 by omega)]
  have htra2 : (if (0:ℕ) ≤ t then transportOf t 0 0 w else TransportKind.inert) =
      (if (0:ℕ) ≤ t then transportOf t 0 0 w' else TransportKind.inert) := by
    rw [ite_eq_left (show (0:ℕ) ≤ t by omega), ite_eq_left (show (0:ℕ) ≤ t by omega)]
    exact htra
  have hbb : (if (0:ℕ) = 0 then some (decide (bitField w 0 0 = 0)) else none) =
      (if (0:ℕ) = 0 then some (decide (bitField w' 0 0 = 0)) else none) := by simp
  have hbc : (if (0:ℕ) = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some (⟨bitField w t 3, bitField_lt _ _ _⟩ : Fin 8) else none) =
      (if (0:ℕ) = 1 ∧ (0:ℕ) = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3) then
        some (⟨bitField w' t 3, bitField_lt _ _ _⟩ : Fin 8) else none) := by simp
  unfold vTypeFields
  rw [harr, htra2, hbb, hbc]

/-- **The root-layer class**: fixes the `family3RootCond` range `r` and the flip bit `0`
(`bFlip`). -/
def family3RootClassOf (L : Fin ((t + 3) ^ 2)) (r : Fin 4) (bFlip : Bool) :
    Finset (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :=
  Finset.univ.filter (fun v => v.layer = L ∧ family3RootCond t r v.bits ∧
    bitAt v.bits 0 = (if bFlip then 1 else 0))

theorem mem_family3RootClassOf_iff (L : Fin ((t + 3) ^ 2)) (r : Fin 4) (bFlip : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    v ∈ family3RootClassOf t L r bFlip ↔ v.layer = L ∧ family3RootCond t r v.bits ∧
      bitAt v.bits 0 = (if bFlip then 1 else 0) := by
  simp [family3RootClassOf]

/-- **The partition proof.** Every vertex of the root layer lies in *exactly one* root class. -/
theorem existsUnique_family3RootClassOf (L : Fin ((t + 3) ^ 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hv : v.layer = L) :
    ∃! p : Fin 4 × Bool, v ∈ family3RootClassOf t L p.1 p.2 := by
  obtain ⟨r, hr, hru⟩ := existsUnique_family3RootCond t v.bits
  refine ⟨(r, decide (bitAt v.bits 0 = 1)), ?_, ?_⟩
  · show v ∈ family3RootClassOf t L r (decide (bitAt v.bits 0 = 1))
    rw [mem_family3RootClassOf_iff]
    exact ⟨hv, hr, eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits 0)⟩
  · rintro ⟨r', bFlip⟩ hmem
    rw [mem_family3RootClassOf_iff] at hmem
    obtain ⟨-, hr', hbf⟩ := hmem
    exact Prod.ext (hru r' hr') (decide_eq_one_of_ite hbf)

/-- **`family3RootClassOf`'s `8` classes partition an entire layer's sum**, for any `M`-valued `g`
and *any* layer `L` (no `isFamily3RootLayer` hypothesis needed — `existsUnique_family3RootClassOf`
holds unconditionally). The `family3Root` instance of `sum_layer_eq_sum_classOf`. -/
theorem sum_layer_eq_sum_family3RootClassOf {M : Type*} [AddCommMonoid M] (L : Fin ((t + 3) ^ 2))
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v ∈ Finset.univ.filter (fun v => v.layer = L), g v =
      ∑ p : Fin 4 × Bool, ∑ v ∈ family3RootClassOf t L p.1 p.2, g v :=
  sum_layer_eq_sum_classOf t L (fun p : Fin 4 × Bool => family3RootClassOf t L p.1 p.2)
    (fun p v hv => ((mem_family3RootClassOf_iff t L p.1 p.2 v).mp hv).1)
    (fun v hv => existsUnique_family3RootClassOf t L v hv) g

/-- **`vTypeOf` is constant on the root layer's class.** -/
theorem vTypeOf_const_on_family3RootClassOf (L : Fin ((t + 3) ^ 2)) (hL : isFamily3RootLayer t L)
    (ht : 1 ≤ t) (r : Fin 4) (bFlip : Bool) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family3RootClassOf t L r bFlip) (hv' : v' ∈ family3RootClassOf t L r bFlip) :
    vTypeOf t v = vTypeOf t v' := by
  rw [mem_family3RootClassOf_iff] at hv hv'
  obtain ⟨hLv, hw, -⟩ := hv
  obtain ⟨hLv', hw', -⟩ := hv'
  rw [vTypeOf_eq_vTypeFields, vTypeOf_eq_vTypeFields, hLv, hLv']
  have hL' : L.val = 0 := hL
  have hi : L.val / (t + 3) = 0 := by rw [hL']; exact Nat.zero_div _
  have hi' : L.val % (t + 3) = 0 := by rw [hL']; exact Nat.zero_mod _
  rw [hi, hi']
  exact vTypeFields_eq_of_family3Root t v.bits v'.bits ht r hw hw'

/-- **`extraInputVertexOf` is constant on the root layer's class**: `True` exactly for `r = 3`. -/
theorem extraInputVertexOf_const_on_family3RootClassOf (L : Fin ((t + 3) ^ 2))
    (hL : isFamily3RootLayer t L) (r : Fin 4) (bFlip : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family3RootClassOf t L r bFlip) (hv' : v' ∈ family3RootClassOf t L r bFlip) :
    extraInputVertexOf t v ↔ extraInputVertexOf t v' := by
  rw [mem_family3RootClassOf_iff] at hv hv'
  obtain ⟨hLv, hw, -⟩ := hv
  obtain ⟨hLv', hw', -⟩ := hv'
  have hL' : L.val = 0 := hL
  have hv0 : v.layer.val = 0 := by rw [hLv, hL']
  have hv0' : v'.layer.val = 0 := by rw [hLv', hL']
  rw [extraInputVertexOf_iff_of_layer_zero t v hv0, extraInputVertexOf_iff_of_layer_zero t v' hv0']
  fin_cases r <;> simp [family3RootCond] at hw hw' <;> omega

/-- **`neighborIndexOf` is constant on the root layer's class.** -/
theorem neighborIndexOf_const_on_family3RootClassOf (S : Polynomial (ZMod 2))
    (L : Fin ((t + 3) ^ 2)) (hL : isFamily3RootLayer t L) (r : Fin 4) (bFlip branch : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family3RootClassOf t L r bFlip) (hv' : v' ∈ family3RootClassOf t L r bFlip) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch := by
  rw [mem_family3RootClassOf_iff] at hv hv'
  obtain ⟨hLv, -, hb⟩ := hv
  obtain ⟨hLv', -, hb'⟩ := hv'
  apply neighborIndexOf_eq_of_bit_eq t S v v' branch (hLv.trans hLv'.symm)
  have hlt : v'.layer.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
  have hbAt : bitAt v.bits (v'.layer.val % (t + 3)) = bitAt v'.bits (v'.layer.val % (t + 3)) := by
    rw [hLv', hL]
    exact hb.trans hb'.symm
  exact bits_eq_of_bitAt_eq v.bits v'.bits (v'.layer.val % (t + 3)) hlt hbAt

/-- **The class-count bound.** The root layer is unique. -/
theorem card_isFamily3RootLayer_le (t : ℕ) :
    (Finset.univ.filter (isFamily3RootLayer t)).card ≤ 1 := by
  have : Finset.univ.filter (isFamily3RootLayer t) ⊆
      {(⟨0, by positivity⟩ : Fin ((t + 3) ^ 2))} := by
    intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFamily3RootLayer] at hL
    simp [Finset.mem_singleton]
    exact Fin.ext hL
  calc (Finset.univ.filter (isFamily3RootLayer t)).card
      ≤ ({(⟨0, by positivity⟩ : Fin ((t + 3) ^ 2))} : Finset _).card := Finset.card_le_card this
    _ = 1 := Finset.card_singleton _

/-- The `2`-bit field `bitField w lo 2` written out as its two bits, least-significant first. -/
theorem bitField_two_eq {k : ℕ} (w : Fin k → Bool) (lo : ℕ) :
    bitField w lo 2 = bitAt w lo + 2 * bitAt w (lo + 1) := by
  have h1 : bitField w lo 1 = bitAt w lo := bitField_one w lo
  have h2 : bitField w lo 2 = bitField w lo 1 + 2 ^ 1 * bitAt w (lo + 1) := bitField_succ w lo 1
  rw [h2, h1]; ring

/-- **`family3RootCond`'s `r = 0` range, at the bit level**: the top two bits both vanish. -/
theorem family3RootCond_zero_iff (w : Fin (t + 3) → Bool) :
    family3RootCond t 0 w ↔ bitAt w (t + 1) = 0 ∧ bitAt w (t + 2) = 0 := by
  show bitField w 0 (t + 3) < 2 ^ (t + 1) ↔ _
  have hsplit : bitField w 0 (t + 3) = bitField w 0 (t + 1) + 2 ^ (t + 1) * bitField w (t + 1) 2 := by
    simpa using bitField_split w 0 (t + 1) 2
  have hlt : bitField w 0 (t + 1) < 2 ^ (t + 1) := bitField_lt w 0 (t + 1)
  have h2 : bitField w (t + 1) 2 = bitAt w (t + 1) + 2 * bitAt w (t + 2) := bitField_two_eq w (t + 1)
  have hb1 := bitAt_le_one w (t + 1)
  have hb2 := bitAt_le_one w (t + 2)
  rw [hsplit, h2]
  interval_cases (bitAt w (t + 1)) <;> interval_cases (bitAt w (t + 2)) <;> omega

/-- **`family3RootClassOf` at `r = 0`, as a single fixed-bit-set condition**: bits `t+1, t+2` fixed
to `0`, bit `0` fixed to `bFlip`. A plain coset — no split needed. -/
theorem family3RootClassOf_zero_eq_bitFix (L : Fin ((t + 3) ^ 2)) (bFlip : Bool) :
    family3RootClassOf t L 0 bFlip =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then bFlip else false)) := by
  ext v
  rw [mem_family3RootClassOf_iff, family3RootCond_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, ⟨h1, h2⟩, h0⟩
    refine ⟨hLv, ?_⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp <;> subst hp
    · simpa using (bitAt_eq_ite_iff v.bits (by omega) bFlip).mp h0
    · simp only [ite_eq_right (by omega : t + 1 ≠ 0)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h1)
    · simp only [ite_eq_right (by omega : t + 2 ≠ 0)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h2)
  · rintro ⟨hLv, hall⟩
    have h0 := hall ⟨0, by omega⟩ (by simp)
    have h1 := hall ⟨t + 1, by omega⟩ (by simp)
    have h2 := hall ⟨t + 2, by omega⟩ (by simp)
    simp only [] at h0
    simp only [ite_eq_right (by omega : t + 1 ≠ 0)] at h1
    simp only [ite_eq_right (by omega : t + 2 ≠ 0)] at h2
    exact ⟨hLv, ⟨(bitAt_eq_ite_iff v.bits (by omega) false).mpr h1,
      (bitAt_eq_ite_iff v.bits (by omega) false).mpr h2⟩,
      (bitAt_eq_ite_iff v.bits (by omega) bFlip).mpr h0⟩

section Family3RootZeroCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family3RootClassOf L 0 bFlip`'s `Σ_v`-contribution.** -/
theorem family3RootClassOf_zero_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (bFlip : Bool)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3RootClassOf t L 0 bFlip,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P : Finset (Fin (t + 3)) := ({⟨0, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
      Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun p => if p.val = 0 then bFlip else false with hval_def
  set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (hHeq ▸ hc)
  refine ⟨C, ?_, fun x => ?_⟩
  · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
    have hcm : carrierDim - m ≤ carrierDim := by omega
    have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
    omega
  · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P val (binarySpanFinset basis carrierDim),
      ← family3RootClassOf_zero_eq_bitFix t L bFlip]

end Family3RootZeroCircuit

/-- **`family3RootCond`'s `r = 1` range, at the bit level**: bit `t+1` set, bit `t+2` clear, and
the low bits `0, …, t` (range `[0, t+1)`) all vanish. Forces `bitAt _ 0 = 0`, so
`family3RootClassOf _ _ 1 true` is empty (below) and only `bFlip = false` is realizable. -/
theorem family3RootCond_one_iff (w : Fin (t + 3) → Bool) :
    family3RootCond t 1 w ↔
      bitAt w (t + 1) = 1 ∧ bitAt w (t + 2) = 0 ∧ bitField w 0 (t + 1) = 0 := by
  show bitField w 0 (t + 3) = 2 ^ (t + 1) ↔ _
  have hsplit : bitField w 0 (t + 3) = bitField w 0 (t + 1) + 2 ^ (t + 1) * bitField w (t + 1) 2 := by
    simpa using bitField_split w 0 (t + 1) 2
  have hlt : bitField w 0 (t + 1) < 2 ^ (t + 1) := bitField_lt w 0 (t + 1)
  have h2 : bitField w (t + 1) 2 = bitAt w (t + 1) + 2 * bitAt w (t + 2) := bitField_two_eq w (t + 1)
  have hb1 := bitAt_le_one w (t + 1)
  have hb2 := bitAt_le_one w (t + 2)
  rw [hsplit, h2]
  interval_cases (bitAt w (t + 1)) <;> interval_cases (bitAt w (t + 2)) <;> omega

/-- **`family3RootClassOf _ _ 1 true` is empty**: `r = 1` forces `bitAt _ 0 = 0` (bit `0` lies in
the vanishing range `[0, t+1)`), contradicting `bFlip = true`. -/
theorem family3RootClassOf_one_true_eq_empty (L : Fin ((t + 3) ^ 2)) :
    family3RootClassOf t L 1 true = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  rw [mem_family3RootClassOf_iff, family3RootCond_one_iff, bitField_eq_zero_iff_forall]
  rintro ⟨-, ⟨-, -, hrange⟩, h0⟩
  have h00 := hrange 0 (by omega)
  simp only [Nat.add_zero] at h00
  simp at h0
  omega

/-- **`family3RootClassOf _ _ 1 false`, as a single fixed-bit-set condition**: bits `t+1, t+2`
fixed (to `1, 0`), plus the all-zero range `[0, t+1)` (which already forces bit `0`, matching
`bFlip = false`). -/
theorem family3RootClassOf_one_false_eq_bitFix (L : Fin ((t + 3) ^ 2)) :
    family3RootClassOf t L 1 false =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ ({⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
          v.bits p = (if p.val = t + 1 then true else false)) ∧
        ∀ j < t + 1, bitAt v.bits (0 + j) = 0) := by
  ext v
  rw [mem_family3RootClassOf_iff, family3RootCond_one_iff, bitField_eq_zero_iff_forall]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, ⟨h1, h2, hrange⟩, -⟩
    refine ⟨hLv, ?_, hrange⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp <;> subst hp
    · simpa using (bitAt_eq_ite_iff v.bits (by omega) true).mp h1
    · simp only [ite_eq_right (by omega : t + 2 ≠ t + 1)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h2)
  · rintro ⟨hLv, hall, hrange⟩
    have h1 := hall ⟨t + 1, by omega⟩ (by simp)
    have h2 := hall ⟨t + 2, by omega⟩ (by simp)
    simp only [] at h1
    simp only [ite_eq_right (by omega : t + 2 ≠ t + 1)] at h2
    refine ⟨hLv, ⟨(bitAt_eq_ite_iff v.bits (by omega) true).mpr h1,
      (bitAt_eq_ite_iff v.bits (by omega) false).mpr h2, hrange⟩, ?_⟩
    have h00 := hrange 0 (by omega)
    simpa using h00

section Family3RootOneCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- **`family3RootClassOf L 1 true`'s `Σ_v`-contribution is `0`**: the class is empty. -/
theorem family3RootClassOf_one_true_nodalPolynomial_circuit_exists
    (L : Fin ((t + 3) ^ 2)) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1, C.size ≤ 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3RootClassOf t L 1 true,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  refine ⟨AlgCircuit.const 0, le_refl 1, fun x => ?_⟩
  rw [family3RootClassOf_one_true_eq_empty]
  simp [AlgCircuit.eval]

/-- The bits `family3RootClassOf _ _ 1 false` fixes are disjoint from its complementary range
`[0, t+1)`. -/
private theorem family3RootOne_hPdisj :
    ∀ j (_hj : j < t + 1), (⟨0 + j, by omega⟩ : Fin (t + 3)) ∉
      ({⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) := by
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family3RootClassOf L 1 false`'s `Σ_v`-contribution.** -/
theorem family3RootClassOf_one_false_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2))
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t + 1))).image
                (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3RootClassOf t L 1 false,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P : Finset (Fin (t + 3)) := ({⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
      Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun p => if p.val = t + 1 then true else false with hval_def
  have hPdisj := family3RootOne_hPdisj t
  set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (t + 1))).image
    (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
  set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P'.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (hHeq ▸ hc)
  refine ⟨C, ?_, fun x => ?_⟩
  · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
    have hcm : carrierDim - m ≤ carrierDim := by omega
    have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
    omega
  · have hvaleq : val = (fun p : Fin (t + 3) => if p ∈ P then val p else false) := by
        funext p
        by_cases hpin : p ∈ P
        · rw [ite_eq_left hpin]
        · rw [ite_eq_right hpin, hval_def]
          dsimp only
          rw [hP_def] at hpin
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hpin
          push Not at hpin
          rw [ite_eq_right hpin.1]
    rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P' val (binarySpanFinset basis carrierDim)]
    congr 2
    rw [hvaleq, ← allZeroRange_class_eq_bitFix t 0 (t + 1) (by omega) P hPdisj val L,
      family3RootClassOf_one_false_eq_bitFix t L]

end Family3RootOneCircuit

/-- **`family3RootCond`'s `r = 2` range, at the bit level**: bit `t` clear, bit `t+1` set, bit
`t+2` clear (`bitField _ t 3 = 2`, forced uniquely, as in `rootPos`'s own case split), and the low
bits `0, …, t-1` (range `[0, t)`) *not* all vanishing. -/
theorem family3RootCond_two_iff (w : Fin (t + 3) → Bool) :
    family3RootCond t 2 w ↔
      bitAt w t = 0 ∧ bitAt w (t + 1) = 1 ∧ bitAt w (t + 2) = 0 ∧ bitField w 0 t ≠ 0 := by
  show 2 ^ (t + 1) < bitField w 0 (t + 3) ∧ bitField w 0 (t + 3) < 3 * 2 ^ t ↔ _
  have hsplit : bitField w 0 (t + 3) = bitField w 0 t + 2 ^ t * bitField w t 3 := by
    simpa using bitField_split w 0 t 3
  have hlt : bitField w 0 t < 2 ^ t := bitField_lt w 0 t
  have h3 : bitField w t 3 = bitAt w t + 2 * bitAt w (t + 1) + 4 * bitAt w (t + 2) :=
    bitField_three_eq w t
  have hbt := bitAt_le_one w t
  have hb1 := bitAt_le_one w (t + 1)
  have hb2 := bitAt_le_one w (t + 2)
  have hpow : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  rw [hsplit, h3, hpow]
  interval_cases (bitAt w t) <;> interval_cases (bitAt w (t + 1)) <;> interval_cases (bitAt w (t + 2)) <;>
    omega

/-- Splits the bottom `n+1` bits off the very first bit. -/
theorem bitField_zero_succ_eq {k : ℕ} (w : Fin k → Bool) (n : ℕ) :
    bitField w 0 (n + 1) = bitAt w 0 + 2 * bitField w 1 n := by
  have h := bitField_split w 0 1 n
  rw [show (1 + n : ℕ) = n + 1 from by omega, bitField_one] at h
  exact h

/-- **`family3RootClassOf _ _ 2 true`, as a single fixed-bit-set condition**: bit `0` (fixed to
`true`, automatically making the range `[0,t)` non-vanishing, since `t ≥ 1`) plus bits `t, t+1,
t+2`. A plain coset — no split needed. -/
theorem family3RootClassOf_two_true_eq_bitFix (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) :
    family3RootClassOf t L 2 true =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
            Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then true
            else if p.val = t + 1 then true else false)) := by
  ext v
  rw [mem_family3RootClassOf_iff, family3RootCond_two_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, ⟨ht0, h1, h2, -⟩, h0⟩
    refine ⟨hLv, ?_⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp <;> subst hp
    · simpa using (bitAt_eq_ite_iff v.bits (by omega) true).mp h0
    · simp only [ite_eq_right (by omega : t ≠ 0),
      ite_eq_right (by omega : t ≠ t + 1)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using ht0)
    · simp only [ite_eq_right (by omega : t + 1 ≠ 0)]
      exact (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using h1)
    · simp only [ite_eq_right (by omega : t + 2 ≠ 0),
      ite_eq_right (by omega : t + 2 ≠ t + 1)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h2)
  · rintro ⟨hLv, hall⟩
    have h0 := hall ⟨0, by omega⟩ (by simp)
    have ht0 := hall ⟨t, by omega⟩ (by simp)
    have h1 := hall ⟨t + 1, by omega⟩ (by simp)
    have h2 := hall ⟨t + 2, by omega⟩ (by simp)
    simp only [] at h0
    simp only [ite_eq_right (by omega : t ≠ 0),
      ite_eq_right (by omega : t ≠ t + 1)] at ht0
    simp only [ite_eq_right (by omega : t + 1 ≠ 0)] at h1
    simp only [ite_eq_right (by omega : t + 2 ≠ 0),
      ite_eq_right (by omega : t + 2 ≠ t + 1)] at h2
    have hb0 : bitAt v.bits 0 = 1 := (bitAt_eq_ite_iff v.bits (by omega) true).mpr h0
    refine ⟨hLv, ⟨(bitAt_eq_ite_iff v.bits (by omega) false).mpr ht0,
      (bitAt_eq_ite_iff v.bits (by omega) true).mpr h1,
      (bitAt_eq_ite_iff v.bits (by omega) false).mpr h2, ?_⟩, hb0⟩
    rw [bitField_ne_zero_iff_exists]
    exact ⟨0, by omega, hb0⟩

/-- **`family3RootClassOf _ _ 2 false`, as a single fixed-bit-set-plus-range condition**: bit `0`
fixed to `false`, bits `t, t+1, t+2` fixed, plus the non-vanishing range `[1, t)` (equivalently
`bitField _ 1 (t-1) ≠ 0`, since bit `0` no longer contributes). -/
theorem family3RootClassOf_two_false_eq_bitFix (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) :
    family3RootClassOf t L 2 false =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
            Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then false
            else if p.val = t + 1 then true else false)) ∧
        bitField v.bits 1 (t - 1) ≠ 0) := by
  ext v
  rw [mem_family3RootClassOf_iff, family3RootCond_two_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, ⟨ht0, h1, h2, hne⟩, h0⟩
    have hb0 : bitAt v.bits 0 = 0 := by simpa using h0
    have hsplit : bitField v.bits 0 t = bitAt v.bits 0 + 2 * bitField v.bits 1 (t - 1) := by
      have := bitField_zero_succ_eq v.bits (t - 1)
      rwa [show t - 1 + 1 = t from by omega] at this
    have hne' : bitField v.bits 1 (t - 1) ≠ 0 := by
      intro hz
      rw [hz, hb0] at hsplit
      exact hne (by omega)
    refine ⟨hLv, ?_, hne'⟩
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp | hp <;> subst hp
    · simpa using (bitAt_eq_ite_iff v.bits (by omega) false).mp h0
    · simp only [ite_eq_right (by omega : t ≠ 0),
      ite_eq_right (by omega : t ≠ t + 1)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using ht0)
    · simp only [ite_eq_right (by omega : t + 1 ≠ 0)]
      exact (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using h1)
    · simp only [ite_eq_right (by omega : t + 2 ≠ 0),
      ite_eq_right (by omega : t + 2 ≠ t + 1)]
      exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h2)
  · rintro ⟨hLv, hall, hne'⟩
    have h0 := hall ⟨0, by omega⟩ (by simp)
    have ht0 := hall ⟨t, by omega⟩ (by simp)
    have h1 := hall ⟨t + 1, by omega⟩ (by simp)
    have h2 := hall ⟨t + 2, by omega⟩ (by simp)
    simp only [] at h0
    simp only [ite_eq_right (by omega : t ≠ 0),
      ite_eq_right (by omega : t ≠ t + 1)] at ht0
    simp only [ite_eq_right (by omega : t + 1 ≠ 0)] at h1
    simp only [ite_eq_right (by omega : t + 2 ≠ 0),
      ite_eq_right (by omega : t + 2 ≠ t + 1)] at h2
    have hb0 : bitAt v.bits 0 = 0 := (bitAt_eq_ite_iff v.bits (by omega) false).mpr h0
    have hsplit : bitField v.bits 0 t = bitAt v.bits 0 + 2 * bitField v.bits 1 (t - 1) := by
      have := bitField_zero_succ_eq v.bits (t - 1)
      rwa [show t - 1 + 1 = t from by omega] at this
    refine ⟨hLv, ⟨(bitAt_eq_ite_iff v.bits (by omega) false).mpr ht0,
      (bitAt_eq_ite_iff v.bits (by omega) true).mpr h1,
      (bitAt_eq_ite_iff v.bits (by omega) false).mpr h2, ?_⟩, hb0⟩
    rw [hsplit, hb0]
    omega

section Family3RootTwoCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family3RootClassOf L 2 true`'s `Σ_v`-contribution.** -/
theorem family3RootClassOf_two_true_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then true
            else if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3RootClassOf t L 2 true,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P : Finset (Fin (t + 3)) := ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
      ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun p => if p.val = 0 then true
      else if p.val = t + 1 then true else false with hval_def
  set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (hHeq ▸ hc)
  refine ⟨C, ?_, fun x => ?_⟩
  · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
    have hcm : carrierDim - m ≤ carrierDim := by omega
    have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
    omega
  · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P val (binarySpanFinset basis carrierDim),
      ← family3RootClassOf_two_true_eq_bitFix t L ht]

/-- The four bits `family3RootClassOf _ _ 2 false` fixes directly are disjoint from its
complementary range `[1, t)`. -/
private theorem family3RootTwo_hPdisj (ht : 1 ≤ t) :
    ∀ j (_hj : j < t - 1), (⟨1 + j, by omega⟩ : Fin (t + 3)) ∉
      ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
        Finset (Fin (t + 3))) := by
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family3RootClassOf L 2 false`'s `Σ_v`-contribution.** -/
theorem family3RootClassOf_two_false_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t)
    (hc : ∀ r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then false
            else if (frameCoordEquiv t L.val j).val = t + 1 then true
            else if (frameCoordEquiv t L.val j).val = 1 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ (t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3RootClassOf t L 2 false,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P : Finset (Fin (t + 3)) := ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
      ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun p => if p.val = 0 then false
      else if p.val = t + 1 then true else false with hval_def
  have hPdisj := family3RootTwo_hPdisj t ht
  have hCi : ∀ r : Fin (t - 1), ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
    intro r
    set val' : Fin (t + 3) → Bool := fun p => if p.val = 0 then false
        else if p.val = t + 1 then true else if p.val = 1 + r.val then true else false
      with hval'_def
    set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
      (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3))) with hP'_def
    set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
    set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
      with hFixed_def
    set T' : Finset (Fin carrierDim) := Fixedᶜ.image
        (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
    set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
    set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
    have hTcard : m = (t + 3) - P'.card := by
      rw [hm_def, hFixed_def, card_compl_eq]
      congr 1
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hle : m ≤ carrierDim := by rw [hTcard]; omega
    have heqdim : m + (carrierDim - m) = carrierDim := by omega
    have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
    have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
        2 ^ (m + (carrierDim - m)) := by
      rw [heqdim]; exact hcardCarrier
    have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
    have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
      rw [hv0_def]
      exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
      (carrierDim - m)
      (deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
      hcardH hcardW (hHeq ▸ hc r.val r.isLt)
    refine ⟨C, ?_, fun x => ?_⟩
    · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
      have hcm : carrierDim - m ≤ carrierDim := by omega
      have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
      omega
    · have hvaleq : val' = (fun p : Fin (t + 3) => if p ∈ P then val p else decide (p.val = 1 + r.val)) := by
        funext p
        by_cases hpin : p ∈ P
        · rw [ite_eq_left hpin]
          rw [hP_def] at hpin
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpin
          rw [hval'_def, hval_def]
          dsimp only
          have hrlt := r.isLt
          rcases hpin with hpin | hpin | hpin | hpin <;> subst hpin <;> simp <;> omega
        · rw [ite_eq_right hpin, hval'_def]
          dsimp only
          rw [hP_def] at hpin
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hpin
          push Not at hpin
          obtain ⟨hp0, hpt, hp1, hp2⟩ := hpin
          rw [ite_eq_right hp0, ite_eq_right hp1]
          by_cases hpr : p.val = 1 + r.val <;> simp [hpr]
      rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
        hcarrier L P' val' (binarySpanFinset basis carrierDim)]
      congr 2
      rw [hvaleq,
        ← leftmostBit_class_eq_bitFix t 1 (t - 1) (by omega) r.val r.isLt P hPdisj val L]
  choose Ci hCisize hCieval using hCi
  refine ⟨sumAlgCircuit Ci, ?_, fun x => ?_⟩
  · exact size_sumAlgCircuit_le Ci hCisize
  · rw [eval_sumAlgCircuit]
    have e1 : ∑ r : Fin (t - 1), (Ci r).eval (fun _ => x) =
        ∑ r : Fin (t - 1), (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (1 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (1 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x :=
      Finset.sum_congr rfl (fun r _ => hCieval r x)
    rw [e1, ← Polynomial.eval_finsetSum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k =>
        ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (1 + k) = 1 ∧ ∀ j < k, bitAt v.bits (1 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v))]
    rw [← sum_bitField_ne_zero_eq_sum_leftmost t L P val 1 (t - 1)
      (fun v => nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
        (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
          S q v))]
    rw [family3RootClassOf_two_false_eq_bitFix t L ht]

end Family3RootTwoCircuit

/-- **`family3RootCond`'s `r = 3` range, at the bit level**: bit `t+2` set (arbitrary bits `t,
t+1`), *or* bit `t+2` clear with bits `t, t+1` both set. Exactly the "`bitField _ t 3 ≥ 3`" cases,
splitting `family3RootClassOf _ _ 3` into two disjoint cosets (no leftmost-bit recursion). -/
theorem family3RootCond_three_iff (w : Fin (t + 3) → Bool) :
    family3RootCond t 3 w ↔
      bitAt w (t + 2) = 1 ∨ (bitAt w (t + 2) = 0 ∧ bitAt w (t + 1) = 1 ∧ bitAt w t = 1) := by
  show 3 * 2 ^ t ≤ bitField w 0 (t + 3) ↔ _
  have hsplit : bitField w 0 (t + 3) = bitField w 0 t + 2 ^ t * bitField w t 3 := by
    simpa using bitField_split w 0 t 3
  have hlt : bitField w 0 t < 2 ^ t := bitField_lt w 0 t
  have h3 : bitField w t 3 = bitAt w t + 2 * bitAt w (t + 1) + 4 * bitAt w (t + 2) :=
    bitField_three_eq w t
  have hbt := bitAt_le_one w t
  have hb1 := bitAt_le_one w (t + 1)
  have hb2 := bitAt_le_one w (t + 2)
  rw [hsplit, h3]
  interval_cases (bitAt w t) <;> interval_cases (bitAt w (t + 1)) <;> interval_cases (bitAt w (t + 2)) <;>
    omega

/-- **`family3RootClassOf _ _ 3` is the disjoint union of two cosets**: bit `t+2` set (bits `t,
t+1` free), or bit `t+2` clear with bits `t, t+1` both fixed to `1`. -/
theorem family3RootClassOf_three_eq_union (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) (bFlip : Bool) :
    family3RootClassOf t L 3 bFlip =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then bFlip else true)) ∪
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
            Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then bFlip else if p.val = t + 2 then false else true)) := by
  ext v
  rw [Finset.mem_union, mem_family3RootClassOf_iff, family3RootCond_three_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hLv, hcond, h0⟩
    rcases hcond with h2 | ⟨h2, h1, ht0⟩
    · left
      refine ⟨hLv, ?_⟩
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | hp <;> subst hp
      · simpa using (bitAt_eq_ite_iff v.bits (by omega) bFlip).mp h0
      · simp only [ite_eq_right (by omega : t + 2 ≠ 0)]
        exact (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using h2)
    · right
      refine ⟨hLv, ?_⟩
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | hp | hp | hp <;> subst hp
      · simpa using (bitAt_eq_ite_iff v.bits (by omega) bFlip).mp h0
      · simp only [ite_eq_right (by omega : t ≠ 0),
        ite_eq_right (by omega : t ≠ t + 2)]
        exact (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using ht0)
      · simp only [ite_eq_right (by omega : t + 1 ≠ 0),
        ite_eq_right (by omega : t + 1 ≠ t + 2)]
        exact (bitAt_eq_ite_iff v.bits (by omega) true).mp (by simpa using h1)
      · simp only [ite_eq_right (by omega : t + 2 ≠ 0)]
        exact (bitAt_eq_ite_iff v.bits (by omega) false).mp (by simpa using h2)
  · rintro (⟨hLv, hall⟩ | ⟨hLv, hall⟩)
    · have h0 := hall ⟨0, by omega⟩ (by simp)
      have h2 := hall ⟨t + 2, by omega⟩ (by simp)
      simp only [] at h0
      simp only [ite_eq_right (by omega : t + 2 ≠ 0)] at h2
      exact ⟨hLv, Or.inl ((bitAt_eq_ite_iff v.bits (by omega) true).mpr h2),
        (bitAt_eq_ite_iff v.bits (by omega) bFlip).mpr h0⟩
    · have h0 := hall ⟨0, by omega⟩ (by simp)
      have ht0 := hall ⟨t, by omega⟩ (by simp)
      have h1 := hall ⟨t + 1, by omega⟩ (by simp)
      have h2 := hall ⟨t + 2, by omega⟩ (by simp)
      simp only [] at h0
      simp only [ite_eq_right (by omega : t ≠ 0),
        ite_eq_right (by omega : t ≠ t + 2)] at ht0
      simp only [ite_eq_right (by omega : t + 1 ≠ 0),
        ite_eq_right (by omega : t + 1 ≠ t + 2)] at h1
      simp only [ite_eq_right (by omega : t + 2 ≠ 0)] at h2
      exact ⟨hLv, Or.inr ⟨(bitAt_eq_ite_iff v.bits (by omega) false).mpr h2,
        (bitAt_eq_ite_iff v.bits (by omega) true).mpr h1,
        (bitAt_eq_ite_iff v.bits (by omega) true).mpr ht0⟩,
        (bitAt_eq_ite_iff v.bits (by omega) bFlip).mpr h0⟩

/-- **The two `r = 3` cosets are disjoint** (they disagree on bit `t+2`). -/
theorem family3RootClassOf_three_disjoint (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) (bFlip : Bool) :
    Disjoint
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then bFlip else true)))
      (Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        ∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
            Finset (Fin (t + 3))),
          v.bits p = (if p.val = 0 then bFlip else if p.val = t + 2 then false else true))) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
  have h2a := hv1.2 ⟨t + 2, by omega⟩ (by simp)
  have h2b := hv2.2 ⟨t + 2, by omega⟩ (by simp)
  simp only [ite_eq_right (by omega : t + 2 ≠ 0)] at h2a
  simp only [ite_eq_right (by omega : t + 2 ≠ 0)] at h2b
  rw [h2a] at h2b
  exact absurd h2b (by decide)

section Family3RootThreeCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family3RootClassOf L 3 bFlip`'s `Σ_v`-contribution**: the sum
of two coset circuits (`AlgCircuit.add`), one per `r = 3` sub-coset. -/
theorem family3RootClassOf_three_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t) (bFlip : Bool)
    (hcA : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip else true)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hcB : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip
            else if (frameCoordEquiv t L.val j).val = t + 2 then false else true)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3RootClassOf t L 3 bFlip,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  -- Inlined (not `bitClassOf_nodalPolynomial_circuit_exists`, which times out at `whnf` when
  -- instantiated at a concrete `P`, as for the other families' circuits).
  obtain ⟨CA, hCAsize, hCAeval⟩ : ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ ∀ p ∈ ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
              v.bits p = (if p.val = 0 then bFlip else true)),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
    set P : Finset (Fin (t + 3)) := ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3)))
      with hP_def
    set val : Fin (t + 3) → Bool := fun p => if p.val = 0 then bFlip else true with hval_def
    set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
    set Fixed : Finset (Fin (t + 3)) := P.image (fun p => (frameCoordEquiv t L.val).symm p)
      with hFixed_def
    set T' : Finset (Fin carrierDim) := Fixedᶜ.image
        (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
    set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
    set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
    have hTcard : m = (t + 3) - P.card := by
      rw [hm_def, hFixed_def, card_compl_eq]
      congr 1
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hle : m ≤ carrierDim := by rw [hTcard]; omega
    have heqdim : m + (carrierDim - m) = carrierDim := by omega
    have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
    have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
        2 ^ (m + (carrierDim - m)) := by
      rw [heqdim]; exact hcardCarrier
    have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
    have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
      rw [hv0_def]
      exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
      (carrierDim - m)
      (deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ Fixed then val ((frameCoordEquiv t L.val) j) else false) L.val)
      hcardH hcardW (hHeq ▸ hcA)
    refine ⟨C, ?_, fun x => ?_⟩
    · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
      have hcm : carrierDim - m ≤ carrierDim := by omega
      have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
      omega
    · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
        hcarrier L P val (binarySpanFinset basis carrierDim)]
  obtain ⟨CB, hCBsize, hCBeval⟩ : ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ ∀ p ∈ ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))),
              v.bits p = (if p.val = 0 then bFlip else if p.val = t + 2 then false else true)),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
    set P : Finset (Fin (t + 3)) := ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
        ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) with hP_def
    set val : Fin (t + 3) → Bool := fun p => if p.val = 0 then bFlip
        else if p.val = t + 2 then false else true with hval_def
    set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
    set Fixed : Finset (Fin (t + 3)) := P.image (fun p => (frameCoordEquiv t L.val).symm p)
      with hFixed_def
    set T' : Finset (Fin carrierDim) := Fixedᶜ.image
        (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by omega⟩ : Fin carrierDim)) with hT'_def
    set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
    set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
    have hTcard : m = (t + 3) - P.card := by
      rw [hm_def, hFixed_def, card_compl_eq]
      congr 1
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hle : m ≤ carrierDim := by rw [hTcard]; omega
    have heqdim : m + (carrierDim - m) = carrierDim := by omega
    have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
    have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
        2 ^ (m + (carrierDim - m)) := by
      rw [heqdim]; exact hcardCarrier
    have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
    have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
      rw [hv0_def]
      exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
      (carrierDim - m)
      (deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ Fixed then val ((frameCoordEquiv t L.val) j) else false) L.val)
      hcardH hcardW (hHeq ▸ hcB)
    refine ⟨C, ?_, fun x => ?_⟩
    · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
      have hcm : carrierDim - m ≤ carrierDim := by omega
      have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
      omega
    · rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
        hcarrier L P val (binarySpanFinset basis carrierDim)]
  refine ⟨AlgCircuit.add CA CB, ?_, fun x => ?_⟩
  · have h1 : (t + 3) - ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).card ≤ t + 3 := by
      omega
    have h2 : (t + 3) - ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
        ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).card ≤ t + 3 := by omega
    show CA.size + CB.size + 1 ≤ _
    have hm1 : carrierDim - ((t + 3) -
        ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).card) ≤ carrierDim := by omega
    have hm2 : carrierDim - ((t + 3) -
        ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
          Finset (Fin (t + 3))).card) ≤ carrierDim := by omega
    have hsq1 : (carrierDim - ((t + 3) -
        ({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).card)) ^ 2 ≤ carrierDim ^ 2 :=
      Nat.pow_le_pow_left hm1 2
    have hsq2 : (carrierDim - ((t + 3) -
        ({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
          Finset (Fin (t + 3))).card)) ^ 2 ≤ carrierDim ^ 2 :=
      Nat.pow_le_pow_left hm2 2
    omega
  · show CA.eval (fun _ => x) + CB.eval (fun _ => x) = _
    rw [hCAeval, hCBeval, family3RootClassOf_three_eq_union t L ht bFlip,
      Finset.sum_union (family3RootClassOf_three_disjoint t L ht bFlip)]
    rw [Polynomial.eval_add]

set_option maxHeartbeats 1000000 in
/-- **`Family3Root`'s all `8` `(r, bFlip)` classes at the single root layer, aggregated into one
circuit.** Combines the lemmas
`family3RootClassOf_*_nodalPolynomial_circuit_exists` for `*` among `zero`, `one_true`,
`one_false`, `two_true`, `two_false`, `three` (`r = 1, bFlip = true` is empty) over `r : Fin 4` and
both bits, via `sum_circuit_exists_of_fintype`. `existsUnique_family3RootClassOf` (unconditional
in `v` given `v.layer = L`) is the partition fact making this the *whole* root layer's `Σ_v`
contribution once `factor` matches the class's real local constraint. -/
theorem family3RootLayer_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t)
    (hc0 : ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc1F : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t + 1))).image
                (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc2T : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then true
            else if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc2F : ∀ r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then false
            else if (frameCoordEquiv t L.val j).val = t + 1 then true
            else if (frameCoordEquiv t L.val j).val = 1 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc3A : ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip else true)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc3B : ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip
            else if (frameCoordEquiv t L.val j).val = t + 2 then false else true)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factor : Fin 4 → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 8 * (((Finset.univ : Finset (Fin 4 × Bool)).sup
            (fun i => (factor i.1 i.2).size) +
          (max (2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1)
            ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1))
          + 1) + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ r : Fin 4, ∑ bFlip : Bool,
          (factor r bFlip).eval (fun _ => x) *
            (∑ v ∈ family3RootClassOf t L r bFlip,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x := by
  classical
  set BT : ℕ := 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 with hBT_def
  set B : ℕ := max (2 * BT + 1) ((t - 1) * BT + (t - 1) + 1) with hB_def
  set Bsup : ℕ := (Finset.univ : Finset (Fin 4 × Bool)).sup (fun i => (factor i.1 i.2).size)
    with hBsup_def
  have hBTleB : BT ≤ B := by rw [hB_def]; exact le_trans (by omega) (le_max_left _ _)
  have hBFleB : (t - 1) * BT + (t - 1) + 1 ≤ B := by rw [hB_def]; exact le_max_right _ _
  have h2BT1leB : 2 * BT + 1 ≤ B := by rw [hB_def]; exact le_max_left _ _
  have h1leB : (1 : ℕ) ≤ B := le_trans (by omega) hBTleB
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype (ι := Fin 4 × Bool)
    (fun i x => (factor i.1 i.2).eval (fun _ => x) *
      (∑ v ∈ family3RootClassOf t L i.1 i.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval x)
    (Bsup + B + 1)
    (fun i => by
      obtain ⟨r, bFlip⟩ := i
      fin_cases r
      · have hfle : (factor 0 bFlip).size ≤ Bsup :=
          Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
            (Finset.mem_univ ((0 : Fin 4), bFlip))
        obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_zero_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L bFlip (hc0 bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor 0 bFlip) D, ?_, fun x => ?_⟩
        · simp only [AlgCircuit.size]; omega
        · simp only [AlgCircuit.eval]; congr 1; exact hDeval x
      · cases bFlip with
        | true =>
          have hfle : (factor 1 true).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((1 : Fin 4), true))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_one_true_nodalPolynomial_circuit_exists
            (s := s) (carrierDim := carrierDim) (S := S) (q := q) t L
          refine ⟨AlgCircuit.mul (factor 1 true) D, ?_, fun x => ?_⟩
          · simp only [AlgCircuit.size]; omega
          · simp only [AlgCircuit.eval]; congr 1; exact hDeval x
        | false =>
          have hfle : (factor 1 false).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((1 : Fin 4), false))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_one_false_nodalPolynomial_circuit_exists
            t hS hSdeg hs hq hqdeg hcarrier hli L hc1F
          rw [← hBT_def] at hDsize
          refine ⟨AlgCircuit.mul (factor 1 false) D, ?_, fun x => ?_⟩
          · simp only [AlgCircuit.size]; omega
          · simp only [AlgCircuit.eval]; congr 1; exact hDeval x
      · cases bFlip with
        | true =>
          have hfle : (factor 2 true).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((2 : Fin 4), true))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_two_true_nodalPolynomial_circuit_exists
            t hS hSdeg hs hq hqdeg hcarrier hli L ht hc2T
          rw [← hBT_def] at hDsize
          refine ⟨AlgCircuit.mul (factor 2 true) D, ?_, fun x => ?_⟩
          · simp only [AlgCircuit.size]; omega
          · simp only [AlgCircuit.eval]; congr 1; exact hDeval x
        | false =>
          have hfle : (factor 2 false).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((2 : Fin 4), false))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_two_false_nodalPolynomial_circuit_exists
            t hS hSdeg hs hq hqdeg hcarrier hli L ht hc2F
          rw [← hBT_def] at hDsize
          refine ⟨AlgCircuit.mul (factor 2 false) D, ?_, fun x => ?_⟩
          · simp only [AlgCircuit.size]; omega
          · simp only [AlgCircuit.eval]; congr 1; exact hDeval x
      · have hfle : (factor 3 bFlip).size ≤ Bsup :=
          Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
            (Finset.mem_univ ((3 : Fin 4), bFlip))
        obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_three_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L ht bFlip (hc3A bFlip) (hc3B bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor 3 bFlip) D, ?_, fun x => ?_⟩
        · simp only [AlgCircuit.size]; omega
        · simp only [AlgCircuit.eval]; congr 1; exact hDeval x)
  refine ⟨C, ?_, fun x => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card (Fin 4 × Bool) = 8 := by simp [Fintype.card_prod]
    rw [h1]
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `family3RootLayer_nodalPolynomial_circuit_exists`.** Same
`8`-class `(r, bFlip)` aggregation at the single root layer, via
`sum_circuit_exists_of_fintype_weighted` with each per-class content circuit lifted into the
ambient arity via `AlgCircuit.mapVar (fun _ : Fin 1 => emb0)`. -/
theorem family3RootLayer_nodalPolynomial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (ht : 1 ≤ t)
    (hc0 : ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc1F : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t + 1))).image
                (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc2T : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then true
            else if (frameCoordEquiv t L.val j).val = t + 1 then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc2F : ∀ r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then false
            else if (frameCoordEquiv t L.val j).val = t + 1 then true
            else if (frameCoordEquiv t L.val j).val = 1 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc3A : ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip else true)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hc3B : ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = 0 then bFlip
            else if (frameCoordEquiv t L.val j).val = t + 2 then false else true)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (emb0 : Fin N)
    (factor : Fin 4 → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤ 8 * (((Finset.univ : Finset (Fin 4 × Bool)).sup
            (fun i => (factor i.1 i.2).size) +
          (max (2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1)
            ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1))
          + 1) + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ∑ r : Fin 4, ∑ bFlip : Bool,
          (factor r bFlip).eval z *
            (∑ v ∈ family3RootClassOf t L r bFlip,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0) := by
  classical
  set BT : ℕ := 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 with hBT_def
  set B : ℕ := max (2 * BT + 1) ((t - 1) * BT + (t - 1) + 1) with hB_def
  set Bsup : ℕ := (Finset.univ : Finset (Fin 4 × Bool)).sup (fun i => (factor i.1 i.2).size)
    with hBsup_def
  have hBTleB : BT ≤ B := by rw [hB_def]; exact le_trans (by omega) (le_max_left _ _)
  have hBFleB : (t - 1) * BT + (t - 1) + 1 ≤ B := by rw [hB_def]; exact le_max_right _ _
  have h2BT1leB : 2 * BT + 1 ≤ B := by rw [hB_def]; exact le_max_left _ _
  have h1leB : (1 : ℕ) ≤ B := le_trans (by omega) hBTleB
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype_weighted (ι := Fin 4 × Bool)
    (N := N)
    (fun i z => (factor i.1 i.2).eval z *
      (∑ v ∈ family3RootClassOf t L i.1 i.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval (z emb0))
    (Bsup + B + 1)
    (fun i => by
      obtain ⟨r, bFlip⟩ := i
      fin_cases r
      · have hfle : (factor 0 bFlip).size ≤ Bsup :=
          Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
            (Finset.mem_univ ((0 : Fin 4), bFlip))
        obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_zero_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L bFlip (hc0 bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor 0 bFlip) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
          ?_, fun z => ?_⟩
        · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]; omega
        · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1; exact hDeval (z emb0)
      · cases bFlip with
        | true =>
          have hfle : (factor 1 true).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((1 : Fin 4), true))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_one_true_nodalPolynomial_circuit_exists
            (s := s) (carrierDim := carrierDim) (S := S) (q := q) t L
          refine ⟨AlgCircuit.mul (factor 1 true) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
            ?_, fun z => ?_⟩
          · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]; omega
          · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1
            exact hDeval (z emb0)
        | false =>
          have hfle : (factor 1 false).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((1 : Fin 4), false))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_one_false_nodalPolynomial_circuit_exists
            t hS hSdeg hs hq hqdeg hcarrier hli L hc1F
          rw [← hBT_def] at hDsize
          refine ⟨AlgCircuit.mul (factor 1 false) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
            ?_, fun z => ?_⟩
          · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]; omega
          · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1
            exact hDeval (z emb0)
      · cases bFlip with
        | true =>
          have hfle : (factor 2 true).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((2 : Fin 4), true))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_two_true_nodalPolynomial_circuit_exists
            t hS hSdeg hs hq hqdeg hcarrier hli L ht hc2T
          rw [← hBT_def] at hDsize
          refine ⟨AlgCircuit.mul (factor 2 true) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
            ?_, fun z => ?_⟩
          · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]; omega
          · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1
            exact hDeval (z emb0)
        | false =>
          have hfle : (factor 2 false).size ≤ Bsup :=
            Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
              (Finset.mem_univ ((2 : Fin 4), false))
          obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_two_false_nodalPolynomial_circuit_exists
            t hS hSdeg hs hq hqdeg hcarrier hli L ht hc2F
          rw [← hBT_def] at hDsize
          refine ⟨AlgCircuit.mul (factor 2 false) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
            ?_, fun z => ?_⟩
          · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]; omega
          · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1
            exact hDeval (z emb0)
      · have hfle : (factor 3 bFlip).size ≤ Bsup :=
          Finset.le_sup (f := fun i : Fin 4 × Bool => (factor i.1 i.2).size)
            (Finset.mem_univ ((3 : Fin 4), bFlip))
        obtain ⟨D, hDsize, hDeval⟩ := family3RootClassOf_three_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L ht bFlip (hc3A bFlip) (hc3B bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor 3 bFlip) (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D),
          ?_, fun z => ?_⟩
        · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]; omega
        · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1
          exact hDeval (z emb0))
  refine ⟨C, ?_, fun z => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card (Fin 4 × Bool) = 8 := by simp [Fintype.card_prod]
    rw [h1]
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

end Family3RootThreeCircuit

end Family3RootLayer

section Family3OtherLayer

open FixedAffineEmbedding PCP.BenSassonSudan

variable (t : ℕ)

/-- The `i = 0`, `i' ≠ 0` layers (`t+2` of them). -/
def isFamily3OtherLayer (t : ℕ) (L : Fin ((t + 3) ^ 2)) : Prop :=
  L.val / (t + 3) = 0 ∧ L.val % (t + 3) ≠ 0

instance instDecidablePredIsFamily3OtherLayer : DecidablePred (isFamily3OtherLayer t) := by
  unfold isFamily3OtherLayer; infer_instance

/-- **The `vTypeFields` constancy lemma for `i = 0`, `i' ≠ 0`.** Fixing the bit at `i'` itself
(needed only when `transport`'s `block` branch fires, and always for the selectors) and whether the
complementary low bits `bitField w 0 i'` vanish (`blankBranch`'s test) makes `vTypeFields t 0 i'`
constant; `arrival` is `inert` regardless. -/
theorem vTypeFields_eq_of_family3Other (i' : ℕ) (w w' : Fin (t + 3) → Bool)
    (hi' : i' ≠ 0) (hi'lt : i' < t + 3) (hbitw : w ⟨i', hi'lt⟩ = w' ⟨i', hi'lt⟩)
    (hZ : (bitField w 0 i' = 0) ↔ (bitField w' 0 i' = 0)) :
    vTypeFields t 0 i' w = vTypeFields t 0 i' w' := by
  have harr : arrivalOf t 0 i' w = arrivalOf t 0 i' w' := by
    unfold arrivalOf; simp [hi']
  have htra : transportOf t 0 i' w = transportOf t 0 i' w' :=
    transportOf_eq_of_bit_eq t 0 i' w w' hi'lt hbitw
  have htra2 : (if (0:ℕ) ≤ t then transportOf t 0 i' w else TransportKind.inert) =
      (if (0:ℕ) ≤ t then transportOf t 0 i' w' else TransportKind.inert) := by
    rw [ite_eq_left (by omega : (0:ℕ) ≤ t), ite_eq_left (by omega : (0:ℕ) ≤ t)]; exact htra
  have hbb : (if (0:ℕ) = 0 then some (decide (bitField w 0 i' = 0)) else none) =
      (if (0:ℕ) = 0 then some (decide (bitField w' 0 i' = 0)) else none) := by
    rw [ite_eq_left rfl, ite_eq_left rfl]
    congr 1
    exact decide_eq_decide.mpr hZ
  have hbc : (if (0:ℕ) = 1 ∧ i' = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w 0 (t + 3) then
        some (⟨bitField w t 3, bitField_lt _ _ _⟩ : Fin 8) else none) =
      (if (0:ℕ) = 1 ∧ i' = 0 ∧ 2 ^ (t + 1) + 2 ≤ bitField w' 0 (t + 3) then
        some (⟨bitField w' t 3, bitField_lt _ _ _⟩ : Fin 8) else none) := by simp
  unfold vTypeFields
  rw [harr, htra2, hbb, hbc]

/-- **The class**, at layer `L`: fixes the bit at `L`'s own flip index `i'` (`bFlip`) and whether
the complementary low bits vanish (`bZ`). -/
def family3OtherClassOf (L : Fin ((t + 3) ^ 2)) (bFlip bZ : Bool) :
    Finset (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :=
  Finset.univ.filter (fun v => v.layer = L ∧
    bitAt v.bits (L.val % (t + 3)) = (if bFlip then 1 else 0) ∧
    decide (bitField v.bits 0 (L.val % (t + 3)) = 0) = bZ)

theorem mem_family3OtherClassOf_iff (L : Fin ((t + 3) ^ 2)) (bFlip bZ : Bool)
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
    v ∈ family3OtherClassOf t L bFlip bZ ↔ v.layer = L ∧
      bitAt v.bits (L.val % (t + 3)) = (if bFlip then 1 else 0) ∧
      decide (bitField v.bits 0 (L.val % (t + 3)) = 0) = bZ := by
  simp [family3OtherClassOf]

/-- **The partition proof.** -/
theorem existsUnique_family3OtherClassOf (L : Fin ((t + 3) ^ 2))
    (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (hv : v.layer = L) :
    ∃! p : Bool × Bool, v ∈ family3OtherClassOf t L p.1 p.2 := by
  refine ⟨(decide (bitAt v.bits (L.val % (t + 3)) = 1),
      decide (bitField v.bits 0 (L.val % (t + 3)) = 0)), ?_, ?_⟩
  · show v ∈ family3OtherClassOf t L (decide (bitAt v.bits (L.val % (t + 3)) = 1))
      (decide (bitField v.bits 0 (L.val % (t + 3)) = 0))
    rw [mem_family3OtherClassOf_iff]
    exact ⟨hv, eq_ite_decide_eq_one_of_le_one (bitAt_le_one v.bits _), rfl⟩
  · rintro ⟨bFlip, bZ⟩ hmem
    rw [mem_family3OtherClassOf_iff] at hmem
    obtain ⟨-, h1, h2⟩ := hmem
    exact Prod.ext (decide_eq_one_of_ite h1) h2.symm

/-- **`family3OtherClassOf`'s `4` classes partition an entire layer's sum**, for any `M`-valued `g`
and *any* layer `L` (no `isFamily3OtherLayer` hypothesis needed — `existsUnique_family3OtherClassOf`
holds unconditionally). The `family3Other` instance of `sum_layer_eq_sum_classOf`. -/
theorem sum_layer_eq_sum_family3OtherClassOf {M : Type*} [AddCommMonoid M] (L : Fin ((t + 3) ^ 2))
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v ∈ Finset.univ.filter (fun v => v.layer = L), g v =
      ∑ p : Bool × Bool, ∑ v ∈ family3OtherClassOf t L p.1 p.2, g v :=
  sum_layer_eq_sum_classOf t L (fun p : Bool × Bool => family3OtherClassOf t L p.1 p.2)
    (fun p v hv => ((mem_family3OtherClassOf_iff t L p.1 p.2 v).mp hv).1)
    (fun v hv => existsUnique_family3OtherClassOf t L v hv) g

/-- **`vTypeOf` is constant on the class.** -/
theorem vTypeOf_const_on_family3OtherClassOf (L : Fin ((t + 3) ^ 2)) (hL : isFamily3OtherLayer t L)
    (bFlip bZ : Bool) (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family3OtherClassOf t L bFlip bZ) (hv' : v' ∈ family3OtherClassOf t L bFlip bZ) :
    vTypeOf t v = vTypeOf t v' := by
  rw [mem_family3OtherClassOf_iff] at hv hv'
  obtain ⟨hLv, h1, h2⟩ := hv
  obtain ⟨hLv', h1', h2'⟩ := hv'
  rw [vTypeOf_eq_vTypeFields, vTypeOf_eq_vTypeFields, hLv, hLv', hL.1]
  have hi'lt : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
  apply vTypeFields_eq_of_family3Other t (L.val % (t + 3)) v.bits v'.bits hL.2 hi'lt
    (bits_eq_of_bitAt_eq v.bits v'.bits (L.val % (t + 3)) hi'lt (h1.trans h1'.symm))
  have hd : decide (bitField v.bits 0 (L.val % (t + 3)) = 0) =
      decide (bitField v'.bits 0 (L.val % (t + 3)) = 0) := by rw [h2, h2']
  exact decide_eq_decide.mp hd

/-- **`extraInputVertexOf` is constant (`False`) on the class**: `L.val ≠ 0` follows directly from
`i' ≠ 0` (`L.val % (t+3) ≠ 0` already forces `L.val ≠ 0`). -/
theorem not_extraInputVertexOf_on_family3OtherClassOf (L : Fin ((t + 3) ^ 2))
    (hL : isFamily3OtherLayer t L) (bFlip bZ : Bool) (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family3OtherClassOf t L bFlip bZ) : ¬ extraInputVertexOf t v := by
  rw [mem_family3OtherClassOf_iff] at hv
  apply not_extraInputVertexOf_of_layer_ne_zero
  rw [hv.1]
  intro h
  exact hL.2 (by rw [h]; exact Nat.zero_mod _)

/-- **`neighborIndexOf` is constant on the class.** -/
theorem neighborIndexOf_const_on_family3OtherClassOf (S : Polynomial (ZMod 2))
    (L : Fin ((t + 3) ^ 2)) (bFlip bZ branch : Bool)
    (v v' : DeBruijnVertex (t + 3) ((t + 3) ^ 2))
    (hv : v ∈ family3OtherClassOf t L bFlip bZ) (hv' : v' ∈ family3OtherClassOf t L bFlip bZ) :
    neighborIndexOf t S v branch = neighborIndexOf t S v' branch := by
  rw [mem_family3OtherClassOf_iff] at hv hv'
  obtain ⟨hLv, h1, -⟩ := hv
  obtain ⟨hLv', h1', -⟩ := hv'
  apply neighborIndexOf_eq_of_bit_eq t S v v' branch (hLv.trans hLv'.symm)
  have hlt : v'.layer.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
  have hbAt : bitAt v.bits (v'.layer.val % (t + 3)) = bitAt v'.bits (v'.layer.val % (t + 3)) := by
    rw [hLv']
    exact h1.trans h1'.symm
  exact bits_eq_of_bitAt_eq v.bits v'.bits (v'.layer.val % (t + 3)) hlt hbAt

/-- **The class-count bound.** The `family3Other` layers number at most `t+2`. -/
theorem card_isFamily3OtherLayer_le (t : ℕ) :
    (Finset.univ.filter (isFamily3OtherLayer t)).card ≤ t + 2 := by
  have hle : (Finset.univ.filter (isFamily3OtherLayer t)).card ≤ (Finset.Icc 1 (t + 2)).card :=
    Finset.card_le_card_of_injOn (fun L : Fin ((t + 3) ^ 2) => L.val % (t + 3))
      (fun L hL => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isFamily3OtherLayer] at hL
        simp only [Finset.mem_coe, Finset.mem_Icc]
        have : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
        omega)
      (fun L1 hL1 L2 hL2 heq => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          isFamily3OtherLayer] at hL1 hL2
        have heq' : L1.val % (t + 3) = L2.val % (t + 3) := heq
        have e1 := Nat.div_add_mod L1.val (t + 3)
        have e2 := Nat.div_add_mod L2.val (t + 3)
        rw [hL1.1] at e1
        rw [hL2.1] at e2
        rw [heq'] at e1
        apply Fin.ext
        omega)
  refine hle.trans (by rw [Nat.card_Icc]; omega)

/-- **`family3OtherClassOf`, as a single fixed-bit-set condition**: the single position `i' :=
L.val % (t+3)` fixed to `bFlip`, plus the `Z`-condition on `bitField _ 0 i'`. -/
theorem family3OtherClassOf_eq_bitFix (L : Fin ((t + 3) ^ 2)) (bFlip bZ : Bool) :
    family3OtherClassOf t L bFlip bZ =
      Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) => v.layer = L ∧
        (∀ p ∈ ({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} : Finset (Fin (t + 3))),
          v.bits p = bFlip) ∧
        decide (bitField v.bits 0 (L.val % (t + 3)) = 0) = bZ) := by
  ext v
  rw [mem_family3OtherClassOf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hLv, h1, hZ⟩
    refine ⟨hLv, ?_, hZ⟩
    rintro p rfl
    exact (bitAt_eq_ite_iff v.bits (Nat.mod_lt _ (by omega)) bFlip).mp h1
  · rintro ⟨hLv, hall, hZ⟩
    exact ⟨hLv, (bitAt_eq_ite_iff v.bits (Nat.mod_lt _ (by omega)) bFlip).mpr
      (hall ⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩ rfl), hZ⟩

section Family3OtherCircuit

variable {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

/-- The single position `family3OtherClassOf` fixes is disjoint from its own complementary range
`[0, i')`. -/
private theorem family3Other_hPdisj (L : Fin ((t + 3) ^ 2)) :
    ∀ j (_hj : j < L.val % (t + 3)), (⟨0 + j, by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ : Fin (t + 3)) ∉
      ({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} : Finset (Fin (t + 3))) := by
  intro j hj
  simp only [Finset.mem_singleton, Fin.mk.injEq]
  omega

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family3OtherClassOf L bFlip true`'s `Σ_v`-contribution**
(the "coset" side: `Z = 0`, i.e. bits `0, …, i'-1` all vanish). -/
theorem family3OtherClassOf_true_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (bFlip : Bool)
    (hc : deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (L.val % (t + 3)))).image
                (fun i => (⟨0 + i.val, by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3OtherClassOf t L bFlip true,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P : Finset (Fin (t + 3)) := ({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
      Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun _ => bFlip with hval_def
  have hPdisj := family3Other_hPdisj t L
  set val' : Fin (t + 3) → Bool := fun p => if p.val = L.val % (t + 3) then bFlip else false
    with hval'_def
  set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (L.val % (t + 3)))).image
    (fun i => (⟨0 + i.val, by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ : Fin (t + 3))) with hP'_def
  set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
  set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
    with hFixed_def
  set T' : Finset (Fin carrierDim) := Fixedᶜ.image
      (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ : Fin carrierDim)) with hT'_def
  set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
  set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
  have hTcard : m = (t + 3) - P'.card := by
    rw [hm_def, hFixed_def, card_compl_eq]
    congr 1
    rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hle : m ≤ carrierDim := by rw [hTcard]; omega
  have heqdim : m + (carrierDim - m) = carrierDim := by omega
  have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
  have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
      2 ^ (m + (carrierDim - m)) := by
    rw [heqdim]; exact hcardCarrier
  have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
    rw [hv0_def]
    exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
  have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
    rw [hv0_def]
    exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
  have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
      binarySpanFinset basis carrierDim := by
    rw [heqdim]; exact hHeqCarrier
  obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
    (carrierDim - m)
    (deBruijnFieldEmbedding (s := s) S q
      (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
    hcardH hcardW (hHeq ▸ hc)
  refine ⟨C, ?_, fun x => ?_⟩
  · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
    have hcm : carrierDim - m ≤ carrierDim := by omega
    have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
    omega
  · have hvaleq : val' = (fun p : Fin (t + 3) => if p ∈ P then val p else false) := by
      funext p
      rw [hval'_def, hval_def, hP_def]
      by_cases hp : p.val = L.val % (t + 3)
      · have : p = (⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩ : Fin (t + 3)) := Fin.ext hp
        simp [this]
      · simp [hp, Fin.ext_iff]
    rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
      hcarrier L P' val' (binarySpanFinset basis carrierDim)]
    congr 2
    rw [hvaleq, ← allZeroRange_class_eq_bitFix t 0 (L.val % (t + 3)) (by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega) P hPdisj val L,
      family3OtherClassOf_eq_bitFix t L bFlip true]
    ext v
    simp only [decide_eq_true_eq, bitField_eq_zero_iff_forall]
    tauto

set_option maxHeartbeats 4000000 in
/-- **A polynomial-size circuit for `family3OtherClassOf L bFlip false`'s `Σ_v`-contribution**
(the "not a coset" side: `Z ≠ 0`, needing the leftmost-1-bit split). -/
theorem family3OtherClassOf_false_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (L : Fin ((t + 3) ^ 2)) (bFlip : Bool)
    (hc : ∀ r (_hr : r < L.val % (t + 3)), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨0 + i.val, by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip
            else if (frameCoordEquiv t L.val j).val = 0 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ (L.val % (t + 3)) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) +
          (L.val % (t + 3)) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ family3OtherClassOf t L bFlip false,
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  set P : Finset (Fin (t + 3)) := ({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
      Finset (Fin (t + 3))) with hP_def
  set val : Fin (t + 3) → Bool := fun _ => bFlip with hval_def
  have hPdisj := family3Other_hPdisj t L
  have hCi : ∀ r : Fin (L.val % (t + 3)), ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (0 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (0 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
    intro r
    set val' : Fin (t + 3) → Bool := fun p => if p.val = L.val % (t + 3) then bFlip
        else if p.val = 0 + r.val then true else false with hval'_def
    set P' : Finset (Fin (t + 3)) := P ∪ (Finset.univ : Finset (Fin (r.val + 1))).image
      (fun i => (⟨0 + i.val, by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ : Fin (t + 3))) with hP'_def
    set basis : ℕ → AdjoinRoot q := fun k => (AdjoinRoot.root q) ^ k with hbasis_def
    set Fixed : Finset (Fin (t + 3)) := P'.image (fun p => (frameCoordEquiv t L.val).symm p)
      with hFixed_def
    set T' : Finset (Fin carrierDim) := Fixedᶜ.image
        (fun j : Fin (t + 3) => (⟨j.val + 1 + s, by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ : Fin carrierDim)) with hT'_def
    set v0 : ℕ → AdjoinRoot q := reorderEnum basis carrierDim T' with hv0_def
    set m : ℕ := (Fixedᶜ : Finset (Fin (t + 3))).card with hm_def
    have hTcard : m = (t + 3) - P'.card := by
      rw [hm_def, hFixed_def, card_compl_eq]
      congr 1
      rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    have hle : m ≤ carrierDim := by rw [hTcard]; omega
    have heqdim : m + (carrierDim - m) = carrierDim := by omega
    have hcardCarrier : (binarySpanFinset v0 carrierDim).card = 2 ^ carrierDim := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli carrierDim le_rfl
    have hcardH : (binarySpanFinset v0 (m + (carrierDim - m))).card =
        2 ^ (m + (carrierDim - m)) := by
      rw [heqdim]; exact hcardCarrier
    have hcardW : (binarySpanFinset v0 m).card = 2 ^ m := by
      rw [hv0_def]
      exact reorderEnum_binarySpanFinset_card basis carrierDim T' hli m hle
    have hHeqCarrier : binarySpanFinset v0 carrierDim = binarySpanFinset basis carrierDim := by
      rw [hv0_def]
      exact binarySpanFinset_eq_of_range_eq _ _ carrierDim (range_reorderEnum_all basis carrierDim T')
    have hHeq : binarySpanFinset v0 (m + (carrierDim - m)) =
        binarySpanFinset basis carrierDim := by
      rw [heqdim]; exact hHeqCarrier
    obtain ⟨C, hCsize, hCeval⟩ := coset_nodalPolynomial_sum_circuit_exists v0 m
      (carrierDim - m)
      (deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ Fixed then val' ((frameCoordEquiv t L.val) j) else false) L.val)
      hcardH hcardW (hHeq ▸ hc r.val r.isLt)
    refine ⟨C, ?_, fun x => ?_⟩
    · have hm3 : m ≤ t + 3 := by rw [hTcard]; omega
      have hcm : carrierDim - m ≤ carrierDim := by omega
      have hsq : (carrierDim - m) ^ 2 ≤ carrierDim ^ 2 := Nat.pow_le_pow_left hcm 2
      omega
    · have hvaleq : val' =
          (fun p : Fin (t + 3) => if p ∈ P then val p else decide (p.val = 0 + r.val)) := by
        funext p
        rw [hval'_def, hval_def, hP_def]
        by_cases hp : p.val = L.val % (t + 3)
        · have hpeq : p = (⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩ : Fin (t + 3)) :=
            Fin.ext hp
          have hne : p.val ≠ 0 + r.val := by omega
          simp [hpeq]
        · have hnotin : p ∉ ({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
              Finset (Fin (t + 3))) := by
            simp only [Finset.mem_singleton, Fin.ext_iff]
            exact hp
          dsimp only
          rw [ite_eq_right hp, ite_eq_right hnotin]
          by_cases hr : p.val = 0 + r.val
          · rw [ite_eq_left hr]
            simp [hr]
          · rw [ite_eq_right hr]
            symm
            rw [decide_eq_false_iff_not]
            omega
      rw [hCeval, hHeq, ← bitClassOf_nodalPolynomial_sum_eq_coset_sum t hS hSdeg hs hq hqdeg
        hcarrier L P' val' (binarySpanFinset basis carrierDim)]
      congr 2
      rw [hvaleq,
        ← leftmostBit_class_eq_bitFix t 0 (L.val % (t + 3)) (by have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega) r.val r.isLt P hPdisj
          val L]
  choose Ci hCisize hCieval using hCi
  refine ⟨sumAlgCircuit Ci, ?_, fun x => ?_⟩
  · exact size_sumAlgCircuit_le Ci hCisize
  · rw [eval_sumAlgCircuit]
    have e1 : ∑ r : Fin (L.val % (t + 3)), (Ci r).eval (fun _ => x) =
        ∑ r : Fin (L.val % (t + 3)),
          (∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
              v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
              bitAt v.bits (0 + r.val) = 1 ∧ ∀ j < r.val, bitAt v.bits (0 + j) = 0),
            nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
              (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                S q v)).eval x :=
      Finset.sum_congr rfl (fun r _ => hCieval r x)
    rw [e1, ← Polynomial.eval_finsetSum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k =>
        ∑ v ∈ Finset.univ.filter (fun v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) =>
            v.layer = L ∧ (∀ p ∈ P, v.bits p = val p) ∧
            bitAt v.bits (0 + k) = 1 ∧ ∀ j < k, bitAt v.bits (0 + j) = 0),
          nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v))]
    rw [← sum_bitField_ne_zero_eq_sum_leftmost t L P val 0 (L.val % (t + 3))
      (fun v => nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
        (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
          S q v))]
    rw [family3OtherClassOf_eq_bitFix t L bFlip false]
    congr 1

set_option maxHeartbeats 1000000 in
/-- **`Family3Other`'s all layers, aggregated into one circuit.** Combines
`family3OtherClassOf_{true,false}_nodalPolynomial_circuit_exists` over all `≤ t + 2`
`Family3Other` layers and both `(bFlip, bZ)` bits, via `sum_circuit_exists_of_fintype`. The
per-layer "false" bound depends on `L.val % (t + 3) ≤ t + 2`, uniformly bounded by the same
`(t + 2)`-scaled constant for every layer. -/
theorem family3OtherLayers_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcT : ∀ (L : Fin ((t + 3) ^ 2)), isFamily3OtherLayer t L → ∀ bFlip : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
                  Finset (Fin (t + 3))) ∪
                (Finset.univ : Finset (Fin (L.val % (t + 3)))).image
                  (fun i => (⟨0 + i.val, by
                    have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ :
                    Fin (t + 3)))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip else false)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hcF : ∀ (L : Fin ((t + 3) ^ 2)), isFamily3OtherLayer t L → ∀ bFlip : Bool,
        ∀ r (_hr : r < L.val % (t + 3)), deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
                  Finset (Fin (t + 3))) ∪
                (Finset.univ : Finset (Fin (r + 1))).image
                  (fun i => (⟨0 + i.val, by
                    have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ :
                    Fin (t + 3)))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip
              else if (frameCoordEquiv t L.val j).val = 0 + r then true else false)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factor : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} → Bool → Bool →
      AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤ ((t + 2) * 4) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
              isFamily3OtherLayer t L} × Bool × Bool)).sup
            (fun i => (factor i.1 i.2.1 i.2.2).size) +
          ((t + 2) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t + 2) + 1) + 1)
          + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ L : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L}, ∑ bFlip : Bool, ∑ bZ : Bool,
          (factor L bFlip bZ).eval (fun _ => x) *
            (∑ v ∈ family3OtherClassOf t L.1 bFlip bZ,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x := by
  classical
  set BT : ℕ := 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 with hBT_def
  set B : ℕ := (t + 2) * BT + (t + 2) + 1 with hB_def
  set Bsup : ℕ := (Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} ×
      Bool × Bool)).sup (fun i => (factor i.1 i.2.1 i.2.2).size) with hBsup_def
  have hcard : Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} ≤ t + 2 := by
    rw [Fintype.card_subtype]; exact card_isFamily3OtherLayer_le t
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype
    (ι := {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} × Bool × Bool)
    (fun i x => (factor i.1 i.2.1 i.2.2).eval (fun _ => x) *
      (∑ v ∈ family3OtherClassOf t i.1.1 i.2.1 i.2.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval x)
    (Bsup + B + 1)
    (fun i => by
      obtain ⟨L, hL⟩ := i.1
      obtain ⟨bFlip, bZ⟩ := i.2
      have hfle : (factor ⟨L, hL⟩ bFlip bZ).size ≤ Bsup :=
        Finset.le_sup (f := fun i : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} ×
            Bool × Bool => (factor i.1 i.2.1 i.2.2).size)
          (Finset.mem_univ (⟨L, hL⟩, bFlip, bZ))
      have hmodlt : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
      have hmodle : L.val % (t + 3) ≤ t + 2 := by omega
      cases bZ with
      | true =>
        obtain ⟨D, hDsize, hDeval⟩ := family3OtherClassOf_true_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L bFlip (hcT L hL bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor ⟨L, hL⟩ bFlip true) D, ?_, fun x => ?_⟩
        · simp only [AlgCircuit.size]
          have hBTleB : BT ≤ B := by
            rw [hB_def]
            nlinarith [Nat.zero_le ((t + 2) * BT)]
          omega
        · simp only [AlgCircuit.eval]; congr 1; exact hDeval x
      | false =>
        obtain ⟨D, hDsize, hDeval⟩ := family3OtherClassOf_false_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L bFlip (hcF L hL bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor ⟨L, hL⟩ bFlip false) D, ?_, fun x => ?_⟩
        · simp only [AlgCircuit.size]
          have hle : (L.val % (t + 3)) * BT + (L.val % (t + 3)) + 1 ≤ B := by
            rw [hB_def]
            have h1 : (L.val % (t + 3)) * BT ≤ (t + 2) * BT := Nat.mul_le_mul_right BT hmodle
            omega
          omega
        · simp only [AlgCircuit.eval]; congr 1; exact hDeval x)
  refine ⟨C, ?_, fun x => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card ({L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} × Bool × Bool) =
        Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} * 4 := by
      simp [Fintype.card_prod]
    rw [h1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 hcard)) 1
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `family3OtherLayers_nodalPolynomial_circuit_exists`.** Same
`Family3Other` aggregation over all `≤ t + 2` layers and both `(bFlip, bZ)` bits, via
`sum_circuit_exists_of_fintype_weighted` with each per-class content circuit lifted into the
ambient arity via `AlgCircuit.mapVar (fun _ : Fin 1 => emb0)`. -/
theorem family3OtherLayers_nodalPolynomial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcT : ∀ (L : Fin ((t + 3) ^ 2)), isFamily3OtherLayer t L → ∀ bFlip : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
                  Finset (Fin (t + 3))) ∪
                (Finset.univ : Finset (Fin (L.val % (t + 3)))).image
                  (fun i => (⟨0 + i.val, by
                    have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ :
                    Fin (t + 3)))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip else false)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hcF : ∀ (L : Fin ((t + 3) ^ 2)), isFamily3OtherLayer t L → ∀ bFlip : Bool,
        ∀ r (_hr : r < L.val % (t + 3)), deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
                  Finset (Fin (t + 3))) ∪
                (Finset.univ : Finset (Fin (r + 1))).image
                  (fun i => (⟨0 + i.val, by
                    have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ :
                    Fin (t + 3)))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip
              else if (frameCoordEquiv t L.val j).val = 0 + r then true else false)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (emb0 : Fin N)
    (factor : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} → Bool → Bool →
      AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤ ((t + 2) * 4) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
              isFamily3OtherLayer t L} × Bool × Bool)).sup
            (fun i => (factor i.1 i.2.1 i.2.2).size) +
          ((t + 2) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t + 2) + 1) + 1)
          + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ∑ L : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L}, ∑ bFlip : Bool, ∑ bZ : Bool,
          (factor L bFlip bZ).eval z *
            (∑ v ∈ family3OtherClassOf t L.1 bFlip bZ,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0) := by
  classical
  set BT : ℕ := 7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2 with hBT_def
  set B : ℕ := (t + 2) * BT + (t + 2) + 1 with hB_def
  set Bsup : ℕ := (Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} ×
      Bool × Bool)).sup (fun i => (factor i.1 i.2.1 i.2.2).size) with hBsup_def
  have hcard : Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} ≤ t + 2 := by
    rw [Fintype.card_subtype]; exact card_isFamily3OtherLayer_le t
  obtain ⟨C, hCsize, hCeval⟩ := sum_circuit_exists_of_fintype_weighted
    (ι := {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} × Bool × Bool)
    (N := N)
    (fun i z => (factor i.1 i.2.1 i.2.2).eval z *
      (∑ v ∈ family3OtherClassOf t i.1.1 i.2.1 i.2.2,
        nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
          (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
            S q v)).eval (z emb0))
    (Bsup + B + 1)
    (fun i => by
      obtain ⟨L, hL⟩ := i.1
      obtain ⟨bFlip, bZ⟩ := i.2
      have hfle : (factor ⟨L, hL⟩ bFlip bZ).size ≤ Bsup :=
        Finset.le_sup (f := fun i : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} ×
            Bool × Bool => (factor i.1 i.2.1 i.2.2).size)
          (Finset.mem_univ (⟨L, hL⟩, bFlip, bZ))
      have hmodlt : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
      have hmodle : L.val % (t + 3) ≤ t + 2 := by omega
      cases bZ with
      | true =>
        obtain ⟨D, hDsize, hDeval⟩ := family3OtherClassOf_true_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L bFlip (hcT L hL bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor ⟨L, hL⟩ bFlip true)
          (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D), ?_, fun z => ?_⟩
        · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]
          have hBTleB : BT ≤ B := by
            rw [hB_def]
            nlinarith [Nat.zero_le ((t + 2) * BT)]
          omega
        · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1
          exact hDeval (z emb0)
      | false =>
        obtain ⟨D, hDsize, hDeval⟩ := family3OtherClassOf_false_nodalPolynomial_circuit_exists
          t hS hSdeg hs hq hqdeg hcarrier hli L bFlip (hcF L hL bFlip)
        rw [← hBT_def] at hDsize
        refine ⟨AlgCircuit.mul (factor ⟨L, hL⟩ bFlip false)
          (AlgCircuit.mapVar (fun _ : Fin 1 => emb0) D), ?_, fun z => ?_⟩
        · simp only [AlgCircuit.size, AlgCircuit.size_mapVar]
          have hle : (L.val % (t + 3)) * BT + (L.val % (t + 3)) + 1 ≤ B := by
            rw [hB_def]
            have h1 : (L.val % (t + 3)) * BT ≤ (t + 2) * BT := Nat.mul_le_mul_right BT hmodle
            omega
          omega
        · simp only [AlgCircuit.eval]; rw [AlgCircuit.eval_mapVar]; congr 1
          exact hDeval (z emb0))
  refine ⟨C, ?_, fun z => ?_⟩
  · refine hCsize.trans ?_
    have h1 : Fintype.card ({L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} × Bool × Bool) =
        Fintype.card {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} * 4 := by
      simp [Fintype.card_prod]
    rw [h1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 hcard)) 1
  · rw [hCeval]
    simp only [Fintype.sum_prod_type]

end Family3OtherCircuit

end Family3OtherLayer

end LeftmostBitSplitCircuit

end LeftmostBitSplit

/-! ## Part N: the layer-level partition

Every layer `L` of `𝒢_t` falls into *exactly one* of the six families developed above: generic
(Part F), Part H's node-special range, `Family1`, `Family2`, the `Family3` root layer, or a
`Family3Other` layer. Combined with each family's own `existsUnique_...` partition of its layers'
fibers, this gives a partition of the *whole* vertex set `V` into the classes built above — the
combinatorial content `sum_over_coset_classes_circuit_exists'` needs an index type enumerating. -/

section LayerFamilyPartition

variable (t : ℕ)

/-- **Every layer belongs to at least one of the six families.** -/
theorem layerFamily_covers
    (L : Fin ((t + 3) ^ 2)) :
    isGenericLayer t L ∨ isNodeSpecialLayer t L ∨ isFamily1Layer t L ∨ isFamily2Layer t L ∨
      isFamily3RootLayer t L ∨ isFamily3OtherLayer t L := by
  unfold isGenericLayer isNodeSpecialLayer isFamily1Layer isFamily2Layer isFamily3RootLayer
    isFamily3OtherLayer
  have h3 : 0 < t + 3 := by omega
  have hlt : L.val < (t + 3) * (t + 3) := by
    have := L.isLt; simpa [pow_two] using this
  have hi : L.val / (t + 3) < t + 3 := (Nat.div_lt_iff_lt_mul h3).mpr hlt
  by_cases h0 : L.val = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
  · by_cases hi0 : L.val / (t + 3) = 0
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi0, ?_⟩))))
      intro hi'0
      exact h0 (by
        have := Nat.div_add_mod L.val (t + 3)
        rw [hi0, hi'0] at this
        omega)
    · by_cases hi'0 : L.val % (t + 3) = 0
      · by_cases hi1 : L.val / (t + 3) = 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi'0, hi1⟩)))
        · by_cases hile : L.val / (t + 3) ≤ t
          · exact Or.inr (Or.inl ⟨hi'0, (Nat.two_le_iff _).mpr ⟨hi0, hi1⟩, hile⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hi'0, by omega, hi1⟩))
      · exact Or.inl ⟨hi0, hi'0⟩

/-- **The six families are pairwise mutually exclusive.** Combined with `layerFamily_covers`
(every layer is in *at least* one), this makes them a partition of `Fin ((t+3)^2)`. Arithmetic on
`i := L.val / (t+3)`, `i' := L.val % (t+3)`, with the `Nat.div_add_mod`/`Nat.mod_lt` facts supplied
explicitly, since `omega` does not derive division/remainder facts for a *symbolic* modulus such as
`t + 3` on its own. -/
theorem layerFamily_pairwise_disjoint (L : Fin ((t + 3) ^ 2)) :
    (¬ (isGenericLayer t L ∧ isNodeSpecialLayer t L)) ∧
    (¬ (isGenericLayer t L ∧ isFamily1Layer t L)) ∧
    (¬ (isGenericLayer t L ∧ isFamily2Layer t L)) ∧
    (¬ (isGenericLayer t L ∧ isFamily3RootLayer t L)) ∧
    (¬ (isGenericLayer t L ∧ isFamily3OtherLayer t L)) ∧
    (¬ (isNodeSpecialLayer t L ∧ isFamily1Layer t L)) ∧
    (¬ (isNodeSpecialLayer t L ∧ isFamily2Layer t L)) ∧
    (¬ (isNodeSpecialLayer t L ∧ isFamily3RootLayer t L)) ∧
    (¬ (isNodeSpecialLayer t L ∧ isFamily3OtherLayer t L)) ∧
    (¬ (isFamily1Layer t L ∧ isFamily2Layer t L)) ∧
    (¬ (isFamily1Layer t L ∧ isFamily3RootLayer t L)) ∧
    (¬ (isFamily1Layer t L ∧ isFamily3OtherLayer t L)) ∧
    (¬ (isFamily2Layer t L ∧ isFamily3RootLayer t L)) ∧
    (¬ (isFamily2Layer t L ∧ isFamily3OtherLayer t L)) ∧
    (¬ (isFamily3RootLayer t L ∧ isFamily3OtherLayer t L)) := by
  unfold isGenericLayer isNodeSpecialLayer isFamily1Layer isFamily2Layer isFamily3RootLayer
    isFamily3OtherLayer
  have hmodlt : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega)
  -- `hdm`'s product `(t + 3) * (L.val / (t + 3))` is opaque to `omega` (a product of two
  -- non-literal terms), so it cannot substitute a known value of `L.val / (t + 3)` into it on its
  -- own; `hL0iff` pre-computes the one consequence every `isFamily3RootLayer` pair needs, via
  -- direct `Nat` lemmas instead of asking `omega` to do that substitution.
  have hL0iff : L.val = 0 ↔ (L.val / (t + 3) = 0 ∧ L.val % (t + 3) = 0) := by
    constructor
    · intro h
      exact ⟨by rw [h]; exact Nat.zero_div _, by rw [h]; exact Nat.zero_mod _⟩
    · rintro ⟨h1, h2⟩
      have hdm := Nat.div_add_mod L.val (t + 3)
      rw [h1, h2] at hdm
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The layer-level partition, as a generic `Finset` fact.** Given *any* `Fintype` `κ` and
`classOf : κ → Finset α` such that every `a : α` lies in a *unique* class, summing class-wise
recovers the sum over all of `α`. Applied below to `κ = Fin 6` and `α = Fin ((t+3)^2)` (the six
layer families), it is the layer-level analogue of `sum_layer_eq_sum_classOf`'s vertex-level
partition — deliberately vertex/layer-agnostic so it serves both levels. -/
theorem sum_eq_sum_of_existsUnique {α : Type*} [Fintype α] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Type*} [AddCommMonoid M] (classOf : κ → Finset α)
    (hex : ∀ a : α, ∃! k : κ, a ∈ classOf k) (h : α → M) :
    ∑ a, h a = ∑ k : κ, ∑ a ∈ classOf k, h a := by
  classical
  have hunion : (Finset.univ : Finset α) = (Finset.univ : Finset κ).biUnion classOf := by
    ext a
    simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, true_and]
    obtain ⟨k, hk⟩ := (hex a).exists
    exact ⟨k, hk⟩
  rw [hunion, Finset.sum_biUnion]
  intro k _ k' _ hkk'
  simp only [Function.onFun, Finset.disjoint_left]
  intro a ha ha'
  exact hkk' ((hex a).unique ha ha')

/-- **Every layer lies in a unique one of the six family filters**, packaged as a `Fin 6`-indexed
`∃!` — `sum_eq_sum_of_existsUnique`'s hypothesis, discharged from `layerFamily_covers` (existence)
and `layerFamily_pairwise_disjoint` (uniqueness). -/
theorem existsUnique_layerFamilyIdx (L : Fin ((t + 3) ^ 2)) :
    ∃! k : Fin 6, L ∈ (![Finset.univ.filter (isGenericLayer t),
        Finset.univ.filter (isNodeSpecialLayer t), Finset.univ.filter (isFamily1Layer t),
        Finset.univ.filter (isFamily2Layer t), Finset.univ.filter (isFamily3RootLayer t),
        Finset.univ.filter (isFamily3OtherLayer t)] : Fin 6 → Finset (Fin ((t + 3) ^ 2))) k := by
  have hdisj := layerFamily_pairwise_disjoint t L
  rcases layerFamily_covers t L with h | h | h | h | h | h
  · refine ⟨0, by simpa using h, ?_⟩
    intro k hk
    fin_cases k <;> simp_all
  · refine ⟨1, by simpa using h, ?_⟩
    intro k hk
    fin_cases k <;> simp_all
  · refine ⟨2, by simpa using h, ?_⟩
    intro k hk
    fin_cases k <;> simp_all
  · refine ⟨3, by simpa using h, ?_⟩
    intro k hk
    fin_cases k <;> simp_all
  · refine ⟨4, by simpa using h, ?_⟩
    intro k hk
    fin_cases k <;> simp_all
  · refine ⟨5, by simpa using h, ?_⟩
    intro k hk
    fin_cases k <;> simp_all

/-- **The whole-`V`-level layer partition, as a `Σ_L` identity.** Every `Fin ((t+3)^2)`-indexed
sum splits into exactly the six family-filtered pieces the six aggregation theorems above cover —
combined with each family's own vertex-level partition (`sum_layer_eq_sum_classOf` and its
`nodeClassOf` instance), this is the layer-level half of the whole-`V` partition the master `Σ_v`
assembly needs. -/
theorem sum_over_layerFamilies_eq_sum_univ {M : Type*} [AddCommMonoid M]
    (h : Fin ((t + 3) ^ 2) → M) :
    ∑ L, h L =
      (∑ L ∈ Finset.univ.filter (isGenericLayer t), h L) +
        (∑ L ∈ Finset.univ.filter (isNodeSpecialLayer t), h L) +
        (∑ L ∈ Finset.univ.filter (isFamily1Layer t), h L) +
        (∑ L ∈ Finset.univ.filter (isFamily2Layer t), h L) +
        (∑ L ∈ Finset.univ.filter (isFamily3RootLayer t), h L) +
        (∑ L ∈ Finset.univ.filter (isFamily3OtherLayer t), h L) := by
  classical
  rw [sum_eq_sum_of_existsUnique _ (existsUnique_layerFamilyIdx t) h]
  simp [Fin.sum_univ_six, add_assoc]

/-- **The whole-`V`-level vertex partition.** Combines `sum_over_layerFamilies_eq_sum_univ`
(every layer lies in exactly one of the six families) with `Finset.sum_fiberwise` (every vertex
lies in exactly one layer) and each family's own fine `classOf` partition
(`sum_layer_eq_sum_genericClassOf` for generic *and* `Family1` — both use `genericClassOf` — ,
`sum_layer_eq_sum_nodeClassOf` for node-special *and* `Family2` — both use `nodeClassOf` —,
`sum_layer_eq_sum_family3RootClassOf`, `sum_layer_eq_sum_family3OtherClassOf`) to split an
arbitrary `Σ_v`-shaped sum into exactly the six fully-refined family pieces the six per-family
aggregated circuits above (`genericLayers_…`/`nodeSpecialLayers_…`/`family1Layers_…`/
`family2NodeClassOf_…`+`family2Residual_…`/`family3RootLayer_…`/`family3OtherLayers_…`) each
compute a circuit for. This is the vertex-level half of the master `Σ_v` assembly the six-family
circuit fold (`Part O` below) needs to be identified with the literal, unrestricted `Σ_v` sum. -/
theorem sum_univ_eq_sum_sixFamilyClasses {M : Type*} [AddCommMonoid M]
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    ∑ v, g v =
      (∑ L ∈ Finset.univ.filter (isGenericLayer t), ∑ b : Bool,
          ∑ v ∈ genericClassOf t L b, g v) +
        (∑ L ∈ Finset.univ.filter (isNodeSpecialLayer t), ∑ p : Bool × Bool × Bool × Bool,
          ∑ v ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2, g v) +
        (∑ L ∈ Finset.univ.filter (isFamily1Layer t), ∑ b : Bool,
          ∑ v ∈ genericClassOf t L b, g v) +
        (∑ L ∈ Finset.univ.filter (isFamily2Layer t), ∑ p : Bool × Bool × Bool × Bool,
          ∑ v ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2, g v) +
        (∑ L ∈ Finset.univ.filter (isFamily3RootLayer t), ∑ p : Fin 4 × Bool,
          ∑ v ∈ family3RootClassOf t L p.1 p.2, g v) +
        (∑ L ∈ Finset.univ.filter (isFamily3OtherLayer t), ∑ p : Bool × Bool,
          ∑ v ∈ family3OtherClassOf t L p.1 p.2, g v) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => v.layer) g,
    sum_over_layerFamilies_eq_sum_univ t
      (fun L => ∑ v ∈ Finset.univ.filter (fun v => v.layer = L), g v)]
  rw [Finset.sum_congr rfl (fun L (_ : L ∈ Finset.univ.filter (isGenericLayer t)) =>
        sum_layer_eq_sum_genericClassOf t L g),
    Finset.sum_congr rfl (fun L (_ : L ∈ Finset.univ.filter (isNodeSpecialLayer t)) =>
        sum_layer_eq_sum_nodeClassOf t L g),
    Finset.sum_congr rfl (fun L (_ : L ∈ Finset.univ.filter (isFamily1Layer t)) =>
        sum_layer_eq_sum_genericClassOf t L g),
    Finset.sum_congr rfl (fun L (_ : L ∈ Finset.univ.filter (isFamily2Layer t)) =>
        sum_layer_eq_sum_nodeClassOf t L g),
    Finset.sum_congr rfl (fun L (_ : L ∈ Finset.univ.filter (isFamily3RootLayer t)) =>
        sum_layer_eq_sum_family3RootClassOf t L g),
    Finset.sum_congr rfl (fun L (_ : L ∈ Finset.univ.filter (isFamily3OtherLayer t)) =>
        sum_layer_eq_sum_family3OtherClassOf t L g)]

/-- **`isFamily2Layer` pins a unique layer.** `isFamily2Layer` is `L.val % (t+3) = 0 ∧
L.val / (t+3) = 1`, which (via `Nat.div_add_mod`) forces `L.val = t + 3` — the same value for every
layer satisfying it. Packaged as a filter-equals-singleton fact so the fold's fixed-witness `L2`
pieces (`genericNodeSpecialFamily1Family2Node_circuit_exists` etc.) can be identified with
`sum_univ_eq_sum_sixFamilyClasses`'s `Finset.univ.filter (isFamily2Layer t)`-indexed term. -/
theorem filter_isFamily2Layer_eq_singleton (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2) :
    Finset.univ.filter (isFamily2Layer t) = ({L2} : Finset (Fin ((t + 3) ^ 2))) := by
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hL
    refine Fin.ext ?_
    have h1 := Nat.div_add_mod L.val (t + 3)
    have h2 := Nat.div_add_mod L2.val (t + 3)
    rw [hL.1, hL.2] at h1
    rw [hL2.1, hL2.2] at h2
    omega
  · rintro rfl; exact hL2

/-- **`isFamily3RootLayer` pins a unique layer.** `isFamily3RootLayer t L` unfolds to `L.val = 0`
directly, so this is immediate. Same role as `filter_isFamily2Layer_eq_singleton`, for the fold's
fixed-witness `L3` pieces. -/
theorem filter_isFamily3RootLayer_eq_singleton (L3 : Fin ((t + 3) ^ 2))
    (hL3 : isFamily3RootLayer t L3) :
    Finset.univ.filter (isFamily3RootLayer t) = ({L3} : Finset (Fin ((t + 3) ^ 2))) := by
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold isFamily3RootLayer at hL3 ⊢
  constructor
  · intro hL; exact Fin.ext (hL.trans hL3.symm)
  · rintro rfl; exact hL3

/-- **`family2ResidualClassOf`'s two `bK`-branches are disjoint.** Immediate from
`mem_family2ResidualClassOf_iff`'s `bK` conjunct: a vertex's `decide (bitField … = 0)` value cannot
equal both `true` and `false`. -/
theorem family2ResidualClassOf_disjoint (L : Fin ((t + 3) ^ 2)) (b0 : Bool) :
    Disjoint (family2ResidualClassOf t L b0 true) (family2ResidualClassOf t L b0 false) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [mem_family2ResidualClassOf_iff] at hv hv'
  have h1 := hv.2.2.2.2.2
  have h2 := hv'.2.2.2.2.2
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- **The `T = 2` slice of `nodeClassOf`, resummed through `family2ResidualClassOf`.** Turns
`nodeClassOf_T2_eq_union_family2Residual`'s set equality into a sum equality, via
`Finset.sum_union`/`family2ResidualClassOf_disjoint` and `Fintype.sum_bool`. -/
theorem sum_nodeClassOf_T2_eq_sum_family2Residual {M : Type*} [AddCommMonoid M]
    (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2) (ht : 1 ≤ t) (b0 : Bool)
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    (∑ v ∈ nodeClassOf t L2 b0 false true false, g v) =
      ∑ bK : Bool, ∑ v ∈ family2ResidualClassOf t L2 b0 bK, g v := by
  rw [nodeClassOf_T2_eq_union_family2Residual t L2 hL2.2 ht b0,
    Finset.sum_union (family2ResidualClassOf_disjoint t L2 b0), Fintype.sum_bool]

/-- **The `Family2` `T = 2` dispatch, as a sum identity.** The fold assembles `Family2`'s
contribution as the full 16-way `nodeClassOf` sum (with the `(false, true, false)` slice zeroed out
by the caller's `factorFamily2Node`, to avoid double-counting) plus the 4-way
`family2ResidualClassOf` sum. This lemma proves that assembly recovers exactly the *unweighted*
16-way `nodeClassOf` sum, i.e. the two pieces the fold keeps separate partition the same vertex set
(`nodeClassOf_T2_eq_union_family2Residual`, via `sum_nodeClassOf_T2_eq_sum_family2Residual`), with
nothing lost or double-counted. -/
theorem family2_dispatch_eq {M : Type*} [AddCommMonoid M]
    (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2) (ht : 1 ≤ t)
    (g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → M) :
    (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (if b1 = false ∧ b2 = true ∧ b3 = false then (0 : M)
          else ∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3, g v)) +
      (∑ b0 : Bool, ∑ bK : Bool, ∑ v ∈ family2ResidualClassOf t L2 b0 bK, g v) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        ∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3, g v := by
  have key : ∀ b0 : Bool,
      (∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (if b1 = false ∧ b2 = true ∧ b3 = false then (0 : M)
          else ∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3, g v)) +
        (∑ bK : Bool, ∑ v ∈ family2ResidualClassOf t L2 b0 bK, g v) =
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3, g v := by
    intro b0
    rw [← sum_nodeClassOf_T2_eq_sum_family2Residual t L2 hL2 ht b0 g]
    simp only [Fintype.sum_bool]
    norm_num
    abel
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun b0 _ => key b0)

end LayerFamilyPartition

/-! ## Part O: combining the layer families' circuits into one `Σ_v`-contribution circuit

**Instances.** Each of the six per-family aggregation theorems above (`genericLayers_…`,
`nodeSpecialLayers_…`, `family1Layers_…`, `family2NodeClassOf_…`/`family2Residual_…`,
`family3RootLayer_…`, `family3OtherLayers_…`) is proved inside its own section carrying a
`local instance … : Algebra (ZMod 2) (AdjoinRoot q) := ZMod.algebra (AdjoinRoot q) 2` (four of the
six share *one* such instance, from the enclosing `LeftmostBitSplitCircuit` section, since
`Family2ResidualCircuit`/`Family3Root*Circuit`/`Family3OtherCircuit` all nest inside it). A
`hli : LinearIndependent (ZMod 2) (…)` hypothesis passed to two of these theorems needs its
`Module (ZMod 2) (AdjoinRoot q)` argument (baked into each theorem's own elaborated type from *its*
local instance) to unify between the two pinned instances. Since every one of them is defeq to
`ZMod.algebra (AdjoinRoot q) 2` by a *single* delta-unfold, this unification is cheap as long as
neither side falls back to the ambient, differently-built `AdjoinRoot.instAlgebra`, which is what
happens if a combining theorem is stated in a plain section with no local override of its own (its
`hli` parameter then gets the *ambient* instance, and unifying that against a pinned
`ZMod.algebra` instance makes `whnf` time out). So this section redeclares the same
`ZMod.algebra (AdjoinRoot q) 2` / `charP_of_injective_algebraMap …` pair once, and every hypothesis
stated in its theorems is pinned like those of the six callees.

`add_circuit_exists` (`PCP.BGHSV05.ConstraintCircuit.NodalSubspace`) is the generic (`[CommRing F]`)
two-circuit-sum combinator used below; it never names `AdjoinRoot q`/`Algebra`/`CharP`, so folding
six circuits together via repeated `add_circuit_exists` calls raises no further instance issue. -/

section SigmaVCombination

variable (t : ℕ) {s carrierDim : ℕ} {S q : Polynomial (ZMod 2)} [Fact (Irreducible q)]

open FixedAffineEmbedding PCP.BenSassonSudan

noncomputable local instance instCharPSigmaVCombination : CharP (AdjoinRoot q) 2 :=
  charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2

noncomputable local instance instAlgebraSigmaVCombination : Algebra (ZMod 2) (AdjoinRoot q) :=
  ZMod.algebra (AdjoinRoot q) 2

set_option maxHeartbeats 1000000 in
/-- **Step 1 of the six-family fold: generic layers plus node-special layers**, combined via
`add_circuit_exists` into one circuit for the sum of their two `Σ_v`-contributions. -/
theorem genericAndNodeSpecial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤
        ((2 * (t + 3) ^ 2) *
            ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
              (fun i => (factorGeneric i.1 i.2).size +
                (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1))
          + 2 * (t + 3) ^ 2 + 1) +
        ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
              isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
            (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
          (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1) + 1)
          + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) :=
  add_circuit_exists
    (genericLayers_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli hcGeneric
      factorGeneric)
    (nodeSpecialLayers_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli
      hcNodeSpecial factorNodeSpecial)

set_option maxHeartbeats 1000000 in
/-- **Step 2 of the six-family fold: adding `Family1`.** Combines
`genericAndNodeSpecial_circuit_exists`'s two-family circuit with `family1Layers_…` via
`add_circuit_exists`, again inside this section's shared `AdjoinRoot q` instances so `hli` unifies
cheaply against all three callees' own pinned copies. -/
theorem genericNodeSpecialFamily1_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily1 : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤
        (((2 * (t + 3) ^ 2) *
              ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
                (fun i => (factorGeneric i.1 i.2).size +
                  (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2)
                    + 1))
            + 2 * (t + 3) ^ 2 + 1) +
          ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
              (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
            (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
              + 1) + 1) + 1) +
        ((2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
              isFamily1Layer t L} × Bool)).sup (fun i => (factorFamily1 i.1 i.2).size) +
          (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1) + 1)
          + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ((∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factorFamily1 L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) :=
  add_circuit_exists
    (genericAndNodeSpecial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli hcGeneric
      factorGeneric hcNodeSpecial factorNodeSpecial)
    (family1Layers_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli hcFamily1
      factorFamily1)

set_option maxHeartbeats 1000000 in
/-- **Step 3 of the six-family fold: adding `Family2`'s `nodeClassOf`-shaped classes.**
`isFamily2Layer` pins a *unique* layer (`L.val % (t+3) = 0 ∧ L.val / (t+3) = 1`, i.e. `L.val = t+3`),
so this piece is stated at an explicit witness `L2`/`hL2` rather than over a `Fintype`, matching
`family2NodeClassOf_nodalPolynomial_circuit_exists`'s own interface. -/
theorem genericNodeSpecialFamily1Family2Node_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily1 : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) 1)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : ∀ b0 b1 b2 b3 : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - 1 + 1, tsub_one_lt_add_three t 1⟩,
                ⟨t - 1 + 2, tsub_two_lt_add_three t 1⟩,
                ⟨t - 1 + 3, tsub_three_lt_add_three t 1 (by norm_num) ht⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L2.val).symm p))
            then (if (frameCoordEquiv t L2.val j).val = 0 then b0
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 1 then b1
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 2 then b2 else b3)
            else false) L2.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤
        ((((2 * (t + 3) ^ 2) *
                ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
                  (fun i => (factorGeneric i.1 i.2).size +
                    (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2)
                      + 1))
              + 2 * (t + 3) ^ 2 + 1) +
            ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                  isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
                (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
              (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
                + 1) + 1) + 1) +
          ((2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isFamily1Layer t L} × Bool)).sup (fun i => (factorFamily1 i.1 i.2).size) +
            (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1)
              + 1) + 1) + 1) +
        (16 * (((Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
              (fun p => (factorFamily2Node p.1 p.2.1 p.2.2.1 p.2.2.2).size) +
            (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
              + 1) + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (((∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factorFamily1 L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x)) +
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (factorFamily2Node b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) :=
  add_circuit_exists
    (genericNodeSpecialFamily1_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli hcGeneric
      factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1)
    (family2NodeClassOf_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli L2 hL2
      ht hcFamily2Node factorFamily2Node)

/-- The size bound accumulated through step 4 of the six-family fold (`generic` through
`Family2`'s residual classes), as a standalone definition so step 5's statement can refer to it by
name instead of restating the whole four-family sum. It is
`genericNodeSpecialFamily1Family2_circuit_exists`'s stated size bound. -/
def family2FoldSizeBound (t carrierDim : ℕ)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) 1)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) 1) : ℕ :=
        (((((2 * (t + 3) ^ 2) *
                ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
                  (fun i => (factorGeneric i.1 i.2).size +
                    (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2)
                      + 1))
              + 2 * (t + 3) ^ 2 + 1) +
            ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                  isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
                (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
              (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
                + 1) + 1) + 1) +
          ((2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isFamily1Layer t L} × Bool)).sup (fun i => (factorFamily1 i.1 i.2).size) +
            (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1)
              + 1) + 1) + 1) +
        (16 * (((Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
              (fun p => (factorFamily2Node p.1 p.2.1 p.2.2.1 p.2.2.2).size) +
            (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
              + 1) + 1) + 1) +
        (4 * ((max (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2)
                ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1) +
              (Finset.univ : Finset (Bool × Bool)).sup (fun i => (factorFamily2Res i.1 i.2).size)
                + 1) + 1) + 1) + 1

/-- The `Σ_v`-contribution accumulated through step 4 of the six-family fold, as a standalone
definition for the same reason as `family2FoldSizeBound`. It is the right-hand side of
`genericNodeSpecialFamily1Family2_circuit_exists`'s eval identity. -/
def family2FoldEval (t s carrierDim : ℕ) (S : Polynomial (ZMod 2)) (L2 : Fin ((t + 3) ^ 2))
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) 1)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (x : AdjoinRoot q) : AdjoinRoot q :=
        ((((∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factorFamily1 L b).eval (fun _ => x) *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x)) +
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (factorFamily2Node b0 b1 b2 b3).eval (fun _ => x) *
            (∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x)) +
        (∑ b0 : Bool, ∑ bK : Bool,
          (factorFamily2Res b0 bK).eval (fun _ => x) *
            (∑ v ∈ family2ResidualClassOf t L2 b0 bK,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x)

/-- Arity-`N` weighted counterpart of `family2FoldSizeBound` (with `AlgCircuit (AdjoinRoot q) 1`
replaced by `AlgCircuit (AdjoinRoot q) N`; the size formula itself is arity-independent): step 4's
accumulated size bound through `Family2`'s residual classes, at ambient arity `N`. -/
def family2FoldSizeBoundWeighted (t carrierDim N : ℕ)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) N)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) N) : ℕ :=
        (((((2 * (t + 3) ^ 2) *
                ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
                  (fun i => (factorGeneric i.1 i.2).size +
                    (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2)
                      + 1))
              + 2 * (t + 3) ^ 2 + 1) +
            ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                  isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
                (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
              (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
                + 1) + 1) + 1) +
          ((2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isFamily1Layer t L} × Bool)).sup (fun i => (factorFamily1 i.1 i.2).size) +
            (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1)
              + 1) + 1) + 1) +
        (16 * (((Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
              (fun p => (factorFamily2Node p.1 p.2.1 p.2.2.1 p.2.2.2).size) +
            (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
              + 1) + 1) + 1) +
        (4 * ((max (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2)
                ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1) +
              (Finset.univ : Finset (Bool × Bool)).sup (fun i => (factorFamily2Res i.1 i.2).size)
                + 1) + 1) + 1) + 1

/-- Arity-`N` weighted counterpart of `family2FoldEval` (with `.eval (fun _ => x)` replaced by
`.eval z` and the nodal-polynomial `.eval x` replaced by `.eval (z emb0)`): step 4's accumulated
`Σ_v`-contribution through `Family2`'s residual classes, at ambient arity `N`. -/
def family2FoldEvalWeighted (t s carrierDim N : ℕ) (S : Polynomial (ZMod 2)) (L2 : Fin ((t + 3) ^ 2)) (emb0 : Fin N)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) N)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (z : Fin N → AdjoinRoot q) : AdjoinRoot q :=
        ((((∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval z *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0))) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factorFamily1 L b).eval z *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0))) +
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (factorFamily2Node b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0))) +
        (∑ b0 : Bool, ∑ bK : Bool,
          (factorFamily2Res b0 bK).eval z *
            (∑ v ∈ family2ResidualClassOf t L2 b0 bK,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0))

/- **Per-family hypothesis bundles for the six-family fold.**

Steps 4 and 5 of the fold (`genericNodeSpecialFamily1Family2_circuit_exists` and
`genericNodeSpecialFamily1Family2Family3Root_circuit_exists`) need every `deBruijnFieldEmbedding
… ∈ binarySpanFinset …` hypothesis of every family folded in so far. Stating step 5's twelve such
hypotheses literally in one signature makes the signature itself too expensive to elaborate. The
following `Prop`-valued defs name each hypothesis's body, so a theorem's signature can refer to one
small application instead of restating a large `Finset`/`if`-laden term, as
`family2FoldSizeBound`/`family2FoldEval` do for the conclusion. -/

/-- The `generic`-layer embedding hypothesis (`Bool`-parametrised, shared by every step of the fold
from step 1 on): the statement of `hcGeneric`. -/
def genericHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] : Prop :=
    ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `nodeSpecial`-layer embedding hypothesis, universally quantified over the layer index `i`:
the statement of `hcNodeSpecial`. -/
def nodeSpecialHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] : Prop :=
    ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family1`-layer embedding hypothesis: the statement of `hcFamily1`. -/
def family1Hyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] : Prop :=
    ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family2` node-shaped (`nodeClassOf`) embedding hypothesis at the unique `Family2` layer
`L2`: the statement of `hcFamily2Node`. -/
def family2NodeHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) : Prop :=
    ∀ b0 b1 b2 b3 : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - 1 + 1, tsub_one_lt_add_three t 1⟩,
                ⟨t - 1 + 2, tsub_two_lt_add_three t 1⟩,
                ⟨t - 1 + 3, tsub_three_lt_add_three t 1 (by norm_num) ht⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L2.val).symm p))
            then (if (frameCoordEquiv t L2.val j).val = 0 then b0
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 1 then b1
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 2 then b2 else b3)
            else false) L2.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family2` residual (`T = 2`) embedding hypothesis on the `bK = true` branch: the statement
of `hcFamily2ResT`. -/
def family2ResTHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L2 : Fin ((t + 3) ^ 2)) : Prop :=
    ∀ b0 : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t - 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L2.val).symm p))
          then (if (frameCoordEquiv t L2.val j).val = 0 then b0
            else if (frameCoordEquiv t L2.val j).val = t + 1 then true else false)
          else false) L2.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family2` residual (`T = 2`) embedding hypothesis on the `bK = false` branch, universally
quantified over the split point `r`: the statement of `hcFamily2ResF`. -/
def family2ResFHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L2 : Fin ((t + 3) ^ 2)) : Prop :=
    ∀ (b0 : Bool) r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L2.val).symm p))
          then (if (frameCoordEquiv t L2.val j).val = 0 then b0
            else if (frameCoordEquiv t L2.val j).val = t + 1 then true
            else if (frameCoordEquiv t L2.val j).val = 1 + r then true else false)
          else false) L2.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family3Root` embedding hypothesis for `r = 0` at the unique root layer `L3`: the statement
of `hc0`. -/
def family3Root0Hyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L3 : Fin ((t + 3) ^ 2)) : Prop :=
    ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L3.val).symm p))
          then (if (frameCoordEquiv t L3.val j).val = 0 then bFlip else false)
          else false) L3.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family3Root` embedding hypothesis for the `r = 1`, `bFlip = false` class: the statement of
`hc1F`. -/
def family3Root1FHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L3 : Fin ((t + 3) ^ 2)) : Prop :=
    deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t + 1))).image
                (fun i => (⟨0 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L3.val).symm p))
          then (if (frameCoordEquiv t L3.val j).val = t + 1 then true else false)
          else false) L3.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family3Root` embedding hypothesis for the `r = 2`, `bFlip = true` class: the statement of
`hc2T`. -/
def family3Root2THyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L3 : Fin ((t + 3) ^ 2)) : Prop :=
    deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L3.val).symm p))
          then (if (frameCoordEquiv t L3.val j).val = 0 then true
            else if (frameCoordEquiv t L3.val j).val = t + 1 then true else false)
          else false) L3.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family3Root` embedding hypothesis for the `r = 2`, `bFlip = false` class, universally
quantified over the split point `r` (named `r` again, shadowing the root index): the statement of
`hc2F`. -/
def family3Root2FHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L3 : Fin ((t + 3) ^ 2)) : Prop :=
    ∀ r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L3.val).symm p))
          then (if (frameCoordEquiv t L3.val j).val = 0 then false
            else if (frameCoordEquiv t L3.val j).val = t + 1 then true
            else if (frameCoordEquiv t L3.val j).val = 1 + r then true else false)
          else false) L3.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family3Root` embedding hypothesis for the `r = 3` union piece
(`family3RootClassOf_three_eq_union`'s first summand): the statement of `hc3A`. -/
def family3Root3AHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L3 : Fin ((t + 3) ^ 2)) : Prop :=
    ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L3.val).symm p))
          then (if (frameCoordEquiv t L3.val j).val = 0 then bFlip else true)
          else false) L3.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family3Root` embedding hypothesis for the `r = 3` union piece's second summand: the
statement of `hc3B`. -/
def family3Root3BHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] (L3 : Fin ((t + 3) ^ 2)) : Prop :=
    ∀ bFlip : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
              ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))).image
            (fun p => (frameCoordEquiv t L3.val).symm p))
          then (if (frameCoordEquiv t L3.val j).val = 0 then bFlip
            else if (frameCoordEquiv t L3.val j).val = t + 2 then false else true)
          else false) L3.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

set_option maxHeartbeats 1000000 in
/-- **Step 4 of the six-family fold: adding `Family2`'s residual (`T = 2`) classes.** Together with
`genericNodeSpecialFamily1Family2Node_circuit_exists`'s `factorFamily2Node` set to `0` at the
`(false, true, false)` pattern (per `nodeClassOf_T2_eq_union_family2Residual`), this closes the
whole `Family2` contribution without double-counting the `T = 2` sub-classes it re-splits. -/
theorem genericNodeSpecialFamily1Family2_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily1 : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) 1)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : ∀ b0 b1 b2 b3 : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - 1 + 1, tsub_one_lt_add_three t 1⟩,
                ⟨t - 1 + 2, tsub_two_lt_add_three t 1⟩,
                ⟨t - 1 + 3, tsub_three_lt_add_three t 1 (by norm_num) ht⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L2.val).symm p))
            then (if (frameCoordEquiv t L2.val j).val = 0 then b0
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 1 then b1
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 2 then b2 else b3)
            else false) L2.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily2ResT : ∀ b0 : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t - 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L2.val).symm p))
          then (if (frameCoordEquiv t L2.val j).val = 0 then b0
            else if (frameCoordEquiv t L2.val j).val = t + 1 then true else false)
          else false) L2.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hcFamily2ResF : ∀ (b0 : Bool) r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L2.val).symm p))
          then (if (frameCoordEquiv t L2.val j).val = 0 then b0
            else if (frameCoordEquiv t L2.val j).val = t + 1 then true
            else if (frameCoordEquiv t L2.val j).val = 1 + r then true else false)
          else false) L2.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤
        family2FoldSizeBound t carrierDim factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        family2FoldEval t s carrierDim S L2 factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res x :=
  add_circuit_exists
    (genericNodeSpecialFamily1Family2Node_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1 ht L2 hL2
      hcFamily2Node factorFamily2Node)
    (family2Residual_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli L2 ht
      hcFamily2ResT hcFamily2ResF factorFamily2Res)

set_option maxHeartbeats 1000000 in
/-- **Step 5 of the six-family fold: adding `Family3Root`'s `8` `(r, bFlip)` classes at the unique
root layer `L3` (`L3.val = 0`).** Combines `genericNodeSpecialFamily1Family2_circuit_exists`'s
four-family circuit with `family3RootLayer_nodalPolynomial_circuit_exists` via `add_circuit_exists`,
inside this section's shared `AdjoinRoot q` instances so `hli` unifies cheaply against all six
callees' own pinned copies. -/
theorem genericNodeSpecialFamily1Family2Family3Root_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcGeneric : genericHyp t s carrierDim S q)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcNodeSpecial : nodeSpecialHyp t s carrierDim S q)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily1 : family1Hyp t s carrierDim S q)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) 1)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : family2NodeHyp t s carrierDim S q ht L2)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily2ResT : family2ResTHyp t s carrierDim S q L2)
    (hcFamily2ResF : family2ResFHyp t s carrierDim S q L2)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (L3 : Fin ((t + 3) ^ 2))
    (hc0 : family3Root0Hyp t s carrierDim S q L3)
    (hc1F : family3Root1FHyp t s carrierDim S q L3)
    (hc2T : family3Root2THyp t s carrierDim S q L3)
    (hc2F : family3Root2FHyp t s carrierDim S q L3)
    (hc3A : family3Root3AHyp t s carrierDim S q L3)
    (hc3B : family3Root3BHyp t s carrierDim S q L3)
    (factorFamily3Root : Fin 4 → Bool → AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤
        family2FoldSizeBound t carrierDim factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res +
        (8 * (((Finset.univ : Finset (Fin 4 × Bool)).sup
              (fun i => (factorFamily3Root i.1 i.2).size) +
            (max (2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1)
              ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1))
            + 1) + 1) + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        family2FoldEval t s carrierDim S L2 factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res x +
        (∑ r : Fin 4, ∑ bFlip : Bool,
          (factorFamily3Root r bFlip).eval (fun _ => x) *
            (∑ v ∈ family3RootClassOf t L3 r bFlip,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) :=
  add_circuit_exists
    (genericNodeSpecialFamily1Family2_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1 ht L2 hL2
      hcFamily2Node factorFamily2Node hcFamily2ResT hcFamily2ResF factorFamily2Res)
    (family3RootLayer_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli L3 ht
      hc0 hc1F hc2T hc2F hc3A hc3B factorFamily3Root)

/-- The `Family3Other`-layer embedding hypothesis on the `bZ = true` branch, universally quantified
over the layer index `L` and the flip bit `bFlip`: the hypothesis `hcT` of
`family3OtherLayers_nodalPolynomial_circuit_exists`. -/
def family3OtherTHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] :
    Prop :=
  ∀ (L : Fin ((t + 3) ^ 2)), isFamily3OtherLayer t L → ∀ bFlip : Bool,
      deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
                Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (L.val % (t + 3)))).image
                (fun i => (⟨0 + i.val, by
                  have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ :
                  Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

/-- The `Family3Other`-layer embedding hypothesis on the `bZ = false` branch, universally
quantified over the layer index `L`, the flip bit `bFlip`, and the split point `r`: the hypothesis
`hcF` of `family3OtherLayers_nodalPolynomial_circuit_exists`. -/
def family3OtherFHyp (t s carrierDim : ℕ) (S q : Polynomial (ZMod 2)) [Fact (Irreducible q)] :
    Prop :=
  ∀ (L : Fin ((t + 3) ^ 2)), isFamily3OtherLayer t L → ∀ bFlip : Bool,
      ∀ r (_hr : r < L.val % (t + 3)), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨L.val % (t + 3), Nat.mod_lt _ (by omega)⟩} :
                Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨0 + i.val, by
                  have hmod : L.val % (t + 3) < t + 3 := Nat.mod_lt _ (by omega); omega⟩ :
                  Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L.val).symm p))
          then (if (frameCoordEquiv t L.val j).val = L.val % (t + 3) then bFlip
            else if (frameCoordEquiv t L.val j).val = 0 + r then true else false)
          else false) L.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim

set_option maxHeartbeats 1000000 in
/-- **Step 6 (final step) of the six-family fold: adding `Family3Other`'s classes, over all
`≤ t + 2` `Family3Other` layers.** Combines
`genericNodeSpecialFamily1Family2Family3Root_circuit_exists`'s five-family circuit with
`family3OtherLayers_nodalPolynomial_circuit_exists` via `add_circuit_exists`, so every one of the
six families from `layerFamily_covers`/`layerFamily_pairwise_disjoint` contributes to one
circuit. -/
theorem genericNodeSpecialFamily1Family2Family3RootFamily3Other_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcGeneric : genericHyp t s carrierDim S q)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcNodeSpecial : nodeSpecialHyp t s carrierDim S q)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily1 : family1Hyp t s carrierDim S q)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) 1)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : family2NodeHyp t s carrierDim S q ht L2)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcFamily2ResT : family2ResTHyp t s carrierDim S q L2)
    (hcFamily2ResF : family2ResFHyp t s carrierDim S q L2)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) 1)
    (L3 : Fin ((t + 3) ^ 2))
    (hc0 : family3Root0Hyp t s carrierDim S q L3)
    (hc1F : family3Root1FHyp t s carrierDim S q L3)
    (hc2T : family3Root2THyp t s carrierDim S q L3)
    (hc2F : family3Root2FHyp t s carrierDim S q L3)
    (hc3A : family3Root3AHyp t s carrierDim S q L3)
    (hc3B : family3Root3BHyp t s carrierDim S q L3)
    (factorFamily3Root : Fin 4 → Bool → AlgCircuit (AdjoinRoot q) 1)
    (hcOtherT : family3OtherTHyp t s carrierDim S q)
    (hcOtherF : family3OtherFHyp t s carrierDim S q)
    (factorFamily3Other : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} → Bool → Bool →
      AlgCircuit (AdjoinRoot q) 1) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤
        (family2FoldSizeBound t carrierDim factorGeneric factorNodeSpecial factorFamily1
            factorFamily2Node factorFamily2Res +
          (8 * (((Finset.univ : Finset (Fin 4 × Bool)).sup
                (fun i => (factorFamily3Root i.1 i.2).size) +
              (max (2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1)
                ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1))
              + 1) + 1) + 1) + 1) +
        (((t + 2) * 4) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isFamily3OtherLayer t L} × Bool × Bool)).sup
              (fun i => (factorFamily3Other i.1 i.2.1 i.2.2).size) +
            ((t + 2) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t + 2) + 1) + 1)
            + 1) + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        (family2FoldEval t s carrierDim S L2 factorGeneric factorNodeSpecial factorFamily1
            factorFamily2Node factorFamily2Res x +
          (∑ r : Fin 4, ∑ bFlip : Bool,
            (factorFamily3Root r bFlip).eval (fun _ => x) *
              (∑ v ∈ family3RootClassOf t L3 r bFlip,
                nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                  (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                    S q v)).eval x)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L}, ∑ bFlip : Bool, ∑ bZ : Bool,
          (factorFamily3Other L bFlip bZ).eval (fun _ => x) *
            (∑ v ∈ family3OtherClassOf t L.1 bFlip bZ,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval x) :=
  add_circuit_exists
    (genericNodeSpecialFamily1Family2Family3Root_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1 ht L2 hL2
      hcFamily2Node factorFamily2Node hcFamily2ResT hcFamily2ResF factorFamily2Res L3
      hc0 hc1F hc2T hc2F hc3A hc3B factorFamily3Root)
    (family3OtherLayers_nodalPolynomial_circuit_exists t hS hSdeg hs hq hqdeg hcarrier hli
      hcOtherT hcOtherF factorFamily3Other)

/-! ### Part O: the arity-`N` weighted six-family fold

The arity-`1` fold above, family by family, via the `_weighted` per-family circuits and
`add_circuit_exists_weighted`, so that the local color-constraint factor circuits can read *other*
query coordinates too (ambient arity `N`), with the nodal-polynomial content always sampled at the
shared coordinate `z emb0`. Built one family at a time, as in the arity-`1` fold. -/

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `genericAndNodeSpecial_circuit_exists`** (step 1 of the
arity-`N` six-family fold): generic layers plus node-special layers, combined via
`add_circuit_exists_weighted` into one circuit for the sum of their two `Σ_v`-contributions,
each read off `z` at the shared ambient sample coordinate `emb0`. -/
theorem genericAndNodeSpecial_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (emb0 : Fin N)
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤
        ((2 * (t + 3) ^ 2) *
            ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
              (fun i => (factorGeneric i.1 i.2).size +
                (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1))
          + 2 * (t + 3) ^ 2 + 1) +
        ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
              isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
            (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
          (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1) + 1)
          + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        (∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval z *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) :=
  add_circuit_exists_weighted
    (genericLayers_nodalPolynomial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli
      hcGeneric emb0 factorGeneric)
    (nodeSpecialLayers_nodalPolynomial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli
      hcNodeSpecial emb0 factorNodeSpecial)

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `genericNodeSpecialFamily1_circuit_exists`** (step 2 of the
arity-`N` six-family fold): adds `Family1` via `add_circuit_exists_weighted`. -/
theorem genericNodeSpecialFamily1_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (emb0 : Fin N)
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily1 : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤
        (((2 * (t + 3) ^ 2) *
              ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
                (fun i => (factorGeneric i.1 i.2).size +
                  (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2)
                    + 1))
            + 2 * (t + 3) ^ 2 + 1) +
          ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
              (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
            (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
              + 1) + 1) + 1) +
        ((2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
              isFamily1Layer t L} × Bool)).sup (fun i => (factorFamily1 i.1 i.2).size) +
          (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1) + 1)
          + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        ((∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval z *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0))) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factorFamily1 L b).eval z *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) :=
  add_circuit_exists_weighted
    (genericAndNodeSpecial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli emb0
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial)
    (family1Layers_nodalPolynomial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli
      hcFamily1 emb0 factorFamily1)

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `genericNodeSpecialFamily1Family2Node_circuit_exists`** (step
3 of the arity-`N` six-family fold): adds `Family2`'s `nodeClassOf`-shaped classes at the unique
`Family2` layer `L2`. -/
theorem genericNodeSpecialFamily1Family2Node_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (emb0 : Fin N)
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily1 : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) N)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : ∀ b0 b1 b2 b3 : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - 1 + 1, tsub_one_lt_add_three t 1⟩,
                ⟨t - 1 + 2, tsub_two_lt_add_three t 1⟩,
                ⟨t - 1 + 3, tsub_three_lt_add_three t 1 (by norm_num) ht⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L2.val).symm p))
            then (if (frameCoordEquiv t L2.val j).val = 0 then b0
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 1 then b1
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 2 then b2 else b3)
            else false) L2.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤
        ((((2 * (t + 3) ^ 2) *
                ((Finset.univ : Finset (Fin ((t + 3) ^ 2) × Bool)).sup
                  (fun i => (factorGeneric i.1 i.2).size +
                    (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2)
                      + 1))
              + 2 * (t + 3) ^ 2 + 1) +
            ((t * 16) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                  isNodeSpecialLayer t L} × Bool × Bool × Bool × Bool)).sup
                (fun i => (factorNodeSpecial i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).size) +
              (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
                + 1) + 1) + 1) +
          ((2 * 2) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isFamily1Layer t L} × Bool)).sup (fun i => (factorFamily1 i.1 i.2).size) +
            (7 * (t + 2) + 4 * (carrierDim - (t + 2)) ^ 2 + 4 * (carrierDim - (t + 2)) + 2) + 1)
              + 1) + 1) + 1) +
        (16 * (((Finset.univ : Finset (Bool × Bool × Bool × Bool)).sup
              (fun p => (factorFamily2Node p.1 p.2.1 p.2.2.1 p.2.2.2).size) +
            (7 * (t - 1) + 4 * (carrierDim - (t - 1)) ^ 2 + 4 * (carrierDim - (t - 1)) + 2) + 1)
              + 1) + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        (((∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
          (factorGeneric L b).eval z *
            (∑ v ∈ genericClassOf t L b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
          ∑ b2 : Bool, ∑ b3 : Bool,
          (factorNodeSpecial L b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L.1 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0))) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
          (factorFamily1 L b).eval z *
            (∑ v ∈ genericClassOf t L.1 b,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0))) +
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
          (factorFamily2Node b0 b1 b2 b3).eval z *
            (∑ v ∈ nodeClassOf t L2 b0 b1 b2 b3,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) :=
  add_circuit_exists_weighted
    (genericNodeSpecialFamily1_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli emb0
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1)
    (family2NodeClassOf_nodalPolynomial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli
      L2 hL2 ht hcFamily2Node emb0 factorFamily2Node)

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `genericNodeSpecialFamily1Family2_circuit_exists`** (step 4
of the arity-`N` six-family fold): adds `Family2`'s residual (`T = 2`) classes. Together with
`genericNodeSpecialFamily1Family2Node_circuit_exists_weighted`'s `factorFamily2Node` set to `0`
at the `(false, true, false)` pattern, this closes the whole `Family2` contribution without
double-counting the `T = 2` sub-classes it re-splits, exactly as in the arity-1 fold. -/
theorem genericNodeSpecialFamily1Family2_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (emb0 : Fin N)
    (hcGeneric : ∀ (L : Fin ((t + 3) ^ 2)) (b : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcNodeSpecial : ∀ (L : Fin ((t + 3) ^ 2)) (i : ℕ) (_heq : L.val / (t + 3) = i) (hi1 : 1 ≤ i)
        (hit : i ≤ t) (b0 b1 b2 b3 : Bool),
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - i + 1, tsub_one_lt_add_three t i⟩,
                ⟨t - i + 2, tsub_two_lt_add_three t i⟩,
                ⟨t - i + 3, tsub_three_lt_add_three t i hi1 hit⟩} : Finset (Fin (t + 3))).image
              (fun p => (frameCoordEquiv t L.val).symm p))
            then (if (frameCoordEquiv t L.val j).val = 0 then b0
              else if (frameCoordEquiv t L.val j).val = t - i + 1 then b1
              else if (frameCoordEquiv t L.val j).val = t - i + 2 then b2 else b3)
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily1 : ∀ (L : Fin ((t + 3) ^ 2)), isFamily1Layer t L → ∀ b : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ ({lastBit} : Finset (Fin (t + 3))) then (fun _ : Fin (t + 3) => b) j
            else false) L.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) N)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : ∀ b0 b1 b2 b3 : Bool,
        deBruijnFieldEmbedding (s := s) S q
          (fun j => if j ∈ (({⟨0, by omega⟩, ⟨t - 1 + 1, tsub_one_lt_add_three t 1⟩,
                ⟨t - 1 + 2, tsub_two_lt_add_three t 1⟩,
                ⟨t - 1 + 3, tsub_three_lt_add_three t 1 (by norm_num) ht⟩} :
              Finset (Fin (t + 3))).image (fun p => (frameCoordEquiv t L2.val).symm p))
            then (if (frameCoordEquiv t L2.val j).val = 0 then b0
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 1 then b1
              else if (frameCoordEquiv t L2.val j).val = t - 1 + 2 then b2 else b3)
            else false) L2.val ∈
        binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily2ResT : ∀ b0 : Bool, deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (t - 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L2.val).symm p))
          then (if (frameCoordEquiv t L2.val j).val = 0 then b0
            else if (frameCoordEquiv t L2.val j).val = t + 1 then true else false)
          else false) L2.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (hcFamily2ResF : ∀ (b0 : Bool) r (_hr : r < t - 1), deBruijnFieldEmbedding (s := s) S q
        (fun j => if j ∈ ((({⟨0, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩,
                ⟨t + 2, by omega⟩} : Finset (Fin (t + 3))) ∪
              (Finset.univ : Finset (Fin (r + 1))).image
                (fun i => (⟨1 + i.val, by omega⟩ : Fin (t + 3)))).image
            (fun p => (frameCoordEquiv t L2.val).symm p))
          then (if (frameCoordEquiv t L2.val j).val = 0 then b0
            else if (frameCoordEquiv t L2.val j).val = t + 1 then true
            else if (frameCoordEquiv t L2.val j).val = 1 + r then true else false)
          else false) L2.val ∈
      binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤
        family2FoldSizeBoundWeighted t carrierDim N factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        family2FoldEvalWeighted t s carrierDim N S L2 emb0 factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res z :=
  add_circuit_exists_weighted
    (genericNodeSpecialFamily1Family2Node_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli emb0
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1 ht L2 hL2
      hcFamily2Node factorFamily2Node)
    (family2Residual_nodalPolynomial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli L2 ht
      hcFamily2ResT hcFamily2ResF emb0 factorFamily2Res)

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of `genericNodeSpecialFamily1Family2Family3Root_circuit_exists`**
(step 5 of the arity-`N` six-family fold): adds `Family3Root`'s `8` `(r, bFlip)` classes at
the unique root layer `L3`. As in the arity-1 fold, the per-family hypotheses are stated through
the (arity-independent) `…Hyp` `Prop`s rather than literally, to keep the signature cheap to
elaborate. -/
theorem genericNodeSpecialFamily1Family2Family3Root_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (emb0 : Fin N)
    (hcGeneric : genericHyp t s carrierDim S q)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcNodeSpecial : nodeSpecialHyp t s carrierDim S q)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily1 : family1Hyp t s carrierDim S q)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) N)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : family2NodeHyp t s carrierDim S q ht L2)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily2ResT : family2ResTHyp t s carrierDim S q L2)
    (hcFamily2ResF : family2ResFHyp t s carrierDim S q L2)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (L3 : Fin ((t + 3) ^ 2))
    (hc0 : family3Root0Hyp t s carrierDim S q L3)
    (hc1F : family3Root1FHyp t s carrierDim S q L3)
    (hc2T : family3Root2THyp t s carrierDim S q L3)
    (hc2F : family3Root2FHyp t s carrierDim S q L3)
    (hc3A : family3Root3AHyp t s carrierDim S q L3)
    (hc3B : family3Root3BHyp t s carrierDim S q L3)
    (factorFamily3Root : Fin 4 → Bool → AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤
        family2FoldSizeBoundWeighted t carrierDim N factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res +
        (8 * (((Finset.univ : Finset (Fin 4 × Bool)).sup
              (fun i => (factorFamily3Root i.1 i.2).size) +
            (max (2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1)
              ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1))
            + 1) + 1) + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        family2FoldEvalWeighted t s carrierDim N S L2 emb0 factorGeneric factorNodeSpecial factorFamily1
          factorFamily2Node factorFamily2Res z +
        (∑ r : Fin 4, ∑ bFlip : Bool,
          (factorFamily3Root r bFlip).eval z *
            (∑ v ∈ family3RootClassOf t L3 r bFlip,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) :=
  add_circuit_exists_weighted
    (genericNodeSpecialFamily1Family2_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli emb0
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1 ht L2 hL2
      hcFamily2Node factorFamily2Node hcFamily2ResT hcFamily2ResF factorFamily2Res)
    (family3RootLayer_nodalPolynomial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli L3 ht
      hc0 hc1F hc2T hc2F hc3A hc3B emb0 factorFamily3Root)

set_option maxHeartbeats 1000000 in
/-- **Arity-`N` weighted version of
`genericNodeSpecialFamily1Family2Family3RootFamily3Other_circuit_exists`** (step 6, the final
step, of the arity-`N` six-family fold): adds `Family3Other`'s classes over all `≤ t + 2`
`Family3Other` layers, so every one of the six families from
`layerFamily_covers`/`layerFamily_pairwise_disjoint` contributes to one circuit whose local factors
read the *whole* query `z : Fin N → AdjoinRoot q` while every nodal-polynomial term is sampled at
the fixed coordinate `z emb0`. -/
theorem genericNodeSpecialFamily1Family2Family3RootFamily3Other_circuit_exists_weighted
    {N : ℕ}
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (emb0 : Fin N)
    (hcGeneric : genericHyp t s carrierDim S q)
    (factorGeneric : Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcNodeSpecial : nodeSpecialHyp t s carrierDim S q)
    (factorNodeSpecial : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool →
      Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily1 : family1Hyp t s carrierDim S q)
    (factorFamily1 : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool →
      AlgCircuit (AdjoinRoot q) N)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : family2NodeHyp t s carrierDim S q ht L2)
    (factorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcFamily2ResT : family2ResTHyp t s carrierDim S q L2)
    (hcFamily2ResF : family2ResFHyp t s carrierDim S q L2)
    (factorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) N)
    (L3 : Fin ((t + 3) ^ 2))
    (hc0 : family3Root0Hyp t s carrierDim S q L3)
    (hc1F : family3Root1FHyp t s carrierDim S q L3)
    (hc2T : family3Root2THyp t s carrierDim S q L3)
    (hc2F : family3Root2FHyp t s carrierDim S q L3)
    (hc3A : family3Root3AHyp t s carrierDim S q L3)
    (hc3B : family3Root3BHyp t s carrierDim S q L3)
    (factorFamily3Root : Fin 4 → Bool → AlgCircuit (AdjoinRoot q) N)
    (hcOtherT : family3OtherTHyp t s carrierDim S q)
    (hcOtherF : family3OtherFHyp t s carrierDim S q)
    (factorFamily3Other : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} → Bool → Bool →
      AlgCircuit (AdjoinRoot q) N) :
    ∃ C : AlgCircuit (AdjoinRoot q) N,
      C.size ≤
        (family2FoldSizeBoundWeighted t carrierDim N factorGeneric factorNodeSpecial factorFamily1
            factorFamily2Node factorFamily2Res +
          (8 * (((Finset.univ : Finset (Fin 4 × Bool)).sup
                (fun i => (factorFamily3Root i.1 i.2).size) +
              (max (2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1)
                ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1))
              + 1) + 1) + 1) + 1) +
        (((t + 2) * 4) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isFamily3OtherLayer t L} × Bool × Bool)).sup
              (fun i => (factorFamily3Other i.1 i.2.1 i.2.2).size) +
            ((t + 2) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t + 2) + 1) + 1)
            + 1) + 1) + 1 ∧
      ∀ z : Fin N → AdjoinRoot q, C.eval z =
        (family2FoldEvalWeighted t s carrierDim N S L2 emb0 factorGeneric factorNodeSpecial factorFamily1
            factorFamily2Node factorFamily2Res z +
          (∑ r : Fin 4, ∑ bFlip : Bool,
            (factorFamily3Root r bFlip).eval z *
              (∑ v ∈ family3RootClassOf t L3 r bFlip,
                nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                  (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                    S q v)).eval (z emb0))) +
        (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L}, ∑ bFlip : Bool, ∑ bZ : Bool,
          (factorFamily3Other L bFlip bZ).eval z *
            (∑ v ∈ family3OtherClassOf t L.1 bFlip bZ,
              nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
                (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
                  S q v)).eval (z emb0)) :=
  add_circuit_exists_weighted
    (genericNodeSpecialFamily1Family2Family3Root_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli emb0
      hcGeneric factorGeneric hcNodeSpecial factorNodeSpecial hcFamily1 factorFamily1 ht L2 hL2
      hcFamily2Node factorFamily2Node hcFamily2ResT hcFamily2ResF factorFamily2Res L3
      hc0 hc1F hc2T hc2F hc3A hc3B factorFamily3Root)
    (family3OtherLayers_nodalPolynomial_circuit_exists_weighted t hS hSdeg hs hq hqdeg hcarrier hli
      hcOtherT hcOtherF emb0 factorFamily3Other)

/-! ### Part P: one circuit for the whole, unweighted `Σ_v`

`genericNodeSpecialFamily1Family2Family3RootFamily3Other_circuit_exists` leaves every family's
local "color-constraint factor" circuit as a free parameter. Instantiating all of them to the
constant circuit `1` — except `factorGeneric`, which must vanish outside `isGenericLayer` (`Family1`
reuses the very same `genericClassOf`-shaped term, so the unrestricted `Σ_L` sum needs a filter to
avoid covering `Family1`'s layers twice), and `factorFamily2Node`, which must vanish at the
`(false, true, false)` pattern (`family2_dispatch_eq`, checked against
`nodeClassOf_T2_eq_union_family2Residual`) — turns the fold into a circuit for the literal,
unweighted `Σ_v` sum of `nodalPolynomial` evaluations, via `sum_univ_eq_sum_sixFamilyClasses`. -/

/-- The constant-`1` circuit: weight `1` for every vertex class the fold keeps. -/
noncomputable def sigmaVConstOne : AlgCircuit (AdjoinRoot q) 1 := AlgCircuit.const 1

@[simp] theorem sigmaVConstOne_size : (sigmaVConstOne (q := q)).size = 1 := rfl

@[simp] theorem sigmaVConstOne_eval (x : AdjoinRoot q) :
    (sigmaVConstOne (q := q)).eval (fun _ => x) = 1 := rfl

/-- The generic-layer factor: `1` on generic layers, `0` elsewhere. -/
noncomputable def sigmaVFactorGeneric (t : ℕ) :
    Fin ((t + 3) ^ 2) → Bool → AlgCircuit (AdjoinRoot q) 1 :=
  fun L _ => if isGenericLayer t L then sigmaVConstOne else AlgCircuit.const 0

@[simp] theorem sigmaVFactorGeneric_size (t : ℕ) (L : Fin ((t + 3) ^ 2)) (b : Bool) :
    (sigmaVFactorGeneric (q := q) t L b).size = 1 := by
  unfold sigmaVFactorGeneric; split <;> rfl

theorem sigmaVFactorGeneric_eval (t : ℕ) (L : Fin ((t + 3) ^ 2)) (b : Bool) (x : AdjoinRoot q) :
    (sigmaVFactorGeneric (q := q) t L b).eval (fun _ => x) = if isGenericLayer t L then 1 else 0 := by
  unfold sigmaVFactorGeneric; split <;> simp [AlgCircuit.eval]

/-- The `Family2`-node factor: `1` everywhere except the `(false, true, false)` `(b1, b2, b3)`
pattern, where it is `0` — see `family2_dispatch_eq` for why this avoids double-counting. -/
noncomputable def sigmaVFactorFamily2Node : Bool → Bool → Bool → Bool → AlgCircuit (AdjoinRoot q) 1 :=
  fun _ b1 b2 b3 => if b1 = false ∧ b2 = true ∧ b3 = false then AlgCircuit.const 0 else sigmaVConstOne

@[simp] theorem sigmaVFactorFamily2Node_size (b0 b1 b2 b3 : Bool) :
    (sigmaVFactorFamily2Node (q := q) b0 b1 b2 b3).size = 1 := by
  unfold sigmaVFactorFamily2Node; split <;> rfl

theorem sigmaVFactorFamily2Node_eval (b0 b1 b2 b3 : Bool) (x : AdjoinRoot q) :
    (sigmaVFactorFamily2Node (q := q) b0 b1 b2 b3).eval (fun _ => x) =
      if b1 = false ∧ b2 = true ∧ b3 = false then 0 else 1 := by
  unfold sigmaVFactorFamily2Node; split <;> simp [AlgCircuit.eval]

/-- The node-special-layer factor, constant `1`. This and the factors of the other families
(`sigmaVFactorFamily1`, `sigmaVFactorFamily2Res`, `sigmaVFactorFamily3Root`,
`sigmaVFactorFamily3Other`) are named definitions rather than inline `fun`s so the same
symbol appears verbatim in `sigmaV_nodalPolynomial_circuit_exists`'s statement and in its proof's
call to the six-family fold — an inline `fun`, substituted into the fold's own `Finset.sup (fun i
=> (factor i…).size)` shape, leaves an unreduced beta-redex that makes the final `refine`'s defeq
check re-unfold the whole (very large) `family2FoldSizeBound` term. -/
noncomputable def sigmaVFactorNodeSpecial (t : ℕ) :
    {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L} → Bool → Bool → Bool → Bool →
      AlgCircuit (AdjoinRoot q) 1 :=
  fun _ _ _ _ _ => sigmaVConstOne

/-- The `Family1` factor, constant `1`. -/
noncomputable def sigmaVFactorFamily1 (t : ℕ) :
    {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L} → Bool → AlgCircuit (AdjoinRoot q) 1 :=
  fun _ _ => sigmaVConstOne

/-- The `Family2` residual-class factor, constant `1`. -/
noncomputable def sigmaVFactorFamily2Res : Bool → Bool → AlgCircuit (AdjoinRoot q) 1 :=
  fun _ _ => sigmaVConstOne

/-- The `Family3Root` factor, constant `1`. -/
noncomputable def sigmaVFactorFamily3Root : Fin 4 → Bool → AlgCircuit (AdjoinRoot q) 1 :=
  fun _ _ => sigmaVConstOne

@[simp] theorem sigmaVFactorNodeSpecial_size (t : ℕ)
    (L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}) (b0 b1 b2 b3 : Bool) :
    (sigmaVFactorNodeSpecial (q := q) t L b0 b1 b2 b3).size = 1 := rfl

@[simp] theorem sigmaVFactorFamily1_size (t : ℕ)
    (L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}) (b : Bool) :
    (sigmaVFactorFamily1 (q := q) t L b).size = 1 := rfl

@[simp] theorem sigmaVFactorFamily2Res_size (b0 bK : Bool) :
    (sigmaVFactorFamily2Res (q := q) b0 bK).size = 1 := rfl

@[simp] theorem sigmaVFactorFamily3Root_size (r : Fin 4) (bFlip : Bool) :
    (sigmaVFactorFamily3Root (q := q) r bFlip).size = 1 := rfl

/-- The `Family3Other` factor, constant `1`. -/
noncomputable def sigmaVFactorFamily3Other (t : ℕ) :
    {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L} → Bool → Bool →
      AlgCircuit (AdjoinRoot q) 1 :=
  fun _ _ _ => sigmaVConstOne

@[simp] theorem sigmaVFactorFamily3Other_size (t : ℕ)
    (L : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L}) (bFlip bZ : Bool) :
    (sigmaVFactorFamily3Other (q := q) t L bFlip bZ).size = 1 := rfl

set_option maxHeartbeats 1000000 in
/-- **One circuit for the whole, unweighted `Σ_v`.** Instantiating
`genericNodeSpecialFamily1Family2Family3RootFamily3Other_circuit_exists`'s six free "local factor"
parameters to `sigmaVFactorGeneric`/`sigmaVConstOne`/`sigmaVFactorFamily2Node` (as appropriate) and
combining the result with `sum_univ_eq_sum_sixFamilyClasses` (using
`Finset.sum_filter`/`Finset.sum_subtype` for the generic/subtype-indexed families,
`filter_isFamily2Layer_eq_singleton`/`filter_isFamily3RootLayer_eq_singleton` for the two
fixed-witness families, and `family2_dispatch_eq` for `Family2`) turns the six-family fold into a
circuit for the literal, unweighted `Σ_v` sum of `nodalPolynomial` evaluations. -/
theorem sigmaV_nodalPolynomial_circuit_exists
    (hS : S.Monic) (hSdeg : S.natDegree = s) (hs : 0 < s) (hq : q.Monic)
    (hqdeg : s + (t + 3) < q.natDegree) (hcarrier : s + (t + 3) + 1 ≤ carrierDim)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin carrierDim => (AdjoinRoot.root q) ^ i.val))
    (hcGeneric : genericHyp t s carrierDim S q)
    (hcNodeSpecial : nodeSpecialHyp t s carrierDim S q)
    (hcFamily1 : family1Hyp t s carrierDim S q)
    (ht : 1 ≤ t) (L2 : Fin ((t + 3) ^ 2)) (hL2 : isFamily2Layer t L2)
    (hcFamily2Node : family2NodeHyp t s carrierDim S q ht L2)
    (hcFamily2ResT : family2ResTHyp t s carrierDim S q L2)
    (hcFamily2ResF : family2ResFHyp t s carrierDim S q L2)
    (L3 : Fin ((t + 3) ^ 2)) (hL3 : isFamily3RootLayer t L3)
    (hc0 : family3Root0Hyp t s carrierDim S q L3)
    (hc1F : family3Root1FHyp t s carrierDim S q L3)
    (hc2T : family3Root2THyp t s carrierDim S q L3)
    (hc2F : family3Root2FHyp t s carrierDim S q L3)
    (hc3A : family3Root3AHyp t s carrierDim S q L3)
    (hc3B : family3Root3BHyp t s carrierDim S q L3)
    (hcOtherT : family3OtherTHyp t s carrierDim S q)
    (hcOtherF : family3OtherFHyp t s carrierDim S q) :
    ∃ C : AlgCircuit (AdjoinRoot q) 1,
      C.size ≤
        (family2FoldSizeBound t carrierDim (sigmaVFactorGeneric (q := q) t)
            (sigmaVFactorNodeSpecial (q := q) t) (sigmaVFactorFamily1 (q := q) t)
            (sigmaVFactorFamily2Node (q := q)) (sigmaVFactorFamily2Res (q := q)) +
          (8 * (((Finset.univ : Finset (Fin 4 × Bool)).sup
                (fun i => (sigmaVFactorFamily3Root (q := q) i.1 i.2).size) +
              (max (2 * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + 1)
                ((t - 1) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t - 1) + 1))
              + 1) + 1) + 1) + 1) +
        (((t + 2) * 4) * (((Finset.univ : Finset ({L : Fin ((t + 3) ^ 2) //
                isFamily3OtherLayer t L} × Bool × Bool)).sup
              (fun i => (sigmaVFactorFamily3Other (q := q) t i.1 i.2.1 i.2.2).size) +
            ((t + 2) * (7 * (t + 3) + 4 * carrierDim ^ 2 + 4 * carrierDim + 2) + (t + 2) + 1) + 1)
            + 1) + 1) + 1 ∧
      ∀ x : AdjoinRoot q, C.eval (fun _ => x) =
        ∑ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
          (nodalPolynomial (binarySpanFinset (fun n => (AdjoinRoot.root q) ^ n) carrierDim)
            (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
              S q v)).eval x := by
  obtain ⟨C, hCsize, hCeval⟩ :=
    genericNodeSpecialFamily1Family2Family3RootFamily3Other_circuit_exists t hS hSdeg hs hq hqdeg
      hcarrier hli hcGeneric (sigmaVFactorGeneric (q := q) t) hcNodeSpecial
      (sigmaVFactorNodeSpecial (q := q) t) hcFamily1 (sigmaVFactorFamily1 (q := q) t) ht L2 hL2
      hcFamily2Node (sigmaVFactorFamily2Node (q := q)) hcFamily2ResT hcFamily2ResF
      (sigmaVFactorFamily2Res (q := q)) L3 hc0 hc1F hc2T hc2F hc3A hc3B
      (sigmaVFactorFamily3Root (q := q)) hcOtherT hcOtherF (sigmaVFactorFamily3Other (q := q) t)
  refine ⟨C, hCsize, fun x => ?_⟩
  rw [hCeval x]
  unfold family2FoldEval
  simp only [sigmaVFactorNodeSpecial, sigmaVFactorFamily1, sigmaVFactorFamily2Res,
    sigmaVFactorFamily3Root, sigmaVFactorFamily3Other, sigmaVConstOne_eval,
    sigmaVFactorGeneric_eval, sigmaVFactorFamily2Node_eval, Polynomial.eval_finsetSum,
    ite_mul, one_mul, zero_mul]
  set g : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → AdjoinRoot q :=
    fun v => Polynomial.eval x (nodalPolynomial (binarySpanFinset (fun n => AdjoinRoot.root q ^ n)
      carrierDim) (FixedAffineEmbedding.vertexEmbed (s := s) (frame := concreteFrame ((t + 3) ^ 2))
      S q v)) with hg
  have flatten4 : ∀ F : Bool × Bool × Bool × Bool → AdjoinRoot q,
      ∑ p : Bool × Bool × Bool × Bool, F p =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, F (b0, b1, b2, b3) :=
    fun F => by simp [Fintype.sum_prod_type]
  have flatten2Fin4 : ∀ F : Fin 4 × Bool → AdjoinRoot q,
      ∑ p : Fin 4 × Bool, F p = ∑ r : Fin 4, ∑ bFlip : Bool, F (r, bFlip) :=
    fun F => Fintype.sum_prod_type F
  have flatten2Bool : ∀ F : Bool × Bool → AdjoinRoot q,
      ∑ p : Bool × Bool, F p = ∑ b1 : Bool, ∑ b2 : Bool, F (b1, b2) :=
    fun F => Fintype.sum_prod_type F
  have hT1 : (∑ L : Fin ((t + 3) ^ 2), ∑ b : Bool,
      if isGenericLayer t L then (∑ i ∈ genericClassOf t L b, g i) else 0) =
      ∑ L ∈ Finset.univ.filter (isGenericLayer t), ∑ b : Bool, ∑ i ∈ genericClassOf t L b, g i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun L _ => by split_ifs <;> simp)
  have hT2 : (∑ L : {L : Fin ((t + 3) ^ 2) // isNodeSpecialLayer t L}, ∑ b0 : Bool, ∑ b1 : Bool,
      ∑ b2 : Bool, ∑ b3 : Bool, ∑ i ∈ nodeClassOf t L.1 b0 b1 b2 b3, g i) =
      ∑ L ∈ Finset.univ.filter (isNodeSpecialLayer t), ∑ p : Bool × Bool × Bool × Bool,
        ∑ i ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2, g i := by
    rw [Finset.sum_subtype (p := isNodeSpecialLayer t) (Finset.univ.filter (isNodeSpecialLayer t))
        (fun L => by simp)
        (fun L => ∑ p : Bool × Bool × Bool × Bool, ∑ i ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2,
          g i)]
    exact Finset.sum_congr rfl (fun L _ =>
      (flatten4 (fun p => ∑ i ∈ nodeClassOf t L.1 p.1 p.2.1 p.2.2.1 p.2.2.2, g i)).symm)
  have hT3 : (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily1Layer t L}, ∑ b : Bool,
      ∑ i ∈ genericClassOf t L.1 b, g i) =
      ∑ L ∈ Finset.univ.filter (isFamily1Layer t), ∑ b : Bool, ∑ i ∈ genericClassOf t L b, g i :=
    (Finset.sum_subtype (Finset.univ.filter (isFamily1Layer t)) (fun L => by simp)
      (fun L => ∑ b : Bool, ∑ i ∈ genericClassOf t L b, g i)).symm
  have hT4T5 : (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        (if b1 = false ∧ b2 = true ∧ b3 = false then (0 : AdjoinRoot q)
          else ∑ i ∈ nodeClassOf t L2 b0 b1 b2 b3, g i)) +
      (∑ b0 : Bool, ∑ bK : Bool, ∑ i ∈ family2ResidualClassOf t L2 b0 bK, g i) =
      ∑ L ∈ Finset.univ.filter (isFamily2Layer t), ∑ p : Bool × Bool × Bool × Bool,
        ∑ i ∈ nodeClassOf t L p.1 p.2.1 p.2.2.1 p.2.2.2, g i := by
    rw [filter_isFamily2Layer_eq_singleton t L2 hL2, Finset.sum_singleton,
      flatten4 (fun p => ∑ i ∈ nodeClassOf t L2 p.1 p.2.1 p.2.2.1 p.2.2.2, g i)]
    exact family2_dispatch_eq t L2 hL2 ht g
  have hT6 : (∑ r : Fin 4, ∑ bFlip : Bool, ∑ i ∈ family3RootClassOf t L3 r bFlip, g i) =
      ∑ L ∈ Finset.univ.filter (isFamily3RootLayer t), ∑ p : Fin 4 × Bool,
        ∑ i ∈ family3RootClassOf t L p.1 p.2, g i := by
    rw [filter_isFamily3RootLayer_eq_singleton t L3 hL3, Finset.sum_singleton,
      flatten2Fin4 (fun p => ∑ i ∈ family3RootClassOf t L3 p.1 p.2, g i)]
  have hT7 : (∑ L : {L : Fin ((t + 3) ^ 2) // isFamily3OtherLayer t L}, ∑ bFlip : Bool,
      ∑ bZ : Bool, ∑ i ∈ family3OtherClassOf t L.1 bFlip bZ, g i) =
      ∑ L ∈ Finset.univ.filter (isFamily3OtherLayer t), ∑ p : Bool × Bool,
        ∑ i ∈ family3OtherClassOf t L p.1 p.2, g i := by
    rw [Finset.sum_subtype (p := isFamily3OtherLayer t) (Finset.univ.filter (isFamily3OtherLayer t))
        (fun L => by simp)
        (fun L => ∑ p : Bool × Bool, ∑ i ∈ family3OtherClassOf t L p.1 p.2, g i)]
    exact Finset.sum_congr rfl (fun L _ =>
      (flatten2Bool (fun p => ∑ i ∈ family3OtherClassOf t L.1 p.1 p.2, g i)).symm)
  rw [sum_univ_eq_sum_sixFamilyClasses t g, hT1, hT2, hT3, hT6, hT7, ← hT4T5]
  abel

end SigmaVCombination

end
end
end PCP.BGHSV05
