import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.OfFn
import PCP.DinurReingold.Codes.Tanner

/-!
# Fiber-separated simplification of a graph power

Let `G` be a `D`-regular undirected graph whose normalized adjacency operator is
presented by permutations, `P_G = (1/D) ∑_{s ∈ S} U_s`, where `S` carries a
fixed-point-free involution `s ↦ s⁻¹` with `U_{s⁻¹} = (U_s)⁻¹`.  Fix an **odd**
`t` and let `W = S^t` be the set of words of length `t`, so that
`(1/|W|) ∑_{w ∈ W} U_w = P_G^t` is the ordinary `t`-step *multigraph* power.
That multigraph is usually neither loop-free nor free of parallel edges.

The construction formalized here repairs this by attaching a **fiber**: an
abelian group `Fib` (in the intended instantiation, the additive group of a
finite field `F_q` with `|W| ∣ q - 1`) together with a partition of
`Fib \ {0}` into `|W|` blocks `C_w`, one per word, which is *equivariant* for
the two natural free involutions: `C_{w⁻¹} = -C_w`.  The new graph lives on
`V × Fib` with

`(v, a) ~ (U_w v, a + h)`  for `w ∈ W`, `h ∈ C_w`.

Because every `h` is nonzero there are no loops, and because the `C_w` partition
`Fib \ {0}` the second coordinate of a neighbour determines the pair `(w, h)`
uniquely: distinct `(w, h)` give distinct neighbours, so the multigraph collapse
to a simple graph loses nothing, and every vertex has exactly `|Fib| - 1`
neighbours.

## Main contents

* `exists_equiv_comm_of_free_involutions` — a standalone combinatorial fact:
  two finite types of equal cardinality carrying fixed-point-free involutions
  admit an equivariant bijection.  (Proved by splitting each type into two
  copies of a set of orbit representatives.)
* `PermPresentation` — a presentation of the base graph by permutations `(V, S, inv, U)`.
* `wordInv`, `wordPerm` — the involution `w ↦ w⁻¹` on words and the associated
  permutation `U_w`, with `wordInv_involutive`, `wordInv_ne_self` (needs
  `Odd t`) and `wordPerm_wordInv : U_{w⁻¹} = (U_w)⁻¹`.
* `NegPartition` — the "coset system" (a partition of `Fib \ {0}` freely
  permuted by negation); for `Fib = F_q` it comes from the cosets of the subgroup
  of `F_q^×` of odd order `d` (`PCP.DinurReingold.FiberPower.NegPartition`).
* `FiberLabel` — the labelling `C : W → Finset Fib` derived from a
  `NegPartition` by `exists_fiberLabel`.
* `fiberGraph` — the resulting `SimpleGraph (V × Fib)`, with
  `fiberGraph_adj_injective` (no parallel edges), `card_neighbors`
  (exact `|Fib| - 1` regularity) and loop-freeness/symmetry built into
  `SimpleGraph`.
* `toRegularGraph`, `fiberGraphRegular` — any regular simple graph on a finite
  vertex type, in particular `fiberGraph`, as an edge-indexed
  `TannerCode.RegularGraph`.

Nothing here uses the arithmetic of finite fields; the whole file is finite
permutation/partition combinatorics.  The inputs are a
`PermPresentation` of the lifted Margulis–Gabber–Galil graph
(`PCP.DinurReingold.MGG.PermPresentation`) and a `NegPartition` from the multiplicative cosets
of `F_q^×` (`PCP.DinurReingold.FiberPower.NegPartition`); `PCP.DinurReingold.Codes.Assembly`
combines them.
-/

namespace PCP.DinurReingold
section
namespace FiberSeparatedPower

open Finset

noncomputable section

/-! ## Equivariant bijections between free involutions

A *free involution* on a type `A` is an involutive `f : A → A` without fixed
points.  Such an `f` splits `A` into two-element orbits, so `A` is (non
canonically) `P ⊕ P` with `f` acting as `Sum.swap`.  Consequently two finite
types of equal cardinality with free involutions admit an equivariant
bijection, obtained by matching orbit representatives. -/

section FreeInvolution

/-- Splitting of a finite type with a fixed-point-free involution into two
copies of the "positive half" `{a // a < f a}` (for an arbitrary linear order
placed on `A`), with `f` acting as `Sum.swap`. -/
theorem exists_equiv_sum_of_free_involution {A : Type u} [Fintype A] [DecidableEq A]
    {f : A → A} (hf : Function.Involutive f) (hfree : ∀ a, f a ≠ a) :
    ∃ (P : Type u) (_ : Fintype P) (e : A ≃ (P ⊕ P)), ∀ a, e (f a) = Sum.swap (e a) := by
  classical
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Equiv.injective _)
  have key : ∀ a : A, ¬ (a < f a) → f a < f (f a) := by
    intro a ha
    rw [hf a]
    exact lt_of_le_of_ne (not_lt.mp ha) (hfree a)
  have hnot : ∀ a : A, a < f a → ¬ (f a < f (f a)) := by
    intro a ha
    rw [hf a]
    exact not_lt.mpr ha.le
  refine ⟨{a : A // a < f a}, inferInstance,
    Equiv.ofBijective
      (fun a => if h : a < f a then Sum.inl ⟨a, h⟩ else Sum.inr ⟨f a, key a h⟩) ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    simp only at hab
    split_ifs at hab with h1 h2 h2 <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hab <;>
      first
        | exact hab
        | exact hf.injective hab
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨a, by simp only; rw [dite_eq_left ha]⟩
    · refine ⟨f a, ?_⟩
      simp only
      rw [dite_eq_right (hnot a ha)]
      exact congrArg Sum.inr (Subtype.ext (hf a))
  · intro a
    simp only [Equiv.ofBijective, Equiv.coe_fn_mk]
    split_ifs with h1 h2 h3
    · exact absurd h1 (hnot a h2)
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (hf a))
    · exact absurd (key a h3) h1

/-- **Equivariant matching of two free involutions.**  If `A` and `B` are finite
types of the same cardinality, `f` is a fixed-point-free involution of `A` and
`g` one of `B`, then there is a bijection `e : A ≃ B` intertwining them:
`e (f a) = g (e a)`.  (Both types consist of `|A|/2` two-element orbits; match
orbit representatives arbitrarily and extend equivariantly.) -/
theorem exists_equiv_comm_of_free_involutions {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {f : A → A} {g : B → B}
    (hf : Function.Involutive f) (hfree : ∀ a, f a ≠ a)
    (hg : Function.Involutive g) (hgfree : ∀ b, g b ≠ b)
    (hcard : Fintype.card A = Fintype.card B) :
    ∃ e : A ≃ B, ∀ a, e (f a) = g (e a) := by
  classical
  obtain ⟨P, hP, eA, heA⟩ := exists_equiv_sum_of_free_involution hf hfree
  obtain ⟨Q, hQ, eB, heB⟩ := exists_equiv_sum_of_free_involution hg hgfree
  have hcardP : Fintype.card P = Fintype.card Q := by
    have h1 : Fintype.card A = 2 * Fintype.card P := by
      rw [Fintype.card_congr eA, Fintype.card_sum]; ring
    have h2 : Fintype.card B = 2 * Fintype.card Q := by
      rw [Fintype.card_congr eB, Fintype.card_sum]; ring
    omega
  obtain ⟨u⟩ : Nonempty (P ≃ Q) := ⟨Fintype.equivOfCardEq hcardP⟩
  refine ⟨eA.trans ((Equiv.sumCongr u u).trans eB.symm), fun a => ?_⟩
  simp only [Equiv.trans_apply, heA]
  have : ∀ x : P ⊕ P, (Equiv.sumCongr u u) (Sum.swap x) = Sum.swap ((Equiv.sumCongr u u) x) := by
    rintro (x | x) <;> rfl
  rw [this]
  have hswap : ∀ y : Q ⊕ Q, eB.symm (Sum.swap y) = g (eB.symm y) := by
    intro y
    have := heB (eB.symm y)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, Equiv.symm_apply_apply]
  exact hswap _

end FreeInvolution

/-! ## The permutation presentation -/

/-- A permutation presentation of the base graph: a generator set `S` with a
fixed-point-free involution `inv` and permutations `U s` of the vertex set `V`
satisfying `U (inv s) = (U s)⁻¹`.  The `D`-regular graph being presented is the
one with normalized adjacency `(1/|S|) ∑_{s} U_s`; only the permutation data is
needed for the construction below. -/
structure PermPresentation (V S : Type*) where
  /-- The fixed-point-free involution `s ↦ s⁻¹` on generators. -/
  inv : S → S
  /-- `inv` is an involution. -/
  inv_involutive : Function.Involutive inv
  /-- No generator is its own inverse. -/
  inv_ne_self : ∀ s, inv s ≠ s
  /-- The permutation attached to a generator. -/
  U : S → Equiv.Perm V
  /-- Inverting a generator inverts its permutation. -/
  U_inv : ∀ s, U (inv s) = (U s)⁻¹

variable {V S : Type*}

/-! ## Words and the induced free involution -/

/-- Words of length `t` in the generators: the index set of the `t`-step
multigraph power, of cardinality `K = D^t`. -/
abbrev Word (S : Type*) (t : ℕ) := Fin t → S

/-- Reversal of `List.ofFn`. -/
theorem ofFn_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    simp only [List.length_ofFn] at h1 h2
    omega

/-- The word inverse `w⁻¹ = (s_t⁻¹, …, s_1⁻¹)`: reverse the word and invert each
letter. -/
def wordInv (P : PermPresentation V S) {t : ℕ} (w : Word S t) : Word S t :=
  fun i => P.inv (w i.rev)

/-- The permutation `U_w` attached to a word, `U_w = U_{s_1} * ⋯ * U_{s_t}`
(the rightmost letter acts first; the opposite convention just renames `w` by
its reversal and changes nothing below). -/
def wordPerm (P : PermPresentation V S) {t : ℕ} (w : Word S t) : Equiv.Perm V :=
  (List.ofFn fun i => P.U (w i)).prod

variable (P : PermPresentation V S)

theorem wordInv_involutive {t : ℕ} : Function.Involutive (wordInv P (t := t)) := by
  intro w
  funext i
  simp only [wordInv, Fin.rev_rev]
  exact P.inv_involutive _

/-- **Freeness of the word involution.**  For odd `t` no word equals its own
inverse: the middle letter (index `(t-1)/2`, fixed by reversal) would have to be
its own inverse in `S`. -/
theorem wordInv_ne_self {t : ℕ} (ht : Odd t) (w : Word S t) : wordInv P w ≠ w := by
  obtain ⟨k, hk⟩ := ht
  intro hEq
  have hklt : k < t := by omega
  have hrev : (⟨k, hklt⟩ : Fin t).rev = ⟨k, hklt⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  have h := congrFun hEq ⟨k, hklt⟩
  rw [wordInv, hrev] at h
  exact P.inv_ne_self _ h

/-- `U_{w⁻¹} = (U_w)⁻¹`: the word involution inverts the associated
permutation. -/
theorem wordPerm_wordInv {t : ℕ} (w : Word S t) :
    wordPerm P (wordInv P w) = (wordPerm P w)⁻¹ := by
  rw [wordPerm, wordPerm, List.prod_inv_reverse, List.map_ofFn, ← ofFn_rev]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [wordInv, Function.comp_apply, P.U_inv]

theorem wordPerm_wordInv_apply {t : ℕ} (w : Word S t) (v : V) :
    wordPerm P (wordInv P w) (wordPerm P w v) = v := by
  rw [wordPerm_wordInv]
  exact Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## The fiber labelling -/

variable (Fib : Type*)

/-- **The coset system.**  A partition of `Fib \ {0}` into blocks indexed by
`Cos`, freely permuted by negation.  In the intended instantiation `Fib = F_q`,
`Cos` is the set of multiplicative cosets of the unique subgroup `H ≤ F_q^×` of
order `d = (q-1)/K`, and `negIdx` is `C ↦ -C`, which is fixed-point free because
`d` is odd and `q` is odd (so `-1 ∉ H`); that instance is
`FiberNegPartition.cosetNegPartition`. -/
structure NegPartition [Fintype Fib] [DecidableEq Fib] [AddCommGroup Fib] (Cos : Type*) where
  /-- The block attached to an index. -/
  part : Cos → Finset Fib
  /-- Blocks avoid `0`. -/
  ne_zero : ∀ {c : Cos} {h : Fib}, h ∈ part c → h ≠ 0
  /-- The blocks partition the nonzero elements. -/
  existsUnique_mem : ∀ h : Fib, h ≠ 0 → ∃! c : Cos, h ∈ part c
  /-- The index-level negation. -/
  negIdx : Cos → Cos
  /-- `negIdx` is an involution. -/
  negIdx_involutive : Function.Involutive negIdx
  /-- `negIdx` has no fixed point. -/
  negIdx_ne_self : ∀ c, negIdx c ≠ c
  /-- `negIdx` implements negation of blocks. -/
  part_negIdx : ∀ c, part (negIdx c) = (part c).image (fun h => -h)

/-- The labelling of *words* by blocks of `Fib \ {0}`, equivariant for the word
involution and negation.  This is the datum `w ↦ C_w` of the construction. -/
structure FiberLabel [Fintype Fib] [DecidableEq Fib] [AddCommGroup Fib]
    (W : Type*) (winv : W → W) where
  /-- The block of fiber increments attached to a word. -/
  C : W → Finset Fib
  /-- Increments are nonzero (this is what rules out self-loops). -/
  ne_zero : ∀ {w : W} {h : Fib}, h ∈ C w → h ≠ 0
  /-- The blocks partition the nonzero increments (this is what rules out
  parallel edges and pins the degree to `|Fib| - 1`). -/
  existsUnique_mem : ∀ h : Fib, h ≠ 0 → ∃! w : W, h ∈ C w
  /-- Equivariance `C_{w⁻¹} = -C_w` (this is what makes the edge relation
  symmetric). -/
  C_winv : ∀ w, C (winv w) = (C w).image (fun h => -h)

variable {Fib}

variable [Fintype Fib] [DecidableEq Fib] [AddCommGroup Fib]

/-- **Existence of the fiber labelling.**  Given the coset system as input, an
equivariant labelling of the (odd-length) words exists as soon as the number of
words matches the number of blocks: both index sets carry free involutions, so
`exists_equiv_comm_of_free_involutions` matches them. -/
theorem exists_fiberLabel [Fintype S] [DecidableEq S] {t : ℕ} (ht : Odd t)
    {Cos : Type*} [Fintype Cos] [DecidableEq Cos] (N : NegPartition Fib Cos)
    (hcard : Fintype.card (Word S t) = Fintype.card Cos) :
    Nonempty (FiberLabel Fib (Word S t) (wordInv P)) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_comm_of_free_involutions (A := Word S t) (B := Cos)
    (wordInv_involutive P) (wordInv_ne_self P ht) N.negIdx_involutive N.negIdx_ne_self hcard
  refine ⟨{ C := fun w => N.part (e w)
            ne_zero := fun hh => N.ne_zero hh
            existsUnique_mem := ?_
            C_winv := ?_ }⟩
  · intro h hh
    obtain ⟨c, hc, hc'⟩ := N.existsUnique_mem h hh
    refine ⟨e.symm c, by simpa using hc, fun w hw => ?_⟩
    have := hc' (e w) hw
    rw [← this, Equiv.symm_apply_apply]
  · intro w
    rw [he w, N.part_negIdx]

/-! ## The fiber-separated graph -/

variable {P}
variable {t : ℕ} (L : FiberLabel Fib (Word S t) (wordInv P))

/-- The fiber-separated `t`-th power: vertices `V × Fib`, with
`(v, a) ~ (U_w v, a + h)` for every word `w` and every increment `h ∈ C_w`.
Loop-freeness is immediate (increments are nonzero) and symmetry comes from the
equivariance `C_{w⁻¹} = -C_w` together with `U_{w⁻¹} = (U_w)⁻¹`. -/
def fiberGraph : SimpleGraph (V × Fib) where
  Adj x y := ∃ w : Word S t, ∃ h ∈ L.C w, y = (wordPerm P w x.1, x.2 + h)
  symm := ⟨by
    rintro x y ⟨w, h, hh, rfl⟩
    refine ⟨wordInv P w, -h, ?_, ?_⟩
    · rw [L.C_winv w]
      exact Finset.mem_image_of_mem _ hh
    · have h1 : wordPerm P (wordInv P w) (wordPerm P w x.1) = x.1 :=
        wordPerm_wordInv_apply P w x.1
      simp only [h1, add_neg_cancel_right]⟩
  loopless := ⟨by
    rintro x ⟨w, h, hh, hx⟩
    have hx2 : x.2 = x.2 + h := congrArg Prod.snd hx
    exact L.ne_zero hh (by simpa using hx2.symm)⟩

theorem fiberGraph_adj_iff {x y : V × Fib} :
    (fiberGraph L).Adj x y ↔ ∃ w : Word S t, ∃ h ∈ L.C w, y = (wordPerm P w x.1, x.2 + h) :=
  Iff.rfl

/-! ### Simplicity and exact regularity

The two facts that make the construction work: an edge out of `x` determines the
pair `(w, h)` that produced it (so the `K` parallel classes of the multigraph
power become `K` *distinct* simple edges), and every nonzero fiber increment
occurs, so each vertex has exactly `|Fib| - 1` neighbours. -/

/-- The increment `h` and word `w` producing an edge are recoverable from its
endpoints: `h = y₂ - x₂` and `y₁ = U_w x₁`. -/
theorem exists_word_of_adj {x y : V × Fib} (hxy : (fiberGraph L).Adj x y) :
    ∃ w : Word S t, y.2 - x.2 ∈ L.C w ∧ y.1 = wordPerm P w x.1 := by
  obtain ⟨w, h, hh, rfl⟩ := hxy
  exact ⟨w, by simpa using hh, rfl⟩

/-- **No parallel edges.**  Two pairs `(w, h)`, `(w', h')` producing the same
neighbour of `x` are equal: the increment `h` is determined by the endpoint, and
the word `w` is then determined by `h` because the blocks `C_w` partition the
nonzero increments. -/
theorem word_incr_injective (x : V × Fib) {w w' : Word S t} {h h' : Fib}
    (hh : h ∈ L.C w) (hh' : h' ∈ L.C w')
    (heq : ((wordPerm P w x.1, x.2 + h) : V × Fib) = (wordPerm P w' x.1, x.2 + h')) :
    w = w' ∧ h = h' := by
  have h2 : x.2 + h = x.2 + h' := congrArg Prod.snd heq
  have hhh : h = h' := add_left_cancel h2
  subst hhh
  obtain ⟨w0, -, huniq⟩ := L.existsUnique_mem h (L.ne_zero hh)
  exact ⟨(huniq w hh).trans (huniq w' hh').symm, rfl⟩

/-- The neighbours of a vertex are in bijection with the nonzero fiber
increments: `y ↦ y₂ - x₂`. -/
theorem neighbor_equiv_bijective (x : V × Fib) :
    Function.Bijective
      (fun y : {y : V × Fib // (fiberGraph L).Adj x y} =>
        (⟨y.1.2 - x.2, L.ne_zero (exists_word_of_adj L y.2).choose_spec.1⟩ :
          {h : Fib // h ≠ 0})) := by
  constructor
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    have hsub : y.2 - x.2 = y'.2 - x.2 := congrArg Subtype.val hyy
    obtain ⟨w, hw, hw1⟩ := exists_word_of_adj L hy
    obtain ⟨w', hw', hw1'⟩ := exists_word_of_adj L hy'
    rw [hsub] at hw
    obtain ⟨w0, -, huniq⟩ := L.existsUnique_mem _ (L.ne_zero hw)
    have hww : w = w' := (huniq w hw).trans (huniq w' hw').symm
    have h2 : y.2 = y'.2 := by
      simpa using congrArg (fun z => z + x.2) hsub
    exact Subtype.ext (Prod.ext (by rw [hw1, hww, hw1']) h2)
  · rintro ⟨h, hh⟩
    obtain ⟨w, hw, -⟩ := L.existsUnique_mem h hh
    refine ⟨⟨(wordPerm P w x.1, x.2 + h), ⟨w, h, hw, rfl⟩⟩, ?_⟩
    exact Subtype.ext (by simp)

/-- **Exact `|Fib| - 1` regularity.**  (With `Fib = F_q` this is `q - 1` regularity.) -/
theorem card_neighbors (x : V × Fib) :
    Nat.card {y : V × Fib // (fiberGraph L).Adj x y} = Fintype.card Fib - 1 := by
  rw [Nat.card_eq_of_bijective _ (neighbor_equiv_bijective L x)]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- The degree form of `card_neighbors`. -/
theorem degree_fiberGraph [Fintype V] [DecidableEq V] [DecidableRel (fiberGraph L).Adj]
    (x : V × Fib) : (fiberGraph L).degree x = Fintype.card Fib - 1 := by
  rw [← card_neighbors L x, Nat.card_eq_fintype_card, ← SimpleGraph.card_neighborSet_eq_degree]
  rfl

/-- The blocks `C_w` partition the `|Fib| - 1` nonzero increments; in particular
the `K = D^t` words of the multigraph power carry `|Fib| - 1` labels in total.
(With `Fib = F_q` and `|C_w| = d = (q-1)/K` this is `K · d = q - 1`.) -/
theorem sum_card_C [Fintype S] [DecidableEq S] :
    ∑ w : Word S t, (L.C w).card = Fintype.card Fib - 1 := by
  classical
  have hdisj : ∀ w ∈ (Finset.univ : Finset (Word S t)), ∀ w' ∈ (Finset.univ : Finset (Word S t)),
      w ≠ w' → Disjoint (L.C w) (L.C w') := by
    intro w _ w' _ hne
    rw [Finset.disjoint_left]
    intro h hw hw'
    obtain ⟨w0, -, huniq⟩ := L.existsUnique_mem h (L.ne_zero hw)
    exact hne ((huniq w hw).trans (huniq w' hw').symm)
  have hcover : (Finset.univ : Finset (Word S t)).biUnion L.C
      = (Finset.univ : Finset Fib).erase 0 := by
    ext h
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
    constructor
    · rintro ⟨w, hw⟩
      exact L.ne_zero hw
    · intro h0
      obtain ⟨w, hw, -⟩ := L.existsUnique_mem h h0
      exact ⟨w, hw⟩
  rw [← Finset.card_biUnion hdisj, hcover,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-! ## Conversion to `RegularGraph`

`PCP.DinurReingold.TannerCode.RegularGraph V E D` is the edge-indexed, ordered-incidence
presentation used by the Tanner-code infrastructure.  Any `D`-regular simple
graph on a finite vertex type can be presented that way: orient each edge by an
arbitrary injective indexing of the vertices, and enumerate the edges at a
vertex through its neighbours.  This part is generic — it knows nothing about
the fiber construction — and is applied to `fiberGraph` at the end. -/

section ToRegularGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- An arbitrary but fixed injective indexing of the vertices, used only to
orient edges. -/
def vertexIndex (v : W) : ℕ := ((Fintype.equivFin W) v : ℕ)

omit [DecidableEq W] in
theorem vertexIndex_injective : Function.Injective (vertexIndex (W := W)) := fun _ _ hab =>
  (Fintype.equivFin W).injective (Fin.ext hab)

variable (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Edge index type: adjacent ordered pairs, oriented by `vertexIndex`, so that
each undirected edge is represented exactly once. -/
abbrev OrientedEdges : Type _ :=
  {p : W × W // G.Adj p.1 p.2 ∧ vertexIndex p.1 < vertexIndex p.2}

/-- The oriented edge determined by an adjacency. -/
def orient {v u : W} (h : G.Adj v u) : OrientedEdges G :=
  if hlt : vertexIndex v < vertexIndex u then ⟨(v, u), h, hlt⟩
  else ⟨(u, v), h.symm,
    lt_of_le_of_ne (not_lt.mp hlt) (fun he => h.ne (vertexIndex_injective he).symm)⟩

omit [DecidableEq W] [DecidableRel G.Adj] in
theorem orient_touches {v u : W} (h : G.Adj v u) :
    (orient G h).1.1 = v ∨ (orient G h).1.2 = v := by
  unfold orient
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The edges incident to `v` are in bijection with the neighbours of `v`. -/
def incidenceEquiv (v : W) :
    {u : W // G.Adj v u} ≃ {e : OrientedEdges G // e.1.1 = v ∨ e.1.2 = v} :=
  Equiv.ofBijective (fun u => ⟨orient G u.2, orient_touches G u.2⟩) (by
    constructor
    · rintro ⟨u, hu⟩ ⟨u', hu'⟩ heq
      have h : orient G hu = orient G hu' := congrArg Subtype.val heq
      unfold orient at h
      split_ifs at h with h1 h2 h2 <;>
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      · exact Subtype.ext h.2
      · exact absurd h.2.symm hu.ne
      · exact absurd h.1.symm hu.ne
      · exact Subtype.ext h.1
    · rintro ⟨⟨⟨a, b⟩, hab, hlt⟩, hv⟩
      rcases hv with hv | hv
      · simp only at hv
        subst hv
        refine ⟨⟨b, hab⟩, Subtype.ext ?_⟩
        show orient G hab = _
        unfold orient
        rw [dite_eq_left hlt]
      · simp only at hv
        subst hv
        refine ⟨⟨a, hab.symm⟩, Subtype.ext ?_⟩
        show orient G hab.symm = _
        unfold orient
        rw [dite_eq_right (not_lt.mpr hlt.le)])

/-- **Any `D`-regular simple graph on a finite vertex type is a
`TannerCode.RegularGraph`.**  Regularity is stated with `Nat.card` to avoid
`Fintype`-instance mismatches. -/
def toRegularGraph {D : ℕ} (hreg : ∀ v : W, Nat.card {u : W // G.Adj v u} = D) :
    TannerCode.RegularGraph W (OrientedEdges G) D where
  fst e := e.1.1
  snd e := e.1.2
  fst_ne_snd e := e.2.1.ne
  incident v := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (incidenceEquiv G v).symm, hreg v])).symm

end ToRegularGraph

/-- **Main theorem (fiber-separated simplification of a power).**  Given

* a permutation presentation `P` of a `D`-regular graph on `V` (generators with
  a fixed-point-free involution, `U_{s⁻¹} = (U_s)⁻¹`),
* an odd exponent `t`, and
* a partition of `Fib \ {0}`, freely permuted by negation, into as many blocks as there are
  words of length `t` (supplied by finite-field coset theory when `Fib = F_q`,
  `|W| = D^t` divides `q - 1` with odd quotient),

there is a labelling `w ↦ C_w` for which the graph `fiberGraph` on `V × Fib`,
with `(v,a) ~ (U_w v, a + h)` for `h ∈ C_w`, is a *simple* graph (loop-free and
without parallel edges — that is what `SimpleGraph` records, and
`word_incr_injective` says no information is lost in the collapse) which is
exactly `(|Fib| - 1)`-regular on `|V| · |Fib|` vertices. -/
theorem exists_fiber_separated_power [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (P : PermPresentation V S) {t : ℕ} (ht : Odd t)
    {Cos : Type*} [Fintype Cos] [DecidableEq Cos] (N : NegPartition Fib Cos)
    (hcard : Fintype.card (Word S t) = Fintype.card Cos) :
    ∃ L : FiberLabel Fib (Word S t) (wordInv P),
      (∀ x y : V × Fib, (fiberGraph L).Adj x y ↔
        ∃ w : Word S t, ∃ h ∈ L.C w, y = (wordPerm P w x.1, x.2 + h)) ∧
      (∀ x : V × Fib, Nat.card {y : V × Fib // (fiberGraph L).Adj x y}
        = Fintype.card Fib - 1) ∧
      Fintype.card (V × Fib) = Fintype.card V * Fintype.card Fib := by
  obtain ⟨L⟩ := exists_fiberLabel P ht N hcard
  exact ⟨L, fun _ _ => Iff.rfl, fun x => card_neighbors L x, Fintype.card_prod _ _⟩

/-- The fiber-separated power as an edge-indexed `(|Fib| - 1)`-regular graph,
in the edge-indexed form used for Tanner codes. -/
def fiberGraphRegular [Fintype V] [DecidableEq V] [DecidableRel (fiberGraph L).Adj] :
    TannerCode.RegularGraph (V × Fib) (OrientedEdges (fiberGraph L)) (Fintype.card Fib - 1) :=
  toRegularGraph (fiberGraph L) (card_neighbors L)

end

end FiberSeparatedPower
end
end PCP.DinurReingold
