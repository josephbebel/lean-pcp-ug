import Hardness.FourToOne.Prelim.Grassmann
import UniqueGames.DKKMS.AgreementTest.Occurrence
import UniqueGames.DKKMS.ListDecoding.SunflowerDual
import UniqueGames.DKKMS.AgreementTest.QListBound

/-!
# List decoding bounds and sunflowers of zoom-outs (Section 3.2.3)

This file formalizes the list-decoding vocabulary of Section 3.2.3 of Fei, Minzer and Wang, *On the
Hardness of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179).  [DKK+25] is Dinur, Khot,
Kindler, Minzer and Safra, *Towards a Proof of the 2-to-1 Games Conjecture?*, whose list-decoding
lemma is formalized in `UniqueGames.DKKMS`.

* Definition 3.4: a pair `(f, W)` is `τ⃗`-occurring in a table `F` modulo a zoom-in `Q`.
* Definition 3.5: `τ⃗`-maximality, and the list `LIST_Q^τ⃗(F)`.
* Lemma 3.6 ([DKK+25]): a bound on `|LIST_Q^τ⃗(F)|`.  The printed statement miscites its source
  (see `Hardness/FourToOne/ERRATA.md` E94) and is recorded only as the unasserted proposition
  `CardListLeClaim`; what is stated and proved here is `card_LIST_le'`, the form §6.5 uses.
* Definition 3.7: a sunflower of subspaces, and Lemma 3.8: every large collection of
  codimension-`r` subspaces contains one.

## Relation to `UniqueGames.DKKMS`

Pairs `(f, W)` are `UniqueGames.DKKMS.Pair`, and the zoom-window conditional probability is
`Hardness.FourToOne.zoomProb` from `Hardness.FourToOne.Prelim.Grassmann` (the `Grassmann.zoom`
window).  The DKKMS formalization has its own occurrence/maximality layer
(`UniqueGames.DKKMS.OccursQ`, `UniqueGames.DKKMS.MaximalQ`, `UniqueGames.DKKMS.QList`) for *total*
tables; TR26-179's tables are partial and its thresholds `τ⃗` and codimension bound `w` are
general, so `Occurring`/`Maximal`/`LIST` are defined here directly.

## Correction to Definition 3.5 (the maximality order), `Hardness/FourToOne/ERRATA.md` E91

The paper's Definition 3.5 (2) reads as if it quantified over *every* pair `(f', W')` with
`W' ⊋ W`, with no relation between `f'` and `f`.  That reading is wrong: a consistent decoding
would then drop out of `LIST` merely because some unrelated function occurs on a larger subspace.
The definition used in the cited [DKK+25] is maximality in the partial order

`(f, W) ≼ (g, Z)  ⟺  W ⊆ Z ∧ g|_W = f`

(`Hardness.FourToOne.PairLE`, with `PairLE.refl`/`PairLE.trans`/`PairLE.antisymm`), i.e. "no proper
*occurring extension*".  `Maximal` and `LIST` below are stated against `PairLE`.

The direction of the correction matters for Lemma 3.6: the paper's (uncorrected) maximality
*implies* the corrected one (`maximal_of_forall_lt_not_occurring`), so the corrected `LIST` is the
larger collection and a cardinality bound proved for the paper's reading does not transfer to it.
This causes no difficulty, because the source's own definition has the restriction-equality
clause: `UniqueGames.DKKMS.MaximalQ` is stated against `UniqueGames.DKKMS.StrictlyExtends`, i.e.
against the right order, and `pairLT_iff_strictlyExtends` identifies the two.  Every transfer
below goes through that identification.

Lemma 3.8 is proved from `UniqueGames.DKKMS.sunflower_codim`.
-/

namespace Hardness.FourToOne

open Boolean Grassmann Boolean Grassmann Boolean Grassmann Boolean Grassmann
open UniqueGames.DKKMS

noncomputable section

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Relative codimension -/

/-- `codim_W(U)`, the codimension of `U` inside `W`.  (The ambient codimension
`codim(U) = codim_V(U)` is `Grassmann.submoduleCodim`.) -/
def relCodim (W U : Submodule F2 V) : ℕ :=
  Module.finrank F2 W - Module.finrank F2 U

@[simp] theorem relCodim_self (W : Submodule F2 V) : relCodim W W = 0 := by
  simp [relCodim]

theorem relCodim_top (U : Submodule F2 V) :
    relCodim (⊤ : Submodule F2 V) U = submoduleCodim U := by
  simp [relCodim, submoduleCodim]

/-! ## The extension order on pairs

Definition 3.5 is stated against the partial order

`(f, W) ≼ (g, Z)  ⟺  W ⊆ Z ∧ g|_W = f`,

and "maximal" means *no proper extension in this order occurs*.  The restriction-equality clause
is essential: without it a perfectly consistent decoding drops out of `LIST` as soon as some
unrelated function happens to occur on a larger subspace.  See the module docstring. -/

/-- **The order of Definition 3.5** of TR26-179 (as in the cited [DKK+25]): `p ≼ p'` when
`p.W ⊆ p'.W` *and* `p'.g|_{p.W} = p.g`, i.e. `p'` is an extension of `p`.

This is `UniqueGames.DKKMS.Extends` under the paper's name; it is a partial order (the three laws
below), so "maximal" means "no proper occurring extension". -/
def PairLE (p p' : Pair V) : Prop := Extends p p'

theorem pairLE_iff {p p' : Pair V} :
    PairLE p p' ↔ ∃ h : p.W ≤ p'.W, resLE h p'.g = p.g := Iff.rfl

theorem PairLE.refl (p : Pair V) : PairLE p p := UniqueGames.DKKMS.Extends.refl p

theorem PairLE.trans {p p' p'' : Pair V} (h₁ : PairLE p p') (h₂ : PairLE p' p'') :
    PairLE p p'' := UniqueGames.DKKMS.Extends.trans h₁ h₂

theorem PairLE.le_W {p p' : Pair V} (h : PairLE p p') : p.W ≤ p'.W := h.1

/-- A pair is determined by its subspace among its own extensions: two pairs with the same
subspace, one extending the other, are equal.  This is the content of antisymmetry. -/
theorem PairLE.eq_of_W_eq {p p' : Pair V} (h : PairLE p p') (hW : p.W = p'.W) : p = p' := by
  obtain ⟨hle, hg⟩ := h
  obtain ⟨W, g⟩ := p
  obtain ⟨W', g'⟩ := p'
  simp only at hW
  subst hW
  rw [show hle = le_refl W from rfl, resLE_rfl] at hg
  exact congrArg (Pair.mk W) hg.symm

theorem PairLE.antisymm {p p' : Pair V} (h₁ : PairLE p p') (h₂ : PairLE p' p) : p = p' :=
  h₁.eq_of_W_eq (le_antisymm h₁.le_W h₂.le_W)

instance : Std.Refl (PairLE (V := V)) := ⟨PairLE.refl⟩
instance : IsTrans (Pair V) PairLE := ⟨fun _ _ _ => PairLE.trans⟩
instance : Std.Antisymm (PairLE (V := V)) := ⟨fun _ _ => PairLE.antisymm⟩
instance : IsPreorder (Pair V) PairLE := ⟨⟩

/-- `PairLE` is a partial order: this is what makes `Maximal` below mean "no proper occurring
extension", the reading of Definition 3.5 used in [DKK+25]. -/
instance : IsPartialOrder (Pair V) PairLE := ⟨⟩

/-- `p ≺ p'`: a **proper** extension, i.e. `p ≼ p'` with `p ≠ p'`.  By antisymmetry this is the
same as `UniqueGames.DKKMS.StrictlyExtends` (`pairLT_iff_strictlyExtends`). -/
def PairLT (p p' : Pair V) : Prop := PairLE p p' ∧ p ≠ p'

theorem pairLT_iff_strictlyExtends {p p' : Pair V} :
    PairLT p p' ↔ StrictlyExtends p p' :=
  ⟨fun ⟨hle, hne⟩ => ⟨lt_of_le_of_ne hle.le_W fun hW => hne (hle.eq_of_W_eq hW), hle⟩,
    fun ⟨hlt, hext⟩ => ⟨hext, fun h => absurd (h ▸ hlt) (lt_irrefl _)⟩⟩

/-! ## Definition 3.4: occurring pairs -/

variable [Finite V] [Module.Finite F2 V] {ell : ℕ}

/-- The event `F[L] = f|_L` for a pair `p = (f, W)` and an `ℓ`-dimensional subspace `L`: it
requires `L ⊆ W`, and fails when `F[L]` is nil.  (This is the partial-table analogue of
`UniqueGames.DKKMS.agreesWith`.) -/
def AgreesWithPair (F : PartialAssignment V ell) (p : Pair V) (L : Gr V ell) : Prop :=
  ∃ h : (L : Submodule F2 V) ≤ p.W, F L = some (resLE h p.g)

/-- **Definition 3.4** of TR26-179 ([DKK+25]).  For parameters `τ⃗ = (τ₀, …, τ_w)`, a zoom-in
`Q`, and a pair `(f, W)` with `codim W ≤ w`, the pair is *`τ⃗`-occurring in `F` modulo `Q`* when

`P_{L ∈ Gr(W,ℓ)}[ F[L] = f|_L | Q ⊆ L ] ≥ τ_i`,  where `i = n - dim W = codim W`.

The conditioning `Q ⊆ L ⊆ W` is the zoom window, so the left-hand side is `zoomProb ell Q W`. -/
def Occurring (ell w : ℕ) (τ : ℕ → ℝ) (Q : Submodule F2 V) (F : PartialAssignment V ell)
    (p : Pair V) : Prop :=
  submoduleCodim p.W ≤ w ∧
    τ (submoduleCodim p.W) ≤ zoomProb ell Q p.W (AgreesWithPair F p)

/-! ## Definition 3.5: maximal pairs and `LIST` -/

/-- **Definition 3.5** of TR26-179.  A pair is `τ⃗`-*maximal* in `F` modulo `Q` when it is
`τ⃗`-occurring and no **proper extension** of it in the order `PairLE` is.

The quantifier ranges over the order `(f,W) ≼ (g,Z) ⟺ W ⊆ Z ∧ g|_W = f` — *not* over every pair
whose subspace is strictly larger.  The paper's Definition 3.5 omits the restriction-equality
clause; with that reading a consistent decoding can drop out of `LIST` merely because an unrelated
function occurs on a larger domain, which is not what the cited [DKK+25] proves.  In this
(corrected) form the definition is the partial-table, general-`τ⃗` analogue of
`UniqueGames.DKKMS.MaximalQ`. -/
def Maximal (ell w : ℕ) (τ : ℕ → ℝ) (Q : Submodule F2 V) (F : PartialAssignment V ell)
    (p : Pair V) : Prop :=
  Occurring ell w τ Q F p ∧
    ∀ p' : Pair V, PairLT p p' → ¬ Occurring ell w τ Q F p'

/-- **Definition 3.5** of TR26-179: the list `LIST_Q^τ⃗(F)` of all `τ⃗`-maximal pairs. -/
def LIST (ell w : ℕ) (τ : ℕ → ℝ) (Q : Submodule F2 V) (F : PartialAssignment V ell) :
    Set (Pair V) :=
  {p | Maximal ell w τ Q F p}

theorem mem_LIST {ell w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V} {F : PartialAssignment V ell}
    {p : Pair V} : p ∈ LIST ell w τ Q F ↔ Maximal ell w τ Q F p := Iff.rfl

theorem occurring_of_mem_LIST {ell w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V}
    {F : PartialAssignment V ell} {p : Pair V} (hp : p ∈ LIST ell w τ Q F) :
    Occurring ell w τ Q F p := hp.1

theorem codim_le_of_mem_LIST {ell w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V}
    {F : PartialAssignment V ell} {p : Pair V} (hp : p ∈ LIST ell w τ Q F) :
    submoduleCodim p.W ≤ w := hp.1.1

/-- The paper's (uncorrected) maximality ("no pair on a strictly larger subspace occurs,
whether or not it extends `f`") implies the corrected one.  So `LIST` in the corrected order is
the *larger* collection, and a size bound for the paper's reading does not transfer to it;
see the section on Lemma 3.6 below. -/
theorem maximal_of_forall_lt_not_occurring {ell w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V}
    {F : PartialAssignment V ell} {p : Pair V} (hocc : Occurring ell w τ Q F p)
    (h : ∀ p' : Pair V, p.W < p'.W → ¬ Occurring ell w τ Q F p') :
    Maximal ell w τ Q F p :=
  ⟨hocc, fun p' hp' => h p' (pairLT_iff_strictlyExtends.mp hp').1⟩

end

/-! ## Lemma 3.6: the list-decoding bound

TR26-179's Lemma 3.6 is attributed to [DKK+25], but the attributed statement is stronger than the
source lemma in four independent ways, and is proved neither in TR26-179, which gives no proof,
nor in the cited source (`Hardness/FourToOne/ERRATA.md`, entry E94).  The source lemma (the
list-decoding lemma of [DKK+25]) is formalized in `UniqueGames.DKKMS`.  The four strengthenings
are:

1. *No largeness.*  Lemma 3.6 assumes only `n - w ≥ 2ℓ ≥ C(q+1)`; the source assumes
   "sufficiently large `ℓ`, and `n` sufficiently large compared to `ℓ`", i.e.
   `∀ ℓ ≥ ℓ₀, ∃ n₀, ∀ n ≥ n₀`.
2. *A general threshold vector* `τ_{i-1} ≤ C⁻¹ τ_i^C`, where the source pins the recursion
   `τ_i = 10⁻⁹ τ_{i+1}¹²`.  The two families are disjoint in the regime of interest.
3. *The zoom-in `Q`.*  The source's occurrence probability is unconditioned.
4. *Partial (`nil`-valued) tables.*  The source's tables are total.

Of these, §6.5 uses only (3) and (4).  For (2), the recursion row of Table 1 is used nowhere
except as Lemma 3.6's own hypothesis, so the pinned recursion may replace it.  For (1), the
quantifier order works out: Condition 3.9 fixes `δ`, then `q₀` (hence `w = 2q₀`), then `τ_{2q₀}`
(which determines the source's `ℓ₀(w, τ_w)`), then `ℓ₁`, then `s, q₁, q₂, ℓ₂, r, ε, k, β, t`, and
`n = dim 𝒱(ℰ)` comes last.  That is the source's own quantifier order.

Moreover (3) is available for total tables: `UniqueGames.DKKMS.card_qList_le` is the `Q`-relative
list bound, with the exact `2^q` factor, at the pinned recursion and under the source's largeness
conditions.  So the remaining ingredient is (4), the removal of `nil` entries.

Accordingly:

* the printed statement is recorded as `CardListLeClaim`, a `def … : Prop` that is never
  asserted;
* `card_LIST_le'` states and proves the form §6.5 uses;
* it rests on two ingredients, both proved here: `exists_nilPadding_small_excess`
  (removal of `nil` entries, the `LIST` analogue of the paper's own Lemma E.2) and
  `card_twoThresholdLIST_le` (the two-threshold strengthening of `UniqueGames.DKKMS.card_qList_le`,
  which `nil`-padding forces and which `UniqueGames.DKKMS.false_of_large_list_sharp` and
  `UniqueGames.DKKMS.card_twoThresholdFamily_le` already have).

### Why two thresholds are needed

Padding `nil` entries with a table that is sparse in every window preserves occurrence *exactly*
(`occurring_ofTotal_of_isNilPadding`) but costs an additive `ε` when a strict extension is to be
*excluded*.  The two requirements on a single replacement vector `τ*` are `τ*_i ≤ τ_i` (to keep
occurrence) and `τ*_j ≥ τ_j + ε` (to keep maximality), and no positive `ε` admits both.  The
docstring of `UniqueGames.DKKMS.card_qList_le` records the same obstruction, with the same
resolution: keep the recursive vector `τ` on occurrence and use `τ + ε` only when excluding
extensions.  `UniqueGames.DKKMS.tau_add_slack_le_betaOf` is the estimate that makes the additive
margin harmless, and `listMargin` below is the margin it tolerates.

### Where §6.5 uses Lemma 3.6

Lemma 3.6 is used at two places in TR26-179, both in §6.5:

* Alice's `Game2c` strategy, which needs only that `LIST` is a finite, nonempty set to draw
  from: this is `finite_LIST` and `nonempty_LIST_of_occurring` below, not the bound;
* the first event of Claim 6.58, which needs
  `1 / |LIST^τ⃗_{Q'}(F[ℰ,𝒰,·])| ≥ exp(-C(2q₀)²ℓ₁)`, i.e. an upper bound on `|LIST|`, at
  `V = 𝒱(ℰ)`, `ℓ = ℓ₁`, `w = 2q₀`, `dim Q' ∈ {q₀-1, q₀}` and `F` the *pruned* (hence partial)
  Alice table.

`card_LIST_le'`'s bound `2^q · 2^{8w²ℓ} / C^{e w}` is the source's, and it is below
`exp(C w² ℓ)` in the Condition 3.9 regime because `ℓ₁ ≥ C log₂(1/τ₀)` dominates
`log(1/τ_w^{e w})`; `card_LIST_le_exp` proves this under that comparison as a hypothesis, which is
a Table 1 computation not done here.
-/

/-- **Lemma 3.6 of TR26-179 as printed**, recorded as a proposition and not asserted.

This `Prop` is the statement TR26-179 prints and attributes to [DKK+25].  The cited source proves a
strictly weaker lemma (see `Hardness/FourToOne/ERRATA.md` E94 and the section docstring above), and
neither TR26-179 nor the source establishes this form.  It is not known to be false: a
dimension-uniform, partial-table, zoom-in-relative, general-`τ⃗` list bound is the expected shape
for this object.  The proved form is `card_LIST_le'`. -/
def CardListLeClaim : Prop :=
  ∃ C : ℝ, 40 ≤ C ∧
    ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
      (n ell q w : ℕ) (τ : ℕ → ℝ) (Q : Submodule F2 V) (F : PartialAssignment V ell),
      Module.finrank F2 V = n →
      Module.finrank F2 Q = q →
      2 * ell + w ≤ n →
      C * (q + 1) ≤ 2 * ell →
      (2 : ℝ) ^ (-(ell : ℝ) / C) ≤ τ 0 →
      (∀ i, 1 ≤ i → i ≤ w → τ (i - 1) ≤ C⁻¹ * τ i ^ C) →
      (Nat.card (LIST ell w τ Q F) : ℝ) ≤ Real.exp (C * w ^ 2 * ell)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module F2 V]

/-! ### Finiteness and nonemptiness of `LIST`

These are what Alice's `Game2c` strategy in §6.5 uses: she draws a *uniformly random* element of
`LIST^τ⃗_{Q'}(F)`, which needs the list to be finite and nonempty and needs no bound at all.
They are also what makes the `Nat.card` in `card_LIST_le'` say something: `Nat.card` of an
infinite set is `0`, so a cardinality bound over a possibly-infinite collection is vacuous. -/

/-- The pairs `(f, W)` of a finite space form a finite type; hence every `Nat.card` below is a
true cardinality and not the `Nat.card`-of-an-infinite-type convention `0`. -/
theorem finite_pair [Finite V] : Finite (Pair V) := by
  classical
  have hsub : Finite (Submodule F2 V) :=
    Finite.of_injective (fun W : Submodule F2 V => (W : Set V)) SetLike.coe_injective
  have hsig : Finite ((W : Submodule F2 V) × LocalFun W) := inferInstance
  refine Finite.of_injective (fun p : Pair V => (⟨p.W, p.g⟩ : (W : Submodule F2 V) × LocalFun W))
    ?_
  rintro ⟨W₁, g₁⟩ ⟨W₂, g₂⟩ h
  simpa [Sigma.mk.injEq, Pair.mk.injEq] using h

variable [Finite V] [Module.Finite F2 V] {ell : ℕ}

/-- `LIST` is a finite set of pairs. -/
theorem finite_LIST (ell w : ℕ) (τ : ℕ → ℝ) (Q : Submodule F2 V) (F : PartialAssignment V ell) :
    (LIST ell w τ Q F).Finite := by
  have := finite_pair (V := V)
  exact Set.toFinite _

/-- **Every `τ⃗`-occurring pair has a `τ⃗`-maximal extension**, so `LIST` is nonempty as soon as
anything occurs.  This is the fact Claim 6.57 uses to turn Lemma 6.60's output into a member of
`LIST`; it follows from finiteness of the `PairLE` poset, not from the size bound.

It needs the corrected (extension-preserving) reading of Definition 3.5: with the paper's literal
reading an occurring pair need not sit under any maximal pair whose restriction agrees with it. -/
theorem exists_maximal_of_occurring (w : ℕ) (τ : ℕ → ℝ) (Q : Submodule F2 V)
    (F : PartialAssignment V ell) (p : Pair V) (hp : Occurring ell w τ Q F p) :
    ∃ p', PairLE p p' ∧ Maximal ell w τ Q F p' := by
  classical
  generalize hn : Module.finrank F2 V - Module.finrank F2 p.W = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hmax : ∀ p' : Pair V, PairLT p p' → ¬ Occurring ell w τ Q F p'
    · exact ⟨p, PairLE.refl p, hp, hmax⟩
    · push Not at hmax
      obtain ⟨p', hlt, hocc⟩ := hmax
      have hrank : Module.finrank F2 p.W < Module.finrank F2 p'.W :=
        Submodule.finrank_lt_finrank_of_lt (pairLT_iff_strictlyExtends.mp hlt).1
      have hle : Module.finrank F2 p'.W ≤ Module.finrank F2 V := Submodule.finrank_le _
      obtain ⟨p'', hext, hmaxp⟩ :=
        ih (Module.finrank F2 V - Module.finrank F2 p'.W) (by omega) p' hocc rfl
      exact ⟨p'', hlt.1.trans hext, hmaxp⟩

/-- `LIST` is nonempty whenever some pair occurs. -/
theorem nonempty_LIST_of_occurring {w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V}
    {F : PartialAssignment V ell} {p : Pair V} (hp : Occurring ell w τ Q F p) :
    (LIST ell w τ Q F).Nonempty :=
  let ⟨p', _, hp'⟩ := exists_maximal_of_occurring w τ Q F p hp
  ⟨p', hp'⟩

/-- The table of a global linear functional `g` has `(g, ⊤)` `τ⃗`-occurring modulo any zoom-in `Q`
whose window is nonempty, for every threshold vector with `τ₀ ≤ 1`.  So `Occurring` is
satisfiable, and by `nonempty_LIST_of_occurring` `LIST` is nonempty there. -/
theorem occurring_ofTotal_globalAssignment {w : ℕ} {τ : ℕ → ℝ} (hτ : τ 0 ≤ 1)
    (Q : Submodule F2 V) (g : V →ₗ[F2] F2) (hne : Nonempty (GrZoom V ell Q ⊤)) :
    Occurring ell w τ Q (PartialAssignment.ofTotal (globalAssignment (ell := ell) g))
      ⟨⊤, globalRes g ⊤⟩ := by
  classical
  have hall : ∀ L : Gr V ell,
      AgreesWithPair (PartialAssignment.ofTotal (globalAssignment (ell := ell) g))
        (⟨⊤, globalRes g ⊤⟩ : Pair V) L :=
    fun L => ⟨le_top, congrArg Option.some (resLE_globalRes le_top g).symm⟩
  have hcard : Fintype.card (GrZoom V ell Q ⊤) ≠ 0 := Fintype.card_ne_zero
  have hone : zoomProb ell Q (⊤ : Submodule F2 V)
      (AgreesWithPair (PartialAssignment.ofTotal (globalAssignment (ell := ell) g))
        ⟨⊤, globalRes g ⊤⟩) = 1 := by
    unfold zoomProb
    rw [unifProb_eq_card_div, Finset.filter_true_of_mem fun L _ => hall L.1, Finset.card_univ,
      div_self (Nat.cast_ne_zero.2 hcard)]
  refine ⟨by simp [submoduleCodim], ?_⟩
  rw [show (⟨⊤, globalRes g ⊤⟩ : Pair V).W = (⊤ : Submodule F2 V) from rfl, hone]
  exact le_trans (by simpa [submoduleCodim] using hτ) le_rfl

/-! ### Padding a partial table

Item (4) above: a `nil`-valued table is replaced by a total one.  The padding agrees with every
non-`nil` entry, so occurrence transfers *exactly*; the price is paid only when a strict
extension has to be excluded, and it is an additive `ε`. -/

/-- `zoomProb` as a ratio of `Finset` cardinalities over the `Grassmann.zoom` window.  Both
sides are `0` when the window is empty.  The counted `Finset` `S` is given by its membership
characterisation `hS`. -/
theorem zoomProb_eq_card_div (ell : ℕ) (Q W : Submodule F2 V) (E : Gr V ell → Prop)
    (S : Finset (Gr V ell)) (hS : ∀ L, L ∈ S ↔ L ∈ zoom ell Q W ∧ E L) :
    zoomProb ell Q W E = (S.card : ℝ) / ((zoom ell Q W).card : ℝ) := by
  classical
  rw [zoomProb, unifProb_eq_card_div]
  have hden : Fintype.card (GrZoom V ell Q W) = (zoom ell Q W).card := by
    simpa [GrZoom] using Fintype.card_coe (zoom ell Q W)
  have hnum : (Finset.univ.filter fun L : GrZoom V ell Q W => E L.1).card = S.card := by
    refine Finset.card_bij' (fun L _ => L.1) (fun L hL => ⟨L, ((hS L).1 hL).1⟩) ?_ ?_ ?_ ?_
    · intro L hL
      exact (hS L.1).2 ⟨L.2, (Finset.mem_filter.1 hL).2⟩
    · intro L hL
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hS L).1 hL).2⟩
    · intro L _; rfl
    · intro L _; rfl
  rw [hnum, hden]

/-- **The dictionary between this file's `zoomProb` and the DKKMS layer's `agrWith`.**  For a
*total* table both are `|{L ∈ Zoom[Q,W] : F[L] = g|_L}| / |Zoom[Q,W]|`. -/
theorem zoomProb_agreesWithPair_eq_agrWith (F₀ : Assignment ell V) (Q : Submodule F2 V)
    (p : Pair V) :
    zoomProb ell Q p.W (AgreesWithPair (PartialAssignment.ofTotal F₀) p) = agrWith F₀ Q p := by
  classical
  have hsum : agrWith F₀ Q p
      = (((zoom ell Q p.W).filter fun L => agreesWith F₀ p L = 1).card : ℝ)
        / ((zoom ell Q p.W).card : ℝ) := by
    rw [agrWith, Probability.avgOn, sum_agreesWith_eq_card']
    by_cases hz : (zoom ell Q p.W).card = 0
    · rw [dite_eq_left hz, hz, Nat.cast_zero, div_zero]
    · rw [dite_eq_right hz]
  rw [hsum]
  refine zoomProb_eq_card_div ell Q p.W _ _ ?_
  intro L
  rw [Finset.mem_filter]
  refine and_congr_right fun hL => ?_
  have hLW : (L : Submodule F2 V) ≤ p.W := (mem_zoom.1 hL).2
  rw [agreesWith, dite_eq_left hLW]
  constructor
  · intro h
    refine ⟨hLW, ?_⟩
    by_cases he : F₀ L = resLE hLW p.g
    · exact congrArg Option.some he
    · rw [ite_eq_right he] at h; exact absurd h (by norm_num)
  · rintro ⟨h', he⟩
    exact ite_eq_left (Option.some_injective _ he)

/-- Definition 3.4 on a total table is the DKKMS layer's `OccursQ`. -/
theorem occursQ_of_occurring {w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V} {F₀ : Assignment ell V}
    {p : Pair V} (h : Occurring ell w τ Q (PartialAssignment.ofTotal F₀) p) :
    OccursQ F₀ τ Q p := by
  rw [OccursQ, ← zoomProb_agreesWithPair_eq_agrWith]
  exact h.2

/-- The converse of `occursQ_of_occurring`; `Occurring` additionally requires the codimension
bound `codim W ≤ w`, which has to be supplied. -/
theorem occurring_of_occursQ {w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V} {F₀ : Assignment ell V}
    {p : Pair V} (hcod : submoduleCodim p.W ≤ w) (h : OccursQ F₀ τ Q p) :
    Occurring ell w τ Q (PartialAssignment.ofTotal F₀) p :=
  ⟨hcod, by rw [zoomProb_agreesWithPair_eq_agrWith]; exact h⟩

/-- The event-monotonicity of a zoom-window probability. -/
theorem zoomProb_mono (ell : ℕ) (Q W : Submodule F2 V) {E₁ E₂ : Gr V ell → Prop}
    (h : ∀ L, E₁ L → E₂ L) : zoomProb ell Q W E₁ ≤ zoomProb ell Q W E₂ := by
  classical
  unfold zoomProb
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  have hcard : ((Finset.univ.filter fun L : GrZoom V ell Q W => E₁ L.1).card : ℝ)
      ≤ ((Finset.univ.filter fun L : GrZoom V ell Q W => E₂ L.1).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun L hL =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h _ (Finset.mem_filter.1 hL).2⟩
  gcongr

/-- `F₀` **pads** the partial table `F`: it is total and agrees with every non-`nil` entry of
`F`.  (The paper's Lemma E.2 pads with independent uniform functionals; what the transfer below
uses is only this agreement together with the sparsity bound of
`exists_nilPadding_small_excess`.) -/
def IsNilPadding (F₀ : Assignment ell V) (F : PartialAssignment V ell) : Prop :=
  ∀ (L : Gr V ell) (f : VertexFun L), F L = some f → F₀ L = f

omit [Finite V] [Module.Finite F2 V] in
/-- Agreement with a pair survives padding. -/
theorem agreesWithPair_ofTotal_of_isNilPadding {F₀ : Assignment ell V}
    {F : PartialAssignment V ell} (h : IsNilPadding F₀ F) (p : Pair V) (L : Gr V ell)
    (hL : AgreesWithPair F p L) :
    AgreesWithPair (PartialAssignment.ofTotal F₀) p L := by
  obtain ⟨hle, heq⟩ := hL
  exact ⟨hle, congrArg Option.some (h L _ heq)⟩

/-- Padding can only increase the agreement rate. -/
theorem zoomProb_le_of_isNilPadding {F₀ : Assignment ell V} {F : PartialAssignment V ell}
    (h : IsNilPadding F₀ F) (Q : Submodule F2 V) (p : Pair V) :
    zoomProb ell Q p.W (AgreesWithPair F p)
      ≤ zoomProb ell Q p.W (AgreesWithPair (PartialAssignment.ofTotal F₀) p) :=
  zoomProb_mono ell Q p.W fun L hL => agreesWithPair_ofTotal_of_isNilPadding h p L hL

/-- **Occurrence transfers to the padding at the same threshold.**  This is the half of the
`nil`-removal that costs nothing. -/
theorem occurring_ofTotal_of_isNilPadding {w : ℕ} {τ : ℕ → ℝ} {Q : Submodule F2 V}
    {F₀ : Assignment ell V} {F : PartialAssignment V ell} (h : IsNilPadding F₀ F) {p : Pair V}
    (hp : Occurring ell w τ Q F p) :
    Occurring ell w τ Q (PartialAssignment.ofTotal F₀) p :=
  ⟨hp.1, le_trans hp.2 (zoomProb_le_of_isNilPadding h Q p)⟩

/-- **Non-occurrence transfers to the padding at the raised threshold.**  The other half: an
`ε`-sparse padding turns "`p'` does not `τ⃗`-occur in `F`" into "`p'` does not `(τ⃗+ε)`-occur in
the padded table". -/
theorem not_occurring_ofTotal_of_small_excess {w : ℕ} {τ : ℕ → ℝ} {ε : ℝ}
    {Q : Submodule F2 V} {F₀ : Assignment ell V} {F : PartialAssignment V ell} {p : Pair V}
    (hexc : zoomProb ell Q p.W (AgreesWithPair (PartialAssignment.ofTotal F₀) p)
      ≤ zoomProb ell Q p.W (AgreesWithPair F p) + ε)
    (hp : ¬ Occurring ell w τ Q F p) :
    ¬ Occurring ell w (fun i => τ i + ε) Q (PartialAssignment.ofTotal F₀) p := by
  rintro ⟨hcod, hge⟩
  exact hp ⟨hcod, by linarith⟩

end

/-! ### The two ingredients of Lemma 3.6 -/

/-- The additive margin between the occurrence threshold and the maximality threshold that the
sunflower argument of [DKK+25] tolerates: `τ₀¹²/10⁹`, evaluated at the lower bound
`τ₀ ≥ (10⁻⁹C)^{12^w}` that the pinned recursion forces.  This is the `ε` of
`UniqueGames.DKKMS.tau_add_slack_le_betaOf`, which is the estimate behind
`card_twoThresholdLIST_le`. -/
noncomputable def listMargin (C : ℝ) (w : ℕ) : ℝ := ((1 / 10 ^ 9 * C) ^ (12 ^ w)) ^ 12 / 10 ^ 9

theorem listMargin_pos {C : ℝ} (hC : 0 < C) (w : ℕ) : 0 < listMargin C w := by
  unfold listMargin; positivity

open Boolean Grassmann
open Classical in
/-- **The `Q`-window analogue of `UniqueGames.DKKMS.exists_table_with_small_window_agreement`.**

If `q + w + 3 ≤ ℓ`, `2 ≤ ℓε`, `dim Q = q` and `dim V ≥ (w+3)(w+ℓ) + 1`, there is one *total* table
`D` whose agreement with every pair `(f, W)` with `codim W ≤ w` and `Q ≤ W` inside the zoom window
`Zoom[Q, W]` is at most an `ε` fraction of that window, simultaneously for all such pairs.

The proof is the union bound behind `UniqueGames.DKKMS.exists_table_with_small_window_agreement`,
run over `Q`-windows instead of full Grassmannians.  Nothing in the argument depends on `Q = ⊥`:
the binomial tail `UniqueGames.DKKMS.card_agree_ge_assignment_le` is stated for an *arbitrary*
`Finset` of vertices, and the only quantitative input is a lower bound on the window size, which
`Grassmann.card_zoom_eq_grCard` plus `Grassmann.pow_le_grCard` supply as
`|Zoom[Q,W]| = [dim W - q choose ℓ - q]₂ ≥ 2^{(ℓ-q)(n-w-ℓ)}`.  That exceeds the `2^{n(w+2)}`
pairs of codimension at most `w` (`UniqueGames.DKKMS.card_pairs_codim_le`) as soon as
`ℓ - q > w + 2` and `n` exceeds `(w+3)(w+ℓ)`. -/
theorem exists_table_small_zoom_agreement (q w ell : ℕ) (ε : ℝ)
    (hqw : q + w + 3 ≤ ell) (hεell : 2 ≤ (ell : ℝ) * ε)
    (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
    (Q : Submodule F2 V) (hQ : Module.finrank F2 Q = q)
    (hdim : (w + 3) * (w + ell) + 1 ≤ Module.finrank F2 V) :
    ∃ D : Assignment ell V, ∀ p : Pair V, submoduleCodim p.W ≤ w → Q ≤ p.W →
      (((zoom ell Q p.W).filter fun N => agreesWith D p N = 1).card : ℝ)
        ≤ ε * (zoom ell Q p.W).card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (GrVertex ell V) := Fintype.ofFinite _
  let _ (N : GrVertex ell V) : Fintype (VertexFun N) := Fintype.ofFinite _
  let _ : Fintype (Assignment ell V) := by
    unfold Assignment
    infer_instance
  set d := Module.finrank F2 V with hd
  let T := (Finset.univ : Finset (Pair V)).filter fun p =>
    submoduleCodim p.W ≤ w ∧ Q ≤ p.W
  let A := (ell - q) * (d - w - ell)
  let L := 2 ^ A
  let target : Pair V → ∀ N : GrVertex ell V, VertexFun N := fun p N =>
    if h : (N : Submodule F2 V) ≤ p.W then resLE h p.g else 0
  let k : Pair V → ℕ := fun p => ⌊ε * (zoom ell Q p.W).card⌋₊ + 1
  let bad : Pair V → Finset (Assignment ell V) := fun p =>
    Finset.univ.filter fun D =>
      k p ≤ ((zoom ell Q p.W).filter fun N => D N = target p N).card
  set Tot := Fintype.card (Assignment ell V) with hTot
  have hTotpos : 0 < Tot := Fintype.card_pos_iff.2 ⟨fun _ => 0⟩
  have hellpos : 0 < ell := by omega
  have hellR : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hellpos
  have hεpos : 0 < ε := by nlinarith
  have hmulge : w + ell ≤ (w + 3) * (w + ell) := Nat.le_mul_of_pos_left _ (by omega)
  have hs : w + 3 ≤ ell - q := by omega
  have he : (w + 2) * (w + ell) + 1 ≤ d - w - ell := by
    have h1 : (w + 3) * (w + ell) = (w + 2) * (w + ell) + (w + ell) := by ring
    omega
  have hexp : d * (w + 2) < A := by
    have hd' : d = w + ell + (d - w - ell) := by omega
    calc d * (w + 2) = (w + ell + (d - w - ell)) * (w + 2) := by rw [← hd']
      _ = (w + 2) * (w + ell) + (w + 2) * (d - w - ell) := by ring
      _ < ((w + 2) * (w + ell) + 1) + (w + 2) * (d - w - ell) := by omega
      _ ≤ (d - w - ell) + (w + 2) * (d - w - ell) := by omega
      _ = (w + 3) * (d - w - ell) := by ring
      _ ≤ (ell - q) * (d - w - ell) := Nat.mul_le_mul_right _ hs
  have hrank : w + 1 ≤ d := by omega
  have hTcard : T.card ≤ 2 ^ (d * (w + 2)) := by
    refine le_trans (Finset.card_le_card ?_) (card_pairs_codim_le w hrank)
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩
  have hTL : T.card < 2 ^ L := by
    have hpow : (2 : ℕ) ^ (d * (w + 2)) < 2 ^ A := Nat.pow_lt_pow_right (by omega) hexp
    have hA2 : A < 2 ^ A := Nat.lt_two_pow_self
    have hpp : (2 : ℕ) ^ A < 2 ^ (2 ^ A) := Nat.pow_lt_pow_right (by omega) hA2
    dsimp only [L]
    omega
  have hbad : ∀ p ∈ T, (bad p).card * 2 ^ L ≤ Tot := by
    intro p hp
    obtain ⟨hpcod, hpQ⟩ := (Finset.mem_filter.1 hp).2
    set m := (zoom ell Q p.W).card with hm_def
    have heq := finrank_eq_of_submoduleCodim (W := p.W) (i := submoduleCodim p.W) rfl
    have hdimW : d - w ≤ Module.finrank F2 p.W := by omega
    have hellW : ell ≤ Module.finrank F2 p.W := by omega
    have hm : L ≤ m := by
      have hcard : m = grCard (Module.finrank F2 p.W - q) (ell - q) :=
        card_zoom_eq_grCard hpQ hQ (by omega)
      have hgr := pow_le_grCard (ell - q) (Module.finrank F2 p.W - q) (by omega)
      have hexp2 : A ≤ (ell - q) * (Module.finrank F2 p.W - q - (ell - q)) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [L]
      rw [hcard]
      exact le_trans (Nat.pow_le_pow_right (by omega) hexp2) hgr
    have hkgt : ε * (m : ℝ) < (k p : ℝ) := by
      dsimp only [k]
      rw [← hm_def]
      push_cast
      exact Nat.lt_floor_add_one _
    have hkexp : m + L < ell * k p := by
      have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have h1 : (ell : ℝ) * (ε * m) < (ell : ℝ) * (k p : ℝ) :=
        mul_lt_mul_of_pos_left hkgt hellR
      have h2 : (2 : ℝ) * m ≤ (ell : ℝ) * (ε * m) := by nlinarith
      have htwoN : 2 * m < ell * k p := by exact_mod_cast lt_of_le_of_lt h2 h1
      omega
    have hb0 := card_agree_ge_assignment_le (zoom ell Q p.W) (target p) (k p)
    have hcardTot : Fintype.card ((N : GrVertex ell V) → VertexFun N) = Tot := by
      rw [hTot]
      exact Fintype.card_congr (Equiv.refl _)
    rw [hcardTot] at hb0
    change (bad p).card * (2 ^ ell) ^ k p ≤ m.choose (k p) * Tot at hb0
    have hb1 : (bad p).card * 2 ^ (ell * k p) ≤ 2 ^ m * Tot := by
      rw [pow_mul]
      exact le_trans hb0 (Nat.mul_le_mul_right Tot (choose_le_two_pow m (k p)))
    have hpowexp : 2 ^ (m + L) ≤ 2 ^ (ell * k p) :=
      Nat.pow_le_pow_right (by omega) (le_of_lt hkexp)
    have hb2 : (bad p).card * (2 ^ L * 2 ^ m) ≤ Tot * 2 ^ m := by
      calc (bad p).card * (2 ^ L * 2 ^ m) = (bad p).card * 2 ^ (m + L) := by
            rw [pow_add]; ring
        _ ≤ (bad p).card * 2 ^ (ell * k p) := Nat.mul_le_mul_left _ hpowexp
        _ ≤ 2 ^ m * Tot := hb1
        _ = Tot * 2 ^ m := Nat.mul_comm _ _
    have hcancel : (bad p).card * 2 ^ L * 2 ^ m ≤ Tot * 2 ^ m := by
      simpa [mul_assoc] using hb2
    exact Nat.le_of_mul_le_mul_right hcancel (by positivity)
  have hsum : (∑ p ∈ T, (bad p).card) * 2 ^ L ≤ T.card * Tot := by
    rw [Finset.sum_mul]
    calc ∑ p ∈ T, (bad p).card * 2 ^ L
        ≤ ∑ _p ∈ T, Tot := Finset.sum_le_sum fun p hp => hbad p hp
      _ = T.card * Tot := by rw [Finset.sum_const, smul_eq_mul]
  have hunion : (T.biUnion bad).card < Tot := by
    have hcard := Finset.card_biUnion_le (s := T) (t := bad)
    have hstrict : (∑ p ∈ T, (bad p).card) < Tot := by
      have hmul : (∑ p ∈ T, (bad p).card) * 2 ^ L < Tot * 2 ^ L := by
        calc (∑ p ∈ T, (bad p).card) * 2 ^ L ≤ T.card * Tot := hsum
          _ < 2 ^ L * Tot := Nat.mul_lt_mul_of_lt_of_le hTL (le_refl Tot) hTotpos
          _ = Tot * 2 ^ L := Nat.mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul
    exact lt_of_le_of_lt hcard hstrict
  have hne : ((T.biUnion bad)ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, ← hTot]
    omega
  obtain ⟨D, hD⟩ := hne
  refine ⟨D, fun p hpcod hpQ => ?_⟩
  have hpT : p ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpcod, hpQ⟩
  have hnotbad : D ∉ bad p := fun hbadD =>
    Finset.mem_compl.1 hD (Finset.mem_biUnion.2 ⟨p, hpT, hbadD⟩)
  have hcount : ((zoom ell Q p.W).filter fun N => D N = target p N).card < k p := by
    by_contra hcon
    push Not at hcon
    exact hnotbad (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
  have hfloor : ((zoom ell Q p.W).filter fun N => D N = target p N).card
      ≤ ⌊ε * ((zoom ell Q p.W).card : ℝ)⌋₊ := Nat.lt_succ_iff.1 hcount
  have hreal : (((zoom ell Q p.W).filter fun N => D N = target p N).card : ℝ)
      ≤ ε * (zoom ell Q p.W).card :=
    le_trans (by exact_mod_cast hfloor) (Nat.floor_le (by positivity))
  refine le_trans (le_of_eq ?_) hreal
  apply congrArg (fun S : Finset (GrVertex ell V) => (S.card : ℝ))
  ext N
  simp only [Finset.mem_filter]
  refine and_congr_right fun hN => ?_
  have hNW : (N : Submodule F2 V) ≤ p.W := (mem_zoom.1 hN).2
  simp [agreesWith, hNW, target]

/-- **Removal of `nil` entries**: the `LIST` analogue of TR26-179's own Lemma E.2.

Pad each `nil` entry of `F` with an independent uniformly random functional.  For a *fixed* pair
`(f, W)` the padded entries agree with `f|_L` with probability `2^{-ℓ}` each, so by Chernoff the
agreement they contribute to any one window exceeds `ε` with probability
`exp(-Ω(ε · |window|))`, and a union bound over the `≤ 2^{n(w+2)}` pairs of codimension at most
`w` (`UniqueGames.DKKMS.card_pairs_codim_le`) fixes one padding that is `ε`-sparse in every window
at once.  Every window `Zoom[Q, W]` with `codim W ≤ w` has size at least `2^{(ℓ-q)(n-w-ℓ)}`, far
larger than the union bound needs.

For `Q = ⊥` this is `UniqueGames.DKKMS.exists_table_with_small_window_agreement`, built on
`UniqueGames.DKKMS.card_agree_ge_assignment_le` (the binomial tail) and
`UniqueGames.DKKMS.card_pairs_codim_le` (the union-bound count).  Here the same argument runs with
the windows `zoom ell Q p.W` in place of `zoom ell ⊥ p.W` (`exists_table_small_zoom_agreement`);
the one new input is the lower bound on the size of a `Q`-window, `Grassmann.card_zoom_eq_grCard`
composed with `Grassmann.pow_le_grCard`.  The padding is then `F₀ L := (F L).getD (D L)`, and the
excess over a window is supported on `{L : F L = nil ∧ D L = f|_L}`, i.e. on `D`'s sparsity.

The largeness quantifiers cannot be dropped: without `ell ≥ ℓ₀` the sparsity threshold `ε` cannot
be reached (DKKMS takes `ε = 2/ℓ`, which is why `ℓ` must be large relative to the margin), and
without `n ≥ n₀` the union bound over pairs does not beat the tail. -/
theorem exists_nilPadding_small_excess :
    ∀ (q w : ℕ) (ε : ℝ), 0 < ε →
      ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ (F : PartialAssignment V ell) (Q : Gr V q),
            ∃ F₀ : Assignment ell V, IsNilPadding F₀ F ∧
              ∀ p : Pair V, submoduleCodim p.W ≤ w →
                zoomProb ell (Q : Submodule F2 V) p.W
                    (AgreesWithPair (PartialAssignment.ofTotal F₀) p)
                  ≤ zoomProb ell (Q : Submodule F2 V) p.W (AgreesWithPair F p) + ε := by
  classical
  intro q w ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (q + w + 3) m, ?_⟩
  intro ell hell
  refine ⟨(w + 3) * (w + ell) + 1, ?_⟩
  intro n hn V _ _ _ _ hV F Q
  have hqw : q + w + 3 ≤ ell := le_trans (le_max_left _ _) hell
  have hεell : 2 ≤ (ell : ℝ) * ε := by
    have hmR : (m : ℝ) ≤ (ell : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hell
    have hlt : 2 / ε < (ell : ℝ) := lt_of_lt_of_le hm hmR
    rw [div_lt_iff₀ hε] at hlt
    linarith
  have hdim : (w + 3) * (w + ell) + 1 ≤ Module.finrank F2 V := by rw [hV]; omega
  obtain ⟨D, hD⟩ := exists_table_small_zoom_agreement q w ell ε hqw hεell V
    (Q : Submodule F2 V) Q.2 hdim
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Assignment ell V, ∀ L, F₀ L = (F L).getD (D L) :=
    ⟨fun L => (F L).getD (D L), fun _ => rfl⟩
  refine ⟨F₀, fun L f hLf => by rw [hF₀, hLf]; rfl, ?_⟩
  intro p hpcod
  -- the three counted sets inside the window
  set Z := zoom ell (Q : Submodule F2 V) p.W with hZ
  set S₀ := Z.filter (AgreesWithPair F p) with hS₀def
  set S₁ := Z.filter (AgreesWithPair (PartialAssignment.ofTotal F₀) p) with hS₁def
  set S₂ := Z.filter (fun N => agreesWith D p N = 1) with hS₂def
  have hmem₀ : ∀ L, L ∈ S₀ ↔ L ∈ Z ∧ AgreesWithPair F p L := fun L => Finset.mem_filter
  have hmem₁ : ∀ L, L ∈ S₁ ↔
      L ∈ Z ∧ AgreesWithPair (PartialAssignment.ofTotal F₀) p L := fun L => Finset.mem_filter
  rw [zoomProb_eq_card_div ell _ p.W _ S₁ hmem₁, zoomProb_eq_card_div ell _ p.W _ S₀ hmem₀]
  -- the excess is supported on the padded entries, hence on `S₂`
  have hsplit : S₁ ⊆ S₀ ∪ S₂ := by
    intro L hL
    obtain ⟨hLZ, hLW, hval⟩ := (hmem₁ L).1 hL
    have hval' : F₀ L = resLE hLW p.g := Option.some_injective _ hval
    rw [hF₀] at hval'
    rcases hFL : F L with _ | f
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hLZ, ?_⟩)
      rw [hFL] at hval'
      simp only [Option.getD_none] at hval'
      rw [agreesWith, dite_eq_left hLW, ite_eq_left hval']
    · refine Finset.mem_union_left _ ((hmem₀ L).2 ⟨hLZ, hLW, ?_⟩)
      rw [hFL] at hval' ⊢
      exact congrArg Option.some hval'
  have hcards : (S₁.card : ℝ) ≤ (S₀.card : ℝ) + (S₂.card : ℝ) := by
    have := Finset.card_le_card hsplit
    have hun := Finset.card_union_le S₀ S₂
    exact_mod_cast le_trans this hun
  have hsparse : (S₂.card : ℝ) ≤ ε * (Z.card : ℝ) := by
    by_cases hpQ : (Q : Submodule F2 V) ≤ p.W
    · exact hD p hpcod hpQ
    · have hZempty : Z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
        exact hpQ (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
      rw [hS₂def, hZempty]
      simp
  rcases Nat.eq_zero_or_pos Z.card with hc | hc
  · have hS₁0 : S₁.card = 0 := by
      have : S₁ ⊆ Z := Finset.filter_subset _ _
      have := Finset.card_le_card this
      omega
    rw [hc, hS₁0]
    simp only [Nat.cast_zero, div_zero, zero_add]
    exact le_of_lt hε
  · have hcR : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hc
    rw [div_le_iff₀ hcR, add_mul, div_mul_cancel₀ _ (ne_of_gt hcR)]
    linarith

/-- **The two-threshold `Q`-relative list bound**, for *total* tables.

This is `UniqueGames.DKKMS.card_qList_le` with the occurrence threshold and the maximality
threshold separated by an additive margin.  The separation is forced by `nil`-padding (see the
section docstring), and the sunflower proof already allows it:
`UniqueGames.DKKMS.false_of_large_list_sharp` has `τocc` and `τmax` as independent arguments, and
`UniqueGames.DKKMS.card_twoThresholdFamily_le` is this statement at `Q = ⊥`.
`UniqueGames.DKKMS.tau_add_slack_le_betaOf` supplies the estimate `τ_{i-s} + ε ≤ betaOf τ i` for
`ε ≤ τ₀¹²/10⁹`, which is why the margin is `listMargin C w`.

The hypothesis is `2ε ≤ listMargin C w`, not `ε ≤ listMargin C w`: the `Q`-erasure of
`UniqueGames.DKKMS.card_qList_le_of_le_one` already uses an additive `2/(ℓ-q)` of that margin
(`UniqueGames.DKKMS.exists_table_with_small_window_agreement`), and the two costs add
(`UniqueGames.DKKMS.occursQ_pull_of_occurs_erased_add`).  Halving leaves room for both and costs
nothing, since `ℓ₀` can be taken large enough that `2/(ℓ-q) ≤ listMargin C w / 2`.

The bound is the source's, `(w+1)·2^{8w²ℓ}/τ_w^{e w}` with the exact `2^q` zoom-in factor and the
`w+1` absorbed (`UniqueGames.DKKMS.size_threshold_le_no_prefactor`).

Stated over `Set (Pair V)` rather than `Finset`: `finite_pair` guarantees that every `Nat.card`
here is a true cardinality. -/
theorem card_twoThresholdLIST_le :
    ∀ (q w : ℕ) (C : ℝ), 0 < C → C ≤ 1 →
      ∃ e : ℕ → ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ τ : ℕ → ℝ, τ w = C → (∀ i < w, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ ε : ℝ, 0 ≤ ε → 2 * ε ≤ listMargin C w →
              ∀ (F₀ : Assignment ell V) (Q : Gr V q) (S : Set (Pair V)),
                (∀ p ∈ S, Occurring ell w τ (Q : Submodule F2 V)
                  (PartialAssignment.ofTotal F₀) p) →
                (∀ p ∈ S, ∀ p' : Pair V, PairLT p p' →
                  ¬ Occurring ell w (fun i => τ i + ε) (Q : Submodule F2 V)
                    (PartialAssignment.ofTotal F₀) p') →
                (Nat.card S : ℝ) ≤ 2 ^ q * 2 ^ (8 * w ^ 2 * ell) / C ^ e w := by
  classical
  intro q w C hC hC1
  obtain ⟨e, listEll0, hlist⟩ := card_twoThresholdFamily_le w C hC hC1
  set a : ℝ := (1 / 10 ^ 9 * C) ^ (12 ^ w) with hadef
  have ha : 0 < a := by rw [hadef]; positivity
  have hmargin : 0 < a ^ 12 / 10 ^ 9 := by positivity
  have hmarginEq : listMargin C w = a ^ 12 / 10 ^ 9 := rfl
  obtain ⟨mN, hmN⟩ := exists_nat_gt (4 / (a ^ 12 / 10 ^ 9))
  refine ⟨e, q + max listEll0 (max (w + 4) mN), ?_⟩
  intro ell hell
  set ell' := ell - q with hell'def
  have hqell : q ≤ ell := by omega
  have hell'big : max listEll0 (max (w + 4) mN) ≤ ell' := by rw [hell'def]; omega
  have hell'list : listEll0 ≤ ell' := le_trans (le_max_left _ _) hell'big
  have hell'w : w + 4 ≤ ell' :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hell'big)
  have hmell' : mN ≤ ell' :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hell'big)
  have hell'pos : (0 : ℝ) < (ell' : ℝ) := by
    have : 0 < ell' := by omega
    exact_mod_cast this
  have hslack : 2 / (ell' : ℝ) ≤ a ^ 12 / 10 ^ 9 / 2 := by
    have hmR : (mN : ℝ) ≤ (ell' : ℝ) := by exact_mod_cast hmell'
    have hlt : 4 / (a ^ 12 / 10 ^ 9) < (ell' : ℝ) := lt_of_lt_of_le hmN hmR
    rw [div_lt_iff₀ hmargin] at hlt
    rw [div_le_iff₀ hell'pos]
    linarith
  obtain ⟨listN0, hlist'⟩ := hlist ell' hell'list
  refine ⟨q + max listN0 (ell' * (w + ell') + 1), ?_⟩
  intro n hn V _ _ _ _ hV τ hτw hrec ε hεnn hεm F₀ Q S hSocc hSmax
  -- the family as a `Finset`
  have _ : Fintype (Pair V) := Fintype.ofFinite _
  set SF : Finset (Pair V) := S.toFinset with hSFdef
  have hmemSF : ∀ p, p ∈ SF ↔ p ∈ S := fun p => Set.mem_toFinset
  have hcardS : (Nat.card S : ℝ) = (SF.card : ℝ) := by
    rw [Nat.card_eq_fintype_card, hSFdef, Set.toFinset_card]
  rw [hcardS]
  -- a complement of `Q`
  obtain ⟨U, -, hQUraw, hQUbotRaw⟩ := exists_compl_inf
    (W := (Q : Submodule F2 V)) (H := (⊤ : Submodule F2 V))
  have hQU : (Q : Submodule F2 V) ⊔ U = ⊤ := by simpa using hQUraw
  have hQUbot : (Q : Submodule F2 V) ⊓ U = ⊥ := by simpa using hQUbotRaw
  have hQrank : Module.finrank F2 (Q : Submodule F2 V) = q := Q.2
  have hUrank : Module.finrank F2 U = n - q := by
    have hdim := finrank_complement hQU hQUbot
    rw [hV, hQrank] at hdim
    omega
  have hnU : max listN0 (ell' * (w + ell') + 1) ≤ n - q := by omega
  have hnUlist : listN0 ≤ n - q := le_trans (le_max_left _ _) hnU
  have hnUtable : ell' * (w + ell') + 1 ≤ Module.finrank F2 ↥U := by
    rw [hUrank]
    exact le_trans (le_max_right _ _) hnU
  -- the threshold vector
  have hpos : ∀ j, j ≤ w → 0 < τ j := fun j hj => tau_pos hC hτw hrec hj
  have hle1 : ∀ j, j ≤ w → τ j ≤ 1 := fun j hj => tau_le_one_of_le hC hC1 hτw hrec hj
  have ha0 : a ≤ τ 0 := by
    rw [hadef]
    have := tau_zero_ge hrec hpos
    rwa [hτw] at this
  have halow : ∀ j, j ≤ w → a ≤ τ j := fun j hj =>
    le_trans ha0 (tau_le_tau hC hC1 hτw hrec (Nat.zero_le j) hj)
  have hεtot : ε + 2 / (ell' : ℝ) ≤ a ^ 12 / 10 ^ 9 := by
    rw [hmarginEq] at hεm
    linarith
  -- the source data, as `Finset` statements
  have hSFocc : ∀ p ∈ SF, Occurring ell w τ (Q : Submodule F2 V)
      (PartialAssignment.ofTotal F₀) p := fun p hp => hSocc p ((hmemSF p).1 hp)
  have hSFmax : ∀ p ∈ SF, ∀ p' : Pair V, PairLT p p' →
      ¬ Occurring ell w (fun i => τ i + ε) (Q : Submodule F2 V)
        (PartialAssignment.ofTotal F₀) p' := fun p hp => hSmax p ((hmemSF p).1 hp)
  have hQW : ∀ p ∈ SF, (Q : Submodule F2 V) ≤ p.W := by
    intro p hp
    by_contra hnot
    have hempty : zoom ell (Q : Submodule F2 V) p.W = ∅ :=
      Finset.eq_empty_of_forall_notMem fun L hL =>
        hnot (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
    have hzero : agrWith F₀ (Q : Submodule F2 V) p = 0 := by
      rw [agrWith, hempty, Probability.avgOn, dite_eq_left (by simp)]
    have hocc := occursQ_of_occurring (hSFocc p hp)
    rw [OccursQ, hzero] at hocc
    exact (not_lt_of_ge hocc) (hpos _ (hSFocc p hp).1)
  -- the per-class bound
  set R : ℝ := 2 ^ (8 * w ^ 2 * ell') / C ^ e w with hRdef
  have hclass : ∀ lam : LocalFun (Q : Submodule F2 V),
      ((SF.filter fun p => classOfPair (Q : Submodule F2 V) p = lam).card : ℝ) ≤ R := by
    intro lam
    obtain ⟨lamhat, hlamhat⟩ := lam.exists_extend
    obtain ⟨D, hD⟩ := exists_table_with_small_window_agreement w ell' hell'w ↥U hnUtable
    set Sl := SF.filter fun p => classOfPair (Q : Submodule F2 V) p = lam with hSldef
    have hSlSF : ∀ p ∈ Sl, p ∈ SF := fun p hp => (Finset.mem_filter.1 hp).1
    have hclassEq : ∀ p, ∀ hp : p ∈ Sl, resLE (hQW p (hSlSF p hp)) p.g = lam := by
      intro p hp
      have hc := (Finset.mem_filter.1 hp).2
      rw [classOfPair, dite_eq_left (hQW p (hSlSF p hp))] at hc
      exact hc
    set E := Sl.image (erasedPair U lamhat) with hEdef
    have hcardE : E.card = Sl.card := by
      apply Finset.card_image_iff.2
      intro p₁ hp₁ p₂ hp₂ heq
      exact erasedPair_injective_on_class hQU hQUbot lamhat lam
        (hQW p₁ (hSlSF p₁ hp₁)) (hQW p₂ (hSlSF p₂ hp₂)) (hclassEq p₁ hp₁) (hclassEq p₂ hp₂) heq
    have hEcod : ∀ p ∈ E, submoduleCodim p.W ≤ w := by
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hp
      rw [erasedPair, submoduleCodim_traceSub hQU hQUbot hQrank (hQW p0 (hSlSF p0 hp0))]
      exact (hSFocc p0 (hSlSF p0 hp0)).1
    have hEocc : ∀ p ∈ E,
        Occurs (erasedAssignment hqell hQUbot hQrank F₀ lamhat lam D) τ p := by
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hp
      exact occurs_erased_of_occursQ hqell hQU hQUbot hQrank (hQW p0 (hSlSF p0 hp0))
        F₀ lamhat lam hlamhat D (hclassEq p0 hp0) τ
        (occursQ_of_occurring (hSFocc p0 (hSlSF p0 hp0)))
    have hEmax : ∀ p ∈ E, ∀ p', StrictlyExtends p p' →
        ¬ Occurs (erasedAssignment hqell hQUbot hQrank F₀ lamhat lam D)
          (fun j => τ j + ε + 2 / (ell' : ℝ)) p' := by
      intro p hp p' hext hocc
      obtain ⟨p0, hp0, hpEq⟩ := Finset.mem_image.1 hp
      subst hpEq
      have hp'cod : submoduleCodim p'.W ≤ w := by
        have hlecod := submoduleCodim_le_of_le (U := (erasedPair U lamhat p0).W)
          (W := p'.W) hext.2.1
        exact le_trans hlecod (hEcod _ (Finset.mem_image.2 ⟨p0, hp0, rfl⟩))
      obtain ⟨g, hg⟩ := p'.g.exists_extend
      have hDbad := hD p' hp'cod
      have hglobal : (((zoom ell' (⊥ : Submodule F2 ↥U) p'.W).filter
          fun N : GrVertex ell' ↥U => D N = globalRes g (N : Submodule F2 ↥U)).card : ℝ)
          ≤ (2 / (ell' : ℝ)) * (zoom ell' (⊥ : Submodule F2 ↥U) p'.W).card := by
        refine le_trans (le_of_eq ?_) hDbad
        apply congrArg (fun T : Finset (GrVertex ell' ↥U) => (T.card : ℝ))
        ext N
        simp only [Finset.mem_filter]
        refine and_congr_right fun hN => ?_
        have hNW : (N : Submodule F2 ↥U) ≤ p'.W := (mem_zoom.1 hN).2
        have hres : globalRes g (N : Submodule F2 ↥U) = resLE hNW p'.g := by
          rw [← hg]; rfl
        rw [agreesWith, dite_eq_left hNW, hres]
        constructor
        · intro hDN; rw [ite_eq_left hDN]
        · intro hDN
          by_cases heq : D N = resLE hNW p'.g
          · exact heq
          · rw [ite_eq_right heq] at hDN
            exact absurd hDN zero_ne_one
      have hpullOcc := occursQ_pull_of_occurs_erased_add hqell hQU hQUbot hQrank
        F₀ lamhat lam hlamhat D g hg (fun i => τ i + ε) (2 / (ell' : ℝ)) (by positivity)
        hglobal hocc
      have hpullQ : (Q : Submodule F2 V) ≤ (pullPair hQUbot p'.g lamhat lam).W := le_sup_left
      have htrace : traceSub U (pullPair hQUbot p'.g lamhat lam).W = p'.W :=
        traceSub_sup_liftSub hQUbot p'.W
      have hcodpull : submoduleCodim (pullPair hQUbot p'.g lamhat lam).W
          = submoduleCodim p'.W := by
        have h := submoduleCodim_traceSub hQU hQUbot hQrank hpullQ
        exact (htrace ▸ h).symm
      have hpullExt := strictlyExtends_pullPair hQU hQUbot (hQW p0 (hSlSF p0 hp0))
        (hclassEq p0 hp0) lamhat hext.1 hext.2.2
      exact hSFmax p0 (hSlSF p0 hp0) _ (pairLT_iff_strictlyExtends.2 hpullExt)
        (occurring_of_occursQ (by rw [hcodpull]; exact hp'cod) hpullOcc)
    have hcompat : ∀ i, 1 ≤ i → i ≤ w → ∀ s, 1 ≤ s → s ≤ i →
        (fun j => τ j + ε + 2 / (ell' : ℝ)) (i - s) ≤ betaOf τ i := by
      intro i hi hiw s hs hsi
      have := tau_add_slack_le_betaOf hrec hpos hle1 halow (le_of_lt ha) hεtot hs hsi hiw
      simpa using by linarith
    have hbound := hlist' (n - q) hnUlist ↥U hUrank τ hτw hrec
      (fun j => τ j + ε + 2 / (ell' : ℝ)) hcompat
      (erasedAssignment hqell hQUbot hQrank F₀ lamhat lam D) E hEcod hEocc hEmax
    rw [← hcardE]
    exact hbound
  -- summing over the `2^q` classes
  have hpartition : (SF.card : ℝ) = ∑ lam : LocalFun (Q : Submodule F2 V),
      ((SF.filter fun p => classOfPair (Q : Submodule F2 V) p = lam).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := classOfPair (Q : Submodule F2 V))
      (t := (Finset.univ : Finset (LocalFun (Q : Submodule F2 V))))
      (fun p _ => Finset.mem_univ _)]
    push_cast
    simp
  rw [hpartition]
  calc ∑ lam : LocalFun (Q : Submodule F2 V),
        ((SF.filter fun p => classOfPair (Q : Submodule F2 V) p = lam).card : ℝ)
      ≤ ∑ _lam : LocalFun (Q : Submodule F2 V), R := Finset.sum_le_sum fun lam _ => hclass lam
    _ = 2 ^ q * R := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        natCard_localFun, hQrank]
      norm_num
    _ ≤ 2 ^ q * 2 ^ (8 * w ^ 2 * ell) / C ^ e w := by
      rw [hRdef]
      have hexp : 8 * w ^ 2 * ell' ≤ 8 * w ^ 2 * ell :=
        Nat.mul_le_mul_left (8 * w ^ 2) (by omega)
      have hp : (2 : ℝ) ^ (8 * w ^ 2 * ell') ≤ 2 ^ (8 * w ^ 2 * ell) :=
        pow_le_pow_right₀ (by norm_num) hexp
      have hden : 0 < C ^ e w := by positivity
      rw [mul_div_assoc]
      gcongr

/-! ### Lemma 3.6, in the form §6.5 uses -/

/-- **Lemma 3.6 of TR26-179, in the weaker form §6.5 uses**, proved from
`exists_nilPadding_small_excess` and `card_twoThresholdLIST_le`: for `0 < C ≤ 1` there are `e`
and `ℓ₀` such that for `ℓ ≥ ℓ₀` and `n` large enough, every table `F` on `𝔽₂`-space of dimension `n`
and every `q`-dimensional `Q` satisfy `|LIST| ≤ 2^q · 2^{8w²ℓ} / C^{e w}`, where `τ_w = C` and
`τ_i = 10⁻⁹ τ_{i+1}¹²`.

Relative to the printed `CardListLeClaim` this statement

* keeps *partial (`nil`-valued) tables*, which §6.5 needs: `nil` entries matter in Claim 6.58's
  second event, and a padding error cannot be absorbed after conditioning on a window of mass
  `≈ 2^{-2q₀ℓ₁}`;
* keeps the *zoom-in modulo `Q`*, which §6.5 needs: Alice's whole §6.5 strategy is `Q'`-relative;
* replaces the general `τ⃗` by the *pinned recursion* `τ_i = 10⁻⁹ τ_{i+1}¹²` of [DKK+25], which
  §6.5 does not need: the recursion row of Table 1 is used nowhere else, so that row of Table 1 is
  replaced by this one;
* carries the *largeness conditions* of [DKK+25] in its quantifier order
  (`∀ ℓ ≥ ℓ₀, ∃ n₀, ∀ n ≥ n₀`), which §6.5 does not need: Condition 3.9 already fixes `q₀`,
  `τ_{2q₀}`, `ℓ₁`, then `k, t` (hence `n`) in that order, so the two extra rows `ℓ₁ ≥ ℓ₀` and
  `t ≥ n₀(ℓ₁)` keep Table 1's "each row lower-bounds a parameter appearing in no earlier row"
  shape, and a witness can be built in the same way as `condition39Witness`.

Intended instantiation: `V = 𝒱(ℰ)`, `ell = ℓ₁`, `w = 2q₀`, `q = dim Q' ∈ {q₀-1, q₀}`,
`C = τ_{2q₀}`, and `F` the pruned Alice table of Definition 6.55. -/
theorem card_LIST_le' :
    ∀ (q w : ℕ) (C : ℝ), 0 < C → C ≤ 1 →
      ∃ e : ℕ → ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ τ : ℕ → ℝ, τ w = C → (∀ i < w, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ (F : PartialAssignment V ell) (Q : Gr V q),
              (Nat.card (LIST ell w τ (Q : Submodule F2 V) F) : ℝ)
                ≤ 2 ^ q * 2 ^ (8 * w ^ 2 * ell) / C ^ e w := by
  intro q w C hC hC1
  obtain ⟨e, ℓ₁, hlist⟩ := card_twoThresholdLIST_le q w C hC hC1
  have hmarg : (0 : ℝ) < listMargin C w / 2 := by
    have := listMargin_pos hC w; linarith
  obtain ⟨ℓ₂, hpad⟩ := exists_nilPadding_small_excess q w (listMargin C w / 2) hmarg
  refine ⟨e, max ℓ₁ ℓ₂, ?_⟩
  intro ell hell
  obtain ⟨n₁, hlist'⟩ := hlist ell (le_trans (le_max_left _ _) hell)
  obtain ⟨n₂, hpad'⟩ := hpad ell (le_trans (le_max_right _ _) hell)
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn V _ _ _ _ hV τ hτw hrec F Q
  obtain ⟨F₀, hpadding, hexcess⟩ :=
    hpad' n (le_trans (le_max_right _ _) hn) V hV F Q
  refine hlist' n (le_trans (le_max_left _ _) hn) V hV τ hτw hrec (listMargin C w / 2)
    (le_of_lt hmarg) (by linarith) F₀ Q (LIST ell w τ (Q : Submodule F2 V) F)
    (fun p hp => occurring_ofTotal_of_isNilPadding hpadding hp.1) ?_
  intro p hp p' hlt
  exact not_occurring_ofTotal_of_small_excess
    (hexcess p' (le_trans (submoduleCodim_le_of_le (pairLT_iff_strictlyExtends.mp hlt).2.1)
      hp.1.1))
    (hp.2 p' hlt)

/-- The numeric step turning `card_LIST_le'`'s bound into the paper's `exp(K w² ℓ)`.

The only nontrivial input is `hrow`, `e w · log(1/τ_w) ≤ w² ℓ`, which is the Table 1 row
`ℓ₁ ≥ C log₂(1/τ₀)`: the pinned recursion gives `τ₀ ≈ (10⁻⁹τ_w)^{12^w}`, so
`log(1/τ₀) ≈ 12^w log(1/τ_w)` and the row dominates `e w · log(1/τ_w)` with `e w = 12^w`.  The
rest is `8 log 2 < 5.6` and `q ≤ ℓ ≤ w²ℓ`, with `K ≥ 40` absorbing the total `< 7.3`. -/
theorem le_exp_of_listBound {q w ell ew : ℕ} {C K B : ℝ}
    (hC : 0 < C) (hw : 1 ≤ w) (hq : q ≤ ell) (hK : 40 ≤ K)
    (hrow : -((ew : ℝ) * Real.log C) ≤ (w : ℝ) ^ 2 * ell)
    (hB : B ≤ 2 ^ q * 2 ^ (8 * w ^ 2 * ell) / C ^ ew) :
    B ≤ Real.exp (K * (w : ℝ) ^ 2 * ell) := by
  refine le_trans hB ?_
  have hX : (0 : ℝ) < 2 ^ q * 2 ^ (8 * w ^ 2 * ell) / C ^ ew := by positivity
  rw [← Real.log_le_iff_le_exp hX, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hL : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hLpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hwsq : (1 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
  have hell : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
  have hq' : (q : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hq
  set A : ℝ := (w : ℝ) ^ 2 * ell with hA
  have hAnn : 0 ≤ A := by positivity
  have hellA : (ell : ℝ) ≤ A := by nlinarith
  have hqA : (q : ℝ) ≤ A := le_trans hq' hellA
  have hcast : ((8 * w ^ 2 * ell : ℕ) : ℝ) = 8 * A := by push_cast [hA]; ring
  rw [hcast]
  have h1 : (q : ℝ) * Real.log 2 ≤ A * 0.6931471808 := by nlinarith
  have h2 : 8 * A * Real.log 2 ≤ 8 * A * 0.6931471808 := by nlinarith
  have h4 : 40 * A ≤ K * A := by nlinarith
  linarith

/-- Reciprocal form: an upper bound `exp M` on a positive quantity is a lower bound `exp (-M)`
on its reciprocal.  This is the shape in which Claim 6.58 of TR26-179 uses the list bound. -/
theorem exp_neg_le_one_div {c M : ℝ} (hc : 0 < c) (h : c ≤ Real.exp M) :
    Real.exp (-M) ≤ 1 / c := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hc h

/-- **Lemma 3.6 in the paper's own shape.**  `card_LIST_le'` composed with
`le_exp_of_listBound`: under the Table 1 row `hrow` (which is `ℓ₁ ≥ C log₂(1/τ₀)`, see
`le_exp_of_listBound`) the list has size at most `exp(K w² ℓ)` for every `K ≥ 40`.

At `w = 2q₀` and `K = C` this is the bound Claim 6.58's first event uses, in the form
`1 / |LIST^τ⃗_{Q'}(F)| ≥ exp(-C(2q₀)²ℓ₁)` (`exp_neg_le_one_div`, with the positivity of the
cardinality supplied by `nonempty_LIST_of_occurring` and `finite_LIST`). -/
theorem card_LIST_le_exp :
    ∀ (q w : ℕ) (C : ℝ), 0 < C → C ≤ 1 →
      ∃ e : ℕ → ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
          Module.finrank F2 V = n →
          ∀ τ : ℕ → ℝ, τ w = C → (∀ i < w, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ K : ℝ, 40 ≤ K → 1 ≤ w → q ≤ ell →
              -((e w : ℝ) * Real.log C) ≤ (w : ℝ) ^ 2 * ell →
              ∀ (F : PartialAssignment V ell) (Q : Gr V q),
                (Nat.card (LIST ell w τ (Q : Submodule F2 V) F) : ℝ)
                  ≤ Real.exp (K * (w : ℝ) ^ 2 * ell) := by
  intro q w C hC hC1
  obtain ⟨e, ℓ₀, h⟩ := card_LIST_le' q w C hC hC1
  refine ⟨e, ℓ₀, fun ell hell => ?_⟩
  obtain ⟨n₀, h'⟩ := h ell hell
  exact ⟨n₀, fun n hn V _ _ _ _ hV τ hτw hrec K hK hw hq hrow F Q =>
    le_exp_of_listBound hC hw hq hK hrow (h' n hn V hV τ hτw hrec F Q)⟩

namespace Sunflower

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Definition 3.7 and Lemma 3.8: sunflowers of zoom-outs -/

/-- **Definition 3.7** of TR26-179.  `(W, W₁, …, W_m)` forms a *sunflower* with relative
codimension `s` when every `W_i` sits inside `W` with `codim_W(W_i) = s`, and distinct petals
meet in the smallest possible dimension, `codim_W(W_i ∩ W_j) = 2s`.

The petals are collected as a `Finset`, which is the paper's "`W₁, …, W_m` distinct". -/
structure IsSunflower (W : Submodule F2 V) (T : Finset (Submodule F2 V)) (s : ℕ) : Prop where
  /-- Every petal lies inside `W`. -/
  petal_le : ∀ Wi ∈ T, Wi ≤ W
  /-- Every petal has relative codimension `s` in `W`. -/
  petal_codim : ∀ Wi ∈ T, relCodim W Wi = s
  /-- Distinct petals meet in relative codimension `2s`, the smallest possible. -/
  pair_codim : ∀ Wi ∈ T, ∀ Wj ∈ T, Wi ≠ Wj → relCodim W (Wi ⊓ Wj) = 2 * s

variable [Finite V] [Module.Finite F2 V]

/-- **Lemma 3.8** of TR26-179 ([DKK+25]).  Let `W₁, …, W_N ⊆ X` be distinct subspaces of
codimension `r`, and let `m` satisfy `(m · 2^r)^r ≤ N`.  Then some subspace `W ⊆ X` of
codimension `r - s < r` contains `m` of the `W_i`, and those `m` petals form a sunflower with
relative codimension `s` inside `W`.

This is proved from `UniqueGames.DKKMS.sunflower_codim`, which is the same statement in the
"`dim V = dim W + codim`" form.  The side conditions `1 ≤ r` and `2 ≤ m` are the ones that lemma
needs: they are implicit in the paper's conclusion, since `codim W = r - s < r` forces `r ≥ 1` and
the pairwise clause is vacuous below two petals. -/
theorem exists_sunflower {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m)
    (𝒲 : Finset (Submodule F2 V))
    (hcodim : ∀ Wi ∈ 𝒲, submoduleCodim Wi = r)
    (hN : (m * 2 ^ r) ^ r ≤ 𝒲.card) :
    ∃ T ⊆ 𝒲, T.card = m ∧ ∃ (W : Submodule F2 V) (s : ℕ),
      0 < s ∧ s ≤ r ∧ submoduleCodim W = r - s ∧ IsSunflower W T s := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- rewrite the codimension hypothesis without truncated subtraction
  have hrank : ∀ Wi ∈ 𝒲, Module.finrank F2 V = Module.finrank F2 Wi + r := by
    intro Wi hWi
    have hle : Module.finrank F2 Wi ≤ Module.finrank F2 V := Submodule.finrank_le Wi
    have := hcodim Wi hWi
    rw [submoduleCodim] at this
    omega
  obtain ⟨T, hTsub, hTcard, W, s, hsr, hspos, hWrank, hTle, hTpair⟩ :=
    sunflower_codim hr hm 𝒲 hrank hN
  refine ⟨T, hTsub, hTcard, W, s, hspos, hsr, ?_, ?_, ?_, ?_⟩
  · rw [submoduleCodim]; omega
  · exact hTle
  · intro Wi hWi
    have := hrank Wi (hTsub hWi)
    rw [relCodim]
    omega
  · intro Wi hWi Wj hWj hne
    have := hTpair Wi hWi Wj hWj hne
    rw [relCodim]
    omega

end Sunflower

end Hardness.FourToOne
