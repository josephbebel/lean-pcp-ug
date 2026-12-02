import UniqueGames.DKKMS.ListDecoding.CodimSplit
import UniqueGames.DKKMS.Soundness.Players

/-!
# The maximal list as a `Finset`, and its fibres

`card_mList_le`, the list size bound of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a
proof of the 2-to-1 Games Conjecture?*, §3.4, counts `{p ∈ M^τ(F) | codim p.W ≤ r}` with
`Nat.card`, while the sunflower argument (`UniqueGames.DKKMS.ListDecoding.Petals`) works with a
`Finset` of pairs carrying a bound on its fibres over the subspaces.  This file converts between
the two.

The fibre bound is not an extra assumption: the pairs of the list sitting over a fixed `W` are
local functions that `F` occurs at, so the fibre injects into the agreement list of the window
table (`card_occurs_fibre_eq`).  The numeric bound `2/τ_0` (`fibre_le_of_tau_ge`) then follows
from `agreementListCard_le`, proved by a second-moment argument in
`UniqueGames.DKKMS.ListDecoding.AgreementList` and corresponding to Theorem 2.6 of
Khot–Minzer–Safra (KMS), *On independent sets, 2-to-2 games and Grassmann graphs*.

The last section proves the case `r = 0` of the list size bound (`card_mList_le_zero`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-- `Pair V` is a `Fintype`, obtained from its finiteness (`instFinitePair`); it lets the maximal
list be written as a filter of `Finset.univ`. -/
instance instFintypePair : Fintype (Pair V) := Fintype.ofFinite _

open Grassmann Boolean
open Classical in
/-- The maximal pairs `p ∈ MList F τ` with `codim p.W ≤ r`, as a `Finset`. -/
def mListFinset (F : Assignment ell V) (τ : ℕ → ℝ) (r : ℕ) : Finset (Pair V) :=
  Finset.univ.filter fun p => p ∈ MList F τ ∧ submoduleCodim p.W ≤ r

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
@[simp] theorem mem_mListFinset {F : Assignment ell V} {τ : ℕ → ℝ} {r : ℕ} {p : Pair V} :
    p ∈ mListFinset F τ r ↔ p ∈ MList F τ ∧ submoduleCodim p.W ≤ r := by
  simp [mListFinset]

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **The `Nat.card` of `card_mList_le`'s statement is this `Finset`'s cardinality.** -/
theorem card_mListFinset (F : Assignment ell V) (τ : ℕ → ℝ) (r : ℕ) :
    Nat.card {p ∈ MList F τ | submoduleCodim p.W ≤ r} = (mListFinset F τ r).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mListFinset]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp

/-! ## What the list's members satisfy -/

omit [Module.Finite F2 V] in
theorem occurs_of_mem_mListFinset {F : Assignment ell V} {τ : ℕ → ℝ} {r : ℕ} {p : Pair V}
    (hp : p ∈ mListFinset F τ r) : Occurs F τ p :=
  (mem_mListFinset.1 hp).1.1

omit [Module.Finite F2 V] in
theorem codim_of_mem_mListFinset {F : Assignment ell V} {τ : ℕ → ℝ} {r : ℕ} {p : Pair V}
    (hp : p ∈ mListFinset F τ r) : submoduleCodim p.W ≤ r :=
  (mem_mListFinset.1 hp).2

/-! ## The fibre bound -/

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- **The fibre over a subspace injects into that subspace's agreement list.**  A pair of the
list with `p.W = U` is exactly a local function on `U` that `F` occurs at. -/
theorem card_fibre_mListFinset_le (F : Assignment ell V) (τ : ℕ → ℝ) (r : ℕ)
    (U : Submodule F2 V) :
    ((mListFinset F τ r).filter fun p => p.W = U).card
      ≤ Nat.card {g : LocalFun U // Occurs F τ ⟨U, g⟩} := by
  classical
  have hsub : ((mListFinset F τ r).filter fun p => p.W = U)
      ⊆ (Finset.univ.filter fun g : LocalFun U => Occurs F τ ⟨U, g⟩).image
        fun g => (⟨U, g⟩ : Pair V) := by
    intro p hp
    obtain ⟨hpM, hpW⟩ := Finset.mem_filter.1 hp
    have hocc : Occurs F τ p := occurs_of_mem_mListFinset hpM
    obtain ⟨W', g'⟩ := p
    simp only at hpW
    subst hpW
    exact Finset.mem_image.2 ⟨g', Finset.mem_filter.2 ⟨Finset.mem_univ _, hocc⟩, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **The fibre is bounded by an agreement list size.**  Composing with `card_occurs_fibre_eq`:
the fibre over `U` is bounded by the size of the *window table's* agreement list, which
`agreementListCard_le` (KMS Theorem 2.6) controls. -/
theorem card_fibre_mListFinset_le_agreementListCard (F : Assignment ell V) (τ : ℕ → ℝ) (r : ℕ)
    (U : Submodule F2 V) :
    ((mListFinset F τ r).filter fun p => p.W = U).card
      ≤ agreementListCard (windowRestrict F U) (τ (submoduleCodim U)) := by
  rw [← card_occurs_fibre_eq F τ U]
  exact card_fibre_mListFinset_le F τ r U

/-! ## The fibre bound as an explicit number

`card_mList_le` compares `(r+1)·(b·(M·2^r)^r)` with `2^{8r²ℓ}/τ_r^{e r}`, so the fibre bound `b`
has to be a number, not merely "the agreement list size".  `agreementListCard_le`
gives `β/(β² - 2^{-ℓ})`; since that is decreasing in `β` and every threshold is at least `τ_0`,
and since `2^{-ℓ}` is below half of `τ_0²` once `ℓ` is large, the bound is at most `2/τ_0`.

The `∀ U` is unrestricted: for a subspace of codimension above `r` the fibre is empty, because
the list only holds pairs of codimension at most `r`.
-/

open Boolean Grassmann
open Classical in
/-- **`2/τ_0` bounds every fibre.**  If every threshold `τv j`, `j ≤ r`, is at least `τ_0 > 0`
and `2^{-ℓ} < τ_0²/2`, then every fibre of `mListFinset F τv r` has at most `2/τ_0` elements.

The proof bounds the fibre by an agreement list
(`card_fibre_mListFinset_le_agreementListCard`) and applies `agreementListCard_le`
(KMS Theorem 2.6). -/
theorem fibre_le_of_tau_ge {F : Assignment ell V} {τv : ℕ → ℝ} {r : ℕ} {τ0 : ℝ}
    (hτ0 : 0 < τ0) (hlow : ∀ j, j ≤ r → τ0 ≤ τv j)
    (hsmall : (2 : ℝ) ^ (-(ell : ℤ)) < τ0 ^ 2 / 2) (U : Submodule F2 V) :
    ((((mListFinset F τv r).filter fun p => p.W = U).card : ℕ) : ℝ) ≤ 2 / τ0 := by
  classical
  rcases Finset.eq_empty_or_nonempty ((mListFinset F τv r).filter fun p => p.W = U) with he | ⟨p, hp⟩
  · rw [he]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · -- some pair of the list sits over `U`, so `U` has codimension at most `r`
    obtain ⟨hpM, hpW⟩ := Finset.mem_filter.1 hp
    have hcod : submoduleCodim U ≤ r := by
      rw [← hpW]
      exact codim_of_mem_mListFinset hpM
    set β := τv (submoduleCodim U) with hβdef
    have hβ : τ0 ≤ β := hlow _ hcod
    have hβpos : 0 < β := lt_of_lt_of_le hτ0 hβ
    have hsq : τ0 ^ 2 ≤ β ^ 2 := by nlinarith
    have hgap : β ^ 2 / 2 < β ^ 2 - (2 : ℝ) ^ (-(ell : ℤ)) := by nlinarith
    have hgappos : (0 : ℝ) < β ^ 2 - (2 : ℝ) ^ (-(ell : ℤ)) := by nlinarith
    have hext := agreementListCard_le (windowRestrict F U) hβpos (by nlinarith)
    have hfib : ((((mListFinset F τv r).filter fun p => p.W = U).card : ℕ) : ℝ)
        ≤ (agreementListCard (windowRestrict F U) β : ℝ) := by
      exact_mod_cast card_fibre_mListFinset_le_agreementListCard F τv r U
    refine le_trans hfib (le_trans hext ?_)
    rw [div_le_div_iff₀ hgappos hτ0]
    nlinarith [hgap, hβ, hτ0, hβpos]

/-! ## The case `r = 0`

At `r = 0` there is no sunflower: every pair of the list has `W = ⊤`, so the list is exactly the
agreement list of `F` itself.  The bound `card_mList_le` claims is then `1/τ_0`, while
`agreementListCard_le` only gives `τ_0/(τ_0² - 2^{-ℓ})`, which is *strictly larger*.  The claim is
recovered by integrality: the count is a natural number, and a natural number below
`1/τ_0 + o(1)` is below `1/τ_0` once the `o(1)` drops under the fractional gap.
-/

omit [Finite V] [Module.Finite F2 V] in
theorem submoduleCodim_top : submoduleCodim (⊤ : Submodule F2 V) = 0 := by
  rw [submoduleCodim, finrank_top]
  omega

omit [Finite V] in
/-- Codimension zero means the whole space. -/
theorem eq_top_of_codim_zero {W : Submodule F2 V} (h : submoduleCodim W ≤ 0) : W = ⊤ := by
  have hle : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
  have heq : Module.finrank F2 W = Module.finrank F2 V := by
    rw [submoduleCodim] at h
    omega
  exact Submodule.eq_top_of_finrank_eq heq

open Boolean
open Classical in
/-- **At `r = 0` the list is the agreement list of `F` itself.** -/
theorem card_mListFinset_zero_le (F : Assignment ell V) (τ : ℕ → ℝ) :
    (mListFinset F τ 0).card
      ≤ agreementListCard (windowRestrict F (⊤ : Submodule F2 V)) (τ 0) := by
  classical
  have hfilter : ((mListFinset F τ 0).filter fun p => p.W = (⊤ : Submodule F2 V))
      = mListFinset F τ 0 :=
    Finset.filter_true_of_mem fun p hp => eq_top_of_codim_zero (codim_of_mem_mListFinset hp)
  have h := card_fibre_mListFinset_le_agreementListCard F τ 0 (⊤ : Submodule F2 V)
  rw [hfilter, submoduleCodim_top] at h
  exact h

omit [Finite V] [Module.Finite F2 V] in
/-- **The integrality step.**  A natural number below `⌊x⌋ + 1` is below `x`. -/
theorem nat_le_of_lt_floor_add_one {k : ℕ} {B x : ℝ} (hx : 0 ≤ x)
    (hkB : (k : ℝ) ≤ B) (hB : B < (⌊x⌋₊ : ℝ) + 1) : (k : ℝ) ≤ x := by
  have hklt : (k : ℝ) < (⌊x⌋₊ : ℝ) + 1 := lt_of_le_of_lt hkB hB
  have hkle : k ≤ ⌊x⌋₊ := by
    have : (k : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk' : k < ⌊x⌋₊ + 1 := by exact_mod_cast this
    omega
  calc (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hkle
    _ ≤ x := Nat.floor_le hx

open Grassmann Boolean
open Classical in
/-- **`card_mList_le` at `r = 0`.**  The hypothesis `hgap` is what "`ℓ` sufficiently large"
supplies: the bound of `agreementListCard_le` must fall below the next integer above `1/τ_0`. -/
theorem card_mList_le_zero (F : Assignment ell V) (τ : ℕ → ℝ) (hτ : 0 < τ 0)
    (hβ2 : (2 : ℝ) ^ (-(ell : ℤ)) < τ 0 ^ 2)
    (hgap : τ 0 / (τ 0 ^ 2 - (2 : ℝ) ^ (-(ell : ℤ))) < (⌊1 / τ 0⌋₊ : ℝ) + 1) :
    (Nat.card {p ∈ MList F τ | submoduleCodim p.W ≤ 0} : ℝ) ≤ 1 / τ 0 := by
  classical
  rw [card_mListFinset]
  refine nat_le_of_lt_floor_add_one (by positivity) ?_ hgap
  refine le_trans ?_ (agreementListCard_le (windowRestrict F (⊤ : Submodule F2 V)) hτ hβ2)
  exact_mod_cast card_mListFinset_zero_le F τ

end UniqueGames.DKKMS
