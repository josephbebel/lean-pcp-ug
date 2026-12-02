import UniqueGames.DKKMS.ListDecoding.CodimSplit
import UniqueGames.DKKMS.ListDecoding.LocalAgreement
import UniqueGames.DKKMS.ListDecoding.Moreover

/-!
# The list size bound for global functions inside a zoom-out

In the proof of the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*, the
second key inequality bounds the mass of the good event intersected with "neither table value is
on the list of functions that agree with `F` often on `W`".  The bound is the paper's list size
bound for global functions (the second Lemma "List size bound" of §3.4; `offListAgreement_le` in
`UniqueGames.DKKMS.ListDecoding.AgreementList`), but that lemma is stated for an assignment on a
*type*, while the second key inequality concerns the zoom-out `W`.

This file transports the lemma to the zoom-out, as `UniqueGames.DKKMS.AgreementTest.AgrOn` does
for `agrT`: running it on the window table `windowRestrict F W` is running it on `F` confined to
`W` (`offListAgreement_windowRestrict`).  The off-list predicate transports too: being off the
list for the window table is being off the list of *local* functions on `W` that `F` occurs at
(`OffListOn`), by `agrWith_bot_eq_globalAgreement` and `windowRestrict_eq_globalRes_iff`.

The file also writes `W`'s agreement list as a `Finset` (`listFinset`), bounds its size by
`2/β` (`card_listFinset_le`), and proves the claim `∃ i, f|_{W_i} = g_i` at that list
(`exists_eq_resLE_of_lt_avgOn`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## The off-list predicate inside a window -/

/-- `L` is off the `β`-list *of the zoom-out `W`*: no local function on `W` that `F` agrees with
at rate `β` matches the table at `L`. -/
def OffListOn (F : Assignment ell V) (β : ℝ) (W : Submodule F2 V) (L : GrVertex ell V) : Prop :=
  ∀ g : LocalFun W, β ≤ agrWith F (⊥ : Submodule F2 V) ⟨W, g⟩ → ¬ AgreesWith F W g L

omit [Module.Finite F2 V] in
/-- **The off-list events correspond under the window transport.**  An `ℓ`-space `K` of `↥W` is
off the `β`-list of the window table exactly when its image in `V` is off the `β`-list of the
zoom-out `W`. -/
theorem offList_windowRestrict_iff (F : Assignment ell V) (W : Submodule F2 V) (β : ℝ)
    (K : GrVertex ell ↥W) :
    OffList (windowRestrict F W) β K ↔ OffListOn F β W (windowPush W K).1 := by
  constructor
  · intro hoff g hg hA
    refine hoff g (by rwa [← agrWith_bot_eq_globalAgreement]) ?_
    refine (windowRestrict_eq_globalRes_iff F W g K).2 ?_
    obtain ⟨hh, hFL⟩ := hA
    exact hFL
  · intro hoff g hg hK
    refine hoff g (by rwa [agrWith_bot_eq_globalAgreement]) ?_
    exact ⟨(windowPush W K).2.2, (windowRestrict_eq_globalRes_iff F W g K).1 hK⟩

/-! ## The transported statistic -/

open Boolean
open Classical in
/-- The probability bounded by the list size bound for global functions, with both stages
confined to a zoom-out `W`: the probability, over a uniform `b`-space `L'' ≤ W` and two
independent `ℓ`-spaces `L'' ≤ L₁, L₂ ≤ W`, that both labels are off `W`'s `β`-list and agree on
`L''`. -/
def offListAgreementOn (F : Assignment ell V) (β : ℝ) (b : ℕ) (W : Submodule F2 V) : ℝ :=
  Probability.avgOn (zoom b (⊥ : Submodule F2 V) W) fun Lp =>
    Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₁ =>
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₂ =>
        if OffListOn F β W L₁ ∧ OffListOn F β W L₂ then
          agreeOn F (Lp : Submodule F2 V) L₁ L₂ else 0

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **The list size statistic of the window table is the window-confined statistic.**  The outer
average reindexes by `windowGrEquivZoom`, the two inner ones by `windowZoomEquiv`, the agreement
integrand matches by `agreeOn_windowRestrict`, and the off-list condition by
`offList_windowRestrict_iff`. -/
theorem offListAgreement_windowRestrict (F : Assignment ell V) (W : Submodule F2 V) (β : ℝ)
    (b : ℕ) :
    offListAgreement (windowRestrict F W) β b = offListAgreementOn F β b W := by
  classical
  rw [offListAgreement, offListAgreementOn,
    ← avg_eq_avgOn_of_equiv (windowGrEquivZoom (ell := b) W)
      (fun Lp : GrVertex b V => Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₁ =>
        Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) fun L₂ =>
          if OffListOn F β W L₁ ∧ OffListOn F β W L₂ then
            agreeOn F (Lp : Submodule F2 V) L₁ L₂ else 0)]
  congr 1
  funext Lp
  refine avgOn_eq_avgOn_of_equiv (windowZoomEquivFinset (ell := ell) W Lp) _ _ ?_
  intro K₁
  refine avgOn_eq_avgOn_of_equiv (windowZoomEquivFinset (ell := ell) W Lp) _ _ ?_
  intro K₂
  by_cases hoff : OffList (windowRestrict F W) β K₁ ∧ OffList (windowRestrict F W) β K₂
  · rw [ite_eq_left hoff, ite_eq_left ⟨(offList_windowRestrict_iff F W β K₁).1 hoff.1,
      (offList_windowRestrict_iff F W β K₂).1 hoff.2⟩]
    exact agreeOn_windowRestrict F W Lp K₁.1 K₂.1
  · rw [ite_eq_right hoff, ite_eq_right ?_]
    intro hcon
    exact hoff ⟨(offList_windowRestrict_iff F W β K₁).2 hcon.1,
      (offList_windowRestrict_iff F W β K₂).2 hcon.2⟩

/-! ## Being on the list identifies the petal's function

The good event of the first key inequality says the table matches the petal's `g_i` at `L`;
being *on* `W`'s list says it also matches some `f` from the list.  Both are statements about
the same value `F[L]`, so `g_i` and `f|_{W_i}` agree on `L`.  That comparison, one application
of `resLE_trans`, gives the predicate of the claim `∃ i, f|_{W_i} = g_i`.
-/

omit [Finite V] [Module.Finite F2 V] in
/-- **Two explanations of the same label agree below.** -/
theorem onList_of_agreesWith {F : Assignment ell V} {W U : Submodule F2 V} (hUW : U ≤ W)
    {gi : LocalFun U} {g : LocalFun W} {L : GrVertex ell V}
    (h₁ : AgreesWith F U gi L) (h₂ : AgreesWith F W g L) :
    ∀ h : (L : Submodule F2 V) ≤ U, resLE h gi = resLE h (resLE hUW g) := by
  intro h
  obtain ⟨hU, hF₁⟩ := h₁
  obtain ⟨hW', hF₂⟩ := h₂
  ext x
  have e₁ : resLE h gi x = F L x := by rw [hF₁]
  have e₂ : resLE h (resLE hUW g) x = F L x := by rw [hF₂]; rfl
  rw [e₁, e₂]

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **On the good event, a label that is on `W`'s list pins the petal's function.**  This turns
the conclusion of the second key inequality into the hypothesis of the claim
`∃ i, f|_{W_i} = g_i`. -/
theorem exists_listFun_of_not_offListOn {F : Assignment ell V} {W U : Submodule F2 V}
    (hUW : U ≤ W) {gi : LocalFun U} {β : ℝ} {L : GrVertex ell V}
    (h₁ : AgreesWith F U gi L) (h₂ : ¬ OffListOn F β W L) :
    ∃ g : LocalFun W, β ≤ agrWith F (⊥ : Submodule F2 V) ⟨W, g⟩ ∧
      ∀ h : (L : Submodule F2 V) ≤ U, resLE h gi = resLE h (resLE hUW g) := by
  classical
  rw [OffListOn] at h₂
  push Not at h₂
  obtain ⟨g, hg, hA⟩ := h₂
  exact ⟨g, hg, onList_of_agreesWith hUW h₁ hA⟩

/-! ## The list as a `Finset`

The proof of `∃ i, f|_{W_i} = g_i` (`exists_eq_of_lt_avgOn`) is a union bound over a `Finset` of
candidate functions.  The candidates are the local functions on `W` that `F` occurs at with
threshold `β`; they are finite because `LocalFun W` is (`instFintypeLocalFun`), and their number
is `agreementListCard` of the window table, which `agreementListCard_le` (Khot–Minzer–Safra
Theorem 2.6) controls.
-/

open Boolean
open Classical in
/-- The `β`-agreement list of the zoom-out `W`, as a `Finset`: the local functions `g` on `W`
with `agrWith F ⊥ ⟨W, g⟩ ≥ β`. -/
def listFinset (F : Assignment ell V) (W : Submodule F2 V) (β : ℝ) : Finset (LocalFun W) :=
  Finset.univ.filter fun g => β ≤ agrWith F (⊥ : Submodule F2 V) ⟨W, g⟩

open Boolean
omit [Module.Finite F2 V] in
open Classical in
@[simp] theorem mem_listFinset {F : Assignment ell V} {W : Submodule F2 V} {β : ℝ}
    {g : LocalFun W} :
    g ∈ listFinset F W β ↔ β ≤ agrWith F (⊥ : Submodule F2 V) ⟨W, g⟩ := by
  simp [listFinset]

open Boolean
omit [Module.Finite F2 V] in
open Classical in
/-- **The list's size is the window table's agreement-list size.**  So
`agreementListCard_le` bounds it. -/
theorem card_listFinset (F : Assignment ell V) (W : Submodule F2 V) (β : ℝ) :
    (listFinset F W β).card = agreementListCard (windowRestrict F W) β := by
  classical
  rw [agreementListCard, Nat.card_eq_fintype_card, Fintype.card_subtype, listFinset]
  refine congrArg Finset.card (Finset.filter_congr fun g _ => ?_)
  rw [agrWith_bot_eq_globalAgreement]

open Boolean Grassmann
open Classical in
/-- **The claim `∃ i, f|_{W_i} = g_i`, at the list of `W`.**  If the petal's function is matched
by *some* member of `W`'s list on more than a `|list|·2^{-ℓ}` fraction of `Gr(U,ℓ)`, it *is* the
restriction of one of them. -/
theorem exists_eq_resLE_of_lt_avgOn {F : Assignment ell V} {W U : Submodule F2 V} (hUW : U ≤ W)
    {β : ℝ} (gi : LocalFun U)
    (hlarge : ((listFinset F W β).card : ℝ) / 2 ^ ell
      < Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
          (fun L : GrVertex ell V =>
            if ∃ g ∈ listFinset F W β,
                ∀ h : (L : Submodule F2 V) ≤ U, resLE h gi = resLE h (resLE hUW g) then
              (1 : ℝ) else 0)) :
    ∃ g ∈ listFinset F W β, gi = resLE hUW g :=
  exists_eq_of_lt_avgOn gi (listFinset F W β) (fun g => resLE hUW g) hlarge

/-- **The list has at most `2/β` members**, once `2^{-ℓ}` is below half of `β²`.

The union bound in `exists_eq_resLE_of_lt_avgOn` runs over this list, so its size has to be
bounded explicitly.  The argument is the one used for the fibre bound: `agreementListCard_le`
gives `β/(β² - 2^{-ℓ})`, and the denominator exceeds `β²/2`. -/
theorem card_listFinset_le {F : Assignment ell V} {W : Submodule F2 V} {β : ℝ}
    (hβ : 0 < β) (hsmall : (2 : ℝ) ^ (-(ell : ℤ)) < β ^ 2 / 2) :
    ((listFinset F W β).card : ℝ) ≤ 2 / β := by
  classical
  have hβ2 : (2 : ℝ) ^ (-(ell : ℤ)) < β ^ 2 := by nlinarith [hsmall, sq_nonneg β]
  have hgappos : (0 : ℝ) < β ^ 2 - (2 : ℝ) ^ (-(ell : ℤ)) := by linarith
  have hext := agreementListCard_le (windowRestrict F W) hβ hβ2
  have hcard : ((listFinset F W β).card : ℝ)
      = (agreementListCard (windowRestrict F W) β : ℝ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) (card_listFinset F W β)
  rw [hcard]
  refine le_trans hext ?_
  rw [div_le_div_iff₀ hgappos hβ]
  nlinarith [hsmall, hβ, sq_nonneg β]

end UniqueGames.DKKMS
