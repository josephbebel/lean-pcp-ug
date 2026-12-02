import UniqueGames.DKKMS.ListDecoding.OffListWindow

/-!
# The second key inequality: the good event is mostly on the list

In the proof of the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*, the
first key inequality gives the good event `⋁ᵢ (Sᵢ ∧ Pᵢ)` a constant mass.  The second key
inequality says the part of it on which *neither* table value is explained by a function from
`W`'s agreement list is small, at most `10·β^{1/3}` (`prob_offList_le`), so the good event is
essentially contained in "some `f_j` explains the table".  This is the input to the claim
`∃ i, f|_{W_i} = g_i` that finishes the proof.

The bound is the paper's list size bound for global functions (the second Lemma "List size
bound" of §3.4; `offListAgreement_le` in `UniqueGames.DKKMS.ListDecoding.AgreementList`),
transported into the zoom-out by `UniqueGames.DKKMS.ListDecoding.OffListWindow`.  This file links
the two formulations: the events of the first key inequality are Finsets in the flag triple space,
while the list size bound is a nested average.  `avgOn_flagTriples_eq` identifies the two
measures, and the off-list-and-agreeing integrand dominates the indicator of any event on which
both tops are off the list and the tables agree.

The rest of the file converts mass over the zoom-out into density over a single petal: first by
conditioning on `L ⊆ W_i` (`exists_index_le_avgOn_petal`, which recovers a factor `2^{sℓ}`), then
by conditioning on the whole event `E_i` (`exists_index_le_avgOn_petal_flag`, which recovers the
paper's `2^{s(2ℓ-b)}`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## The integrand -/

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- On the flag, agreement of the two labels below is exactly `agreeOn = 1`. -/
theorem agreeOn_eq_one_of_agreeAt (F : Assignment ell V) {b : ℕ} (Lp : GrVertex b V)
    (L₁ L₂ : GrVertex ell V) (h₁ : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V))
    (h₂ : (Lp : Submodule F2 V) ≤ (L₂ : Submodule F2 V)) (hA : AgreeAt F Lp L₁ L₂) :
    agreeOn F (Lp : Submodule F2 V) L₁ L₂ = 1 := by
  classical
  rw [agreeOn, dite_eq_left ⟨h₁, h₂⟩, ite_eq_left (hA h₁ h₂)]

open Boolean
open Classical in
/-- The statistic of the list size bound for global functions, read against the flag triple
measure. -/
theorem avgOn_flagTriples_offList {b : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (F : Assignment ell V) (β : ℝ) :
    Probability.avgOn (flagTriples b ell W)
        (fun t => if OffListOn F β W t.2.1 ∧ OffListOn F β W t.2.2 then
          agreeOn F (t.1 : Submodule F2 V) t.2.1 t.2.2 else 0)
      = offListAgreementOn F β b W := by
  classical
  rw [offListAgreementOn]
  exact avgOn_flagTriples_eq hb hW
    (fun Lp L₁ L₂ => if OffListOn F β W L₁ ∧ OffListOn F β W L₂ then
      agreeOn F (Lp : Submodule F2 V) L₁ L₂ else 0)

/-! ## The second key inequality -/

open Boolean Grassmann
open Classical in
/-- **The mass of any off-list agreeing event is bounded by the statistic of the list size
bound.**

On the event both tops are off the list and the labels agree, so the integrand is `1` there and
nonnegative elsewhere. -/
theorem prob_le_offListAgreementOn {b : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (F : Assignment ell V) (β : ℝ)
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hA : ∀ t ∈ A, t ∈ flagTriples b ell W ∧ OffListOn F β W t.2.1 ∧ OffListOn F β W t.2.2
      ∧ AgreeAt F t.1 t.2.1 t.2.2) :
    prob (flagWeight b ell W) A ≤ offListAgreementOn F β b W := by
  classical
  rw [prob_flagWeight, ← avgOn_flagTriples_offList hb hW F β]
  refine ThreeLin.avgOn_le_avgOn _ fun t ht => ?_
  by_cases hmem : t ∈ A
  · obtain ⟨-, hoff₁, hoff₂, hagree⟩ := hA t hmem
    obtain ⟨-, h₁, h₂⟩ := mem_flagTriples.1 ht
    rw [ite_eq_left hmem, ite_eq_left ⟨hoff₁, hoff₂⟩,
      agreeOn_eq_one_of_agreeAt F t.1 t.2.1 t.2.2 (mem_zoom.1 h₁).1 (mem_zoom.1 h₂).1 hagree]
  · rw [ite_eq_right hmem]
    by_cases hoff : OffListOn F β W t.2.1 ∧ OffListOn F β W t.2.2
    · rw [ite_eq_left hoff]
      exact agreeOn_nonneg F _ t.2.1 t.2.2
    · rw [ite_eq_right hoff]

open Boolean Grassmann
open Classical in
/-- **The second key inequality.**  The part of the good event on which neither label is
explained by a function from `W`'s `β`-agreement list has mass at most `10·β^{1/3}`.

The universe restriction to `V : Type` and the hypotheses `2^{-ℓ} < β²`, `2ℓ ≤ dim W` are those
of the list size bound for global functions; `↥W` plays the ambient space there, which is
legitimate because a window of a `Type` is a `Type`.

`prob_le_offListAgreementOn` transfers the flag-triple measure to the nested average in
`offListAgreement_le`, whose small-intersection input comes from KMS (Khot–Minzer–Safra)
Theorem D.1 (`UniqueGames.KMS.agreement_ellVsT`). -/
theorem prob_offList_le (β : ℝ) (hβ : 0 < β) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, (2 : ℝ) ^ (-(ell : ℤ)) < β ^ 2 →
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Assignment ell V)
          (A : Finset (GrVertex (ell / 10) V × GrVertex ell V × GrVertex ell V)),
          (∀ t ∈ A, t ∈ flagTriples (ell / 10) ell W ∧ OffListOn F β W t.2.1
            ∧ OffListOn F β W t.2.2 ∧ AgreeAt F t.1 t.2.1 t.2.2) →
          prob (flagWeight (ell / 10) ell W) A ≤ 10 * β ^ ((1 : ℝ) / 3) := by
  obtain ⟨ℓ₀, hlin⟩ := offListAgreement_le hβ
  refine ⟨ℓ₀, fun ell hell hβℓ V _ _ _ _ W hW F A hA => ?_⟩
  refine le_trans (prob_le_offListAgreementOn (Nat.div_le_self ell 10) (by omega) F β A hA) ?_
  rw [← offListAgreement_windowRestrict F W β (ell / 10)]
  exact hlin ell hell hβℓ ↥W hW (windowRestrict F W)

/-! ## One of the two labels is on the list

The first key inequality gives the good event mass `δ`; the second caps the part where *both*
labels are off the list at `10β^{1/3}`.  So on mass at least `(δ - 10β^{1/3})/2` one of the two
labels is explained by a function from `W`'s list.  Which of the two does not matter afterwards:
the good event forces both labels to equal the same `g_i`, so either side yields the same
conclusion.
-/

open Boolean Grassmann
open Classical in
/-- **One of the two labels is on `W`'s list, on a constant fraction of the good event.** -/
theorem exists_onList_side (β : ℝ) (hβ : 0 < β) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, (2 : ℝ) ^ (-(ell : ℤ)) < β ^ 2 →
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
        (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ (F : Assignment ell V)
          (G : Finset (GrVertex (ell / 10) V × GrVertex ell V × GrVertex ell V)) (δ : ℝ),
          (∀ t ∈ G, t ∈ flagTriples (ell / 10) ell W ∧ AgreeAt F t.1 t.2.1 t.2.2) →
          δ ≤ prob (flagWeight (ell / 10) ell W) G →
          (δ - 10 * β ^ ((1 : ℝ) / 3)) / 2
              ≤ prob (flagWeight (ell / 10) ell W)
                (G.filter fun t => ¬ OffListOn F β W t.2.1) ∨
            (δ - 10 * β ^ ((1 : ℝ) / 3)) / 2
              ≤ prob (flagWeight (ell / 10) ell W)
                (G.filter fun t => ¬ OffListOn F β W t.2.2) := by
  classical
  obtain ⟨ℓ₀, hkey2⟩ := prob_offList_le β hβ
  refine ⟨ℓ₀, fun ell hell hβℓ V _ _ _ _ W hW F G δ hG hδ => ?_⟩
  refine exists_side_of_filter (flagWeight_nonneg _ _ _) G _ _ hδ ?_
  refine hkey2 ell hell hβℓ V W hW F _ ?_
  intro t ht
  obtain ⟨htG, hoff⟩ := Finset.mem_filter.1 ht
  exact ⟨(hG t htG).1, hoff.1, hoff.2, (hG t htG).2⟩

/-! ## From mass over the zoom-out to density over a petal -/

open Boolean Grassmann
open Classical in
/-- **An event described by a condition on one top has mass at most that condition's density.**
The other top averages out (`avgOn_flagTriples_fst`). -/
theorem prob_le_avgOn_fst {b : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (p : GrVertex ell V → Prop)
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hA : ∀ t ∈ A, t ∈ flagTriples b ell W ∧ p t.2.1) :
    prob (flagWeight b ell W) A
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if p L then (1 : ℝ) else 0) := by
  classical
  rw [prob_flagWeight, ← avgOn_flagTriples_fst hb hW p]
  refine ThreeLin.avgOn_le_avgOn _ fun t ht => ?_
  by_cases hmem : t ∈ A
  · rw [ite_eq_left hmem, ite_eq_left (hA t hmem).2]
  · rw [ite_eq_right hmem]
    positivity

open Boolean Grassmann
open Classical in
/-- **From mass over the zoom-out to density over a petal.**  Composing `prob_le_avgOn_fst` with
the reverse transfer `le_avgOn_below_of_avgOn`: mass `x` over the zoom-out, carried by a
condition that forces `L ⊆ U`, becomes density `2^{cℓ}·x` over the petal `U`. -/
theorem le_avgOn_petal_of_prob {b c : ℕ} {W U : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U)
    (p : GrVertex ell V → Prop) (hp : ∀ L : GrVertex ell V, p L → (L : Submodule F2 V) ≤ U)
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hA : ∀ t ∈ A, t ∈ flagTriples b ell W ∧ p t.2.1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ prob (flagWeight b ell W) A) :
    2 ^ (c * ell) * x
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
          (fun L => if p L then (1 : ℝ) else 0) :=
  le_avgOn_below_of_avgOn hUW hU hdim p hp hx0
    (le_trans hx (prob_le_avgOn_fst hb hW p A hA))

open Boolean Grassmann
open Classical in
/-- The second-top analogue of `prob_le_avgOn_fst`. -/
theorem prob_le_avgOn_snd {b : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (p : GrVertex ell V → Prop)
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hA : ∀ t ∈ A, t ∈ flagTriples b ell W ∧ p t.2.2) :
    prob (flagWeight b ell W) A
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if p L then (1 : ℝ) else 0) := by
  classical
  rw [prob_flagWeight, ← avgOn_flagTriples_snd hb hW p]
  refine ThreeLin.avgOn_le_avgOn _ fun t ht => ?_
  by_cases hmem : t ∈ A
  · rw [ite_eq_left hmem, ite_eq_left (hA t hmem).2]
  · rw [ite_eq_right hmem]
    positivity

open Boolean Grassmann
open Classical in
/-- The second-top analogue of `le_avgOn_petal_of_prob`. -/
theorem le_avgOn_petal_of_prob_snd {b c : ℕ} {W U : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (hUW : U ≤ W)
    (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U)
    (p : GrVertex ell V → Prop) (hp : ∀ L : GrVertex ell V, p L → (L : Submodule F2 V) ≤ U)
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hA : ∀ t ∈ A, t ∈ flagTriples b ell W ∧ p t.2.2)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ prob (flagWeight b ell W) A) :
    2 ^ (c * ell) * x
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
          (fun L => if p L then (1 : ℝ) else 0) :=
  le_avgOn_below_of_avgOn hUW hU hdim p hp hx0
    (le_trans hx (prob_le_avgOn_snd hb hW p A hA))

open Boolean Grassmann
open Classical in
/-- **Some petal carries density `2^{cℓ}·X/m`.**  The privatized events are disjoint, so the
on-list mass splits as a sum; some index carries at least the average `X/m`; and on that petal
the condition has density at least `2^{cℓ}·X/m`.

The factor `2^{cℓ}` comes from conditioning on `L ⊆ W_i` alone; the paper divides by
`Pr[E_i] = 2^{-s(2ℓ-b)}` instead.  `exists_index_le_avgOn_petal_flag` below conditions on the whole
of `E_i` and recovers the paper's factor. -/
theorem exists_index_le_avgOn_petal {b c : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type} [DecidableEq ι] (I : Finset ι) (hI : I.Nonempty) (Wi : ι → Submodule F2 V)
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + c = Module.finrank F2 W)
    (hdim : ∀ i ∈ I, ell ≤ Module.finrank F2 (Wi i))
    (p : ι → GrVertex ell V → Prop)
    (hp : ∀ i, ∀ L : GrVertex ell V, p i L → (L : Submodule F2 V) ≤ Wi i)
    (A : ι → Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hA : ∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples b ell W ∧ p i t.2.1)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ prob (flagWeight b ell W) (I.biUnion A)) :
    ∃ i ∈ I, 2 ^ (c * ell) * (X / I.card)
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) (Wi i))
          (fun L => if p i L then (1 : ℝ) else 0) := by
  classical
  obtain ⟨i, hiI, hi⟩ :=
    exists_index_of_prob_biUnion (flagWeight_nonneg b ell W) I A hdisj hI hX
  refine ⟨i, hiI, ?_⟩
  have hXdiv : 0 ≤ X / (I.card : ℝ) := by positivity
  exact le_avgOn_petal_of_prob hb hW (hWiW i hiI) (hcodim i hiI) (hdim i hiI) (p i) (hp i)
    (A i) (hA i hiI) hXdiv hi

open Boolean Grassmann
open Classical in
/-- The second-top analogue of `exists_index_le_avgOn_petal`. -/
theorem exists_index_le_avgOn_petal_snd {b c : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    {ι : Type} [DecidableEq ι] (I : Finset ι) (hI : I.Nonempty) (Wi : ι → Submodule F2 V)
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + c = Module.finrank F2 W)
    (hdim : ∀ i ∈ I, ell ≤ Module.finrank F2 (Wi i))
    (p : ι → GrVertex ell V → Prop)
    (hp : ∀ i, ∀ L : GrVertex ell V, p i L → (L : Submodule F2 V) ≤ Wi i)
    (A : ι → Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hA : ∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples b ell W ∧ p i t.2.2)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ prob (flagWeight b ell W) (I.biUnion A)) :
    ∃ i ∈ I, 2 ^ (c * ell) * (X / I.card)
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) (Wi i))
          (fun L => if p i L then (1 : ℝ) else 0) := by
  classical
  obtain ⟨i, hiI, hi⟩ :=
    exists_index_of_prob_biUnion (flagWeight_nonneg b ell W) I A hdisj hI hX
  refine ⟨i, hiI, ?_⟩
  have hXdiv : 0 ≤ X / (I.card : ℝ) := by positivity
  exact le_avgOn_petal_of_prob_snd hb hW (hWiW i hiI) (hcodim i hiI) (hdim i hiI) (p i) (hp i)
    (A i) (hA i hiI) hXdiv hi

/-! ## Conditioning on the whole of `E_i`

The flag triples of `W` lying in `E_i` are exactly the flag triples of `W_i`, so the conditional
law of the first top is uniform on `Gr(W_i,ℓ)`, and the normalization is
`|flagTriples b ℓ W| / |flagTriples b ℓ W_i| ≥ 2^{c(2ℓ-b)}` rather than the `2^{cℓ}` of
`exists_index_le_avgOn_petal`.  This is the paper's normalization.
-/

open Boolean Grassmann
open Classical in
/-- Mass under the ambient flag measure, converted to mass under the petal's own. -/
theorem prob_flag_restrict {b c : ℕ} {W' W : Submodule F2 V} (hb : b ≤ ell)
    (hW'W : W' ≤ W) (hcod : Module.finrank F2 W' + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 W')
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hA : ∀ t ∈ A, t ∈ flagTriples b ell W') :
    2 ^ (c * (2 * ell - b)) * prob (flagWeight b ell W) A
      ≤ prob (flagWeight b ell W') A := by
  classical
  have hcards := pow_mul_card_flagTriples_le (b := b) (ell := ell) (c := c) hb hW'W hcod hdim
  have hW'pos : (0 : ℝ) < ((flagTriples b ell W').card : ℝ) := by
    have hne : (flagTriples b ell W').Nonempty := by
      obtain ⟨Lp, hLp⟩ : (zoom b (⊥ : Submodule F2 V) W').Nonempty :=
        zoom_nonempty bot_le (by simp) (le_trans hb hdim)
      obtain ⟨L, hL⟩ : (zoom ell (Lp : Submodule F2 V) W').Nonempty :=
        zoom_nonempty (mem_zoom.1 hLp).2 (le_of_eq Lp.2 |>.trans hb) hdim
      exact ⟨(Lp, L, L), mem_flagTriples.2 ⟨hLp, hL, hL⟩⟩
    exact_mod_cast Finset.card_pos.2 hne
  have hWpos : (0 : ℝ) < ((flagTriples b ell W).card : ℝ) := by
    have hpow : (0 : ℝ) < 2 ^ (c * (2 * ell - b)) := by positivity
    nlinarith [hcards, hW'pos, hpow]
  -- both masses are `|A|` over the respective sizes
  have hAcardW : prob (flagWeight b ell W) A
      = (A.card : ℝ) / ((flagTriples b ell W).card : ℝ) := by
    rw [prob_flagWeight]
    unfold Probability.avgOn
    rw [dite_eq_right (by exact_mod_cast hWpos.ne'), Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2
        (fun t ht => flagTriples_mono hW'W (hA t ht))]
  have hAcardW' : prob (flagWeight b ell W') A
      = (A.card : ℝ) / ((flagTriples b ell W').card : ℝ) := by
    rw [prob_flagWeight]
    unfold Probability.avgOn
    rw [dite_eq_right (by exact_mod_cast hW'pos.ne'), Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA]
  rw [hAcardW, hAcardW', ← mul_div_assoc, div_le_div_iff₀ hWpos hW'pos]
  have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  nlinarith [hcards, hAnn]

open Boolean Grassmann
open Classical in
/-- **The whole-flag transfer.**  Conditioning on all of `E_i`, that is, restricting the flag to
the petal, recovers `2^{c(2ℓ-b)}`, the paper's normalization, in place of the `2^{cℓ}` of
`le_avgOn_petal_of_prob`. -/
theorem le_avgOn_petal_of_prob_flag {b c : ℕ} {W U : Submodule F2 V} (hb : b ≤ ell)
    (hUW : U ≤ W) (hU : Module.finrank F2 U + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 U)
    (p : GrVertex ell V → Prop)
    (A : Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hA : ∀ t ∈ A, t ∈ flagTriples b ell U ∧ p t.2.1)
    {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ prob (flagWeight b ell W) A) :
    2 ^ (c * (2 * ell - b)) * x
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) U)
          (fun L => if p L then (1 : ℝ) else 0) := by
  classical
  have hpow : (0 : ℝ) < 2 ^ (c * (2 * ell - b)) := by positivity
  refine le_trans ?_ (prob_le_avgOn_fst hb hdim p A (fun t ht => hA t ht))
  refine le_trans (mul_le_mul_of_nonneg_left hx (le_of_lt hpow)) ?_
  exact prob_flag_restrict hb hUW hU hdim A (fun t ht => (hA t ht).1)

open Boolean Grassmann
open Classical in
/-- **The whole-flag index step.**  As `exists_index_le_avgOn_petal`, but conditioning on the
whole of `E_i`: the events are flag triples *of the petal*, so the normalization is
`2^{c(2ℓ-b)}`. -/
theorem exists_index_le_avgOn_petal_flag {b c : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (hI : I.Nonempty) (Wi : ι → Submodule F2 V)
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + c = Module.finrank F2 W)
    (hdim : ∀ i ∈ I, ell ≤ Module.finrank F2 (Wi i))
    (p : ι → GrVertex ell V → Prop)
    (A : ι → Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hA : ∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples b ell (Wi i) ∧ p i t.2.1)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ prob (flagWeight b ell W) (I.biUnion A)) :
    ∃ i ∈ I, 2 ^ (c * (2 * ell - b)) * (X / I.card)
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) (Wi i))
          (fun L => if p i L then (1 : ℝ) else 0) := by
  classical
  obtain ⟨i, hiI, hi⟩ :=
    exists_index_of_prob_biUnion (flagWeight_nonneg b ell W) I A hdisj hI hX
  refine ⟨i, hiI, ?_⟩
  have hXdiv : 0 ≤ X / (I.card : ℝ) := by positivity
  exact le_avgOn_petal_of_prob_flag hb (hWiW i hiI) (hcodim i hiI) (hdim i hiI) (p i)
    (A i) (hA i hiI) hXdiv hi

open Boolean Grassmann
open Classical in
/-- The second-top analogue of `exists_index_le_avgOn_petal_flag`. -/
theorem exists_index_le_avgOn_petal_flag_snd {b c : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (hI : I.Nonempty) (Wi : ι → Submodule F2 V)
    (hWiW : ∀ i ∈ I, Wi i ≤ W)
    (hcodim : ∀ i ∈ I, Module.finrank F2 (Wi i) + c = Module.finrank F2 W)
    (hdim : ∀ i ∈ I, ell ≤ Module.finrank F2 (Wi i))
    (p : ι → GrVertex ell V → Prop)
    (A : ι → Finset (GrVertex b V × GrVertex ell V × GrVertex ell V))
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hA : ∀ i ∈ I, ∀ t ∈ A i, t ∈ flagTriples b ell (Wi i) ∧ p i t.2.2)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ prob (flagWeight b ell W) (I.biUnion A)) :
    ∃ i ∈ I, 2 ^ (c * (2 * ell - b)) * (X / I.card)
      ≤ Probability.avgOn (zoom ell (⊥ : Submodule F2 V) (Wi i))
          (fun L => if p i L then (1 : ℝ) else 0) := by
  classical
  obtain ⟨i, hiI, hi⟩ :=
    exists_index_of_prob_biUnion (flagWeight_nonneg b ell W) I A hdisj hI hX
  refine ⟨i, hiI, ?_⟩
  have hXdiv : 0 ≤ X / (I.card : ℝ) := by positivity
  have hpow : (0 : ℝ) < 2 ^ (c * (2 * ell - b)) := by positivity
  refine le_trans ?_ (prob_le_avgOn_snd hb (hdim i hiI) (p i) (A i) (hA i hiI))
  refine le_trans (mul_le_mul_of_nonneg_left hi (le_of_lt hpow)) ?_
  exact prob_flag_restrict hb (hWiW i hiI) (hcodim i hiI) (hdim i hiI) (A i)
    (fun t ht => (hA i hiI t ht).1)

end UniqueGames.DKKMS
