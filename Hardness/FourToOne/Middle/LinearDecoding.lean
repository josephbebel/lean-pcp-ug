import Hardness.FourToOne.Middle.Soundness
import Hardness.FourToOne.AppendixD.DualCounting
import Hardness.FourToOne.Prelim.ListDecoding
import Grassmann.NonExpanding.Levels

/-!
# Theorem D.7 and Theorem 3.2 of TR26-179: decoding tables of linear functionals

Appendix D of TR26-179, "On the Hardness of 4-to-1 Games with Perfect Completeness", derives two
list-decoding theorems for tables on the Grassmann graph from the Grassmann expansion theorem
`Hardness.FourToOne.grassmannExpansion` (Lemma D.6). The module
`Hardness.FourToOne.Middle.Soundness` proves the one for tables with values in an alphabet `Σ`,
Lemma D.8 and Theorem 3.3. This file proves the one for tables whose entries are linear
functionals, which the paper states first:

`Lemma D.6  ⟹  Theorem D.7  ⟹  Theorem 3.2`.

The two derivations have the same structure; what differs is the alphabet and the test.

| | Lemma D.8 / Theorem 3.3 | Theorem D.7 / Theorem 3.2 |
| --- | --- | --- |
| entry | `F[L] ∈ Σ ∪ {nil}` | `F[L] ∈ L* ∪ {nil}` |
| edge test | `F[L₁] = F[L₂] ≠ nil` | `F[L₁]\|_{L₁∩L₂} = F[L₂]\|_{L₁∩L₂}` |
| averaged over | `σ ∈ Σ`, `ℙ[σ = F[L]] = 1/\|Σ\|` | `f ∈ (𝔽₂ⁿ)*`, `ℙ[f\|_L = F[L]] = 2^{-ℓ}` |
| edge mass | `1/\|Σ\|` | `2^{-ℓ-1}` |

So Theorem D.7 is not an instance of Lemma D.8: its hypothesis is weaker (agreement only on
the intersection) and its conclusion is weaker (many `f` restrict alike).  It is derived from D.6
directly, and its two probability computations are
`Hardness.FourToOne.card_dual_agree` and `Hardness.FourToOne.card_dual_agree_pair_ge`.

## Main results

* `theoremD7At_513`: Theorem D.7 with constant `C = 513`.
* `theorem_3_2_at`, `theorem_3_2`: Theorem 3.2 over a coordinate subspace `𝔽₂^S`, at `C = 513`.
* `theorem_3_2_sub_at`: Theorem 3.2 over an arbitrary subspace of the ambient space.
* `theorem_3_2_answerable_at`: Theorem 3.2 restated in the vocabulary of Definition 6.47
  (`Hardness.FourToOne.Inner.AnswerableAlice`).
* `lemma646_core`: the Grassmann half of Lemma 6.46, a Cauchy–Schwarz bound on the
  restricted-equality test.

## Encoding

A table entry is an **ambient** functional or `nil`, i.e. `Option (𝔽₂^ι →ₗ 𝔽₂)`, read on `L`.
That is the convention of `Hardness.FourToOne.Inner.AnswerableAlice` (Definition 6.47), and
it avoids the dependent type `L*`.  Two tables whose entries have the same restriction to every `L`
are therefore interchangeable here; nothing below reads an entry off `L`.
-/

noncomputable section

namespace Hardness.FourToOne

open scoped BigOperators Classical
open Module (finrank)
open Grassmann

/-! ## Swapping a sum of uniform probabilities -/

/-- Double counting: summing `|{a ∈ s | R b a}|` over `b ∈ t` is summing `|{b ∈ t | R b a}|` over
`a ∈ s`. -/
theorem sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β) (R : β → α → Prop) :
    ∑ b ∈ t, (s.filter fun a => R b a).card = ∑ a ∈ s, (t.filter fun b => R b a).card := by
  classical
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- The sum over `b ∈ t` of the uniform `s`-probability of `R b`, as a single ratio. -/
theorem sum_finsetProb_eq {α β : Type*} (s : Finset α) (t : Finset β) (R : β → α → Prop) :
    ∑ b ∈ t, finsetProb s (R b)
      = (∑ a ∈ s, ((t.filter fun b => R b a).card : ℝ)) / (s.card : ℝ) := by
  classical
  have h : ∀ b ∈ t, finsetProb s (R b) = ((s.filter fun a => R b a).card : ℝ) / (s.card : ℝ) :=
    fun b _ => finsetProb_eq_card_div s (R b)
  rw [Finset.sum_congr rfl h, ← Finset.sum_div]
  congr 1
  have := sum_card_filter_swap s t R
  exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) this

/-! ## The two predicates of Theorem D.7 -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F[L] = f|_L`: the table's entry at `L` is present and agrees with the ambient functional `f`
on `L`. -/
def TableAgrees (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (L : Submodule (ZMod 2) (F2Vec ι)) : Prop :=
  ∃ g, F L = some g ∧ ∀ x ∈ L, g x = f x

/-- The edge test of Theorem D.7: `F[L₁]|_{L₁∩L₂} = F[L₂]|_{L₁∩L₂}`, both entries present. -/
def EdgeAgrees (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) : Prop :=
  ∃ g₁ g₂, F p.1 = some g₁ ∧ F p.2 = some g₂ ∧ ∀ x ∈ p.1 ⊓ p.2, g₁ x = g₂ x

/-- The edge event of Lemma D.6 for the collection `𝓛_f = {L | F[L] = f|_L}`: both endpoints
lie in `𝓛_f`.

It is a named definition rather than a lambda so that, after `sum_finsetProb_eq`, the `Decidable`
instance inside `Finset.filter` matches the one in separately stated bounds syntactically. -/
def PairAgrees (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (f : F2Vec ι →ₗ[ZMod 2] ZMod 2)
    (p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) : Prop :=
  TableAgrees F f p.1 ∧ TableAgrees F f p.2

/-! ## The two counting bounds, in `Finset` form -/

/-- **Equation (D.5), the vertex half.**  At most `2^{|ι| - ℓ}` ambient functionals restrict to a
given table entry. -/
theorem card_tableAgrees_le {S : Finset ι} {ell : ℕ}
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    {L : Submodule (ZMod 2) (F2Vec ι)} (hL : L ∈ grAmbient S ell) :
    ((dualFinset ι).filter fun f => TableAgrees F f L).card
      ≤ 2 ^ (Fintype.card ι - ell) := by
  classical
  have hLdim := (mem_grAmbient.1 hL).2
  cases hFL : F L with
  | none =>
      have hempty : ((dualFinset ι).filter fun f => TableAgrees F f L) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun f hf => ?_
        obtain ⟨g, hg, -⟩ := (Finset.mem_filter.1 hf).2
        rw [hFL] at hg
        exact absurd hg (by simp)
      rw [hempty]
      simp
  | some g =>
      have hcongr : ((dualFinset ι).filter fun f => TableAgrees F f L)
          = (dualFinset ι).filter fun f => ∀ x ∈ L, f x = g x := by
        refine Finset.filter_congr fun f _ => ?_
        constructor
        · rintro ⟨g', hg', hagr⟩
          rw [hFL] at hg'
          obtain rfl : g' = g := (Option.some.inj hg').symm
          exact fun x hx => (hagr x hx).symm
        · intro h
          exact ⟨g, hFL, fun x hx => (h x hx).symm⟩
      rw [hcongr, card_dual_agree L g, hLdim]

/-- **The edge half.**  At least `2^{|ι| - ℓ - 1}` ambient functionals restrict to *both* entries
of an edge that passes the test. -/
theorem card_pair_tableAgrees_ge {S : Finset ι} {ell : ℕ} (hell : 1 ≤ ell)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)}
    (hp : p ∈ grEdgeAmbient S ell) (hag : EdgeAgrees F p) :
    2 ^ (Fintype.card ι - ell - 1)
      ≤ ((dualFinset ι).filter fun f => PairAgrees F f p).card := by
  classical
  obtain ⟨g₁, g₂, h1, h2, h12⟩ := hag
  obtain ⟨hp1, hp2, hinf⟩ := mem_grEdgeAmbient.1 hp
  have hd1 := (mem_grAmbient.1 hp1).2
  have hd2 := (mem_grAmbient.1 hp2).2
  have hbase := card_dual_agree_pair_ge (ell := ell) hell hd1 hd2 hinf g₁ g₂ h12
  have hcongr : ((dualFinset ι).filter
        fun f => (∀ x ∈ p.1, f x = g₁ x) ∧ (∀ x ∈ p.2, f x = g₂ x))
      = (dualFinset ι).filter fun f => PairAgrees F f p := by
    refine Finset.filter_congr fun f _ => ?_
    rw [PairAgrees]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨⟨g₁, h1, fun x hx => (ha x hx).symm⟩, ⟨g₂, h2, fun x hx => (hb x hx).symm⟩⟩
    · rintro ⟨⟨g₁', hg₁', ha⟩, ⟨g₂', hg₂', hb⟩⟩
      obtain rfl : g₁' = g₁ := Option.some.inj (hg₁'.symm.trans h1)
      obtain rfl : g₂' = g₂ := Option.some.inj (hg₂'.symm.trans h2)
      exact ⟨fun x hx => (ha x hx).symm, fun x hx => (hb x hx).symm⟩
  rw [hcongr] at hbase
  have he : Fintype.card ι - (ell + 1) = Fintype.card ι - ell - 1 := by omega
  rwa [he] at hbase

/-! ## Theorem D.7 -/

/-- **Theorem D.7 of TR26-179**, in the ambient encoding, with its constant `C` as a parameter
(as in `Theorem33At`), since the property is upward closed in `C`.

For `q + ℓ ≤ |S|` and `q + 1 ≤ ℓ`: a table `F[L] ∈ L* ∪ {nil}` passing the *restricted* equality
test `F[L₁]|_{L₁∩L₂} = F[L₂]|_{L₁∩L₂}` on a `2^{4-q}` fraction of Grassmann edges of
`Gr(𝔽₂^S, ℓ)` has some global functional `f`, zoom-in `Q` of dimension `q` and zoom-out `W ⊆ 𝔽₂^S`
of codimension `q` on whose window `F` agrees with `f|_L` with density at least `2^{-Cq²}`.

The hypothesis is unsatisfiable for `q ≤ 3` (there `2^{4-q} > 1`); Theorem 3.2 uses it only at
`q ≥ 5`.  For `q ≥ 4` it is satisfiable: the table induced by a global `f` passes the test with
probability `1`. -/
def TheoremD7At (C : ℝ) : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2)),
    q + ell ≤ S.card → q + 1 ≤ ell →
    (2 : ℝ) ^ ((4 : ℝ) - (q : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F) →
    ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
      Q ≤ W ∧ W ≤ coordSubspace S ∧
        finrank (ZMod 2) Q = q ∧
        finrank (ZMod 2) W = S.card - q ∧
        (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)
          ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)

/-- **Theorem D.7 from an expansion bound, by averaging over the dual space.**  Suppose that every
collection `𝓛` of `ℓ`-spaces whose density on every zoom window is at most `2^{-Cq²}` satisfies
`ℙ_edge[L₁,L₂ ∈ 𝓛] ≤ b·ℙ_L[L ∈ 𝓛]` (Lemma D.6 gives this with `b = 2^{-q+2}`), and that the table
passes the restricted equality test with probability greater than `2b`.  Then some functional `f`
has a zoom window on which `F` agrees with `f|_L` with density at least `2^{-Cq²}`.

Otherwise the bound applies to every `𝓛_f = {L | F[L] = f|_L}`; sum it over `f ∈ (𝔽₂^ι)*`
(Equations (D.5)–(D.7)).  The vertex side is at most `2^{|ι|-ℓ}`, because at most `2^{|ι|-ℓ}`
functionals restrict to a given entry, and the edge side is at least `2^{|ι|-ℓ-1}·ℙ_edge[test]`,
because at least that many restrict to both entries of a passing edge.  Hence
`ℙ_edge[test] ≤ 2b`, a contradiction. -/
theorem theoremD7_of_expansion_bound.{u} {C b : ℝ} (hb : 0 ≤ b)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q+ell ≤ S.card) (hq : q+1 ≤ ell)
    (hqpos : 0 < q)
    (hexp : ∀ (𝓛 : Submodule (ZMod 2) (F2Vec ι) → Prop),
      (∀ Q W : Submodule (ZMod 2) (F2Vec ι), Q ≤ W → W ≤ coordSubspace S →
        finrank (ZMod 2) Q = q → finrank (ZMod 2) W = S.card - q →
        finsetProb (zoomAmbient ell Q W) 𝓛 ≤ (2 : ℝ)^(-C*(q : ℝ)^2)) →
      finsetProb (grEdgeAmbient S ell) (fun p => 𝓛 p.1 ∧ 𝓛 p.2) ≤
        b * finsetProb (grAmbient S ell) 𝓛)
    (hagr : 2*b < finsetProb (grEdgeAmbient S ell) (EdgeAgrees F)) :
    ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
      Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) Q=q ∧
      finrank (ZMod 2) W=S.card-q ∧
      (2 : ℝ)^(-C*(q : ℝ)^2) ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
  classical
  by_contra hcon
  push Not at hcon
  have hell1 : 1 ≤ ell := by omega
  have hmS : S.card ≤ Fintype.card ι := Finset.card_le_univ S |>.trans_eq Finset.card_univ
  have hell_m : ell + 1 ≤ Fintype.card ι := by omega
  -- Lemma D.6 for each functional
  have hD6 : ∀ f : F2Vec ι →ₗ[ZMod 2] ZMod 2,
      finsetProb (grEdgeAmbient S ell) (PairAgrees F f)
        ≤ b
            * finsetProb (grAmbient S ell) (TableAgrees F f) := by
    intro f
    have hexp' := hexp (TableAgrees F f)
      (fun Q W hQW hWS hQd hWd => le_of_lt (hcon f Q W hQW hWS hQd hWd))
    refine le_trans (le_of_eq ?_) hexp'
    exact finsetProb_congr _ _ _ (fun p _ => Iff.rfl)
  -- sum over the dual space
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ dualFinset ι) => hD6 f)
  rw [← Finset.mul_sum] at hsum
  set m : ℕ := Fintype.card ι with hm
  -- vertex side: Equation (D.5)
  have hvert : ∑ f ∈ dualFinset ι, finsetProb (grAmbient S ell) (TableAgrees F f)
      ≤ (2 : ℝ) ^ (m - ell) := by
    rw [sum_finsetProb_eq]
    rcases Nat.eq_zero_or_pos (grAmbient S ell).card with h0 | hpos
    · rw [Finset.card_eq_zero.1 h0]
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hGvpos : (0 : ℝ) < ((grAmbient S ell).card : ℝ) := by exact_mod_cast hpos
      rw [div_le_iff₀ hGvpos]
      calc ∑ L ∈ grAmbient S ell,
            (((dualFinset ι).filter fun f => TableAgrees F f L).card : ℝ)
          ≤ ∑ _L ∈ grAmbient S ell, ((2 : ℝ) ^ (m - ell)) := by
            refine Finset.sum_le_sum fun L hL => ?_
            have hb := card_tableAgrees_le (S := S) (ell := ell) F hL
            calc (((dualFinset ι).filter fun f => TableAgrees F f L).card : ℝ)
                ≤ ((2 ^ (m - ell) : ℕ) : ℝ) := by exact_mod_cast hb
              _ = (2 : ℝ) ^ (m - ell) := by push_cast; ring
        _ = (2 : ℝ) ^ (m - ell) * ((grAmbient S ell).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- edge side: Equations (D.6)-(D.7)
  have hedge : (2 : ℝ) ^ (m - ell - 1)
        * finsetProb (grEdgeAmbient S ell) (EdgeAgrees F)
      ≤ ∑ f ∈ dualFinset ι, finsetProb (grEdgeAmbient S ell) (PairAgrees F f) := by
    rw [sum_finsetProb_eq, finsetProb_eq_card_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (m - ell - 1)
          * (((grEdgeAmbient S ell).filter (EdgeAgrees F)).card : ℝ)
        = ∑ _p ∈ (grEdgeAmbient S ell).filter (EdgeAgrees F), (2 : ℝ) ^ (m - ell - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ (grEdgeAmbient S ell).filter (EdgeAgrees F),
            (((dualFinset ι).filter fun f => PairAgrees F f p).card : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpe, hpa⟩ := Finset.mem_filter.1 hp
          have hb := card_pair_tableAgrees_ge hell1 F hpe hpa
          calc ((2 : ℝ) ^ (m - ell - 1)) = ((2 ^ (m - ell - 1) : ℕ) : ℝ) := by push_cast; ring
            _ ≤ _ := by exact_mod_cast hb
      _ ≤ ∑ p ∈ grEdgeAmbient S ell,
            (((dualFinset ι).filter fun f => PairAgrees F f p).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ => by positivity)
  have hppos : (0 : ℝ) < (2 : ℝ) ^ (m - ell - 1) := by positivity
  have hpow : (2 : ℝ) ^ (m - ell) = 2 * (2 : ℝ) ^ (m - ell - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hfin : (2 : ℝ)^(m-ell-1) * finsetProb (grEdgeAmbient S ell) (EdgeAgrees F) ≤
      b * (2*(2 : ℝ)^(m-ell-1)) := by
    calc
      _ ≤ ∑ f ∈ dualFinset ι, finsetProb (grEdgeAmbient S ell) (PairAgrees F f) := hedge
      _ ≤ b * (2 : ℝ)^(m-ell) :=
        hsum.trans (mul_le_mul_of_nonneg_left hvert hb)
      _ = _ := by rw [hpow]
  nlinarith [mul_pos hppos (sub_pos.mpr hagr)]

/-- Theorem D.7 from `GrExpansionAt C` (Lemma D.6 at constant `C`), under the strict edge
hypothesis `2^{3-q} < ℙ[test]`. -/
theorem theoremD7_of_grExpansionAt_gt.{u} {C : ℝ} (hexp : GrExpansionAt.{u} C)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q+ell ≤ S.card) (hq : q+1 ≤ ell)
    (hagr : (2 : ℝ)^(3-(q : ℝ)) < finsetProb (grEdgeAmbient S ell) (EdgeAgrees F)) :
    ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
      Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) Q=q ∧
      finrank (ZMod 2) W=S.card-q ∧
      (2 : ℝ)^(-C*(q : ℝ)^2) ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
  have hq4 : 4 ≤ q := by
    by_contra hlt
    have hqR : (q : ℝ) ≤ 3 := by exact_mod_cast (show q ≤ 3 by omega)
    have hone : 1 ≤ (2 : ℝ)^(3-(q : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hcap := finsetProb_le_one (grEdgeAmbient S ell) (EdgeAgrees F)
    linarith
  apply theoremD7_of_expansion_bound (C := C) (b := (2 : ℝ)^(2-(q : ℝ)))
    (by positivity) S ell q F hn hq (by omega)
    (fun 𝓛 hzoom => hexp S ell q 𝓛 hn hq hzoom)
  have he : (2 : ℝ)^(3-(q : ℝ)) = 2*(2 : ℝ)^(2-(q : ℝ)) := by
    rw [show (3 : ℝ)-(q : ℝ)=1+(2-(q : ℝ)) by ring,
      Real.rpow_add (by norm_num),Real.rpow_one]
  rwa [← he]

/-- The edge threshold of Theorem D.7 at cutoff `q` when Lemma D.6 is used with its spectral tail
and the `7/8` sampling coefficient. -/
def spectralEdgeBound (q : ℕ) : ℝ :=
  (16 / 7 : ℝ) * ((q + 1 : ℝ) * (2 : ℝ) ^ (-(8 * q ^ 2 : ℤ)) + (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)))

/-- Theorem D.7 with edge threshold `spectralEdgeBound q` and density coefficient any
`A ≥ spectralDensityBound q`. -/
theorem theoremD7_spectral.{u} {A : ℝ} {q : ℕ} (hA : spectralDensityBound q ≤ A)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q + ell ≤ S.card) (hq : q + 1 ≤ ell) (hqpos : 0 < q)
    (hell4 : 4 ≤ ell) (hn4 : ell + 4 ≤ S.card)
    (hagr : spectralEdgeBound q <
      finsetProb (grEdgeAmbient S ell) (EdgeAgrees F)) :
    ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
      Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q ∧
      finrank (ZMod 2) W = S.card - q ∧
      (2 : ℝ)^(-A*(q : ℝ)^2) ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
  apply theoremD7_of_expansion_bound
    (b := (8 / 7 : ℝ) * ((q + 1 : ℝ) * (2 : ℝ) ^ (-(8 * q ^ 2 : ℤ)) + (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)))) (by positivity)
    S ell q F hn hq hqpos
    (fun 𝓛 hz => grExpansion_bound_of_fin S ell q
      (fun 𝓛' hz' => grExpansionFin_spectral hA hn hq hqpos hell4 hn4 𝓛' hz') 𝓛 hz)
  dsimp [spectralEdgeBound] at hagr
  push_cast at hagr ⊢
  convert hagr using 1 <;> ring

/-- Theorem D.7 (`TheoremD7At C`) follows from Lemma D.6 at the same constant
(`GrExpansionAt C`). -/
theorem theoremD7At_of_grExpansionAt.{u} {C : ℝ} (hexp : GrExpansionAt.{u} C) :
    TheoremD7At.{u} C := by
  intro ι _ _ S ell q F hn hq hagr
  exact theoremD7_of_grExpansionAt_gt hexp S ell q F hn hq
    ((Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ)<2)
      (by linarith : (3 : ℝ)-(q : ℝ)<4-(q : ℝ))).trans_le hagr)



/-! ## Theorem 3.2 -/

/-- **Theorem 3.2 of TR26-179**, in the ambient encoding.

The "for most zoom-ins" strengthening of Theorem D.7: for `q + ℓ ≤ |S|` and `q + 1 ≤ ℓ`, a table
passing the restricted equality test on a `2^{5-q}` fraction of Grassmann edges has, for at least a
`2^{-q-ℓ²}` fraction of the zoom-ins `Q ∈ Gr(𝔽₂^S, q)`, a functional `f` and a zoom-out
`Q ⊆ W ⊆ 𝔽₂^S` of codimension `q` with agreement `2^{-Cq²}` on the window `{L | Q ⊆ L ⊆ W}`.

The constant is *named* rather than existential for the same reason as in `Theorem33At`: the
property is upward closed in `C`, so an application that needs `2^{-Cq²}` to beat a threshold needs
an *upper* bound on `C`, which `∃ C` cannot supply.

The entry type is `Option (𝔽₂^ι →ₗ 𝔽₂)`, an ambient functional rather than the paper's
`L*`: this is what Definition 6.47 (`Hardness.FourToOne.Inner.AnswerableAlice`) uses, and it is
equivalent since only the restriction to `L` is ever read. -/
def Theorem32At (C : ℝ) : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2)),
    q + ell ≤ S.card → q + 1 ≤ ell →
    (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F) →
    (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
      ≤ finsetProb (grAmbient S q) (fun Q =>
          ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec ι)),
            Q ≤ W ∧ W ≤ coordSubspace S ∧
              finrank (ZMod 2) W = S.card - q ∧
              (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)
                ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f))

/-- The Gaussian-binomial zoom count `[n, q]₂ · [n-q, ℓ-q]₂ ≤ 2^{ℓ(q+1)} [n, ℓ]₂`. -/
theorem gauss2_zoom_estimate_mul (n ell q : ℕ) (hn : q + ell ≤ n) (hq : q + 1 ≤ ell) :
    Grassmann.NonExpanding.gauss2 n q * Grassmann.NonExpanding.gauss2 (n - q) (ell - q) ≤
      2 ^ (ell * (q+1)) * Grassmann.NonExpanding.gauss2 n ell := by
  obtain ⟨a, rfl⟩ : ∃ a, n = ell + a := ⟨n - ell, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, ell = q + b := ⟨ell - q, by omega⟩
  have hb : 1 ≤ b := by omega
  have e1 : q + b + a - q = b + a := by omega
  have e2 : q + b - q = b := by omega
  rw [e1, e2]
  have h1 : Grassmann.NonExpanding.gauss2 (q + b + a) q ≤ 2 ^ (q * (b + a) + q) := by
    have := Grassmann.NonExpanding.gauss2_le_two_pow_tight (q + b + a) q
    have he : q + b + a - q = b + a := by omega
    rwa [he] at this
  have h2 : Grassmann.NonExpanding.gauss2 (b + a) b ≤ 2 ^ (b * a + b) := by
    have := Grassmann.NonExpanding.gauss2_le_two_pow_tight (b + a) b
    have he : b + a - b = a := by omega
    rwa [he] at this
  have h3 : 2 ^ ((q + b) * a) ≤ Grassmann.NonExpanding.gauss2 (q + b + a) (q + b) := by
    have := Grassmann.NonExpanding.two_pow_le_gauss2 (t := q + b + a) (p := q + b) (by omega)
    have he : q + b + a - (q + b) = a := by omega
    rwa [he] at this
  have hexp : q * (b + a) + q + (b * a + b) ≤ (q + b) * (q+1) + (q + b) * a := by
    have hqb : q ≤ q * b := by nlinarith
    have hbb : b ≤ b * b := by nlinarith
    nlinarith
  calc Grassmann.NonExpanding.gauss2 (q + b + a) q * Grassmann.NonExpanding.gauss2 (b + a) b
      ≤ 2 ^ (q * (b + a) + q) * 2 ^ (b * a + b) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (q * (b + a) + q + (b * a + b)) := by rw [← pow_add]
    _ ≤ 2 ^ ((q + b) * (q+1) + (q + b) * a) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 2 ^ ((q + b) * (q+1)) * 2 ^ ((q + b) * a) := by rw [pow_add]
    _ ≤ 2 ^ ((q + b) * (q+1)) * Grassmann.NonExpanding.gauss2 (q + b + a) (q + b) :=
      Nat.mul_le_mul_left _ h3

/-- Flag counting for the nil-out step: a set of `good` zoom-ins with
`good · 2^{q+ℓ(q+1)} ≤ [n, q]₂` lies below at most a `2^{-(ℓ+q²)}` fraction of the `ℓ`-spaces. -/
theorem two_pow_mul_nilOut_card_le (n ell q bad good : ℕ) (hq : q ≤ ell)
    (hbad : bad ≤ good * Grassmann.NonExpanding.gauss2 (n-q) (ell-q))
    (hgood : good * 2^(q+ell*(q+1)) ≤ Grassmann.NonExpanding.gauss2 n q) :
    2^(ell+q^2) * bad ≤ Grassmann.NonExpanding.gauss2 n ell := by
  have hflag := Grassmann.NonExpanding.gauss2_subset_subset n ell q hq
  have hbinom := Grassmann.NonExpanding.gauss2_le_two_pow_tight ell q
  have hexp : ell+q^2+(q*(ell-q)+q) = q+ell*(q+1) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq
    simp only [Nat.add_sub_cancel_left]
    ring
  have hh :
      (2^(ell+q^2)*(good*Grassmann.NonExpanding.gauss2 (n-q) (ell-q))) *
        2^(q*(ell-q)+q) ≤
      Grassmann.NonExpanding.gauss2 n ell * 2^(q*(ell-q)+q) := by
    calc
      _ = (good*2^(q+ell*(q+1)))*Grassmann.NonExpanding.gauss2 (n-q) (ell-q) := by
        rw [← hexp,pow_add]
        ring
      _ ≤ Grassmann.NonExpanding.gauss2 n q*Grassmann.NonExpanding.gauss2 (n-q) (ell-q) := Nat.mul_le_mul_right _ hgood
      _ = Grassmann.NonExpanding.gauss2 n ell*Grassmann.NonExpanding.gauss2 ell q := hflag.symm
      _ ≤ _ := Nat.mul_le_mul_left _ hbinom
  exact (Nat.mul_le_mul_left _ hbad).trans
    (Nat.le_of_mul_le_mul_right hh (by positivity))

/-- The nil-out vertex loss `2^{-(ℓ+q²)}` is at most `2^{-q}` when `q ≤ ℓ`. -/
theorem nilOut_vertex_bound_le {ell q : ℕ} (hq : q ≤ ell) :
    (2 : ℝ)^(-((ell+q^2 : ℕ) : ℝ)) ≤ (2 : ℝ)^(-(q : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (q : ℝ) ≤ ((ell+q^2 : ℕ) : ℝ) := by
    exact_mod_cast (show q ≤ ell+q^2 by omega)
  linarith

/-- **The contradiction at the heart of Theorem 3.2** (the paper's own argument, of which
`theorem33_contradiction` is the `Σ`-alphabet transcription).

`𝒬` is a set of `q`-dimensional zoom-ins of `𝔽₂^S`, too small to cover a `2^{-q-ℓ(q+1)}`
fraction (`h𝒬card`) but closed under "carries a dense zoom window for `F`" (`h𝒬mem`).
Nil-ing `F` out on every `L` above a member of `𝒬` changes `F` on at most a `2^{-(ℓ+q²)}`
fraction of vertices. Regularity of the Grassmann graph bounds the lost edge mass by
twice this quantity, so the nil-ed table still passes the decoding threshold `θ`.
Theorem D.7 then produces a zoom-in that must lie in `𝒬` and on which the nil-ed table is
identically `nil`, whose agreement is therefore `0`, contradicting the positive density `η`.
`theorem32_contradiction` below is the case `θ = 2^{4-q}`, `η = 2^{-Cq²}`. -/
theorem theorem32_contradiction_at_edge_bound.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ) (η θ : ℝ) (hηpos : 0 < η)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q + ell ≤ S.card) (hq : q + 1 ≤ ell) (hqpos : 0 < q)
    (h7 : ∀ T : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2),
      θ ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees T) →
      ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q ∧
        finrank (ZMod 2) W = S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees T f))
    (hagr : (θ+2*(2 : ℝ)^(-((ell+q^2 : ℕ) : ℝ)))
        ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F))
    (𝒬 : Finset (Submodule (ZMod 2) (F2Vec ι)))
    (h𝒬sub : ∀ Q ∈ 𝒬, Q ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q)
    (h𝒬card : 𝒬.card * 2 ^ (q + ell * (q+1)) < Grassmann.NonExpanding.gauss2 S.card q)
    (h𝒬mem : ∀ (Q W : Submodule (ZMod 2) (F2Vec ι)) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2),
        finrank (ZMod 2) Q = q → Q ≤ W → W ≤ coordSubspace S →
        finrank (ZMod 2) W = S.card - q →
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) → Q ∈ 𝒬) :
    False := by
  classical
  have hell1 : 1 ≤ ell := by omega
  have hlt : ell < S.card := by omega
  obtain ⟨F', hF'⟩ : ∃ F' : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2),
      F' = fun L => if ∃ Q ∈ 𝒬, Q ≤ L then none else F L := ⟨_, rfl⟩
  have hF'eq : ∀ L, F' L = if ∃ Q ∈ 𝒬, Q ≤ L then none else F L := by intro L; rw [hF']
  -- Step 1: count the flags exactly before bounding the erased vertices.
  have hcard : ((grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)).card
      ≤ 𝒬.card * Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q) := by
    have hsub : (grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
        ⊆ 𝒬.biUnion (fun Q => (grAmbient S ell).filter (fun L => Q ≤ L)) := by
      intro L hL
      rw [Finset.mem_filter] at hL
      obtain ⟨hLmem, Q, hQ, hQL⟩ := hL
      exact Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_filter.2 ⟨hLmem, hQL⟩⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_biUnion_le) ?_)
    have hone : ∀ Q ∈ 𝒬, ((grAmbient S ell).filter (fun L => Q ≤ L)).card
        = Grassmann.NonExpanding.gauss2 (S.card - q) (ell - q) := by
      intro Q hQ
      obtain ⟨hQS, hQd⟩ := h𝒬sub Q hQ
      rw [grAmbient_filter_le_eq S ell Q hQS,
        card_sliceFinset_eq_gauss2 hQS (by rw [hQd]; omega),
        finrank_coordSubspace, hQd]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul]
  have hkey : 2 ^ (ell+q^2) *
      ((grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)).card ≤
      Grassmann.NonExpanding.gauss2 S.card ell :=
    two_pow_mul_nilOut_card_le S.card ell q _ 𝒬.card (by omega)
      hcard (le_of_lt h𝒬card)
  have hgrpos : 0 < Grassmann.NonExpanding.gauss2 S.card ell :=
    Grassmann.NonExpanding.gauss2_pos (by omega)
  have hbad : finsetProb (grAmbient S ell) (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
      ≤ (2 : ℝ) ^ (-((ell+q^2 : ℕ) : ℝ)) := by
    rw [finsetProb_eq_card_div, card_grAmbient S ell, two_rpow_neg_natCast]
    rw [div_le_iff₀ (by exact_mod_cast hgrpos)]
    have hkeyR : ((2 : ℝ) ^ (ell+q^2))
        * (((grAmbient S ell).filter (fun L => ∃ Q ∈ 𝒬, Q ≤ L)).card : ℝ)
        ≤ ((Grassmann.NonExpanding.gauss2 S.card ell : ℕ) : ℝ) := by exact_mod_cast hkey
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ell+q^2) := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ h2pos]
    linarith
  -- Step 2: the nil-ed table still passes the restricted equality test.
  have hmarg1 : finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.1)
      = finsetProb (grAmbient S ell) (fun L => ∃ Q ∈ 𝒬, Q ≤ L) :=
    finsetProb_grEdgeAmbient_fst S ell hell1 hlt (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
  have hmarg2 : finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.2)
      = finsetProb (grAmbient S ell) (fun L => ∃ Q ∈ 𝒬, Q ≤ L) :=
    finsetProb_grEdgeAmbient_snd S ell hell1 hlt (fun L => ∃ Q ∈ 𝒬, Q ≤ L)
  have hstep : finsetProb (grEdgeAmbient S ell) (EdgeAgrees F)
      ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F')
        + finsetProb (grEdgeAmbient S ell)
            (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2)) := by
    refine finsetProb_le_add (grEdgeAmbient S ell) (EdgeAgrees F) (EdgeAgrees F')
      (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2)) (fun p _ hp => ?_)
    by_cases h1 : ∃ Q ∈ 𝒬, Q ≤ p.1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : ∃ Q ∈ 𝒬, Q ≤ p.2
    · exact Or.inr (Or.inr h2)
    have e1 : F' p.1 = F p.1 := by rw [hF'eq, ite_eq_right h1]
    have e2 : F' p.2 = F p.2 := by rw [hF'eq, ite_eq_right h2]
    obtain ⟨g₁, g₂, hg₁, hg₂, hgg⟩ := hp
    exact Or.inl ⟨g₁, g₂, by rw [e1]; exact hg₁, by rw [e2]; exact hg₂, hgg⟩
  have hor : finsetProb (grEdgeAmbient S ell)
        (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2))
      ≤ finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.1)
        + finsetProb (grEdgeAmbient S ell) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.2) :=
    finsetProb_le_add (grEdgeAmbient S ell)
      (fun p => (∃ Q ∈ 𝒬, Q ≤ p.1) ∨ (∃ Q ∈ 𝒬, Q ≤ p.2))
      (fun p => ∃ Q ∈ 𝒬, Q ≤ p.1) (fun p => ∃ Q ∈ 𝒬, Q ≤ p.2) (fun _ _ hp => hp)
  have hagr' : θ ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F') := by
    rw [hmarg1,hmarg2] at hor
    linarith
  -- Step 3: Theorem D.7 on the nil-ed table produces a zoom-in that is already in `𝒬`.
  obtain ⟨f, Q, W, hQW, hWS, hQd, hWd, hdense⟩ := h7 F' hagr'
  have hmono : finsetProb (zoomAmbient ell Q W) (TableAgrees F' f)
      ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) := by
    refine finsetProb_mono _ _ _ (fun U _ hU => ?_)
    obtain ⟨g, hg, hga⟩ := hU
    rw [hF'eq] at hg
    split_ifs at hg with hc
    exact ⟨g, hg, hga⟩
  have hQmem : Q ∈ 𝒬 := h𝒬mem Q W f hQd hQW hWS hWd (le_trans hdense hmono)
  -- Step 4: but `F'` is `nil` on every `L` of that zoom window.
  have hzero : finsetProb (zoomAmbient ell Q W) (TableAgrees F' f) = 0 := by
    refine finsetProb_eq_zero_of_forall_not _ _ (fun U hU hUs => ?_)
    obtain ⟨hQU, -, -⟩ := mem_zoomAmbient.1 hU
    obtain ⟨g, hg, -⟩ := hUs
    rw [hF'eq] at hg
    split_ifs at hg with hc
    exact hc ⟨Q, hQmem, hQU⟩
  rw [hzero] at hdense
  exact absurd hdense (not_le.2 hηpos)


/-- The edge threshold `2^{5-r}` covers `2^{4-r}` plus the two-endpoint nil-out loss `2·2^{-q}`
when `r ≤ q`. -/
theorem two_rpow_original_nilOut_budget {q r : ℕ} (hrq : r ≤ q) :
    (2 : ℝ)^(4-(r : ℝ))+2*(2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(5-(r : ℝ)) := by
  have hqR : (r : ℝ) ≤ q := by exact_mod_cast hrq
  have hh : (2 : ℝ)^(-(q : ℝ)) ≤ (2 : ℝ)^(-(r : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e4 : (2 : ℝ)^(4-(r : ℝ))=16*(2 : ℝ)^(-(r : ℝ)) := by
    have he := two_rpow_natSub 4 r
    norm_num at he ⊢
    rw [he]
  have e5 : (2 : ℝ)^(5-(r : ℝ))=32*(2 : ℝ)^(-(r : ℝ)) := by
    have he := two_rpow_natSub 5 r
    norm_num at he ⊢
    rw [he]
  rw [e4,e5]
  have hp : (0 : ℝ) ≤ (2 : ℝ)^(-(r : ℝ)) := by positivity
  linarith

/-- The contradiction of Theorem 3.2 at cutoff `r ≤ q`: Theorem D.7 at threshold `2^{4-r}` and
edge agreement `2^{5-r}`. -/
theorem theorem32_contradiction_of_cutoff.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q r : ℕ) (η : ℝ) (hηpos : 0 < η)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q + ell ≤ S.card) (hq : q + 1 ≤ ell) (hrq : r ≤ q) (hr5 : 5 ≤ r)
    (h7 : ∀ T : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2),
      (2 : ℝ)^(4-(r : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees T) →
      ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q ∧
        finrank (ZMod 2) W = S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees T f))
    (hagr : (2 : ℝ) ^ ((5 : ℝ) - (r : ℝ))
        ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F))
    (𝒬 : Finset (Submodule (ZMod 2) (F2Vec ι)))
    (h𝒬sub : ∀ Q ∈ 𝒬, Q ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q)
    (h𝒬card : 𝒬.card * 2 ^ (q + ell * (q+1)) < Grassmann.NonExpanding.gauss2 S.card q)
    (h𝒬mem : ∀ (Q W : Submodule (ZMod 2) (F2Vec ι)) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2),
        finrank (ZMod 2) Q = q → Q ≤ W → W ≤ coordSubspace S →
        finrank (ZMod 2) W = S.card - q →
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) → Q ∈ 𝒬) :
    False := by
  exact theorem32_contradiction_at_edge_bound S ell q η ((2 : ℝ)^(4-(r : ℝ)))
    hηpos F hn hq (by omega) h7 (by
      have hsmall := nilOut_vertex_bound_le (ell := ell) (q := q) (by omega)
      have hbudget := two_rpow_original_nilOut_budget hrq
      linarith only [hsmall, hbudget, hagr])
    𝒬 h𝒬sub h𝒬card h𝒬mem

/-- The contradiction of Theorem 3.2 from `TheoremD7At C`, at cutoff `q`. -/
theorem theorem32_contradiction.{u} {C : ℝ} (h7 : TheoremD7At.{u} C)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q + ell ≤ S.card) (hq : q + 1 ≤ ell) (hq5 : 5 ≤ q)
    (hagr : (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ))
        ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F))
    (𝒬 : Finset (Submodule (ZMod 2) (F2Vec ι)))
    (h𝒬sub : ∀ Q ∈ 𝒬, Q ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q)
    (h𝒬card : 𝒬.card * 2 ^ (q + ell * ell) < Grassmann.NonExpanding.gauss2 S.card q)
    (h𝒬mem : ∀ (Q W : Submodule (ZMod 2) (F2Vec ι)) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2),
        finrank (ZMod 2) Q = q → Q ≤ W → W ≤ coordSubspace S →
        finrank (ZMod 2) W = S.card - q →
        (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)
          ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f) → Q ∈ 𝒬) :
    False := by
  refine theorem32_contradiction_of_cutoff S ell q q
    ((2 : ℝ)^(-C*(q : ℝ)^2)) (by positivity) F hn hq le_rfl hq5
    (fun T hT => h7 S ell q T hn hq hT) hagr 𝒬 h𝒬sub ?_ h𝒬mem
  exact (Nat.mul_le_mul_left 𝒬.card
    (Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ))
      (by nlinarith [Nat.mul_le_mul_left ell hq]))).trans_lt h𝒬card

/-- **Theorem 3.2 follows from Theorem D.7**, by the "nil out the good zoom-ins" argument of the
paper, run on `𝒬 = {Q ∈ Gr(𝔽₂^S, q) | Q already has a dense zoom window}`. -/
theorem theorem32_of_decoding_at_edge_bound.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q : ℕ)
    (η θ : ℝ) (hηpos : 0 < η) (hqpos : 0 < q)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q+ell ≤ S.card) (hq : q+1 ≤ ell)
    (h7 : ∀ T : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2),
      θ ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees T) →
      ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q ∧
        finrank (ZMod 2) W = S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees T f))
    (hagr : (θ+2*(2 : ℝ)^(-((ell+q^2 : ℕ) : ℝ))) ≤
      finsetProb (grEdgeAmbient S ell) (EdgeAgrees F)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤ finsetProb (grAmbient S q) (fun Q =>
      ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) W = S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  set 𝒬 : Finset (Submodule (ZMod 2) (F2Vec ι)) :=
    (grAmbient S q).filter (fun Q =>
      ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧
          finrank (ZMod 2) W = S.card - q ∧
          η
            ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) with h𝒬
  refine theorem32_contradiction_at_edge_bound S ell q η θ hηpos F hn hq hqpos h7 hagr 𝒬 ?_ ?_ ?_
  · intro Q hQ
    rw [h𝒬, Finset.mem_filter] at hQ
    exact mem_grAmbient.1 hQ.1
  · -- the counting form of `hcon`
    have hgq : 0 < Grassmann.NonExpanding.gauss2 S.card q :=
      Grassmann.NonExpanding.gauss2_pos (by omega)
    have hprob : finsetProb (grAmbient S q) (fun Q =>
        ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec ι)),
          Q ≤ W ∧ W ≤ coordSubspace S ∧
            finrank (ZMod 2) W = S.card - q ∧
            η
              ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f))
        = (𝒬.card : ℝ) / (Grassmann.NonExpanding.gauss2 S.card q : ℝ) := by
      rw [finsetProb_eq_card_div, card_grAmbient S q, h𝒬]
    rw [hprob] at hcon
    have hexp : (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ)*((q : ℝ)+1))
        = ((2 : ℝ) ^ (q + ell * (q+1)))⁻¹ := by
      have e : -(q : ℝ) - (ell : ℝ)*((q : ℝ)+1) = -(((q + ell * (q+1) : ℕ) : ℝ)) := by
        push_cast; ring
      rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hexp] at hcon
    have hgqR : (0 : ℝ) < (Grassmann.NonExpanding.gauss2 S.card q : ℝ) := by exact_mod_cast hgq
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q + ell * (q+1)) := by positivity
    rw [div_lt_iff₀ hgqR, inv_mul_eq_div, lt_div_iff₀ h2pos] at hcon
    have : ((𝒬.card * 2 ^ (q + ell * (q+1)) : ℕ) : ℝ)
        < ((Grassmann.NonExpanding.gauss2 S.card q : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro Q W f hQd hQW hWS hWd hdense
    rw [h𝒬, Finset.mem_filter]
    exact ⟨mem_grAmbient.2 ⟨le_trans hQW hWS, hQd⟩, ⟨f, W, hQW, hWS, hWd, hdense⟩⟩


/-- Theorem 3.2 at cutoff `r ≤ q`: Theorem D.7 at threshold `2^{4-r}` and edge agreement
`2^{5-r}` give a `2^{-q-ℓ(q+1)}` fraction of zoom-ins with a dense window. -/
theorem theorem32_of_decoding.{u}
    {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (ell q r : ℕ)
    (η : ℝ) (hηpos : 0 < η) (hrq : r ≤ q)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q+ell ≤ S.card) (hq : q+1 ≤ ell)
    (h7 : ∀ T : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2),
      (2 : ℝ)^(4-(r : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees T) →
      ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (Q W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) Q = q ∧
        finrank (ZMod 2) W = S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees T f))
    (hagr : (2 : ℝ)^(5-(r : ℝ)) ≤ finsetProb (grEdgeAmbient S ell) (EdgeAgrees F)) :
    (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)*((q : ℝ)+1)) ≤ finsetProb (grAmbient S q) (fun Q =>
      ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ coordSubspace S ∧ finrank (ZMod 2) W = S.card-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) := by
  classical
  -- the hypothesis is vacuous unless `r ≥ 5`
  have hr5 : 5 ≤ r := by
    by_contra hlt
    push_neg at hlt
    have hrR : (r : ℝ) < 5 := by exact_mod_cast hlt
    have h0 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((5 : ℝ) - (r : ℝ)) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num)).2 (by linarith)
    rw [Real.rpow_zero] at h0
    have h2 := finsetProb_le_one (grEdgeAmbient S ell) (EdgeAgrees F)
    linarith
  exact theorem32_of_decoding_at_edge_bound S ell q η ((2 : ℝ)^(4-(r : ℝ)))
    hηpos (by omega) F hn hq h7 (by
      have hsmall := nilOut_vertex_bound_le (ell := ell) (q := q) (by omega)
      have hbudget := two_rpow_original_nilOut_budget hrq
      linarith only [hsmall, hbudget, hagr])

/-- Theorem 3.2 (`Theorem32At C`) follows from Theorem D.7 (`TheoremD7At C`), taking the cutoff
equal to `q`. -/
theorem theorem32At_of_D7.{u} {C : ℝ} (h7 : TheoremD7At.{u} C) : Theorem32At.{u} C := by
  intro ι _ _ S ell q F hn hq hagr
  refine le_trans ?_ (theorem32_of_decoding S ell q q ((2 : ℝ)^(-C*(q : ℝ)^2))
    (by positivity) le_rfl F hn hq (fun T hT => h7 S ell q T hn hq hT) hagr)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hqr : (q : ℝ)+1 ≤ (ell : ℝ) := by exact_mod_cast hq
  nlinarith

/-- Theorem D.7 at the constant `C = 513`, from Lemma D.6 at `513`
(`grassmannExpansion_513`) via `theoremD7At_of_grExpansionAt`. -/
theorem theoremD7At_513.{u} : TheoremD7At.{u} 513 :=
  theoremD7At_of_grExpansionAt.{u} grassmannExpansion_513.{u}

/-- **Theorem 3.2 at the explicit constant `C = 513`.**

Nothing between `grExpansionFin_513` and here constrains `C`: Lemma D.6, Theorem D.7 and the
nil-out argument all pass it on unchanged, so the number that `grExpansionFin_513` proves is the
number Theorem 3.2 holds at.

The explicit constant is needed.  An application of Definition 6.47 must discharge
`exp(-q₀³) ≤ 2^{-C q₀²}`, which needs an **upper** bound on `C`; and `C` is absolute, fixed before
Condition 3.9 picks `q₀`, so the side condition cannot be discharged inside a statement that has
already quantified `C` away.  With the number in hand the condition is `q₀ ≥ 513·log 2`, i.e.
`q₀ ≥ 356` — see `exp_neg_cube_le_two_rpow_513`. -/
theorem theorem_3_2_at.{u} : Theorem32At.{u} 513 :=
  theorem32At_of_D7 theoremD7At_513.{u}

/-- **Theorem 3.2 of TR26-179**: there is an absolute constant `C > 0` for which `Theorem32At C`
holds.

Theorem 3.2 is not an instance of Theorem 3.3 (`theorem_3_3`): it concerns tables of linear
functionals, its hypothesis is only agreement on the intersection `L₁ ∩ L₂`, and its conclusion is
a functional rather than an alphabet symbol.  Its chain is `grassmannExpansion` (Lemma D.6) →
`theoremD7At_of_grExpansionAt` (D.7) → `theorem32At_of_D7`. -/
theorem theorem_3_2.{u} : ∃ C : ℝ, 0 < C ∧ Theorem32At.{u} C :=
  ⟨513, by norm_num, theorem_3_2_at.{u}⟩


/-! ## Theorem 3.2 over an arbitrary ambient subspace

`Theorem32At` is stated over a **coordinate** subspace `𝔽₂^S`, which is what the Appendix D
machinery (`grAmbient`, `gauss2_zoom_estimate`, the `Fin n` matrix model) is built on.  Lemma 6.48
(in `Hardness.FourToOne.Inner.Soundness`) needs it over `𝒱(ℰ) =
alicePacketSpace p`, a *spanned* subspace of `PacketVec V k t = F2Vec (Fin t × …)` which is not a
coordinate subspace.  `Theorem32Sub` is the form it applies, and `theorem32Sub_of_theorem32At`
transports along an ambient injection `g : 𝔽₂^{Fin n} ↪ 𝔽₂^ι` with `range g = V₀`, exactly as
`grExpansionAt_of_fin` does for Lemma D.6.

Because the table is functional-valued, two things are transported here that
`grExpansionAt_of_fin` does not need to transport:

* the table pulls back as `F₀ V = (F (g V)).map (· ∘ g)`, and
* an `f₀ : (𝔽₂^{Fin n})*` pushes forward as `f₀ ∘ r` for a **linear retraction** `r` of `g`
  (`LinearMap.exists_leftInverse_of_injective`).  Any retraction works: `TableAgrees` only ever
  reads `f` on subspaces of `V₀`, where `r ∘ g = id` pins it down.

The universe is the one subtlety.  `Theorem32At.{u}` quantifies `ι : Type u`, so it cannot be
instantiated at `Fin n : Type 0` unless `u = 0`; the transport therefore takes
`Theorem32At.{0}` and produces `Theorem32Sub.{u}` for every `u`.  That is fine because
`theorem_3_2` is universe-polymorphic. -/

/-- `Gr(V₀, ℓ)` for an arbitrary subspace `V₀ ≤ 𝔽₂^ι`.  `grAmbient S ell` is the special case
`V₀ = 𝔽₂^S`, definitionally (`grOf_coordSubspace`). -/
def grOf (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι)) :=
  Finset.univ.filter fun U => U ≤ V₀ ∧ finrank (ZMod 2) U = ell

theorem mem_grOf {V₀ : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    {U : Submodule (ZMod 2) (F2Vec ι)} :
    U ∈ grOf V₀ ell ↔ U ≤ V₀ ∧ finrank (ZMod 2) U = ell := by
  simp [grOf]

/-- **Edges with intersection dimension `b`.**  The ordered pairs drawn from a ground set `s` of
subspaces whose intersection has dimension exactly `b`.  This is `GrEdge`'s `b`-parameter, but
over an arbitrary `Finset` of *ambient* submodules rather than over a whole space, so the same
definition serves

* the Grassmann graph `𝒢(V₀, ℓ)` itself, `s = grOf V₀ ℓ`, `b = ℓ - 1` (`grEdgeOf`);
* Lemma 6.46 / Lemma 6.61 over `𝒱(ℰ)`, the same with `V₀ = alicePacketSpace p`; and
* §6.7's `agree(ℰ, 𝒰, W, Q')`, where `s = zoomAmbient ℓ₁ Q' W` is a *zoom window* and
  `b = ⌊ℓ₁/10⌋`.

Working with ambient submodules avoids stating these over a subtype such as
`↥(packetSpace …)`. -/
def edgesOn (s : Finset (Submodule (ZMod 2) (F2Vec ι))) (b : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  (s ×ˢ s).filter fun p => finrank (ZMod 2) ↥(p.1 ⊓ p.2) = b

omit [Fintype ι] [DecidableEq ι] in
theorem mem_edgesOn {s : Finset (Submodule (ZMod 2) (F2Vec ι))} {b : ℕ}
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)} :
    p ∈ edgesOn s b ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ finrank (ZMod 2) ↥(p.1 ⊓ p.2) = b := by
  simp [edgesOn, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The ordered pairs of `ℓ`-subspaces of `V₀` meeting in dimension `b`. -/
def grEdgeOfAt (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell b : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  edgesOn (grOf V₀ ell) b

theorem mem_grEdgeOfAt {V₀ : Submodule (ZMod 2) (F2Vec ι)} {ell b : ℕ}
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)} :
    p ∈ grEdgeOfAt V₀ ell b ↔ p.1 ∈ grOf V₀ ell ∧ p.2 ∈ grOf V₀ ell ∧
      finrank (ZMod 2) ↥(p.1 ⊓ p.2) = b :=
  mem_edgesOn

/-- The ordered edges of the Grassmann graph `Gr(V₀, ℓ)`: the `b = ℓ - 1` case. -/
def grEdgeOf (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  grEdgeOfAt V₀ ell (ell - 1)

theorem grEdgeOf_eq_grEdgeOfAt (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    grEdgeOf V₀ ell = grEdgeOfAt V₀ ell (ell - 1) := rfl

theorem mem_grEdgeOf {V₀ : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)} :
    p ∈ grEdgeOf V₀ ell ↔ p.1 ∈ grOf V₀ ell ∧ p.2 ∈ grOf V₀ ell ∧
      finrank (ZMod 2) ↥(p.1 ⊓ p.2) = ell - 1 :=
  mem_grEdgeOfAt

theorem grOf_coordSubspace (S : Finset ι) (ell : ℕ) :
    grOf (coordSubspace S) ell = grAmbient S ell := rfl

theorem grEdgeOf_coordSubspace (S : Finset ι) (ell : ℕ) :
    grEdgeOf (coordSubspace S) ell = grEdgeAmbient S ell := rfl

/-- The conclusion event of Theorem 3.2 at a zoom-in `Q`: some zoom-out `W` of codimension `q`
in `V₀` and some ambient functional `f` on which the table is `2^{-Cq²}`-dense.

Named rather than inlined for the `Finset.filter`/`Decidable` reason recorded on `PairAgrees`. -/
def HasDenseWindow (C : ℝ) (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (Q : Submodule (ZMod 2) (F2Vec ι)) : Prop :=
  ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec ι)),
    Q ≤ W ∧ W ≤ V₀ ∧ finrank (ZMod 2) W = finrank (ZMod 2) V₀ - q ∧
      (2 : ℝ) ^ (-C * (q : ℝ) ^ 2)
        ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)

/-- **Theorem 3.2 over an arbitrary subspace `V₀` of the ambient `𝔽₂^ι`.**  Same statement as
`Theorem32At` with `𝔽₂^S` replaced by `V₀` and `|S|` by `dim V₀`. -/
def Theorem32Sub (C : ℝ) : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q : ℕ)
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2)),
    q + ell ≤ finrank (ZMod 2) V₀ → q + 1 ≤ ell →
    (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ)) ≤ finsetProb (grEdgeOf V₀ ell) (EdgeAgrees F) →
    (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
      ≤ finsetProb (grOf V₀ q) (HasDenseWindow C V₀ ell q F)

/-- **Transport of Theorem 3.2 from a coordinate subspace to an arbitrary one.**  A bound of the
form "edge agreement `θ ℓ` implies a `lower ℓ` fraction of zoom-ins with an `η`-dense window",
proved for every table over `𝔽₂^{Fin n}`, holds over every subspace `V₀` with `dim V₀ = n`; the
probabilities correspond under bijections induced by an ambient injection. -/
theorem theorem32Sub_of_fin_model.{u} (q : ℕ) (η : ℝ) (θ lower : ℕ → ℝ)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ)
    (h : ∀
      (F : Submodule (ZMod 2) (F2Vec (Fin (finrank (ZMod 2) V₀))) →
        Option (F2Vec (Fin (finrank (ZMod 2) V₀)) →ₗ[ZMod 2] ZMod 2)),
      q+ell ≤ finrank (ZMod 2) V₀ → q+1 ≤ ell →
      θ ell ≤ finsetProb
        (grEdgeAmbient (Finset.univ : Finset (Fin (finrank (ZMod 2) V₀))) ell) (EdgeAgrees F) →
      lower ell ≤
        finsetProb (grAmbient (Finset.univ : Finset (Fin (finrank (ZMod 2) V₀))) q) (fun Q =>
          ∃ (f : F2Vec (Fin (finrank (ZMod 2) V₀)) →ₗ[ZMod 2] ZMod 2)
            (W : Submodule (ZMod 2) (F2Vec (Fin (finrank (ZMod 2) V₀)))),
            Q ≤ W ∧ W ≤ coordSubspace Finset.univ ∧
              finrank (ZMod 2) W = finrank (ZMod 2) V₀-q ∧
            η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)))
    (F : Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2))
    (hn : q+ell ≤ finrank (ZMod 2) V₀) (hq : q+1 ≤ ell)
    (hagr : θ ell ≤ finsetProb (grEdgeOf V₀ ell) (EdgeAgrees F)) :
    lower ell ≤
      finsetProb (grOf V₀ q) (fun Q => ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2)
        (W : Submodule (ZMod 2) (F2Vec ι)),
        Q ≤ W ∧ W ≤ V₀ ∧ finrank (ZMod 2) W = finrank (ZMod 2) V₀-q ∧
        η ≤ finsetProb (zoomAmbient ell Q W) (TableAgrees F f)) := by
  classical
  set n : ℕ := finrank (ZMod 2) V₀ with hnV
  -- an ambient injection `g : 𝔽₂^{Fin n} ↪ 𝔽₂^ι` with range `V₀`
  have hfr : finrank (ZMod 2) (F2Vec (Fin n)) = finrank (ZMod 2) V₀ := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : F2Vec (Fin n) ≃ₗ[ZMod 2] V₀ := LinearEquiv.ofFinrankEq _ _ hfr
  let g : F2Vec (Fin n) →ₗ[ZMod 2] F2Vec ι :=
    V₀.subtype.comp (e : F2Vec (Fin n) →ₗ[ZMod 2] V₀)
  have hginj : Function.Injective g := by
    intro a b hab
    have hval : ((e a : V₀) : F2Vec ι) = ((e b : V₀) : F2Vec ι) := hab
    exact e.injective (Subtype.ext hval)
  have hgrange : LinearMap.range g = V₀ := by
    refine le_antisymm ?_ ?_
    · rintro x ⟨v, rfl⟩
      exact (e v).2
    · intro x hx
      exact ⟨e.symm ⟨x, hx⟩, by simp [g]⟩
  obtain ⟨r, hr⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hginj)
  have hrg : ∀ x, r (g x) = x := by
    intro x
    have := congrArg (fun L : F2Vec (Fin n) →ₗ[ZMod 2] F2Vec (Fin n) => L x) hr
    simpa using this
  set Ψ : Submodule (ZMod 2) (F2Vec (Fin n)) → Submodule (ZMod 2) (F2Vec ι) :=
    fun V => Submodule.map g V with hΨdef
  have hΨle : ∀ V, Ψ V ≤ V₀ := by
    intro V
    have hle : Submodule.map g V ≤ LinearMap.range g := by
      rw [← Submodule.map_top]; exact Submodule.map_mono le_top
    rw [hgrange] at hle
    exact hle
  have hΨrank : ∀ V, finrank (ZMod 2) (Ψ V) = finrank (ZMod 2) V :=
    fun V => ((Submodule.equivMapOfInjective g hginj V).finrank_eq).symm
  have hΨmono : ∀ V₁ V₂, Ψ V₁ ≤ Ψ V₂ ↔ V₁ ≤ V₂ :=
    fun V₁ V₂ => Submodule.map_le_map_iff_of_injective hginj V₁ V₂
  have hΨinj : Function.Injective Ψ := Submodule.map_injective_of_injective hginj
  have hΨsurj : ∀ U : Submodule (ZMod 2) (F2Vec ι), U ≤ V₀ → ∃ V, Ψ V = U := by
    intro U hU
    refine ⟨Submodule.comap g U, ?_⟩
    have hmc : Submodule.map g (Submodule.comap g U) = LinearMap.range g ⊓ U :=
      Submodule.map_comap_eq g U
    rw [hgrange, inf_eq_right.2 hU] at hmc
    exact hmc
  have hΨinf : ∀ V₁ V₂, Ψ (V₁ ⊓ V₂) = Ψ V₁ ⊓ Ψ V₂ :=
    fun V₁ V₂ => Submodule.map_inf g hginj
  have hΨmem : ∀ (V : Submodule (ZMod 2) (F2Vec (Fin n))) (y : F2Vec ι),
      y ∈ Ψ V ↔ ∃ x ∈ V, g x = y := fun V y => Submodule.mem_map
  -- the pulled-back table
  set F₀ : Submodule (ZMod 2) (F2Vec (Fin n)) → Option (F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2) :=
    fun V => (F (Ψ V)).map (fun hfun => hfun.comp g) with hF₀
  have hF₀some : ∀ V h₀, F₀ V = some h₀ ↔ ∃ h₁, F (Ψ V) = some h₁ ∧ h₀ = h₁.comp g := by
    intro V h₀
    rw [hF₀]
    cases hcase : F (Ψ V) with
    | none => simp [hcase]
    | some h₁ => simp [hcase, eq_comm]
  -- the edge test transports
  have hEdge : ∀ p : Submodule (ZMod 2) (F2Vec (Fin n)) × Submodule (ZMod 2) (F2Vec (Fin n)),
      EdgeAgrees F₀ p ↔ EdgeAgrees F (Ψ p.1, Ψ p.2) := by
    intro p
    constructor
    · rintro ⟨a₁, a₂, ha₁, ha₂, hagree⟩
      obtain ⟨h₁, hh₁, rfl⟩ := (hF₀some _ _).1 ha₁
      obtain ⟨h₂, hh₂, rfl⟩ := (hF₀some _ _).1 ha₂
      refine ⟨h₁, h₂, hh₁, hh₂, ?_⟩
      intro y hy
      rw [show (Ψ p.1 ⊓ Ψ p.2 : Submodule (ZMod 2) (F2Vec ι)) = Ψ (p.1 ⊓ p.2) from
        (hΨinf _ _).symm] at hy
      obtain ⟨x, hx, rfl⟩ := (hΨmem _ _).1 hy
      exact hagree x hx
    · rintro ⟨h₁, h₂, hh₁, hh₂, hagree⟩
      refine ⟨h₁.comp g, h₂.comp g, (hF₀some _ _).2 ⟨h₁, hh₁, rfl⟩,
        (hF₀some _ _).2 ⟨h₂, hh₂, rfl⟩, ?_⟩
      intro x hx
      have hy : g x ∈ (Ψ p.1 ⊓ Ψ p.2 : Submodule (ZMod 2) (F2Vec ι)) := by
        rw [← hΨinf]
        exact (hΨmem _ _).2 ⟨x, hx, rfl⟩
      exact hagree (g x) hy
  -- the vertex test transports
  have hTable : ∀ (f₀ : F2Vec (Fin n) →ₗ[ZMod 2] ZMod 2)
      (V : Submodule (ZMod 2) (F2Vec (Fin n))),
      TableAgrees F₀ f₀ V ↔ TableAgrees F (f₀.comp r) (Ψ V) := by
    intro f₀ V
    constructor
    · rintro ⟨a, ha, hav⟩
      obtain ⟨h₁, hh₁, rfl⟩ := (hF₀some _ _).1 ha
      refine ⟨h₁, hh₁, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (hΨmem _ _).1 hy
      have := hav x hx
      simpa [hrg] using this
    · rintro ⟨h₁, hh₁, hav⟩
      refine ⟨h₁.comp g, (hF₀some _ _).2 ⟨h₁, hh₁, rfl⟩, ?_⟩
      intro x hx
      have hy : g x ∈ Ψ V := (hΨmem _ _).2 ⟨x, hx, rfl⟩
      have := hav (g x) hy
      simpa [hrg] using this
  -- feed `Theorem32At` at `ι = Fin n`, `S = univ`
  have hcardu : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hn' : q + ell ≤ (Finset.univ : Finset (Fin n)).card := by rw [hcardu]; exact hn
  have hedgeEq : finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F₀)
      = finsetProb (grEdgeOf V₀ ell) (EdgeAgrees F) := by
    refine finsetProb_bij _ _ (fun p => (Ψ p.1, Ψ p.2)) _ _ ?_ ?_ ?_ (fun p _ => hEdge p)
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_grEdgeAmbient.1 hp
      obtain ⟨-, h1d⟩ := mem_grAmbient.1 h1
      obtain ⟨-, h2d⟩ := mem_grAmbient.1 h2
      refine mem_grEdgeOf.2 ⟨mem_grOf.2 ⟨hΨle _, by rw [hΨrank, h1d]⟩,
        mem_grOf.2 ⟨hΨle _, by rw [hΨrank, h2d]⟩, ?_⟩
      rw [show (Ψ p.1 ⊓ Ψ p.2 : Submodule (ZMod 2) (F2Vec ι)) = Ψ (p.1 ⊓ p.2) from
        (hΨinf _ _).symm, hΨrank, h3]
    · intro p₁ _ p₂ _ hh
      exact Prod.ext (hΨinj (congrArg Prod.fst hh)) (hΨinj (congrArg Prod.snd hh))
    · intro pr hpr
      obtain ⟨h1, h2, h3⟩ := mem_grEdgeOf.1 hpr
      obtain ⟨h1le, h1d⟩ := mem_grOf.1 h1
      obtain ⟨h2le, h2d⟩ := mem_grOf.1 h2
      obtain ⟨V₁, hV₁⟩ := hΨsurj pr.1 h1le
      obtain ⟨V₂, hV₂⟩ := hΨsurj pr.2 h2le
      refine ⟨(V₁, V₂), mem_grEdgeAmbient.2 ⟨?_, ?_, ?_⟩, ?_⟩
      · exact mem_grAmbient.2 ⟨by rw [coordSubspace_univ_eq_top]; exact le_top,
          by rw [← hΨrank, hV₁, h1d]⟩
      · exact mem_grAmbient.2 ⟨by rw [coordSubspace_univ_eq_top]; exact le_top,
          by rw [← hΨrank, hV₂, h2d]⟩
      · rw [← hΨrank, hΨinf, hV₁, hV₂]; exact h3
      · rw [Prod.ext_iff]; exact ⟨hV₁, hV₂⟩
  have hagr' : θ ell
      ≤ finsetProb (grEdgeAmbient (Finset.univ : Finset (Fin n)) ell) (EdgeAgrees F₀) := by
    rw [hedgeEq]; exact hagr
  have hmain := h F₀ hn hq hagr'
  refine le_trans hmain (le_trans (finsetProb_mono _ _
    (fun Q₀ => ∃ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) (W : Submodule (ZMod 2) (F2Vec ι)),
      Ψ Q₀ ≤ W ∧ W ≤ V₀ ∧ finrank (ZMod 2) W = finrank (ZMod 2) V₀-q ∧
      η ≤ finsetProb (zoomAmbient ell (Ψ Q₀) W) (TableAgrees F f)) ?_) (le_of_eq ?_))
  · -- the conclusion event transports forwards
    rintro Q₀ - ⟨f₀, W₀, hQW, -, hWd, hdense⟩
    refine ⟨f₀.comp r, Ψ W₀, (hΨmono _ _).2 hQW, hΨle _, ?_, ?_⟩
    · rw [hΨrank, hWd]
    · refine le_trans hdense (le_of_eq ?_)
      refine finsetProb_bij _ _ Ψ _ _ ?_ (fun a _ b _ hh => hΨinj hh) ?_ (fun V _ => hTable f₀ V)
      · intro V hV
        obtain ⟨h1, h2, h3⟩ := mem_zoomAmbient.1 hV
        exact mem_zoomAmbient.2 ⟨(hΨmono _ _).2 h1, (hΨmono _ _).2 h2, by rw [hΨrank, h3]⟩
      · intro U hU
        obtain ⟨h1, h2, h3⟩ := mem_zoomAmbient.1 hU
        obtain ⟨V, rfl⟩ := hΨsurj U (le_trans h2 (hΨle W₀))
        exact ⟨V, mem_zoomAmbient.2 ⟨(hΨmono _ _).1 h1, (hΨmono _ _).1 h2,
          by rw [← hΨrank, h3]⟩, rfl⟩
  · -- and the two vertex sets correspond
    refine finsetProb_bij _ _ Ψ _ _ ?_ (fun a _ b _ hh => hΨinj hh) ?_ (fun _ _ => Iff.rfl)
    · intro V hV
      obtain ⟨-, h2⟩ := mem_grAmbient.1 hV
      exact mem_grOf.2 ⟨hΨle V, by rw [hΨrank, h2]⟩
    · intro U hU
      obtain ⟨h1, h2⟩ := mem_grOf.1 hU
      obtain ⟨V, rfl⟩ := hΨsurj U h1
      exact ⟨V, mem_grAmbient.2 ⟨by rw [coordSubspace_univ_eq_top]; exact le_top,
        by rw [← hΨrank, h2]⟩, rfl⟩

/-- `Theorem32At.{0} C` (over coordinate subspaces) implies `Theorem32Sub.{u} C` (over arbitrary
subspaces) in every universe. -/
theorem theorem32Sub_of_theorem32At.{u} {C : ℝ} (h : Theorem32At.{0} C) :
    Theorem32Sub.{u} C := by
  intro ι _ _ V₀ ell q F hn hq hagr
  exact theorem32Sub_of_fin_model q ((2 : ℝ)^(-C*(q : ℝ)^2)) (fun _ => (2 : ℝ)^(5-(q : ℝ)))
    (fun ell => (2 : ℝ)^(-(q : ℝ)-(ell : ℝ)^2))
    V₀ ell (fun T hn hq hT => by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        h (Finset.univ : Finset (Fin (finrank (ZMod 2) V₀))) ell q T (by simpa using hn) hq hT)
    F hn hq hagr

/-- **Theorem 3.2 of TR26-179, in the form Lemma 6.48 uses**: over an arbitrary subspace
`V₀ ≤ 𝔽₂^ι`, for every universe, at `C = 513`. -/
theorem theorem_3_2_sub_at.{u} : Theorem32Sub.{u} 513 :=
  theorem32Sub_of_theorem32At.{u} theorem_3_2_at.{0}

/-- The existential form of `theorem_3_2_sub_at`. -/
theorem theorem_3_2_sub.{u} : ∃ C : ℝ, 0 < C ∧ Theorem32Sub.{u} C :=
  ⟨513, by norm_num, theorem_3_2_sub_at.{u}⟩



/-! ## Theorem 3.2 in Definition 6.47's vocabulary

Lemma 6.48 (in `Hardness.FourToOne.Inner.Soundness`) uses Theorem 3.2 as a statement about
`AnswerableAlice`, which is written in a different vocabulary from Appendix D's on **three**
counts.  All three are translated here, so that Lemma 6.48 applies Theorem 3.2 directly.

1. **The window probability.**  `AnswerableAlice` measures the window with `zoomProb ℓ Q W`,
   which is `unifProb` over the *subtype* `GrZoom V ℓ Q W`; Appendix D measures it with
   `finsetProb (zoomAmbient ℓ Q W)` over a `Finset` of ambient submodules.  The ground sets
   coincide, so this is a re-indexing — `zoomProb_eq_finsetProb_zoomAmbient`.

   It is done with `finsetProb_bij` on `Finset.univ`, *not* by rewriting `Fintype.card {x // P x}`:
   the classical `Fintype (Subtype P)` instance for a generic `P` is not the instance the goal
   carries for a concrete one, and `rw`/`simp` fail there.

2. **The codimension.**  `AnswerableAlice` says `relCodim 𝒱(ℰ) W = q₀`; Appendix D produces
   `finrank W = finrank V₀ - q`.  These agree once `q ≤ dim V₀` — `relCodim_eq_of_finrank`.

3. **The entry type.**  `AliceTable3` is `(y : AliceQ3 …) → Option (↥y.2.2 →ₗ 𝔽₂)`: the entry at
   `L` is a functional on `L` *itself*, a dependent type.  Appendix D's tables are
   `Option (𝔽₂^ι →ₗ 𝔽₂)`, ambient.  `ambientize` extends each entry to the ambient space with
   `LinearMap.exists_extend`.  The extension is non-canonical, which is harmless: every statement
   below reads it only on `L`, where `g.comp L.subtype = g` pins it.  This is the same move as the
   retraction in `theorem32Sub_of_theorem32At`, in the opposite direction. -/

section Consumer

open UniqueGames.DKKMS Grassmann.Pseudorandom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Point 1: `unifProb` over a subtype is `finsetProb` over a `Finset` -/

/-- `unifProb` over a finite type is `finsetProb` over its `univ`.  Both conventions send the
empty ground set to `0`. -/
theorem unifProb_eq_finsetProb (α : Type*) [Fintype α] (E : α → Prop) :
    unifProb α E = finsetProb (Finset.univ : Finset α) E := by
  classical
  rcases isEmpty_or_nonempty α with h | h
  · unfold unifProb
    rw [dif_neg (by simpa using h)]
    rw [finsetProb_eq_card_div]
    simp
  · rw [unifProb_eq_ratio α E, finsetProb_eq_card_div, Finset.card_univ]
    congr 1
    exact Finset.sum_boole (s := (Finset.univ : Finset α)) (p := E)

/-- **Point 1.**  `zoomProb`, which is `unifProb` over the subtype `GrZoom`, is `finsetProb` over
the ambient `Finset` `zoomAmbient`.  The bijection is `L ↦ ↑↑L`. -/
theorem zoomProb_eq_finsetProb_zoomAmbient (ell : ℕ)
    (Q W : Submodule (ZMod 2) (F2Vec ι)) (P : Submodule (ZMod 2) (F2Vec ι) → Prop) :
    zoomProb ell Q W (fun L => P (L : Submodule (ZMod 2) (F2Vec ι)))
      = finsetProb (zoomAmbient ell Q W) P := by
  classical
  rw [zoomProb, unifProb_eq_finsetProb]
  refine finsetProb_bij _ _
    (fun L : GrZoom (F2Vec ι) ell Q W => (L.1 : Submodule (ZMod 2) (F2Vec ι)))
    _ _ ?_ ?_ ?_ (fun _ _ => Iff.rfl)
  · intro L _
    obtain ⟨hQ, hW⟩ := mem_grZoom L
    exact mem_zoomAmbient.2 ⟨hQ, hW, L.1.2⟩
  · intro L₁ _ L₂ _ hh
    exact Subtype.ext (Subtype.ext hh)
  · intro U hU
    obtain ⟨hQ, hW, hrank⟩ := mem_zoomAmbient.1 hU
    exact ⟨⟨⟨U, hrank⟩, mem_zoom.2 ⟨hQ, hW⟩⟩, Finset.mem_univ _, rfl⟩

/-! ### Point 2: `relCodim` versus `finrank` -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Point 2.**  Appendix D produces `dim W = dim V₀ - q`; Definition 6.47 asks for
`relCodim V₀ W = q`. -/
theorem relCodim_eq_of_finrank {V₀ W : Submodule (ZMod 2) (F2Vec ι)} {q : ℕ}
    (hq : q ≤ finrank (ZMod 2) V₀)
    (hW : finrank (ZMod 2) W = finrank (ZMod 2) V₀ - q) :
    relCodim V₀ W = q := by
  -- `relCodim` is stated over `Boolean.F2`; spell the subtraction over `ZMod 2` first, or
  -- `omega` atomises `finrank F2 V₀` and `finrank (ZMod 2) V₀` separately and fails.
  have h : relCodim V₀ W = finrank (ZMod 2) V₀ - finrank (ZMod 2) W := rfl
  rw [h, hW]
  omega

/-! ### Point 3: `L*`-valued tables -/

/-- An `L*`-valued table: the entry at `L` is a functional on `L` itself.  This is the shape
`AliceTable3` has at a fixed packet, i.e. `fun L => F (p.1, p.2, L)`. -/
def SubTable (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  ∀ L : Submodule (ZMod 2) (F2Vec ι), Option (L →ₗ[ZMod 2] ZMod 2)

/-- A chosen ambient extension of a functional defined on a subspace. -/
noncomputable def extendFun {L : Submodule (ZMod 2) (F2Vec ι)}
    (g : L →ₗ[ZMod 2] ZMod 2) : F2Vec ι →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.exists_extend g).choose

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem extendFun_apply {L : Submodule (ZMod 2) (F2Vec ι)}
    (g : L →ₗ[ZMod 2] ZMod 2) (v : L) :
    extendFun g (v : F2Vec ι) = g v := by
  have h := (LinearMap.exists_extend g).choose_spec
  exact DFunLike.congr_fun h v

/-- **Point 3.**  An `L*`-valued table read as an ambient one.  The choice of extension is
immaterial: `TableAgrees` and `EdgeAgrees` read it only on `L`. -/
noncomputable def ambientize (T : SubTable ι) :
    Submodule (ZMod 2) (F2Vec ι) → Option (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
  fun L => (T L).map extendFun

theorem ambientize_eq_some {T : SubTable ι} {L : Submodule (ZMod 2) (F2Vec ι)}
    {h : F2Vec ι →ₗ[ZMod 2] ZMod 2} :
    ambientize T L = some h ↔ ∃ g, T L = some g ∧ h = extendFun g := by
  rw [ambientize]
  cases hc : T L with
  | none => simp
  | some g => simp [eq_comm]

/-- Definition 6.47's `AliceAgrees`, in the ambient vocabulary of this file: `F[L] = f|_L` for an
`L*`-valued table, over a `Gr`-vertex.  Modulo unfolding `aliceRow`, this is *literally*
`Hardness.FourToOne.Inner.AliceAgrees F p f L` with `T = fun L => F (p.1, p.2, L)`. -/
def GrAgrees {ell : ℕ} (T : SubTable ι) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2)
    (L : Gr (F2Vec ι) ell) : Prop :=
  ∃ g, T (L : Submodule (ZMod 2) (F2Vec ι)) = some g ∧
    ∀ v : (L : Submodule (ZMod 2) (F2Vec ι)), g v = f (v : F2Vec ι)

theorem tableAgrees_ambientize_iff (T : SubTable ι) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2)
    (L : Submodule (ZMod 2) (F2Vec ι)) :
    TableAgrees (ambientize T) f L ↔ ∃ g, T L = some g ∧ ∀ v : L, g v = f (v : F2Vec ι) := by
  constructor
  · rintro ⟨h, hh, hagr⟩
    obtain ⟨g, hg, rfl⟩ := ambientize_eq_some.1 hh
    refine ⟨g, hg, fun v => ?_⟩
    rw [← extendFun_apply g v]
    exact hagr (v : F2Vec ι) v.2
  · rintro ⟨g, hg, hagr⟩
    refine ⟨extendFun g, ambientize_eq_some.2 ⟨g, hg, rfl⟩, fun x hx => ?_⟩
    have := hagr ⟨x, hx⟩
    rwa [extendFun_apply g ⟨x, hx⟩]

theorem grAgrees_iff {ell : ℕ} (T : SubTable ι) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2)
    (L : Gr (F2Vec ι) ell) :
    GrAgrees T f L ↔ TableAgrees (ambientize T) f (L : Submodule (ZMod 2) (F2Vec ι)) :=
  (tableAgrees_ambientize_iff T f _).symm

/-- The restricted equality test `F[L₁]|_{L₁∩L₂} = F[L₂]|_{L₁∩L₂}` on an `L*`-valued table,
pointwise.  This is the hypothesis shape Lemma 6.46 delivers. -/
def SubEdgeAgrees (T : SubTable ι)
    (p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) : Prop :=
  ∃ g₁ g₂, T p.1 = some g₁ ∧ T p.2 = some g₂ ∧
    ∀ (v : F2Vec ι) (h₁ : v ∈ p.1) (h₂ : v ∈ p.2), g₁ ⟨v, h₁⟩ = g₂ ⟨v, h₂⟩

theorem edgeAgrees_ambientize_iff (T : SubTable ι)
    (p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :
    EdgeAgrees (ambientize T) p ↔ SubEdgeAgrees T p := by
  constructor
  · rintro ⟨h₁, h₂, hh₁, hh₂, hagr⟩
    obtain ⟨g₁, hg₁, rfl⟩ := ambientize_eq_some.1 hh₁
    obtain ⟨g₂, hg₂, rfl⟩ := ambientize_eq_some.1 hh₂
    refine ⟨g₁, g₂, hg₁, hg₂, fun v hv₁ hv₂ => ?_⟩
    have hmem : v ∈ p.1 ⊓ p.2 := ⟨hv₁, hv₂⟩
    have := hagr v hmem
    rwa [extendFun_apply g₁ ⟨v, hv₁⟩, extendFun_apply g₂ ⟨v, hv₂⟩] at this
  · rintro ⟨g₁, g₂, hg₁, hg₂, hagr⟩
    refine ⟨extendFun g₁, extendFun g₂, ambientize_eq_some.2 ⟨g₁, hg₁, rfl⟩,
      ambientize_eq_some.2 ⟨g₂, hg₂, rfl⟩, fun v hv => ?_⟩
    obtain ⟨hv₁, hv₂⟩ := hv
    rw [extendFun_apply g₁ ⟨v, hv₁⟩, extendFun_apply g₂ ⟨v, hv₂⟩]
    exact hagr v hv₁ hv₂

/-- The window probability of Definition 6.47, as Appendix D measures it. -/
theorem zoomProb_grAgrees_eq (ell : ℕ) (Q W : Submodule (ZMod 2) (F2Vec ι))
    (T : SubTable ι) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    zoomProb ell Q W (GrAgrees T f)
      = finsetProb (zoomAmbient ell Q W) (TableAgrees (ambientize T) f) := by
  have he : (GrAgrees T f : Gr (F2Vec ι) ell → Prop)
      = fun L : Gr (F2Vec ι) ell =>
          TableAgrees (ambientize T) f (L : Submodule (ZMod 2) (F2Vec ι)) := by
    funext L
    exact propext (grAgrees_iff T f L)
  rw [he]
  exact zoomProb_eq_finsetProb_zoomAmbient ell Q W (TableAgrees (ambientize T) f)

/-! ### Theorem 3.2 as Definition 6.47 asks for it -/

/-- **Definition 6.47 of TR26-179, `AnswerableAlice`**, in the ambient vocabulary of this file
and with the density threshold `η` left as a parameter (6.47 takes `η = exp(-q₀³)`).

Unfolded, this is exactly `Hardness.FourToOne.Inner.AnswerableAlice ell q F p Q` for
`V₀ = alicePacketSpace p`, `T = fun L => F (p.1, p.2, L)` and `η = Real.exp (-(q : ℝ)^3)`. -/
def AnswerableAt (ell q : ℕ) (η : ℝ) (V₀ : Submodule (ZMod 2) (F2Vec ι)) (T : SubTable ι)
    (Q : Submodule (ZMod 2) (F2Vec ι)) : Prop :=
  finrank (ZMod 2) Q = q ∧
    ∃ W : Submodule (ZMod 2) (F2Vec ι), W ≤ V₀ ∧ Q ≤ W ∧ relCodim V₀ W = q ∧
      ∃ f : F2Vec ι →ₗ[ZMod 2] ZMod 2, η ≤ zoomProb ell Q W (GrAgrees T f)

/-- **Theorem 3.2 of TR26-179, in the form Lemma 6.48 uses.**

A `2^{5-q}` fraction of Grassmann edges of `Gr(V₀, ℓ)` passing the restricted equality test on an
`L*`-valued table forces a `2^{-q-ℓ²}` fraction of the zoom-ins `Q ∈ Gr(V₀, q)` to be *answerable*
in the sense of Definition 6.47, at any threshold `η ≤ 2^{-513 q²}`.

The threshold is a parameter rather than `2^{-513 q²}` itself so that an application needing
`exp(-q³)` — Definition 6.47's — can discharge `hη` from its own parameter regime and apply this
directly. -/
theorem theorem_3_2_answerable_at.{u} :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q : ℕ) (η : ℝ) (T : SubTable ι),
      q + ell ≤ finrank (ZMod 2) V₀ → q + 1 ≤ ell →
      η ≤ (2 : ℝ) ^ (-513 * (q : ℝ) ^ 2) →
      (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ)) ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T) →
      (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
        ≤ finsetProb (grOf V₀ q) (AnswerableAt ell q η V₀ T) := by
  intro ι _ _ V₀ ell q η T hn hq hη hagr
  classical
  have hagr' : (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ))
      ≤ finsetProb (grEdgeOf V₀ ell) (EdgeAgrees (ambientize T)) := by
    refine le_trans hagr (le_of_eq ?_)
    exact finsetProb_congr _ _ _ (fun p _ => (edgeAgrees_ambientize_iff T p).symm)
  refine le_trans (theorem_3_2_sub_at.{u} V₀ ell q (ambientize T) hn hq hagr') ?_
  refine finsetProb_mono _ _ _ (fun Q hQ hden => ?_)
  obtain ⟨-, hQd⟩ := mem_grOf.1 hQ
  obtain ⟨f, W, hQW, hWV, hWd, hdense⟩ := hden
  refine ⟨hQd, W, hWV, hQW, relCodim_eq_of_finrank (by omega) hWd, f, ?_⟩
  rw [zoomProb_grAgrees_eq]
  exact le_trans hη hdense

/-- The existential form of `theorem_3_2_answerable_at`, derived from it. -/
theorem theorem_3_2_answerable.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell q : ℕ) (η : ℝ) (T : SubTable ι),
      q + ell ≤ finrank (ZMod 2) V₀ → q + 1 ≤ ell →
      η ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2) →
      (2 : ℝ) ^ ((5 : ℝ) - (q : ℝ)) ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T) →
      (2 : ℝ) ^ (-(q : ℝ) - (ell : ℝ) ^ 2)
        ≤ finsetProb (grOf V₀ q) (AnswerableAt ell q η V₀ T) :=
  ⟨513, by norm_num, theorem_3_2_answerable_at.{u}⟩

/-! ### Discharging Definition 6.47's threshold numerically

Definition 6.47 fixes the threshold at `exp(-q₀³)`, while Theorem 3.2 delivers `2^{-C q₀²}`.  The
two meet once `q₀ ≥ C·log 2`, which is a statement about a *number* — and so can only be written
down at all because `theorem_3_2_at` exposes `C = 513`. -/

/-- `exp(-q³) ≤ 2^{-C q²}` as soon as `q ≥ C·log 2`. -/
theorem exp_neg_cube_le_two_rpow (C : ℝ) {q : ℕ} (hq : C * Real.log 2 ≤ (q : ℝ)) :
    Real.exp (-((q : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-C * (q : ℝ) ^ 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.2 ?_
  nlinarith [sq_nonneg ((q : ℝ)), Nat.cast_nonneg (α := ℝ) q]

/-- **The Table 1 row Lemma 6.48 needs**, at `C = 513`: `q₀ ≥ 356` forces
`exp(-q₀³) ≤ 2^{-513 q₀²}`, since `513·log 2 < 355.59`. -/
theorem exp_neg_cube_le_two_rpow_513 {q : ℕ} (hq : 356 ≤ q) :
    Real.exp (-((q : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-513 * (q : ℝ) ^ 2) := by
  refine exp_neg_cube_le_two_rpow 513 ?_
  have hlog := Real.log_two_lt_d9
  have hqR : (356 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith

end Consumer

/-! ## Lemma 6.46 of TR26-179: the Cauchy–Schwarz edge bound

Lemma 6.46 says that an Alice-table whose entries are `2^{-…}`-often verified by a Bob-table
passes the *restricted equality test* on the Grassmann graph `𝒢(𝒱(ℰ), ℓ₁)` with probability at
least `Vrf² − 2^{-ℓ₁}`.  Its proof has two halves, and only one of them is about `D_in`:

* **Step 1 (Equations 6.12–6.13), purely Grassmann.**  Fix an `(ℓ+1)`-space `L'` and a functional
  `g` (in the paper, `G[ℰ',𝒰',L']`).  Two *independent* uniform `ℓ`-subspaces of `L'` that both
  agree with `g` in particular agree with each other on their intersection, so
  `(ℙ_{L ⊆ L'}[F[L] = g|_L])² ≤ ℙ_{L₁,L₂ ⊆ L'}[F[L₁]|_∩ = F[L₂]|_∩]`.
* **Step 2, partly Grassmann.**  Averaging over `L'` and passing from "independent pair inside a
  random `(ℓ+1)`-space" to the edge law `𝒢(V₀, ℓ)` costs `1/(2^{ℓ+1} − 1)`, because the two laws
  differ exactly on the diagonal `L₁ = L₂`.  The *other* cost in Step 2, the `t^{-1/4}` of
  Proposition 6.45, is a `D_in` fact and is proved in Section 6, not here.

Everything Grassmann is proved here, over an arbitrary `V₀ ≤ 𝔽₂^ι` and for an `L*`-valued table,
i.e. in exactly the vocabulary `AliceTable3` speaks.  `lemma646_core` is the combination; Lemma 6.48
supplies `Vrf² ≤ E_{L'}[α(L')²] + t^{-1/4}` (Proposition 6.45 plus Jensen) and
`t^{-1/4} + 1/(2^{ℓ+1}−1) ≤ 2^{-ℓ}` (Condition 3.9). -/

section CauchySchwarz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Counting `Gr(V₀, ℓ)` and the hyperplanes of an `(ℓ+1)`-space -/

theorem grOf_eq_sliceFinset (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    grOf V₀ ell = sliceFinset ⊥ V₀ ell := by
  ext U
  simp [grOf, mem_sliceFinset]

theorem card_grOf (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    (grOf V₀ ell).card = Grassmann.NonExpanding.gauss2 (finrank (ZMod 2) V₀) ell := by
  rw [grOf_eq_sliceFinset, card_sliceFinset_eq_gauss2 bot_le (by simp)]
  simp

/-- The `ℓ`-subspaces of an `(ℓ+1)`-space are its hyperplanes: there are `2^{ℓ+1} - 1` of them.
Stated subtraction-free. -/
theorem card_grOf_succ_add_one {L' : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (hL' : finrank (ZMod 2) L' = ell + 1) :
    (grOf L' ell).card + 1 = 2 ^ (ell + 1) := by
  rw [card_grOf, hL']
  exact Grassmann.NonExpanding.gauss2_pred ell

/-! ### The span of an edge -/

omit [DecidableEq ι] in
/-- An edge of `Gr(·, ℓ)` spans an `(ℓ+1)`-space. -/
theorem finrank_sup_of_edge {L₁ L₂ : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ} (hell : 1 ≤ ell)
    (h1 : finrank (ZMod 2) L₁ = ell) (h2 : finrank (ZMod 2) L₂ = ell)
    (hinf : finrank (ZMod 2) ↥(L₁ ⊓ L₂) = ell - 1) :
    finrank (ZMod 2) ↥(L₁ ⊔ L₂) = ell + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [h1, h2, hinf] at h
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- An edge is not a loop. -/
theorem ne_of_edge {L₁ L₂ : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ} (hell : 1 ≤ ell)
    (h1 : finrank (ZMod 2) L₁ = ell)
    (hinf : finrank (ZMod 2) ↥(L₁ ⊓ L₂) = ell - 1) :
    L₁ ≠ L₂ := by
  rintro rfl
  rw [inf_idem, h1] at hinf
  omega

omit [DecidableEq ι] in
/-- **The converse.**  Two *distinct* `ℓ`-subspaces of an `(ℓ+1)`-space span it and meet in
dimension `ℓ - 1`; so the `(ℓ+1)`-space is determined by the pair. -/
theorem sup_eq_and_finrank_inf {L' L₁ L₂ : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (hL' : finrank (ZMod 2) L' = ell + 1) (h1 : L₁ ≤ L') (h2 : L₂ ≤ L')
    (hd1 : finrank (ZMod 2) L₁ = ell) (hd2 : finrank (ZMod 2) L₂ = ell)
    (hne : L₁ ≠ L₂) :
    L₁ ⊔ L₂ = L' ∧ finrank (ZMod 2) ↥(L₁ ⊓ L₂) = ell - 1 := by
  have hsuple : L₁ ⊔ L₂ ≤ L' := sup_le h1 h2
  have hlt : L₁ < L₁ ⊔ L₂ := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro hEq
    have h21 : L₂ ≤ L₁ := by rw [hEq]; exact le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_eq h21 (by rw [hd2, hd1])).symm
  have hltr : finrank (ZMod 2) L₁ < finrank (ZMod 2) ↥(L₁ ⊔ L₂) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hler : finrank (ZMod 2) ↥(L₁ ⊔ L₂) ≤ finrank (ZMod 2) L' :=
    Submodule.finrank_mono hsuple
  have hsup : finrank (ZMod 2) ↥(L₁ ⊔ L₂) = ell + 1 := by
    rw [hd1] at hltr; omega
  refine ⟨Submodule.eq_of_le_of_finrank_eq hsuple (by rw [hsup, hL']), ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [hd1, hd2, hsup] at h
  omega

/-! ### The edge set fibred over the `(ℓ+1)`-spaces -/

/-- The ordered pairs of *distinct* `ℓ`-subspaces of `L'`.  Fibring `grEdgeOf V₀ ℓ` over
`L' = L₁ ⊔ L₂` partitions it into these. -/
def edgeFibre (L' : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)) :=
  (grOf L' ell ×ˢ grOf L' ell).filter fun p => p.1 ≠ p.2

theorem mem_edgeFibre {L' : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)} :
    p ∈ edgeFibre L' ell ↔ p.1 ∈ grOf L' ell ∧ p.2 ∈ grOf L' ell ∧ p.1 ≠ p.2 := by
  simp [edgeFibre, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem grEdgeOf_eq_biUnion (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) (hell : 1 ≤ ell) :
    grEdgeOf V₀ ell
      = (grOf V₀ (ell + 1)).biUnion fun L' => edgeFibre L' ell := by
  classical
  ext p
  simp only [Finset.mem_biUnion]
  constructor
  · intro hp
    obtain ⟨hp1, hp2, hinf⟩ := mem_grEdgeOf.1 hp
    obtain ⟨hle1, hd1⟩ := mem_grOf.1 hp1
    obtain ⟨hle2, hd2⟩ := mem_grOf.1 hp2
    refine ⟨p.1 ⊔ p.2, mem_grOf.2 ⟨sup_le hle1 hle2,
      finrank_sup_of_edge hell hd1 hd2 hinf⟩, ?_⟩
    exact mem_edgeFibre.2 ⟨mem_grOf.2 ⟨le_sup_left, hd1⟩, mem_grOf.2 ⟨le_sup_right, hd2⟩,
      ne_of_edge hell hd1 hinf⟩
  · rintro ⟨L', hL', hpf⟩
    obtain ⟨hLle, hLd⟩ := mem_grOf.1 hL'
    obtain ⟨hf1, hf2, hne⟩ := mem_edgeFibre.1 hpf
    obtain ⟨hle1, hd1⟩ := mem_grOf.1 hf1
    obtain ⟨hle2, hd2⟩ := mem_grOf.1 hf2
    obtain ⟨-, hinf⟩ := sup_eq_and_finrank_inf hLd hle1 hle2 hd1 hd2 hne
    exact mem_grEdgeOf.2 ⟨mem_grOf.2 ⟨hle1.trans hLle, hd1⟩,
      mem_grOf.2 ⟨hle2.trans hLle, hd2⟩, hinf⟩

theorem edgeFibre_pairwiseDisjoint (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) :
    ∀ L₁ ∈ grOf V₀ (ell + 1), ∀ L₂ ∈ grOf V₀ (ell + 1), L₁ ≠ L₂ →
      Disjoint (edgeFibre L₁ ell) (edgeFibre L₂ ell) := by
  classical
  intro A hA B hB hAB
  refine Finset.disjoint_left.2 fun p hpA hpB => ?_
  obtain ⟨hA1, hA2, hne⟩ := mem_edgeFibre.1 hpA
  obtain ⟨hB1, hB2, -⟩ := mem_edgeFibre.1 hpB
  obtain ⟨hAle1, hd1⟩ := mem_grOf.1 hA1
  obtain ⟨hAle2, hd2⟩ := mem_grOf.1 hA2
  obtain ⟨hBle1, -⟩ := mem_grOf.1 hB1
  obtain ⟨hBle2, -⟩ := mem_grOf.1 hB2
  obtain ⟨hsupA, -⟩ :=
    sup_eq_and_finrank_inf (mem_grOf.1 hA).2 hAle1 hAle2 hd1 hd2 hne
  obtain ⟨hsupB, -⟩ :=
    sup_eq_and_finrank_inf (mem_grOf.1 hB).2 hBle1 hBle2 hd1 hd2 hne
  exact hAB (hsupA.symm.trans hsupB)

/-! ### Step 1: Cauchy–Schwarz inside one `(ℓ+1)`-space -/

/-- Two entries that both agree with the *same* ambient functional agree with each other on the
intersection.  This is the inequality of Equation (6.13). -/
theorem subEdgeAgrees_of_tableAgrees (T : SubTable ι) (g : F2Vec ι →ₗ[ZMod 2] ZMod 2)
    {p : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι)}
    (h1 : TableAgrees (ambientize T) g p.1) (h2 : TableAgrees (ambientize T) g p.2) :
    SubEdgeAgrees T p := by
  obtain ⟨g₁, hg₁, ha₁⟩ := (tableAgrees_ambientize_iff T g p.1).1 h1
  obtain ⟨g₂, hg₂, ha₂⟩ := (tableAgrees_ambientize_iff T g p.2).1 h2
  refine ⟨g₁, g₂, hg₁, hg₂, fun v hv₁ hv₂ => ?_⟩
  rw [ha₁ ⟨v, hv₁⟩, ha₂ ⟨v, hv₂⟩]

/-- A square of counts: if every pair from `s.filter P` satisfies `E`, then `|s.filter P|²` is at
most the number of pairs from `s` satisfying `E`. -/
theorem sq_card_filter_le_card_filter_product {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) (E : α × α → Prop)
    (h : ∀ a ∈ s.filter P, ∀ b ∈ s.filter P, E (a, b)) :
    (s.filter P).card * (s.filter P).card ≤ ((s ×ˢ s).filter E).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_product] at hp
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨(Finset.mem_filter.1 hp.1).1, (Finset.mem_filter.1 hp.2).1⟩, ?_⟩
  simpa using h p.1 hp.1 p.2 hp.2

/-- **The diagonal correction.**  Pairs from `s` split into the off-diagonal ones — which are
`edgeFibre`'s pairs when `s = Gr(L', ℓ)` — and at most `|s|` diagonal ones. -/
theorem card_filter_product_le {α : Type*} [DecidableEq α] (s : Finset α) (E : α × α → Prop) :
    ((s ×ˢ s).filter E).card
      ≤ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).filter E).card + s.card := by
  classical
  have hsub : (s ×ˢ s).filter E
      ⊆ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).filter E) ∪ s.image (fun a => (a, a)) := by
    intro p hp
    obtain ⟨hmem, hE⟩ := Finset.mem_filter.1 hp
    by_cases hne : p.1 = p.2
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, ?_, ?_⟩)
      · exact (Finset.mem_product.1 hmem).1
      · exact Prod.ext rfl hne
    · exact Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hmem, hne⟩, hE⟩)
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  exact Nat.add_le_add_left (Finset.card_image_le) _

/-- **Step 1 of Lemma 6.46**, with the diagonal already paid for.  For a fixed `(ℓ+1)`-space `L'`
and a fixed ambient functional `g`, the squared agreement probability inside `L'` is at most the
off-diagonal restricted-equality count over `N²`, plus `1/N`, where `N = |Gr(L', ℓ)|`. -/
theorem sq_agreeProb_le {L' : Submodule (ZMod 2) (F2Vec ι)} {ell : ℕ}
    (T : SubTable ι) (g : F2Vec ι →ₗ[ZMod 2] ZMod 2) (hN : 0 < (grOf L' ell).card) :
    finsetProb (grOf L' ell) (TableAgrees (ambientize T) g) ^ 2
      ≤ (((edgeFibre L' ell).filter (SubEdgeAgrees T)).card : ℝ)
            / ((grOf L' ell).card * (grOf L' ell).card)
        + 1 / ((grOf L' ell).card : ℝ) := by
  classical
  set s := grOf L' ell with hs
  set A := (s.filter (TableAgrees (ambientize T) g)).card with hA
  set B := ((edgeFibre L' ell).filter (SubEdgeAgrees T)).card with hB
  have hcount : A * A ≤ B + s.card := by
    refine le_trans (sq_card_filter_le_card_filter_product s _ (SubEdgeAgrees T) ?_) ?_
    · intro a ha b hb
      exact subEdgeAgrees_of_tableAgrees T g (p := (a, b))
        (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    · exact card_filter_product_le s (SubEdgeAgrees T)
  have hNR : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hN
  have hcountR : (A : ℝ) * (A : ℝ) ≤ (B : ℝ) + (s.card : ℝ) := by exact_mod_cast hcount
  rw [finsetProb_eq_card_div, ← hA, sq, div_mul_div_comm]
  have hkey : (B : ℝ) / ((s.card : ℝ) * (s.card : ℝ)) + 1 / (s.card : ℝ)
      = ((B : ℝ) + (s.card : ℝ)) / ((s.card : ℝ) * (s.card : ℝ)) := by
    field_simp
  rw [hkey]
  exact div_le_div_of_nonneg_right hcountR (by positivity)

/-! ### Step 2: averaging over the `(ℓ+1)`-spaces -/

theorem sum_card_edgeFibre_filter (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) (hell : 1 ≤ ell)
    (E : Submodule (ZMod 2) (F2Vec ι) × Submodule (ZMod 2) (F2Vec ι) → Prop) :
    ∑ L' ∈ grOf V₀ (ell + 1), ((edgeFibre L' ell).filter E).card
      = ((grEdgeOf V₀ ell).filter E).card := by
  classical
  rw [grEdgeOf_eq_biUnion V₀ ell hell, Finset.filter_biUnion]
  refine (Finset.card_biUnion ?_).symm
  intro A hA B hB hAB
  exact Finset.disjoint_filter_filter (edgeFibre_pairwiseDisjoint V₀ ell A hA B hB hAB)

theorem card_grEdgeOf_le (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) (hell : 1 ≤ ell)
    {Nn : ℕ} (hNcard : ∀ L' ∈ grOf V₀ (ell + 1), (grOf L' ell).card = Nn) :
    (grEdgeOf V₀ ell).card ≤ (grOf V₀ (ell + 1)).card * (Nn * Nn) := by
  classical
  have hfib : ∀ L' ∈ grOf V₀ (ell + 1), (edgeFibre L' ell).card ≤ Nn * Nn := by
    intro L' hL'
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_product, hNcard L' hL']
  rw [grEdgeOf_eq_biUnion V₀ ell hell]
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ L' ∈ grOf V₀ (ell + 1), (edgeFibre L' ell).card
      ≤ ∑ _L' ∈ grOf V₀ (ell + 1), Nn * Nn := Finset.sum_le_sum hfib
    _ = (grOf V₀ (ell + 1)).card * (Nn * Nn) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Lemma 6.46 of TR26-179, its Grassmann content.**

For an `L*`-valued table `T` over `V₀` and any assignment `G` of an ambient functional to each
`(ℓ+1)`-space, the average over `L' ∈ Gr(V₀, ℓ+1)` of the *squared* agreement probability inside
`L'` is at most the restricted-equality probability on the Grassmann graph `𝒢(V₀, ℓ)`, plus
`1/(2^{ℓ+1} − 1)`.

Reading this against the paper: `G L'` is `G[ℰ', 𝒰', L']`, the left side is the right-hand side of
Equation (6.12) averaged over `L'`, and the `1/(2^{ℓ+1} − 1)` is the diagonal cost of replacing
"two independent hyperplanes of a random `(ℓ+1)`-space" by "a uniform edge".  What remains for
Lemma 6.46 is the `D_in` half of Step 2: `Vrf² ≤ 𝔼_{L'}[α(L')²] + t^{-1/4}` by Proposition 6.45
(`tvdWindow_top_le`) and Jensen, and `t^{-1/4} + 1/(2^{ℓ+1} − 1) ≤ 2^{-ℓ}` by Condition 3.9. -/
theorem lemma646_core (V₀ : Submodule (ZMod 2) (F2Vec ι)) (ell : ℕ) (hell : 1 ≤ ell)
    (T : SubTable ι) (G : Submodule (ZMod 2) (F2Vec ι) → (F2Vec ι →ₗ[ZMod 2] ZMod 2)) :
    (∑ L' ∈ grOf V₀ (ell + 1),
        finsetProb (grOf L' ell) (TableAgrees (ambientize T) (G L')) ^ 2)
          / ((grOf V₀ (ell + 1)).card : ℝ)
      ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T)
        + 1 / ((2 : ℝ) ^ (ell + 1) - 1) := by
  classical
  set Nn : ℕ := 2 ^ (ell + 1) - 1 with hNn
  have h2 : (2 : ℕ) ≤ 2 ^ (ell + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (ell + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNpos : 0 < Nn := by omega
  have hNcard : ∀ L' ∈ grOf V₀ (ell + 1), (grOf L' ell).card = Nn := by
    intro L' hL'
    have h := card_grOf_succ_add_one (mem_grOf.1 hL').2
    omega
  have hNR : ((Nn : ℕ) : ℝ) = 2 ^ (ell + 1) - 1 := by
    rw [hNn, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hNRpos : (0 : ℝ) < (Nn : ℝ) := by exact_mod_cast hNpos
  -- the per-`L'` bound of Step 1
  have hstep : ∀ L' ∈ grOf V₀ (ell + 1),
      finsetProb (grOf L' ell) (TableAgrees (ambientize T) (G L')) ^ 2
        ≤ (((edgeFibre L' ell).filter (SubEdgeAgrees T)).card : ℝ) / ((Nn : ℝ) * (Nn : ℝ))
          + 1 / (Nn : ℝ) := by
    intro L' hL'
    have h := sq_agreeProb_le (L' := L') (ell := ell) T (G L')
      (by rw [hNcard L' hL']; exact hNpos)
    rwa [hNcard L' hL'] at h
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
    ← Nat.cast_sum, sum_card_edgeFibre_filter V₀ ell hell] at hsum
  -- divide by `M`
  set M := (grOf V₀ (ell + 1)).card with hM
  set Bc := ((grEdgeOf V₀ ell).filter (SubEdgeAgrees T)).card with hBc
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · have hzero : (∑ L' ∈ grOf V₀ (ell + 1),
        finsetProb (grOf L' ell) (TableAgrees (ambientize T) (G L')) ^ 2) = 0 := by
      rw [Finset.card_eq_zero.1 hM0, Finset.sum_empty]
    rw [hzero, zero_div]
    have h1 : (0 : ℝ) ≤ finsetProb (grEdgeOf V₀ ell) (SubEdgeAgrees T) := finsetProb_nonneg _ _
    have h2 : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ (ell + 1) - 1) := by
      rw [← hNR]; positivity
    linarith
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hdiv : (∑ L' ∈ grOf V₀ (ell + 1),
        finsetProb (grOf L' ell) (TableAgrees (ambientize T) (G L')) ^ 2) / (M : ℝ)
      ≤ (Bc : ℝ) / ((M : ℝ) * ((Nn : ℝ) * (Nn : ℝ))) + 1 / (Nn : ℝ) := by
    rw [div_le_iff₀ hMR]
    refine le_trans hsum (le_of_eq ?_)
    field_simp
  refine le_trans hdiv ?_
  rw [← hNR]
  gcongr ?_ + _
  -- `|edges ∩ E| / (M·N²) ≤ |edges ∩ E| / |edges|`
  rcases Nat.eq_zero_or_pos (grEdgeOf V₀ ell).card with hE0 | hEpos
  · have hBc0 : Bc = 0 := by
      rw [hBc, Finset.card_eq_zero]
      exact Finset.filter_eq_empty_iff.2 fun p hp => absurd hp (by
        rw [Finset.card_eq_zero.1 hE0]; simp)
    rw [hBc0]
    simp [finsetProb_nonneg]
  · have hle : (grEdgeOf V₀ ell).card ≤ M * (Nn * Nn) := card_grEdgeOf_le V₀ ell hell hNcard
    have hleR : ((grEdgeOf V₀ ell).card : ℝ) ≤ (M : ℝ) * ((Nn : ℝ) * (Nn : ℝ)) := by
      exact_mod_cast hle
    have hEposR : (0 : ℝ) < ((grEdgeOf V₀ ell).card : ℝ) := by exact_mod_cast hEpos
    rw [finsetProb_eq_card_div, ← hBc]
    exact div_le_div_of_nonneg_left (by positivity) hEposR hleR

end CauchySchwarz

end Hardness.FourToOne

end
