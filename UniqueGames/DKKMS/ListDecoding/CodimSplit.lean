import UniqueGames.DKKMS.AgreementTest.Occurrence
import UniqueGames.DKKMS.ListDecoding.SunflowerDual
import UniqueGames.DKKMS.AgreementTest.WindowGrassmann
import UniqueGames.DKKMS.ListDecoding.AgreementList

/-!
# Splitting a list of pairs by codimension

Steps 1–3 of the proof of the list size bound for maximal pairs (`card_mList_le`) in
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*,
Section 3.4.  The bound for pairs of codimension at most `r` is `(r+1)·2^{8r²ℓ}/τ_r^{e r}`.  The
`r+1` is a pigeonhole: the list is cut into the `r+1` codimension classes, and the sunflower
argument is run on whichever class is largest.  Only there do all the subspaces have the *same*
codimension, which is what `sunflower_codim` requires.

This file proves the pigeonhole (`exists_codim_class_large`), identifies the pairs over one
subspace with an agreement list of the window table (`card_occurs_fibre_eq`), and assembles the
three steps into `exists_sunflower_of_large`: a large list of pairs contains a sunflower of
subspaces.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann



open scoped BigOperators
open Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

open Grassmann
open Classical in
/-- The codimension classes partition a family of pairs of codimension at most `r`. -/
theorem card_eq_sum_codim_classes (S : Finset (Pair V)) (r : ℕ)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r) :
    S.card = ∑ i ∈ Finset.range (r + 1),
      (S.filter fun p => submoduleCodim p.W = i).card := by
  classical
  refine Finset.card_eq_sum_card_fiberwise ?_
  intro p hp
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (hS p hp))

open Grassmann
open Classical in
/-- **The pigeonhole behind the `r+1`.**  Some codimension class carries at least a `1/(r+1)`
share of the family.

The bound is stated multiplicatively (`|S| ≤ (r+1)·|class|`) rather than as `|S|/(r+1) ≤ |class|`
so that it stays in `ℕ` and no division enters. -/
theorem exists_codim_class_large (S : Finset (Pair V)) (r : ℕ)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r) :
    ∃ i ≤ r, S.card ≤ (r + 1) * (S.filter fun p => submoduleCodim p.W = i).card := by
  classical
  have hpart := card_eq_sum_codim_classes S r hS
  have hsum : ∑ _i ∈ Finset.range (r + 1), S.card
      ≤ ∑ i ∈ Finset.range (r + 1),
          (r + 1) * (S.filter fun p => submoduleCodim p.W = i).card := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, ← hpart]
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 (Nat.succ_pos r)⟩ hsum
  exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), hle⟩

open Boolean Grassmann
open Classical in
/-- The largest class is nonempty as soon as the family is. -/
theorem codim_class_nonempty (S : Finset (Pair V)) (r i : ℕ) (hS : S.Nonempty)
    (hle : S.card ≤ (r + 1) * (S.filter fun p => submoduleCodim p.W = i).card) :
    (S.filter fun p => submoduleCodim p.W = i).Nonempty := by
  classical
  rw [← Finset.card_pos]
  by_contra hcon
  have hz : (S.filter fun p => submoduleCodim p.W = i).card = 0 := by omega
  rw [hz, Nat.mul_zero] at hle
  exact absurd (Finset.card_pos.2 hS) (by omega)

/-! ## The fibre over a subspace

The paper's second step: a subspace can carry several functions, since both `(g,W)` and `(g',W)`
may occur.  It cannot carry many, "due to" the list size bound for global agreement
(`agreementListCard_le`), because occurrence at `W` *is* global agreement for the window table.

`agrWith F ⊥ ⟨W, g⟩` averages `F`'s agreement with `g` over `Zoom[⊥, W]`, while
`globalAgreement (windowRestrict F W) g` averages it over `Gr(↥W, ℓ)`.  Those index the same
spaces (`windowGrEquivZoom`), and a "global linear function" for the window table is an element
of `LocalFun W`.  So the two agree, and the fibre is an agreement list.
-/

variable [Finite V] [Module.Finite F2 V] {ell : ℕ}

omit [Finite V] [Module.Finite F2 V] in
/-- Restricting a functional on `W` to a subspace of `↥W` is the same computation whether done
inside the window or after pushing forward. -/
theorem globalRes_eq_resLE_comp (W : Submodule F2 V) (K : Submodule F2 ↥W) (g : LocalFun W)
    (h : (K.map W.subtype) ≤ W) :
    globalRes g K = (resLE h g).comp (Submodule.equivSubtypeMap W K).toLinearMap := by
  ext x
  rfl

omit [Finite V] [Module.Finite F2 V] in
/-- **Matching the window table is matching the ambient one.**  Both sides say "read the label
at the underlying vector"; the transport is `Submodule.equivSubtypeMap`. -/
theorem windowRestrict_eq_globalRes_iff (F : Assignment ell V) (W : Submodule F2 V)
    (g : LocalFun W) (K : GrVertex ell ↥W) :
    windowRestrict F W K = globalRes g (K : Submodule F2 ↥W)
      ↔ F (windowPush W K).1 = resLE (windowPush W K).2.2 g := by
  rw [globalRes_eq_resLE_comp W (K : Submodule F2 ↥W) g (windowPush W K).2.2]
  constructor
  · intro heq
    have heq' : windowFunPull W K (F (windowPush W K).1)
        = (resLE (windowPush W K).2.2 g).comp
            (Submodule.equivSubtypeMap W (K : Submodule F2 ↥W)).toLinearMap := heq
    ext y
    obtain ⟨x, rfl⟩ := (Submodule.equivSubtypeMap W (K : Submodule F2 ↥W)).surjective y
    exact congrFun (congrArg DFunLike.coe heq') x
  · intro heq
    show windowFunPull W K (F (windowPush W K).1) = _
    rw [windowFunPull, heq]
    rfl

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **Occurrence at `W` is global agreement for the window table.** -/
theorem agrWith_bot_eq_globalAgreement (F : Assignment ell V) (W : Submodule F2 V)
    (g : LocalFun W) :
    agrWith F (⊥ : Submodule F2 V) ⟨W, g⟩ = globalAgreement (windowRestrict F W) g := by
  classical
  rw [agrWith, globalAgreement,
    ← avg_eq_avgOn_of_equiv (windowGrEquivZoom (ell := ell) W) (agreesWith F ⟨W, g⟩)]
  refine congrArg Probability.avg (funext fun K => ?_)
  have hcoe : ((windowGrEquivZoom (ell := ell) W K).1 : GrVertex ell V)
      = (windowPush W K).1 := rfl
  rw [hcoe, agreesWith, dite_eq_left (windowPush W K).2.2]
  have hkey := (windowRestrict_eq_globalRes_iff F W g K).symm
  by_cases h : F (windowPush W K).1 = resLE (windowPush W K).2.2 g
  · rw [ite_eq_left h, ite_eq_left (hkey.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun hc => h (hkey.2 hc)]

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- **The fibre over a subspace is an agreement list.**  The functions occurring at `W` are
exactly the ones agreeing with the window table at rate `τ (codim W)`, so the list-size bound
`agreementListCard_le` bounds how many there can be. -/
theorem card_occurs_fibre_eq (F : Assignment ell V) (τ : ℕ → ℝ) (W : Submodule F2 V) :
    Nat.card {g : LocalFun W // Occurs F τ ⟨W, g⟩}
      = agreementListCard (windowRestrict F W) (τ (submoduleCodim W)) := by
  classical
  rw [agreementListCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
  rw [Occurs, OccursQ, agrWith_bot_eq_globalAgreement]

/-! ## From pairs to distinct subspaces

The sunflower lemma takes a family of *subspaces*, while the list is a family of *pairs*.  Several
pairs may share a subspace, so passing between them costs the fibre bound, which the previous
section identifies as an agreement list.
-/

open Boolean
open Classical in
/-- **Fibre counting.**  If no subspace carries more than `b` pairs, the list is at most `b` times
the number of distinct subspaces in it. -/
theorem card_le_mul_card_image {γ δ : Type*} [DecidableEq δ] (S : Finset γ) (f : γ → δ) (b : ℕ)
    (hb : ∀ d, (S.filter fun p => f p = d).card ≤ b) :
    S.card ≤ b * (S.image f).card := by
  classical
  have hpart : S.card = ∑ d ∈ S.image f, (S.filter fun p => f p = d).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_image_of_mem f hp
  calc S.card = ∑ d ∈ S.image f, (S.filter fun p => f p = d).card := hpart
    _ ≤ ∑ _d ∈ S.image f, b := Finset.sum_le_sum fun d _ => hb d
    _ = (S.image f).card * b := by rw [Finset.sum_const, smul_eq_mul]
    _ = b * (S.image f).card := by rw [mul_comm]

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- Every subspace in the image of a constant-codimension class has that codimension — the
hypothesis `sunflower_codim` needs. -/
theorem codim_of_mem_image {S : Finset (Pair V)} {i : ℕ}
    (hS : ∀ p ∈ S, submoduleCodim p.W = i) {W : Submodule F2 V}
    (hW : W ∈ S.image Pair.W) : submoduleCodim W = i := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hW
  exact hS p hp

/-! ## Steps 1-3 assembled: a large list yields a sunflower -/

omit [Finite V] in
/-- `submoduleCodim` is truncated subtraction; this is the additive form `sunflower_codim` wants. -/
theorem finrank_eq_of_submoduleCodim {W : Submodule F2 V} {i : ℕ}
    (h : submoduleCodim W = i) : Module.finrank F2 V = Module.finrank F2 W + i := by
  have hle : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
  rw [submoduleCodim] at h
  omega

open Grassmann Boolean
open Classical in
/-- **A large list of pairs contains a sunflower of subspaces.**  Steps 1–3 of the proof of
`card_mList_le`: pigeonhole on codimension, pass to distinct subspaces at the cost of the fibre
bound, then `sunflower_codim`.  If every pair of `S` has codimension at most `r`, every
subspace carries at most `b` pairs, `2 ≤ m` and `(r+1) · b · (m·2^r)^r < |S|`, there are a
codimension `1 ≤ i ≤ r` and `m` distinct subspaces of codimension `i` from `S` forming a sunflower:
all lie in a common `W` of codimension `i - s` (`0 < s ≤ i`), and
any two meet in codimension `2s` inside `W`.

The codimension `i` is positive, which the paper asserts (`0 < r' ≤ r`) without argument: a
codimension-zero subspace is `⊤`, so that class contains at most `b` pairs and cannot be the large
one. -/
theorem exists_sunflower_of_large (S : Finset (Pair V)) (r b m : ℕ)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r)
    (hb : ∀ W : Submodule F2 V, (S.filter fun p => p.W = W).card ≤ b)
    (hm : 2 ≤ m) (hbig : (r + 1) * (b * (m * 2 ^ r) ^ r) < S.card) :
    ∃ i, 1 ≤ i ∧ i ≤ r ∧
      ∃ T ⊆ (S.filter fun p => submoduleCodim p.W = i).image Pair.W, T.card = m ∧
        ∃ (W : Submodule F2 V) (s : ℕ), s ≤ i ∧ 0 < s ∧
          Module.finrank F2 V = Module.finrank F2 W + (i - s) ∧
          (∀ Wi ∈ T, Wi ≤ W) ∧
          (∀ Wi ∈ T, ∀ Wj ∈ T, Wi ≠ Wj →
            Module.finrank F2 W = Module.finrank F2 ((Wi ⊓ Wj : Submodule F2 V)) + 2 * s) := by
  classical
  obtain ⟨i, hir, hclass⟩ := exists_codim_class_large S r hS
  set C := S.filter fun p => submoduleCodim p.W = i with hC
  have hCcodim : ∀ p ∈ C, submoduleCodim p.W = i := fun p hp => (Finset.mem_filter.1 hp).2
  have hfib : C.card ≤ b * (C.image Pair.W).card := by
    refine card_le_mul_card_image C Pair.W b fun W => ?_
    refine le_trans (Finset.card_le_card ?_) (hb W)
    intro p hp
    obtain ⟨hpC, hpW⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hpC).1, hpW⟩
  -- the codimension is positive
  have hipos : 1 ≤ i := by
    by_contra hcon
    have hi0 : i = 0 := by omega
    have himg : (C.image Pair.W).card ≤ 1 := by
      refine Finset.card_le_one.2 fun W hW W' hW' => ?_
      have h1 : submoduleCodim W = i := codim_of_mem_image hCcodim hW
      have h2 : submoduleCodim W' = i := codim_of_mem_image hCcodim hW'
      rw [hi0] at h1 h2
      have e1 : W = ⊤ := Submodule.eq_top_of_finrank_eq
        (by have := finrank_eq_of_submoduleCodim h1; omega)
      have e2 : W' = ⊤ := Submodule.eq_top_of_finrank_eq
        (by have := finrank_eq_of_submoduleCodim h2; omega)
      rw [e1, e2]
    have h1 : C.card ≤ b := by
      refine le_trans hfib ?_
      calc b * (C.image Pair.W).card ≤ b * 1 := Nat.mul_le_mul_left _ himg
        _ = b := by omega
    have h2 : S.card ≤ (r + 1) * b := le_trans hclass (Nat.mul_le_mul_left _ h1)
    have h3 : (r + 1) * b ≤ (r + 1) * (b * (m * 2 ^ r) ^ r) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by positivity)))
    omega
  refine ⟨i, hipos, hir, ?_⟩
  have : Fintype V := Fintype.ofFinite V
  refine sunflower_codim hipos hm (C.image Pair.W) ?_ ?_
  · intro W hW
    exact finrank_eq_of_submoduleCodim (codim_of_mem_image hCcodim hW)
  · -- the class is big enough, and `(m·2^i)^i ≤ (m·2^r)^r` since `i ≤ r`
    have hmono : (m * 2 ^ i) ^ i ≤ (m * 2 ^ r) ^ r := by
      calc (m * 2 ^ i) ^ i
          ≤ (m * 2 ^ r) ^ i :=
            Nat.pow_le_pow_left
              (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) hir)) i
        _ ≤ (m * 2 ^ r) ^ r :=
            Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hir
    have hchain : (r + 1) * (b * (m * 2 ^ r) ^ r)
        < (r + 1) * (b * (C.image Pair.W).card) :=
      lt_of_lt_of_le hbig (le_trans hclass (Nat.mul_le_mul_left _ hfib))
    have hbP : b * (m * 2 ^ r) ^ r < b * (C.image Pair.W).card :=
      Nat.lt_of_mul_lt_mul_left hchain
    have hP : (m * 2 ^ r) ^ r < (C.image Pair.W).card := by
      rcases Nat.eq_zero_or_pos b with hb0 | hbpos
      · rw [hb0] at hbP; omega
      · exact Nat.lt_of_mul_lt_mul_left hbP
    exact le_trans hmono (le_of_lt hP)

end UniqueGames.DKKMS
