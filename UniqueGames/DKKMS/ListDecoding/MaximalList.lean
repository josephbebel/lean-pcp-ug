import UniqueGames.DKKMS.ListDecoding.PositiveCodim
import UniqueGames.DKKMS.ListDecoding.MaximalListFinset

/-!
# The DKKMS list size bound for maximal pairs

This file proves the list-decoding lemma (Lemma "List size bound", the main lemma of §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*, as
`card_mList_le`.  The two cases, `card_mList_le_zero` at `r = 0` and `false_of_large_list_sharp`
at `r ≥ 1`, are combined here into the paper's statement.

## The added hypothesis `τ_r ≤ 1`

The proof needs it, and `0 < τ_r` does not imply it: at `τ_r = 10` the recursion gives
`τ_{r-1} = 1000`, the thresholds then exceed every achievable agreement rate, and the `≤ 1`
clause of `tau_le_one_of_le`, used by `tau_decay` and hence by every occurrence step, fails.  In
the paper's encapsulation lemma (the first lemma of §3.5) `τ_r = C` for a constant `C > 0`; the
formal version of that lemma (`UniqueGames.DKKMS.TestSide.Assembly`) assumes `τ_r ≤ 1` as well.

## Where `ℓ₀` comes from

`τ` is quantified after `ℓ₀`, but the recursion determines `τ_0, …, τ_r` from `r` and `τ_r`
(`tau_eq_tauSeq`), so every threshold `ℓ₀` must clear is already a function of `r` and `τ_r`.
The six contributions are the largeness conditions of `UniqueGames.DKKMS.ListDecoding.SizeArith`
(`exists_ell0_largeness`), the threshold of `exists_uniform_ell0_moreover_vec` for the claim
`∃ i, f|_{W_i} = g_i`, the integrality gap at `r = 0` (`exists_ell0_zero_case`), the condition
`2r·2^r ≤ 2^ℓ` for the sharp containment transfer, the condition `2^{-ℓ} < τ_0²/2` of the fibre
bound `fibre_le_of_tau_ge`, and the size comparison's `1 + r² + 2r + 30·12^r`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Boolean

universe u

/-! ## The fibre bound as a natural number

`false_of_large_list_sharp` takes the fibre bound as a `ℕ`, while `fibre_le_of_tau_ge` produces
a real bound.  Taking the largest fibre rather than a ceiling keeps both directions available:
it bounds every fibre, and it is itself bounded by `2/τ_0`.
-/

section Fibre

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

open Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- The largest fibre of a finset of pairs over the subspaces: the maximum, over the subspaces
`U` occurring in `S`, of the number of pairs of `S` with subspace `U`. -/
def fibreBound (S : Finset (Pair V)) : ℕ :=
  (S.image fun p => p.W).sup fun U => (S.filter fun p => p.W = U).card

open Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
theorem le_fibreBound (S : Finset (Pair V)) (U : Submodule F2 V) :
    (S.filter fun p => p.W = U).card ≤ fibreBound S := by
  classical
  rcases Finset.eq_empty_or_nonempty (S.filter fun p => p.W = U) with he | ⟨p, hp⟩
  · rw [he]; simp
  · obtain ⟨hpS, hpW⟩ := Finset.mem_filter.1 hp
    exact Finset.le_sup (f := fun U => (S.filter fun p => p.W = U).card)
      (Finset.mem_image.2 ⟨p, hpS, hpW⟩)

omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- Any uniform bound on the fibres bounds the largest one. -/
theorem fibreBound_le {S : Finset (Pair V)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ U, ((S.filter fun p => p.W = U).card : ℝ) ≤ c) : (fibreBound S : ℝ) ≤ c := by
  classical
  rcases Finset.eq_empty_or_nonempty (S.image fun p => p.W) with he | hne
  · rw [fibreBound, he]; simpa using hc
  · obtain ⟨U, -, hU⟩ := Finset.exists_mem_eq_sup _ hne
      (fun U => (S.filter fun p => p.W = U).card)
    rw [fibreBound, hU]
    exact h U

end Fibre

/-! ## The list size bound -/

open Boolean Grassmann
open Classical in
/-- **Lemma "List size bound" (DKKMS §3.4).**  For every `r` and every `τ_r ∈ (0, 1]` there are
an exponent function `e` (the proof takes `e r = 12^r`) and a threshold `ℓ₀` such that for all
`ℓ ≥ ℓ₀` and all sufficiently large `n`: if the thresholds satisfy `τ_i = 10⁻⁹ τ_{i+1}¹²` for
`i < r`, then for every assignment `F` on `Gr(V,ℓ)` with `dim V = n`, the maximal pairs of
codimension at most `r` number at most `(r+1) 2^{8r²ℓ} / τ_r^{e r}`.

The codimension bound is part of the statement: `τ` is unconstrained above index `r`, so without
it the bound is false (take `τ i < 0` for `i > r`). -/
theorem card_mList_le :
    ∀ r : ℕ, ∀ τr : ℝ, 0 < τr → τr ≤ 1 →
      ∃ e : ℕ → ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
          Module.finrank F2 V = n →
          ∀ τ : ℕ → ℝ, τ r = τr → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
            ∀ F : Assignment ell V,
              (Nat.card {p ∈ MList F τ | submoduleCodim p.W ≤ r} : ℝ)
                ≤ (r + 1) * 2 ^ (8 * r ^ 2 * ell) / τr ^ e r := by
  classical
  intro r τr hτr hτr1
  refine ⟨fun r => 12 ^ r, ?_⟩
  -- the lower bound on the thresholds determined by the recursion, and the `β` it induces
  have hτ0lbpos : (0 : ℝ) < (1 / 10 ^ 9 * τr) ^ (12 ^ r) := by positivity
  have hβ0pos : 0 < betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) := betaVal_pos hτ0lbpos
  obtain ⟨N₁, hN₁⟩ := exists_ell0_largeness hτ0lbpos hβ0pos
  obtain ⟨N₂, hN₂⟩ := exists_uniform_ell0_moreover_vec r (fun i => betaVal (tauSeq τr (r - i)))
    (fun i _ _ => betaVal_pos (tauSeq_pos hτr _))
  obtain ⟨N₃, hN₃⟩ := exists_ell0_zero_case hτr
  obtain ⟨N₄, hN₄⟩ := exists_pow_ge (2 * (r : ℝ) * 2 ^ r)
  obtain ⟨N₅, hN₅⟩ := exists_pow_neg_lt (ε := ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 / 2) (by positivity)
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) (max N₅ (1 + r ^ 2 + 2 * r + 30 * 12 ^ r))), ?_⟩
  intro ell hell
  refine ⟨2 * ell + r, ?_⟩
  intro n hn V _ _ _ hV τ hτrv hrec F
  have : Module.Finite F2 V := Module.Finite.of_finite
  -- positivity, `τ_j ≤ 1`, and the lower bound on `τ_0` for the threshold vector
  have hpos : ∀ j, j ≤ r → 0 < τ j := fun j hj => tau_pos hτr hτrv hrec hj
  have hle1 : ∀ j, j ≤ r → τ j ≤ 1 := fun j hj => tau_le_one_of_le hτr hτr1 hτrv hrec hj
  have hτ0ge : (1 / 10 ^ 9 * τr) ^ (12 ^ r) ≤ τ 0 := by
    have := tau_zero_ge hrec hpos
    rwa [hτrv] at this
  have hτ0mono : ∀ j, j ≤ r → (1 / 10 ^ 9 * τr) ^ (12 ^ r) ≤ τ j := fun j hj =>
    le_trans hτ0ge (tau_le_tau hτr hτr1 hτrv hrec (Nat.zero_le j) hj)
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · -- `r = 0`: the list is the agreement list of `F`, and the bound is `1/τ_0` by integrality
    subst hr0
    have hτ00 : τ 0 = τr := hτrv
    obtain ⟨h1, h2⟩ := hN₃ ell (by omega)
    have hmain := card_mList_le_zero F τ (by rw [hτ00]; exact hτr)
      (by rw [hτ00]; exact h1) (by rw [hτ00]; exact h2)
    rw [hτ00] at hmain
    simpa using hmain
  · -- `r ≥ 1`: the sunflower argument
    set S := mListFinset F τ r with hS
    have hSmem : ∀ p ∈ S, p ∈ MList F τ := fun p hp => (mem_mListFinset.1 hp).1
    have hSocc : ∀ p ∈ S, Occurs F τ p := fun p hp => (hSmem p hp).1
    have hSmax : ∀ p ∈ S, ∀ p', StrictlyExtends p p' → ¬ Occurs F τ p' :=
      fun p hp => (hSmem p hp).2
    have hScod : ∀ p ∈ S, submoduleCodim p.W ≤ r := fun p hp => (mem_mListFinset.1 hp).2
    have hdimV : 2 * ell + r ≤ Module.finrank F2 V := by rw [hV]; omega
    have hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W := by
      intro p hp
      have hcod := hScod p hp
      have hle : Module.finrank F2 p.W ≤ Module.finrank F2 V := Submodule.finrank_le p.W
      rw [submoduleCodim] at hcod
      omega
    -- the fibre bound
    have hsmall0 : (2 : ℝ) ^ (-(ell : ℤ)) < τ 0 ^ 2 / 2 := by
      have h := hN₅ ell (by omega)
      have hmono : ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 ≤ τ 0 ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hτ0lbpos) hτ0ge 2
      linarith
    have hfibR : ((fibreBound S : ℕ) : ℝ) ≤ 2 / τ 0 :=
      fibreBound_le (by have := hpos 0 (Nat.zero_le r); positivity) fun U =>
        fibre_le_of_tau_ge (hpos 0 (Nat.zero_le r))
          (fun j hj => tau_le_tau hτr hτr1 hτrv hrec (Nat.zero_le j) hj) hsmall0 U
    have hfib : ∀ U : Submodule F2 V, (S.filter fun p => p.W = U).card ≤ fibreBound S :=
      le_fibreBound S
    -- the `β` vector
    have hβeq : ∀ i, i ≤ r → betaVal (tauSeq τr (r - i)) = betaOf τ i := by
      intro i hi
      rw [betaOf_eq, tau_eq_tauSeq' hτrv hrec hi]
    have hβge : ∀ i, i ≤ r →
        betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ≤ betaVal (tauSeq τr (r - i)) := by
      intro i hi
      rw [hβeq i hi, betaOf_eq]
      exact betaVal_mono (le_of_lt hτ0lbpos) (hτ0mono i hi)
    have hβpos : ∀ i, 1 ≤ i → i ≤ r → 0 < betaVal (tauSeq τr (r - i)) :=
      fun i _ _ => betaVal_pos (tauSeq_pos hτr _)
    obtain ⟨hb800, hbβ, hblist⟩ := hN₁ ell (by omega)
    -- the four largeness conditions
    have hbig800 : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
        800 ≤ τ i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) := by
      intro i _ hir s hs _
      have hmono : ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 ≤ τ i ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hτ0lbpos) (hτ0mono i hir) 2
      have hpow : (2 : ℝ) ^ (2 * ell - ell / 10) ≤ 2 ^ (s * (2 * ell - ell / 10)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hs)
      calc (800 : ℝ) ≤ ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 * 2 ^ (2 * ell - ell / 10) := hb800
        _ ≤ τ i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) := by
            refine mul_le_mul hmono hpow (by positivity) (by positivity)
    have hbigW : 2 * (r : ℝ) * 2 ^ r ≤ 2 ^ ell :=
      hN₄ ell (by omega)
    have hrell : r ≤ 2 * ell := by
      have : 1 + r ^ 2 + 2 * r + 30 * 12 ^ r ≤ ell := by omega
      omega
    have hsmallW : ∀ (W : Submodule F2 V) (s : ℕ), s ≤ r → 2 * ell ≤ Module.finrank F2 W →
        2 * (s : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - s + 1)) ≤ 1 :=
      fun W s hs hW => smallW_of_large hs hW hrell hbigW
    have hβsmall : ∀ i, 1 ≤ i → i ≤ r →
        (2 : ℝ) ^ (-(ell : ℤ)) < betaVal (tauSeq τr (r - i)) ^ 2 / 2 := by
      intro i hi1 hir
      have hmono : betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2
          ≤ betaVal (tauSeq τr (r - i)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hβ0pos) (hβge i hir) 2
      linarith
    have hlistsmall : ∀ i, 1 ≤ i → i ≤ r →
        2 / betaVal (tauSeq τr (r - i)) / 2 ^ ell < 2 * τ i ^ 2 / 325 := by
      intro i hi1 hir
      have hβi := hβpos i hi1 hir
      have h1 : 2 / betaVal (tauSeq τr (r - i)) ≤ 2 / betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) :=
        div_le_div_of_nonneg_left (by norm_num) hβ0pos (hβge i hir)
      have h2 : ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 ≤ τ i ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hτ0lbpos) (hτ0mono i hir) 2
      have hpow : (0 : ℝ) < 2 ^ ell := by positivity
      calc 2 / betaVal (tauSeq τr (r - i)) / 2 ^ ell
          ≤ 2 / betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) / 2 ^ ell :=
            by gcongr
        _ < 2 * ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 / 325 := hblist
        _ ≤ 2 * τ i ^ 2 / 325 := by linarith
    -- the claim `∃ i, f|_{W_i} = g_i`
    have hmore := fun i (hi1 : 1 ≤ i) (hir : i ≤ r) =>
      hN₂ i hi1 hir ell (by omega)
    -- the contradiction
    obtain ⟨M, hM0, hMle, hcontra⟩ := false_of_large_list_sharp (τocc := τ) (τmax := τ)
      (βf := fun i => betaVal (tauSeq τr (r - i))) hpos hle1 hβpos
      (fun i hi1 hir => by rw [hβeq i hir]; exact betaOf_eta i (le_of_lt (hpos i hir)))
      (fun i hi1 hir s hs hsi => by
        rw [hβeq i hir]; exact tau_le_betaOf hrec hpos hle1 hir hs hsi)
      hbig800 hsmallW hβsmall hlistsmall F S hdimV hScod hSocc hSmax hfib hSdim
      (fun i hi1 hir hb2 W hW I Wi g s δ =>
        hmore i hi1 hir hb2 V W hW F I Wi g s δ)
    have hcard : S.card ≤ (r + 1) * (fibreBound S * (M * 2 ^ r) ^ r) :=
      not_lt.1 fun h => hcontra h
    -- the size comparison
    have hcardR : (S.card : ℝ)
        ≤ ((r : ℝ) + 1) * ((fibreBound S : ℝ) * (((M : ℝ) * 2 ^ r) ^ r)) := by
      have := (Nat.cast_le (α := ℝ)).2 hcard
      push_cast at this
      linarith
    have hell' : 1 + r ^ 2 + 2 * r + 30 * 12 ^ r ≤ ell := by omega
    have hfinal := size_threshold_le (b := fibreBound S) (M := M) hr1 hτr (hpos 0 (Nat.zero_le r))
      hτ0ge hfibR hMle hell'
    rw [card_mListFinset, ← hS]
    exact le_trans hcardR hfinal

end UniqueGames.DKKMS
