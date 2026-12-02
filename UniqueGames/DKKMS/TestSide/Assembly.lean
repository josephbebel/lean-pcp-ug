import UniqueGames.DKKMS.TestSide.TrivialMeet
import UniqueGames.DKKMS.TestSide.Shear
import UniqueGames.DKKMS.TestSide.Modularity
import UniqueGames.DKKMS.ListDecoding.Thresholds
import UniqueGames.DKKMS.TestSide.HalfOne
import UniqueGames.DKKMS.TestSide.HalfTwo

/-!
# The test-side lemma of DKKMS, assembled

`maximal_respects_sideCondition` proves the test-side lemma of Section 3.5 of DKKMS: if the
assignment is `(H,h)`-invariant, a member of the `Q`-list respects the side condition.  The proof
combines the counting results of `UniqueGames.DKKMS.TestSide.TrivialMeet` (step (a)),
`UniqueGames.DKKMS.TestSide.Shear` (step (b)) and `UniqueGames.DKKMS.TestSide.Modularity`
(step (c)).

## The shape of the argument

The proof first establishes agreement on the intersection, then uses it to glue the functions:

1. **`g` agrees with `h` on `W ⊓ H`** — `exists_ell0_agree_on_inf`.  If it did not, then on each
   class the agreement would be at most `2^{q-ℓ}` (step (b)), the classes meeting `H`
   non-trivially would be negligible (step (a)), and the total would fall below `τ_i`,
   contradicting occurrence.
2. **The glued pair occurs on `W ⊔ H`** — `exists_ell0_occursQ_sup`.  This *needs* the agreement
   of 1, not as a convenience but to construct `g̃` at all: `extend` requires `W ⊓ H = ⊥`, and
   `exists_glue` takes exactly the agreement of 1 as its hypothesis.

Given both, the lemma is a two-case split.  If `H ≤ W` the conclusion *is* 1.  Otherwise
`W < W ⊔ H` (`lt_sup_of_not_le`) and the glued pair strictly extends `p` while occurring —
which is what maximality forbids.

## The added hypothesis `τ_r ≤ 1`

The threshold comparison of half 2 — the paper's `τ_i/2 > τ_{i-1}` — is `tau_le_tau`, whose
`≤ 1` clause is not implied by `0 < τ_r`; `card_mList_le` carries the same hypothesis.  In the
paper's encapsulation lemma (Section 3.5) `τ_r = C`, and `C` can be taken below `1`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Grassmann Boolean Grassmann

/-! ## The two analytic halves

Both are stated pointwise rather than as an equality of restrictions: `resLE hle g = h` forces a
cast whenever `W ⊓ H` has to be identified with `H`, and the pointwise form is used in both halves
without one.
-/

/-- **Half 1: a `Q`-occurring pair agrees with the side condition on `W ⊓ H`.** -/
theorem exists_ell0_agree_on_inf (q r : ℕ) (τr : ℝ) (hτr : 0 < τr) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ τ : ℕ → ℝ, τ r = τr → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
          ∀ (F : Assignment ell V) (sc : SideCondition V), IsInvariant F sc →
            Module.finrank F2 sc.H + 2 * ell ≤ n →
            ∀ Q : Submodule F2 V, Module.finrank F2 Q = q → Q ⊓ sc.H = ⊥ →
              ∀ p : Pair V, OccursQ F τ Q p → submoduleCodim p.W ≤ r →
                ∀ (x : V) (hxW : x ∈ p.W) (hxH : x ∈ sc.H),
                  p.g ⟨x, hxW⟩ = sc.h ⟨x, hxH⟩ := by
  classical
  -- a uniform positive lower bound on the pinned thresholds, from `r` and `τ_r` alone
  have hne : (Finset.range (r + 1)).Nonempty := ⟨r, Finset.self_mem_range_succ r⟩
  set m : ℝ := (Finset.range (r + 1)).inf' hne (tauSeq τr) with hm
  have hmpos : 0 < m := by
    rw [hm, Finset.lt_inf'_iff]
    intro k _
    exact tauSeq_pos hτr k
  obtain ⟨N, hNq, hN⟩ := exists_ell0_agreement_small q r hmpos
  refine ⟨N, fun ell hell => ⟨2 * ell + r, ?_⟩⟩
  intro n hn V _ _ _ _ hV τ hτrv hrec F sc hinv hdim Q hQ hQH p hocc hcod x hxW hxH
  have : Fintype V := Fintype.ofFinite V
  -- the recursion pins `τ`, so `m` bounds it below
  have hmle : ∀ j, j ≤ r → m ≤ τ j := by
    intro j hj
    rw [tau_eq_tauSeq' hτrv hrec hj, hm]
    exact Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  have hmτ : m ≤ τ (submoduleCodim p.W) := hmle _ hcod
  -- the window is large and sits inside `p.W`
  have hfr : Module.finrank F2 p.W ≤ Module.finrank F2 V := Submodule.finrank_le p.W
  have hcodeq : submoduleCodim p.W = Module.finrank F2 V - Module.finrank F2 p.W := rfl
  have hwell : ell ≤ Module.finrank F2 p.W := by
    rw [hcodeq] at hcod; omega
  have hq : q < ell := by omega
  by_contra hdis
  -- if `Q ⊄ p.W` the window is empty and the pair cannot occur at all
  have hQW : Q ≤ p.W := by
    by_contra hQW
    have hempty : zoom ell Q p.W = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun L hL => ?_
      exact hQW (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
    have h0 : agrWith F Q p = 0 := by
      rw [agrWith, hempty, Probability.avgOn, dite_eq_left (by simp)]
    rw [OccursQ, h0] at hocc
    linarith
  -- the agreement bound, and the two shares
  have hbound := avgOn_agreesWith_le (F := F) (sc := sc) hinv p.g hQ hQW hq hwell hQH hxW hxH hdis
  have hshare : (2 : ℝ) ^ (Module.finrank F2 sc.H + ell + 1) / 2 ^ Module.finrank F2 p.W
      ≤ 2 ^ (r + 1) / 2 ^ ell := by
    refine pow_div_le_of_dim (n := n) hdim ?_
    rw [hcodeq] at hcod
    omega
  have hsmall := hN ell hell
  have hagr : agrWith F Q p ≤ 1 / (2 : ℝ) ^ (ell - q) + 2 ^ (r + 1) / 2 ^ ell := by
    refine le_trans (le_of_eq ?_) (le_trans hbound (by linarith))
    rfl
  rw [OccursQ] at hocc
  linarith

/-- **Half 2: the glued pair occurs on the zoom-out.**

The hypothesis `hagree` is what makes `g'` exist at all — see `exists_glue`.  `hres` and `hresH`
say `g'` is that glued function. -/
theorem exists_ell0_occursQ_sup (q r : ℕ) (τr : ℝ) (hτr : 0 < τr) (hτr1 : τr ≤ 1) :
    ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ τ : ℕ → ℝ, τ r = τr → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
          ∀ (F : Assignment ell V) (sc : SideCondition V), IsInvariant F sc →
            Module.finrank F2 sc.H + 2 * ell ≤ n →
            ∀ Q : Submodule F2 V, Module.finrank F2 Q = q → Q ⊓ sc.H = ⊥ →
              ∀ p : Pair V, OccursQ F τ Q p → submoduleCodim p.W ≤ r → ¬ sc.H ≤ p.W →
                (∀ (x : V) (hxW : x ∈ p.W) (hxH : x ∈ sc.H),
                  p.g ⟨x, hxW⟩ = sc.h ⟨x, hxH⟩) →
                ∀ g' : LocalFun (p.W ⊔ sc.H),
                  resLE (le_sup_left : p.W ≤ p.W ⊔ sc.H) g' = p.g →
                  resLE (le_sup_right : sc.H ≤ p.W ⊔ sc.H) g' = sc.h →
                  OccursQ F τ Q ⟨p.W ⊔ sc.H, g'⟩ := by
  classical
  -- the same uniform lower bound on the pinned thresholds as half 1
  have hne : (Finset.range (r + 1)).Nonempty := ⟨r, Finset.self_mem_range_succ r⟩
  set m : ℝ := (Finset.range (r + 1)).inf' hne (tauSeq τr) with hm
  have hmpos : 0 < m := by
    rw [hm, Finset.lt_inf'_iff]
    intro k _
    exact tauSeq_pos hτr k
  obtain ⟨N, hNq, hN⟩ := exists_ell0_agreement_small q r (by positivity : (0:ℝ) < m / 2)
  refine ⟨N, fun ell hell => ⟨2 * ell + r, ?_⟩⟩
  intro n hn V _ _ _ _ hV τ hτrv hrec F sc hinv hdim Q hQ hQH p hocc hcod hnle hagree g' hg'W hg'H
  have : Fintype V := Fintype.ofFinite V
  have hmle : ∀ j, j ≤ r → m ≤ τ j := by
    intro j hj
    rw [tau_eq_tauSeq' hτrv hrec hj, hm]
    exact Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  -- dimensions
  have hfr : Module.finrank F2 p.W ≤ Module.finrank F2 V := Submodule.finrank_le p.W
  have hfrt : Module.finrank F2 (p.W ⊔ sc.H : Submodule F2 V) ≤ Module.finrank F2 V :=
    Submodule.finrank_le _
  have hlt : Module.finrank F2 p.W < Module.finrank F2 (p.W ⊔ sc.H : Submodule F2 V) :=
    finrank_lt_of_not_le hnle
  set i := submoduleCodim p.W with hi
  set s := Module.finrank F2 (p.W ⊔ sc.H : Submodule F2 V) - Module.finrank F2 p.W with hsdef
  have hcodeq : i = Module.finrank F2 V - Module.finrank F2 p.W := rfl
  have hcodt : submoduleCodim (p.W ⊔ sc.H : Submodule F2 V) = i - s := by
    rw [submoduleCodim, hcodeq, hsdef]; omega
  have hs1 : 1 ≤ s := by omega
  have hsi : s ≤ i := by rw [hcodeq, hsdef]; omega
  have hwell : ell ≤ Module.finrank F2 p.W := by rw [hcodeq] at hcod; omega
  have hq : q < ell := by omega
  have hmτ : m ≤ τ i := hmle i hcod
  -- the window sits inside `p.W`, else the pair could not occur
  have hQW : Q ≤ p.W := by
    by_contra hQW
    have hempty : zoom ell Q p.W = ∅ :=
      Finset.eq_empty_of_forall_notMem fun L hL =>
        hQW (le_trans (mem_zoom.1 hL).1 (mem_zoom.1 hL).2)
    have h0 : agrWith F Q p = 0 := by
      rw [agrWith, hempty, Probability.avgOn, dite_eq_left (by simp)]
    rw [OccursQ, h0] at hocc
    linarith [hmle i hcod]
  -- the rate upstairs
  have hrate := le_agrWith_sup (F := F) (sc := sc) hinv hg'W hg'H hQ hQW hq hwell hQH
  have hshare : (2 : ℝ) ^ (Module.finrank F2 sc.H + ell + 1) / 2 ^ Module.finrank F2 p.W
      ≤ 2 ^ (r + 1) / 2 ^ ell := by
    refine pow_div_le_of_dim (n := n) hdim ?_
    rw [hcodeq] at hcod
    omega
  have hsmall := hN ell hell
  have hδ : (2 : ℝ) ^ (r + 1) / 2 ^ ell < m / 2 := by
    have : (0 : ℝ) < 1 / 2 ^ (ell - q) := by positivity
    linarith
  -- the threshold side
  have hps : (2 : ℝ) ≤ 2 ^ s := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs1
  have hpspos : (0 : ℝ) < 2 ^ s := by positivity
  have hτipos : 0 < τ i := lt_of_lt_of_le hmpos hmτ
  have hslack : (2 : ℝ) ^ (r + 1) / 2 ^ ell ≤ τ i - τ i / 2 ^ s := by
    have hhalf : τ i / 2 ^ s ≤ τ i / 2 := by
      refine div_le_div_of_nonneg_left (le_of_lt hτipos) (by norm_num) hps
    linarith
  have hthr : τ (i - s) ≤ (τ i - 2 ^ (r + 1) / 2 ^ ell) / 2 ^ s :=
    tau_le_div_pow_of_le hτr hτr1 hτrv hrec hsi hcod hslack
  rw [OccursQ] at hocc
  rw [OccursQ, hcodt]
  refine le_trans hthr (le_trans ?_ hrate)
  rw [div_le_div_iff₀ hpspos hpspos]
  nlinarith [hocc, hshare, hpspos]
/-! ## The assembly -/

/-- **The test-side lemma** (Section 3.5 of DKKMS).  If the assignment `F` is
`(H,h)`-invariant, then every member `p = (g, W)` of the `Q`-list has `H ≤ W` and `g|_H = h`.

The statement carries the conditions documented in `UniqueGames.DKKMS.AgreementTest.Hypothesis`:
the genericity clause `Q ⊓ H = ⊥`, the dimension budget `dim H + 2ℓ ≤ n`, the codimension bound
`codim W ≤ r`, and the threshold recursion.  `τ_r ≤ 1` is added here for the reason given in the
module docstring. -/
theorem maximal_respects_sideCondition :
    ∀ (q r : ℕ) (τr : ℝ), 0 < τr → τr ≤ 1 → ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
        Module.finrank F2 V = n →
        ∀ τ : ℕ → ℝ, τ r = τr → (∀ i < r, τ i = 10 ^ (-9 : ℤ) * τ (i + 1) ^ 12) →
          ∀ (F : Assignment ell V) (sc : SideCondition V), IsInvariant F sc →
            Module.finrank F2 sc.H + 2 * ell ≤ n →
            ∀ Q : Submodule F2 V, Module.finrank F2 Q = q → Q ⊓ sc.H = ⊥ →
              ∀ p : Pair V, p ∈ QList F τ Q → submoduleCodim p.W ≤ r →
                ∃ hle : sc.H ≤ p.W, sc.Respects hle p.g := by
  intro q r τr hτr hτr1
  obtain ⟨N₁, hN₁⟩ := exists_ell0_agree_on_inf q r τr hτr
  obtain ⟨N₂, hN₂⟩ := exists_ell0_occursQ_sup q r τr hτr hτr1
  refine ⟨max N₁ N₂, ?_⟩
  intro ell hell
  obtain ⟨m₁, hm₁⟩ := hN₁ ell (le_trans (le_max_left _ _) hell)
  obtain ⟨m₂, hm₂⟩ := hN₂ ell (le_trans (le_max_right _ _) hell)
  refine ⟨max m₁ m₂, ?_⟩
  intro n hn V _ _ _ _ hV τ hτrv hrec F sc hinv hdim Q hQ hQH p hp hcod
  -- half 1: `p.g` and `sc.h` agree on `p.W ⊓ sc.H`
  have hagree := hm₁ n (le_trans (le_max_left _ _) hn) V hV τ hτrv hrec F sc hinv hdim Q hQ hQH
    p hp.1 hcod
  by_cases hle : sc.H ≤ p.W
  · -- the conclusion *is* half 1
    refine ⟨hle, ?_⟩
    ext x
    exact hagree (x : V) (hle x.2) x.2
  · -- half 2: the glued pair strictly extends `p` and occurs, contradicting maximality
    exfalso
    have hglue : resLE (inf_le_left : p.W ⊓ sc.H ≤ p.W) p.g
        = resLE (inf_le_right : p.W ⊓ sc.H ≤ sc.H) sc.h := by
      ext x
      exact hagree (x : V) (Submodule.mem_inf.1 x.2).1 (Submodule.mem_inf.1 x.2).2
    obtain ⟨g', hg'W, hg'H⟩ := exists_glue p.g sc.h hglue
    have hocc := hm₂ n (le_trans (le_max_right _ _) hn) V hV τ hτrv hrec F sc hinv hdim Q hQ hQH
      p hp.1 hcod hle hagree g' hg'W hg'H
    exact hp.2 ⟨p.W ⊔ sc.H, g'⟩ ⟨lt_sup_of_not_le hle, le_sup_left, hg'W⟩ hocc

end UniqueGames.DKKMS
