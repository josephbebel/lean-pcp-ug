import UniqueGames.DKKMS.ListDecoding.Petals
import UniqueGames.DKKMS.ListDecoding.Maximality
import UniqueGames.DKKMS.ListDecoding.KeyToMoreover
import UniqueGames.DKKMS.ListDecoding.SizeArith

/-!
# The list size bound at positive codimension

The case `r ≥ 1` of the list-decoding lemma (Lemma "List size bound", §3.4) of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*.
The sunflower produces a zoom-out with a petal family and a good event of constant mass; the
second key inequality puts one of its labels on `W`'s agreement list; the claim
`∃ i, f|_{W_i} = g_i` identifies a petal's function as the restriction of a list member; and that
member *occurs*, because `β` is chosen with `τ_{i-s} ≤ β`, contradicting the petal's maximality.

The paper's small-intersection agreement lemma is not used: the extending pair is taken from the
list rather than from the global-function bound (`false_of_petal_data_via_list`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann



/-! ## The case `r ≥ 1` of the list size bound -/

open Boolean Grassmann
open Classical in
/-- **A list that is too large is contradictory.**  Under the numeric hypotheses on the
thresholds `τocc`, `τmax`, `βf` and on `ℓ`, and given (as `hmore`) the claim
`∃ i, f|_{W_i} = g_i` at each codimension class (`exists_uniform_ell0_moreover_vec`), there is a
petal count `M` with `0 < M ≤ 2^{2rℓ} + 2` such that no set `S` of maximal pairs of codimension at
most `r`, with fibres of size at most `bfib`, has more than `(r+1)·bfib·(M·2^r)^r` elements.

The proof: the sunflower (`exists_petal_data_of_large_list_sharp`) produces a zoom-out with a
petal family and a good event of constant mass; `hmore`, whose proof goes through the second key
inequality, identifies a petal's function as the restriction of a list member; and that member
occurs, contradicting maximality. -/
theorem false_of_large_list_sharp {V : Type*} [AddCommGroup V] [Module F2 V] [Finite V]
    [Module.Finite F2 V] {ell r bfib : ℕ} {τocc τmax βf : ℕ → ℝ}
    (hpos : ∀ j, j ≤ r → 0 < τocc j) (hle1 : ∀ j, j ≤ r → τocc j ≤ 1)
    (hβpos : ∀ i, 1 ≤ i → i ≤ r → 0 < βf i)
    (hβη : ∀ i, 1 ≤ i → i ≤ r →
      10 * βf i ^ ((1 : ℝ) / 3) = 9 * (99 * τocc i ^ 4 / 6400) / 10)
    (hβlist : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ i → τmax (i - s) ≤ βf i)
    (hbig800 : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
      800 ≤ τocc i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)))
    (hsmallW : ∀ (W : Submodule F2 V) (s : ℕ), s ≤ r → 2 * ell ≤ Module.finrank F2 W →
      2 * (s : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - s + 1)) ≤ 1)
    (hβsmall : ∀ i, 1 ≤ i → i ≤ r → (2 : ℝ) ^ (-(ell : ℤ)) < βf i ^ 2 / 2)
    (hlistsmall : ∀ i, 1 ≤ i → i ≤ r → 2 / βf i / 2 ^ ell < 2 * τocc i ^ 2 / 325)
    (F : Assignment ell V) (S : Finset (Pair V))
    (hdimV : 2 * ell + r ≤ Module.finrank F2 V)
    (hS : ∀ p ∈ S, submoduleCodim p.W ≤ r)
    (hSocc : ∀ p ∈ S, Occurs F τocc p)
    (hSmax : ∀ p ∈ S, ∀ p', StrictlyExtends p p' → ¬ Occurs F τmax p')
    (hfib : ∀ U : Submodule F2 V, (S.filter fun p => p.W = U).card ≤ bfib)
    (hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W)
    (hmore : ∀ i, 1 ≤ i → i ≤ r → (2 : ℝ) ^ (-(ell : ℤ)) < βf i ^ 2 →
      ∀ (W : Submodule F2 V), 2 * ell ≤ Module.finrank F2 W →
        ∀ (I : Finset (Submodule F2 V)) (Wi : Submodule F2 V → Submodule F2 V)
          (g : ∀ U, LocalFun (Wi U)) (s : ℕ) (δ : ℝ),
          I.Nonempty → (∀ U ∈ I, Wi U ≤ W) →
          (∀ U ∈ I, Module.finrank F2 (Wi U) + s = Module.finrank F2 W) →
          (∀ U ∈ I, ell ≤ Module.finrank F2 (Wi U)) →
          δ ≤ prob (flagWeight (ell / 10) ell W) (goodEvent (ell / 10) W I Wi F g) →
          0 ≤ δ - 10 * βf i ^ ((1 : ℝ) / 3) →
          ((listFinset F W (βf i)).card : ℝ) / 2 ^ ell
            < 2 ^ (s * (2 * ell - ell / 10))
              * ((δ - 10 * βf i ^ ((1 : ℝ) / 3)) / 2 / I.card) →
          ∃ U ∈ I, ∃ f ∈ listFinset F W (βf i), ∃ h : Wi U ≤ W, g U = resLE h f) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2 ∧
      ((r + 1) * (bfib * (M * 2 ^ r) ^ r) < S.card → False) := by
  classical
  obtain ⟨M, hM0, hMle, hmain⟩ := exists_petal_data_of_large_list_sharp
    (fun i _ hir => hpos i hir) (fun i _ hir => hle1 i hir) hbig800 hsmallW F S hdimV
    hS hfib hSocc hSdim
  refine ⟨M, hM0, hMle, fun hbig => ?_⟩
  obtain ⟨W, i, s, hi1, hir, hspos, hsi, hWdim, ⟨p, hpS, hpW, hpc, hpcod⟩,
    I, Wi, g, hIne, hIcard, hIW, hIcodim, hIdim, hImeet, hImem, hmassE, -⟩ := hmain hbig
  have hpV : Module.finrank F2 V = Module.finrank F2 p.W + i :=
    finrank_eq_of_submoduleCodim hpcod
  have hW2 : 2 * ell ≤ Module.finrank F2 W := by omega
  have hτi : 0 < τocc i := hpos i hir
  have hβi : 0 < βf i := hβpos i hi1 hir
  have hδ65 : τocc i ^ 4 / 65 ≤ 99 * τocc i ^ 4 / 6400 :=
    delta_ge_of_sharp (le_of_lt hτi)
  have hβ2 : (2 : ℝ) ^ (-(ell : ℤ)) < βf i ^ 2 := by
    have := hβsmall i hi1 hir
    nlinarith [sq_nonneg (βf i)]
  have hpos' : 0 ≤ 99 * τocc i ^ 4 / 6400 - 10 * βf i ^ ((1 : ℝ) / 3) := by
    rw [hβη i hi1 hir]
    have : (0 : ℝ) < 99 * τocc i ^ 4 / 6400 := by positivity
    linarith
  have hnum := moreover_numeric_sharp hτi (Finset.card_pos.2 hIne) hβi hIcard hδ65 le_rfl
    (hβη i hi1 hir) (card_listFinset_le (F := F) (W := W) hβi (hβsmall i hi1 hir)) (hlistsmall i hi1 hir)
  obtain ⟨U, hU, fl, hfl, hWiW, heq⟩ := hmore i hi1 hir hβ2 W hW2 I Wi g s
    (99 * τocc i ^ 4 / 6400) hIne hIW hIcodim hIdim hmassE hpos' hnum
  exact false_of_petal_data_via_list F S hSmax hpc hpcod
    (hβlist i hi1 hir s hspos hsi)
    hImem hIcodim hU hWiW hfl heq hspos

end UniqueGames.DKKMS
