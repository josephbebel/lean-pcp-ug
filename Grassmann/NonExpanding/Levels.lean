import Grassmann.NonExpanding.Zoom
import Grassmann.NonExpanding.Counting
import Grassmann.NonExpanding.GaussianBinomial
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection

/-!
# The level spaces `J_{≤i}` and `J_{=i}` of the Grassmann graph (§2.1)

This file formalizes §2.1 of Dinur, Khot, Kindler, Minzer and Safra, *On Non-Optimally Expanding
Sets in Grassmann Graphs* (ECCC TR17-094).

Definition 2.2: `F` is *spanned by the first `i` levels* when there is
`f : [V choose i] → ℝ` with `F[L] = ∑_{L_i ⊆ L} f(L_i)`.  The set of such `F` is `J_{≤i}`
(`LevelLE`).

Definition 2.4: `J_{=i} = J_{≤i} ∩ (J_{≤i-1})^⊥` (`LevelEq`).  We phrase the orthogonality
against *all* lower levels rather than against `J_{≤i-1}` alone.  By Fact 2.3 the two are
equivalent, and the `∀ j < i` form avoids `ℕ`-truncation at `i = 0`, where `i - 1 = 0`
would wrongly force `J_{=0} = {0}` instead of the constants.

Definition 2.5 then names `F_{=i}`, the projection of `F` onto `J_{=i}`.  We give
it as the predicate `IsLevelComponent`; `exists_levelComponent` below proves it exists and
is unique, by presenting `⟪·,·⟫` as a `LinearMap.BilinForm` and applying Mathlib's
orthogonal-complement theory.  Positive definiteness (`grNormSq_eq_zero_iff`) is what makes
the restriction of the form to any subspace nondegenerate. `exists_levelEq_sum` shows that
every `G ∈ J_{≤t}` is a sum of components in `J_{=0}, …, J_{=t}`.

The file also proves Claim 2.17 (the containment indicators span `J_{≤i}`), Claim 2.7 (the
zoom-in averages form a martingale), Fact 2.3 (`J_{≤i} ⊆ J_{≤i+1}`, with a corrected count in
its proof), the Gaussian-binomial identity `[K L][L I] = [K I][K-I, L-I]`, and the expansion of
`∑_L (∑_{L_i ⊆ L} g)⁴` over quadruples of `i`-spaces.

The spectral half of Theorem 2.16 (the `J_{=i}` are eigenspaces of the walk, with the stated
dimensions) is proved in `Grassmann.NonExpanding.Eigenspaces` (`theorem216_eigenvalue`,
`theorem216_dimension`), using Lemmas 2.19–2.21 and Appendix B.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Levels

variable [Finite V]

/-- The `i`-dimensional subspaces of a vertex `L`, as a `Finset`. -/
def subVertices (i : ℕ) (L : GrVertex ell V) : Finset (GrVertex i V) :=
  grSlice i ⊥ (L : Submodule F2 V)

/-- Membership in `subVertices` is containment of subspaces: the zoom-in at `⊥` imposes
nothing. -/
theorem mem_subVertices {i : ℕ} {L : GrVertex ell V} {Li : GrVertex i V} :
    Li ∈ subVertices i L ↔ (Li : Submodule F2 V) ≤ (L : Submodule F2 V) := by
  classical
  rw [subVertices, mem_grSlice]
  exact ⟨fun h => h.2, fun h => ⟨bot_le, h⟩⟩

/-- **TR17-094 Definition 2.2**, the lift of `f : [V choose i] → ℝ`:
`F[L] = ∑_{L_i ⊆ L} f(L_i)`. -/
def levelLift (i : ℕ) (ell : ℕ) (f : GrVertex i V → ℝ) : GrVertex ell V → ℝ :=
  fun L => ∑ Li ∈ subVertices i L, f Li

/-- **TR17-094 Definition 2.2**.  `F ∈ J_{≤i}`. -/
def LevelLE (i : ℕ) (F : GrVertex ell V → ℝ) : Prop :=
  ∃ f : GrVertex i V → ℝ, F = levelLift i ell f

/-- **TR17-094 Definition 2.4**.  `F ∈ J_{=i} = J_{≤i} ∩ (J_{≤i-1})^⊥`. -/
def LevelEq (i : ℕ) (F : GrVertex ell V → ℝ) : Prop :=
  LevelLE i F ∧ ∀ j, j < i → ∀ G : GrVertex ell V → ℝ, LevelLE j G → ⟪F, G⟫ = 0

/-- `J_{=i} ⊆ J_{≤i}`, the first half of Definition 2.4. -/
theorem LevelEq.levelLE {i : ℕ} {F : GrVertex ell V → ℝ} (h : LevelEq i F) : LevelLE i F :=
  h.1

/-! ## `J_{≤0}` is the constants -/

/-- The unique `0`-dimensional vertex. -/
def botVertex : GrVertex 0 V := ⟨(⊥ : Submodule F2 V), by simp⟩

/-- There is only one `0`-dimensional vertex, since `⊥` is the only rank-`0` subspace. -/
theorem eq_botVertex (Li : GrVertex 0 V) : Li = (botVertex : GrVertex 0 V) :=
  Subtype.ext (Submodule.finrank_eq_zero.mp Li.2)

/-- Every `L` has exactly one `0`-dimensional subspace, so `levelLift 0` is constant —
which is why `J_{≤0}` is the constants. -/
theorem subVertices_zero (L : GrVertex ell V) :
    subVertices 0 L = {(botVertex : GrVertex 0 V)} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x _ => eq_botVertex x⟩
  rw [mem_subVertices]
  exact bot_le

/-- `J_{≤0}` consists exactly of the constant functions. -/
theorem levelLE_zero_iff (F : GrVertex ell V → ℝ) :
    LevelLE 0 F ↔ ∃ c : ℝ, F = fun _ => c := by
  classical
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨f botVertex, ?_⟩
    funext L
    show ∑ Li ∈ subVertices 0 L, f Li = f botVertex
    rw [subVertices_zero, Finset.sum_singleton]
  · rintro ⟨c, rfl⟩
    refine ⟨fun _ => c, ?_⟩
    funext L
    show c = ∑ _Li ∈ subVertices 0 L, c
    rw [subVertices_zero, Finset.sum_singleton]

/-! ## Claim 2.17: the containment indicators span `J_{≤i}` -/

open Boolean
open Classical in
/-- `G_{L_i}[L] = 1` if `L_i ⊆ L` and `0` otherwise. -/
def containIndicator (i ell : ℕ) (Li : GrVertex i V) : GrVertex ell V → ℝ :=
  fun L => if (Li : Submodule F2 V) ≤ (L : Submodule F2 V) then 1 else 0

/-- **TR17-094 Claim 2.17**.  `{G_{L_i}}_{L_i}` spans `J_{≤i}`. -/
theorem claim217 (i : ℕ) (F : GrVertex ell V → ℝ) :
    LevelLE i F ↔
      ∃ f : GrVertex i V → ℝ,
        F = fun L => ∑ Li : GrVertex i V, f Li * containIndicator i ell Li L := by
  classical
  have key : ∀ (f : GrVertex i V → ℝ) (L : GrVertex ell V),
      levelLift i ell f L = ∑ Li : GrVertex i V, f Li * containIndicator i ell Li L := by
    intro f L
    have h1 : ∀ Li : GrVertex i V,
        f Li * containIndicator i ell Li L
          = if (Li : Submodule F2 V) ≤ (L : Submodule F2 V) then f Li else 0 := by
      intro Li
      unfold containIndicator
      split <;> ring
    rw [Finset.sum_congr rfl (fun Li _ => h1 Li), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext Li
    simp [mem_subVertices]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, funext fun L => key f L⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, by rw [hf]; funext L; exact (key f L).symm⟩

/-- Distinct levels are orthogonal: if `F ∈ J_{=i}` and `G ∈ J_{=j}` with `i ≠ j` then
`⟪F, G⟫ = 0`. -/
theorem levelEq_orthogonal {i j : ℕ} (hij : i ≠ j) {F G : GrVertex ell V → ℝ}
    (hF : LevelEq i F) (hG : LevelEq j G) : ⟪F, G⟫ = 0 := by
  rcases Nat.lt_or_ge i j with h | h
  · rw [grInner_comm]
    exact hG.2 i h F hF.1
  · exact hF.2 j (by omega) G hG.1

/-! ## `J_{≤ℓ}` is everything, and the count in Fact 2.3's proof -/

/-- The only `ℓ`-dimensional subspace of an `ℓ`-dimensional `L` is `L` itself. -/
theorem subVertices_self [Module.Finite F2 V] (L : GrVertex ell V) :
    subVertices ell L = {L} := by
  classical
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_subVertices.mpr le_rfl, ?_⟩
  intro L' hL'
  rw [mem_subVertices] at hL'
  exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hL' (by rw [L'.2, L.2]))

@[simp] theorem card_subVertices_self [Module.Finite F2 V] (L : GrVertex ell V) :
    (subVertices ell L).card = 1 := by
  rw [subVertices_self, Finset.card_singleton]

/-- **The count behind Definition 2.2.**  An `ℓ`-space has `[ℓ i]` subspaces of dimension `i`.

`card_grVertex_eq_gauss2` transported along `card_grSlice_eq_card_grVertex` at `A = ⊥`,
where `intervalAmbient ⊥ L` has the same dimension as `L`. -/
theorem card_subVertices (i : ℕ) (L : GrVertex ell V) :
    (subVertices i L).card = gauss2 ell i := by
  classical
  have hbot : Module.finrank F2 (⊥ : Submodule F2 V) = 0 := by simp
  have hcard := card_grSlice_eq_card_grVertex (ell := i)
    (bot_le : (⊥ : Submodule F2 V) ≤ (L : Submodule F2 V)) hbot (by omega : i = 0 + i)
  have hdim : Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) (L : Submodule F2 V))
      = ell := by
    have hfa := finrank_intervalAmbient (bot_le : (⊥ : Submodule F2 V) ≤ (L : Submodule F2 V))
    unfold grCoorder submoduleCodim at hfa
    rw [hbot] at hfa
    have hle : Module.finrank F2 (L : Submodule F2 V) ≤ Module.finrank F2 V :=
      Submodule.finrank_le _
    rw [L.2] at hfa hle
    omega
  rw [subVertices, hcard, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, hdim]

open Boolean
open Classical in
/-- **`[K L][L I] = [K I][K-I, L-I]`.**

Double count the pairs `A ⊆ B` in `F₂^K` with `dim A = I` and `dim B = L`: reading by `B`
first there are `[K L]` choices and then `[L I]` subspaces inside it; reading by `A` first
there are `[K I]` and then `[K-I, L-I]` spaces above it — the `(L-I)`-spaces of the quotient.

At `K = k-j`, `L = ℓ-j`, `I = i-j` this reads `[k-j, ℓ-j][ℓ-j, i-j] = [k-j, i-j][k-i, ℓ-i]`,
i.e. the double count of pairs `L_j ⊆ R_i ⊆ L` that the paper uses without comment in Appendix B.

`L ≤ K` is not needed: above the ambient dimension both sides vanish, since `[K L] = 0` while
`L - I > K - I` makes `[K-I, L-I] = 0`. -/
theorem gauss2_subset_subset (K L I : ℕ) (hIL : I ≤ L) :
    gauss2 K L * gauss2 L I = gauss2 K I * gauss2 (K - I) (L - I) := by
  classical
  have hfr : Module.finrank F2 (Fin K → F2) = K := Module.finrank_fin_fun F2
  -- Both sides count the pairs `A ⊆ B`.
  have h1 : ∀ B : GrVertex L (Fin K → F2), subVertices I B
      = Finset.univ.filter (fun A : GrVertex I (Fin K → F2) =>
          (A : Submodule F2 (Fin K → F2)) ≤ (B : Submodule F2 (Fin K → F2))) := by
    intro B
    ext A
    rw [mem_subVertices, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  have h2 : ∀ A : GrVertex I (Fin K → F2),
      grSlice L (A : Submodule F2 (Fin K → F2)) ⊤
      = Finset.univ.filter (fun B : GrVertex L (Fin K → F2) =>
          (A : Submodule F2 (Fin K → F2)) ≤ (B : Submodule F2 (Fin K → F2))) := by
    intro A
    ext B
    rw [mem_grSlice, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h.1⟩, fun h => ⟨h.2, le_top⟩⟩
  have hdc : ∑ _B : GrVertex L (Fin K → F2), gauss2 L I
      = ∑ _A : GrVertex I (Fin K → F2), gauss2 (K - I) (L - I) := by
    have hleft : ∀ B : GrVertex L (Fin K → F2), (subVertices I B).card = gauss2 L I :=
      fun B => card_subVertices I B
    have hright : ∀ A : GrVertex I (Fin K → F2),
        (grSlice L (A : Submodule F2 (Fin K → F2)) ⊤).card = gauss2 (K - I) (L - I) := by
      intro A
      have h := card_grSlice_eq_gauss2 (V := Fin K → F2)
        (le_top : (A : Submodule F2 (Fin K → F2)) ≤ ⊤) (t := L) (by rw [A.2]; omega)
      rwa [A.2, finrank_top, hfr] at h
    rw [← Finset.sum_congr rfl fun B _ => hleft B, ← Finset.sum_congr rfl fun A _ => hright A]
    simp only [h1, h2, Finset.card_filter]
    exact Finset.sum_comm
  -- Read off both totals.
  have hcardL : Fintype.card (GrVertex L (Fin K → F2)) = gauss2 K L := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, hfr]
  have hcardI : Fintype.card (GrVertex I (Fin K → F2)) = gauss2 K I := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, hfr]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hcardL, hcardI,
    smul_eq_mul, smul_eq_mul] at hdc
  exact hdc

/-! ## Claim 2.7: the zoom-in tower property

Definitions 2.6–2.9 are in `Grassmann.NonExpanding.Zoom`. The proof of Claim 2.7 uses the
interval count `card_grSlice_eq_gauss2` and the Gaussian identity `gauss2_subset_subset`. -/

open Boolean
open Classical in
/-- The double count behind Claim 2.7.  Summing `F` over the pairs `(Q', L)` with
`Q ≤ Q' ≤ L ≤ W`, `dim Q' = q'`, `dim L = ℓ`, first by `Q'` and then by `L`, gives the same
total.  For fixed `L` the inner index set is the interval `[Q, L]`. -/
theorem sum_grSlice_sum_above {q' : ℕ} (Q W : Submodule F2 V) (F : GrVertex ell V → ℝ) :
    ∑ Q' ∈ grSlice q' Q W, ∑ L ∈ grSlice ell (Q' : Submodule F2 V) W, F L
      = ∑ L ∈ grSlice ell Q W,
          ∑ _Q' ∈ grSlice q' Q (L : Submodule F2 V), F L := by
  classical
  exact Finset.sum_comm' (f := fun (_ : GrVertex q' V) (L : GrVertex ell V) => F L)
    (fun Q' L => by
      rw [mem_grSlice, mem_grSlice, mem_grSlice, mem_grSlice]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨le_trans h.1.1 h.2.1, h.2.2⟩⟩,
        fun h => ⟨⟨h.1.1, le_trans h.1.2 h.2.2⟩, ⟨h.1.2, h.2.2⟩⟩⟩)

open Boolean
open Classical in
/-- **TR17-094 Claim 2.7**, relative to an ambient subspace `W ⊇ Q`.  Zoom-ins form a
martingale: for `dim Q < q' ≤ ℓ`, averaging `μ_{(Q',in),(W,out)}(F)` over the
`q'`-dimensional `Q'` with `Q ⊆ Q' ⊆ W` returns `μ_{(Q,in),(W,out)}(F)`.

The paper states this as "easy to verify" and omits the proof.  The proof here is the
double count `sum_grSlice_sum_above` over the pairs `(Q', L)` with `Q ≤ Q' ≤ L`, plus the
fact that `#{Q' : Q ≤ Q' ≤ L, dim Q' = q'} = [ℓ-q, q'-q]` does *not* depend on `L`
(`card_grSlice_eq_gauss2`).  Writing `q = dim Q` and `k = dim W`, what has to cancel is

`[ℓ-q, q'-q] · [k-q, ℓ-q] = [k-q, q'-q] · [k-q', ℓ-q']`,

which is `gauss2_subset_subset` at `K = k-q`, `L = ℓ-q`, `I = q'-q`.

When `ℓ > dim W` there is nothing to average and both sides are `0`. -/
theorem claim27_interval (q' : ℕ) (Q W : Submodule F2 V) (hQW : Q ≤ W)
    (F : GrVertex ell V → ℝ)
    (hq : Module.finrank F2 Q < q') (hq' : q' ≤ ell) :
    Probability.avgOn (grSlice q' Q W)
        (fun Q' : GrVertex q' V => zoomAvg ell (Q' : Submodule F2 V) W F)
      = zoomAvg ell Q W F := by
  classical
  set q : ℕ := Module.finrank F2 Q with hqdef
  set k : ℕ := Module.finrank F2 W with hkdef
  have hqk : q ≤ k := hqdef ▸ hkdef ▸ Submodule.finrank_mono hQW
  -- The four counts.
  have hD : (grSlice ell Q W).card = gauss2 (k - q) (ell - q) := by
    exact card_grSlice_eq_gauss2 hQW (t := ell) (by omega)
  have hA : (grSlice q' Q W).card = gauss2 (k - q) (q' - q) := by
    exact card_grSlice_eq_gauss2 hQW (t := q') (by omega)
  have hB : ∀ Q' ∈ grSlice q' Q W,
      (grSlice ell (Q' : Submodule F2 V) W).card = gauss2 (k - q') (ell - q') := by
    intro Q' hQ'
    have h := card_grSlice_eq_gauss2 (mem_grSlice.mp hQ').2 (t := ell)
      (by rw [Q'.2]; omega)
    rwa [Q'.2] at h
  have hC : ∀ L ∈ grSlice ell Q W,
      (grSlice q' Q (L : Submodule F2 V)).card = gauss2 (ell - q) (q' - q) := by
    intro L hL
    have h := card_grSlice_eq_gauss2 ((mem_grSlice.mp hL).1) (t := q') (by omega)
    rwa [L.2] at h
  rcases Nat.lt_or_ge k ell with hkl | hkl
  · -- Above `dim W` there are no `ℓ`-spaces inside `W` at all.
    have hempty : ∀ X : Submodule F2 V, (grSlice ell X W).card = 0 := by
      intro X
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro L hL
      have hle : Module.finrank F2 (L : Submodule F2 V) ≤ Module.finrank F2 W :=
        Submodule.finrank_mono (mem_grSlice.mp hL).2
      rw [L.2] at hle
      omega
    have hg : (fun Q' : GrVertex q' V => zoomAvg ell (Q' : Submodule F2 V) W F)
        = fun _ => (0 : ℝ) :=
      funext fun Q' => by rw [zoomAvg, Probability.avgOn, dite_eq_left (hempty _)]
    have hrhs : zoomAvg ell Q W F = 0 := by
      rw [zoomAvg, Probability.avgOn, dite_eq_left (hempty Q)]
    rw [hg, hrhs, Probability.avgOn]
    split_ifs
    · rfl
    · rw [Finset.sum_const, smul_zero, zero_div]
  · -- The main case.  All four counts are positive.
    have hApos : 0 < gauss2 (k - q) (q' - q) := gauss2_pos (by omega)
    have hDpos : 0 < gauss2 (k - q) (ell - q) := gauss2_pos (by omega)
    have hBpos : 0 < gauss2 (k - q') (ell - q') := gauss2_pos (by omega)
    have hkey : gauss2 (ell - q) (q' - q) * gauss2 (k - q) (ell - q)
        = gauss2 (k - q) (q' - q) * gauss2 (k - q') (ell - q') := by
      have h := gauss2_subset_subset (k - q) (ell - q) (q' - q) (by omega)
      rw [show k - q - (q' - q) = k - q' from by omega,
        show ell - q - (q' - q) = ell - q' from by omega] at h
      linarith [h]
    -- The double count, with the constant `C` pulled out.
    have hswap : ∑ Q' ∈ grSlice q' Q W, ∑ L ∈ grSlice ell (Q' : Submodule F2 V) W, F L
        = (gauss2 (ell - q) (q' - q) : ℝ) * ∑ L ∈ grSlice ell Q W, F L := by
      rw [sum_grSlice_sum_above (ell := ell) (q' := q') Q W F,
        Finset.sum_congr rfl fun L hL => by
          rw [Finset.sum_const, hC L hL, nsmul_eq_mul],
        ← Finset.mul_sum]
    -- Expand both averages and cancel.
    have hzoomQ' : ∀ Q' ∈ grSlice q' Q W,
        zoomAvg ell (Q' : Submodule F2 V) W F
          = (∑ L ∈ grSlice ell (Q' : Submodule F2 V) W, F L)
            / (gauss2 (k - q') (ell - q') : ℝ) := by
      intro Q' hQ'
      rw [zoomAvg, Probability.avgOn, dite_eq_right (by rw [hB Q' hQ']; omega), hB Q' hQ']
    rw [Probability.avgOn, dite_eq_right (by rw [hA]; omega), hA,
      Finset.sum_congr rfl fun Q' hQ' => hzoomQ' Q' hQ', ← Finset.sum_div, hswap,
      zoomAvg, Probability.avgOn, dite_eq_right (by rw [hD]; omega), hD]
    have hAne : ((gauss2 (k - q) (q' - q) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hApos.ne'
    have hBne : ((gauss2 (k - q') (ell - q') : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
    have hDne : ((gauss2 (k - q) (ell - q) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    have hkeyR : ((gauss2 (ell - q) (q' - q) : ℕ) : ℝ) * (gauss2 (k - q) (ell - q) : ℕ)
        = ((gauss2 (k - q) (q' - q) : ℕ) : ℝ) * (gauss2 (k - q') (ell - q') : ℕ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hkey
    field_simp
    linear_combination (∑ L ∈ grSlice ell Q W, F L) * hkeyR

/-- **TR17-094 Claim 2.7**, the printed zoom-in form: `W = ⊤`. -/
theorem claim27 (q' : ℕ) (Q : Submodule F2 V) (F : GrVertex ell V → ℝ)
    (hq : Module.finrank F2 Q < q') (hq' : q' ≤ ell) :
    Probability.avgOn (grSlice q' Q ⊤) (fun Q' : GrVertex q' V => zoomIn ell (Q' : Submodule F2 V) F)
      = zoomIn ell Q F :=
  claim27_interval q' Q ⊤ le_top F hq hq'

/-! ## Pairing against a lift

`⟪H, ∑_{L_i ⊆ ·} g⟫` regroups as a sum over `L_i` of `g(L_i)` times the *inner* sum of `H`
over the `L` above `L_i`.  This is the shape Lemma 2.22 and §5 both work in. -/

open Boolean
open Classical in
/-- The double count `∑_L H[L] ∑_{L_i ⊆ L} g(L_i) = ∑_{L_i} g(L_i) ∑_{L ⊇ L_i} H[L]`. -/
theorem sum_mul_levelLift (i : ℕ) (H : GrVertex ell V → ℝ) (g : GrVertex i V → ℝ) :
    ∑ L : GrVertex ell V, H L * levelLift i ell g L
      = ∑ Li : GrVertex i V, g Li * ∑ L ∈ grSlice ell (Li : Submodule F2 V) ⊤, H L := by
  classical
  have hL : ∀ L : GrVertex ell V, H L * levelLift i ell g L
      = ∑ Li ∈ subVertices i L, H L * g Li := by
    intro L
    rw [levelLift, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun L _ => hL L]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset (GrVertex ell V)))
    (t := fun L : GrVertex ell V => subVertices i L)
    (t' := (Finset.univ : Finset (GrVertex i V)))
    (s' := fun Li : GrVertex i V => grSlice ell (Li : Submodule F2 V) ⊤)
    (f := fun (L : GrVertex ell V) (Li : GrVertex i V) => H L * g Li)
    (fun L Li => by
      rw [mem_subVertices, mem_grSlice]
      exact ⟨fun h => ⟨⟨h.2, le_top⟩, Finset.mem_univ _⟩,
        fun h => ⟨Finset.mem_univ _, h.1.1⟩⟩)]
  exact Finset.sum_congr rfl fun Li _ => by rw [← Finset.sum_mul, mul_comm]

open Boolean
open Classical in
/-- `∑_{Q ⊆ L ⊆ W} H[L] = #{Q ⊆ L ⊆ W} · μ_{(Q,in),(W,out)}(H)`, valid also when the slice
is empty. -/
theorem sum_grSlice_eq_card_mul_zoomAvg (Q W : Submodule F2 V) (H : GrVertex ell V → ℝ) :
    ∑ L ∈ grSlice ell Q W, H L
      = ((grSlice ell Q W).card : ℝ) * zoomAvg ell Q W H := by
  classical
  rw [zoomAvg, Probability.avgOn]
  split_ifs with hcard
  · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, mul_zero]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcard)]

/-- `∑_{L ⊇ Q} H[L] = #{L ⊇ Q} · μ_{Q,in}(H)`, valid also when the slice is empty. -/
theorem sum_grSlice_top_eq_card_mul_zoomIn (Q : Submodule F2 V) (H : GrVertex ell V → ℝ) :
    ∑ L ∈ grSlice ell Q ⊤, H L
      = ((grSlice ell Q ⊤).card : ℝ) * zoomIn ell Q H :=
  sum_grSlice_eq_card_mul_zoomAvg Q ⊤ H

/-- `∑_{L ⊆ W} H[L] = #{L ⊆ W} · μ_{W,out}(H)`. -/
theorem sum_grSlice_bot_eq_card_mul_zoomOut (W : Submodule F2 V) (H : GrVertex ell V → ℝ) :
    ∑ L ∈ grSlice ell (⊥ : Submodule F2 V) W, H L
      = ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) * zoomOut ell W H :=
  sum_grSlice_eq_card_mul_zoomAvg ⊥ W H

/-- **TR17-094 §2.1.**  `J_{≤ℓ}` is the set of *all* real-valued functions on `G(V, ℓ)`:
take `f = F`, since the only `ℓ`-space inside `L` is `L`. -/
theorem levelLE_top [Module.Finite F2 V] (F : GrVertex ell V → ℝ) : LevelLE ell F := by
  refine ⟨F, funext fun L => ?_⟩
  show F L = ∑ Li ∈ subVertices ell L, F Li
  rw [subVertices_self, Finset.sum_singleton]

open Boolean
open Classical in
/-- The interval `{M : L_i ⊆ M ⊆ L, dim M = ℓ}` inside an `ℓ`-space `L` is the singleton
`{L}`.

This is the `i + 1 = ℓ` instance of the count in Fact 2.3's proof, and it is what refutes
the printed value; see `fact23_printed_count_refuted`. -/
theorem card_interval_eq_one [Module.Finite F2 V] {i : ℕ} (L : GrVertex ell V)
    (Li : GrVertex i V) (h : (Li : Submodule F2 V) ≤ (L : Submodule F2 V)) :
    (Finset.univ.filter fun M : GrVertex ell V =>
        (Li : Submodule F2 V) ≤ (M : Submodule F2 V) ∧
          (M : Submodule F2 V) ≤ (L : Submodule F2 V)).card = 1 := by
  have hset : (Finset.univ.filter fun M : GrVertex ell V =>
      (Li : Submodule F2 V) ≤ (M : Submodule F2 V) ∧
        (M : Submodule F2 V) ≤ (L : Submodule F2 V)) = {L} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, le_rfl⟩
    · intro M hM
      rw [Finset.mem_filter] at hM
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hM.2.2 (by rw [M.2, L.2]))
  rw [hset, Finset.card_singleton]

open Boolean
open Classical in
/-- **Erratum (`Grassmann/NonExpanding/ERRATA.md` E50).**  Fact 2.3's printed proof asserts that
for `L_i ⊆ L` with `dim L = ℓ` there are `2^{ℓ-i+1} - 1` spaces `L_{i+1}` with
`L_i ⊆ L_{i+1} ⊆ L`.  Taking `i = ℓ - 1`, so that `L_{i+1}` has dimension `ℓ`, the interval
is the singleton `{L}` — one space, not `2^{ℓ-(ℓ-1)+1} - 1 = 3`.

The correct count is `[ℓ-i choose 1] = 2^{ℓ-i} - 1`, the number of lines in `L / L_i`,
which at `i = ℓ - 1` is `2^1 - 1 = 1`.  Fact 2.3 itself survives; only the normalizing
constant in `g(L_{i+1})` changes. -/
theorem fact23_printed_count_refuted [Module.Finite F2 V] {i : ℕ}
    (hi : i + 1 = ell) (L : GrVertex ell V) (Li : GrVertex i V)
    (h : (Li : Submodule F2 V) ≤ (L : Submodule F2 V)) :
    (Finset.univ.filter fun M : GrVertex (i + 1) V =>
        (Li : Submodule F2 V) ≤ (M : Submodule F2 V) ∧
          (M : Submodule F2 V) ≤ (L : Submodule F2 V)).card
      ≠ 2 ^ (ell - i + 1) - 1 := by
  subst hi
  rw [card_interval_eq_one L Li h]
  simp

/-! ## Counting the lines of an `F₂`-space

Over `F₂` a line `Span{x}` is just `{0, x}`, so lines correspond bijectively to nonzero
vectors and there are `2^{dim W} - 1` of them.  This is `[m choose 1]`, and it is the count
Fact 2.3's proof needs — applied to the quotient `L / L_i`.
-/

/-- Over `F₂`, `Span{x} = {0, x}`. -/
theorem eq_zero_or_eq_of_mem_span_singleton {W : Type*} [AddCommGroup W] [Module F2 W]
    {x y : W} (h : y ∈ Submodule.span F2 ({x} : Set W)) : y = 0 ∨ y = x := by
  rw [Submodule.mem_span_singleton] at h
  obtain ⟨a, rfl⟩ := h
  rcases f2_eq_zero_or_one a with rfl | rfl
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (one_smul _ _)

/-- Lines of `W` correspond to its nonzero vectors. -/
theorem bijective_span_singleton {W : Type*} [AddCommGroup W] [Module F2 W] [Finite W] :
    Function.Bijective
      (fun x : { v : W // v ≠ 0 } =>
        (⟨Submodule.span F2 ({x.1} : Set W), finrank_span_singleton x.2⟩ : GrVertex 1 W)) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have hspan : Submodule.span F2 ({x} : Set W) = Submodule.span F2 ({y} : Set W) :=
      congrArg Subtype.val h
    have hy' : y ∈ Submodule.span F2 ({x} : Set W) := by
      rw [hspan]
      exact Submodule.mem_span_singleton_self y
    rcases eq_zero_or_eq_of_mem_span_singleton hy' with h0 | h1
    · exact absurd h0 hy
    · exact Subtype.ext h1.symm
  · rintro ⟨M, hM⟩
    have hMne : M ≠ ⊥ := by
      intro hbot
      rw [hbot] at hM
      simp at hM
    obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMne
    refine ⟨⟨x, hx0⟩, Subtype.ext ?_⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · exact (Submodule.span_le).2 (Set.singleton_subset_iff.mpr hxM)
    · rw [finrank_span_singleton hx0, hM]

/-- **The number of lines**: `#[W choose 1] + 1 = 2^{dim W}`, i.e. `[m 1] = 2^m - 1`. -/
theorem card_grVertex_one {W : Type*} [AddCommGroup W] [Module F2 W] [Finite W] :
    Nat.card (GrVertex 1 W) + 1 = 2 ^ Module.finrank F2 W := by
  classical
  have hcard : Nat.card { v : W // v ≠ 0 } = Nat.card (GrVertex 1 W) :=
    Nat.card_eq_of_bijective _ bijective_span_singleton
  have h1 := card_ne_zero_add_one (α := W)
  rw [hcard, card_eq_two_pow_finrank (W := W)] at h1
  exact h1

/-! ## Fact 2.3 -/

/-- **The count Fact 2.3 needs.**  For `L_i ⊆ L` with `dim L = ℓ`, the `(i+1)`-spaces
between them are the lines of `L / L_i`, so there are `[ℓ-i choose 1] = 2^{ℓ-i} - 1` of
them — stated additively.

This is `Grassmann/NonExpanding/ERRATA.md` E50: the printed proof says `2^{ℓ-i+1} - 1`. -/
theorem card_interval_succ {i : ℕ} (L : GrVertex ell V) (Li : GrVertex i V)
    (h : (Li : Submodule F2 V) ≤ (L : Submodule F2 V)) :
    (grSlice (i + 1) (Li : Submodule F2 V) (L : Submodule F2 V)).card + 1 = 2 ^ (ell - i) := by
  classical
  have hell : ell ≤ Module.finrank F2 V := by
    rw [← L.2]; exact Submodule.finrank_le _
  have hcard := card_grSlice_eq_card_grVertex (ell := i + 1) h Li.2 rfl
  have hdim : Module.finrank F2
      (intervalAmbient (Li : Submodule F2 V) (L : Submodule F2 V)) = ell - i := by
    have hfa := finrank_intervalAmbient h
    unfold grCoorder submoduleCodim at hfa
    rw [Li.2, L.2] at hfa
    omega
  have hlines := card_grVertex_one
    (W := intervalAmbient (Li : Submodule F2 V) (L : Submodule F2 V))
  rw [hdim] at hlines
  rw [hcard, ← Nat.card_eq_fintype_card]
  exact hlines

/-- **TR17-094 Fact 2.3**.  `J_{≤i} ⊆ J_{≤i+1}`.

Given `F[L] = ∑_{L_i ⊆ L} f(L_i)`, set `g(L_{i+1}) = (2^{ℓ-i} - 1)^{-1} ∑_{L_i ⊆ L_{i+1}} f(L_i)`
and double count over the pairs `L_i ⊆ L_{i+1} ⊆ L`: each `L_i` is counted
`#{L_{i+1} : L_i ⊆ L_{i+1} ⊆ L} = 2^{ℓ-i} - 1` times (`card_interval_succ`).

**Erratum E50** (`Grassmann/NonExpanding/ERRATA.md`).  The printed proof uses `2^{ℓ-i+1} - 1` for that
count.  The lemma is unaffected; only the normalizing constant of `g` changes, and the
constant used here is the correct one. -/
theorem fact23 (i : ℕ) (hi : i < ell) (F : GrVertex ell V → ℝ) (hF : LevelLE i F) :
    LevelLE (i + 1) F := by
  classical
  obtain ⟨f, rfl⟩ := hF
  set c : ℝ := (2 : ℝ) ^ (ell - i) - 1 with hc
  have hcpos : 0 < c := by
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (ell - i) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_one] at h2
    rw [hc]; linarith
  refine ⟨fun M => c⁻¹ * ∑ Li ∈ subVertices i M, f Li, funext fun L => ?_⟩
  show (∑ Li ∈ subVertices i L, f Li)
      = ∑ M ∈ subVertices (i + 1) L, c⁻¹ * ∑ Li ∈ subVertices i M, f Li
  rw [← Finset.mul_sum]
  -- Double count over the pairs `L_i ⊆ L_{i+1} ⊆ L`.
  have hswap : ∑ M ∈ subVertices (i + 1) L, ∑ Li ∈ subVertices i M, f Li
      = ∑ Li ∈ subVertices i L,
          ∑ _M ∈ grSlice (i + 1) (Li : Submodule F2 V) (L : Submodule F2 V), f Li := by
    refine Finset.sum_comm' ?_
    intro M Li
    simp only [mem_subVertices, mem_grSlice]
    constructor
    · rintro ⟨hML, hLiM⟩
      exact ⟨⟨hLiM, hML⟩, le_trans hLiM hML⟩
    · rintro ⟨⟨hLiM, hML⟩, -⟩
      exact ⟨hML, hLiM⟩
  rw [hswap]
  have hconst : ∀ Li ∈ subVertices i L,
      ∑ _M ∈ grSlice (i + 1) (Li : Submodule F2 V) (L : Submodule F2 V), f Li = c * f Li := by
    intro Li hLi
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hn := card_interval_succ L Li (mem_subVertices.mp hLi)
    have hcast : ((grSlice (i + 1) (Li : Submodule F2 V) (L : Submodule F2 V)).card : ℝ) + 1
        = (2 : ℝ) ^ (ell - i) := by exact_mod_cast congrArg (Nat.cast (R := ℝ)) hn
    rw [hc]; linarith
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ hcpos.ne', one_mul]

/-- Monotonicity of `J_{≤·}`, the iterated form of Fact 2.3. -/
theorem levelLE_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ell) (F : GrVertex ell V → ℝ)
    (hF : LevelLE i F) : LevelLE j F := by
  induction j with
  | zero => simpa [Nat.le_zero.mp hij] using hF
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact fact23 j (by omega) F (ih (by omega) (by omega))
    · have : i = j + 1 := by omega
      simpa [this] using hF

/-! ## `J_{≤i}` and `J_{=i}` as submodules

Theorem 2.16's dimension claim needs the level spaces as `Submodule ℝ`s, not just
predicates.  Both conditions are linear in `F`, so this costs nothing.
-/

/-- `J_{≤i}` as a submodule of the real functions on `G(V, ℓ)`. -/
def levelLESubmodule (ell i : ℕ) : Submodule ℝ (GrVertex ell V → ℝ) where
  carrier := {F | LevelLE i F}
  add_mem' := by
    rintro F G ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨fun Li => f Li + g Li, funext fun L => ?_⟩
    simp only [levelLift, Pi.add_apply]
    exact Finset.sum_add_distrib.symm
  zero_mem' := ⟨fun _ => (0 : ℝ), funext fun L => by simp [levelLift]⟩
  smul_mem' := by
    rintro c F ⟨f, rfl⟩
    refine ⟨fun Li => c * f Li, funext fun L => ?_⟩
    simp only [levelLift, Pi.smul_apply, smul_eq_mul]
    exact Finset.mul_sum _ _ _

@[simp] theorem mem_levelLESubmodule {i : ℕ} {F : GrVertex ell V → ℝ} :
    F ∈ levelLESubmodule ell i ↔ LevelLE i F := Iff.rfl

/-- `J_{=i}` as a submodule. -/
def levelEqSubmodule (ell i : ℕ) : Submodule ℝ (GrVertex ell V → ℝ) where
  carrier := {F | LevelEq i F}
  add_mem' := by
    intro F G hF hG
    refine ⟨(levelLESubmodule ell i).add_mem hF.1 hG.1, fun j hj H hH => ?_⟩
    have h : ⟪(F + G : GrVertex ell V → ℝ), H⟫ = ⟪F, H⟫ + ⟪G, H⟫ := grInner_add_left F G H
    rw [h, hF.2 j hj H hH, hG.2 j hj H hH, add_zero]
  zero_mem' :=
    ⟨(levelLESubmodule ell i).zero_mem, fun _ _ _ _ => by simp [grInner, Probability.avg]⟩
  smul_mem' := by
    intro c F hF
    refine ⟨(levelLESubmodule ell i).smul_mem c hF.1, fun j hj H hH => ?_⟩
    have h : ⟪(c • F : GrVertex ell V → ℝ), H⟫ = c * ⟪F, H⟫ := grInner_smul_left c F H
    rw [h, hF.2 j hj H hH, mul_zero]

@[simp] theorem mem_levelEqSubmodule {i : ℕ} {F : GrVertex ell V → ℝ} :
    F ∈ levelEqSubmodule ell i ↔ LevelEq i F := Iff.rfl

/-! ## Fourth powers of level lifts

`∑_L (∑_{L_i ⊆ L} g)⁴` opens over quadruples of `i`-spaces, each weighted by the number of
`L` above their joint span.  §5.2's equation (4) and §7.5's Theorem 7.17 both start here;
`Level2Main.sum_levelLift_pow_four` (in `Grassmann.NonExpanding.Level2.Main`) is the `i = 2`
instance, stated separately there in terms of the quadruple type `Quad V` used in §7.
-/

/-- Quadruples of `i`-dimensional subspaces. -/
abbrev QuadLevel (i : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] : Type u :=
  GrVertex i V × GrVertex i V × GrVertex i V × GrVertex i V

/-- The span of a quadruple of `i`-spaces. -/
def quadLevelSpan {i : ℕ} (q : QuadLevel i V) : Submodule F2 V :=
  ((q.1 : Submodule F2 V) ⊔ (q.2.1 : Submodule F2 V))
    ⊔ ((q.2.2.1 : Submodule F2 V) ⊔ (q.2.2.2 : Submodule F2 V))

/-- The product of `g` over a quadruple. -/
def quadLevelProduct {i : ℕ} (g : GrVertex i V → ℝ) (q : QuadLevel i V) : ℝ :=
  g q.1 * g q.2.1 * g q.2.2.1 * g q.2.2.2

omit [Finite V] in
/-- A quadruple's span sits inside `W` exactly when all four of its members do. -/
theorem quadLevelSpan_le_iff {i : ℕ} {q : QuadLevel i V} {W : Submodule F2 V} :
    quadLevelSpan q ≤ W ↔
      ((q.1 : Submodule F2 V) ≤ W ∧ (q.2.1 : Submodule F2 V) ≤ W)
        ∧ ((q.2.2.1 : Submodule F2 V) ≤ W ∧ (q.2.2.2 : Submodule F2 V) ≤ W) := by
  rw [quadLevelSpan, sup_le_iff, sup_le_iff, sup_le_iff]


omit [Finite V] in
/-- The span of a quadruple of `i`-spaces has dimension at most `4i`. -/
theorem finrank_quadLevelSpan_le [Module.Finite F2 V] {i : ℕ} (q : QuadLevel i V) :
    Module.finrank F2 (quadLevelSpan q) ≤ 4 * i := by
  have hsup : ∀ A B : Submodule F2 V,
      Module.finrank F2 ((A ⊔ B : Submodule F2 V))
        ≤ Module.finrank F2 A + Module.finrank F2 B := by
    intro A B
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    omega
  have h1 := hsup (q.1 : Submodule F2 V) (q.2.1 : Submodule F2 V)
  have h2 := hsup (q.2.2.1 : Submodule F2 V) (q.2.2.2 : Submodule F2 V)
  have h3 := hsup (((q.1 : Submodule F2 V) ⊔ (q.2.1 : Submodule F2 V) : Submodule F2 V))
    (((q.2.2.1 : Submodule F2 V) ⊔ (q.2.2.2 : Submodule F2 V) : Submodule F2 V))
  rw [quadLevelSpan]
  rw [q.1.2, q.2.1.2, q.2.2.1.2, q.2.2.2.2] at *
  omega

open Classical in
/-- The quadruples of `i`-spaces inside `L`. -/
def quadsLevelBelow (i : ℕ) (L : GrVertex ell V) : Finset (QuadLevel i V) :=
  (subVertices i L) ×ˢ (subVertices i L) ×ˢ (subVertices i L) ×ˢ (subVertices i L)

open Boolean
open Classical in
/-- The quadruples below `L` are exactly those whose span is contained in `L`. -/
theorem mem_quadsLevelBelow {i : ℕ} {q : QuadLevel i V} {L : GrVertex ell V} :
    q ∈ quadsLevelBelow i L ↔ quadLevelSpan q ≤ (L : Submodule F2 V) := by
  rw [quadsLevelBelow, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    mem_subVertices, mem_subVertices, mem_subVertices, mem_subVertices,
    quadLevelSpan_le_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- Expanding a fourth power of a sum into the quadruple sum over the index set.  This is
the step that turns `‖·‖₄⁴` into a sum over `QuadLevel`. -/
theorem sum_pow_four_of_finset {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ K ∈ s, g K) ^ 4
      = ∑ K ∈ s, ∑ M ∈ s, ∑ P ∈ s, ∑ Q ∈ s, g K * g M * g P * g Q := by
  calc (∑ K ∈ s, g K) ^ 4
      = (∑ K ∈ s, g K) * (∑ M ∈ s, g M) * ((∑ P ∈ s, g P) * (∑ Q ∈ s, g Q)) := by ring
    _ = ∑ K ∈ s, ∑ M ∈ s, ∑ P ∈ s, ∑ Q ∈ s, g K * g M * g P * g Q := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun M _ =>
          Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring

open Classical in
/-- **The fourth-moment expansion.**  `∑_L (∑_{L_i ⊆ L} g)⁴` is the sum over quadruples of
`i`-spaces of `g`'s product, weighted by the number of `ℓ`-spaces above their span. -/
theorem sum_levelLift_pow_four_level [Fintype V] {i : ℕ} (g : GrVertex i V → ℝ) :
    ∑ L : GrVertex ell V, levelLift i ell g L ^ 4
      = ∑ q : QuadLevel i V, quadLevelProduct g q
          * ((grSlice ell (quadLevelSpan q) ⊤).card : ℝ) := by
  classical
  have hstep1 : ∀ L : GrVertex ell V,
      levelLift i ell g L ^ 4 = ∑ q ∈ quadsLevelBelow i L, quadLevelProduct g q := by
    intro L
    rw [levelLift, sum_pow_four_of_finset, quadsLevelBelow]
    simp only [Finset.sum_product]
    rfl
  rw [Finset.sum_congr rfl fun L _ => hstep1 L]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset (GrVertex ell V)))
    (t := fun L : GrVertex ell V => quadsLevelBelow i L)
    (t' := (Finset.univ : Finset (QuadLevel i V)))
    (s' := fun q : QuadLevel i V => grSlice ell (quadLevelSpan q) ⊤)
    (f := fun (_ : GrVertex ell V) (q : QuadLevel i V) => quadLevelProduct g q)
    (fun L q => by
      rw [mem_quadsLevelBelow, mem_grSlice]
      exact ⟨fun h => ⟨⟨h.2, le_top⟩, Finset.mem_univ _⟩,
        fun h => ⟨Finset.mem_univ _, h.1.1⟩⟩)]
  exact Finset.sum_congr rfl fun q _ => by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Levels

/-! ## Definition 2.5: the level components `F_{=i}`

`F_{=i}` is the orthogonal projection of `F` onto `J_{=i}`, and (for `i ≤ ℓ-1`) `f_{=i}` is
the function on `[V choose i]` that lifts to it.
-/

section Components

variable [Finite V]

/-- **TR17-094 Definition 2.5**.  `Fi` is the projection of `F` onto `J_{=i}`:
it lies in `J_{=i}` and `F - Fi` is orthogonal to `J_{=i}`. -/
def IsLevelComponent (i : ℕ) (F Fi : GrVertex ell V → ℝ) : Prop :=
  LevelEq i Fi ∧ ∀ G : GrVertex ell V → ℝ, LevelEq i G → ⟪fun L => F L - Fi L, G⟫ = 0

/-! ### The inner product as a bilinear form

Definition 2.5 asks for the orthogonal projection onto `J_{=i}`.  Rather than install an
`InnerProductSpace` structure on `GrVertex ell V → ℝ` (whose `Pi` norm is the wrong one),
we present `⟪·,·⟫` as a `LinearMap.BilinForm ℝ` and use Mathlib's orthogonal-complement
theory for reflexive forms whose restriction to a subspace is nondegenerate.  That is
enough, and it is exactly what positive definiteness (`grNormSq_eq_zero_iff`) supplies.
-/

/-- The inner product `⟪F, G⟫ = E_L[F[L] G[L]]` of §2.1 as a bilinear form. -/
def grBilin (ell : ℕ) : LinearMap.BilinForm ℝ (GrVertex ell V → ℝ) :=
  LinearMap.mk₂ ℝ (fun F G => ⟪F, G⟫)
    (fun F₁ F₂ G => grInner_add_left F₁ F₂ G)
    (fun c F G => grInner_smul_left c F G)
    (fun F G₁ G₂ => grInner_add_right F G₁ G₂)
    (fun c F G => grInner_smul_right c F G)

@[simp] theorem grBilin_apply (F G : GrVertex ell V → ℝ) :
    grBilin ell F G = ⟪F, G⟫ := rfl

/-- The bilinear form is reflexive, since the inner product is symmetric.  Mathlib's
orthogonal-complement API asks for this. -/
theorem grBilin_isRefl : (grBilin (V := V) ell).IsRefl := by
  intro F G h
  rw [grBilin_apply] at h ⊢
  rw [grInner_comm]
  exact h

/-- The restriction of `⟪·,·⟫` to any subspace is nondegenerate, by positive definiteness. -/
theorem grBilin_restrict_nondegenerate (W : Submodule ℝ (GrVertex ell V → ℝ)) :
    ((grBilin (V := V) ell).restrict W).Nondegenerate := by
  have key : ∀ x : W, (∀ y : W, ((grBilin (V := V) ell).restrict W) x y = 0) → x = 0 := by
    intro x hx
    have hself : ⟪(x : GrVertex ell V → ℝ), (x : GrVertex ell V → ℝ)⟫ = 0 := hx x
    exact Subtype.ext (eq_zero_of_grInner_self_eq_zero hself)
  exact ⟨key, fun y hy => key y fun z => grBilin_isRefl _ _ (hy z)⟩

/-- Membership in the orthogonal complement of `J_{=i}` is exactly the second half of
`IsLevelComponent`. -/
theorem mem_grBilin_orthogonal_iff {i : ℕ} (H : GrVertex ell V → ℝ) :
    H ∈ (grBilin (V := V) ell).orthogonal (levelEqSubmodule ell i) ↔
      ∀ G : GrVertex ell V → ℝ, LevelEq i G → ⟪H, G⟫ = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h G hG
    rw [grInner_comm]
    exact h G hG
  · intro h G hG
    rw [grBilin_apply, grInner_comm]
    exact h G hG

/-- Existence and uniqueness of the level components of Definition 2.5.

This is the orthogonal-decomposition half of Theorem 2.16; it is what makes the
notation `F_{=i}` well posed. -/
theorem exists_levelComponent (i : ℕ) (F : GrVertex ell V → ℝ) :
    ∃! Fi : GrVertex ell V → ℝ, IsLevelComponent i F Fi := by
  classical
  set W := levelEqSubmodule (V := V) ell i with hW
  have hcompl : IsCompl W ((grBilin (V := V) ell).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
      grBilin_isRefl (grBilin_restrict_nondegenerate W)
  obtain ⟨u, v, huv, huniq⟩ := Submodule.existsUnique_add_of_isCompl hcompl F
  refine ⟨(u : GrVertex ell V → ℝ), ⟨u.2, ?_⟩, ?_⟩
  · intro G hG
    have hv : (v : GrVertex ell V → ℝ)
        ∈ (grBilin (V := V) ell).orthogonal W := v.2
    have hsub : (fun L => F L - (u : GrVertex ell V → ℝ) L)
        = (v : GrVertex ell V → ℝ) := by
      funext L
      have := congrArg (fun f : GrVertex ell V → ℝ => f L) huv
      simp only [Pi.add_apply] at this
      linarith [this]
    rw [hsub]
    exact (mem_grBilin_orthogonal_iff _).mp hv G hG
  · rintro Fi ⟨hFi1, hFi2⟩
    have hFiW : Fi ∈ W := hFi1
    have hdiffW : (F - Fi) ∈ (grBilin (V := V) ell).orthogonal W := by
      refine (mem_grBilin_orthogonal_iff _).mpr ?_
      intro G hG
      have := hFi2 G hG
      have hEq : (fun L => F L - Fi L) = (F - Fi : GrVertex ell V → ℝ) := rfl
      rwa [hEq] at this
    have hsum : ((⟨Fi, hFiW⟩ : W) : GrVertex ell V → ℝ)
        + ((⟨F - Fi, hdiffW⟩ : (grBilin (V := V) ell).orthogonal W)
            : GrVertex ell V → ℝ) = F := by
      simp
    exact congrArg Subtype.val (huniq ⟨Fi, hFiW⟩ ⟨F - Fi, hdiffW⟩ hsum).1

/-- **The filtration splits.**  Every `G ∈ J_{≤t}` is a sum `∑_{i ≤ t} w_i` with `w_i ∈ J_{=i}`.

Induction on `t`.  At the step, split `G` along `IsCompl (J_{≤t}) (J_{≤t})^⊥`: the first part
lies in `J_{≤t}`, and the second, being `G` minus it, lies in `J_{≤t+1}` too (Fact 2.3 puts
`J_{≤t}` inside `J_{≤t+1}`), hence in `J_{≤t+1} ∩ (J_{≤t})^⊥ = J_{=t+1}` — again by Fact 2.3,
orthogonality to `J_{≤t}` alone is orthogonality to every lower level.

No hypothesis on `dim V` is needed: this is the orthogonal decomposition of a
finite-dimensional space.  The `k ≥ 7ℓ²+1` of Theorem 2.16 is for its *eigenvalue*
and *dimension* claims, which go through Claim 2.18. -/
theorem exists_levelEq_sum : ∀ {t : ℕ}, t ≤ ell → ∀ G : GrVertex ell V → ℝ, LevelLE t G →
    ∃ w : ℕ → GrVertex ell V → ℝ,
      (∀ i, i ≤ t → LevelEq i (w i)) ∧
      (∀ L, G L = ∑ i ∈ Finset.range (t + 1), w i L) := by
  intro t
  induction t with
  | zero =>
    intro _ G hG
    refine ⟨fun _ => G, fun i hi => ?_, fun L => by simp⟩
    obtain rfl : i = 0 := by omega
    exact ⟨hG, fun j hj => absurd hj (by omega)⟩
  | succ t ih =>
    intro ht G hG
    have htl : t ≤ ell := by omega
    have hcompl : IsCompl (levelLESubmodule (V := V) ell t)
        ((grBilin (V := V) ell).orthogonal (levelLESubmodule ell t)) :=
      LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
        grBilin_isRefl (grBilin_restrict_nondegenerate _)
    obtain ⟨u, v, huv, -⟩ := Submodule.existsUnique_add_of_isCompl hcompl G
    have hu : LevelLE t (u : GrVertex ell V → ℝ) := u.2
    have hvsub : (v : GrVertex ell V → ℝ) = G - (u : GrVertex ell V → ℝ) := by
      rw [← huv]; ring
    -- `v` is a level-`(t+1)` function: it lies in `J_{≤t+1}` and kills `J_{≤t}`.
    have hvLE : LevelLE (t + 1) (v : GrVertex ell V → ℝ) := by
      have hGmem : G ∈ levelLESubmodule (V := V) ell (t + 1) := hG
      have humem : (u : GrVertex ell V → ℝ) ∈ levelLESubmodule (V := V) ell (t + 1) :=
        levelLE_mono (by omega) ht _ hu
      have := (levelLESubmodule (V := V) ell (t + 1)).sub_mem hGmem humem
      rw [hvsub]
      exact this
    have hvEq : LevelEq (t + 1) (v : GrVertex ell V → ℝ) := by
      refine ⟨hvLE, fun j hj H hH => ?_⟩
      have hHmem : H ∈ levelLESubmodule (V := V) ell t :=
        levelLE_mono (by omega) htl H hH
      have hv2 : (v : GrVertex ell V → ℝ)
          ∈ (grBilin (V := V) ell).orthogonal (levelLESubmodule ell t) := v.2
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hv2
      have hzero := hv2 H hHmem
      rw [grBilin_apply] at hzero
      rw [grInner_comm]
      exact hzero
    obtain ⟨w', hw', hsum'⟩ := ih htl (u : GrVertex ell V → ℝ) hu
    classical
    refine ⟨fun i => if i = t + 1 then (v : GrVertex ell V → ℝ) else w' i, fun i hi => ?_,
      fun L => ?_⟩
    · by_cases hit : i = t + 1
      · subst hit
        simpa using hvEq
      · simpa [hit] using hw' i (by omega)
    · rw [Finset.sum_range_succ]
      simp only [reduceIte]
      have hlow : ∑ i ∈ Finset.range (t + 1),
          (if i = t + 1 then (v : GrVertex ell V → ℝ) else w' i) L
          = ∑ i ∈ Finset.range (t + 1), w' i L :=
        Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ t + 1 := by rw [Finset.mem_range] at hi; omega
          simp [hne]
      rw [hlow, ← hsum' L]
      have := congrArg (fun f : GrVertex ell V → ℝ => f L) huv
      simp only [Pi.add_apply] at this
      linarith [this]

/-- **TR17-094 §2.4.1.**  `F_{=0} ≡ μ(F)`. -/
theorem isLevelComponent_zero (F : GrVertex ell V → ℝ) :
    IsLevelComponent 0 F (fun _ => grMu F) := by
  refine ⟨⟨(levelLE_zero_iff _).mpr ⟨grMu F, rfl⟩, fun j hj => absurd hj (by omega)⟩, ?_⟩
  rintro G ⟨hG, -⟩
  obtain ⟨c, rfl⟩ := (levelLE_zero_iff G).mp hG
  rw [grInner_const_right]
  have hmu : grMu (fun L => F L - grMu F) = 0 := by
    unfold grMu Probability.avg
    classical
    rw [Finset.sum_sub_distrib]
    by_cases hcard : Fintype.card (GrVertex ell V) = 0
    · have : (Finset.univ : Finset (GrVertex ell V)) = ∅ :=
        Finset.card_eq_zero.mp (by simpa [Finset.card_univ] using hcard)
      simp [this]
    · have hne : ((Fintype.card (GrVertex ell V) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hcard
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
  rw [hmu, mul_zero]

end Components

end Grassmann.NonExpanding
