import Grassmann.Counting.Containment
import UniqueGames.DKKMS.Reduction.Normalization

/-!
# Two-stage flag sampling has a uniform top

In Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1 Games Conjecture?*,
the proof of the list size bound for maximal pairs (Section 3.4) samples `(L, L')` by first
drawing a `(2ℓ-b)`-space `R` and then drawing `L, L' ⊆ R` independently.  The paper allows an
exceptional probability `2^{-Ω(b)}` in the assertion `dim(L ∩ L') = b` and describes the pair
distribution as approximately the intended one.

The agreement test `agrT` samples in the other order: a uniform `b`-space `L''` first, then two
independent `ℓ`-spaces containing it.  This gives the exact inclusion `L'' ≤ L ∩ L'`, hence
`b ≤ dim(L ∩ L')`; the intersection can have larger dimension.  Conditional independence given
`L''` is exact, and the lower bound on the consistency probability in that proof applies to this
sampling without an approximation error from the intersection dimension.

This rests on the fact proved here (`avgOn_zoom_flag`): drawing `L''` uniformly and then
`L ⊇ L''` uniformly gives a uniform `L`.  The reason is a double count over the incidence

    { (L'', L) : L'' ≤ L ≤ W,  dim L'' = b,  dim L = ℓ } ,

whose two row-sums are constant: every `L''` lies below `[dim W - b choose ℓ - b]₂` spaces `L`,
and every `L` lies above `[ℓ choose b]₂` spaces `L''`.  Neither constant is needed explicitly:
`avgOn_zoom_flag` derives the normalization from the incidence identity `sum_zoom_flag`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open scoped BigOperators
open Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-! ## The incidence identity -/

/-- **The double count.**  Summing over `L'' ≤ W` of dimension `b` and then over `L` between
`L''` and `W` counts every `L` exactly `[ℓ choose b]₂` times — once per `b`-subspace of `L`. -/
theorem sum_zoom_flag (W : Submodule F2 V) (b ell : ℕ) (f : GrVertex ell V → ℝ) :
    ∑ Lp ∈ zoom b (⊥ : Submodule F2 V) W, ∑ L ∈ zoom ell (Lp : Submodule F2 V) W, f L
      = grCard ell b * ∑ L ∈ zoom ell (⊥ : Submodule F2 V) W, f L := by
  classical
  have hswap : ∀ (Lp : GrVertex b V) (L : GrVertex ell V),
      (Lp ∈ zoom b (⊥ : Submodule F2 V) W ∧ L ∈ zoom ell (Lp : Submodule F2 V) W)
        ↔ (Lp ∈ zoom b (⊥ : Submodule F2 V) (L : Submodule F2 V)
            ∧ L ∈ zoom ell (⊥ : Submodule F2 V) W) := by
    intro Lp L
    simp only [mem_zoom, bot_le, true_and]
    constructor
    · rintro ⟨-, hpL, hLW⟩
      exact ⟨hpL, hLW⟩
    · rintro ⟨hpL, hLW⟩
      exact ⟨le_trans hpL hLW, hpL, hLW⟩
  rw [Finset.sum_comm' hswap]
  -- the inner sum is constant: each `L` has `[ℓ choose b]₂` subspaces of dimension `b`
  have hrow : ∀ L ∈ zoom ell (⊥ : Submodule F2 V) W,
      ∑ _Lp ∈ zoom b (⊥ : Submodule F2 V) (L : Submodule F2 V), f L = grCard ell b * f L := by
    intro L _
    rw [Finset.sum_const, nsmul_eq_mul, card_zoom_bot, L.2]
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]

open Boolean Grassmann
open Classical in
/-- **The normalization of one fixed flag fiber.**  For `Q ≤ W`, the chance that a uniform
`ell`-space contains this particular `q`-space is `grCard ell q` times the chance of drawing
`Q` uniformly from `Gr(W,q)`.  Denominators are cleared in the displayed equality. -/
theorem card_zoom_bot_mul_card_zoom {W Q : Submodule F2 V} {q ell : ℕ}
    (hQW : Q ≤ W) (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell) :
    ((zoom q (⊥ : Submodule F2 V) W).card : ℝ) * (zoom ell Q W).card
      = grCard ell q * (zoom ell (⊥ : Submodule F2 V) W).card := by
  classical
  set B := (zoom ell Q W).card with hB
  have hinner : ∀ Q' ∈ zoom q (⊥ : Submodule F2 V) W,
      (zoom ell (Q' : Submodule F2 V) W).card = B := by
    intro Q' hQ'
    rw [hB, card_zoom_eq_grCard (mem_zoom.1 hQ').2 Q'.2 hq,
      card_zoom_eq_grCard hQW hQ hq]
  have h := sum_zoom_flag W q ell (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Finset.sum_congr rfl (fun Q' hQ' => by rw [hinner Q' hQ']),
    Finset.sum_const, nsmul_eq_mul] at h
  simpa [hB] using h

/-! ## The averaging form -/

/-- **Two-stage sampling of a flag has a uniform top.**  Averaging `f` over a uniform `b`-space
`L'' ≤ W` and then over a uniform `ℓ`-space between `L''` and `W` is averaging `f` over a
uniform `ℓ`-space of `W`.

The normalizing constants are not computed: they are forced by `sum_zoom_flag` applied to the
constant function, which is why the hypotheses are only the dimension constraints that make all
three windows nonempty. -/
theorem avgOn_zoom_flag {W : Submodule F2 V} {b ell : ℕ} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (f : GrVertex ell V → ℝ) :
    Probability.avgOn (zoom b (⊥ : Submodule F2 V) W)
        (fun Lp => Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) f)
      = Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W) f := by
  classical
  set A := (zoom b (⊥ : Submodule F2 V) W).card with hA
  set C := (zoom ell (⊥ : Submodule F2 V) W).card with hC
  set B := grCard (Module.finrank F2 W - b) (ell - b) with hB
  -- every inner window has the same size
  have hinner : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      (zoom ell (Lp : Submodule F2 V) W).card = B := by
    intro Lp hLp
    exact card_zoom_eq_grCard (mem_zoom.1 hLp).2 Lp.2 hb
  -- the three windows are nonempty
  have hApos : 0 < A := Finset.card_pos.2
    (zoom_nonempty bot_le (by simp) (le_trans hb hW))
  have hCpos : 0 < C := Finset.card_pos.2 (zoom_nonempty bot_le (by simp) hW)
  obtain ⟨Lp₀, hLp₀⟩ : (zoom b (⊥ : Submodule F2 V) W).Nonempty := Finset.card_pos.1 hApos
  have hBpos : 0 < B := by
    rw [← hinner Lp₀ hLp₀]
    exact Finset.card_pos.2 (zoom_nonempty (mem_zoom.1 hLp₀).2 (le_of_eq Lp₀.2 |>.trans hb) hW)
  -- the incidence identity at `f = 1` fixes the normalization
  have hnorm : (A : ℝ) * B = grCard ell b * C := by
    have h := sum_zoom_flag W b ell (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [Finset.sum_congr rfl (fun Lp hLp => by rw [hinner Lp hLp]), Finset.sum_const,
      nsmul_eq_mul] at h
    exact_mod_cast h
  have hAR : (0 : ℝ) < A := by exact_mod_cast hApos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hCR : (0 : ℝ) < C := by exact_mod_cast hCpos
  -- replace each inner average by its explicit quotient, then double count
  have hstep : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) f
        = (∑ L ∈ zoom ell (Lp : Submodule F2 V) W, f L) / B := by
    intro Lp hLp
    have hc : (zoom ell (Lp : Submodule F2 V) W).card = B := hinner Lp hLp
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hc]; omega), hc]
  rw [avgOn_congr _ hstep]
  unfold Probability.avgOn
  rw [dite_eq_right (by omega : A ≠ 0), dite_eq_right (by omega : C ≠ 0),
    ← Finset.sum_div, sum_zoom_flag W b ell f, div_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(∑ L ∈ zoom ell (⊥ : Submodule F2 V) W, f L)) * hnorm

end UniqueGames.DKKMS
