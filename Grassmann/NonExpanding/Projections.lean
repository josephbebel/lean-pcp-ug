import Grassmann.NonExpanding.Levels

/-!
# Explicit level projections on the Grassmann graph (§2.4)

This file formalizes §2.4 of Dinur, Khot, Kindler, Minzer and Safra, *On Non-Optimally Expanding
Sets in Grassmann Graphs* (ECCC TR17-094). Section 2.4.1 gives the two exact projections that can
be written down:

* `F_{=0} ≡ μ(F)`;
* `F_{=1}[L] = ∑_{x ∈ L \ {0}} f_1(x)` with
  `f_1(x) = ((2^k - 2)/(2^k - 2^ℓ)) (μ_{Span(x),in}(F) - μ(F))` (Lemma 2.22, `lemma222`).

Section 2.4.2 replaces the higher exact projections, which the paper calls
"difficult to work with", by the approximate ones `f_{≈i}` (Definition 2.23, `fApprox`) and
`F_{≈i}` (Definition 2.24, `FApprox`).  These are explicit and are what §5–§7 work with;
Theorem 2.25 (in `Grassmann.NonExpanding.ApproxProjections`) bounds the error. The file ends
with Claim 2.26 (`claim226`, `claim226_lift`), which compares `f_{=1}` with `f_{≈1}`.

`‖·‖_∞` bounds are stated as explicit hypotheses `∀ L, |F L| ≤ M` rather than through a
sup-norm definition, so that no nonemptiness side condition appears in the statements.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section ExactProjections

variable [Finite V]

/-- **TR17-094 Lemma 2.22.**  `f_1(x) = ((2^k - 2)/(2^k - 2^ℓ)) (μ_{Span(x),in}(F) - μ(F))`,
written on `[V choose 1]` under the identification `x ↦ Span{x}` of §2.1. -/
def fOne (ell : ℕ) (F : GrVertex ell V → ℝ) (L1 : GrVertex 1 V) : ℝ :=
  (((2 : ℝ) ^ (Module.finrank F2 V) - 2) / ((2 : ℝ) ^ (Module.finrank F2 V) - 2 ^ ell))
    * (zoomIn ell (L1 : Submodule F2 V) F - grMu F)

/-! ### Lemma 2.22

The proof rests on two facts and one arithmetic identity.

* `sum_fOne_eq_zero` — `∑_{L₁} f₁(L₁) = 0`, which is Claim 2.7 at `Q = ⊥, q' = 1`:
  averaging `μ_{L₁,in}(F)` over all lines returns `μ(F)`.
* `card_grSlice_above_line` / `card_grSlice_above_plane` — the two containment counts
  `s = [k-1, ℓ-1]` and `t = [k-2, ℓ-2]`, the second because two distinct lines span a plane.
* `zoomIn_levelLift_fOne` — `μ_{L₁,in}(F_{=1}) = (s - t)/s · f₁(L₁)`, and `(s-t)/s · c = 1`
  for `c = (2^k-2)/(2^k-2^ℓ)`, so `μ_{L₁,in}(F_{=1}) = μ_{L₁,in}(F) - μ(F)`.

The last of these is the whole point: `F - F_{=1}` has *constant* zoom-ins, so it is
orthogonal to every mean-zero lift, i.e. to all of `J_{=1}`.

`ℓ = 1` is degenerate — there is no room for a plane inside `L` — and is handled directly:
there `F_{=1} = F - μ(F)`. -/

/-- Two distinct lines span a plane. -/
theorem finrank_sup_of_ne_one {L1 M : GrVertex 1 V} (h : L1 ≠ M) :
    Module.finrank F2
        (((L1 : Submodule F2 V) ⊔ (M : Submodule F2 V) : Submodule F2 V)) = 2 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (L1 : Submodule F2 V) (M : Submodule F2 V)
  rw [L1.2, M.2] at hsum
  have hle : Module.finrank F2
      (((L1 : Submodule F2 V) ⊓ (M : Submodule F2 V) : Submodule F2 V))
      ≤ Module.finrank F2 (L1 : Submodule F2 V) := Submodule.finrank_mono inf_le_left
  rw [L1.2] at hle
  rcases Nat.lt_or_ge (Module.finrank F2
    (((L1 : Submodule F2 V) ⊓ (M : Submodule F2 V) : Submodule F2 V))) 1 with hlt | hge
  · omega
  · exfalso
    have h1 : ((L1 : Submodule F2 V) ⊓ (M : Submodule F2 V) : Submodule F2 V)
        = (L1 : Submodule F2 V) :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [L1.2]; omega)
    exact h (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
      (h1 ▸ (inf_le_right : ((L1 : Submodule F2 V) ⊓ (M : Submodule F2 V) : Submodule F2 V)
        ≤ (M : Submodule F2 V)))
      (by rw [L1.2, M.2])))

/-- `#{L ⊇ L₁} = [k-1, ℓ-1]` for a line `L₁`. -/
theorem card_grSlice_above_line (hell : 0 < ell) (L1 : GrVertex 1 V) :
    (grSlice ell (L1 : Submodule F2 V) ⊤).card
      = gauss2 (Module.finrank F2 V - 1) (ell - 1) := by
  have h := card_grSlice_eq_gauss2 (le_top : (L1 : Submodule F2 V) ≤ ⊤) (t := ell)
    (by rw [L1.2]; omega)
  rwa [finrank_top, L1.2] at h

/-- `#{L ⊇ L₁ ⊔ M} = [k-2, ℓ-2]` for distinct lines `L₁ ≠ M`, provided `ℓ ≥ 2`. -/
theorem card_grSlice_above_plane (hell : 2 ≤ ell) {L1 M : GrVertex 1 V} (h : L1 ≠ M) :
    (grSlice ell ((L1 : Submodule F2 V) ⊔ (M : Submodule F2 V)) ⊤).card
      = gauss2 (Module.finrank F2 V - 2) (ell - 2) := by
  have hd := finrank_sup_of_ne_one h
  have hc := card_grSlice_eq_gauss2
    (le_top : (L1 : Submodule F2 V) ⊔ (M : Submodule F2 V) ≤ ⊤) (t := ell) (by omega)
  rwa [finrank_top, hd] at hc

open Boolean
open Classical in
/-- The `L`s above `L₁` that also contain `M` are the `L`s above `L₁ ⊔ M`. -/
theorem grSlice_filter_above (L1 M : GrVertex 1 V) :
    (grSlice ell (L1 : Submodule F2 V) ⊤).filter
        (fun L : GrVertex ell V => (M : Submodule F2 V) ≤ (L : Submodule F2 V))
      = grSlice ell ((L1 : Submodule F2 V) ⊔ (M : Submodule F2 V) : Submodule F2 V) ⊤ := by
  classical
  ext L
  rw [Finset.mem_filter, mem_grSlice, mem_grSlice]
  exact ⟨fun h => ⟨sup_le h.1.1 h.2, le_top⟩,
    fun h => ⟨⟨le_trans le_sup_left h.1, le_top⟩, le_trans le_sup_right h.1⟩⟩

/-- **Proof of TR17-094 Lemma 2.22.**  `∑_{L₁} (μ_{L₁,in}(F) - μ(F)) = 0`.

Claim 2.7 at `Q = ⊥`, `q' = 1` says the average of `μ_{L₁,in}(F)` over all lines is
`μ_{⊥,in}(F) = μ(F)`.  This is the mean-zero fact both `f₁` (Lemma 2.22) and `f_{≈1}`
(Lemma 4.2) rest on. -/
theorem sum_zoomIn_sub_grMu_eq_zero (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    ∑ L1 : GrVertex 1 V, (zoomIn ell (L1 : Submodule F2 V) F - grMu F) = 0 := by
  classical
  have hslice : grSlice 1 (⊥ : Submodule F2 V) ⊤ = (Finset.univ : Finset (GrVertex 1 V)) :=
    grSlice_bot_top
  have hne : (Finset.univ : Finset (GrVertex 1 V)).Nonempty := by
    rw [← hslice, ← Finset.card_pos]
    have h := card_grSlice_eq_gauss2 (le_top : (⊥ : Submodule F2 V) ≤ ⊤) (t := 1)
      (by simp)
    rw [finrank_top, show Module.finrank F2 (⊥ : Submodule F2 V) = 0 from by simp] at h
    rw [h]
    exact gauss2_pos (by omega)
  have hc27 := claim27 (V := V) (ell := ell) 1 ⊥ F (by simp) (by omega)
  have hbot : zoomIn ell (⊥ : Submodule F2 V) F = grMu F := zoomAvg_bot_top F
  rw [hslice, hbot, Probability.avgOn,
    dite_eq_right (Finset.card_ne_zero.mpr hne), div_eq_iff (Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero.mpr hne))] at hc27
  rw [Finset.sum_sub_distrib, hc27, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Proof of TR17-094 Lemma 2.22.**  `∑_{L₁} f₁(L₁) = 0`: `f₁` is a scalar multiple of
`μ_{L₁,in}(F) - μ(F)`. -/
theorem sum_fOne_eq_zero (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    ∑ L1 : GrVertex 1 V, fOne ell F L1 = 0 := by
  classical
  set c : ℝ := ((2 : ℝ) ^ (Module.finrank F2 V) - 2)
    / ((2 : ℝ) ^ (Module.finrank F2 V) - 2 ^ ell) with hcdef
  calc ∑ L1 : GrVertex 1 V, fOne ell F L1
      = ∑ L1 : GrVertex 1 V, c * (zoomIn ell (L1 : Submodule F2 V) F - grMu F) :=
        Finset.sum_congr rfl fun _ _ => rfl
    _ = c * ∑ L1 : GrVertex 1 V, (zoomIn ell (L1 : Submodule F2 V) F - grMu F) := by
        rw [← Finset.mul_sum]
    _ = 0 := by rw [sum_zoomIn_sub_grMu_eq_zero hell hk F, mul_zero]




open Boolean
open Classical in
/-- **Proof of TR17-094 Lemma 2.22.**  For any mean-zero `g`,
`∑_{L ⊇ L₁} (∑_{M ⊆ L} g(M)) = (s - t)·g(L₁)` with `s = [k-1, ℓ-1]` and `t = [k-2, ℓ-2]`:
the term `M = L₁` is counted `s` times and each of the others `t` times, so
`∑_{M ≠ L₁} g(M) = -g(L₁)` collapses the sum.

At `g = f₁` this says `μ_{L₁,in}(F_{=1}) = ((s - t)/s) · f₁(L₁)`, which is what Lemma 2.22
needs; §5.1 uses it at a general `g` to compute `‖F_{=1}‖₂²`. -/
theorem sum_grSlice_levelLift_of_sum_eq_zero (hell : 2 ≤ ell)
    (g : GrVertex 1 V → ℝ) (hzero : ∑ M : GrVertex 1 V, g M = 0) (L1 : GrVertex 1 V) :
    ∑ L ∈ grSlice ell (L1 : Submodule F2 V) ⊤, levelLift 1 ell g L
      = ((gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
          - (gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)) * g L1 := by
  classical
  set s : ℕ := gauss2 (Module.finrank F2 V - 1) (ell - 1) with hs
  set t : ℕ := gauss2 (Module.finrank F2 V - 2) (ell - 2) with ht
  -- Swap the two sums: each `M` is counted once per `L ⊇ L₁ ⊔ M`.
  have hswap : ∑ L ∈ grSlice ell (L1 : Submodule F2 V) ⊤, levelLift 1 ell (g) L
      = ∑ M : GrVertex 1 V, g M
          * ((grSlice ell ((L1 : Submodule F2 V) ⊔ (M : Submodule F2 V)) ⊤).card : ℝ) := by
    have hL : ∀ L : GrVertex ell V, levelLift 1 ell (g) L
        = ∑ M : GrVertex 1 V,
            if (M : Submodule F2 V) ≤ (L : Submodule F2 V) then g M else 0 := by
      intro L
      rw [levelLift, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext M
      rw [mem_subVertices, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl fun L _ => hL L, Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, grSlice_filter_above, nsmul_eq_mul, mul_comm]
  rw [hswap]
  -- Split off `M = L₁` and use `∑_M f₁(M) = 0`.
  have hM : ∀ M : GrVertex 1 V, M ≠ L1 →
      g M * ((grSlice ell ((L1 : Submodule F2 V) ⊔ (M : Submodule F2 V)) ⊤).card : ℝ)
        = g M * (t : ℝ) := by
    intro M hM
    rw [card_grSlice_above_plane hell (Ne.symm hM)]
  have hself : g L1
      * ((grSlice ell ((L1 : Submodule F2 V) ⊔ (L1 : Submodule F2 V)) ⊤).card : ℝ)
      = g L1 * (s : ℝ) := by
    rw [sup_idem, card_grSlice_above_line (by omega) L1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ L1),
    Finset.sum_congr rfl (fun M hM' => hM M (Finset.mem_erase.mp hM').1), hself,
    ← Finset.sum_mul]
  have herase : ∑ M ∈ Finset.univ.erase L1, g M = -g L1 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (GrVertex 1 V))
      (g) (Finset.mem_univ L1)
    rw [hzero] at h
    linarith
  rw [herase]
  ring





/-- **Proof of TR17-094 Lemma 2.22.**  `μ_{L₁,in}(F_{=1}) = ((s - t)/s) · f₁(L₁)`: the
mean-zero case of `sum_grSlice_levelLift_of_sum_eq_zero` at `g = f₁`. -/
theorem sum_grSlice_levelLift_fOne (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (L1 : GrVertex 1 V) :
    ∑ L ∈ grSlice ell (L1 : Submodule F2 V) ⊤, levelLift 1 ell (fOne ell F) L
      = ((gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
          - (gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℝ)) * fOne ell F L1 :=
  sum_grSlice_levelLift_of_sum_eq_zero hell (fOne ell F)
    (sum_fOne_eq_zero (by omega) hk F) L1




/-- The arithmetic behind Lemma 2.22: `(s - t) · c = s` for `s = [k-1, ℓ-1]`,
`t = [k-2, ℓ-2]` and `c = (2^k - 2)/(2^k - 2^ℓ)`.

The incidence recursion gives `s(2^{ℓ-1} - 1) = (2^{k-1} - 1) t`, whence
`s - t = s(2^{k-1} - 2^{ℓ-1})/(2^{k-1} - 1)`; and `c` is the reciprocal of that factor. -/
theorem fOne_coeff_cancel {k ell : ℕ} (hell : 2 ≤ ell) (hk : ell < k) :
    ((gauss2 (k - 1) (ell - 1) : ℝ) - (gauss2 (k - 2) (ell - 2) : ℝ))
        * (((2 : ℝ) ^ k - 2) / ((2 : ℝ) ^ k - 2 ^ ell))
      = (gauss2 (k - 1) (ell - 1) : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a, k = a + 2 := ⟨k - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ell = b + 2 := ⟨ell - 2, by omega⟩
  subst ha
  subst hb
  simp only [show a + 2 - 1 = a + 1 from by omega, show a + 2 - 2 = a from by omega,
    show b + 2 - 1 = b + 1 from by omega, show b + 2 - 2 = b from by omega]
  -- `[a+1, b+1](2^{b+1} - 1) = (2^{a+1} - 1)[a b]`.
  have hrec : (gauss2 (a + 1) (b + 1) : ℝ) * ((2 : ℝ) ^ (b + 1) - 1)
      = ((2 : ℝ) ^ (a + 1) - 1) * (gauss2 a b : ℝ) := by
    have h := gauss2_mul_pow_sub_one a b
    have h1 : (1 : ℕ) ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
    have h2 : (1 : ℕ) ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have hc : ((gauss2 (a + 1) (b + 1) * (2 ^ (b + 1) - 1) : ℕ) : ℝ)
        = (((2 ^ (a + 1) - 1) * gauss2 a b : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hc
    linarith
  have hpow : (2 : ℝ) ^ (a + 2) = 2 * (2 : ℝ) ^ (a + 1) := by rw [pow_succ]; ring
  have hpowb : (2 : ℝ) ^ (b + 2) = 2 * (2 : ℝ) ^ (b + 1) := by rw [pow_succ]; ring
  have hab : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ (a + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hb1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b + 1) := one_le_pow₀ (by norm_num)
  have hlt : (2 : ℝ) ^ (b + 1) < (2 : ℝ) ^ (a + 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hden : ((2 : ℝ) ^ (a + 2) - 2 ^ (b + 2)) ≠ 0 := by
    rw [hpow, hpowb]; intro hcon; nlinarith
  have hd1 : ((2 : ℝ) ^ (a + 1) - 1) ≠ 0 := by nlinarith
  field_simp
  rw [hpow, hpowb]
  nlinarith [hrec, hd1]




open Boolean
open Classical in
/-- `∑_L ∑_{L₁ ⊆ L} g(L₁) = [k-1, ℓ-1] · ∑_{L₁} g(L₁)`: each line lies below the same number
of vertices. -/
theorem sum_levelLift_one (hell : 0 < ell) (g : GrVertex 1 V → ℝ) :
    ∑ L : GrVertex ell V, levelLift 1 ell g L
      = (gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ) * ∑ L1 : GrVertex 1 V, g L1 := by
  classical
  have h := sum_mul_levelLift (V := V) (ell := ell) 1 (fun _ => (1 : ℝ)) g
  simp only [one_mul] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L1 _ => ?_
  rw [Finset.sum_const, card_grSlice_above_line hell L1, nsmul_eq_mul, mul_one, mul_comm]

/-- If the lift `∑_{L₁ ⊆ ·} g` has mean zero, then `∑_{L₁} g(L₁) = 0`: every line lies below
the same positive number of vertices. -/
theorem sum_eq_zero_of_grMu_levelLift_eq_zero (hell : 0 < ell)
    (hk : ell < Module.finrank F2 V) {g : GrVertex 1 V → ℝ}
    (h : grMu (levelLift 1 ell g) = 0) : ∑ L1 : GrVertex 1 V, g L1 = 0 := by
  classical
  have hN : 0 < Fintype.card (GrVertex ell V) := by
    have hc : Fintype.card (GrVertex ell V) = gauss2 (Module.finrank F2 V) ell := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [hc]
    exact gauss2_pos (by omega)
  have hs : 0 < gauss2 (Module.finrank F2 V - 1) (ell - 1) := gauss2_pos (by omega)
  rw [grMu, Probability.avg, div_eq_zero_iff] at h
  rcases h with h | h
  · rw [sum_levelLift_one hell g, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd (Nat.cast_eq_zero.mp h) hs.ne'
    · exact h
  · exact absurd (Nat.cast_eq_zero.mp h) hN.ne'

/-- The `ℓ = 1` case of Lemma 2.22, where `f₁`'s coefficient is `1` and `μ_{L,in}(F) = F[L]`:
there `F_{=1} = F - μ(F)` outright. -/
theorem levelLift_fOne_of_ell_eq_one (hk : 1 < Module.finrank F2 V)
    (F : GrVertex 1 V → ℝ) (L : GrVertex 1 V) :
    levelLift 1 1 (fOne 1 F) L = F L - grMu F := by
  classical
  have hslice : grSlice 1 (L : Submodule F2 V) ⊤ = {L} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_grSlice.mpr ⟨le_rfl, le_top⟩, ?_⟩
    intro L' hL'
    exact (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (mem_grSlice.mp hL').1
      (by rw [L.2, L'.2]))).symm
  have hzoom : zoomIn 1 (L : Submodule F2 V) F = F L := by
    rw [zoomIn, zoomAvg, hslice, Probability.avgOn, dite_eq_right (by simp), Finset.sum_singleton]
    simp
  have hcoef : ((2 : ℝ) ^ (Module.finrank F2 V) - 2)
      / ((2 : ℝ) ^ (Module.finrank F2 V) - 2 ^ 1) = 1 := by
    have hden : (2 : ℝ) ^ (Module.finrank F2 V) - 2 ^ 1 ≠ 0 := by
      have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Module.finrank F2 V) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h2 ⊢
      linarith
    rw [div_eq_one_iff_eq hden]
    norm_num
  rw [levelLift, subVertices_self, Finset.sum_singleton, fOne, hzoom, hcoef, one_mul]

open Boolean
open Classical in
/-- The heart of Lemma 2.22: `F - F_{=1}` has *constant* zoom-ins, namely `μ(F)`.

For `ℓ ≥ 2` this is `sum_grSlice_levelLift_fOne` (which evaluates `∑_{L ⊇ L₁} F_{=1}[L]` as
`(s - t)·f₁(L₁)`) together with the cancellation `(s - t)·c = s` of `fOne_coeff_cancel`. -/
theorem sum_grSlice_sub_levelLift (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (L1 : GrVertex 1 V) :
    ∑ L ∈ grSlice ell (L1 : Submodule F2 V) ⊤,
        (F L - levelLift 1 ell (fOne ell F) L)
      = (gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ) * grMu F := by
  classical
  have hF : ∑ L ∈ grSlice ell (L1 : Submodule F2 V) ⊤, F L
      = (gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
          * zoomIn ell (L1 : Submodule F2 V) F := by
    rw [sum_grSlice_top_eq_card_mul_zoomIn, card_grSlice_above_line (by omega) L1]
  have hG := sum_grSlice_levelLift_fOne hell hk F L1
  have hcancel := fOne_coeff_cancel (k := Module.finrank F2 V) (ell := ell) hell hk
  rw [Finset.sum_sub_distrib, hF, hG, fOne, ← mul_assoc, hcancel]
  ring

/-- **TR17-094 Lemma 2.22**.  `f_{=1} = f_1`: the exact level-one projection of
`F` is the lift of `fOne`.

The two halves of Definition 2.5:

* `F_{=1} ∈ J_{=1}` — it is a lift by construction, and `μ(F_{=1}) = 0` because
  `∑_{L₁} f₁(L₁) = 0` (`sum_fOne_eq_zero`);
* `F - F_{=1} ⊥ J_{=1}` — pairing against a lift `∑_{L₁ ⊆ ·} g` regroups as
  `∑_{L₁} g(L₁) · ∑_{L ⊇ L₁}(F - F_{=1})[L]`, and the inner sum is the *constant*
  `[k-1, ℓ-1]·μ(F)` by `sum_grSlice_sub_levelLift`; since `g` has zero sum, the whole thing
  vanishes. -/
theorem lemma222 (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    IsLevelComponent 1 F (levelLift 1 ell (fOne ell F)) := by
  classical
  -- `μ(F_{=1}) = 0`.
  have hmu : grMu (levelLift 1 ell (fOne ell F)) = 0 := by
    rw [grMu, Probability.avg, sum_levelLift_one hell, sum_fOne_eq_zero hell hk F, mul_zero,
      zero_div]
  refine ⟨⟨⟨fOne ell F, rfl⟩, fun j hj H hH => ?_⟩, fun G hG => ?_⟩
  · -- `F_{=1} ⊥ J_{≤0}`: the constants.
    obtain ⟨c, rfl⟩ := (levelLE_zero_iff _).mp (by
      rwa [show j = 0 from by omega] at hH)
    rw [grInner_const_right, hmu, mul_zero]
  · -- `F - F_{=1} ⊥ J_{=1}`.
    obtain ⟨g, rfl⟩ := hG.1
    have hgzero : ∑ L1 : GrVertex 1 V, g L1 = 0 := by
      refine sum_eq_zero_of_grMu_levelLift_eq_zero hell hk ?_
      have h := hG.2 0 (by omega) (fun _ => (1 : ℝ)) ((levelLE_zero_iff _).mpr ⟨1, rfl⟩)
      rwa [grInner_one] at h
    rcases eq_or_lt_of_le (show 1 ≤ ell from hell) with h1 | h1
    · -- `ℓ = 1`: `F - F_{=1}` is the constant `μ(F)`.
      subst_vars
      have hconst : ∀ L : GrVertex 1 V,
          F L - levelLift 1 1 (fOne 1 F) L = grMu F := fun L => by
        rw [levelLift_fOne_of_ell_eq_one hk F L]; ring
      rw [grInner, Probability.avg, Finset.sum_congr rfl (fun L _ => by
          rw [hconst L] : ∀ L ∈ Finset.univ,
            (F L - levelLift 1 1 (fOne 1 F) L) * levelLift 1 1 g L
              = grMu F * levelLift 1 1 g L),
        ← Finset.mul_sum, sum_levelLift_one (by omega) g, hgzero, mul_zero, mul_zero,
        zero_div]
    · -- `ℓ ≥ 2`: the zoom-ins of `F - F_{=1}` are constant.
      rw [grInner, Probability.avg,
        sum_mul_levelLift (V := V) (ell := ell) 1
          (fun L => F L - levelLift 1 ell (fOne ell F) L) g,
        Finset.sum_congr rfl (fun L1 _ => by
          rw [sum_grSlice_sub_levelLift (by omega) hk F L1] :
          ∀ L1 ∈ Finset.univ, g L1 * ∑ L ∈ grSlice ell (L1 : Submodule F2 V) ⊤,
              (F L - levelLift 1 ell (fOne ell F) L)
            = g L1 * ((gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ) * grMu F)),
        ← Finset.sum_mul, hgzero, zero_mul, zero_div]




end ExactProjections

/-! ## Definitions 2.23 and 2.24: the approximate projections -/

section ApproxProjections

variable [Finite V]

/-- **TR17-094 Definition 2.23**.

`f_{≈0}(∅) = μ(F)`, and inductively
`f_{≈i+1}(L_{i+1}) = μ_{L_{i+1},in}(F) - ∑_{j ≤ i} ∑_{L_j ⊆ L_{i+1}} f_{≈j}(L_j)`. -/
def fApprox (ell : ℕ) (F : GrVertex ell V → ℝ) : (i : ℕ) → GrVertex i V → ℝ
  | 0 => fun _ => grMu F
  | (i + 1) => fun Li1 =>
      zoomIn ell (Li1 : Submodule F2 V) F
        - ∑ j ∈ (Finset.range (i + 1)).attach,
            ∑ Lj ∈ subVertices (j : ℕ) Li1, fApprox ell F (j : ℕ) Lj
  decreasing_by exact Finset.mem_range.mp j.2

@[simp] theorem fApprox_zero (F : GrVertex ell V → ℝ) (L0 : GrVertex 0 V) :
    fApprox ell F 0 L0 = grMu F := by
  rw [fApprox]

/-- `f_{≈1}(L_1) = μ_{L_1,in}(F) - μ(F)`.  The inner sum of
Definition 2.23 runs over the single `0`-dimensional subspace of `L_1`, contributing
`f_{≈0} = μ(F)`. -/
theorem fApprox_one (F : GrVertex ell V → ℝ) (L1 : GrVertex 1 V) :
    fApprox ell F 1 L1 = zoomIn ell (L1 : Submodule F2 V) F - grMu F := by
  classical
  rw [fApprox]
  show zoomIn ell (L1 : Submodule F2 V) F
      - ∑ j ∈ (Finset.range 1).attach,
          ∑ Lj ∈ subVertices (j : ℕ) L1, fApprox ell F (j : ℕ) Lj
    = zoomIn ell (L1 : Submodule F2 V) F - grMu F
  congr 1
  rw [Finset.sum_attach (Finset.range 1)
    (fun j => ∑ Lj ∈ subVertices j L1, fApprox ell F j Lj),
    Finset.sum_range_one, subVertices_zero, Finset.sum_singleton, fApprox_zero]

/-- `f_{≈2}(L₂) = (μ_{L₂,in}(F) - μ(F)) - ∑_{L₁ ⊆ L₂}(μ_{L₁,in}(F) - μ(F))`.

Definition 2.23's inner sum runs over `j = 0, 1`; the `j = 0` term is the single `f_{≈0}`,
and the `j = 1` terms are `fApprox_one`.  This is the form Claim 7.9 bounds. -/
theorem fApprox_two (F : GrVertex ell V → ℝ) (L2 : GrVertex 2 V) :
    fApprox ell F 2 L2
      = (zoomIn ell (L2 : Submodule F2 V) F - grMu F)
        - ∑ L1 ∈ subVertices 1 L2, (zoomIn ell (L1 : Submodule F2 V) F - grMu F) := by
  classical
  rw [fApprox]
  show zoomIn ell (L2 : Submodule F2 V) F
      - ∑ j ∈ (Finset.range 2).attach,
          ∑ Lj ∈ subVertices (j : ℕ) L2, fApprox ell F (j : ℕ) Lj
    = (zoomIn ell (L2 : Submodule F2 V) F - grMu F)
        - ∑ L1 ∈ subVertices 1 L2, (zoomIn ell (L1 : Submodule F2 V) F - grMu F)
  rw [Finset.sum_attach (Finset.range 2)
    (fun j => ∑ Lj ∈ subVertices j L2, fApprox ell F j Lj),
    Finset.sum_range_succ, Finset.sum_range_one, subVertices_zero, Finset.sum_singleton,
    fApprox_zero,
    Finset.sum_congr rfl (fun L1 _ => fApprox_one F L1 :
      ∀ L1 ∈ subVertices 1 L2, fApprox ell F 1 L1
        = zoomIn ell (L1 : Submodule F2 V) F - grMu F)]
  ring

/-- **TR17-094 Definition 2.24**.  `F_{≈i}[L] = ∑_{L_i ⊆ L} f_{≈i}(L_i)` for
`i < ℓ`, `F_{≈0} ≡ μ(F)`, and `F_{≈ℓ} = F - ∑_{i<ℓ} F_{≈i}`. -/
def FApprox (ell : ℕ) (F : GrVertex ell V → ℝ) (i : ℕ) : GrVertex ell V → ℝ :=
  if i < ell then levelLift i ell (fApprox ell F i)
  else fun L => F L - ∑ j ∈ Finset.range ell, levelLift j ell (fApprox ell F j) L

/-! ## Claim 2.26 -/

/-- **TR17-094 Claim 2.26**, pointwise on lines: if `|F| ≤ M` then
`|f_{=1}(L₁) - f_{≈1}(L₁)| ≤ 2^{ℓ+2-k} M`. The lifted bound
`‖F_{=1} - F_{≈1}‖_∞ ≤ 2^{2ℓ+2-k} ‖F‖_∞` is `claim226_lift`. -/
theorem claim226 (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M)
    (L1 : GrVertex 1 V) :
    |fOne ell F L1 - fApprox ell F 1 L1|
      ≤ (2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
  set k := Module.finrank F2 V with hkdef
  set d := zoomIn ell (L1 : Submodule F2 V) F - grMu F with hd
  have hkl : (2 : ℝ) ^ (ell + 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : (2 : ℝ) ^ ell < (2 : ℝ) ^ k :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hden : (0 : ℝ) < (2 : ℝ) ^ k - (2 : ℝ) ^ ell := by linarith
  -- Both quantities are multiples of `d = μ_{Span(x),in}(F) - μ(F)`.
  have hfO : fOne ell F L1 = ((2 : ℝ) ^ k - 2) / ((2 : ℝ) ^ k - (2 : ℝ) ^ ell) * d := rfl
  have hfA : fApprox ell F 1 L1 = d := fApprox_one F L1
  have hdiff : fOne ell F L1 - fApprox ell F 1 L1
      = (((2 : ℝ) ^ ell - 2) / ((2 : ℝ) ^ k - (2 : ℝ) ^ ell)) * d := by
    rw [hfO, hfA]
    field_simp
    ring
  -- `|d| ≤ 2M`, and the coefficient is at most `2^{ℓ+1-k}`.
  have hdbound : |d| ≤ 2 * M := by
    have h1 : |zoomIn ell (L1 : Submodule F2 V) F| ≤ M := abs_zoomIn_le hM0 hM
    have h2 : |grMu F| ≤ M := abs_avg_le hM0 hM
    calc |d| ≤ |zoomIn ell (L1 : Submodule F2 V) F| + |grMu F| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  have hcoef : |((2 : ℝ) ^ ell - 2) / ((2 : ℝ) ^ k - (2 : ℝ) ^ ell)|
      ≤ (2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k := by
    have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ ell - 2 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ ell := pow_le_pow_right₀ (by norm_num) hell
      simpa using this
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hden (by positivity)]
    have hexp : (2 : ℝ) ^ (ell + 1) = 2 * (2 : ℝ) ^ ell := by rw [pow_succ]; ring
    rw [hexp]
    nlinarith [hkl, hexp, hlt]
  have habs : |(((2 : ℝ) ^ ell - 2) / ((2 : ℝ) ^ k - (2 : ℝ) ^ ell)) * d|
      ≤ ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k) * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul hcoef hdbound (abs_nonneg _) (by positivity)
  have hfinal : ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k) * (2 * M)
      = (2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ k * M := by
    rw [show (2 : ℝ) ^ (ell + 2) = 2 * (2 : ℝ) ^ (ell + 1) from by rw [pow_succ]; ring]
    ring
  rw [hdiff]
  linarith [habs, hfinal ▸ habs]

/-- The `ℓ = 1` degenerate case of `claim226_lift`: there `F_{≈1}` is defined by the
subtractive branch of Definition 2.24, but it still equals `f_1` lifted, because
`μ_{L,in}(F) = F[L]` when `L` is itself a vertex and the coefficient of `fOne` is `1`. -/
theorem levelLift_fOne_eq_of_ell_eq_one (hk : 1 < Module.finrank F2 V)
    (F : GrVertex 1 V → ℝ) (L : GrVertex 1 V) :
    levelLift 1 1 (fOne 1 F) L = FApprox 1 F 1 L := by
  classical
  have hslice : grSlice 1 (L : Submodule F2 V) ⊤ = {L} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_grSlice.mpr ⟨le_rfl, le_top⟩, ?_⟩
    intro L' hL'
    exact (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (mem_grSlice.mp hL').1
      (by rw [L.2, L'.2]))).symm
  have hzoom : zoomIn 1 (L : Submodule F2 V) F = F L := by
    rw [zoomIn, zoomAvg, hslice, Probability.avgOn, dite_eq_right (by simp), Finset.sum_singleton]
    simp
  have hcoef : ((2 : ℝ) ^ (Module.finrank F2 V) - 2)
      / ((2 : ℝ) ^ (Module.finrank F2 V) - 2 ^ 1) = 1 := by
    have hden : (2 : ℝ) ^ (Module.finrank F2 V) - 2 ^ 1 ≠ 0 := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (Module.finrank F2 V) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢
      linarith
    rw [div_eq_one_iff_eq hden]
    norm_num
  rw [levelLift, subVertices_self, Finset.sum_singleton, fOne, hzoom, hcoef, one_mul,
    FApprox, ite_eq_right (by omega : ¬ (1 : ℕ) < 1), Finset.sum_range_one, levelLift,
    subVertices_zero,
    Finset.sum_singleton, fApprox_zero]

/-- The `F`-level form of Claim 2.26.  Sum the pointwise bound over the
`[ℓ 1] = 2^ℓ - 1` points of `L`; the extra factor `2^ℓ` is where `2^{ℓ+2-k}` becomes
`2^{2ℓ+2-k}`. -/
theorem claim226_lift (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ L, |F L| ≤ M)
    (L : GrVertex ell V) :
    |levelLift 1 ell (fOne ell F) L - FApprox ell F 1 L|
      ≤ (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
  classical
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
    positivity
  rcases eq_or_lt_of_le (show 1 ≤ ell from hell) with h1 | h1
  · -- `ℓ = 1`: the two sides are equal.
    subst_vars
    rw [levelLift_fOne_eq_of_ell_eq_one hk F L, sub_self, abs_zero]
    exact hnn
  · -- `ℓ ≥ 2`: `F_{≈1}` is the lift of `f_{≈1}`, so the difference is a sum over `L`'s points.
    have hdiff : levelLift 1 ell (fOne ell F) L - FApprox ell F 1 L
        = ∑ L1 ∈ subVertices 1 L, (fOne ell F L1 - fApprox ell F 1 L1) := by
      rw [FApprox, ite_eq_left h1, levelLift, levelLift, ← Finset.sum_sub_distrib]
    -- Each term is at most `2^{ℓ+2-k} M`, and there are `[ℓ 1] ≤ 2^ℓ` of them.
    have hterm : ∀ L1 ∈ subVertices 1 L, |fOne ell F L1 - fApprox ell F 1 L1|
        ≤ (2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M :=
      fun L1 _ => claim226 hell hk F M hM0 hM L1
    have hsum := (Finset.abs_sum_le_sum_abs
      (fun L1 => fOne ell F L1 - fApprox ell F 1 L1) (subVertices 1 L)).trans
      (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, nsmul_eq_mul, card_subVertices] at hsum
    have hcard : ((gauss2 ell 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ell := by
      have h := gauss2_one_real ell
      have : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
      rw [h]; linarith
    have hfinal : ((gauss2 ell 1 : ℕ) : ℝ)
          * ((2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M)
        ≤ (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M := by
      have hrhs : (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M
          = (2 : ℝ) ^ ell * ((2 : ℝ) ^ (ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V) * M) := by
        rw [show 2 * ell + 2 = ell + (ell + 2) from by ring, pow_add]
        ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    rw [hdiff]
    linarith

end ApproxProjections

end Grassmann.NonExpanding
