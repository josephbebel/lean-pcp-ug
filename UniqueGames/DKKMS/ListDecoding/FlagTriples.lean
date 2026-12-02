import UniqueGames.DKKMS.ListDecoding.FlagSampling

/-!
# The flag triple space, and conditional independence

In the proof of the main List size bound lemma of Dinur–Khot–Kindler–Minzer–Safra (DKKMS),
*Towards a proof of the 2-to-1 Games Conjecture?*, §3.4, the lower bound
`Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)] ≥ τ⁴/4` is an inclusion–exclusion over events in a *single* probability
space, so the two-stage sampling of `UniqueGames.DKKMS.ListDecoding.FlagSampling` has to be
presented as one uniform measure. This file does that: `flagTriples b ell W` is the set of
triples `(L'', L₁, L₂)` with `L'' ≤ L₁, L₂ ≤ W` of the given dimensions, and the uniform measure
on it *is* the two-stage draw, because every `L''` has the same number of completions.

The main identity is `avgOn_flagTriples_prod`:

    E_{(L'',L₁,L₂)}[ g(L'', L₁) · g(L'', L₂) ]  =  E_{L''}[ (E_{L ⊇ L''}[g(L'', L)])² ] .

This is the conditional independence the paper obtains only approximately by drawing an
ambient `R` first (see the module docstring of `UniqueGames.DKKMS.ListDecoding.FlagSampling`).
Composed with Jensen (`sq_avgOn_le_avgOn_sq`) it bounds `Pr[S_i]` below by
`(Pr[L ⊆ W_i ∧ F[L] = g_i|_L])²` conditioned on the flag's bottom, which is the paper's
`2^{-s(2ℓ-b)}·τ²`.

The file also computes the marginals of the flag measure on each top
(`avgOn_flagTriples_fst`, `avgOn_flagTriples_snd`) and compares the flag spaces of a subspace and
of the whole space (`pow_mul_card_flagTriples_le`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open scoped BigOperators
open Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]

/-! ## The triple space -/

/-- Triples `(L'', L₁, L₂)` with `L'' ≤ L₁ ≤ W` and `L'' ≤ L₂ ≤ W`, `dim L'' = b`,
`dim L₁ = dim L₂ = ℓ`.  Written as a `biUnion` over the bottom so that sums decompose. -/
def flagTriples (b ell : ℕ) (W : Submodule F2 V) :
    Finset (GrVertex b V × GrVertex ell V × GrVertex ell V) :=
  (zoom b (⊥ : Submodule F2 V) W).biUnion fun Lp =>
    ({Lp} : Finset (GrVertex b V)) ×ˢ
      (zoom ell (Lp : Submodule F2 V) W ×ˢ zoom ell (Lp : Submodule F2 V) W)

omit [Module.Finite F2 V] in
theorem mem_flagTriples {b ell : ℕ} {W : Submodule F2 V}
    {t : GrVertex b V × GrVertex ell V × GrVertex ell V} :
    t ∈ flagTriples b ell W ↔
      t.1 ∈ zoom b (⊥ : Submodule F2 V) W ∧
        t.2.1 ∈ zoom ell (t.1 : Submodule F2 V) W ∧
        t.2.2 ∈ zoom ell (t.1 : Submodule F2 V) W := by
  classical
  simp only [flagTriples, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨Lp, hLp, hfst, h1, h2⟩
    subst hfst
    exact ⟨hLp, h1, h2⟩
  · rintro ⟨hLp, h1, h2⟩
    exact ⟨t.1, hLp, rfl, h1, h2⟩

omit [Module.Finite F2 V] in
/-- The blocks of the `biUnion` are disjoint: they differ in the first coordinate. -/
theorem flagTriples_pairwiseDisjoint (b ell : ℕ) (W : Submodule F2 V) :
    ((zoom b (⊥ : Submodule F2 V) W : Finset (GrVertex b V)) : Set (GrVertex b V)).PairwiseDisjoint
      fun Lp => ({Lp} : Finset (GrVertex b V)) ×ˢ
        (zoom ell (Lp : Submodule F2 V) W ×ˢ zoom ell (Lp : Submodule F2 V) W) := by
  classical
  intro i _ j _ hij
  refine Finset.disjoint_left.2 fun t ht ht' => ?_
  have hi : t.1 = i := Finset.mem_singleton.1 (Finset.mem_product.1 ht).1
  have hj : t.1 = j := Finset.mem_singleton.1 (Finset.mem_product.1 ht').1
  exact hij (hi ▸ hj)

omit [Module.Finite F2 V] in
/-- **Sums over the triple space decompose into the two-stage form.** -/
theorem sum_flagTriples (b ell : ℕ) (W : Submodule F2 V)
    (f : GrVertex b V → GrVertex ell V → GrVertex ell V → ℝ) :
    ∑ t ∈ flagTriples b ell W, f t.1 t.2.1 t.2.2
      = ∑ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
          ∑ L₁ ∈ zoom ell (Lp : Submodule F2 V) W,
            ∑ L₂ ∈ zoom ell (Lp : Submodule F2 V) W, f Lp L₁ L₂ := by
  classical
  rw [flagTriples, Finset.sum_biUnion (flagTriples_pairwiseDisjoint b ell W)]
  refine Finset.sum_congr rfl fun Lp _ => ?_
  rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_product]

/-! ## The uniform measure on triples is the two-stage draw -/

/-- The triple space has `|Gr(W,b)| · |Zoom[L'',W]|²` elements. -/
theorem card_flagTriples {b ell : ℕ} {W : Submodule F2 V} (hb : b ≤ ell) :
    ((flagTriples b ell W).card : ℝ)
      = (zoom b (⊥ : Submodule F2 V) W).card
        * (grCard (Module.finrank F2 W - b) (ell - b) : ℝ) ^ 2 := by
  classical
  have hinner : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      (zoom ell (Lp : Submodule F2 V) W).card
        = grCard (Module.finrank F2 W - b) (ell - b) := by
    intro Lp hLp
    exact card_zoom_eq_grCard (mem_zoom.1 hLp).2 Lp.2 hb
  have h := sum_flagTriples b ell W (fun _ _ _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Finset.sum_congr rfl (fun Lp hLp => by rw [hinner Lp hLp]), Finset.sum_const,
    nsmul_eq_mul] at h
  rw [h]
  ring

/-- **The flag triple average is the nested average.**  This is the form in which the paper
writes the agreement probability `agr_t(F)` (its definition in §2.2), so it connects the
inclusion–exclusion bound on `Pr[⋁ᵢ (Sᵢ ∧ Pᵢ)]` to the agreement test. -/
theorem avgOn_flagTriples_eq {b ell : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W)
    (f : GrVertex b V → GrVertex ell V → GrVertex ell V → ℝ) :
    Probability.avgOn (flagTriples b ell W) (fun t => f t.1 t.2.1 t.2.2)
      = Probability.avgOn (zoom b (⊥ : Submodule F2 V) W) (fun Lp =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₂ => f Lp L₁ L₂))) := by
  classical
  set A := (zoom b (⊥ : Submodule F2 V) W).card with hA
  set B := grCard (Module.finrank F2 W - b) (ell - b) with hB
  have hinner : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      (zoom ell (Lp : Submodule F2 V) W).card = B := by
    intro Lp hLp
    exact card_zoom_eq_grCard (mem_zoom.1 hLp).2 Lp.2 hb
  have hApos : 0 < A := Finset.card_pos.2
    (zoom_nonempty bot_le (by simp) (le_trans hb hW))
  obtain ⟨Lp₀, hLp₀⟩ : (zoom b (⊥ : Submodule F2 V) W).Nonempty := Finset.card_pos.1 hApos
  have hBpos : 0 < B := by
    rw [← hinner Lp₀ hLp₀]
    exact Finset.card_pos.2 (zoom_nonempty (mem_zoom.1 hLp₀).2 (le_of_eq Lp₀.2 |>.trans hb) hW)
  have hAR : (0 : ℝ) < A := by exact_mod_cast hApos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hstep : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₁ =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₂ => f Lp L₁ L₂))
        = (∑ L₁ ∈ zoom ell (Lp : Submodule F2 V) W,
            ∑ L₂ ∈ zoom ell (Lp : Submodule F2 V) W, f Lp L₁ L₂) / B ^ 2 := by
    intro Lp hLp
    have hc : (zoom ell (Lp : Submodule F2 V) W).card = B := hinner Lp hLp
    have hin2 : ∀ L₁ ∈ zoom ell (Lp : Submodule F2 V) W,
        Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (fun L₂ => f Lp L₁ L₂)
          = (∑ L₂ ∈ zoom ell (Lp : Submodule F2 V) W, f Lp L₁ L₂) / B := by
      intro L₁ _
      unfold Probability.avgOn
      rw [dite_eq_right (by rw [hc]; omega), hc]
    rw [avgOn_congr _ hin2]
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hc]; omega), hc, ← Finset.sum_div, div_div, sq]
  rw [avgOn_congr _ hstep]
  have hcard : ((flagTriples b ell W).card : ℝ) = A * (B : ℝ) ^ 2 := card_flagTriples hb
  have hcardne : (flagTriples b ell W).card ≠ 0 := by
    intro h
    rw [h] at hcard
    simp only [Nat.cast_zero] at hcard
    have hpos : (0 : ℝ) < (A : ℝ) * (B : ℝ) ^ 2 := by positivity
    linarith
  unfold Probability.avgOn
  rw [dite_eq_right hcardne, dite_eq_right (by omega : A ≠ 0), sum_flagTriples, hcard, ← Finset.sum_div,
    ← hA, div_div, mul_comm ((B : ℝ) ^ 2) (A : ℝ)]

/-- **Conditional independence.**  Under the uniform measure on flag triples, the two tops are
independent given the bottom:

    E[ g(L'', L₁) · g(L'', L₂) ]  =  E_{L''}[ (E_{L ⊇ L''}[ g(L'', L) ])² ] .

The paper obtains this only up to a `2^{-Ω(b)}` error, by drawing an ambient `R` first. -/
theorem avgOn_flagTriples_prod {b ell : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (g : GrVertex b V → GrVertex ell V → ℝ) :
    Probability.avgOn (flagTriples b ell W) (fun t => g t.1 t.2.1 * g t.1 t.2.2)
      = Probability.avgOn (zoom b (⊥ : Submodule F2 V) W)
          (fun Lp => (Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (g Lp)) ^ 2) := by
  classical
  set A := (zoom b (⊥ : Submodule F2 V) W).card with hA
  set B := grCard (Module.finrank F2 W - b) (ell - b) with hB
  have hinner : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      (zoom ell (Lp : Submodule F2 V) W).card = B := by
    intro Lp hLp
    exact card_zoom_eq_grCard (mem_zoom.1 hLp).2 Lp.2 hb
  have hApos : 0 < A := Finset.card_pos.2
    (zoom_nonempty bot_le (by simp) (le_trans hb hW))
  obtain ⟨Lp₀, hLp₀⟩ : (zoom b (⊥ : Submodule F2 V) W).Nonempty := Finset.card_pos.1 hApos
  have hBpos : 0 < B := by
    rw [← hinner Lp₀ hLp₀]
    exact Finset.card_pos.2 (zoom_nonempty (mem_zoom.1 hLp₀).2 (le_of_eq Lp₀.2 |>.trans hb) hW)
  have hAR : (0 : ℝ) < A := by exact_mod_cast hApos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  -- the right-hand side, with each inner average made explicit
  have hstep : ∀ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
      (Probability.avgOn (zoom ell (Lp : Submodule F2 V) W) (g Lp)) ^ 2
        = (∑ L ∈ zoom ell (Lp : Submodule F2 V) W, g Lp L) ^ 2 / B ^ 2 := by
    intro Lp hLp
    have hc : (zoom ell (Lp : Submodule F2 V) W).card = B := hinner Lp hLp
    unfold Probability.avgOn
    rw [dite_eq_right (by rw [hc]; omega), hc, div_pow]
  rw [avgOn_congr _ hstep]
  -- the left-hand side, via the decomposition of sums over triples
  have hcard : ((flagTriples b ell W).card : ℝ) = A * (B : ℝ) ^ 2 := card_flagTriples hb
  have hcardne : (flagTriples b ell W).card ≠ 0 := by
    intro h
    rw [h] at hcard
    simp only [Nat.cast_zero] at hcard
    have hpos : (0 : ℝ) < (A : ℝ) * (B : ℝ) ^ 2 := by positivity
    linarith
  have hsum : ∑ t ∈ flagTriples b ell W, g t.1 t.2.1 * g t.1 t.2.2
      = ∑ Lp ∈ zoom b (⊥ : Submodule F2 V) W,
          (∑ L ∈ zoom ell (Lp : Submodule F2 V) W, g Lp L) ^ 2 := by
    rw [sum_flagTriples b ell W (fun Lp L₁ L₂ => g Lp L₁ * g Lp L₂)]
    refine Finset.sum_congr rfl fun Lp _ => ?_
    rw [← Finset.sum_mul_sum, sq]
  unfold Probability.avgOn
  rw [dite_eq_right hcardne, dite_eq_right (by omega : A ≠ 0), hsum, hcard, ← Finset.sum_div, ← hA, div_div,
    mul_comm ((B : ℝ) ^ 2) (A : ℝ)]

/-! ## The marginal on a single top

The paper's bound `τ⁴/100` on the part of `⋁ᵢ (Sᵢ ∧ Pᵢ)` where neither label is on the list
produces an event described by a condition on *one* of the two tops.  Under the flag measure that
top is uniform in `Gr(W,ℓ)`: the other top averages out, because the inner window does not depend
on it, and then `avgOn_zoom_flag` collapses the flag.
-/

open Boolean Grassmann
open Classical in
/-- **The flag measure's marginal on the first top is uniform on `Gr(W,ℓ)`.** -/
theorem avgOn_flagTriples_fst {b ell : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (p : GrVertex ell V → Prop) :
    Probability.avgOn (flagTriples b ell W) (fun t => if p t.2.1 then (1 : ℝ) else 0)
      = Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if p L then (1 : ℝ) else 0) := by
  classical
  rw [avgOn_flagTriples_eq hb hW (fun _ L₁ _ => if p L₁ then (1 : ℝ) else 0),
    ← avgOn_zoom_flag hb hW (fun L => if p L then (1 : ℝ) else 0)]
  refine avgOn_congr _ fun Lp hLp => ?_
  refine avgOn_congr _ fun L₁ _ => ?_
  exact avgOn_const (zoom_nonempty (mem_zoom.1 hLp).2 (le_of_eq Lp.2 |>.trans hb) hW) _

open Boolean Grassmann
open Classical in
/-- **The same for the second top.**  The union bound after the `τ⁴/100` estimate may leave
either top, and the good event constrains both, so both marginals are needed. -/
theorem avgOn_flagTriples_snd {b ell : ℕ} {W : Submodule F2 V} (hb : b ≤ ell)
    (hW : ell ≤ Module.finrank F2 W) (p : GrVertex ell V → Prop) :
    Probability.avgOn (flagTriples b ell W) (fun t => if p t.2.2 then (1 : ℝ) else 0)
      = Probability.avgOn (zoom ell (⊥ : Submodule F2 V) W)
          (fun L => if p L then (1 : ℝ) else 0) := by
  classical
  rw [avgOn_flagTriples_eq hb hW (fun _ _ L₂ => if p L₂ then (1 : ℝ) else 0),
    ← avgOn_zoom_flag hb hW (fun L => if p L then (1 : ℝ) else 0)]
  refine avgOn_congr _ fun Lp hLp => ?_
  exact avgOn_const (zoom_nonempty (mem_zoom.1 hLp).2 (le_of_eq Lp.2 |>.trans hb) hW) _

omit [Module.Finite F2 V] in
/-! ## Restricting the flag to a subspace

The flag triples of `W` whose tops both lie in `W' ≤ W` are exactly the flag triples of `W'`.
This lets the conclusion of the `τ⁴/100` estimate be conditioned on the *whole* of `E_i` rather
than on `L ⊆ W_i` alone, which is the difference between the paper's `2^{s(2ℓ-b)}` and a lossy
`2^{sℓ}`.
-/

omit [Module.Finite F2 V] in
theorem flagTriples_mono {b ell : ℕ} {W' W : Submodule F2 V} (h : W' ≤ W) :
    flagTriples b ell W' ⊆ flagTriples b ell W := by
  intro t ht
  obtain ⟨h0, h1, h2⟩ := mem_flagTriples.1 ht
  refine mem_flagTriples.2 ⟨?_, ?_, ?_⟩
  · exact mem_zoom.2 ⟨bot_le, le_trans (mem_zoom.1 h0).2 h⟩
  · exact mem_zoom.2 ⟨(mem_zoom.1 h1).1, le_trans (mem_zoom.1 h1).2 h⟩
  · exact mem_zoom.2 ⟨(mem_zoom.1 h2).1, le_trans (mem_zoom.1 h2).2 h⟩

omit [Module.Finite F2 V] in
omit [Module.Finite F2 V] in
/-- A flag triple whose two tops lie in `U` is a flag triple of `U`.  Its bottom follows, being
below the tops. -/
theorem mem_flagTriples_of_tops_le {b ell : ℕ} {W U : Submodule F2 V}
    {t : GrVertex b V × GrVertex ell V × GrVertex ell V} (ht : t ∈ flagTriples b ell W)
    (h1 : (t.2.1 : Submodule F2 V) ≤ U) (h2 : (t.2.2 : Submodule F2 V) ≤ U) :
    t ∈ flagTriples b ell U := by
  obtain ⟨h0, hm1, hm2⟩ := mem_flagTriples.1 ht
  refine mem_flagTriples.2 ⟨?_, ?_, ?_⟩
  · exact mem_zoom.2 ⟨bot_le, le_trans (mem_zoom.1 hm1).1 h1⟩
  · exact mem_zoom.2 ⟨(mem_zoom.1 hm1).1, h1⟩
  · exact mem_zoom.2 ⟨(mem_zoom.1 hm2).1, h2⟩

omit [Finite V] [Module.Finite F2 V] in
/-- The exponent identity behind the flag restriction, with products cleared. -/
theorem flag_exponent_linear {A P Q R : ℕ} (h1 : A + P = Q) (h2 : R + P = 2 * Q) :
    P + 2 * A = R := by omega

omit [Finite V] [Module.Finite F2 V] in
/-- `cb + 2c(ℓ-b) = c(2ℓ-b)`: the bottom contributes `c·b` and each top `c(ℓ-b)`. -/
theorem flag_exponent (c ell b : ℕ) (hb : b ≤ ell) :
    c * b + 2 * (c * (ell - b)) = c * (2 * ell - b) := by
  refine flag_exponent_linear (Q := c * ell) ?_ ?_
  · rw [← Nat.mul_add]
    congr 1
    omega
  · rw [← Nat.mul_add, show 2 * ell - b + b = 2 * ell from by omega]
    ring

/-- **`|flag W| ≥ 2^{c(2ℓ-b)}·|flag W'|`** for `W'` of codimension `c` in `W`.  This is
`1/Pr[E_i]`, the normalization the paper divides by. -/
theorem pow_mul_card_flagTriples_le {b ell c : ℕ} {W' W : Submodule F2 V} (hb : b ≤ ell)
    (hW'W : W' ≤ W) (hcod : Module.finrank F2 W' + c = Module.finrank F2 W)
    (hdim : ell ≤ Module.finrank F2 W') :
    2 ^ (c * (2 * ell - b)) * ((flagTriples b ell W').card : ℝ)
      ≤ ((flagTriples b ell W).card : ℝ) := by
  classical
  rw [card_flagTriples hb, card_flagTriples hb]
  -- the bottom windows
  have hbot := pow_mul_card_zoom_below_le (ell := b) (q := 0) (c := c)
    (Q := (⊥ : Submodule F2 V)) bot_le hW'W (by simp) (Nat.zero_le _) hcod
  rw [Nat.sub_zero] at hbot
  have hbotR : 2 ^ (c * b) * ((zoom b (⊥ : Submodule F2 V) W').card : ℝ)
      ≤ ((zoom b (⊥ : Submodule F2 V) W).card : ℝ) := by exact_mod_cast hbot
  -- the top windows
  have hshift : Module.finrank F2 W' - b = (Module.finrank F2 W - b) - c := by omega
  have htop : 2 ^ (c * (ell - b)) * grCard (Module.finrank F2 W' - b) (ell - b)
      ≤ grCard (Module.finrank F2 W - b) (ell - b) := by
    rw [hshift]
    exact pow_mul_grCard_sub_le (ell - b) c (Module.finrank F2 W - b)
  have htopR : 2 ^ (c * (ell - b)) * (grCard (Module.finrank F2 W' - b) (ell - b) : ℝ)
      ≤ (grCard (Module.finrank F2 W - b) (ell - b) : ℝ) := by exact_mod_cast htop
  have hexp : (2 : ℝ) ^ (c * (2 * ell - b))
      = 2 ^ (c * b) * (2 ^ (c * (ell - b))) ^ 2 := by
    rw [← pow_mul, ← pow_add,
      show c * b + c * (ell - b) * 2 = c * (2 * ell - b) from by
        rw [← flag_exponent c ell b hb]; ring]
  have hsq : ((2 : ℝ) ^ (c * (ell - b))) ^ 2
      * (grCard (Module.finrank F2 W' - b) (ell - b) : ℝ) ^ 2
      ≤ (grCard (Module.finrank F2 W - b) (ell - b) : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htopR 2
  rw [hexp]
  calc (2 : ℝ) ^ (c * b) * ((2 : ℝ) ^ (c * (ell - b))) ^ 2
        * (((zoom b (⊥ : Submodule F2 V) W').card : ℝ)
          * (grCard (Module.finrank F2 W' - b) (ell - b) : ℝ) ^ 2)
      = (2 ^ (c * b) * ((zoom b (⊥ : Submodule F2 V) W').card : ℝ))
          * (((2 : ℝ) ^ (c * (ell - b))) ^ 2
            * (grCard (Module.finrank F2 W' - b) (ell - b) : ℝ) ^ 2) := by ring
    _ ≤ ((zoom b (⊥ : Submodule F2 V) W).card : ℝ)
          * (grCard (Module.finrank F2 W - b) (ell - b) : ℝ) ^ 2 :=
        mul_le_mul hbotR hsq (by positivity) (by positivity)

end UniqueGames.DKKMS
