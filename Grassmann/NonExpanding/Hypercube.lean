import Grassmann.NonExpanding.Projections

/-!
# Analysis on the Boolean hypercube: Definition 4.1 and Lemma 4.2

Section 4 of Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding Sets in Grassmann
Graphs* identifies `V` with `F₂^k` through a basis and expands `f : V → ℝ` in the characters
`χ_S(x) = (-1)^{∑_{i ∈ S} x_i}`.  We index characters basis-freely, by linear functionals
`φ : V →ₗ[F₂] F₂`: the paper's `S ⊆ [k]` is `φ = ∑_{i ∈ S} e_i^*`, and `S = ∅` is `φ = 0`.
Definition 4.1's associated hyperplane `W_S = {x : χ_S(x) = 1}` is then `ker φ`.

The main result of the section is Lemma 4.2 (`lemma42`): the Fourier coefficients of
`f_{≈1}` are zoom-outs of `F`,

`f̂_{≈1}(S) = c₁(k, ℓ) (μ_{W_S,out}(F) - μ(F))`,  `c₁(k, ℓ) = [k-1 ℓ] / ([k ℓ] - [k-1 ℓ])`,

exhibiting the duality between zoom-ins (which define the values of `f_{≈1}`) and zoom-outs
(which define its Fourier coefficients).

The file also proves facts about pairs of vectors over `F₂` used in §7 and Appendix E,
Parseval's identity `fourier_parseval`, and the fourth-moment identity
`E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)] = ∑_φ f̂(φ)⁴` (`fourier_fourth_convolution`) used in §5.3.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Hypercube

variable [Fintype V] [DecidableEq V]

/-- The dual of a finite `F₂`-space is finite: a functional is determined by its values. -/
instance instFiniteDual : Finite (V →ₗ[F2] F2) :=
  Finite.of_injective (fun φ : V →ₗ[F2] F2 => (φ : V → F2)) DFunLike.coe_injective

/-- The dual of a finite `F₂`-space is a `Fintype`, so Fourier sums over it are finite
sums. -/
instance instFintypeDual : Fintype (V →ₗ[F2] F2) :=
  Fintype.ofFinite _

/-- The Fourier coefficient `f̂(φ) = E_{x ∈ V} [f(x) χ_φ(x)]`, with `χ_φ(x) = (-1)^{φ(x)}`
(§4 of the paper). -/
def fourierCoeff (f : V → ℝ) (φ : V →ₗ[F2] F2) : ℝ :=
  Probability.avg fun x : V => f x * f2Sign (φ x)

/-- **Definition 4.1 of the paper.**  The associated hyperplane `W_S = {x : χ_S(x) = 1}`, which
is the kernel of the functional. -/
def assocHyperplane (φ : V →ₗ[F2] F2) : Submodule F2 V :=
  LinearMap.ker φ

omit [DecidableEq V] in
/-- `W_φ` has codimension `1` for `φ ≠ 0` — it is a hyperplane. -/
theorem submoduleCodim_assocHyperplane {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    submoduleCodim (assocHyperplane φ) = 1 :=
  submoduleCodim_ker_linearMap_to_f2 hφ

/-- A function on lines as a function on vectors: `pointFun g x = g (Span{x})` for `x ≠ 0` and
`pointFun g 0 = 0`.  This reads the identification `x ↦ Span{x}` of `V \ {0}` with
`[V choose 1]` (§2.1 of the paper) backwards, with the paper's convention in Lemma 4.2,
"we extend `f̃₁(0) = 0`". -/
def pointFun (g : GrVertex 1 V → ℝ) : V → ℝ :=
  fun x =>
    if h : x = 0 then 0
    else g ⟨Submodule.span F2 {x}, finrank_span_singleton (K := F2) h⟩

omit [Fintype V] in
@[simp] theorem pointFun_zero (g : GrVertex 1 V → ℝ) : pointFun g 0 = 0 := by
  simp [pointFun]

/-! ### Lemma 4.2's ingredients

The paper's proof has three steps, and each needs one count:

1. `f̂(φ) = -2/2^k · ∑_{x ∉ W_φ} f(x)` for mean-zero `f`: the two conditional sums are
   negatives of one another (`fourierCoeff_of_sum_eq_zero`).
2. `∑_{x ∉ W_φ}` becomes `∑_{L₁ ⊄ W_φ}` through `sum_pointFun`, and then
   `∑_{L₁ ⊄ W_φ} μ_{L₁,in}(F)` becomes `(2^{ℓ-1}/[k-1,ℓ-1]) ∑_{L ⊄ W_φ} F[L]`, because an
   `ℓ`-space not inside a hyperplane meets it in codimension one and so contains exactly
   `2^{ℓ-1}` lines outside it (`card_lines_outside`).
3. Conditioning `∑_L (F[L] - δ) = 0` on `L ⊆ W_φ` versus `L ⊄ W_φ` turns that into
   `μ_{W_φ,out}(F) - δ`.

The powers all cancel through the single identity `[k ℓ] - [k-1 ℓ] = 2^{k-ℓ}[k-1, ℓ-1]`
(Fact 2.11), which is `lemma42_denominator`. -/

/-- Summing a function of lines through `pointFun` is summing it over lines: over `F₂` each
line has exactly one nonzero vector (`bijective_span_singleton`), and `pointFun` sends `0`
to `0`. -/
theorem sum_pointFun (g : GrVertex 1 V → ℝ) :
    ∑ x : V, pointFun g x = ∑ L1 : GrVertex 1 V, g L1 := by
  classical
  have h0 : ∑ x : V, pointFun g x = ∑ x ∈ Finset.univ.erase (0 : V), pointFun g x := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : V)), pointFun_zero, add_zero]
  rw [h0]
  refine Finset.sum_bij
    (fun (x : V) (hx : x ∈ Finset.univ.erase (0 : V)) =>
      (⟨Submodule.span F2 ({x} : Set V),
        finrank_span_singleton (K := F2) (Finset.mem_erase.mp hx).1⟩ : GrVertex 1 V))
    (fun a _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a1 ha1 a2 ha2 h
    exact congrArg Subtype.val
      (bijective_span_singleton.1 (a₁ := ⟨a1, (Finset.mem_erase.mp ha1).1⟩)
        (a₂ := ⟨a2, (Finset.mem_erase.mp ha2).1⟩) (Subtype.ext (congrArg Subtype.val h)))
  · intro b _
    obtain ⟨x, hx⟩ := bijective_span_singleton.2 b
    exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, by rw [← hx]⟩
  · intro a ha
    rw [pointFun, dite_eq_right (Finset.mem_erase.mp ha).1]

omit [DecidableEq V] in
/-- For a mean-zero `f`, `f̂(φ) = -2/2^k · ∑_{x ∉ ker φ} f(x)` (the first step of the proof
of Lemma 4.2).

`χ_φ` is `+1` on `ker φ` and `-1` off it, so `∑ f χ_φ = ∑ f - 2∑_{off}f`, and the first
term vanishes. -/
theorem fourierCoeff_of_sum_eq_zero {f : V → ℝ} (hsum : ∑ x : V, f x = 0)
    (φ : V →ₗ[F2] F2) :
    fourierCoeff f φ
      = -2 * (∑ x ∈ Finset.univ.filter (fun x : V => φ x ≠ 0), f x)
          / (Fintype.card V : ℝ) := by
  classical
  have hon : ∑ x ∈ Finset.univ.filter (fun x : V => φ x = 0), f x * f2Sign (φ x)
      = ∑ x ∈ Finset.univ.filter (fun x : V => φ x = 0), f x :=
    Finset.sum_congr rfl fun x hx => by
      rw [(Finset.mem_filter.mp hx).2, f2Sign_zero, mul_one]
  have hoff : ∑ x ∈ Finset.univ.filter (fun x : V => ¬ (φ x = 0)), f x * f2Sign (φ x)
      = -∑ x ∈ Finset.univ.filter (fun x : V => ¬ (φ x = 0)), f x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h1 : φ x = 1 := by
      rcases f2_eq_zero_or_one (φ x) with h | h
      · exact absurd h (Finset.mem_filter.mp hx).2
      · exact h
    rw [h1, f2Sign_one]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset V) (fun x : V => φ x = 0) f
  have hchar : ∑ x : V, f x * f2Sign (φ x)
      = -2 * ∑ x ∈ Finset.univ.filter (fun x : V => ¬ (φ x = 0)), f x := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun x : V => φ x = 0) (fun x => f x * f2Sign (φ x)), hon, hoff]
    rw [hsum] at hsplit
    linarith
  rw [fourierCoeff, Probability.avg, hchar]

omit [DecidableEq V] in
/-- A hyperplane has dimension `k - 1`, stated additively. -/
theorem finrank_assocHyperplane_add_one {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    Module.finrank F2 (assocHyperplane φ) + 1 = Module.finrank F2 V := by
  have h := submoduleCodim_assocHyperplane hφ
  unfold submoduleCodim at h
  have hle : Module.finrank F2 (assocHyperplane φ) ≤ Module.finrank F2 V :=
    Submodule.finrank_le _
  omega

omit [DecidableEq V] in
/-- An `ℓ`-space not contained in a hyperplane meets it in codimension one. -/
theorem finrank_inf_hyperplane_add_one {W : Submodule F2 V}
    (hW : Module.finrank F2 W + 1 = Module.finrank F2 V) {L : GrVertex ell V}
    (hL : ¬ ((L : Submodule F2 V) ≤ W)) :
    Module.finrank F2 (((L : Submodule F2 V) ⊓ W : Submodule F2 V)) + 1 = ell := by
  -- `W` is maximal, so `L ⊔ W = ⊤`.
  have hsup : (L : Submodule F2 V) ⊔ W = ⊤ := by
    have hne : W ≠ (L : Submodule F2 V) ⊔ W := by
      intro hcon
      exact hL (le_trans le_sup_left (le_of_eq hcon.symm))
    have hlt : Module.finrank F2 W
        < Module.finrank F2 (((L : Submodule F2 V) ⊔ W : Submodule F2 V)) := by
      rcases Nat.lt_or_ge (Module.finrank F2 W)
        (Module.finrank F2 (((L : Submodule F2 V) ⊔ W : Submodule F2 V))) with h | h
      · exact h
      · exact absurd (Submodule.eq_of_le_of_finrank_le le_sup_right h) hne
    have hle : Module.finrank F2 (((L : Submodule F2 V) ⊔ W : Submodule F2 V))
        ≤ Module.finrank F2 V := Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (L : Submodule F2 V) W
  rw [hsup, finrank_top, L.2] at hadd
  omega

omit [DecidableEq V] in
/-- `#{L₁ ⊆ X} = [dim X, 1] = 2^{dim X} - 1`, stated additively. -/
theorem card_lines_below_add_one (X : Submodule F2 V) :
    (grSlice 1 (⊥ : Submodule F2 V) X).card + 1 = 2 ^ Module.finrank F2 X := by
  classical
  have h := card_grSlice_eq_gauss2 (bot_le : (⊥ : Submodule F2 V) ≤ X) (t := 1) (by simp)
  rw [show Module.finrank F2 (⊥ : Submodule F2 V) = 0 from by simp] at h
  rw [h]
  simpa using gauss2_one_add_one (Module.finrank F2 X)

open Boolean
omit [DecidableEq V] in
open Classical in
/-- An `ℓ`-space contains `2^{ℓ-1}` lines outside a hyperplane if it is not itself inside,
and none if it is (proof of Lemma 4.2).

`#{L₁ ⊆ L} = 2^ℓ - 1` and `#{L₁ ⊆ L ⊓ W} = 2^{dim(L ⊓ W)} - 1`, and `dim(L ⊓ W)` is `ℓ` or
`ℓ - 1` according to the case. -/
theorem card_lines_outside {W : Submodule F2 V}
    (hW : Module.finrank F2 W + 1 = Module.finrank F2 V) (hell : 0 < ell)
    (L : GrVertex ell V) :
    ((Finset.univ : Finset (GrVertex 1 V)).filter
        (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W) ∧ (L1 : Submodule F2 V)
          ≤ (L : Submodule F2 V))).card
      = if (L : Submodule F2 V) ≤ W then 0 else 2 ^ (ell - 1) := by
  classical
  -- Split the lines below `L` by whether they lie in `W`.
  have hsub : (subVertices 1 L).filter
      (fun L1 : GrVertex 1 V => (L1 : Submodule F2 V) ≤ W)
      = grSlice 1 (⊥ : Submodule F2 V) (((L : Submodule F2 V) ⊓ W : Submodule F2 V)) := by
    ext L1
    rw [Finset.mem_filter, mem_subVertices, mem_grSlice]
    exact ⟨fun h => ⟨bot_le, le_inf h.1 h.2⟩,
      fun h => ⟨le_trans h.2 inf_le_left, le_trans h.2 inf_le_right⟩⟩
  have hrew : ((Finset.univ : Finset (GrVertex 1 V)).filter
      (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W) ∧ (L1 : Submodule F2 V)
        ≤ (L : Submodule F2 V)))
      = (subVertices 1 L).filter
          (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W)) := by
    ext L1
    rw [Finset.mem_filter, Finset.mem_filter, mem_subVertices]
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨Finset.mem_univ _, h.2, h.1⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := subVertices 1 L) (p := fun L1 : GrVertex 1 V => (L1 : Submodule F2 V) ≤ W)
  rw [hsub, card_subVertices] at hpart
  have hL1 := card_lines_below_add_one (V := V)
    (((L : Submodule F2 V) ⊓ W : Submodule F2 V))
  have hell1 : gauss2 ell 1 + 1 = 2 ^ ell := gauss2_one_add_one ell
  rw [hrew]
  by_cases hcase : (L : Submodule F2 V) ≤ W
  · rw [ite_eq_left hcase]
    have hinf : ((L : Submodule F2 V) ⊓ W : Submodule F2 V) = (L : Submodule F2 V) :=
      inf_eq_left.mpr hcase
    rw [hinf] at hpart hL1
    rw [L.2] at hL1
    omega
  · rw [ite_eq_right hcase]
    have hd := finrank_inf_hyperplane_add_one hW hcase
    obtain ⟨e, he⟩ : ∃ e, ell = e + 1 := ⟨ell - 1, by omega⟩
    have hpow : (2 : ℕ) ^ ell = 2 * 2 ^ e := by rw [he, pow_succ]; ring
    rw [show Module.finrank F2 (((L : Submodule F2 V) ⊓ W : Submodule F2 V)) = e from
      by omega] at hL1
    rw [show ell - 1 = e from by omega]
    omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The double count of the proof of Lemma 4.2:
`∑_{L₁ ⊄ W} ∑_{L ⊇ L₁} F[L] = 2^{ℓ-1} ∑_{L ⊄ W} F[L]` for a hyperplane `W`. -/
theorem sum_lines_outside_sum_above {W : Submodule F2 V}
    (hW : Module.finrank F2 W + 1 = Module.finrank F2 V) (hell : 0 < ell)
    (F : GrVertex ell V → ℝ) :
    ∑ L1 ∈ Finset.univ.filter (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W)),
        ∑ L ∈ grSlice ell (L1 : Submodule F2 V) ⊤, F L
      = (2 : ℝ) ^ (ell - 1)
        * ∑ L ∈ Finset.univ.filter (fun L : GrVertex ell V =>
            ¬ ((L : Submodule F2 V) ≤ W)), F L := by
  classical
  rw [Finset.sum_comm'
    (s := Finset.univ.filter (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W)))
    (t := fun L1 : GrVertex 1 V => grSlice ell (L1 : Submodule F2 V) ⊤)
    (t' := (Finset.univ : Finset (GrVertex ell V)))
    (s' := fun L : GrVertex ell V => Finset.univ.filter
      (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W)
        ∧ (L1 : Submodule F2 V) ≤ (L : Submodule F2 V)))
    (f := fun (_ : GrVertex 1 V) (L : GrVertex ell V) => F L)
    (fun L1 L => by
      rw [Finset.mem_filter, Finset.mem_filter, mem_grSlice]
      exact ⟨fun h => ⟨⟨Finset.mem_univ _, h.1.2, h.2.1⟩, Finset.mem_univ _⟩,
        fun h => ⟨⟨Finset.mem_univ _, h.1.2.1⟩, ⟨h.1.2.2, le_top⟩⟩⟩)]
  have hterm : ∀ L : GrVertex ell V,
      (∑ _L1 ∈ Finset.univ.filter (fun L1 : GrVertex 1 V =>
          ¬ ((L1 : Submodule F2 V) ≤ W) ∧ (L1 : Submodule F2 V) ≤ (L : Submodule F2 V)),
        F L)
        = if ¬ ((L : Submodule F2 V) ≤ W) then (2 : ℝ) ^ (ell - 1) * F L else 0 := by
    intro L
    rw [Finset.sum_const, card_lines_outside hW hell L, nsmul_eq_mul]
    by_cases hc : (L : Submodule F2 V) ≤ W
    · rw [ite_eq_left hc, ite_eq_right (not_not_intro hc)]
      push_cast
      ring
    · rw [ite_eq_right hc, ite_eq_left hc]
      push_cast
      ring
  rw [Finset.sum_congr rfl fun L _ => hterm L, ← Finset.sum_filter, Finset.mul_sum]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `#{L₁ ⊄ W} = 2^{k-1}` for a hyperplane `W`: the lines split as `2^k - 1` total minus the
`2^{k-1} - 1` inside `W`. -/
theorem card_lines_outside_hyperplane {W : Submodule F2 V}
    (hW : Module.finrank F2 W + 1 = Module.finrank F2 V) :
    ((Finset.univ : Finset (GrVertex 1 V)).filter
        (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W))).card
      = 2 ^ (Module.finrank F2 V - 1) := by
  classical
  have hin : (Finset.univ : Finset (GrVertex 1 V)).filter
      (fun L1 : GrVertex 1 V => (L1 : Submodule F2 V) ≤ W)
      = grSlice 1 (⊥ : Submodule F2 V) W := by
    ext L1
    rw [Finset.mem_filter, mem_grSlice]
    exact ⟨fun h => ⟨bot_le, h.2⟩, fun h => ⟨Finset.mem_univ _, h.2⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (GrVertex 1 V)))
    (p := fun L1 : GrVertex 1 V => (L1 : Submodule F2 V) ≤ W)
  rw [hin] at hpart
  have hW1 := card_lines_below_add_one (V := V) W
  have hall : (Finset.univ : Finset (GrVertex 1 V)).card + 1
      = 2 ^ Module.finrank F2 V := by
    have h := card_lines_below_add_one (V := V) (⊤ : Submodule F2 V)
    rwa [grSlice_bot_top, finrank_top] at h
  obtain ⟨a, ha⟩ : ∃ a, Module.finrank F2 V = a + 1 := ⟨Module.finrank F2 V - 1, by omega⟩
  have hpow : (2 : ℕ) ^ Module.finrank F2 V = 2 * 2 ^ a := by rw [ha, pow_succ]; ring
  rw [show Module.finrank F2 V - 1 = a from by omega]
  rw [show Module.finrank F2 W = a from by omega] at hW1
  omega

omit [DecidableEq V] in
/-- `[k ℓ] - [k-1 ℓ] = 2^{k-ℓ}[k-1, ℓ-1]`, the identity every power in Lemma 4.2 cancels
through, in the form `2^{ℓ-1}([k ℓ] - [k-1 ℓ]) = 2^{k-1}[k-1, ℓ-1]`. -/
theorem lemma42_denominator {k : ℕ} (hell : 0 < ell) (hk : ell < k) :
    (2 : ℝ) ^ (ell - 1) * ((gauss2 k ell : ℝ) - (gauss2 (k - 1) ell : ℝ))
      = (2 : ℝ) ^ (k - 1) * (gauss2 (k - 1) (ell - 1) : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ell = b + 1 := ⟨ell - 1, by omega⟩
  subst ha
  subst hb
  simp only [Nat.add_sub_cancel]
  have hg : gauss2 (a + 1) (b + 1) = gauss2 a (b + 1) + 2 ^ (a - b) * gauss2 a b :=
    gauss2_succ_succ a b
  have hcast : ((gauss2 (a + 1) (b + 1) : ℕ) : ℝ)
      = ((gauss2 a (b + 1) : ℕ) : ℝ) + (2 : ℝ) ^ (a - b) * ((gauss2 a b : ℕ) : ℝ) := by
    rw [hg]; push_cast; ring
  have hp : (2 : ℝ) ^ b * (2 : ℝ) ^ (a - b) = (2 : ℝ) ^ a := by
    rw [← pow_add, show b + (a - b) = a from by omega]
  rw [hcast]
  linear_combination ((gauss2 a b : ℕ) : ℝ) * hp

open Boolean
open Classical in
/-- **Lemma 4.2 of the paper.**  For `0 < ℓ < k` and `φ ≠ 0`, the level-one Fourier
coefficients of `F` are its zoom-outs: `f̂_{≈1}(φ) = c₁(k, ℓ) (μ_{ker φ, out}(F) - μ(F))`.

Writing `W = ker φ`, `s = [k-1, ℓ-1]`, `M = [k-1, ℓ]`, `N = [k ℓ]`, the steps are

* `f̂ · 2^{k-1} = -∑_{L₁ ⊄ W}(μ_{L₁,in}(F) - μ(F))`, since `f_{≈1}` has mean zero and there
  are `2^{k-1}` lines outside `W`;
* `s · ∑_{L₁ ⊄ W} μ_{L₁,in}(F) = 2^{ℓ-1} ∑_{L ⊄ W} F[L]`, the double count;
* `∑_{L ⊄ W} F[L] = N μ(F) - M μ_{W,out}(F)`, the conditioning.

Everything then collapses through `2^{ℓ-1}(N - M) = 2^{k-1} s`. -/
theorem lemma42 (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    fourierCoeff (pointFun (fApprox ell F 1)) φ
      = ((gauss2 (Module.finrank F2 V - 1) ell : ℝ)
          / ((gauss2 (Module.finrank F2 V) ell : ℝ)
              - (gauss2 (Module.finrank F2 V - 1) ell : ℝ)))
        * (zoomOut ell (assocHyperplane φ) F - grMu F) := by
  classical
  set k : ℕ := Module.finrank F2 V with hkdef
  set W : Submodule F2 V := assocHyperplane φ with hWdef
  have hW : Module.finrank F2 W + 1 = k := finrank_assocHyperplane_add_one hφ
  set g : GrVertex 1 V → ℝ := fApprox ell F 1 with hgdef
  have hgval : ∀ L1 : GrVertex 1 V,
      g L1 = zoomIn ell (L1 : Submodule F2 V) F - grMu F := fun L1 => fApprox_one F L1
  set A : Finset (GrVertex 1 V) :=
    Finset.univ.filter (fun L1 : GrVertex 1 V => ¬ ((L1 : Submodule F2 V) ≤ W)) with hAdef
  set B : Finset (GrVertex ell V) :=
    Finset.univ.filter (fun L : GrVertex ell V => ¬ ((L : Submodule F2 V) ≤ W)) with hBdef
  set Zc : ℝ := ∑ L1 ∈ A, zoomIn ell (L1 : Submodule F2 V) F with hZdef
  set T : ℝ := ∑ L ∈ B, F L with hTdef
  set M : ℝ := (gauss2 (k - 1) ell : ℝ) with hMdef
  set N : ℝ := (gauss2 k ell : ℝ) with hNdef
  set sR : ℝ := (gauss2 (k - 1) (ell - 1) : ℝ) with hsdef
  set zo : ℝ := zoomOut ell W F with hzodef
  -- (0)  `f_{≈1}` has mean zero.
  have hzero : ∑ x : V, pointFun g x = 0 := by
    rw [sum_pointFun, Finset.sum_congr rfl fun L1 _ => hgval L1,
      sum_zoomIn_sub_grMu_eq_zero hell hk F]
  -- (1)  The character split.
  have h1 := fourierCoeff_of_sum_eq_zero hzero φ
  -- (2)  The sum off `W` is a sum over lines outside `W`.
  have hcorr : ∀ x : V,
      pointFun (fun L1 : GrVertex 1 V =>
        if ¬ ((L1 : Submodule F2 V) ≤ W) then g L1 else 0) x
        = if φ x ≠ 0 then pointFun g x else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [pointFun_zero, ite_eq_right (by simp)]
    · rw [pointFun, dite_eq_right hx, pointFun, dite_eq_right hx]
      have hspan : (Submodule.span F2 ({x} : Set V) ≤ W) ↔ φ x = 0 := by
        rw [hWdef, assocHyperplane, Submodule.span_le, Set.singleton_subset_iff,
          SetLike.mem_coe, LinearMap.mem_ker]
      by_cases hphi : φ x = 0
      · rw [ite_eq_right (not_not_intro (hspan.mpr hphi)), ite_eq_right (not_not_intro hphi)]
      · rw [ite_eq_left (fun hcon => hphi (hspan.mp hcon)), ite_eq_left hphi]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : V => φ x ≠ 0), pointFun g x
      = ∑ L1 ∈ A, g L1 := by
    calc ∑ x ∈ Finset.univ.filter (fun x : V => φ x ≠ 0), pointFun g x
        = ∑ x : V, if φ x ≠ 0 then pointFun g x else 0 := Finset.sum_filter _ _
      _ = ∑ x : V, pointFun (fun L1 : GrVertex 1 V =>
            if ¬ ((L1 : Submodule F2 V) ≤ W) then g L1 else 0) x :=
          (Finset.sum_congr rfl fun x _ => hcorr x).symm
      _ = ∑ L1 : GrVertex 1 V,
            if ¬ ((L1 : Submodule F2 V) ≤ W) then g L1 else 0 := sum_pointFun _
      _ = ∑ L1 ∈ A, g L1 := (Finset.sum_filter _ _).symm
  have h4 : ((A.card : ℕ) : ℝ) = (2 : ℝ) ^ (k - 1) := by
    rw [hAdef, card_lines_outside_hyperplane hW]
    push_cast
    ring
  have h2' : ∑ x ∈ Finset.univ.filter (fun x : V => φ x ≠ 0), pointFun g x
      = Zc - (2 : ℝ) ^ (k - 1) * grMu F := by
    rw [h2, Finset.sum_congr rfl fun L1 _ => hgval L1, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, h4, ← hZdef]
  -- (3)  The double count.
  have h3 : sR * Zc = (2 : ℝ) ^ (ell - 1) * T := by
    rw [hZdef, hTdef, hAdef, hBdef, ← sum_lines_outside_sum_above hW hell F, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L1 _ => by
      rw [sum_grSlice_top_eq_card_mul_zoomIn, card_grSlice_above_line hell L1]
  -- (4)  The conditioning.
  have hNpos : 0 < gauss2 k ell := gauss2_pos (by omega)
  have hMslice : Finset.univ.filter (fun L : GrVertex ell V => (L : Submodule F2 V) ≤ W)
      = grSlice ell (⊥ : Submodule F2 V) W := by
    ext L
    rw [Finset.mem_filter, mem_grSlice]
    exact ⟨fun h => ⟨bot_le, h.2⟩, fun h => ⟨Finset.mem_univ _, h.2⟩⟩
  have hMcard : (grSlice ell (⊥ : Submodule F2 V) W).card = gauss2 (k - 1) ell := by
    have h := card_grSlice_eq_gauss2 (bot_le : (⊥ : Submodule F2 V) ≤ W) (t := ell) (by simp)
    rw [show Module.finrank F2 (⊥ : Submodule F2 V) = 0 from by simp,
      show Module.finrank F2 W = k - 1 from by omega, Nat.sub_zero] at h
    exact h
  have hall : ∑ L : GrVertex ell V, F L = N * grMu F := by
    have hc : Fintype.card (GrVertex ell V) = gauss2 k ell := by
      rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    rw [grMu, Probability.avg, hc, hNdef, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')]
  have h5 : T = N * grMu F - M * zo := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (GrVertex ell V))
      (fun L : GrVertex ell V => (L : Submodule F2 V) ≤ W) F
    rw [hMslice, sum_grSlice_bot_eq_card_mul_zoomOut, hMcard, hall] at hsplit
    rw [hTdef, hBdef, hMdef, hzodef]
    linarith
  -- (5)  Combine through `2^{ℓ-1}(N - M) = 2^{k-1} s`.
  have hden := lemma42_denominator (k := k) hell hk
  have hQpos : (0 : ℝ) < (2 : ℝ) ^ (ell - 1) := by positivity
  have hcardV : (Fintype.card V : ℝ) = 2 * (2 : ℝ) ^ (k - 1) := by
    have h : Nat.card V = 2 ^ k := card_eq_two_pow_finrank
    rw [← Nat.card_eq_fintype_card, h]
    push_cast
    conv_lhs => rw [show k = (k - 1) + 1 from by omega]
    rw [pow_succ]
    ring
  have e1 : fourierCoeff (pointFun g) φ * (2 : ℝ) ^ (k - 1)
      = -Zc + (2 : ℝ) ^ (k - 1) * grMu F := by
    rw [h1, h2', hcardV]
    have : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    field_simp
    ring
  have hNM : N - M ≠ 0 := by
    have h : (0 : ℝ) < (2 : ℝ) ^ (k - ell) * sR := by
      have : (0 : ℝ) < sR := by
        rw [hsdef]
        exact_mod_cast gauss2_pos (by omega)
      positivity
    have hq : (2 : ℝ) ^ (ell - 1) * (N - M) = (2 : ℝ) ^ (k - 1) * sR := hden
    have hp : (0 : ℝ) < (2 : ℝ) ^ (k - 1) * sR := by
      have : (0 : ℝ) < sR := by
        rw [hsdef]
        exact_mod_cast gauss2_pos (by omega)
      positivity
    intro hcon
    rw [hcon, mul_zero] at hq
    linarith
  have hfinal : fourierCoeff (pointFun g) φ * (2 : ℝ) ^ (ell - 1) * (N - M)
      = (2 : ℝ) ^ (ell - 1) * M * (zo - grMu F) := by
    calc fourierCoeff (pointFun g) φ * (2 : ℝ) ^ (ell - 1) * (N - M)
        = fourierCoeff (pointFun g) φ * ((2 : ℝ) ^ (ell - 1) * (N - M)) := by ring
      _ = fourierCoeff (pointFun g) φ * ((2 : ℝ) ^ (k - 1) * sR) := by rw [hden]
      _ = (fourierCoeff (pointFun g) φ * (2 : ℝ) ^ (k - 1)) * sR := by ring
      _ = (-Zc + (2 : ℝ) ^ (k - 1) * grMu F) * sR := by rw [e1]
      _ = -(sR * Zc) + ((2 : ℝ) ^ (k - 1) * sR) * grMu F := by ring
      _ = -((2 : ℝ) ^ (ell - 1) * T)
            + ((2 : ℝ) ^ (ell - 1) * (N - M)) * grMu F := by rw [h3, hden]
      _ = -((2 : ℝ) ^ (ell - 1) * (N * grMu F - M * zo))
            + ((2 : ℝ) ^ (ell - 1) * (N - M)) * grMu F := by rw [h5]
      _ = (2 : ℝ) ^ (ell - 1) * M * (zo - grMu F) := by ring
  have hkey : fourierCoeff (pointFun g) φ * (N - M) = M * (zo - grMu F) :=
    mul_left_cancel₀ (ne_of_gt hQpos) (by linear_combination hfinal)
  rw [div_mul_eq_mul_div, eq_div_iff hNM]
  linarith [hkey]

omit [Fintype V] [DecidableEq V] in
/-- The coefficient of Lemma 4.2 is at most `1 / [ℓ 1] = 1/(2^ℓ - 1)` (as stated after the
lemma in the paper), which makes it `2^{-ℓ} + O(2^{-2ℓ})`. -/
theorem lemma42_coeff_le (hell : 0 < ell) (hk : ell < Module.finrank F2 V) :
    (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
        / ((gauss2 (Module.finrank F2 V) ell : ℝ)
            - (gauss2 (Module.finrank F2 V - 1) ell : ℝ))
      ≤ 1 / (gauss2 ell 1 : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F2 V = m + 1 := ⟨Module.finrank F2 V - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, ell = j + 1 := ⟨ell - 1, by omega⟩
  have hjm : j ≤ m := by omega
  rw [hm, Nat.add_sub_cancel]
  -- `[k ℓ] - [k-1 ℓ] = 2^{k-ℓ} [k-1 ℓ-1]` is Fact 2.11's first identity.
  have hden : (gauss2 (m + 1) (j + 1) : ℝ) - (gauss2 m (j + 1) : ℝ)
      = (2 : ℝ) ^ (m - j) * (gauss2 m j : ℝ) := by
    rw [gauss2_succ_succ]
    push_cast
    ring
  -- `[k-1 ℓ] (2^ℓ - 1) = [k-1 ℓ-1] (2^{k-ℓ} - 1)` is the multiplicative recurrence.
  have hrec : (gauss2 m (j + 1) : ℝ) * ((2 : ℝ) ^ (j + 1) - 1)
      = (gauss2 m j : ℝ) * ((2 : ℝ) ^ (m - j) - 1) := by
    have h := gauss2_mul_recurrence m j
    have hc : ((gauss2 m (j + 1) * 2 ^ (j + 1) + gauss2 m j : ℕ) : ℝ)
        = ((gauss2 m j * 2 ^ (m - j) + gauss2 m (j + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc
    linarith
  have hgj : (0 : ℝ) < (gauss2 m j : ℝ) := by exact_mod_cast gauss2_pos hjm
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (m - j) := by positivity
  have hone : (gauss2 (j + 1) 1 : ℝ) = (2 : ℝ) ^ (j + 1) - 1 := gauss2_one_real _
  have honepos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_one] at this
    linarith
  rw [hden, hone, div_le_div_iff₀ (by positivity) honepos]
  -- `[k-1 ℓ](2^ℓ - 1) = [k-1 ℓ-1](2^{k-ℓ} - 1) ≤ 2^{k-ℓ}[k-1 ℓ-1]`.
  nlinarith [hrec, hgj, hpow]

omit [Fintype V] [DecidableEq V] in
/-- Lemma 4.2's coefficient is nonnegative: by Fact 2.11 its denominator is
`[k ℓ] - [k-1 ℓ] = 2^{k-ℓ}·[k-1 ℓ-1] > 0`. -/
theorem lemma42_coeff_nonneg (hell : 0 < ell) (hk : ell < Module.finrank F2 V) :
    (0 : ℝ) ≤ (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
        / ((gauss2 (Module.finrank F2 V) ell : ℝ)
            - (gauss2 (Module.finrank F2 V - 1) ell : ℝ)) := by
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F2 V = m + 1 := ⟨Module.finrank F2 V - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, ell = j + 1 := ⟨ell - 1, by omega⟩
  have hjm : j ≤ m := by omega
  rw [hm, Nat.add_sub_cancel]
  have hden : (gauss2 (m + 1) (j + 1) : ℝ) - (gauss2 m (j + 1) : ℝ)
      = (2 : ℝ) ^ (m - j) * (gauss2 m j : ℝ) := by
    rw [gauss2_succ_succ]
    push_cast
    ring
  have hgj : (0 : ℝ) < (gauss2 m j : ℝ) := by exact_mod_cast gauss2_pos hjm
  rw [hden]
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-! ## Pairs of vectors over `F₂`

Three facts about `Span{x, y}` used by §7's level-two functions
(`Grassmann.NonExpanding.Level2.Setup`) and by Appendix E's fibre count.
-/

omit [Fintype V] [DecidableEq V] in
/-- In an `F₂`-module every element is its own negative. -/
theorem add_self_eq_zero_f2 (x : V) : x + x = 0 := by
  have h : (2 : F2) • x = x + x := two_smul F2 x
  rw [show (2 : F2) = 0 by decide, zero_smul] at h
  exact h.symm

omit [Fintype V] [DecidableEq V] in
/-- `Span{x, x+u} = Span{x, u}`: each generating set sits inside the other's span, using
`x + (x + u) = u`. -/
theorem span_pair_add (x u : V) :
    Submodule.span F2 ({x, x + u} : Set V) = Submodule.span F2 ({x, u} : Set V) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro w (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · rintro w (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · have hmem : x + (x + w) ∈ Submodule.span F2 ({x, x + w} : Set V) :=
        add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      rwa [← add_assoc, add_self_eq_zero_f2, zero_add] at hmem

omit [Fintype V] [DecidableEq V] in
/-- Over `F₂` a pair spans a *plane* exactly when neither vector is zero and they differ:
the four elements `0, x, z, x+z` are then distinct.  Stated with `z ≠ 0` fixed, so the
condition on `x` is `x ∉ {0, z}`. -/
theorem finrank_span_pair_eq_two_iff {x z : V} (hz : z ≠ 0) :
    Module.finrank F2 (Submodule.span F2 ({x, z} : Set V)) = 2 ↔ x ≠ 0 ∧ x ≠ z := by
  classical
  have hspan : Submodule.span F2 ({x, z} : Set V)
      = Submodule.span F2 ({x} : Set V) ⊔ Submodule.span F2 ({z} : Set V) := by
    rw [Set.insert_eq, Submodule.span_union]
  have hz1 : Module.finrank F2 (Submodule.span F2 ({z} : Set V)) = 1 :=
    finrank_span_singleton hz
  rw [hspan]
  by_cases hx0 : x = 0
  · subst hx0
    rw [Submodule.span_zero_singleton, bot_sup_eq, hz1]
    simp
  by_cases hxz : x = z
  · subst hxz
    rw [sup_idem, hz1]
    simp
  · have hx1 : Module.finrank F2 (Submodule.span F2 ({x} : Set V)) = 1 :=
      finrank_span_singleton hx0
    -- Two distinct lines meet in `⊥`.
    have hinf : Submodule.span F2 ({x} : Set V) ⊓ Submodule.span F2 ({z} : Set V) = ⊥ := by
      refine le_antisymm (fun w hw => ?_) bot_le
      obtain ⟨hwx, hwz⟩ := Submodule.mem_inf.mp hw
      rcases eq_zero_or_eq_of_mem_span_singleton hwx with rfl | rfl
      · exact Submodule.zero_mem _
      · rcases eq_zero_or_eq_of_mem_span_singleton hwz with h | h
        · exact absurd h hx0
        · exact absurd h hxz
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F2 ({x} : Set V)) (Submodule.span F2 ({z} : Set V))
    rw [hinf, finrank_bot, hx1, hz1] at hsum
    simp only [hx0, hxz, ne_eq, not_false_eq_true, and_self, iff_true]
    omega

/-! ## Parseval on the hypercube -/

omit [Fintype V] [DecidableEq V] in
/-- In an `F₂`-module every element is its own negative, so `x + y = 0 ↔ y = x`. -/
theorem add_eq_zero_iff_eq_f2 (x y : V) : x + y = 0 ↔ y = x := by
  have hself : ∀ z : V, z + z = 0 := fun z => by
    have h : (2 : F2) • z = z + z := two_smul F2 z
    rw [show (2 : F2) = 0 by decide, zero_smul] at h
    exact h.symm
  constructor
  · intro h
    have h2 : x + (x + y) = x + 0 := by rw [h]
    rwa [← add_assoc, hself x, zero_add, add_zero] at h2
  · rintro rfl
    exact hself y

omit [DecidableEq V] in
/-- **Dual orthogonality.**  `∑_φ χ_φ(z) = 0` for `z ≠ 0`.

Evaluation at `z`, `φ ↦ φ z`, is itself a linear functional — on the dual space this
time — and it is nonzero exactly when `z` is (`Module.forall_dual_apply_eq_zero_iff`).  So
`avg_f2Sign_linearMap_eq_zero_of_ne_zero`, applied to `V →ₗ[F₂] F₂`, gives the result. -/
theorem sum_f2Sign_apply_eq_zero {z : V} (hz : z ≠ 0) :
    ∑ φ : V →ₗ[F2] F2, f2Sign (φ z) = 0 := by
  have hne : (LinearMap.applyₗ (R := F2) (M₂ := F2) z) ≠ 0 := by
    intro h
    refine hz ((Module.forall_dual_apply_eq_zero_iff F2 z).mp fun φ => ?_)
    simpa using LinearMap.congr_fun h φ
  have havg := avg_f2Sign_linearMap_eq_zero_of_ne_zero (V := V →ₗ[F2] F2) hne
  unfold Probability.avg at havg
  have hDpos : 0 < Fintype.card (V →ₗ[F2] F2) := Fintype.card_pos
  rcases div_eq_zero_iff.mp havg with h | h
  · simpa using h
  · exact absurd (Nat.cast_eq_zero.mp h) hDpos.ne'

omit [DecidableEq V] in
/-- `|V*| = |V|`: the dual of a finite `F₂`-space has the same dimension, hence the same
size. -/
theorem card_dual_eq_card : Fintype.card (V →ₗ[F2] F2) = Fintype.card V := by
  have h1 : Nat.card (V →ₗ[F2] F2) = 2 ^ Module.finrank F2 (V →ₗ[F2] F2) :=
    card_eq_two_pow_finrank
  have h2 : Nat.card V = 2 ^ Module.finrank F2 V := card_eq_two_pow_finrank
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1, h2,
    Subspace.dual_finrank_eq]

omit [DecidableEq V] in
/-- The orthogonality relation in the form used for Parseval:
`∑_φ (∑_x f(x) χ_φ(x))² = |V| ∑_x f(x)²`. -/
theorem sum_sq_fourier_sum (f : V → ℝ) :
    ∑ φ : V →ₗ[F2] F2, (∑ x : V, f x * f2Sign (φ x)) ^ 2
      = (Fintype.card V : ℝ) * ∑ x : V, f x ^ 2 := by
  classical
  -- Expand each square as a double sum and merge the two characters into `χ_φ(x + y)`.
  have hsq : ∀ φ : V →ₗ[F2] F2, (∑ x : V, f x * f2Sign (φ x)) ^ 2
      = ∑ x : V, ∑ y : V, f x * f y * f2Sign (φ (x + y)) := by
    intro φ
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [map_add, f2Sign_add]; ring
  rw [Finset.sum_congr rfl fun φ _ => hsq φ]
  -- Swap the character sum inside.
  rw [Finset.sum_comm]
  have hinner : ∀ x : V, ∑ φ : V →ₗ[F2] F2, ∑ y : V, f x * f y * f2Sign (φ (x + y))
      = (Fintype.card V : ℝ) * f x ^ 2 := by
    intro x
    rw [Finset.sum_comm]
    have hy : ∀ y : V, ∑ φ : V →ₗ[F2] F2, f x * f y * f2Sign (φ (x + y))
        = f x * f y * (if y = x then (Fintype.card V : ℝ) else 0) := by
      intro y
      rw [← Finset.mul_sum]
      congr 1
      by_cases hxy : y = x
      · subst hxy
        rw [ite_eq_left rfl]
        have : ∀ φ : V →ₗ[F2] F2, f2Sign (φ (y + y)) = 1 := by
          intro φ
          rw [(add_eq_zero_iff_eq_f2 y y).mpr rfl, map_zero, f2Sign_zero]
        rw [Finset.sum_congr rfl fun φ _ => this φ, Finset.sum_const, nsmul_eq_mul,
          mul_one, Finset.card_univ, card_dual_eq_card]
      · rw [ite_eq_right hxy]
        exact sum_f2Sign_apply_eq_zero (fun hcon => hxy ((add_eq_zero_iff_eq_f2 x y).mp hcon))
    have hcollapse : ∑ y : V, f x * f y * (if y = x then (Fintype.card V : ℝ) else 0)
        = f x * f x * (Fintype.card V : ℝ) := by
      rw [Finset.sum_eq_single x (fun y _ hy => by rw [ite_eq_right hy]; ring)
        (fun h => absurd (Finset.mem_univ x) h), ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun y _ => hy y, hcollapse]
    ring
  rw [Finset.sum_congr rfl fun x _ => hinner x, ← Finset.mul_sum]

omit [DecidableEq V] in
/-- Parseval for the hypercube Fourier expansion (used in §5.3 of the paper):
`E_x[f(x)²] = ∑_φ f̂(φ)²`. -/
theorem fourier_parseval (f : V → ℝ) :
    Probability.avg (fun x : V => f x ^ 2) = ∑ φ : V →ₗ[F2] F2, fourierCoeff f φ ^ 2 := by
  classical
  have hNpos : 0 < Fintype.card V := Fintype.card_pos
  have hNne : ((Fintype.card V : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hrhs : ∑ φ : V →ₗ[F2] F2, fourierCoeff f φ ^ 2
      = (∑ φ : V →ₗ[F2] F2, (∑ x : V, f x * f2Sign (φ x)) ^ 2)
        / (Fintype.card V : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun φ _ => by rw [fourierCoeff, Probability.avg, div_pow]
  rw [hrhs, sum_sq_fourier_sum, Probability.avg]
  field_simp

/-! ### The fourth moment

Rather than expanding a fourfold product directly, we pass through the autocorrelation
`g(z) = ∑_a f(a) f(a+z)`.  Its character sums are the *squares* of `f`'s
(`sum_autocorr_mul_f2Sign`), so `∑_φ f̂(φ)⁴` is `sum_sq_fourier_sum` applied to `g`, and the
combinatorics reduces to the single reindexing `z ↦ a + y`. -/

omit [DecidableEq V] in
/-- `∑_z g(z) χ_φ(z) = (∑_x f(x) χ_φ(x))²` for the autocorrelation `g(z) = ∑_a f(a) f(a+z)`.

Reindex the inner sum of `(∑_x f χ_φ)²` by `b = a + z`; the two characters then collapse,
because `χ_φ(a) χ_φ(a+z) = χ_φ(a)² χ_φ(z) = χ_φ(z)`. -/
theorem sum_autocorr_mul_f2Sign (f : V → ℝ) (φ : V →ₗ[F2] F2) :
    ∑ z : V, (∑ a : V, f a * f (a + z)) * f2Sign (φ z)
      = (∑ x : V, f x * f2Sign (φ x)) ^ 2 := by
  classical
  rw [sq, Finset.sum_mul_sum]
  have hb : ∀ a : V, ∑ b : V, f a * f2Sign (φ a) * (f b * f2Sign (φ b))
      = ∑ z : V, f a * f (a + z) * f2Sign (φ z) := by
    intro a
    rw [← Equiv.sum_comp (Equiv.addLeft a)
      (fun b => f a * f2Sign (φ a) * (f b * f2Sign (φ b)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    show f a * f2Sign (φ a) * (f (a + z) * f2Sign (φ (a + z)))
      = f a * f (a + z) * f2Sign (φ z)
    have hsq : f2Sign (φ a) * f2Sign (φ a) = 1 := by
      have := f2Sign_sq (φ a); rw [sq] at this; exact this
    rw [map_add, f2Sign_add]
    calc f a * f2Sign (φ a) * (f (a + z) * (f2Sign (φ a) * f2Sign (φ z)))
        = f2Sign (φ a) * f2Sign (φ a) * (f a * f (a + z) * f2Sign (φ z)) := by ring
      _ = f a * f (a + z) * f2Sign (φ z) := by rw [hsq, one_mul]
  rw [Finset.sum_congr rfl fun a _ => hb a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul]

omit [DecidableEq V] in
/-- `∑_z g(z)² = ∑_{x,y,w} f(x) f(y) f(w) f(x+y+w)`, again by the reindexing `z ↦ a + y`. -/
theorem sum_sq_autocorr (f : V → ℝ) :
    ∑ z : V, (∑ a : V, f a * f (a + z)) ^ 2
      = ∑ p : V × V × V, f p.1 * f p.2.1 * f p.2.2 * f (p.1 + p.2.1 + p.2.2) := by
  classical
  have hexp : ∀ z : V, (∑ a : V, f a * f (a + z)) ^ 2
      = ∑ a : V, ∑ b : V, f a * f (a + z) * (f b * f (b + z)) := fun z => by
    rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun z _ => hexp z, Finset.sum_comm]
  -- For fixed `a`, substitute `z = a + y`, so that `f (a + z)` becomes `f y`.
  have hsub : ∀ a b : V, ∑ z : V, f a * f (a + z) * (f b * f (b + z))
      = ∑ y : V, f a * f y * (f b * f (b + a + y)) := by
    intro a b
    rw [← Equiv.sum_comp (Equiv.addLeft a)
      (fun z => f a * f (a + z) * (f b * f (b + z)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    show f a * f (a + (a + y)) * (f b * f (b + (a + y)))
      = f a * f y * (f b * f (b + a + y))
    rw [show a + (a + y) = y from by
        rw [← add_assoc]; rw [(add_eq_zero_iff_eq_f2 a a).mpr rfl, zero_add],
      show b + (a + y) = b + a + y from by rw [add_assoc]]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => hsub a b, Finset.sum_comm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show b + a + y = a + y + b from by abel]
  ring

omit [DecidableEq V] in
/-- The convolution identity of §5.3 of the paper:
`E_{x,y,z}[f(x)f(y)f(z)f(x+y+z)] = ∑_φ f̂(φ)⁴`. -/
theorem fourier_fourth_convolution (f : V → ℝ) :
    Probability.avg (fun p : V × V × V => f p.1 * f p.2.1 * f p.2.2 * f (p.1 + p.2.1 + p.2.2))
      = ∑ φ : V →ₗ[F2] F2, fourierCoeff f φ ^ 4 := by
  classical
  have hNpos : 0 < Fintype.card V := Fintype.card_pos
  have hNne : ((Fintype.card V : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  set T : ℝ := ∑ p : V × V × V, f p.1 * f p.2.1 * f p.2.2 * f (p.1 + p.2.1 + p.2.2) with hT
  -- The right-hand side is `N · ∑_z g(z)² / N⁴`.
  have hrhs : ∑ φ : V →ₗ[F2] F2, fourierCoeff f φ ^ 4
      = (Fintype.card V : ℝ) * T / (Fintype.card V : ℝ) ^ 4 := by
    have hstep : ∀ φ : V →ₗ[F2] F2, fourierCoeff f φ ^ 4
        = (∑ z : V, (∑ a : V, f a * f (a + z)) * f2Sign (φ z)) ^ 2
          / (Fintype.card V : ℝ) ^ 4 := by
      intro φ
      rw [sum_autocorr_mul_f2Sign, fourierCoeff, Probability.avg, div_pow]
      ring
    rw [Finset.sum_congr rfl fun φ _ => hstep φ, ← Finset.sum_div,
      sum_sq_fourier_sum (fun z : V => ∑ a : V, f a * f (a + z)), sum_sq_autocorr]
  -- The left-hand side is `T / N³`.
  have hcard : (Fintype.card (V × V × V) : ℝ) = (Fintype.card V : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  rw [hrhs, Probability.avg, ← hT, hcard]
  field_simp

omit [DecidableEq V] in
/-- **The third-order correlation is nonnegative.**  It is `∑_φ f̂(φ)⁴` by
`fourier_fourth_convolution`.  This lets equation (4) replace the coefficient `[ℓ 3]/[k 3]` of
the `d = 3` fibre by the larger `[ℓ 1]³/2^{3k}` of the paper's `A₄`. -/
theorem correlation_nonneg (f : V → ℝ) :
    0 ≤ Probability.avg (fun p : V × V × V => f p.1 * f p.2.1 * f p.2.2 * f (p.1 + p.2.1 + p.2.2)) := by
  rw [fourier_fourth_convolution f]
  exact Finset.sum_nonneg fun φ _ => by positivity

omit [DecidableEq V] in
/-- The unnormalized form of `correlation_nonneg`. -/
theorem sum_correlation_nonneg (f : V → ℝ) :
    0 ≤ ∑ p : V × V × V, f p.1 * f p.2.1 * f p.2.2 * f (p.1 + p.2.1 + p.2.2) := by
  have hcard : (0 : ℝ) < (Fintype.card (V × V × V) : ℝ) := by
    have : 0 < Fintype.card (V × V × V) := Fintype.card_pos
    exact_mod_cast this
  have h := correlation_nonneg f
  rw [Probability.avg, le_div_iff₀ hcard, zero_mul] at h
  exact h


end Hypercube

end Grassmann.NonExpanding
