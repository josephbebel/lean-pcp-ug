import Grassmann.NonExpanding.Level2.Setup
import Grassmann.NonExpanding.Level1.Improved
import Grassmann.NonExpanding.Level1.Main

/-!
# The level-two argument and Theorem 3.7 (TR17-094 §7.3–§7.5)

This file formalizes §7.3–§7.5 of Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding
Sets in Grassmann Graphs* (ECCC TR17-094).  Section 7.3 expands `E_L[F_{≈2}[L]⁴]` and groups
the resulting products `f₂(K) f₂(M) f₂(P) f₂(Q)` by their *total dimension* `dim(K ⊕ M ⊕ P ⊕ Q)`
(Definition 7.11) and its formal counterpart (Definition 7.12).
Lemma 7.13 is the bookkeeping identity

`E_L[F_{≈2}[L]⁴] = ∑_{d=2}^{8} a_d(ℓ) 2^{dℓ} E_{dim(K⊕M⊕P⊕Q)=d}[f₂(K)f₂(M)f₂(P)f₂(Q)]`
with `|a_d(ℓ)| ≤ 2^{4d}`,

and §7.3.1–§7.4.6 bound each of the seven classes by one of five arguments (essentially
zero, error term, two-dimensional zoom-in, reduce to level one by zoom-in, reduce by
zoom-out, or a zoom-in/zoom-out combination).

Section 7.5 combines Lemma 6.4 at `r = 2` (the lower bound `η⁵/(2^{10}δ⁴)`) with
those upper bounds to prove Theorem 7.17, from which Theorem 3.7 follows by §E.2.

**Contents.**

* **The shape vocabulary** of Definition 7.12 — `octoWeight`, `coordMap`,
  `IsShape`, `OctoGood`, `permBlocks` — which every individual case bound needs before it
  can be phrased.
* **§7.3's six argument types**, one declaration each: §7.3.2 (`abs_avg_mul_le_of_sq_eq`
  and `section732_norm_bound`, Lemma 7.15's Cauchy–Schwarz step and its arithmetic tail),
  §7.3.3 (`section733_bound`), §7.3.4 (`section734`, `section734_sup`), §7.3.5
  (`section735_bound`), §7.3.6 (`section736_bound`, and `section736_sharp` with the
  exact-coefficient argument in note E77), §7.3.7 (`section737`), §7.3.8 (`section738`,
  `section738_sharp`), plus **§7.3.9** (`section739`) and **§7.3.10** (`section7310`), two
  argument types §7.4.6 needs and the paper never states (errata E75, E76).
* **Lemmas 7.14, 7.15, 7.16** and §7.4's seven classes by total dimension
  (`avg_octoWeight_dim_two` … `avg_octoWeight_eq_zero_dim_seven`), collected into the single
  function `classBound` by `abs_avg_octoWeight_le_classBound`.
* **The normalization**, `abs_avg_FApprox_two_pow_four_collapsed` and
  `avg_FApprox_two_pow_four_le_of_classBound`.  This does *not* go through Lemma 7.13's
  `a_d(ℓ)`: it is shorter and sharper, costing `2^{8d-d²} ≤ 2^{16}` where `a_d` costs
  `2^{4d} ≤ 2^{32}`.  `lemma713` is proved separately, as the paper's own bookkeeping.
* **The exact-coefficient argument in note E77**: `restrictI`/`restrictW` (Definition 7.7's interval form),
  `lemma74_exact` with the three exact coefficients `l74alpha`/`l74beta`/`l74gamma`,
  `claim79_row_sharp`, `abs_fourierCoeff2_le_sharp`, without which §7.3.6's row bound is
  `2^ℓ` too weak and the `d = 5` class does not close.
* **`equation21`**, the single inequality all of that adds up to, and **§7.5**:
  `eq21_err_absorb`, `theorem717_arith`, `theorem717`.

Two plane-indexed norms are recorded here because every class of §7.3–§7.4 uses them:
`abs_fApprox_two_le` (Claim 7.9 on planes, `‖f_{≈2}‖_∞ ≤ 4ε`) and — already available as
`claim62` at `r = 2` — `‖f_{≈2}‖₂² = η/[ℓ 2] + O(2^{13ℓ⁴-⌊k/2⌋})`.  Note that `claim710` is
the `V × V` form of the latter; the plane form is `claim62`, not `claim710`.
-/

noncomputable section

namespace Grassmann.NonExpanding

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell : ℕ}

section Level2Main

variable [Fintype V] [DecidableEq V]

/-- A quadruple of `2`-dimensional subspaces, the index of the sums of §7.3. -/
abbrev Quad (V : Type u) [AddCommGroup V] [Module F2 V] : Type u :=
  GrVertex 2 V × GrVertex 2 V × GrVertex 2 V × GrVertex 2 V

/-- **TR17-094 Definition 7.11**.  The *total dimension* of the term
`f₂(K) f₂(M) f₂(P) f₂(Q)` is `dim(K ⊕ M ⊕ P ⊕ Q)`. -/
def totalDim (q : Quad V) : ℕ :=
  Module.finrank F2
    ((((q.1 : Submodule F2 V) ⊔ (q.2.1 : Submodule F2 V))
      ⊔ ((q.2.2.1 : Submodule F2 V) ⊔ (q.2.2.2 : Submodule F2 V)) : Submodule F2 V))

/-- The product `f₂(K) f₂(M) f₂(P) f₂(Q)` of §7.3. -/
def quadProduct (ell : ℕ) (F : GrVertex ell V → ℝ) (q : Quad V) : ℝ :=
  fApprox ell F 2 q.1 * fApprox ell F 2 q.2.1
    * fApprox ell F 2 q.2.2.1 * fApprox ell F 2 q.2.2.2

/-- The same product for an arbitrary function on `2`-spaces. -/
def quadProduct' (g : GrVertex 2 V → ℝ) (q : Quad V) : ℝ :=
  g q.1 * g q.2.1 * g q.2.2.1 * g q.2.2.2

/-! ### The quadruple expansion of Lemma 7.13 -/

/-- The joint span of a quadruple of `2`-spaces. -/
def quadSpan (q : Quad V) : Submodule F2 V :=
  (((q.1 : Submodule F2 V) ⊔ (q.2.1 : Submodule F2 V))
    ⊔ ((q.2.2.1 : Submodule F2 V) ⊔ (q.2.2.2 : Submodule F2 V)))

omit [Fintype V] [DecidableEq V] in
/-- A quadruple's total dimension is the rank of its span, by definition. -/
theorem totalDim_eq_finrank_quadSpan (q : Quad V) :
    totalDim q = Module.finrank F2 (quadSpan q) := rfl

omit [Fintype V] [DecidableEq V] in
/-- Expanding a fourth power of a sum into a quadruple sum. -/
theorem sum_pow_four (s : Finset (GrVertex 2 V)) (g : GrVertex 2 V → ℝ) :
    (∑ K ∈ s, g K) ^ 4
      = ∑ K ∈ s, ∑ M ∈ s, ∑ P ∈ s, ∑ Q ∈ s, g K * g M * g P * g Q := by
  calc (∑ K ∈ s, g K) ^ 4
      = (∑ K ∈ s, g K) * (∑ M ∈ s, g M) * ((∑ P ∈ s, g P) * (∑ Q ∈ s, g Q)) := by ring
    _ = ∑ K ∈ s, ∑ M ∈ s, ∑ P ∈ s, ∑ Q ∈ s, g K * g M * g P * g Q := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun M _ =>
          Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring

omit [Fintype V] [DecidableEq V] in
/-- A quadruple lies inside `L` exactly when its joint span does. -/
theorem quadSpan_le_iff (q : Quad V) (L : GrVertex ell V) :
    quadSpan q ≤ (L : Submodule F2 V) ↔
      ((q.1 : Submodule F2 V) ≤ (L : Submodule F2 V)
        ∧ (q.2.1 : Submodule F2 V) ≤ (L : Submodule F2 V))
        ∧ ((q.2.2.1 : Submodule F2 V) ≤ (L : Submodule F2 V)
          ∧ (q.2.2.2 : Submodule F2 V) ≤ (L : Submodule F2 V)) := by
  rw [quadSpan, sup_le_iff, sup_le_iff, sup_le_iff]

/-- The quadruples inside `L`, as a product `Finset`. -/
def quadsBelow (L : GrVertex ell V) : Finset (Quad V) :=
  (subVertices 2 L) ×ˢ (subVertices 2 L) ×ˢ (subVertices 2 L) ×ˢ (subVertices 2 L)

omit [DecidableEq V] in
/-- The quadruples below `L` are exactly those whose span sits inside `L`. -/
theorem mem_quadsBelow {q : Quad V} {L : GrVertex ell V} :
    q ∈ quadsBelow L ↔ quadSpan q ≤ (L : Submodule F2 V) := by
  rw [quadsBelow, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    mem_subVertices, mem_subVertices, mem_subVertices, mem_subVertices, quadSpan_le_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `∑_L F_{≈2}[L]⁴` regroups as a sum over *all* quadruples of `2`-spaces, each weighted by
the number of `ℓ`-spaces above its joint span. -/
theorem sum_levelLift_pow_four (g : GrVertex 2 V → ℝ) :
    ∑ L : GrVertex ell V, levelLift 2 ell g L ^ 4
      = ∑ q : Quad V, quadProduct' g q * ((grSlice ell (quadSpan q) ⊤).card : ℝ) := by
  classical
  have hstep1 : ∀ L : GrVertex ell V,
      levelLift 2 ell g L ^ 4 = ∑ q ∈ quadsBelow L, quadProduct' g q := by
    intro L
    rw [levelLift, sum_pow_four, quadsBelow]
    simp only [Finset.sum_product]
    rfl
  rw [Finset.sum_congr rfl fun L _ => hstep1 L]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset (GrVertex ell V)))
    (t := fun L : GrVertex ell V => quadsBelow L)
    (t' := (Finset.univ : Finset (Quad V)))
    (s' := fun q : Quad V => grSlice ell (quadSpan q) ⊤)
    (f := fun (_ : GrVertex ell V) (q : Quad V) => quadProduct' g q)
    (fun L q => by
      rw [mem_quadsBelow, mem_grSlice]
      exact ⟨fun h => ⟨⟨h.2, le_top⟩, Finset.mem_univ _⟩,
        fun h => ⟨Finset.mem_univ _, h.1.1⟩⟩)]
  exact Finset.sum_congr rfl fun q _ => by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [DecidableEq V] in
/-- Subadditivity of rank under join, from mathlib's modular-law identity. -/
theorem finrank_sup_le' (A B : Submodule F2 V) :
    Module.finrank F2 ((A ⊔ B : Submodule F2 V))
      ≤ Module.finrank F2 A + Module.finrank F2 B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

omit [DecidableEq V] in
/-- The total dimension of a quadruple of `2`-spaces lies in `[2, 8]`. -/
theorem totalDim_mem_Icc (q : Quad V) : totalDim q ∈ Finset.Icc 2 8 := by
  rw [Finset.mem_Icc, totalDim_eq_finrank_quadSpan]
  constructor
  · have h : Module.finrank F2 (q.1 : Submodule F2 V) ≤ Module.finrank F2 (quadSpan q) :=
      Submodule.finrank_mono (le_trans le_sup_left le_sup_left)
    rw [q.1.2] at h
    exact h
  · have h1 := finrank_sup_le' (q.1 : Submodule F2 V) (q.2.1 : Submodule F2 V)
    have h2 := finrank_sup_le' (q.2.2.1 : Submodule F2 V) (q.2.2.2 : Submodule F2 V)
    have h3 := finrank_sup_le'
      (((q.1 : Submodule F2 V) ⊔ (q.2.1 : Submodule F2 V) : Submodule F2 V))
      (((q.2.2.1 : Submodule F2 V) ⊔ (q.2.2.2 : Submodule F2 V) : Submodule F2 V))
    rw [q.1.2, q.2.1.2] at h1
    rw [q.2.2.1.2, q.2.2.2.2] at h2
    rw [quadSpan]
    omega

/-- The number of `ℓ`-spaces above a `d`-dimensional subspace: `[k-d, ℓ-d]`, or `0` when
`d > ℓ`. -/
def quadWeight (k ell d : ℕ) : ℕ := if d ≤ ell then gauss2 (k - d) (ell - d) else 0

omit [DecidableEq V] in
/-- The number of `ℓ`-spaces above a quadruple's span depends only on that span's
dimension — this is what makes the fibre decomposition by `totalDim` exact. -/
theorem card_grSlice_quadSpan (q : Quad V) :
    (grSlice ell (quadSpan q) ⊤).card
      = quadWeight (Module.finrank F2 V) ell (totalDim q) := by
  rw [quadWeight, totalDim_eq_finrank_quadSpan]
  split_ifs with h
  · exact card_grSlice_top ell _ h
  · exact card_grSlice_top_eq_zero ell _ (by omega)

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The grouped form of `sum_levelLift_pow_four`: collect the quadruples by total
dimension, on which the weight depends only. -/
theorem sum_levelLift_pow_four_grouped (g : GrVertex 2 V → ℝ) :
    ∑ L : GrVertex ell V, levelLift 2 ell g L ^ 4
      = ∑ d ∈ Finset.Icc 2 8, (quadWeight (Module.finrank F2 V) ell d : ℝ)
          * ∑ q ∈ Finset.univ.filter (fun q : Quad V => totalDim q = d),
              quadProduct' g q := by
  classical
  rw [sum_levelLift_pow_four]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Quad V => totalDim q)
    (fun q _ => totalDim_mem_Icc q)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_filter] at hq
  rw [card_grSlice_quadSpan, hq.2, mul_comm]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Every quadruple of total dimension `d` sits inside a `d`-space, so there are at most
`[k d]·[d 2]⁴` of them. -/
theorem card_totalDim_fiber_le (d : ℕ) :
    (Finset.univ.filter (fun q : Quad V => totalDim q = d)).card
      ≤ gauss2 (Module.finrank F2 V) d * gauss2 d 2 ^ 4 := by
  classical
  have hsub : Finset.univ.filter (fun q : Quad V => totalDim q = d)
      ⊆ (Finset.univ : Finset (GrVertex d V)).biUnion (fun W => quadsBelow W) := by
    intro q hq
    have hd : Module.finrank F2 (quadSpan q) = d := (Finset.mem_filter.mp hq).2
    refine Finset.mem_biUnion.mpr ⟨(⟨quadSpan q, hd⟩ : GrVertex d V), Finset.mem_univ _, ?_⟩
    exact mem_quadsBelow.mpr le_rfl
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  have hcard : ∀ W : GrVertex d V, (quadsBelow W).card = gauss2 d 2 ^ 4 := by
    intro W
    rw [quadsBelow, Finset.card_product, Finset.card_product, Finset.card_product,
      card_subVertices]
    ring
  rw [Finset.sum_congr rfl fun W _ => hcard W, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]

/-- The `ℕ` bound behind Lemma 7.13's `|a_d| ≤ 2^{4d}`:
`[ℓ d]·[d 2]⁴ ≤ 2^{4d}·2^{dℓ}` for `2 ≤ d ≤ ℓ`. -/
theorem quadCoef_count {ell d : ℕ} (hd : 2 ≤ d) (hdl : d ≤ ell) :
    gauss2 ell d * gauss2 d 2 ^ 4 ≤ 2 ^ (4 * d) * 2 ^ (d * ell) := by
  have h1 : gauss2 ell d ≤ 2 ^ (d * (ell - d) + d) := gauss2_le_two_pow_tight ell d
  have h2 : gauss2 d 2 ^ 4 ≤ (2 ^ (2 * (d - 2) + 2)) ^ 4 :=
    Nat.pow_le_pow_left (gauss2_le_two_pow_tight d 2) 4
  have h3 : (2 : ℕ) ^ (d * (ell - d) + d) * (2 ^ (2 * (d - 2) + 2)) ^ 4
      = 2 ^ (d * (ell - d) + d + 4 * (2 * (d - 2) + 2)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hexp : d * (ell - d) + d + 4 * (2 * (d - 2) + 2) ≤ 4 * d + d * ell := by
    obtain ⟨e, he⟩ : ∃ e, ell = d + e := ⟨ell - d, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
    subst he
    subst hc
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    have hcc : c ≤ c * c + 2 := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · omega
      · have h := Nat.le_mul_of_pos_left c hc
        omega
    nlinarith [hcc]
  calc gauss2 ell d * gauss2 d 2 ^ 4
      ≤ 2 ^ (d * (ell - d) + d) * (2 ^ (2 * (d - 2) + 2)) ^ 4 := Nat.mul_le_mul h1 h2
    _ = 2 ^ (d * (ell - d) + d + 4 * (2 * (d - 2) + 2)) := h3
    _ ≤ 2 ^ (4 * d + d * ell) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 2 ^ (4 * d) * 2 ^ (d * ell) := pow_add 2 _ _

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **TR17-094 Lemma 7.13**.  The fourth moment of `F_{≈2}` decomposes over the
total dimension `d = dim(K ⊕ M ⊕ P ⊕ Q) ∈ {2, …, 8}`, with coefficients
`|a_d(ℓ)| ≤ 2^{4d}`.

The coefficient is explicit: `a_d = [k-d, ℓ-d]·N_d / ([k ℓ]·2^{dℓ})`, where `N_d` is the
number of quadruples of total dimension `d`.  Its bound is the counting
`N_d ≤ [k d]·[d 2]⁴` (`card_totalDim_fiber_le`) together with
`[k d]·[k-d, ℓ-d] = [k ℓ]·[ℓ d]` (`gauss2_subset_subset`) and `[ℓ d]·[d 2]⁴ ≤ 2^{4d}·2^{dℓ}`
(`quadCoef_count`).

The hypothesis is `2 < ℓ`, not `2 ≤ ℓ`: at `ℓ = 2` Definition 2.24 takes its subtractive
branch and `F_{≈2}` is not a lift. -/
theorem lemma713 (hell : 2 < ell) (F : GrVertex ell V → ℝ) :
    ∃ a : ℕ → ℝ, (∀ d, |a d| ≤ (2 : ℝ) ^ (4 * d)) ∧
      Probability.avg (fun L => FApprox ell F 2 L ^ 4)
        = ∑ d ∈ Finset.Icc 2 8, a d * (2 : ℝ) ^ (d * ell) *
            Probability.avgOn (Finset.univ.filter fun q : Quad V => totalDim q = d)
              (quadProduct ell F) := by
  classical
  set k := Module.finrank F2 V with hkdef
  set g : GrVertex 2 V → ℝ := fApprox ell F 2 with hgdef
  set N : ℝ := (Fintype.card (GrVertex ell V) : ℝ) with hNdef
  set Nd : ℕ → ℕ := fun d => (Finset.univ.filter (fun q : Quad V => totalDim q = d)).card
    with hNddef
  set W : ℕ → ℕ := fun d => quadWeight k ell d with hWdef
  set S : ℕ → ℝ := fun d =>
    ∑ q ∈ Finset.univ.filter (fun q : Quad V => totalDim q = d), quadProduct' g q with hSdef
  have hQP : quadProduct ell F = quadProduct' g := rfl
  have hNcard : N = (gauss2 k ell : ℝ) := by
    rw [hNdef, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  refine ⟨fun d => if d ∈ Finset.Icc 2 8 then
    (W d : ℝ) * (Nd d : ℝ) / (N * (2 : ℝ) ^ (d * ell)) else 0, ?_, ?_⟩
  · -- `|a_d| ≤ 2^{4d}`.
    intro d
    dsimp only
    split_ifs with hd
    · rw [Finset.mem_Icc] at hd
      have hnn : (0 : ℝ) ≤ (W d : ℝ) * (Nd d : ℝ) / (N * (2 : ℝ) ^ (d * ell)) := by
        refine div_nonneg (by positivity) ?_
        rw [hNdef]
        positivity
      rw [abs_of_nonneg hnn]
      rcases eq_or_lt_of_le (Nat.zero_le (Fintype.card (GrVertex ell V))) with hz | hpos
      · rw [hNdef, ← hz]
        norm_num
      · have hNpos : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast hpos
        rw [div_le_iff₀ (by positivity)]
        -- `W_d · N_d ≤ 2^{4d} · [k ℓ] · 2^{dℓ}` in `ℕ`.
        have hkey : W d * Nd d ≤ 2 ^ (4 * d) * (gauss2 k ell * 2 ^ (d * ell)) := by
          rcases Nat.lt_or_ge ell d with hlt | hge
          · rw [hWdef]
            simp only [quadWeight, ite_eq_right (by omega : ¬ d ≤ ell), Nat.zero_mul]
            exact Nat.zero_le _
          · have hWval : W d = gauss2 (k - d) (ell - d) := by
              rw [hWdef]
              simp only [quadWeight, ite_eq_left hge]
            have hfib := card_totalDim_fiber_le (V := V) d
            have hstep : W d * Nd d
                ≤ gauss2 (k - d) (ell - d) * (gauss2 k d * gauss2 d 2 ^ 4) := by
              rw [hWval]
              exact Nat.mul_le_mul_left _ hfib
            have hid : gauss2 k ell * gauss2 ell d = gauss2 k d * gauss2 (k - d) (ell - d) :=
              gauss2_subset_subset k ell d hge
            have hrearr : gauss2 (k - d) (ell - d) * (gauss2 k d * gauss2 d 2 ^ 4)
                = gauss2 k ell * (gauss2 ell d * gauss2 d 2 ^ 4) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (gauss2 (k - d) (ell - d)) (gauss2 k d),
                ← hid, Nat.mul_assoc]
            have hcnt := quadCoef_count (ell := ell) (d := d) hd.1 hge
            calc W d * Nd d
                ≤ gauss2 (k - d) (ell - d) * (gauss2 k d * gauss2 d 2 ^ 4) := hstep
              _ = gauss2 k ell * (gauss2 ell d * gauss2 d 2 ^ 4) := hrearr
              _ ≤ gauss2 k ell * (2 ^ (4 * d) * 2 ^ (d * ell)) :=
                  Nat.mul_le_mul_left _ hcnt
              _ = 2 ^ (4 * d) * (gauss2 k ell * 2 ^ (d * ell)) := by ring
        have hkeyR : (W d : ℝ) * (Nd d : ℝ)
            ≤ (2 : ℝ) ^ (4 * d) * ((gauss2 k ell : ℝ) * (2 : ℝ) ^ (d * ell)) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hkey
          push_cast at h
          exact h
        rw [hNcard]
        linarith [hkeyR]
    · simp
  · -- The identity.
    have hFA : ∀ L : GrVertex ell V, FApprox ell F 2 L = levelLift 2 ell g L := by
      intro L
      rw [FApprox, ite_eq_left hell]
    have hLHS : Probability.avg (fun L : GrVertex ell V => FApprox ell F 2 L ^ 4)
        = (∑ d ∈ Finset.Icc 2 8, (W d : ℝ) * S d) / N := by
      unfold Probability.avg
      rw [Finset.sum_congr rfl (fun L _ => by rw [hFA L] :
        ∀ L ∈ (Finset.univ : Finset (GrVertex ell V)),
          FApprox ell F 2 L ^ 4 = levelLift 2 ell g L ^ 4),
        sum_levelLift_pow_four_grouped]
    rw [hLHS, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    dsimp only
    rw [ite_eq_left hd, hQP]
    unfold Probability.avgOn
    split_ifs with hcard
    · have hS0 : S d = 0 := by
        rw [hSdef]
        simp only
        rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
      rw [hS0, mul_zero, zero_div, mul_zero]
    · have hNdne : ((Nd d : ℝ)) ≠ 0 := by
        rw [hNddef]
        exact_mod_cast hcard
      have hSval : ∑ q ∈ Finset.univ.filter (fun q : Quad V => totalDim q = d),
          quadProduct' g q = S d := rfl
      rw [hSval]
      rcases eq_or_ne N 0 with hN0 | hN0
      · rw [hN0]
        simp
      · field_simp
        ring

/-! ## §7.3–§7.4: the case analysis

Lemmas 7.14, 7.15 and 7.16, together with the roughly
twenty-five individual bounds of §7.3.1–§7.4.6, are inequalities about a *formal shape* of the
quadruple `(K, M, P, Q)`: subspaces of the formal `Span{x₁, …, x₈}` of Definition 7.12.  The
sections below build that vocabulary and prove the bounds.  Lemmas 7.14 and 7.16 are stated as
such (`sum_octoWeight_eq_zero_of_notLe`, `lemma716`); Lemma 7.15 appears as its Cauchy–Schwarz
step `abs_avg_mul_le_of_sq_eq` and the rank-four pairing bounds
`abs_avg_octoWeight_le_rank_four_pair01` etc.  What they collectively deliver is `equation21`,
which is proved from six per-class estimates.
-/

/-! ### §7.3.3: the two-dimensional zoom-in

`2^{2ℓ}·E_K[f_{≈2}(K)⁴] ≤ 2^{2ℓ}‖f_{≈2}‖₂²‖f_{≈2}‖_∞² ≤ 160ηε² + O(2^{2ℓ+16ℓ⁴-⌊k/2⌋})`.

This is the only class of §7.3 whose bound is a single line, and it is the first of the
roughly twenty-five that §7.4 sums.  Its two inputs — `‖f_{≈2}‖_∞ ≤ 4ε` (Claim 7.9) and
`‖f_{≈2}‖₂² = η/[ℓ 2] + O(2^{13ℓ⁴-⌊k/2⌋})` (Claim 6.2 at `r = 2`) — are what every other
class needs too, so they are recorded here as plane-indexed lemmas. -/

/-- Monotonicity of the finite average. -/
theorem avg_le_avg {alpha : Type*} [Fintype alpha] {f g : alpha → ℝ} (h : ∀ x, f x ≤ g x) :
    Probability.avg f ≤ Probability.avg g := by
  classical
  unfold Probability.avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- **Claim 7.9 on planes**.  `|f_{≈2}(K)| ≤ 4ε` for every plane `K`, the
plane-indexed form of `claim79_sup`. -/
theorem abs_fApprox_two_le (hell : 2 ≤ ell) (hk : ell ≤ Module.finrank F2 V)
    {eps : ℝ} {F : GrVertex ell V → ℝ} (hpr : PseudorandomFun ell 2 eps F)
    (P : GrVertex 2 V) : |fApprox ell F 2 P| ≤ 4 * eps := by
  classical
  -- A plane is spanned by six ordered pairs, so at least one.
  obtain ⟨p, hp⟩ : (Finset.univ.filter (fun p : V × V =>
      Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V)
      ∧ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2)).Nonempty := by
    rw [← Finset.card_pos, card_pairs_spanning P]
    norm_num
  obtain ⟨-, hspan, hdim⟩ := Finset.mem_filter.mp hp
  obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp hdim
  have hval : fApprox2 ell F p.1 p.2 = fApprox ell F 2 P := by
    unfold fApprox2
    rw [dite_eq_right hx0, dite_eq_right (show ¬(p.2 = 0 ∨ p.2 = p.1) from fun h =>
      h.elim hy0 fun hc => hxy hc.symm), dite_eq_left hdim]
    exact congrArg _ (Subtype.ext hspan)
  rw [← hval]
  exact claim79_sup hell hk F hpr p.1 p.2

/-- `2^{2ℓ} ≤ 10·[ℓ 2]` for `ℓ ≥ 3`, the constant behind the `10η` of §7.3.3. -/
theorem two_pow_two_le_ten_gauss2_two {ell : ℕ} (hell : 3 ≤ ell) :
    (2 : ℝ) ^ (2 * ell) ≤ 10 * (gauss2 ell 2 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ell = m + 2 := ⟨ell - 2, by omega⟩
  have h := gauss2_mul_pow_sub_one_real (m + 1) 1
  rw [gauss2_one_real (m + 1)] at h
  norm_num at h
  set t : ℝ := (2 : ℝ) ^ (m + 2) with htdef
  have ht8 : (8 : ℝ) ≤ t := by
    rw [htdef]
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hhalf : (2 : ℝ) ^ (m + 1) = t / 2 := by
    rw [htdef, show m + 2 = (m + 1) + 1 from rfl, pow_succ]
    ring
  have hsq : (2 : ℝ) ^ (2 * (m + 2)) = t ^ 2 := by
    rw [htdef, ← pow_mul, mul_comm]
  rw [hsq]
  rw [hhalf] at h
  nlinarith [h, ht8]

/-- **TR17-094 §7.3.3**.  The two-dimensional zoom-in class. -/
theorem section733_bound (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta eps : ℝ} (heta : levelWeight Fc 2 = eta) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hpr : PseudorandomFun ell 2 eps F) :
    (2 : ℝ) ^ (2 * ell) * Probability.avg (fun P : GrVertex 2 V => fApprox ell F 2 P ^ 4)
      ≤ 160 * eta * eps ^ 2
        + (2 : ℝ) ^ (2 * ell + 16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
  classical
  have hellk : ell ≤ Module.finrank F2 V := by
    have h1 : ell ≤ ell ^ 4 := Nat.le_self_pow (by omega) ell
    have h2 : ell ^ 4 ≤ 27 * ell ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  set g : GrVertex 2 V → ℝ := fApprox ell F 2 with hgdef
  set E : ℝ := (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) with hEdef
  have hE0 : (0 : ℝ) ≤ E := by rw [hEdef]; positivity
  have hsup : ∀ P, |g P| ≤ 4 * eps := fun P =>
    abs_fApprox_two_le (by omega) hellk hpr P
  -- `E_P[g⁴] ≤ (4ε)²·E_P[g²]`.
  have hpt : ∀ P : GrVertex 2 V, g P ^ 4 ≤ (4 * eps) ^ 2 * g P ^ 2 := by
    intro P
    have h := hsup P
    have hsq : g P ^ 2 ≤ (4 * eps) ^ 2 := by
      rw [← sq_abs (g P)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (g P), hsq]
  have hfour : Probability.avg (fun P : GrVertex 2 V => g P ^ 4)
      ≤ (4 * eps) ^ 2 * Probability.avg (fun P : GrVertex 2 V => g P ^ 2) := by
    have h := avg_le_avg (f := fun P : GrVertex 2 V => g P ^ 4)
      (g := fun P : GrVertex 2 V => (4 * eps) ^ 2 * g P ^ 2) hpt
    rw [show Probability.avg (fun P : GrVertex 2 V => (4 * eps) ^ 2 * g P ^ 2)
        = (4 * eps) ^ 2 * Probability.avg (fun P : GrVertex 2 V => g P ^ 2) from by
      unfold Probability.avg
      rw [← Finset.mul_sum, mul_div_assoc]] at h
    exact h
  -- Claim 6.2 at `r = 2`.
  have h62 := claim62 (V := V) (ell := ell) (r := 2) (by omega) hell (by omega) hk hbool hFc heta
  rw [← hgdef] at h62
  have hg2 : Probability.avg (fun P : GrVertex 2 V => g P ^ 2) ≤ eta / (gauss2 ell 2 : ℝ) + 4 * E := by
    have h := (abs_le.mp h62).2
    rw [hEdef]
    rw [show 4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
      = 4 * ((2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) from by ring] at h
    linarith
  -- The Gaussian ratio `2^{2ℓ}/[ℓ 2] ≤ 10`.
  have hgpos : (0 : ℝ) < (gauss2 ell 2 : ℝ) := by exact_mod_cast gauss2_pos (by omega)
  have heta0 : 0 ≤ eta := by
    rw [← heta]
    exact levelWeight_nonneg Fc 2
  have hratio : (2 : ℝ) ^ (2 * ell) * (eta / (gauss2 ell 2 : ℝ)) ≤ 10 * eta := by
    rw [mul_div_assoc', div_le_iff₀ hgpos]
    nlinarith [two_pow_two_le_ten_gauss2_two (ell := ell) (by omega), heta0, hgpos]
  have hmain : (2 : ℝ) ^ (2 * ell) * Probability.avg (fun P : GrVertex 2 V => g P ^ 4)
      ≤ (4 * eps) ^ 2 * (10 * eta) + (4 * eps) ^ 2 * ((2 : ℝ) ^ (2 * ell) * (4 * E)) := by
    calc (2 : ℝ) ^ (2 * ell) * Probability.avg (fun P : GrVertex 2 V => g P ^ 4)
        ≤ (2 : ℝ) ^ (2 * ell)
            * ((4 * eps) ^ 2 * Probability.avg (fun P : GrVertex 2 V => g P ^ 2)) :=
          mul_le_mul_of_nonneg_left hfour (by positivity)
      _ = (4 * eps) ^ 2
            * ((2 : ℝ) ^ (2 * ell) * Probability.avg (fun P : GrVertex 2 V => g P ^ 2)) := by ring
      _ ≤ (4 * eps) ^ 2
            * ((2 : ℝ) ^ (2 * ell) * (eta / (gauss2 ell 2 : ℝ) + 4 * E)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hg2 (by positivity)) (by positivity)
      _ = (4 * eps) ^ 2 * ((2 : ℝ) ^ (2 * ell) * (eta / (gauss2 ell 2 : ℝ)))
            + (4 * eps) ^ 2 * ((2 : ℝ) ^ (2 * ell) * (4 * E)) := by ring
      _ ≤ (4 * eps) ^ 2 * (10 * eta)
            + (4 * eps) ^ 2 * ((2 : ℝ) ^ (2 * ell) * (4 * E)) := by
          have h := mul_le_mul_of_nonneg_left hratio
            (by positivity : (0 : ℝ) ≤ (4 * eps) ^ 2)
          linarith
  refine le_trans hmain ?_
  have hfirst : (4 * eps) ^ 2 * (10 * eta) ≤ 160 * eta * eps ^ 2 := by nlinarith [heta0]
  have hsecond : (4 * eps) ^ 2 * ((2 : ℝ) ^ (2 * ell) * (4 * E))
      ≤ (2 : ℝ) ^ (2 * ell + 16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    rw [hEdef, pow_add, mul_div_assoc,
      show (4 * eps) ^ 2 * ((2 : ℝ) ^ (2 * ell)
          * (4 * ((2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))))
        = (2 : ℝ) ^ (2 * ell)
            * (((4 * eps) ^ 2 * 4 * (2 : ℝ) ^ (13 * ell ^ 4))
              / (2 : ℝ) ^ (Module.finrank F2 V / 2)) from by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h64 : (4 * eps) ^ 2 * 4 ≤ (2 : ℝ) ^ (6 : ℕ) := by nlinarith [heps0, heps1]
    have h81 : (81 : ℕ) ≤ ell ^ 4 := by
      have h := Nat.pow_le_pow_left (show 3 ≤ ell by omega) 4
      norm_num at h
      exact h
    have hexp : (2 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (13 * ell ^ 4) ≤ (2 : ℝ) ^ (16 * ell ^ 4) := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h2 : 6 ≤ 3 * ell ^ 4 := le_trans (by norm_num) (Nat.mul_le_mul_left 3 h81)
      calc 6 + 13 * ell ^ 4 ≤ 3 * ell ^ 4 + 13 * ell ^ 4 := Nat.add_le_add_right h2 _
        _ = 16 * ell ^ 4 := by ring
    nlinarith [h64, hexp, pow_pos (show (0 : ℝ) < 2 by norm_num) (13 * ell ^ 4)]
  linarith [hfirst, hsecond]

/-! ### §7.3.2: the error terms

Lemma 7.15 bounds a class by `100η² + O(2^{16ℓ⁴-k})` in two steps: Cauchy–Schwarz collapses
`E[f₂(K)f₂(M)f₂(P)f₂(Q)]` to `E[f₂²(K)f₂²(M)]` because `(K,M)` and `(P,Q)` are identically
distributed, and near-independence turns that into `‖f_{≈2}‖₂⁴`.  The first step is generic
and is `abs_avg_mul_le_of_sq_eq`; the last step's arithmetic — `2^{4ℓ}‖f_{≈2}‖₂⁴ ≤ 100η² +
O(2^{4ℓ+16ℓ⁴-⌊k/2⌋})` — is `section732_norm_bound`. The later shape argument supplies
the independent-tuple correction in `abs_octoShapeSum_sub_le`; §7.4 classifies the
shapes and combines this correction with the Cauchy–Schwarz bounds. -/

/-- Additivity of the finite average. -/
theorem avg_add {alpha : Type*} [Fintype alpha] (f g : alpha → ℝ) :
    Probability.avg (fun x => f x + g x) = Probability.avg f + Probability.avg g := by
  classical
  unfold Probability.avg
  rw [Finset.sum_add_distrib, add_div]

/-- Homogeneity of the finite average. -/
theorem avg_const_mul {alpha : Type*} [Fintype alpha] (c : ℝ) (f : alpha → ℝ) :
    Probability.avg (fun x => c * f x) = c * Probability.avg f := by
  classical
  unfold Probability.avg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The finite average commutes with negation. -/
theorem avg_neg {alpha : Type*} [Fintype alpha] (f : alpha → ℝ) :
    Probability.avg (fun x => -f x) = -Probability.avg f := by
  classical
  unfold Probability.avg
  rw [Finset.sum_neg_distrib, neg_div]

/-- **The Cauchy–Schwarz step of Lemma 7.15**, in its AM–GM form: when `u` and `v`
have the same second moment — as `f₂(K)f₂(M)` and `f₂(P)f₂(Q)` do, the two pairs being
identically distributed — `|E[uv]| ≤ E[u²]`. -/
theorem abs_avg_mul_le_of_sq_eq {alpha : Type*} [Fintype alpha] {u v : alpha → ℝ}
    (h : Probability.avg (fun t => u t ^ 2) = Probability.avg (fun t => v t ^ 2)) :
    |Probability.avg (fun t => u t * v t)| ≤ Probability.avg (fun t => u t ^ 2) := by
  classical
  have hmid : Probability.avg (fun t => (1 / 2 : ℝ) * u t ^ 2 + (1 / 2 : ℝ) * v t ^ 2)
      = Probability.avg (fun t => u t ^ 2) := by
    rw [avg_add, avg_const_mul, avg_const_mul, ← h]
    ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← hmid, ← avg_neg]
    refine avg_le_avg fun t => ?_
    nlinarith [sq_nonneg (u t + v t)]
  · rw [← hmid]
    refine avg_le_avg fun t => ?_
    nlinarith [sq_nonneg (u t - v t)]

omit [DecidableEq V] in
/-- **The arithmetic tail of Lemma 7.15**.  `2^{4ℓ}‖f_{≈2}‖₂⁴ ≤ 100η² +
O(2^{4ℓ+16ℓ⁴-⌊k/2⌋})`, from Claim 6.2 at `r = 2` and `2^{2ℓ} ≤ 10[ℓ 2]`. -/
theorem section732_norm_bound (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 2 = eta) :
    (2 : ℝ) ^ (4 * ell) * Probability.avg (fun P : GrVertex 2 V => fApprox ell F 2 P ^ 2) ^ 2
      ≤ 100 * eta ^ 2
        + (2 : ℝ) ^ (4 * ell + 16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
  classical
  set A : ℝ := Probability.avg (fun P : GrVertex 2 V => fApprox ell F 2 P ^ 2) with hAdef
  set E : ℝ := (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) with hEdef
  have hE0 : (0 : ℝ) ≤ E := by rw [hEdef]; positivity
  have hA0 : (0 : ℝ) ≤ A := by
    rw [hAdef]
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  -- `η ≤ 1`, via Parseval and Booleanness.
  have heta0 : 0 ≤ eta := by rw [← heta]; exact levelWeight_nonneg Fc 2
  have heta1 : eta ≤ 1 := by
    have hnorm : grNormSq F = grMu F := grNormSq_eq_grMu_of_bool hbool
    have hpar := levelWeight_zero_add_le (V := V) (ell := ell) (r := 2)
      (by omega) (by omega) hFc
    rw [levelWeight_zero hFc, heta, hnorm] at hpar
    have hd1 : grMu F ≤ 1 := by
      have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) (fun L => by
        rcases hbool L with h | h <;> rw [h] <;> norm_num)
      exact (abs_le.mp h).2
    nlinarith [sq_nonneg (grMu F)]
  -- `E ≤ 1`, since `26ℓ⁴ ≤ k`.
  have hE1 : E ≤ 1 := by
    rw [hEdef, div_le_one (by positivity)]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h1 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  -- Claim 6.2 at `r = 2` and the Gaussian ratio.
  have h62 := claim62 (V := V) (ell := ell) (r := 2) (by omega) hell (by omega) hk hbool hFc heta
  rw [← hAdef] at h62
  have hgpos : (0 : ℝ) < (gauss2 ell 2 : ℝ) := by exact_mod_cast gauss2_pos (by omega)
  have hAle : A ≤ eta / (gauss2 ell 2 : ℝ) + 4 * E := by
    have h := (abs_le.mp h62).2
    rw [show 4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
      = 4 * ((2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) from by ring] at h
    rw [hEdef]
    linarith
  have hratio : (2 : ℝ) ^ (2 * ell) * (eta / (gauss2 ell 2 : ℝ)) ≤ 10 * eta := by
    rw [mul_div_assoc', div_le_iff₀ hgpos]
    nlinarith [two_pow_two_le_ten_gauss2_two (ell := ell) (by omega), heta0, hgpos]
  -- `2^{2ℓ}·A ≤ 10η + 4·2^{2ℓ}E`.
  have hkey : (2 : ℝ) ^ (2 * ell) * A ≤ 10 * eta + 4 * ((2 : ℝ) ^ (2 * ell) * E) := by
    have h := mul_le_mul_of_nonneg_left hAle
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ell))
    nlinarith [h, hratio]
  have h2m : (2 : ℝ) ^ (2 * ell) ≤ (2 : ℝ) ^ (4 * ell) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : (2 : ℝ) ^ (4 * ell) * A ^ 2 = ((2 : ℝ) ^ (2 * ell) * A) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  rw [hsq]
  have hsqle : ((2 : ℝ) ^ (2 * ell) * A) ^ 2 ≤ (10 * eta + 4 * ((2 : ℝ) ^ (2 * ell) * E)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hkey 2
  refine le_trans hsqle ?_
  -- Expand and absorb the cross terms into `96·2^{4ℓ}E ≤ 2^{4ℓ+7}E`.
  have hpp : ((2 : ℝ) ^ (2 * ell)) ^ 2 = (2 : ℝ) ^ (4 * ell) := by
    rw [← pow_mul]
    congr 1
    ring
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ell) * E := by positivity
  have hY0 : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * ell) * E := by positivity
  have hXY : (2 : ℝ) ^ (2 * ell) * E ≤ (2 : ℝ) ^ (4 * ell) * E :=
    mul_le_mul_of_nonneg_right h2m hE0
  have hexpand : (10 * eta + 4 * ((2 : ℝ) ^ (2 * ell) * E)) ^ 2
      ≤ 100 * eta ^ 2 + 96 * ((2 : ℝ) ^ (4 * ell) * E) := by
    have t1 : 80 * eta * ((2 : ℝ) ^ (2 * ell) * E) ≤ 80 * ((2 : ℝ) ^ (4 * ell) * E) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - eta) hX0, hXY]
    have hXsq : ((2 : ℝ) ^ (2 * ell) * E) ^ 2 = (2 : ℝ) ^ (4 * ell) * E * E := by
      rw [mul_pow, hpp]
      ring
    have t2 : 16 * ((2 : ℝ) ^ (2 * ell) * E) ^ 2 ≤ 16 * ((2 : ℝ) ^ (4 * ell) * E) := by
      rw [hXsq]
      nlinarith [mul_nonneg hY0 (by linarith : (0 : ℝ) ≤ 1 - E)]
    nlinarith [t1, t2]
  refine le_trans hexpand ?_
  have herr : 96 * ((2 : ℝ) ^ (4 * ell) * E)
      ≤ (2 : ℝ) ^ (4 * ell + 16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    rw [hEdef, pow_add, mul_div_assoc,
      show (96 : ℝ) * ((2 : ℝ) ^ (4 * ell)
          * ((2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)))
        = (2 : ℝ) ^ (4 * ell)
            * ((96 * (2 : ℝ) ^ (13 * ell ^ 4)) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) from
        by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h81 : (81 : ℕ) ≤ ell ^ 4 := by
      have h := Nat.pow_le_pow_left (show 3 ≤ ell by omega) 4
      norm_num at h
      exact h
    have hexp : (2 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ (13 * ell ^ 4) ≤ (2 : ℝ) ^ (16 * ell ^ 4) := by
      rw [← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have h2 : 7 ≤ 3 * ell ^ 4 := le_trans (by norm_num) (Nat.mul_le_mul_left 3 h81)
      calc 7 + 13 * ell ^ 4 ≤ 3 * ell ^ 4 + 13 * ell ^ 4 := Nat.add_le_add_right h2 _
        _ = 16 * ell ^ 4 := by ring
    nlinarith [hexp, pow_pos (show (0 : ℝ) < 2 by norm_num) (13 * ell ^ 4)]
  linarith

/-! ### The two-variable Fourier transform is a one-variable transform on `V × V`

`f̂₂(φ₁, φ₂)` (Definition `fourierCoeff2`) is the ordinary hypercube coefficient of
`(x, y) ↦ f₂(x, y)` at the functional `(x, y) ↦ φ₁x + φ₂y`, and `(φ₁, φ₂) ↦ that functional`
is a bijection onto `(V × V)*`.  So Parseval and the fourth-moment convolution for `f̂₂` —
which §7.3.5 through §7.3.8 all use — are the `Hypercube` lemmas instantiated at
`E = V × V`, with no new analysis. -/

/-- The functional `(x, y) ↦ φ₁ x + φ₂ y` on `V × V`. -/
def pairFunctional (φ₁ φ₂ : V →ₗ[F2] F2) : (V × V) →ₗ[F2] F2 :=
  φ₁.comp (LinearMap.fst F2 V V) + φ₂.comp (LinearMap.snd F2 V V)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem pairFunctional_apply (φ₁ φ₂ : V →ₗ[F2] F2) (p : V × V) :
    pairFunctional φ₁ φ₂ p = φ₁ p.1 + φ₂ p.2 := rfl

/-- `(φ₁, φ₂) ↦ (x, y) ↦ φ₁x + φ₂y` identifies `(V × V)*` with `V* × V*`. -/
def pairDualEquiv : ((V →ₗ[F2] F2) × (V →ₗ[F2] F2)) ≃ ((V × V) →ₗ[F2] F2) where
  toFun p := pairFunctional p.1 p.2
  invFun ψ := (ψ.comp (LinearMap.inl F2 V V), ψ.comp (LinearMap.inr F2 V V))
  left_inv p := by
    refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun y => ?_) <;>
      simp [pairFunctional]
  right_inv ψ := by
    refine LinearMap.ext fun p => ?_
    have hp : ((p.1, 0) + (0, p.2) : V × V) = p := Prod.ext (by simp) (by simp)
    show ψ (LinearMap.inl F2 V V p.1) + ψ (LinearMap.inr F2 V V p.2) = ψ p
    rw [← map_add, LinearMap.inl_apply, LinearMap.inr_apply, hp]

omit [DecidableEq V] in
/-- `f̂₂(φ₁, φ₂)` is the `V × V` coefficient at `pairFunctional φ₁ φ₂`. -/
theorem fourierCoeff2_eq_fourierCoeff (g : V → V → ℝ) (φ₁ φ₂ : V →ₗ[F2] F2) :
    fourierCoeff2 g φ₁ φ₂
      = fourierCoeff (fun p : V × V => g p.1 p.2) (pairFunctional φ₁ φ₂) := by
  classical
  unfold fourierCoeff2 fourierCoeff Probability.avg
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pairFunctional_apply, f2Sign_add]
  ring

omit [DecidableEq V] in
/-- **Parseval for `f̂₂`**.  `E_{x,y}[f₂(x,y)²] = ∑_{φ₁,φ₂} f̂₂(φ₁,φ₂)²`. -/
theorem fourier2_parseval (g : V → V → ℝ) :
    Probability.avg (fun p : V × V => g p.1 p.2 ^ 2)
      = ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 g φ₁ φ₂ ^ 2 := by
  classical
  rw [fourier_parseval (V := V × V) (fun p : V × V => g p.1 p.2),
    ← Equiv.sum_comp (pairDualEquiv (V := V))
      (fun ψ => fourierCoeff (fun p : V × V => g p.1 p.2) ψ ^ 2),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun φ₁ _ =>
    Finset.sum_congr rfl fun φ₂ _ => by rw [fourierCoeff2_eq_fourierCoeff]; rfl

omit [DecidableEq V] in
/-- **The fourth-moment convolution for `f̂₂`**, the identity §7.3.5 opens with:
`E[f₂(x₁,x₄)f₂(x₂,x₅)f₂(x₃,x₆)f₂(x₁+x₂+x₃, x₄+x₅+x₆)] = ∑_{φ₁,φ₂} f̂₂(φ₁,φ₂)⁴`. -/
theorem fourier2_fourth_convolution (g : V → V → ℝ) :
    Probability.avg (fun q : (V × V) × (V × V) × (V × V) =>
        g q.1.1 q.1.2 * g q.2.1.1 q.2.1.2 * g q.2.2.1 q.2.2.2
          * g (q.1.1 + q.2.1.1 + q.2.2.1) (q.1.2 + q.2.1.2 + q.2.2.2))
      = ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 g φ₁ φ₂ ^ 4 := by
  classical
  have h := fourier_fourth_convolution (V := V × V) (fun p : V × V => g p.1 p.2)
  simp only [Prod.fst_add, Prod.snd_add] at h
  rw [h, ← Equiv.sum_comp (pairDualEquiv (V := V))
      (fun ψ => fourierCoeff (fun p : V × V => g p.1 p.2) ψ ^ 4),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun φ₁ _ =>
    Finset.sum_congr rfl fun φ₂ _ => by rw [fourierCoeff2_eq_fourierCoeff]; rfl

omit [DecidableEq V] in
/-- **The analytic core of §7.3.5**.  `∑ f̂₂⁴ ≤ ‖f̂₂‖_∞²·‖f₂‖₂²`, by Parseval. -/
theorem sum_fourier2_pow_four_le (g : V → V → ℝ) {B : ℝ}
    (hB : ∀ φ₁ φ₂ : V →ₗ[F2] F2, |fourierCoeff2 g φ₁ φ₂| ≤ B) :
    ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 g φ₁ φ₂ ^ 4
      ≤ B ^ 2 * Probability.avg (fun p : V × V => g p.1 p.2 ^ 2) := by
  classical
  rw [fourier2_parseval g, Finset.mul_sum]
  refine Finset.sum_le_sum fun φ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun φ₂ _ => ?_
  have h := hB φ₁ φ₂
  have hsq : fourierCoeff2 g φ₁ φ₂ ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (fourierCoeff2 g φ₁ φ₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (fourierCoeff2 g φ₁ φ₂), hsq]

omit [DecidableEq V] in
/-- **The analytic core of §7.3.6**.
`∑_{φ₁}(∑_{φ₂} f̂₂²(φ₁,φ₂))² ≤ max_{φ₁}(∑_{φ₂} f̂₂²(φ₁,φ₂))·‖f₂‖₂²`. -/
theorem sum_sq_fourier2_row_le (g : V → V → ℝ) {C : ℝ}
    (hC : ∀ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 g φ₁ φ₂ ^ 2 ≤ C) :
    ∑ φ₁ : V →ₗ[F2] F2, (∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 g φ₁ φ₂ ^ 2) ^ 2
      ≤ C * Probability.avg (fun p : V × V => g p.1 p.2 ^ 2) := by
  classical
  rw [fourier2_parseval g, Finset.mul_sum]
  refine Finset.sum_le_sum fun φ₁ _ => ?_
  have h0 : (0 : ℝ) ≤ ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 g φ₁ φ₂ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [hC φ₁, h0]

/-! ### §7.3.1: the expectations that are essentially zero

Lemma 7.14 says that if one of the four spaces contains a point `y` that the other three
do not span, the whole expectation is `O(2^{-k})‖f_{≈2}‖_∞⁴`.  Its engine is Claim 7.2's
first item: `E_y[f_{≈2}(x, y)] = 0` for every `x` (`fApprox2_avg_eq_zero`).  So conditioning
`y` to lie *outside* a small set `U` — which is what "outside `K ⊕ M ⊕ P`" amounts to — can
only introduce `|U|/(|V| - |U|)` times the sup norm.

These two lemmas are the quantitative content.  Lemma 7.14 itself is stated further below
(`sum_octoWeight_eq_zero_of_notLe`), once Definition 7.12's formal-shape vocabulary identifies
the `y` in question. -/

omit [Fintype V] [DecidableEq V] in
/-- A mean-zero function's partial sum over `s` is controlled by the *complement*'s size. -/
theorem abs_sum_le_card_compl_mul {alpha : Type*} [Fintype alpha] [DecidableEq alpha]
    (h : alpha → ℝ) (hsum : ∑ y : alpha, h y = 0) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    (s : Finset alpha) :
    |∑ y ∈ s, h y| ≤ (sᶜ.card : ℝ) * M := by
  classical
  have hsplit : ∑ y ∈ s, h y + ∑ y ∈ sᶜ, h y = 0 := by
    rw [Finset.sum_add_sum_compl]
    exact hsum
  have hneg : ∑ y ∈ s, h y = -∑ y ∈ sᶜ, h y := by linarith
  rw [hneg, abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun y _ => hM y) ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **The engine of Lemma 7.14**.  Restricting `y` to a set `s` whose complement
is small moves `E_y[f_{≈2}(x, y)]` away from `0` by at most `|sᶜ|·M/|s|`. -/
theorem abs_avgOn_fApprox2_le (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) {M : ℝ} (x : V) (hM : ∀ y : V, |fApprox2 ell F x y| ≤ M)
    (s : Finset V) :
    |Probability.avgOn s (fun y => fApprox2 ell F x y)| ≤ (sᶜ.card : ℝ) * M / (s.card : ℝ) := by
  classical
  have hzero : ∑ y : V, fApprox2 ell F x y = 0 := by
    have h := fApprox2_avg_eq_zero hell hk F x
    unfold Probability.avg at h
    have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    field_simp at h
    simpa using h
  have hbound := abs_sum_le_card_compl_mul (fun y : V => fApprox2 ell F x y) hzero hM s
  unfold Probability.avgOn
  split_ifs with hc
  · rw [abs_zero, hc]
    simp
  · have hcpos : (0 : ℝ) < (s.card : ℝ) := by
      have : 0 < s.card := Nat.pos_of_ne_zero hc
      exact_mod_cast this
    rw [abs_div, abs_of_pos hcpos]
    exact div_le_div_of_nonneg_right hbound hcpos.le

/-! ### Lemma 7.16: the duality that turns total dimension `d` into `8 - d`

The formal picture of Definition 7.12: `d` free vectors `x₁, …, x_d`, and `m` "rows"
`y_i = T_i x` obtained from them by a linear map.  Expanding each factor in its Fourier
basis and averaging over `x` leaves exactly the tuples of characters whose pullbacks cancel,
which is a system of `d` independent linear conditions — so a product of formal total
dimension `d` becomes a sum of Fourier coefficients of total dimension `mr - d`.

Stated for a general target `E`; §7.3–§7.4 use `E = V × V`, where `fourierCoeff` on `E` is
`fourierCoeff2` by `fourierCoeff2_eq_fourierCoeff`. -/

open Boolean
open Classical in
/-- **Character orthogonality.**  `E_x[χ_Ψ(x)] = 1` if `Ψ = 0` and `0` otherwise. -/
theorem avg_f2Sign_eq {D : Type u} [AddCommGroup D] [Module F2 D] [Fintype D]
    [DecidableEq D] (Ψ : D →ₗ[F2] F2) :
    Probability.avg (fun x : D => f2Sign (Ψ x)) = if Ψ = 0 then 1 else 0 := by
  classical
  by_cases hΨ : Ψ = 0
  · rw [ite_eq_left hΨ, hΨ]
    have hcard : (0 : ℝ) < (Fintype.card D : ℝ) := by
      have : 0 < Fintype.card D := Fintype.card_pos
      exact_mod_cast this
    unfold Probability.avg
    simp only [LinearMap.zero_apply, f2Sign_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    field_simp
  · rw [ite_eq_right hΨ]
    have hA : ∑ x ∈ Finset.univ.filter (fun x : D => Ψ x = 0), f2Sign (Ψ x)
        = ((Finset.univ.filter (fun x : D => Ψ x = 0)).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun x hx => by
        rw [(Finset.mem_filter.mp hx).2, f2Sign_zero]),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ x ∈ Finset.univ.filter (fun x : D => ¬ (Ψ x = 0)), f2Sign (Ψ x)
        = -((Finset.univ.filter (fun x : D => ¬ (Ψ x = 0))).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun x hx => by
        rw [(f2_ne_zero_iff_eq_one _).mp (Finset.mem_filter.mp hx).2, f2Sign_one]),
        Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have hcards : (Finset.univ.filter (fun x : D => Ψ x = 0)).card
        = (Finset.univ.filter (fun x : D => ¬ (Ψ x = 0))).card := by
      have h2 := two_mul_card_filter_ne_zero (V := D) Ψ hΨ
      have hsp : (Finset.univ.filter (fun x : D => Ψ x = 0)).card
          + (Finset.univ.filter (fun x : D => ¬ (Ψ x = 0))).card = Fintype.card D := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
      simp only [ne_eq] at h2
      omega
    have hsum : ∑ x : D, f2Sign (Ψ x) = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : D => Ψ x = 0), hA, hB,
        hcards]
      ring
    unfold Probability.avg
    rw [hsum, zero_div]

open Boolean
open Classical in
/-- **TR17-094 Lemma 7.16**.  For rows `y_i = T_i x` of a formal tuple `x`,

`E_x[∏_i g(y_i)] = ∑_{Θ : ∑_i Θ_i ∘ T_i = 0} ∏_i ĝ(Θ_i)`. -/
theorem lemma716 {D E : Type u} [AddCommGroup D] [Module F2 D] [Fintype D] [DecidableEq D]
    [AddCommGroup E] [Module F2 E] [Fintype E] [DecidableEq E]
    {m : ℕ} (T : Fin m → (D →ₗ[F2] E)) (g : E → ℝ) :
    Probability.avg (fun x : D => ∏ i, g (T i x))
      = ∑ Θ ∈ Finset.univ.filter (fun Θ : Fin m → (E →ₗ[F2] F2) =>
          ∑ i, (Θ i).comp (T i) = 0), ∏ i, fourierCoeff g (Θ i) := by
  classical
  -- Expand each factor in its Fourier basis and collect the characters.
  have hpt : ∀ x : D, ∏ i, g (T i x)
      = ∑ Θ : Fin m → (E →ₗ[F2] F2),
          (∏ i, fourierCoeff g (Θ i)) * f2Sign ((∑ i, (Θ i).comp (T i)) x) := by
    intro x
    rw [Finset.prod_congr rfl (fun i _ => fourier_inversion g (T i x)),
      Finset.prod_univ_sum]
    refine Finset.sum_congr (by rw [Fintype.piFinset_univ]) fun Θ _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← f2Sign_sum]
    congr 1
    rw [LinearMap.sum_apply]
    rfl
  have havg : Probability.avg (fun x : D => ∏ i, g (T i x))
      = ∑ Θ : Fin m → (E →ₗ[F2] F2), (∏ i, fourierCoeff g (Θ i))
          * Probability.avg (fun x : D => f2Sign ((∑ i, (Θ i).comp (T i)) x)) := by
    unfold Probability.avg
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun Θ _ => by rw [← Finset.mul_sum, mul_div_assoc]
  rw [havg, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Θ _ => ?_
  rw [avg_f2Sign_eq]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

/-! ### Claim 7.9 in the Fourier basis

`‖f̂_{≈2}‖_∞ ≤ 4c₂(k,ℓ)ε + O(2^{4ℓ-k} + 2^{11-4ℓ})`, the input §7.3.5–§7.3.8 all take.
Lemma 7.4 writes `f̂_{≈2}(φ₁, φ₂)` as `c₂` times a combination of one codimension-`2` and
three codimension-`1` zoom-out deviations, each of which `(2, ε)`-pseudorandomness (directly,
or through Claim 7.8) bounds by `ε`.  The degenerate arguments — `φ₂ = 0`, `φ₁ = 0`,
`φ₁ = φ₂` — all give `0` by Claim 7.3.

The additive `2^{11-4ℓ}` is **not** the paper's `O(2^{ℓ-k})`; see errata E67.  It is
`k`-independent, so it does *not* vanish for large `k`, and §7.3.5's printed conclusion
`160ε²η` is only reached in the regime `ε ≳ 2^{-2ℓ}`. -/

/-- The polynomial inequality behind `c2Coeff_le`, with `A = 2^ℓ` and `B = 2^k`. -/
theorem c2_aux_le {A B : ℝ} (hA : 8 ≤ A) (hB : 4 * A ≤ B) :
    (B - A) * (B - 2 * A) * A ^ 2
      ≤ 2 * (A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2)) := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have h1 : 16 * A ^ 2 ≤ B ^ 2 := by nlinarith
  have h4 : 16 * A ^ 2 * (A - 6) ≤ B ^ 2 * (A - 6) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  have h2 : (0 : ℝ) < 7 * A ^ 2 - 4 * A + 12 := by nlinarith
  have h3 : 4 * A * (7 * A ^ 2 - 4 * A + 12) ≤ B * (7 * A ^ 2 - 4 * A + 12) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hkey : 0 ≤ B ^ 2 * (A - 6) + B * (7 * A ^ 2 - 4 * A + 12) - 8 * A ^ 2 - 2 * A ^ 3 := by
    nlinarith [h4, h3, hA, hA0]
  nlinarith [mul_nonneg hA0.le hkey]

/-- The denominator of `c₂` is positive. -/
theorem c2_aux_den_pos {A B : ℝ} (hA : 8 ≤ A) (hB : 4 * A ≤ B) :
    (0 : ℝ) < A * (B - 2) * (A * B - 3 * B + 2 * A ^ 2) := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB2 : (0 : ℝ) < B - 2 := by linarith
  have h3 : (0 : ℝ) < A * B - 3 * B + 2 * A ^ 2 := by nlinarith
  positivity

/-- `c₂(k, ℓ) ∈ [0, 2·2^{-2ℓ}]` for `3 ≤ ℓ` and `ℓ + 2 ≤ k`.  Asymptotically
`c₂ = 1/(2^ℓ(2^ℓ-3)) = 2^{-2ℓ}(1 + O(2^{-ℓ}))`. -/
theorem c2Coeff_nonneg_and_le {ell k : ℕ} (hell : 3 ≤ ell) (hk : ell + 2 ≤ k) :
    0 ≤ c2Coeff k ell ∧ c2Coeff k ell ≤ 2 / (2 : ℝ) ^ (2 * ell) := by
  obtain ⟨e, rfl⟩ : ∃ e, ell = e + 2 := ⟨ell - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = e + d + 4 := ⟨k - e - 4, by omega⟩
  rw [c2Coeff_closed_form e d]
  set A : ℝ := (2 : ℝ) ^ (e + 2) with hAdef
  set B : ℝ := (2 : ℝ) ^ (e + d + 4) with hBdef
  have hA : (8 : ℝ) ≤ A := by
    rw [hAdef]
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (e + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : 4 * A ≤ B := by
    rw [hAdef, hBdef, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) from by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hden := c2_aux_den_pos hA hB
  have hA2 : (0 : ℝ) < A ^ 2 := by nlinarith [hA]
  have hnum : (0 : ℝ) ≤ (B - A) * (B - 2 * A) := by nlinarith [hA, hB]
  have hpow : (2 : ℝ) ^ (2 * (e + 2)) = A ^ 2 := by
    rw [hAdef, ← pow_mul, mul_comm]
  refine ⟨div_nonneg hnum hden.le, ?_⟩
  rw [hpow, div_le_div_iff₀ hden hA2]
  exact c2_aux_le hA hB

omit [DecidableEq V] in
/-- The zoom-out deviation at a codimension-`1` kernel is at most `ε`. -/
theorem abs_zoomOut_ker_sub_le (hell : 2 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {eps : ℝ} (hpr : PseudorandomFun ell 2 eps F)
    {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    |zoomOut ell (LinearMap.ker φ) F - grMu F| ≤ eps := by
  classical
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 hell F hpr
  have hcod : submoduleCodim (assocHyperplane φ) = 1 := submoduleCodim_assocHyperplane hφ
  have hrank : ell ≤ Module.finrank F2 (assocHyperplane φ) := by
    unfold submoduleCodim at hcod
    have h := Submodule.finrank_le (assocHyperplane φ)
    omega
  have h := hpr1 ⊥ (assocHyperplane φ) bot_le (by simp) hrank (by simp [hcod])
  rwa [← zoomOut_def] at h

omit [DecidableEq V] in
/-- The zoom-out deviation at a codimension-`2` common kernel is at most `ε`. -/
theorem abs_zoomOut_inf_ker_sub_le (hkl : ell + 2 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {eps : ℝ} (hpr : PseudorandomFun ell 2 eps F)
    {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0) (hne : φ₁ ≠ φ₂) :
    |zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) F - grMu F|
      ≤ eps := by
  classical
  have hrk := finrank_inf_ker_add_two (V := V) h₁ h₂ hne
  have hcod : submoduleCodim (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) = 2 := by
    unfold submoduleCodim
    omega
  have hrank : ell ≤ Module.finrank F2
      (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) := by omega
  have h := hpr ⊥ (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) bot_le (by simp)
    hrank (by simp [hcod])
  rwa [← zoomOut_def] at h

/-- **Claim 7.9 in the Fourier basis** (through Lemma 7.4).
`|f̂_{≈2}(φ₁, φ₂)| ≤ 4c₂(k,ℓ)ε + 2^{4ℓ-k} + 2^{11-4ℓ}` for a Boolean `(2,ε)`-pseudorandom `F`. -/
theorem abs_fourierCoeff2_le (hell : 2 < ell) (hk : 4 * ell + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {eps : ℝ} (heps0 : 0 ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (hc2 : 0 ≤ c2Coeff (Module.finrank F2 V) ell)
    (φ₁ φ₂ : V →ₗ[F2] F2) :
    |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂|
      ≤ 4 * c2Coeff (Module.finrank F2 V) ell * eps
        + ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
          + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) := by
  classical
  have hell2 : 2 ≤ ell := by omega
  have hkl : ell < Module.finrank F2 V := by omega
  have hM : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have herr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
      + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell) := by positivity
  obtain ⟨hz, hadd, hcomm⟩ := claim73 (V := V) (ell := ell) hell2 hkl F
  -- The three degenerate arguments vanish.
  by_cases h2 : φ₂ = 0
  · rw [h2, hz φ₁, abs_zero]
    have : (0 : ℝ) ≤ 4 * c2Coeff (Module.finrank F2 V) ell * eps := by positivity
    linarith
  by_cases h1 : φ₁ = 0
  · rw [hcomm, h1, hz φ₂, abs_zero]
    have : (0 : ℝ) ≤ 4 * c2Coeff (Module.finrank F2 V) ell * eps := by positivity
    linarith
  by_cases hne : φ₁ = φ₂
  · have hzero : fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ = 0 := by
      have hself : ∀ a : F2, a + a = 0 := by decide
      have hsum0 : φ₁ + φ₂ = 0 := by
        refine LinearMap.ext fun x => ?_
        rw [LinearMap.add_apply, hne]
        exact hself _
      rw [hadd φ₁ φ₂, hsum0, hz φ₁]
    rw [hzero, abs_zero]
    have : (0 : ℝ) ≤ 4 * c2Coeff (Module.finrank F2 V) ell * eps := by positivity
    linarith
  -- The main case: Lemma 7.4 plus four zoom-out deviations.
  have h74 := lemma74 (V := V) hell hk F 1 hM h1 h2 hne
  have hd1 := abs_zoomOut_inf_ker_sub_le (by omega) hpr h1 h2 hne
  have hd2 := abs_zoomOut_ker_sub_le hell2 hkl hpr (add_ne_zero_of_ne hne)
  have hd3 := abs_zoomOut_ker_sub_le hell2 hkl hpr h1
  have hd4 := abs_zoomOut_ker_sub_le hell2 hkl hpr h2
  set c : ℝ := c2Coeff (Module.finrank F2 V) ell with hcdef
  set D : ℝ := (zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) F
      - grMu F)
    - (zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F + zoomOut ell (LinearMap.ker φ₁) F
      + zoomOut ell (LinearMap.ker φ₂) F - 3 * grMu F) with hDdef
  have hD : |D| ≤ 4 * eps := by
    rw [hDdef]
    rcases abs_le.mp hd1 with ⟨a1, b1⟩
    rcases abs_le.mp hd2 with ⟨a2, b2⟩
    rcases abs_le.mp hd3 with ⟨a3, b3⟩
    rcases abs_le.mp hd4 with ⟨a4, b4⟩
    rw [abs_le]
    constructor <;> linarith
  rw [mul_one] at h74
  have hcD : |c * D| ≤ 4 * c * eps := by
    rw [abs_mul, abs_of_nonneg hc2]
    calc c * |D| ≤ c * (4 * eps) := mul_le_mul_of_nonneg_left hD hc2
      _ = 4 * c * eps := by ring
  calc |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂|
      ≤ |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ - c * D| + |c * D| := by
        have h := abs_add_le (fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ - c * D) (c * D)
        simpa using h
    _ ≤ ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
          + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) + 4 * c * eps :=
        add_le_add h74 hcD
    _ = 4 * c * eps + ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
          + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) := by ring

/-- **Claim 7.9 in the Fourier basis, with `c₂` evaluated.**
`|f̂_{≈2}(φ₁, φ₂)| ≤ 8ε·2^{-2ℓ} + 2^{4ℓ-k} + 2^{11-4ℓ}`.

The `2^{11-4ℓ}` is errata E67's correction, and it does not shrink with `k`, so this bound is
useless at a power.  `abs_fourierCoeff2_le_sharp` is the one the `d = 6` class needs. -/
theorem abs_fourierCoeff2_le' (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {eps : ℝ} (heps0 : 0 ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (φ₁ φ₂ : V →ₗ[F2] F2) :
    |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂|
      ≤ 8 * eps / (2 : ℝ) ^ (2 * ell)
        + ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
          + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) := by
  have hk4 : 4 * ell + 1 ≤ Module.finrank F2 V := by
    have h1 : ell ≤ ell ^ 4 := Nat.le_self_pow (by omega) ell
    have h2 : 4 * ell + 1 ≤ 5 * ell ^ 4 := by nlinarith [h1, Nat.one_le_pow 4 ell (by omega)]
    omega
  obtain ⟨hc0, hcle⟩ := c2Coeff_nonneg_and_le (ell := ell) (k := Module.finrank F2 V)
    (by omega) (by omega)
  refine le_trans (abs_fourierCoeff2_le hell hk4 hbool heps0 hpr hc0 φ₁ φ₂) ?_
  have h : 4 * c2Coeff (Module.finrank F2 V) ell * eps ≤ 8 * eps / (2 : ℝ) ^ (2 * ell) := by
    have := mul_le_mul_of_nonneg_right hcle heps0
    calc 4 * c2Coeff (Module.finrank F2 V) ell * eps
        = 4 * (c2Coeff (Module.finrank F2 V) ell * eps) := by ring
      _ ≤ 4 * (2 / (2 : ℝ) ^ (2 * ell) * eps) := by linarith
      _ = 8 * eps / (2 : ℝ) ^ (2 * ell) := by ring
  linarith

/-- **TR17-094 §7.3.5**, with every constant explicit: the zoom-out class.

`2^{6ℓ}∑_{φ₁,φ₂} f̂_{≈2}⁴(φ₁,φ₂) ≤ 2^{6ℓ}·‖f̂_{≈2}‖_∞²·‖f_{≈2}‖₂²`, with Claim 7.9 (through
Lemma 7.4) for the first factor and Claim 6.2 at `r = 2` for the second.  Multiplying out
gives the paper's `160(1+o(1))ε²η` **only when `ε ≳ 2^{-2ℓ}`**: `2^{6ℓ}·(2^{11-4ℓ})²·10η/2^{2ℓ}
= 10·2^{22-4ℓ}η` is a `k`-independent residue, coming from errata E67's correction to
Lemma 7.4's error term.  The bound is therefore left in its unsimplified form. -/
theorem section735_bound (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta eps : ℝ} (heta : levelWeight Fc 2 = eta) (heps0 : 0 ≤ eps)
    (hpr : PseudorandomFun ell 2 eps F) :
    (2 : ℝ) ^ (6 * ell)
        * ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2,
            fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 4
      ≤ (2 : ℝ) ^ (6 * ell)
          * (8 * eps / (2 : ℝ) ^ (2 * ell)
              + ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
                + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell))) ^ 2
          * (eta / (gauss2 ell 2 : ℝ)
              + (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) := by
  classical
  set Bnd : ℝ := 8 * eps / (2 : ℝ) ^ (2 * ell)
      + ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
        + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) with hBnddef
  have hBnd0 : (0 : ℝ) ≤ Bnd := by rw [hBnddef]; positivity
  have hB : ∀ φ₁ φ₂ : V →ₗ[F2] F2, |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂| ≤ Bnd :=
    fun φ₁ φ₂ => abs_fourierCoeff2_le' hell hk hbool heps0 hpr φ₁ φ₂
  have h4 := sum_fourier2_pow_four_le (fApprox2 ell F) hB
  have h710 := claim710 (V := V) (ell := ell) hell hk hbool hFc heta
  have havg : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)
      ≤ eta / (gauss2 ell 2 : ℝ)
        + (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    have h := (abs_le.mp h710).2
    linarith
  calc (2 : ℝ) ^ (6 * ell)
        * ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2,
            fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 4
      ≤ (2 : ℝ) ^ (6 * ell)
          * (Bnd ^ 2 * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ (2 : ℝ) ^ (6 * ell)
          * (Bnd ^ 2 * (eta / (gauss2 ell 2 : ℝ)
              + (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left havg (by positivity)) (by positivity)
    _ = _ := by ring

/-! ### Definition 7.12's formal picture: eight vectors instead of four planes

§7.3 and §7.4 both work with *eight* formal vectors `y₁, …, y₈`, the four spaces being
`Span{y₁,y₂}, …, Span{y₇,y₈}`.  That is not just notation: it is what makes the shape
decomposition (`sum_span_dim_eq_sum_shapes`) and Lemma 7.16 applicable, since both index by
tuples of vectors.  So the fourth moment is re-derived here directly in pair form, without
passing through `Quad V`: each plane below `L` is spanned by exactly six ordered pairs
(`card_pairs_spanning`), so `6·F_{≈2}[L] = ∑_{(x,y) spanning a plane of L} f_{≈2}(x,y)`. -/

open Boolean
open Classical in
/-- The ordered pairs spanning a plane of `L`. -/
def goodPairsIn (ell : ℕ) (L : GrVertex ell V) : Finset (V × V) :=
  (goodPairs V).filter
    (fun p => Submodule.span F2 ({p.1, p.2} : Set V) ≤ (L : Submodule F2 V))

open Boolean
open Classical in
/-- `6·F_{≈2}[L] = ∑_{(x,y) spanning a plane of L} f_{≈2}(x,y)`. -/
theorem six_mul_levelLift (F : GrVertex ell V → ℝ) (L : GrVertex ell V) :
    6 * levelLift 2 ell (fApprox ell F 2) L
      = ∑ p ∈ goodPairsIn ell L, fApprox2 ell F p.1 p.2 := by
  classical
  set φ : GrVertex 2 V → ℝ := fun P =>
    if (P : Submodule F2 V) ≤ (L : Submodule F2 V) then fApprox ell F 2 P else 0 with hφdef
  set ψ : V × V → ℝ := fun p =>
    if Submodule.span F2 ({p.1, p.2} : Set V) ≤ (L : Submodule F2 V)
      then fApprox2 ell F p.1 p.2 else 0 with hψdef
  have hψφ : ∀ (p : V × V) (P : GrVertex 2 V),
      Submodule.span F2 ({p.1, p.2} : Set V) = (P : Submodule F2 V) → ψ p = φ P := by
    intro p P hspan
    have hdim : Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 := by
      rw [hspan]; exact P.2
    obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp hdim
    have hval : fApprox2 ell F p.1 p.2 = fApprox ell F 2 P := by
      unfold fApprox2
      rw [dite_eq_right hx0, dite_eq_right (show ¬(p.2 = 0 ∨ p.2 = p.1) from fun h =>
        h.elim hy0 fun hc => hxy hc.symm), dite_eq_left hdim]
      exact congrArg _ (Subtype.ext hspan)
    rw [hψdef, hφdef]
    simp only
    rw [hspan, hval]
  have hmain := sum_over_goodPairs (V := V) φ ψ hψφ
  have hlhs : ∑ p ∈ goodPairs V, ψ p = ∑ p ∈ goodPairsIn ell L, fApprox2 ell F p.1 p.2 := by
    rw [goodPairsIn, Finset.sum_filter]
  have hrhs : ∑ P : GrVertex 2 V, φ P = levelLift 2 ell (fApprox ell F 2) L := by
    rw [levelLift, hφdef]
    simp only
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext P
    rw [Finset.mem_filter, mem_subVertices]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [← hlhs, hmain, hrhs]

/-- Expanding a fourth power of a sum over a `Finset` into a sum over `4`-tuples. -/
theorem pow_four_eq_sum_pi {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    (s : Finset alpha) (f : alpha → ℝ) :
    (∑ a ∈ s, f a) ^ 4
      = ∑ z ∈ Fintype.piFinset (fun _ : Fin 4 => s), ∏ i : Fin 4, f (z i) := by
  classical
  have h : (∑ a ∈ s, f a) ^ 4 = ∏ _i : Fin 4, ∑ a ∈ s, f a := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h, Finset.prod_univ_sum]

/-- The eight formal vectors of a quadruple of ordered pairs. -/
def flatPairs (z : Fin 4 → V × V) : Fin 8 → V :=
  ![(z 0).1, (z 0).2, (z 1).1, (z 1).2, (z 2).1, (z 2).2, (z 3).1, (z 3).2]

/-- The inverse of `flatPairs`. -/
def unflatPairs (y : Fin 8 → V) : Fin 4 → V × V :=
  ![(y 0, y 1), (y 2, y 3), (y 4, y 5), (y 6, y 7)]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
@[simp] theorem flatPairs_unflatPairs (y : Fin 8 → V) : flatPairs (unflatPairs y) = y := by
  funext j
  fin_cases j <;> rfl

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
@[simp] theorem unflatPairs_flatPairs (z : Fin 4 → V × V) : unflatPairs (flatPairs z) = z := by
  funext i
  fin_cases i <;> rfl

omit [Fintype V] [DecidableEq V] in
/-- The joint span of the eight vectors is the join of the four pair spans. -/
theorem span_range_flatPairs_le_iff (z : Fin 4 → V × V) (W : Submodule F2 V) :
    Submodule.span F2 (Set.range (flatPairs z)) ≤ W
      ↔ ∀ i : Fin 4, Submodule.span F2 ({(z i).1, (z i).2} : Set V) ≤ W := by
  simp only [Submodule.span_le, Set.range_subset_iff]
  constructor
  · intro h i
    fin_cases i
    · exact Set.pair_subset (h 0) (h 1)
    · exact Set.pair_subset (h 2) (h 3)
    · exact Set.pair_subset (h 4) (h 5)
    · exact Set.pair_subset (h 6) (h 7)
  · intro h j
    have hmem : ∀ i : Fin 4, (z i).1 ∈ (W : Set V) ∧ (z i).2 ∈ (W : Set V) := by
      intro i
      exact ⟨h i (by simp), h i (by simp)⟩
    fin_cases j
    · exact (hmem 0).1
    · exact (hmem 0).2
    · exact (hmem 1).1
    · exact (hmem 1).2
    · exact (hmem 2).1
    · exact (hmem 2).2
    · exact (hmem 3).1
    · exact (hmem 3).2

open Boolean
open Classical in
/-- **The fourth moment in pair form.**  `6⁴·∑_L F_{≈2}[L]⁴` opens over quadruples of
plane-spanning ordered pairs, each weighted by the number of `ℓ`-spaces above the joint span
of its eight vectors. -/
theorem sum_levelLift_pow_four_pairs (F : GrVertex ell V → ℝ) :
    (6 : ℝ) ^ 4 * ∑ L : GrVertex ell V, levelLift 2 ell (fApprox ell F 2) L ^ 4
      = ∑ z ∈ Fintype.piFinset (fun _ : Fin 4 => goodPairs V),
          (∏ i : Fin 4, fApprox2 ell F (z i).1 (z i).2)
            * ((grSlice ell (Submodule.span F2 (Set.range (flatPairs z))) ⊤).card : ℝ) := by
  classical
  have hstep : ∀ L : GrVertex ell V,
      (6 : ℝ) ^ 4 * levelLift 2 ell (fApprox ell F 2) L ^ 4
        = ∑ z ∈ Fintype.piFinset (fun _ : Fin 4 => goodPairsIn ell L),
            ∏ i : Fin 4, fApprox2 ell F (z i).1 (z i).2 := by
    intro L
    rw [← pow_four_eq_sum_pi (goodPairsIn ell L) (fun p : V × V => fApprox2 ell F p.1 p.2),
      ← six_mul_levelLift F L]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun L _ => hstep L]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset (GrVertex ell V)))
    (t := fun L : GrVertex ell V => Fintype.piFinset (fun _ : Fin 4 => goodPairsIn ell L))
    (t' := Fintype.piFinset (fun _ : Fin 4 => goodPairs V))
    (s' := fun z : Fin 4 → V × V =>
      grSlice ell (Submodule.span F2 (Set.range (flatPairs z))) ⊤)
    (f := fun (_ : GrVertex ell V) (z : Fin 4 → V × V) =>
      ∏ i : Fin 4, fApprox2 ell F (z i).1 (z i).2)
    (fun L z => by
      rw [Fintype.mem_piFinset, Fintype.mem_piFinset, mem_grSlice,
        span_range_flatPairs_le_iff]
      constructor
      · rintro ⟨-, hz⟩
        exact ⟨⟨fun i => (Finset.mem_filter.mp (hz i)).2, le_top⟩,
          fun i => (Finset.mem_filter.mp (hz i)).1⟩
      · rintro ⟨⟨hle, -⟩, hz⟩
        exact ⟨Finset.mem_univ _, fun i =>
          Finset.mem_filter.mpr ⟨hz i, hle i⟩⟩)]
  exact Finset.sum_congr rfl fun z _ => by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Definition 7.12's weight: `f_{≈2}` on the four consecutive pairs of an eight-tuple. -/
def octoWeight (ell : ℕ) (F : GrVertex ell V → ℝ) (y : Fin 8 → V) : ℝ :=
  fApprox2 ell F (y 0) (y 1) * fApprox2 ell F (y 2) (y 3)
    * fApprox2 ell F (y 4) (y 5) * fApprox2 ell F (y 6) (y 7)

/-- Each of the four consecutive pairs spans a plane. -/
def OctoGood (y : Fin 8 → V) : Prop :=
  Module.finrank F2 (Submodule.span F2 ({y 0, y 1} : Set V)) = 2 ∧
    Module.finrank F2 (Submodule.span F2 ({y 2, y 3} : Set V)) = 2 ∧
    Module.finrank F2 (Submodule.span F2 ({y 4, y 5} : Set V)) = 2 ∧
    Module.finrank F2 (Submodule.span F2 ({y 6, y 7} : Set V)) = 2

/-- Four `f_{≈2}` factors, read as one octuple weight. -/
theorem octoWeight_flatPairs (ell : ℕ) (F : GrVertex ell V → ℝ) (z : Fin 4 → V × V) :
    (∏ i : Fin 4, fApprox2 ell F (z i).1 (z i).2) = octoWeight ell F (flatPairs z) := by
  rw [Fin.prod_univ_four, octoWeight]
  rfl

open Boolean
open Classical in
/-- A flattened quadruple of pairs is a good octuple exactly when each pair is good. -/
theorem octoGood_flatPairs (z : Fin 4 → V × V) :
    OctoGood (flatPairs z) ↔ ∀ i : Fin 4, z i ∈ goodPairs V := by
  classical
  simp only [OctoGood, goodPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩

omit [DecidableEq V] in
/-- The number of `ℓ`-spaces above a subspace, in the `quadWeight` bookkeeping. -/
theorem card_grSlice_span_top (A : Submodule F2 V) :
    (grSlice ell A ⊤).card
      = quadWeight (Module.finrank F2 V) ell (Module.finrank F2 A) := by
  classical
  rw [quadWeight]
  split_ifs with h
  · exact card_grSlice_top ell _ h
  · rw [card_grSlice_top_eq_zero ell _ (by omega)]

open Classical in
/-- Definition 7.12's weight, extended by zero to the tuples whose pairs do not all span
planes.  Folding the condition into the weight is what lets `sum_span_dim_eq_sum_shapes`
apply verbatim: the class is then cut out by the span dimension alone. -/
noncomputable def octoWeightGood (ell : ℕ) (F : GrVertex ell V → ℝ) (y : Fin 8 → V) : ℝ :=
  if OctoGood y then octoWeight ell F y else 0

open Boolean
open Classical in
/-- **The fourth moment, opened by Definition 7.12's eight formal vectors.**  The classes are
indexed by the dimension `d` of the joint span, and each carries the coefficient
`[k-d, ℓ-d]` that Lemma 7.13 calls `a_d(ℓ)/[ℓ d]`. -/
theorem sum_levelLift_pow_four_octo (F : GrVertex ell V → ℝ) :
    (6 : ℝ) ^ 4 * ∑ L : GrVertex ell V, levelLift 2 ell (fApprox ell F 2) L ^ 4
      = ∑ d ∈ Finset.range 9,
          (quadWeight (Module.finrank F2 V) ell d : ℝ)
            * ∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V =>
                Module.finrank F2 (Submodule.span F2 (Set.range y)) = d),
                octoWeightGood ell F y := by
  classical
  rw [sum_levelLift_pow_four_pairs F]
  -- Reindex the quadruples of pairs as eight-tuples.
  have hre : ∑ z ∈ Fintype.piFinset (fun _ : Fin 4 => goodPairs V),
        (∏ i : Fin 4, fApprox2 ell F (z i).1 (z i).2)
          * ((grSlice ell (Submodule.span F2 (Set.range (flatPairs z))) ⊤).card : ℝ)
      = ∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V => OctoGood y),
          octoWeight ell F y
            * ((grSlice ell (Submodule.span F2 (Set.range y)) ⊤).card : ℝ) := by
    refine Finset.sum_nbij' (fun z => flatPairs z) (fun y => unflatPairs y)
      (fun z hz => ?_) (fun y hy => ?_) (fun z _ => ?_) (fun y _ => ?_) (fun z hz => ?_)
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (octoGood_flatPairs z).mpr (Fintype.mem_piFinset.mp hz)⟩
    · rw [Fintype.mem_piFinset]
      have h := (Finset.mem_filter.mp hy).2
      rw [← flatPairs_unflatPairs y] at h
      exact (octoGood_flatPairs _).mp h
    · exact unflatPairs_flatPairs z
    · exact flatPairs_unflatPairs y
    · rw [octoWeight_flatPairs]
  rw [hre]
  -- Fold the plane condition into the weight.
  have hgood : ∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V => OctoGood y),
        octoWeight ell F y
          * ((grSlice ell (Submodule.span F2 (Set.range y)) ⊤).card : ℝ)
      = ∑ y : Fin 8 → V, octoWeightGood ell F y
          * ((grSlice ell (Submodule.span F2 (Set.range y)) ⊤).card : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [octoWeightGood]
    split_ifs with h
    · rfl
    · rw [zero_mul]
  rw [hgood]
  -- Group by the dimension of the joint span.
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Fin 8 → V)),
      Module.finrank F2 (Submodule.span F2 (Set.range y)) ∈ Finset.range 9 := by
    intro y _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (finrank_span_range_le y)
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun y : Fin 8 → V => octoWeightGood ell F y
      * ((grSlice ell (Submodule.span F2 (Set.range y)) ⊤).card : ℝ))
  rw [← hfib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hd : Module.finrank F2 (Submodule.span F2 (Set.range y)) = d :=
    (Finset.mem_filter.mp hy).2
  rw [card_grSlice_span_top, hd, mul_comm]

open Boolean
open Classical in
/-- **Definition 7.12, formalized**.  The total-dimension-`d` class of the fourth
moment is a sum over *formal* eight-tuples `M : Fin 8 → Fin d → F2` — the shapes, i.e. the
coefficient matrices of the `y`'s in the basis `x` — of an average over independent
`d`-tuples `x` of `V`.  This is exactly the picture §7.3 and §7.4 argue in, and §7.4's
enumeration is the classification of the shapes `M`. -/
theorem octoClassSum_eq_sum_shapes (ell : ℕ) (F : GrVertex ell V → ℝ) (d : ℕ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d),
        octoWeightGood ell F y
      = ∑ p ∈ (Finset.univ.filter (fun M : Fin 8 → Fin d → F2 => IsShape M)) ×ˢ
            (Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)),
          octoWeightGood ell F (fun b => coordMap p.2 (p.1 b)) :=
  sum_span_dim_eq_sum_shapes (octoWeightGood ell F)

/-- The sup norm of Definition 7.12's weight. -/
theorem abs_octoWeightGood_le (ell : ℕ) (F : GrVertex ell V → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x y : V, |fApprox2 ell F x y| ≤ M) (y : Fin 8 → V) :
    |octoWeightGood ell F y| ≤ M ^ 4 := by
  classical
  rw [octoWeightGood]
  split_ifs with h
  · rw [octoWeight, abs_mul, abs_mul, abs_mul]
    have h1 := hM (y 0) (y 1)
    have h2 := hM (y 2) (y 3)
    have h3 := hM (y 4) (y 5)
    have h4 := hM (y 6) (y 7)
    calc |fApprox2 ell F (y 0) (y 1)| * |fApprox2 ell F (y 2) (y 3)|
            * |fApprox2 ell F (y 4) (y 5)| * |fApprox2 ell F (y 6) (y 7)|
        ≤ M * M * M * M := by
          refine mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hM0) h3
            (abs_nonneg _) (by positivity)) h4 (abs_nonneg _) (by positivity)
      _ = M ^ 4 := by ring
  · rw [abs_zero]
    positivity

open Boolean
open Classical in
/-- **The independence correction of §6.3.**  For a fixed shape, replacing the independent
`d`-tuples by all of `V^d` costs `2^d·|V|^{d-1}` times the sup norm — an `O(2^{-k})` relative
error, since the full sum has `|V|^d` terms. -/
theorem abs_octoShapeSum_sub_le {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x y : V, |fApprox2 ell F x y| ≤ M) :
    |(∑ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
          octoWeightGood ell F (fun b => coordMap x (Mx b)))
        - ∑ x : Fin d → V, octoWeightGood ell F (fun b => coordMap x (Mx b))|
      ≤ (2 ^ d * Fintype.card V ^ (d - 1) : ℕ) * M ^ 4 :=
  abs_sum_indep_sub_sum_all _ (fun _ => abs_octoWeightGood_le ell F hM0 hM _)

/-! ### Definition 7.6: the zoom-in restriction

`F_Q[L] = F[L]` for `Q ≤ L`, transported to `G(V ⧸ Q, ℓ - q)` along TR18-006's interval
isomorphism (`grIntervalEquiv`).  §7.3.4 needs it because the bound there is on the level-one
weight of the *zoomed* function, which Corollary 3.4 supplies. -/

/-- **TR17-094 Definition 7.6**.  The zoom-in restriction of `F` at `Q`. -/
noncomputable def restrictIn (ell : ℕ) (F : GrVertex ell V → ℝ) (Q : Submodule F2 V)
    {q t : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t)
    (L : GrVertex t (intervalAmbient Q ⊤)) : ℝ :=
  F (((grIntervalEquiv (le_top : Q ≤ ⊤) hq hell).symm L : _) : GrVertex ell V)

omit [DecidableEq V] in
/-- `F_Q` is Boolean whenever `F` is. -/
theorem restrictIn_bool {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    (Q : Submodule F2 V) {q t : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t) :
    ∀ L, restrictIn ell F Q hq hell L = 0 ∨ restrictIn ell F Q hq hell L = 1 :=
  fun _ => hbool _

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Summing `F_Q` over `G(V ⧸ Q, ℓ-q)` is summing `F` over the slice above `Q`. -/
theorem sum_restrictIn (F : GrVertex ell V → ℝ) (Q : Submodule F2 V)
    {q t : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t) :
    ∑ L : GrVertex t (intervalAmbient Q ⊤), restrictIn ell F Q hq hell L
      = ∑ L ∈ grSlice ell Q ⊤, F L := by
  classical
  have h1 : ∑ L : GrVertex t (intervalAmbient Q ⊤), restrictIn ell F Q hq hell L
      = ∑ L : { L : GrVertex ell V //
          Q ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ ⊤ }, F (L : GrVertex ell V) :=
    Equiv.sum_comp (grIntervalEquiv (le_top : Q ≤ ⊤) hq hell).symm
      (fun L => F (L : GrVertex ell V))
  rw [h1]
  exact (Finset.sum_subtype (grSlice ell Q ⊤) (fun L => mem_grSlice) (fun L => F L)).symm

omit [DecidableEq V] in
/-- **`μ(F_Q) = μ_{Q,in}(F)`.**  The zoom-in average is the mean of the restriction. -/
theorem grMu_restrictIn (F : GrVertex ell V → ℝ) (Q : Submodule F2 V)
    {q t : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t) :
    grMu (restrictIn ell F Q hq hell) = zoomIn ell Q F := by
  classical
  have hcard : (grSlice ell Q ⊤).card
      = Fintype.card (GrVertex t (intervalAmbient Q ⊤)) :=
    card_grSlice_eq_card_grVertex (le_top : Q ≤ ⊤) hq hell
  rw [grMu, Probability.avg, sum_restrictIn F Q hq hell, zoomIn, zoomAvg, Probability.avgOn, ← hcard]
  split_ifs with h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty, zero_div]
  · rfl

/-- The subspace of `V` above `Q` corresponding to a subspace of `V ⧸ Q`. -/
noncomputable def liftSub (Q : Submodule F2 V) (p : Submodule F2 (intervalAmbient Q ⊤)) :
    Submodule F2 V :=
  ((intervalOrderIso (le_top : Q ≤ ⊤) p : { r : Submodule F2 V // Q ≤ r ∧ r ≤ ⊤ }) :
    Submodule F2 V)

omit [Fintype V] [DecidableEq V] in
/-- Every lifted subspace contains the zoom-in `Q`. -/
theorem le_liftSub (Q : Submodule F2 V) (p : Submodule F2 (intervalAmbient Q ⊤)) :
    Q ≤ liftSub Q p :=
  (intervalOrderIso (le_top : Q ≤ ⊤) p).2.1

omit [Fintype V] [DecidableEq V] in
/-- Lifting is an order embedding. -/
theorem liftSub_le_iff (Q : Submodule F2 V) (p p' : Submodule F2 (intervalAmbient Q ⊤)) :
    liftSub Q p ≤ liftSub Q p' ↔ p ≤ p' := by
  have h : ∀ a b : { r : Submodule F2 V // Q ≤ r ∧ r ≤ ⊤ },
      ((a : Submodule F2 V) ≤ (b : Submodule F2 V)) ↔ a ≤ b := fun _ _ => Iff.rfl
  rw [liftSub, liftSub, h, OrderIso.le_iff_le]

omit [DecidableEq V] in
/-- Lifting adds `dim Q` to the rank, the interval `[Q, ⊤]` being the quotient. -/
theorem finrank_liftSub (Q : Submodule F2 V) (p : Submodule F2 (intervalAmbient Q ⊤)) :
    Module.finrank F2 (liftSub Q p) = Module.finrank F2 p + Module.finrank F2 Q :=
  finrank_intervalOrderIso (le_top : Q ≤ ⊤) p

omit [DecidableEq V] in
/-- The lift of a vertex of the quotient Grassmannian, as a subspace of `V`.  It lets a
zoom-in be computed in `[Q, ⊤]` and read back in `V`. -/
theorem liftSub_symm_coe (Q : Submodule F2 V) {q t : ℕ} (hq : Module.finrank F2 Q = q)
    (hell : ell = q + t) (Lb : GrVertex t (intervalAmbient Q ⊤)) :
    ((((grIntervalEquiv (le_top : Q ≤ ⊤) hq hell).symm Lb : _) : GrVertex ell V) :
        Submodule F2 V)
      = liftSub Q (Lb : Submodule F2 (intervalAmbient Q ⊤)) := rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The zoom transport.**  A zoom of `F_Q` inside `V ⧸ Q` is the corresponding zoom of `F`
inside `V`, `q` dimensions deeper on the "in" side. -/
theorem zoomAvg_restrictIn (F : GrVertex ell V → ℝ) (Q : Submodule F2 V)
    {q t : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t)
    (Q' W' : Submodule F2 (intervalAmbient Q ⊤)) :
    zoomAvg t Q' W' (restrictIn ell F Q hq hell)
      = zoomAvg ell (liftSub Q Q') (liftSub Q W') F := by
  classical
  have hmem : ∀ Lb : GrVertex t (intervalAmbient Q ⊤),
      Lb ∈ grSlice t Q' W' ↔
        ((((grIntervalEquiv (le_top : Q ≤ ⊤) hq hell).symm Lb : _) : GrVertex ell V)
          ∈ grSlice ell (liftSub Q Q') (liftSub Q W')) := by
    intro Lb
    rw [mem_grSlice, mem_grSlice, liftSub_symm_coe, liftSub_le_iff, liftSub_le_iff]
  have hinj : Function.Injective
      (fun Lb : GrVertex t (intervalAmbient Q ⊤) =>
        (((grIntervalEquiv (le_top : Q ≤ ⊤) hq hell).symm Lb : _) : GrVertex ell V)) :=
    Subtype.val_injective.comp (grIntervalEquiv (le_top : Q ≤ ⊤) hq hell).symm.injective
  have himg : grSlice ell (liftSub Q Q') (liftSub Q W')
      = (grSlice t Q' W').image
        (fun Lb : GrVertex t (intervalAmbient Q ⊤) =>
          (((grIntervalEquiv (le_top : Q ≤ ⊤) hq hell).symm Lb : _) : GrVertex ell V)) := by
    ext L
    constructor
    · intro hL
      refine Finset.mem_image.mpr ⟨grIntervalEquiv (le_top : Q ≤ ⊤) hq hell
        ⟨L, ⟨le_trans (le_liftSub Q Q') (mem_grSlice.mp hL).1, le_top⟩⟩, ?_, ?_⟩
      · rw [hmem, Equiv.symm_apply_apply]
        exact hL
      · rw [Equiv.symm_apply_apply]
    · intro hL
      obtain ⟨Lb, hLb, rfl⟩ := Finset.mem_image.mp hL
      exact (hmem Lb).mp hLb
  rw [zoomAvg, zoomAvg, Probability.avgOn, Probability.avgOn, himg,
    Finset.sum_image (fun a _ b _ h => hinj h), Finset.card_image_of_injective _ hinj]
  rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 7.8's restriction half**.  `F_Q` is `(m, ε+ε₀)`-pseudorandom whenever
`F` is `(q+m, ε)`-pseudorandom and `μ_{Q,in}(F)` is within `ε₀` of `μ(F)`: a zoom of `F_Q`
is a zoom of `F` with `q` more dimensions zoomed in (`zoomAvg_restrictIn`), and the two means
differ by at most `ε₀`. -/
theorem pseudorandomFun_restrictIn (F : GrVertex ell V → ℝ) (Q : Submodule F2 V)
    {q t m : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t)
    {eps eps0 : ℝ} (hpr : PseudorandomFun ell (q + m) eps F)
    (hmu : |zoomIn ell Q F - grMu F| ≤ eps0) :
    PseudorandomFun t m (eps + eps0) (restrictIn ell F Q hq hell) := by
  classical
  intro Q' W' hQW hQ' hW' hdim
  have hcoor : grCoorder Q (⊤ : Submodule F2 V) = q := by
    simp [grCoorder, submoduleCodim, hq]
  have hamb : Module.finrank F2 (intervalAmbient Q ⊤) + q = Module.finrank F2 V := by
    rw [← hcoor]
    exact finrank_intervalAmbient (le_top : Q ≤ ⊤)
  have hlQ : Module.finrank F2 (liftSub Q Q') = Module.finrank F2 Q' + q := by
    rw [finrank_liftSub, hq]
  have hlW : Module.finrank F2 (liftSub Q W') = Module.finrank F2 W' + q := by
    rw [finrank_liftSub, hq]
  have hWle : Module.finrank F2 W' ≤ Module.finrank F2 (intervalAmbient Q ⊤) :=
    Submodule.finrank_le W'
  have hdim2 : Module.finrank F2 Q' + submoduleCodim W' = m := hdim
  unfold submoduleCodim at hdim2
  have hdim' : Module.finrank F2 (liftSub Q Q') + submoduleCodim (liftSub Q W') = q + m := by
    unfold submoduleCodim
    omega
  have hQle : Module.finrank F2 (liftSub Q Q') ≤ ell := by omega
  have hWge : ell ≤ Module.finrank F2 (liftSub Q W') := by omega
  have h := hpr (liftSub Q Q') (liftSub Q W') ((liftSub_le_iff Q Q' W').mpr hQW)
    hQle hWge hdim'
  rw [← zoomAvg_restrictIn F Q hq hell Q' W'] at h
  rw [grMu_restrictIn]
  have htri := abs_add_le (zoomAvg t Q' W' (restrictIn ell F Q hq hell) - grMu F)
    (grMu F - zoomIn ell Q F)
  have habs : |grMu F - zoomIn ell Q F| ≤ eps0 := by rwa [abs_sub_comm]
  have hsimp : zoomAvg t Q' W' (restrictIn ell F Q hq hell) - grMu F
      + (grMu F - zoomIn ell Q F)
      = zoomAvg t Q' W' (restrictIn ell F Q hq hell) - zoomIn ell Q F := by ring
  rw [hsimp] at htri
  linarith

omit [DecidableEq V] in
/-- Lifting `⊤` gives `⊤`. -/
theorem liftSub_top (Q : Submodule F2 V) : liftSub Q ⊤ = ⊤ := by
  classical
  have hcoor : grCoorder Q (⊤ : Submodule F2 V) = Module.finrank F2 Q := by
    simp [grCoorder, submoduleCodim]
  have hamb : Module.finrank F2 (intervalAmbient Q ⊤) + Module.finrank F2 Q
      = Module.finrank F2 V := by
    rw [← hcoor]
    exact finrank_intervalAmbient (le_top : Q ≤ ⊤)
  have htop : Module.finrank F2 (⊤ : Submodule F2 (intervalAmbient Q ⊤))
      = Module.finrank F2 (intervalAmbient Q ⊤) := finrank_top _ _
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_liftSub, htop]
  omega

omit [DecidableEq V] in
/-- The zoom-in of `F_Q` at a subspace of `V ⧸ Q` is the zoom-in of `F` at its preimage. -/
theorem zoomIn_restrictIn (F : GrVertex ell V → ℝ) (Q : Submodule F2 V)
    {q t : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t)
    (Q' : Submodule F2 (intervalAmbient Q ⊤)) :
    zoomIn t Q' (restrictIn ell F Q hq hell) = zoomIn ell (liftSub Q Q') F := by
  rw [zoomIn, zoomIn, zoomAvg_restrictIn F Q hq hell Q' ⊤, liftSub_top]

omit [DecidableEq V] in
/-- **The point function of `F_Q` is the paper's `r(y)`**.  For `Q = Span{x}`,
`f_{≈1}(F_x)` at the line `ȳ` is `μ_{Span{x,y},in}(F) - μ_{Span{x},in}(F)`. -/
theorem fApprox_one_restrictIn (F : GrVertex ell V → ℝ) (Q : Submodule F2 V)
    {q t : ℕ} (hq : Module.finrank F2 Q = q) (hell : ell = q + t)
    (L1 : GrVertex 1 (intervalAmbient Q ⊤)) :
    fApprox t (restrictIn ell F Q hq hell) 1 L1
      = zoomIn ell (liftSub Q (L1 : Submodule F2 (intervalAmbient Q ⊤))) F
        - zoomIn ell Q F := by
  rw [fApprox_one, zoomIn_restrictIn, grMu_restrictIn]

/-! ### §7.3.4: reducing to the first level by zooming in

The identity the section rests on: for every `x` and `y`,

`f_{≈2}(x, y) = r_x(y) - f_{≈1}(y) - f_{≈1}(x+y)`,

where `r_x(y) = μ_{Span{x,y},in}(F) - μ_{Span{x},in}(F)` is the point function of the zoom-in
restriction `F_x` (`fApprox_one_restrictIn`) and `f_{≈1}` is `F`'s own approximate point
function.  It holds *unconditionally* — the degenerate cases of Definition 7.1 come out
right on the nose, because `Span{x, 0} = Span{x}` and `f_{≈1}(0) = 0`. -/

/-- `μ_{Span{x,y},in}(F) - μ_{Span{x},in}(F)`, the paper's `r(y)` at a fixed `x`. -/
noncomputable def zoomPair (ell : ℕ) (F : GrVertex ell V → ℝ) (x y : V) : ℝ :=
  zoomIn ell (Submodule.span F2 ({x, y} : Set V)) F
    - zoomIn ell (Submodule.span F2 ({x} : Set V)) F

open Boolean
open Classical in
/-- **The §7.3.4 decomposition**, valid for all `x, y`. -/
theorem fApprox2_eq_zoomPair_sub (F : GrVertex ell V → ℝ) (x y : V) :
    fApprox2 ell F x y
      = zoomPair ell F x y - pointFun (fApprox ell F 1) y
        - pointFun (fApprox ell F 1) (x + y) := by
  classical
  -- `f_{≈1}` in zoom-in form.
  have hpt : ∀ z : V, z ≠ 0 →
      pointFun (fApprox ell F 1) z
        = zoomIn ell (Submodule.span F2 ({z} : Set V)) F - grMu F := by
    intro z hz
    rw [pointFun, dite_eq_right hz]
    exact fApprox_one F (⟨Submodule.span F2 ({z} : Set V),
      finrank_span_singleton (K := F2) hz⟩ : GrVertex 1 V)
  have hpt0 : pointFun (fApprox ell F 1) 0 = 0 := pointFun_zero _
  have hbot : Submodule.span F2 ({(0 : V)} : Set V) = ⊥ := by simp
  have hzbot : zoomIn ell (⊥ : Submodule F2 V) F = grMu F := zoomAvg_bot_top F
  by_cases hx : x = 0
  · subst hx
    have hspan : ∀ z : V, Submodule.span F2 ({(0 : V), z} : Set V)
        = Submodule.span F2 ({z} : Set V) := by
      intro z
      rw [Set.insert_eq, Set.singleton_union, Submodule.span_insert_zero]
    by_cases hy : y = 0
    · subst hy
      rw [fApprox2, dite_eq_left rfl, ite_eq_left rfl, zoomPair, hspan, hbot, hpt0, zero_add, hpt0]
      ring
    · rw [fApprox2, dite_eq_left rfl, ite_eq_right hy, zoomPair, hspan, hbot, hzbot, hpt y hy,
        zero_add, hpt y hy]
      ring
  · by_cases hy : y = 0 ∨ y = x
    · have hspan : Submodule.span F2 ({x, y} : Set V) = Submodule.span F2 ({x} : Set V) := by
        rcases hy with rfl | rfl
        · rw [Set.pair_comm, Set.insert_eq, Set.singleton_union,
            Submodule.span_insert_zero]
        · rw [Set.pair_eq_singleton]
      rw [fApprox2, dite_eq_right hx, dite_eq_left hy, zoomPair, hspan]
      rcases hy with rfl | rfl
      · rw [hpt0, add_zero, hpt x hx]
        ring
      · rw [hpt y hx, add_self_eq_zero_f2, hpt0]
        ring
    · have hy0 : y ≠ 0 := fun h => hy (Or.inl h)
      have hyx : y ≠ x := fun h => hy (Or.inr h)
      have h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 :=
        finrank_span_pair_eq_two_iff'.mpr ⟨hy0, hx, fun h => hyx h.symm⟩
      have hz0 : x + y ≠ 0 := fun hc => hyx ((add_eq_zero_iff_eq_f2 x y).mp hc)
      rw [fApprox2, dite_eq_right hx, dite_eq_right hy, dite_eq_left h2]
      rw [fApprox_two F (⟨Submodule.span F2 ({x, y} : Set V), h2⟩ : GrVertex 2 V)]
      rw [sum_subVertices_one_plane (x := x) (y := y)
        (⟨Submodule.span F2 ({x, y} : Set V), h2⟩ : GrVertex 2 V) rfl
        (⟨Submodule.span F2 ({x} : Set V), finrank_span_singleton (K := F2) hx⟩ :
          GrVertex 1 V)
        (⟨Submodule.span F2 ({y} : Set V), finrank_span_singleton (K := F2) hy0⟩ :
          GrVertex 1 V)
        (⟨Submodule.span F2 ({x + y} : Set V), finrank_span_singleton (K := F2) hz0⟩ :
          GrVertex 1 V) rfl rfl rfl]
      rw [zoomPair, hpt y hy0, hpt (x + y) hz0]
      ring

omit [Module F2 V] [DecidableEq V] in
/-- `E_y[h(x+y)] = E_z[h(z)]`: translation is a bijection of `V`. -/
theorem avg_translate (x : V) (h : V → ℝ) :
    Probability.avg (fun y : V => h (x + y)) = Probability.avg h := by
  classical
  unfold Probability.avg
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft x) h

/-- **§7.3.4's first step**.  `(a-b-c)² ≤ 3(a²+b²+c²)` applied to the
decomposition: `E_y[f_{≈2}(x,y)²] ≤ 3E_y[r_x(y)²] + 6E_z[f_{≈1}(z)²]`. -/
theorem avg_sq_fApprox2_le (F : GrVertex ell V → ℝ) (x : V) :
    Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)
      ≤ 3 * Probability.avg (fun y : V => zoomPair ell F x y ^ 2)
        + 6 * Probability.avg (fun z : V => pointFun (fApprox ell F 1) z ^ 2) := by
  classical
  have hpt : ∀ y : V, fApprox2 ell F x y ^ 2
      ≤ 3 * zoomPair ell F x y ^ 2 + 3 * pointFun (fApprox ell F 1) y ^ 2
        + 3 * pointFun (fApprox ell F 1) (x + y) ^ 2 := by
    intro y
    rw [fApprox2_eq_zoomPair_sub F x y]
    nlinarith [sq_nonneg (zoomPair ell F x y + pointFun (fApprox ell F 1) y),
      sq_nonneg (zoomPair ell F x y + pointFun (fApprox ell F 1) (x + y)),
      sq_nonneg (pointFun (fApprox ell F 1) y - pointFun (fApprox ell F 1) (x + y))]
  have hstep := avg_le_avg (f := fun y : V => fApprox2 ell F x y ^ 2)
    (g := fun y : V => 3 * zoomPair ell F x y ^ 2 + 3 * pointFun (fApprox ell F 1) y ^ 2
      + 3 * pointFun (fApprox ell F 1) (x + y) ^ 2) hpt
  refine le_trans hstep (le_of_eq ?_)
  rw [avg_add (fun y : V => 3 * zoomPair ell F x y ^ 2
      + 3 * pointFun (fApprox ell F 1) y ^ 2)
    (fun y : V => 3 * pointFun (fApprox ell F 1) (x + y) ^ 2),
    avg_add (fun y : V => 3 * zoomPair ell F x y ^ 2)
      (fun y : V => 3 * pointFun (fApprox ell F 1) y ^ 2),
    avg_const_mul, avg_const_mul, avg_const_mul,
    avg_translate x (fun z : V => pointFun (fApprox ell F 1) z ^ 2)]
  ring

/-! ### The quotient projection `V → V ⧸ Q`

`liftSub` is the inverse image on *subspaces*; `quotMap` is the projection on *vectors*, and
`mem_liftSub_iff` ties the two together.  §7.3.4 needs both: `r_x` is a function of `y` only
through its class mod `x`, and the sum over `y ∈ V` is therefore `|Q|` times a sum over
`V ⧸ Q`. -/

/-- The projection `V → V ⧸ Q`, in the `intervalAmbient` presentation. -/
noncomputable def quotMap (Q : Submodule F2 V) : V →ₗ[F2] intervalAmbient Q ⊤ :=
  (Submodule.comap (⊤ : Submodule F2 V).subtype Q).mkQ ∘ₗ
    (Submodule.topEquiv (R := F2) (M := V)).symm.toLinearMap

omit [Fintype V] [DecidableEq V] in
/-- The quotient map onto `V ⧸ Q` is surjective. -/
theorem quotMap_surjective (Q : Submodule F2 V) : Function.Surjective (quotMap Q) :=
  (Submodule.mkQ_surjective _).comp (Submodule.topEquiv (R := F2) (M := V)).symm.surjective

omit [Fintype V] [DecidableEq V] in
/-- `v` lies in the inverse image of `p` exactly when its class does. -/
theorem mem_liftSub_iff (Q : Submodule F2 V) (p : Submodule F2 (intervalAmbient Q ⊤))
    (v : V) : v ∈ liftSub Q p ↔ quotMap Q v ∈ p := by
  classical
  rw [liftSub, intervalOrderIso_apply_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap] at hu
    exact hu
  · intro hv
    exact ⟨⟨v, Submodule.mem_top⟩, Submodule.mem_comap.mpr hv, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- Lifting `⊥` gives `Q` itself: the interval's bottom is the zoom-in. -/
theorem liftSub_bot (Q : Submodule F2 V) : liftSub Q ⊥ = Q := by
  rw [liftSub, intervalOrderIso_apply_coe, Submodule.comap_bot, Submodule.ker_mkQ,
    Submodule.map_comap_subtype, top_inf_eq]

omit [Fintype V] [DecidableEq V] in
/-- The kernel of the quotient map is `Q`. -/
theorem quotMap_eq_zero_iff (Q : Submodule F2 V) (v : V) : quotMap Q v = 0 ↔ v ∈ Q := by
  have h := mem_liftSub_iff Q ⊥ v
  rw [liftSub_bot Q] at h
  simpa using h.symm

/-- Characteristic two: every vector is its own negative. -/
theorem add_self_eq_zero_mod2 {M : Type*} [AddCommGroup M] [Module F2 M] (m : M) :
    m + m = 0 := by
  have h2 : (2 : F2) = 0 := by decide
  rw [← two_smul F2 m, h2, zero_smul]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Every fibre of a linear map has the size of its kernel. -/
theorem card_fiber_eq_card_ker {W : Type u} [AddCommGroup W] [Module F2 W]
    (π : V →ₗ[F2] W) {w : W} {v₀ : V} (hv₀ : π v₀ = w) :
    (Finset.univ.filter (fun v : V => π v = w)).card
      = (Finset.univ.filter (fun v : V => π v = 0)).card := by
  classical
  refine Finset.card_bij' (fun v _ => v + v₀) (fun u _ => u + v₀)
    (fun v hv => ?_) (fun u hu => ?_) (fun v _ => ?_) (fun u _ => ?_)
  · rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, hv.2, hv₀, add_self_eq_zero_mod2]
  · rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, hu.2, hv₀, zero_add]
  · show v + v₀ + v₀ = v
    rw [add_assoc, add_self_eq_zero_mod2, add_zero]
  · show u + v₀ + v₀ = u
    rw [add_assoc, add_self_eq_zero_mod2, add_zero]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **A sum along a surjective linear map** is `|ker|` times the sum downstairs. -/
theorem sum_comp_surjective {W : Type u} [AddCommGroup W] [Module F2 W] [Fintype W]
    (π : V →ₗ[F2] W) (hsurj : Function.Surjective π) (h : W → ℝ) :
    ∑ v : V, h (π v)
      = ((Finset.univ.filter (fun v : V => π v = 0)).card : ℝ) * ∑ w : W, h w := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := fun v : V => π v) (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset W))
    (fun v _ => Finset.mem_univ _) (fun v => h (π v))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨v₀, hv₀⟩ := hsurj w
  have hval : ∀ v ∈ Finset.univ.filter (fun v : V => π v = w), h (π v) = h w :=
    fun v hv => by rw [(Finset.mem_filter.mp hv).2]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
    card_fiber_eq_card_ker π hv₀]

open Boolean
open Classical in
/-- A line has two points, so the kernel of `V → V ⧸ Span{x}` has two elements. -/
theorem card_ker_quotMap_singleton {x : V} (hx : x ≠ 0) :
    (Finset.univ.filter
      (fun v : V => quotMap (Submodule.span F2 ({x} : Set V)) v = 0)).card = 2 := by
  classical
  have hset : Finset.univ.filter
      (fun v : V => quotMap (Submodule.span F2 ({x} : Set V)) v = 0)
      = {0, x} := by
    ext v
    rw [Finset.mem_filter, quotMap_eq_zero_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨-, a, rfl⟩
      by_cases ha : a = 0
      · rw [ha, zero_smul]
        simp
      · rw [(f2_ne_zero_iff_eq_one a).mp ha, one_smul]
        simp
    · intro hv
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨0, by simp⟩
      · rw [Finset.mem_singleton] at hv
        exact ⟨1, by rw [hv, one_smul]⟩
  rw [hset, Finset.card_insert_of_notMem (by simpa using fun h => hx h.symm),
    Finset.card_singleton]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **`r_x` is the point function of `F_x`**.  `zoomPair ell F x y` is
`f_{≈1}(F_x)` evaluated at the class of `y` modulo `x` — including the degenerate case
`y ∈ Span{x}`, where both sides are `0`. -/
theorem zoomPair_eq_pointFun (F : GrVertex ell V → ℝ) {x : V} (hx : x ≠ 0)
    {Q : Submodule F2 V} (hQ : Q = Submodule.span F2 ({x} : Set V))
    {t : ℕ} (hq : Module.finrank F2 Q = 1) (hell : ell = 1 + t) (y : V) :
    zoomPair ell F x y
      = pointFun (fApprox t (restrictIn ell F Q hq hell) 1) (quotMap Q y) := by
  classical
  have hxQ : x ∈ Q := by
    rw [hQ]
    exact Submodule.subset_span (by simp)
  by_cases hy : quotMap Q y = 0
  · rw [hy, pointFun_zero, zoomPair]
    have hmem : y ∈ Q := (quotMap_eq_zero_iff Q y).mp hy
    have hspan : Submodule.span F2 ({x, y} : Set V) = Submodule.span F2 ({x} : Set V) := by
      rw [← hQ]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · exact hxQ
        · exact hmem
      · rw [hQ, Submodule.span_le]
        rintro z rfl
        exact Submodule.subset_span (by simp)
    rw [hspan]
    ring
  · have hyQ : y ∉ Q := fun h => hy ((quotMap_eq_zero_iff Q y).mpr h)
    have hyne : y ≠ 0 := fun h => hyQ (h ▸ Submodule.zero_mem Q)
    have hyx : y ≠ x := fun h => hyQ (h ▸ hxQ)
    have h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2 :=
      finrank_span_pair_eq_two_iff'.mpr ⟨hyne, hx, fun h => hyx h.symm⟩
    have hkey : Submodule.span F2 ({x, y} : Set V)
        = liftSub Q (Submodule.span F2
            ({quotMap Q y} : Set (intervalAmbient Q ⊤))) := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · rw [SetLike.mem_coe, mem_liftSub_iff, (quotMap_eq_zero_iff Q z).mpr hxQ]
          exact Submodule.zero_mem _
        · rw [SetLike.mem_coe, mem_liftSub_iff]
          exact Submodule.subset_span (by simp)
      · rw [h2, finrank_liftSub, finrank_span_singleton (K := F2) hy, hq]
    have hfa := fApprox_one_restrictIn F Q hq hell
      (⟨Submodule.span F2 ({quotMap Q y} : Set (intervalAmbient Q ⊤)),
        finrank_span_singleton (K := F2) hy⟩ : GrVertex 1 (intervalAmbient Q ⊤))
    rw [pointFun, dite_eq_right hy, hfa, zoomPair, hkey, ← hQ]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- The kernel of `V → V ⧸ Q` has `2^{dim Q}` elements. -/
theorem card_ker_quotMap (Q : Submodule F2 V) :
    (Finset.univ.filter (fun v : V => quotMap Q v = 0)).card
      = 2 ^ Module.finrank F2 Q := by
  classical
  have hset : Finset.univ.filter (fun v : V => quotMap Q v = 0)
      = Finset.univ.filter (fun v : V => v ∈ Q) := by
    ext v
    simp [quotMap_eq_zero_iff]
  rw [hset]
  have hc : (Finset.univ.filter (fun v : V => v ∈ Q)).card = Nat.card (Q : Type u) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc, card_eq_two_pow_finrank]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `|V| = 2^{dim Q}·|V ⧸ Q|`. -/
theorem card_eq_card_ker_mul_quot (Q : Submodule F2 V) :
    (Fintype.card V : ℝ)
      = (2 : ℝ) ^ Module.finrank F2 Q * (Fintype.card (intervalAmbient Q ⊤) : ℝ) := by
  classical
  have h := sum_comp_surjective (quotMap Q) (quotMap_surjective Q) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [card_ker_quotMap Q] at h
  rw [h]
  norm_num

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **§7.3.4's transport to the quotient.**  `E_{y ∈ V}[r_x(y)²]` is exactly
`E_{w ∈ V ⧸ Span{x}}[f_{≈1}(F_x)(w)²]` — the projection is `|Span{x}|`-to-one, and both the
sum and the cardinality pick up the same factor. -/
theorem avg_sq_zoomPair_eq (F : GrVertex ell V → ℝ) {x : V} (hx : x ≠ 0)
    {Q : Submodule F2 V} (hQ : Q = Submodule.span F2 ({x} : Set V))
    {t : ℕ} (hq : Module.finrank F2 Q = 1) (hell : ell = 1 + t) :
    Probability.avg (fun y : V => zoomPair ell F x y ^ 2)
      = Probability.avg (fun w : intervalAmbient Q ⊤ =>
          pointFun (fApprox t (restrictIn ell F Q hq hell) 1) w ^ 2) := by
  classical
  set g : GrVertex 1 (intervalAmbient Q ⊤) → ℝ :=
    fApprox t (restrictIn ell F Q hq hell) 1 with hgdef
  have hfun : ∀ y : V, zoomPair ell F x y ^ 2
      = pointFun g (quotMap Q y) ^ 2 := by
    intro y
    rw [hgdef, zoomPair_eq_pointFun F hx hQ hq hell y]
  have hsum := sum_comp_surjective (quotMap Q) (quotMap_surjective Q)
    (fun w : intervalAmbient Q ⊤ => pointFun g w ^ 2)
  rw [card_ker_quotMap Q, hq] at hsum
  have hcard := card_eq_card_ker_mul_quot (V := V) Q
  rw [hq] at hcard
  rw [Probability.avg, Probability.avg, Finset.sum_congr rfl (fun y _ => hfun y), hsum, hcard]
  have hq2 : (0 : ℝ) < (2 : ℝ) ^ (1 : ℕ) := by norm_num
  rcases Nat.eq_zero_or_pos (Fintype.card (intervalAmbient Q ⊤)) with h0 | hpos
  · rw [h0]
    simp
  · have hne : ((Fintype.card (intervalAmbient Q ⊤) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card (intervalAmbient Q ⊤) : ℝ) := by exact_mod_cast hpos
      exact this.ne'
    field_simp
    push_cast
    ring

open Boolean
open Classical in
/-- **§7.3.4's sup bound**.  `‖g‖_∞ ≤ 12W^{=1}[F_x]/[ℓ-1, 1] + 24W^{=1}[F]/[ℓ 1]`,
where `g(x) = E_y[f_{≈2}(x,y)²]`.  The paper's constants are `3` and `6`; ours are four
times larger because `avg_sq_pointFun_le_two_normSq` and Claim 6.1 each cost a factor `2`.

This is where Corollary 3.4 enters §7: both level-one weights are `O(ε^{4/3})` for a
pseudorandom `F`, so `‖g‖_∞ = O(2^{-ℓ}ε^{4/3})` — the `2^{-ℓ}` saving that §7.3.4 needs and
that no sup-norm bound on `f_{≈2}` can give. -/
theorem avg_sq_fApprox2_le_weights (hell : 1 < ell) (F : GrVertex ell V → ℝ) {x : V} (hx : x ≠ 0)
    {Q : Submodule F2 V} (hQ : Q = Submodule.span F2 ({x} : Set V))
    {t : ℕ} (hq : Module.finrank F2 Q = 1) (hellt : ell = 1 + t)
    (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    (herr : 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) ≤ eta)
    (ht : 1 < t) (hkt : 27 * t ^ 4 ≤ Module.finrank F2 (intervalAmbient Q ⊤))
    {Fcx : ℕ → GrVertex t (intervalAmbient Q ⊤) → ℝ}
    (hFcx : IsLevelFamily t (restrictIn ell F Q hq hellt) Fcx)
    {etax : ℝ} (hetax : levelWeight Fcx 1 = etax)
    (herrx : 3 * (2 : ℝ) ^ (13 * t ^ 4)
      / (2 : ℝ) ^ (Module.finrank F2 (intervalAmbient Q ⊤) / 2) ≤ etax) :
    Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)
      ≤ 12 * etax / (gauss2 t 1 : ℝ) + 24 * eta / (gauss2 ell 1 : ℝ) := by
  classical
  have hstep := avg_sq_fApprox2_le F x
  have hquot := avg_sq_zoomPair_eq F hx hQ hq hellt
  have hA := avg_sq_pointFun_fApprox_one_le (V := intervalAmbient Q ⊤) (ell := t)
    ht hkt (restrictIn_bool hbool Q hq hellt) hFcx hetax herrx
  have hB := avg_sq_pointFun_fApprox_one_le (V := V) (ell := ell) hell hk hbool hFc heta herr
  rw [hquot] at hstep
  refine le_trans hstep ?_
  have h3 : (3 : ℝ) * Probability.avg (fun w : intervalAmbient Q ⊤ =>
        pointFun (fApprox t (restrictIn ell F Q hq hellt) 1) w ^ 2)
      ≤ 3 * (4 * etax / (gauss2 t 1 : ℝ)) := by linarith
  have h6 : (6 : ℝ) * Probability.avg (fun z : V => pointFun (fApprox ell F 1) z ^ 2)
      ≤ 6 * (4 * eta / (gauss2 ell 1 : ℝ)) := by linarith
  have hsum : (3 : ℝ) * (4 * etax / (gauss2 t 1 : ℝ)) + 6 * (4 * eta / (gauss2 ell 1 : ℝ))
      = 12 * etax / (gauss2 t 1 : ℝ) + 24 * eta / (gauss2 ell 1 : ℝ) := by ring
  linarith

/-- Fubini for a double average. -/
theorem avg_avg_prod {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (h : alpha → beta → ℝ) :
    Probability.avg (fun a : alpha => Probability.avg (fun b : beta => h a b))
      = Probability.avg (fun p : alpha × beta => h p.1 p.2) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, ← Finset.sum_div, div_div]
  push_cast
  rw [mul_comm]

/-- `E[g²] ≤ ‖g‖_∞·E[g]` for a nonnegative `g` — equation (17) of §7.3.4. -/
theorem avg_sq_le_sup_mul_avg {alpha : Type*} [Fintype alpha] (g : alpha → ℝ) {B : ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hB : ∀ a, g a ≤ B) :
    Probability.avg (fun a : alpha => g a ^ 2) ≤ B * Probability.avg g := by
  classical
  have hpt : ∀ a : alpha, g a ^ 2 ≤ B * g a := by
    intro a
    nlinarith [hg0 a, hB a]
  have h := avg_le_avg (f := fun a : alpha => g a ^ 2) (g := fun a : alpha => B * g a) hpt
  rwa [avg_const_mul] at h

/-- **TR17-094 equation (17)**, the shape §7.3.4 concludes in.  With `B` any
uniform bound on `g(x) = E_y[f_{≈2}(x,y)²]` — `avg_sq_fApprox2_le_weights` supplies one, of
order `2^{-ℓ}ε^{4/3}` once Corollary 3.4 is applied to `F` and to each `F_x` —

`2^{3ℓ}·E_x[g(x)²] ≤ 2^{3ℓ}·B·‖f_{≈2}‖₂²`. -/
theorem section734_bound (ell : ℕ) (F : GrVertex ell V → ℝ) {B : ℝ}
    (hB : ∀ x : V, Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) ≤ B) :
    (2 : ℝ) ^ (3 * ell)
        * Probability.avg (fun x : V => Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) ^ 2)
      ≤ (2 : ℝ) ^ (3 * ell) * B
          * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  have hg0 : ∀ x : V, 0 ≤ Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) := by
    intro x
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have h := avg_sq_le_sup_mul_avg
    (fun x : V => Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)) hg0 hB
  rw [avg_avg_prod (fun x y : V => fApprox2 ell F x y ^ 2)] at h
  calc (2 : ℝ) ^ (3 * ell)
        * Probability.avg (fun x : V => Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) ^ 2)
      ≤ (2 : ℝ) ^ (3 * ell)
          * (B * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-! ### §7.3.4's use of Corollary 3.4

`W^{=1}[G] ≤ 100ε^{4/3}` for a Boolean `(1, ε)`-pseudorandom `G` of density at most `2ε`.
The paper applies Corollary 3.4 directly, but its dimension hypothesis `6ℓ + 3log₂(1/δ) + c₀
≤ k` is **not** available for the zoomed function `F_x`, whose density can be arbitrarily
small.  The fix is a case split at `δ = ε^{4/3}`: below it, Parseval alone gives
`W^{=1}[G] ≤ ‖G‖₂² = δ ≤ ε^{4/3}`; above it, `log₂(1/δ) < (4/3)log₂(1/ε)` and the dimension
hypothesis follows from one in terms of `ε`.  Corollary 3.4 is then applied at
`ε' = max(ε, (9/2)δ^{2/3})`, and both cases of that maximum land under `100ε^{4/3}`. -/

theorem two_rpow_four_thirds_le_three : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 3 := by
  have h16 : (2 : ℝ) ^ ((4 : ℝ) / 3) = (16 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) from by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h27 : (27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) from by norm_num,
      ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hle : (16 : ℝ) ^ ((1 : ℝ) / 3) ≤ (27 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [h16]
  linarith [hle, h27]

open Boolean
open Classical in
/-- **The level-one weight of a pseudorandom Boolean function.** -/
theorem levelWeight_one_le_of_pseudorandom {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    {W : Type u} [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] {m : ℕ}
    (hm : 10 < m) (G : GrVertex m W → ℝ) (hbool : ∀ L, G L = 0 ∨ G L = 1)
    (Gc : ℕ → GrVertex m W → ℝ) (hGc : IsLevelFamily m G Gc)
    {delta eps : ℝ} (hmu : grMu G = delta) (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hpr : PseudorandomFun m 1 eps G) (hdle : delta ≤ 2 * eps)
    (hdim : (6 * m : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 W : ℝ)) :
    levelWeight Gc 1 ≤ 100 * eps ^ ((4 : ℝ) / 3) := by
  classical
  have he43 : (0 : ℝ) < eps ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos heps _
  -- Parseval: `W^{=1}[G] ≤ ‖G‖₂² = δ`.
  have hpar : levelWeight Gc 1 ≤ delta := by
    have h := levelWeight_zero_add_le (V := W) (ell := m) (r := 1) (by omega) (by omega) hGc
    have hnorm : grNormSq G = delta := by
      rw [grNormSq_eq_grMu_of_bool hbool, hmu]
    rw [hnorm] at h
    have h0 := levelWeight_nonneg Gc 0
    linarith
  rcases le_or_gt delta (eps ^ ((4 : ℝ) / 3)) with hsmall | hbig
  · linarith
  · -- `δ > ε^{4/3}`, so `log₂(1/δ) < (4/3)log₂(1/ε)` and Corollary 3.4 applies.
    have hd0 : 0 < delta := lt_trans he43 hbig
    have hlog : Real.logb 2 (1 / delta) ≤ (4 : ℝ) / 3 * Real.logb 2 (1 / eps) := by
      have h1 : Real.logb 2 (eps ^ ((4 : ℝ) / 3)) ≤ Real.logb 2 delta :=
        Real.logb_le_logb_of_le (by norm_num) he43 hbig.le
      rw [Real.logb_rpow_eq_mul_logb_of_pos heps] at h1
      rw [show (1 : ℝ) / delta = delta⁻¹ from one_div delta, Real.logb_inv,
        show (1 : ℝ) / eps = eps⁻¹ from one_div eps, Real.logb_inv]
      linarith
    have hlogeps : 0 ≤ Real.logb 2 (1 / eps) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ heps]; linarith)
    have hdim' : (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0
        ≤ (Module.finrank F2 W : ℝ) := by linarith
    -- `x^{a} · x = x^{a+1}`, used at `a = 1/3`.
    have hadd : ∀ z : ℝ, 0 < z → z ^ ((1 : ℝ) / 3) * z = z ^ ((4 : ℝ) / 3) := by
      intro z hz
      have h := Real.rpow_add hz ((1 : ℝ) / 3) 1
      rw [Real.rpow_one] at h
      rw [← h]
      norm_num
    set eps' : ℝ := max eps ((9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3)) with heps'def
    have hepsle : eps ≤ eps' := le_max_left _ _
    have hgeq : (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps' := le_max_right _ _
    have h := h34 W m hm G hbool Gc hGc delta eps' hmu hd0 hdim' hgeq
      (hpr.mono_eps hepsle)
    rcases max_cases eps ((9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3)) with ⟨hmax, -⟩ | ⟨hmax, -⟩
    · -- `ε' = ε`:  `√(200ε)·δ ≤ 15√ε·2ε ≤ 30ε^{4/3}`.
      rw [heps'def, hmax] at h
      have h200 : Real.sqrt 200 ≤ 15 := by
        have hle : Real.sqrt 200 ≤ Real.sqrt 225 := Real.sqrt_le_sqrt (by norm_num)
        rwa [show (225 : ℝ) = 15 ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)] at hle
      have hsq : Real.sqrt (200 * eps) ≤ 15 * Real.sqrt eps := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 200) eps]
        exact mul_le_mul_of_nonneg_right h200 (Real.sqrt_nonneg eps)
      have hse : Real.sqrt eps ≤ eps ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge heps heps1 (by norm_num)
      have hprod : Real.sqrt (200 * eps) * delta ≤ 30 * eps ^ ((4 : ℝ) / 3) := by
        calc Real.sqrt (200 * eps) * delta ≤ (15 * Real.sqrt eps) * (2 * eps) :=
              mul_le_mul hsq hdle hd0.le (by positivity)
          _ = 30 * (Real.sqrt eps * eps) := by ring
          _ ≤ 30 * (eps ^ ((1 : ℝ) / 3) * eps) := by nlinarith [hse, heps]
          _ = 30 * eps ^ ((4 : ℝ) / 3) := by rw [hadd eps heps]
      linarith [h, hprod, he43]
    · -- `ε' = (9/2)δ^{2/3}`:  `√(900δ^{2/3})·δ = 30δ^{4/3} ≤ 90ε^{4/3}`.
      rw [heps'def, hmax] at h
      have hcube : (delta ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = delta ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (delta ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hd0.le]
        norm_num
      have hsq0 : (30 * delta ^ ((1 : ℝ) / 3)) ^ (2 : ℕ)
          = 200 * ((9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3)) := by
        rw [mul_pow, hcube]
        ring
      have hsq : Real.sqrt (200 * ((9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3)))
          = 30 * delta ^ ((1 : ℝ) / 3) := by
        rw [← hsq0]
        exact Real.sqrt_sq (by positivity)
      rw [hsq, mul_assoc, hadd delta hd0] at h
      have h2c : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 3 := by
        have h16 : (2 : ℝ) ^ ((4 : ℝ) / 3) = (16 : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) from by norm_num,
            ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        have h27 : (27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
          rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) from by norm_num,
            ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hle : (16 : ℝ) ^ ((1 : ℝ) / 3) ≤ (27 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        rw [h16]
        linarith [hle, h27]
      have hmono : delta ^ ((4 : ℝ) / 3) ≤ (2 * eps) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow hd0.le hdle (by norm_num)
      have hsplit : (2 * eps) ^ ((4 : ℝ) / 3)
          = (2 : ℝ) ^ ((4 : ℝ) / 3) * eps ^ ((4 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) heps.le
      rw [hsplit] at hmono
      nlinarith [h, hmono, h2c, he43]

open Boolean
open Classical in
/-- **§7.3.4's sup bound, with the Claim 6.1 errors kept additive.**  No lower bound on
either level-one weight is needed, so this applies for every `x` — including those where the
zoom-in `F_x` has vanishingly small density. -/
theorem avg_sq_fApprox2_le_weights' (hell : 1 < ell) (F : GrVertex ell V → ℝ) {x : V} (hx : x ≠ 0)
    {Q : Submodule F2 V} (hQ : Q = Submodule.span F2 ({x} : Set V))
    {t : ℕ} (hq : Module.finrank F2 Q = 1) (hellt : ell = 1 + t)
    (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 1 = eta)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    (ht : 1 < t) (hkt : 27 * t ^ 4 ≤ Module.finrank F2 (intervalAmbient Q ⊤))
    {Fcx : ℕ → GrVertex t (intervalAmbient Q ⊤) → ℝ}
    (hFcx : IsLevelFamily t (restrictIn ell F Q hq hellt) Fcx)
    {etax : ℝ} (hetax : levelWeight Fcx 1 = etax) :
    Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)
      ≤ 6 * (etax + 3 * (2 : ℝ) ^ (13 * t ^ 4)
              / (2 : ℝ) ^ (Module.finrank F2 (intervalAmbient Q ⊤) / 2))
            / (gauss2 t 1 : ℝ)
        + 12 * (eta + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
              / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ) := by
  classical
  have hstep := avg_sq_fApprox2_le F x
  have hquot := avg_sq_zoomPair_eq F hx hQ hq hellt
  have hA := avg_sq_pointFun_fApprox_one_le' (V := intervalAmbient Q ⊤) (ell := t)
    ht hkt (restrictIn_bool hbool Q hq hellt) hFcx hetax
  have hB := avg_sq_pointFun_fApprox_one_le' (V := V) (ell := ell) hell hk hbool hFc heta
  rw [hquot] at hstep
  refine le_trans hstep ?_
  have h3 : (3 : ℝ) * Probability.avg (fun w : intervalAmbient Q ⊤ =>
        pointFun (fApprox t (restrictIn ell F Q hq hellt) 1) w ^ 2)
      ≤ 3 * (2 * (etax + 3 * (2 : ℝ) ^ (13 * t ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 (intervalAmbient Q ⊤) / 2))
        / (gauss2 t 1 : ℝ)) := by linarith
  have h6 : (6 : ℝ) * Probability.avg (fun z : V => pointFun (fApprox ell F 1) z ^ 2)
      ≤ 6 * (2 * (eta + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ)) := by linarith
  have hr1 : (3 : ℝ) * (2 * (etax + 3 * (2 : ℝ) ^ (13 * t ^ 4)
        / (2 : ℝ) ^ (Module.finrank F2 (intervalAmbient Q ⊤) / 2)) / (gauss2 t 1 : ℝ))
      = 6 * (etax + 3 * (2 : ℝ) ^ (13 * t ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 (intervalAmbient Q ⊤) / 2))
        / (gauss2 t 1 : ℝ) := by ring
  have hr2 : (6 : ℝ) * (2 * (eta + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
        / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ))
      = 12 * (eta + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ) := by ring
  linarith

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The zoomed function's level-one weight**.  `W^{=1}[F_x] ≤ 300ε^{4/3}` for
every `x ≠ 0`, uniformly: `F_x` is `(1, 2ε)`-pseudorandom by `pseudorandomFun_restrictIn`
and has density at most `2ε`, so `levelWeight_one_le_of_pseudorandom` applies at `2ε`. -/
theorem levelWeight_one_restrictIn_le {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 11 < ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    {Q : Submodule F2 V} (hq : Module.finrank F2 Q = 1)
    {t : ℕ} (hellt : ell = 1 + t)
    (hdim : (6 * t : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0
      ≤ (Module.finrank F2 (intervalAmbient Q ⊤) : ℝ))
    {Fcx : ℕ → GrVertex t (intervalAmbient Q ⊤) → ℝ}
    (hFcx : IsLevelFamily t (restrictIn ell F Q hq hellt) Fcx) :
    levelWeight Fcx 1 ≤ 300 * eps ^ ((4 : ℝ) / 3) := by
  classical
  have hell2 : 2 ≤ ell := by omega
  -- `|μ_{Q,in}(F) - μ(F)| ≤ ε`, from Claim 7.8.
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 hell2 F hpr
  have hzoom : |zoomIn ell Q F - grMu F| ≤ eps := by
    have h := hpr1 Q ⊤ le_top (by omega) (by rw [finrank_top]; omega) (by simp [hq])
    rwa [← zoomIn_def] at h
  -- `F_x` is `(1, 2ε)`-pseudorandom of density at most `2ε`.
  have hprx : PseudorandomFun t 1 (eps + eps) (restrictIn ell F Q hq hellt) :=
    pseudorandomFun_restrictIn (m := 1) F Q hq hellt hpr hzoom
  have hmux : grMu (restrictIn ell F Q hq hellt) = zoomIn ell Q F :=
    grMu_restrictIn F Q hq hellt
  have hdx : zoomIn ell Q F ≤ 2 * (2 * eps) := by
    have h := (abs_le.mp hzoom).2
    rw [hmu] at h
    linarith
  have h2eps : (0 : ℝ) < 2 * eps := by linarith
  have hsum : eps + eps = 2 * eps := by ring
  rw [hsum] at hprx
  have hmain := levelWeight_one_le_of_pseudorandom h34 (m := t) (by omega)
    (restrictIn ell F Q hq hellt) (restrictIn_bool hbool Q hq hellt) Fcx hFcx
    hmux h2eps heps1 hprx hdx hdim
  -- `100(2ε)^{4/3} ≤ 300ε^{4/3}`.
  have hsplit : (2 * eps) ^ ((4 : ℝ) / 3)
      = (2 : ℝ) ^ ((4 : ℝ) / 3) * eps ^ ((4 : ℝ) / 3) :=
    Real.mul_rpow (by norm_num) heps0.le
  have he43 : (0 : ℝ) < eps ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos heps0 _
  rw [hsplit] at hmain
  nlinarith [hmain, two_rpow_four_thirds_le_three, he43]

omit [DecidableEq V] in
/-- The quotient `V ⧸ Q` has rank `k - dim Q`, in the addition form that avoids natural
subtraction. -/
theorem finrank_intervalAmbient_top (Q : Submodule F2 V) :
    Module.finrank F2 (intervalAmbient Q ⊤) + Module.finrank F2 Q
      = Module.finrank F2 V := by
  have hcoor : grCoorder Q (⊤ : Submodule F2 V) = Module.finrank F2 Q := by
    simp [grCoorder, submoduleCodim]
  rw [← hcoor]
  exact finrank_intervalAmbient (le_top : Q ≤ ⊤)

open Boolean
open Classical in
/-- `f_{≈2}(0, y) = -f_{≈1}(y)`. -/
theorem fApprox2_zero_left (F : GrVertex ell V → ℝ) (y : V) :
    fApprox2 ell F 0 y = -pointFun (fApprox ell F 1) y := by
  classical
  by_cases hy : y = 0
  · rw [hy, fApprox2, dite_eq_left rfl, ite_eq_left rfl, pointFun_zero, neg_zero]
  · rw [fApprox2, dite_eq_left rfl, ite_eq_right hy, pointFun, dite_eq_right hy]
    have h := fApprox_one F (⟨Submodule.span F2 ({y} : Set V),
      finrank_span_singleton (K := F2) hy⟩ : GrVertex 1 V)
    rw [h]
    ring

open Boolean
open Classical in
/-- **§7.3.4's uniform bound**.  `g(x) = E_y[f_{≈2}(x,y)²]` is bounded, uniformly
in `x`, by `O(ε^{4/3}/[ℓ 1]) + O(2^{13ℓ⁴-⌊k/2⌋})` — the `2^{-ℓ}ε^{4/3}` of the paper. -/
theorem section734_sup {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 11 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    {t : ℕ} (hellt : ell = 1 + t)
    (hkt : 27 * t ^ 4 + 1 ≤ Module.finrank F2 V)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * t : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ))
    (x : V) :
    Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)
      ≤ 6 * (300 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * t ^ 4)
              / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) / (gauss2 t 1 : ℝ)
        + 12 * (100 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
              / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ) := by
  classical
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hkl : ell < Module.finrank F2 V :=
    lt_of_lt_of_le hlt4 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hk)
  have hgt : (0 : ℝ) < (gauss2 t 1 : ℝ) := by
    exact_mod_cast gauss2_pos (show 1 ≤ t by omega)
  have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    exact_mod_cast gauss2_pos (show 1 ≤ ell by omega)
  have he43 : (0 : ℝ) < eps ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos heps0 _
  have hErrt : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ (13 * t ^ 4)
      / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2) := by positivity
  -- `W^{=1}[F] ≤ 100ε^{4/3}`.
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 (by omega) F hpr
  have heta : levelWeight Fc 1 ≤ 100 * eps ^ ((4 : ℝ) / 3) :=
    levelWeight_one_le_of_pseudorandom h34 (m := ell) (by omega) F hbool Fc hFc hmu heps0
      (by linarith) hpr1 (by linarith) hdimA
  have hB := avg_sq_pointFun_fApprox_one_le' (V := V) (ell := ell) (by omega) hk hbool hFc
    (rfl : levelWeight Fc 1 = levelWeight Fc 1)
  have hBnd : Probability.avg (fun z : V => pointFun (fApprox ell F 1) z ^ 2)
      ≤ 2 * (100 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ) := by
    refine le_trans hB ?_
    rw [div_le_div_iff₀ hge hge]
    nlinarith [heta, hge]
  by_cases hx : x = 0
  · -- `f_{≈2}(0, y) = -f_{≈1}(y)`.
    subst hx
    have hpt : ∀ y : V, fApprox2 ell F 0 y ^ 2 = pointFun (fApprox ell F 1) y ^ 2 := by
      intro y
      rw [fApprox2_zero_left F y]
      ring
    rw [Probability.avg, Finset.sum_congr rfl (fun y _ => hpt y), ← Probability.avg]
    have hpos : (0 : ℝ) ≤ 6 * (300 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * t ^ 4)
        / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) / (gauss2 t 1 : ℝ) := by positivity
    have hnum : (0 : ℝ) ≤ 100 * eps ^ ((4 : ℝ) / 3)
        + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by positivity
    have hmono : 2 * (100 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ)
        ≤ 12 * (100 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ) := by
      rw [div_le_div_iff₀ hge hge]
      nlinarith [hnum, hge]
    linarith [hBnd, hpos, hmono]
  · set Q : Submodule F2 V := Submodule.span F2 ({x} : Set V) with hQdef
    have hq : Module.finrank F2 Q = 1 := finrank_span_singleton (K := F2) hx
    have hamb : Module.finrank F2 (intervalAmbient Q ⊤) = Module.finrank F2 V - 1 := by
      have h := finrank_intervalAmbient_top (V := V) Q
      omega
    obtain ⟨Fcx, hFcx1, hFcx2⟩ :=
      exists_levelDecomposition (V := intervalAmbient Q ⊤) (ell := t)
        (restrictIn ell F Q hq hellt)
    have hFcx : IsLevelFamily t (restrictIn ell F Q hq hellt) Fcx := ⟨hFcx1, hFcx2⟩
    have hcast : ((Module.finrank F2 V - 1 : ℕ) : ℝ) = (Module.finrank F2 V : ℝ) - 1 := by
      have hk1 : 1 ≤ Module.finrank F2 V := by omega
      rw [Nat.cast_sub hk1]
      norm_num
    have hdimB' : (6 * t : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0
        ≤ (Module.finrank F2 (intervalAmbient Q ⊤) : ℝ) := by
      rw [hamb, hcast]
      linarith
    have hetax := levelWeight_one_restrictIn_le h34 hell hkl hbool hmu heps0 heps1 hde hpr
      hq hellt hdimB' hFcx
    have hmain := avg_sq_fApprox2_le_weights' (by omega) F hx hQdef hq hellt hbool hFc
      (rfl : levelWeight Fc 1 = levelWeight Fc 1) hk (by omega) (by omega) hFcx
      (rfl : levelWeight Fcx 1 = levelWeight Fcx 1)
    rw [hamb] at hmain
    refine le_trans hmain ?_
    have h1 : 6 * (levelWeight Fcx 1 + 3 * (2 : ℝ) ^ (13 * t ^ 4)
          / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) / (gauss2 t 1 : ℝ)
        ≤ 6 * (300 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * t ^ 4)
          / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) / (gauss2 t 1 : ℝ) := by
      rw [div_le_div_iff₀ hgt hgt]
      nlinarith [hetax, hgt]
    have h2 : 12 * (levelWeight Fc 1 + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ)
        ≤ 12 * (100 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ) := by
      rw [div_le_div_iff₀ hge hge]
      nlinarith [heta, hge]
    linarith

open Boolean
open Classical in
/-- **TR17-094 §7.3.4, complete**.  The "reduce to the first level by zooming in"
class:

`2^{3ℓ}·E_x[g(x)²] ≤ 2^{3ℓ}·‖g‖_∞·‖f_{≈2}‖₂²` with `‖g‖_∞ = O(ε^{4/3}/[ℓ 1])`.

The paper's `900(1+o(1))ε^{4/3}η` is this bound with `‖f_{≈2}‖₂² ≤ 10η·2^{-2ℓ}` (Claim 6.2 at
`r = 2`) substituted; the constants here are larger — `6·300 + 12·100` against the paper's
`3·60 + 6·30` — because `avg_sq_pointFun_le_two_normSq`, Claim 6.1 and the passage from
`(1,ε)` to `(1,2ε)` each cost a factor `2`.

**Two corrections to the printed argument**, both because §7.3.4 applies results to the
*zoomed* function `F_x`, whose density it never bounds below (errata E74):

* Corollary 3.4's dimension hypothesis `6ℓ + 3log₂(1/δ) + c₀ ≤ k` is in the density of the
  function it is applied to, and `μ(F_x)` can be as small as `1/[k, ℓ]`.  The fix is the
  case split of `levelWeight_one_le_of_pseudorandom`.
* Claim 6.1 in the form `normSq_FApprox_one_le` needs `3·2^{13ℓ⁴-⌊k/2⌋} ≤ η`, again a lower
  bound on a weight `F_x` need not have.  The fix is to keep the error additive
  (`normSq_FApprox_one_le'`). -/
theorem section734 {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 11 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    {t : ℕ} (hellt : ell = 1 + t)
    (hkt : 27 * t ^ 4 + 1 ≤ Module.finrank F2 V)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * t : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ)) :
    (2 : ℝ) ^ (3 * ell)
        * Probability.avg (fun x : V => Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) ^ 2)
      ≤ (2 : ℝ) ^ (3 * ell)
          * (6 * (300 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * t ^ 4)
                / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) / (gauss2 t 1 : ℝ)
            + 12 * (100 * eps ^ ((4 : ℝ) / 3) + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
                / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ))
          * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) :=
  section734_bound ell F
    (section734_sup h34 hell hk hbool hFc hmu heps0 heps1 hde hpr hellt hkt
      hdimA hdimB)

/-! ### §7.3.7: the zoom-in / zoom-out combination

`2^{4ℓ}E_{x,y,z,w}[f_{≈2}(w,x)f_{≈2}(w,y)f_{≈2}(w,z)f_{≈2}(w,x+y+z)]`.  Fixing `w` and
writing `g_w(x) = f_{≈2}(w,x)`, the inner expectation is `∑_S ĝ_w(S)⁴` — the *single*-variable
fourth-moment convolution, already proved as `fourier_fourth_convolution` — which Parseval
bounds by `‖ĝ_w‖_∞²·‖g_w‖₂²`.  Averaging over `w` turns `E_w[‖g_w‖₂²]` into `‖f_{≈2}‖₂²`. -/

open Boolean
open Classical in
/-- **The analytic core of §7.3.7**.
`E_{w,x,y,z}[g_w(x)g_w(y)g_w(z)g_w(x+y+z)] ≤ ‖ĝ_w‖_∞²·‖f_{≈2}‖₂²`. -/
theorem section737_core (F : GrVertex ell V → ℝ) {B : ℝ}
    (hB : ∀ (w : V) (S : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) S| ≤ B) :
    Probability.avg (fun q : V × (V × V × V) =>
        fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
          * fApprox2 ell F q.1 q.2.2.2
          * fApprox2 ell F q.1 (q.2.1 + q.2.2.1 + q.2.2.2))
      ≤ B ^ 2 * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  have hinner : ∀ w : V,
      Probability.avg (fun p : V × V × V =>
          fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
            * fApprox2 ell F w (p.1 + p.2.1 + p.2.2))
        ≤ B ^ 2 * Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) := by
    intro w
    rw [fourier_fourth_convolution (fun x : V => fApprox2 ell F w x),
      fourier_parseval (fun x : V => fApprox2 ell F w x), Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have h := hB w S
    have hsq : fourierCoeff (fun x : V => fApprox2 ell F w x) S ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (fourierCoeff (fun x : V => fApprox2 ell F w x) S)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (fourierCoeff (fun x : V => fApprox2 ell F w x) S), hsq]
  have hle := avg_le_avg
    (f := fun w : V => Probability.avg (fun p : V × V × V =>
        fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
          * fApprox2 ell F w (p.1 + p.2.1 + p.2.2)))
    (g := fun w : V => B ^ 2 * Probability.avg (fun x : V => fApprox2 ell F w x ^ 2)) hinner
  rw [avg_avg_prod (fun w : V => fun p : V × V × V =>
      fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
        * fApprox2 ell F w (p.1 + p.2.1 + p.2.2)),
    avg_const_mul, avg_avg_prod (fun w x : V => fApprox2 ell F w x ^ 2)] at hle
  exact hle

/-! ### The Fourier coefficients of `g_w(x) = f_{≈2}(w, x)`

By §7.3.4's decomposition, `g_w = r_w - f_{≈1} - f_{≈1}(w + ·)`, and the last two contribute
`(1 + χ_S(w))·f̂_{≈1}(S)`.  The first, `r_w`, factors through `V ⧸ ⟨w⟩`, so its coefficient
vanishes unless `S` does too, and then it is a coefficient of `f_{≈1}(F_w)` downstairs.  Both
are `O(ε·2^{-ℓ})` by Lemma 4.2 — the input §7.3.7 needs. -/

omit [DecidableEq V] [Module F2 V] in
/-- A function anti-invariant under a translation sums to zero. -/
theorem sum_eq_zero_of_antiinvariant (f : V → ℝ) (w : V) (h : ∀ x, f (x + w) = -f x) :
    ∑ x : V, f x = 0 := by
  classical
  have h1 : ∑ x : V, f (x + w) = ∑ x : V, f x := Equiv.sum_comp (Equiv.addRight w) f
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_neg_distrib] at h1
  linarith

/-- The functional induced on `V ⧸ Q` by one that kills `Q`. -/
noncomputable def quotFunctional {Q : Submodule F2 V} {S : V →ₗ[F2] F2}
    (hS : Q ≤ LinearMap.ker S) : (intervalAmbient Q ⊤) →ₗ[F2] F2 :=
  Submodule.liftQ (Q.comap (⊤ : Submodule F2 V).subtype)
    (S ∘ₗ (⊤ : Submodule F2 V).subtype)
    (by
      intro u hu
      rw [Submodule.mem_comap] at hu
      exact hS hu)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem quotFunctional_apply {Q : Submodule F2 V} {S : V →ₗ[F2] F2}
    (hS : Q ≤ LinearMap.ker S) (v : V) : quotFunctional hS (quotMap Q v) = S v := rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `r_w`'s Fourier coefficient vanishes at every `S` that does not kill `w`. -/
theorem fourierCoeff_zoomPair_eq_zero (F : GrVertex ell V → ℝ) {w : V} (hw : w ≠ 0)
    {Q : Submodule F2 V} (hQ : Q = Submodule.span F2 ({w} : Set V))
    {t : ℕ} (hq : Module.finrank F2 Q = 1) (hellt : ell = 1 + t)
    {S : V →ₗ[F2] F2} (hS : S w ≠ 0) :
    fourierCoeff (fun x : V => zoomPair ell F w x) S = 0 := by
  classical
  have hwQ : quotMap Q w = 0 := by
    rw [quotMap_eq_zero_iff, hQ]
    exact Submodule.subset_span (by simp)
  have hanti : ∀ x : V, zoomPair ell F w (x + w) * f2Sign (S (x + w))
      = -(zoomPair ell F w x * f2Sign (S x)) := by
    intro x
    have hz : zoomPair ell F w (x + w) = zoomPair ell F w x := by
      rw [zoomPair_eq_pointFun F hw hQ hq hellt (x + w),
        zoomPair_eq_pointFun F hw hQ hq hellt x, map_add, hwQ, add_zero]
    have hs : f2Sign (S (x + w)) = -f2Sign (S x) := by
      rw [map_add, f2Sign_add, (f2_ne_zero_iff_eq_one _).mp hS, f2Sign_one]
      ring
    rw [hz, hs]
    ring
  unfold fourierCoeff Probability.avg
  rw [sum_eq_zero_of_antiinvariant
    (fun x : V => zoomPair ell F w x * f2Sign (S x)) w hanti, zero_div]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- When `S` kills `w`, `r_w`'s coefficient is a coefficient of `f_{≈1}(F_w)` on `V ⧸ ⟨w⟩`. -/
theorem fourierCoeff_zoomPair_eq (F : GrVertex ell V → ℝ) {w : V} (hw : w ≠ 0)
    {Q : Submodule F2 V} (hQ : Q = Submodule.span F2 ({w} : Set V))
    {t : ℕ} (hq : Module.finrank F2 Q = 1) (hellt : ell = 1 + t)
    {S : V →ₗ[F2] F2} (hS : Q ≤ LinearMap.ker S) :
    fourierCoeff (fun x : V => zoomPair ell F w x) S
      = fourierCoeff (pointFun (fApprox t (restrictIn ell F Q hq hellt) 1))
          (quotFunctional hS) := by
  classical
  set g : GrVertex 1 (intervalAmbient Q ⊤) → ℝ :=
    fApprox t (restrictIn ell F Q hq hellt) 1 with hgdef
  have hval : ∀ x : V, zoomPair ell F w x * f2Sign (S x)
      = pointFun g (quotMap Q x) * f2Sign (quotFunctional hS (quotMap Q x)) := by
    intro x
    rw [hgdef, zoomPair_eq_pointFun F hw hQ hq hellt x, quotFunctional_apply]
  have hsum := sum_comp_surjective (quotMap Q) (quotMap_surjective Q)
    (fun v : intervalAmbient Q ⊤ => pointFun g v * f2Sign (quotFunctional hS v))
  rw [card_ker_quotMap Q, hq] at hsum
  have hcard := card_eq_card_ker_mul_quot (V := V) Q
  rw [hq] at hcard
  unfold fourierCoeff Probability.avg
  rw [Finset.sum_congr rfl (fun x _ => hval x), hsum, hcard]
  rcases Nat.eq_zero_or_pos (Fintype.card (intervalAmbient Q ⊤)) with h0 | hpos
  · rw [h0]
    simp
  · have hne : ((Fintype.card (intervalAmbient Q ⊤) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (Fintype.card (intervalAmbient Q ⊤) : ℝ) := by exact_mod_cast hpos
      exact this.ne'
    field_simp
    push_cast
    ring

omit [DecidableEq V] in
/-- Translating the argument multiplies the Fourier coefficient by a character value. -/
theorem fourierCoeff_translate (f : V → ℝ) (w : V) (S : V →ₗ[F2] F2) :
    fourierCoeff (fun x : V => f (w + x)) S = f2Sign (S w) * fourierCoeff f S := by
  classical
  have hkey : ∑ x : V, f (w + x) * f2Sign (S x)
      = f2Sign (S w) * ∑ u : V, f u * f2Sign (S u) := by
    have h := Equiv.sum_comp (Equiv.addLeft w)
      (fun u : V => f u * f2Sign (S (w + u)))
    simp only [Equiv.coe_addLeft] at h
    have hsimp : ∀ x : V, f (w + x) * f2Sign (S (w + (w + x)))
        = f (w + x) * f2Sign (S x) := by
      intro x
      rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
    rw [Finset.sum_congr rfl (fun x _ => hsimp x)] at h
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_add, f2Sign_add]; ring
  unfold fourierCoeff Probability.avg
  rw [hkey, mul_div_assoc]

/-- `ĝ_w(S) = r̂_w(S) - (1 + χ_S(w))·f̂_{≈1}(S)`. -/
theorem fourierCoeff_gw_eq (F : GrVertex ell V → ℝ) (w : V) (S : V →ₗ[F2] F2) :
    fourierCoeff (fun x : V => fApprox2 ell F w x) S
      = fourierCoeff (fun x : V => zoomPair ell F w x) S
        - fourierCoeff (pointFun (fApprox ell F 1)) S
        - f2Sign (S w) * fourierCoeff (pointFun (fApprox ell F 1)) S := by
  classical
  have hlin : fourierCoeff (fun x : V => fApprox2 ell F w x) S
      = fourierCoeff (fun x : V => zoomPair ell F w x) S
        - fourierCoeff (pointFun (fApprox ell F 1)) S
        - fourierCoeff (fun x : V => pointFun (fApprox ell F 1) (w + x)) S := by
    unfold fourierCoeff Probability.avg
    rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by
      simp only [fApprox2_eq_zoomPair_sub F w x]
      ring
  rw [hlin, fourierCoeff_translate]

open Boolean
open Classical in
/-- **`‖ĝ_w‖_∞ ≤ 2ε/[ℓ-1, 1] + 2ε/[ℓ 1]`** — the input §7.3.7 needs.  Lemma 4.2 bounds
`f̂_{≈1}` for `F` itself, and — through `fourierCoeff_zoomPair_eq` — for the `(1,2ε)`-
pseudorandom zoom-in `F_w`. -/
theorem abs_fourierCoeff_gw_le (hell : 2 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {eps : ℝ} (heps0 : 0 ≤ eps)
    (hpr : PseudorandomFun ell 2 eps F)
    {t : ℕ} (hellt : ell = 1 + t) (ht : 1 ≤ t)
    (hkt : ∀ Q : Submodule F2 V, Module.finrank F2 Q = 1 →
      t < Module.finrank F2 (intervalAmbient Q ⊤))
    (w : V) (S : V →ₗ[F2] F2) :
    |fourierCoeff (fun x : V => fApprox2 ell F w x) S|
      ≤ 2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ) := by
  classical
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 hell F hpr
  have hgt : (0 : ℝ) < (gauss2 t 1 : ℝ) := by exact_mod_cast gauss2_pos ht
  have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by exact_mod_cast gauss2_pos (by omega)
  have hf1 : |fourierCoeff (pointFun (fApprox ell F 1)) S| ≤ eps / (gauss2 ell 1 : ℝ) :=
    abs_fourierCoeff_fApprox_one_le (by omega) hkl heps0 hpr1 S
  have hzt : (0 : ℝ) ≤ 2 * eps / (gauss2 t 1 : ℝ) := by positivity
  by_cases hw : w = 0
  · -- `g_0 = -f_{≈1}`.
    have hpt : ∀ x : V, fApprox2 ell F w x = -pointFun (fApprox ell F 1) x := by
      intro x
      rw [hw]
      exact fApprox2_zero_left F x
    have hneg : fourierCoeff (fun x : V => fApprox2 ell F w x) S
        = -fourierCoeff (pointFun (fApprox ell F 1)) S := by
      unfold fourierCoeff Probability.avg
      rw [← neg_div, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by simp only [hpt x]; ring
    rw [hneg, abs_neg]
    have h2 : eps / (gauss2 ell 1 : ℝ) ≤ 2 * eps / (gauss2 ell 1 : ℝ) := by
      rw [div_le_div_iff₀ hge hge]
      nlinarith [heps0, hge]
    linarith
  · set Q : Submodule F2 V := Submodule.span F2 ({w} : Set V) with hQdef
    have hq : Module.finrank F2 Q = 1 := finrank_span_singleton (K := F2) hw
    -- `|r̂_w(S)| ≤ 2ε/[t 1]`.
    have hz : |fourierCoeff (fun x : V => zoomPair ell F w x) S|
        ≤ 2 * eps / (gauss2 t 1 : ℝ) := by
      by_cases hSw : S w = 0
      · have hSle : Q ≤ LinearMap.ker S := by
          rw [hQdef, Submodule.span_le]
          rintro z rfl
          exact hSw
        rw [fourierCoeff_zoomPair_eq F hw hQdef hq hellt hSle]
        have hzoom : |zoomIn ell Q F - grMu F| ≤ eps := by
          have h := hpr1 Q ⊤ le_top (by omega) (by rw [finrank_top]; omega) (by simp [hq])
          rwa [← zoomIn_def] at h
        have hprx : PseudorandomFun t 1 (eps + eps) (restrictIn ell F Q hq hellt) :=
          pseudorandomFun_restrictIn (m := 1) F Q hq hellt hpr hzoom
        rw [show eps + eps = 2 * eps from by ring] at hprx
        exact abs_fourierCoeff_fApprox_one_le (V := intervalAmbient Q ⊤) (ell := t)
          ht (hkt Q hq) (by linarith) hprx _
      · rw [fourierCoeff_zoomPair_eq_zero F hw hQdef hq hellt hSw, abs_zero]
        exact hzt
    rw [fourierCoeff_gw_eq F w S]
    have hsign : |f2Sign (S w)| = 1 := by
      rcases (by decide : ∀ a : F2, a = 0 ∨ a = 1) (S w) with h | h <;>
        rw [h] <;> simp [f2Sign]
    have habs := abs_add_le (fourierCoeff (fun x : V => zoomPair ell F w x) S
        - fourierCoeff (pointFun (fApprox ell F 1)) S)
      (-(f2Sign (S w) * fourierCoeff (pointFun (fApprox ell F 1)) S))
    have habs2 := abs_sub (fourierCoeff (fun x : V => zoomPair ell F w x) S)
      (fourierCoeff (pointFun (fApprox ell F 1)) S)
    have hmulabs : |f2Sign (S w) * fourierCoeff (pointFun (fApprox ell F 1)) S|
        = |fourierCoeff (pointFun (fApprox ell F 1)) S| := by
      rw [abs_mul, hsign, one_mul]
    have hgoal : |fourierCoeff (fun x : V => zoomPair ell F w x) S
        - fourierCoeff (pointFun (fApprox ell F 1)) S
        - f2Sign (S w) * fourierCoeff (pointFun (fApprox ell F 1)) S|
        ≤ |fourierCoeff (fun x : V => zoomPair ell F w x) S|
          + |fourierCoeff (pointFun (fApprox ell F 1)) S|
          + |fourierCoeff (pointFun (fApprox ell F 1)) S| := by
      rw [show fourierCoeff (fun x : V => zoomPair ell F w x) S
          - fourierCoeff (pointFun (fApprox ell F 1)) S
          - f2Sign (S w) * fourierCoeff (pointFun (fApprox ell F 1)) S
        = (fourierCoeff (fun x : V => zoomPair ell F w x) S
            - fourierCoeff (pointFun (fApprox ell F 1)) S)
          + -(f2Sign (S w) * fourierCoeff (pointFun (fApprox ell F 1)) S) from by ring]
      rw [abs_neg] at habs
      rw [hmulabs] at habs
      linarith [habs, habs2]
    have h2 : 2 * (eps / (gauss2 ell 1 : ℝ)) = 2 * eps / (gauss2 ell 1 : ℝ) := by ring
    linarith [hgoal, hz, hf1, h2]

open Boolean
open Classical in
/-- **TR17-094 §7.3.7, complete**.  The first zoom-in/zoom-out combination:

`2^{4ℓ}E_{x,y,z,w}[f_{≈2}(w,x)f_{≈2}(w,y)f_{≈2}(w,z)f_{≈2}(w,x+y+z)]
   ≤ 2^{4ℓ}·(2ε/[ℓ-1,1] + 2ε/[ℓ 1])²·‖f_{≈2}‖₂²`,

which is the paper's `40(1+o(1))ε²η` once `‖f_{≈2}‖₂² ≤ 10η·2^{-2ℓ}` is substituted (the
constant is larger — `(2+2)²` against the paper's `4` — because our `‖ĝ_w‖_∞` carries the
`(1,2ε)`-pseudorandomness of `F_w` rather than `(1,ε)`). -/
theorem section737 (hell : 2 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {eps : ℝ} (heps0 : 0 ≤ eps)
    (hpr : PseudorandomFun ell 2 eps F)
    {t : ℕ} (hellt : ell = 1 + t) (ht : 1 ≤ t)
    (hkt : ∀ Q : Submodule F2 V, Module.finrank F2 Q = 1 →
      t < Module.finrank F2 (intervalAmbient Q ⊤)) :
    (2 : ℝ) ^ (4 * ell)
        * Probability.avg (fun q : V × (V × V × V) =>
            fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
              * fApprox2 ell F q.1 q.2.2.2
              * fApprox2 ell F q.1 (q.2.1 + q.2.2.1 + q.2.2.2))
      ≤ (2 : ℝ) ^ (4 * ell)
          * (2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2
          * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  have hcore := section737_core (ell := ell) F
    (B := 2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ))
    (fun w S => abs_fourierCoeff_gw_le hell hkl heps0 hpr hellt ht hkt w S)
  calc (2 : ℝ) ^ (4 * ell)
        * Probability.avg (fun q : V × (V × V × V) =>
            fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
              * fApprox2 ell F q.1 q.2.2.2
              * fApprox2 ell F q.1 (q.2.1 + q.2.2.1 + q.2.2.2))
      ≤ (2 : ℝ) ^ (4 * ell)
          * ((2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2
            * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = _ := by ring

/-! ### §7.3.8: the second zoom-in / zoom-out combination

`2^{4ℓ}E_{x,y,z,w}[f_{≈2}(w,x)f_{≈2}(w,y)f_{≈2}(w,z)f_{≈2}(x,y+z)]`.  Substituting `u = y+z`
turns the inner `y, z` average into the autocorrelation `A_w(u) = E_y[g_w(y)g_w(y+u)]`, so the
whole thing is `E_{w,x,u}[g_w(x)A_w(u)f_{≈2}(x,u)]`, and Cauchy–Schwarz over `(w,x,u)`
separates `f_{≈2}` from the rest.  What is left, `E_w[‖g_w‖₂⁴]`, is §7.3.4's `E_x[g(x)²]`. -/

/-- Fubini for a double average, outer variable second. -/
theorem avg_avg_prod' {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (h : alpha → beta → ℝ) :
    Probability.avg (fun b : beta => Probability.avg (fun a : alpha => h a b))
      = Probability.avg (fun p : alpha × beta => h p.1 p.2) := by
  classical
  rw [avg_avg_prod (fun b : beta => fun a : alpha => h a b)]
  unfold Probability.avg
  rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  congr 1
  have h1 := Equiv.sum_comp (Equiv.prodComm alpha beta) (fun p : beta × alpha => h p.2 p.1)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h1
  exact h1.symm

/-- A constant factor pulls out of an average. -/
theorem avg_mul_const {alpha : Type*} [Fintype alpha] (f : alpha → ℝ) (c : ℝ) :
    Probability.avg (fun a : alpha => f a * c) = Probability.avg f * c := by
  classical
  unfold Probability.avg
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

/-- The average of a constant is that constant, over a nonempty index type. -/
theorem avg_const {alpha : Type*} [Fintype alpha] [Nonempty alpha] (c : ℝ) :
    Probability.avg (fun _ : alpha => c) = c := by
  classical
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : ((Fintype.card alpha : ℝ)) ≠ 0 := by
    have : 0 < Fintype.card alpha := Fintype.card_pos
    exact_mod_cast this.ne'
  field_simp

/-- The average of a separable function on a product is the product of the averages. -/
theorem avg_prod_sep {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (f : alpha → ℝ) (g : beta → ℝ) :
    Probability.avg (fun p : alpha × beta => f p.1 * g p.2) = Probability.avg f * Probability.avg g := by
  classical
  rw [← avg_avg_prod (fun (a : alpha) (b : beta) => f a * g b)]
  rw [congrArg Probability.avg (funext fun a : alpha => avg_const_mul (f a) g), avg_mul_const]

/-- Cauchy–Schwarz for the finite average. -/
theorem avg_mul_sq_le {alpha : Type*} [Fintype alpha] (f g : alpha → ℝ) :
    Probability.avg (fun a : alpha => f a * g a) ^ 2
      ≤ Probability.avg (fun a : alpha => f a ^ 2) * Probability.avg (fun a : alpha => g a ^ 2) := by
  classical
  unfold Probability.avg
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (by positivity)

/-- The autocorrelation `A(u) = E_y[g(y)g(y+u)]`. -/
noncomputable def autocorr (g : V → ℝ) (u : V) : ℝ :=
  Probability.avg (fun y : V => g y * g (y + u))

omit [DecidableEq V] in
/-- Substituting `u = y + z` turns a symmetric pair average into an autocorrelation. -/
theorem avg_pair_shift (g h : V → ℝ) :
    Probability.avg (fun p : V × V => g p.1 * g p.2 * h (p.1 + p.2))
      = Probability.avg (fun u : V => autocorr g u * h u) := by
  classical
  have hinv : Function.Involutive (fun p : V × V => (p.1, p.1 + p.2)) := by
    intro p
    refine Prod.ext rfl ?_
    show p.1 + (p.1 + p.2) = p.2
    rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
  set e : Equiv.Perm (V × V) := Function.Involutive.toPerm _ hinv with hedef
  have hsum := Equiv.sum_comp e (fun p : V × V => g p.1 * g p.2 * h (p.1 + p.2))
  have hstep : ∀ p : V × V,
      (fun p : V × V => g p.1 * g p.2 * h (p.1 + p.2)) (e p)
        = g p.1 * g (p.1 + p.2) * h p.2 := by
    intro p
    show g p.1 * g (p.1 + p.2) * h (p.1 + (p.1 + p.2)) = g p.1 * g (p.1 + p.2) * h p.2
    rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
  rw [Finset.sum_congr rfl (fun p _ => hstep p)] at hsum
  have hfub : Probability.avg (fun p : V × V => g p.1 * g (p.1 + p.2) * h p.2)
      = Probability.avg (fun u : V => autocorr g u * h u) := by
    rw [← avg_avg_prod' (fun y u : V => g y * g (y + u) * h u)]
    refine congrArg _ (funext fun u => ?_)
    rw [autocorr]
    unfold Probability.avg
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← hfub]
  unfold Probability.avg
  rw [hsum]

omit [DecidableEq V] in
/-- `E_u[A(u)²] = ∑_S ĝ(S)⁴`: the autocorrelation's second moment is the fourth moment of the
Fourier coefficients. -/
theorem avg_sq_autocorr (g : V → ℝ) :
    Probability.avg (fun u : V => autocorr g u ^ 2)
      = ∑ S : V →ₗ[F2] F2, fourierCoeff g S ^ 4 := by
  classical
  rw [← fourier_fourth_convolution g,
    ← avg_avg_prod' (fun (x : V) (p : V × V) =>
      g x * g p.1 * g p.2 * g (x + p.1 + p.2))]
  have hinner : ∀ p : V × V,
      Probability.avg (fun x : V => g x * g p.1 * g p.2 * g (x + p.1 + p.2))
        = g p.1 * g p.2 * autocorr g (p.1 + p.2) := by
    intro p
    rw [autocorr, ← avg_const_mul (g p.1 * g p.2)
      (fun y : V => g y * g (y + (p.1 + p.2)))]
    refine congrArg _ (funext fun x => ?_)
    rw [← add_assoc]
    ring
  have hrw : Probability.avg (fun p : V × V =>
        Probability.avg (fun x : V => g x * g p.1 * g p.2 * g (x + p.1 + p.2)))
      = Probability.avg (fun p : V × V => g p.1 * g p.2 * autocorr g (p.1 + p.2)) :=
    congrArg _ (funext hinner)
  rw [hrw, avg_pair_shift g (autocorr g)]
  refine congrArg _ (funext fun u => ?_)
  ring

omit [DecidableEq V] in
/-- `E_u[A_g(u)²] ≤ ‖ĝ‖_∞²·‖g‖₂²`, from `avg_sq_autocorr` and Parseval. -/
theorem avg_sq_autocorr_le (g : V → ℝ) {B : ℝ}
    (hB : ∀ S : V →ₗ[F2] F2, |fourierCoeff g S| ≤ B) :
    Probability.avg (fun u : V => autocorr g u ^ 2)
      ≤ B ^ 2 * Probability.avg (fun x : V => g x ^ 2) := by
  classical
  rw [avg_sq_autocorr g, fourier_parseval g, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  have hsq : fourierCoeff g S ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (fourierCoeff g S)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB S) 2
  nlinarith [sq_nonneg (fourierCoeff g S), hsq]

open Boolean
open Classical in
/-- **The analytic core of §7.3.8**, in squared form.  Substituting `u = y+z` and
applying Cauchy–Schwarz over `(w, x, u)`:

`(E_{w,x,y,z}[g_w(x)g_w(y)g_w(z)f_{≈2}(x,y+z)])²
   ≤ ‖ĝ_w‖_∞²·E_w[‖g_w‖₂⁴]·‖f_{≈2}‖₂²`,

and `E_w[‖g_w‖₂⁴]` is §7.3.4's `E_x[g(x)²]`, which `section734_bound` bounds. -/
theorem section738_core (F : GrVertex ell V → ℝ) {B : ℝ}
    (hB : ∀ (w : V) (S : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) S| ≤ B) :
    (Probability.avg (fun q : V × (V × V × V) =>
        fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
          * fApprox2 ell F q.1 q.2.2.2
          * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))) ^ 2
      ≤ B ^ 2
          * Probability.avg (fun w : V => Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) ^ 2)
          * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  -- Substitute `u = y + z` inside the `(y, z)` average.
  have hsub : ∀ (w x : V),
      Probability.avg (fun p : V × V => fApprox2 ell F w p.1 * fApprox2 ell F w p.2
          * fApprox2 ell F x (p.1 + p.2))
        = Probability.avg (fun u : V => autocorr (fun y : V => fApprox2 ell F w y) u
            * fApprox2 ell F x u) :=
    fun w x => avg_pair_shift (fun y : V => fApprox2 ell F w y)
      (fun u : V => fApprox2 ell F x u)
  -- Rewrite the whole average over `V × (V × V)`.
  have hrw : Probability.avg (fun q : V × (V × V × V) =>
        fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
          * fApprox2 ell F q.1 q.2.2.2
          * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))
      = Probability.avg (fun q : V × (V × V) =>
          (fApprox2 ell F q.1 q.2.1
            * autocorr (fun y : V => fApprox2 ell F q.1 y) q.2.2)
            * fApprox2 ell F q.2.1 q.2.2) := by
    rw [← avg_avg_prod (fun (w : V) (p : V × V × V) =>
        fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
          * fApprox2 ell F p.1 (p.2.1 + p.2.2)),
      ← avg_avg_prod (fun (w : V) (p : V × V) =>
        (fApprox2 ell F w p.1 * autocorr (fun y : V => fApprox2 ell F w y) p.2)
          * fApprox2 ell F p.1 p.2)]
    refine congrArg _ (funext fun w => ?_)
    rw [← avg_avg_prod (fun (x : V) (p : V × V) =>
        fApprox2 ell F w x * fApprox2 ell F w p.1 * fApprox2 ell F w p.2
          * fApprox2 ell F x (p.1 + p.2)),
      ← avg_avg_prod (fun (x u : V) =>
        (fApprox2 ell F w x * autocorr (fun y : V => fApprox2 ell F w y) u)
          * fApprox2 ell F x u)]
    refine congrArg _ (funext fun x => ?_)
    have hL : Probability.avg (fun b : V × V => fApprox2 ell F w x * fApprox2 ell F w b.1
          * fApprox2 ell F w b.2 * fApprox2 ell F x (b.1 + b.2))
        = fApprox2 ell F w x * Probability.avg (fun b : V × V => fApprox2 ell F w b.1
            * fApprox2 ell F w b.2 * fApprox2 ell F x (b.1 + b.2)) := by
      rw [← avg_const_mul (fApprox2 ell F w x) (fun b : V × V => fApprox2 ell F w b.1
        * fApprox2 ell F w b.2 * fApprox2 ell F x (b.1 + b.2))]
      exact congrArg _ (funext fun b => by ring)
    have hR : Probability.avg (fun b : V => fApprox2 ell F w x
          * autocorr (fun y : V => fApprox2 ell F w y) b * fApprox2 ell F x b)
        = fApprox2 ell F w x * Probability.avg (fun b : V =>
            autocorr (fun y : V => fApprox2 ell F w y) b * fApprox2 ell F x b) := by
      rw [← avg_const_mul (fApprox2 ell F w x) (fun b : V =>
        autocorr (fun y : V => fApprox2 ell F w y) b * fApprox2 ell F x b)]
      exact congrArg _ (funext fun b => by ring)
    rw [hL, hR, hsub w x]
  rw [hrw]
  -- Cauchy–Schwarz over `(w, x, u)`.
  refine le_trans (avg_mul_sq_le
    (fun q : V × (V × V) => fApprox2 ell F q.1 q.2.1
      * autocorr (fun y : V => fApprox2 ell F q.1 y) q.2.2)
    (fun q : V × (V × V) => fApprox2 ell F q.2.1 q.2.2)) ?_
  have hG : Probability.avg (fun q : V × (V × V) => fApprox2 ell F q.2.1 q.2.2 ^ 2)
      = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
    rw [← avg_avg_prod (fun (w : V) (p : V × V) => fApprox2 ell F p.1 p.2 ^ 2)]
    exact avg_const _
  have hG0 : (0 : ℝ) ≤ Probability.avg (fun q : V × (V × V) => fApprox2 ell F q.2.1 q.2.2 ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hF : Probability.avg (fun q : V × (V × V) =>
        (fApprox2 ell F q.1 q.2.1
          * autocorr (fun y : V => fApprox2 ell F q.1 y) q.2.2) ^ 2)
      ≤ B ^ 2 * Probability.avg (fun w : V =>
          Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) ^ 2) := by
    rw [← avg_avg_prod (fun (w : V) (p : V × V) =>
      (fApprox2 ell F w p.1 * autocorr (fun y : V => fApprox2 ell F w y) p.2) ^ 2),
      ← avg_const_mul (B ^ 2)
        (fun w : V => Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) ^ 2)]
    refine avg_le_avg fun w => ?_
    have hpt : ∀ p : V × V,
        (fApprox2 ell F w p.1 * autocorr (fun y : V => fApprox2 ell F w y) p.2) ^ 2
          = fApprox2 ell F w p.1 ^ 2
            * autocorr (fun y : V => fApprox2 ell F w y) p.2 ^ 2 := by
      intro p
      ring
    have hsplit : Probability.avg (fun p : V × V =>
          (fApprox2 ell F w p.1 * autocorr (fun y : V => fApprox2 ell F w y) p.2) ^ 2)
        = Probability.avg (fun x : V => fApprox2 ell F w x ^ 2)
          * Probability.avg (fun u : V =>
              autocorr (fun y : V => fApprox2 ell F w y) u ^ 2) := by
      rw [congrArg Probability.avg (funext hpt)]
      exact avg_prod_sep (fun x : V => fApprox2 ell F w x ^ 2)
        (fun u : V => autocorr (fun y : V => fApprox2 ell F w y) u ^ 2)
    rw [hsplit]
    have hA := avg_sq_autocorr_le (fun y : V => fApprox2 ell F w y) (fun S => hB w S)
    have hx0 : (0 : ℝ) ≤ Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) := by
      unfold Probability.avg
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    nlinarith [hA, hx0]
  rw [hG] at hG0 ⊢
  nlinarith [hF, hG0]

open Boolean
open Classical in
/-- **TR17-094 §7.3.8, complete**.  The second zoom-in / zoom-out combination:

`(2^{4ℓ}E_{w,x,y,z}[f_{≈2}(w,x)f_{≈2}(w,y)f_{≈2}(w,z)f_{≈2}(x,y+z)])²
   ≤ (2^{4ℓ})²·‖ĝ_w‖_∞²·‖g‖_∞·‖f_{≈2}‖₂⁴`.

It is stated squared because the Cauchy–Schwarz of `section738_core` leaves a square root;
with `‖ĝ_w‖_∞ = O(ε/[ℓ 1])` (`abs_fourierCoeff_gw_le`), `‖g‖_∞ = O(ε^{4/3}/[ℓ 1])`
(`section734_sup`) and `‖f_{≈2}‖₂² ≤ 10η·2^{-2ℓ}` this is the paper's `O(ηε^{5/3})` bound —
comfortably inside the `1200ηε^{1.5}` printed in §7.3.8. -/
theorem section738 (F : GrVertex ell V → ℝ) {B Bg : ℝ}
    (hB : ∀ (w : V) (S : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) S| ≤ B)
    (hBg : ∀ x : V, Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) ≤ Bg) :
    ((2 : ℝ) ^ (4 * ell)
        * Probability.avg (fun q : V × (V × V × V) =>
            fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
              * fApprox2 ell F q.1 q.2.2.2
              * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))) ^ 2
      ≤ ((2 : ℝ) ^ (4 * ell)) ^ 2 * B ^ 2 * Bg
          * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by
  classical
  have hcore := section738_core (ell := ell) F hB
  -- `E_w[‖g_w‖₂⁴] ≤ ‖g‖_∞ · ‖f_{≈2}‖₂²`.
  have hg0 : ∀ x : V, 0 ≤ Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) := by
    intro x
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hA := avg_sq_le_sup_mul_avg
    (fun x : V => Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)) hg0 hBg
  rw [avg_avg_prod (fun x y : V => fApprox2 ell F x y ^ 2)] at hA
  have hN0 : (0 : ℝ) ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hstep : (Probability.avg (fun q : V × (V × V × V) =>
        fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
          * fApprox2 ell F q.1 q.2.2.2
          * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))) ^ 2
      ≤ B ^ 2 * Bg * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by
    refine le_trans hcore ?_
    have h1 := mul_le_mul_of_nonneg_right hA hN0
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
    calc B ^ 2 * Probability.avg (fun w : V =>
            Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) ^ 2)
          * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)
        = B ^ 2 * (Probability.avg (fun w : V =>
              Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) ^ 2)
            * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) := by ring
      _ ≤ B ^ 2 * (Bg * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)
            * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) := h2
      _ = _ := by ring
  have hpow : (0 : ℝ) < ((2 : ℝ) ^ (4 * ell)) ^ 2 := by positivity
  calc ((2 : ℝ) ^ (4 * ell)
        * Probability.avg (fun q : V × (V × V × V) =>
            fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
              * fApprox2 ell F q.1 q.2.2.2
              * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))) ^ 2
      = ((2 : ℝ) ^ (4 * ell)) ^ 2
          * (Probability.avg (fun q : V × (V × V × V) =>
              fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
                * fApprox2 ell F q.1 q.2.2.2
                * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))) ^ 2 := by ring
    _ ≤ ((2 : ℝ) ^ (4 * ell)) ^ 2
          * (B ^ 2 * Bg * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep hpow.le
    _ = _ := by ring

/-! ### §7.4: the classification of the shapes

The four planes `K, M, P, Q` of a class are read off the shape `M : Fin 8 → Fin d → F₂`
(Definition 7.12).  §7.4's enumeration rests on two lemmas that apply to *whole families* of
shapes rather than to individual ones:

* **Lemma 7.14**: if one of the four planes carries a direction that the other
  three do not span, the class sum is exactly `0`.  Over `V^d` — before the independence
  correction of `abs_octoShapeSum_sub_le` — this is an equality, not an estimate: the free
  direction can be shifted by every `v ∈ V`, and `E_y[f_{≈2}(x, y)] = 0`.
* **Lemma 7.15**: otherwise, Cauchy–Schwarz plus `section732_norm_bound`.

`fApprox2_eq_fApprox` and `fApprox2_span_eq` are what let the argument replace a pair by any
other ordered basis of the same plane, which is how the free direction is put in position. -/

/-- On a genuine plane, `f_{≈2}` is `f_{≈2}` of that plane. -/
theorem fApprox2_eq_fApprox (F : GrVertex ell V → ℝ) {x y : V}
    (h2 : Module.finrank F2 (Submodule.span F2 ({x, y} : Set V)) = 2) :
    fApprox2 ell F x y = fApprox ell F 2 ⟨Submodule.span F2 ({x, y} : Set V), h2⟩ := by
  classical
  obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp h2
  unfold fApprox2
  rw [dite_eq_right hx0, dite_eq_right (by rintro (h | h); exacts [hy0 h, hxy h.symm]), dite_eq_left h2]

/-- **`f_{≈2}` depends only on the plane spanned.**  This is what makes an ordered basis of
a plane replaceable by any other — the move §7.4 uses to isolate a free direction. -/
theorem fApprox2_span_eq (F : GrVertex ell V → ℝ) {a b c d : V}
    (hab : Module.finrank F2 (Submodule.span F2 ({a, b} : Set V)) = 2)
    (heq : Submodule.span F2 ({c, d} : Set V) = Submodule.span F2 ({a, b} : Set V)) :
    fApprox2 ell F c d = fApprox2 ell F a b := by
  classical
  have hcd : Module.finrank F2 (Submodule.span F2 ({c, d} : Set V)) = 2 := by
    rw [heq]; exact hab
  rw [fApprox2_eq_fApprox F hcd, fApprox2_eq_fApprox F hab]
  exact congrArg _ (Subtype.ext heq)

/-- The `x`-sum of `f_{≈2}(·, w)` vanishes: Claim 7.2's first item, desymmetrized. -/
theorem sum_fApprox2_eq_zero (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (w : V) :
    ∑ z : V, fApprox2 ell F z w = 0 := by
  classical
  have h := fApprox2_avg_eq_zero hell hk F w
  unfold Probability.avg at h
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ z : V, fApprox2 ell F w z = 0 := by
    field_simp at h
    simpa using h
  rw [← hsum]
  exact Finset.sum_congr rfl fun z _ => fApprox2_comm F z w

/-- The same sum along a shifted variable. -/
theorem sum_fApprox2_shift_eq_zero (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (u w : V) :
    ∑ v : V, fApprox2 ell F (u + v) w = 0 := by
  classical
  have h := Equiv.sum_comp (Equiv.addLeft u) (fun z : V => fApprox2 ell F z w)
  simp only [Equiv.coe_addLeft] at h
  rw [h]
  exact sum_fApprox2_eq_zero hell hk F w

/-- The shape of every case of Lemma 7.14: a `v`-family that is a constant times
`f_{≈2}(u + v, w)` sums to zero. -/
theorem sum_eq_zero_of_eq_const_mul_shift (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) {A : V → ℝ} {K : ℝ} {u w : V}
    (h : ∀ v : V, A v = K * fApprox2 ell F (u + v) w) :
    ∑ v : V, A v = 0 := by
  classical
  rw [Finset.sum_congr rfl (fun v _ => h v), ← Finset.mul_sum,
    sum_fApprox2_shift_eq_zero hell hk F u w, mul_zero]

/-- Shifting a `d`-tuple so that `coordMap` picks up `φ(·) • v`. -/
noncomputable def shiftTuple {s : ℕ} (φ : (Fin s → F2) →ₗ[F2] F2) (v : V)
    (x : Fin s → V) : Fin s → V :=
  fun a => x a + φ (Pi.single a 1) • v

omit [Fintype V] [DecidableEq V] in
/-- **Shifting a tuple by `φ`-weighted copies of `v`** shifts every linear combination by
`φ(c)·v`.  The `∑_φ` Fourier arguments of §7.3 average over exactly this action. -/
theorem coordMap_shiftTuple {s : ℕ} (φ : (Fin s → F2) →ₗ[F2] F2) (v : V) (x : Fin s → V)
    (c : Fin s → F2) :
    coordMap (shiftTuple φ v x) c = coordMap x c + φ c • v := by
  classical
  rw [coordMap_apply, coordMap_apply]
  simp only [shiftTuple]
  have hsingle : ∀ a : Fin s,
      (Pi.single a (1 : F2)) = (fun j => if a = j then (1 : F2) else 0) := by
    intro a
    funext j
    by_cases hj : a = j
    · subst hj; simp
    · rw [ite_eq_right hj, Pi.single_eq_of_ne (Ne.symm hj)]
  have hφ : φ c = ∑ a : Fin s, c a • φ (Pi.single a 1) := by
    simp only [hsingle]
    exact LinearMap.pi_apply_eq_sum_univ φ c
  rw [hφ, Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_add, smul_smul, smul_eq_mul]

omit [Fintype V] [DecidableEq V] in
/-- Over `F₂` the shift is an involution, so it is a bijection of tuples and the average is
unchanged by it. -/
theorem shiftTuple_involutive {s : ℕ} (φ : (Fin s → F2) →ₗ[F2] F2) (v : V) :
    Function.Involutive (shiftTuple (V := V) φ v) := by
  intro x
  funext a
  show x a + φ (Pi.single a 1) • v + φ (Pi.single a 1) • v = x a
  rw [add_assoc, add_self_eq_zero_mod2, add_zero]

open Boolean
open Classical in
/-- **TR17-094 Lemma 7.14**, in Definition 7.12's shape language and *before* the
independence correction of `abs_octoShapeSum_sub_le`.

If a functional `φ` on the shape space kills seven of the eight rows but not the eighth, the
class sum is **exactly** zero: shifting the free direction by every `v ∈ V` leaves the sum
invariant while turning the factor that carries it into `∑_z f_{≈2}(z, ·) = 0`.  This is the
paper's "one of the four spaces contains a point the other three do not span" — the `φ` is
the linear form cutting that point out. -/
theorem sum_octoWeight_eq_zero {s : ℕ} (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : Fin 8 → Fin s → F2)
    (φ : (Fin s → F2) →ₗ[F2] F2) (b : Fin 8) (hb : φ (M b) = 1)
    (hother : ∀ b' : Fin 8, b' ≠ b → φ (M b') = 0) :
    ∑ x : Fin s → V, octoWeight ell F (fun a => coordMap x (M a)) = 0 := by
  classical
  have hne : ∀ (v : V) (x : Fin s → V) (a : Fin 8), a ≠ b →
      coordMap (shiftTuple φ v x) (M a) = coordMap x (M a) := by
    intro v x a ha
    rw [coordMap_shiftTuple, hother a ha, zero_smul, add_zero]
  have heq : ∀ (v : V) (x : Fin s → V),
      coordMap (shiftTuple φ v x) (M b) = coordMap x (M b) + v := by
    intro v x
    rw [coordMap_shiftTuple, hb, one_smul]
  have hinner : ∀ x : Fin s → V,
      ∑ v : V, octoWeight ell F (fun a => coordMap (shiftTuple φ v x) (M a)) = 0 := by
    intro x
    have hb8 : ∀ c : Fin 8,
        c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by decide
    rcases hb8 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 2)) (coordMap x (M 3)) * fApprox2 ell F (coordMap x (M 4)) (coordMap x (M 5)) * fApprox2 ell F (coordMap x (M 6)) (coordMap x (M 7)))
      (u := coordMap x (M 0)) (w := coordMap x (M 1)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 1 (by decide), hne v x 2 (by decide), hne v x 3 (by decide), hne v x 4 (by decide), hne v x 5 (by decide), hne v x 6 (by decide), hne v x 7 (by decide)]
    try ring
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 2)) (coordMap x (M 3)) * fApprox2 ell F (coordMap x (M 4)) (coordMap x (M 5)) * fApprox2 ell F (coordMap x (M 6)) (coordMap x (M 7)))
      (u := coordMap x (M 1)) (w := coordMap x (M 0)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 0 (by decide), hne v x 2 (by decide), hne v x 3 (by decide), hne v x 4 (by decide), hne v x 5 (by decide), hne v x 6 (by decide), hne v x 7 (by decide)]
    rw [fApprox2_comm F (coordMap x (M 0)) (coordMap x (M 1) + v)]
    try ring
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 0)) (coordMap x (M 1)) * fApprox2 ell F (coordMap x (M 4)) (coordMap x (M 5)) * fApprox2 ell F (coordMap x (M 6)) (coordMap x (M 7)))
      (u := coordMap x (M 2)) (w := coordMap x (M 3)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 0 (by decide), hne v x 1 (by decide), hne v x 3 (by decide), hne v x 4 (by decide), hne v x 5 (by decide), hne v x 6 (by decide), hne v x 7 (by decide)]
    try ring
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 0)) (coordMap x (M 1)) * fApprox2 ell F (coordMap x (M 4)) (coordMap x (M 5)) * fApprox2 ell F (coordMap x (M 6)) (coordMap x (M 7)))
      (u := coordMap x (M 3)) (w := coordMap x (M 2)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 0 (by decide), hne v x 1 (by decide), hne v x 2 (by decide), hne v x 4 (by decide), hne v x 5 (by decide), hne v x 6 (by decide), hne v x 7 (by decide)]
    rw [fApprox2_comm F (coordMap x (M 2)) (coordMap x (M 3) + v)]
    try ring
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 0)) (coordMap x (M 1)) * fApprox2 ell F (coordMap x (M 2)) (coordMap x (M 3)) * fApprox2 ell F (coordMap x (M 6)) (coordMap x (M 7)))
      (u := coordMap x (M 4)) (w := coordMap x (M 5)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 0 (by decide), hne v x 1 (by decide), hne v x 2 (by decide), hne v x 3 (by decide), hne v x 5 (by decide), hne v x 6 (by decide), hne v x 7 (by decide)]
    try ring
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 0)) (coordMap x (M 1)) * fApprox2 ell F (coordMap x (M 2)) (coordMap x (M 3)) * fApprox2 ell F (coordMap x (M 6)) (coordMap x (M 7)))
      (u := coordMap x (M 5)) (w := coordMap x (M 4)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 0 (by decide), hne v x 1 (by decide), hne v x 2 (by decide), hne v x 3 (by decide), hne v x 4 (by decide), hne v x 6 (by decide), hne v x 7 (by decide)]
    rw [fApprox2_comm F (coordMap x (M 4)) (coordMap x (M 5) + v)]
    try ring
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 0)) (coordMap x (M 1)) * fApprox2 ell F (coordMap x (M 2)) (coordMap x (M 3)) * fApprox2 ell F (coordMap x (M 4)) (coordMap x (M 5)))
      (u := coordMap x (M 6)) (w := coordMap x (M 7)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 0 (by decide), hne v x 1 (by decide), hne v x 2 (by decide), hne v x 3 (by decide), hne v x 4 (by decide), hne v x 5 (by decide), hne v x 7 (by decide)]
    refine sum_eq_zero_of_eq_const_mul_shift hell hk F
      (K := fApprox2 ell F (coordMap x (M 0)) (coordMap x (M 1)) * fApprox2 ell F (coordMap x (M 2)) (coordMap x (M 3)) * fApprox2 ell F (coordMap x (M 4)) (coordMap x (M 5)))
      (u := coordMap x (M 7)) (w := coordMap x (M 6)) (fun v => ?_)
    simp only [octoWeight]
    rw [heq v x, hne v x 0 (by decide), hne v x 1 (by decide), hne v x 2 (by decide), hne v x 3 (by decide), hne v x 4 (by decide), hne v x 5 (by decide), hne v x 6 (by decide)]
    rw [fApprox2_comm F (coordMap x (M 6)) (coordMap x (M 7) + v)]
  have hperm : ∀ v : V,
      ∑ x : Fin s → V, octoWeight ell F (fun a => coordMap (shiftTuple φ v x) (M a))
        = ∑ x : Fin s → V, octoWeight ell F (fun a => coordMap x (M a)) := by
    intro v
    have h := Equiv.sum_comp
      (Function.Involutive.toPerm _ (shiftTuple_involutive (V := V) φ v))
      (fun x : Fin s → V => octoWeight ell F (fun a => coordMap x (M a)))
    simpa using h
  have hcard : (Fintype.card V : ℝ)
      * ∑ x : Fin s → V, octoWeight ell F (fun a => coordMap x (M a)) = 0 := by
    have h1 : ∑ v : V,
          ∑ x : Fin s → V, octoWeight ell F (fun a => coordMap (shiftTuple φ v x) (M a))
        = (Fintype.card V : ℝ)
          * ∑ x : Fin s → V, octoWeight ell F (fun a => coordMap x (M a)) := by
      rw [Finset.sum_congr rfl (fun v _ => hperm v), Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [← h1, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), Finset.sum_const_zero]
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have := mul_eq_zero.mp hcard
  rcases this with h | h
  · exact absurd h (ne_of_gt hVpos)
  · exact h

omit [Fintype V] [DecidableEq V] in
/-- An injective linear map preserves the dimension of the span of a pair. -/
theorem finrank_span_pair_map {W W' : Type*} [AddCommGroup W] [Module F2 W]
    [AddCommGroup W'] [Module F2 W'] (f : W →ₗ[F2] W') (hf : Function.Injective f) (c d : W) :
    Module.finrank F2 (Submodule.span F2 ({f c, f d} : Set W'))
      = Module.finrank F2 (Submodule.span F2 ({c, d} : Set W)) := by
  have himg : ({f c, f d} : Set W') = f '' {c, d} := (Set.image_pair f c d).symm
  rw [himg, Submodule.span_image]
  exact ((Submodule.equivMapOfInjective f hf
    (Submodule.span F2 ({c, d} : Set W))).finrank_eq).symm

omit [Fintype V] [DecidableEq V] in
/-- **The plane condition is a condition on the shape.**  For an independent `x`, the four
consecutive pairs of `(coordMap x ∘ M)` span planes exactly when the four consecutive pairs
of `M` do. -/
theorem octoGood_coordMap {s : ℕ} {x : Fin s → V} (hx : LinearIndependent F2 x)
    (M : Fin 8 → Fin s → F2) :
    OctoGood (fun b => coordMap x (M b)) ↔ OctoGood M := by
  have hinj := injective_coordMap hx
  simp only [OctoGood, finrank_span_pair_map (coordMap x) hinj]

open Boolean
open Classical in
/-- Definition 7.12's weight on an independent tuple: the plane condition factors out. -/
theorem octoWeightGood_coordMap {s : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    {x : Fin s → V} (hx : LinearIndependent F2 x) (M : Fin 8 → Fin s → F2) :
    octoWeightGood ell F (fun b => coordMap x (M b))
      = if OctoGood M then octoWeight ell F (fun b => coordMap x (M b)) else 0 := by
  classical
  rw [octoWeightGood]
  by_cases h : OctoGood M
  · rw [ite_eq_left ((octoGood_coordMap hx M).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h ((octoGood_coordMap hx M).mp hc)), ite_eq_right h]

open Boolean
open Classical in
/-- **The shape's class sum**, with the plane condition pulled out of the `x`-sum. -/
theorem octoShapeSum_eq {s : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (M : Fin 8 → Fin s → F2) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
        octoWeightGood ell F (fun b => coordMap x (M b))
      = if OctoGood M then
          ∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
            octoWeight ell F (fun b => coordMap x (M b))
        else 0 := by
  classical
  by_cases h : OctoGood M
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [octoWeightGood_coordMap ell F (Finset.mem_filter.mp hx).2 M, ite_eq_left h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [octoWeightGood_coordMap ell F (Finset.mem_filter.mp hx).2 M, ite_eq_right h]

/-- Replacing the second row of a pair by the sum of the two leaves `octoWeight` unchanged:
`f_{≈2}(a, b) = f_{≈2}(a, a+b)` (Claim 7.2, item 2). -/
theorem octoWeight_replace_row {s : ℕ} (F : GrVertex ell V → ℝ) (M : Fin 8 → Fin s → F2)
    (b0 b1 : Fin 8)
    (hb : (b0 = 0 ∧ b1 = 1) ∨ (b0 = 2 ∧ b1 = 3) ∨ (b0 = 4 ∧ b1 = 5) ∨ (b0 = 6 ∧ b1 = 7))
    (x : Fin s → V) :
    octoWeight ell F (fun a => coordMap x (if a = b1 then M b0 + M b1 else M a))
      = octoWeight ell F (fun a => coordMap x (M a)) := by
  classical
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [octoWeight, Fin.reduceEq, reduceIte, map_add]
    rw [← fApprox2_add]

open Boolean
set_option maxRecDepth 4000 in
open Classical in
/-- **TR17-094 Lemma 7.14**, in the paper's geometric form: if one of the four
planes carries a direction that the other three do not span, the class sum is exactly zero.

The linear form `φ` cutting that direction out exists because the shape space is a vector
space over `F₂`; which of the pair's two rows it survives on is arranged by replacing the
second row by the sum of the two, which `octoWeight_replace_row` shows is free. -/
theorem sum_octoWeight_eq_zero_of_notLe {s : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (M : Fin 8 → Fin s → F2)
    (b0 b1 : Fin 8)
    (hb : (b0 = 0 ∧ b1 = 1) ∨ (b0 = 2 ∧ b1 = 3) ∨ (b0 = 4 ∧ b1 = 5) ∨ (b0 = 6 ∧ b1 = 7))
    (hnot : ¬ Submodule.span F2 ({M b0, M b1} : Set (Fin s → F2))
        ≤ Submodule.span F2 (M '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1})) :
    ∑ x : Fin s → V, octoWeight ell F (fun a => coordMap x (M a)) = 0 := by
  classical
  have hb01 : b0 ≠ b1 := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨p, hp, hpN⟩ := Set.not_subset.mp (fun hsub => hnot hsub)
  obtain ⟨φ, hφp, hφN⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := Submodule.span F2
      (M '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1})) hpN inferInstance
  -- `φ` kills the other six rows.
  have hother : ∀ b' : Fin 8, b' ≠ b0 → b' ≠ b1 → φ (M b') = 0 := by
    intro b' h0 h1
    have hmem : M b' ∈ Submodule.span F2 (M '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1}) :=
      Submodule.subset_span ⟨b', ⟨h0, h1⟩, rfl⟩
    have : φ (M b') ∈ Submodule.map φ
        (Submodule.span F2 (M '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1})) :=
      Submodule.mem_map_of_mem hmem
    rw [hφN] at this
    exact (Submodule.mem_bot F2).mp this
  -- `φ` does not kill both rows of the pair.
  have hnotboth : φ (M b0) ≠ 0 ∨ φ (M b1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h1⟩ := hcon
    refine hφp ?_
    have hle : Submodule.span F2 ({M b0, M b1} : Set (Fin s → F2)) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro y (rfl | rfl)
      · exact h0
      · exact h1
    exact hle hp
  have hone : ∀ c : F2, c ≠ 0 → c = 1 := by decide
  rcases hnotboth with h0 | h1
  · -- `φ (M b0) = 1`: replace the second row if necessary.
    by_cases h1 : φ (M b1) = 0
    · exact sum_octoWeight_eq_zero hell hk F M φ b0 (hone _ h0)
        (fun b' hb' => by
          by_cases hbb : b' = b1
          · rw [hbb]; exact h1
          · exact hother b' hb' hbb)
    · set M' : Fin 8 → Fin s → F2 := fun a => if a = b1 then M b0 + M b1 else M a with hM'
      have hM'b0 : M' b0 = M b0 := by rw [hM']; simp [hb01]
      have hM'b1 : M' b1 = M b0 + M b1 := by rw [hM']; simp
      have hzero : φ (M' b1) = 0 := by
        rw [hM'b1, map_add, hone _ h0, hone _ h1]
        decide
      have hmain := sum_octoWeight_eq_zero hell hk F M' φ b0
        (by rw [hM'b0]; exact hone _ h0)
        (fun b' hb' => by
          by_cases hbb : b' = b1
          · rw [hbb]; exact hzero
          · rw [hM']; simp only [ite_eq_right hbb]; exact hother b' hb' hbb)
      rw [← hmain]
      exact Finset.sum_congr rfl fun x _ =>
        (octoWeight_replace_row F M b0 b1 hb x).symm
  · -- `φ (M b1) = 1`: symmetric, with `b1` in the role of the free row.
    by_cases h0 : φ (M b0) = 0
    · exact sum_octoWeight_eq_zero hell hk F M φ b1 (hone _ h1)
        (fun b' hb' => by
          by_cases hbb : b' = b0
          · rw [hbb]; exact h0
          · exact hother b' hbb hb')
    · set M' : Fin 8 → Fin s → F2 := fun a => if a = b1 then M b0 + M b1 else M a with hM'
      have hM'b0 : M' b0 = M b0 := by rw [hM']; simp [hb01]
      have hM'b1 : M' b1 = M b0 + M b1 := by rw [hM']; simp
      have hzero : φ (M' b1) = 0 := by
        rw [hM'b1, map_add, hone _ h0, hone _ h1]
        decide
      have hmain := sum_octoWeight_eq_zero hell hk F M' φ b0
        (by rw [hM'b0]; exact hone _ h0)
        (fun b' hb' => by
          by_cases hbb : b' = b1
          · rw [hbb]; exact hzero
          · rw [hM']; simp only [ite_eq_right hbb]; exact hother b' hb' hbb)
      rw [← hmain]
      exact Finset.sum_congr rfl fun x _ =>
        (octoWeight_replace_row F M b0 b1 hb x).symm

/-- The sup norm of Definition 7.12's weight, before the plane condition is folded in. -/
theorem abs_octoWeight_le (ell : ℕ) (F : GrVertex ell V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B) (y : Fin 8 → V) :
    |octoWeight ell F y| ≤ B ^ 4 := by
  classical
  rw [octoWeight, abs_mul, abs_mul, abs_mul]
  have h1 := hB (y 0) (y 1)
  have h2 := hB (y 2) (y 3)
  have h3 := hB (y 4) (y 5)
  have h4 := hB (y 6) (y 7)
  calc |fApprox2 ell F (y 0) (y 1)| * |fApprox2 ell F (y 2) (y 3)|
          * |fApprox2 ell F (y 4) (y 5)| * |fApprox2 ell F (y 6) (y 7)|
      ≤ B * B * B * B := by
        refine mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hB0) h3
          (abs_nonneg _) (by positivity)) h4 (abs_nonneg _) (by positivity)
    _ = B ^ 4 := by ring

open Boolean
open Classical in
/-- **§7.4's vanishing classes, quantified.**  If one of the shape's four planes carries a
direction the other three do not span, then the whole class contributes only the
independence correction: `O(2^d|V|^{d-1})` times the sup norm, which is the paper's
"essentially `0`" in §7.4. -/
theorem abs_octoShapeSum_le_of_notLe {s : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin s → F2)
    (b0 b1 : Fin 8)
    (hb : (b0 = 0 ∧ b1 = 1) ∨ (b0 = 2 ∧ b1 = 3) ∨ (b0 = 4 ∧ b1 = 5) ∨ (b0 = 6 ∧ b1 = 7))
    (hnot : ¬ Submodule.span F2 ({Mx b0, Mx b1} : Set (Fin s → F2))
        ≤ Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1}))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B) :
    |∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
        octoWeightGood ell F (fun b => coordMap x (Mx b))|
      ≤ (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * B ^ 4 := by
  classical
  have hnn : (0 : ℝ) ≤ (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * B ^ 4 := by positivity
  rw [octoShapeSum_eq ell F Mx]
  by_cases hgood : OctoGood Mx
  · rw [ite_eq_left hgood]
    have hzero := sum_octoWeight_eq_zero_of_notLe hell hk F Mx b0 b1 hb hnot
    have hcorr := abs_sum_indep_sub_sum_all
      (fun x : Fin s → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      (fun x => abs_octoWeight_le ell F hB0 hB _)
    rw [hzero, sub_zero] at hcorr
    exact hcorr
  · rw [ite_eq_right hgood, abs_zero]
    exact hnn

omit [Fintype V] [DecidableEq V] in
/-- The six rows outside the first pair, as a `Fin 6`-family. -/
theorem image_ne_zero_one {s : ℕ} (Mx : Fin 8 → Fin s → F2) :
    Mx '' {b : Fin 8 | b ≠ 0 ∧ b ≠ 1}
      = Set.range ![Mx 2, Mx 3, Mx 4, Mx 5, Mx 6, Mx 7] := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨b, ⟨h0, h1⟩, rfl⟩
    have hb : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by
      revert h0 h1
      revert b
      decide
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨2, ⟨by decide, by decide⟩, rfl⟩, ⟨3, ⟨by decide, by decide⟩, rfl⟩,
      ⟨4, ⟨by decide, by decide⟩, rfl⟩, ⟨5, ⟨by decide, by decide⟩, rfl⟩,
      ⟨6, ⟨by decide, by decide⟩, rfl⟩, ⟨7, ⟨by decide, by decide⟩, rfl⟩]

omit [Fintype V] [DecidableEq V] in
/-- A shape of `s` columns spans all of `F₂^s`. -/
theorem finrank_span_range_of_isShape {n s : ℕ} {Mx : Fin n → Fin s → F2}
    (h : IsShape Mx) :
    Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = s := by
  classical
  obtain ⟨hcard, _⟩ := h
  rw [← card_pivotSet, hcard]

omit [Fintype V] [DecidableEq V] in
/-- **TR17-094 §7.4.5**: total dimension `7` and `8`.  Six vectors cannot span a
space of dimension seven, so the first pair always carries a direction the other three
planes do not span, and Lemma 7.14 applies. -/
theorem notLe_of_seven_le {s : ℕ} (Mx : Fin 8 → Fin s → F2) (hs : 7 ≤ s)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = s) :
    ¬ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin s → F2))
      ≤ Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ 0 ∧ b ≠ 1}) := by
  classical
  intro hle
  have hrange : Set.range Mx
      ⊆ (Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ 0 ∧ b ≠ 1}) : Set (Fin s → F2)) := by
    rintro z ⟨b, rfl⟩
    by_cases h0 : b = 0
    · subst h0
      exact hle (Submodule.subset_span (by simp))
    by_cases h1 : b = 1
    · subst h1
      exact hle (Submodule.subset_span (by simp))
    · exact Submodule.subset_span ⟨b, ⟨h0, h1⟩, rfl⟩
  have hspan : Submodule.span F2 (Set.range Mx)
      ≤ Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ 0 ∧ b ≠ 1}) :=
    Submodule.span_le.mpr hrange
  have h6 : Module.finrank F2
      (Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ 0 ∧ b ≠ 1})) ≤ 6 := by
    rw [image_ne_zero_one]
    exact finrank_span_range_le _
  have hmono := Submodule.finrank_mono hspan
  omega

open Boolean
open Classical in
/-- **TR17-094 §7.4.5, complete**.  Every class of total dimension `7` or `8`
contributes only the independence correction. -/
theorem abs_octoShapeSum_le_of_seven_le {s : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin s → F2)
    (hs : 7 ≤ s) (hshape : IsShape Mx)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B) :
    |∑ x ∈ Finset.univ.filter (fun x : Fin s → V => LinearIndependent F2 x),
        octoWeightGood ell F (fun b => coordMap x (Mx b))|
      ≤ (2 ^ s * Fintype.card V ^ (s - 1) : ℕ) * B ^ 4 :=
  abs_octoShapeSum_le_of_notLe hell hk F Mx 0 1 (Or.inl ⟨rfl, rfl⟩)
    (notLe_of_seven_le Mx hs (finrank_span_range_of_isShape hshape)) hB0 hB

omit [Fintype V] [DecidableEq V] in
/-- A linear map carries equal pair-spans to equal pair-spans. -/
theorem span_pair_map_eq {W W' : Type*} [AddCommGroup W] [Module F2 W]
    [AddCommGroup W'] [Module F2 W'] (f : W →ₗ[F2] W') {a b c d : W}
    (h : Submodule.span F2 ({a, b} : Set W) = Submodule.span F2 ({c, d} : Set W)) :
    Submodule.span F2 ({f a, f b} : Set W') = Submodule.span F2 ({f c, f d} : Set W') := by
  rw [show ({f a, f b} : Set W') = f '' {a, b} from (Set.image_pair f a b).symm,
    show ({f c, f d} : Set W') = f '' {c, d} from (Set.image_pair f c d).symm,
    Submodule.span_image, Submodule.span_image, h]

/-- **The one shape of total dimension 2**.  When all four pairs span the *same*
plane, Definition 7.12's weight is a fourth power — which is what `section733_bound`
bounds. -/
theorem octoWeight_eq_pow_four {s : ℕ} (F : GrVertex ell V → ℝ)
    {x : Fin s → V} (hx : LinearIndependent F2 x) (Mx : Fin 8 → Fin s → F2)
    (hgood : OctoGood Mx)
    (h2 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin s → F2))
      = Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin s → F2)))
    (h4 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin s → F2))
      = Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin s → F2)))
    (h6 : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin s → F2))
      = Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin s → F2))) :
    octoWeight ell F (fun b => coordMap x (Mx b))
      = fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1)) ^ 4 := by
  classical
  have hplane := ((octoGood_coordMap hx Mx).mpr hgood).1
  have e2 := fApprox2_span_eq F hplane (span_pair_map_eq (coordMap x) h2)
  have e4 := fApprox2_span_eq F hplane (span_pair_map_eq (coordMap x) h4)
  have e6 := fApprox2_span_eq F hplane (span_pair_map_eq (coordMap x) h6)
  simp only [octoWeight]
  rw [e2, e4, e6]
  ring

omit [Fintype V] [DecidableEq V] in
/-- In a two-dimensional shape space every plane is everything. -/
theorem span_pair_eq_top_of_dim_two {Mx : Fin 8 → Fin 2 → F2} (b0 b1 : Fin 8)
    (hb : Module.finrank F2 (Submodule.span F2 ({Mx b0, Mx b1} : Set (Fin 2 → F2))) = 2) :
    Submodule.span F2 ({Mx b0, Mx b1} : Set (Fin 2 → F2)) = ⊤ := by
  classical
  have hdim : Module.finrank F2 (Fin 2 → F2) = 2 := by
    simp
  exact Submodule.eq_top_of_finrank_eq (by rw [hb, hdim])

omit [Fintype V] [DecidableEq V] in
/-- `coordMap` reads off a coordinate at the standard basis vector. -/
theorem coordMap_single {s : ℕ} (x : Fin s → V) (i : Fin s) :
    coordMap x (Pi.single i 1) = x i := by
  classical
  rw [coordMap_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [Fintype V] [DecidableEq V] in
/-- The span of a tuple is the range of its coordinate map. -/
theorem span_range_eq_range_coordMap {s : ℕ} (x : Fin s → V) :
    Submodule.span F2 (Set.range x) = LinearMap.range (coordMap x) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro z ⟨i, rfl⟩
    exact ⟨Pi.single i 1, coordMap_single x i⟩
  · rintro z ⟨c, rfl⟩
    rw [coordMap_apply]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The range of a `Fin 2`-tuple is the corresponding pair. -/
theorem range_fin_two {W : Type*} (y : Fin 2 → W) : Set.range y = {y 0, y 1} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The change of variables a rank-two shape induces on pairs of vectors. -/
noncomputable def pairReindex (Mx : Fin 8 → Fin 2 → F2) (x : Fin 2 → V) : Fin 2 → V :=
  ![coordMap x (Mx 0), coordMap x (Mx 1)]

omit [Fintype V] [DecidableEq V] in
/-- The two components of `pairReindex`, by definition. -/
theorem pairReindex_apply (Mx : Fin 8 → Fin 2 → F2) (x : Fin 2 → V) :
    pairReindex Mx x 0 = coordMap x (Mx 0) ∧ pairReindex Mx x 1 = coordMap x (Mx 1) :=
  ⟨rfl, rfl⟩

omit [DecidableEq V] [Fintype V] in
/-- A rank-two shape's first pair is a basis, so the change of variables is injective. -/
theorem pairReindex_injective (Mx : Fin 8 → Fin 2 → F2)
    (htop : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin 2 → F2)) = ⊤) :
    Function.Injective (pairReindex (V := V) Mx) := by
  classical
  intro x y hxy
  have h0 : coordMap x (Mx 0) = coordMap y (Mx 0) := congrFun hxy 0
  have h1 : coordMap x (Mx 1) = coordMap y (Mx 1) := congrFun hxy 1
  set g : (Fin 2 → F2) →ₗ[F2] V := coordMap x - coordMap y with hg
  have hker : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin 2 → F2)) ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro c (rfl | rfl)
    · show g (Mx 0) = 0
      rw [hg]
      simp [h0]
    · show g (Mx 1) = 0
      rw [hg]
      simp [h1]
  rw [htop, top_le_iff] at hker
  funext i
  have hi : g (Pi.single i 1) = 0 := by
    have hmem : (Pi.single i 1 : Fin 2 → F2) ∈ LinearMap.ker g := by
      rw [hker]; trivial
    exact hmem
  rw [hg] at hi
  have := sub_eq_zero.mp hi
  rwa [coordMap_single, coordMap_single] at this

omit [DecidableEq V] [Fintype V] in
/-- The change of variables preserves spans, hence independence. -/
theorem span_range_pairReindex (Mx : Fin 8 → Fin 2 → F2)
    (htop : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin 2 → F2)) = ⊤) (x : Fin 2 → V) :
    Submodule.span F2 (Set.range (pairReindex Mx x))
      = Submodule.span F2 (Set.range x) := by
  classical
  rw [range_fin_two (pairReindex Mx x)]
  show Submodule.span F2 ({coordMap x (Mx 0), coordMap x (Mx 1)} : Set V)
    = Submodule.span F2 (Set.range x)
  rw [show ({coordMap x (Mx 0), coordMap x (Mx 1)} : Set V)
      = coordMap x '' {Mx 0, Mx 1} from (Set.image_pair _ _ _).symm,
    Submodule.span_image, htop, Submodule.map_top, ← span_range_eq_range_coordMap]

omit [DecidableEq V] [Fintype V] in
/-- Reindexing a pair by an invertible shape preserves independence, so the count of
independent tuples is the same on both sides. -/
theorem linearIndependent_pairReindex_iff (Mx : Fin 8 → Fin 2 → F2)
    (htop : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin 2 → F2)) = ⊤) (x : Fin 2 → V) :
    LinearIndependent F2 (pairReindex Mx x) ↔ LinearIndependent F2 x := by
  classical
  rw [linearIndependent_iff_card_eq_finrank_span,
    linearIndependent_iff_card_eq_finrank_span]
  unfold Set.finrank
  rw [span_range_pairReindex Mx htop x]

open Boolean
open Classical in
/-- **TR17-094 §7.4.1**.  Total dimension `2`: the four planes coincide, so every
good shape contributes the same sum, `∑_{independent (y₀,y₁)} f_{≈2}(y₀,y₁)⁴` — which is what
`section733_bound` bounds. -/
theorem octoShapeSum_dim_two (ell : ℕ) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin 2 → F2) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → V => LinearIndependent F2 x),
        octoWeightGood ell F (fun b => coordMap x (Mx b))
      = if OctoGood Mx then
          ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → V => LinearIndependent F2 y),
            fApprox2 ell F (y 0) (y 1) ^ 4
        else 0 := by
  classical
  rw [octoShapeSum_eq ell F Mx]
  by_cases hgood : OctoGood Mx
  · rw [ite_eq_left hgood, ite_eq_left hgood]
    have t0 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin 2 → F2)) = ⊤ :=
      span_pair_eq_top_of_dim_two 0 1 hgood.1
    have t1 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin 2 → F2)) = ⊤ :=
      span_pair_eq_top_of_dim_two 2 3 hgood.2.1
    have t2 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin 2 → F2)) = ⊤ :=
      span_pair_eq_top_of_dim_two 4 5 hgood.2.2.1
    have t3 : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin 2 → F2)) = ⊤ :=
      span_pair_eq_top_of_dim_two 6 7 hgood.2.2.2
    have hstep : ∀ x ∈ Finset.univ.filter (fun x : Fin 2 → V => LinearIndependent F2 x),
        octoWeight ell F (fun b => coordMap x (Mx b))
          = fApprox2 ell F (pairReindex Mx x 0) (pairReindex Mx x 1) ^ 4 := by
      intro x hx
      exact octoWeight_eq_pow_four F (Finset.mem_filter.mp hx).2 Mx hgood
        (by rw [t1, t0]) (by rw [t2, t0]) (by rw [t3, t0])
    rw [Finset.sum_congr rfl hstep]
    -- Reindex along the change of variables.
    have hbij : Function.Bijective (pairReindex (V := V) Mx) :=
      Finite.injective_iff_bijective.mp (pairReindex_injective Mx t0)
    set e : (Fin 2 → V) ≃ (Fin 2 → V) := Equiv.ofBijective _ hbij with he
    have hcomp := Equiv.sum_comp e (fun y : Fin 2 → V =>
      if LinearIndependent F2 y then fApprox2 ell F (y 0) (y 1) ^ 4 else 0)
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← hcomp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hex : e x = pairReindex Mx x := rfl
    rw [hex]
    by_cases hx : LinearIndependent F2 x
    · rw [ite_eq_left hx, ite_eq_left ((linearIndependent_pairReindex_iff Mx t0 x).mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun hc => hx ((linearIndependent_pairReindex_iff Mx t0 x).mp hc))]
  · rw [ite_eq_right hgood, ite_eq_right hgood]

omit [DecidableEq V] [Fintype V] in
/-- A pair of vectors is independent exactly when it spans a plane. -/
theorem linearIndependent_fin_two_iff (y : Fin 2 → V) :
    LinearIndependent F2 y
      ↔ Module.finrank F2 (Submodule.span F2 ({y 0, y 1} : Set V)) = 2 := by
  classical
  rw [linearIndependent_iff_card_eq_finrank_span]
  unfold Set.finrank
  rw [range_fin_two]
  simp [eq_comm]

open Boolean
open Classical in
/-- Independent `Fin 2`-tuples are the plane-spanning pairs. -/
theorem sum_indep_fin_two_eq (g : V → V → ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → V => LinearIndependent F2 y), g (y 0) (y 1)
      = ∑ p ∈ goodPairs V, g p.1 p.2 := by
  classical
  refine Finset.sum_nbij' (fun y => (y 0, y 1)) (fun p => ![p.1, p.2])
    (fun y hy => ?_) (fun p hp => ?_) (fun y _ => ?_) (fun p _ => ?_) (fun y _ => rfl)
  · rw [goodPairs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (linearIndependent_fin_two_iff y).mp
      (Finset.mem_filter.mp hy).2⟩
  · rw [Finset.mem_filter]
    simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨Finset.mem_univ _, (linearIndependent_fin_two_iff _).mpr hp⟩
  · funext i
    fin_cases i <;> rfl
  · rfl

open Boolean
open Classical in
/-- **TR17-094 §7.4.1, complete**.  The total-dimension-`2` class of a good shape
is `6·∑_P f_{≈2}(P)⁴`, the quantity `section733_bound` bounds. -/
theorem octoShapeSum_dim_two_eq (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin 2 → F2) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → V => LinearIndependent F2 x),
        octoWeightGood ell F (fun b => coordMap x (Mx b))
      = if OctoGood Mx then 6 * ∑ P : GrVertex 2 V, fApprox ell F 2 P ^ 4 else 0 := by
  classical
  rw [octoShapeSum_dim_two ell F Mx]
  by_cases hgood : OctoGood Mx
  · rw [ite_eq_left hgood, ite_eq_left hgood,
      sum_indep_fin_two_eq (fun a b => fApprox2 ell F a b ^ 4)]
    refine sum_over_goodPairs _ _ fun p P hspan => ?_
    have h2 : Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 := by
      rw [hspan]
      exact P.2
    rw [fApprox2_eq_fApprox F h2]
    exact congrArg (fun Q => fApprox ell F 2 Q ^ 4) (Subtype.ext hspan)
  · rw [ite_eq_right hgood, ite_eq_right hgood]

/-! ### Marginalizing a class average

Every one of §7.4's cases ends by recognizing a class average as one of §7.3's canonical
quantities.  The move that makes that recognition possible is always the same: a class
average is taken over `V^d`, but its integrand depends on only `j` of the shape's rows, and
when those rows are linearly independent the average collapses to one over `V^j`.  That is
`avg_comp_coordMap`: the row map `V^d → V^j` is a *surjective* linear map, so it pushes the
uniform measure forward to the uniform measure.

Together with `fApprox2_span_eq` — which lets a pair be replaced by any other ordered basis
of the same plane — this is what turns, say, a rank-three configuration `K ∩ M` a line into
the literal `E_x[(E_y[f_{≈2}(x,y)²])²]` of §7.3.4.

*A caution recorded here because it is an easy mistake.*  One might hope to bypass §7.4 by
Cauchy–Schwarz alone: split every class into two halves `E[f_{≈2}(K)²f_{≈2}(M)²]` and bound
each by whichever of §7.3.2/§7.3.3/§7.3.4 matches `r = dim(K ⊕ M)`.  That fails on the
weights.  A half of rank `r` is of size `B/2^{rℓ}`, so Cauchy–Schwarz gives
`2^{dℓ}·√(B₁B₂/2^{(r₁+r₂)ℓ})`, which is only bounded when `d ≤ (r₁+r₂)/2` — in particular it
does *not* cover the total-dimension-four classes in which a single point lies on three or
four of the planes, where every pairing has `r₁ = r₂ = 3 < d = 4`.  Those are precisely the
classes §7.3.7 and §7.3.8 exist for. -/

omit [Fintype V] [DecidableEq V] in
theorem coordMap_add_left {s : ℕ} (x y : Fin s → V) (c : Fin s → F2) :
    coordMap (x + y) c = coordMap x c + coordMap y c := by
  simp only [coordMap_apply, Pi.add_apply, smul_add]
  rw [Finset.sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
/-- Scaling the tuple scales every linear combination. -/
theorem coordMap_smul_left {s : ℕ} (r : F2) (x : Fin s → V) (c : Fin s → F2) :
    coordMap (r • x) c = r • coordMap x c := by
  simp only [coordMap_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [smul_comm]

/-- The `j` rows of a shape, as a linear map of the free tuple. -/
noncomputable def rowMap {d j : ℕ} (m : Fin j → (Fin d → F2)) :
    (Fin d → V) →ₗ[F2] (Fin j → V) where
  toFun x := fun i => coordMap x (m i)
  map_add' x y := by
    funext i
    exact coordMap_add_left x y (m i)
  map_smul' r x := by
    funext i
    exact coordMap_smul_left r x (m i)

omit [Fintype V] [DecidableEq V] in
/-- Row `i` of `rowMap m x` is the combination of `x` with coefficient row `m i`. -/
theorem rowMap_apply {d j : ℕ} (m : Fin j → (Fin d → F2)) (x : Fin d → V) (i : Fin j) :
    rowMap m x i = coordMap x (m i) := rfl

omit [Fintype V] [DecidableEq V] in
/-- A tuple is the sum of its coordinate singletons. -/
theorem eq_sum_single {s : ℕ} (c : Fin s → F2) :
    ∑ a : Fin s, c a • (Pi.single a 1 : Fin s → F2) = c := by
  classical
  have h : ∀ a : Fin s, c a • (Pi.single a 1 : Fin s → F2) = Pi.single a (c a) := by
    intro a
    funext b
    by_cases hb : a = b
    · subst hb; simp
    · rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb),
        Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
  rw [Finset.sum_congr rfl (fun a _ => h a)]
  exact Finset.univ_sum_single c

omit [Fintype V] [DecidableEq V] in
/-- **Independent rows give a surjective row map.**  A left inverse of the injection
`F₂^j → F₂^d` transports any prescribed tuple of values back. -/
theorem rowMap_surjective {d j : ℕ} (m : Fin j → (Fin d → F2))
    (hm : LinearIndependent F2 m) :
    Function.Surjective (rowMap (V := V) m) := by
  classical
  obtain ⟨ν, hν⟩ := (coordMap m).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_coordMap hm))
  intro w
  refine ⟨fun a => coordMap w (ν (Pi.single a 1)), ?_⟩
  funext i
  have hkey : ∀ c : Fin d → F2,
      coordMap (fun a => coordMap w (ν (Pi.single a 1))) c = coordMap w (ν c) := by
    intro c
    rw [coordMap_apply]
    have : ∀ a : Fin d, c a • coordMap w (ν (Pi.single a 1))
        = coordMap w (ν (c a • Pi.single a 1)) := by
      intro a
      rw [map_smul, map_smul]
    rw [Finset.sum_congr rfl (fun a _ => this a), ← map_sum, ← map_sum, eq_sum_single]
  rw [rowMap_apply, hkey (m i)]
  have hmi : m i = coordMap m (Pi.single i 1) := (coordMap_single m i).symm
  have hnu : ν (coordMap m (Pi.single i 1)) = Pi.single i 1 := by
    have h := congrArg (fun f : (Fin j → F2) →ₗ[F2] (Fin j → F2) => f (Pi.single i 1)) hν
    simpa using h
  rw [hmi, hnu, coordMap_single]

open Boolean
open Classical in
/-- **A surjective linear map pushes the uniform average forward.**  All fibres are cosets
of the kernel, hence equinumerous. -/
theorem avg_comp_surjective {A B : Type*} [AddCommGroup A] [Module F2 A] [Fintype A]
    [AddCommGroup B] [Module F2 B] [Fintype B]
    (π : A →ₗ[F2] B) (hsurj : Function.Surjective π) (h : B → ℝ) :
    Probability.avg (fun a : A => h (π a)) = Probability.avg h := by
  classical
  set c : ℕ := (Finset.univ.filter (fun a : A => π a = 0)).card with hc
  have hfiber : ∀ b : B, (Finset.univ.filter (fun a : A => π a = b)).card = c := by
    intro b
    obtain ⟨a₀, ha₀⟩ := hsurj b
    rw [hc]
    refine Finset.card_bij' (fun a _ => a + a₀) (fun a _ => a + a₀)
      (fun a ha => ?_) (fun a ha => ?_) (fun a _ => ?_) (fun a _ => ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, (Finset.mem_filter.mp ha).2, ha₀, add_self_eq_zero_mod2]
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, (Finset.mem_filter.mp ha).2, ha₀, zero_add]
    · rw [add_assoc, add_self_eq_zero_mod2, add_zero]
    · rw [add_assoc, add_self_eq_zero_mod2, add_zero]
  have hcpos : 0 < c := by
    rw [hc]
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, map_zero π⟩
  have hsum : ∑ a : A, h (π a) = (c : ℝ) * ∑ b : B, h b := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun a : A => π a) (s := (Finset.univ : Finset A))
      (t := (Finset.univ : Finset B)) (fun a _ => Finset.mem_univ _) (fun a => h (π a))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hval : ∀ a ∈ Finset.univ.filter (fun a : A => π a = b), h (π a) = h b :=
      fun a ha => by rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hfiber b]
  have hcard : Fintype.card A = c * Fintype.card B := by
    have hcnt := Finset.card_eq_sum_card_fiberwise
      (f := fun a : A => π a) (s := (Finset.univ : Finset A))
      (t := (Finset.univ : Finset B)) (fun a _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hcnt
    rw [hcnt, Finset.sum_congr rfl (fun b _ => hfiber b), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, mul_comm]
  unfold Probability.avg
  rw [hsum, hcard]
  push_cast
  have hcne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcpos)
  field_simp

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Marginalizing a class average.**  An average over `V^d` of a function of `j`
independent rows is the average over `V^j`. -/
theorem avg_comp_coordMap {d j : ℕ} (m : Fin j → (Fin d → F2))
    (hm : LinearIndependent F2 m) (h : (Fin j → V) → ℝ) :
    Probability.avg (fun x : Fin d → V => h (fun i => coordMap x (m i))) = Probability.avg h :=
  avg_comp_surjective (rowMap m) (rowMap_surjective m hm) h

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Averages transport along an equivalence. -/
theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (h : B → ℝ) :
    Probability.avg (fun a : A => h (e a)) = Probability.avg h := by
  unfold Probability.avg
  rw [Equiv.sum_comp e h, Fintype.card_congr e]

/-- `Fin 2`-tuples as pairs. -/
def fin2Equiv {W : Type*} : (W × W) ≃ (Fin 2 → W) where
  toFun p := ![p.1, p.2]
  invFun w := (w 0, w 1)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

/-- `Fin 3`-tuples as triples. -/
def fin3Equiv {W : Type*} : (W × W × W) ≃ (Fin 3 → W) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun w := (w 0, w 1, w 2)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

/-- `Fin 4`-tuples as pairs of pairs. -/
def fin4Equiv {W : Type*} : ((W × W) × (W × W)) ≃ (Fin 4 → W) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun w := ((w 0, w 1), (w 2, w 3))
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

/-- **The rank-two half**: both planes coincide, and the half is `E[f_{≈2}⁴]`. -/
theorem avg_pow_four_rank_two {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (u a : Fin d → F2) (hind : LinearIndependent F2 ![u, a]) :
    Probability.avg (fun x : Fin d → V => fApprox2 ell F (coordMap x u) (coordMap x a) ^ 4)
      = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4) := by
  classical
  have h := avg_comp_coordMap (V := V) ![u, a] hind
    (fun w : Fin 2 → V => fApprox2 ell F (w 0) (w 1) ^ 4)
  rw [show (fun x : Fin d → V => fApprox2 ell F (coordMap x u) (coordMap x a) ^ 4)
      = (fun x : Fin d → V =>
          (fun w : Fin 2 → V => fApprox2 ell F (w 0) (w 1) ^ 4)
            (fun i => coordMap x (![u, a] i))) from rfl, h]
  exact (avg_equiv (fin2Equiv (W := V))
    (fun w : Fin 2 → V => fApprox2 ell F (w 0) (w 1) ^ 4)).symm

/-- **The rank-three half**: the two planes meet in a line, and the half is
§7.3.4's `E_x[(E_y[f_{≈2}(x,y)²])²]`. -/
theorem avg_sq_pair_rank_three {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (u a b : Fin d → F2) (hind : LinearIndependent F2 ![u, a, b]) :
    Probability.avg (fun x : Fin d → V =>
        (fApprox2 ell F (coordMap x u) (coordMap x a)
          * fApprox2 ell F (coordMap x u) (coordMap x b)) ^ 2)
      = Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
  classical
  set h3 : (Fin 3 → V) → ℝ := fun w =>
    (fApprox2 ell F (w 0) (w 1) * fApprox2 ell F (w 0) (w 2)) ^ 2 with hh3
  have h := avg_comp_coordMap (V := V) ![u, a, b] hind h3
  rw [show (fun x : Fin d → V =>
        (fApprox2 ell F (coordMap x u) (coordMap x a)
          * fApprox2 ell F (coordMap x u) (coordMap x b)) ^ 2)
      = (fun x : Fin d → V => h3 (fun i => coordMap x (![u, a, b] i))) from rfl, h,
    ← avg_equiv (fin3Equiv (W := V)) h3]
  have hprod : Probability.avg (fun p : V × V × V => h3 (fin3Equiv p))
      = Probability.avg (fun t : V => Probability.avg (fun q : V × V =>
          fApprox2 ell F t q.1 ^ 2 * fApprox2 ell F t q.2 ^ 2)) := by
    rw [avg_avg_prod (fun (t : V) (q : V × V) =>
      fApprox2 ell F t q.1 ^ 2 * fApprox2 ell F t q.2 ^ 2)]
    refine congrArg _ (funext fun p => ?_)
    show (fApprox2 ell F p.1 p.2.1 * fApprox2 ell F p.1 p.2.2) ^ 2
      = fApprox2 ell F p.1 p.2.1 ^ 2 * fApprox2 ell F p.1 p.2.2 ^ 2
    ring
  rw [hprod]
  refine congrArg _ (funext fun t => ?_)
  rw [avg_prod_sep (fun y : V => fApprox2 ell F t y ^ 2)
    (fun z : V => fApprox2 ell F t z ^ 2)]
  ring

/-- **The rank-four half**: the two planes are independent, and the half is
`‖f_{≈2}‖₂⁴`. -/
theorem avg_sq_pair_rank_four {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (c : Fin 4 → (Fin d → F2)) (hind : LinearIndependent F2 c) :
    Probability.avg (fun x : Fin d → V =>
        (fApprox2 ell F (coordMap x (c 0)) (coordMap x (c 1))
          * fApprox2 ell F (coordMap x (c 2)) (coordMap x (c 3))) ^ 2)
      = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by
  classical
  set h4 : (Fin 4 → V) → ℝ := fun w =>
    (fApprox2 ell F (w 0) (w 1) * fApprox2 ell F (w 2) (w 3)) ^ 2 with hh4
  have h := avg_comp_coordMap (V := V) c hind h4
  rw [show (fun x : Fin d → V =>
        (fApprox2 ell F (coordMap x (c 0)) (coordMap x (c 1))
          * fApprox2 ell F (coordMap x (c 2)) (coordMap x (c 3))) ^ 2)
      = (fun x : Fin d → V => h4 (fun i => coordMap x (c i))) from rfl, h,
    ← avg_equiv (fin4Equiv (W := V)) h4]
  have hstep : Probability.avg (fun p : (V × V) × (V × V) => h4 (fin4Equiv p))
      = Probability.avg (fun p : (V × V) × (V × V) =>
          fApprox2 ell F p.1.1 p.1.2 ^ 2 * fApprox2 ell F p.2.1 p.2.2 ^ 2) := by
    refine congrArg _ (funext fun p => ?_)
    show (fApprox2 ell F p.1.1 p.1.2 * fApprox2 ell F p.2.1 p.2.2) ^ 2
      = fApprox2 ell F p.1.1 p.1.2 ^ 2 * fApprox2 ell F p.2.1 p.2.2 ^ 2
    ring
  rw [hstep, avg_prod_sep (fun q : V × V => fApprox2 ell F q.1 q.2 ^ 2)
    (fun q : V × V => fApprox2 ell F q.1 q.2 ^ 2)]
  ring

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The range of a `Fin 3`-tuple. -/
theorem range_fin_three {W : Type*} (y : Fin 3 → W) : Set.range y = {y 0, y 1, y 2} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

omit [Fintype V] [DecidableEq V] in
/-- A plane through a nonzero vector has an adapted basis containing it. -/
theorem exists_pair_span_eq {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {K : Submodule F2 W} (hK : Module.finrank F2 K = 2)
    {u : W} (hu : u ∈ K) (hu0 : u ≠ 0) :
    ∃ a : W, Submodule.span F2 ({u, a} : Set W) = K := by
  classical
  have hspan : Submodule.span F2 ({u} : Set W) ≤ K := by
    rw [Submodule.span_le]
    rintro z (rfl : z = u)
    exact hu
  have h1 : Module.finrank F2 (Submodule.span F2 ({u} : Set W)) = 1 :=
    finrank_span_singleton hu0
  have hne : Submodule.span F2 ({u} : Set W) ≠ K := by
    intro h
    rw [h, hK] at h1
    omega
  obtain ⟨a, haK, hau⟩ : ∃ a ∈ K, a ∉ Submodule.span F2 ({u} : Set W) := by
    by_contra hc
    push Not at hc
    exact hne (le_antisymm hspan hc)
  refine ⟨a, ?_⟩
  have hle : Submodule.span F2 ({u, a} : Set W) ≤ K := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    exacts [hu, haK]
  have ha0 : a ≠ 0 := fun h => hau (h ▸ Submodule.zero_mem _)
  have hau' : a ≠ u := fun h => hau (h ▸ Submodule.subset_span rfl)
  have h2 : Module.finrank F2 (Submodule.span F2 ({u, a} : Set W)) = 2 :=
    finrank_span_pair_eq_two_iff'.mpr ⟨ha0, hu0, fun h => hau' h.symm⟩
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [h2, hK])

omit [Fintype V] [DecidableEq V] in
/-- **Two planes spanning a three-space have an adapted basis** `(u, a, b)`: `u` spans their
intersection, `K = Span{u,a}` and `M = Span{u,b}`.  This is what turns a rank-three
configuration into §7.3.4's canonical form. -/
theorem exists_adapted_basis_rank_three {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {K M : Submodule F2 W}
    (hK : Module.finrank F2 K = 2) (hM : Module.finrank F2 M = 2)
    (hsup : Module.finrank F2 (K ⊔ M : Submodule F2 W) = 3) :
    ∃ u a b : W, LinearIndependent F2 ![u, a, b]
      ∧ Submodule.span F2 ({u, a} : Set W) = K
      ∧ Submodule.span F2 ({u, b} : Set W) = M := by
  classical
  have hinf : Module.finrank F2 (K ⊓ M : Submodule F2 W) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq K M
    omega
  obtain ⟨u', hu'⟩ : ∃ u' : (K ⊓ M : Submodule F2 W), u' ≠ 0 := by
    have : 0 < Module.finrank F2 (K ⊓ M : Submodule F2 W) := by omega
    have hnt : Nontrivial (K ⊓ M : Submodule F2 W) :=
      Module.nontrivial_of_finrank_pos this
    exact exists_ne 0
  set u : W := (u' : W) with hudef
  have hu0 : u ≠ 0 := fun h => hu' (Subtype.ext h)
  have huK : u ∈ K := (Submodule.mem_inf.mp u'.2).1
  have huM : u ∈ M := (Submodule.mem_inf.mp u'.2).2
  obtain ⟨a, ha⟩ := exists_pair_span_eq hK huK hu0
  obtain ⟨b, hb⟩ := exists_pair_span_eq hM huM hu0
  refine ⟨u, a, b, ?_, ha, hb⟩
  have hunion : ({u, a, b} : Set W) = ({u, a} : Set W) ∪ ({u, b} : Set W) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hspan3 : Submodule.span F2 ({u, a, b} : Set W) = K ⊔ M := by
    rw [hunion, Submodule.span_union, ha, hb]
  rw [linearIndependent_iff_card_eq_finrank_span]
  unfold Set.finrank
  rw [range_fin_three]
  show Fintype.card (Fin 3) = Module.finrank F2 (Submodule.span F2 ({u, a, b} : Set W))
  rw [hspan3, hsup]
  simp

/-- Off the planes, `f_{≈2}` is the zoom-in defect of the span. -/
theorem fApprox2_of_dim_ne_two (F : GrVertex ell V → ℝ) {a b : V}
    (h : Module.finrank F2 (Submodule.span F2 ({a, b} : Set V)) ≠ 2) :
    fApprox2 ell F a b
      = grMu F - zoomIn ell (Submodule.span F2 ({a, b} : Set V)) F := by
  classical
  unfold fApprox2
  by_cases hx : a = 0
  · subst hx
    by_cases hy : b = 0
    · subst hy
      rw [dite_eq_left rfl, ite_eq_left rfl]
      have hbot : Submodule.span F2 (({0, 0} : Set V)) = (⊥ : Submodule F2 V) := by
        rw [Set.pair_eq_singleton, Submodule.span_zero_singleton]
      have hz : zoomIn ell (⊥ : Submodule F2 V) F = grMu F := zoomAvg_bot_top F
      rw [hbot, hz, sub_self]
    · rw [dite_eq_left rfl, ite_eq_right hy]
      have hs : Submodule.span F2 (({0, b} : Set V)) = Submodule.span F2 ({b} : Set V) := by
        rw [Set.insert_eq, Submodule.span_union, Submodule.span_zero_singleton, bot_sup_eq]
      rw [hs]
  · have hspan : Submodule.span F2 ({a, b} : Set V) = Submodule.span F2 ({a} : Set V) := by
      by_cases hy : b = 0 ∨ b = a
      · rcases hy with rfl | rfl
        · rw [Set.insert_eq, Submodule.span_union, Submodule.span_zero_singleton, sup_bot_eq]
        · rw [Set.pair_eq_singleton]
      · -- `b ∉ {0, a}` and the span is not a plane, so `b ∈ Span{a}`.
        exfalso
        push Not at hy
        exact h (finrank_span_pair_eq_two_iff'.mpr ⟨hy.1, hx, fun hc => hy.2 hc.symm⟩)
    rw [hspan]
    by_cases hy : b = 0 ∨ b = a
    · rw [dite_eq_right hx, dite_eq_left hy]
    · rw [dite_eq_right hx, dite_eq_right hy, dite_eq_right (by rwa [hspan] at h)]

/-- **`f_{≈2}` depends only on the plane spanned, unconditionally.**  Off the planes both
sides are the zoom-in defect of the common span. -/
theorem fApprox2_span_eq' (F : GrVertex ell V → ℝ) {a b c e : V}
    (heq : Submodule.span F2 ({c, e} : Set V) = Submodule.span F2 ({a, b} : Set V)) :
    fApprox2 ell F c e = fApprox2 ell F a b := by
  classical
  by_cases h2 : Module.finrank F2 (Submodule.span F2 ({a, b} : Set V)) = 2
  · exact fApprox2_span_eq F h2 heq
  · rw [fApprox2_of_dim_ne_two F (by rwa [heq]), fApprox2_of_dim_ne_two F h2, heq]

/-- **The rank-three half, read off the shape's rows.** -/
theorem avg_sq_half_rank_three {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (m0 m1 m2 m3 : Fin d → F2)
    (h01 : Module.finrank F2 (Submodule.span F2 ({m0, m1} : Set (Fin d → F2))) = 2)
    (h23 : Module.finrank F2 (Submodule.span F2 ({m2, m3} : Set (Fin d → F2))) = 2)
    (hsup : Module.finrank F2 (Submodule.span F2 ({m0, m1} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({m2, m3} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 3) :
    Probability.avg (fun x : Fin d → V =>
        (fApprox2 ell F (coordMap x m0) (coordMap x m1)
          * fApprox2 ell F (coordMap x m2) (coordMap x m3)) ^ 2)
      = Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
  classical
  obtain ⟨u, a, b, hind, hua, hub⟩ := exists_adapted_basis_rank_three h01 h23 hsup
  have hrw : ∀ x : Fin d → V,
      (fApprox2 ell F (coordMap x m0) (coordMap x m1)
          * fApprox2 ell F (coordMap x m2) (coordMap x m3)) ^ 2
        = (fApprox2 ell F (coordMap x u) (coordMap x a)
          * fApprox2 ell F (coordMap x u) (coordMap x b)) ^ 2 := by
    intro x
    rw [fApprox2_span_eq' F (span_pair_map_eq (coordMap x) hua.symm),
      fApprox2_span_eq' F (span_pair_map_eq (coordMap x) hub.symm)]
  rw [congrArg Probability.avg (funext hrw)]
  exact avg_sq_pair_rank_three ell F u a b hind

/-- **Cauchy–Schwarz splits a class into its two halves.** -/
theorem avg_octoWeight_sq_le {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) :
    (Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))) ^ 2
      ≤ Probability.avg (fun x : Fin d → V =>
            (fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
              * fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3))) ^ 2)
        * Probability.avg (fun x : Fin d → V =>
            (fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5))
              * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7))) ^ 2) := by
  classical
  have hsplit : ∀ x : Fin d → V,
      octoWeight ell F (fun b => coordMap x (Mx b))
        = (fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
            * fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3)))
          * (fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5))
            * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7))) := by
    intro x
    simp only [octoWeight]
    ring
  rw [congrArg Probability.avg (funext hsplit)]
  exact avg_mul_sq_le
    (fun x : Fin d → V => fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
      * fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3)))
    (fun x : Fin d → V => fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5))
      * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7)))

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Independence of a finite family is the span having full dimension. -/
theorem linearIndependent_iff_finrank_range {W : Type*} [AddCommGroup W] [Module F2 W]
    {n : ℕ} (y : Fin n → W) :
    LinearIndependent F2 y
      ↔ Module.finrank F2 (Submodule.span F2 (Set.range y)) = n := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  unfold Set.finrank
  simp [eq_comm]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The range of a `Fin 4`-tuple. -/
theorem range_fin_four {W : Type*} (y : Fin 4 → W) :
    Set.range y = {y 0, y 1, y 2, y 3} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- **The rank-two half, read off the shape's rows**: the two planes coincide. -/
theorem avg_sq_half_rank_two {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (m0 m1 m2 m3 : Fin d → F2)
    (h01 : Module.finrank F2 (Submodule.span F2 ({m0, m1} : Set (Fin d → F2))) = 2)
    (heq : Submodule.span F2 ({m2, m3} : Set (Fin d → F2))
      = Submodule.span F2 ({m0, m1} : Set (Fin d → F2))) :
    Probability.avg (fun x : Fin d → V =>
        (fApprox2 ell F (coordMap x m0) (coordMap x m1)
          * fApprox2 ell F (coordMap x m2) (coordMap x m3)) ^ 2)
      = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4) := by
  classical
  have hind : LinearIndependent F2 ![m0, m1] := by
    rw [linearIndependent_iff_finrank_range, range_fin_two]
    exact h01
  have hrw : ∀ x : Fin d → V,
      (fApprox2 ell F (coordMap x m0) (coordMap x m1)
          * fApprox2 ell F (coordMap x m2) (coordMap x m3)) ^ 2
        = fApprox2 ell F (coordMap x m0) (coordMap x m1) ^ 4 := by
    intro x
    rw [fApprox2_span_eq' F (span_pair_map_eq (coordMap x) heq)]
    ring
  rw [congrArg Probability.avg (funext hrw)]
  exact avg_pow_four_rank_two ell F m0 m1 hind

/-- **The rank-four half, read off the shape's rows**: the two planes are independent. -/
theorem avg_sq_half_rank_four {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (m0 m1 m2 m3 : Fin d → F2)
    (hsup : Module.finrank F2 (Submodule.span F2 ({m0, m1} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({m2, m3} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 4) :
    Probability.avg (fun x : Fin d → V =>
        (fApprox2 ell F (coordMap x m0) (coordMap x m1)
          * fApprox2 ell F (coordMap x m2) (coordMap x m3)) ^ 2)
      = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by
  classical
  have hunion : ({m0, m1, m2, m3} : Set (Fin d → F2))
      = ({m0, m1} : Set (Fin d → F2)) ∪ ({m2, m3} : Set (Fin d → F2)) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hind : LinearIndependent F2 ![m0, m1, m2, m3] := by
    rw [linearIndependent_iff_finrank_range, range_fin_four]
    show Module.finrank F2 (Submodule.span F2 ({m0, m1, m2, m3} : Set (Fin d → F2))) = 4
    rw [hunion, Submodule.span_union]
    exact hsup
  exact avg_sq_pair_rank_four ell F ![m0, m1, m2, m3] hind

/-- **Cauchy–Schwarz on the pairing `{P₀,P₂} | {P₁,P₃}`.** -/
theorem avg_octoWeight_sq_le_pair02 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) :
    (Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))) ^ 2
      ≤ Probability.avg (fun x : Fin d → V =>
            (fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
              * fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5))) ^ 2)
        * Probability.avg (fun x : Fin d → V =>
            (fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3))
              * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7))) ^ 2) := by
  classical
  have hsplit : ∀ x : Fin d → V,
      octoWeight ell F (fun b => coordMap x (Mx b))
        = (fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
            * fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5)))
          * (fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3))
            * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7))) := by
    intro x
    simp only [octoWeight]
    ring
  rw [congrArg Probability.avg (funext hsplit)]
  exact avg_mul_sq_le
    (fun x : Fin d → V => fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
      * fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5)))
    (fun x : Fin d → V => fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3))
      * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7)))

/-- **Cauchy–Schwarz on the pairing `{P₀,P₃} | {P₁,P₂}`.** -/
theorem avg_octoWeight_sq_le_pair03 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) :
    (Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))) ^ 2
      ≤ Probability.avg (fun x : Fin d → V =>
            (fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
              * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7))) ^ 2)
        * Probability.avg (fun x : Fin d → V =>
            (fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3))
              * fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5))) ^ 2) := by
  classical
  have hsplit : ∀ x : Fin d → V,
      octoWeight ell F (fun b => coordMap x (Mx b))
        = (fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
            * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7)))
          * (fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3))
            * fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5))) := by
    intro x
    simp only [octoWeight]
    ring
  rw [congrArg Probability.avg (funext hsplit)]
  exact avg_mul_sq_le
    (fun x : Fin d → V => fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1))
      * fApprox2 ell F (coordMap x (Mx 6)) (coordMap x (Mx 7)))
    (fun x : Fin d → V => fApprox2 ell F (coordMap x (Mx 2)) (coordMap x (Mx 3))
      * fApprox2 ell F (coordMap x (Mx 4)) (coordMap x (Mx 5)))

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `|X| ≤ A` from `X² ≤ A·A`. -/
theorem abs_le_of_sq_le_mul_self {X A : ℝ} (hA : 0 ≤ A) (h : X ^ 2 ≤ A * A) : |X| ≤ A := by
  nlinarith [sq_abs X, abs_nonneg X, hA, h]

omit [Fintype V] [DecidableEq V] in
/-- Two distinct planes inside a three-dimensional space span it. -/
theorem finrank_sup_eq_three {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {P Q R : Submodule F2 W}
    (hP : Module.finrank F2 P = 2) (hQ : Module.finrank F2 Q = 2) (hPQ : P ≠ Q)
    (hPR : P ≤ R) (hQR : Q ≤ R) (hR : Module.finrank F2 R = 3) :
    Module.finrank F2 (P ⊔ Q : Submodule F2 W) = 3 := by
  have h1 : Module.finrank F2 (P ⊔ Q : Submodule F2 W) ≤ 3 := by
    rw [← hR]
    exact Submodule.finrank_mono (sup_le hPR hQR)
  have hlt : P < (P ⊔ Q : Submodule F2 W) := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    have hQP : Q ≤ P := h ▸ le_sup_right
    exact hPQ (Submodule.eq_of_le_of_finrank_eq hQP (by rw [hQ, hP])).symm
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  omega

omit [Fintype V] [DecidableEq V] in
/-- Each of a shape's planes sits inside the span of all its rows. -/
theorem span_pair_le_span_range {d : ℕ} (Mx : Fin 8 → Fin d → F2) (i j : Fin 8) :
    Submodule.span F2 ({Mx i, Mx j} : Set (Fin d → F2))
      ≤ Submodule.span F2 (Set.range Mx) := by
  rw [Submodule.span_le]
  rintro z (rfl | rfl)
  exacts [Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨j, rfl⟩]

open Boolean
open Classical in
/-- **TR17-094 §7.4.2**, on the pairing `{P0,P1} | {P2,P3}`.  Two distinct planes
inside a three-space span it, so both Cauchy–Schwarz halves are §7.3.4's quantity. -/
theorem abs_avg_octoWeight_le_dim_three_pair01 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 3)
    (hne1 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      ≠ Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2)))
    (hne2 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
      ≠ Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
  classical
  have hA0 : (0 : ℝ)
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hsup1 := finrank_sup_eq_three hgood.1 hgood.2.1 hne1
    (span_pair_le_span_range Mx 0 1) (span_pair_le_span_range Mx 2 3) hrank
  have hsup2 := finrank_sup_eq_three hgood.2.2.1 hgood.2.2.2 hne2
    (span_pair_le_span_range Mx 4 5) (span_pair_le_span_range Mx 6 7) hrank
  have h1 := avg_sq_half_rank_three (V := V) ell F (Mx 0) (Mx 1) (Mx 2) (Mx 3)
    hgood.1 hgood.2.1 hsup1
  have h2 := avg_sq_half_rank_three (V := V) ell F (Mx 4) (Mx 5) (Mx 6) (Mx 7)
    hgood.2.2.1 hgood.2.2.2 hsup2
  have hsq := avg_octoWeight_sq_le ell F Mx
  rw [h1, h2] at hsq
  exact abs_le_of_sq_le_mul_self hA0 hsq

open Boolean
open Classical in
/-- **TR17-094 §7.4.2**, on the pairing `{P0,P2} | {P1,P3}`.  Two distinct planes
inside a three-space span it, so both Cauchy–Schwarz halves are §7.3.4's quantity. -/
theorem abs_avg_octoWeight_le_dim_three_pair02 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 3)
    (hne1 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      ≠ Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2)))
    (hne2 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
      ≠ Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
  classical
  have hA0 : (0 : ℝ)
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hsup1 := finrank_sup_eq_three hgood.1 hgood.2.2.1 hne1
    (span_pair_le_span_range Mx 0 1) (span_pair_le_span_range Mx 4 5) hrank
  have hsup2 := finrank_sup_eq_three hgood.2.1 hgood.2.2.2 hne2
    (span_pair_le_span_range Mx 2 3) (span_pair_le_span_range Mx 6 7) hrank
  have h1 := avg_sq_half_rank_three (V := V) ell F (Mx 0) (Mx 1) (Mx 4) (Mx 5)
    hgood.1 hgood.2.2.1 hsup1
  have h2 := avg_sq_half_rank_three (V := V) ell F (Mx 2) (Mx 3) (Mx 6) (Mx 7)
    hgood.2.1 hgood.2.2.2 hsup2
  have hsq := avg_octoWeight_sq_le_pair02 ell F Mx
  rw [h1, h2] at hsq
  exact abs_le_of_sq_le_mul_self hA0 hsq

open Boolean
open Classical in
/-- **TR17-094 §7.4.2**, on the pairing `{P0,P3} | {P1,P2}`.  Two distinct planes
inside a three-space span it, so both Cauchy–Schwarz halves are §7.3.4's quantity. -/
theorem abs_avg_octoWeight_le_dim_three_pair03 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 3)
    (hne1 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      ≠ Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2)))
    (hne2 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
      ≠ Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
  classical
  have hA0 : (0 : ℝ)
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hsup1 := finrank_sup_eq_three hgood.1 hgood.2.2.2 hne1
    (span_pair_le_span_range Mx 0 1) (span_pair_le_span_range Mx 6 7) hrank
  have hsup2 := finrank_sup_eq_three hgood.2.1 hgood.2.2.1 hne2
    (span_pair_le_span_range Mx 2 3) (span_pair_le_span_range Mx 4 5) hrank
  have h1 := avg_sq_half_rank_three (V := V) ell F (Mx 0) (Mx 1) (Mx 6) (Mx 7)
    hgood.1 hgood.2.2.2 hsup1
  have h2 := avg_sq_half_rank_three (V := V) ell F (Mx 2) (Mx 3) (Mx 4) (Mx 5)
    hgood.2.1 hgood.2.2.1 hsup2
  have hsq := avg_octoWeight_sq_le_pair03 ell F Mx
  rw [h1, h2] at hsq
  exact abs_le_of_sq_le_mul_self hA0 hsq

omit [Fintype V] [DecidableEq V] in
/-- If the six rows outside a block lie in a plane `P`, the block's own plane cannot: else
all eight rows lie in `P` and the shape has rank at most two. -/
theorem not_span_pair_le_of_rank_three {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 3)
    {P : Submodule F2 (Fin d → F2)} (hP2 : Module.finrank F2 P = 2) (b0 b1 : Fin 8)
    (hother : ∀ b : Fin 8, b ≠ b0 → b ≠ b1 → Mx b ∈ P) :
    ¬ (Submodule.span F2 ({Mx b0, Mx b1} : Set (Fin d → F2)) ≤ P) := by
  classical
  intro hle
  have hall : ∀ b : Fin 8, Mx b ∈ P := by
    intro b
    by_cases h0 : b = b0
    · subst h0; exact hle (Submodule.subset_span (by simp))
    by_cases h1 : b = b1
    · subst h1; exact hle (Submodule.subset_span (by simp))
    · exact hother b h0 h1
  have hspan : Submodule.span F2 (Set.range Mx) ≤ P := by
    rw [Submodule.span_le]
    rintro z ⟨b, rfl⟩
    exact hall b
  have := Submodule.finrank_mono hspan
  omega

open Boolean
open Classical in
/-- **Lemma 7.14 through a common plane.**  If the six rows outside a block all lie in a
plane the block's own plane does not, the class sum vanishes. -/
theorem sum_octoWeight_eq_zero_of_common_plane {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    (b0 b1 : Fin 8)
    (hb : (b0 = 0 ∧ b1 = 1) ∨ (b0 = 2 ∧ b1 = 3) ∨ (b0 = 4 ∧ b1 = 5) ∨ (b0 = 6 ∧ b1 = 7))
    {P : Submodule F2 (Fin d → F2)}
    (hother : ∀ b : Fin 8, b ≠ b0 → b ≠ b1 → Mx b ∈ P)
    (hnotle : ¬ (Submodule.span F2 ({Mx b0, Mx b1} : Set (Fin d → F2)) ≤ P)) :
    ∑ x : Fin d → V, octoWeight ell F (fun b => coordMap x (Mx b)) = 0 := by
  classical
  refine sum_octoWeight_eq_zero_of_notLe hell hk F Mx b0 b1 hb ?_
  intro hle
  refine hnotle (le_trans hle ?_)
  rw [Submodule.span_le]
  rintro z ⟨b, ⟨h0, h1⟩, rfl⟩
  exact hother b h0 h1

omit [DecidableEq V] in
/-- An average whose sum vanishes is zero. -/
theorem avg_eq_zero_of_sum_eq_zero {A : Type*} [Fintype A] {f : A → ℝ}
    (h : ∑ a : A, f a = 0) : Probability.avg f = 0 := by
  unfold Probability.avg
  rw [h, zero_div]

open Boolean
open Classical in
/-- **TR17-094 §7.4.2, complete**.  Every class of total dimension three is bounded
by §7.3.4's quantity.  Either the four planes admit a pairing into two pairs of distinct
planes — and then two distinct planes in a three-space span it, so both Cauchy–Schwarz halves
are §7.3.4's — or three of them coincide, and the odd block carries a free direction, so the
class vanishes by Lemma 7.14. -/
theorem abs_avg_octoWeight_le_dim_three {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 3) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
  classical
  have hA0 : (0 : ℝ)
      ≤ Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  by_cases e01 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      = Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
  · by_cases e02 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
        = Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
    · -- `P₀ = P₁ = P₂`: block 3 carries a free direction.
      have hA : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
          ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := le_refl _
      have hB : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
          ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := e01.ge
      have hC : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
          ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := e02.ge
      have hother : ∀ b : Fin 8, b ≠ 6 → b ≠ 7 →
          Mx b ∈ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := by
        intro b hb0 hb1
        have hb8 : ∀ c : Fin 8,
            c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by decide
        rcases hb8 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA (Submodule.subset_span (by simp))
        · exact hA (Submodule.subset_span (by simp))
        · exact hB (Submodule.subset_span (by simp))
        · exact hB (Submodule.subset_span (by simp))
        · exact hC (Submodule.subset_span (by simp))
        · exact hC (Submodule.subset_span (by simp))
        · exact absurd rfl hb0
        · exact absurd rfl hb1
      have hzero := sum_octoWeight_eq_zero_of_common_plane hell hk F Mx 6 7
        (by tauto) hother
        (not_span_pair_le_of_rank_three Mx hrank hgood.1 6 7 hother)
      rw [avg_eq_zero_of_sum_eq_zero hzero, abs_zero]
      exact hA0
    · by_cases e13 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
          = Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
      · -- `P₀ = P₁ = P₃`: block 2 carries a free direction.
        have hA : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
            ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := le_refl _
        have hB : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
            ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := e01.ge
        have hC : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
            ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := (e01.trans e13).ge
        have hother : ∀ b : Fin 8, b ≠ 4 → b ≠ 5 →
            Mx b ∈ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := by
          intro b hb0 hb1
          have hb8 : ∀ c : Fin 8,
              c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by decide
          rcases hb8 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hA (Submodule.subset_span (by simp))
          · exact hA (Submodule.subset_span (by simp))
          · exact hB (Submodule.subset_span (by simp))
          · exact hB (Submodule.subset_span (by simp))
          · exact absurd rfl hb0
          · exact absurd rfl hb1
          · exact hC (Submodule.subset_span (by simp))
          · exact hC (Submodule.subset_span (by simp))
        have hzero := sum_octoWeight_eq_zero_of_common_plane hell hk F Mx 4 5
          (by tauto) hother
          (not_span_pair_le_of_rank_three Mx hrank hgood.1 4 5 hother)
        rw [avg_eq_zero_of_sum_eq_zero hzero, abs_zero]
        exact hA0
      · exact abs_avg_octoWeight_le_dim_three_pair02 ell F Mx hgood hrank e02 e13
  · by_cases e23 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
        = Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
    · by_cases e02 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
          = Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
      · -- `P₀ = P₂ = P₃`: block 1 carries a free direction.
        have hA : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
            ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := le_refl _
        have hB : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
            ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := e02.ge
        have hC : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
            ≤ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := (e02.trans e23).ge
        have hother : ∀ b : Fin 8, b ≠ 2 → b ≠ 3 →
            Mx b ∈ Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)) := by
          intro b hb0 hb1
          have hb8 : ∀ c : Fin 8,
              c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by decide
          rcases hb8 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hA (Submodule.subset_span (by simp))
          · exact hA (Submodule.subset_span (by simp))
          · exact absurd rfl hb0
          · exact absurd rfl hb1
          · exact hB (Submodule.subset_span (by simp))
          · exact hB (Submodule.subset_span (by simp))
          · exact hC (Submodule.subset_span (by simp))
          · exact hC (Submodule.subset_span (by simp))
        have hzero := sum_octoWeight_eq_zero_of_common_plane hell hk F Mx 2 3
          (by tauto) hother
          (not_span_pair_le_of_rank_three Mx hrank hgood.1 2 3 hother)
        rw [avg_eq_zero_of_sum_eq_zero hzero, abs_zero]
        exact hA0
      · by_cases e13 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
            = Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
        · -- `P₁ = P₂ = P₃`: block 0 carries a free direction.
          have hA : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
              ≤ Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2)) := le_refl _
          have hB : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
              ≤ Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2)) := (e23.trans e13.symm).le
          have hC : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
              ≤ Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2)) := e13.ge
          have hother : ∀ b : Fin 8, b ≠ 0 → b ≠ 1 →
              Mx b ∈ Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2)) := by
            intro b hb0 hb1
            have hb8 : ∀ c : Fin 8,
                c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by decide
            rcases hb8 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hb0
            · exact absurd rfl hb1
            · exact hA (Submodule.subset_span (by simp))
            · exact hA (Submodule.subset_span (by simp))
            · exact hB (Submodule.subset_span (by simp))
            · exact hB (Submodule.subset_span (by simp))
            · exact hC (Submodule.subset_span (by simp))
            · exact hC (Submodule.subset_span (by simp))
          have hzero := sum_octoWeight_eq_zero_of_common_plane hell hk F Mx 0 1
            (by tauto) hother
            (not_span_pair_le_of_rank_three Mx hrank hgood.2.1 0 1 hother)
          rw [avg_eq_zero_of_sum_eq_zero hzero, abs_zero]
          exact hA0
        · exact abs_avg_octoWeight_le_dim_three_pair02 ell F Mx hgood hrank e02 e13
    · exact abs_avg_octoWeight_le_dim_three_pair01 ell F Mx hgood hrank e01 e23

open Boolean
open Classical in
/-- The average form of Lemma 7.14. -/
theorem avg_octoWeight_eq_zero_of_notLe {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    (b0 b1 : Fin 8)
    (hb : (b0 = 0 ∧ b1 = 1) ∨ (b0 = 2 ∧ b1 = 3) ∨ (b0 = 4 ∧ b1 = 5) ∨ (b0 = 6 ∧ b1 = 7))
    (hnot : ¬ Submodule.span F2 ({Mx b0, Mx b1} : Set (Fin d → F2))
        ≤ Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1})) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b))) = 0 :=
  avg_eq_zero_of_sum_eq_zero (sum_octoWeight_eq_zero_of_notLe hell hk F Mx b0 b1 hb hnot)

omit [Fintype V] [DecidableEq V] in
/-- **The free-direction criterion.**  A block carries a direction the other six rows miss
exactly when those six rows fail to span everything. -/
theorem notLe_of_finrank_lt {d r : ℕ} (Mx : Fin 8 → Fin d → F2) (b0 b1 : Fin 8)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = r)
    (hlt : Module.finrank F2
      (Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1})) < r) :
    ¬ Submodule.span F2 ({Mx b0, Mx b1} : Set (Fin d → F2))
      ≤ Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1}) := by
  classical
  intro hle
  have hall : Set.range Mx
      ⊆ (Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ b0 ∧ b ≠ b1}) : Set (Fin d → F2)) := by
    rintro z ⟨b, rfl⟩
    by_cases h0 : b = b0
    · subst h0; exact hle (Submodule.subset_span (by simp))
    by_cases h1 : b = b1
    · subst h1; exact hle (Submodule.subset_span (by simp))
    · exact Submodule.subset_span ⟨b, ⟨h0, h1⟩, rfl⟩
  have := Submodule.finrank_mono (Submodule.span_le.mpr hall)
  omega

/-- **The rank-four pairing bound** (Lemma 7.15), on `{P0,P1} | {P2,P3}`: two
transversal plane pairs make both Cauchy–Schwarz halves `‖f_{≈2}‖₂⁴`. -/
theorem abs_avg_octoWeight_le_rank_four_pair01 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2)
    (hsup1 : Module.finrank F2 (Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 4)
    (hsup2 : Module.finrank F2 (Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 4) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by
  classical
  have hA0 : (0 : ℝ) ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 :=
    sq_nonneg _
  have h1 := avg_sq_half_rank_four (V := V) ell F (Mx 0) (Mx 1) (Mx 2) (Mx 3) hsup1
  have h2 := avg_sq_half_rank_four (V := V) ell F (Mx 4) (Mx 5) (Mx 6) (Mx 7) hsup2
  have hsq := avg_octoWeight_sq_le ell F Mx
  rw [h1, h2] at hsq
  exact abs_le_of_sq_le_mul_self hA0 (by nlinarith [hsq])

/-- **The rank-four pairing bound** (Lemma 7.15), on `{P0,P2} | {P1,P3}`: two
transversal plane pairs make both Cauchy–Schwarz halves `‖f_{≈2}‖₂⁴`. -/
theorem abs_avg_octoWeight_le_rank_four_pair02 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2)
    (hsup1 : Module.finrank F2 (Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 4)
    (hsup2 : Module.finrank F2 (Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 4) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by
  classical
  have hA0 : (0 : ℝ) ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 :=
    sq_nonneg _
  have h1 := avg_sq_half_rank_four (V := V) ell F (Mx 0) (Mx 1) (Mx 4) (Mx 5) hsup1
  have h2 := avg_sq_half_rank_four (V := V) ell F (Mx 2) (Mx 3) (Mx 6) (Mx 7) hsup2
  have hsq := avg_octoWeight_sq_le_pair02 ell F Mx
  rw [h1, h2] at hsq
  exact abs_le_of_sq_le_mul_self hA0 (by nlinarith [hsq])

/-- **The rank-four pairing bound** (Lemma 7.15), on `{P0,P3} | {P1,P2}`: two
transversal plane pairs make both Cauchy–Schwarz halves `‖f_{≈2}‖₂⁴`. -/
theorem abs_avg_octoWeight_le_rank_four_pair03 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2)
    (hsup1 : Module.finrank F2 (Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 4)
    (hsup2 : Module.finrank F2 (Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
        ⊔ Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
        : Submodule F2 (Fin d → F2)) = 4) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by
  classical
  have hA0 : (0 : ℝ) ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) ^ 2 :=
    sq_nonneg _
  have h1 := avg_sq_half_rank_four (V := V) ell F (Mx 0) (Mx 1) (Mx 6) (Mx 7) hsup1
  have h2 := avg_sq_half_rank_four (V := V) ell F (Mx 2) (Mx 3) (Mx 4) (Mx 5) hsup2
  have hsq := avg_octoWeight_sq_le_pair03 ell F Mx
  rw [h1, h2] at hsq
  exact abs_le_of_sq_le_mul_self hA0 (by nlinarith [hsq])

/-! ### The normalization: counting the shapes

`sum_levelLift_pow_four_octo` writes `6⁴·∑_L F_{≈2}[L]⁴` as `∑_d [k-d, ℓ-d]·T_d` with
`T_d = ∑_{y : dim(span y) = d} octoWeightGood y`, and `octoClassSum_eq_sum_shapes` writes `T_d`
as a sum over the good rank-`d` shapes of a sum over independent `d`-tuples.  To turn a
per-shape bound `|E_{x ∈ V^d}[octoWeight]| ≤ C_d` into equation (21) it is enough to count the
shapes, and *that* needs no fibre analysis: a tuple whose span has dimension `d` lives in one
of `[k d]` subspaces of size `2^d`, so the whole class has at most `[k d]·2^{8d}` members, and
dividing by the number of independent `d`-tuples bounds the shape count.

This is shorter than the paper's argument, which counts the classes through `a_d(ℓ)` (Lemma
7.13) and needs `card_totalDim_fiber_le` and `quadCoef_count`.  It is also *sharper*: it costs
a factor `2^{8d-d²} ≤ 2^{16}` where `a_d` costs `2^{4d} ≤ 2^{32}`. -/

open Boolean
open Classical in
/-- **A span-dimension class is small.**  A tuple whose span has dimension `d` lives in one of
`[k d]` subspaces, each with `2^d` elements. -/
theorem card_span_dim_le {n d : ℕ} :
    (Finset.univ.filter (fun y : Fin n → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d)).card
      ≤ gauss2 (Module.finrank F2 V) d * (2 ^ d) ^ n := by
  classical
  have hsub : Finset.univ.filter (fun y : Fin n → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d)
      ⊆ (Finset.univ : Finset (GrVertex d V)).biUnion (fun W =>
          Fintype.piFinset (fun _ : Fin n =>
            Finset.univ.filter (fun v : V => v ∈ (W : Submodule F2 V)))) := by
    intro y hy
    have hd : Module.finrank F2 (Submodule.span F2 (Set.range y)) = d :=
      (Finset.mem_filter.mp hy).2
    refine Finset.mem_biUnion.mpr
      ⟨⟨Submodule.span F2 (Set.range y), hd⟩, Finset.mem_univ _, ?_⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span ⟨i, rfl⟩⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_biUnion_le) ?_
  have hcard : ∀ W : GrVertex d V,
      (Fintype.piFinset (fun _ : Fin n =>
        Finset.univ.filter (fun v : V => v ∈ (W : Submodule F2 V)))).card = (2 ^ d) ^ n := by
    intro W
    rw [Fintype.card_piFinset]
    have h1 : (Finset.univ.filter (fun v : V => v ∈ (W : Submodule F2 V))).card = 2 ^ d := by
      have h : Nat.card (W : Submodule F2 V) = 2 ^ d := by
        rw [card_eq_two_pow_finrank (W := (W : Submodule F2 V)), W.2]
      rw [← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.prod_congr rfl (fun i _ => h1), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun W _ => hcard W), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]

-- `push_cast` in `hcast` below is needed, but the `unusedTactic` linter reports it
-- as a no-op; see the comment at its use site.
open Boolean
set_option linter.unusedTactic false in
open Classical in
/-- **The good rank-`d` shapes are few.**  Counting the class `dim(span y) = d` two ways —
`card_span_dim_le` from above, `sum_span_dim_eq_sum_shapes` as (shape, independent tuple) —
bounds the number of good shapes times the number of independent `d`-tuples. -/
theorem card_goodShapes_mul_card_indep_le {d : ℕ} :
    ((Finset.univ.filter (fun M : Fin 8 → Fin d → F2 => IsShape M ∧ OctoGood M)).card
        * (Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)).card : ℕ)
      ≤ gauss2 (Module.finrank F2 V) d * (2 ^ d) ^ 8 := by
  classical
  have h := sum_span_dim_eq_sum_shapes (V := V) (n := 8) (s := d)
    (fun y : Fin 8 → V => if OctoGood y then (1 : ℝ) else 0)
  -- The left-hand side counts the good tuples of the class.
  have hL : ∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d),
        (if OctoGood y then (1 : ℝ) else 0)
      = ((Finset.univ.filter (fun y : Fin 8 → V =>
          Module.finrank F2 (Submodule.span F2 (Set.range y)) = d ∧ OctoGood y)).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_filter]
  -- The right-hand side is the product of the two counts.
  have hR : ∑ p ∈ (Finset.univ.filter (fun M : Fin 8 → Fin d → F2 => IsShape M)) ×ˢ
        (Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)),
        (if OctoGood (fun b => coordMap p.2 (p.1 b)) then (1 : ℝ) else 0)
      = ((Finset.univ.filter (fun M : Fin 8 → Fin d → F2 => IsShape M ∧ OctoGood M)).card : ℝ)
        * ((Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)).card : ℝ) := by
    rw [Finset.sum_product]
    have hinner : ∀ M ∈ Finset.univ.filter (fun M : Fin 8 → Fin d → F2 => IsShape M),
        ∑ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
          (if OctoGood (fun b => coordMap x (M b)) then (1 : ℝ) else 0)
        = (if OctoGood M then (1 : ℝ) else 0)
          * ((Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)).card : ℝ) := by
      intro M _
      have hpt : ∀ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
          (if OctoGood (fun b => coordMap x (M b)) then (1 : ℝ) else 0)
            = (if OctoGood M then (1 : ℝ) else 0) := by
        intro x hx
        have hind := (Finset.mem_filter.mp hx).2
        by_cases hg : OctoGood M
        · rw [ite_eq_left ((octoGood_coordMap hind M).mpr hg), ite_eq_left hg]
        · rw [ite_eq_right (fun hc => hg ((octoGood_coordMap hind M).mp hc)), ite_eq_right hg]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, Finset.sum_boole, Finset.filter_filter]
  rw [hL, hR] at h
  have hle := card_span_dim_le (V := V) (n := 8) (d := d)
  have hsubset : (Finset.univ.filter (fun y : Fin 8 → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d ∧ OctoGood y)).card
      ≤ (Finset.univ.filter (fun y : Fin 8 → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d)).card := by
    refine Finset.card_le_card (Finset.subset_iff.mpr fun y hy => ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
  have hcast : (((Finset.univ.filter
        (fun M : Fin 8 → Fin d → F2 => IsShape M ∧ OctoGood M)).card
      * (Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)).card : ℕ) : ℝ)
      ≤ ((gauss2 (Module.finrank F2 V) d * (2 ^ d) ^ 8 : ℕ) : ℝ) := by
    -- Needed: it splits `↑(a * b)` so that `rw [← h]` can match.  The `unusedTactic`
    -- linter reports it as a no-op, which is why that linter is scoped off above.
    push_cast
    rw [← h]
    push_cast
    exact_mod_cast le_trans hsubset hle
  exact_mod_cast hcast

open Boolean
open Classical in
/-- **Most `d`-tuples are independent.** -/
theorem card_indep_ge {d : ℕ} :
    Fintype.card V ^ d - 2 ^ d * Fintype.card V ^ (d - 1)
      ≤ (Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d → V)))
    (p := fun x : Fin d → V => LinearIndependent F2 x)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  have hdep := card_dependent_le (V := V) (s := d)
  omega

omit [DecidableEq V] [AddCommGroup V] [Module F2 V] in
/-- The cardinality of the tuple space. -/
theorem card_tuple (d : ℕ) : (Fintype.card (Fin d → V) : ℝ) = (Fintype.card V ^ d : ℕ) := by
  rw [Fintype.card_fun, Fintype.card_fin]

omit [DecidableEq V] [Module F2 V] in
/-- The full sum in terms of the average. -/
theorem sum_eq_card_pow_mul_avg {d : ℕ} (f : (Fin d → V) → ℝ) :
    ∑ x : Fin d → V, f x = (Fintype.card V ^ d : ℕ) * Probability.avg f := by
  unfold Probability.avg
  rw [← card_tuple (V := V) d]
  have hpos : (0 : ℝ) < (Fintype.card (Fin d → V) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  field_simp

open Boolean
open Classical in
/-- **From a per-shape average bound to the shape's class sum.**  The independence correction
is `abs_sum_indep_sub_sum_all`. -/
theorem abs_octoShapeSum_le_of_avg {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) {C B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B)
    (hC : |Probability.avg (fun x : Fin d → V =>
      octoWeight ell F (fun b => coordMap x (Mx b)))| ≤ C) :
    |∑ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
        octoWeightGood ell F (fun b => coordMap x (Mx b))|
      ≤ (Fintype.card V ^ d : ℕ) * C
        + (2 ^ d * Fintype.card V ^ (d - 1) : ℕ) * B ^ 4 := by
  classical
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) hC
  have hrhs : (0 : ℝ) ≤ (Fintype.card V ^ d : ℕ) * C
      + (2 ^ d * Fintype.card V ^ (d - 1) : ℕ) * B ^ 4 := by positivity
  rw [octoShapeSum_eq ell F Mx]
  by_cases hgood : OctoGood Mx
  · rw [ite_eq_left hgood]
    have hall : |∑ x : Fin d → V, octoWeight ell F (fun b => coordMap x (Mx b))|
        ≤ (Fintype.card V ^ d : ℕ) * C := by
      rw [sum_eq_card_pow_mul_avg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((Fintype.card V ^ d : ℕ) : ℝ))]
      exact mul_le_mul_of_nonneg_left hC (by positivity)
    have hcorr := abs_sum_indep_sub_sum_all
      (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      (fun x => abs_octoWeight_le ell F hB0 hB _)
    calc |∑ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
            octoWeight ell F (fun b => coordMap x (Mx b))|
        ≤ |(∑ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
              octoWeight ell F (fun b => coordMap x (Mx b)))
            - ∑ x : Fin d → V, octoWeight ell F (fun b => coordMap x (Mx b))|
          + |∑ x : Fin d → V, octoWeight ell F (fun b => coordMap x (Mx b))| := by
          have h := abs_sub_abs_le_abs_sub
            (∑ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
              octoWeight ell F (fun b => coordMap x (Mx b)))
            (∑ x : Fin d → V, octoWeight ell F (fun b => coordMap x (Mx b)))
          linarith [h]
      _ ≤ (2 ^ d * Fintype.card V ^ (d - 1) : ℕ) * B ^ 4 + (Fintype.card V ^ d : ℕ) * C :=
          add_le_add hcorr hall
      _ = _ := by ring
  · rw [ite_eq_right hgood, abs_zero]
    exact hrhs

open Boolean
open Classical in
/-- **The total-dimension-`d` class, bounded by a per-shape average bound.**  Non-good shapes
contribute nothing, so only the good ones are counted. -/
theorem abs_octoClassSum_le {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    {C B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B)
    (hC : ∀ Mx : Fin 8 → Fin d → F2, IsShape Mx → OctoGood Mx →
      |Probability.avg (fun x : Fin d → V =>
        octoWeight ell F (fun b => coordMap x (Mx b)))| ≤ C) :
    |∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d), octoWeightGood ell F y|
      ≤ ((Finset.univ.filter
            (fun M : Fin 8 → Fin d → F2 => IsShape M ∧ OctoGood M)).card : ℝ)
        * ((Fintype.card V ^ d : ℕ) * C
          + (2 ^ d * Fintype.card V ^ (d - 1) : ℕ) * B ^ 4) := by
  classical
  rw [octoClassSum_eq_sum_shapes, Finset.sum_product]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ M ∈ Finset.univ.filter (fun M : Fin 8 → Fin d → F2 => IsShape M),
      |∑ x ∈ Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x),
          octoWeightGood ell F (fun b => coordMap x (M b))|
        ≤ (if OctoGood M then
            (Fintype.card V ^ d : ℕ) * C
              + (2 ^ d * Fintype.card V ^ (d - 1) : ℕ) * B ^ 4
          else 0) := by
    intro M hM
    by_cases hg : OctoGood M
    · rw [ite_eq_left hg]
      exact abs_octoShapeSum_le_of_avg ell F M hB0 hB
        (hC M (Finset.mem_filter.mp hM).2 hg)
    · rw [ite_eq_right hg, octoShapeSum_eq, ite_eq_right hg, abs_zero]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The arithmetic of the normalization: `G·N^d ≤ 2·g·2^{8d}` from `G·I ≤ g·2^{8d}` and
`I ≥ N^d/2`. -/
theorem spine_card_arith {G I Nd g : ℝ} (hG0 : 0 ≤ G) (hGI : G * I ≤ g)
    (hI : Nd / 2 ≤ I) : G * Nd ≤ 2 * g := by
  nlinarith [hG0, hGI, hI]

open Boolean
open Classical in
/-- **The total-dimension-`d` class, with the shape count eliminated.**  Combining
`abs_octoClassSum_le` with `card_goodShapes_mul_card_indep_le` and `card_indep_ge`. -/
theorem abs_octoClassSum_le_gauss {d : ℕ} (hd : 1 ≤ d)
    (hN : 2 ^ (d + 1) ≤ Fintype.card V) (ell : ℕ) (F : GrVertex ell V → ℝ)
    {C B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B) (hC0 : 0 ≤ C)
    (hC : ∀ Mx : Fin 8 → Fin d → F2, IsShape Mx → OctoGood Mx →
      |Probability.avg (fun x : Fin d → V =>
        octoWeight ell F (fun b => coordMap x (Mx b)))| ≤ C) :
    |∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V =>
        Module.finrank F2 (Submodule.span F2 (Set.range y)) = d), octoWeightGood ell F y|
      ≤ 2 * (gauss2 (Module.finrank F2 V) d : ℝ) * ((2 : ℝ) ^ d) ^ 8
        * (C + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ)) := by
  classical
  set G : ℝ := ((Finset.univ.filter
    (fun M : Fin 8 → Fin d → F2 => IsShape M ∧ OctoGood M)).card : ℝ) with hGdef
  set I : ℝ := ((Finset.univ.filter
    (fun x : Fin d → V => LinearIndependent F2 x)).card : ℝ) with hIdef
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hNpos : (0 : ℝ) < N := by
    rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hG0 : (0 : ℝ) ≤ G := by rw [hGdef]; positivity
  -- `N^d = N · N^{d-1}`.
  have hd1 : d - 1 + 1 = d := Nat.succ_pred_eq_of_pos hd
  have hNd : N ^ d = N * N ^ (d - 1) := by rw [← pow_succ', hd1]
  -- Most tuples are independent.
  have hIge : N ^ d / 2 ≤ I := by
    have h := card_indep_ge (V := V) (d := d)
    have hcast : ((Fintype.card V ^ d - 2 ^ d * Fintype.card V ^ (d - 1) : ℕ) : ℝ) ≤ I := by
      rw [hIdef]; exact_mod_cast h
    have hsub : (2 : ℝ) ^ d * N ^ (d - 1) ≤ N ^ d / 2 := by
      rw [hNd]
      have hNle : (2 : ℝ) ^ (d + 1) ≤ N := by rw [hNdef]; exact_mod_cast hN
      have hpow : (0 : ℝ) ≤ N ^ (d - 1) := by positivity
      have h2 : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by ring
      nlinarith [hNle, hpow, h2]
    have hle : (2 : ℝ) ^ d * N ^ (d - 1) ≤ N ^ d := by
      have hp : (0 : ℝ) < N ^ d := pow_pos hNpos d
      linarith [hsub]
    have hnat : ((Fintype.card V ^ d - 2 ^ d * Fintype.card V ^ (d - 1) : ℕ) : ℝ)
        = N ^ d - (2 : ℝ) ^ d * N ^ (d - 1) := by
      have hle' : 2 ^ d * Fintype.card V ^ (d - 1) ≤ Fintype.card V ^ d := by
        exact_mod_cast (by rw [hNdef] at hle; exact_mod_cast hle :
          (2 : ℝ) ^ d * (Fintype.card V : ℝ) ^ (d - 1) ≤ (Fintype.card V : ℝ) ^ d)
      rw [Nat.cast_sub hle']
      push_cast
      rw [hNdef]
    rw [hnat] at hcast
    linarith
  -- The shape count.
  have hGI : G * I ≤ (gauss2 (Module.finrank F2 V) d : ℝ) * ((2 : ℝ) ^ d) ^ 8 := by
    have h := card_goodShapes_mul_card_indep_le (V := V) (d := d)
    have : ((((Finset.univ.filter
          (fun M : Fin 8 → Fin d → F2 => IsShape M ∧ OctoGood M)).card
        * (Finset.univ.filter (fun x : Fin d → V => LinearIndependent F2 x)).card : ℕ)) : ℝ)
        ≤ ((gauss2 (Module.finrank F2 V) d * (2 ^ d) ^ 8 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [hGdef, hIdef]
    exact this
  have hkey : G * N ^ d ≤ 2 * ((gauss2 (Module.finrank F2 V) d : ℝ) * ((2 : ℝ) ^ d) ^ 8) :=
    spine_card_arith hG0 hGI hIge
  have hmain := abs_octoClassSum_le (V := V) (d := d) ell F hB0 hB hC
  have hrw : ((Fintype.card V ^ d : ℕ) : ℝ) = N ^ d := by rw [hNdef]; push_cast; ring
  have hrw1 : ((2 ^ d * Fintype.card V ^ (d - 1) : ℕ) : ℝ)
      = (2 : ℝ) ^ d * N ^ (d - 1) := by rw [hNdef]; push_cast; ring
  rw [hrw, hrw1] at hmain
  have hfactor : N ^ d * C + (2 : ℝ) ^ d * N ^ (d - 1) * B ^ 4
      = N ^ d * (C + (2 : ℝ) ^ d * B ^ 4 / N) := by
    rw [hNd]
    field_simp
  rw [hfactor] at hmain
  have hnn : (0 : ℝ) ≤ C + (2 : ℝ) ^ d * B ^ 4 / N := by positivity
  calc |∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V =>
          Module.finrank F2 (Submodule.span F2 (Set.range y)) = d), octoWeightGood ell F y|
      ≤ G * (N ^ d * (C + (2 : ℝ) ^ d * B ^ 4 / N)) := hmain
    _ = (G * N ^ d) * (C + (2 : ℝ) ^ d * B ^ 4 / N) := by ring
    _ ≤ (2 * ((gauss2 (Module.finrank F2 V) d : ℝ) * ((2 : ℝ) ^ d) ^ 8))
          * (C + (2 : ℝ) ^ d * B ^ 4 / N) := mul_le_mul_of_nonneg_right hkey hnn
    _ = _ := by ring

/-- A tuple whose span is smaller than a plane cannot be good. -/
theorem octoWeightGood_eq_zero_of_dim_lt_two (ell : ℕ) (F : GrVertex ell V → ℝ)
    (y : Fin 8 → V) (h : Module.finrank F2 (Submodule.span F2 (Set.range y)) < 2) :
    octoWeightGood ell F y = 0 := by
  classical
  rw [octoWeightGood, ite_eq_right]
  intro hgood
  have hle : Submodule.span F2 ({y 0, y 1} : Set V)
      ≤ Submodule.span F2 (Set.range y) := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]
  have := Submodule.finrank_mono hle
  rw [hgood.1] at this
  omega

omit [Fintype V] [DecidableEq V] in
/-- `[k-d, ℓ-d]·[k d] = [k ℓ]·[ℓ d]` in the form the normalization needs. -/
theorem quadWeight_mul_gauss2 (k ell d : ℕ) :
    quadWeight k ell d * gauss2 k d = gauss2 k ell * gauss2 ell d := by
  rw [quadWeight]
  split_ifs with h
  · rw [mul_comm (gauss2 (k - d) (ell - d)) (gauss2 k d), ← gauss2_subset_subset k ell d h]
  · rw [gauss2_eq_zero_of_lt (by omega : ell < d)]
    simp

open Boolean
open Classical in
/-- The total-dimension-`d` class of Definition 7.12. -/
noncomputable def octoClassSum (ell : ℕ) (F : GrVertex ell V → ℝ) (d : ℕ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin 8 → V =>
    Module.finrank F2 (Submodule.span F2 (Set.range y)) = d), octoWeightGood ell F y

open Boolean
open Classical in
/-- **The normalization, assembled**.  A per-class bound `C d` on the average
`E_{x ∈ V^d}[octoWeight]` turns into a bound on `E_L[F_{≈2}[L]⁴]`, with the classes counted by
`card_span_dim_le` and the shapes by `card_goodShapes_mul_card_indep_le`. -/
theorem abs_avg_FApprox_two_pow_four_le (hell : 2 < ell)
    (hlk : ell ≤ Module.finrank F2 V) (hkV : 2 ^ 9 ≤ Fintype.card V)
    (F : GrVertex ell V → ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B)
    (C : ℕ → ℝ) (hC0 : ∀ d, 0 ≤ C d)
    (hC : ∀ d : ℕ, ∀ Mx : Fin 8 → Fin d → F2, IsShape Mx → OctoGood Mx →
      |Probability.avg (fun x : Fin d → V =>
        octoWeight ell F (fun b => coordMap x (Mx b)))| ≤ C d) :
    |Probability.avg (fun L : GrVertex ell V => FApprox ell F 2 L ^ 4)|
      ≤ (2 / 6 ^ 4) * ∑ d ∈ Finset.range 9,
          (gauss2 ell d : ℝ) * ((2 : ℝ) ^ d) ^ 8
            * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ)) := by
  classical
  set N : ℝ := (Fintype.card (GrVertex ell V) : ℝ) with hNdef
  have hNcard : N = (gauss2 (Module.finrank F2 V) ell : ℝ) := by
    rw [hNdef, ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hNpos : (0 : ℝ) < N := by
    rw [hNcard]
    exact_mod_cast gauss2_pos hlk
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  set X : ℕ → ℝ := fun d => (gauss2 ell d : ℝ) * ((2 : ℝ) ^ d) ^ 8
    * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ)) with hXdef
  have hX0 : ∀ d, 0 ≤ X d := by
    intro d
    have := hC0 d
    rw [hXdef]
    positivity
  -- The identity of `sum_levelLift_pow_four_octo`, in `Probability.avg` form.
  have hFA : ∀ L : GrVertex ell V, FApprox ell F 2 L = levelLift 2 ell (fApprox ell F 2) L :=
    fun L => by rw [FApprox, ite_eq_left hell]
  have hoct : (6 : ℝ) ^ 4 * ∑ L : GrVertex ell V, FApprox ell F 2 L ^ 4
      = ∑ d ∈ Finset.range 9,
        (quadWeight (Module.finrank F2 V) ell d : ℝ) * octoClassSum ell F d := by
    rw [Finset.sum_congr rfl (fun L _ => by rw [hFA L] :
      ∀ L ∈ (Finset.univ : Finset (GrVertex ell V)),
        FApprox ell F 2 L ^ 4 = levelLift 2 ell (fApprox ell F 2) L ^ 4)]
    exact sum_levelLift_pow_four_octo (V := V) (ell := ell) F
  have hLHS : Probability.avg (fun L : GrVertex ell V => FApprox ell F 2 L ^ 4)
      = (∑ d ∈ Finset.range 9,
          (quadWeight (Module.finrank F2 V) ell d : ℝ) * octoClassSum ell F d)
        / (6 ^ 4 * N) := by
    unfold Probability.avg
    rw [← hoct, ← hNdef]
    field_simp
  -- Each class.
  have hclass : ∀ d ∈ Finset.range 9,
      (quadWeight (Module.finrank F2 V) ell d : ℝ) * |octoClassSum ell F d|
        ≤ (quadWeight (Module.finrank F2 V) ell d : ℝ)
          * (2 * (gauss2 (Module.finrank F2 V) d : ℝ) * ((2 : ℝ) ^ d) ^ 8
            * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))) := by
    intro d hd
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hz : octoClassSum ell F d = 0 := by
        rw [octoClassSum]
        refine Finset.sum_eq_zero fun y hy => ?_
        exact octoWeightGood_eq_zero_of_dim_lt_two ell F y
          (by rw [(Finset.mem_filter.mp hy).2]; omega)
      rw [hz, abs_zero]
      have := hC0 d
      positivity
    · have hdle : d ≤ 8 := by
        have := Finset.mem_range.mp hd
        omega
      have hNle : 2 ^ (d + 1) ≤ Fintype.card V :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hkV
      exact abs_octoClassSum_le_gauss (by omega) hNle ell F hB0 hB (hC0 d) (hC d)
  have hstep : |∑ d ∈ Finset.range 9,
        (quadWeight (Module.finrank F2 V) ell d : ℝ) * octoClassSum ell F d|
      ≤ ∑ d ∈ Finset.range 9, (quadWeight (Module.finrank F2 V) ell d : ℝ)
          * (2 * (gauss2 (Module.finrank F2 V) d : ℝ) * ((2 : ℝ) ^ d) ^ 8
            * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun d hd => ?_
    rw [abs_mul, abs_of_nonneg
      (by positivity : (0:ℝ) ≤ ((quadWeight (Module.finrank F2 V) ell d : ℕ) : ℝ))]
    exact hclass d hd
  have hterm : ∀ d ∈ Finset.range 9,
      (quadWeight (Module.finrank F2 V) ell d : ℝ)
          * (2 * (gauss2 (Module.finrank F2 V) d : ℝ) * ((2 : ℝ) ^ d) ^ 8
            * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ)))
        = N * (2 * X d) := by
    intro d _
    have h : ((quadWeight (Module.finrank F2 V) ell d * gauss2 (Module.finrank F2 V) d : ℕ) : ℝ)
        = ((gauss2 (Module.finrank F2 V) ell * gauss2 ell d : ℕ) : ℝ) := by
      rw [quadWeight_mul_gauss2]
    push_cast at h
    rw [hNcard, hXdef]
    linear_combination (2 * ((2 : ℝ) ^ d) ^ 8
      * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))) * h
  rw [hLHS, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (6:ℝ) ^ 4 * N),
    div_le_iff₀ (by positivity)]
  refine le_trans hstep ?_
  rw [Finset.sum_congr rfl hterm]
  have hcollect : ∑ d ∈ Finset.range 9, N * (2 * X d)
      = 2 * N * ∑ d ∈ Finset.range 9, X d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hcollect]
  have : (2 / 6 ^ 4 * ∑ d ∈ Finset.range 9, X d) * (6 ^ 4 * N)
      = 2 * N * ∑ d ∈ Finset.range 9, X d := by ring
  rw [this]

/-- **§7.4.1 for the class average**.  In total dimension two the four planes
coincide, so the class average is `E_{V×V}[f_{≈2}⁴]` — §7.3.3's quantity. -/
theorem avg_octoWeight_dim_two (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin 2 → F2) (hgood : OctoGood Mx) :
    Probability.avg (fun x : Fin 2 → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4) := by
  classical
  have t0 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin 2 → F2)) = ⊤ :=
    span_pair_eq_top_of_dim_two 0 1 hgood.1
  have t1 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin 2 → F2)) = ⊤ :=
    span_pair_eq_top_of_dim_two 2 3 hgood.2.1
  have t2 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin 2 → F2)) = ⊤ :=
    span_pair_eq_top_of_dim_two 4 5 hgood.2.2.1
  have t3 : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin 2 → F2)) = ⊤ :=
    span_pair_eq_top_of_dim_two 6 7 hgood.2.2.2
  have hpt : ∀ x : Fin 2 → V, octoWeight ell F (fun b => coordMap x (Mx b))
      = fApprox2 ell F (coordMap x (Mx 0)) (coordMap x (Mx 1)) ^ 4 := by
    intro x
    have e2 := fApprox2_span_eq' F
      (span_pair_map_eq (coordMap x) (t1.trans t0.symm))
    have e4 := fApprox2_span_eq' F
      (span_pair_map_eq (coordMap x) (t2.trans t0.symm))
    have e6 := fApprox2_span_eq' F
      (span_pair_map_eq (coordMap x) (t3.trans t0.symm))
    simp only [octoWeight]
    rw [e2, e4, e6]
    ring
  have hind : LinearIndependent F2 ![Mx 0, Mx 1] := by
    rw [linearIndependent_iff_finrank_range, range_fin_two]
    exact hgood.1
  rw [congrArg Probability.avg (funext hpt)]
  exact avg_pow_four_rank_two ell F (Mx 0) (Mx 1) hind

/-- **§7.4.5 for the class average**.  In total dimension seven or eight the class
average vanishes. -/
theorem avg_octoWeight_eq_zero_dim_seven {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    (hd : 7 ≤ d) (hshape : IsShape Mx) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b))) = 0 :=
  avg_octoWeight_eq_zero_of_notLe hell hk F Mx 0 1 (Or.inl ⟨rfl, rfl⟩)
    (notLe_of_seven_le Mx hd (finrank_span_range_of_isShape hshape))

/-- `Fin 4`-tuples in the shape §7.3.7 and §7.3.8 state their averages. -/
def fin4Equiv' {W : Type*} : (W × W × W × W) ≃ (Fin 4 → W) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun w := (w 0, w 1, w 2, w 3)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

/-- **§7.3.7's canonical form, read off a shape.**  A class whose four planes are
`Span{w,x}`, `Span{w,y}`, `Span{w,z}` and `Span{w, x+y+z}` for an independent `(w,x,y,z)` has
class average exactly the quantity `section737` bounds. -/
theorem avg_octoWeight_eq_section737 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (w x y z : Fin d → F2)
    (hind : LinearIndependent F2 ![w, x, y, z])
    (h0 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      = Submodule.span F2 ({w, x} : Set (Fin d → F2)))
    (h1 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
      = Submodule.span F2 ({w, y} : Set (Fin d → F2)))
    (h2 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
      = Submodule.span F2 ({w, z} : Set (Fin d → F2)))
    (h3 : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
      = Submodule.span F2 ({w, x + y + z} : Set (Fin d → F2))) :
    Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b)))
      = Probability.avg (fun q : V × (V × V × V) =>
          fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
            * fApprox2 ell F q.1 q.2.2.2
            * fApprox2 ell F q.1 (q.2.1 + q.2.2.1 + q.2.2.2)) := by
  classical
  set h4 : (Fin 4 → V) → ℝ := fun v =>
    fApprox2 ell F (v 0) (v 1) * fApprox2 ell F (v 0) (v 2)
      * fApprox2 ell F (v 0) (v 3) * fApprox2 ell F (v 0) (v 1 + v 2 + v 3) with hh4
  have hpt : ∀ u : Fin d → V, octoWeight ell F (fun b => coordMap u (Mx b))
      = h4 (fun i => coordMap u (![w, x, y, z] i)) := by
    intro u
    have e0 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h0)
    have e1 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h1)
    have e2 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h2)
    have e3 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h3)
    have hlin : coordMap u (x + y + z)
        = coordMap u x + coordMap u y + coordMap u z := by
      rw [map_add, map_add]
    simp only [octoWeight, hh4]
    rw [e0, e1, e2, e3, hlin]
    rfl
  rw [congrArg Probability.avg (funext hpt), avg_comp_coordMap ![w, x, y, z] hind h4,
    ← avg_equiv (fin4Equiv' (W := V)) h4]
  rfl

/-- **§7.3.8's canonical form, read off a shape.**  A class whose four planes are
`Span{w,x}`, `Span{w,y}`, `Span{w,z}` and `Span{x, y+z}` has class average exactly the
quantity `section738` bounds. -/
theorem avg_octoWeight_eq_section738 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (w x y z : Fin d → F2)
    (hind : LinearIndependent F2 ![w, x, y, z])
    (h0 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      = Submodule.span F2 ({w, x} : Set (Fin d → F2)))
    (h1 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
      = Submodule.span F2 ({w, y} : Set (Fin d → F2)))
    (h2 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
      = Submodule.span F2 ({w, z} : Set (Fin d → F2)))
    (h3 : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
      = Submodule.span F2 ({x, y + z} : Set (Fin d → F2))) :
    Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b)))
      = Probability.avg (fun q : V × (V × V × V) =>
          fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
            * fApprox2 ell F q.1 q.2.2.2
            * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2)) := by
  classical
  set h4 : (Fin 4 → V) → ℝ := fun v =>
    fApprox2 ell F (v 0) (v 1) * fApprox2 ell F (v 0) (v 2)
      * fApprox2 ell F (v 0) (v 3) * fApprox2 ell F (v 1) (v 2 + v 3) with hh4
  have hpt : ∀ u : Fin d → V, octoWeight ell F (fun b => coordMap u (Mx b))
      = h4 (fun i => coordMap u (![w, x, y, z] i)) := by
    intro u
    have e0 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h0)
    have e1 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h1)
    have e2 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h2)
    have e3 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h3)
    have hlin : coordMap u (y + z) = coordMap u y + coordMap u z := by rw [map_add]
    simp only [octoWeight, hh4]
    rw [e0, e1, e2, e3, hlin]
    rfl
  rw [congrArg Probability.avg (funext hpt), avg_comp_coordMap ![w, x, y, z] hind h4,
    ← avg_equiv (fin4Equiv' (W := V)) h4]
  rfl

/-! ### §7.3.9: the orbit §7.4.6 misses (errata E75)

§7.4.6's "`w` lies in three of the four planes" case has **two** orbits under the paper's own
name-interchange group, not one: besides `Span{x, y+z}` there is `Span{x+y, y+z}`, which no
other case of §7.4.6 reaches (no block has a free direction, and every pairing has a
non-transversal half).  See `Grassmann/NonExpanding/ERRATA.md`'s E75.

It obeys a bound of §7.3.8's shape.  Substituting `a = x+y`, `b = y+z` with `y` free turns the
class into `E_{w,a,b}[T_w(a,b)·f_{≈2}(a,b)]`, where `T_w` is the *three*-point correlation
`T_w(a,b) = E_y[g_w(y)g_w(y+a)g_w(y+b)]`, whose two-variable Fourier coefficient factors as
`ĝ_w(φ)ĝ_w(ψ)ĝ_w(φ+ψ)`.  Plancherel and Cauchy–Schwarz then give
`‖ĝ_w‖_∞·‖g_w‖₂²·‖f_{≈2}‖₂`, and averaging over `w` gives `‖ĝ‖_∞·‖f_{≈2}‖₂³` — the very
quantity §7.3.8 ends with. -/

omit [DecidableEq V] in
/-- The Fourier coefficient is additive in the function. -/
theorem fourier_add (u v : V → ℝ) (φ : V →ₗ[F2] F2) :
    fourierCoeff (fun x => u x + v x) φ = fourierCoeff u φ + fourierCoeff v φ := by
  unfold fourierCoeff
  rw [← avg_add]
  exact congrArg _ (funext fun x => by ring)

omit [DecidableEq V] in
/-- **Plancherel**, the polarization of `fourier_parseval`. -/
theorem fourier_plancherel (u v : V → ℝ) :
    Probability.avg (fun x : V => u x * v x)
      = ∑ φ : V →ₗ[F2] F2, fourierCoeff u φ * fourierCoeff v φ := by
  classical
  have h1 := fourier_parseval (fun x : V => u x + v x)
  have h2 := fourier_parseval u
  have h3 := fourier_parseval v
  have hL : Probability.avg (fun x : V => (u x + v x) ^ 2)
      = Probability.avg (fun x : V => u x ^ 2)
        + (2 * Probability.avg (fun x : V => u x * v x) + Probability.avg (fun x : V => v x ^ 2)) := by
    rw [show (fun x : V => (u x + v x) ^ 2)
        = (fun x : V => u x ^ 2 + (2 * (u x * v x) + v x ^ 2)) from
      funext fun x => by ring, avg_add, avg_add, avg_const_mul]
  have hR : ∑ φ : V →ₗ[F2] F2, fourierCoeff (fun x : V => u x + v x) φ ^ 2
      = (∑ φ : V →ₗ[F2] F2, fourierCoeff u φ ^ 2)
        + (2 * (∑ φ : V →ₗ[F2] F2, fourierCoeff u φ * fourierCoeff v φ)
          + ∑ φ : V →ₗ[F2] F2, fourierCoeff v φ ^ 2) := by
    rw [show (fun φ : V →ₗ[F2] F2 => fourierCoeff (fun x : V => u x + v x) φ ^ 2)
        = (fun φ : V →ₗ[F2] F2 => fourierCoeff u φ ^ 2
          + (2 * (fourierCoeff u φ * fourierCoeff v φ) + fourierCoeff v φ ^ 2)) from
      funext fun φ => by rw [fourier_add]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL, hR] at h1
  linarith [h1, h2, h3]

omit [DecidableEq V] in
/-- **Plancherel for `f̂₂`**. -/
theorem fourier2_plancherel (u v : V → V → ℝ) :
    Probability.avg (fun p : V × V => u p.1 p.2 * v p.1 p.2)
      = ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2,
          fourierCoeff2 u φ₁ φ₂ * fourierCoeff2 v φ₁ φ₂ := by
  classical
  rw [fourier_plancherel (V := V × V) (fun p : V × V => u p.1 p.2)
      (fun p : V × V => v p.1 p.2),
    ← Equiv.sum_comp (pairDualEquiv (V := V))
      (fun ψ => fourierCoeff (fun p : V × V => u p.1 p.2) ψ
        * fourierCoeff (fun p : V × V => v p.1 p.2) ψ),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ₁ _ => Finset.sum_congr rfl fun φ₂ _ => ?_
  rw [fourierCoeff2_eq_fourierCoeff, fourierCoeff2_eq_fourierCoeff]
  rfl

/-- The **three-point correlation** `T_g(a,b) = E_y[g(y)g(y+a)g(y+b)]`. -/
noncomputable def triCorr (g : V → ℝ) (a b : V) : ℝ :=
  Probability.avg (fun y : V => g y * g (y + a) * g (y + b))

omit [DecidableEq V] in
/-- Shifting the argument multiplies the Fourier coefficient by the character. -/
theorem avg_shift_mul_sign (g : V → ℝ) (φ : V →ₗ[F2] F2) (y : V) :
    Probability.avg (fun a : V => g (y + a) * f2Sign (φ a))
      = f2Sign (φ y) * fourierCoeff g φ := by
  classical
  have hL : Probability.avg (fun a : V => g (y + a) * f2Sign (φ a))
      = Probability.avg (fun c : V => g c * f2Sign (φ (y + c))) := by
    have h := avg_equiv (Equiv.addLeft y) (fun c : V => g c * f2Sign (φ (y + c)))
    simp only [Equiv.coe_addLeft] at h
    rw [← h]
    refine congrArg _ (funext fun a => ?_)
    rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
  rw [hL, fourierCoeff, ← avg_const_mul]
  refine congrArg _ (funext fun c => ?_)
  rw [map_add, f2Sign_add]
  ring

omit [DecidableEq V] in
/-- **The three-point correlation's Fourier transform factors**:
`T̂_g(φ, ψ) = ĝ(φ)·ĝ(ψ)·ĝ(φ+ψ)`.  This is the level-three analogue of `avg_sq_autocorr`. -/
theorem fourierCoeff2_triCorr (g : V → ℝ) (φ ψ : V →ₗ[F2] F2) :
    fourierCoeff2 (triCorr g) φ ψ
      = fourierCoeff g φ * fourierCoeff g ψ * fourierCoeff g (φ + ψ) := by
  classical
  unfold fourierCoeff2
  have hstep : ∀ p : V × V,
      triCorr g p.1 p.2 * f2Sign (φ p.1) * f2Sign (ψ p.2)
        = Probability.avg (fun y : V => g y * g (y + p.1) * g (y + p.2)
            * f2Sign (φ p.1) * f2Sign (ψ p.2)) := by
    intro p
    rw [triCorr, ← avg_mul_const, ← avg_mul_const]
  rw [congrArg Probability.avg (funext hstep),
    avg_avg_prod (fun (p : V × V) (y : V) =>
      g y * g (y + p.1) * g (y + p.2) * f2Sign (φ p.1) * f2Sign (ψ p.2)),
    ← avg_avg_prod' (fun (p : V × V) (y : V) =>
      g y * g (y + p.1) * g (y + p.2) * f2Sign (φ p.1) * f2Sign (ψ p.2))]
  have hinner : ∀ y : V,
      Probability.avg (fun p : V × V => g y * g (y + p.1) * g (y + p.2)
          * f2Sign (φ p.1) * f2Sign (ψ p.2))
        = g y * f2Sign (φ y) * f2Sign (ψ y)
          * (fourierCoeff g φ * fourierCoeff g ψ) := by
    intro y
    have h1 : ∀ p : V × V, g y * g (y + p.1) * g (y + p.2)
          * f2Sign (φ p.1) * f2Sign (ψ p.2)
        = g y * ((g (y + p.1) * f2Sign (φ p.1)) * (g (y + p.2) * f2Sign (ψ p.2))) := by
      intro p; ring
    rw [congrArg Probability.avg (funext h1), avg_const_mul,
      avg_prod_sep (fun a : V => g (y + a) * f2Sign (φ a))
        (fun b : V => g (y + b) * f2Sign (ψ b)),
      avg_shift_mul_sign, avg_shift_mul_sign]
    ring
  rw [congrArg Probability.avg (funext hinner), avg_mul_const]
  have hout : Probability.avg (fun y : V => g y * f2Sign (φ y) * f2Sign (ψ y))
      = fourierCoeff g (φ + ψ) := by
    rw [fourierCoeff]
    refine congrArg _ (funext fun y => ?_)
    rw [LinearMap.add_apply, f2Sign_add]
    ring
  rw [hout]
  ring

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Cauchy–Schwarz on a finite sum, in the form `∑|a||b| ≤ √(∑a²)·√(∑b²)`. -/
theorem sum_abs_mul_le_sqrt {A : Type*} [Fintype A] (a b : A → ℝ) :
    ∑ i : A, |a i| * |b i|
      ≤ Real.sqrt (∑ i : A, a i ^ 2) * Real.sqrt (∑ i : A, b i ^ 2) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => |b i|)
  have ha : ∑ i : A, |a i| ^ 2 = ∑ i : A, a i ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs _
  have hb : ∑ i : A, |b i| ^ 2 = ∑ i : A, b i ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs _
  rw [ha, hb] at hcs
  have hnn : (0 : ℝ) ≤ ∑ i : A, |a i| * |b i| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha0 : (0 : ℝ) ≤ ∑ i : A, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb0 : (0 : ℝ) ≤ ∑ i : A, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul ha0]
  calc ∑ i : A, |a i| * |b i|
      = Real.sqrt ((∑ i : A, |a i| * |b i|) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((∑ i : A, a i ^ 2) * ∑ i : A, b i ^ 2) := Real.sqrt_le_sqrt hcs

omit [DecidableEq V] in
/-- **The analytic core of §7.3.9** (errata E75).  `|E_{a,b}[T_g(a,b)·u(a,b)]| ≤
‖ĝ‖_∞·‖g‖₂²·‖u‖₂`, from the factorization of `T̂_g` and Cauchy–Schwarz. -/
theorem abs_avg_triCorr_mul_le (g : V → ℝ) (u : V → V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ φ : V →ₗ[F2] F2, |fourierCoeff g φ| ≤ B) :
    |Probability.avg (fun p : V × V => triCorr g p.1 p.2 * u p.1 p.2)|
      ≤ B * Probability.avg (fun x : V => g x ^ 2)
        * Real.sqrt (Probability.avg (fun p : V × V => u p.1 p.2 ^ 2)) := by
  classical
  have hsum : ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2,
        fourierCoeff2 (triCorr g) φ₁ φ₂ * fourierCoeff2 u φ₁ φ₂
      = ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
        fourierCoeff2 (triCorr g) p.1 p.2 * fourierCoeff2 u p.1 p.2 :=
    (Fintype.sum_prod_type (f := fun p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2) =>
      fourierCoeff2 (triCorr g) p.1 p.2 * fourierCoeff2 u p.1 p.2)).symm
  rw [fourier2_plancherel (triCorr g) u, hsum]
  have hterm : ∀ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
      fourierCoeff2 (triCorr g) p.1 p.2 * fourierCoeff2 u p.1 p.2
        = (fourierCoeff g p.1 * fourierCoeff g p.2) * fourierCoeff2 u p.1 p.2
          * fourierCoeff g (p.1 + p.2) := by
    intro p
    rw [fourierCoeff2_triCorr]
    ring
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  -- Pull out `‖ĝ‖_∞` and apply Cauchy–Schwarz.
  have hbnd : |∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
        (fourierCoeff g p.1 * fourierCoeff g p.2) * fourierCoeff2 u p.1 p.2
          * fourierCoeff g (p.1 + p.2)|
      ≤ B * ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
          |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_mul, abs_mul]
    have h1 : |fourierCoeff g (p.1 + p.2)| ≤ B := hB _
    have h2 : (0 : ℝ) ≤ |fourierCoeff g p.1 * fourierCoeff g p.2|
        * |fourierCoeff2 u p.1 p.2| := by positivity
    calc |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2|
          * |fourierCoeff g (p.1 + p.2)|
        ≤ |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2| * B :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = B * (|fourierCoeff g p.1 * fourierCoeff g p.2|
          * |fourierCoeff2 u p.1 p.2|) := by ring
  refine le_trans hbnd ?_
  have hcs := sum_abs_mul_le_sqrt
    (fun p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2) => fourierCoeff g p.1 * fourierCoeff g p.2)
    (fun p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2) => fourierCoeff2 u p.1 p.2)
  -- Identify the two sums of squares.
  have hA : ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
      (fourierCoeff g p.1 * fourierCoeff g p.2) ^ 2
      = (Probability.avg (fun x : V => g x ^ 2)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h : ∀ φ : V →ₗ[F2] F2,
        ∑ ψ : V →ₗ[F2] F2, (fourierCoeff g φ * fourierCoeff g ψ) ^ 2
          = fourierCoeff g φ ^ 2 * ∑ ψ : V →ₗ[F2] F2, fourierCoeff g ψ ^ 2 := by
      intro φ
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ => by ring
    rw [Finset.sum_congr rfl (fun φ _ => h φ), ← Finset.sum_mul,
      ← fourier_parseval g]
    ring
  have hBu : ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2), fourierCoeff2 u p.1 p.2 ^ 2
      = Probability.avg (fun p : V × V => u p.1 p.2 ^ 2) := by
    rw [Fintype.sum_prod_type, ← fourier2_parseval u]
  rw [hA, hBu] at hcs
  have hg0 : (0 : ℝ) ≤ Probability.avg (fun x : V => g x ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [Real.sqrt_sq hg0] at hcs
  calc B * ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
        |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2|
      ≤ B * (Probability.avg (fun x : V => g x ^ 2)
          * Real.sqrt (Probability.avg (fun p : V × V => u p.1 p.2 ^ 2))) :=
        mul_le_mul_of_nonneg_left hcs hB0
    _ = _ := by ring

omit [Fintype V] [DecidableEq V] in
/-- The substitution `(x,y,z) ↦ (x+y, y+z, y)` of errata E75. -/
def triSub : (V × V × V) ≃ (V × V × V) where
  toFun p := (p.1 + p.2.1, p.2.1 + p.2.2, p.2.1)
  invFun q := (q.1 + q.2.2, q.2.2, q.2.1 + q.2.2)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show p.1 + p.2.1 + p.2.1 = p.1
      rw [add_assoc, add_self_eq_zero_mod2, add_zero]
    · show p.2.1 + p.2.2 + p.2.1 = p.2.2
      rw [add_comm p.2.1 p.2.2, add_assoc, add_self_eq_zero_mod2, add_zero]
  right_inv q := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show q.1 + q.2.2 + q.2.2 = q.1
      rw [add_assoc, add_self_eq_zero_mod2, add_zero]
    · show q.2.2 + (q.2.1 + q.2.2) = q.2.1
      rw [← add_assoc, add_comm q.2.2 q.2.1, add_assoc, add_self_eq_zero_mod2, add_zero]

omit [DecidableEq V] in
/-- **The substitution of errata E75**: `E_{x,y,z}[g(x)g(y)g(z)·u(x+y, y+z)]` is the
three-point correlation paired against `u`. -/
theorem avg_tri_sub (g : V → ℝ) (u : V → V → ℝ) :
    Probability.avg (fun p : V × V × V =>
        g p.1 * g p.2.1 * g p.2.2 * u (p.1 + p.2.1) (p.2.1 + p.2.2))
      = Probability.avg (fun q : V × V => triCorr g q.1 q.2 * u q.1 q.2) := by
  classical
  set H : (V × V × V) → ℝ := fun q =>
    g q.2.2 * g (q.2.2 + q.1) * g (q.2.2 + q.2.1) * u q.1 q.2.1 with hH
  have h1 : Probability.avg (fun p : V × V × V =>
        g p.1 * g p.2.1 * g p.2.2 * u (p.1 + p.2.1) (p.2.1 + p.2.2))
      = Probability.avg H := by
    have h := avg_equiv (triSub (V := V)) H
    rw [← h]
    refine congrArg _ (funext fun p => ?_)
    show g p.1 * g p.2.1 * g p.2.2 * u (p.1 + p.2.1) (p.2.1 + p.2.2)
      = g p.2.1 * g (p.2.1 + (p.1 + p.2.1)) * g (p.2.1 + (p.2.1 + p.2.2))
        * u (p.1 + p.2.1) (p.2.1 + p.2.2)
    have e1 : p.2.1 + (p.1 + p.2.1) = p.1 := by
      rw [← add_assoc, add_comm p.2.1 p.1, add_assoc, add_self_eq_zero_mod2, add_zero]
    have e2 : p.2.1 + (p.2.1 + p.2.2) = p.2.2 := by
      rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
    rw [e1, e2]
    ring
  rw [h1]
  have h2 : Probability.avg H = Probability.avg (fun s : (V × V) × V =>
      g s.2 * g (s.2 + s.1.1) * g (s.2 + s.1.2) * u s.1.1 s.1.2) := by
    have h := avg_equiv (Equiv.prodAssoc V V V) H
    rw [← h]
    exact congrArg _ (funext fun s => rfl)
  rw [h2, ← avg_avg_prod (fun (ab : V × V) (y : V) =>
    g y * g (y + ab.1) * g (y + ab.2) * u ab.1 ab.2)]
  refine congrArg _ (funext fun ab => ?_)
  rw [avg_mul_const (fun y : V => g y * g (y + ab.1) * g (y + ab.2)) (u ab.1 ab.2)]
  rfl

omit [DecidableEq V] in
/-- `|E[f]| ≤ E[|f|]`. -/
theorem abs_avg_le_avg_abs {A : Type*} [Fintype A] (f : A → ℝ) :
    |Probability.avg f| ≤ Probability.avg (fun a => |f a|) := by
  classical
  unfold Probability.avg
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Fintype.card A : ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

open Boolean
open Classical in
/-- **§7.3.9, complete** (errata E75).  The orbit §7.4.6 misses:

`|E_{w,x,y,z}[f_{≈2}(w,x)f_{≈2}(w,y)f_{≈2}(w,z)f_{≈2}(x+y, y+z)]|
   ≤ ‖ĝ‖_∞·‖f_{≈2}‖₂³`,

which with `‖ĝ‖_∞ = O(ε·2^{-ℓ})` and `‖f_{≈2}‖₂² ≤ 10η·2^{-2ℓ}` is the `160εη^{1.5}` §7.3.8
also ends with. -/
theorem section739 (F : GrVertex ell V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (w : V) (φ : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) φ| ≤ B) :
    |Probability.avg (fun q : V × (V × V × V) =>
        fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
          * fApprox2 ell F q.1 q.2.2.2
          * fApprox2 ell F (q.2.1 + q.2.2.1) (q.2.2.1 + q.2.2.2))|
      ≤ B * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)
        * Real.sqrt (Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) := by
  classical
  set N : ℝ := Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) with hNdef
  have hN0 : (0 : ℝ) ≤ N := by
    rw [hNdef]
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  -- Fubini, then the per-`w` bound.
  rw [← avg_avg_prod (fun (w : V) (p : V × V × V) =>
    fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
      * fApprox2 ell F (p.1 + p.2.1) (p.2.1 + p.2.2))]
  refine le_trans (abs_avg_le_avg_abs _) ?_
  have hw : ∀ w : V,
      |Probability.avg (fun p : V × V × V =>
        fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
          * fApprox2 ell F (p.1 + p.2.1) (p.2.1 + p.2.2))|
        ≤ B * Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) * Real.sqrt N := by
    intro w
    rw [avg_tri_sub (fun x : V => fApprox2 ell F w x) (fun a b => fApprox2 ell F a b)]
    exact abs_avg_triCorr_mul_le (fun x : V => fApprox2 ell F w x)
      (fun a b => fApprox2 ell F a b) hB0 (hB w)
  refine le_trans (avg_le_avg hw) ?_
  have hcollect : Probability.avg (fun w : V =>
        B * Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) * Real.sqrt N)
      = B * Real.sqrt N * Probability.avg (fun w : V =>
          Probability.avg (fun x : V => fApprox2 ell F w x ^ 2)) := by
    rw [← avg_const_mul (B * Real.sqrt N)
      (fun w : V => Probability.avg (fun x : V => fApprox2 ell F w x ^ 2))]
    refine congrArg _ (funext fun w => ?_)
    ring
  rw [hcollect, avg_avg_prod (fun x y : V => fApprox2 ell F x y ^ 2), ← hNdef]
  ring_nf
  rfl

/-- **§7.3.9's canonical form, read off a shape** (errata E75).  A class whose four planes are
`Span{w,x}`, `Span{w,y}`, `Span{w,z}` and `Span{x+y, y+z}` has class average exactly the
quantity `section739` bounds. -/
theorem avg_octoWeight_eq_section739 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (w x y z : Fin d → F2)
    (hind : LinearIndependent F2 ![w, x, y, z])
    (h0 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      = Submodule.span F2 ({w, x} : Set (Fin d → F2)))
    (h1 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
      = Submodule.span F2 ({w, y} : Set (Fin d → F2)))
    (h2 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
      = Submodule.span F2 ({w, z} : Set (Fin d → F2)))
    (h3 : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
      = Submodule.span F2 ({x + y, y + z} : Set (Fin d → F2))) :
    Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b)))
      = Probability.avg (fun q : V × (V × V × V) =>
          fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
            * fApprox2 ell F q.1 q.2.2.2
            * fApprox2 ell F (q.2.1 + q.2.2.1) (q.2.2.1 + q.2.2.2)) := by
  classical
  set h4 : (Fin 4 → V) → ℝ := fun v =>
    fApprox2 ell F (v 0) (v 1) * fApprox2 ell F (v 0) (v 2)
      * fApprox2 ell F (v 0) (v 3) * fApprox2 ell F (v 1 + v 2) (v 2 + v 3) with hh4
  have hpt : ∀ u : Fin d → V, octoWeight ell F (fun b => coordMap u (Mx b))
      = h4 (fun i => coordMap u (![w, x, y, z] i)) := by
    intro u
    have e0 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h0)
    have e1 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h1)
    have e2 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h2)
    have e3 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h3)
    have l1 : coordMap u (x + y) = coordMap u x + coordMap u y := by rw [map_add]
    have l2 : coordMap u (y + z) = coordMap u y + coordMap u z := by rw [map_add]
    simp only [octoWeight, hh4]
    rw [e0, e1, e2, e3, l1, l2]
    rfl
  rw [congrArg Probability.avg (funext hpt), avg_comp_coordMap ![w, x, y, z] hind h4,
    ← avg_equiv (fin4Equiv' (W := V)) h4]
  rfl

/-! ### §7.3.10: the orbit §7.4.6's "`w` in two spaces" case misses (errata E76)

§7.4.6's last case — no point of the four planes lies in three of them — ends by claiming a
bound of `100η²` from Lemma 7.15 for

`E[f_{≈2}(Span{w,x})·f_{≈2}(Span{w,y})·f_{≈2}(Span{z,x})·f_{≈2}(Span{*, w+x})]`,
`* ∈ {z+y, z+w+y}`,

"grouping the first with the fourth and the second with the third".  But Lemma 7.15 needs
**both** groups transversal, and the first and fourth planes share `w+x`.  The two values of
`*` give the same configuration up to the substitution `y ↦ y+w`, so exactly one new bound is
needed, for

`E_{w,x,y,z}[f_{≈2}(w,x)·f_{≈2}(w,y)·f_{≈2}(x,z)·f_{≈2}(w+x, y+z)]`.

Fixing `w` and `x`, the inner `(y,z)` average is a *three-fold convolution*
`E_{y,z}[a(y)b(z)c(y+z)] = ∑_φ â(φ)b̂(φ)ĉ(φ)` of `a = g_w`, `b = g_x`, `c = g_{w+x}`, so it is
at most `‖ĝ‖_∞·‖g_w‖₂·‖g_x‖₂`; Cauchy–Schwarz over `(w,x)` then gives `‖ĝ‖_∞·‖f_{≈2}‖₂³` —
the very bound §7.3.8 and §7.3.9 end with.  See `Grassmann/NonExpanding/ERRATA.md`'s E76. -/

/-- The cross-correlation `A_{a,b}(u) = E_y[a(y)·b(y+u)]`, the two-function generalization
of `autocorr`. -/
noncomputable def crossCorr (a b : V → ℝ) (u : V) : ℝ :=
  Probability.avg (fun y : V => a y * b (y + u))

omit [DecidableEq V] in
/-- **The cross-correlation's Fourier transform is the product of the transforms**:
`Â_{a,b}(φ) = â(φ)·b̂(φ)`. -/
theorem fourierCoeff_crossCorr (a b : V → ℝ) (φ : V →ₗ[F2] F2) :
    fourierCoeff (crossCorr a b) φ = fourierCoeff a φ * fourierCoeff b φ := by
  classical
  have hstep : ∀ u : V, crossCorr a b u * f2Sign (φ u)
      = Probability.avg (fun y : V => a y * b (y + u) * f2Sign (φ u)) := by
    intro u
    rw [crossCorr, ← avg_mul_const]
  have hinner : ∀ y : V,
      Probability.avg (fun u : V => a y * b (y + u) * f2Sign (φ u))
        = a y * f2Sign (φ y) * fourierCoeff b φ := by
    intro y
    have hrw : (fun u : V => a y * b (y + u) * f2Sign (φ u))
        = (fun u : V => a y * (b (y + u) * f2Sign (φ u))) := funext fun u => by ring
    rw [hrw, avg_const_mul (a y) (fun u : V => b (y + u) * f2Sign (φ u)),
      avg_shift_mul_sign b φ y]
    ring
  have hfub : Probability.avg (fun u : V => Probability.avg (fun y : V => a y * b (y + u) * f2Sign (φ u)))
      = Probability.avg (fun y : V => Probability.avg (fun u : V => a y * b (y + u) * f2Sign (φ u))) := by
    rw [avg_avg_prod (fun u y : V => a y * b (y + u) * f2Sign (φ u)),
      ← avg_avg_prod' (fun u y : V => a y * b (y + u) * f2Sign (φ u))]
  calc fourierCoeff (crossCorr a b) φ
      = Probability.avg (fun u : V => Probability.avg (fun y : V => a y * b (y + u) * f2Sign (φ u))) := by
        rw [fourierCoeff]
        exact congrArg _ (funext hstep)
    _ = Probability.avg (fun y : V => Probability.avg (fun u : V => a y * b (y + u) * f2Sign (φ u))) := hfub
    _ = Probability.avg (fun y : V => a y * f2Sign (φ y) * fourierCoeff b φ) :=
        congrArg _ (funext hinner)
    _ = fourierCoeff a φ * fourierCoeff b φ := by
        rw [avg_mul_const (fun y : V => a y * f2Sign (φ y)) (fourierCoeff b φ)]
        rfl

omit [DecidableEq V] in
/-- Substituting `u = y + z` turns a convolution into a cross-correlation pairing. -/
theorem avg_pair_shift_cross (a b c : V → ℝ) :
    Probability.avg (fun p : V × V => a p.1 * b p.2 * c (p.1 + p.2))
      = Probability.avg (fun u : V => crossCorr a b u * c u) := by
  classical
  have hinv : Function.Involutive (fun p : V × V => (p.1, p.1 + p.2)) := by
    intro p
    refine Prod.ext rfl ?_
    show p.1 + (p.1 + p.2) = p.2
    rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
  set e : Equiv.Perm (V × V) := Function.Involutive.toPerm _ hinv with hedef
  have hsum := Equiv.sum_comp e (fun p : V × V => a p.1 * b p.2 * c (p.1 + p.2))
  have hstep : ∀ p : V × V,
      (fun p : V × V => a p.1 * b p.2 * c (p.1 + p.2)) (e p)
        = a p.1 * b (p.1 + p.2) * c p.2 := by
    intro p
    show a p.1 * b (p.1 + p.2) * c (p.1 + (p.1 + p.2)) = a p.1 * b (p.1 + p.2) * c p.2
    rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
  rw [Finset.sum_congr rfl (fun p _ => hstep p)] at hsum
  have hfub : Probability.avg (fun p : V × V => a p.1 * b (p.1 + p.2) * c p.2)
      = Probability.avg (fun u : V => crossCorr a b u * c u) := by
    rw [← avg_avg_prod' (fun y u : V => a y * b (y + u) * c u)]
    refine congrArg _ (funext fun u => ?_)
    rw [crossCorr]
    unfold Probability.avg
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← hfub]
  unfold Probability.avg
  rw [hsum]

omit [DecidableEq V] in
/-- **The three-fold convolution identity**: `E_{y,z}[a(y)b(z)c(y+z)] = ∑_φ â(φ)b̂(φ)ĉ(φ)`. -/
theorem avg_conv_three (a b c : V → ℝ) :
    Probability.avg (fun p : V × V => a p.1 * b p.2 * c (p.1 + p.2))
      = ∑ φ : V →ₗ[F2] F2, fourierCoeff a φ * fourierCoeff b φ * fourierCoeff c φ := by
  classical
  rw [avg_pair_shift_cross a b c, fourier_plancherel (crossCorr a b) c]
  exact Finset.sum_congr rfl fun φ _ => by rw [fourierCoeff_crossCorr]

omit [DecidableEq V] in
/-- **The analytic core of §7.3.10** (errata E76): `|E_{y,z}[a(y)b(z)c(y+z)]| ≤
‖ĉ‖_∞·‖a‖₂·‖b‖₂`, from the convolution identity, Cauchy–Schwarz and Parseval. -/
theorem abs_avg_conv_three_le (a b c : V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ φ : V →ₗ[F2] F2, |fourierCoeff c φ| ≤ B) :
    |Probability.avg (fun p : V × V => a p.1 * b p.2 * c (p.1 + p.2))|
      ≤ B * (Real.sqrt (Probability.avg (fun y : V => a y ^ 2))
          * Real.sqrt (Probability.avg (fun y : V => b y ^ 2))) := by
  classical
  rw [avg_conv_three a b c]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have h1 : ∑ φ : V →ₗ[F2] F2,
        |fourierCoeff a φ * fourierCoeff b φ * fourierCoeff c φ|
      ≤ B * ∑ φ : V →ₗ[F2] F2, |fourierCoeff a φ| * |fourierCoeff b φ| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun φ _ => ?_
    rw [abs_mul, abs_mul]
    have h2 : (0 : ℝ) ≤ |fourierCoeff a φ| * |fourierCoeff b φ| := by positivity
    calc |fourierCoeff a φ| * |fourierCoeff b φ| * |fourierCoeff c φ|
        ≤ |fourierCoeff a φ| * |fourierCoeff b φ| * B :=
          mul_le_mul_of_nonneg_left (hB φ) h2
      _ = B * (|fourierCoeff a φ| * |fourierCoeff b φ|) := by ring
  refine le_trans h1 ?_
  have hcs := sum_abs_mul_le_sqrt (fun φ : V →ₗ[F2] F2 => fourierCoeff a φ)
    (fun φ : V →ₗ[F2] F2 => fourierCoeff b φ)
  rw [← fourier_parseval a, ← fourier_parseval b] at hcs
  exact mul_le_mul_of_nonneg_left hcs hB0

/-- `((w,x),(y,z))` as `(w,(x,y,z))`. -/
def pairQuadEquiv {W : Type*} : ((W × W) × (W × W)) ≃ (W × (W × W × W)) where
  toFun p := (p.1.1, (p.1.2, p.2.1, p.2.2))
  invFun q := ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inner `(y,z)` average of §7.3.10, for fixed `(w,x)`. -/
theorem abs_avg_inner_7310 (F : GrVertex ell V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (v : V) (φ : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F v x) φ| ≤ B) (w x : V) :
    |Probability.avg (fun t : V × V => fApprox2 ell F w t.1 * fApprox2 ell F x t.2
        * fApprox2 ell F (w + x) (t.1 + t.2))|
      ≤ B * (Real.sqrt (Probability.avg (fun y : V => fApprox2 ell F w y ^ 2))
          * Real.sqrt (Probability.avg (fun y : V => fApprox2 ell F x y ^ 2))) :=
  abs_avg_conv_three_le (fun y : V => fApprox2 ell F w y) (fun y : V => fApprox2 ell F x y)
    (fun y : V => fApprox2 ell F (w + x) y) hB0 (hB (w + x))

open Boolean
open Classical in
/-- **§7.3.10, complete** (errata E76).  The orbit §7.4.6's last case misses:

`|E_{w,x,y,z}[f_{≈2}(w,x)f_{≈2}(w,y)f_{≈2}(x,z)f_{≈2}(w+x, y+z)]| ≤ ‖ĝ‖_∞·‖f_{≈2}‖₂³`,

the same bound §7.3.9 gives. -/
theorem section7310 (F : GrVertex ell V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (w : V) (φ : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) φ| ≤ B) :
    |Probability.avg (fun q : V × (V × V × V) =>
        fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
          * fApprox2 ell F q.2.1 q.2.2.2
          * fApprox2 ell F (q.1 + q.2.1) (q.2.2.1 + q.2.2.2))|
      ≤ B * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)
        * Real.sqrt (Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) := by
  classical
  set N : ℝ := Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) with hNdef
  set P : V → ℝ := fun v => Probability.avg (fun y : V => fApprox2 ell F v y ^ 2) with hPdef
  have hP0 : ∀ v : V, 0 ≤ P v := by
    intro v
    rw [hPdef]
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hN0 : (0 : ℝ) ≤ N := by
    rw [hNdef]
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hPN : Probability.avg P = N := by
    rw [hPdef, hNdef, avg_avg_prod (fun v y : V => fApprox2 ell F v y ^ 2)]
  -- Regroup the four variables as `(w,x)` and `(y,z)`.
  set H : (V × (V × V × V)) → ℝ := fun q =>
    fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
      * fApprox2 ell F q.2.1 q.2.2.2
      * fApprox2 ell F (q.1 + q.2.1) (q.2.2.1 + q.2.2.2) with hHdef
  have hre : Probability.avg H
      = Probability.avg (fun s : V × V => Probability.avg (fun t : V × V =>
          fApprox2 ell F s.1 s.2 * (fApprox2 ell F s.1 t.1 * fApprox2 ell F s.2 t.2
            * fApprox2 ell F (s.1 + s.2) (t.1 + t.2)))) := by
    rw [avg_avg_prod (fun (s : V × V) (t : V × V) =>
      fApprox2 ell F s.1 s.2 * (fApprox2 ell F s.1 t.1 * fApprox2 ell F s.2 t.2
        * fApprox2 ell F (s.1 + s.2) (t.1 + t.2))),
      ← avg_equiv (pairQuadEquiv (W := V)) H]
    refine congrArg _ (funext fun p => ?_)
    show fApprox2 ell F p.1.1 p.1.2 * fApprox2 ell F p.1.1 p.2.1
        * fApprox2 ell F p.1.2 p.2.2
        * fApprox2 ell F (p.1.1 + p.1.2) (p.2.1 + p.2.2)
      = fApprox2 ell F p.1.1 p.1.2 * (fApprox2 ell F p.1.1 p.2.1
          * fApprox2 ell F p.1.2 p.2.2 * fApprox2 ell F (p.1.1 + p.1.2) (p.2.1 + p.2.2))
    ring
  -- The inner average, bounded for each `(w,x)`.
  have hstep : ∀ s : V × V,
      |Probability.avg (fun t : V × V =>
          fApprox2 ell F s.1 s.2 * (fApprox2 ell F s.1 t.1 * fApprox2 ell F s.2 t.2
            * fApprox2 ell F (s.1 + s.2) (t.1 + t.2)))|
        ≤ |fApprox2 ell F s.1 s.2| * (B * (Real.sqrt (P s.1) * Real.sqrt (P s.2))) := by
    intro s
    rw [avg_const_mul (fApprox2 ell F s.1 s.2), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_avg_inner_7310 F hB0 hB s.1 s.2
  rw [hHdef] at hre
  rw [hre]
  refine le_trans (abs_avg_le_avg_abs _) ?_
  refine le_trans (avg_le_avg hstep) ?_
  -- Cauchy–Schwarz over `(w,x)`.
  have hpull : Probability.avg (fun s : V × V =>
        |fApprox2 ell F s.1 s.2| * (B * (Real.sqrt (P s.1) * Real.sqrt (P s.2))))
      = B * Probability.avg (fun s : V × V =>
          |fApprox2 ell F s.1 s.2| * (Real.sqrt (P s.1) * Real.sqrt (P s.2))) := by
    rw [← avg_const_mul B (fun s : V × V =>
      |fApprox2 ell F s.1 s.2| * (Real.sqrt (P s.1) * Real.sqrt (P s.2)))]
    exact congrArg _ (funext fun s => by ring)
  rw [hpull]
  have hcs := avg_mul_sq_le (fun s : V × V => |fApprox2 ell F s.1 s.2|)
    (fun s : V × V => Real.sqrt (P s.1) * Real.sqrt (P s.2))
  have hsq1 : Probability.avg (fun s : V × V => |fApprox2 ell F s.1 s.2| ^ 2) = N := by
    rw [hNdef]
    exact congrArg _ (funext fun s => sq_abs _)
  have hsq2 : Probability.avg (fun s : V × V => (Real.sqrt (P s.1) * Real.sqrt (P s.2)) ^ 2)
      = N * N := by
    have hpt : ∀ s : V × V, (Real.sqrt (P s.1) * Real.sqrt (P s.2)) ^ 2 = P s.1 * P s.2 := by
      intro s
      rw [mul_pow, Real.sq_sqrt (hP0 s.1), Real.sq_sqrt (hP0 s.2)]
    rw [congrArg Probability.avg (funext hpt), avg_prod_sep P P, hPN]
  rw [hsq1, hsq2] at hcs
  have hS0 : (0 : ℝ) ≤ Probability.avg (fun s : V × V =>
      |fApprox2 ell F s.1 s.2| * (Real.sqrt (P s.1) * Real.sqrt (P s.2))) := by
    unfold Probability.avg
    refine div_nonneg (Finset.sum_nonneg fun s _ => ?_) (Nat.cast_nonneg _)
    positivity
  have hbound : Probability.avg (fun s : V × V =>
      |fApprox2 ell F s.1 s.2| * (Real.sqrt (P s.1) * Real.sqrt (P s.2)))
      ≤ N * Real.sqrt N := by
    have hA0 : (0 : ℝ) ≤ N * Real.sqrt N := mul_nonneg hN0 (Real.sqrt_nonneg _)
    have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0
    have hkey : (Probability.avg (fun s : V × V =>
        |fApprox2 ell F s.1 s.2| * (Real.sqrt (P s.1) * Real.sqrt (P s.2)))) ^ 2
        ≤ (N * Real.sqrt N) * (N * Real.sqrt N) := by
      calc (Probability.avg (fun s : V × V =>
            |fApprox2 ell F s.1 s.2| * (Real.sqrt (P s.1) * Real.sqrt (P s.2)))) ^ 2
          ≤ N * (N * N) := hcs
        _ = (N * Real.sqrt N) * (N * Real.sqrt N) := by
            rw [show (N * Real.sqrt N) * (N * Real.sqrt N)
              = N * N * (Real.sqrt N * Real.sqrt N) from by ring, hsqN]
            ring
    have := abs_le_of_sq_le_mul_self hA0 hkey
    exact le_trans (le_abs_self _) this
  calc B * Probability.avg (fun s : V × V =>
        |fApprox2 ell F s.1 s.2| * (Real.sqrt (P s.1) * Real.sqrt (P s.2)))
      ≤ B * (N * Real.sqrt N) := mul_le_mul_of_nonneg_left hbound hB0
    _ = B * N * Real.sqrt N := by ring

/-- **§7.3.10's canonical form, read off a shape** (errata E76).  A class whose four planes
are `Span{w,x}`, `Span{w,y}`, `Span{x,z}` and `Span{w+x, y+z}` has class average exactly the
quantity `section7310` bounds. -/
theorem avg_octoWeight_eq_section7310 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (w x y z : Fin d → F2)
    (hind : LinearIndependent F2 ![w, x, y, z])
    (h0 : Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2))
      = Submodule.span F2 ({w, x} : Set (Fin d → F2)))
    (h1 : Submodule.span F2 ({Mx 2, Mx 3} : Set (Fin d → F2))
      = Submodule.span F2 ({w, y} : Set (Fin d → F2)))
    (h2 : Submodule.span F2 ({Mx 4, Mx 5} : Set (Fin d → F2))
      = Submodule.span F2 ({x, z} : Set (Fin d → F2)))
    (h3 : Submodule.span F2 ({Mx 6, Mx 7} : Set (Fin d → F2))
      = Submodule.span F2 ({w + x, y + z} : Set (Fin d → F2))) :
    Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b)))
      = Probability.avg (fun q : V × (V × V × V) =>
          fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
            * fApprox2 ell F q.2.1 q.2.2.2
            * fApprox2 ell F (q.1 + q.2.1) (q.2.2.1 + q.2.2.2)) := by
  classical
  set h4 : (Fin 4 → V) → ℝ := fun v =>
    fApprox2 ell F (v 0) (v 1) * fApprox2 ell F (v 0) (v 2)
      * fApprox2 ell F (v 1) (v 3) * fApprox2 ell F (v 0 + v 1) (v 2 + v 3) with hh4
  have hpt : ∀ u : Fin d → V, octoWeight ell F (fun b => coordMap u (Mx b))
      = h4 (fun i => coordMap u (![w, x, y, z] i)) := by
    intro u
    have e0 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h0)
    have e1 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h1)
    have e2 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h2)
    have e3 := fApprox2_span_eq' F (span_pair_map_eq (coordMap u) h3)
    have l1 : coordMap u (w + x) = coordMap u w + coordMap u x := by rw [map_add]
    have l2 : coordMap u (y + z) = coordMap u y + coordMap u z := by rw [map_add]
    simp only [octoWeight, hh4]
    rw [e0, e1, e2, e3, l1, l2]
    rfl
  rw [congrArg Probability.avg (funext hpt), avg_comp_coordMap ![w, x, y, z] hind h4,
    ← avg_equiv (fin4Equiv' (W := V)) h4]
  rfl


omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **`[k i] ≤ 2^{i(k-i)+i}`.**  The Gaussian binomial is within a factor `2^i` of the
leading term `2^{i(k-i)}` — the true constant is `∏_{j≥1}(1-2^{-j})^{-1} < 3.47`, and `2^i`
covers it.  The normalization in equation (21) uses this to turn `[ℓ d]·2^{8d}` into
`2^{dℓ}·2^{20}`. -/
theorem gauss2_le_pow : ∀ k i : ℕ, gauss2 k i ≤ 2 ^ (i * (k - i) + i) := by
  intro k
  induction k with
  | zero =>
    intro i
    cases i with
    | zero => simp
    | succ j => rw [gauss2_zero_succ]; exact Nat.zero_le _
  | succ k ih =>
    intro i
    cases i with
    | zero => simp
    | succ j =>
      rw [gauss2_succ_succ]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · -- `j < k`: write `k = j + 1 + m` so no exponent involves subtraction.
        obtain ⟨m, rfl⟩ : ∃ m, k = j + 1 + m := ⟨k - j - 1, by omega⟩
        have h1 : gauss2 (j + 1 + m) (j + 1) ≤ 2 ^ ((j + 1) * m + (j + 1)) := by
          have h := ih (j + 1)
          rwa [show j + 1 + m - (j + 1) = m from by omega] at h
        have h2 : gauss2 (j + 1 + m) j ≤ 2 ^ (j * (m + 1) + j) := by
          have h := ih j
          rwa [show j + 1 + m - j = m + 1 from by omega] at h
        rw [show j + 1 + m - j = m + 1 from by omega,
          show (j + 1) * (j + 1 + m + 1 - (j + 1)) + (j + 1)
            = (j + 1) * (m + 1) + j + 1 from by
              rw [show j + 1 + m + 1 - (j + 1) = m + 1 from by omega]; ring]
        calc gauss2 (j + 1 + m) (j + 1) + 2 ^ (m + 1) * gauss2 (j + 1 + m) j
            ≤ 2 ^ ((j + 1) * m + (j + 1)) + 2 ^ (m + 1) * 2 ^ (j * (m + 1) + j) :=
              Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
          _ = 2 ^ ((j + 1) * m + (j + 1)) + 2 ^ ((j + 1) * (m + 1) + j) := by
              rw [← pow_add]
              congr 2
              ring
          _ ≤ 2 ^ ((j + 1) * (m + 1) + j) + 2 ^ ((j + 1) * (m + 1) + j) := by
              refine Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) ?_) _
              have hexp : (j + 1) * (m + 1) + j = (j + 1) * m + (j + 1) + j := by ring
              omega
          _ = 2 ^ ((j + 1) * (m + 1) + j + 1) := by
              rw [pow_succ]
              ring
      · -- `j ≥ k`: both Gaussian binomials on the right are degenerate.
        have hz : gauss2 k (j + 1) = 0 := gauss2_eq_zero_of_lt (by omega)
        have hkj : k - j = 0 := by omega
        rw [hz, hkj, pow_zero, one_mul, zero_add,
          show k + 1 - (j + 1) = 0 from by omega, mul_zero, zero_add]
        refine le_trans (ih j) ?_
        rw [hkj, mul_zero, zero_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **The Gaussian-binomial step of the normalization**: `[ℓ d]·2^{8d} ≤ 2^{dℓ}·2^{20}` for `d ≤ 8`.
The loss is `2^{9d-d²} ≤ 2^{20}`, maximal at `d = 4` and `d = 5`. -/
theorem gauss2_mul_pow_le (ell d : ℕ) (hd : d ≤ 8) :
    gauss2 ell d * 2 ^ (8 * d) ≤ 2 ^ (d * ell) * 2 ^ 20 := by
  rcases Nat.lt_or_ge ell d with h | h
  · rw [gauss2_eq_zero_of_lt h]
    simp
  · calc gauss2 ell d * 2 ^ (8 * d)
        ≤ 2 ^ (d * (ell - d) + d) * 2 ^ (8 * d) :=
          Nat.mul_le_mul_right _ (gauss2_le_pow ell d)
      _ = 2 ^ (d * (ell - d) + d + 8 * d) := by rw [← pow_add]
      _ ≤ 2 ^ (d * ell + 20) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          obtain ⟨m, rfl⟩ : ∃ m, ell = d + m := ⟨ell - d, by omega⟩
          simp only [Nat.add_sub_cancel_left]
          interval_cases d <;> omega
      _ = 2 ^ (d * ell) * 2 ^ 20 := by rw [pow_add]

open Boolean
open Classical in
/-- **The normalization, with the sum collapsed**.  A single bound
`2^{dℓ}·C d ≤ K` on the per-class averages gives

`|E_L[F_{≈2}[L]⁴]| ≤ 2^{14}·(K + 2^{8ℓ+8}B⁴/|V|)`.

The constant comes from `(2/6⁴)·9·2^{20} = 2^{20}/72 ≤ 2^{14}`, where the `2^{20}` is
`gauss2_mul_pow_le`'s `2^{9d-d²}` and the `9` counts the classes `d = 0, …, 8`. -/
theorem abs_avg_FApprox_two_pow_four_collapsed (hell : 2 < ell)
    (hlk : ell ≤ Module.finrank F2 V) (hkV : 2 ^ 9 ≤ Fintype.card V)
    (F : GrVertex ell V → ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y : V, |fApprox2 ell F x y| ≤ B)
    (C : ℕ → ℝ) (hC0 : ∀ d, 0 ≤ C d)
    (hC : ∀ d : ℕ, ∀ Mx : Fin 8 → Fin d → F2, IsShape Mx → OctoGood Mx →
      |Probability.avg (fun x : Fin d → V =>
        octoWeight ell F (fun b => coordMap x (Mx b)))| ≤ C d)
    {K : ℝ} (hK : ∀ d, d ≤ 8 → (2 : ℝ) ^ (d * ell) * C d ≤ K) :
    |Probability.avg (fun L : GrVertex ell V => FApprox ell F 2 L ^ 4)|
      ≤ (2 : ℝ) ^ (14 : ℕ)
        * (K + (2 : ℝ) ^ (8 * ell + 8) * B ^ 4 / (Fintype.card V : ℝ)) := by
  classical
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hK0 : 0 ≤ K := by
    refine le_trans ?_ (hK 0 (by norm_num))
    have := hC0 0
    positivity
  set E : ℝ := (2 : ℝ) ^ (8 * ell + 8) * B ^ 4 / (Fintype.card V : ℝ) with hEdef
  have hE0 : (0 : ℝ) ≤ E := by rw [hEdef]; positivity
  have hmain := abs_avg_FApprox_two_pow_four_le hell hlk hkV F hB0 hB C hC0 hC
  have hterm : ∀ d ∈ Finset.range 9,
      (gauss2 ell d : ℝ) * ((2 : ℝ) ^ d) ^ 8
          * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))
        ≤ (2 : ℝ) ^ (20 : ℕ) * (K + E) := by
    intro d hd
    have hd8 : d ≤ 8 := by
      have := Finset.mem_range.mp hd
      omega
    have hX0 : (0 : ℝ) ≤ C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ) := by
      have := hC0 d
      positivity
    have hg : (gauss2 ell d : ℝ) * ((2 : ℝ) ^ d) ^ 8
        ≤ (2 : ℝ) ^ (d * ell) * (2 : ℝ) ^ (20 : ℕ) := by
      have h := gauss2_mul_pow_le ell d hd8
      have hcast : ((gauss2 ell d : ℕ) : ℝ) * (2 : ℝ) ^ (8 * d)
          ≤ (2 : ℝ) ^ (d * ell) * (2 : ℝ) ^ (20 : ℕ) := by exact_mod_cast h
      have hrw : ((2 : ℝ) ^ d) ^ 8 = (2 : ℝ) ^ (8 * d) := by
        rw [← pow_mul]
        ring_nf
      rw [hrw]
      exact hcast
    have hsplit : (2 : ℝ) ^ (d * ell)
        * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ)) ≤ K + E := by
      have h1 : (2 : ℝ) ^ (d * ell) * C d ≤ K := hK d hd8
      have h2 : (2 : ℝ) ^ (d * ell)
          * ((2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ)) ≤ E := by
        rw [hEdef]
        have hexp : (2 : ℝ) ^ (d * ell) * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (8 * ell + 8) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by nlinarith [hd8, Nat.zero_le ell])
        have hEq : (2 : ℝ) ^ (d * ell) * ((2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))
            = ((2 : ℝ) ^ (d * ell) * (2 : ℝ) ^ d * B ^ 4) / (Fintype.card V : ℝ) := by
          ring
        rw [hEq]
        have hnum : (2 : ℝ) ^ (d * ell) * (2 : ℝ) ^ d * B ^ 4
            ≤ (2 : ℝ) ^ (8 * ell + 8) * B ^ 4 := by
          have hB4 : (0 : ℝ) ≤ B ^ 4 := by positivity
          nlinarith [hexp, hB4]
        exact div_le_div_of_nonneg_right hnum hVpos.le
      nlinarith [h1, h2]
    calc (gauss2 ell d : ℝ) * ((2 : ℝ) ^ d) ^ 8
          * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))
        ≤ ((2 : ℝ) ^ (d * ell) * (2 : ℝ) ^ (20 : ℕ))
            * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_right hg hX0
      _ = (2 : ℝ) ^ (20 : ℕ) * ((2 : ℝ) ^ (d * ell)
            * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (20 : ℕ) * (K + E) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
  refine le_trans hmain ?_
  have hsum : ∑ d ∈ Finset.range 9, (gauss2 ell d : ℝ) * ((2 : ℝ) ^ d) ^ 8
        * (C d + (2 : ℝ) ^ d * B ^ 4 / (Fintype.card V : ℝ))
      ≤ 9 * ((2 : ℝ) ^ (20 : ℕ) * (K + E)) := by
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hfin : (2 / 6 ^ 4 : ℝ) * (9 * ((2 : ℝ) ^ (20 : ℕ) * (K + E)))
      ≤ (2 : ℝ) ^ (14 : ℕ) * (K + E) := by
    have hKE : (0 : ℝ) ≤ K + E := by linarith
    nlinarith [hKE]
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by norm_num)) hfin

/-! ### §7.4.3 and §7.4.4: the Fourier dual of a class

Lemma 7.16 turns a class of total dimension `d` into a sum over the *characters* satisfying
`d` linear conditions — "total dimension `8-d` in the Fourier domain".  This is the step
§7.4.3 (`d = 5`) and §7.4.4 (`d = 6`) run on, landing on §7.3.6 and §7.3.5 respectively. -/

/-- The first index of each of Definition 7.12's four blocks. -/
def blockFst : Fin 4 → Fin 8 := ![0, 2, 4, 6]

/-- The second index of each of Definition 7.12's four blocks. -/
def blockSnd : Fin 4 → Fin 8 := ![1, 3, 5, 7]

/-- A block of a shape, as a linear map of the free tuple into `V × V`. -/
noncomputable def rowPairMap {d : ℕ} (Mx : Fin 8 → Fin d → F2) (i : Fin 4) :
    (Fin d → V) →ₗ[F2] (V × V) where
  toFun x := (coordMap x (Mx (blockFst i)), coordMap x (Mx (blockSnd i)))
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · exact coordMap_add_left x y _
    · exact coordMap_add_left x y _
  map_smul' r x := by
    refine Prod.ext ?_ ?_
    · exact coordMap_smul_left r x _
    · exact coordMap_smul_left r x _

open Boolean
open Classical in
/-- **Lemma 7.16 applied to a class**.  The class average is the sum, over the
four-tuples of characters whose pullbacks cancel, of the product of the `f̂_{≈2}`. -/
theorem avg_octoWeight_eq_fourier_sum {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      = ∑ Θ ∈ Finset.univ.filter (fun Θ : Fin 4 → ((V × V) →ₗ[F2] F2) =>
          ∑ i, (Θ i).comp (rowPairMap Mx i) = 0),
          ∏ i, fourierCoeff (fun p : V × V => fApprox2 ell F p.1 p.2) (Θ i) := by
  classical
  have h := lemma716 (D := Fin d → V) (E := V × V) (rowPairMap Mx)
    (fun p : V × V => fApprox2 ell F p.1 p.2)
  rw [← h]
  refine congrArg _ (funext fun x => ?_)
  rw [Fin.prod_univ_four]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- `coordMap` on a standard-basis tuple. -/
theorem coordMap_pi_single {d : ℕ} (a : Fin d) (v : V) (c : Fin d → F2) :
    coordMap (Pi.single a v) c = c a • v := by
  classical
  rw [coordMap_apply, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

omit [Fintype V] [DecidableEq V] in
/-- Lemma 7.16's constraint, evaluated at a standard-basis tuple: the `a`-th of the `d`
linear conditions on the eight characters. -/
theorem sum_comp_rowPairMap_single {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (φ ψ : Fin 4 → (V →ₗ[F2] F2)) (a : Fin d) (v : V) :
    (∑ i : Fin 4, (pairFunctional (φ i) (ψ i)).comp (rowPairMap Mx i)) (Pi.single a v)
      = (∑ i : Fin 4, (Mx (blockFst i) a • φ i + Mx (blockSnd i) a • ψ i)) v := by
  classical
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show φ i (coordMap (Pi.single a v) (Mx (blockFst i)))
      + ψ i (coordMap (Pi.single a v) (Mx (blockSnd i)))
    = (Mx (blockFst i) a • φ i + Mx (blockSnd i) a • ψ i) v
  rw [coordMap_pi_single, coordMap_pi_single, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]

omit [Fintype V] [DecidableEq V] in
/-- **Lemma 7.16's constraint, made concrete**.  The four characters satisfy
`∑ᵢ Θᵢ ∘ Tᵢ = 0` exactly when, for each of the shape's `d` columns `a`,
`∑_{b<8} M[b,a]·S_b = 0` — the `d` linear conditions the paper counts. -/
theorem sum_comp_rowPairMap_eq_zero_iff {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (φ ψ : Fin 4 → (V →ₗ[F2] F2)) :
    (∑ i : Fin 4, (pairFunctional (φ i) (ψ i)).comp (rowPairMap Mx i)) = 0
      ↔ ∀ a : Fin d,
          (∑ i : Fin 4, (Mx (blockFst i) a • φ i + Mx (blockSnd i) a • ψ i)) = 0 := by
  classical
  constructor
  · intro h a
    refine LinearMap.ext fun v => ?_
    rw [← sum_comp_rowPairMap_single Mx φ ψ a v, h, LinearMap.zero_apply,
      LinearMap.zero_apply]
  · intro h
    refine LinearMap.ext fun x => ?_
    have hx : x = ∑ a : Fin d, Pi.single a (x a) := (Finset.univ_sum_single x).symm
    calc (∑ i : Fin 4, (pairFunctional (φ i) (ψ i)).comp (rowPairMap Mx i)) x
        = ∑ a : Fin d, (∑ i : Fin 4,
            (pairFunctional (φ i) (ψ i)).comp (rowPairMap Mx i)) (Pi.single a (x a)) := by
          conv_lhs => rw [hx]
          rw [map_sum]
      _ = ∑ a : Fin d, (0 : F2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sum_comp_rowPairMap_single Mx φ ψ a (x a), h a, LinearMap.zero_apply]
      _ = (0 : (Fin d → V) →ₗ[F2] F2) x := by
          rw [Finset.sum_const, smul_zero, LinearMap.zero_apply]

/-- **The degenerate Fourier coefficients vanish** (Claim 7.3).  `f̂_{≈2}(φ, ψ) = 0`
whenever `ψ = 0`, `φ = 0` or `φ = ψ` — which is what prunes the Fourier sums of §7.4.3 and
§7.4.4 ("essentially `0` if something of the form `f̂_{≈2}(S₁, S₁)`"). -/
theorem fourierCoeff2_eq_zero_of_degenerate (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) {φ ψ : V →ₗ[F2] F2}
    (h : ψ = 0 ∨ φ = 0 ∨ φ = ψ) :
    fourierCoeff2 (fApprox2 ell F) φ ψ = 0 := by
  classical
  obtain ⟨hzero, hshift, hsymm⟩ := claim73 (V := V) (ell := ell) hell hk F
  rcases h with rfl | h | rfl
  · exact hzero φ
  · subst h
    rw [hsymm, hzero]
  · rw [hshift φ φ, add_self_eq_zero_mod2, hzero]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **A tuple is its coordinate map.**  `(W^n) ≃ Hom(F₂^n, W)` — the first step of §7.4.3 and
§7.4.4's reindexing, which rewrites Lemma 7.16's constraint `∀ a, ∑_b M[b,a]·S_b = 0` as
"the shape's column space lies in the kernel of `Ŝ`". -/
def coordMapEquiv {n : ℕ} {W : Type*} [AddCommGroup W] [Module F2 W] :
    (Fin n → W) ≃ ((Fin n → F2) →ₗ[F2] W) where
  toFun x := coordMap x
  invFun T := fun b => T (Pi.single b 1)
  left_inv x := by
    funext b
    exact coordMap_single x b
  right_inv T := by
    refine LinearMap.ext fun c => ?_
    rw [coordMap_apply]
    have h : ∀ b : Fin n, c b • T (Pi.single b 1) = T (c b • Pi.single b 1) :=
      fun b => (map_smul T (c b) _).symm
    rw [Finset.sum_congr rfl (fun b _ => h b), ← map_sum, eq_sum_single]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `coordMapEquiv` is `coordMap` packaged as a linear equivalence. -/
theorem coordMapEquiv_apply {n : ℕ} {W : Type*} [AddCommGroup W] [Module F2 W]
    (x : Fin n → W) : (coordMapEquiv x : (Fin n → F2) →ₗ[F2] W) = coordMap x := rfl

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- A sum over the eight rows is a sum over the four blocks. -/
theorem sum_eight_eq_sum_blocks {A : Type*} [AddCommMonoid A] (f : Fin 8 → A) :
    ∑ b : Fin 8, f b = ∑ i : Fin 4, (f (blockFst i) + f (blockSnd i)) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_four]
  show f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
    = (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7)
  abel

omit [Fintype V] [DecidableEq V] in
/-- **Lemma 7.16's constraint as a kernel condition.**  The eight characters solve the
system exactly when the shape's *column* space lies in the kernel of their coordinate map —
so the solution set is `Hom(F₂⁸ ⧸ C, V*)`, of dimension `8 - d`. -/
theorem sum_smul_eq_zero_iff_span_le_ker {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (S : Fin 8 → (V →ₗ[F2] F2)) :
    (∀ a : Fin d, ∑ b : Fin 8, Mx b a • S b = 0)
      ↔ Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))
          ≤ LinearMap.ker (coordMap S) := by
  classical
  constructor
  · intro h
    rw [Submodule.span_le]
    rintro c ⟨a, rfl⟩
    show coordMap S (fun b : Fin 8 => Mx b a) = 0
    rw [coordMap_apply]
    exact h a
  · intro h a
    have hmem : (fun b : Fin 8 => Mx b a)
        ∈ Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a))) :=
      Submodule.subset_span ⟨a, rfl⟩
    have := h hmem
    rw [LinearMap.mem_ker, coordMap_apply] at this
    exact this

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The standard pairing on `F₂^d`, at a standard basis vector. -/
theorem dotF2_single {d : ℕ} (a : Fin d) (v : Fin d → F2) :
    ∑ c : Fin d, (Pi.single a (1 : F2) : Fin d → F2) c * v c = v a := by
  classical
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The column map of a shape.**  `v ↦ (⟪M b, v⟫)_b` sends the `a`-th standard basis
vector to the `a`-th column, so its range is the column space. -/
noncomputable def colLinMap {d : ℕ} (Mx : Fin 8 → Fin d → F2) :
    (Fin d → F2) →ₗ[F2] (Fin 8 → F2) where
  toFun v := fun b => ∑ a : Fin d, Mx b a * v a
  map_add' v w := by
    funext b
    show ∑ a : Fin d, Mx b a * (v a + w a)
      = (∑ a : Fin d, Mx b a * v a) + (∑ a : Fin d, Mx b a * w a)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  map_smul' r v := by
    funext b
    show ∑ a : Fin d, Mx b a * (r * v a) = r * ∑ a : Fin d, Mx b a * v a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Applying the column map to a standard basis vector reads off a column of the shape. -/
theorem colLinMap_single {d : ℕ} (Mx : Fin 8 → Fin d → F2) (a : Fin d) :
    colLinMap Mx (Pi.single a 1) = fun b : Fin 8 => Mx b a := by
  funext b
  show ∑ c : Fin d, Mx b c * (Pi.single a (1 : F2) : Fin d → F2) c = Mx b a
  rw [Finset.sum_congr rfl (fun c _ => mul_comm (Mx b c) _), dotF2_single]

/-- The pairing against a fixed vector, as a functional on `F₂^d`. -/
noncomputable def dotFunctional {d : ℕ} (v : Fin d → F2) :
    (Fin d → F2) →ₗ[F2] F2 where
  toFun x := ∑ a : Fin d, x a * v a
  map_add' x y := by
    show ∑ a : Fin d, (x a + y a) * v a
      = (∑ a : Fin d, x a * v a) + (∑ a : Fin d, y a * v a)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  map_smul' r x := by
    show ∑ a : Fin d, (r * x a) * v a = r * ∑ a : Fin d, x a * v a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **A shape's column map is injective.**  Its kernel is the orthogonal complement of the
row space, and the rows of a rank-`d` shape span `F₂^d`. -/
theorem colLinMap_injective {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (hspan : Submodule.span F2 (Set.range Mx) = ⊤) :
    Function.Injective (colLinMap Mx) := by
  classical
  rw [← LinearMap.ker_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have hzero : ∀ b : Fin 8, ∑ a : Fin d, Mx b a * v a = 0 := by
    intro b
    exact congrFun (LinearMap.mem_ker.mp hv) b
  have hker : Submodule.span F2 (Set.range Mx) ≤ LinearMap.ker (dotFunctional v) := by
    rw [Submodule.span_le]
    rintro x ⟨b, rfl⟩
    exact hzero b
  rw [hspan, top_le_iff] at hker
  funext a
  have hmem : (Pi.single a (1 : F2) : Fin d → F2) ∈ LinearMap.ker (dotFunctional v) := by
    rw [hker]
    trivial
  have h : ∑ c : Fin d, (Pi.single a (1 : F2) : Fin d → F2) c * v c = 0 :=
    LinearMap.mem_ker.mp hmem
  show v a = 0
  rw [← dotF2_single a v]
  exact h

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **Column rank equals row rank, for a shape.**  The column space of a rank-`d` shape has
dimension `d`; this is what makes Lemma 7.16's solution space `(8-d)`-dimensional. -/
theorem finrank_colSpan {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (hspan : Submodule.span F2 (Set.range Mx) = ⊤) :
    Module.finrank F2
      (Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))) = d := by
  classical
  have hsp : Submodule.span F2 (Set.range (fun a : Fin d =>
      (Pi.single a (1 : F2) : Fin d → F2))) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun c => ?_
    rw [← eq_sum_single c]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hrange : LinearMap.range (colLinMap Mx)
      = Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a))) := by
    rw [LinearMap.range_eq_map, ← hsp, Submodule.map_span, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext fun a => colLinMap_single Mx a)
  rw [← hrange, LinearMap.finrank_range_of_inj (colLinMap_injective Mx hspan)]
  simp

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **Lemma 7.16's solution space has dimension `8-d`.**  The eight characters solving the
system are the maps out of `F₂⁸ ⧸ C`, and `C` — the shape's column space — has dimension
`d`. -/
theorem finrank_quotient_colSpan {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (hspan : Submodule.span F2 (Set.range Mx) = ⊤) :
    Module.finrank F2 ((Fin 8 → F2) ⧸
      Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a))))
      = 8 - d := by
  classical
  have h := Submodule.finrank_quotient_add_finrank
    (Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a))))
  rw [finrank_colSpan Mx hspan] at h
  have h8 : Module.finrank F2 (Fin 8 → F2) = 8 := by
    simp
  omega

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **Lemma 7.16's solutions factor through the quotient.**  Eight characters solving
`∀ a, ∑_b M[b,a]·S_b = 0` come from a linear map out of `F₂⁸ ⧸ C`. -/
theorem exists_liftQ_of_sol {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (S : Fin 8 → (V →ₗ[F2] F2))
    (hS : ∀ a : Fin d, ∑ b : Fin 8, Mx b a • S b = 0) :
    ∃ T : ((Fin 8 → F2) ⧸ Submodule.span F2
        (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))) →ₗ[F2] (V →ₗ[F2] F2),
      ∀ b : Fin 8, S b
        = T (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) := by
  classical
  have hker : Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))
      ≤ LinearMap.ker (coordMap S) :=
    (sum_smul_eq_zero_iff_span_le_ker Mx S).mp hS
  refine ⟨Submodule.liftQ _ (coordMap S) hker, fun b => ?_⟩
  rw [Submodule.liftQ_apply]
  exact (coordMap_single S b).symm

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **Conversely, every map out of the quotient solves the system.** -/
theorem sol_of_liftQ {d : ℕ} (Mx : Fin 8 → Fin d → F2)
    (T : ((Fin 8 → F2) ⧸ Submodule.span F2
        (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))) →ₗ[F2] (V →ₗ[F2] F2))
    (a : Fin d) :
    ∑ b : Fin 8, Mx b a
        • T (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) = 0 := by
  classical
  have hstep : ∀ b : Fin 8,
      Mx b a • T (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2))
        = T (Submodule.Quotient.mk (Mx b a • (Pi.single b (1 : F2) : Fin 8 → F2))) := by
    intro b
    rw [Submodule.Quotient.mk_smul, map_smul]
  rw [Finset.sum_congr rfl (fun b _ => hstep b), ← map_sum]
  have hsum : ∑ b : Fin 8,
      (Submodule.Quotient.mk (Mx b a • (Pi.single b (1 : F2) : Fin 8 → F2))
        : (Fin 8 → F2) ⧸ Submodule.span F2
          (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a))))
      = Submodule.Quotient.mk (fun b : Fin 8 => Mx b a) := by
    have hmk : ∀ x : Fin 8 → F2,
        (Submodule.Quotient.mk x : (Fin 8 → F2) ⧸ Submodule.span F2
            (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a))))
          = (Submodule.span F2
            (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))).mkQ x := fun _ => rfl
    simp only [hmk]
    rw [← map_sum]
    congr 1
    exact eq_sum_single (fun b : Fin 8 => Mx b a)
  rw [hsum]
  have hmem : (fun b : Fin 8 => Mx b a)
      ∈ Submodule.span F2 (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a))) :=
    Submodule.subset_span ⟨a, rfl⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **Lemma 7.16's solution set, fully parameterized**.  Fixing a basis `bQ` of
`F₂⁸ ⧸ C`, the eight characters solving `∀ a, ∑_b M[b,a]·S_b = 0` are exactly

`S_b = ∑_j α_{bj} · A_j`,   `α_b := bQ.repr (mk (Pi.single b 1))`,

for a free `(8-d)`-tuple `A` of characters.  This is the reindexing §7.4.3 and §7.4.4 run
on: for `d = 6` the tuple has length `2`, and each block's pair `(α_{2i}, α_{2i+1})` is
either degenerate — killing the term by `fourierCoeff2_eq_zero_of_degenerate` — or an ordered
basis of `F₂²`, in which case Claim 7.3's `GL₂(F₂)`-invariance makes every factor
`f̂_{≈2}(A₁, A₂)`. -/
theorem sol_iff_exists_param {d r : ℕ} (Mx : Fin 8 → Fin d → F2)
    (bQ : Module.Basis (Fin r) F2 ((Fin 8 → F2) ⧸ Submodule.span F2
      (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))))
    (S : Fin 8 → (V →ₗ[F2] F2)) :
    (∀ a : Fin d, ∑ b : Fin 8, Mx b a • S b = 0)
      ↔ ∃ A : Fin r → (V →ₗ[F2] F2), ∀ b : Fin 8,
          S b = ∑ j : Fin r,
            (bQ.repr (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) j) • A j := by
  classical
  constructor
  · intro hS
    obtain ⟨T, hT⟩ := exists_liftQ_of_sol Mx S hS
    refine ⟨fun j => T (bQ j), fun b => ?_⟩
    rw [hT b]
    conv_lhs => rw [← bQ.sum_repr
      (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul T _ _
  · rintro ⟨A, hA⟩ a
    have hT : ∀ b : Fin 8, S b
        = (Module.Basis.constr bQ F2 A)
          (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) := by
      intro b
      rw [hA b, Module.Basis.constr_apply_fintype]
      rfl
    rw [Finset.sum_congr rfl (fun b _ => by rw [hT b] :
      ∀ b ∈ (Finset.univ : Finset (Fin 8)), Mx b a • S b
        = Mx b a • (Module.Basis.constr bQ F2 A)
            (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)))]
    exact sol_of_liftQ Mx (Module.Basis.constr bQ F2 A) a

open Boolean
omit [Fintype V] [DecidableEq V] in
open Classical in
/-- **The parameterization of `sol_iff_exists_param` is unique.**  The classes of the eight
standard basis vectors span `F₂⁸ ⧸ C`, so a map out of the quotient — hence the free tuple
`A` — is determined by the eight characters it produces. -/
theorem param_injective {d r : ℕ} (Mx : Fin 8 → Fin d → F2)
    (bQ : Module.Basis (Fin r) F2 ((Fin 8 → F2) ⧸ Submodule.span F2
      (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))))
    {A A' : Fin r → (V →ₗ[F2] F2)}
    (h : ∀ b : Fin 8,
      (∑ j : Fin r,
        (bQ.repr (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) j) • A j)
      = ∑ j : Fin r,
        (bQ.repr (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) j) • A' j) :
    A = A' := by
  classical
  -- The classes of the standard basis vectors span the quotient.
  have hsp : Submodule.span F2 (Set.range (fun a : Fin 8 =>
      (Pi.single a (1 : F2) : Fin 8 → F2))) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun c => ?_
    rw [← eq_sum_single c]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hspQ : Submodule.span F2 (Set.range (fun b : Fin 8 =>
      (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)
        : (Fin 8 → F2) ⧸ Submodule.span F2
          (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))))) = ⊤ := by
    have hmap : Submodule.map (Submodule.span F2
        (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))).mkQ
        (Submodule.span F2 (Set.range (fun a : Fin 8 =>
          (Pi.single a (1 : F2) : Fin 8 → F2)))) = ⊤ := by
      rw [hsp, Submodule.map_top, LinearMap.range_eq_top]
      exact Submodule.mkQ_surjective _
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  -- Two `constr`s agreeing on that spanning set are equal.
  have hTeq : Module.Basis.constr bQ F2 A = Module.Basis.constr bQ F2 A' := by
    refine LinearMap.ext_on hspQ ?_
    rintro x ⟨b, rfl⟩
    rw [Module.Basis.constr_apply_fintype, Module.Basis.constr_apply_fintype]
    simp only [Module.Basis.equivFun_apply]
    exact h b
  have := (Module.Basis.constr bQ (S := F2) (M' := (V →ₗ[F2] F2))).injective hTeq
  exact this

/-- **The eight characters of a class.**  `(V × V)*`-valued four-tuples are `V*`-valued
eight-tuples, block by block.  This matches the index of `avg_octoWeight_eq_fourier_sum`
with that of `sol_iff_exists_param`. -/
def blockDualEquiv : (Fin 8 → (V →ₗ[F2] F2)) ≃ (Fin 4 → ((V × V) →ₗ[F2] F2)) where
  toFun S := fun i => pairFunctional (S (blockFst i)) (S (blockSnd i))
  invFun Θ := ![(Θ 0).comp (LinearMap.inl F2 V V), (Θ 0).comp (LinearMap.inr F2 V V),
    (Θ 1).comp (LinearMap.inl F2 V V), (Θ 1).comp (LinearMap.inr F2 V V),
    (Θ 2).comp (LinearMap.inl F2 V V), (Θ 2).comp (LinearMap.inr F2 V V),
    (Θ 3).comp (LinearMap.inl F2 V V), (Θ 3).comp (LinearMap.inr F2 V V)]
  left_inv S := by
    have h : ∀ i : Fin 4,
        ((pairFunctional (S (blockFst i)) (S (blockSnd i))).comp (LinearMap.inl F2 V V)
            = S (blockFst i))
          ∧ ((pairFunctional (S (blockFst i)) (S (blockSnd i))).comp (LinearMap.inr F2 V V)
            = S (blockSnd i)) := by
      intro i
      have hp := pairDualEquiv.left_inv (S (blockFst i), S (blockSnd i))
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    funext b
    fin_cases b
    exacts [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2, (h 3).1, (h 3).2]
  right_inv Θ := by
    funext i
    fin_cases i
    exacts [pairDualEquiv.right_inv (Θ 0), pairDualEquiv.right_inv (Θ 1),
      pairDualEquiv.right_inv (Θ 2), pairDualEquiv.right_inv (Θ 3)]

omit [Fintype V] [DecidableEq V] in
/-- Block `i` of the dual reindexing is the pair functional on that block's two rows. -/
theorem blockDualEquiv_apply (S : Fin 8 → (V →ₗ[F2] F2)) (i : Fin 4) :
    blockDualEquiv S i = pairFunctional (S (blockFst i)) (S (blockSnd i)) := rfl

open Boolean
open Classical in
/-- **Lemma 7.16 applied to a class, in eight characters**.  The Fourier dual of a
class, indexed by the eight characters satisfying the shape's `d` column conditions. -/
theorem avg_octoWeight_eq_fourier_sum_eight {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      = ∑ S ∈ Finset.univ.filter (fun S : Fin 8 → (V →ₗ[F2] F2) =>
          ∀ a : Fin d, ∑ b : Fin 8, Mx b a • S b = 0),
          ∏ i : Fin 4,
            fourierCoeff2 (fApprox2 ell F) (S (blockFst i)) (S (blockSnd i)) := by
  classical
  rw [avg_octoWeight_eq_fourier_sum ell F Mx, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp (blockDualEquiv (V := V))
      (fun Θ : Fin 4 → ((V × V) →ₗ[F2] F2) =>
        if ∑ i, (Θ i).comp (rowPairMap Mx i) = 0 then
          ∏ i, fourierCoeff (fun p : V × V => fApprox2 ell F p.1 p.2) (Θ i) else 0)]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcond : (∑ i, ((blockDualEquiv (V := V) S) i).comp (rowPairMap Mx i) = 0)
      ↔ (∀ a : Fin d, ∑ b : Fin 8, Mx b a • S b = 0) := by
    simp only [blockDualEquiv_apply]
    rw [sum_comp_rowPairMap_eq_zero_iff Mx (fun i => S (blockFst i))
      (fun i => S (blockSnd i))]
    constructor
    · intro h a
      rw [sum_eight_eq_sum_blocks (fun b : Fin 8 => Mx b a • S b)]
      exact h a
    · intro h a
      rw [← sum_eight_eq_sum_blocks (fun b : Fin 8 => Mx b a • S b)]
      exact h a
  have hprod : ∏ i : Fin 4,
        fourierCoeff (fun p : V × V => fApprox2 ell F p.1 p.2)
          ((blockDualEquiv (V := V) S) i)
      = ∏ i : Fin 4,
        fourierCoeff2 (fApprox2 ell F) (S (blockFst i)) (S (blockSnd i)) :=
    Finset.prod_congr rfl fun i _ =>
      (fourierCoeff2_eq_fourierCoeff (fApprox2 ell F) (S (blockFst i)) (S (blockSnd i))).symm
  by_cases hc : ∀ a : Fin d, ∑ b : Fin 8, Mx b a • S b = 0
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hprod]
  · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Reindexing Lemma 7.16's sum by the free characters.**  A sum over the solution set is a
sum over `(V*)^{8-d}`. -/
theorem sum_sol_eq_sum_param {d r : ℕ} (Mx : Fin 8 → Fin d → F2)
    (bQ : Module.Basis (Fin r) F2 ((Fin 8 → F2) ⧸ Submodule.span F2
      (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))))
    (g : (Fin 8 → (V →ₗ[F2] F2)) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Fin 8 → (V →ₗ[F2] F2) =>
        ∀ a : Fin d, ∑ b : Fin 8, Mx b a • S b = 0), g S
      = ∑ A : Fin r → (V →ₗ[F2] F2),
          g (fun b => ∑ j : Fin r,
            (bQ.repr (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) j)
              • A j) := by
  classical
  refine (Finset.sum_bij (fun (A : Fin r → (V →ₗ[F2] F2)) _ => (fun b : Fin 8 =>
      ∑ j : Fin r,
        (bQ.repr (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) j) • A j))
    (fun A _ => ?_) (fun A₁ _ A₂ _ h => ?_) (fun S hS => ?_) (fun A _ => rfl)).symm
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (sol_iff_exists_param Mx bQ _).mpr ⟨A, fun b => rfl⟩⟩
  · exact param_injective Mx bQ (fun b => congrFun h b)
  · obtain ⟨A, hA⟩ := (sol_iff_exists_param Mx bQ S).mp (Finset.mem_filter.mp hS).2
    exact ⟨A, Finset.mem_univ _, (funext fun b => (hA b).symm)⟩

/-- Claim 7.3's symmetry, as a named lemma. -/
theorem fourierCoeff2_symm (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (φ ψ : V →ₗ[F2] F2) :
    fourierCoeff2 (fApprox2 ell F) φ ψ = fourierCoeff2 (fApprox2 ell F) ψ φ :=
  (claim73 (V := V) (ell := ell) hell hk F).2.2 φ ψ

/-- Claim 7.3's shift, as a named lemma. -/
theorem fourierCoeff2_shift (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (φ ψ : V →ₗ[F2] F2) :
    fourierCoeff2 (fApprox2 ell F) φ ψ = fourierCoeff2 (fApprox2 ell F) φ (φ + ψ) :=
  (claim73 (V := V) (ell := ell) hell hk F).2.1 φ ψ

/-- **`f̂_{≈2}` is `GL₂(F₂)`-invariant** (Claim 7.3).  All six ordered bases of the
plane `{A, B, A+B}` give the same coefficient — the step that collapses the four factors of
§7.4.4's Fourier sum to `f̂_{≈2}(A, B)⁴`. -/
theorem fourierCoeff2_basis_pair (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (A B : V →ₗ[F2] F2) :
    fourierCoeff2 (fApprox2 ell F) B A = fourierCoeff2 (fApprox2 ell F) A B
    ∧ fourierCoeff2 (fApprox2 ell F) A (A + B) = fourierCoeff2 (fApprox2 ell F) A B
    ∧ fourierCoeff2 (fApprox2 ell F) (A + B) A = fourierCoeff2 (fApprox2 ell F) A B
    ∧ fourierCoeff2 (fApprox2 ell F) B (A + B) = fourierCoeff2 (fApprox2 ell F) A B
    ∧ fourierCoeff2 (fApprox2 ell F) (A + B) B = fourierCoeff2 (fApprox2 ell F) A B := by
  have hs := fourierCoeff2_symm hell hk F
  have hf := fourierCoeff2_shift hell hk F
  have h1 : fourierCoeff2 (fApprox2 ell F) B A = fourierCoeff2 (fApprox2 ell F) A B :=
    (hs A B).symm
  have h2 : fourierCoeff2 (fApprox2 ell F) A (A + B) = fourierCoeff2 (fApprox2 ell F) A B :=
    (hf A B).symm
  have h3 : fourierCoeff2 (fApprox2 ell F) (A + B) A = fourierCoeff2 (fApprox2 ell F) A B := by
    rw [hs (A + B) A, h2]
  have h4 : fourierCoeff2 (fApprox2 ell F) B (A + B) = fourierCoeff2 (fApprox2 ell F) A B := by
    have hBA : B + (B + A) = A := by
      rw [← add_assoc, add_self_eq_zero_mod2, zero_add]
    have := hf B A
    rw [show B + A = A + B from add_comm B A] at this
    rw [← this, h1]
  have h5 : fourierCoeff2 (fApprox2 ell F) (A + B) B = fourierCoeff2 (fApprox2 ell F) A B := by
    rw [hs (A + B) B, h4]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **A non-degenerate block of §7.4.4's Fourier sum contributes `f̂_{≈2}(A₀, A₁)`.**  Two
distinct nonzero elements of `F₂²` are an ordered basis, and `fourierCoeff2_basis_pair` says
all six give the same coefficient. -/
theorem fourierCoeff2_param_basis (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (A : Fin 2 → (V →ₗ[F2] F2)) {c e : Fin 2 → F2}
    (hc : c ≠ 0) (he : e ≠ 0) (hce : c ≠ e) :
    fourierCoeff2 (fApprox2 ell F) (∑ j : Fin 2, c j • A j) (∑ j : Fin 2, e j • A j)
      = fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := fourierCoeff2_basis_pair hell hk F (A 0) (A 1)
  have e10 : ∑ j : Fin 2, (![1, 0] : Fin 2 → F2) j • A j = A 0 := by
    rw [Fin.sum_univ_two]
    simp
  have e01 : ∑ j : Fin 2, (![0, 1] : Fin 2 → F2) j • A j = A 1 := by
    rw [Fin.sum_univ_two]
    simp
  have e11 : ∑ j : Fin 2, (![1, 1] : Fin 2 → F2) j • A j = A 0 + A 1 := by
    rw [Fin.sum_univ_two]
    simp
  have hval : ∀ c : Fin 2 → F2,
      c = 0 ∨ c = ![1, 0] ∨ c = ![0, 1] ∨ c = ![1, 1] := by decide
  rcases hval c with rfl | rfl | rfl | rfl <;> rcases hval e with rfl | rfl | rfl | rfl
  · exact absurd rfl hc
  · exact absurd rfl hc
  · exact absurd rfl hc
  · exact absurd rfl hc
  · exact absurd rfl he
  · exact absurd rfl hce
  · rw [e10, e01]
  · rw [e10, e11]; exact h2
  · exact absurd rfl he
  · rw [e01, e10]; exact h1
  · exact absurd rfl hce
  · rw [e01, e11]; exact h4
  · exact absurd rfl he
  · rw [e11, e10]; exact h3
  · rw [e11, e01]; exact h5
  · exact absurd rfl hce

/-- **A degenerate block contributes `0`.** -/
theorem fourierCoeff2_param_degenerate (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ)
    (A : Fin 2 → (V →ₗ[F2] F2)) {c e : Fin 2 → F2} (h : c = 0 ∨ e = 0 ∨ c = e) :
    fourierCoeff2 (fApprox2 ell F) (∑ j : Fin 2, c j • A j)
      (∑ j : Fin 2, e j • A j) = 0 := by
  classical
  refine fourierCoeff2_eq_zero_of_degenerate hell hk F ?_
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr rfl)

open Boolean
open Classical in
/-- **TR17-094 §7.4.4, complete**.  Total dimension `6`: Lemma 7.16's duality makes
the class a sum over two free characters, each block contributes `f̂_{≈2}(A₀, A₁)` (or the
whole sum vanishes), so the class is `∑_{φ,ψ} f̂_{≈2}(φ,ψ)⁴` — §7.3.5's quantity. -/
theorem avg_octoWeight_dim_six (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin 6 → F2)
    (hspan : Submodule.span F2 (Set.range Mx) = ⊤)
    {B : ℝ}
    (hB : ∀ φ₁ φ₂ : V →ₗ[F2] F2, |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂| ≤ B) :
    |Probability.avg (fun x : Fin 6 → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ B ^ 2 * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  have hQ : Module.finrank F2 ((Fin 8 → F2) ⧸ Submodule.span F2
      (Set.range (fun a : Fin 6 => (fun b : Fin 8 => Mx b a)))) = 2 := by
    rw [finrank_quotient_colSpan Mx hspan]
  set bQ := Module.finBasisOfFinrankEq F2 ((Fin 8 → F2) ⧸ Submodule.span F2
    (Set.range (fun a : Fin 6 => (fun b : Fin 8 => Mx b a)))) hQ with hbQ
  set α : Fin 8 → (Fin 2 → F2) := fun b =>
    bQ.repr (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) with hα
  rw [avg_octoWeight_eq_fourier_sum_eight ell F Mx,
    sum_sol_eq_sum_param Mx bQ (fun S => ∏ i : Fin 4,
      fourierCoeff2 (fApprox2 ell F) (S (blockFst i)) (S (blockSnd i)))]
  by_cases hdeg : ∃ i : Fin 4,
      α (blockFst i) = 0 ∨ α (blockSnd i) = 0 ∨ α (blockFst i) = α (blockSnd i)
  · -- Some block is degenerate: every term has a zero factor.
    obtain ⟨i, hi⟩ := hdeg
    have hz : ∀ A : Fin 2 → (V →ₗ[F2] F2),
        (∏ i : Fin 4, fourierCoeff2 (fApprox2 ell F)
          (∑ j : Fin 2, α (blockFst i) j • A j)
          (∑ j : Fin 2, α (blockSnd i) j • A j)) = 0 := by
      intro A
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact fourierCoeff2_param_degenerate hell hk F A hi
    rw [Finset.sum_congr rfl (fun A _ => hz A), Finset.sum_const_zero, abs_zero]
    have := sum_fourier2_pow_four_le (fApprox2 ell F) hB
    have hnn : (0 : ℝ) ≤ ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2,
        fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 4 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · -- Every block is an ordered basis: the product is `f̂_{≈2}(A₀, A₁)⁴`.
    push Not at hdeg
    have hprod : ∀ A : Fin 2 → (V →ₗ[F2] F2),
        (∏ i : Fin 4, fourierCoeff2 (fApprox2 ell F)
          (∑ j : Fin 2, α (blockFst i) j • A j)
          (∑ j : Fin 2, α (blockSnd i) j • A j))
        = fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 4 := by
      intro A
      have hfac : ∀ i : Fin 4, fourierCoeff2 (fApprox2 ell F)
          (∑ j : Fin 2, α (blockFst i) j • A j)
          (∑ j : Fin 2, α (blockSnd i) j • A j)
          = fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) := by
        intro i
        obtain ⟨h1, h2, h3⟩ := hdeg i
        exact fourierCoeff2_param_basis hell hk F A h1 h2 h3
      rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun A _ => hprod A)]
    -- Reindex `Fin 2 → V*` as `V* × V*`.
    have hre : ∑ A : Fin 2 → (V →ₗ[F2] F2),
          fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 4
        = ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2,
          fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 4 := by
      rw [← Equiv.sum_comp (fin2Equiv (W := (V →ₗ[F2] F2)))
        (fun A : Fin 2 → (V →ₗ[F2] F2) =>
          fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 4), Fintype.sum_prod_type]
      rfl
    rw [hre, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity)]
    exact sum_fourier2_pow_four_le (fApprox2 ell F) hB

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- A function negated by a translation sums to zero. -/
theorem sum_eq_zero_of_antiinv {A : Type*} [AddCommGroup A] [Fintype A] (f : A → ℝ)
    (w : A) (h : ∀ x, f (x + w) = -f x) : ∑ x : A, f x = 0 := by
  classical
  have hre := Equiv.sum_comp (Equiv.addRight w) f
  simp only [Equiv.coe_addRight] at hre
  have hneg : ∑ x : A, f (x + w) = -∑ x : A, f x := by
    rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_neg_distrib]
  rw [hneg] at hre
  linarith [hre]

open Boolean
set_option maxRecDepth 4000 in
open Classical in
/-- **Summing a character over the whole dual.**  `∑_{ψ ∈ V*} χ_ψ(y)` is `|V*|` at `y = 0`
and `0` otherwise — the dual analogue of `avg_f2Sign_eq`, and the identity behind
`sum_fourierCoeff2_second`. -/
theorem sum_f2Sign_dual (y : V) :
    ∑ ψ : V →ₗ[F2] F2, f2Sign (ψ y)
      = if y = 0 then (Fintype.card (V →ₗ[F2] F2) : ℝ) else 0 := by
  classical
  by_cases hy : y = 0
  · subst hy
    rw [ite_eq_left rfl]
    have h : ∀ ψ : V →ₗ[F2] F2, f2Sign (ψ (0 : V)) = 1 := by
      intro ψ
      rw [map_zero]
      rfl
    rw [Finset.sum_congr rfl (fun ψ _ => h ψ), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hy]
    obtain ⟨ψ₀, hψ₀, -⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := (⊥ : Submodule F2 V))
        (x := y) (by simpa using hy) inferInstance
    refine sum_eq_zero_of_antiinv (fun ψ : V →ₗ[F2] F2 => f2Sign (ψ y)) ψ₀ ?_
    intro ψ
    show f2Sign ((ψ + ψ₀) y) = -f2Sign (ψ y)
    rw [LinearMap.add_apply, f2Sign_add]
    have h1 : ψ₀ y = 1 := by
      rcases f2_eq_zero_or_one (ψ₀ y) with h | h
      · exact absurd h hψ₀
      · exact h
    rw [h1]
    show f2Sign (ψ y) * f2Sign 1 = -f2Sign (ψ y)
    rw [show f2Sign (1 : F2) = -1 from rfl]
    ring

open Boolean
open Classical in
/-- **Summing `f̂_{≈2}` over its second character gives a level-one coefficient.**
`∑_ψ f̂₂(φ, ψ) = f̂(x ↦ f₂(x, 0))(φ)` — the identity the `d = 5` case needs, since the
right-hand side is a level-one Fourier coefficient and Lemma 4.2 bounds it. -/
theorem sum_fourierCoeff2_second (g : V → V → ℝ) (φ : V →ₗ[F2] F2) :
    ∑ ψ : V →ₗ[F2] F2, fourierCoeff2 g φ ψ
      = fourierCoeff (fun x : V => g x 0) φ := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold fourierCoeff2 fourierCoeff Probability.avg
  rw [← Finset.sum_div, Finset.sum_comm]
  have hin : ∀ p : V × V,
      ∑ ψ : V →ₗ[F2] F2, g p.1 p.2 * f2Sign (φ p.1) * f2Sign (ψ p.2)
        = if p.2 = 0 then (Fintype.card V : ℝ) * (g p.1 0 * f2Sign (φ p.1)) else 0 := by
    intro p
    rw [← Finset.mul_sum, sum_f2Sign_dual, card_dual_eq_card]
    split_ifs with h
    · rw [h]
      ring
    · ring
  rw [Finset.sum_congr rfl (fun p _ => hin p)]
  have hsplit : ∑ p : V × V,
      (if p.2 = 0 then (Fintype.card V : ℝ) * (g p.1 0 * f2Sign (φ p.1)) else 0)
      = (Fintype.card V : ℝ) * ∑ x : V, g x 0 * f2Sign (φ x) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (0 : V)]
    · rw [ite_eq_left rfl]
    · intro y _ hy
      rw [ite_eq_right hy]
    · intro h
      exact absurd (Finset.mem_univ (0 : V)) h
  rw [hsplit, Fintype.card_prod]
  push_cast
  field_simp

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **A basis of `F₂^r` induces a bijection of `W^r`.**  The `d = 5` case needs it for
`W = V*` and `r = 3`; `pairReindex_injective` is the `r = 2`, `W = V` instance. -/
theorem tupleReindex_injective {r : ℕ} {W : Type*} [AddCommGroup W] [Module F2 W]
    (c : Fin r → (Fin r → F2)) (htop : Submodule.span F2 (Set.range c) = ⊤) :
    Function.Injective (fun A : Fin r → W => fun i : Fin r => coordMap A (c i)) := by
  classical
  intro A B hAB
  set g : (Fin r → F2) →ₗ[F2] W := coordMap A - coordMap B with hg
  have hker : Submodule.span F2 (Set.range c) ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨i, rfl⟩
    show g (c i) = 0
    rw [hg]
    show coordMap A (c i) - coordMap B (c i) = 0
    have h := congrFun hAB i
    simp only at h
    rw [h, sub_self]
  rw [htop, top_le_iff] at hker
  funext a
  have hmem : (Pi.single a (1 : F2) : Fin r → F2) ∈ LinearMap.ker g := by
    rw [hker]; trivial
  have h : g (Pi.single a 1) = 0 := hmem
  rw [hg] at h
  have h2 := sub_eq_zero.mp h
  rwa [coordMap_single, coordMap_single] at h2

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The induced bijection reindexes a sum. -/
theorem sum_tupleReindex {r : ℕ} {W : Type*} [AddCommGroup W] [Module F2 W] [Fintype W]
    (c : Fin r → (Fin r → F2)) (htop : Submodule.span F2 (Set.range c) = ⊤)
    (f : (Fin r → W) → ℝ) :
    ∑ A : Fin r → W, f (fun i : Fin r => coordMap A (c i)) = ∑ A : Fin r → W, f A := by
  classical
  have hbij : Function.Bijective (fun A : Fin r → W => fun i : Fin r => coordMap A (c i)) :=
    Finite.injective_iff_bijective.mp (tupleReindex_injective c htop)
  have h := Equiv.sum_comp (Equiv.ofBijective _ hbij) f
  exact h

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **A plane over `F₂` has exactly three nonzero elements.** -/
theorem mem_span_pair_cases {W : Type*} [AddCommGroup W] [Module F2 W] {u a x : W}
    (hx : x ∈ Submodule.span F2 ({u, a} : Set W)) :
    x = 0 ∨ x = u ∨ x = a ∨ x = u + a := by
  classical
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hx
  rcases f2_eq_zero_or_one c with hc | hc <;> rcases f2_eq_zero_or_one d with hd | hd <;>
    rw [hc, hd] at hcd
  · exact Or.inl (by rw [← hcd]; simp)
  · exact Or.inr (Or.inr (Or.inl (by rw [← hcd]; simp)))
  · exact Or.inr (Or.inl (by rw [← hcd]; simp))
  · exact Or.inr (Or.inr (Or.inr (by rw [← hcd]; simp)))

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **The six ordered bases of a plane.**  If `(m₀, m₁)` spans the same plane as `(u, a)`,
it is one of the six ordered pairs drawn from `{u, a, u+a}`. -/
theorem span_pair_eq_cases {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {u a m0 m1 : W}
    (heq : Submodule.span F2 ({m0, m1} : Set W) = Submodule.span F2 ({u, a} : Set W))
    (h2 : Module.finrank F2 (Submodule.span F2 ({u, a} : Set W)) = 2) :
    (m0 = u ∧ m1 = a) ∨ (m0 = a ∧ m1 = u) ∨ (m0 = u ∧ m1 = u + a)
      ∨ (m0 = u + a ∧ m1 = u) ∨ (m0 = a ∧ m1 = u + a) ∨ (m0 = u + a ∧ m1 = a) := by
  classical
  have hdim : Module.finrank F2 (Submodule.span F2 ({m0, m1} : Set W)) = 2 := by
    rw [heq]; exact h2
  obtain ⟨hm1, hm0, hne⟩ := finrank_span_pair_eq_two_iff'.mp hdim
  have h0 : m0 ∈ Submodule.span F2 ({u, a} : Set W) := by
    rw [← heq]; exact Submodule.subset_span (by simp)
  have h1 : m1 ∈ Submodule.span F2 ({u, a} : Set W) := by
    rw [← heq]; exact Submodule.subset_span (by simp)
  rcases mem_span_pair_cases h0 with rfl | rfl | rfl | rfl
  · exact absurd rfl hm0
  · rcases mem_span_pair_cases h1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rcases mem_span_pair_cases h1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · rcases mem_span_pair_cases h1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact absurd rfl hne

/-- **`f̂_{≈2}` transported along a linear map depends only on the plane.**  If `(m₀,m₁)` and
`(u,a)` span the same plane, their images under any linear map into `V*` give the same
Fourier coefficient — `span_pair_eq_cases` plus Claim 7.3's `GL₂(F₂)`-invariance. -/
theorem fourierCoeff2_span_eq (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] (T : W →ₗ[F2] (V →ₗ[F2] F2)) {u a m0 m1 : W}
    (heq : Submodule.span F2 ({m0, m1} : Set W) = Submodule.span F2 ({u, a} : Set W))
    (h2 : Module.finrank F2 (Submodule.span F2 ({u, a} : Set W)) = 2) :
    fourierCoeff2 (fApprox2 ell F) (T m0) (T m1)
      = fourierCoeff2 (fApprox2 ell F) (T u) (T a) := by
  classical
  obtain ⟨g1, g2, g3, g4, g5⟩ := fourierCoeff2_basis_pair hell hk F (T u) (T a)
  have hTadd : T (u + a) = T u + T a := map_add T u a
  rcases span_pair_eq_cases heq h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact g1
  · rw [hTadd]; exact g2
  · rw [hTadd]; exact g3
  · rw [hTadd]; exact g4
  · rw [hTadd]; exact g5

open Boolean
open Classical in
/-- **The rank-three half of §7.4.3, in the Fourier picture.**  Two distinct planes in `F₂³`
have an adapted basis `(u, a, b)`, so the half is `∑_{S₁}(∑_{S₂} f̂_{≈2}²(S₁,S₂))²` — §7.3.6's
quantity. -/
theorem sum_fourier2_half_rank_three (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (m0 m1 m2 m3 : Fin 3 → F2)
    (h01 : Module.finrank F2 (Submodule.span F2 ({m0, m1} : Set (Fin 3 → F2))) = 2)
    (h23 : Module.finrank F2 (Submodule.span F2 ({m2, m3} : Set (Fin 3 → F2))) = 2)
    (hsup : Module.finrank F2 (Submodule.span F2 ({m0, m1} : Set (Fin 3 → F2))
        ⊔ Submodule.span F2 ({m2, m3} : Set (Fin 3 → F2))
        : Submodule F2 (Fin 3 → F2)) = 3) :
    ∑ A : Fin 3 → (V →ₗ[F2] F2),
        (fourierCoeff2 (fApprox2 ell F) (coordMap A m0) (coordMap A m1)
          * fourierCoeff2 (fApprox2 ell F) (coordMap A m2) (coordMap A m3)) ^ 2
      = ∑ S₁ : V →ₗ[F2] F2,
          (∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2 := by
  classical
  obtain ⟨u, a, b, hind, hua, hub⟩ := exists_adapted_basis_rank_three h01 h23 hsup
  -- Replace each pair by the adapted one.
  have hstep : ∀ A : Fin 3 → (V →ₗ[F2] F2),
      (fourierCoeff2 (fApprox2 ell F) (coordMap A m0) (coordMap A m1)
        * fourierCoeff2 (fApprox2 ell F) (coordMap A m2) (coordMap A m3)) ^ 2
      = (fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a)
        * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b)) ^ 2 := by
    intro A
    rw [fourierCoeff2_span_eq hell hk F (coordMap A) hua.symm (by rw [hua]; exact h01),
      fourierCoeff2_span_eq hell hk F (coordMap A) hub.symm (by rw [hub]; exact h23)]
  rw [Finset.sum_congr rfl (fun A _ => hstep A)]
  -- The adapted basis spans, so the substitution is a bijection.
  have htop : Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2))) = ⊤ := by
    have hr : Module.finrank F2
        (Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2)))) = 3 :=
      (linearIndependent_iff_finrank_range _).mp hind
    have hd : Module.finrank F2 (Fin 3 → F2) = 3 := by simp
    exact Submodule.eq_top_of_finrank_eq (by rw [hr, hd])
  have hre : (∑ A : Fin 3 → (V →ₗ[F2] F2),
        (fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a)
          * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b)) ^ 2)
      = ∑ A : Fin 3 → (V →ₗ[F2] F2),
        (fourierCoeff2 (fApprox2 ell F) (A 0) (A 1)
          * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2)) ^ 2 :=
    sum_tupleReindex (W := (V →ₗ[F2] F2)) ![u, a, b] htop
      (fun B : Fin 3 → (V →ₗ[F2] F2) =>
        (fourierCoeff2 (fApprox2 ell F) (B 0) (B 1)
          * fourierCoeff2 (fApprox2 ell F) (B 0) (B 2)) ^ 2)
  rw [hre]
  -- Reindex `Fin 3 → V*` as a triple and factor.
  rw [← Equiv.sum_comp (fin3Equiv (W := (V →ₗ[F2] F2)))
    (fun B : Fin 3 → (V →ₗ[F2] F2) =>
      (fourierCoeff2 (fApprox2 ell F) (B 0) (B 1)
        * fourierCoeff2 (fApprox2 ell F) (B 0) (B 2)) ^ 2)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [Fintype.sum_prod_type]
  have hin : ∀ x y : V →ₗ[F2] F2,
      (fourierCoeff2 (fApprox2 ell F) (fin3Equiv (S₁, x, y) 0) (fin3Equiv (S₁, x, y) 1)
          * fourierCoeff2 (fApprox2 ell F) (fin3Equiv (S₁, x, y) 0)
            (fin3Equiv (S₁, x, y) 2)) ^ 2
        = fourierCoeff2 (fApprox2 ell F) S₁ x ^ 2
          * fourierCoeff2 (fApprox2 ell F) S₁ y ^ 2 := by
    intro x y
    show (fourierCoeff2 (fApprox2 ell F) S₁ x * fourierCoeff2 (fApprox2 ell F) S₁ y) ^ 2
      = fourierCoeff2 (fApprox2 ell F) S₁ x ^ 2
        * fourierCoeff2 (fApprox2 ell F) S₁ y ^ 2
    ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hin x y)),
    ← Finset.sum_mul_sum]
  ring

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **Cauchy–Schwarz on a counting sum with equal halves**, the §7.4.3 analogue of
`abs_le_of_sq_le_mul_self`. -/
theorem abs_sum_mul_le_of_halves {A : Type*} [Fintype A] (u v : A → ℝ) {C : ℝ}
    (hu : ∑ a : A, u a ^ 2 = C) (hv : ∑ a : A, v a ^ 2 = C) (hC : 0 ≤ C) :
    |∑ a : A, u a * v a| ≤ C := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu, hv] at h
  exact abs_le_of_sq_le_mul_self hC h

/-- **A degenerate block vanishes**, for any number of free characters. -/
theorem fourierCoeff2_coordMap_degenerate (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) {r : ℕ}
    (A : Fin r → (V →ₗ[F2] F2)) {c e : Fin r → F2} (h : c = 0 ∨ e = 0 ∨ c = e) :
    fourierCoeff2 (fApprox2 ell F) (coordMap A c) (coordMap A e) = 0 := by
  classical
  refine fourierCoeff2_eq_zero_of_degenerate hell hk F ?_
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inl (map_zero _))
  · exact Or.inl (map_zero _)
  · exact Or.inr (Or.inr rfl)

open Boolean
open Classical in
/-- **The "three planes coincide" case of §7.4.3.**  `|∑_{A} f̂_{≈2}(A₀,A₁)³·f̂_{≈2}(A₀,A₂)|
≤ ‖∑_ψ f̂_{≈2}(·,ψ)‖_∞·‖f̂_{≈2}‖_∞·‖f_{≈2}‖₂²`.  The paper calls this case "essentially `0`"
without argument; the inner sum `∑_ψ f̂_{≈2}(φ,ψ)` is a *level-one* coefficient
(`sum_fourierCoeff2_second`), which is what makes it small. -/
theorem abs_sum_fourier2_cube_le (F : GrVertex ell V → ℝ) {B M : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ φ ψ : V →ₗ[F2] F2, |fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ B)
    (hM : ∀ φ : V →ₗ[F2] F2,
      |∑ ψ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ M) :
    |∑ A : Fin 3 → (V →ₗ[F2] F2),
        fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 3
          * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2)|
      ≤ M * B * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  -- Reindex `Fin 3 → V*` as a triple and split off the last two coordinates.
  have hre : ∑ A : Fin 3 → (V →ₗ[F2] F2),
        fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 3
          * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2)
      = ∑ S₁ : V →ₗ[F2] F2,
          (∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 3)
            * ∑ S₃ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₃ := by
    rw [← Equiv.sum_comp (fin3Equiv (W := (V →ₗ[F2] F2)))
      (fun A : Fin 3 → (V →ₗ[F2] F2) =>
        fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 3
          * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Fintype.sum_prod_type]
    have hin : ∀ x y : V →ₗ[F2] F2,
        fourierCoeff2 (fApprox2 ell F) (fin3Equiv (S₁, x, y) 0) (fin3Equiv (S₁, x, y) 1) ^ 3
            * fourierCoeff2 (fApprox2 ell F) (fin3Equiv (S₁, x, y) 0)
              (fin3Equiv (S₁, x, y) 2)
          = fourierCoeff2 (fApprox2 ell F) S₁ x ^ 3
            * fourierCoeff2 (fApprox2 ell F) S₁ y := fun _ _ => rfl
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hin x y)),
      ← Finset.sum_mul_sum]
  rw [hre]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ S₁ ∈ (Finset.univ : Finset (V →ₗ[F2] F2)),
      |(∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 3)
          * ∑ S₃ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₃|
        ≤ M * B * ∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2 := by
    intro S₁ _
    have hcube : |∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 3|
        ≤ B * ∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S₂ _ => ?_
      have h1 := hB S₁ S₂
      have h2 : |fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 3|
          = |fourierCoeff2 (fApprox2 ell F) S₁ S₂| * fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2 := by
        rw [abs_pow]
        rw [show |fourierCoeff2 (fApprox2 ell F) S₁ S₂| ^ 3
            = |fourierCoeff2 (fApprox2 ell F) S₁ S₂| * |fourierCoeff2 (fApprox2 ell F) S₁ S₂| ^ 2
          from by ring, sq_abs]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hsq0 : (0 : ℝ) ≤ ∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_mul]
    calc |∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 3|
          * |∑ S₃ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₃|
        ≤ (B * ∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) * M := by
          refine mul_le_mul hcube (hM S₁) (abs_nonneg _) (by positivity)
      _ = M * B * ∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2 := by ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum, fourier2_parseval (fApprox2 ell F)]

omit [Fintype V] [DecidableEq V] in
/-- **The classes of the standard basis vectors span the quotient.** -/
theorem span_mk_single_eq_top {d : ℕ} (Mx : Fin 8 → Fin d → F2) :
    Submodule.span F2 (Set.range (fun b : Fin 8 =>
      (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)
        : (Fin 8 → F2) ⧸ Submodule.span F2
          (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))))) = ⊤ := by
  classical
  have hsp : Submodule.span F2 (Set.range (fun a : Fin 8 =>
      (Pi.single a (1 : F2) : Fin 8 → F2))) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun c => ?_
    rw [← eq_sum_single c]
    refine Submodule.sum_mem _ fun a _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hmap : Submodule.map (Submodule.span F2
      (Set.range (fun a : Fin d => (fun b : Fin 8 => Mx b a)))).mkQ
      (Submodule.span F2 (Set.range (fun a : Fin 8 =>
        (Pi.single a (1 : F2) : Fin 8 → F2)))) = ⊤ := by
    rw [hsp, Submodule.map_top, LinearMap.range_eq_top]
    exact Submodule.mkQ_surjective _
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  exact hmap

open Boolean
open Classical in
/-- **TR17-094 §7.4.3, complete**.  Total dimension `5`: Lemma 7.16's duality makes
the class a sum over three free characters, and the four Fourier-planes in `F₂³` fall into
three cases — a degenerate block (`0`), a pairing into two pairs of distinct planes
(§7.3.6's `∑_{S₁}(∑_{S₂} f̂_{≈2}²)²`), or three planes coinciding
(`abs_sum_fourier2_cube_le`; the paper's "essentially `0`" for that case is not zero). -/
theorem abs_avg_octoWeight_le_dim_five (hell : 2 ≤ ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin 5 → F2)
    (hspan : Submodule.span F2 (Set.range Mx) = ⊤)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ φ ψ : V →ₗ[F2] F2, |fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ B)
    (hM : ∀ φ : V →ₗ[F2] F2,
      |∑ ψ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ M) :
    |Probability.avg (fun x : Fin 5 → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ (∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
            fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2)
        + M * B * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  have hQdim : Module.finrank F2 ((Fin 8 → F2) ⧸ Submodule.span F2
      (Set.range (fun a : Fin 5 => (fun b : Fin 8 => Mx b a)))) = 3 := by
    rw [finrank_quotient_colSpan Mx hspan]
  set bQ := Module.finBasisOfFinrankEq F2 ((Fin 8 → F2) ⧸ Submodule.span F2
    (Set.range (fun a : Fin 5 => (fun b : Fin 8 => Mx b a)))) hQdim with hbQ
  set alp : Fin 8 → (Fin 3 → F2) := fun b =>
    bQ.repr (Submodule.Quotient.mk (Pi.single b (1 : F2) : Fin 8 → F2)) with halp
  set ff : Fin 4 → (Fin 3 → (V →ₗ[F2] F2)) → ℝ := fun i A =>
    fourierCoeff2 (fApprox2 ell F) (coordMap A (alp (blockFst i)))
      (coordMap A (alp (blockSnd i))) with hff
  set PL : Fin 4 → Submodule F2 (Fin 3 → F2) := fun i =>
    Submodule.span F2 ({alp (blockFst i), alp (blockSnd i)} : Set (Fin 3 → F2)) with hPLdef
  have hfr3 : Module.finrank F2 (Fin 3 → F2) = 3 := by simp
  have htop3 : Module.finrank F2 (⊤ : Submodule F2 (Fin 3 → F2)) = 3 := by
    rw [finrank_top, hfr3]
  have hKQ0 : (0 : ℝ) ≤ ∑ S₁ : V →ₗ[F2] F2,
      (∑ S₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm0 : (0 : ℝ) ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hcube0 : (0 : ℝ)
      ≤ M * B * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by positivity
  -- The eight `α`'s span `F₂³`.
  have hspanalp : Submodule.span F2 (Set.range alp) = ⊤ := by
    set Trep : ((Fin 8 → F2) ⧸ Submodule.span F2
        (Set.range (fun a : Fin 5 => (fun b : Fin 8 => Mx b a)))) →ₗ[F2] (Fin 3 → F2) :=
      (Finsupp.linearEquivFunOnFinite F2 F2 (Fin 3)).toLinearMap ∘ₗ bQ.repr.toLinearMap
      with hTrep
    have hsurj : Function.Surjective Trep :=
      (Finsupp.linearEquivFunOnFinite F2 F2 (Fin 3)).surjective.comp bQ.repr.surjective
    have h := span_mk_single_eq_top Mx
    have hmap := congrArg (Submodule.map Trep) h
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      LinearMap.range_eq_top.mpr hsurj] at hmap
    exact hmap
  rw [avg_octoWeight_eq_fourier_sum_eight ell F Mx,
    sum_sol_eq_sum_param Mx bQ (fun S => ∏ i : Fin 4,
      fourierCoeff2 (fApprox2 ell F) (S (blockFst i)) (S (blockSnd i)))]
  show |∑ A : Fin 3 → (V →ₗ[F2] F2), ∏ i : Fin 4, ff i A| ≤ _
  by_cases hdeg : ∃ i : Fin 4, alp (blockFst i) = 0 ∨ alp (blockSnd i) = 0
      ∨ alp (blockFst i) = alp (blockSnd i)
  · obtain ⟨i, hi⟩ := hdeg
    have hz : ∀ A : Fin 3 → (V →ₗ[F2] F2), (∏ i : Fin 4, ff i A) = 0 := by
      intro A
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (fourierCoeff2_coordMap_degenerate hell hk F A hi)
    rw [Finset.sum_congr rfl (fun A _ => hz A), Finset.sum_const_zero, abs_zero]
    linarith [hKQ0, hcube0]
  · push Not at hdeg
    have hPL : ∀ i : Fin 4, Module.finrank F2 (PL i) = 2 := by
      intro i
      obtain ⟨h1, h2, h3⟩ := hdeg i
      exact finrank_span_pair_eq_two_iff'.mpr ⟨h2, h1, h3⟩
    have hmemPL : ∀ i : Fin 4, alp (blockFst i) ∈ PL i ∧ alp (blockSnd i) ∈ PL i := by
      intro i
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    by_cases e01 : PL 0 = PL 1
    · by_cases e02 : PL 0 = PL 2
      · have hodd : PL 0 ≠ PL 3 := by
          intro e03
          have hall : ∀ b : Fin 8, alp b ∈ PL 0 := by
            intro b
            have hb8 : ∀ c : Fin 8,
                c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by decide
            rcases hb8 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hmemPL 0).1
            · exact (hmemPL 0).2
            · rw [e01]; exact (hmemPL 1).1
            · rw [e01]; exact (hmemPL 1).2
            · rw [e02]; exact (hmemPL 2).1
            · rw [e02]; exact (hmemPL 2).2
            · rw [e03]; exact (hmemPL 3).1
            · rw [e03]; exact (hmemPL 3).2
          have hle : Submodule.span F2 (Set.range alp) ≤ PL 0 := by
            rw [Submodule.span_le]
            rintro z ⟨b, rfl⟩
            exact hall b
          rw [hspanalp, top_le_iff] at hle
          have hh := hPL 0
          rw [hle, htop3] at hh
          omega
        have hsupodd : Module.finrank F2 (PL 0 ⊔ PL 3 : Submodule F2 (Fin 3 → F2)) = 3 :=
          finrank_sup_eq_three (hPL 0) (hPL 3) hodd le_top le_top htop3
        obtain ⟨u, a, b, hind, hua, hub⟩ :=
          exists_adapted_basis_rank_three (hPL 0) (hPL 3) hsupodd
        have htopu : Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2))) = ⊤ := by
          have hr : Module.finrank F2
              (Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2)))) = 3 :=
            (linearIndependent_iff_finrank_range _).mp hind
          exact Submodule.eq_top_of_finrank_eq (by rw [hr, hfr3])
        have hre : ∀ A : Fin 3 → (V →ₗ[F2] F2),
            (∏ i : Fin 4, ff i A)
              = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) := by
          intro A
          have hm0 : ff 0 A
                = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
              fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua])
                (by rw [hua]; exact hPL 0)
          have hm1 : ff 1 A
                = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
              fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact e01.symm)
                (by rw [hua]; exact hPL 0)
          have hm2 : ff 2 A
                = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
              fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact e02.symm)
                (by rw [hua]; exact hPL 0)
          have hm3 : ff 3 A
                = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) :=
              fourierCoeff2_span_eq hell hk F (coordMap A) hub.symm (by rw [hub]; exact hPL 3)
          rw [Fin.prod_univ_four, hm0, hm1, hm2, hm3]
          ring
        rw [Finset.sum_congr rfl (fun A _ => hre A)]
        have hbij := sum_tupleReindex (W := (V →ₗ[F2] F2)) ![u, a, b] htopu
          (fun B : Fin 3 → (V →ₗ[F2] F2) =>
            fourierCoeff2 (fApprox2 ell F) (B 0) (B 1) ^ 3
              * fourierCoeff2 (fApprox2 ell F) (B 0) (B 2))
        rw [show (∑ A : Fin 3 → (V →ₗ[F2] F2),
              fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b))
            = ∑ A : Fin 3 → (V →ₗ[F2] F2),
              fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 3
                * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2) from hbij]
        refine le_trans (abs_sum_fourier2_cube_le F hB0 hB hM) ?_
        linarith [hKQ0]
      · by_cases e13 : PL 1 = PL 3
        · have hodd : PL 0 ≠ PL 2 := e02
          have hsupodd : Module.finrank F2 (PL 0 ⊔ PL 2 : Submodule F2 (Fin 3 → F2)) = 3 :=
            finrank_sup_eq_three (hPL 0) (hPL 2) hodd le_top le_top htop3
          obtain ⟨u, a, b, hind, hua, hub⟩ :=
            exists_adapted_basis_rank_three (hPL 0) (hPL 2) hsupodd
          have htopu : Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2))) = ⊤ := by
            have hr : Module.finrank F2
                (Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2)))) = 3 :=
              (linearIndependent_iff_finrank_range _).mp hind
            exact Submodule.eq_top_of_finrank_eq (by rw [hr, hfr3])
          have hre : ∀ A : Fin 3 → (V →ₗ[F2] F2),
              (∏ i : Fin 4, ff i A)
                = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                  * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) := by
            intro A
            have hm0 : ff 0 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua])
                  (by rw [hua]; exact hPL 0)
            have hm1 : ff 1 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact e01.symm)
                  (by rw [hua]; exact hPL 0)
            have hm2 : ff 2 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) hub.symm (by rw [hub]; exact hPL 2)
            have hm3 : ff 3 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact (e01.trans e13).symm)
                  (by rw [hua]; exact hPL 0)
            rw [Fin.prod_univ_four, hm0, hm1, hm2, hm3]
            ring
          rw [Finset.sum_congr rfl (fun A _ => hre A)]
          have hbij := sum_tupleReindex (W := (V →ₗ[F2] F2)) ![u, a, b] htopu
            (fun B : Fin 3 → (V →ₗ[F2] F2) =>
              fourierCoeff2 (fApprox2 ell F) (B 0) (B 1) ^ 3
                * fourierCoeff2 (fApprox2 ell F) (B 0) (B 2))
          rw [show (∑ A : Fin 3 → (V →ₗ[F2] F2),
                fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                  * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b))
              = ∑ A : Fin 3 → (V →ₗ[F2] F2),
                fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 3
                  * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2) from hbij]
          refine le_trans (abs_sum_fourier2_cube_le F hB0 hB hM) ?_
          linarith [hKQ0]
        · 
          have hne1 : PL 0 ≠ PL 2 := e02
          have hne2 : PL 1 ≠ PL 3 := e13
          have hsupab : Module.finrank F2 (PL 0 ⊔ PL 2 : Submodule F2 (Fin 3 → F2)) = 3 :=
            finrank_sup_eq_three (hPL 0) (hPL 2) hne1 le_top le_top htop3
          have hsupce : Module.finrank F2 (PL 1 ⊔ PL 3 : Submodule F2 (Fin 3 → F2)) = 3 :=
            finrank_sup_eq_three (hPL 1) (hPL 3) hne2 le_top le_top htop3
          have hu := sum_fourier2_half_rank_three hell hk F
            (alp (blockFst 0)) (alp (blockSnd 0)) (alp (blockFst 2)) (alp (blockSnd 2))
            (hPL 0) (hPL 2) hsupab
          have hv := sum_fourier2_half_rank_three hell hk F
            (alp (blockFst 1)) (alp (blockSnd 1)) (alp (blockFst 3)) (alp (blockSnd 3))
            (hPL 1) (hPL 3) hsupce
          have hre : ∀ A : Fin 3 → (V →ₗ[F2] F2),
              (∏ i : Fin 4, ff i A) = (ff 0 A * ff 2 A) * (ff 1 A * ff 3 A) := by
            intro A
            rw [Fin.prod_univ_four]
            ring
          rw [Finset.sum_congr rfl (fun A _ => hre A)]
          refine le_trans (abs_sum_mul_le_of_halves _ _ hu hv hKQ0) ?_
          linarith [hcube0]
    · by_cases e23 : PL 2 = PL 3
      · by_cases e02 : PL 0 = PL 2
        · have hodd : PL 0 ≠ PL 1 := e01
          have hsupodd : Module.finrank F2 (PL 0 ⊔ PL 1 : Submodule F2 (Fin 3 → F2)) = 3 :=
            finrank_sup_eq_three (hPL 0) (hPL 1) hodd le_top le_top htop3
          obtain ⟨u, a, b, hind, hua, hub⟩ :=
            exists_adapted_basis_rank_three (hPL 0) (hPL 1) hsupodd
          have htopu : Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2))) = ⊤ := by
            have hr : Module.finrank F2
                (Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2)))) = 3 :=
              (linearIndependent_iff_finrank_range _).mp hind
            exact Submodule.eq_top_of_finrank_eq (by rw [hr, hfr3])
          have hre : ∀ A : Fin 3 → (V →ₗ[F2] F2),
              (∏ i : Fin 4, ff i A)
                = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                  * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) := by
            intro A
            have hm0 : ff 0 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua])
                  (by rw [hua]; exact hPL 0)
            have hm1 : ff 1 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) hub.symm (by rw [hub]; exact hPL 1)
            have hm2 : ff 2 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact e02.symm)
                  (by rw [hua]; exact hPL 0)
            have hm3 : ff 3 A
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact (e02.trans e23).symm)
                  (by rw [hua]; exact hPL 0)
            rw [Fin.prod_univ_four, hm0, hm1, hm2, hm3]
            ring
          rw [Finset.sum_congr rfl (fun A _ => hre A)]
          have hbij := sum_tupleReindex (W := (V →ₗ[F2] F2)) ![u, a, b] htopu
            (fun B : Fin 3 → (V →ₗ[F2] F2) =>
              fourierCoeff2 (fApprox2 ell F) (B 0) (B 1) ^ 3
                * fourierCoeff2 (fApprox2 ell F) (B 0) (B 2))
          rw [show (∑ A : Fin 3 → (V →ₗ[F2] F2),
                fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                  * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b))
              = ∑ A : Fin 3 → (V →ₗ[F2] F2),
                fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 3
                  * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2) from hbij]
          refine le_trans (abs_sum_fourier2_cube_le F hB0 hB hM) ?_
          linarith [hKQ0]
        · by_cases e13 : PL 1 = PL 3
          · have hodd : PL 1 ≠ PL 0 := fun h => e01 h.symm
            have hsupodd : Module.finrank F2 (PL 1 ⊔ PL 0 : Submodule F2 (Fin 3 → F2)) = 3 :=
              finrank_sup_eq_three (hPL 1) (hPL 0) hodd le_top le_top htop3
            obtain ⟨u, a, b, hind, hua, hub⟩ :=
              exists_adapted_basis_rank_three (hPL 1) (hPL 0) hsupodd
            have htopu : Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2))) = ⊤ := by
              have hr : Module.finrank F2
                  (Submodule.span F2 (Set.range (![u, a, b] : Fin 3 → (Fin 3 → F2)))) = 3 :=
                (linearIndependent_iff_finrank_range _).mp hind
              exact Submodule.eq_top_of_finrank_eq (by rw [hr, hfr3])
            have hre : ∀ A : Fin 3 → (V →ₗ[F2] F2),
                (∏ i : Fin 4, ff i A)
                  = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                    * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) := by
              intro A
              have hm0 : ff 0 A
                    = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b) :=
                  fourierCoeff2_span_eq hell hk F (coordMap A) hub.symm (by rw [hub]; exact hPL 0)
              have hm1 : ff 1 A
                    = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                  fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua])
                    (by rw [hua]; exact hPL 1)
              have hm2 : ff 2 A
                    = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                  fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact (e23.trans e13.symm))
                    (by rw [hua]; exact hPL 1)
              have hm3 : ff 3 A
                    = fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) :=
                  fourierCoeff2_span_eq hell hk F (coordMap A) (by rw [hua]; exact e13.symm)
                    (by rw [hua]; exact hPL 1)
              rw [Fin.prod_univ_four, hm0, hm1, hm2, hm3]
              ring
            rw [Finset.sum_congr rfl (fun A _ => hre A)]
            have hbij := sum_tupleReindex (W := (V →ₗ[F2] F2)) ![u, a, b] htopu
              (fun B : Fin 3 → (V →ₗ[F2] F2) =>
                fourierCoeff2 (fApprox2 ell F) (B 0) (B 1) ^ 3
                  * fourierCoeff2 (fApprox2 ell F) (B 0) (B 2))
            rw [show (∑ A : Fin 3 → (V →ₗ[F2] F2),
                  fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A a) ^ 3
                    * fourierCoeff2 (fApprox2 ell F) (coordMap A u) (coordMap A b))
                = ∑ A : Fin 3 → (V →ₗ[F2] F2),
                  fourierCoeff2 (fApprox2 ell F) (A 0) (A 1) ^ 3
                    * fourierCoeff2 (fApprox2 ell F) (A 0) (A 2) from hbij]
            refine le_trans (abs_sum_fourier2_cube_le F hB0 hB hM) ?_
            linarith [hKQ0]
          · 
            have hne1 : PL 0 ≠ PL 2 := e02
            have hne2 : PL 1 ≠ PL 3 := e13
            have hsupab : Module.finrank F2 (PL 0 ⊔ PL 2 : Submodule F2 (Fin 3 → F2)) = 3 :=
              finrank_sup_eq_three (hPL 0) (hPL 2) hne1 le_top le_top htop3
            have hsupce : Module.finrank F2 (PL 1 ⊔ PL 3 : Submodule F2 (Fin 3 → F2)) = 3 :=
              finrank_sup_eq_three (hPL 1) (hPL 3) hne2 le_top le_top htop3
            have hu := sum_fourier2_half_rank_three hell hk F
              (alp (blockFst 0)) (alp (blockSnd 0)) (alp (blockFst 2)) (alp (blockSnd 2))
              (hPL 0) (hPL 2) hsupab
            have hv := sum_fourier2_half_rank_three hell hk F
              (alp (blockFst 1)) (alp (blockSnd 1)) (alp (blockFst 3)) (alp (blockSnd 3))
              (hPL 1) (hPL 3) hsupce
            have hre : ∀ A : Fin 3 → (V →ₗ[F2] F2),
                (∏ i : Fin 4, ff i A) = (ff 0 A * ff 2 A) * (ff 1 A * ff 3 A) := by
              intro A
              rw [Fin.prod_univ_four]
              ring
            rw [Finset.sum_congr rfl (fun A _ => hre A)]
            refine le_trans (abs_sum_mul_le_of_halves _ _ hu hv hKQ0) ?_
            linarith [hcube0]
      · 
        have hne1 : PL 0 ≠ PL 1 := e01
        have hne2 : PL 2 ≠ PL 3 := e23
        have hsupab : Module.finrank F2 (PL 0 ⊔ PL 1 : Submodule F2 (Fin 3 → F2)) = 3 :=
          finrank_sup_eq_three (hPL 0) (hPL 1) hne1 le_top le_top htop3
        have hsupce : Module.finrank F2 (PL 2 ⊔ PL 3 : Submodule F2 (Fin 3 → F2)) = 3 :=
          finrank_sup_eq_three (hPL 2) (hPL 3) hne2 le_top le_top htop3
        have hu := sum_fourier2_half_rank_three hell hk F
          (alp (blockFst 0)) (alp (blockSnd 0)) (alp (blockFst 1)) (alp (blockSnd 1))
          (hPL 0) (hPL 1) hsupab
        have hv := sum_fourier2_half_rank_three hell hk F
          (alp (blockFst 2)) (alp (blockSnd 2)) (alp (blockFst 3)) (alp (blockSnd 3))
          (hPL 2) (hPL 3) hsupce
        have hre : ∀ A : Fin 3 → (V →ₗ[F2] F2),
            (∏ i : Fin 4, ff i A) = (ff 0 A * ff 1 A) * (ff 2 A * ff 3 A) := by
          intro A
          rw [Fin.prod_univ_four]
          ring
        rw [Finset.sum_congr rfl (fun A _ => hre A)]
        refine le_trans (abs_sum_mul_le_of_halves _ _ hu hv hKQ0) ?_
        linarith [hcube0]

/-! ### §7.4.6: total dimension four

The four planes `P₀, …, P₃` of the shape now live in a `4`-dimensional space and span it, and
`octoWeight` is a *product* over the four blocks, so the class average is invariant under
relabelling the blocks.  That is what makes §7.4.6's "up to switching names" arguments
legitimate, and `permBlocks` is what carries them into Lean: to put a shape into one of the
canonical forms of §7.3.7–§7.3.10 one first permutes its blocks. -/

/-- Relabelling a shape's four blocks by a permutation of `Fin 4`. -/
def permBlocks {d : ℕ} (σ : Equiv.Perm (Fin 4)) (Mx : Fin 8 → Fin d → F2) :
    Fin 8 → Fin d → F2 :=
  ![Mx (blockFst (σ 0)), Mx (blockSnd (σ 0)),
    Mx (blockFst (σ 1)), Mx (blockSnd (σ 1)),
    Mx (blockFst (σ 2)), Mx (blockSnd (σ 2)),
    Mx (blockFst (σ 3)), Mx (blockSnd (σ 3))]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Permuting the four blocks moves first rows to first rows. -/
theorem permBlocks_fst {d : ℕ} (σ : Equiv.Perm (Fin 4)) (Mx : Fin 8 → Fin d → F2)
    (i : Fin 4) : permBlocks σ Mx (blockFst i) = Mx (blockFst (σ i)) := by
  fin_cases i <;> rfl

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Permuting the four blocks moves second rows to second rows.  With `permBlocks_fst` this
is what makes the §7.4 case analysis invariant under relabelling the four planes. -/
theorem permBlocks_snd {d : ℕ} (σ : Equiv.Perm (Fin 4)) (Mx : Fin 8 → Fin d → F2)
    (i : Fin 4) : permBlocks σ Mx (blockSnd i) = Mx (blockSnd (σ i)) := by
  fin_cases i <;> rfl

/-- `octoWeight` is the product of the four blocks' values. -/
theorem octoWeight_eq_prod {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (u : Fin d → V) :
    octoWeight ell F (fun b => coordMap u (Mx b))
      = ∏ j : Fin 4, fApprox2 ell F (coordMap u (Mx (blockFst j)))
          (coordMap u (Mx (blockSnd j))) := by
  rw [Fin.prod_univ_four]
  rfl

/-- **Relabelling the blocks does not change the weight.** -/
theorem octoWeight_permBlocks {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (σ : Equiv.Perm (Fin 4)) (u : Fin d → V) :
    octoWeight ell F (fun b => coordMap u (permBlocks σ Mx b))
      = octoWeight ell F (fun b => coordMap u (Mx b)) := by
  rw [octoWeight_eq_prod, octoWeight_eq_prod]
  have h : ∀ i : Fin 4,
      fApprox2 ell F (coordMap u (permBlocks σ Mx (blockFst i)))
          (coordMap u (permBlocks σ Mx (blockSnd i)))
        = (fun j : Fin 4 => fApprox2 ell F (coordMap u (Mx (blockFst j)))
            (coordMap u (Mx (blockSnd j)))) (σ i) := by
    intro i
    rw [permBlocks_fst, permBlocks_snd]
  rw [Finset.prod_congr rfl (fun i _ => h i)]
  exact Equiv.prod_comp σ (fun j : Fin 4 => fApprox2 ell F (coordMap u (Mx (blockFst j)))
    (coordMap u (Mx (blockSnd j))))

/-- The class average is invariant under relabelling the blocks. -/
theorem avg_octoWeight_permBlocks {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (σ : Equiv.Perm (Fin 4)) :
    Probability.avg (fun u : Fin d → V =>
        octoWeight ell F (fun b => coordMap u (permBlocks σ Mx b)))
      = Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b))) :=
  congrArg _ (funext fun u => octoWeight_permBlocks ell F Mx σ u)

/-- **Bounding a class average after relabelling its blocks.** -/
theorem abs_avg_octoWeight_le_perm {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (σ : Equiv.Perm (Fin 4)) {C : ℝ}
    (h : |Probability.avg (fun u : Fin d → V =>
        octoWeight ell F (fun b => coordMap u (permBlocks σ Mx b)))| ≤ C) :
    |Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b)))| ≤ C := by
  rwa [avg_octoWeight_permBlocks] at h

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- A relabelled shape's blocks are the original shape's blocks. -/
theorem span_permBlocks {d : ℕ} (σ : Equiv.Perm (Fin 4)) (Mx : Fin 8 → Fin d → F2)
    (i : Fin 4) :
    Submodule.span F2 ({permBlocks σ Mx (blockFst i), permBlocks σ Mx (blockSnd i)}
        : Set (Fin d → F2))
      = Submodule.span F2 ({Mx (blockFst (σ i)), Mx (blockSnd (σ i))}
        : Set (Fin d → F2)) := by
  rw [permBlocks_fst, permBlocks_snd]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Relabelling the blocks preserves goodness. -/
theorem octoGood_permBlocks {d : ℕ} (σ : Equiv.Perm (Fin 4)) (Mx : Fin 8 → Fin d → F2)
    (hgood : OctoGood Mx) : OctoGood (permBlocks σ Mx) := by
  have hg : ∀ i : Fin 4, Module.finrank F2
      (Submodule.span F2 ({Mx (blockFst i), Mx (blockSnd i)} : Set (Fin d → F2))) = 2 := by
    intro i
    fin_cases i
    exacts [hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show permBlocks σ Mx 0 = Mx (blockFst (σ 0)) from rfl,
      show permBlocks σ Mx 1 = Mx (blockSnd (σ 0)) from rfl]
    exact hg (σ 0)
  · rw [show permBlocks σ Mx 2 = Mx (blockFst (σ 1)) from rfl,
      show permBlocks σ Mx 3 = Mx (blockSnd (σ 1)) from rfl]
    exact hg (σ 1)
  · rw [show permBlocks σ Mx 4 = Mx (blockFst (σ 2)) from rfl,
      show permBlocks σ Mx 5 = Mx (blockSnd (σ 2)) from rfl]
    exact hg (σ 2)
  · rw [show permBlocks σ Mx 6 = Mx (blockFst (σ 3)) from rfl,
      show permBlocks σ Mx 7 = Mx (blockSnd (σ 3)) from rfl]
    exact hg (σ 3)

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Relabelling the blocks preserves the span of the rows. -/
theorem span_range_permBlocks {d : ℕ} (σ : Equiv.Perm (Fin 4)) (Mx : Fin 8 → Fin d → F2) :
    Submodule.span F2 (Set.range (permBlocks σ Mx))
      = Submodule.span F2 (Set.range Mx) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    fin_cases b <;> exact Submodule.subset_span ⟨_, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have key : ∀ j : Fin 4,
        Mx (blockFst j) ∈ Submodule.span F2 (Set.range (permBlocks σ Mx))
        ∧ Mx (blockSnd j) ∈ Submodule.span F2 (Set.range (permBlocks σ Mx)) := by
      intro j
      refine ⟨Submodule.subset_span ⟨blockFst (σ.symm j), ?_⟩,
        Submodule.subset_span ⟨blockSnd (σ.symm j), ?_⟩⟩
      · rw [permBlocks_fst, Equiv.apply_symm_apply]
      · rw [permBlocks_snd, Equiv.apply_symm_apply]
    fin_cases b
    exacts [(key 0).1, (key 0).2, (key 1).1, (key 1).2, (key 2).1, (key 2).2,
      (key 3).1, (key 3).2]


/-! #### The linear algebra of §7.4.6

Four planes in a `4`-space, every three of which span it.  All of the case analysis is
carried by three primitives: `add_mem_of_notMem` (over `F₂` a vector outside `S` but inside
`S ⊔ Span{z}` is `z` away from `S`), `exists_plane_basis` (complete a nonzero vector of a
plane to a basis of it), and `mem_span_pair_cases` (a plane has three nonzero points). -/

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **`F₂` has only two scalars.**  If `t` lies in `S ⊔ Span{z}` but not in `S`, then `t + z`
lies in `S`. -/
theorem add_mem_of_notMem {W : Type*} [AddCommGroup W] [Module F2 W]
    {S : Submodule F2 W} {z t : W} (ht : t ∈ S ⊔ Submodule.span F2 ({z} : Set W))
    (hnot : t ∉ S) : t + z ∈ S := by
  classical
  obtain ⟨s, hs, r, hr, hsr⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hr
  rcases f2_eq_zero_or_one c with h0 | h0 <;> rw [h0] at hc
  · exact absurd (by rw [← hsr, ← hc, zero_smul, add_zero]; exact hs) hnot
  · have hz : s + z = t := by rw [← hsr, ← hc, one_smul]
    have : t + z = s := by
      rw [← hz, add_assoc, add_self_eq_zero_mod2, add_zero]
    rw [this]
    exact hs

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-! ### Joins of small spans

The §7.4 case analysis repeatedly forms the join of two of the four planes and needs its
spanning set in normal form.  The five identities below cover every shape that arises; the
primed variants are the same joins with the shared vector in the other position. -/

/-- `⟨a, b⟩ ⊔ ⟨a, c⟩ = ⟨a, b, c⟩`. -/
theorem span_pair_sup_pair {W : Type*} [AddCommGroup W] [Module F2 W] (a b c : W) :
    Submodule.span F2 ({a, b} : Set W) ⊔ Submodule.span F2 ({a, c} : Set W)
      = Submodule.span F2 ({a, b, c} : Set W) := by
  have hset : ({a, b} : Set W) ∪ {a, c} = {a, b, c} := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← Submodule.span_union, hset]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `⟨a, b, c⟩ ⊔ ⟨a, e⟩ = ⟨a, b, c, e⟩`. -/
theorem span_triple_sup_pair {W : Type*} [AddCommGroup W] [Module F2 W] (a b c e : W) :
    Submodule.span F2 ({a, b, c} : Set W) ⊔ Submodule.span F2 ({a, e} : Set W)
      = Submodule.span F2 ({a, b, c, e} : Set W) := by
  have hset : ({a, b, c} : Set W) ∪ {a, e} = {a, b, c, e} := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← Submodule.span_union, hset]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `⟨a⟩ ⊔ ⟨z⟩ = ⟨a, z⟩`. -/
theorem span_single_sup_single {W : Type*} [AddCommGroup W] [Module F2 W] (a z : W) :
    Submodule.span F2 ({a} : Set W) ⊔ Submodule.span F2 ({z} : Set W)
      = Submodule.span F2 ({a, z} : Set W) := by
  rw [← Submodule.span_union]
  rfl

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `⟨a, b⟩ ⊔ ⟨z⟩ = ⟨a, b, z⟩`. -/
theorem span_pair_sup_single {W : Type*} [AddCommGroup W] [Module F2 W] (a b z : W) :
    Submodule.span F2 ({a, b} : Set W) ⊔ Submodule.span F2 ({z} : Set W)
      = Submodule.span F2 ({a, b, z} : Set W) := by
  have hset : ({a, b} : Set W) ∪ {z} = {a, b, z} := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← Submodule.span_union, hset]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `⟨a, b, c⟩ ⊔ ⟨z⟩ = ⟨a, b, c, z⟩`. -/
theorem span_triple_sup_single {W : Type*} [AddCommGroup W] [Module F2 W] (a b c z : W) :
    Submodule.span F2 ({a, b, c} : Set W) ⊔ Submodule.span F2 ({z} : Set W)
      = Submodule.span F2 ({a, b, c, z} : Set W) := by
  have hset : ({a, b, c} : Set W) ∪ {z} = {a, b, c, z} := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← Submodule.span_union, hset]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **Completing a nonzero vector of a plane to a basis of it.** -/
theorem exists_plane_basis {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {A : Submodule F2 W} (hA : Module.finrank F2 A = 2)
    {w : W} (hw0 : w ≠ 0) (hwA : w ∈ A) :
    ∃ x : W, A = Submodule.span F2 ({w, x} : Set W) ∧ x ≠ 0 ∧ x ≠ w := by
  classical
  have hle : Submodule.span F2 ({w} : Set W) ≤ A := by
    rw [Submodule.span_le]
    rintro v hv
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    exact hwA
  have h1 : Module.finrank F2 (Submodule.span F2 ({w} : Set W)) = 1 :=
    finrank_span_singleton hw0
  have hlt : Submodule.span F2 ({w} : Set W) < A :=
    Submodule.lt_of_le_of_finrank_lt_finrank hle (by rw [h1, hA]; norm_num)
  obtain ⟨x, hxA, hxn⟩ := IsConcreteLE.exists_of_lt hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxn (Submodule.zero_mem _)
  have hxw : x ≠ w := by
    rintro rfl
    exact hxn (Submodule.subset_span rfl)
  refine ⟨x, ?_, hx0, hxw⟩
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le]
    rintro v hv
    rcases hv with hv | hv
    · rw [hv]; exact hwA
    · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact hxA
  · rw [hA]
    exact finrank_span_pair_eq_two_iff'.mpr ⟨hx0, hw0, fun h => hxw h.symm⟩

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- A nontrivial `F₂`-combination of an independent family is nonzero. -/
theorem indep_combo_ne_zero {W : Type*} [AddCommGroup W] [Module F2 W] {n : ℕ}
    {v : Fin n → W} (h : LinearIndependent F2 v) {g : Fin n → F2} {i : Fin n}
    (hi : g i ≠ 0) : ∑ j, g j • v j ≠ 0 := by
  intro hsum
  exact hi (Fintype.linearIndependent_iff.mp h g hsum i)

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `x + y + z ≠ 0` for an independent `(w,x,y,z)`. -/
theorem indep_add_three_ne_zero {W : Type*} [AddCommGroup W] [Module F2 W]
    {w x y z : W} (h : LinearIndependent F2 ![w, x, y, z]) : x + y + z ≠ 0 := by
  have hc := indep_combo_ne_zero h (g := ![0, 1, 1, 1]) (i := 1) (by decide)
  rw [show (∑ j, (![0, 1, 1, 1] : Fin 4 → F2) j • (![w, x, y, z] : Fin 4 → W) j)
      = x + y + z from by
    rw [Fin.sum_univ_four]
    show (0 : F2) • w + (1 : F2) • x + (1 : F2) • y + (1 : F2) • z = x + y + z
    rw [zero_smul, one_smul, one_smul, one_smul, zero_add]] at hc
  exact hc

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `w ≠ x + y + z` for an independent `(w,x,y,z)`. -/
theorem indep_ne_add_three {W : Type*} [AddCommGroup W] [Module F2 W]
    {w x y z : W} (h : LinearIndependent F2 ![w, x, y, z]) : w ≠ x + y + z := by
  have hc := indep_combo_ne_zero h (g := ![1, 1, 1, 1]) (i := 0) (by decide)
  rw [show (∑ j, (![1, 1, 1, 1] : Fin 4 → F2) j • (![w, x, y, z] : Fin 4 → W) j)
      = w + x + y + z from by
    rw [Fin.sum_univ_four]
    show (1 : F2) • w + (1 : F2) • x + (1 : F2) • y + (1 : F2) • z = w + x + y + z
    rw [one_smul, one_smul, one_smul, one_smul]] at hc
  intro hw
  refine hc ?_
  rw [hw]
  have : x + y + z + x + y + z = 0 := by
    have e1 : x + y + z + x + y + z = (x + x) + (y + y) + (z + z) := by abel
    rw [e1]
    simp [add_self_eq_zero_mod2]
  exact this


omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- A three-element sub-family of an independent `4`-family spans a `3`-space. -/
theorem finrank_span_triple_of_indep {W : Type*} [AddCommGroup W] [Module F2 W]
    {v : Fin 4 → W} (h : LinearIndependent F2 v) (f : Fin 3 → Fin 4)
    (hf : Function.Injective f) :
    Module.finrank F2 (Submodule.span F2 ({v (f 0), v (f 1), v (f 2)} : Set W)) = 3 := by
  have hi := (linearIndependent_iff_finrank_range (v ∘ f)).mp (h.comp f hf)
  rwa [range_fin_three] at hi

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **§7.4.6's "`w` lies in all four planes" case**.  If a nonzero `w` lies in each
of four planes of a `4`-space every three of which span it, then in a basis `(w,x,y,z)`
adapted to the first three the fourth is forced to be `Span{w, x+y+z}` — §7.3.7's shape.

(The paper bounds this case by `100η²` "by Lemma 7.15", which cannot apply: all four planes
share `w`, so no pairing is transversal.  See `Grassmann/NonExpanding/ERRATA.md`'s E76.) -/
theorem exists_form737 {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    {A B C D S : Submodule F2 W}
    (hS : Module.finrank F2 S = 4)
    (hA : Module.finrank F2 A = 2) (hB : Module.finrank F2 B = 2)
    (hC : Module.finrank F2 C = 2) (hD : Module.finrank F2 D = 2)
    (hABC : A ⊔ B ⊔ C = S) (hABD : A ⊔ B ⊔ D = S)
    (hACD : A ⊔ C ⊔ D = S) (hBCD : B ⊔ C ⊔ D = S)
    {w : W} (hw0 : w ≠ 0)
    (hwA : w ∈ A) (hwB : w ∈ B) (hwC : w ∈ C) (hwD : w ∈ D) :
    ∃ x y z : W, LinearIndependent F2 ![w, x, y, z]
      ∧ A = Submodule.span F2 ({w, x} : Set W)
      ∧ B = Submodule.span F2 ({w, y} : Set W)
      ∧ C = Submodule.span F2 ({w, z} : Set W)
      ∧ D = Submodule.span F2 ({w, x + y + z} : Set W) := by
  classical
  obtain ⟨x, hAx, -, -⟩ := exists_plane_basis hA hw0 hwA
  obtain ⟨y, hBy, -, -⟩ := exists_plane_basis hB hw0 hwB
  obtain ⟨z, hCz, -, -⟩ := exists_plane_basis hC hw0 hwC
  obtain ⟨t, hDt, -, -⟩ := exists_plane_basis hD hw0 hwD
  have hSspan : S = Submodule.span F2 ({w, x, y, z} : Set W) := by
    rw [← hABC, hAx, hBy, hCz, span_pair_sup_pair, span_triple_sup_pair]
  have hind : LinearIndependent F2 ![w, x, y, z] := by
    rw [linearIndependent_iff_finrank_range]
    have hr : Set.range (![w, x, y, z] : Fin 4 → W) = ({w, x, y, z} : Set W) :=
      range_fin_four _
    rw [hr, ← hSspan, hS]
  have hAB : A ⊔ B = Submodule.span F2 ({w, x, y} : Set W) := by
    rw [hAx, hBy, span_pair_sup_pair]
  have hAC : A ⊔ C = Submodule.span F2 ({w, x, z} : Set W) := by
    rw [hAx, hCz, span_pair_sup_pair]
  have hBC : B ⊔ C = Submodule.span F2 ({w, y, z} : Set W) := by
    rw [hBy, hCz, span_pair_sup_pair]
  have hwxy : Module.finrank F2 (Submodule.span F2 ({w, x, y} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 2] (by decide)
  have hwxz : Module.finrank F2 (Submodule.span F2 ({w, x, z} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 3] (by decide)
  have hwyz : Module.finrank F2 (Submodule.span F2 ({w, y, z} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 2, 3] (by decide)
  have htD : t ∈ D := by rw [hDt]; exact Submodule.subset_span (by simp)
  have hyB : y ∈ B := by rw [hBy]; exact Submodule.subset_span (by simp)
  have hzC : z ∈ C := by rw [hCz]; exact Submodule.subset_span (by simp)
  have hxA : x ∈ A := by rw [hAx]; exact Submodule.subset_span (by simp)
  -- `t` is outside `A ⊔ B`, else the block `D` would not add a dimension.
  have hnot1 : t ∉ A ⊔ B := by
    intro hmem
    have hDle : D ≤ A ⊔ B := by
      rw [hDt, Submodule.span_le]
      rintro v hv
      rcases hv with hv | hv
      · rw [hv]; exact Submodule.mem_sup_left hwA
      · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact hmem
    have heq : S = A ⊔ B := by rw [← hABD]; exact sup_eq_left.mpr hDle
    rw [heq, hAB, hwxy] at hS
    exact absurd hS (by decide)
  have ht1 : t + z ∈ A ⊔ B := by
    refine add_mem_of_notMem ?_ hnot1
    rw [hAB, span_triple_sup_single, ← hSspan]
    have hDS : D ≤ S := by rw [← hABD]; exact le_sup_right
    exact hDS htD
  -- `t + z` is outside `A`.
  have hnot2 : t + z ∉ A := by
    intro hmem
    have htAC : t ∈ A ⊔ C := by
      have he : t = t + z + z := by rw [add_assoc, add_self_eq_zero_mod2, add_zero]
      rw [he]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hmem)
        (Submodule.mem_sup_right hzC)
    have hDle : D ≤ A ⊔ C := by
      rw [hDt, Submodule.span_le]
      rintro v hv
      rcases hv with hv | hv
      · rw [hv]; exact Submodule.mem_sup_left hwA
      · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact htAC
    have heq : S = A ⊔ C := by rw [← hACD]; exact sup_eq_left.mpr hDle
    rw [heq, hAC, hwxz] at hS
    exact absurd hS (by decide)
  have ht2 : t + z + y ∈ A := by
    refine add_mem_of_notMem ?_ hnot2
    rw [hAx, span_pair_sup_single, ← hAB]
    exact ht1
  -- `t + z + y` is outside `Span{w}`.
  have hnot3 : t + z + y ∉ Submodule.span F2 ({w} : Set W) := by
    intro hmem
    have hwB' : t + z + y ∈ B := by
      have := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwB) hmem
      exact this
    have htBC : t ∈ B ⊔ C := by
      have he : t = t + z + y + y + z := by
        rw [add_assoc (t + z) y y, add_self_eq_zero_mod2, add_zero, add_assoc,
          add_self_eq_zero_mod2, add_zero]
      rw [he]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left hwB') (Submodule.mem_sup_left hyB))
        (Submodule.mem_sup_right hzC)
    have hDle : D ≤ B ⊔ C := by
      rw [hDt, Submodule.span_le]
      rintro v hv
      rcases hv with hv | hv
      · rw [hv]; exact Submodule.mem_sup_left hwB
      · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact htBC
    have heq : S = B ⊔ C := by rw [← hBCD]; exact sup_eq_left.mpr hDle
    rw [heq, hBC, hwyz] at hS
    exact absurd hS (by decide)
  have ht3 : t + z + y + x ∈ Submodule.span F2 ({w} : Set W) := by
    refine add_mem_of_notMem ?_ hnot3
    rw [span_single_sup_single, ← hAx]
    exact ht2
  -- Hence `x + y + z` is `t` or `t + w`, and in either case lies in `D`.
  have hxyzD : x + y + z ∈ D := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht3
    rcases f2_eq_zero_or_one c with h0 | h0 <;> rw [h0] at hc
    · rw [zero_smul] at hc
      have he : x + y + z = t + (t + z + y + x) := by
        have e1 : t + (t + z + y + x) = (t + t) + (z + y + x) := by abel
        rw [e1, add_self_eq_zero_mod2, zero_add]
        abel
      rw [he, ← hc, add_zero]
      exact htD
    · rw [one_smul] at hc
      have he : x + y + z = t + (t + z + y + x) := by
        have e1 : t + (t + z + y + x) = (t + t) + (z + y + x) := by abel
        rw [e1, add_self_eq_zero_mod2, zero_add]
        abel
      rw [he, ← hc]
      exact Submodule.add_mem _ htD hwD
  refine ⟨x, y, z, hind, hAx, hBy, hCz, ?_⟩
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le]
    rintro v hv
    rcases hv with hv | hv
    · rw [hv]; exact hwD
    · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact hxyzD
  · rw [hD]
    exact finrank_span_pair_eq_two_iff'.mpr
      ⟨indep_add_three_ne_zero hind, hw0, indep_ne_add_three hind⟩



omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Over `F₂`, `a + b ≠ 0` says `a ≠ b`. -/
theorem ne_of_add_ne_zero {W : Type*} [AddCommGroup W] [Module F2 W] {a b : W}
    (h : a + b ≠ 0) : a ≠ b := by
  rintro rfl
  exact h (add_self_eq_zero_mod2 a)

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `y + z ≠ 0` for an independent `(w,x,y,z)`. -/
theorem indep_add_two_ne_zero {W : Type*} [AddCommGroup W] [Module F2 W]
    {w x y z : W} (h : LinearIndependent F2 ![w, x, y, z]) : y + z ≠ 0 := by
  have hc := indep_combo_ne_zero h (g := ![0, 0, 1, 1]) (i := 2) (by decide)
  rw [show (∑ j, (![0, 0, 1, 1] : Fin 4 → F2) j • (![w, x, y, z] : Fin 4 → W) j)
      = y + z from by
    rw [Fin.sum_univ_four]
    show (0 : F2) • w + (0 : F2) • x + (1 : F2) • y + (1 : F2) • z = y + z
    rw [zero_smul, zero_smul, one_smul, one_smul, zero_add, zero_add]] at hc
  exact hc

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Adding multiples of the first vector to the others does not change the span. -/
theorem span_quad_shift {W : Type*} [AddCommGroup W] [Module F2 W] (w a b c : W)
    (e1 e2 e3 : F2) :
    Submodule.span F2 ({w, a + e1 • w, b + e2 • w, c + e3 • w} : Set W)
      = Submodule.span F2 ({w, a, b, c} : Set W) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hw : w ∈ Submodule.span F2 ({w, a, b, c} : Set W) :=
      Submodule.subset_span (by simp)
    rcases hv with rfl | rfl | rfl | rfl
    · exact hw
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ hw)
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ hw)
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ hw)
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hw : w ∈ Submodule.span F2 ({w, a + e1 • w, b + e2 • w, c + e3 • w} : Set W) :=
      Submodule.subset_span (by simp)
    have hback : ∀ (u : W) (e : F2),
        u + e • w ∈ Submodule.span F2 ({w, a + e1 • w, b + e2 • w, c + e3 • w} : Set W) →
        u ∈ Submodule.span F2 ({w, a + e1 • w, b + e2 • w, c + e3 • w} : Set W) := by
      intro u e hu
      have h2 := Submodule.add_mem _ hu (Submodule.smul_mem _ e hw)
      rwa [add_assoc, add_self_eq_zero_mod2, add_zero] at h2
    rcases hv with rfl | rfl | rfl | rfl
    · exact hw
    · exact hback _ e1 (Submodule.subset_span (by simp))
    · exact hback _ e2 (Submodule.subset_span (by simp))
    · exact hback _ e3 (Submodule.subset_span (by simp))

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Shifting the second generator of a plane by the first does not change the plane. -/
theorem span_pair_shift {W : Type*} [AddCommGroup W] [Module F2 W] (w a : W) (e : F2) :
    Submodule.span F2 ({w, a + e • w} : Set W) = Submodule.span F2 ({w, a} : Set W) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hw : w ∈ Submodule.span F2 ({w, a} : Set W) := Submodule.subset_span (by simp)
    rcases hv with rfl | rfl
    · exact hw
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ hw)
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hw : w ∈ Submodule.span F2 ({w, a + e • w} : Set W) := Submodule.subset_span (by simp)
    rcases hv with hv | hv
    · rw [hv]; exact hw
    · rw [hv]
      have h2 := Submodule.add_mem _ (Submodule.subset_span
        (show a + e • w ∈ ({w, a + e • w} : Set W) by simp)) (Submodule.smul_mem _ e hw)
      rwa [add_assoc, add_self_eq_zero_mod2, add_zero] at h2

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Shifting preserves independence. -/
theorem indep_quad_shift {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {w a b c : W} (h : LinearIndependent F2 ![w, a, b, c])
    (e1 e2 e3 : F2) :
    LinearIndependent F2 ![w, a + e1 • w, b + e2 • w, c + e3 • w] := by
  rw [linearIndependent_iff_finrank_range]
  have hr1 : Set.range (![w, a + e1 • w, b + e2 • w, c + e3 • w] : Fin 4 → W)
      = ({w, a + e1 • w, b + e2 • w, c + e3 • w} : Set W) := range_fin_four _
  have hr2 : Set.range (![w, a, b, c] : Fin 4 → W) = ({w, a, b, c} : Set W) :=
    range_fin_four _
  rw [hr1, span_quad_shift, ← hr2]
  exact (linearIndependent_iff_finrank_range _).mp h

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **§7.4.6's "`w` in three planes, the fourth meeting one of them" case**.  If a
nonzero `w` lies in `A`, `B`, `C` and a nonzero `u` lies in both `A` and `D`, then in a basis
`(w,x,y,z)` adapted to `A`, `B`, `C` — with `x = u` — the fourth plane is `Span{x, y+z}`,
which is §7.3.8's shape. -/
theorem exists_form738 {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    {A B C D S : Submodule F2 W}
    (hS : Module.finrank F2 S = 4)
    (hA : Module.finrank F2 A = 2) (hB : Module.finrank F2 B = 2)
    (hC : Module.finrank F2 C = 2) (hD : Module.finrank F2 D = 2)
    (hABC : A ⊔ B ⊔ C = S) (hABD : A ⊔ B ⊔ D = S) (hACD : A ⊔ C ⊔ D = S)
    {w : W} (hw0 : w ≠ 0) (hwA : w ∈ A) (hwB : w ∈ B) (hwC : w ∈ C)
    {u : W} (hu0 : u ≠ 0) (huw : u ≠ w) (huA : u ∈ A) (huD : u ∈ D) :
    ∃ x y z : W, LinearIndependent F2 ![w, x, y, z]
      ∧ A = Submodule.span F2 ({w, x} : Set W)
      ∧ B = Submodule.span F2 ({w, y} : Set W)
      ∧ C = Submodule.span F2 ({w, z} : Set W)
      ∧ D = Submodule.span F2 ({x, y + z} : Set W) := by
  classical
  have hAx : A = Submodule.span F2 ({w, u} : Set W) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq
      · rw [hq]; exact hwA
      · rw [hq]; exact huA
    · rw [hA]
      exact finrank_span_pair_eq_two_iff'.mpr ⟨hu0, hw0, fun h => huw h.symm⟩
  obtain ⟨y, hBy, -, -⟩ := exists_plane_basis hB hw0 hwB
  obtain ⟨z, hCz, -, -⟩ := exists_plane_basis hC hw0 hwC
  have hSspan : S = Submodule.span F2 ({w, u, y, z} : Set W) := by
    rw [← hABC, hAx, hBy, hCz, span_pair_sup_pair, span_triple_sup_pair]
  have hind : LinearIndependent F2 ![w, u, y, z] := by
    rw [linearIndependent_iff_finrank_range]
    have hr : Set.range (![w, u, y, z] : Fin 4 → W) = ({w, u, y, z} : Set W) :=
      range_fin_four _
    rw [hr, ← hSspan, hS]
  have hAB : A ⊔ B = Submodule.span F2 ({w, u, y} : Set W) := by
    rw [hAx, hBy, span_pair_sup_pair]
  have hAC : A ⊔ C = Submodule.span F2 ({w, u, z} : Set W) := by
    rw [hAx, hCz, span_pair_sup_pair]
  have hwxy : Module.finrank F2 (Submodule.span F2 ({w, u, y} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 2] (by decide)
  have hwxz : Module.finrank F2 (Submodule.span F2 ({w, u, z} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 3] (by decide)
  obtain ⟨v, hDv, hv0, hvx⟩ := exists_plane_basis hD hu0 huD
  have hDS : D ≤ S := by rw [← hABD]; exact le_sup_right
  have hvD : v ∈ D := by rw [hDv]; exact Submodule.subset_span (by simp)
  have hnot1 : v ∉ Submodule.span F2 ({w, u, y} : Set W) := by
    intro hmem
    have hDle : D ≤ Submodule.span F2 ({w, u, y} : Set W) := by
      rw [hDv, Submodule.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq
      · rw [hq]; exact Submodule.subset_span (by simp)
      · rw [hq]; exact hmem
    rw [← hAB] at hDle
    have heq : S = A ⊔ B := by rw [← hABD]; exact sup_eq_left.mpr hDle
    rw [heq, hAB, hwxy] at hS
    exact absurd hS (by decide)
  have hnot2 : v ∉ Submodule.span F2 ({w, u, z} : Set W) := by
    intro hmem
    have hDle : D ≤ Submodule.span F2 ({w, u, z} : Set W) := by
      rw [hDv, Submodule.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq
      · rw [hq]; exact Submodule.subset_span (by simp)
      · rw [hq]; exact hmem
    rw [← hAC] at hDle
    have heq : S = A ⊔ C := by rw [← hACD]; exact sup_eq_left.mpr hDle
    rw [heq, hAC, hwxz] at hS
    exact absurd hS (by decide)
  have hv1 : v + z ∈ Submodule.span F2 ({w, u, y} : Set W) := by
    refine add_mem_of_notMem ?_ hnot1
    rw [span_triple_sup_single, ← hSspan]
    exact hDS hvD
  have hnot3 : v + z ∉ Submodule.span F2 ({w, u} : Set W) := by
    intro hmem
    refine hnot2 ?_
    have he : v = v + z + z := by rw [add_assoc, add_self_eq_zero_mod2, add_zero]
    rw [he, ← span_pair_sup_single w u z]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hmem)
      (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  have hv2 : v + z + y ∈ Submodule.span F2 ({w, u} : Set W) := by
    refine add_mem_of_notMem ?_ hnot3
    rw [span_pair_sup_single]
    exact hv1
  have hyz : y + z = v + (v + z + y) := by
    have e1 : v + (v + z + y) = (v + v) + (z + y) := by abel
    rw [e1, add_self_eq_zero_mod2, zero_add]
    abel
  have hkey : ∃ e : F2, (y + e • w) + z ∈ D := by
    rcases mem_span_pair_cases hv2 with h | h | h | h
    · refine ⟨0, ?_⟩
      rw [zero_smul, add_zero, hyz, h, add_zero]
      exact hvD
    · refine ⟨1, ?_⟩
      have he : y + (1 : F2) • w + z = v := by
        rw [one_smul, show y + w + z = (y + z) + w from by abel, hyz, h, add_assoc,
          add_self_eq_zero_mod2, add_zero]
      rw [he]
      exact hvD
    · refine ⟨0, ?_⟩
      rw [zero_smul, add_zero, hyz, h]
      exact Submodule.add_mem _ hvD huD
    · refine ⟨1, ?_⟩
      have he : y + (1 : F2) • w + z = v + u := by
        rw [one_smul, show y + w + z = (y + z) + w from by abel, hyz, h,
          show v + (w + u) + w = (v + u) + (w + w) from by abel,
          add_self_eq_zero_mod2, add_zero]
      rw [he]
      exact Submodule.add_mem _ hvD huD
  obtain ⟨e, hyzD⟩ := hkey
  have hind' : LinearIndependent F2 ![w, u, y + e • w, z] := by
    have h := indep_quad_shift hind 0 e 0
    simpa using h
  refine ⟨u, y + e • w, z, hind', hAx, ?_, hCz, ?_⟩
  · rw [hBy]
    exact (span_pair_shift w y e).symm
  · refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq
      · rw [hq]; exact huD
      · rw [hq]; exact hyzD
    · rw [hD]
      refine finrank_span_pair_eq_two_iff'.mpr ⟨indep_add_two_ne_zero hind', hu0, ?_⟩
      refine ne_of_add_ne_zero ?_
      have hne := indep_add_three_ne_zero hind'
      rwa [add_assoc] at hne

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Over `F₂`, `a + b = 0` says `a = b`. -/
theorem eq_of_add_eq_zero_mod2 {W : Type*} [AddCommGroup W] [Module F2 W] {a b : W}
    (h : a + b = 0) : a = b := by
  have e : a = (a + b) + b := by rw [add_assoc, add_self_eq_zero_mod2, add_zero]
  rw [e, h, zero_add]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Two distinct members of an independent family do not sum to zero. -/
theorem indep_add_ne_zero_of_ne {W : Type*} [AddCommGroup W] [Module F2 W] {n : ℕ}
    {v : Fin n → W} (h : LinearIndependent F2 v) {i j : Fin n} (hij : i ≠ j) :
    v i + v j ≠ 0 := by
  intro hz
  exact hij (h.injective (eq_of_add_eq_zero_mod2 hz))

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **§7.4.6's "`w` in three planes, the fourth meeting none of them" case** — the orbit
`Grassmann/NonExpanding/ERRATA.md`'s E75 records as missing.  In a basis `(w,x,y,z)` adapted
to `A`, `B`, `C` the
fourth plane is `Span{x+y, y+z}`, which is §7.3.9's shape. -/
theorem exists_form739 {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    {A B C D S : Submodule F2 W}
    (hS : Module.finrank F2 S = 4)
    (hA : Module.finrank F2 A = 2) (hB : Module.finrank F2 B = 2)
    (hC : Module.finrank F2 C = 2) (hD : Module.finrank F2 D = 2)
    (hABC : A ⊔ B ⊔ C = S) (hDS : D ≤ S)
    {w : W} (hw0 : w ≠ 0) (hwA : w ∈ A) (hwB : w ∈ B) (hwC : w ∈ C)
    (hDA : ∀ q : W, q ∈ D → q ∈ A → q = 0)
    (hDB : ∀ q : W, q ∈ D → q ∈ B → q = 0)
    (hDC : ∀ q : W, q ∈ D → q ∈ C → q = 0) :
    ∃ x y z : W, LinearIndependent F2 ![w, x, y, z]
      ∧ A = Submodule.span F2 ({w, x} : Set W)
      ∧ B = Submodule.span F2 ({w, y} : Set W)
      ∧ C = Submodule.span F2 ({w, z} : Set W)
      ∧ D = Submodule.span F2 ({x + y, y + z} : Set W) := by
  classical
  obtain ⟨x, hAx, -, -⟩ := exists_plane_basis hA hw0 hwA
  obtain ⟨y, hBy, -, -⟩ := exists_plane_basis hB hw0 hwB
  obtain ⟨z, hCz, -, -⟩ := exists_plane_basis hC hw0 hwC
  have hSspan : S = Submodule.span F2 ({w, x, y, z} : Set W) := by
    rw [← hABC, hAx, hBy, hCz, span_pair_sup_pair, span_triple_sup_pair]
  have hind : LinearIndependent F2 ![w, x, y, z] := by
    rw [linearIndependent_iff_finrank_range]
    have hr : Set.range (![w, x, y, z] : Fin 4 → W) = ({w, x, y, z} : Set W) :=
      range_fin_four _
    rw [hr, ← hSspan, hS]
  have hAB : A ⊔ B = Submodule.span F2 ({w, x, y} : Set W) := by
    rw [hAx, hBy, span_pair_sup_pair]
  have hAC : A ⊔ C = Submodule.span F2 ({w, x, z} : Set W) := by
    rw [hAx, hCz, span_pair_sup_pair]
  have hwxy : Module.finrank F2 (Submodule.span F2 ({w, x, y} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 2] (by decide)
  have hwxz : Module.finrank F2 (Submodule.span F2 ({w, x, z} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 3] (by decide)
  -- Each of the two hyperplanes meets `D` in a nonzero vector.
  have hcount : ∀ H : Submodule F2 W, H ≤ S → Module.finrank F2 H = 3 →
      ∃ p : W, p ∈ D ∧ p ∈ H ∧ p ≠ 0 := by
    intro H hHS hH3
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq D H
    have hmono := Submodule.finrank_mono (sup_le hDS hHS)
    rw [hS] at hmono
    rw [hD, hH3] at hsum
    have hne : D ⊓ H ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hsum
      omega
    obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨p, (Submodule.mem_inf.mp hp).1, (Submodule.mem_inf.mp hp).2, hp0⟩
  -- The shape of such a vector.
  have hextract : ∀ (P : Submodule F2 W) (t : W), P = Submodule.span F2 ({w, t} : Set W) →
      (∀ q : W, q ∈ D → q ∈ P → q = 0) →
      ∀ p : W, p ∈ D → p ≠ 0 → p ∈ Submodule.span F2 ({w, x, t} : Set W) →
      ∃ c : F2, p = (x + c • w) + t := by
    intro P t hPt hDP p hpD hp0 hpH
    have hpA : p ∉ A := fun hm => hp0 (hDA p hpD hm)
    have hpP : p ∉ P := fun hm => hp0 (hDP p hpD hm)
    have h1 : p + t ∈ A := by
      refine add_mem_of_notMem ?_ hpA
      rw [hAx, span_pair_sup_single]
      exact hpH
    have h2 : p + t ∉ Submodule.span F2 ({w} : Set W) := by
      intro hm
      refine hpP ?_
      have he : p = p + t + t := by rw [add_assoc, add_self_eq_zero_mod2, add_zero]
      rw [he, hPt, ← span_single_sup_single w t]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hm)
        (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    have h3 : p + t + x ∈ Submodule.span F2 ({w} : Set W) := by
      refine add_mem_of_notMem ?_ h2
      rw [span_single_sup_single, ← hAx]
      exact h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h3
    refine ⟨c, ?_⟩
    have he : (x + c • w) + t = p := by
      rw [hc, show x + (p + t + x) + t = (x + x) + ((t + t) + p) from by abel,
        add_self_eq_zero_mod2, add_self_eq_zero_mod2, zero_add, zero_add]
    exact he.symm
  have hABleS : A ⊔ B ≤ S := by rw [← hABC]; exact le_sup_left
  have hACleS : A ⊔ C ≤ S := by
    rw [← hABC]
    exact sup_le (le_sup_of_le_left le_sup_left) le_sup_right
  obtain ⟨p, hpD, hpH, hp0⟩ := hcount (Submodule.span F2 ({w, x, y} : Set W))
    (by rw [← hAB]; exact hABleS) hwxy
  obtain ⟨q, hqD, hqH, hq0⟩ := hcount (Submodule.span F2 ({w, x, z} : Set W))
    (by rw [← hAC]; exact hACleS) hwxz
  obtain ⟨a, hpe⟩ := hextract B y hBy hDB p hpD hp0 hpH
  obtain ⟨b, hqe⟩ := hextract C z hCz hDC q hqD hq0 hqH
  have hind' : LinearIndependent F2 ![w, x + a • w, y, z + (a + b) • w] := by
    have h := indep_quad_shift hind a 0 (a + b)
    simpa using h
  have hpq : p + q = y + (z + (a + b) • w) := by
    rw [hpe, hqe, add_smul,
      show (x + a • w + y) + (x + b • w + z)
        = (x + x) + (y + (z + (a • w + b • w))) from by abel,
      add_self_eq_zero_mod2, zero_add]
  refine ⟨x + a • w, y, z + (a + b) • w, hind', ?_, hBy, ?_, ?_⟩
  · rw [hAx]; exact (span_pair_shift w x a).symm
  · rw [hCz]; exact (span_pair_shift w z (a + b)).symm
  · refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with hr | hr
      · rw [hr, ← hpe]; exact hpD
      · rw [hr, ← hpq]; exact Submodule.add_mem _ hpD hqD
    · rw [hD]
      refine finrank_span_pair_eq_two_iff'.mpr
        ⟨indep_add_ne_zero_of_ne hind' (i := 2) (j := 3) (by decide),
         indep_add_ne_zero_of_ne hind' (i := 1) (j := 2) (by decide), ?_⟩
      refine ne_of_add_ne_zero ?_
      have hne := indep_add_ne_zero_of_ne hind' (i := 1) (j := 3) (by decide)
      intro hzero
      refine hne ?_
      have hcomb : (x + a • w + y) + (y + (z + (a + b) • w))
          = (y + y) + ((x + a • w) + (z + (a + b) • w)) := by abel
      rw [hcomb, add_self_eq_zero_mod2, zero_add] at hzero
      exact hzero

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `⟨a, b⟩ ⊔ ⟨b, c⟩ = ⟨a, b, c⟩`: `span_pair_sup_pair` with the shared vector second. -/
theorem span_pair_sup_pair' {W : Type*} [AddCommGroup W] [Module F2 W] (a b c : W) :
    Submodule.span F2 ({a, b} : Set W) ⊔ Submodule.span F2 ({b, c} : Set W)
      = Submodule.span F2 ({a, b, c} : Set W) := by
  have hset : ({a, b} : Set W) ∪ {b, c} = {a, b, c} := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← Submodule.span_union, hset]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `⟨a, b, c⟩ ⊔ ⟨b, e⟩ = ⟨a, b, c, e⟩`. -/
theorem span_triple_sup_pair' {W : Type*} [AddCommGroup W] [Module F2 W] (a b c e : W) :
    Submodule.span F2 ({a, b, c} : Set W) ⊔ Submodule.span F2 ({b, e} : Set W)
      = Submodule.span F2 ({a, b, c, e} : Set W) := by
  have hset : ({a, b, c} : Set W) ∪ {b, e} = {a, b, c, e} := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← Submodule.span_union, hset]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- `w + x + y + z ≠ 0` for an independent `(w,x,y,z)`. -/
theorem indep_sum_four_ne_zero {W : Type*} [AddCommGroup W] [Module F2 W]
    {w x y z : W} (h : LinearIndependent F2 ![w, x, y, z]) : w + x + y + z ≠ 0 := by
  have hc := indep_combo_ne_zero h (g := ![1, 1, 1, 1]) (i := 0) (by decide)
  rw [show (∑ j, (![1, 1, 1, 1] : Fin 4 → F2) j • (![w, x, y, z] : Fin 4 → W) j)
      = w + x + y + z from by
    rw [Fin.sum_univ_four]
    show (1 : F2) • w + (1 : F2) • x + (1 : F2) • y + (1 : F2) • z = w + x + y + z
    rw [one_smul, one_smul, one_smul, one_smul]] at hc
  exact hc

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Shifting the last two vectors by the first two does not change the span. -/
theorem span_quad_shift2 {W : Type*} [AddCommGroup W] [Module F2 W] (w x y z : W)
    (e1 e2 : F2) :
    Submodule.span F2 ({w, x, y + e1 • w, z + e2 • x} : Set W)
      = Submodule.span F2 ({w, x, y, z} : Set W) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hw : w ∈ Submodule.span F2 ({w, x, y, z} : Set W) := Submodule.subset_span (by simp)
    have hx : x ∈ Submodule.span F2 ({w, x, y, z} : Set W) := Submodule.subset_span (by simp)
    rcases hv with rfl | rfl | rfl | rfl
    · exact hw
    · exact hx
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ hw)
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ hx)
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hw : w ∈ Submodule.span F2 ({w, x, y + e1 • w, z + e2 • x} : Set W) :=
      Submodule.subset_span (by simp)
    have hx : x ∈ Submodule.span F2 ({w, x, y + e1 • w, z + e2 • x} : Set W) :=
      Submodule.subset_span (by simp)
    have hback : ∀ (u r : W) (e : F2),
        r ∈ Submodule.span F2 ({w, x, y + e1 • w, z + e2 • x} : Set W) →
        u + e • r ∈ Submodule.span F2 ({w, x, y + e1 • w, z + e2 • x} : Set W) →
        u ∈ Submodule.span F2 ({w, x, y + e1 • w, z + e2 • x} : Set W) := by
      intro u r e hr hu
      have h2 := Submodule.add_mem _ hu (Submodule.smul_mem _ e hr)
      rwa [add_assoc, add_self_eq_zero_mod2, add_zero] at h2
    rcases hv with rfl | rfl | rfl | rfl
    · exact hw
    · exact hx
    · exact hback _ w e1 hw (Submodule.subset_span (by simp))
    · exact hback _ x e2 hx (Submodule.subset_span (by simp))

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **Shearing keeps a quadruple independent.**  Adding multiples of `w` to `y` and of `x`
to `z` is a unipotent change of basis, so the span is unchanged.  This is what lets the
Fourier shift of §7.3 be applied without leaving the independent stratum. -/
theorem indep_quad_shift2 {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {w x y z : W} (h : LinearIndependent F2 ![w, x, y, z])
    (e1 e2 : F2) : LinearIndependent F2 ![w, x, y + e1 • w, z + e2 • x] := by
  rw [linearIndependent_iff_finrank_range]
  have hr1 : Set.range (![w, x, y + e1 • w, z + e2 • x] : Fin 4 → W)
      = ({w, x, y + e1 • w, z + e2 • x} : Set W) := range_fin_four _
  have hr2 : Set.range (![w, x, y, z] : Fin 4 → W) = ({w, x, y, z} : Set W) := range_fin_four _
  rw [hr1, span_quad_shift2, ← hr2]
  exact (linearIndependent_iff_finrank_range _).mp h

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **§7.4.6's "no point in three planes" case** — the configuration
`Grassmann/NonExpanding/ERRATA.md`'s E76 records as escaping Lemma 7.15.  The star centre `A = Span{w,x}` distributes its three
nonzero points among the other planes: `w ∈ B`, `x ∈ C`, `w+x ∈ D`.  Then in an adapted
basis `D = Span{w+x, y+z}`, which is §7.3.10's shape. -/
theorem exists_form7310 {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    {A B C D S : Submodule F2 W}
    (hS : Module.finrank F2 S = 4)
    (hB : Module.finrank F2 B = 2) (hC : Module.finrank F2 C = 2)
    (hD : Module.finrank F2 D = 2)
    (hABC : A ⊔ B ⊔ C = S) (hABD : A ⊔ B ⊔ D = S) (hACD : A ⊔ C ⊔ D = S)
    {w x : W} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hAwx : A = Submodule.span F2 ({w, x} : Set W))
    (hwB : w ∈ B) (hxC : x ∈ C) (hwxD : w + x ∈ D) :
    ∃ y z : W, LinearIndependent F2 ![w, x, y, z]
      ∧ B = Submodule.span F2 ({w, y} : Set W)
      ∧ C = Submodule.span F2 ({x, z} : Set W)
      ∧ D = Submodule.span F2 ({w + x, y + z} : Set W) := by
  classical
  obtain ⟨y, hBy, -, -⟩ := exists_plane_basis hB hw0 hwB
  obtain ⟨z, hCz, -, -⟩ := exists_plane_basis hC hx0 hxC
  have hAB : A ⊔ B = Submodule.span F2 ({w, x, y} : Set W) := by
    rw [hAwx, hBy, span_pair_sup_pair]
  have hSspan : S = Submodule.span F2 ({w, x, y, z} : Set W) := by
    rw [← hABC, hAB, hCz, span_triple_sup_pair']
  have hind : LinearIndependent F2 ![w, x, y, z] := by
    rw [linearIndependent_iff_finrank_range]
    have hr : Set.range (![w, x, y, z] : Fin 4 → W) = ({w, x, y, z} : Set W) :=
      range_fin_four _
    rw [hr, ← hSspan, hS]
  have hAC : A ⊔ C = Submodule.span F2 ({w, x, z} : Set W) := by
    rw [hAwx, hCz, span_pair_sup_pair']
  have hwxy3 : Module.finrank F2 (Submodule.span F2 ({w, x, y} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 2] (by decide)
  have hwxz3 : Module.finrank F2 (Submodule.span F2 ({w, x, z} : Set W)) = 3 :=
    finrank_span_triple_of_indep hind ![0, 1, 3] (by decide)
  have hwx0 : w + x ≠ 0 := indep_add_ne_zero_of_ne hind (i := 0) (j := 1) (by decide)
  obtain ⟨t, hDt, -, -⟩ := exists_plane_basis hD hwx0 hwxD
  have hDS : D ≤ S := by rw [← hABD]; exact le_sup_right
  have htD : t ∈ D := by rw [hDt]; exact Submodule.subset_span (by simp)
  have hnot1 : t ∉ Submodule.span F2 ({w, x, y} : Set W) := by
    intro hmem
    have hDle : D ≤ Submodule.span F2 ({w, x, y} : Set W) := by
      rw [hDt, Submodule.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with hr | hr
      · rw [hr]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [hr]; exact hmem
    rw [← hAB] at hDle
    have heq : S = A ⊔ B := by rw [← hABD]; exact sup_eq_left.mpr hDle
    rw [heq, hAB, hwxy3] at hS
    exact absurd hS (by decide)
  have hnot2 : t ∉ Submodule.span F2 ({w, x, z} : Set W) := by
    intro hmem
    have hDle : D ≤ Submodule.span F2 ({w, x, z} : Set W) := by
      rw [hDt, Submodule.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with hr | hr
      · rw [hr]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · rw [hr]; exact hmem
    rw [← hAC] at hDle
    have heq : S = A ⊔ C := by rw [← hACD]; exact sup_eq_left.mpr hDle
    rw [heq, hAC, hwxz3] at hS
    exact absurd hS (by decide)
  have ht1 : t + z ∈ Submodule.span F2 ({w, x, y} : Set W) := by
    refine add_mem_of_notMem ?_ hnot1
    rw [span_triple_sup_single, ← hSspan]
    exact hDS htD
  have hnot3 : t + z ∉ Submodule.span F2 ({w, x} : Set W) := by
    intro hmem
    refine hnot2 ?_
    have he : t = t + z + z := by rw [add_assoc, add_self_eq_zero_mod2, add_zero]
    rw [he, ← span_pair_sup_single w x z]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hmem)
      (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
  have ht2 : t + z + y ∈ Submodule.span F2 ({w, x} : Set W) := by
    refine add_mem_of_notMem ?_ hnot3
    rw [span_pair_sup_single]
    exact ht1
  have htzy : y + z = t + (t + z + y) := by
    have e1 : t + (t + z + y) = (t + t) + (z + y) := by abel
    rw [e1, add_self_eq_zero_mod2, zero_add]
    abel
  have hkey : ∃ e1 e2 : F2, (y + e1 • w) + (z + e2 • x) ∈ D := by
    rcases mem_span_pair_cases ht2 with h | h | h | h
    · refine ⟨0, 0, ?_⟩
      rw [zero_smul, zero_smul, add_zero, add_zero, htzy, h, add_zero]
      exact htD
    · refine ⟨1, 0, ?_⟩
      have he : (y + (1 : F2) • w) + (z + (0 : F2) • x) = t := by
        rw [one_smul, zero_smul, add_zero, show y + w + z = (y + z) + w from by abel,
          htzy, h, add_assoc, add_self_eq_zero_mod2, add_zero]
      rw [he]; exact htD
    · refine ⟨0, 1, ?_⟩
      have he : (y + (0 : F2) • w) + (z + (1 : F2) • x) = t := by
        rw [zero_smul, one_smul, add_zero, show y + (z + x) = (y + z) + x from by abel,
          htzy, h, add_assoc, add_self_eq_zero_mod2, add_zero]
      rw [he]; exact htD
    · refine ⟨0, 0, ?_⟩
      have he : (y + (0 : F2) • w) + (z + (0 : F2) • x) = t + (w + x) := by
        rw [zero_smul, zero_smul, add_zero, add_zero, htzy, h]
      rw [he]
      exact Submodule.add_mem _ htD hwxD
  obtain ⟨e1, e2, hyzD⟩ := hkey
  have hind' : LinearIndependent F2 ![w, x, y + e1 • w, z + e2 • x] :=
    indep_quad_shift2 hind e1 e2
  refine ⟨y + e1 • w, z + e2 • x, hind', ?_, ?_, ?_⟩
  · rw [hBy]; exact (span_pair_shift w y e1).symm
  · rw [hCz]; exact (span_pair_shift x z e2).symm
  · refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with hr | hr
      · rw [hr]; exact hwxD
      · rw [hr]; exact hyzD
    · rw [hD]
      refine finrank_span_pair_eq_two_iff'.mpr
        ⟨indep_add_ne_zero_of_ne hind' (i := 2) (j := 3) (by decide), hwx0, ?_⟩
      refine ne_of_add_ne_zero ?_
      have hne := indep_sum_four_ne_zero hind'
      intro hzero
      refine hne ?_
      rw [show w + x + (y + e1 • w) + (z + e2 • x)
          = (w + x) + ((y + e1 • w) + (z + e2 • x)) from by abel]
      exact hzero


omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Three distinct indices of `Fin 4` are one of the four unordered triples.  Stating it
once keeps the §7.4 case analysis from repeating a twelve-way `fin_cases`. -/
theorem triple_cases {A : Type*} (P : Fin 4 → A → Prop) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : A)
    (h : P i v ∧ P j v ∧ P k v) :
    (P 0 v ∧ P 1 v ∧ P 2 v) ∨ (P 0 v ∧ P 1 v ∧ P 3 v)
    ∨ (P 0 v ∧ P 2 v ∧ P 3 v) ∨ (P 1 v ∧ P 2 v ∧ P 3 v) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- If all four triples of the four planes join to `S`, then so does any triple —
`triple_cases` applied to the join. -/
theorem triple_sup_cases {A : Type*} [Lattice A] (P : Fin 4 → A) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (S : A)
    (e012 : P 0 ⊔ P 1 ⊔ P 2 = S) (e013 : P 0 ⊔ P 1 ⊔ P 3 = S)
    (e023 : P 0 ⊔ P 2 ⊔ P 3 = S) (e123 : P 1 ⊔ P 2 ⊔ P 3 = S) :
    P i ⊔ P j ⊔ P k = S := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | (rw [← e012]; ac_rfl)
      | (rw [← e013]; ac_rfl)
      | (rw [← e023]; ac_rfl)
      | (rw [← e123]; ac_rfl)


omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The four planes of a shape, indexed by the blocks. -/
def planeOf {d : ℕ} (Mx : Fin 8 → Fin d → F2) (i : Fin 4) : Submodule F2 (Fin d → F2) :=
  Submodule.span F2 ({Mx (blockFst i), Mx (blockSnd i)} : Set (Fin d → F2))

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Permuting the blocks permutes the four planes. -/
theorem planeOf_permBlocks {d : ℕ} (σ : Equiv.Perm (Fin 4)) (Mx : Fin 8 → Fin d → F2)
    (i : Fin 4) : planeOf (permBlocks σ Mx) i = planeOf Mx (σ i) :=
  span_permBlocks σ Mx i

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- In a good shape each of the four blocks spans a plane — that is what `OctoGood` says. -/
theorem finrank_planeOf {d : ℕ} {Mx : Fin 8 → Fin d → F2} (hgood : OctoGood Mx) (i : Fin 4) :
    Module.finrank F2 (planeOf Mx i) = 2 := by
  fin_cases i
  exacts [hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- The four planes together span the whole shape. -/
theorem sup_planeOf {d : ℕ} (Mx : Fin 8 → Fin d → F2) :
    planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3
      = Submodule.span F2 (Set.range Mx) := by
  classical
  refine le_antisymm ?_ ?_
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;> rw [planeOf, Submodule.span_le] <;>
      intro v hv <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv <;>
      rcases hv with hv | hv <;> rw [hv] <;> exact Submodule.subset_span ⟨_, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have h0 : ∀ i : Fin 4, planeOf Mx i
        ≤ planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3 := by
      intro i
      fin_cases i
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
    have hin : ∀ i : Fin 4, Mx (blockFst i) ∈ planeOf Mx i ∧ Mx (blockSnd i) ∈ planeOf Mx i := by
      intro i
      exact ⟨Submodule.subset_span (Set.mem_insert _ _),
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    fin_cases b
    exacts [h0 0 (hin 0).1, h0 0 (hin 0).2, h0 1 (hin 1).1, h0 1 (hin 1).2,
      h0 2 (hin 2).1, h0 2 (hin 2).2, h0 3 (hin 3).1, h0 3 (hin 3).2]

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Each plane sits inside the shape's span. -/
theorem planeOf_le_span_range {d : ℕ} (Mx : Fin 8 → Fin d → F2) (i : Fin 4) :
    planeOf Mx i ≤ Submodule.span F2 (Set.range Mx) := by
  rw [← sup_planeOf Mx]
  fin_cases i
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  · exact le_sup_of_le_left le_sup_right
  · exact le_sup_right

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Dropping the first block leaves the join of the other three planes.  §7.3.9 splits the
octuple along exactly this line. -/
theorem restSpan01 {d : ℕ} (Mx : Fin 8 → Fin d → F2) :
    Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ 0 ∧ b ≠ 1})
      = planeOf Mx 1 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨b, ⟨h0, h1⟩, rfl⟩
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_insert _ _)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_insert _ _)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · have hmem : ∀ b : Fin 8, b ≠ 0 → b ≠ 1 →
        Mx b ∈ Submodule.span F2 (Mx '' {b : Fin 8 | b ≠ 0 ∧ b ≠ 1}) :=
      fun b h0 h1 => Submodule.subset_span ⟨b, ⟨h0, h1⟩, rfl⟩
    refine sup_le (sup_le ?_ ?_) ?_ <;> rw [planeOf, Submodule.span_le] <;> intro v hv <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    · rcases hv with hv | hv
      · rw [hv]; exact hmem 2 (by decide) (by decide)
      · rw [hv]; exact hmem 3 (by decide) (by decide)
    · rcases hv with hv | hv
      · rw [hv]; exact hmem 4 (by decide) (by decide)
      · rw [hv]; exact hmem 5 (by decide) (by decide)
    · rcases hv with hv | hv
      · rw [hv]; exact hmem 6 (by decide) (by decide)
      · rw [hv]; exact hmem 7 (by decide) (by decide)

/-- **Lemma 7.14 in the plane picture.**  If three of the four planes fail to span the row
space, the block they leave out carries a free direction and the class average vanishes. -/
theorem avg_octoWeight_eq_zero_of_triple_lt {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    {r : ℕ} (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = r)
    (hlt : Module.finrank F2 (planeOf Mx 1 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3
      : Submodule F2 (Fin d → F2)) < r) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b))) = 0 := by
  refine avg_octoWeight_eq_zero_of_notLe hell hk F Mx 0 1 (Or.inl ⟨rfl, rfl⟩) ?_
  refine notLe_of_finrank_lt Mx 0 1 hrank ?_
  rw [restSpan01]
  exact hlt

/-- The same, after relabelling the blocks. -/
theorem avg_octoWeight_eq_zero_of_triple_lt' {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    (σ : Equiv.Perm (Fin 4)) {r : ℕ}
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = r)
    (hlt : Module.finrank F2
      (planeOf Mx (σ 1) ⊔ planeOf Mx (σ 2) ⊔ planeOf Mx (σ 3)
        : Submodule F2 (Fin d → F2)) < r) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b))) = 0 := by
  rw [← avg_octoWeight_permBlocks ell F Mx σ]
  refine avg_octoWeight_eq_zero_of_triple_lt hell hk F _ (r := r) ?_ ?_
  · rw [span_range_permBlocks]; exact hrank
  · rw [planeOf_permBlocks, planeOf_permBlocks, planeOf_permBlocks]; exact hlt

/-! ### The four canonical class averages of §7.3.7–§7.3.10

Each of §7.3.7–§7.3.10 bounds one average of four `f_{≈2}` values over a specific incidence
pattern.  Naming the four here lets `classBound` state the `d = 4` bound in a single line, and
lets each section be proved in isolation against its own name. -/

/-- §7.3.7's canonical class average. -/
noncomputable def classAvg737 (ell : ℕ) (F : GrVertex ell V → ℝ) : ℝ :=
  Probability.avg (fun q : V × (V × V × V) =>
    fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
      * fApprox2 ell F q.1 q.2.2.2
      * fApprox2 ell F q.1 (q.2.1 + q.2.2.1 + q.2.2.2))

/-- §7.3.8's canonical class average. -/
noncomputable def classAvg738 (ell : ℕ) (F : GrVertex ell V → ℝ) : ℝ :=
  Probability.avg (fun q : V × (V × V × V) =>
    fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
      * fApprox2 ell F q.1 q.2.2.2
      * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))

/-- §7.3.9's canonical class average (errata E75). -/
noncomputable def classAvg739 (ell : ℕ) (F : GrVertex ell V → ℝ) : ℝ :=
  Probability.avg (fun q : V × (V × V × V) =>
    fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
      * fApprox2 ell F q.1 q.2.2.2
      * fApprox2 ell F (q.2.1 + q.2.2.1) (q.2.2.1 + q.2.2.2))

/-- §7.3.10's canonical class average (errata E76). -/
noncomputable def classAvg7310 (ell : ℕ) (F : GrVertex ell V → ℝ) : ℝ :=
  Probability.avg (fun q : V × (V × V × V) =>
    fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
      * fApprox2 ell F q.2.1 q.2.2.2
      * fApprox2 ell F (q.1 + q.2.1) (q.2.2.1 + q.2.2.2))

/-- `‖f_{≈2}‖₂²`. -/
noncomputable def classNormSq (ell : ℕ) (F : GrVertex ell V → ℝ) : ℝ :=
  Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)

/-! #### Four planes in a `4`-space: a triangle, a star, or a matching

The `d = 4` classification turns on one combinatorial fact.  If no three of the four planes
share a nonzero point — `no_triangle` rules out one shape, `star_points` the other — then the
pairwise-intersection pattern must contain two disjoint pairs
(`matching_of_no_triangle_no_star`).  That dichotomy is what §7.3.7 and §7.3.8 exist to
bound. -/

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Two transversal planes of a `4`-space span it. -/
theorem finrank_sup_eq_four_of_inf_bot {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {A B : Submodule F2 W}
    (hA : Module.finrank F2 A = 2) (hB : Module.finrank F2 B = 2) (hAB : A ⊓ B = ⊥) :
    Module.finrank F2 (A ⊔ B : Submodule F2 W) = 4 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hA, hB, hAB, finrank_bot] at h
  omega

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Two planes spanning a `4`-space are transversal. -/
theorem inf_eq_bot_of_sup_eq {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {A B S : Submodule F2 W}
    (hA : Module.finrank F2 A = 2) (hB : Module.finrank F2 B = 2)
    (hS : Module.finrank F2 S = 4) (hAB : A ⊔ B = S) : A ⊓ B = ⊥ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hA, hB, hAB, hS] at h
  have h0 : Module.finrank F2 (A ⊓ B : Submodule F2 W) = 0 := by omega
  exact Submodule.finrank_eq_zero.mp h0

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- A plane spanned by two of its distinct nonzero points. -/
theorem eq_span_pair_of_mem {W : Type*} [AddCommGroup W] [Module F2 W]
    [FiniteDimensional F2 W] {A : Submodule F2 W} (hA : Module.finrank F2 A = 2)
    {p q : W} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A) :
    A = Submodule.span F2 ({p, q} : Set W) := by
  classical
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with hr | hr
    · rw [hr]; exact hpA
    · rw [hr]; exact hqA
  · rw [hA]
    exact finrank_span_pair_eq_two_iff'.mpr ⟨hq0, hp0, hpq⟩

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **No triangle.**  If `A` meets `B` and `C` nontrivially but no nonzero vector lies in all
three, then `B` and `C` are transversal.  (Otherwise `A ≤ B ⊔ C` and the triple would span
only `B ⊔ C`, of dimension at most three.) -/
theorem no_triangle {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    {A B C S : Submodule F2 W} (hS : Module.finrank F2 S = 4)
    (hA : Module.finrank F2 A = 2) (hB : Module.finrank F2 B = 2)
    (hC : Module.finrank F2 C = 2) (hABC : A ⊔ B ⊔ C = S)
    (hnc : ∀ v : W, v ≠ 0 → v ∈ A → v ∈ B → v ∉ C)
    (hAB : A ⊓ B ≠ ⊥) (hAC : A ⊓ C ≠ ⊥) : B ⊓ C = ⊥ := by
  classical
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hAB
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).mp hAC
  have hpA := (Submodule.mem_inf.mp hp).1
  have hpB := (Submodule.mem_inf.mp hp).2
  have hqA := (Submodule.mem_inf.mp hq).1
  have hqC := (Submodule.mem_inf.mp hq).2
  have hpq : p ≠ q := by
    rintro rfl
    exact hnc p hp0 hpA hpB hqC
  have hAspan : A = Submodule.span F2 ({p, q} : Set W) :=
    eq_span_pair_of_mem hA hp0 hq0 hpq hpA hqA
  have hAle : A ≤ B ⊔ C := by
    rw [hAspan, Submodule.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with hr | hr
    · rw [hr]; exact Submodule.mem_sup_left hpB
    · rw [hr]; exact Submodule.mem_sup_right hqC
  have hsimp : A ⊔ B ⊔ C = B ⊔ C :=
    le_antisymm (sup_le (sup_le hAle le_sup_left) le_sup_right)
      (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  exact inf_eq_bot_of_sup_eq hB hC hS (by rw [← hsimp]; exact hABC)

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **The star centre's three points.**  If `A` meets each of `B`, `C`, `D` nontrivially and
no nonzero vector lies in three of the four planes, then `A`'s three nonzero points are
distributed one to each. -/
theorem star_points {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    {A B C D : Submodule F2 W} (hA : Module.finrank F2 A = 2)
    (hAB : A ⊓ B ≠ ⊥) (hAC : A ⊓ C ≠ ⊥) (hAD : A ⊓ D ≠ ⊥)
    (hncBC : ∀ v : W, v ≠ 0 → v ∈ A → v ∈ B → v ∉ C)
    (hncBD : ∀ v : W, v ≠ 0 → v ∈ A → v ∈ B → v ∉ D)
    (hncCD : ∀ v : W, v ≠ 0 → v ∈ A → v ∈ C → v ∉ D) :
    ∃ w x : W, w ≠ 0 ∧ x ≠ 0 ∧ A = Submodule.span F2 ({w, x} : Set W)
      ∧ w ∈ B ∧ x ∈ C ∧ w + x ∈ D := by
  classical
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hAB
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).mp hAC
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp hAD
  have hpA := (Submodule.mem_inf.mp hp).1
  have hpB := (Submodule.mem_inf.mp hp).2
  have hqA := (Submodule.mem_inf.mp hq).1
  have hqC := (Submodule.mem_inf.mp hq).2
  have hrA := (Submodule.mem_inf.mp hr).1
  have hrD := (Submodule.mem_inf.mp hr).2
  have hpq : p ≠ q := by rintro rfl; exact hncBC p hp0 hpA hpB hqC
  have hpr : p ≠ r := by rintro rfl; exact hncBD p hp0 hpA hpB hrD
  have hqr : q ≠ r := by rintro rfl; exact hncCD q hq0 hqA hqC hrD
  have hAspan : A = Submodule.span F2 ({p, q} : Set W) :=
    eq_span_pair_of_mem hA hp0 hq0 hpq hpA hqA
  have hrmem : r ∈ Submodule.span F2 ({p, q} : Set W) := by rw [← hAspan]; exact hrA
  rcases mem_span_pair_cases hrmem with h | h | h | h
  · exact absurd h hr0
  · exact absurd h.symm hpr
  · exact absurd h.symm hqr
  · exact ⟨p, q, hp0, hq0, hAspan, hpB, hqC, by rw [← h]; exact hrD⟩

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- **The propositional core of §7.4.6's last step.**  Write `t i j` for "the planes `i` and
`j` are transversal".  If no three planes share a point (so any two non-transversal pairs at
a common vertex force the opposite pair transversal) and no plane meets all three others,
then one of the three pairings is transversal on both halves — which is exactly what Lemma
7.15 needs. -/
theorem matching_of_no_triangle_no_star {t01 t02 t03 t12 t13 t23 : Prop}
    (n0 : ¬t01 → ¬t02 → t12) (n2 : ¬t02 → ¬t03 → t23)
    (n4 : ¬t01 → ¬t13 → t03) (n5 : ¬t12 → ¬t13 → t23)
    (s0 : t01 ∨ t02 ∨ t03) (s1 : t01 ∨ t12 ∨ t13)
    (s2 : t02 ∨ t12 ∨ t23) (s3 : t03 ∨ t13 ∨ t23) :
    (t01 ∧ t23) ∨ (t02 ∧ t13) ∨ (t03 ∧ t12) := by
  classical
  by_cases h23 : t23
  · by_cases h01 : t01
    · exact Or.inl ⟨h01, h23⟩
    · by_cases h02 : t02
      · by_cases h13 : t13
        · exact Or.inr (Or.inl ⟨h02, h13⟩)
        · have h03 : t03 := n4 h01 h13
          have h12 : t12 := by
            rcases s1 with h | h | h
            exacts [absurd h h01, h, absurd h h13]
          exact Or.inr (Or.inr ⟨h03, h12⟩)
      · have h12 : t12 := n0 h01 h02
        by_cases h03 : t03
        · exact Or.inr (Or.inr ⟨h03, h12⟩)
        · rcases s0 with h | h | h
          exacts [absurd h h01, absurd h h02, absurd h h03]
  · have h1 : t02 ∨ t03 := by
      by_cases h02 : t02
      · exact Or.inl h02
      · by_cases h03 : t03
        · exact Or.inr h03
        · exact absurd (n2 h02 h03) h23
    have h2 : t12 ∨ t13 := by
      by_cases h12 : t12
      · exact Or.inl h12
      · by_cases h13 : t13
        · exact Or.inr h13
        · exact absurd (n5 h12 h13) h23
    rcases h1 with h02 | h03
    · rcases h2 with h12 | h13
      · rcases s3 with h03 | h13 | h23'
        · exact Or.inr (Or.inr ⟨h03, h12⟩)
        · exact Or.inr (Or.inl ⟨h02, h13⟩)
        · exact absurd h23' h23
      · exact Or.inr (Or.inl ⟨h02, h13⟩)
    · rcases h2 with h12 | h13
      · exact Or.inr (Or.inr ⟨h03, h12⟩)
      · rcases s2 with h02 | h12 | h23'
        · exact Or.inr (Or.inl ⟨h02, h13⟩)
        · exact Or.inr (Or.inr ⟨h03, h12⟩)
        · exact absurd h23' h23


/-- §7.4.6's "`w` in all four planes" case, read off a shape. -/
theorem avg_octoWeight_eq_common4 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4)
    (e012 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 2 = Submodule.span F2 (Set.range Mx))
    (e013 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 3 = Submodule.span F2 (Set.range Mx))
    (e023 : planeOf Mx 0 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3 = Submodule.span F2 (Set.range Mx))
    (e123 : planeOf Mx 1 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3 = Submodule.span F2 (Set.range Mx))
    {v : Fin d → F2} (hv0 : v ≠ 0)
    (h0 : v ∈ planeOf Mx 0) (h1 : v ∈ planeOf Mx 1) (h2 : v ∈ planeOf Mx 2)
    (h3 : v ∈ planeOf Mx 3) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      = classAvg737 ell F := by
  obtain ⟨x, y, z, hind, hA, hB, hC, hD⟩ :=
    exists_form737 hrank (finrank_planeOf hgood 0) (finrank_planeOf hgood 1)
      (finrank_planeOf hgood 2) (finrank_planeOf hgood 3) e012 e013 e023 e123 hv0 h0 h1 h2 h3
  exact avg_octoWeight_eq_section737 ell F Mx v x y z hind hA hB hC hD

/-- §7.4.6's "`w` in three planes, the fourth meeting the first" case, read off a shape. -/
theorem avg_octoWeight_eq_common3_meet {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4)
    (e012 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 2 = Submodule.span F2 (Set.range Mx))
    (e013 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 3 = Submodule.span F2 (Set.range Mx))
    (e023 : planeOf Mx 0 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3 = Submodule.span F2 (Set.range Mx))
    {v : Fin d → F2} (hv0 : v ≠ 0)
    (h0 : v ∈ planeOf Mx 0) (h1 : v ∈ planeOf Mx 1) (h2 : v ∈ planeOf Mx 2)
    {u : Fin d → F2} (hu0 : u ≠ 0) (huv : u ≠ v)
    (hu0' : u ∈ planeOf Mx 0) (hu3 : u ∈ planeOf Mx 3) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      = classAvg738 ell F := by
  obtain ⟨x, y, z, hind, hA, hB, hC, hD⟩ :=
    exists_form738 hrank (finrank_planeOf hgood 0) (finrank_planeOf hgood 1)
      (finrank_planeOf hgood 2) (finrank_planeOf hgood 3) e012 e013 e023 hv0 h0 h1 h2
      hu0 huv hu0' hu3
  exact avg_octoWeight_eq_section738 ell F Mx v x y z hind hA hB hC hD

/-- §7.4.6's "`w` in three planes, the fourth meeting none" case (errata E75). -/
theorem avg_octoWeight_eq_common3_free {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4)
    (e012 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 2 = Submodule.span F2 (Set.range Mx))
    {v : Fin d → F2} (hv0 : v ≠ 0)
    (h0 : v ∈ planeOf Mx 0) (h1 : v ∈ planeOf Mx 1) (h2 : v ∈ planeOf Mx 2)
    (hD0 : ∀ q : Fin d → F2, q ∈ planeOf Mx 3 → q ∈ planeOf Mx 0 → q = 0)
    (hD1 : ∀ q : Fin d → F2, q ∈ planeOf Mx 3 → q ∈ planeOf Mx 1 → q = 0)
    (hD2 : ∀ q : Fin d → F2, q ∈ planeOf Mx 3 → q ∈ planeOf Mx 2 → q = 0) :
    Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))
      = classAvg739 ell F := by
  obtain ⟨x, y, z, hind, hA, hB, hC, hD⟩ :=
    exists_form739 hrank (finrank_planeOf hgood 0) (finrank_planeOf hgood 1)
      (finrank_planeOf hgood 2) (finrank_planeOf hgood 3) e012
      (planeOf_le_span_range Mx 3) hv0 h0 h1 h2 hD0 hD1 hD2
  exact avg_octoWeight_eq_section739 ell F Mx v x y z hind hA hB hC hD

/-- §7.4.6's "no point in three planes" case (errata E76), read off a shape. -/
theorem avg_octoWeight_eq_star {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4)
    (e012 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 2 = Submodule.span F2 (Set.range Mx))
    (e013 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 3 = Submodule.span F2 (Set.range Mx))
    (e023 : planeOf Mx 0 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3 = Submodule.span F2 (Set.range Mx))
    {w x : Fin d → F2} (hw0 : w ≠ 0) (hx0 : x ≠ 0)
    (hAwx : planeOf Mx 0 = Submodule.span F2 ({w, x} : Set (Fin d → F2)))
    (hwB : w ∈ planeOf Mx 1) (hxC : x ∈ planeOf Mx 2) (hwxD : w + x ∈ planeOf Mx 3) :
    Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b)))
      = classAvg7310 ell F := by
  obtain ⟨y, z, hind, hB, hC, hD⟩ :=
    exists_form7310 hrank (finrank_planeOf hgood 1) (finrank_planeOf hgood 2)
      (finrank_planeOf hgood 3) e012 e013 e023 hw0 hx0 hAwx hwB hxC hwxD
  exact avg_octoWeight_eq_section7310 ell F Mx w x y z hind hAwx hB hC hD

omit [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V] in
/-- Two subspaces meeting only in `0`. -/
theorem eq_zero_of_inf_eq_bot {d : ℕ} {P Q : Submodule F2 (Fin d → F2)} (h : P ⊓ Q = ⊥)
    (q : Fin d → F2) (hp : q ∈ P) (hq : q ∈ Q) : q = 0 := by
  have hm : q ∈ (⊥ : Submodule F2 (Fin d → F2)) := by
    rw [← h]; exact Submodule.mem_inf.mpr ⟨hp, hq⟩
  exact (Submodule.mem_bot F2).mp hm

/-- Transporting a class-average identity along a relabelling of the blocks. -/
theorem avg_octoWeight_eq_of_perm {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (σ : Equiv.Perm (Fin 4)) {C : ℝ}
    (h : Probability.avg (fun u : Fin d → V =>
        octoWeight ell F (fun b => coordMap u (permBlocks σ Mx b))) = C) :
    Probability.avg (fun u : Fin d → V => octoWeight ell F (fun b => coordMap u (Mx b))) = C := by
  rwa [avg_octoWeight_permBlocks] at h

open Boolean
open Classical in
/-- **§7.4.6's "a nonzero `w` lies in three of the four planes" case**, with those three in
canonical position.  Either `w` lies in the fourth plane too (§7.3.7), or the fourth plane
meets one of the three (§7.3.8) or none of them (§7.3.9, errata E75). -/
theorem abs_avg_octoWeight_le_common3 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4)
    (eT : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      planeOf Mx i ⊔ planeOf Mx j ⊔ planeOf Mx k = Submodule.span F2 (Set.range Mx))
    {v : Fin d → F2} (hv0 : v ≠ 0)
    (h0 : v ∈ planeOf Mx 0) (h1 : v ∈ planeOf Mx 1) (h2 : v ∈ planeOf Mx 2) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ classNormSq ell F ^ 2 + |classAvg737 ell F| + |classAvg738 ell F|
        + |classAvg739 ell F| + |classAvg7310 ell F| := by
  classical
  have hN0 : (0 : ℝ) ≤ classNormSq ell F ^ 2 := sq_nonneg _
  have b7 := abs_nonneg (classAvg737 ell F)
  have b8 := abs_nonneg (classAvg738 ell F)
  have b9 := abs_nonneg (classAvg739 ell F)
  have b10 := abs_nonneg (classAvg7310 ell F)
  by_cases h3 : v ∈ planeOf Mx 3
  · rw [avg_octoWeight_eq_common4 ell F Mx hgood hrank
      (eT 0 1 2 (by decide) (by decide) (by decide))
      (eT 0 1 3 (by decide) (by decide) (by decide))
      (eT 0 2 3 (by decide) (by decide) (by decide))
      (eT 1 2 3 (by decide) (by decide) (by decide)) hv0 h0 h1 h2 h3]
    linarith
  by_cases m0 : planeOf Mx 3 ⊓ planeOf Mx 0 = ⊥
  · by_cases m1 : planeOf Mx 3 ⊓ planeOf Mx 1 = ⊥
    · by_cases m2 : planeOf Mx 3 ⊓ planeOf Mx 2 = ⊥
      · rw [avg_octoWeight_eq_common3_free ell F Mx hgood hrank
          (eT 0 1 2 (by decide) (by decide) (by decide)) hv0 h0 h1 h2
          (eq_zero_of_inf_eq_bot m0) (eq_zero_of_inf_eq_bot m1) (eq_zero_of_inf_eq_bot m2)]
        linarith
      · -- the fourth plane meets the third: relabel `2 ↦ 0`
        obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp m2
        have hu3 := (Submodule.mem_inf.mp hu).1
        have hu2 := (Submodule.mem_inf.mp hu).2
        have huv : u ≠ v := by rintro rfl; exact h3 hu3
        have p0 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 0 = planeOf Mx 2 := by
          rw [planeOf_permBlocks]; congr 1
        have p1 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 1 = planeOf Mx 1 := by
          rw [planeOf_permBlocks]; congr 1
        have p2 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 2 = planeOf Mx 0 := by
          rw [planeOf_permBlocks]; congr 1
        have p3 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 3 = planeOf Mx 3 := by
          rw [planeOf_permBlocks]; congr 1
        have pr : Submodule.span F2 (Set.range (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx))
            = Submodule.span F2 (Set.range Mx) := span_range_permBlocks _ Mx
        rw [avg_octoWeight_eq_of_perm ell F Mx (Equiv.swap (0 : Fin 4) 2)
          (avg_octoWeight_eq_common3_meet ell F _ (octoGood_permBlocks _ Mx hgood)
            (by rw [pr]; exact hrank)
            (by rw [p0, p1, p2, pr]; exact eT 2 1 0 (by decide) (by decide) (by decide))
            (by rw [p0, p1, p3, pr]; exact eT 2 1 3 (by decide) (by decide) (by decide))
            (by rw [p0, p2, p3, pr]; exact eT 2 0 3 (by decide) (by decide) (by decide))
            hv0 (by rw [p0]; exact h2) (by rw [p1]; exact h1) (by rw [p2]; exact h0)
            hu0 huv (by rw [p0]; exact hu2) (by rw [p3]; exact hu3))]
        linarith
    · -- the fourth plane meets the second: relabel `1 ↦ 0`
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp m1
      have hu3 := (Submodule.mem_inf.mp hu).1
      have hu1 := (Submodule.mem_inf.mp hu).2
      have huv : u ≠ v := by rintro rfl; exact h3 hu3
      have p0 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 0 = planeOf Mx 1 := by
        rw [planeOf_permBlocks]; congr 1
      have p1 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 1 = planeOf Mx 0 := by
        rw [planeOf_permBlocks]; congr 1
      have p2 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 2 = planeOf Mx 2 := by
        rw [planeOf_permBlocks]; congr 1
      have p3 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 3 = planeOf Mx 3 := by
        rw [planeOf_permBlocks]; congr 1
      have pr : Submodule.span F2 (Set.range (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx))
          = Submodule.span F2 (Set.range Mx) := span_range_permBlocks _ Mx
      rw [avg_octoWeight_eq_of_perm ell F Mx (Equiv.swap (0 : Fin 4) 1)
        (avg_octoWeight_eq_common3_meet ell F _ (octoGood_permBlocks _ Mx hgood)
          (by rw [pr]; exact hrank)
          (by rw [p0, p1, p2, pr]; exact eT 1 0 2 (by decide) (by decide) (by decide))
          (by rw [p0, p1, p3, pr]; exact eT 1 0 3 (by decide) (by decide) (by decide))
          (by rw [p0, p2, p3, pr]; exact eT 1 2 3 (by decide) (by decide) (by decide))
          hv0 (by rw [p0]; exact h1) (by rw [p1]; exact h0) (by rw [p2]; exact h2)
          hu0 huv (by rw [p0]; exact hu1) (by rw [p3]; exact hu3))]
      linarith
  · -- the fourth plane meets the first
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp m0
    have hu3 := (Submodule.mem_inf.mp hu).1
    have hu0' := (Submodule.mem_inf.mp hu).2
    have huv : u ≠ v := by rintro rfl; exact h3 hu3
    rw [avg_octoWeight_eq_common3_meet ell F Mx hgood hrank
      (eT 0 1 2 (by decide) (by decide) (by decide))
      (eT 0 1 3 (by decide) (by decide) (by decide))
      (eT 0 2 3 (by decide) (by decide) (by decide))
      hv0 h0 h1 h2 hu0 huv hu0' hu3]
    linarith

open Boolean
open Classical in
/-- **§7.4.6's "no nonzero vector lies in three of the four planes" case.**  Either some
plane meets all three others — and then its three points are distributed among them, which is
§7.3.10's configuration (errata E76) — or no plane does, and since no triangle can occur
either, one of the three pairings is transversal on both halves and Lemma 7.15 applies. -/
theorem abs_avg_octoWeight_le_nocommon3 {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4)
    (eT : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      planeOf Mx i ⊔ planeOf Mx j ⊔ planeOf Mx k = Submodule.span F2 (Set.range Mx))
    (hnc : ∀ v : Fin d → F2, v ≠ 0 → ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      v ∈ planeOf Mx i → v ∈ planeOf Mx j → v ∉ planeOf Mx k) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ classNormSq ell F ^ 2 + |classAvg737 ell F| + |classAvg738 ell F|
        + |classAvg739 ell F| + |classAvg7310 ell F| := by
  classical
  have hN0 : (0 : ℝ) ≤ classNormSq ell F ^ 2 := sq_nonneg _
  have b7 := abs_nonneg (classAvg737 ell F)
  have b8 := abs_nonneg (classAvg738 ell F)
  have b9 := abs_nonneg (classAvg739 ell F)
  have b10 := abs_nonneg (classAvg7310 ell F)
  have hcn : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) = classNormSq ell F := rfl
  by_cases q0 : planeOf Mx 0 ⊓ planeOf Mx 1 = ⊥ ∨ planeOf Mx 0 ⊓ planeOf Mx 2 = ⊥
      ∨ planeOf Mx 0 ⊓ planeOf Mx 3 = ⊥
  · by_cases q1 : planeOf Mx 0 ⊓ planeOf Mx 1 = ⊥ ∨ planeOf Mx 1 ⊓ planeOf Mx 2 = ⊥
        ∨ planeOf Mx 1 ⊓ planeOf Mx 3 = ⊥
    · by_cases q2 : planeOf Mx 0 ⊓ planeOf Mx 2 = ⊥ ∨ planeOf Mx 1 ⊓ planeOf Mx 2 = ⊥
          ∨ planeOf Mx 2 ⊓ planeOf Mx 3 = ⊥
      · by_cases q3 : planeOf Mx 0 ⊓ planeOf Mx 3 = ⊥ ∨ planeOf Mx 1 ⊓ planeOf Mx 3 = ⊥
            ∨ planeOf Mx 2 ⊓ planeOf Mx 3 = ⊥
        · -- No star centre and no triangle: one of the three pairings is transversal.
          have n0 : ¬(planeOf Mx 0 ⊓ planeOf Mx 1 = ⊥) →
              ¬(planeOf Mx 0 ⊓ planeOf Mx 2 = ⊥) → planeOf Mx 1 ⊓ planeOf Mx 2 = ⊥ := by
            intro ha hb
            exact no_triangle hrank (finrank_planeOf hgood 0) (finrank_planeOf hgood 1)
              (finrank_planeOf hgood 2) (eT 0 1 2 (by decide) (by decide) (by decide))
              (fun v hv hA hB => hnc v hv 0 1 2 (by decide) (by decide) (by decide) hA hB)
              ha hb
          have n2 : ¬(planeOf Mx 0 ⊓ planeOf Mx 2 = ⊥) →
              ¬(planeOf Mx 0 ⊓ planeOf Mx 3 = ⊥) → planeOf Mx 2 ⊓ planeOf Mx 3 = ⊥ := by
            intro ha hb
            exact no_triangle hrank (finrank_planeOf hgood 0) (finrank_planeOf hgood 2)
              (finrank_planeOf hgood 3) (eT 0 2 3 (by decide) (by decide) (by decide))
              (fun v hv hA hB => hnc v hv 0 2 3 (by decide) (by decide) (by decide) hA hB)
              ha hb
          have n4 : ¬(planeOf Mx 0 ⊓ planeOf Mx 1 = ⊥) →
              ¬(planeOf Mx 1 ⊓ planeOf Mx 3 = ⊥) → planeOf Mx 0 ⊓ planeOf Mx 3 = ⊥ := by
            intro ha hb
            exact no_triangle hrank (finrank_planeOf hgood 1) (finrank_planeOf hgood 0)
              (finrank_planeOf hgood 3) (eT 1 0 3 (by decide) (by decide) (by decide))
              (fun v hv hA hB => hnc v hv 1 0 3 (by decide) (by decide) (by decide) hA hB)
              (fun hc => ha (by rw [inf_comm]; exact hc)) hb
          have n5 : ¬(planeOf Mx 1 ⊓ planeOf Mx 2 = ⊥) →
              ¬(planeOf Mx 1 ⊓ planeOf Mx 3 = ⊥) → planeOf Mx 2 ⊓ planeOf Mx 3 = ⊥ := by
            intro ha hb
            exact no_triangle hrank (finrank_planeOf hgood 1) (finrank_planeOf hgood 2)
              (finrank_planeOf hgood 3) (eT 1 2 3 (by decide) (by decide) (by decide))
              (fun v hv hA hB => hnc v hv 1 2 3 (by decide) (by decide) (by decide) hA hB)
              ha hb
          rcases matching_of_no_triangle_no_star n0 n2 n4 n5 q0 q1 q2 q3 with
            ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hb1 := abs_avg_octoWeight_le_rank_four_pair01 ell F Mx
              (finrank_sup_eq_four_of_inf_bot (finrank_planeOf hgood 0)
                (finrank_planeOf hgood 1) ha)
              (finrank_sup_eq_four_of_inf_bot (finrank_planeOf hgood 2)
                (finrank_planeOf hgood 3) hb)
            rw [hcn] at hb1
            linarith
          · have hb1 := abs_avg_octoWeight_le_rank_four_pair02 ell F Mx
              (finrank_sup_eq_four_of_inf_bot (finrank_planeOf hgood 0)
                (finrank_planeOf hgood 2) ha)
              (finrank_sup_eq_four_of_inf_bot (finrank_planeOf hgood 1)
                (finrank_planeOf hgood 3) hb)
            rw [hcn] at hb1
            linarith
          · have hb1 := abs_avg_octoWeight_le_rank_four_pair03 ell F Mx
              (finrank_sup_eq_four_of_inf_bot (finrank_planeOf hgood 0)
                (finrank_planeOf hgood 3) ha)
              (finrank_sup_eq_four_of_inf_bot (finrank_planeOf hgood 1)
                (finrank_planeOf hgood 2) hb)
            rw [hcn] at hb1
            linarith
        · -- star centre `3`
          push Not at q3
          have p0 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 3) Mx) 0 = planeOf Mx 3 := by
            rw [planeOf_permBlocks]; congr 1
          have p1 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 3) Mx) 1 = planeOf Mx 1 := by
            rw [planeOf_permBlocks]; congr 1
          have p2 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 3) Mx) 2 = planeOf Mx 2 := by
            rw [planeOf_permBlocks]; congr 1
          have p3 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 3) Mx) 3 = planeOf Mx 0 := by
            rw [planeOf_permBlocks]; congr 1
          have pr : Submodule.span F2 (Set.range (permBlocks (Equiv.swap (0 : Fin 4) 3) Mx))
              = Submodule.span F2 (Set.range Mx) := span_range_permBlocks _ Mx
          obtain ⟨w, x, hw0, hx0, hAwx, hwB, hxC, hwxD⟩ :=
            star_points (finrank_planeOf hgood 3)
              (fun hc => q3.2.1 (by rw [inf_comm]; exact hc))
              (fun hc => q3.2.2 (by rw [inf_comm]; exact hc))
              (fun hc => q3.1 (by rw [inf_comm]; exact hc))
              (fun v hv hA hB => hnc v hv 3 1 2 (by decide) (by decide) (by decide) hA hB)
              (fun v hv hA hB => hnc v hv 3 1 0 (by decide) (by decide) (by decide) hA hB)
              (fun v hv hA hB => hnc v hv 3 2 0 (by decide) (by decide) (by decide) hA hB)
          rw [avg_octoWeight_eq_of_perm ell F Mx (Equiv.swap (0 : Fin 4) 3)
            (avg_octoWeight_eq_star ell F _ (octoGood_permBlocks _ Mx hgood)
              (by rw [pr]; exact hrank)
              (by rw [p0, p1, p2, pr]; exact eT 3 1 2 (by decide) (by decide) (by decide))
              (by rw [p0, p1, p3, pr]; exact eT 3 1 0 (by decide) (by decide) (by decide))
              (by rw [p0, p2, p3, pr]; exact eT 3 2 0 (by decide) (by decide) (by decide))
              hw0 hx0 (by rw [p0]; exact hAwx) (by rw [p1]; exact hwB)
              (by rw [p2]; exact hxC) (by rw [p3]; exact hwxD))]
          linarith
      · -- star centre `2`
        push Not at q2
        have p0 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 0 = planeOf Mx 2 := by
          rw [planeOf_permBlocks]; congr 1
        have p1 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 1 = planeOf Mx 1 := by
          rw [planeOf_permBlocks]; congr 1
        have p2 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 2 = planeOf Mx 0 := by
          rw [planeOf_permBlocks]; congr 1
        have p3 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx) 3 = planeOf Mx 3 := by
          rw [planeOf_permBlocks]; congr 1
        have pr : Submodule.span F2 (Set.range (permBlocks (Equiv.swap (0 : Fin 4) 2) Mx))
            = Submodule.span F2 (Set.range Mx) := span_range_permBlocks _ Mx
        obtain ⟨w, x, hw0, hx0, hAwx, hwB, hxC, hwxD⟩ :=
          star_points (finrank_planeOf hgood 2)
            (fun hc => q2.2.1 (by rw [inf_comm]; exact hc))
            (fun hc => q2.1 (by rw [inf_comm]; exact hc))
            q2.2.2
            (fun v hv hA hB => hnc v hv 2 1 0 (by decide) (by decide) (by decide) hA hB)
            (fun v hv hA hB => hnc v hv 2 1 3 (by decide) (by decide) (by decide) hA hB)
            (fun v hv hA hB => hnc v hv 2 0 3 (by decide) (by decide) (by decide) hA hB)
        rw [avg_octoWeight_eq_of_perm ell F Mx (Equiv.swap (0 : Fin 4) 2)
          (avg_octoWeight_eq_star ell F _ (octoGood_permBlocks _ Mx hgood)
            (by rw [pr]; exact hrank)
            (by rw [p0, p1, p2, pr]; exact eT 2 1 0 (by decide) (by decide) (by decide))
            (by rw [p0, p1, p3, pr]; exact eT 2 1 3 (by decide) (by decide) (by decide))
            (by rw [p0, p2, p3, pr]; exact eT 2 0 3 (by decide) (by decide) (by decide))
            hw0 hx0 (by rw [p0]; exact hAwx) (by rw [p1]; exact hwB)
            (by rw [p2]; exact hxC) (by rw [p3]; exact hwxD))]
        linarith
    · -- star centre `1`
      push Not at q1
      have p0 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 0 = planeOf Mx 1 := by
        rw [planeOf_permBlocks]; congr 1
      have p1 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 1 = planeOf Mx 0 := by
        rw [planeOf_permBlocks]; congr 1
      have p2 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 2 = planeOf Mx 2 := by
        rw [planeOf_permBlocks]; congr 1
      have p3 : planeOf (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx) 3 = planeOf Mx 3 := by
        rw [planeOf_permBlocks]; congr 1
      have pr : Submodule.span F2 (Set.range (permBlocks (Equiv.swap (0 : Fin 4) 1) Mx))
          = Submodule.span F2 (Set.range Mx) := span_range_permBlocks _ Mx
      obtain ⟨w, x, hw0, hx0, hAwx, hwB, hxC, hwxD⟩ :=
        star_points (finrank_planeOf hgood 1)
          (fun hc => q1.1 (by rw [inf_comm]; exact hc))
          q1.2.1 q1.2.2
          (fun v hv hA hB => hnc v hv 1 0 2 (by decide) (by decide) (by decide) hA hB)
          (fun v hv hA hB => hnc v hv 1 0 3 (by decide) (by decide) (by decide) hA hB)
          (fun v hv hA hB => hnc v hv 1 2 3 (by decide) (by decide) (by decide) hA hB)
      rw [avg_octoWeight_eq_of_perm ell F Mx (Equiv.swap (0 : Fin 4) 1)
        (avg_octoWeight_eq_star ell F _ (octoGood_permBlocks _ Mx hgood)
          (by rw [pr]; exact hrank)
          (by rw [p0, p1, p2, pr]; exact eT 1 0 2 (by decide) (by decide) (by decide))
          (by rw [p0, p1, p3, pr]; exact eT 1 0 3 (by decide) (by decide) (by decide))
          (by rw [p0, p2, p3, pr]; exact eT 1 2 3 (by decide) (by decide) (by decide))
          hw0 hx0 (by rw [p0]; exact hAwx) (by rw [p1]; exact hwB)
          (by rw [p2]; exact hxC) (by rw [p3]; exact hwxD))]
      linarith
  · -- star centre `0`
    push Not at q0
    obtain ⟨w, x, hw0, hx0, hAwx, hwB, hxC, hwxD⟩ :=
      star_points (finrank_planeOf hgood 0) q0.1 q0.2.1 q0.2.2
        (fun v hv hA hB => hnc v hv 0 1 2 (by decide) (by decide) (by decide) hA hB)
        (fun v hv hA hB => hnc v hv 0 1 3 (by decide) (by decide) (by decide) hA hB)
        (fun v hv hA hB => hnc v hv 0 2 3 (by decide) (by decide) (by decide) hA hB)
    rw [avg_octoWeight_eq_star ell F Mx hgood hrank
      (eT 0 1 2 (by decide) (by decide) (by decide))
      (eT 0 1 3 (by decide) (by decide) (by decide))
      (eT 0 2 3 (by decide) (by decide) (by decide))
      hw0 hx0 hAwx hwB hxC hwxD]
    linarith

/-- `abs_avg_octoWeight_le_common3` after relabelling the blocks. -/
theorem abs_avg_octoWeight_le_common3_perm {d : ℕ} (ell : ℕ) (F : GrVertex ell V → ℝ)
    (Mx : Fin 8 → Fin d → F2) (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4)
    (eT : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      planeOf Mx i ⊔ planeOf Mx j ⊔ planeOf Mx k = Submodule.span F2 (Set.range Mx))
    (τ : Equiv.Perm (Fin 4)) {t0 t1 t2 : Fin 4}
    (ht0 : τ 0 = t0) (ht1 : τ 1 = t1) (ht2 : τ 2 = t2)
    {v : Fin d → F2} (hv0 : v ≠ 0)
    (h0 : v ∈ planeOf Mx t0) (h1 : v ∈ planeOf Mx t1) (h2 : v ∈ planeOf Mx t2) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ classNormSq ell F ^ 2 + |classAvg737 ell F| + |classAvg738 ell F|
        + |classAvg739 ell F| + |classAvg7310 ell F| := by
  refine abs_avg_octoWeight_le_perm ell F Mx τ ?_
  refine abs_avg_octoWeight_le_common3 ell F (permBlocks τ Mx) (octoGood_permBlocks τ Mx hgood)
    (by rw [span_range_permBlocks]; exact hrank) ?_ hv0
    (by rw [planeOf_permBlocks, ht0]; exact h0)
    (by rw [planeOf_permBlocks, ht1]; exact h1)
    (by rw [planeOf_permBlocks, ht2]; exact h2)
  intro i j k hij hik hjk
  rw [planeOf_permBlocks, planeOf_permBlocks, planeOf_permBlocks, span_range_permBlocks]
  exact eT (τ i) (τ j) (τ k) (fun h => hij (τ.injective h)) (fun h => hik (τ.injective h))
    (fun h => hjk (τ.injective h))

open Boolean
open Classical in
/-- **TR17-094 §7.4.6, complete**.  Every class of total dimension four is bounded
by Lemma 7.15's `‖f_{≈2}‖₂⁴` together with the four canonical class averages of §7.3.7,
§7.3.8, §7.3.9 (errata E75) and §7.3.10 (errata E76).

The case analysis: if three of the four planes fail to span, the remaining block carries a
free direction and the class vanishes (Lemma 7.14).  Otherwise, if a nonzero vector lies in
three of the planes then the fourth is forced into one of §7.3.7's, §7.3.8's or §7.3.9's
shapes; and if none does, then either some plane meets all three others — §7.3.10's shape —
or one of the three pairings is transversal on both halves and Lemma 7.15 applies. -/
theorem abs_avg_octoWeight_le_dim_four {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    (hgood : OctoGood Mx)
    (hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = 4) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ classNormSq ell F ^ 2 + |classAvg737 ell F| + |classAvg738 ell F|
        + |classAvg739 ell F| + |classAvg7310 ell F| := by
  classical
  have hN0 : (0 : ℝ) ≤ classNormSq ell F ^ 2 := sq_nonneg _
  have b7 := abs_nonneg (classAvg737 ell F)
  have b8 := abs_nonneg (classAvg738 ell F)
  have b9 := abs_nonneg (classAvg739 ell F)
  have b10 := abs_nonneg (classAvg7310 ell F)
  have hRHS : (0 : ℝ) ≤ classNormSq ell F ^ 2 + |classAvg737 ell F| + |classAvg738 ell F|
      + |classAvg739 ell F| + |classAvg7310 ell F| := by linarith
  -- Every three planes span, else the fourth block carries a free direction.
  have hle : ∀ A B C : Submodule F2 (Fin d → F2),
      A ≤ Submodule.span F2 (Set.range Mx) → B ≤ Submodule.span F2 (Set.range Mx) →
      C ≤ Submodule.span F2 (Set.range Mx) →
      ¬ (Module.finrank F2 (A ⊔ B ⊔ C : Submodule F2 (Fin d → F2)) < 4) →
      A ⊔ B ⊔ C = Submodule.span F2 (Set.range Mx) := by
    intro A B C hA hB hC hlt
    refine Submodule.eq_of_le_of_finrank_eq (sup_le (sup_le hA hB) hC) ?_
    have hm := Submodule.finrank_mono (sup_le (sup_le hA hB) hC)
    rw [hrank] at hm ⊢
    omega
  by_cases z0 : Module.finrank F2 (planeOf Mx 1 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3
      : Submodule F2 (Fin d → F2)) < 4
  · rw [avg_octoWeight_eq_zero_of_triple_lt hell hk F Mx hrank z0, abs_zero]
    exact hRHS
  by_cases z1 : Module.finrank F2 (planeOf Mx 0 ⊔ planeOf Mx 2 ⊔ planeOf Mx 3
      : Submodule F2 (Fin d → F2)) < 4
  · have hz : Probability.avg (fun x : Fin d → V =>
        octoWeight ell F (fun b => coordMap x (Mx b))) = 0 := by
      refine avg_octoWeight_eq_zero_of_triple_lt' hell hk F Mx (Equiv.swap (0 : Fin 4) 1)
        hrank ?_
      rw [show (Equiv.swap (0 : Fin 4) 1) 1 = 0 from by decide,
        show (Equiv.swap (0 : Fin 4) 1) 2 = 2 from by decide,
        show (Equiv.swap (0 : Fin 4) 1) 3 = 3 from by decide]
      exact z1
    rw [hz, abs_zero]
    exact hRHS
  by_cases z2 : Module.finrank F2 (planeOf Mx 1 ⊔ planeOf Mx 0 ⊔ planeOf Mx 3
      : Submodule F2 (Fin d → F2)) < 4
  · have hz : Probability.avg (fun x : Fin d → V =>
        octoWeight ell F (fun b => coordMap x (Mx b))) = 0 := by
      refine avg_octoWeight_eq_zero_of_triple_lt' hell hk F Mx (Equiv.swap (0 : Fin 4) 2)
        hrank ?_
      rw [show (Equiv.swap (0 : Fin 4) 2) 1 = 1 from by decide,
        show (Equiv.swap (0 : Fin 4) 2) 2 = 0 from by decide,
        show (Equiv.swap (0 : Fin 4) 2) 3 = 3 from by decide]
      exact z2
    rw [hz, abs_zero]
    exact hRHS
  by_cases z3 : Module.finrank F2 (planeOf Mx 1 ⊔ planeOf Mx 2 ⊔ planeOf Mx 0
      : Submodule F2 (Fin d → F2)) < 4
  · have hz : Probability.avg (fun x : Fin d → V =>
        octoWeight ell F (fun b => coordMap x (Mx b))) = 0 := by
      refine avg_octoWeight_eq_zero_of_triple_lt' hell hk F Mx (Equiv.swap (0 : Fin 4) 3)
        hrank ?_
      rw [show (Equiv.swap (0 : Fin 4) 3) 1 = 1 from by decide,
        show (Equiv.swap (0 : Fin 4) 3) 2 = 2 from by decide,
        show (Equiv.swap (0 : Fin 4) 3) 3 = 0 from by decide]
      exact z3
    rw [hz, abs_zero]
    exact hRHS
  have e123 := hle _ _ _ (planeOf_le_span_range Mx 1) (planeOf_le_span_range Mx 2)
    (planeOf_le_span_range Mx 3) z0
  have e023 := hle _ _ _ (planeOf_le_span_range Mx 0) (planeOf_le_span_range Mx 2)
    (planeOf_le_span_range Mx 3) z1
  have e103 := hle _ _ _ (planeOf_le_span_range Mx 1) (planeOf_le_span_range Mx 0)
    (planeOf_le_span_range Mx 3) z2
  have e120 := hle _ _ _ (planeOf_le_span_range Mx 1) (planeOf_le_span_range Mx 2)
    (planeOf_le_span_range Mx 0) z3
  have e013 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 3
      = Submodule.span F2 (Set.range Mx) := by rw [← e103]; ac_rfl
  have e012 : planeOf Mx 0 ⊔ planeOf Mx 1 ⊔ planeOf Mx 2
      = Submodule.span F2 (Set.range Mx) := by rw [← e120]; ac_rfl
  have eT : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      planeOf Mx i ⊔ planeOf Mx j ⊔ planeOf Mx k = Submodule.span F2 (Set.range Mx) :=
    fun i j k hij hik hjk =>
      triple_sup_cases (planeOf Mx) hij hik hjk _ e012 e013 e023 e123
  by_cases hc3 : ∃ v : Fin d → F2, v ≠ 0 ∧ ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      v ∈ planeOf Mx i ∧ v ∈ planeOf Mx j ∧ v ∈ planeOf Mx k
  · obtain ⟨v, hv0, i, j, k, hij, hik, hjk, hvi, hvj, hvk⟩ := hc3
    rcases triple_cases (fun (m : Fin 4) (u : Fin d → F2) => u ∈ planeOf Mx m) hij hik hjk v
      ⟨hvi, hvj, hvk⟩ with ⟨a0, a1, a2⟩ | ⟨a0, a1, a3⟩ | ⟨a0, a2, a3⟩ | ⟨a1, a2, a3⟩
    · exact abs_avg_octoWeight_le_common3 ell F Mx hgood hrank eT hv0 a0 a1 a2
    · exact abs_avg_octoWeight_le_common3_perm ell F Mx hgood hrank eT
        (Equiv.swap (2 : Fin 4) 3) (by decide) (by decide) (by decide) hv0 a0 a1 a3
    · exact abs_avg_octoWeight_le_common3_perm ell F Mx hgood hrank eT
        ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap 1 3))
        (by decide) (by decide) (by decide) hv0 a0 a2 a3
    · exact abs_avg_octoWeight_le_common3_perm ell F Mx hgood hrank eT
        (((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2)).trans (Equiv.swap 0 3))
        (by decide) (by decide) (by decide) hv0 a1 a2 a3
  · refine abs_avg_octoWeight_le_nocommon3 ell F Mx hgood hrank eT ?_
    intro v hv0 i j k hij hik hjk hvi hvj hvk
    exact hc3 ⟨v, hv0, i, j, k, hij, hik, hjk, hvi, hvj, hvk⟩


/-! ### §7.4 assembled: `classBound` and the normalization

`classBound ell F B M d` is §7.4's bound on a class of total dimension `d`, as one function of
`d`.  `abs_avg_octoWeight_le_classBound` proves every good shape obeys it, and
`avg_FApprox_two_pow_four_le_of_classBound` feeds that to the normalization — reducing equation (21)
to four numeric estimates: `Bp ≥ ‖f_{≈2}‖_∞`, `B ≥ ‖f̂_{≈2}‖_∞`, `M ≥ ‖∑_ψ f̂_{≈2}(·,ψ)‖_∞`,
and a `K` dominating every `2^{dℓ}·classBound d`. -/

/-- **The per-class bound of §7.4**, as a function of the total dimension.  `B` bounds
`|f̂_{≈2}|` and `M` bounds `|∑_ψ f̂_{≈2}(·, ψ)|`. -/
noncomputable def classBound (ell : ℕ) (F : GrVertex ell V → ℝ) (B M : ℝ) (d : ℕ) : ℝ :=
  if d = 2 then Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4)
  else if d = 3 then Probability.avg (fun t : V => Probability.avg (fun y : V => fApprox2 ell F t y ^ 2) ^ 2)
  else if d = 4 then classNormSq ell F ^ 2 + |classAvg737 ell F| + |classAvg738 ell F|
      + |classAvg739 ell F| + |classAvg7310 ell F|
  else if d = 5 then (∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
      fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2) + M * B * classNormSq ell F
  else if d = 6 then B ^ 2 * classNormSq ell F
  else 0

/-- `classNormSq` is an average of squares. -/
theorem classNormSq_nonneg (ell : ℕ) (F : GrVertex ell V → ℝ) :
    0 ≤ classNormSq ell F := by
  unfold classNormSq Probability.avg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Every class bound is non-negative, each case being a product of non-negative
factors. -/
theorem classBound_nonneg (ell : ℕ) (F : GrVertex ell V → ℝ) {B M : ℝ}
    (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) (d : ℕ) : 0 ≤ classBound ell F B M d := by
  have hN := classNormSq_nonneg ell F
  unfold classBound
  split_ifs
  · unfold Probability.avg
    refine div_nonneg (Finset.sum_nonneg fun p _ => ?_) (Nat.cast_nonneg _)
    positivity
  · unfold Probability.avg
    refine div_nonneg (Finset.sum_nonneg fun t _ => ?_) (Nat.cast_nonneg _)
    positivity
  · have := abs_nonneg (classAvg737 (V := V) ell F)
    have := abs_nonneg (classAvg738 (V := V) ell F)
    have := abs_nonneg (classAvg739 (V := V) ell F)
    have := abs_nonneg (classAvg7310 (V := V) ell F)
    have : (0 : ℝ) ≤ classNormSq ell F ^ 2 := sq_nonneg _
    linarith
  · have h1 : (0 : ℝ) ≤ ∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
        fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (0 : ℝ) ≤ M * B * classNormSq ell F := by positivity
    linarith
  · positivity
  · exact le_refl 0

/-- **Classes of total dimension `7` or `8` contribute nothing.**  `classBound` is defined
by cases on `d ≤ 6`, so beyond that every case is `0` — this is the Lean counterpart of
§7.4.5's observation that those classes carry only the independence correction. -/
theorem classBound_eq_zero {ell : ℕ} {F : GrVertex ell V → ℝ} {B M : ℝ} {d : ℕ}
    (hd : 7 ≤ d) : classBound ell F B M d = 0 := by
  unfold classBound
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

open Boolean
open Classical in
/-- **§7.4 assembled.**  Every good shape's class average obeys the per-class bound
`classBound`, whichever total dimension it has. -/
theorem abs_avg_octoWeight_le_classBound {d : ℕ} (hell : 2 ≤ ell)
    (hk : ell < Module.finrank F2 V) (F : GrVertex ell V → ℝ) (Mx : Fin 8 → Fin d → F2)
    (hshape : IsShape Mx) (hgood : OctoGood Mx)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ φ ψ : V →ₗ[F2] F2, |fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ B)
    (hM : ∀ φ : V →ₗ[F2] F2, |∑ ψ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ M) :
    |Probability.avg (fun x : Fin d → V => octoWeight ell F (fun b => coordMap x (Mx b)))|
      ≤ classBound ell F B M d := by
  classical
  have hrank : Module.finrank F2 (Submodule.span F2 (Set.range Mx)) = d :=
    finrank_span_range_of_isShape hshape
  have hd2 : 2 ≤ d := by
    have h := Submodule.finrank_le (Submodule.span F2 ({Mx 0, Mx 1} : Set (Fin d → F2)))
    rw [hgood.1] at h
    simpa using h
  have htop : Submodule.span F2 (Set.range Mx) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hrank]
    simp
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ 7 ≤ d from by omega) with
    rfl | rfl | rfl | rfl | rfl | hd7
  · have hpos : (0 : ℝ) ≤ Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4) := by
      unfold Probability.avg
      refine div_nonneg (Finset.sum_nonneg fun p _ => ?_) (Nat.cast_nonneg _)
      positivity
    rw [show classBound ell F B M 2
        = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4) from rfl,
      avg_octoWeight_dim_two ell F Mx hgood, abs_of_nonneg hpos]
  · exact abs_avg_octoWeight_le_dim_three hell hk F Mx hgood hrank
  · exact abs_avg_octoWeight_le_dim_four hell hk F Mx hgood hrank
  · exact abs_avg_octoWeight_le_dim_five hell hk F Mx htop hB0 hM0 hB hM
  · exact avg_octoWeight_dim_six hell hk F Mx htop hB
  · rw [avg_octoWeight_eq_zero_dim_seven hell hk F Mx hd7 hshape, abs_zero,
      classBound_eq_zero hd7]


open Boolean
open Classical in
/-- **The normalization and §7.4, combined.**  With `B` bounding `|f̂_{≈2}|`, `M` bounding
`|∑_ψ f̂_{≈2}(·, ψ)|`, `Bp` bounding `|f_{≈2}|` and `K` dominating each `2^{dℓ}·classBound d`,

`E_L[F_{≈2}[L]⁴] ≤ 2^{14}·(K + 2^{8ℓ+8}·Bp⁴/|V|)`.

This is everything equation (21) needs except the numeric estimates for `B`, `M`, `Bp` and
`K` themselves. -/
theorem avg_FApprox_two_pow_four_le_of_classBound (hell : 2 < ell)
    (hk : ell < Module.finrank F2 V) (hkV : 2 ^ 9 ≤ Fintype.card V)
    (F : GrVertex ell V → ℝ)
    {B M Bp : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) (hBp0 : 0 ≤ Bp)
    (hBp : ∀ x y : V, |fApprox2 ell F x y| ≤ Bp)
    (hB : ∀ φ ψ : V →ₗ[F2] F2, |fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ B)
    (hM : ∀ φ : V →ₗ[F2] F2, |∑ ψ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ M)
    {K : ℝ} (hK : ∀ d, d ≤ 8 → (2 : ℝ) ^ (d * ell) * classBound ell F B M d ≤ K) :
    Probability.avg (fun L : GrVertex ell V => FApprox ell F 2 L ^ 4)
      ≤ (2 : ℝ) ^ (14 : ℕ)
        * (K + (2 : ℝ) ^ (8 * ell + 8) * Bp ^ 4 / (Fintype.card V : ℝ)) := by
  refine le_trans (le_abs_self _) ?_
  exact abs_avg_FApprox_two_pow_four_collapsed hell (le_of_lt hk) hkV F hBp0 hBp
    (classBound ell F B M) (classBound_nonneg ell F hB0 hM0)
    (fun d Mx hshape hgood =>
      abs_avg_octoWeight_le_classBound (by omega) hk F Mx hshape hgood hB0 hM0 hB hM) hK

open Boolean
open Classical in
/-! ### The per-class normalizations

Each `classBound_*_le` multiplies one class by its `2^{dℓ}` and rewrites the result in those
four estimates, so that `eq21_class_*` further below can put all six classes into one common
shape. -/

/-- **The fourth moment of `f_{≈2}` over pairs is the fourth moment over planes**, up to
`48/|V|`.  All but at most `3|V|` of the `|V|²` pairs span a plane, each plane has exactly
six ordered bases, and `6·[k 2] ≤ |V|²` because the good pairs are a subset of all pairs.
This is `claim710`'s bookkeeping at the fourth power instead of the second. -/
theorem avg_pow_four_pairs_le {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    (hk2 : 2 ≤ Module.finrank F2 V) :
    Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4)
      ≤ Probability.avg (fun P : GrVertex 2 V => fApprox ell F 2 P ^ 4)
        + 48 / (Fintype.card V : ℝ) := by
  classical
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hNpos : (0 : ℝ) < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  set NP : ℝ := (Fintype.card (GrVertex 2 V) : ℝ) with hNPdef
  have hNPpos : (0 : ℝ) < NP := by
    rw [hNPdef]; exact_mod_cast card_grVertex_pos (V := V) (ell := 2) hk2
  set S : ℝ := ∑ P : GrVertex 2 V, fApprox ell F 2 P ^ 4 with hSdef
  have hS0 : (0 : ℝ) ≤ S := by
    rw [hSdef]
    exact Finset.sum_nonneg fun P _ => by positivity
  -- The pairs that span a plane.
  have hgood : ∑ p ∈ goodPairs V, fApprox2 ell F p.1 p.2 ^ 4 = 6 * S := by
    rw [hSdef]
    refine sum_over_goodPairs _ _ fun p P hspan => ?_
    have hdim : Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 := by
      rw [hspan]; exact P.2
    obtain ⟨hy0, hx0, hxy⟩ := finrank_span_pair_eq_two_iff'.mp hdim
    have hPeq : (⟨Submodule.span F2 ({p.1, p.2} : Set V), hdim⟩ : GrVertex 2 V) = P :=
      Subtype.ext hspan
    unfold fApprox2
    rw [dite_eq_right hx0, dite_eq_right (show ¬(p.2 = 0 ∨ p.2 = p.1) from fun h =>
        h.elim hy0 fun hc => hxy hc.symm), dite_eq_left hdim, hPeq]
  have hcount : ((goodPairs V).card : ℝ) = 6 * NP := by
    have h := sum_over_goodPairs (V := V) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (fun _ _ _ => rfl)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h
    rw [h, hNPdef]
  have hsix : 6 * NP ≤ N * N := by
    have hsub : ((goodPairs V).card : ℝ) ≤ (Fintype.card (V × V) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_univ _)
    rw [hcount] at hsub
    have hcard : ((Fintype.card (V × V) : ℕ) : ℝ) = N * N := by
      rw [Fintype.card_prod, hNdef]
      push_cast
      ring
    rwa [hcard] at hsub
  -- The degenerate pairs.
  have hbadsum : ∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V,
      fApprox2 ell F p.1 p.2 ^ 4 ≤ 48 * N := by
    have hterm : ∀ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V,
        fApprox2 ell F p.1 p.2 ^ 4 ≤ 16 := by
      intro p hp
      have hnd : ¬ Module.finrank F2 (Submodule.span F2 ({p.1, p.2} : Set V)) = 2 := by
        intro h
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 := abs_fApprox2_le_two_of_bad hbool p hnd
      have hsq : fApprox2 ell F p.1 p.2 ^ 2 ≤ 4 := by
        rw [← sq_abs]
        nlinarith [h2, abs_nonneg (fApprox2 ell F p.1 p.2)]
      have h4 : fApprox2 ell F p.1 p.2 ^ 4 = (fApprox2 ell F p.1 p.2 ^ 2) ^ 2 := by ring
      rw [h4]
      nlinarith [hsq, sq_nonneg (fApprox2 ell F p.1 p.2)]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hbadcard : (((Finset.univ : Finset (V × V)) \ goodPairs V).card : ℝ) ≤ 3 * N := by
      have h := card_badPairs_le (V := V)
      rw [hNdef]
      exact_mod_cast h
    nlinarith [hbadcard, hNpos]
  have hsplit : ∑ p : V × V, fApprox2 ell F p.1 p.2 ^ 4
      = ∑ p ∈ (Finset.univ : Finset (V × V)) \ goodPairs V, fApprox2 ell F p.1 p.2 ^ 4
        + ∑ p ∈ goodPairs V, fApprox2 ell F p.1 p.2 ^ 4 :=
    (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
  have hlhs : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4)
      = (∑ p : V × V, fApprox2 ell F p.1 p.2 ^ 4) / (N * N) := by
    unfold Probability.avg
    rw [Fintype.card_prod, hNdef]
    push_cast
    ring_nf
  have hrhs : Probability.avg (fun P : GrVertex 2 V => fApprox ell F 2 P ^ 4) = S / NP := by
    unfold Probability.avg
    rw [hSdef, hNPdef]
  rw [hlhs, hrhs, hsplit, hgood]
  rw [div_le_iff₀ (by positivity)]
  have hmain : 6 * S ≤ (S / NP) * (N * N) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hNPpos]
    nlinarith [hS0, hsix, hNPpos]
  have h48 : 48 * N ≤ 48 / N * (N * N) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    ring_nf
    nlinarith [hNpos]
  linarith [hbadsum, hmain, h48]

/-- **§7.4.1's class, normalized** (§7.3.3).  `2^{2ℓ}·C₂ ≤ 160ηε² + o(1)`. -/
theorem classBound_two_le (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta eps : ℝ} (heta : levelWeight Fc 2 = eta) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hpr : PseudorandomFun ell 2 eps F) (B M : ℝ) :
    (2 : ℝ) ^ (2 * ell) * classBound ell F B M 2
      ≤ 160 * eta * eps ^ 2
        + (2 : ℝ) ^ (2 * ell + 16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
        + (2 : ℝ) ^ (2 * ell) * (48 / (Fintype.card V : ℝ)) := by
  have hk2 : 2 ≤ Module.finrank F2 V := by
    have h1 : 1 ≤ ell ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hpairs := avg_pow_four_pairs_le (ell := ell) hbool hk2
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * ell) := by positivity
  have hstep : (2 : ℝ) ^ (2 * ell) * classBound ell F B M 2
      ≤ (2 : ℝ) ^ (2 * ell) * Probability.avg (fun P : GrVertex 2 V => fApprox ell F 2 P ^ 4)
        + (2 : ℝ) ^ (2 * ell) * (48 / (Fintype.card V : ℝ)) := by
    have h : classBound ell F B M 2
        = Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 4) := rfl
    rw [h]
    nlinarith [hpairs, hpow]
  have h733 := section733_bound hell hk hbool hFc heta heps0 heps1 hpr
  linarith

/-- **§7.4.4's class, normalized.**  `2^{6ℓ}·C₆ ≤ 2^{6ℓ}·B²·(η/[ℓ 2] + o(1))`, with `B` any
bound on `|f̂_{≈2}|` (Claim 7.10 supplies the norm). -/
theorem classBound_six_le (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 2 = eta) (B M : ℝ) :
    (2 : ℝ) ^ (6 * ell) * classBound ell F B M 6
      ≤ (2 : ℝ) ^ (6 * ell) * B ^ 2
          * (eta / (gauss2 ell 2 : ℝ)
            + (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) := by
  have h710 := claim710 hell hk hbool hFc heta
  have hN : classNormSq ell F
      ≤ eta / (gauss2 ell 2 : ℝ)
        + (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    have h := (abs_le.mp h710).2
    have hcn : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) = classNormSq ell F := rfl
    rw [hcn] at h
    linarith
  have h : classBound ell F B M 6 = B ^ 2 * classNormSq ell F := rfl
  rw [h]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (6 * ell) := by positivity
  have hB2 : (0 : ℝ) ≤ B ^ 2 := sq_nonneg _
  have h1 : B ^ 2 * classNormSq ell F
      ≤ B ^ 2 * (eta / (gauss2 ell 2 : ℝ)
        + (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) :=
    mul_le_mul_of_nonneg_left hN hB2
  calc (2 : ℝ) ^ (6 * ell) * (B ^ 2 * classNormSq ell F)
      ≤ (2 : ℝ) ^ (6 * ell) * (B ^ 2 * (eta / (gauss2 ell 2 : ℝ)
          + (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))) :=
        mul_le_mul_of_nonneg_left h1 hpow.le
    _ = _ := by ring


/-! ### Equation (21)'s `M` estimate

`∑_ψ f̂_{≈2}(φ, ψ)` is the transform of `f_{≈2}(·, 0)`, and `f_{≈2}(x, 0)` is the level-one
approximation negated — so level-one pseudorandomness alone bounds it, with no level-two
input. -/

/-- `f_{≈2}(x, 0)` is the level-one approximation, negated. -/
theorem fApprox2_zero_right (F : GrVertex ell V → ℝ) (x : V) :
    fApprox2 ell F x 0 = -(pointFun (fApprox ell F 1) x) := by
  classical
  by_cases hx : x = 0
  · subst hx
    simp [fApprox2, pointFun]
  · set L : GrVertex 1 V :=
      ⟨Submodule.span F2 {x}, finrank_span_singleton (K := F2) hx⟩ with hLdef
    have h1 : fApprox2 ell F x 0 = grMu F - zoomIn ell (Submodule.span F2 {x}) F := by
      unfold fApprox2
      rw [dite_eq_right hx, dite_eq_left (Or.inl rfl)]
    have h2 : pointFun (fApprox ell F 1) x = fApprox ell F 1 L := by
      unfold pointFun
      rw [dite_eq_right hx]
    rw [h1, h2, fApprox_one F L]
    show grMu F - zoomIn ell (Submodule.span F2 {x}) F
      = -(zoomIn ell (Submodule.span F2 {x}) F - grMu F)
    ring

/-- **The `M` estimate.**  `∑_ψ f̂_{≈2}(φ, ψ)` is a level-one Fourier coefficient, so
pseudorandomness at level one bounds it by `ε/[ℓ 1]`. -/
theorem abs_sum_fourierCoeff2_second_le (hell : 2 ≤ ell)
    (hkl : ell < Module.finrank F2 V) {F : GrVertex ell V → ℝ} {eps : ℝ} (heps0 : 0 ≤ eps)
    (hpr : PseudorandomFun ell 2 eps F) (φ : V →ₗ[F2] F2) :
    |∑ ψ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ ψ|
      ≤ eps / (gauss2 ell 1 : ℝ) := by
  classical
  rw [sum_fourierCoeff2_second]
  have hfun : (fun x : V => fApprox2 ell F x 0)
      = fun x : V => -(pointFun (fApprox ell F 1) x) :=
    funext fun x => fApprox2_zero_right F x
  rw [hfun]
  have hneg : fourierCoeff (fun x : V => -(pointFun (fApprox ell F 1) x)) φ
      = -fourierCoeff (pointFun (fApprox ell F 1)) φ := by
    unfold fourierCoeff Probability.avg
    rw [← neg_div]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hneg, abs_neg]
  exact abs_fourierCoeff_fApprox_one_le (by omega) hkl heps0 (claim78 hell F hpr) φ

/-! ### §7.3.6's row bound, in the form Claims 7.9 and 6.2 support

This is the *weak* row bound: everything provable from `‖ĝ‖_∞`, `‖f_{≈2}‖₂²` and Parseval
alone.  It is a factor `2^ℓ` short of Claim 7.9 item 4, which is why the `d = 5` class needs
`section736_sharp` further below — and that one needs the exact-coefficient form of Lemma 7.4
(source note E77). -/

omit [DecidableEq V] in
/-- The two-variable transform is the iterated one. -/
theorem fourierCoeff2_eq_iterated (g : V → V → ℝ) (φ ψ : V →ₗ[F2] F2) :
    fourierCoeff2 g φ ψ
      = fourierCoeff (fun y : V => fourierCoeff (fun x : V => g x y) φ) ψ := by
  classical
  have hinner : ∀ y : V,
      fourierCoeff (fun x : V => g x y) φ * f2Sign (ψ y)
        = Probability.avg (fun x : V => g x y * f2Sign (φ x) * f2Sign (ψ y)) := by
    intro y
    rw [fourierCoeff, ← avg_mul_const]
  rw [fourierCoeff]
  rw [congrArg Probability.avg (funext hinner),
    avg_avg_prod' (fun (x y : V) => g x y * f2Sign (φ x) * f2Sign (ψ y))]
  rfl

omit [DecidableEq V] in
/-- **§7.3.6's row sum, by Parseval in the second variable.** -/
theorem sum_sq_fourierCoeff2_row_eq (g : V → V → ℝ) (φ : V →ₗ[F2] F2) :
    ∑ ψ : V →ₗ[F2] F2, fourierCoeff2 g φ ψ ^ 2
      = Probability.avg (fun y : V => fourierCoeff (fun x : V => g x y) φ ^ 2) := by
  classical
  rw [Finset.sum_congr rfl (fun ψ (_ : ψ ∈ Finset.univ) => by
    rw [fourierCoeff2_eq_iterated g φ ψ])]
  exact (fourier_parseval _).symm

omit [DecidableEq V] in
/-- **§7.3.6's row bound**: a uniform bound on the one-variable transforms bounds the row
sum of `f̂_{≈2}²` by its square. -/
theorem sum_sq_fourierCoeff2_row_le' (g : V → V → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : V) (φ : V →ₗ[F2] F2), |fourierCoeff (fun x : V => g x y) φ| ≤ C)
    (φ : V →ₗ[F2] F2) :
    ∑ ψ : V →ₗ[F2] F2, fourierCoeff2 g φ ψ ^ 2 ≤ C ^ 2 := by
  classical
  rw [sum_sq_fourierCoeff2_row_eq]
  have hpt : ∀ y : V, fourierCoeff (fun x : V => g x y) φ ^ 2 ≤ C ^ 2 := by
    intro y
    have h := hC y φ
    nlinarith [h, abs_nonneg (fourierCoeff (fun x : V => g x y) φ),
      sq_abs (fourierCoeff (fun x : V => g x y) φ)]
  refine le_trans (avg_le_avg hpt) ?_
  rw [avg_const]

open Boolean
open Classical in
/-- **§7.3.6, complete**.  The class the row sums bound:
`∑_{S₁}(∑_{S₂} f̂_{≈2}(S₁,S₂)²)² ≤ ‖ĝ‖_∞²·‖f_{≈2}‖₂²`, with `‖ĝ‖_∞` the §7.3.7 bound on the
one-variable transforms of `f_{≈2}(w, ·)`.

This is what Claims 7.9 and 6.2 give on their own, and it is a factor `2^ℓ` weaker than
Claim 7.9 item 4.  `section736_sharp` is the one the `d = 5` class needs; this one records what
the direct argument gives. -/
theorem section736_bound (hell : 2 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {eps : ℝ} (heps0 : 0 ≤ eps)
    (hpr : PseudorandomFun ell 2 eps F)
    {t : ℕ} (hellt : ell = 1 + t) (ht : 1 ≤ t)
    (hkt : ∀ Q : Submodule F2 V, Module.finrank F2 Q = 1 →
      t < Module.finrank F2 (intervalAmbient Q ⊤)) :
    ∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
        fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2
      ≤ (2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2
        * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  set Bg : ℝ := 2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ) with hBgdef
  have hBg0 : (0 : ℝ) ≤ Bg := by
    rw [hBgdef]
    have h1 : (0 : ℝ) ≤ (gauss2 t 1 : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (gauss2 ell 1 : ℝ) := Nat.cast_nonneg _
    positivity
  have hone : ∀ (y : V) (φ : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F x y) φ| ≤ Bg := by
    intro y φ
    have hfun : (fun x : V => fApprox2 ell F x y) = fun x : V => fApprox2 ell F y x :=
      funext fun x => fApprox2_comm F x y
    rw [hfun]
    exact abs_fourierCoeff_gw_le hell hkl heps0 hpr hellt ht hkt y φ
  exact sum_sq_fourier2_row_le (fApprox2 ell F)
    (fun φ₁ => sum_sq_fourierCoeff2_row_le' (fApprox2 ell F) hBg0 hone φ₁)

/-- **§7.4.3's class, normalized**, on the direct row bound.
`2^{5ℓ}·C₅ ≤ 2^{5ℓ}·(‖ĝ‖_∞² + M·B)·‖f_{≈2}‖₂²`.

`equation21` uses `classBound_five_le_sharp` instead: this one inherits
`section736_bound`'s factor of `2^ℓ`, and would leave the `d = 5` class at `O(η²2^ℓ)`. -/
theorem classBound_five_le (hell : 2 ≤ ell) (hkl : ell < Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} {eps : ℝ} (heps0 : 0 ≤ eps)
    (hpr : PseudorandomFun ell 2 eps F)
    {t : ℕ} (hellt : ell = 1 + t) (ht : 1 ≤ t)
    (hkt : ∀ Q : Submodule F2 V, Module.finrank F2 Q = 1 →
      t < Module.finrank F2 (intervalAmbient Q ⊤))
    (B M : ℝ) :
    (2 : ℝ) ^ (5 * ell) * classBound ell F B M 5
      ≤ (2 : ℝ) ^ (5 * ell)
        * ((2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2 + M * B)
        * classNormSq ell F := by
  have h736 := section736_bound hell hkl heps0 hpr hellt ht hkt
  have hcn : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) = classNormSq ell F := rfl
  rw [hcn] at h736
  have h : classBound ell F B M 5
      = (∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
          fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2) + M * B * classNormSq ell F := rfl
  rw [h]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (5 * ell) := by positivity
  have hstep : (∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
        fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2) + M * B * classNormSq ell F
      ≤ ((2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2 + M * B)
        * classNormSq ell F := by
    have : ((2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2 + M * B)
        * classNormSq ell F
        = (2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2
            * classNormSq ell F + M * B * classNormSq ell F := by ring
    rw [this]
    linarith
  calc (2 : ℝ) ^ (5 * ell)
        * ((∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
            fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2) + M * B * classNormSq ell F)
      ≤ (2 : ℝ) ^ (5 * ell)
          * (((2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ)) ^ 2 + M * B)
            * classNormSq ell F) := mul_le_mul_of_nonneg_left hstep hpow.le
    _ = _ := by ring


/-- §7.3.7's class average is nonnegative: for each `w` it is `∑_S ĝ_w(S)⁴`. -/
theorem classAvg737_nonneg (ell : ℕ) (F : GrVertex ell V → ℝ) :
    0 ≤ classAvg737 ell F := by
  classical
  have hinner : ∀ w : V, (0 : ℝ) ≤
      Probability.avg (fun p : V × V × V =>
        fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
          * fApprox2 ell F w (p.1 + p.2.1 + p.2.2)) := by
    intro w
    rw [fourier_fourth_convolution (fun x : V => fApprox2 ell F w x)]
    exact Finset.sum_nonneg fun S _ => by positivity
  have h := avg_le_avg (f := fun _ : V => (0 : ℝ))
    (g := fun w : V => Probability.avg (fun p : V × V × V =>
      fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
        * fApprox2 ell F w (p.1 + p.2.1 + p.2.2))) hinner
  rw [avg_const (0 : ℝ), avg_avg_prod (fun (w : V) (p : V × V × V) =>
    fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
      * fApprox2 ell F w (p.1 + p.2.1 + p.2.2))] at h
  exact h

/-- **§7.4.2's class, normalized** (§7.3.4).  `C₃ ≤ ‖g‖_∞·‖f_{≈2}‖₂²`. -/
theorem classBound_three_le (F : GrVertex ell V → ℝ)
    {Bq : ℝ} (hBq : ∀ x : V, Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) ≤ Bq)
    (B M : ℝ) : classBound ell F B M 3 ≤ Bq * classNormSq ell F := by
  have hg0 : ∀ x : V, 0 ≤ Probability.avg (fun y : V => fApprox2 ell F x y ^ 2) := by
    intro x
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hA := avg_sq_le_sup_mul_avg
    (fun x : V => Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)) hg0 hBq
  have hcn : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) = classNormSq ell F := rfl
  rw [avg_avg_prod (fun x y : V => fApprox2 ell F x y ^ 2), hcn] at hA
  exact hA


omit [DecidableEq V] in
/-- The autocorrelation's transform is the square of the transform. -/
theorem fourierCoeff_autocorr (g : V → ℝ) (φ : V →ₗ[F2] F2) :
    fourierCoeff (autocorr g) φ = fourierCoeff g φ ^ 2 := by
  have h : autocorr g = crossCorr g g := rfl
  rw [h, fourierCoeff_crossCorr, sq]

omit [DecidableEq V] in
/-- The transform of a separable function is the product of the transforms. -/
theorem fourierCoeff2_prod (g h : V → ℝ) (φ ψ : V →ₗ[F2] F2) :
    fourierCoeff2 (fun x v => g x * h v) φ ψ = fourierCoeff g φ * fourierCoeff h ψ := by
  classical
  unfold fourierCoeff2 fourierCoeff
  rw [← avg_prod_sep (fun x : V => g x * f2Sign (φ x)) (fun v : V => h v * f2Sign (ψ v))]
  exact congrArg _ (funext fun p => by ring)

omit [DecidableEq V] in
/-- Substituting `v = y + z` turns §7.3.8's expectation into an autocorrelation pairing. -/
theorem avg_auto_sub (g : V → ℝ) (u : V → V → ℝ) :
    Probability.avg (fun p : V × V × V => g p.1 * g p.2.1 * g p.2.2 * u p.1 (p.2.1 + p.2.2))
      = Probability.avg (fun q : V × V => g q.1 * autocorr g q.2 * u q.1 q.2) := by
  classical
  rw [← avg_avg_prod (fun (x : V) (p : V × V) =>
    g x * g p.1 * g p.2 * u x (p.1 + p.2)),
    ← avg_avg_prod (fun (x v : V) => g x * autocorr g v * u x v)]
  refine congrArg _ (funext fun x => ?_)
  have hL : Probability.avg (fun p : V × V => g x * g p.1 * g p.2 * u x (p.1 + p.2))
      = g x * Probability.avg (fun p : V × V => g p.1 * g p.2 * u x (p.1 + p.2)) := by
    rw [← avg_const_mul (g x) (fun p : V × V => g p.1 * g p.2 * u x (p.1 + p.2))]
    exact congrArg _ (funext fun p => by ring)
  have hR : Probability.avg (fun v : V => g x * autocorr g v * u x v)
      = g x * Probability.avg (fun v : V => autocorr g v * u x v) := by
    rw [← avg_const_mul (g x) (fun v : V => autocorr g v * u x v)]
    exact congrArg _ (funext fun v => by ring)
  rw [hL, hR, avg_pair_shift g (fun v : V => u x v)]

omit [DecidableEq V] in
/-- **The analytic core of §7.3.8, in the paper's form**:
`|E_{x,v}[g(x)·A_g(v)·u(x,v)]| ≤ ‖ĝ‖_∞·‖g‖₂²·‖u‖₂`. -/
theorem abs_avg_autocorr_mul_le (g : V → ℝ) (u : V → V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ φ : V →ₗ[F2] F2, |fourierCoeff g φ| ≤ B) :
    |Probability.avg (fun p : V × V => g p.1 * autocorr g p.2 * u p.1 p.2)|
      ≤ B * Probability.avg (fun x : V => g x ^ 2)
        * Real.sqrt (Probability.avg (fun p : V × V => u p.1 p.2 ^ 2)) := by
  classical
  have hsum : ∑ φ₁ : V →ₗ[F2] F2, ∑ φ₂ : V →ₗ[F2] F2,
        fourierCoeff2 (fun x v : V => g x * autocorr g v) φ₁ φ₂ * fourierCoeff2 u φ₁ φ₂
      = ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
        fourierCoeff2 (fun x v : V => g x * autocorr g v) p.1 p.2
          * fourierCoeff2 u p.1 p.2 :=
    (Fintype.sum_prod_type (f := fun p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2) =>
      fourierCoeff2 (fun x v : V => g x * autocorr g v) p.1 p.2
        * fourierCoeff2 u p.1 p.2)).symm
  rw [fourier2_plancherel (fun x v : V => g x * autocorr g v) u, hsum]
  have hterm : ∀ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
      fourierCoeff2 (fun x v : V => g x * autocorr g v) p.1 p.2 * fourierCoeff2 u p.1 p.2
        = (fourierCoeff g p.1 * fourierCoeff g p.2) * fourierCoeff2 u p.1 p.2
          * fourierCoeff g p.2 := by
    intro p
    rw [fourierCoeff2_prod, fourierCoeff_autocorr]
    ring
  rw [Finset.sum_congr rfl (fun p _ => hterm p)]
  have hbnd : |∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
        (fourierCoeff g p.1 * fourierCoeff g p.2) * fourierCoeff2 u p.1 p.2
          * fourierCoeff g p.2|
      ≤ B * ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
          |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_mul, abs_mul]
    have h1 : |fourierCoeff g p.2| ≤ B := hB _
    have h2 : (0 : ℝ) ≤ |fourierCoeff g p.1 * fourierCoeff g p.2|
        * |fourierCoeff2 u p.1 p.2| := by positivity
    calc |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2|
          * |fourierCoeff g p.2|
        ≤ |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2| * B :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = B * (|fourierCoeff g p.1 * fourierCoeff g p.2|
          * |fourierCoeff2 u p.1 p.2|) := by ring
  refine le_trans hbnd ?_
  have hcs := sum_abs_mul_le_sqrt
    (fun p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2) => fourierCoeff g p.1 * fourierCoeff g p.2)
    (fun p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2) => fourierCoeff2 u p.1 p.2)
  have hA : ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
      (fourierCoeff g p.1 * fourierCoeff g p.2) ^ 2
      = (Probability.avg (fun x : V => g x ^ 2)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h : ∀ φ : V →ₗ[F2] F2,
        ∑ ψ : V →ₗ[F2] F2, (fourierCoeff g φ * fourierCoeff g ψ) ^ 2
          = fourierCoeff g φ ^ 2 * ∑ ψ : V →ₗ[F2] F2, fourierCoeff g ψ ^ 2 := by
      intro φ
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ => by ring
    rw [Finset.sum_congr rfl (fun φ _ => h φ), ← Finset.sum_mul, ← fourier_parseval g]
    ring
  have hBu : ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2), fourierCoeff2 u p.1 p.2 ^ 2
      = Probability.avg (fun p : V × V => u p.1 p.2 ^ 2) := by
    rw [Fintype.sum_prod_type, ← fourier2_parseval u]
  rw [hA, hBu] at hcs
  have hg0 : (0 : ℝ) ≤ Probability.avg (fun x : V => g x ^ 2) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [Real.sqrt_sq hg0] at hcs
  calc B * ∑ p : (V →ₗ[F2] F2) × (V →ₗ[F2] F2),
        |fourierCoeff g p.1 * fourierCoeff g p.2| * |fourierCoeff2 u p.1 p.2|
      ≤ B * (Probability.avg (fun x : V => g x ^ 2)
          * Real.sqrt (Probability.avg (fun p : V × V => u p.1 p.2 ^ 2))) :=
        mul_le_mul_of_nonneg_left hcs hB0
    _ = _ := by ring

open Boolean
open Classical in
/-- **§7.3.8, in the paper's sharp form**.  `2^{4ℓ}·|E| ≤ ‖ĝ‖_∞·‖f_{≈2}‖₂³` — the
same shape as §7.3.9 and §7.3.10, and a factor `2^{ℓ/2}` better than the bound through
`section738_core`, which bounds `E_w[‖g_w‖₂⁴]` instead of pulling one `ĝ` out first. -/
theorem section738_sharp (F : GrVertex ell V → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (w : V) (φ : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) φ| ≤ B) :
    |Probability.avg (fun q : V × (V × V × V) =>
        fApprox2 ell F q.1 q.2.1 * fApprox2 ell F q.1 q.2.2.1
          * fApprox2 ell F q.1 q.2.2.2
          * fApprox2 ell F q.2.1 (q.2.2.1 + q.2.2.2))|
      ≤ B * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)
        * Real.sqrt (Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2)) := by
  classical
  set N : ℝ := Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) with hNdef
  have hN0 : (0 : ℝ) ≤ N := by
    rw [hNdef]
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [← avg_avg_prod (fun (w : V) (p : V × V × V) =>
    fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
      * fApprox2 ell F p.1 (p.2.1 + p.2.2))]
  refine le_trans (abs_avg_le_avg_abs _) ?_
  have hw : ∀ w : V,
      |Probability.avg (fun p : V × V × V =>
        fApprox2 ell F w p.1 * fApprox2 ell F w p.2.1 * fApprox2 ell F w p.2.2
          * fApprox2 ell F p.1 (p.2.1 + p.2.2))|
        ≤ B * Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) * Real.sqrt N := by
    intro w
    rw [avg_auto_sub (fun x : V => fApprox2 ell F w x) (fun a b => fApprox2 ell F a b)]
    exact abs_avg_autocorr_mul_le (fun x : V => fApprox2 ell F w x)
      (fun a b => fApprox2 ell F a b) hB0 (hB w)
  refine le_trans (avg_le_avg hw) ?_
  have hcollect : Probability.avg (fun w : V =>
        B * Probability.avg (fun x : V => fApprox2 ell F w x ^ 2) * Real.sqrt N)
      = B * Real.sqrt N * Probability.avg (fun w : V =>
          Probability.avg (fun x : V => fApprox2 ell F w x ^ 2)) := by
    rw [← avg_const_mul (B * Real.sqrt N)
      (fun w : V => Probability.avg (fun x : V => fApprox2 ell F w x ^ 2))]
    refine congrArg _ (funext fun w => ?_)
    ring
  rw [hcollect, avg_avg_prod (fun x y : V => fApprox2 ell F x y ^ 2), ← hNdef]
  ring_nf
  rfl

open Boolean
open Classical in
/-- **§7.4.6's class, normalized.**  The four canonical averages of §7.3.7–§7.3.10 and
Lemma 7.15's `‖f_{≈2}‖₂⁴`, all in terms of `‖ĝ‖_∞` and `‖f_{≈2}‖₂²`. -/
theorem classBound_four_le (F : GrVertex ell V → ℝ)
    {Bg : ℝ} (hBg0 : 0 ≤ Bg)
    (hBg : ∀ (w : V) (S : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) S| ≤ Bg)
    (B M : ℝ) :
    classBound ell F B M 4
      ≤ classNormSq ell F ^ 2 + Bg ^ 2 * classNormSq ell F
        + 3 * (Bg * classNormSq ell F * Real.sqrt (classNormSq ell F)) := by
  have hcn : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) = classNormSq ell F := rfl
  have h737 : |classAvg737 ell F| ≤ Bg ^ 2 * classNormSq ell F := by
    rw [abs_of_nonneg (classAvg737_nonneg ell F)]
    have h := section737_core (ell := ell) F hBg
    rw [hcn] at h
    exact h
  have h738 : |classAvg738 ell F|
      ≤ Bg * classNormSq ell F * Real.sqrt (classNormSq ell F) := by
    have h := section738_sharp (ell := ell) F hBg0 hBg
    rw [hcn] at h
    exact h
  have h739 : |classAvg739 ell F|
      ≤ Bg * classNormSq ell F * Real.sqrt (classNormSq ell F) := by
    have h := section739 (ell := ell) F hBg0 hBg
    rw [hcn] at h
    exact h
  have h7310 : |classAvg7310 ell F|
      ≤ Bg * classNormSq ell F * Real.sqrt (classNormSq ell F) := by
    have h := section7310 (ell := ell) F hBg0 hBg
    rw [hcn] at h
    exact h
  have h : classBound ell F B M 4
      = classNormSq ell F ^ 2 + |classAvg737 ell F| + |classAvg738 ell F|
        + |classAvg739 ell F| + |classAvg7310 ell F| := rfl
  rw [h]
  linarith

/-! ## §7.3.6's sharp row bound with exact coefficients

Everything above bounds §7.3.6's class by what Claims 7.9 and 6.2 give directly, and that is
a factor `2^ℓ` too weak for the `d = 5` class.  The sharp bound is **Claim 7.9 item 4**,
which the paper proves in §7.2 using Lemma 7.4. Note E67 identifies the discrepancy in
the approximation there. Summing the squared pointwise error bound over the row can
give an upper bound of order `2^{k-8ℓ}`. The sharp estimate needs the structured
deviations, as described in note E77.

This chapter rebuilds the argument on the exact coefficients.  It needs three things the rest
of §7 does not: the interval restriction `restrictI`/`restrictW` (Definition 7.7 at its other
extreme), the two zoom-out sums `sum_sq_zoomOut_dev_le` and `sum_sq_zoomOut_hyperplane_le`,
and `lemma74_exact` with its coefficients `l74alpha`/`l74beta`/`l74gamma`.  It ends at
`section736_sharp` and `classBound_five_le_sharp`, and, by the same correction, at
`abs_fourierCoeff2_le_sharp`, which the `d = 6` class needs squared. -/

/-! ### The interval restriction

`restrictIn` is the `B = ⊤` case of a general construction: for any interval `[A, B]` of
subspaces, `F` restricted to `Gr[A,B]` transports to a function on `G(B/A, ℓ - dim A)`.
Claim 7.9 item 4 needs the *other* extreme, `A = ⊥`, which is the zoom-out restriction
`F_W` of Definition 7.7. -/

/-- **The interval restriction.**  `F` on the interval `Gr[A,B]`, transported to
`G(B/A, ℓ - dim A)`. -/
noncomputable def restrictI (ell : ℕ) (F : GrVertex ell V → ℝ) {A B : Submodule F2 V}
    (hAB : A ≤ B) {a t : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (L : GrVertex t (intervalAmbient A B)) : ℝ :=
  F (((grIntervalEquiv hAB ha hell).symm L : _) : GrVertex ell V)

omit [DecidableEq V] in
/-- A restriction of a Boolean function is Boolean, so `restrictI` carries indicators to
indicators. -/
theorem restrictI_bool {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ} (ha : Module.finrank F2 A = a)
    (hell : ell = a + t) :
    ∀ L, restrictI ell F hAB ha hell L = 0 ∨ restrictI ell F hAB ha hell L = 1 :=
  fun _ => hbool _

open Boolean
omit [DecidableEq V] in
open Classical in
/-- Summing a restriction over the interval Grassmannian is summing `F` over the slice. -/
theorem sum_restrictI (F : GrVertex ell V → ℝ) {A B : Submodule F2 V} (hAB : A ≤ B)
    {a t : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t) :
    ∑ L : GrVertex t (intervalAmbient A B), restrictI ell F hAB ha hell L
      = ∑ L ∈ grSlice ell A B, F L := by
  classical
  have h1 : ∑ L : GrVertex t (intervalAmbient A B), restrictI ell F hAB ha hell L
      = ∑ L : { L : GrVertex ell V //
          A ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ B }, F (L : GrVertex ell V) :=
    Equiv.sum_comp (grIntervalEquiv hAB ha hell).symm (fun L => F (L : GrVertex ell V))
  rw [h1]
  exact (Finset.sum_subtype (grSlice ell A B) (fun L => mem_grSlice) (fun L => F L)).symm

omit [DecidableEq V] in
/-- **`μ(F_{[A,B]}) = μ_{(A,in),(B,out)}(F)`.** -/
theorem grMu_restrictI (F : GrVertex ell V → ℝ) {A B : Submodule F2 V} (hAB : A ≤ B)
    {a t : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t) :
    grMu (restrictI ell F hAB ha hell) = zoomAvg ell A B F := by
  classical
  have hcard : (grSlice ell A B).card = Fintype.card (GrVertex t (intervalAmbient A B)) :=
    card_grSlice_eq_card_grVertex hAB ha hell
  rw [grMu, Probability.avg, sum_restrictI F hAB ha hell, zoomAvg, Probability.avgOn, ← hcard]
  split_ifs with h
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty, zero_div]
  · rfl

/-- The subspace of `V` in `[A, B]` corresponding to a subspace of `B/A`. -/
noncomputable def liftSubI {A B : Submodule F2 V} (hAB : A ≤ B)
    (p : Submodule F2 (intervalAmbient A B)) : Submodule F2 V :=
  ((intervalOrderIso hAB p : { r : Submodule F2 V // A ≤ r ∧ r ≤ B }) : Submodule F2 V)

omit [Fintype V] [DecidableEq V] in
/-- A lifted subspace of the interval `[A, B]` contains `A`. -/
theorem le_liftSubI {A B : Submodule F2 V} (hAB : A ≤ B)
    (p : Submodule F2 (intervalAmbient A B)) : A ≤ liftSubI hAB p :=
  (intervalOrderIso hAB p).2.1

omit [Fintype V] [DecidableEq V] in
/-- A lifted subspace of the interval `[A, B]` is contained in `B`. -/
theorem liftSubI_le {A B : Submodule F2 V} (hAB : A ≤ B)
    (p : Submodule F2 (intervalAmbient A B)) : liftSubI hAB p ≤ B :=
  (intervalOrderIso hAB p).2.2

omit [Fintype V] [DecidableEq V] in
/-- Lifting out of the interval `[A, B]` is an order embedding. -/
theorem liftSubI_le_iff {A B : Submodule F2 V} (hAB : A ≤ B)
    (p p' : Submodule F2 (intervalAmbient A B)) :
    liftSubI hAB p ≤ liftSubI hAB p' ↔ p ≤ p' := by
  have h : ∀ a b : { r : Submodule F2 V // A ≤ r ∧ r ≤ B },
      ((a : Submodule F2 V) ≤ (b : Submodule F2 V)) ↔ a ≤ b := fun _ _ => Iff.rfl
  rw [liftSubI, liftSubI, h, OrderIso.le_iff_le]

omit [DecidableEq V] in
/-- Lifting out of `[A, B]` adds `dim A` to the rank. -/
theorem finrank_liftSubI {A B : Submodule F2 V} (hAB : A ≤ B)
    (p : Submodule F2 (intervalAmbient A B)) :
    Module.finrank F2 (liftSubI hAB p) = Module.finrank F2 p + Module.finrank F2 A :=
  finrank_intervalOrderIso hAB p

omit [DecidableEq V] in
/-- The lift of a vertex of the interval Grassmannian, as a subspace of `V` — the two-sided
counterpart of `liftSub_symm_coe`. -/
theorem liftSubI_symm_coe {A B : Submodule F2 V} (hAB : A ≤ B) {a t : ℕ}
    (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (Lb : GrVertex t (intervalAmbient A B)) :
    ((((grIntervalEquiv hAB ha hell).symm Lb : _) : GrVertex ell V) : Submodule F2 V)
      = liftSubI hAB (Lb : Submodule F2 (intervalAmbient A B)) := rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The zoom transport for the interval restriction.** -/
theorem zoomAvg_restrictI (F : GrVertex ell V → ℝ) {A B : Submodule F2 V} (hAB : A ≤ B)
    {a t : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    (Q' W' : Submodule F2 (intervalAmbient A B)) :
    zoomAvg t Q' W' (restrictI ell F hAB ha hell)
      = zoomAvg ell (liftSubI hAB Q') (liftSubI hAB W') F := by
  classical
  have hmem : ∀ Lb : GrVertex t (intervalAmbient A B),
      Lb ∈ grSlice t Q' W' ↔
        ((((grIntervalEquiv hAB ha hell).symm Lb : _) : GrVertex ell V)
          ∈ grSlice ell (liftSubI hAB Q') (liftSubI hAB W')) := by
    intro Lb
    rw [mem_grSlice, mem_grSlice, liftSubI_symm_coe, liftSubI_le_iff, liftSubI_le_iff]
  have hinj : Function.Injective
      (fun Lb : GrVertex t (intervalAmbient A B) =>
        (((grIntervalEquiv hAB ha hell).symm Lb : _) : GrVertex ell V)) :=
    Subtype.val_injective.comp (grIntervalEquiv hAB ha hell).symm.injective
  have himg : grSlice ell (liftSubI hAB Q') (liftSubI hAB W')
      = (grSlice t Q' W').image
        (fun Lb : GrVertex t (intervalAmbient A B) =>
          (((grIntervalEquiv hAB ha hell).symm Lb : _) : GrVertex ell V)) := by
    ext L
    constructor
    · intro hL
      refine Finset.mem_image.mpr ⟨grIntervalEquiv hAB ha hell
        ⟨L, ⟨le_trans (le_liftSubI hAB Q') (mem_grSlice.mp hL).1,
          le_trans (mem_grSlice.mp hL).2 (liftSubI_le hAB W')⟩⟩, ?_, ?_⟩
      · rw [hmem, Equiv.symm_apply_apply]
        exact hL
      · rw [Equiv.symm_apply_apply]
    · intro hL
      obtain ⟨Lb, hLb, rfl⟩ := Finset.mem_image.mp hL
      exact (hmem Lb).mp hLb
  rw [zoomAvg, zoomAvg, Probability.avgOn, Probability.avgOn, himg,
    Finset.sum_image (fun a _ b _ h => hinj h), Finset.card_image_of_injective _ hinj]
  rfl

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Pseudorandomness transports to the interval restriction.**  A zoom of `F_{[A,B]}` is a
zoom of `F` with `dim A` more dimensions zoomed in and `codim B` more zoomed out. -/
theorem pseudorandomFun_restrictI (F : GrVertex ell V → ℝ) {A B : Submodule F2 V}
    (hAB : A ≤ B) {a t m : ℕ} (ha : Module.finrank F2 A = a) (hell : ell = a + t)
    {eps eps0 : ℝ}
    (hpr : PseudorandomFun ell (a + submoduleCodim B + m) eps F)
    (hmu : |zoomAvg ell A B F - grMu F| ≤ eps0) :
    PseudorandomFun t m (eps + eps0) (restrictI ell F hAB ha hell) := by
  classical
  intro Q' W' hQW hQ' hW' hdim
  have hcoor : grCoorder A B = a + submoduleCodim B := by
    rw [grCoorder, ha]
  have hamb : Module.finrank F2 (intervalAmbient A B) + (a + submoduleCodim B)
      = Module.finrank F2 V := by
    rw [← hcoor]
    exact finrank_intervalAmbient hAB
  have hlQ : Module.finrank F2 (liftSubI hAB Q') = Module.finrank F2 Q' + a := by
    rw [finrank_liftSubI, ha]
  have hlW : Module.finrank F2 (liftSubI hAB W') = Module.finrank F2 W' + a := by
    rw [finrank_liftSubI, ha]
  have hWle : Module.finrank F2 W' ≤ Module.finrank F2 (intervalAmbient A B) :=
    Submodule.finrank_le W'
  have hdim2 : Module.finrank F2 Q' + submoduleCodim W' = m := hdim
  rw [submoduleCodim] at hdim2
  have hdim' : Module.finrank F2 (liftSubI hAB Q') + submoduleCodim (liftSubI hAB W')
      = a + submoduleCodim B + m := by
    have h1 : submoduleCodim (liftSubI hAB W')
        = Module.finrank F2 V - (Module.finrank F2 W' + a) := by
      rw [submoduleCodim, hlW]
    have h2 : Module.finrank F2 V
        = Module.finrank F2 (intervalAmbient A B) + (a + submoduleCodim B) := hamb.symm
    rw [h1, hlQ, h2]
    omega
  have hQle : Module.finrank F2 (liftSubI hAB Q') ≤ ell := by rw [hlQ, hell]; omega
  have hWge : ell ≤ Module.finrank F2 (liftSubI hAB W') := by rw [hlW, hell]; omega
  have h := hpr (liftSubI hAB Q') (liftSubI hAB W') ((liftSubI_le_iff hAB Q' W').mpr hQW)
    hQle hWge hdim'
  rw [← zoomAvg_restrictI F hAB ha hell Q' W'] at h
  rw [grMu_restrictI]
  have htri := abs_add_le (zoomAvg t Q' W' (restrictI ell F hAB ha hell) - grMu F)
    (grMu F - zoomAvg ell A B F)
  have habs : |grMu F - zoomAvg ell A B F| ≤ eps0 := by rwa [abs_sub_comm]
  have hsimp : zoomAvg t Q' W' (restrictI ell F hAB ha hell) - grMu F
      + (grMu F - zoomAvg ell A B F)
      = zoomAvg t Q' W' (restrictI ell F hAB ha hell) - zoomAvg ell A B F := by ring
  rw [hsimp] at htri
  linarith

/-! ### The zoom-out restriction

`F_W = restrictI ell F (bot_le : ⊥ ≤ W) finrank_bot rfl` — Definition 7.7, on the
ambient `W ⧸ ⊥`. -/

/-- **TR17-094 Definition 7.7**, as an interval restriction. -/
noncomputable def restrictW (ell : ℕ) (F : GrVertex ell V → ℝ) (W : Submodule F2 V) :
    GrVertex ell (intervalAmbient (⊥ : Submodule F2 V) W) → ℝ :=
  restrictI ell F (bot_le : (⊥ : Submodule F2 V) ≤ W) (finrank_bot F2 V) (by omega)

omit [DecidableEq V] in
/-- A zoom-out of a Boolean function is Boolean. -/
theorem restrictW_bool {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    (W : Submodule F2 V) : ∀ L, restrictW ell F W L = 0 ∨ restrictW ell F W L = 1 :=
  restrictI_bool hbool _ _ _

omit [DecidableEq V] in
/-- `μ(F_W) = μ_{W,out}(F)`. -/
theorem grMu_restrictW (F : GrVertex ell V → ℝ) (W : Submodule F2 V) :
    grMu (restrictW ell F W) = zoomOut ell W F :=
  grMu_restrictI F _ _ _

open Boolean
omit [DecidableEq V] in
open Classical in
/-- `F_W` is `(m, ε+ε₀)`-pseudorandom whenever `F` is `(codim W + m, ε)`-pseudorandom and
its zoom-out at `W` is within `ε₀` of `μ(F)`. -/
theorem pseudorandomFun_restrictW (F : GrVertex ell V → ℝ) (W : Submodule F2 V) {m : ℕ}
    {eps eps0 : ℝ} (hpr : PseudorandomFun ell (submoduleCodim W + m) eps F)
    (hmu : |zoomOut ell W F - grMu F| ≤ eps0) :
    PseudorandomFun ell m (eps + eps0) (restrictW ell F W) := by
  refine pseudorandomFun_restrictI F (bot_le : (⊥ : Submodule F2 V) ≤ W) (finrank_bot F2 V)
    (by omega) ?_ hmu
  simpa using hpr

omit [DecidableEq V] in
/-- The interval `[⊥, W]` is `W` itself, so a pure zoom-out does not change the rank. -/
theorem finrank_intervalAmbient_bot (W : Submodule F2 V) :
    Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) W) = Module.finrank F2 W := by
  have h := finrank_intervalAmbient (bot_le : (⊥ : Submodule F2 V) ≤ W)
  rw [grCoorder, finrank_bot, zero_add, submoduleCodim] at h
  have hle : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
  omega

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The zoomed-out function's level-one weight**.  `W^{=1}[F_W] ≤ 300ε^{4/3}` for
every hyperplane `W`: `F_W` is `(1, 2ε)`-pseudorandom by `pseudorandomFun_restrictW` and has
density at most `2ε`, so `levelWeight_one_le_of_pseudorandom` applies at `2ε`.  This is the
zoom-out counterpart of `levelWeight_one_restrictIn_le`, and it is what Claim 7.9 item 4
needs. -/
theorem levelWeight_one_restrictW_le {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 10 < ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    {W : Submodule F2 V} (hW : submoduleCodim W = 1) (hWr : ell ≤ Module.finrank F2 W)
    (hdim : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0
      ≤ (Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) W) : ℝ))
    {Gc : ℕ → GrVertex ell (intervalAmbient (⊥ : Submodule F2 V) W) → ℝ}
    (hGc : IsLevelFamily ell (restrictW ell F W) Gc) :
    levelWeight Gc 1 ≤ 300 * eps ^ ((4 : ℝ) / 3) := by
  classical
  have hell2 : 2 ≤ ell := by omega
  -- `|μ_{W,out}(F) - μ(F)| ≤ ε`, from Claim 7.8.
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 hell2 F hpr
  have hzoom : |zoomOut ell W F - grMu F| ≤ eps := by
    have h := hpr1 ⊥ W bot_le (by simp) hWr (by simp [hW])
    rwa [← zoomOut_def] at h
  -- `F_W` is `(1, 2ε)`-pseudorandom of density at most `2ε`.
  have hprW : PseudorandomFun ell 1 (eps + eps) (restrictW ell F W) := by
    refine pseudorandomFun_restrictW (m := 1) F W ?_ hzoom
    rw [hW]
    exact hpr
  have hmuW : grMu (restrictW ell F W) = zoomOut ell W F := grMu_restrictW F W
  have hdW : zoomOut ell W F ≤ 2 * (2 * eps) := by
    have h := (abs_le.mp hzoom).2
    rw [hmu] at h
    linarith
  have h2eps : (0 : ℝ) < 2 * eps := by linarith
  have hsum : eps + eps = 2 * eps := by ring
  rw [hsum] at hprW
  have hmain := levelWeight_one_le_of_pseudorandom h34 (m := ell) (by omega)
    (restrictW ell F W) (restrictW_bool hbool W) Gc hGc hmuW h2eps heps1 hprW hdW hdim
  have hsplit : (2 * eps) ^ ((4 : ℝ) / 3)
      = (2 : ℝ) ^ ((4 : ℝ) / 3) * eps ^ ((4 : ℝ) / 3) :=
    Real.mul_rpow (by norm_num) heps0.le
  have he43 : (0 : ℝ) < eps ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos heps0 _
  rw [hsplit] at hmain
  nlinarith [hmain, two_rpow_four_thirds_le_three, he43]

/-! ### The two zoom-out sums the row bound rests on

Squaring Lemma 7.4 and summing over `S₂` splits into a sum over the hyperplanes of `W_{S₁}`
(`sum_sq_zoomOut_hyperplane_le`) and two copies of the ambient sum over all of `V*`
(`sum_sq_zoomOut_dev_le`).  Both are sharp, and both survive the E67 correction untouched — it
is only Lemma 7.4, between them, that has to change. -/

omit [Fintype V] [DecidableEq V] in
/-- Lemma 4.2's coefficient is at least `1/(2[ℓ 1])`: in closed form it is
`(1 - 2^{ℓ-k})/[ℓ 1]`, and `k > ℓ` makes the numerator at least `1/2`. -/
theorem lemma42_coeff_ge (hell : 0 < ell) (hk : ell < Module.finrank F2 V) :
    1 / (2 * (gauss2 ell 1 : ℝ))
      ≤ (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
        / ((gauss2 (Module.finrank F2 V) ell : ℝ)
            - (gauss2 (Module.finrank F2 V - 1) ell : ℝ)) := by
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F2 V = m + 1 := ⟨Module.finrank F2 V - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, ell = j + 1 := ⟨ell - 1, by omega⟩
  have hjm : j < m := by omega
  rw [hm, Nat.add_sub_cancel]
  have hden : (gauss2 (m + 1) (j + 1) : ℝ) - (gauss2 m (j + 1) : ℝ)
      = (2 : ℝ) ^ (m - j) * (gauss2 m j : ℝ) := by
    rw [gauss2_succ_succ]
    push_cast
    ring
  have hrec : (gauss2 m (j + 1) : ℝ) * ((2 : ℝ) ^ (j + 1) - 1)
      = (gauss2 m j : ℝ) * ((2 : ℝ) ^ (m - j) - 1) := by
    have h := gauss2_mul_recurrence m j
    have hc : ((gauss2 m (j + 1) * 2 ^ (j + 1) + gauss2 m j : ℕ) : ℝ)
        = ((gauss2 m j * 2 ^ (m - j) + gauss2 m (j + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hc
    linarith
  have hgj : (0 : ℝ) < (gauss2 m j : ℝ) := by exact_mod_cast gauss2_pos hjm.le
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - j) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (m - j) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hone : (gauss2 (j + 1) 1 : ℝ) = (2 : ℝ) ^ (j + 1) - 1 := gauss2_one_real _
  have honepos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [pow_one] at this
    linarith
  rw [hden, hone, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hrec, hgj, hpow2, honepos]

/-- Parseval for a function of lines: `∑_φ (pointFun g)^(φ)² = (∑_{L₁} g(L₁)²)/2^k`. -/
theorem sum_sq_fourierCoeff_pointFun (g : GrVertex 1 V → ℝ) :
    ∑ φ : V →ₗ[F2] F2, fourierCoeff (pointFun g) φ ^ 2
      = (∑ L1 : GrVertex 1 V, g L1 ^ 2) / (Fintype.card V : ℝ) := by
  classical
  rw [← fourier_parseval]
  have hpt : ∀ x : V, pointFun g x ^ 2 = pointFun (fun L1 => g L1 ^ 2) x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [pointFun_zero, pointFun_zero]
      ring
    · rw [pointFun, dite_eq_right hx, pointFun, dite_eq_right hx]
  rw [Probability.avg, Finset.sum_congr rfl (fun x _ => hpt x), sum_pointFun]

/-- The level-one Fourier coefficient at `φ = 0` vanishes, because `f_{≈1}` has mean zero. -/
theorem fourierCoeff_pointFun_zero (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    fourierCoeff (pointFun (fApprox ell F 1)) 0 = 0 := by
  classical
  have hzero : ∑ x : V, pointFun (fApprox ell F 1) x = 0 := by
    rw [sum_pointFun,
      Finset.sum_congr rfl (fun L1 _ => fApprox_one F L1),
      sum_zoomIn_sub_grMu_eq_zero hell hk F]
  unfold fourierCoeff Probability.avg
  have hone : ∀ x : V, pointFun (fApprox ell F 1) x * f2Sign ((0 : V →ₗ[F2] F2) x)
      = pointFun (fApprox ell F 1) x := by
    intro x
    simp [f2Sign]
  rw [Finset.sum_congr rfl (fun x _ => hone x), hzero, zero_div]

/-- **The `S₂`-sum of squared zoom-out deviations is the level-one mass**.
Summed over *all* functionals — the `φ = 0` term is zero on both sides. -/
theorem sum_sq_zoomOut_dev (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    ((gauss2 (Module.finrank F2 V - 1) ell : ℝ)
        / ((gauss2 (Module.finrank F2 V) ell : ℝ)
            - (gauss2 (Module.finrank F2 V - 1) ell : ℝ))) ^ 2
        * ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2
      = (∑ L1 : GrVertex 1 V, fApprox ell F 1 L1 ^ 2) / (Fintype.card V : ℝ) := by
  classical
  set c1 : ℝ := (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
    / ((gauss2 (Module.finrank F2 V) ell : ℝ)
        - (gauss2 (Module.finrank F2 V - 1) ell : ℝ)) with hc1
  have hpt : ∀ φ : V →ₗ[F2] F2,
      fourierCoeff (pointFun (fApprox ell F 1)) φ
        = c1 * (zoomOut ell (assocHyperplane φ) F - grMu F) := by
    intro φ
    by_cases hφ : φ = 0
    · subst hφ
      rw [fourierCoeff_pointFun_zero hell hk F, assocHyperplane, LinearMap.ker_zero,
        zoomOut, zoomAvg_bot_top, sub_self, mul_zero]
    · exact lemma42 hell hk F hφ
  rw [← sum_sq_fourierCoeff_pointFun (fApprox ell F 1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun φ _ => by rw [hpt φ, mul_pow]

omit [Fintype V] [DecidableEq V] in
/-- **A functional vanishing on a hyperplane is a multiple of its equation.**  Over `F₂`
that means `χ = 0` or `χ = φ`. -/
theorem eq_zero_or_eq_of_vanish_on_ker {φ χ : V →ₗ[F2] F2} (hφ : φ ≠ 0)
    (h : ∀ x, φ x = 0 → χ x = 0) : χ = 0 ∨ χ = φ := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : V, φ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hφ (LinearMap.ext fun x => by rw [hcon x]; rfl)
  have hv1 : φ v = 1 := by
    rcases Grassmann.f2_eq_zero_or_one (φ v) with h0 | h1
    · exact absurd h0 hv
    · exact h1
  have hkey : ∀ x : V, χ x = φ x * χ v := by
    intro x
    have hmem : φ (x - φ x • v) = 0 := by
      rw [map_sub, map_smul, hv1, smul_eq_mul, mul_one, sub_self]
    have := h _ hmem
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    exact this
  rcases Grassmann.f2_eq_zero_or_one (χ v) with h0 | h1
  · left
    refine LinearMap.ext fun x => ?_
    rw [hkey x, h0, mul_zero]
    rfl
  · right
    refine LinearMap.ext fun x => ?_
    rw [hkey x, h1, mul_one]

/-- **An at-most-two-to-one reindexing.** -/
theorem sum_comp_le_two_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Ψ : α → β) (hfib : ∀ b : β, (Finset.univ.filter (fun a => Ψ a = b)).card ≤ 2)
    (A : β → ℝ) (hA : ∀ b, 0 ≤ A b) :
    ∑ a : α, A (Ψ a) ≤ 2 * ∑ b : β, A b := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to
    (fun (a : α) (_ : a ∈ (Finset.univ : Finset α)) => Finset.mem_univ (Ψ a))
    (fun a => A (Ψ a))
  rw [← h]
  rw [show (2 : ℝ) * ∑ b : β, A b = ∑ b : β, 2 * A b from Finset.mul_sum _ _ _]
  refine Finset.sum_le_sum fun b _ => ?_
  have hconst : ∀ a ∈ (Finset.univ : Finset α).filter (fun a => Ψ a = b), A (Ψ a) = A b := by
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib b) (hA b)

omit [DecidableEq V] in
/-- `liftSubI` sends `⊥` to `A`. -/
theorem liftSubI_bot {A B : Submodule F2 V} (hAB : A ≤ B) : liftSubI hAB ⊥ = A := by
  classical
  refine (Submodule.eq_of_le_of_finrank_eq (le_liftSubI hAB ⊥) ?_).symm
  rw [finrank_liftSubI, finrank_bot, zero_add]

/-- **Restricting a functional to a subspace**, transported to the interval ambient `W/⊥`. -/
noncomputable def restrictFunctional (W : Submodule F2 V) (φ : V →ₗ[F2] F2) :
    intervalAmbient (⊥ : Submodule F2 V) W →ₗ[F2] F2 :=
  Submodule.liftQ ((⊥ : Submodule F2 V).comap W.subtype) (φ.comp W.subtype) (by
    rw [Submodule.comap_bot, Submodule.ker_subtype]
    exact bot_le)

omit [Fintype V] [DecidableEq V] in
/-- `restrictFunctional` is the factorisation of `φ|_W` through the quotient. -/
theorem restrictFunctional_comp_mkQ (W : Submodule F2 V) (φ : V →ₗ[F2] F2) :
    (restrictFunctional W φ).comp ((⊥ : Submodule F2 V).comap W.subtype).mkQ
      = φ.comp W.subtype :=
  Submodule.liftQ_mkQ _ _ _

omit [Fintype V] [DecidableEq V] in
/-- **The hyperplane of `W` cut out by a functional of `V`.** -/
theorem liftSubI_ker_restrictFunctional (W : Submodule F2 V) (φ : V →ₗ[F2] F2) :
    liftSubI (bot_le : (⊥ : Submodule F2 V) ≤ W)
        (LinearMap.ker (restrictFunctional W φ))
      = W ⊓ LinearMap.ker φ := by
  classical
  rw [liftSubI, intervalOrderIso_apply_coe]
  have h1 : Submodule.comap ((⊥ : Submodule F2 V).comap W.subtype).mkQ
      (LinearMap.ker (restrictFunctional W φ))
      = LinearMap.ker (φ.comp W.subtype) := by
    rw [← LinearMap.ker_comp, restrictFunctional_comp_mkQ]
  rw [h1, LinearMap.ker_comp, Submodule.map_comap_subtype]

omit [Fintype V] [DecidableEq V] in
/-- Two functionals with the same restriction agree on `W`.  This is what makes the
zoom-out Fourier transform well defined on `W`'s dual. -/
theorem restrictFunctional_injOn {W : Submodule F2 V} {φ φ' : V →ₗ[F2] F2}
    (h : restrictFunctional W φ = restrictFunctional W φ') :
    ∀ x ∈ W, φ x = φ' x := by
  have h1 : φ.comp W.subtype = φ'.comp W.subtype := by
    rw [← restrictFunctional_comp_mkQ W φ, ← restrictFunctional_comp_mkQ W φ', h]
  intro x hx
  have := LinearMap.congr_fun h1 ⟨x, hx⟩
  exact this

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **The restriction map on functionals is at most two-to-one** onto a hyperplane's dual:
two functionals of `V` agreeing on `ker φ₁` differ by `0` or `φ₁`. -/
theorem card_fiber_restrictFunctional_le {φ₁ : V →ₗ[F2] F2} (hφ₁ : φ₁ ≠ 0)
    (ψ : intervalAmbient (⊥ : Submodule F2 V) (assocHyperplane φ₁) →ₗ[F2] F2) :
    (Finset.univ.filter (fun φ : V →ₗ[F2] F2 =>
      restrictFunctional (assocHyperplane φ₁) φ = ψ)).card ≤ 2 := by
  classical
  rcases Finset.eq_empty_or_nonempty
    ((Finset.univ : Finset (V →ₗ[F2] F2)).filter
      (fun φ => restrictFunctional (assocHyperplane φ₁) φ = ψ)) with hemp | ⟨φ0, hφ0⟩
  · rw [hemp]
    simp
  · have hψ : restrictFunctional (assocHyperplane φ₁) φ0 = ψ := (Finset.mem_filter.mp hφ0).2
    have hsub : (Finset.univ : Finset (V →ₗ[F2] F2)).filter
        (fun φ => restrictFunctional (assocHyperplane φ₁) φ = ψ)
        ⊆ ({φ0, φ0 + φ₁} : Finset (V →ₗ[F2] F2)) := by
      intro φ hφ
      have hφeq : restrictFunctional (assocHyperplane φ₁) φ
          = restrictFunctional (assocHyperplane φ₁) φ0 := by
        rw [(Finset.mem_filter.mp hφ).2, hψ]
      have hvan : ∀ x : V, φ₁ x = 0 → (φ - φ0) x = 0 := by
        intro x hx
        have hxW : x ∈ assocHyperplane φ₁ := by
          rw [assocHyperplane, LinearMap.mem_ker]
          exact hx
        have := restrictFunctional_injOn hφeq x hxW
        rw [LinearMap.sub_apply, this, sub_self]
      rcases eq_zero_or_eq_of_vanish_on_ker hφ₁ hvan with h0 | h1
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        have : φ - φ0 = 0 := h0
        linear_combination (norm := module) this
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        have : φ - φ0 = φ₁ := h1
        linear_combination (norm := module) this
    calc ((Finset.univ : Finset (V →ₗ[F2] F2)).filter
          (fun φ => restrictFunctional (assocHyperplane φ₁) φ = ψ)).card
        ≤ ({φ0, φ0 + φ₁} : Finset (V →ₗ[F2] F2)).card := Finset.card_le_card hsub
      _ ≤ 2 := by
          refine le_trans (Finset.card_insert_le _ _) ?_
          rw [Finset.card_singleton]

/-- The `S₂`-sum of squared zoom-out deviations, as the level-one point-function mass. -/
theorem sum_sq_zoomOut_dev_eq_avg (hell : 0 < ell) (hk : ell < Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) :
    ((gauss2 (Module.finrank F2 V - 1) ell : ℝ)
        / ((gauss2 (Module.finrank F2 V) ell : ℝ)
            - (gauss2 (Module.finrank F2 V - 1) ell : ℝ))) ^ 2
        * ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2
      = Probability.avg (fun z : V => pointFun (fApprox ell F 1) z ^ 2) := by
  classical
  rw [sum_sq_zoomOut_dev hell hk F]
  have hpt : ∀ x : V, pointFun (fApprox ell F 1) x ^ 2
      = pointFun (fun L1 => fApprox ell F 1 L1 ^ 2) x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [pointFun_zero, pointFun_zero]
      ring
    · rw [pointFun, dite_eq_right hx, pointFun, dite_eq_right hx]
  rw [Probability.avg, Finset.sum_congr rfl (fun x _ => hpt x), sum_pointFun]

/-- **The `S₂`-sum of squared zoom-out deviations is `O([ℓ 1]·W^{=1})`**.  Lemma 4.2
turns each deviation into a level-one Fourier coefficient, Parseval sums them, and Claim 6.2
identifies the total. -/
theorem sum_sq_zoomOut_dev_le (hell : 1 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2
      ≤ 8 * (gauss2 ell 1 : ℝ)
        * (levelWeight Fc 1
            + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) := by
  classical
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hkl : ell < Module.finrank F2 V :=
    lt_of_lt_of_le hlt4 (le_trans (Nat.le_mul_of_pos_left _ (by omega)) hk)
  have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    exact_mod_cast gauss2_pos (show 1 ≤ ell by omega)
  set c1 : ℝ := (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
    / ((gauss2 (Module.finrank F2 V) ell : ℝ)
        - (gauss2 (Module.finrank F2 V - 1) ell : ℝ)) with hc1def
  have hclb : 1 / (2 * (gauss2 ell 1 : ℝ)) ≤ c1 := lemma42_coeff_ge (by omega) hkl
  have hcpos : 0 < c1 := lt_of_lt_of_le (by positivity) hclb
  set S : ℝ := ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun φ _ => sq_nonneg _
  have heq := sum_sq_zoomOut_dev_eq_avg (V := V) (ell := ell) (by omega) hkl F
  rw [← hc1def, ← hSdef] at heq
  have hbnd := avg_sq_pointFun_fApprox_one_le' (V := V) (ell := ell) hell hk hbool hFc
    (rfl : levelWeight Fc 1 = levelWeight Fc 1)
  rw [← heq] at hbnd
  -- `c₁² S ≤ 2(η + err)/[ℓ 1]` and `c₁ ≥ 1/(2[ℓ 1])`.
  set E : ℝ := levelWeight Fc 1
    + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) with hEdef
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    have := levelWeight_nonneg Fc 1
    positivity
  have hsq : 1 / (4 * (gauss2 ell 1 : ℝ) ^ 2) ≤ c1 ^ 2 := by
    have h1 : (1 / (2 * (gauss2 ell 1 : ℝ))) ^ 2 ≤ c1 ^ 2 := by
      have h0 : (0 : ℝ) ≤ 1 / (2 * (gauss2 ell 1 : ℝ)) := by positivity
      nlinarith
    calc 1 / (4 * (gauss2 ell 1 : ℝ) ^ 2) = (1 / (2 * (gauss2 ell 1 : ℝ))) ^ 2 := by
          rw [div_pow]
          norm_num
          ring
      _ ≤ c1 ^ 2 := h1
  have hmid : S / (4 * (gauss2 ell 1 : ℝ) ^ 2) ≤ 2 * E / (gauss2 ell 1 : ℝ) := by
    calc S / (4 * (gauss2 ell 1 : ℝ) ^ 2) = 1 / (4 * (gauss2 ell 1 : ℝ) ^ 2) * S := by ring
      _ ≤ c1 ^ 2 * S := mul_le_mul_of_nonneg_right hsq hS0
      _ ≤ 2 * E / (gauss2 ell 1 : ℝ) := hbnd
  rw [div_le_div_iff₀ (by positivity) hge] at hmid
  nlinarith [hmid, hge, hE0]

omit [DecidableEq V] in
/-- A zoom-out inside `W` is the corresponding zoom-out in `V`. -/
theorem zoomOut_restrictW (F : GrVertex ell V → ℝ) (W : Submodule F2 V)
    (p : Submodule F2 (intervalAmbient (⊥ : Submodule F2 V) W)) :
    zoomOut ell p (restrictW ell F W)
      = zoomOut ell (liftSubI (bot_le : (⊥ : Submodule F2 V) ≤ W) p) F := by
  rw [zoomOut, zoomOut, restrictW,
    zoomAvg_restrictI F (bot_le : (⊥ : Submodule F2 V) ≤ W) (finrank_bot F2 V) (by omega) ⊥ p,
    liftSubI_bot]

open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 7.9 item 4's first sum**.  `∑_{S₂}(μ_{W₁∩W₂,out}(F) - μ_{W₁,out}(F))²`
is at most `16[ℓ 1]` times the level-one weight of `F_{W₁}`: the map `S₂ ↦ S₂ ∩ W₁` is
two-to-one onto the hyperplanes of `W₁`, and inside `W₁` the sum is `sum_sq_zoomOut_dev_le`. -/
theorem sum_sq_zoomOut_hyperplane_le (hell : 1 < ell)
    {φ₁ : V →ₗ[F2] F2} (hφ₁ : φ₁ ≠ 0)
    (hkW : 27 * ell ^ 4
      ≤ Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) (assocHyperplane φ₁)))
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Gc : ℕ → GrVertex ell (intervalAmbient (⊥ : Submodule F2 V) (assocHyperplane φ₁)) → ℝ}
    (hGc : IsLevelFamily ell (restrictW ell F (assocHyperplane φ₁)) Gc) :
    ∑ φ₂ : V →ₗ[F2] F2,
        (zoomOut ell (assocHyperplane φ₁ ⊓ LinearMap.ker φ₂) F
          - zoomOut ell (assocHyperplane φ₁) F) ^ 2
      ≤ 16 * (gauss2 ell 1 : ℝ)
        * (levelWeight Gc 1 + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
            / (2 : ℝ) ^ (Module.finrank F2
                (intervalAmbient (⊥ : Submodule F2 V) (assocHyperplane φ₁)) / 2)) := by
  classical
  set W : Submodule F2 V := assocHyperplane φ₁ with hWdef
  set G : GrVertex ell (intervalAmbient (⊥ : Submodule F2 V) W) → ℝ := restrictW ell F W
    with hGdef
  set A : (intervalAmbient (⊥ : Submodule F2 V) W →ₗ[F2] F2) → ℝ := fun ψ =>
    (zoomOut ell (assocHyperplane ψ) G - grMu G) ^ 2 with hAdef
  have hA0 : ∀ ψ, 0 ≤ A ψ := fun ψ => sq_nonneg _
  have hpt : ∀ φ₂ : V →ₗ[F2] F2,
      A (restrictFunctional W φ₂)
        = (zoomOut ell (W ⊓ LinearMap.ker φ₂) F - zoomOut ell W F) ^ 2 := by
    intro φ₂
    rw [hAdef]
    simp only
    rw [hGdef, zoomOut_restrictW, assocHyperplane, liftSubI_ker_restrictFunctional,
      grMu_restrictW]
  have hstep : ∑ φ₂ : V →ₗ[F2] F2, A (restrictFunctional W φ₂)
      ≤ 2 * ∑ ψ : intervalAmbient (⊥ : Submodule F2 V) W →ₗ[F2] F2, A ψ :=
    sum_comp_le_two_mul (restrictFunctional W) (card_fiber_restrictFunctional_le hφ₁) A hA0
  have hinner := sum_sq_zoomOut_dev_le (V := intervalAmbient (⊥ : Submodule F2 V) W)
    (ell := ell) hell hkW (restrictW_bool hbool W) hGc
  rw [Finset.sum_congr rfl (fun φ₂ _ => hpt φ₂)] at hstep
  linarith [hstep, hinner]

/-! ### Row estimates from a uniform pointwise error bound

`claim79_row_le` and `claim79_row_numeric` give bounds modeled on the argument for
Claim 7.9 item 4. The pointwise estimate from `lemma74` yields a row-error upper bound
that grows with `k` when the dimension `ℓ` is fixed. See notes E67 and E77. -/

/-- `(a₁+…+a₅)² ≤ 5(a₁²+…+a₅²)` in the shape Claim 7.9 item 4 uses it, with the
five terms grouped as three deviations and one error. -/
theorem sq_le_of_lemma74 {x cc A B C e : ℝ} (h : |x - cc * (A - B - C)| ≤ e) :
    x ^ 2 ≤ 6 * cc ^ 2 * (A ^ 2 + B ^ 2 + C ^ 2) + 2 * e ^ 2 := by
  have h1 := abs_le.mp h
  have h2 : (A - B - C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
    nlinarith [sq_nonneg (A + B), sq_nonneg (A + C), sq_nonneg (B - C)]
  have hd : (x - cc * (A - B - C)) ^ 2 ≤ e ^ 2 := by nlinarith [h1.1, h1.2]
  have hy : x ^ 2 ≤ 2 * (cc * (A - B - C)) ^ 2 + 2 * (x - cc * (A - B - C)) ^ 2 := by
    nlinarith [sq_nonneg (cc * (A - B - C) - (x - cc * (A - B - C)))]
  have h3 : cc ^ 2 * (A - B - C) ^ 2 ≤ cc ^ 2 * (3 * (A ^ 2 + B ^ 2 + C ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg cc)
  nlinarith [hy, hd, h3]

omit [DecidableEq V] in
/-- Reindexing `φ₂ ↦ φ₁ + φ₂` is a bijection of the dual. -/
theorem sum_shift_dual (φ₁ : V →ₗ[F2] F2) (f : (V →ₗ[F2] F2) → ℝ) :
    ∑ φ₂ : V →ₗ[F2] F2, f (φ₁ + φ₂) = ∑ φ : V →ₗ[F2] F2, f φ :=
  Equiv.sum_comp (Equiv.addLeft φ₁) f

open Boolean
open Classical in
/-- **TR17-094 Claim 7.9 item 4**, in terms of the two sums its proof rests on.
Lemma 7.4 writes `f̂_{≈2}(S₁,S₂)` as `c₂(k,ℓ)` times three zoom-out
deviations plus an error; squaring and summing over `S₂` splits into the hyperplane sum `S1`
and two copies of the ambient sum `S2`.

The bound from `lemma74` is `(2^{4ℓ}/2^k + 2^{11}/2^{4ℓ})‖F‖_∞`. Summing its square over
`S₂` can give an upper bound of order `2^{k-8ℓ}` at fixed `ℓ`. The exact-coefficient
version gives a pointwise error bound `40‖F‖_∞/2^k`; see notes E67 and E77. -/
theorem claim79_row_le (hell : 3 ≤ ell) (hk : 4 * ell + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {φ₁ : V →ₗ[F2] F2} (hφ₁ : φ₁ ≠ 0) {S1 S2 : ℝ}
    (hS1 : ∑ φ₂ : V →ₗ[F2] F2,
        (zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F
          - zoomOut ell (LinearMap.ker φ₁) F) ^ 2 ≤ S1)
    (hS2 : ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2 ≤ S2) :
    ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 2
      ≤ 6 * (c2Coeff (Module.finrank F2 V) ell) ^ 2 * (S1 + 2 * S2)
        + 2 * (Fintype.card V : ℝ)
          * (((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
              + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) * 1) ^ 2 := by
  classical
  have hkl : ell < Module.finrank F2 V := by omega
  have hM : ∀ L, |F L| ≤ 1 := by
    intro L
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  set c : ℝ := c2Coeff (Module.finrank F2 V) ell with hcdef
  set Err : ℝ := ((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
    + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) * 1 with hErrdef
  set A : (V →ₗ[F2] F2) → ℝ := fun φ₂ =>
    zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F
      - zoomOut ell (LinearMap.ker φ₁) F with hAdef
  set B : (V →ₗ[F2] F2) → ℝ := fun φ₂ =>
    zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F - grMu F with hBdef
  set C : (V →ₗ[F2] F2) → ℝ := fun φ₂ =>
    zoomOut ell (LinearMap.ker φ₂) F - grMu F with hCdef
  obtain ⟨h73a, h73b, -⟩ := claim73 (V := V) (ell := ell) (by omega) hkl F
  have hErr0 : 0 ≤ Err := by
    rw [hErrdef]
    positivity
  have hpt : ∀ φ₂ : V →ₗ[F2] F2,
      fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 2
        ≤ 6 * c ^ 2 * (A φ₂ ^ 2 + B φ₂ ^ 2 + C φ₂ ^ 2) + 2 * Err ^ 2 := by
    intro φ₂
    have hrhs : 0 ≤ 6 * c ^ 2 * (A φ₂ ^ 2 + B φ₂ ^ 2 + C φ₂ ^ 2) + 2 * Err ^ 2 := by
      positivity
    by_cases h0 : φ₂ = 0
    · subst h0
      rw [h73a φ₁]
      simpa using hrhs
    by_cases heq : φ₁ = φ₂
    · have hzero : fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ = 0 := by
        rw [← heq, h73b φ₁ φ₁, show φ₁ + φ₁ = 0 from by
          rw [← two_smul F2 φ₁]
          simp [show (2 : F2) = 0 from rfl], h73a φ₁]
      rw [hzero]
      simpa using hrhs
    · have h74 := lemma74 (V := V) (ell := ell) (by omega) hk F 1 hM hφ₁ h0 heq
      rw [show (zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F - grMu F
            - (zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F + zoomOut ell (LinearMap.ker φ₁) F
              + zoomOut ell (LinearMap.ker φ₂) F - 3 * grMu F))
          = A φ₂ - B φ₂ - C φ₂ from by rw [hAdef, hBdef, hCdef]; ring] at h74
      exact sq_le_of_lemma74 h74
  refine le_trans (Finset.sum_le_sum (fun φ₂ _ => hpt φ₂)) ?_
  have hsplit : ∑ φ₂ : V →ₗ[F2] F2,
      (6 * c ^ 2 * (A φ₂ ^ 2 + B φ₂ ^ 2 + C φ₂ ^ 2) + 2 * Err ^ 2)
      = 6 * c ^ 2 * ((∑ φ₂ : V →ₗ[F2] F2, A φ₂ ^ 2) + (∑ φ₂ : V →ₗ[F2] F2, B φ₂ ^ 2)
          + ∑ φ₂ : V →ₗ[F2] F2, C φ₂ ^ 2)
        + (Fintype.card (V →ₗ[F2] F2) : ℝ) * (2 * Err ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplit, card_dual_eq_card]
  have hBsum : (∑ φ₂ : V →ₗ[F2] F2, B φ₂ ^ 2)
      = ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2 := by
    rw [hBdef]
    exact sum_shift_dual φ₁ (fun φ => (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2)
  have hCsum : (∑ φ₂ : V →ₗ[F2] F2, C φ₂ ^ 2)
      = ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2 := rfl
  have hAsum : (∑ φ₂ : V →ₗ[F2] F2, A φ₂ ^ 2) ≤ S1 := hS1
  rw [hBsum, hCsum]
  have hc2 : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  nlinarith [hAsum, hS2, hc2]

open Boolean
open Classical in
/-- **TR17-094 Claim 7.9 item 4, with the constants.**
The first summand is the sharp `O(2^{-3ℓ}ε^{4/3})` the paper claims — a factor `2^{-ℓ}` better
than anything `‖f̂_{≈2}‖_∞` and Parseval can give, and what §7.3.6 needs.

The second summand is the upper bound `2·2^k·(2^{4ℓ-k} + 2^{11-4ℓ})²` for the total
squared error, which grows at fixed `ℓ` (notes E67 and E77).
The two *sums* it rests on — `sum_sq_zoomOut_hyperplane_le` and
`sum_sq_zoomOut_dev_le`, with the zoom-out restriction lemmas behind them — are sharp;
what has to change is Lemma 7.4, kept in its exact-coefficient form. -/
theorem claim79_row_numeric {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 10 < ell) (hk : 27 * ell ^ 4 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ))
    {φ₁ : V →ₗ[F2] F2} (hφ₁ : φ₁ ≠ 0) :
    ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 2
      ≤ 384 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
          * (400 * eps ^ ((4 : ℝ) / 3)
             + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
             + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
        + 2 * (Fintype.card V : ℝ)
          * (((2 : ℝ) ^ (4 * ell) / (2 : ℝ) ^ (Module.finrank F2 V)
              + (2 : ℝ) ^ (11 : ℕ) / (2 : ℝ) ^ (4 * ell)) * 1) ^ 2 := by
  classical
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hkl : ell < Module.finrank F2 V := by
    have : ell ^ 4 ≤ 27 * ell ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hk4 : 4 * ell + 1 ≤ Module.finrank F2 V := by
    have h1 : 4 * ell ≤ 4 * ell ^ 4 := Nat.mul_le_mul_left 4 hlt4.le
    have h2 : 4 * ell ^ 4 ≤ 27 * ell ^ 4 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    exact_mod_cast gauss2_pos (show 1 ≤ ell by omega)
  set W : Submodule F2 V := assocHyperplane φ₁ with hWdef
  have hWcod : submoduleCodim W = 1 := submoduleCodim_assocHyperplane hφ₁
  have hWr : Module.finrank F2 W + 1 = Module.finrank F2 V :=
    finrank_assocHyperplane_add_one hφ₁
  have hamb : Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) W)
      = Module.finrank F2 V - 1 := by
    rw [finrank_intervalAmbient_bot]
    omega
  -- The hyperplane sum.
  obtain ⟨Gc, hGc1, hGc2⟩ :=
    exists_levelDecomposition (V := intervalAmbient (⊥ : Submodule F2 V) W) (ell := ell)
      (restrictW ell F W)
  have hGc : IsLevelFamily ell (restrictW ell F W) Gc := ⟨hGc1, hGc2⟩
  have hcast : ((Module.finrank F2 V - 1 : ℕ) : ℝ) = (Module.finrank F2 V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank F2 V)]
    norm_num
  have hdimW : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0
      ≤ (Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) W) : ℝ) := by
    rw [hamb, hcast]
    linarith
  have hetaG : levelWeight Gc 1 ≤ 300 * eps ^ ((4 : ℝ) / 3) :=
    levelWeight_one_restrictW_le h34 hell hbool hmu heps0 heps1 hde hpr hWcod
      (by omega) hdimW hGc
  have hS1 := sum_sq_zoomOut_hyperplane_le (V := V) (ell := ell) (by omega) hφ₁
    (by rw [hamb]; omega) hbool hGc
  rw [hamb] at hS1
  -- The ambient sum.
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 (by omega) F hpr
  have hetaF : levelWeight Fc 1 ≤ 100 * eps ^ ((4 : ℝ) / 3) :=
    levelWeight_one_le_of_pseudorandom h34 (m := ell) (by omega) F hbool Fc hFc hmu heps0
      (by linarith) hpr1 (by linarith) hdimA
  have hS2 := sum_sq_zoomOut_dev_le (V := V) (ell := ell) (by omega) (by omega) hbool hFc
  set eG : ℝ := 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
    with heGdef
  set eF : ℝ := 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
    with heFdef
  have heG0 : 0 ≤ eG := by rw [heGdef]; positivity
  have heF0 : 0 ≤ eF := by rw [heFdef]; positivity
  have hmain := claim79_row_le (V := V) (ell := ell) (by omega) hk4 hbool hφ₁
    (S1 := 16 * (gauss2 ell 1 : ℝ) * (300 * eps ^ ((4 : ℝ) / 3) + eG))
    (S2 := 8 * (gauss2 ell 1 : ℝ) * (100 * eps ^ ((4 : ℝ) / 3) + eF))
    (by
      refine le_trans hS1 ?_
      have : levelWeight Gc 1 + eG ≤ 300 * eps ^ ((4 : ℝ) / 3) + eG := by linarith
      nlinarith [hge, this])
    (by
      refine le_trans hS2 ?_
      have : levelWeight Fc 1 + eF ≤ 100 * eps ^ ((4 : ℝ) / 3) + eF := by linarith
      nlinarith [hge, this])
  refine le_trans hmain ?_
  -- `c₂ ≤ 2/2^{2ℓ}`.
  obtain ⟨hc0, hcle⟩ := c2Coeff_nonneg_and_le (ell := ell)
    (k := Module.finrank F2 V) (by omega) (by omega)
  have hcsq : (c2Coeff (Module.finrank F2 V) ell) ^ 2 ≤ 4 / (2 : ℝ) ^ (4 * ell) := by
    have h1 : (c2Coeff (Module.finrank F2 V) ell) ^ 2 ≤ (2 / (2 : ℝ) ^ (2 * ell)) ^ 2 := by
      nlinarith [hc0, hcle]
    calc (c2Coeff (Module.finrank F2 V) ell) ^ 2 ≤ (2 / (2 : ℝ) ^ (2 * ell)) ^ 2 := h1
      _ = 4 / (2 : ℝ) ^ (4 * ell) := by
          rw [div_pow, ← pow_mul]
          norm_num
          congr 1
          ring
  have he43 : (0 : ℝ) ≤ eps ^ ((4 : ℝ) / 3) := (Real.rpow_pos_of_pos heps0 _).le
  have hsum0 : (0 : ℝ) ≤ 16 * (gauss2 ell 1 : ℝ) * (300 * eps ^ ((4 : ℝ) / 3) + eG)
      + 2 * (8 * (gauss2 ell 1 : ℝ) * (100 * eps ^ ((4 : ℝ) / 3) + eF)) := by positivity
  have hpow0 : (0 : ℝ) < (2 : ℝ) ^ (4 * ell) := by positivity
  have hstep : 6 * (c2Coeff (Module.finrank F2 V) ell) ^ 2
        * (16 * (gauss2 ell 1 : ℝ) * (300 * eps ^ ((4 : ℝ) / 3) + eG)
          + 2 * (8 * (gauss2 ell 1 : ℝ) * (100 * eps ^ ((4 : ℝ) / 3) + eF)))
      ≤ 6 * (4 / (2 : ℝ) ^ (4 * ell))
        * (16 * (gauss2 ell 1 : ℝ) * (300 * eps ^ ((4 : ℝ) / 3) + eG)
          + 2 * (8 * (gauss2 ell 1 : ℝ) * (100 * eps ^ ((4 : ℝ) / 3) + eF))) := by
    nlinarith [hcsq, hsum0]
  have hfin : 6 * (4 / (2 : ℝ) ^ (4 * ell))
        * (16 * (gauss2 ell 1 : ℝ) * (300 * eps ^ ((4 : ℝ) / 3) + eG)
          + 2 * (8 * (gauss2 ell 1 : ℝ) * (100 * eps ^ ((4 : ℝ) / 3) + eF)))
      = 384 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
        * (400 * eps ^ ((4 : ℝ) / 3) + eG + eF) := by
    field_simp
    ring
  linarith [hstep, hfin]

/-! ### Lemma 7.4's three exact coefficients, and the correction

Keeping `α`, `β - κ` and `γ` leaves a pointwise error bound of `40‖F‖_∞/2^k` and
an `O(2^{-k})` bound for the `S₂`-sum of squared errors.
All three coefficients are `Θ(2^{-2ℓ})` and `α - β + κ = Θ(2^{-k-2ℓ})`, which is everything
the paper's proof of Claim 7.9 item 4 uses, so it goes through verbatim, with a worse absolute
constant. See source note E77. -/

/-- The three exact coefficients of Lemma 7.4, before they are collapsed to
`c₂(k,ℓ)`.  With `A = 2^ℓ` and `B = 2^k`. -/
noncomputable def l74alpha (A B : ℝ) : ℝ := (B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))

/-- Lemma 7.4's second coefficient `β`. -/
noncomputable def l74beta (A B : ℝ) : ℝ :=
  (B - A) * (B - 2) / (B ^ 2 * (A - 2)) - (B - A) / (B * (A - 1))

/-- Lemma 7.4's third coefficient `γ`. -/
noncomputable def l74gamma (A B : ℝ) : ℝ :=
  (B - A) * (B - 2) / (B ^ 2 * (A - 1) * (A - 2))

/-- **TR17-094 Lemma 7.4, in its exact-coefficient form**.  This is `lemma74`
*before* the three coefficients are replaced by `c₂(k, ℓ)` — the replacement is what costs
the `2^{11}/2^{4ℓ}` term in the pointwise estimate (note E67). The bound here is
`40‖F‖_∞/2^k`, which gives a decaying upper bound for the `S₂`-sum (note E77). -/
theorem lemma74_exact (hell : 2 < ell) (hk : 4 * ell + 1 ≤ Module.finrank F2 V)
    (F : GrVertex ell V → ℝ) (M : ℝ) (hM : ∀ L, |F L| ≤ M)
    {φ₁ φ₂ : V →ₗ[F2] F2} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0) (hne : φ₁ ≠ φ₂) :
    |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
        - (l74alpha ((2 : ℝ) ^ ell) ((2 : ℝ) ^ (Module.finrank F2 V))
              * (zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F - grMu F)
            - l74beta ((2 : ℝ) ^ ell) ((2 : ℝ) ^ (Module.finrank F2 V))
              * ((zoomOut ell (LinearMap.ker φ₁) F - grMu F)
                + (zoomOut ell (LinearMap.ker φ₂) F - grMu F))
            - l74gamma ((2 : ℝ) ^ ell) ((2 : ℝ) ^ (Module.finrank F2 V))
              * (zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F - grMu F))|
      ≤ 40 * M / (2 : ℝ) ^ (Module.finrank F2 V) := by
  classical
  -- `M` is nonnegative because `Gr(V, ℓ)` is nonempty.
  have hcardpos : 0 < Fintype.card (GrVertex ell V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos (by omega)
  obtain ⟨L0⟩ := Fintype.card_pos_iff.mp hcardpos
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM L0)
  -- Parametrise `ℓ = e+2`, `k = e+d+4`.
  obtain ⟨e, he⟩ : ∃ e, ell = e + 2 := ⟨ell - 2, by omega⟩
  subst he
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank F2 V = e + d + 4 := ⟨Module.finrank F2 V - e - 4, by omega⟩
  have he1 : 1 ≤ e := by omega
  have hde : 3 * e + 5 ≤ d := by omega
  -- The two scales.
  have hA8 : (8 : ℝ) ≤ (2 : ℝ) ^ (e + 2) := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ (e + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hY4 : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcardV : (Fintype.card V : ℝ) = (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by
    have h : Fintype.card V = 2 ^ Module.finrank F2 V := by
      rw [← Nat.card_eq_fintype_card]
      exact card_eq_two_pow_finrank
    rw [h, hd, ← pow_add]
    push_cast
    congr 1
    omega
  -- The pieces.
  have heq30 := abs_fourierCoeff2_sub_equation30_le (V := V) (ell := e + 2)
    (by omega) (by omega) F hM0 hM h₁ h₂ hne
  have hdiag := abs_sum_quadrant_sub_offdiag (V := V) (ell := e + 2) F hM0 hM φ₁ φ₂
  have hexp := sum_pairs_zoomIn_expand (V := V) (ell := e + 2) (by omega) (by omega) F h₁ h₂ hne
  have hl1 := lemma42 (V := V) (ell := e + 2) (by omega) (by omega) F h₁
  have hl2 := lemma42 (V := V) (ell := e + 2) (by omega) (by omega) F h₂
  -- Normalise indices and powers so `hexp` matches `pair_term_centered`.
  rw [hd, show e + d + 4 - 1 = e + d + 3 from by omega,
    show e + d + 4 - 2 = e + d + 2 from by omega,
    show e + 2 - 2 = e from by omega,
    show 2 * (e + 2) - 2 = 2 * e + 2 from by omega] at hexp
  rw [hd, show e + d + 4 - 1 = e + d + 3 from by omega] at hl1 hl2
  unfold assocHyperplane at hl1 hl2
  have hpowA : (2 : ℝ) ^ (2 * e + 2) = ((2 : ℝ) ^ (e + 2)) ^ 2 / 4 := by
    rw [← pow_mul, show (e + 2) * 2 = 2 * e + 2 + 2 from by omega,
      pow_add (2 : ℝ) (2 * e + 2) 2]
    norm_num
  have hpowB : (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 2) / 4 := by
    rw [pow_add]
    norm_num
  rw [hpowA, hpowB] at hexp
  have hgpos : (0 : ℝ) < (gauss2 (e + d + 2) e : ℝ) := by
    exact_mod_cast gauss2_pos (by omega)
  have hA4 : (4 : ℝ) ≤ (2 : ℝ) ^ (e + 2) := by linarith
  -- The centred pair term, with `[k-2, ℓ-2]` cancelled out of every coefficient.
  have hpt := pair_term_centered (X := (2 : ℝ) ^ (e + 2)) (Y := (2 : ℝ) ^ (d + 2))
    (G2 := (gauss2 (e + d + 2) (e + 2) : ℝ)) (G3 := (gauss2 (e + d + 3) (e + 2) : ℝ))
    (G4 := (gauss2 (e + d + 4) (e + 2) : ℝ)) (g := (gauss2 (e + d + 2) e : ℝ))
    (Z1 := zoomOut (e + 2) (LinearMap.ker φ₁) F)
    (Z2 := zoomOut (e + 2) (LinearMap.ker φ₂) F)
    (Z3 := zoomOut (e + 2) (LinearMap.ker (φ₁ + φ₂)) F)
    (Z12 := zoomOut (e + 2) (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F)
    (mu := grMu F)
    hA4 hY4 hgpos (gauss2_norm_two e d) (gauss2_norm_three e d) (gauss2_norm_four e d)
  rw [← hexp] at hpt
  rw [hcardV] at heq30 hdiag
  -- `c₁` in closed form, substituted into the two Lemma 4.2 identities.
  have hc1 := c1Coeff_closed_form (X := (2 : ℝ) ^ (e + 2)) (Y := (2 : ℝ) ^ (d + 2))
    (G3 := (gauss2 (e + d + 3) (e + 2) : ℝ)) (G4 := (gauss2 (e + d + 4) (e + 2) : ℝ))
    (g := (gauss2 (e + d + 2) e : ℝ)) hA4 hY4 hgpos
    (gauss2_norm_three e d) (gauss2_norm_four e d)
  rw [hc1] at hl1 hl2
  rw [hl1, hl2] at heq30
  -- The three losses, assembled into the single `40M/B` budget of `lemma74_numeric`.
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by positivity
  have hdiag' := abs_normalized_diff_le (mu := grMu F) hBpos hdiag
  have hmuM : |grMu F| ≤ M := abs_avg_le hM0 hM
  have hf := lemma74_combine hBpos hM0 heq30 hdiag' hpt hmuM
  -- The four zoom-out defects are bounded by `2M`.
  have hZ : ∀ W : Submodule F2 V, |zoomOut (e + 2) W F - grMu F| ≤ 2 * M := by
    intro W
    have h1 : |zoomOut (e + 2) W F| ≤ M := abs_zoomAvg_le hM0 hM
    calc |zoomOut (e + 2) W F - grMu F| ≤ |zoomOut (e + 2) W F| + |grMu F| := abs_sub _ _
      _ ≤ M + M := by linarith
      _ = 2 * M := by ring
  have hAB : 2 * ((2 : ℝ) ^ (e + 2)) ^ 4 ≤ (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by
    rw [← pow_mul, ← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  -- Match the goal's shape.
  have hXY : (2 : ℝ) ^ (e + d + 4) = (2 : ℝ) ^ (e + 2) * (2 : ℝ) ^ (d + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [l74alpha, l74beta, l74gamma, hd, hXY]
  convert hf using 2
  ring

/-- `β` in the same shape as `α` and `γ`: `(B-A)(B-2A+2)/(B²(A-1)(A-2))`. -/
theorem l74beta_eq {A B : ℝ} (hA : 8 ≤ A) (hB : 2 * A ≤ B) :
    l74beta A B = (B - A) * (B - 2 * A + 2) / (B ^ 2 * (A - 1) * (A - 2)) := by
  have hA1 : (0 : ℝ) < A - 1 := by linarith
  have hA2 : (0 : ℝ) < A - 2 := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  rw [l74beta]
  field_simp
  ring

/-- All three exact coefficients lie in `[0, 4/A²]`. -/
theorem l74_coeff_bounds {A B : ℝ} (hA : 8 ≤ A) (hB : 2 * A ≤ B) :
    (0 ≤ l74alpha A B ∧ l74alpha A B ≤ 4 / A ^ 2)
    ∧ (0 ≤ l74beta A B ∧ l74beta A B ≤ 4 / A ^ 2)
    ∧ (0 ≤ l74gamma A B ∧ l74gamma A B ≤ 4 / A ^ 2) := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hA1 : (0 : ℝ) < A - 1 := by linarith
  have hA2 : (0 : ℝ) < A - 2 := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hBA : (0 : ℝ) ≤ B - A := by linarith
  have hB2A : (0 : ℝ) ≤ B - 2 * A := by linarith
  have hB2 : (0 : ℝ) ≤ B - 2 := by linarith
  have hden : (0 : ℝ) < B ^ 2 * (A - 1) * (A - 2) := by positivity
  have hquarter : A ^ 2 / 4 ≤ (A - 1) * (A - 2) := by nlinarith
  have hkey : ∀ x : ℝ, 0 ≤ x → x ≤ B →
      (B - A) * x / (B ^ 2 * (A - 1) * (A - 2)) ≤ 4 / A ^ 2 := by
    intro x hx0 hxB
    rw [div_le_div_iff₀ hden (by positivity)]
    have h1 : (B - A) * x ≤ B * B := by nlinarith
    nlinarith [hquarter, hden, sq_nonneg A, mul_nonneg hBA hx0]
  refine ⟨⟨by rw [l74alpha]; positivity, ?_⟩, ⟨?_, ?_⟩, ⟨by rw [l74gamma]; positivity, ?_⟩⟩
  · rw [l74alpha]
    exact hkey _ hB2A (by linarith)
  · rw [l74beta_eq hA hB]
    positivity
  · rw [l74beta_eq hA hB]
    exact hkey _ (by linarith) (by linarith)
  · rw [l74gamma]
    exact hkey _ hB2 (by linarith)

/-- `α` and `β` differ by `O(1/(B A²))`. -/
theorem l74_alpha_sub_beta {A B : ℝ} (hA : 8 ≤ A) (hB : 2 * A ≤ B) :
    |l74alpha A B - l74beta A B| ≤ 8 / (B * A ^ 2) := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hA1 : (0 : ℝ) < A - 1 := by linarith
  have hA2 : (0 : ℝ) < A - 2 := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hden : (0 : ℝ) < B ^ 2 * (A - 1) * (A - 2) := by positivity
  have hquarter : A ^ 2 / 4 ≤ (A - 1) * (A - 2) := by nlinarith
  rw [l74alpha, l74beta_eq hA hB]
  have heq : (B - A) * (B - 2 * A) / (B ^ 2 * (A - 1) * (A - 2))
      - (B - A) * (B - 2 * A + 2) / (B ^ 2 * (A - 1) * (A - 2))
      = -(2 * (B - A)) / (B ^ 2 * (A - 1) * (A - 2)) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hden, abs_neg]
  have hnum : |2 * (B - A)| ≤ 2 * B := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [div_le_div_iff₀ hden (by positivity)]
  have h1 : |2 * (B - A)| * (B * A ^ 2) ≤ 2 * B * (B * A ^ 2) :=
    mul_le_mul_of_nonneg_right hnum (by positivity)
  have h2 : 8 * (B ^ 2 * (A ^ 2 / 4)) ≤ 8 * (B ^ 2 * ((A - 1) * (A - 2))) := by
    nlinarith [hquarter, sq_nonneg B, hB0]
  nlinarith [h1, h2]

/-- `(a₁+…+a₄)² ≤ 4(a₁²+…+a₄²)` in the shape Claim 7.9 item 4 needs it, with three
*separate* coefficients all bounded by `q`. -/
theorem sq_le_three_coeff {x al be ga A' C Bv e q : ℝ}
    (hal : |al| ≤ q) (hbe : |be| ≤ q) (hga : |ga| ≤ q)
    (h : |x - (al * A' - be * C - ga * Bv)| ≤ e) :
    x ^ 2 ≤ 6 * q ^ 2 * (A' ^ 2 + C ^ 2 + Bv ^ 2) + 2 * e ^ 2 := by
  have h1 := abs_le.mp h
  have hq0 : 0 ≤ q := le_trans (abs_nonneg _) hal
  have hsq : (al * A' - be * C - ga * Bv) ^ 2
      ≤ 3 * (q ^ 2 * A' ^ 2 + q ^ 2 * C ^ 2 + q ^ 2 * Bv ^ 2) := by
    have ha2 : al ^ 2 ≤ q ^ 2 := by nlinarith [abs_le.mp hal, sq_abs al, abs_nonneg al]
    have hb2 : be ^ 2 ≤ q ^ 2 := by nlinarith [abs_le.mp hbe, sq_abs be, abs_nonneg be]
    have hg2 : ga ^ 2 ≤ q ^ 2 := by nlinarith [abs_le.mp hga, sq_abs ga, abs_nonneg ga]
    nlinarith [sq_nonneg (al * A' + be * C), sq_nonneg (al * A' + ga * Bv),
      sq_nonneg (be * C - ga * Bv), sq_nonneg A', sq_nonneg C, sq_nonneg Bv,
      ha2, hb2, hg2]
  have hd : (x - (al * A' - be * C - ga * Bv)) ^ 2 ≤ e ^ 2 := by nlinarith [h1.1, h1.2]
  have hy : x ^ 2 ≤ 2 * (al * A' - be * C - ga * Bv) ^ 2
      + 2 * (x - (al * A' - be * C - ga * Bv)) ^ 2 := by
    nlinarith [sq_nonneg ((al * A' - be * C - ga * Bv) - (x - (al * A' - be * C - ga * Bv)))]
  nlinarith [hy, hd, hsq]

/-- The dual of a `k`-dimensional `F₂`-space has `2^k` elements, so a Fourier sum has `2^k`
terms. -/
theorem card_dual_two_pow (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V] :
    (Fintype.card (V →ₗ[F2] F2) : ℝ) = (2 : ℝ) ^ (Module.finrank F2 V) := by
  rw [card_dual_eq_card, ← Nat.card_eq_fintype_card, card_eq_two_pow_finrank]
  push_cast
  ring

open Boolean
open Classical in
/-- **TR17-094 Claim 7.9 item 4, sharp**.  Same as `claim79_row_le`, but built on
`lemma74_exact`, which supplies an `O(2^{-k})` upper bound on the squared row error
(notes E67 and E77). -/
theorem claim79_row_sharp (hell : 3 ≤ ell) (hk : 4 * ell + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {φ₁ : V →ₗ[F2] F2} (hφ₁ : φ₁ ≠ 0) {S1 S2 : ℝ}
    (hS1 : ∑ φ₂ : V →ₗ[F2] F2,
        (zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F
          - zoomOut ell (LinearMap.ker φ₁) F) ^ 2 ≤ S1)
    (hS2 : ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2 ≤ S2) :
    ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 2
      ≤ 96 / (2 : ℝ) ^ (4 * ell) * (S1 + 2 * S2)
        + 3362 / (2 : ℝ) ^ (Module.finrank F2 V) := by
  classical
  have hkl : ell < Module.finrank F2 V := by omega
  have hM : ∀ L, |F L| ≤ 1 := by
    intro L
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  set A : ℝ := (2 : ℝ) ^ ell with hAdef
  set B : ℝ := (2 : ℝ) ^ (Module.finrank F2 V) with hBdef
  have hA8 : (8 : ℝ) ≤ A := by
    rw [hAdef]
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ ell := pow_le_pow_right₀ (by norm_num) (by omega)
  have hAB : 2 * A ≤ B := by
    rw [hAdef, hBdef, show (2 : ℝ) * (2 : ℝ) ^ ell = (2 : ℝ) ^ (ell + 1) from by
      rw [pow_succ]; ring]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hB0 : (0 : ℝ) < B := by linarith
  have hA0 : (0 : ℝ) < A := by linarith
  obtain ⟨⟨hal0, hal⟩, ⟨hbe0, hbe⟩, ⟨hga0, hga⟩⟩ := l74_coeff_bounds hA8 hAB
  have hdiff := l74_alpha_sub_beta hA8 hAB
  obtain ⟨h73a, h73b, -⟩ := claim73 (V := V) (ell := ell) (by omega) hkl F
  set al : ℝ := l74alpha A B with haldef
  set be : ℝ := l74beta A B with hbedef
  set ga : ℝ := l74gamma A B with hgadef
  set u : ℝ := zoomOut ell (LinearMap.ker φ₁) F - grMu F with hudef
  have hu2 : |u| ≤ 2 := by
    rw [hudef]
    have h1 : |zoomOut ell (LinearMap.ker φ₁) F| ≤ 1 := abs_zoomAvg_le (by norm_num) hM
    have h2 : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hM
    calc |zoomOut ell (LinearMap.ker φ₁) F - grMu F|
        ≤ |zoomOut ell (LinearMap.ker φ₁) F| + |grMu F| := abs_sub _ _
      _ ≤ 2 := by linarith
  set A' : (V →ₗ[F2] F2) → ℝ := fun φ₂ =>
    zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F
      - zoomOut ell (LinearMap.ker φ₁) F with hA'def
  set Cf : (V →ₗ[F2] F2) → ℝ := fun φ₂ =>
    zoomOut ell (LinearMap.ker φ₂) F - grMu F with hCdef
  set Bf : (V →ₗ[F2] F2) → ℝ := fun φ₂ =>
    zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F - grMu F with hBfdef
  have hq0 : (0 : ℝ) ≤ 4 / A ^ 2 := by positivity
  have herr0 : (0 : ℝ) ≤ 41 / B := by positivity
  have hpt : ∀ φ₂ : V →ₗ[F2] F2,
      fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 2
        ≤ 6 * (4 / A ^ 2) ^ 2 * (A' φ₂ ^ 2 + Cf φ₂ ^ 2 + Bf φ₂ ^ 2) + 2 * (41 / B) ^ 2 := by
    intro φ₂
    have hrhs : 0 ≤ 6 * (4 / A ^ 2) ^ 2 * (A' φ₂ ^ 2 + Cf φ₂ ^ 2 + Bf φ₂ ^ 2)
        + 2 * (41 / B) ^ 2 := by positivity
    by_cases h0 : φ₂ = 0
    · subst h0
      rw [h73a φ₁]
      simpa using hrhs
    by_cases heq : φ₁ = φ₂
    · have hzero : fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ = 0 := by
        rw [← heq, h73b φ₁ φ₁, show φ₁ + φ₁ = 0 from by
          rw [← two_smul F2 φ₁]
          simp [show (2 : F2) = 0 from rfl], h73a φ₁]
      rw [hzero]
      simpa using hrhs
    · have h74 := lemma74_exact (V := V) (ell := ell) (by omega) hk F 1 hM hφ₁ h0 heq
      rw [← hAdef, ← hBdef, ← haldef, ← hbedef, ← hgadef] at h74
      have hshift : |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
          - (al * A' φ₂ - be * Cf φ₂ - ga * Bf φ₂)| ≤ 41 / B := by
        have hsplit : fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
            - (al * A' φ₂ - be * Cf φ₂ - ga * Bf φ₂)
            = (fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
                - (al * (zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F - grMu F)
                  - be * ((zoomOut ell (LinearMap.ker φ₁) F - grMu F)
                    + (zoomOut ell (LinearMap.ker φ₂) F - grMu F))
                  - ga * (zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F - grMu F)))
              + (al - be) * u := by
          rw [hA'def, hCdef, hBfdef, hudef]
          ring
        rw [hsplit]
        have hprod : |(al - be) * u| ≤ 8 / (B * A ^ 2) * 2 := by
          rw [abs_mul]
          exact mul_le_mul hdiff hu2 (abs_nonneg _) (by positivity)
        have hsmall : 8 / (B * A ^ 2) * 2 ≤ 1 / B := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hB0]
          have hA64 : (64 : ℝ) ≤ A ^ 2 := by nlinarith [hA8]
          nlinarith [hA64, hB0]
        calc |(fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ - _) + (al - be) * u|
            ≤ |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
                - (al * (zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂) F - grMu F)
                  - be * ((zoomOut ell (LinearMap.ker φ₁) F - grMu F)
                    + (zoomOut ell (LinearMap.ker φ₂) F - grMu F))
                  - ga * (zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F - grMu F))|
              + |(al - be) * u| := abs_add_le _ _
          _ ≤ 40 * 1 / B + 1 / B := by
              refine add_le_add h74 (le_trans hprod hsmall)
          _ = 41 / B := by ring
      exact sq_le_three_coeff (by rw [abs_of_nonneg hal0]; exact hal)
        (by rw [abs_of_nonneg hbe0]; exact hbe) (by rw [abs_of_nonneg hga0]; exact hga) hshift
  refine le_trans (Finset.sum_le_sum (fun φ₂ _ => hpt φ₂)) ?_
  have hsplit : ∑ φ₂ : V →ₗ[F2] F2,
      (6 * (4 / A ^ 2) ^ 2 * (A' φ₂ ^ 2 + Cf φ₂ ^ 2 + Bf φ₂ ^ 2) + 2 * (41 / B) ^ 2)
      = 6 * (4 / A ^ 2) ^ 2 * ((∑ φ₂ : V →ₗ[F2] F2, A' φ₂ ^ 2)
          + (∑ φ₂ : V →ₗ[F2] F2, Cf φ₂ ^ 2) + ∑ φ₂ : V →ₗ[F2] F2, Bf φ₂ ^ 2)
        + (Fintype.card (V →ₗ[F2] F2) : ℝ) * (2 * (41 / B) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplit, card_dual_two_pow V, ← hBdef]
  have hBsum : (∑ φ₂ : V →ₗ[F2] F2, Bf φ₂ ^ 2)
      = ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2 := by
    rw [hBfdef]
    exact sum_shift_dual φ₁ (fun φ => (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2)
  have hCsum : (∑ φ₂ : V →ₗ[F2] F2, Cf φ₂ ^ 2)
      = ∑ φ : V →ₗ[F2] F2, (zoomOut ell (assocHyperplane φ) F - grMu F) ^ 2 := rfl
  rw [hBsum, hCsum]
  have hcoef : 6 * (4 / A ^ 2) ^ 2 = 96 / (2 : ℝ) ^ (4 * ell) := by
    have h4 : (A ^ 2) ^ 2 = (2 : ℝ) ^ (4 * ell) := by
      rw [hAdef, ← pow_mul, ← pow_mul, show ell * (2 * 2) = 4 * ell from by ring]
    rw [div_pow, h4]
    ring
  have hlast : B * (2 * (41 / B) ^ 2) = 3362 / B := by
    field_simp
    ring
  rw [hcoef, hlast]
  have hc0 : (0 : ℝ) ≤ 96 / (2 : ℝ) ^ (4 * ell) := by positivity
  nlinarith [hS1, hS2, hc0]

open Boolean
open Classical in
/-- **TR17-094 Claim 7.9 item 4, sharp and with the constants**.  The row
`∑_{S₂} f̂_{≈2}²(S₁,S₂)` is `O(2^{-3ℓ}ε^{4/3})` up to an `O(2^{-k})` error — a factor `2^{-ℓ}`
better than anything `‖f̂_{≈2}‖_∞` and Parseval can give.  This is what §7.3.6 needs. -/
theorem claim79_row_numeric_sharp {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 10 < ell) (hk : 27 * ell ^ 4 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ))
    {φ₁ : V →ₗ[F2] F2} (hφ₁ : φ₁ ≠ 0) :
    ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 2
      ≤ 1536 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
          * (400 * eps ^ ((4 : ℝ) / 3)
             + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
             + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
        + 3362 / (2 : ℝ) ^ (Module.finrank F2 V) := by
  classical
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hkl : ell < Module.finrank F2 V := by
    have : ell ^ 4 ≤ 27 * ell ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hk4 : 4 * ell + 1 ≤ Module.finrank F2 V := by
    have h1 : 4 * ell ≤ 4 * ell ^ 4 := Nat.mul_le_mul_left 4 hlt4.le
    have h2 : 4 * ell ^ 4 ≤ 27 * ell ^ 4 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
    exact_mod_cast gauss2_pos (show 1 ≤ ell by omega)
  set W : Submodule F2 V := assocHyperplane φ₁ with hWdef
  have hWcod : submoduleCodim W = 1 := submoduleCodim_assocHyperplane hφ₁
  have hWr : Module.finrank F2 W + 1 = Module.finrank F2 V :=
    finrank_assocHyperplane_add_one hφ₁
  have hamb : Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) W)
      = Module.finrank F2 V - 1 := by
    rw [finrank_intervalAmbient_bot]
    omega
  obtain ⟨Gc, hGc1, hGc2⟩ :=
    exists_levelDecomposition (V := intervalAmbient (⊥ : Submodule F2 V) W) (ell := ell)
      (restrictW ell F W)
  have hGc : IsLevelFamily ell (restrictW ell F W) Gc := ⟨hGc1, hGc2⟩
  have hcast : ((Module.finrank F2 V - 1 : ℕ) : ℝ) = (Module.finrank F2 V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank F2 V)]
    norm_num
  have hdimW : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0
      ≤ (Module.finrank F2 (intervalAmbient (⊥ : Submodule F2 V) W) : ℝ) := by
    rw [hamb, hcast]
    linarith
  have hetaG : levelWeight Gc 1 ≤ 300 * eps ^ ((4 : ℝ) / 3) :=
    levelWeight_one_restrictW_le h34 hell hbool hmu heps0 heps1 hde hpr hWcod
      (by omega) hdimW hGc
  have hS1 := sum_sq_zoomOut_hyperplane_le (V := V) (ell := ell) (by omega) hφ₁
    (by rw [hamb]; omega) hbool hGc
  rw [hamb] at hS1
  have hpr1 : PseudorandomFun ell 1 eps F := claim78 (by omega) F hpr
  have hetaF : levelWeight Fc 1 ≤ 100 * eps ^ ((4 : ℝ) / 3) :=
    levelWeight_one_le_of_pseudorandom h34 (m := ell) (by omega) F hbool Fc hFc hmu heps0
      (by linarith) hpr1 (by linarith) hdimA
  have hS2 := sum_sq_zoomOut_dev_le (V := V) (ell := ell) (by omega) (by omega) hbool hFc
  set eG : ℝ := 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
    with heGdef
  set eF : ℝ := 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
    with heFdef
  have heG0 : 0 ≤ eG := by rw [heGdef]; positivity
  have heF0 : 0 ≤ eF := by rw [heFdef]; positivity
  have hmain := claim79_row_sharp (V := V) (ell := ell) (by omega) hk4 hbool hφ₁
    (S1 := 16 * (gauss2 ell 1 : ℝ) * (300 * eps ^ ((4 : ℝ) / 3) + eG))
    (S2 := 8 * (gauss2 ell 1 : ℝ) * (100 * eps ^ ((4 : ℝ) / 3) + eF))
    (by
      refine le_trans hS1 ?_
      have : levelWeight Gc 1 + eG ≤ 300 * eps ^ ((4 : ℝ) / 3) + eG := by linarith
      nlinarith [hge, this])
    (by
      refine le_trans hS2 ?_
      have : levelWeight Fc 1 + eF ≤ 100 * eps ^ ((4 : ℝ) / 3) + eF := by linarith
      nlinarith [hge, this])
  refine le_trans hmain ?_
  have hfin : 96 / (2 : ℝ) ^ (4 * ell)
        * (16 * (gauss2 ell 1 : ℝ) * (300 * eps ^ ((4 : ℝ) / 3) + eG)
          + 2 * (8 * (gauss2 ell 1 : ℝ) * (100 * eps ^ ((4 : ℝ) / 3) + eF)))
      = 1536 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
        * (400 * eps ^ ((4 : ℝ) / 3) + eG + eF) := by
    field_simp
    ring
  linarith [hfin]

open Boolean
open Classical in
/-- **§7.3.6 with the paper's constant**.  The class
`∑_{S₁}(∑_{S₂} f̂_{≈2}²(S₁,S₂))²` is at most the sharp row bound of Claim 7.9 item 4 times
`‖f_{≈2}‖₂²`.  This is a factor `2^{-ℓ}` better than `section736_bound`, and it is what the
`d = 5` class of equation (21) needs. -/
theorem section736_sharp {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 10 < ell) (hk : 27 * ell ^ 4 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ)) :
    ∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
        fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2
      ≤ (1536 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
            * (400 * eps ^ ((4 : ℝ) / 3)
               + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
               + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
          + 3362 / (2 : ℝ) ^ (Module.finrank F2 V))
        * Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) := by
  classical
  have hlt4 : ell < ell ^ 4 := by
    have h := Nat.pow_lt_pow_right (show 1 < ell by omega) (show 1 < 4 by omega)
    simpa using h
  have hkl : ell < Module.finrank F2 V := by
    have : ell ^ 4 ≤ 27 * ell ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  set Row : ℝ := 1536 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
      * (400 * eps ^ ((4 : ℝ) / 3)
         + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
         + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
    + 3362 / (2 : ℝ) ^ (Module.finrank F2 V) with hRowdef
  have hRow0 : (0 : ℝ) ≤ Row := by
    rw [hRowdef]
    have h1 : (0 : ℝ) ≤ (gauss2 ell 1 : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ eps ^ ((4 : ℝ) / 3) := (Real.rpow_pos_of_pos heps0 _).le
    positivity
  obtain ⟨h73a, -, h73c⟩ := claim73 (V := V) (ell := ell) (by omega) hkl F
  have hrow : ∀ φ₁ : V →ₗ[F2] F2,
      ∑ φ₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ ^ 2 ≤ Row := by
    intro φ₁
    by_cases h0 : φ₁ = 0
    · subst h0
      have hz : ∀ φ₂ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) 0 φ₂ ^ 2 = 0 := by
        intro φ₂
        rw [h73c 0 φ₂, h73a φ₂]
        ring
      rw [Finset.sum_congr rfl (fun φ₂ _ => hz φ₂), Finset.sum_const, smul_zero]
      exact hRow0
    · exact claim79_row_numeric_sharp h34 hell hk hbool hFc hmu heps0 heps1 hde hpr
        hdimA hdimB h0
  exact sum_sq_fourier2_row_le (fApprox2 ell F) hrow

open Boolean
open Classical in
/-- **§7.4.3's class, normalized, with §7.3.6's sharp row bound.** -/
theorem classBound_five_le_sharp {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 10 < ell) (hk : 27 * ell ^ 4 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ))
    (B M : ℝ) :
    (2 : ℝ) ^ (5 * ell) * classBound ell F B M 5
      ≤ (2 : ℝ) ^ (5 * ell)
        * ((1536 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
              * (400 * eps ^ ((4 : ℝ) / 3)
                 + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
                 + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
            + 3362 / (2 : ℝ) ^ (Module.finrank F2 V)) + M * B)
        * classNormSq ell F := by
  have h736 := section736_sharp h34 hell hk hbool hFc hmu heps0 heps1 hde hpr hdimA hdimB
  have hcn : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) = classNormSq ell F := rfl
  rw [hcn] at h736
  set Row : ℝ := 1536 * (gauss2 ell 1 : ℝ) / (2 : ℝ) ^ (4 * ell)
      * (400 * eps ^ ((4 : ℝ) / 3)
         + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
         + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
    + 3362 / (2 : ℝ) ^ (Module.finrank F2 V) with hRowdef
  have h : classBound ell F B M 5
      = (∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
          fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2) + M * B * classNormSq ell F := rfl
  rw [h]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (5 * ell) := by positivity
  have hstep : (∑ S₁ : V →ₗ[F2] F2, (∑ S₂ : V →ₗ[F2] F2,
        fourierCoeff2 (fApprox2 ell F) S₁ S₂ ^ 2) ^ 2) + M * B * classNormSq ell F
      ≤ (Row + M * B) * classNormSq ell F := by
    have hexp : (Row + M * B) * classNormSq ell F
        = Row * classNormSq ell F + M * B * classNormSq ell F := by ring
    rw [hexp]
    linarith
  nlinarith [hstep, hpow]

open Boolean
open Classical in
/-- **Claim 7.9 item 2, sharp**.  `|f̂_{≈2}(φ₁,φ₂)| ≤ 16ε·2^{-2ℓ} + 40·2^{-k}`.

`abs_fourierCoeff2_le` carries the extra `2^{11}/2^{4ℓ}` of errata E67, which does not shrink
with `k`; built on `lemma74_exact` instead, the error is `O(2^{-k})`.  That matters wherever
the coefficient bound is used at a power (§7.4.4's `B²` class). -/
theorem abs_fourierCoeff2_le_sharp (hell : 3 ≤ ell)
    (hk : 4 * ell + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {eps : ℝ} (heps0 : 0 ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (φ₁ φ₂ : V →ₗ[F2] F2) :
    |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂|
      ≤ 16 * eps / (2 : ℝ) ^ (2 * ell)
        + 40 / (2 : ℝ) ^ (Module.finrank F2 V) := by
  classical
  have hell2 : 2 ≤ ell := by omega
  have hkl : ell < Module.finrank F2 V := by omega
  have hM : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hrhs0 : (0 : ℝ) ≤ 16 * eps / (2 : ℝ) ^ (2 * ell)
      + 40 / (2 : ℝ) ^ (Module.finrank F2 V) := by positivity
  obtain ⟨hz, hadd, hcomm⟩ := claim73 (V := V) (ell := ell) hell2 hkl F
  by_cases h2 : φ₂ = 0
  · rw [h2, hz φ₁, abs_zero]
    exact hrhs0
  by_cases h1 : φ₁ = 0
  · rw [hcomm, h1, hz φ₂, abs_zero]
    exact hrhs0
  by_cases hne : φ₁ = φ₂
  · have hzero : fourierCoeff2 (fApprox2 ell F) φ₁ φ₂ = 0 := by
      have hself : ∀ a : F2, a + a = 0 := by decide
      have hsum0 : φ₁ + φ₂ = 0 := by
        refine LinearMap.ext fun x => ?_
        rw [LinearMap.add_apply, hne]
        exact hself _
      rw [hadd φ₁ φ₂, hsum0, hz φ₁]
    rw [hzero, abs_zero]
    exact hrhs0
  · set A : ℝ := (2 : ℝ) ^ ell with hAdef
    set B : ℝ := (2 : ℝ) ^ (Module.finrank F2 V) with hBdef
    have hA8 : (8 : ℝ) ≤ A := by
      rw [hAdef]
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ ell := pow_le_pow_right₀ (by norm_num) (by omega)
    have hAB : 2 * A ≤ B := by
      rw [hAdef, hBdef, show (2 : ℝ) * (2 : ℝ) ^ ell = (2 : ℝ) ^ (ell + 1) from by
        rw [pow_succ]; ring]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hA0 : (0 : ℝ) < A := by linarith
    have hB0 : (0 : ℝ) < B := by linarith
    obtain ⟨⟨hal0, hal⟩, ⟨hbe0, hbe⟩, ⟨hga0, hga⟩⟩ := l74_coeff_bounds hA8 hAB
    have h74 := lemma74_exact (V := V) (ell := ell) (by omega) hk F 1 hM h1 h2 hne
    rw [← hAdef, ← hBdef, mul_one] at h74
    have hd1 := abs_zoomOut_inf_ker_sub_le (by omega) hpr h1 h2 hne
    have hd2 := abs_zoomOut_ker_sub_le hell2 hkl hpr (add_ne_zero_of_ne hne)
    have hd3 := abs_zoomOut_ker_sub_le hell2 hkl hpr h1
    have hd4 := abs_zoomOut_ker_sub_le hell2 hkl hpr h2
    set W12 : ℝ := zoomOut ell (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule F2 V) F
      - grMu F with hW12def
    set W3 : ℝ := zoomOut ell (LinearMap.ker (φ₁ + φ₂)) F - grMu F with hW3def
    set W1 : ℝ := zoomOut ell (LinearMap.ker φ₁) F - grMu F with hW1def
    set W2 : ℝ := zoomOut ell (LinearMap.ker φ₂) F - grMu F with hW2def
    have hmain : |l74alpha A B * W12 - l74beta A B * (W1 + W2) - l74gamma A B * W3|
        ≤ 16 * eps / A ^ 2 := by
      have hq : (0 : ℝ) ≤ 4 / A ^ 2 := by positivity
      have hb1 : |l74alpha A B * W12| ≤ 4 / A ^ 2 * eps := by
        rw [abs_mul, abs_of_nonneg hal0]
        exact mul_le_mul hal hd1 (abs_nonneg _) hq
      have hb2 : |l74beta A B * (W1 + W2)| ≤ 4 / A ^ 2 * (2 * eps) := by
        rw [abs_mul, abs_of_nonneg hbe0]
        refine mul_le_mul hbe ?_ (abs_nonneg _) hq
        calc |W1 + W2| ≤ |W1| + |W2| := abs_add_le _ _
          _ ≤ 2 * eps := by linarith [hd3, hd4]
      have hb3 : |l74gamma A B * W3| ≤ 4 / A ^ 2 * eps := by
        rw [abs_mul, abs_of_nonneg hga0]
        exact mul_le_mul hga hd2 (abs_nonneg _) hq
      have htri : |l74alpha A B * W12 - l74beta A B * (W1 + W2) - l74gamma A B * W3|
          ≤ |l74alpha A B * W12| + |l74beta A B * (W1 + W2)| + |l74gamma A B * W3| := by
        calc |l74alpha A B * W12 - l74beta A B * (W1 + W2) - l74gamma A B * W3|
            ≤ |l74alpha A B * W12 - l74beta A B * (W1 + W2)| + |l74gamma A B * W3| :=
              abs_sub _ _
          _ ≤ (|l74alpha A B * W12| + |l74beta A B * (W1 + W2)|)
              + |l74gamma A B * W3| := by
              have := abs_sub (l74alpha A B * W12) (l74beta A B * (W1 + W2))
              linarith
      have hcalc : 4 / A ^ 2 * eps + 4 / A ^ 2 * (2 * eps) + 4 / A ^ 2 * eps
          = 16 * eps / A ^ 2 := by
        field_simp
        ring
      linarith [htri, hb1, hb2, hb3, hcalc]
    have hAsq : A ^ 2 = (2 : ℝ) ^ (2 * ell) := by
      rw [hAdef, ← pow_mul, show ell * 2 = 2 * ell from by ring]
    calc |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂|
        ≤ |fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
            - (l74alpha A B * W12 - l74beta A B * (W1 + W2) - l74gamma A B * W3)|
          + |l74alpha A B * W12 - l74beta A B * (W1 + W2) - l74gamma A B * W3| := by
          have h := abs_add_le (fourierCoeff2 (fApprox2 ell F) φ₁ φ₂
            - (l74alpha A B * W12 - l74beta A B * (W1 + W2) - l74gamma A B * W3))
            (l74alpha A B * W12 - l74beta A B * (W1 + W2) - l74gamma A B * W3)
          simpa using h
      _ ≤ 40 / B + 16 * eps / A ^ 2 := add_le_add h74 hmain
      _ = 16 * eps / (2 : ℝ) ^ (2 * ell) + 40 / (2 : ℝ) ^ (Module.finrank F2 V) := by
          rw [hAsq, hBdef]
          ring

/-! ## §7.5: equation (21) and Theorem 7.17

The assembly.  `eq21_arith_*` are the pure-`ℝ` inequalities each class collapses to,
`eq21_class_two` … `eq21_class_six` put the six classes into the common shape
`a·η² + b·ε^{4/3}η + c·2^{6ℓ}·2^{16ℓ⁴-⌊k/2⌋}`, `equation21` sums them through the normalization, and
`theorem717` combines that with Lemma 6.4's lower bound — absorbing equation (21)'s additive
error along the way (`eq21_err_absorb`), which is only possible *after* its own conclusion is
negated. -/

/-! ### The error atom, and the bounds that rewrite the others in it

Every additive error in §7.3–§7.4 is a multiple of `eq21Err = 2^{16ℓ⁴-⌊k/2⌋}` — Claim 7.10's
atom, inherited from Claim 6.1 and Theorem 2.25.  These lemmas put each of them in that form,
so that the six class bounds can be added. -/

/-- The single error atom of equation (21): `2^{16ℓ⁴}/2^{⌊k/2⌋}`. -/
noncomputable def eq21Err (V : Type u) [AddCommGroup V] [Module F2 V] (ell : ℕ) : ℝ :=
  (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)

omit [Fintype V] [DecidableEq V] in
/-- Equation (21)'s error atom is strictly positive, so it may be divided by. -/
theorem eq21Err_pos : 0 < eq21Err V ell := by
  unfold eq21Err; positivity

omit [Fintype V] [DecidableEq V] in
/-- With `32ℓ⁴ ≤ k` the error atom is at most `1`. -/
theorem eq21Err_le_one (hk : 32 * ell ^ 4 ≤ Module.finrank F2 V) :
    eq21Err V ell ≤ 1 := by
  unfold eq21Err
  rw [div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

omit [Fintype V] [DecidableEq V] in
/-- `2^{-k} ≤ 2^{16ℓ⁴-⌊k/2⌋}`. -/
theorem inv_two_pow_le_eq21Err :
    (1 : ℝ) / (2 : ℝ) ^ (Module.finrank F2 V) ≤ eq21Err V ell := by
  unfold eq21Err
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

omit [Fintype V] [DecidableEq V] in
/-- `2^{13m⁴}/2^{⌊(k-1)/2⌋} ≤ 2·2^{16ℓ⁴-⌊k/2⌋}` for `m ≤ ell`. -/
theorem two_pow_div_pred_le_eq21Err {m : ℕ} (hm : m ≤ ell) :
    (2 : ℝ) ^ (13 * m ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
      ≤ 2 * eq21Err V ell := by
  unfold eq21Err
  have hexp : 13 * m ^ 4 + Module.finrank F2 V / 2
      ≤ 1 + 16 * ell ^ 4 + (Module.finrank F2 V - 1) / 2 := by
    have h1 : m ^ 4 ≤ ell ^ 4 := Nat.pow_le_pow_left hm 4
    have h2 : Module.finrank F2 V / 2 ≤ 1 + (Module.finrank F2 V - 1) / 2 := by omega
    omega
  have key : (2 : ℝ) ^ (13 * m ^ 4) * (2 : ℝ) ^ (Module.finrank F2 V / 2)
      ≤ 2 * (2 : ℝ) ^ (16 * ell ^ 4) * (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2) := by
    calc (2 : ℝ) ^ (13 * m ^ 4) * (2 : ℝ) ^ (Module.finrank F2 V / 2)
        = (2 : ℝ) ^ (13 * m ^ 4 + Module.finrank F2 V / 2) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (1 + 16 * ell ^ 4 + (Module.finrank F2 V - 1) / 2) :=
          pow_le_pow_right₀ (by norm_num) hexp
      _ = 2 * (2 : ℝ) ^ (16 * ell ^ 4) * (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2) := by
          rw [pow_add, pow_add]; ring
  rw [div_le_iff₀ (by positivity),
    show 2 * ((2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
        * (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
      = (2 * (2 : ℝ) ^ (16 * ell ^ 4) * (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2))
        / (2 : ℝ) ^ (Module.finrank F2 V / 2) from by ring,
    le_div_iff₀ (by positivity)]
  exact key

omit [Fintype V] [DecidableEq V] in
/-- `2^{13m⁴}/2^{⌊k/2⌋} ≤ 2^{16ℓ⁴-⌊k/2⌋}` for `m ≤ ell`. -/
theorem two_pow_div_le_eq21Err {m : ℕ} (hm : m ≤ ell) :
    (2 : ℝ) ^ (13 * m ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) ≤ eq21Err V ell := by
  unfold eq21Err
  have h1 : m ^ 4 ≤ ell ^ 4 := Nat.pow_le_pow_left hm 4
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (by positivity) |>.trans_eq rfl


omit [DecidableEq V] in
/-- `1/|V| ≤ 2^{16ℓ⁴-⌊k/2⌋}`. -/
theorem inv_card_le_eq21Err : (1 : ℝ) / (Fintype.card V : ℝ) ≤ eq21Err V ell := by
  have hcard : (Fintype.card V : ℝ) = (2 : ℝ) ^ (Module.finrank F2 V) := by
    have h : Nat.card V = 2 ^ Module.finrank F2 V := card_eq_two_pow_finrank
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) h
  rw [hcard]
  exact inv_two_pow_le_eq21Err

omit [DecidableEq V] in
/-- `W^{=2}[F] ≤ μ(F)` for Boolean `F`. -/
theorem levelWeight_two_le_grMu (hell : 2 ≤ ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc) :
    levelWeight Fc 2 ≤ grMu F := by
  have h := levelWeight_zero_add_le (r := 2) (by omega) hell hFc
  rw [grNormSq_eq_grMu_of_bool hbool] at h
  have h0 := levelWeight_nonneg Fc 0
  linarith

/-- For `0 < x ≤ 1`, `x² ≤ x^{4/3}`. -/
theorem sq_le_rpow_four_thirds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ 2 ≤ x ^ ((4 : ℝ) / 3) := by
  have h : x ^ (2 : ℝ) ≤ x ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
  rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast] at h

/-- For `0 < x ≤ 1`, `x^{4/3} ≤ x`. -/
theorem rpow_four_thirds_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ ((4 : ℝ) / 3) ≤ x := by
  have h : x ^ ((4 : ℝ) / 3) ≤ x ^ ((1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num)
  rwa [Real.rpow_one] at h

/-- For `0 < eta ≤ eps ≤ 1`, `eps · eta^{3/2} ≤ eps^{4/3} · eta`. -/
theorem mul_sqrt_le_rpow {eps eta : ℝ} (hepos : 0 < eps) (heps1 : eps ≤ 1)
    (heta0 : 0 ≤ eta) (hle : eta ≤ eps) :
    eps * (eta * Real.sqrt eta) ≤ eps ^ ((4 : ℝ) / 3) * eta := by
  have hsq : Real.sqrt eta ≤ eps ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    calc eta ^ ((1 : ℝ) / 2) ≤ eps ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow heta0 hle (by norm_num)
      _ ≤ eps ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hepos heps1 (by norm_num)
  have hsplit : eps ^ ((4 : ℝ) / 3) = eps * eps ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 from by norm_num, Real.rpow_add hepos, Real.rpow_one]
  rw [hsplit]
  have h : eta * Real.sqrt eta ≤ eta * eps ^ ((1 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_left hsq heta0
  nlinarith [h, hepos.le]


/-! ### Pure arithmetic for the six classes

Stated over bare reals, with `a` standing for `2^ℓ` and `E` for the error atom
`2^{16ℓ⁴-⌊k/2⌋}`, so that the numeric work is separated from the Grassmann vocabulary and
each `nlinarith` sits in a lemma of its own. -/

/-- `√(x+y) ≤ √x + √y`. -/
theorem sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hxs := Real.sq_sqrt hx
  have hys := Real.sq_sqrt hy
  have h : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)

/-- `√(10η + a²E) ≤ 4√η + a√E`. -/
theorem eq21_sqrt_split {eta E a : ℝ} (heta0 : 0 ≤ eta) (hE0 : 0 ≤ E) (ha0 : 0 ≤ a) :
    Real.sqrt (10 * eta + a ^ 2 * E) ≤ 4 * Real.sqrt eta + a * Real.sqrt E := by
  refine le_trans (sqrt_add_le_add_sqrt (by positivity) (by positivity)) ?_
  have h10 : Real.sqrt (10 * eta) ≤ 4 * Real.sqrt eta := by
    have hsq : (10 : ℝ) * eta ≤ (4 * Real.sqrt eta) ^ 2 := by
      have h := Real.sq_sqrt heta0
      nlinarith [h]
    calc Real.sqrt (10 * eta) ≤ Real.sqrt ((4 * Real.sqrt eta) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 4 * Real.sqrt eta := Real.sqrt_sq (by positivity)
  have ha2 : Real.sqrt (a ^ 2 * E) = a * Real.sqrt E := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha0]
  linarith [h10, ha2.le, ha2.ge]

/-- The `d = 4` class's `P^{3/2}` estimate, with `P = 10η + a²E`. -/
theorem eq21_arith_sqrt {eta E a : ℝ} (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (ha : 2 ≤ a) :
    (10 * eta + a ^ 2 * E) * Real.sqrt (10 * eta + a ^ 2 * E)
      ≤ 40 * (eta * Real.sqrt eta) + 50 * eta ^ 2 + 6 * a ^ 3 * E := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hP0 : (0 : ℝ) ≤ 10 * eta + a ^ 2 * E := by positivity
  have h1 := eq21_sqrt_split (eta := eta) (E := E) (a := a) heta0 hE0 ha0.le
  have hmul : (10 * eta + a ^ 2 * E) * Real.sqrt (10 * eta + a ^ 2 * E)
      ≤ (10 * eta + a ^ 2 * E) * (4 * Real.sqrt eta + a * Real.sqrt E) :=
    mul_le_mul_of_nonneg_left h1 hP0
  have hsE : Real.sqrt E ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hE1
  have hsn : Real.sqrt eta ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt heta1
  have hsE0 : (0 : ℝ) ≤ Real.sqrt E := Real.sqrt_nonneg _
  have hsn0 : (0 : ℝ) ≤ Real.sqrt eta := Real.sqrt_nonneg _
  have hsEsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE0
  -- the cross term
  have hcross : 10 * eta * (a * Real.sqrt E) ≤ 50 * eta ^ 2 + a ^ 2 * E / 2 := by
    nlinarith [sq_nonneg (10 * eta - a * Real.sqrt E), hsEsq]
  have ha23 : a ^ 2 ≤ a ^ 3 / 2 := by nlinarith [ha, ha0]
  have hEa2 : (0 : ℝ) ≤ a ^ 2 * E := by positivity
  have hexp : (10 * eta + a ^ 2 * E) * (4 * Real.sqrt eta + a * Real.sqrt E)
      = 40 * (eta * Real.sqrt eta) + 10 * eta * (a * Real.sqrt E)
        + 4 * (a ^ 2 * E) * Real.sqrt eta + a ^ 2 * E * (a * Real.sqrt E) := by ring
  have hterm3 : 4 * (a ^ 2 * E) * Real.sqrt eta ≤ 4 * (a ^ 2 * E) := by nlinarith [hEa2, hsn]
  have hterm4 : a ^ 2 * E * (a * Real.sqrt E) ≤ a ^ 3 * E := by
    have hz : (0 : ℝ) ≤ a ^ 3 * E := by positivity
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hsE)]
  have hfinal : 4 * (a ^ 2 * E) + a ^ 2 * E / 2 + a ^ 3 * E ≤ 6 * a ^ 3 * E := by
    nlinarith [ha23, hE0, ha0]
  linarith [hmul, hexp.le, hexp.ge, hcross, hterm3, hterm4, hfinal]



/-- Every error monomial of equation (21) is at most `a⁶E`.

No lower bound on `u` is needed: a negative `u` makes the left side negative, and the two
`mul_le_mul` steps only ever need the *right* factors nonnegative. -/
theorem eq21_mono_le {u E a : ℝ} (hu1 : u ≤ 1) {j m : ℕ} (hj : j ≤ 6)
    (hm : 1 ≤ m) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (ha : 2 ≤ a) :
    u * a ^ j * E ^ m ≤ a ^ 6 * E := by
  have ha0 : (0 : ℝ) < a := by linarith
  have haj : a ^ j ≤ a ^ 6 := pow_le_pow_right₀ (by linarith) hj
  have hEm : E ^ m ≤ E := by
    have hpred : E ^ (m - 1) ≤ 1 := pow_le_one₀ hE0 hE1
    calc E ^ m = E * E ^ (m - 1) := by
          rw [← pow_succ']
          congr 1
          omega
      _ ≤ E * 1 := by nlinarith [hE0, hpred]
      _ = E := mul_one E
  have h1 : u * a ^ j ≤ 1 * a ^ 6 :=
    mul_le_mul hu1 haj (by positivity) (by norm_num)
  have h2 : u * a ^ j * E ^ m ≤ 1 * a ^ 6 * E :=
    mul_le_mul h1 hEm (by positivity) (by positivity)
  linarith [h2]

/-- The `d = 3` class's arithmetic. -/
theorem eq21_arith_three {e E eta a : ℝ} (he1 : e ≤ 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (heta1 : eta ≤ 1) (ha : 2 ≤ a) :
    24 * (400 * e + 9 * E) * (10 * eta + a ^ 2 * E)
      ≤ 96000 * e * eta + 11976 * a ^ 6 * E := by
  have hexp : 24 * (400 * e + 9 * E) * (10 * eta + a ^ 2 * E)
      = 96000 * e * eta + 9600 * (e * a ^ 2 * E ^ 1) + 2160 * (eta * a ^ 0 * E ^ 1)
        + 216 * ((1 : ℝ) * a ^ 2 * E ^ 2) := by ring
  have h1 := eq21_mono_le he1 (j := 2) (m := 1) (by omega) (by omega) hE0 hE1 ha
  have h2 := eq21_mono_le heta1 (j := 0) (m := 1) (by omega) (by omega) hE0 hE1 ha
  have h3 := eq21_mono_le (u := (1 : ℝ)) (by norm_num) (j := 2) (m := 2)
    (by omega) (by omega) hE0 hE1 ha
  rw [hexp]
  linarith

/-- The `d = 4` class's arithmetic. -/
theorem eq21_arith_four {e eps eta E a : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (hes : eps ^ 2 ≤ e)
    (hsqrt : eps * (eta * Real.sqrt eta) ≤ e * eta)
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (ha : 2 ≤ a) :
    (10 * eta + a ^ 2 * E) ^ 2 + 144 * eps ^ 2 * (10 * eta + a ^ 2 * E)
        + 36 * eps * ((10 * eta + a ^ 2 * E) * Real.sqrt (10 * eta + a ^ 2 * E))
      ≤ 1900 * eta ^ 2 + 2880 * e * eta + 381 * a ^ 6 * E := by
  have heps21 : eps ^ 2 ≤ 1 := by nlinarith [heps0, heps1]
  -- (1) the square
  have hsq : (10 * eta + a ^ 2 * E) ^ 2 ≤ 100 * eta ^ 2 + 21 * a ^ 6 * E := by
    have hexp : (10 * eta + a ^ 2 * E) ^ 2
        = 100 * eta ^ 2 + 20 * (eta * a ^ 2 * E ^ 1) + 1 * ((1 : ℝ) * a ^ 4 * E ^ 2) := by
      ring
    have h1 := eq21_mono_le heta1 (j := 2) (m := 1) (by omega) (by omega) hE0 hE1 ha
    have h2 := eq21_mono_le (u := (1 : ℝ)) (by norm_num) (j := 4) (m := 2)
      (by omega) (by omega) hE0 hE1 ha
    rw [hexp]
    linarith
  -- (2) the `ε²` term
  have h144 : 144 * eps ^ 2 * (10 * eta + a ^ 2 * E)
      ≤ 1440 * e * eta + 144 * a ^ 6 * E := by
    have hexp : 144 * eps ^ 2 * (10 * eta + a ^ 2 * E)
        = 1440 * (eps ^ 2 * eta) + 144 * (eps ^ 2 * a ^ 2 * E ^ 1) := by ring
    have hA : eps ^ 2 * eta ≤ e * eta := by nlinarith [heta0, hes]
    have hB := eq21_mono_le (u := eps ^ 2) heps21 (j := 2) (m := 1)
      (by omega) (by omega) hE0 hE1 ha
    rw [hexp]
    linarith
  -- (3) the `3/2` power
  have hP := eq21_arith_sqrt heta0 heta1 hE0 hE1 ha
  have hP0 : (0 : ℝ) ≤ 10 * eta + a ^ 2 * E := by positivity
  have h36 : 36 * eps * ((10 * eta + a ^ 2 * E) * Real.sqrt (10 * eta + a ^ 2 * E))
      ≤ 36 * eps * (40 * (eta * Real.sqrt eta) + 50 * eta ^ 2 + 6 * a ^ 3 * E) := by
    nlinarith [hP, heps0]
  have h36b : 36 * eps * (40 * (eta * Real.sqrt eta) + 50 * eta ^ 2 + 6 * a ^ 3 * E)
      ≤ 1440 * e * eta + 1800 * eta ^ 2 + 216 * a ^ 6 * E := by
    have hexp : 36 * eps * (40 * (eta * Real.sqrt eta) + 50 * eta ^ 2 + 6 * a ^ 3 * E)
        = 1440 * (eps * (eta * Real.sqrt eta)) + 1800 * (eps * eta ^ 2)
          + 216 * (eps * a ^ 3 * E ^ 1) := by ring
    have t2 : eps * eta ^ 2 ≤ eta ^ 2 := by nlinarith [heps1, sq_nonneg eta]
    have t3 := eq21_mono_le heps1 (j := 3) (m := 1) (by omega) (by omega) hE0 hE1 ha
    rw [hexp]
    linarith [hsqrt, t2, t3]
  linarith

/-- The `d = 5` class's arithmetic. -/
theorem eq21_arith_five {e es E eta a : ℝ} (he1 : e ≤ 1) (hese : es ≤ e) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) (ha : 2 ≤ a) :
    (614400 * e + 32 * es + 17266 * a ^ 3 * E) * (10 * eta + a ^ 2 * E)
      ≤ 6144320 * e * eta + 804358 * a ^ 6 * E := by
  have hes1 : es ≤ 1 := le_trans hese he1
  have hexp : (614400 * e + 32 * es + 17266 * a ^ 3 * E) * (10 * eta + a ^ 2 * E)
      = 6144000 * e * eta + 320 * (es * eta)
        + 614400 * (e * a ^ 2 * E ^ 1) + 32 * (es * a ^ 2 * E ^ 1)
        + 172660 * (eta * a ^ 3 * E ^ 1) + 17266 * ((1 : ℝ) * a ^ 5 * E ^ 2) := by ring
  have hA : es * eta ≤ e * eta := by nlinarith [heta0, hese]
  have h1 := eq21_mono_le he1 (j := 2) (m := 1) (by omega) (by omega) hE0 hE1 ha
  have h2 := eq21_mono_le hes1 (j := 2) (m := 1) (by omega) (by omega) hE0 hE1 ha
  have h3 := eq21_mono_le heta1 (j := 3) (m := 1) (by omega) (by omega) hE0 hE1 ha
  have h4 := eq21_mono_le (u := (1 : ℝ)) (by norm_num) (j := 5) (m := 2)
    (by omega) (by omega) hE0 hE1 ha
  rw [hexp]
  linarith

/-- The `d = 6` class's arithmetic. -/
theorem eq21_arith_six {e es E eta a : ℝ} (he1 : e ≤ 1) (hese : es ≤ e) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) (ha : 2 ≤ a) :
    (256 * es + 1280 * a ^ 2 * E + 1600 * a ^ 4 * E ^ 2) * (10 * eta + a ^ 2 * E)
      ≤ 2560 * e * eta + 31936 * a ^ 6 * E := by
  have hes1 : es ≤ 1 := le_trans hese he1
  have hexp : (256 * es + 1280 * a ^ 2 * E + 1600 * a ^ 4 * E ^ 2) * (10 * eta + a ^ 2 * E)
      = 2560 * (es * eta) + 256 * (es * a ^ 2 * E ^ 1)
        + 12800 * (eta * a ^ 2 * E ^ 1) + 1280 * ((1 : ℝ) * a ^ 4 * E ^ 2)
        + 16000 * (eta * a ^ 4 * E ^ 2) + 1600 * ((1 : ℝ) * a ^ 6 * E ^ 3) := by ring
  have hA : es * eta ≤ e * eta := by nlinarith [heta0, hese]
  have h1 := eq21_mono_le hes1 (j := 2) (m := 1) (by omega) (by omega) hE0 hE1 ha
  have h2 := eq21_mono_le heta1 (j := 2) (m := 1) (by omega) (by omega) hE0 hE1 ha
  have h3 := eq21_mono_le (u := (1 : ℝ)) (by norm_num) (j := 4) (m := 2)
    (by omega) (by omega) hE0 hE1 ha
  have h4 := eq21_mono_le heta1 (j := 4) (m := 2) (by omega) (by omega) hE0 hE1 ha
  have h5 := eq21_mono_le (u := (1 : ℝ)) (by norm_num) (j := 6) (m := 3)
    (by omega) (by omega) hE0 hE1 ha
  rw [hexp]
  linarith



/-! ### The six classes

Each takes one `classBound_*_le` and the normalized inputs, and produces
`a·η² + b·ε^{4/3}η + c·2^{6ℓ}E`.  A single
`K = 2000η² + 6250000ε^{4/3}η + 900000·2^{6ℓ}E` then dominates all six, with about `10⁴` of
slack in each channel. -/

/-- `2^{2ℓ}‖f_{≈2}‖₂² ≤ 10η + 2^{2ℓ}·2^{16ℓ⁴-⌊k/2⌋}` (Claim 7.10 normalized). -/
theorem eq21_normSq_le (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta : ℝ} (heta : levelWeight Fc 2 = eta) :
    ((2 : ℝ) ^ ell) ^ 2 * classNormSq ell F
      ≤ 10 * eta + ((2 : ℝ) ^ ell) ^ 2 * eq21Err V ell := by
  have h710 := claim710 hell hk hbool hFc heta
  have hcn : Probability.avg (fun p : V × V => fApprox2 ell F p.1 p.2 ^ 2) = classNormSq ell F := rfl
  rw [hcn] at h710
  have hN : classNormSq ell F ≤ eta / (gauss2 ell 2 : ℝ) + eq21Err V ell := by
    have h := (abs_le.mp h710).2
    unfold eq21Err
    linarith
  have heta0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc 2
  have hg2 : (0 : ℝ) < (gauss2 ell 2 : ℝ) := by
    exact_mod_cast gauss2_pos (show 2 ≤ ell by omega)
  have hten := two_pow_two_le_ten_gauss2_two (ell := ell) (by omega)
  have ha2 : ((2 : ℝ) ^ ell) ^ 2 = (2 : ℝ) ^ (2 * ell) := by
    rw [← pow_mul, Nat.mul_comm]
  have hkey : (2 : ℝ) ^ (2 * ell) * (eta / (gauss2 ell 2 : ℝ)) ≤ 10 * eta := by
    rw [mul_div_assoc', div_le_iff₀ hg2]
    nlinarith [hten, heta0, hg2]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * ell) := by positivity
  calc ((2 : ℝ) ^ ell) ^ 2 * classNormSq ell F
      = (2 : ℝ) ^ (2 * ell) * classNormSq ell F := by rw [ha2]
    _ ≤ (2 : ℝ) ^ (2 * ell) * (eta / (gauss2 ell 2 : ℝ) + eq21Err V ell) :=
        mul_le_mul_of_nonneg_left hN hpos.le
    _ = (2 : ℝ) ^ (2 * ell) * (eta / (gauss2 ell 2 : ℝ))
          + (2 : ℝ) ^ (2 * ell) * eq21Err V ell := by ring
    _ ≤ 10 * eta + ((2 : ℝ) ^ ell) ^ 2 * eq21Err V ell := by rw [ha2]; linarith

/-- **The `d = 2` class of equation (21).** -/
theorem eq21_class_two (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta eps : ℝ} (heta : levelWeight Fc 2 = eta) (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hpr : PseudorandomFun ell 2 eps F) (B M : ℝ) :
    (2 : ℝ) ^ (2 * ell) * classBound ell F B M 2
      ≤ 160 * eps ^ ((4 : ℝ) / 3) * eta
        + 49 * ((2 : ℝ) ^ ell) ^ 6 * eq21Err V ell := by
  have h2 := classBound_two_le hell hk hbool hFc heta heps0.le heps1 hpr B M
  have heta0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc 2
  have hsq := sq_le_rpow_four_thirds heps0 heps1
  have hE0 : (0 : ℝ) < eq21Err V ell := eq21Err_pos
  have hA : (2 : ℝ) ^ (2 * ell + 16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
      = (2 : ℝ) ^ (2 * ell) * eq21Err V ell := by
    unfold eq21Err
    rw [pow_add]
    ring
  have hinv : (48 : ℝ) / (Fintype.card V : ℝ) ≤ 48 * eq21Err V ell := by
    have h := inv_card_le_eq21Err (V := V) (ell := ell)
    have heq : (48 : ℝ) / (Fintype.card V : ℝ) = 48 * (1 / (Fintype.card V : ℝ)) := by ring
    rw [heq]
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * ell) := by positivity
  have hinv' : (2 : ℝ) ^ (2 * ell) * (48 / (Fintype.card V : ℝ))
      ≤ (2 : ℝ) ^ (2 * ell) * (48 * eq21Err V ell) :=
    mul_le_mul_of_nonneg_left hinv hpos.le
  have hpow : (2 : ℝ) ^ (2 * ell) ≤ ((2 : ℝ) ^ ell) ^ 6 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hfirst : 160 * eta * eps ^ 2 ≤ 160 * eps ^ ((4 : ℝ) / 3) * eta := by
    nlinarith [hsq, heta0]
  nlinarith [h2, hfirst, hA.le, hA.ge, hinv', hpow, hE0]



omit [Fintype V] [DecidableEq V] in
/-- `1/[t 1] ≤ 4/2^ℓ` when `ℓ = 1 + t`. -/
theorem inv_gauss2_one_le_of_succ {t : ℕ} (hellt : ell = 1 + t) (ht : 1 ≤ t) :
    (1 : ℝ) / (gauss2 t 1 : ℝ) ≤ 4 / (2 : ℝ) ^ ell := by
  have hgt : (0 : ℝ) < (gauss2 t 1 : ℝ) := by exact_mod_cast gauss2_pos ht
  have h := two_pow_le_two_mul_gauss2_one (ell := t) ht
  have ha : (2 : ℝ) ^ ell = 2 * (2 : ℝ) ^ t := by
    rw [hellt, pow_add, pow_one]
  rw [ha, div_le_div_iff₀ hgt (by positivity)]
  linarith

omit [Fintype V] [DecidableEq V] in
/-- `1/[ℓ 1] ≤ 2/2^ℓ`. -/
theorem inv_gauss2_one_le (hell : 1 ≤ ell) :
    (1 : ℝ) / (gauss2 ell 1 : ℝ) ≤ 2 / (2 : ℝ) ^ ell := by
  have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by exact_mod_cast gauss2_pos hell
  have h := two_pow_le_two_mul_gauss2_one (ell := ell) hell
  rw [div_le_div_iff₀ hge (by positivity)]
  linarith

/-- **§7.3.4's uniform bound, normalized**: `g(x) ≤ 24(400ε^{4/3} + 9·2^{16ℓ⁴-⌊k/2⌋})/2^ℓ`. -/
theorem eq21_Bq_le {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 11 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    {t : ℕ} (hellt : ell = 1 + t)
    (hkt : 27 * t ^ 4 + 1 ≤ Module.finrank F2 V)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * t : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ))
    (x : V) :
    Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)
      ≤ 24 * (400 * eps ^ ((4 : ℝ) / 3) + 9 * eq21Err V ell) / (2 : ℝ) ^ ell := by
  have ht : 1 ≤ t := by omega
  have hsup := section734_sup h34 hell hk hbool hFc hmu heps0 heps1 hde hpr hellt hkt
    hdimA hdimB x
  have he43 : (0 : ℝ) < eps ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos heps0 _
  have hE0 : (0 : ℝ) < eq21Err V ell := eq21Err_pos
  have hErrt : (3 : ℝ) * (2 : ℝ) ^ (13 * t ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
      ≤ 6 * eq21Err V ell := by
    have h := two_pow_div_pred_le_eq21Err (V := V) (ell := ell) (m := t) (by omega)
    have heq : (3 : ℝ) * (2 : ℝ) ^ (13 * t ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
        = 3 * ((2 : ℝ) ^ (13 * t ^ 4) / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) := by
      ring
    rw [heq]
    linarith
  have hErrl : (3 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
      ≤ 3 * eq21Err V ell := by
    have h := two_pow_div_le_eq21Err (V := V) (ell := ell) (m := ell) le_rfl
    have heq : (3 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
        = 3 * ((2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) := by ring
    rw [heq]
    linarith
  have hgt : (0 : ℝ) < (gauss2 t 1 : ℝ) := by exact_mod_cast gauss2_pos ht
  have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by exact_mod_cast gauss2_pos (by omega : 1 ≤ ell)
  have h1t := inv_gauss2_one_le_of_succ (ell := ell) hellt ht
  have h1l := inv_gauss2_one_le (ell := ell) (by omega)
  set e : ℝ := eps ^ ((4 : ℝ) / 3) with hedef
  set E : ℝ := eq21Err V ell with hEdef
  -- the two summands
  have hT : 6 * (300 * e + 3 * (2 : ℝ) ^ (13 * t ^ 4)
        / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) / (gauss2 t 1 : ℝ)
      ≤ (7200 * e + 144 * E) / (2 : ℝ) ^ ell := by
    have hnum : 6 * (300 * e + 3 * (2 : ℝ) ^ (13 * t ^ 4)
        / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) ≤ 1800 * e + 36 * E := by linarith
    have hnum0 : (0 : ℝ) ≤ 6 * (300 * e + 3 * (2 : ℝ) ^ (13 * t ^ 4)
        / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) := by positivity
    calc 6 * (300 * e + 3 * (2 : ℝ) ^ (13 * t ^ 4)
            / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) / (gauss2 t 1 : ℝ)
        = 6 * (300 * e + 3 * (2 : ℝ) ^ (13 * t ^ 4)
            / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) * (1 / (gauss2 t 1 : ℝ)) := by ring
      _ ≤ (1800 * e + 36 * E) * (4 / (2 : ℝ) ^ ell) := by
          have hstep := mul_le_mul hnum h1t (by positivity) (by positivity)
          exact hstep
      _ = (7200 * e + 144 * E) / (2 : ℝ) ^ ell := by ring
  have hL : 12 * (100 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
        / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ)
      ≤ (2400 * e + 72 * E) / (2 : ℝ) ^ ell := by
    have hnum : 12 * (100 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
        / (2 : ℝ) ^ (Module.finrank F2 V / 2)) ≤ 1200 * e + 36 * E := by linarith
    have hnum0 : (0 : ℝ) ≤ 12 * (100 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
        / (2 : ℝ) ^ (Module.finrank F2 V / 2)) := by positivity
    calc 12 * (100 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
            / (2 : ℝ) ^ (Module.finrank F2 V / 2)) / (gauss2 ell 1 : ℝ)
        = 12 * (100 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
            / (2 : ℝ) ^ (Module.finrank F2 V / 2)) * (1 / (gauss2 ell 1 : ℝ)) := by ring
      _ ≤ (1200 * e + 36 * E) * (2 / (2 : ℝ) ^ ell) := by
          exact mul_le_mul hnum h1l (by positivity) (by positivity)
      _ = (2400 * e + 72 * E) / (2 : ℝ) ^ ell := by ring
  have hfin : (7200 * e + 144 * E) / (2 : ℝ) ^ ell + (2400 * e + 72 * E) / (2 : ℝ) ^ ell
      = 24 * (400 * e + 9 * E) / (2 : ℝ) ^ ell := by ring
  linarith [hsup, hT, hL, hfin.le, hfin.ge]



omit [Fintype V] [DecidableEq V] in
/-- `2^{2ℓ}·η/[ℓ 2] ≤ 10η`. -/
theorem two_pow_two_div_gauss2_two_le (hell : 3 ≤ ell) {eta : ℝ} (heta0 : 0 ≤ eta) :
    ((2 : ℝ) ^ ell) ^ 2 * (eta / (gauss2 ell 2 : ℝ)) ≤ 10 * eta := by
  have hg2 : (0 : ℝ) < (gauss2 ell 2 : ℝ) := by
    exact_mod_cast gauss2_pos (show 2 ≤ ell by omega)
  have hten := two_pow_two_le_ten_gauss2_two (ell := ell) hell
  have ha2 : ((2 : ℝ) ^ ell) ^ 2 = (2 : ℝ) ^ (2 * ell) := by rw [← pow_mul, Nat.mul_comm]
  rw [ha2, mul_div_assoc', div_le_iff₀ hg2]
  nlinarith [hten, heta0, hg2]

/-- **The `d = 3` class of equation (21).** -/
theorem eq21_class_three (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta eps : ℝ} (heta : levelWeight Fc 2 = eta) (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (heta1 : eta ≤ 1) (hE1 : eq21Err V ell ≤ 1)
    (hBq : ∀ x : V, Probability.avg (fun y : V => fApprox2 ell F x y ^ 2)
      ≤ 24 * (400 * eps ^ ((4 : ℝ) / 3) + 9 * eq21Err V ell) / (2 : ℝ) ^ ell)
    (B M : ℝ) :
    (2 : ℝ) ^ (3 * ell) * classBound ell F B M 3
      ≤ 96000 * eps ^ ((4 : ℝ) / 3) * eta
        + 11976 * ((2 : ℝ) ^ ell) ^ 6 * eq21Err V ell := by
  set a : ℝ := (2 : ℝ) ^ ell with hadef
  set e : ℝ := eps ^ ((4 : ℝ) / 3) with hedef
  set E : ℝ := eq21Err V ell with hEdef
  have ha0 : (0 : ℝ) < a := by rw [hadef]; positivity
  have ha2 : (2 : ℝ) ≤ a := by
    rw [hadef]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he0 : (0 : ℝ) ≤ e := (Real.rpow_pos_of_pos heps0 _).le
  have he1 : e ≤ 1 := Real.rpow_le_one heps0.le heps1 (by norm_num)
  have hE0 : (0 : ℝ) ≤ E := eq21Err_pos.le
  have heta0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc 2
  have h3 := classBound_three_le (V := V) (ell := ell) F hBq B M
  have hN := eq21_normSq_le hell hk hbool hFc heta
  have ha3 : (2 : ℝ) ^ (3 * ell) = a ^ 3 := by
    rw [hadef, show 3 * ell = ell * 3 from Nat.mul_comm 3 ell, pow_mul]
  have hpow3 : (0 : ℝ) < a ^ 3 := by positivity
  have hstep : (2 : ℝ) ^ (3 * ell) * classBound ell F B M 3
      ≤ 24 * (400 * e + 9 * E) * (a ^ 2 * classNormSq ell F) := by
    rw [ha3]
    calc a ^ 3 * classBound ell F B M 3
        ≤ a ^ 3 * (24 * (400 * e + 9 * E) / a * classNormSq ell F) :=
          mul_le_mul_of_nonneg_left h3 hpow3.le
      _ = 24 * (400 * e + 9 * E) * (a ^ 2 * classNormSq ell F) := by
          field_simp
  have hcoef : (0 : ℝ) ≤ 24 * (400 * e + 9 * E) := by positivity
  have hstep2 : 24 * (400 * e + 9 * E) * (a ^ 2 * classNormSq ell F)
      ≤ 24 * (400 * e + 9 * E) * (10 * eta + a ^ 2 * E) :=
    mul_le_mul_of_nonneg_left hN hcoef
  have harith := eq21_arith_three (e := e) (E := E) (eta := eta) (a := a)
    he1 hE0 hE1 heta1 ha2
  linarith



set_option maxHeartbeats 800000 in
/-- **The `d = 4` class of equation (21).** -/
theorem eq21_class_four (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta eps : ℝ} (heta : levelWeight Fc 2 = eta) (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (heta1 : eta ≤ 1) (hetale : eta ≤ eps) (hE1 : eq21Err V ell ≤ 1)
    {Bg : ℝ} (hBg0 : 0 ≤ Bg) (hBgle : Bg ≤ 12 * eps / (2 : ℝ) ^ ell)
    (hBg : ∀ (w : V) (S : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) S| ≤ Bg)
    (B M : ℝ) :
    (2 : ℝ) ^ (4 * ell) * classBound ell F B M 4
      ≤ 1900 * eta ^ 2 + 2880 * eps ^ ((4 : ℝ) / 3) * eta
        + 381 * ((2 : ℝ) ^ ell) ^ 6 * eq21Err V ell := by
  set a : ℝ := (2 : ℝ) ^ ell with hadef
  set e : ℝ := eps ^ ((4 : ℝ) / 3) with hedef
  set E : ℝ := eq21Err V ell with hEdef
  have ha0 : (0 : ℝ) < a := by rw [hadef]; positivity
  have ha2 : (2 : ℝ) ≤ a := by
    rw [hadef]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE0 : (0 : ℝ) ≤ E := eq21Err_pos.le
  have heta0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc 2
  have hN0 : (0 : ℝ) ≤ classNormSq ell F := classNormSq_nonneg ell F
  have h4 := classBound_four_le (V := V) (ell := ell) F hBg0 hBg B M
  have hPb := eq21_normSq_le hell hk hbool hFc heta
  set P : ℝ := a ^ 2 * classNormSq ell F with hPdef
  have hP0 : (0 : ℝ) ≤ P := by rw [hPdef]; positivity
  have hsqrtP : Real.sqrt P = a * Real.sqrt (classNormSq ell F) := by
    rw [hPdef, Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le]
  have haBg : a * Bg ≤ 12 * eps := by
    rw [le_div_iff₀ ha0] at hBgle
    linarith [hBgle]
  have ha4 : (2 : ℝ) ^ (4 * ell) = a ^ 4 := by
    rw [hadef, show 4 * ell = ell * 4 from Nat.mul_comm 4 ell, pow_mul]
  have hpow4 : (0 : ℝ) < a ^ 4 := by positivity
  -- the three terms after multiplying by `a⁴`
  have t1 : a ^ 4 * classNormSq ell F ^ 2 = P ^ 2 := by rw [hPdef]; ring
  have t2 : a ^ 4 * (Bg ^ 2 * classNormSq ell F) ≤ 144 * eps ^ 2 * P := by
    have hkey : a ^ 4 * (Bg ^ 2 * classNormSq ell F) = (a * Bg) ^ 2 * P := by
      rw [hPdef]; ring
    have hsq : (a * Bg) ^ 2 ≤ (12 * eps) ^ 2 := by
      have h0 : (0 : ℝ) ≤ a * Bg := by positivity
      nlinarith [haBg, h0]
    rw [hkey]
    nlinarith [hsq, hP0]
  have t3 : a ^ 4 * (3 * (Bg * classNormSq ell F * Real.sqrt (classNormSq ell F)))
      ≤ 36 * eps * (P * Real.sqrt P) := by
    have hkey : a ^ 4 * (3 * (Bg * classNormSq ell F * Real.sqrt (classNormSq ell F)))
        = 3 * (a * Bg) * (P * Real.sqrt P) := by
      rw [hsqrtP, hPdef]; ring
    rw [hkey]
    have hPP : (0 : ℝ) ≤ P * Real.sqrt P := by positivity
    nlinarith [haBg, hPP]
  -- monotonicity in `P`
  have hPle : P ≤ 10 * eta + a ^ 2 * E := hPb
  have hPbnn : (0 : ℝ) ≤ 10 * eta + a ^ 2 * E := by positivity
  have hm1 : P ^ 2 ≤ (10 * eta + a ^ 2 * E) ^ 2 := by nlinarith [hP0, hPle]
  have hm2 : 144 * eps ^ 2 * P ≤ 144 * eps ^ 2 * (10 * eta + a ^ 2 * E) := by
    nlinarith [hPle, sq_nonneg eps]
  have hm3 : 36 * eps * (P * Real.sqrt P)
      ≤ 36 * eps * ((10 * eta + a ^ 2 * E) * Real.sqrt (10 * eta + a ^ 2 * E)) := by
    have hs : Real.sqrt P ≤ Real.sqrt (10 * eta + a ^ 2 * E) := Real.sqrt_le_sqrt hPle
    have hmul : P * Real.sqrt P
        ≤ (10 * eta + a ^ 2 * E) * Real.sqrt (10 * eta + a ^ 2 * E) :=
      mul_le_mul hPle hs (Real.sqrt_nonneg _) hPbnn
    nlinarith [hmul, heps0.le]
  have harith := eq21_arith_four (e := e) (eps := eps) (eta := eta) (E := E) (a := a)
    heps0.le heps1 (sq_le_rpow_four_thirds heps0 heps1)
    (mul_sqrt_le_rpow heps0 heps1 heta0 hetale) heta0 heta1 hE0 hE1 ha2
  have hmain : (2 : ℝ) ^ (4 * ell) * classBound ell F B M 4
      ≤ a ^ 4 * (classNormSq ell F ^ 2 + Bg ^ 2 * classNormSq ell F
        + 3 * (Bg * classNormSq ell F * Real.sqrt (classNormSq ell F))) := by
    rw [ha4]
    exact mul_le_mul_of_nonneg_left h4 hpow4.le
  calc (2 : ℝ) ^ (4 * ell) * classBound ell F B M 4
      ≤ a ^ 4 * (classNormSq ell F ^ 2 + Bg ^ 2 * classNormSq ell F
          + 3 * (Bg * classNormSq ell F * Real.sqrt (classNormSq ell F))) := hmain
    _ = a ^ 4 * classNormSq ell F ^ 2 + a ^ 4 * (Bg ^ 2 * classNormSq ell F)
          + a ^ 4 * (3 * (Bg * classNormSq ell F
            * Real.sqrt (classNormSq ell F))) := by ring
    _ ≤ P ^ 2 + 144 * eps ^ 2 * P + 36 * eps * (P * Real.sqrt P) := by
        rw [t1]
        linarith [t2, t3]
    _ ≤ (10 * eta + a ^ 2 * E) ^ 2 + 144 * eps ^ 2 * (10 * eta + a ^ 2 * E)
          + 36 * eps * ((10 * eta + a ^ 2 * E)
            * Real.sqrt (10 * eta + a ^ 2 * E)) := by linarith [hm1, hm2, hm3]
    _ ≤ 1900 * eta ^ 2 + 2880 * e * eta + 381 * a ^ 6 * E := harith



set_option maxHeartbeats 1000000 in
/-- **The `d = 5` class of equation (21)**, on §7.3.6's sharp row bound. -/
theorem eq21_class_five {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hell : 10 < ell) (hk : 27 * ell ^ 4 + 1 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps eta : ℝ} (hmu : grMu F = delta) (heps0 : 0 < eps) (heps1 : 2 * eps ≤ 1)
    (hde : delta ≤ eps) (hpr : PseudorandomFun ell 2 eps F)
    (hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0 ≤ (Module.finrank F2 V : ℝ))
    (hdimB : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ))
    (heta : levelWeight Fc 2 = eta) (heta1 : eta ≤ 1) (hE1 : eq21Err V ell ≤ 1)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hBle : B ≤ 16 * eps / ((2 : ℝ) ^ ell) ^ 2 + 40 * eq21Err V ell)
    (hMle : M ≤ 2 * eps / (2 : ℝ) ^ ell) :
    (2 : ℝ) ^ (5 * ell) * classBound ell F B M 5
      ≤ 6144320 * eps ^ ((4 : ℝ) / 3) * eta
        + 804358 * ((2 : ℝ) ^ ell) ^ 6 * eq21Err V ell := by
  have hbig := classBound_five_le_sharp h34 hell hk hbool hFc hmu heps0 heps1 hde hpr
    hdimA hdimB B M
  set a : ℝ := (2 : ℝ) ^ ell with hadef
  set e : ℝ := eps ^ ((4 : ℝ) / 3) with hedef
  set E : ℝ := eq21Err V ell with hEdef
  set Row : ℝ := 1536 * ((gauss2 ell 1 : ℕ) : ℝ) / (2 : ℝ) ^ (4 * ell)
      * (400 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
        + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
    + 3362 / (2 : ℝ) ^ (Module.finrank F2 V) with hRowdef
  have ha0 : (0 : ℝ) < a := by rw [hadef]; positivity
  have ha1 : (1 : ℝ) ≤ a := by
    rw [hadef]
    exact one_le_pow₀ (by norm_num)
  have ha2 : (2 : ℝ) ≤ a := by
    rw [hadef]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE0 : (0 : ℝ) ≤ E := eq21Err_pos.le
  have heps1' : eps ≤ 1 := by linarith
  have he0 : (0 : ℝ) ≤ e := (Real.rpow_pos_of_pos heps0 _).le
  have he1 : e ≤ 1 := Real.rpow_le_one heps0.le heps1' (by norm_num)
  have hes : eps ^ 2 ≤ e := sq_le_rpow_four_thirds heps0 heps1'
  have heta0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc 2
  have ha4 : (2 : ℝ) ^ (4 * ell) = a ^ 4 := by
    rw [hadef, show 4 * ell = ell * 4 from Nat.mul_comm 4 ell, pow_mul]
  have ha5 : (2 : ℝ) ^ (5 * ell) = a ^ 5 := by
    rw [hadef, show 5 * ell = ell * 5 from Nat.mul_comm 5 ell, pow_mul]
  -- the row bound's error ingredients
  have hErrt : (3 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4)
      / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2) ≤ 6 * E := by
    have h := two_pow_div_pred_le_eq21Err (V := V) (ell := ell) (m := ell) le_rfl
    have heq : (3 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4)
        / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
        = 3 * ((2 : ℝ) ^ (13 * ell ^ 4)
          / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)) := by ring
    rw [heq]
    linarith
  have hErrl : (3 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4)
      / (2 : ℝ) ^ (Module.finrank F2 V / 2) ≤ 3 * E := by
    have h := two_pow_div_le_eq21Err (V := V) (ell := ell) (m := ell) le_rfl
    have heq : (3 : ℝ) * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
        = 3 * ((2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)) := by ring
    rw [heq]
    linarith
  have hErrk : (3362 : ℝ) / (2 : ℝ) ^ (Module.finrank F2 V) ≤ 3362 * E := by
    have h := inv_two_pow_le_eq21Err (V := V) (ell := ell)
    have heq : (3362 : ℝ) / (2 : ℝ) ^ (Module.finrank F2 V)
        = 3362 * (1 / (2 : ℝ) ^ (Module.finrank F2 V)) := by ring
    rw [heq]
    linarith
  have hgle : ((gauss2 ell 1 : ℕ) : ℝ) ≤ a := by
    rw [gauss2_one_real, hadef]
    linarith
  have hinner : (400 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
        / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
      + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
      ≤ 400 * e + 9 * E := by linarith
  have hinner0 : (0 : ℝ) ≤ 400 * e + 3 * (2 : ℝ) ^ (13 * ell ^ 4)
        / (2 : ℝ) ^ ((Module.finrank F2 V - 1) / 2)
      + 3 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := by
    positivity
  have hfrac : 1536 * ((gauss2 ell 1 : ℕ) : ℝ) / (2 : ℝ) ^ (4 * ell) ≤ 1536 / a ^ 3 := by
    rw [ha4, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hgle, ha0, pow_pos ha0 3,
      (Nat.cast_nonneg (gauss2 ell 1) : (0:ℝ) ≤ ((gauss2 ell 1 : ℕ) : ℝ))]
  have hRow : Row ≤ 1536 / a ^ 3 * (400 * e + 9 * E) + 3362 * E := by
    rw [hRowdef]
    have hmul := mul_le_mul hfrac hinner hinner0 (by positivity)
    linarith [hmul, hErrk]
  have hRow0 : (0 : ℝ) ≤ Row := by
    rw [hRowdef]
    positivity
  -- the `M·B` term
  have hMB : M * B ≤ 32 * eps ^ 2 / a ^ 3 + 80 * eps * E / a := by
    have h1 : M * B ≤ (2 * eps / a) * (16 * eps / a ^ 2 + 40 * E) :=
      mul_le_mul hMle hBle hB0 (by positivity)
    have h2 : (2 * eps / a) * (16 * eps / a ^ 2 + 40 * E)
        = 32 * eps ^ 2 / a ^ 3 + 80 * eps * E / a := by field_simp; ring
    linarith [h1, h2.le, h2.ge]
  -- collect the coefficient
  have hcollect : a ^ 3 * (Row + M * B) ≤ 614400 * e + 32 * eps ^ 2 + 17266 * a ^ 3 * E := by
    have hstep : a ^ 3 * (Row + M * B)
        ≤ a ^ 3 * (1536 / a ^ 3 * (400 * e + 9 * E) + 3362 * E
          + (32 * eps ^ 2 / a ^ 3 + 80 * eps * E / a)) := by
      have h := add_le_add hRow hMB
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hexp : a ^ 3 * (1536 / a ^ 3 * (400 * e + 9 * E) + 3362 * E
        + (32 * eps ^ 2 / a ^ 3 + 80 * eps * E / a))
        = 614400 * e + 13824 * E + 3362 * a ^ 3 * E + 32 * eps ^ 2
          + 80 * (eps * a ^ 2 * E) := by
      field_simp
      ring
    have ha3one : (1 : ℝ) ≤ a ^ 3 := one_le_pow₀ ha1
    have hb1 : E ≤ a ^ 3 * E := by nlinarith [hE0, ha3one]
    have ha23 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by omega)
    have hb2 : eps * a ^ 2 * E ≤ a ^ 3 * E := by
      have hEa : (0 : ℝ) ≤ a ^ 2 * E := by positivity
      nlinarith [hE0, heps0.le, heps1', ha23]
    rw [hexp] at hstep
    linarith [hstep, hb1, hb2]
  have hcoef0 : (0 : ℝ) ≤ a ^ 3 * (Row + M * B) := by
    have : (0 : ℝ) ≤ M * B := mul_nonneg hM0 hB0
    have h3 : (0 : ℝ) < a ^ 3 := by positivity
    nlinarith [hRow0, this, h3]
  -- multiply by `P = 2^{2ℓ}‖f_{≈2}‖₂²`
  have hPb := eq21_normSq_le (V := V) (ell := ell) (by omega) (by omega) hbool hFc heta
  have hN0 : (0 : ℝ) ≤ classNormSq ell F := classNormSq_nonneg ell F
  have hP0 : (0 : ℝ) ≤ a ^ 2 * classNormSq ell F := by positivity
  have hmul := mul_le_mul hcollect hPb hP0 (by positivity)
  have harith := eq21_arith_five (e := e) (es := eps ^ 2) (E := E) (eta := eta) (a := a)
    he1 hes hE0 hE1 heta0 heta1 ha2
  have hrewrite : (2 : ℝ) ^ (5 * ell) * (Row + M * B) * classNormSq ell F
      = a ^ 3 * (Row + M * B) * (a ^ 2 * classNormSq ell F) := by
    rw [ha5]; ring
  calc (2 : ℝ) ^ (5 * ell) * classBound ell F B M 5
      ≤ (2 : ℝ) ^ (5 * ell) * (Row + M * B) * classNormSq ell F := hbig
    _ = a ^ 3 * (Row + M * B) * (a ^ 2 * classNormSq ell F) := hrewrite
    _ ≤ (614400 * e + 32 * eps ^ 2 + 17266 * a ^ 3 * E) * (10 * eta + a ^ 2 * E) := hmul
    _ ≤ 6144320 * e * eta + 804358 * a ^ 6 * E := harith


set_option maxHeartbeats 800000 in
/-- **The `d = 6` class of equation (21).** -/
theorem eq21_class_six (hell : 2 < ell) (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {eta eps : ℝ} (heta : levelWeight Fc 2 = eta) (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (heta1 : eta ≤ 1) (hE1 : eq21Err V ell ≤ 1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hBle : B ≤ 16 * eps / ((2 : ℝ) ^ ell) ^ 2 + 40 * eq21Err V ell) (M : ℝ) :
    (2 : ℝ) ^ (6 * ell) * classBound ell F B M 6
      ≤ 2560 * eps ^ ((4 : ℝ) / 3) * eta
        + 31936 * ((2 : ℝ) ^ ell) ^ 6 * eq21Err V ell := by
  have h6 := classBound_six_le hell hk hbool hFc heta B M
  have hEeq : (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2)
      = eq21Err V ell := rfl
  rw [hEeq] at h6
  set a : ℝ := (2 : ℝ) ^ ell with hadef
  set e : ℝ := eps ^ ((4 : ℝ) / 3) with hedef
  set E : ℝ := eq21Err V ell with hEdef
  have ha0 : (0 : ℝ) < a := by rw [hadef]; positivity
  have ha1 : (1 : ℝ) ≤ a := by rw [hadef]; exact one_le_pow₀ (by norm_num)
  have ha2 : (2 : ℝ) ≤ a := by
    rw [hadef]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE0 : (0 : ℝ) ≤ E := eq21Err_pos.le
  have he0 : (0 : ℝ) ≤ e := (Real.rpow_pos_of_pos heps0 _).le
  have hes : eps ^ 2 ≤ e := sq_le_rpow_four_thirds heps0 heps1
  have he1 : e ≤ 1 := Real.rpow_le_one heps0.le heps1 (by norm_num)
  have heta0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc 2
  have ha6 : (2 : ℝ) ^ (6 * ell) = a ^ 6 := by
    rw [hadef, show 6 * ell = ell * 6 from Nat.mul_comm 6 ell, pow_mul]
  have hten := two_pow_two_div_gauss2_two_le (ell := ell) (by omega) heta0
  -- `a⁴B²` is bounded by the three-term expression of `eq21_arith_six`
  have haB : a ^ 2 * B ≤ 16 * eps + 40 * (a ^ 2 * E) := by
    have h := mul_le_mul_of_nonneg_left hBle (show (0:ℝ) ≤ a ^ 2 by positivity)
    have heq : a ^ 2 * (16 * eps / a ^ 2 + 40 * E) = 16 * eps + 40 * (a ^ 2 * E) := by
      field_simp
    linarith [h, heq.le, heq.ge]
  have haB0 : (0 : ℝ) ≤ a ^ 2 * B := by positivity
  have hB2 : a ^ 4 * B ^ 2 ≤ 256 * eps ^ 2 + 1280 * a ^ 2 * E + 1600 * a ^ 4 * E ^ 2 := by
    have hsq : (a ^ 2 * B) ^ 2 ≤ (16 * eps + 40 * (a ^ 2 * E)) ^ 2 := by
      nlinarith [haB, haB0]
    have hexp : (16 * eps + 40 * (a ^ 2 * E)) ^ 2
        = 256 * eps ^ 2 + 1280 * (eps * (a ^ 2 * E)) + 1600 * a ^ 4 * E ^ 2 := by ring
    have hcross : eps * (a ^ 2 * E) ≤ a ^ 2 * E := by
      have hEa : (0 : ℝ) ≤ a ^ 2 * E := by positivity
      nlinarith [hEa, heps1, heps0.le]
    have hkey : (a ^ 2 * B) ^ 2 = a ^ 4 * B ^ 2 := by ring
    linarith [hsq, hexp.le, hexp.ge, hcross, hkey.le, hkey.ge]
  have hrw : (2 : ℝ) ^ (6 * ell) * B ^ 2 * (eta / (gauss2 ell 2 : ℝ) + E)
      = a ^ 4 * B ^ 2 * (a ^ 2 * (eta / (gauss2 ell 2 : ℝ)) + a ^ 2 * E) := by
    rw [ha6]; ring
  have hin : a ^ 2 * (eta / (gauss2 ell 2 : ℝ)) + a ^ 2 * E ≤ 10 * eta + a ^ 2 * E := by
    linarith [hten]
  have hin0 : (0 : ℝ) ≤ a ^ 4 * B ^ 2 := by positivity
  have hthree0 : (0 : ℝ) ≤ 10 * eta + a ^ 2 * E := by positivity
  have harith := eq21_arith_six (e := e) (es := eps ^ 2) (E := E) (eta := eta) (a := a)
    he1 hes hE0 hE1 heta0 heta1 ha2
  calc (2 : ℝ) ^ (6 * ell) * classBound ell F B M 6
      ≤ (2 : ℝ) ^ (6 * ell) * B ^ 2 * (eta / (gauss2 ell 2 : ℝ) + E) := h6
    _ = a ^ 4 * B ^ 2 * (a ^ 2 * (eta / (gauss2 ell 2 : ℝ)) + a ^ 2 * E) := hrw
    _ ≤ a ^ 4 * B ^ 2 * (10 * eta + a ^ 2 * E) := mul_le_mul_of_nonneg_left hin hin0
    _ ≤ (256 * eps ^ 2 + 1280 * a ^ 2 * E + 1600 * a ^ 4 * E ^ 2)
          * (10 * eta + a ^ 2 * E) := mul_le_mul_of_nonneg_right hB2 hthree0
    _ ≤ 2560 * e * eta + 31936 * a ^ 6 * E := harith



/-! ### Equation (21), and Theorem 7.17 -/

set_option maxHeartbeats 2000000 in
/-- **TR17-094 equation (21)**.  The sum of §7.4's case bounds:

`E_L[F_{≈2}[L]⁴] ≤ 2^{40} η² + 2^{50} ε^{4/3} η + 2^{50}·2^{8ℓ}·2^{16ℓ⁴-⌊k/2⌋}`

for a `(2, ε)`-pseudorandom Boolean `F`.  This is where the roughly twenty-five individual
bounds of §7.3.1–§7.4.6 enter, through Lemma 7.13's decomposition over the total dimension
`d = 2, …, 8`: `avg_FApprox_two_pow_four_le_of_classBound` collapses the normalization to a single
constant `K` dominating every `2^{dℓ}·classBound d`, and `eq21_class_two` … `eq21_class_six`
supply the six per-class estimates (`d = 0, 1` and `d ≥ 7` are exactly `0`).  Taking
`K = 2000η² + 6250000ε^{4/3}η + 900000·2^{6ℓ}·2^{16ℓ⁴-⌊k/2⌋}` dominates all six.

**Three corrections to the printed statement** (see `Grassmann/NonExpanding/ERRATA.md`, E79).

1. *The error term is kept.*  Claim 7.10, Claim 6.1 and Theorem 2.25 all carry an additive
   `2^{cℓ⁴-⌊k/2⌋}`, so the printed four-term bound — whose right-hand side vanishes as
   `η → 0` at fixed `k` — does not follow from §7.3–§7.4's own estimates.  Rather than assume
   `η` bounded below, the error is displayed; `theorem717` absorbs it, which is where the
   paper's "`k ≫ ℓ`" is used.
2. *Corollary 3.4 is taken as the hypothesis `h34`.*  `corollary34` provides it only for
   some unspecified constant `c0`, so the statement takes that constant and the corresponding
   instance of Corollary 3.4 as inputs, as `section734_sup` and
   `levelWeight_one_restrictIn_le` do; `theorem37` discharges it with `obtain ⟨c0, _, h34⟩ := corollary34` and `ell0 = max 12 ⌈c0⌉₊`.
3. *The dimension hypothesis is `60ℓ⁴` in place of `27ℓ⁴`, plus `+ ℓ` in place of `+ 10`.*
   At `k = 27ℓ⁴` the atom `2^{16ℓ⁴}/2^{⌊k/2⌋}` is `2^{2.5ℓ⁴} ≫ 1` and `claim710` says nothing;
   `60ℓ⁴` makes it at most `1`, which every class bound uses.  The `+ ℓ` absorbs `c0`. -/
theorem equation21 {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hc0 : c0 ≤ (ell : ℝ)) (hell : 11 < ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps eta : ℝ} (hdelta : grMu F = delta) (hdpos : 0 < delta)
    (heta : levelWeight Fc 2 = eta) (hde : delta ≤ eps) (heps1 : 2 * eps ≤ 1)
    (hk : 60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ)
      ≤ (Module.finrank F2 V : ℝ))
    (hpr : PseudorandomFun ell 2 eps F) :
    Probability.avg (fun L : GrVertex ell V => FApprox ell F 2 L ^ 4)
      ≤ (2 : ℝ) ^ (40 : ℕ) * eta ^ 2 + (2 : ℝ) ^ (50 : ℕ) * eps ^ ((4 : ℝ) / 3) * eta
        + (2 : ℝ) ^ (50 : ℕ) * ((2 : ℝ) ^ ell) ^ 8 * eq21Err V ell := by
  classical
  have heps0 : (0 : ℝ) < eps := lt_of_lt_of_le hdpos hde
  have heps1' : eps ≤ 1 := by linarith
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hbnd
    rw [hdelta] at h
    exact (abs_le.mp h).2
  have hlog0 : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hdpos]; linarith)
  -- the natural-number dimension bound
  have hkN : 60 * ell ^ 4 + ell ≤ Module.finrank F2 V := by
    have h : ((60 * ell ^ 4 + ell : ℕ) : ℝ) ≤ (Module.finrank F2 V : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hlepow : ell ≤ ell ^ 4 := Nat.le_self_pow (by omega) ell
  obtain ⟨t, hellt⟩ : ∃ t, ell = 1 + t := ⟨ell - 1, by omega⟩
  have htpow : t ^ 4 ≤ ell ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hkl : ell < Module.finrank F2 V := by omega
  have hk27 : 27 * ell ^ 4 ≤ Module.finrank F2 V := by omega
  have hk32 : 32 * ell ^ 4 ≤ Module.finrank F2 V := by omega
  have hkt : 27 * t ^ 4 + 1 ≤ Module.finrank F2 V := by omega
  have hkV : 2 ^ 9 ≤ Fintype.card V := by
    have hcard : Fintype.card V = 2 ^ Module.finrank F2 V := by
      have h : Nat.card V = 2 ^ Module.finrank F2 V := card_eq_two_pow_finrank
      rwa [Nat.card_eq_fintype_card] at h
    rw [hcard]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hktop : ∀ Q : Submodule F2 V, Module.finrank F2 Q = 1 →
      t < Module.finrank F2 (intervalAmbient Q ⊤) := by
    intro Q hQ
    have h := finrank_intervalAmbient_top (V := V) Q
    rw [hQ] at h
    omega
  -- the real-valued dimension bounds
  have hell4 : (ell : ℝ) ≤ (ell : ℝ) ^ 4 := by
    have h : ((ell ^ 4 : ℕ) : ℝ) = (ell : ℝ) ^ 4 := by push_cast; ring
    have h2 : ((ell : ℕ) : ℝ) ≤ ((ell ^ 4 : ℕ) : ℝ) := by exact_mod_cast hlepow
    linarith [h ▸ h2]
  have hLA : Real.logb 2 (1 / eps) ≤ Real.logb 2 (1 / delta) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    rw [div_le_div_iff₀ heps0 hdpos]
    linarith
  have hLB : Real.logb 2 (1 / (2 * eps)) ≤ Real.logb 2 (1 / delta) := by
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) hdpos]
    linarith
  have hdimA : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / eps) + c0
      ≤ (Module.finrank F2 V : ℝ) := by
    have hell0 : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
    nlinarith [hk, hLA, hlog0, hell4, hc0, hell0]
  have hdimB : (6 * ell : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ) := by
    have hell12 : (12 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : 12 ≤ ell)
    nlinarith [hk, hLB, hlog0, hell4, hc0, hell12]
  have hdimB' : (6 * t : ℝ) + 4 * Real.logb 2 (1 / (2 * eps)) + c0 + 1
      ≤ (Module.finrank F2 V : ℝ) := by
    have hte : (t : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : t ≤ ell)
    linarith [hdimB]
  -- the abbreviations
  set a : ℝ := (2 : ℝ) ^ ell with hadef
  set e : ℝ := eps ^ ((4 : ℝ) / 3) with hedef
  set E : ℝ := eq21Err V ell with hEdef
  have ha0 : (0 : ℝ) < a := by rw [hadef]; positivity
  have ha1 : (1 : ℝ) ≤ a := by rw [hadef]; exact one_le_pow₀ (by norm_num)
  have hE0 : (0 : ℝ) ≤ E := eq21Err_pos.le
  have hE1 : E ≤ 1 := eq21Err_le_one hk32
  have he0 : (0 : ℝ) ≤ e := (Real.rpow_pos_of_pos heps0 _).le
  have heta0 : (0 : ℝ) ≤ eta := heta ▸ levelWeight_nonneg Fc 2
  have hetale : eta ≤ eps := by
    have h := levelWeight_two_le_grMu (V := V) (ell := ell) (by omega) hbool hFc
    rw [heta, hdelta] at h
    linarith
  have heta1 : eta ≤ 1 := by linarith
  -- the four numeric inputs
  set B : ℝ := 16 * eps / (2 : ℝ) ^ (2 * ell) + 40 / (2 : ℝ) ^ (Module.finrank F2 V)
    with hBdef
  set M : ℝ := eps / (gauss2 ell 1 : ℝ) with hMdef
  set Bg : ℝ := 2 * eps / (gauss2 t 1 : ℝ) + 2 * eps / (gauss2 ell 1 : ℝ) with hBgdef
  have hB0 : (0 : ℝ) ≤ B := by rw [hBdef]; positivity
  have hM0 : (0 : ℝ) ≤ M := by rw [hMdef]; positivity
  have hBg0 : (0 : ℝ) ≤ Bg := by rw [hBgdef]; positivity
  have hB : ∀ φ ψ : V →ₗ[F2] F2, |fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ B :=
    fun φ ψ => abs_fourierCoeff2_le_sharp (by omega) (by omega) hbool heps0.le hpr φ ψ
  have hM : ∀ φ : V →ₗ[F2] F2,
      |∑ ψ : V →ₗ[F2] F2, fourierCoeff2 (fApprox2 ell F) φ ψ| ≤ M :=
    fun φ => abs_sum_fourierCoeff2_second_le (by omega) hkl heps0.le hpr φ
  have hBg : ∀ (w : V) (S : V →ₗ[F2] F2),
      |fourierCoeff (fun x : V => fApprox2 ell F w x) S| ≤ Bg :=
    fun w S => abs_fourierCoeff_gw_le (by omega) hkl heps0.le hpr hellt (by omega) hktop w S
  have hBp : ∀ x y : V, |fApprox2 ell F x y| ≤ 4 * eps :=
    claim79_sup (by omega) (by omega) F hpr
  -- the normalized coefficient bounds
  have ha2eq : (2 : ℝ) ^ (2 * ell) = a ^ 2 := by
    rw [hadef, show 2 * ell = ell * 2 from Nat.mul_comm 2 ell, pow_mul]
  have hBle : B ≤ 16 * eps / a ^ 2 + 40 * E := by
    rw [hBdef, ha2eq]
    have h : (40 : ℝ) / (2 : ℝ) ^ (Module.finrank F2 V) ≤ 40 * E := by
      have hi := inv_two_pow_le_eq21Err (V := V) (ell := ell)
      have heq : (40 : ℝ) / (2 : ℝ) ^ (Module.finrank F2 V)
          = 40 * (1 / (2 : ℝ) ^ (Module.finrank F2 V)) := by ring
      rw [heq]
      linarith [hi]
    linarith
  have hMle : M ≤ 2 * eps / a := by
    rw [hMdef, hadef]
    have h := inv_gauss2_one_le (ell := ell) (by omega)
    have hge : (0 : ℝ) < (gauss2 ell 1 : ℝ) := by
      exact_mod_cast gauss2_pos (show 1 ≤ ell by omega)
    have heq : eps / (gauss2 ell 1 : ℝ) = eps * (1 / (gauss2 ell 1 : ℝ)) := by ring
    have heq2 : 2 * eps / (2 : ℝ) ^ ell = eps * (2 / (2 : ℝ) ^ ell) := by ring
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_left h heps0.le
  have hBgle : Bg ≤ 12 * eps / a := by
    rw [hBgdef, hadef]
    have h1 := inv_gauss2_one_le_of_succ (ell := ell) hellt (by omega)
    have h2 := inv_gauss2_one_le (ell := ell) (by omega)
    have e1 : 2 * eps / (gauss2 t 1 : ℝ) = 2 * eps * (1 / (gauss2 t 1 : ℝ)) := by ring
    have e2 : 2 * eps / (gauss2 ell 1 : ℝ) = 2 * eps * (1 / (gauss2 ell 1 : ℝ)) := by ring
    have s1 : 2 * eps * (1 / (gauss2 t 1 : ℝ)) ≤ 2 * eps * (4 / (2 : ℝ) ^ ell) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have s2 : 2 * eps * (1 / (gauss2 ell 1 : ℝ)) ≤ 2 * eps * (2 / (2 : ℝ) ^ ell) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [e1, e2]
    have hfin : 2 * eps * (4 / (2 : ℝ) ^ ell) + 2 * eps * (2 / (2 : ℝ) ^ ell)
        = 12 * eps / (2 : ℝ) ^ ell := by ring
    linarith [s1, s2, hfin.le, hfin.ge]
  have hBq := eq21_Bq_le h34 hell hk27 hbool hFc hdelta heps0 heps1 hde hpr hellt
    hkt hdimA hdimB'
  -- the six classes
  have c2 := eq21_class_two (by omega) hk27 hbool hFc heta heps0 heps1' hpr B M
  have c3 := eq21_class_three (by omega) hk27 hbool hFc heta heps0 heps1' heta1 hE1 hBq B M
  have c4 := eq21_class_four (by omega) hk27 hbool hFc heta heps0 heps1' heta1 hetale hE1
    hBg0 hBgle hBg B M
  have c5 := eq21_class_five h34 (by omega) (by omega) hbool hFc hdelta heps0 heps1 hde hpr
    hdimA hdimB heta heta1 hE1 hB0 hM0 hBle hMle
  have c6 := eq21_class_six (by omega) hk27 hbool hFc heta heps0 heps1' heta1 hE1 hB0 hBle M
  -- the single dominating constant
  set K : ℝ := 2000 * eta ^ 2 + 6250000 * e * eta + 900000 * a ^ 6 * E with hKdef
  have ha6 : (0 : ℝ) < a ^ 6 := by positivity
  have hK0 : (0 : ℝ) ≤ K := by rw [hKdef]; positivity
  have hEE : (0 : ℝ) ≤ a ^ 6 * E := by positivity
  have hee : (0 : ℝ) ≤ e * eta := by positivity
  have hK : ∀ d, d ≤ 8 → (2 : ℝ) ^ (d * ell) * classBound ell F B M d ≤ K := by
    intro d hd
    interval_cases d
    · have h0 : classBound ell F B M 0 = 0 := by unfold classBound; norm_num
      rw [h0, mul_zero]
      exact hK0
    · have h0 : classBound ell F B M 1 = 0 := by unfold classBound; norm_num
      rw [h0, mul_zero]
      exact hK0
    · rw [hKdef]; nlinarith [c2, hEE, hee, sq_nonneg eta]
    · rw [hKdef]; nlinarith [c3, hEE, hee, sq_nonneg eta]
    · rw [hKdef]; nlinarith [c4, hEE, hee, sq_nonneg eta]
    · rw [hKdef]; nlinarith [c5, hEE, hee, sq_nonneg eta]
    · rw [hKdef]; nlinarith [c6, hEE, hee, sq_nonneg eta]
    · rw [classBound_eq_zero (by norm_num), mul_zero]; exact hK0
    · rw [classBound_eq_zero (by norm_num), mul_zero]; exact hK0
  have hmain := avg_FApprox_two_pow_four_le_of_classBound (by omega) hkl hkV F hB0 hM0
    (by positivity : (0:ℝ) ≤ 4 * eps) hBp hB hM hK
  -- the tail
  have htail : (2 : ℝ) ^ (8 * ell + 8) * (4 * eps) ^ 4 / (Fintype.card V : ℝ)
      ≤ 65536 * a ^ 8 * E := by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hinv := inv_card_le_eq21Err (V := V) (ell := ell)
    have h8 : (2 : ℝ) ^ (8 * ell + 8) = 256 * a ^ 8 := by
      rw [hadef, pow_add, show 8 * ell = ell * 8 from Nat.mul_comm 8 ell, pow_mul]
      norm_num
      ring
    have heps4 : (4 * eps) ^ 4 ≤ 256 := by
      have h : eps ^ 4 ≤ 1 := pow_le_one₀ heps0.le heps1'
      have hexp : (4 * eps) ^ 4 = 256 * eps ^ 4 := by ring
      rw [hexp]
      linarith
    have heps40 : (0 : ℝ) ≤ (4 * eps) ^ 4 := by positivity
    have ha80 : (0 : ℝ) < a ^ 8 := by positivity
    calc (2 : ℝ) ^ (8 * ell + 8) * (4 * eps) ^ 4 / (Fintype.card V : ℝ)
        = (256 * a ^ 8 * (4 * eps) ^ 4) * (1 / (Fintype.card V : ℝ)) := by
          rw [h8]; ring
      _ ≤ (256 * a ^ 8 * 256) * E := by
          have hl : 256 * a ^ 8 * (4 * eps) ^ 4 ≤ 256 * a ^ 8 * 256 := by nlinarith [heps4, ha80]
          have hl0 : (0 : ℝ) ≤ 256 * a ^ 8 * (4 * eps) ^ 4 := by positivity
          exact mul_le_mul hl hinv (by positivity) (by positivity)
      _ = 65536 * a ^ 8 * E := by ring
  -- the final numerics
  have ha68 : a ^ 6 ≤ a ^ 8 := pow_le_pow_right₀ ha1 (by omega)
  have hstep : K + (2 : ℝ) ^ (8 * ell + 8) * (4 * eps) ^ 4 / (Fintype.card V : ℝ)
      ≤ 2000 * eta ^ 2 + 6250000 * e * eta + 965536 * a ^ 8 * E := by
    rw [hKdef]
    nlinarith [htail, ha68, hE0]
  have hfin : (2 : ℝ) ^ (14 : ℕ)
      * (2000 * eta ^ 2 + 6250000 * e * eta + 965536 * a ^ 8 * E)
      ≤ (2 : ℝ) ^ (40 : ℕ) * eta ^ 2 + (2 : ℝ) ^ (50 : ℕ) * e * eta
        + (2 : ℝ) ^ (50 : ℕ) * a ^ 8 * E := by
    have h1 : (2 : ℝ) ^ (14 : ℕ) * 2000 ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (14 : ℕ) * 6250000 ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
    have h3 : (2 : ℝ) ^ (14 : ℕ) * 965536 ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
    have hE8 : (0 : ℝ) ≤ a ^ 8 * E := by positivity
    nlinarith [h1, h2, h3, sq_nonneg eta, hee, hE8]
  have hmid : (2 : ℝ) ^ (14 : ℕ)
      * (K + (2 : ℝ) ^ (8 * ell + 8) * (4 * eps) ^ 4 / (Fintype.card V : ℝ))
      ≤ (2 : ℝ) ^ (14 : ℕ)
        * (2000 * eta ^ 2 + 6250000 * e * eta + 965536 * a ^ 8 * E) :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  linarith [hmain, hmid, hfin]

/-- **Equation (21)'s error term is absorbed by `ε^{4/3}η`** once Theorem 7.17's conclusion
is negated.  With `η > 2^{17}δε^{1/3}` and `δ ≤ ε` one has `ε^{4/3}η ≥ δ^{8/3}`, and
`k ≥ 60ℓ⁴ + 10log₂(1/δ) + ℓ` makes `2^{8ℓ+16ℓ⁴-⌊k/2⌋}` at most `δ^{8/3}`.

This is where the paper's "`k ≫ ℓ`" is used: equation (21)'s additive error is
`2^{8ℓ}` times Claim 7.10's atom, and `η` can only be bounded below *after* Theorem 7.17's
conclusion is negated. -/
theorem eq21_err_absorb {delta eps eta : ℝ} {ell k : ℕ} (hell : 11 < ell)
    (hdpos : 0 < delta) (hde : delta ≤ eps)
    (hcon : (2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3) < eta)
    (hk : 60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ) ≤ (k : ℝ))
    (hkN : 60 * ell ^ 4 + ell ≤ k) :
    ((2 : ℝ) ^ ell) ^ 8 * ((2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (k / 2))
      ≤ eps ^ ((4 : ℝ) / 3) * eta := by
  have heps0 : (0 : ℝ) < eps := lt_of_lt_of_le hdpos hde
  set R : ℝ := (k : ℝ) - 60 * (ell : ℝ) ^ 4 - (ell : ℝ) with hRdef
  -- `δ ≥ 2^{-R/10}`
  have hdlow : (2 : ℝ) ^ (-(R / 10) : ℝ) ≤ delta := by
    have hinv : (0 : ℝ) < 1 / delta := by positivity
    have hlog : Real.logb 2 (1 / delta) ≤ R / 10 := by rw [hRdef]; linarith
    have hexp : (1 : ℝ) / delta = (2 : ℝ) ^ (Real.logb 2 (1 / delta)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hinv).symm
    have hle : (1 : ℝ) / delta ≤ (2 : ℝ) ^ (R / 10) := by
      rw [hexp]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div] at *
    exact (inv_le_comm₀ hdpos (by positivity)).mp hle
  -- `δ^{8/3} ≥ 2^{-4R/15}`
  have hd83 : (2 : ℝ) ^ (-(4 * R / 15) : ℝ) ≤ delta ^ ((8 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by positivity) hdlow (by norm_num : (0 : ℝ) ≤ (8 : ℝ) / 3)
    have heq : ((2 : ℝ) ^ (-(R / 10) : ℝ)) ^ ((8 : ℝ) / 3)
        = (2 : ℝ) ^ (-(4 * R / 15) : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [heq] at h
    exact h
  -- the left-hand side as a single real power
  have hlhs : ((2 : ℝ) ^ ell) ^ 8 * ((2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (k / 2))
      = (2 : ℝ) ^ ((ell * 8 + 16 * ell ^ 4 : ℕ) : ℝ)
        / (2 : ℝ) ^ ((k / 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast, pow_add, pow_mul]
    ring
  have hlhs2 : (2 : ℝ) ^ ((ell * 8 + 16 * ell ^ 4 : ℕ) : ℝ) / (2 : ℝ) ^ ((k / 2 : ℕ) : ℝ)
      = (2 : ℝ) ^ (((ell * 8 + 16 * ell ^ 4 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)) :=
    (Real.rpow_sub (by norm_num) _ _).symm
  -- the exponent comparison
  have hfl : k ≤ 2 * (k / 2) + 1 := by omega
  have hflR : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hfl
  have hlepow : ell ≤ ell ^ 4 := Nat.le_self_pow (by omega) ell
  have hk61 : 61 * (ell : ℝ) ≤ (k : ℝ) := by
    have h : 61 * ell ≤ k := by omega
    exact_mod_cast h
  have hell12 : (12 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast (by omega : 12 ≤ ell)
  have hexpcmp : ((ell * 8 + 16 * ell ^ 4 : ℕ) : ℝ) - ((k / 2 : ℕ) : ℝ)
      ≤ -(4 * R / 15) := by
    have hcast : ((ell * 8 + 16 * ell ^ 4 : ℕ) : ℝ)
        = 8 * (ell : ℝ) + 16 * (ell : ℝ) ^ 4 := by
      push_cast
      ring
    rw [hcast, hRdef]
    linarith
  have hstep : ((2 : ℝ) ^ ell) ^ 8 * ((2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (k / 2))
      ≤ (2 : ℝ) ^ (-(4 * R / 15) : ℝ) := by
    rw [hlhs, hlhs2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpcmp
  -- `δ^{8/3} ≤ ε^{4/3}η`
  have h53 : delta ^ ((5 : ℝ) / 3) ≤ eps ^ ((5 : ℝ) / 3) :=
    Real.rpow_le_rpow hdpos.le hde (by norm_num)
  have hsplit : delta ^ ((8 : ℝ) / 3) = delta * delta ^ ((5 : ℝ) / 3) := by
    rw [show (8 : ℝ) / 3 = 1 + 5 / 3 from by norm_num, Real.rpow_add hdpos, Real.rpow_one]
  have hsplit2 : eps ^ ((4 : ℝ) / 3) * eps ^ ((1 : ℝ) / 3) = eps ^ ((5 : ℝ) / 3) := by
    rw [← Real.rpow_add heps0]
    norm_num
  have he430 : (0 : ℝ) < eps ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos heps0 _
  have hmul : eps ^ ((4 : ℝ) / 3) * ((2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3))
      ≤ eps ^ ((4 : ℝ) / 3) * eta := by nlinarith [hcon, he430]
  have hlow : delta * delta ^ ((5 : ℝ) / 3)
      ≤ eps ^ ((4 : ℝ) / 3) * ((2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3)) := by
    have heq : eps ^ ((4 : ℝ) / 3) * ((2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3))
        = (2 : ℝ) ^ (17 : ℕ) * delta * (eps ^ ((4 : ℝ) / 3) * eps ^ ((1 : ℝ) / 3)) := by
      ring
    rw [heq, hsplit2]
    have h217 : (1 : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) := by norm_num
    nlinarith [h53, hdpos, Real.rpow_pos_of_pos hdpos ((5 : ℝ) / 3)]
  have hfinal : delta ^ ((8 : ℝ) / 3) ≤ eps ^ ((4 : ℝ) / 3) * eta := by
    rw [hsplit]
    linarith [hlow, hmul]
  linarith [hstep, hd83, hfinal]

/-- The `ℝ`-arithmetic of §7.5: from `η⁵/(2^{10}δ⁴) ≤ 2^{40}η² + 2^{51}ε^{4/3}η`, one of
the two right-hand terms carries half the left-hand side, giving `η ≤ 2^{17}δ^{4/3}` or
`η ≤ 2^{16}δε^{1/3}`; with `ε ≥ δ` both are at most `2^{17}δε^{1/3}`.

The printed constant in §7.5 is `2^{50}`; `2^{51}` is stated because `theorem717` must
first fold equation (21)'s error term into that summand (`eq21_err_absorb`), and the
conclusion is unaffected — the `ε^{4/3}η` case has a whole factor of two to spare. -/
theorem theorem717_arith {delta eps eta : ℝ} (hdpos : 0 < delta) (hepos : 0 < eta)
    (hde : delta ≤ eps)
    (h : eta ^ 5 / ((2 : ℝ) ^ (10 : ℕ) * delta ^ 4)
      ≤ (2 : ℝ) ^ (40 : ℕ) * eta ^ 2 + (2 : ℝ) ^ (51 : ℕ) * eps ^ ((4 : ℝ) / 3) * eta) :
    eta ≤ (2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3) := by
  have hspos : (0 : ℝ) < eps := lt_of_lt_of_le hdpos hde
  have hc13 : (0 : ℝ) < eps ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hspos _
  have hc43 : eps ^ ((4 : ℝ) / 3) = (eps ^ ((1 : ℝ) / 3)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (eps ^ ((1 : ℝ) / 3)) 4, ← Real.rpow_mul (le_of_lt hspos)]
    norm_num
  have hd13 : (0 : ℝ) < delta ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hdpos _
  have hd43 : (delta ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = delta := by
    rw [← Real.rpow_natCast (delta ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (le_of_lt hdpos)]
    norm_num
  have hmono : delta ^ ((1 : ℝ) / 3) ≤ eps ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (le_of_lt hdpos) hde (by norm_num)
  -- Clear denominators: `η⁵ ≤ 2^{50}δ⁴η² + 2^{60}δ⁴ε^{4/3}η`.
  have hclear : eta ^ 5
      ≤ (2 : ℝ) ^ (50 : ℕ) * delta ^ 4 * eta ^ 2
        + (2 : ℝ) ^ (61 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3) * eta := by
    rw [div_le_iff₀ (by positivity)] at h
    nlinarith [h, pow_pos hdpos 4]
  -- One of the two terms carries half.
  rcases le_or_gt ((2 : ℝ) ^ (61 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3) * eta)
    ((2 : ℝ) ^ (50 : ℕ) * delta ^ 4 * eta ^ 2) with hcase | hcase
  · -- `η³ ≤ 2^{51}δ⁴`, so `η ≤ 2^{17}δ^{4/3}`.
    have hcube : eta ^ 3 ≤ (2 : ℝ) ^ (51 : ℕ) * delta ^ 4 := by
      have h5 : eta ^ 5 ≤ 2 * ((2 : ℝ) ^ (50 : ℕ) * delta ^ 4 * eta ^ 2) := by linarith
      have hsq : (0 : ℝ) < eta ^ 2 := by positivity
      have : eta ^ 5 = eta ^ 3 * eta ^ 2 := by ring
      rw [this] at h5
      have h51 : (2 : ℝ) * ((2 : ℝ) ^ (50 : ℕ) * delta ^ 4 * eta ^ 2)
          = ((2 : ℝ) ^ (51 : ℕ) * delta ^ 4) * eta ^ 2 := by
        rw [show (51 : ℕ) = 50 + 1 from rfl, pow_add]
        ring
      rw [h51] at h5
      exact le_of_mul_le_mul_right h5 hsq
    have htarget : eta ^ 3 ≤ ((2 : ℝ) ^ (17 : ℕ) * (delta * delta ^ ((1 : ℝ) / 3))) ^ 3 := by
      have hexp : ((2 : ℝ) ^ (17 : ℕ) * (delta * delta ^ ((1 : ℝ) / 3))) ^ 3
          = (2 : ℝ) ^ (51 : ℕ) * delta ^ 4 := by
        rw [mul_pow, ← pow_mul, mul_pow, hd43]
        ring
      rw [hexp]
      exact hcube
    have hfin : eta ≤ (2 : ℝ) ^ (17 : ℕ) * (delta * delta ^ ((1 : ℝ) / 3)) :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) htarget
    calc eta ≤ (2 : ℝ) ^ (17 : ℕ) * (delta * delta ^ ((1 : ℝ) / 3)) := hfin
      _ ≤ (2 : ℝ) ^ (17 : ℕ) * (delta * eps ^ ((1 : ℝ) / 3)) := by
          have : delta * delta ^ ((1 : ℝ) / 3) ≤ delta * eps ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hmono (le_of_lt hdpos)
          nlinarith [this]
      _ = (2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3) := by ring
  · -- `η⁴ ≤ 2^{61}δ⁴ε^{4/3}`, so `η ≤ 2^{16}δε^{1/3}`.
    have hfour : eta ^ 4 ≤ (2 : ℝ) ^ (62 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3) := by
      have h5 : eta ^ 5
          ≤ 2 * ((2 : ℝ) ^ (61 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3) * eta) := by linarith
      have heq : eta ^ 5 = eta ^ 4 * eta := by ring
      have h61 : (2 : ℝ) * ((2 : ℝ) ^ (61 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3) * eta)
          = ((2 : ℝ) ^ (62 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3)) * eta := by
        rw [show (62 : ℕ) = 61 + 1 from rfl, pow_add]
        ring
      rw [heq, h61] at h5
      exact le_of_mul_le_mul_right h5 hepos
    have htarget : eta ^ 4 ≤ ((2 : ℝ) ^ (16 : ℕ) * (delta * eps ^ ((1 : ℝ) / 3))) ^ 4 := by
      have hexp : ((2 : ℝ) ^ (16 : ℕ) * (delta * eps ^ ((1 : ℝ) / 3))) ^ 4
          = (2 : ℝ) ^ (64 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3) := by
        rw [mul_pow, ← pow_mul, mul_pow, ← hc43]
        ring
      rw [hexp]
      have h64 : (2 : ℝ) ^ (62 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3)
          ≤ (2 : ℝ) ^ (64 : ℕ) * delta ^ 4 * eps ^ ((4 : ℝ) / 3) := by
        have hp : (2 : ℝ) ^ (62 : ℕ) ≤ (2 : ℝ) ^ (64 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by norm_num)
        have hnn : (0 : ℝ) ≤ delta ^ 4 * eps ^ ((4 : ℝ) / 3) := by positivity
        nlinarith [hp, hnn]
      linarith [hfour, h64]
    have hfin : eta ≤ (2 : ℝ) ^ (16 : ℕ) * (delta * eps ^ ((1 : ℝ) / 3)) :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) htarget
    calc eta ≤ (2 : ℝ) ^ (16 : ℕ) * (delta * eps ^ ((1 : ℝ) / 3)) := hfin
      _ ≤ (2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3) := by
          have hp : (2 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (17 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by norm_num)
          nlinarith [hp, mul_pos hdpos hc13]

/-- **TR17-094 Theorem 7.17**.  The counter-positive form of Theorem 3.7: a
`(2, ε)`-pseudorandom Boolean `F` of density `δ` with `ε ≥ δ` has
`W^{=2}[F] ≤ 2^17 δ ε^{1/3}`.

The §7.5 assembly.  Equation (20) is Lemma 6.4 at `r = 2, m = 2`, giving
`E_L[F_{≈2}[L]⁴] ≥ η⁵/(2^{10}δ⁴)`; equation (21) is `equation21`, the sum of §7.4's case
bounds; `eq21_err_absorb` folds equation (21)'s error term into its `ε^{4/3}η` summand; and
`theorem717_arith` splits the resulting
`η⁵/(2^{10}δ⁴) ≤ 2^{40}η² + 2^{51}ε^{4/3}η` according to which right-hand term carries half.

Lemma 6.4's own dimension hypothesis `k ≥ 27ℓ⁴ + 2log₂(1/η)` is not implied by the printed
`k ≥ 27ℓ⁴ + 10log₂(1/δ) + 10` — `η ≤ δ`, so `log(1/η) ≥ log(1/δ)`.  It becomes available
only *after* negating the conclusion: `η > 2^{17}δε^{1/3} ≥ δ^{4/3} ≥ δ²` then bounds
`log₂(1/η)` by `2log₂(1/δ)`.  The proof is therefore by contradiction, and the same negation
is what makes `eq21_err_absorb` available.

Corollary 3.4 is taken as the hypothesis `h34` and the dimension hypothesis is `equation21`'s;
see that declaration and `Grassmann/NonExpanding/ERRATA.md` E79 for both deviations. -/
theorem theorem717 {c0 : ℝ}
    (h34 : ∀ (W : Type u) [AddCommGroup W] [Module F2 W] [Fintype W] [DecidableEq W] (m : ℕ),
      10 < m →
      ∀ (G : GrVertex m W → ℝ), (∀ L, G L = 0 ∨ G L = 1) →
      ∀ (Gc : ℕ → GrVertex m W → ℝ), IsLevelFamily m G Gc →
      ∀ delta eps : ℝ, grMu G = delta → 0 < delta →
        (6 * m : ℝ) + 3 * Real.logb 2 (1 / delta) + c0 ≤ (Module.finrank F2 W : ℝ) →
        (9 : ℝ) / 2 * delta ^ ((2 : ℝ) / 3) ≤ eps →
        PseudorandomFun m 1 eps G →
        levelWeight Gc 1 ≤ Real.sqrt (200 * eps) * delta)
    (hc0 : c0 ≤ (ell : ℝ)) (hell : 11 < ell)
    {F : GrVertex ell V → ℝ} (hbool : ∀ L, F L = 0 ∨ F L = 1)
    {Fc : ℕ → GrVertex ell V → ℝ} (hFc : IsLevelFamily ell F Fc)
    {delta eps : ℝ} (hdelta : grMu F = delta) (hdpos : 0 < delta) (hde : delta ≤ eps)
    (hk : 60 * (ell : ℝ) ^ 4 + 10 * Real.logb 2 (1 / delta) + (ell : ℝ)
      ≤ (Module.finrank F2 V : ℝ))
    (hpr : PseudorandomFun ell 2 eps F) :
    levelWeight Fc 2 ≤ (2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3) := by
  classical
  set eta : ℝ := levelWeight Fc 2 with hetadef
  have hspos : (0 : ℝ) < eps := lt_of_lt_of_le hdpos hde
  have hc13 : (0 : ℝ) < eps ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hspos _
  have hbnd : ∀ L, |F L| ≤ 1 := fun L => by
    rcases hbool L with h | h <;> rw [h] <;> norm_num
  have hd1 : delta ≤ 1 := by
    have h : |grMu F| ≤ 1 := abs_avg_le (by norm_num) hbnd
    rw [hdelta] at h
    exact (abs_le.mp h).2
  have hlog0 : 0 ≤ Real.logb 2 (1 / delta) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hdpos]; linarith)
  have hetad : eta ≤ delta := by
    have h := levelWeight_two_le_grMu (V := V) (ell := ell) (by omega) hbool hFc
    rw [hdelta] at h
    exact h
  rcases le_or_gt (2 * eps) 1 with heps1 | hbigeps
  · -- The main case.  Negate the conclusion and contradict equation (20).
    by_contra hcon
    rw [not_le] at hcon
    have hepos : (0 : ℝ) < eta := lt_trans (by positivity) hcon
    -- `η > δ²`, which is what makes Lemma 6.4's dimension hypothesis available.
    have hdsq : delta ^ 2 < eta := by
      have hd13 : (0 : ℝ) < delta ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hdpos _
      have hmono : delta ^ ((1 : ℝ) / 3) ≤ eps ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (le_of_lt hdpos) hde (by norm_num)
      have hd43 : delta ^ (2 : ℝ) ≤ delta ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge hdpos hd1 (by norm_num)
      have hd2 : delta ^ (2 : ℝ) = delta ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast delta 2]
        norm_num
      have hd43' : delta ^ ((4 : ℝ) / 3) = delta * delta ^ ((1 : ℝ) / 3) := by
        rw [show (4 : ℝ) / 3 = 1 + 1 / 3 from by norm_num, Real.rpow_add hdpos,
          Real.rpow_one]
      have hstep : delta * delta ^ ((1 : ℝ) / 3) ≤ delta * eps ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt hdpos)
      have hbig : delta * eps ^ ((1 : ℝ) / 3)
          ≤ (2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3) := by
        have hx : (0 : ℝ) < delta * eps ^ ((1 : ℝ) / 3) := mul_pos hdpos hc13
        have h217 : (1 : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) := by norm_num
        nlinarith [hx, h217]
      rw [← hd2]
      linarith [hd43, hd43' ▸ hstep, hbig, hcon]
    -- Lemma 6.4's dimension hypothesis.
    have hk64 : 27 * (ell : ℝ) ^ 4 + 2 * Real.logb 2 (1 / eta)
        ≤ (Module.finrank F2 V : ℝ) := by
      have hle : (1 : ℝ) / eta ≤ (1 / delta) ^ (2 : ℕ) := by
        rw [div_pow, one_pow, div_le_div_iff₀ hepos (by positivity)]
        nlinarith [hdsq]
      have hlog : Real.logb 2 (1 / eta) ≤ 2 * Real.logb 2 (1 / delta) := by
        have h : Real.logb 2 (1 / eta) ≤ Real.logb 2 ((1 / delta) ^ (2 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        rw [Real.logb_pow] at h
        push_cast at h
        linarith [h]
      have hell0 : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg _
      have hpow0 : (0 : ℝ) ≤ (ell : ℝ) ^ 4 := by positivity
      linarith [hk, hlog, hlog0]
    -- Equation (20).
    have h20 := lemma64 (V := V) (ell := ell) (r := 2) (m := 2) (by omega) (by omega)
      (by omega) hbool hFc hdelta rfl hdpos hepos hk64
    norm_num at h20
    -- Equation (21).
    have h21 := equation21 (V := V) (ell := ell) h34 hc0 hell hbool hFc hdelta hdpos rfl
      hde heps1 hk hpr
    -- The error term, absorbed.
    have hkN : 60 * ell ^ 4 + ell ≤ Module.finrank F2 V := by
      have h : ((60 * ell ^ 4 + ell : ℕ) : ℝ) ≤ (Module.finrank F2 V : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h
    have habs := eq21_err_absorb (ell := ell) (k := Module.finrank F2 V) hell hdpos hde
      hcon hk hkN
    have herr : (2 : ℝ) ^ (50 : ℕ) * ((2 : ℝ) ^ ell) ^ 8 * eq21Err V ell
        ≤ (2 : ℝ) ^ (50 : ℕ) * eps ^ ((4 : ℝ) / 3) * eta := by
      have hE : eq21Err V ell
          = (2 : ℝ) ^ (16 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) := rfl
      rw [hE]
      have h := mul_le_mul_of_nonneg_left habs
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) by positivity)
      linarith [h]
    have hcomb : eta ^ 5 / ((2 : ℝ) ^ (10 : ℕ) * delta ^ 4)
        ≤ (2 : ℝ) ^ (40 : ℕ) * eta ^ 2
          + (2 : ℝ) ^ (51 : ℕ) * eps ^ ((4 : ℝ) / 3) * eta := by
      have hsplit : (2 : ℝ) ^ (51 : ℕ) * eps ^ ((4 : ℝ) / 3) * eta
          = (2 : ℝ) ^ (50 : ℕ) * eps ^ ((4 : ℝ) / 3) * eta
            + (2 : ℝ) ^ (50 : ℕ) * eps ^ ((4 : ℝ) / 3) * eta := by
        rw [show (51 : ℕ) = 50 + 1 from rfl, pow_add]
        ring
      rw [hsplit]
      norm_num at h20 ⊢
      linarith [h20, h21, herr]
    exact absurd (theorem717_arith hdpos hepos hde hcomb) (not_le.mpr hcon)
  · -- `ε > 1/2`: the conclusion is weaker than `η ≤ δ`.
    have hhalf : (1 : ℝ) / 2 ≤ eps := by linarith
    have hcube : (1 : ℝ) / 2 ≤ eps ^ ((1 : ℝ) / 3) := by
      have h1 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 3) ≤ eps ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) hhalf (by norm_num)
      have h2 : ((1 : ℝ) / 2 : ℝ) ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 3) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 / 2 by norm_num)
          (show (1 : ℝ) / 2 ≤ 1 by norm_num) (show (1 : ℝ) / 3 ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h
      linarith
    have hstep : (2 : ℝ) ^ (17 : ℕ) * delta * (1 / 2)
        ≤ (2 : ℝ) ^ (17 : ℕ) * delta * eps ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    norm_num at hstep
    linarith [hetad, hstep, hdpos]

end Level2Main

end Grassmann.NonExpanding
