import UniqueGames.DKKMS.AgreementTest.Assignment
import Grassmann.Counting.Hyperplanes
import Grassmann.Counting.GrCardLower
import UniqueGames.DKKMS.AgreementTest.Hypothesis
import Probability.Tails.Permutation
import UniqueGames.DKKMS.AgreementTest.RandomTable
import Mathlib.Combinatorics.KatonaCircle
import Probability.Average.Lemmas

/-!
# The two counterexamples of DKKMS Sections 3.1–3.2

The main hypothesis of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the 2-to-1
Games Conjecture?*, §3.3, involves both a zoom-*in* `Q` and a zoom-*out* `W` because two natural
weaker speculations are false. This file states both speculations (`Speculation1`,
`Speculation2`), builds both counterexamples, and proves both refutations (`not_speculation1`,
`not_speculation2`).

## The first speculation and the zooming-in example (Section 3.1)

> **Speculation (False).** For every `δ > 0` there exists a `δ' > 0` such that for any
> assignment `F` for `Gr(X,ℓ)`, if `agr(F) > δ` then there exists a global linear function
> `f : X → F₂` such that `F[L] = f|_L` for a `δ'` fraction of the subspaces `L ∈ Gr(X,ℓ)`.

> For each `x ∈ X` let `f_x : X → F₂` be a distinct linear function.  Randomly order the elements
> of `X - {0}`, and for each `L` assign `F[L] = f_x|_L` where `x ∈ L` is the smallest (according
> to this order) element in `L`.

That is `zoomInTable` below.  The order is *data*, carried explicitly as a `Numbering V`;
"random" means averaging over this finite type in the quantitative claim.

## The second speculation and the hyperplane example (Section 3.2)

> **Speculation (False).** For every `δ > 0` there is an integer `q ≥ 0`, a `δ' > 0`
> and a function `α(·) > 0` such that: given `F` with `agr(F) ≥ δ`, for an `α(ℓ)` fraction of
> `q`-dimensional subspaces `Q` there is a global linear `f_Q` with `F[L] = f_Q|_L` for a `δ'`
> fraction of the vertices in `Zoom[Q, X]`.

> Let `W_1,…,W_m` be hyperplanes in general position … `f_i : W_i → {0,1}` linear functions such
> that `f_i` and `f_j` are different on `W_i ∩ W_j` … define `F[L] = (f_i)|_L` if `i` is the only
> index such that `L ⊂ W_i`.  If `L` is not contained in any `W_i`, or it is contained in more
> than one, choose `F[L]` at random.

That is `hyperplaneTable` below, with the "random" table carried as an arbitrary parameter `F₀`.

**The clause `q ≤ ℓ`.** The paper's second speculation leaves it implicit. Without it the
speculation is refuted by a degenerate witness and the §3.2 construction is never needed: taking
`ℓ = 0` and `V` of dimension `0` makes `agr F = 1 ≥ δ` while `Gr(V,q)` is *empty* for `q ≥ 1`, so
`Probability.avg` (which is `0` on an empty index type) is below `α 0`. More generally a zoom-in
`Q` of dimension `q > ℓ` has no `ℓ`-dimensional superspace at all, so `Zoom[Q,X]` is empty and the
inner condition fails for every `Q`, for reasons having nothing to do with the speculation. The
paper's `Zoom[Q,X]` is implicitly nonempty, i.e. `q ≤ ℓ`; with that clause present, `δ ≤ agr F`
already forces `ℓ ≤ dim V` (otherwise `Gr(V,ℓ) = ∅` and `agr F = 0`), so both Grassmannians in
the statement are nonempty and the refutation needs the counting of §3.2.

## Main results

The structural halves of both arguments, the statements that make the test accept and those that
make the intended zoom rescue the speculation:

* `agreeOn_zoomInTable`: two spaces with the same minimal vector always agree, which is why
  `agr` of the zoom-in table is `Ω(1)`;
* `le_ker_of_zoomInTable_eq`: if the zoom-in table agrees with a *global* `g` on `L`, then `L`
  lies inside the kernel of `f_{min L} - g`, i.e. inside a hyperplane unless `g` is that one
  `f_x`. This is the mechanism behind "no global function works";
* `zoomInTable_eq_globalRes`: after zooming in on `z*`, the table *is* `f_{z*}` on every space
  where `z*` is minimal (Section 3.1's rescue);
* `agreeOn_hyperplaneTable` and `hyperplaneTable_eq_globalRes`: the same two facts for the
  hyperplane table, the second being Section 3.2's zoom-*out* rescue: on `Zoom[⊥, W_i]` the table
  is `f_i` wherever `L` meets no other hyperplane;
* `le_ker_of_hyperplaneTable_eq`: the hyperplane analogue of `le_ker_of_zoomInTable_eq`.

The per-index halves of both upper bounds, which use the hyperplane counting of
`Grassmann.Counting.Hyperplanes`:

* `ZoomIn.density_zoomInTable_agree_min_le`: for a fixed `x` with `f_x ≠ g`, the `ℓ`-spaces with
  `minVec ν L = x` on which the table agrees with `g` are at most a `2·2^{-ℓ}` fraction of
  `Gr(X,ℓ)`, because they all lie in the single hyperplane `ker(f_x - g)`;
* `Hyperplane.density_hyperplaneTable_agree_le`: the same for a fixed index `i` with `f_i ≠ g`.

The quantitative constructions `zoomIn_counterexample` and `hyperplane_counterexample`, and the
refutations `not_speculation1` and `not_speculation2`. The refutations use the quantifier order of
the speculations (`δ'`, and in the second one also `α`, are chosen before `ℓ`); see the section
`## The refutations`.

Both tables pass the agreement test with constant probability, while their consistency with a
global function (resp. after zooming in) is `O(2^{-ℓ})` (resp. `O(2^{q-ℓ/2})`).
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators
open Boolean

universe u

/-! ## The two speculations -/

/-- **The first speculation of DKKMS §3.1 (false).** Every table with `δ < agr F` agrees with a
single global linear function on at least a `δ'` fraction of `Gr(V, ℓ)`, where `δ'` depends only
on `δ`. -/
def Speculation1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ δ' : ℝ, 0 < δ' ∧
    ∀ (ell : ℕ) (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
      ∀ F : Assignment ell V, δ < agr F →
        ∃ g : V →ₗ[F2] F2, δ' ≤ globalAgreement F g

open Boolean Grassmann
open Classical in
/-- **The second speculation of DKKMS §3.2 (false).** For every table with `δ ≤ agr F`, at least
an `α ell` fraction of the `q`-dimensional `Q` have a global linear function agreeing with `F` on
a `δ'` fraction of `Zoom[Q, X]`, where `q`, `δ'` and `α` depend only on `δ`. The clause
`q ≤ ell` is explained in the module docstring. -/
def Speculation2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (q : ℕ) (δ' : ℝ) (α : ℕ → ℝ), 0 < δ' ∧ (∀ ell, 0 < α ell) ∧
    ∀ (ell : ℕ), q ≤ ell →
    ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V],
      ∀ F : Assignment ell V, δ ≤ agr F →
        α ell ≤ Probability.avg fun Q : GrVertex q V =>
          if ∃ g : V →ₗ[F2] F2,
              δ' ≤ Probability.avgOn (zoom ell (Q : Submodule F2 V) ⊤) (agreesWith F ⟨⊤, globalRes g ⊤⟩)
            then (1 : ℝ) else 0

namespace ZoomIn
open Probability

/-! ## The random-order calculation

The paper chooses one uniform ordering of all nonzero ambient vectors.  A `Numbering X` is the
finite object carrying such an order: `ν x` is the rank of `x`.  The next theorem is the exact
finite form of the fact that the least member of a nonempty set `S` is uniform on `S`. -/

variable {X : Type*} [Fintype X]

open Classical in
/-- The member of `S` having least rank in the numbering `ν`. -/
def numberedMin (ν : Numbering X) (S : Finset X) (hS : S.Nonempty) : X :=
  ν.symm ((S.image ν).min' (by simpa using hS.image ν))

open Classical in
theorem numberedMin_mem (ν : Numbering X) (S : Finset X) (hS : S.Nonempty) :
    numberedMin ν S hS ∈ S := by
  rw [numberedMin]
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.1
    (Finset.min'_mem (S.image ν) (by simpa using hS.image ν))
  rw [← heq, ν.symm_apply_apply]
  exact hx

open Classical in
theorem numberedMin_rank_le (ν : Numbering X) (S : Finset X) (hS : S.Nonempty)
    {x : X} (hx : x ∈ S) :
    ν (numberedMin ν S hS) ≤ ν x := by
  rw [numberedMin]
  simp only [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)

open Classical in
theorem numberedMin_eq_of_rank_le (ν : Numbering X) (S : Finset X) (hS : S.Nonempty)
    {x : X} (hx : x ∈ S) (hle : ∀ y ∈ S, ν x ≤ ν y) :
    numberedMin ν S hS = x := by
  apply ν.injective
  apply le_antisymm
  · exact numberedMin_rank_le ν S hS hx
  · exact hle _ (numberedMin_mem ν S hS)

/-- Swap the ranks assigned to two ambient elements.  This is the elementary perturbation used
by the shared-permutation concentration step. -/
def swapNumbering [DecidableEq X] (ν : Numbering X) (x y : X) : Numbering X :=
  (Equiv.swap x y).trans ν

open Classical in
/-- Swapping the ranks of two elements outside `S` does not change the least-ranked member of
`S`. -/
theorem numberedMin_swap_of_not_mem [DecidableEq X]
    (ν : Numbering X) (S : Finset X) (hS : S.Nonempty)
    {x y : X} (hx : x ∉ S) (hy : y ∉ S) :
    numberedMin (swapNumbering ν x y) S hS = numberedMin ν S hS := by
  let z := numberedMin ν S hS
  have hzS : z ∈ S := numberedMin_mem ν S hS
  have hzx : z ≠ x := fun h => hx (h ▸ hzS)
  have hzy : z ≠ y := fun h => hy (h ▸ hzS)
  apply numberedMin_eq_of_rank_le _ _ _ hzS
  intro w hw
  have hwx : w ≠ x := fun h => hx (h ▸ hw)
  have hwy : w ≠ y := fun h => hy (h ▸ hw)
  simp only [swapNumbering, Equiv.trans_apply]
  simpa [Equiv.swap_apply_def, hzx, hzy, hwx, hwy] using
    numberedMin_rank_le ν S hS hw

open Boolean
open Classical in
/-- **The random minimum is uniform.** For `T ⊆ S`, exactly a `|T| / |S|` fraction of all
numberings have their least-ranked member of `S` in `T`; the statement is the cleared-denominator
count `#{ν : min ∈ T} · |S| = |T| · #numberings`. -/
theorem card_numbering_min_mem_mul [DecidableEq X]
    (S T : Finset X) (hS : S.Nonempty) (hTS : T ⊆ S) :
    (Finset.univ.filter fun ν : Numbering X => numberedMin ν S hS ∈ T).card * S.card =
      T.card * Fintype.card (Numbering X) := by
  let fiber : X → Finset (Numbering X) :=
    fun x => Finset.univ.filter fun ν => numberedMin ν S hS = x
  have hfiber_eq : ∀ x ∈ S, ∀ y ∈ S, (fiber x).card = (fiber y).card := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    let swapNumbering : Numbering X → Numbering X := fun ν => (Equiv.swap x y).trans ν
    have hswap_mem : ∀ z ∈ S, Equiv.swap x y z ∈ S := by
      intro z hz
      simp only [Equiv.swap_apply_def]
      split_ifs
      · exact hy
      · exact hx
      · exact hz
    refine Finset.card_bij' (fun ν _ => swapNumbering ν) (fun ν _ => swapNumbering ν)
      ?_ ?_ ?_ ?_
    · intro ν hν
      rw [Finset.mem_filter] at hν ⊢
      refine ⟨Finset.mem_univ _, numberedMin_eq_of_rank_le _ _ _ hy ?_⟩
      intro z hz
      simp only [swapNumbering, Equiv.trans_apply]
      have hmin := numberedMin_rank_le ν S hS (hswap_mem z hz)
      rw [hν.2] at hmin
      simpa [Equiv.swap_apply_def, hxy] using hmin
    · intro ν hν
      rw [Finset.mem_filter] at hν ⊢
      refine ⟨Finset.mem_univ _, numberedMin_eq_of_rank_le _ _ _ hx ?_⟩
      intro z hz
      simp only [swapNumbering, Equiv.trans_apply]
      have hmin := numberedMin_rank_le ν S hS (hswap_mem z hz)
      rw [hν.2] at hmin
      simpa [Equiv.swap_apply_def, hxy] using hmin
    · intro ν _
      apply Equiv.ext
      intro z
      simp [swapNumbering]
    · intro ν _
      apply Equiv.ext
      intro z
      simp [swapNumbering]
  let x0 := hS.choose
  have hx0 : x0 ∈ S := hS.choose_spec
  have htotal : Fintype.card (Numbering X) = S.card * (fiber x0).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun ν : Numbering X => numberedMin ν S hS)
      (t := S) (fun ν _ => numberedMin_mem ν S hS)]
    change (∑ x ∈ S, (fiber x).card) = _
    rw [Finset.sum_congr rfl fun x hx => hfiber_eq x hx x0 hx0, Finset.sum_const]
    simp
  have hevent :
      (Finset.univ.filter fun ν : Numbering X => numberedMin ν S hS ∈ T).card =
        T.card * (fiber x0).card := by
    let event := Finset.univ.filter fun ν : Numbering X => numberedMin ν S hS ∈ T
    have hpartition : event.card =
        ∑ x ∈ T, (event.filter fun ν => numberedMin ν S hS = x).card :=
      Finset.card_eq_sum_card_fiberwise
        (f := fun ν : Numbering X => numberedMin ν S hS)
        (t := T) (fun ν hν => (Finset.mem_filter.1 hν).2)
    rw [show (Finset.univ.filter fun ν : Numbering X => numberedMin ν S hS ∈ T) = event
      from rfl, hpartition]
    have hcard : ∀ x ∈ T,
        (event.filter fun ν => numberedMin ν S hS = x).card = (fiber x).card := by
      intro x hx
      congr 1
      ext ν
      simp only [event, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_iff_right_of_imp fun h => h ▸ hx
    rw [Finset.sum_congr rfl fun x hx =>
      (hcard x hx).trans (hfiber_eq x (hTS hx) x0 hx0), Finset.sum_const]
    simp
  rw [hevent, htotal]
  ring

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
variable {ell : ℕ}

/-! ## Section 3.1: the zooming-in counterexample -/

open Boolean Grassmann
open Classical in
/-- The nonzero vectors of a subspace, as a `Finset`. -/
def nonzeroVecs (W : Submodule F2 V) : Finset V :=
  (Finset.univ.filter fun v => v ∈ W).erase 0

theorem mem_nonzeroVecs {W : Submodule F2 V} {v : V} :
    v ∈ nonzeroVecs W ↔ v ≠ 0 ∧ v ∈ W := by
  classical
  rw [nonzeroVecs, Finset.mem_erase, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_univ _, h.2⟩⟩

/-- A `d`-dimensional binary subspace has `2^d - 1` nonzero vectors. -/
theorem card_nonzeroVecs (W : Submodule F2 V) :
    (nonzeroVecs W).card = 2 ^ Module.finrank F2 W - 1 := by
  classical
  rw [nonzeroVecs]
  have hmem : (0 : V) ∈ Finset.univ.filter fun v : V => v ∈ W := by simp
  rw [Finset.card_erase_of_mem hmem]
  congr 1
  have hc : Fintype.card {v : V // v ∈ W} =
      (Finset.univ.filter fun v : V => v ∈ W).card :=
    Fintype.card_of_subtype (p := fun v : V => v ∈ W) _ (fun x => by simp)
  rw [← hc, ← Nat.card_eq_fintype_card (α := {v : V // v ∈ W}), card_submodule_eq W]

/-- An `ℓ`-space with `ℓ ≥ 1` has a nonzero vector. -/
theorem nonzeroVecs_nonempty [Module.Finite F2 V] {L : GrVertex ell V} (hell : 1 ≤ ell) :
    (nonzeroVecs (L : Submodule F2 V)).Nonempty := by
  classical
  have hne : (L : Submodule F2 V) ≠ ⊥ := by
    intro hbot
    have : Module.finrank F2 (L : Submodule F2 V) = 0 := by rw [hbot]; simp
    rw [L.2] at this
    omega
  obtain ⟨v, hvL, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
  exact ⟨v, mem_nonzeroVecs.2 ⟨hv0, hvL⟩⟩

open Boolean Grassmann
open Classical in
/-- The smallest nonzero vector of `L` in the explicit ambient numbering — the paper's
"smallest element in `L`".  The junk value `0` is returned when `L = {0}`, which happens only
for `ℓ = 0`.  Keeping the numbering explicit is essential: Section 3.1 averages over it. -/
def minVec (ν : Numbering V) (L : GrVertex ell V) : V :=
  if h : (nonzeroVecs (L : Submodule F2 V)).Nonempty then
    numberedMin ν (nonzeroVecs (L : Submodule F2 V)) h
  else 0

theorem minVec_eq_numberedMin [Module.Finite F2 V] (ν : Numbering V)
    (L : GrVertex ell V) (hell : 1 ≤ ell) :
    minVec ν L =
      numberedMin ν (nonzeroVecs (L : Submodule F2 V)) (nonzeroVecs_nonempty hell) := by
  rw [minVec]
  simp only [dite_eq_left (nonzeroVecs_nonempty hell)]

theorem minVec_swap_of_not_mem [Module.Finite F2 V] (ν : Numbering V)
    (L : GrVertex ell V) (hell : 1 ≤ ell) {x y : V}
    (hx : x ∉ nonzeroVecs (L : Submodule F2 V))
    (hy : y ∉ nonzeroVecs (L : Submodule F2 V)) :
    minVec (swapNumbering ν x y) L = minVec ν L := by
  rw [minVec_eq_numberedMin _ L hell, minVec_eq_numberedMin _ L hell]
  exact numberedMin_swap_of_not_mem _ _ _ hx hy

/-- **The zoom-in counterexample table.**  `F[L] = f_x|_L` where `x` is the smallest nonzero
vector of `L`. -/
def zoomInTable (ν : Numbering V) (f : V → (V →ₗ[F2] F2)) : Assignment ell V :=
  fun L => globalRes (f (minVec ν L)) (L : Submodule F2 V)

theorem zoomInTable_swap_eq_of_inf_span_eq_bot [Module.Finite F2 V]
    (ν : Numbering V) (f : V → (V →ₗ[F2] F2)) (hell : 1 ≤ ell)
    (L : GrVertex ell V) (x y : V)
    (hdisj : (L : Submodule F2 V) ⊓ Submodule.span F2 {x, y} = ⊥) :
    zoomInTable (swapNumbering ν x y) f L = zoomInTable ν f L := by
  have hx : x ∉ nonzeroVecs (L : Submodule F2 V) := by
    intro hx
    have hxbot : x ∈ (⊥ : Submodule F2 V) := by
      rw [← hdisj]
      exact ⟨(mem_nonzeroVecs.1 hx).2, Submodule.subset_span (by simp)⟩
    exact (mem_nonzeroVecs.1 hx).1 (by simpa using hxbot)
  have hy : y ∉ nonzeroVecs (L : Submodule F2 V) := by
    intro hy
    have hybot : y ∈ (⊥ : Submodule F2 V) := by
      rw [← hdisj]
      exact ⟨(mem_nonzeroVecs.1 hy).2, Submodule.subset_span (by simp)⟩
    exact (mem_nonzeroVecs.1 hy).1 (by simpa using hybot)
  rw [zoomInTable, minVec_swap_of_not_mem ν L hell hx hy]
  rfl

/-- Unfolding: on a space whose minimal vector is `z`, the table is `f_z` restricted. -/
theorem zoomInTable_eq_globalRes (ν : Numbering V) (f : V → (V →ₗ[F2] F2))
    {L : GrVertex ell V} {z : V} (h : minVec ν L = z) :
    zoomInTable ν f L = globalRes (f z) (L : Submodule F2 V) := by
  rw [zoomInTable, h]

/-- **The test accepts on a matching pair.**  Two `ℓ`-spaces with the same minimal vector carry
restrictions of the *same* global function, so they agree on every common subspace.

This is the mechanism behind the paper's "`agr(F) ≥ Ω(1)`": with constant probability the minimal
vector of `L'` stays minimal in both `L₁` and `L₂`. -/
theorem agreeOn_zoomInTable (ν : Numbering V) (f : V → (V →ₗ[F2] F2)) {Lp : Submodule F2 V}
    {L₁ L₂ : GrVertex ell V} (h₁ : Lp ≤ (L₁ : Submodule F2 V)) (h₂ : Lp ≤ (L₂ : Submodule F2 V))
    (hmin : minVec ν L₁ = minVec ν L₂) :
    agreeOn (zoomInTable ν f) Lp L₁ L₂ = 1 := by
  rw [agreeOn_eq_one_iff _ h₁ h₂]
  show resLE h₁ (globalRes (f (minVec ν L₁)) _) =
    resLE h₂ (globalRes (f (minVec ν L₂)) _)
  rw [resLE_globalRes, resLE_globalRes, hmin]

/-- **The accepting random-order event of Section 3.1.**  If the least-ranked vector in the
complete nonzero union `L₁ ∪ L₂` belongs to their common subspace `L'`, then it is the least
vector of each `Lᵢ`; consequently the zoom-in table accepts this test pair. -/
theorem agreeOn_zoomInTable_of_union_min_mem [Module.Finite F2 V] (ν : Numbering V)
    (f : V → (V →ₗ[F2] F2)) (hell : 1 ≤ ell) {Lp : Submodule F2 V}
    {L₁ L₂ : GrVertex ell V} (h₁ : Lp ≤ (L₁ : Submodule F2 V))
    (h₂ : Lp ≤ (L₂ : Submodule F2 V))
    (hS : (nonzeroVecs (L₁ : Submodule F2 V) ∪
      nonzeroVecs (L₂ : Submodule F2 V)).Nonempty)
    (hx : numberedMin ν
      (nonzeroVecs (L₁ : Submodule F2 V) ∪ nonzeroVecs (L₂ : Submodule F2 V)) hS ∈
        nonzeroVecs Lp) :
    agreeOn (zoomInTable ν f) Lp L₁ L₂ = 1 := by
  let x := numberedMin ν
    (nonzeroVecs (L₁ : Submodule F2 V) ∪ nonzeroVecs (L₂ : Submodule F2 V)) hS
  have hx1 : x ∈ nonzeroVecs (L₁ : Submodule F2 V) := by
    rw [mem_nonzeroVecs] at hx ⊢
    exact ⟨hx.1, h₁ hx.2⟩
  have hx2 : x ∈ nonzeroVecs (L₂ : Submodule F2 V) := by
    rw [mem_nonzeroVecs] at hx ⊢
    exact ⟨hx.1, h₂ hx.2⟩
  have hxrank : ∀ y ∈
      nonzeroVecs (L₁ : Submodule F2 V) ∪ nonzeroVecs (L₂ : Submodule F2 V),
      ν x ≤ ν y := by
    intro y hy
    exact numberedMin_rank_le ν _ hS hy
  apply agreeOn_zoomInTable ν f h₁ h₂
  rw [minVec_eq_numberedMin ν L₁ hell, minVec_eq_numberedMin ν L₂ hell,
    numberedMin_eq_of_rank_le ν _ _ hx1
      (fun y hy => hxrank y (Finset.mem_union_left _ hy)),
    numberedMin_eq_of_rank_le ν _ _ hx2
      (fun y hy => hxrank y (Finset.mem_union_right _ hy))]

/-- Averaged over all ambient numberings, the accepting event above has probability at least
`|L' - {0}| / |(L₁ ∪ L₂) - {0}|`.  This is the fixed-test-tuple completeness estimate that is
summed in the `agr` half of `zoomIn_counterexample`. -/
theorem card_numberings_agreeOn_zoomInTable_mul [Module.Finite F2 V]
    (f : V → (V →ₗ[F2] F2)) (hell : 1 ≤ ell) {Lp : Submodule F2 V}
    {L₁ L₂ : GrVertex ell V} (h₁ : Lp ≤ (L₁ : Submodule F2 V))
    (h₂ : Lp ≤ (L₂ : Submodule F2 V))
    (hS : (nonzeroVecs (L₁ : Submodule F2 V) ∪
      nonzeroVecs (L₂ : Submodule F2 V)).Nonempty) :
    (nonzeroVecs Lp).card * Fintype.card (Numbering V) ≤
      (Finset.univ.filter fun ν : Numbering V =>
        agreeOn (zoomInTable ν f) Lp L₁ L₂ = 1).card *
          (nonzeroVecs (L₁ : Submodule F2 V) ∪
            nonzeroVecs (L₂ : Submodule F2 V)).card := by
  let S := nonzeroVecs (L₁ : Submodule F2 V) ∪ nonzeroVecs (L₂ : Submodule F2 V)
  let T := nonzeroVecs Lp
  have hTS : T ⊆ S := by
    intro x hx
    simp only [T, mem_nonzeroVecs] at hx
    change x ∈ nonzeroVecs (L₁ : Submodule F2 V) ∪ nonzeroVecs (L₂ : Submodule F2 V)
    rw [Finset.mem_union]
    exact Or.inl (mem_nonzeroVecs.2 ⟨hx.1, h₁ hx.2⟩)
  have hsub :
      (Finset.univ.filter fun ν : Numbering V => numberedMin ν S hS ∈ T) ⊆
        Finset.univ.filter fun ν : Numbering V =>
          agreeOn (zoomInTable ν f) Lp L₁ L₂ = 1 := by
    intro ν hν
    rw [Finset.mem_filter] at hν ⊢
    exact ⟨Finset.mem_univ _,
      agreeOn_zoomInTable_of_union_min_mem ν f hell h₁ h₂ hS hν.2⟩
  calc T.card * Fintype.card (Numbering V)
      = (Finset.univ.filter fun ν : Numbering V => numberedMin ν S hS ∈ T).card * S.card :=
        (card_numbering_min_mem_mul S T hS hTS).symm
    _ ≤ (Finset.univ.filter fun ν : Numbering V =>
          agreeOn (zoomInTable ν f) Lp L₁ L₂ = 1).card * S.card :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)

/-- **Constant completeness for a fixed Grassmann test tuple.** When `dim L' = ℓ - 1` and
`L' ≤ L₁,L₂`, at least one eighth of all ambient numberings make the zoom-in table accept.
The paper's ratio is about `1/3`; the uniform `1/8` bound suffices for the `1/1000` bound of
`zoomIn_counterexample` and does not require distinguishing whether `L₁ = L₂`. -/
theorem card_numberings_le_eight_mul_agreeOn_zoomInTable [Module.Finite F2 V]
    (f : V → (V →ₗ[F2] F2)) (hell : 2 ≤ ell) (Lp : GrVertex (ell - 1) V)
    {L₁ L₂ : GrVertex ell V} (h₁ : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V))
    (h₂ : (Lp : Submodule F2 V) ≤ (L₂ : Submodule F2 V)) :
    Fintype.card (Numbering V) ≤ 8 *
      (Finset.univ.filter fun ν : Numbering V =>
        agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1).card := by
  let S := nonzeroVecs (L₁ : Submodule F2 V) ∪ nonzeroVecs (L₂ : Submodule F2 V)
  let T := nonzeroVecs (Lp : Submodule F2 V)
  have hL1 : (nonzeroVecs (L₁ : Submodule F2 V)).Nonempty :=
    nonzeroVecs_nonempty (by omega)
  have hS : S.Nonempty := hL1.mono Finset.subset_union_left
  have hbase := card_numberings_agreeOn_zoomInTable_mul f (by omega) h₁ h₂ hS
  have hTcard : T.card = 2 ^ (ell - 1) - 1 := by
    simp only [T]
    rw [card_nonzeroVecs, Lp.2]
  have hL1card : (nonzeroVecs (L₁ : Submodule F2 V)).card = 2 ^ ell - 1 := by
    rw [card_nonzeroVecs, L₁.2]
  have hL2card : (nonzeroVecs (L₂ : Submodule F2 V)).card = 2 ^ ell - 1 := by
    rw [card_nonzeroVecs, L₂.2]
  have hScard : S.card ≤ 2 * (2 ^ ell - 1) := by
    calc S.card ≤ (nonzeroVecs (L₁ : Submodule F2 V)).card +
          (nonzeroVecs (L₂ : Submodule F2 V)).card := Finset.card_union_le _ _
      _ = 2 * (2 ^ ell - 1) := by rw [hL1card, hL2card]; omega
  have hpow : 2 ^ ell = 2 * 2 ^ (ell - 1) := by
    conv_lhs => rw [show ell = (ell - 1) + 1 by omega, pow_succ]
    ring
  have hp : 2 ≤ 2 ^ (ell - 1) := by
    show 2 ^ 1 ≤ 2 ^ (ell - 1)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hratio : S.card ≤ 8 * T.card := by
    rw [hTcard]
    apply hScard.trans
    rw [hpow]
    omega
  have hmul : T.card * Fintype.card (Numbering V) ≤
      T.card * (8 * (Finset.univ.filter fun ν : Numbering V =>
        agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1).card) := by
    calc T.card * Fintype.card (Numbering V)
        ≤ (Finset.univ.filter fun ν : Numbering V =>
            agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1).card * S.card := hbase
      _ ≤ (Finset.univ.filter fun ν : Numbering V =>
            agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1).card *
          (8 * T.card) := Nat.mul_le_mul_left _ hratio
      _ = T.card * (8 * (Finset.univ.filter fun ν : Numbering V =>
            agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by rw [hTcard]; omega)

open Boolean Grassmann
open Classical in
/-- The real-valued fixed-tuple form of the preceding count: the acceptance probability over a
uniform ambient numbering is at least `1/8`. -/
theorem one_eighth_le_avg_agreeOn_zoomInTable [Module.Finite F2 V]
    (f : V → (V →ₗ[F2] F2)) (hell : 2 ≤ ell) (Lp : GrVertex (ell - 1) V)
    {L₁ L₂ : GrVertex ell V} (h₁ : (Lp : Submodule F2 V) ≤ (L₁ : Submodule F2 V))
    (h₂ : (Lp : Submodule F2 V) ≤ (L₂ : Submodule F2 V)) :
    (1 : ℝ) / 8 ≤ Probability.avg fun ν : Numbering V =>
      agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ := by
  have hc := card_numberings_le_eight_mul_agreeOn_zoomInTable f hell Lp h₁ h₂
  let hnum : Nonempty (Numbering V) := ⟨Fintype.equivFin V⟩
  have hNpos : (0 : ℝ) < Fintype.card (Numbering V) := by
    exact_mod_cast @Fintype.card_pos (Numbering V) _ hnum
  have hsum : (∑ ν : Numbering V,
      agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂) =
      ((Finset.univ.filter fun ν : Numbering V =>
        agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1).card : ℝ) := by
    calc
      _ = ∑ ν : Numbering V,
          if agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1
          then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro ν _
            unfold agreeOn
            rw [dite_eq_left ⟨h₁, h₂⟩]
            split <;> simp_all
      _ = _ := Finset.sum_boole _ _
  have hcR : (Fintype.card (Numbering V) : ℝ) ≤ 8 *
      ((Finset.univ.filter fun ν : Numbering V =>
        agreeOn (zoomInTable ν f) (Lp : Submodule F2 V) L₁ L₂ = 1).card : ℝ) := by
    exact_mod_cast hc
  rw [Probability.avg, hsum, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hNpos]
  nlinarith

open Boolean Grassmann
open Classical in
/-- **The completeness half, before fixing the order.** Averaging the zoom-in table's agreement
probability over a uniform ambient numbering gives at least `1/8`. The proof commutes the
numbering average inside the averages over `(L', L₁, L₂)` defining `agr`, then applies
`one_eighth_le_avg_agreeOn_zoomInTable` to each tuple. -/
theorem one_eighth_le_avg_agr_zoomInTable [Module.Finite F2 V]
    (f : V → (V →ₗ[F2] F2)) (hell : 2 ≤ ell)
    (hellV : ell ≤ Module.finrank F2 V) :
    (1 : ℝ) / 8 ≤ Probability.avg fun ν : Numbering V =>
      agr (zoomInTable (ell := ell) ν f) := by
  let hnum : Nonempty (Numbering V) := ⟨Fintype.equivFin V⟩
  let hLp : Nonempty (GrVertex (ell - 1) V) :=
    grVertex_nonempty (by omega)
  have hcomm : ∀ {α : Type u} [DecidableEq α] (s : Finset α)
      (g : Numbering V → α → ℝ),
      Probability.avg (fun ν => Probability.avgOn s (g ν)) =
        Probability.avgOn s fun x => Probability.avg fun ν => g ν x := by
    intro α _ s g
    by_cases hc : s.card = 0
    · simp only [Probability.avgOn, dite_eq_left hc]
      rw [Probability.avg]
      simp
    · simp only [Probability.avgOn, dite_eq_right hc, Probability.avg, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      simp_rw [← Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro ν _
      ring
  have hfubini :
      Probability.avg (fun ν : Numbering V => agr (zoomInTable (ell := ell) ν f)) =
        Probability.avg fun Lp : GrVertex (ell - 1) V =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₂ =>
              Probability.avg fun ν : Numbering V =>
                agreeOn (zoomInTable (ell := ell) ν f)
                  (Lp : Submodule F2 V) L₁ L₂ := by
    simp only [agr, agrT]
    rw [Probability.avg_avg_comm]
    apply congrArg Probability.avg
    funext Lp
    let Z := zoom ell (Lp : Submodule F2 V) ⊤
    calc
      Probability.avg (fun ν : Numbering V =>
          Probability.avgOn Z fun L₁ => Probability.avgOn Z fun L₂ =>
            agreeOn (zoomInTable (ell := ell) ν f) (Lp : Submodule F2 V) L₁ L₂)
        = Probability.avgOn Z fun L₁ => Probability.avg (fun ν : Numbering V =>
            Probability.avgOn Z fun L₂ =>
              agreeOn (zoomInTable (ell := ell) ν f)
                (Lp : Submodule F2 V) L₁ L₂) := hcomm Z _
      _ = Probability.avgOn Z fun L₁ => Probability.avgOn Z fun L₂ =>
          Probability.avg fun ν : Numbering V =>
            agreeOn (zoomInTable (ell := ell) ν f) (Lp : Submodule F2 V) L₁ L₂ := by
          apply congrArg (Probability.avgOn Z)
          funext L₁
          exact hcomm Z _
  rw [hfubini]
  rw [← Probability.avg_const (α := GrVertex (ell - 1) V) ((1 : ℝ) / 8)]
  apply Probability.avg_le_avg
  intro Lp
  have hZ : (zoom ell (Lp : Submodule F2 V) ⊤).Nonempty :=
    zoom_nonempty le_top (by rw [Lp.2]; omega) (by simpa using hellV)
  apply Probability.avgOn_ge_of_forall_ge _ hZ
  intro L₁ hL₁
  apply Probability.avgOn_ge_of_forall_ge _ hZ
  intro L₂ hL₂
  exact one_eighth_le_avg_agreeOn_zoomInTable f hell Lp
    (mem_zoom.1 hL₁).1 (mem_zoom.1 hL₂).1

open Boolean Grassmann
open Classical in
/-- **A positive fraction of orders have constant completeness.** At least a `1/16` fraction
of all ambient numberings give `agr > 1/1000`. The proof of `zoomIn_counterexample` intersects
this set of numberings with the set on which the soundness bounds hold. -/
theorem card_good_numberings_zoomInTable [Module.Finite F2 V]
    (f : V → (V →ₗ[F2] F2)) (hell : 2 ≤ ell)
    (hellV : ell ≤ Module.finrank F2 V) :
    Fintype.card (Numbering V) ≤ 16 *
      (Finset.univ.filter fun ν : Numbering V =>
        (1 : ℝ) / 1000 < agr (zoomInTable (ell := ell) ν f)).card := by
  let a : Numbering V → ℝ := fun ν => agr (zoomInTable (ell := ell) ν f)
  let H := Finset.univ.filter fun ν : Numbering V => (1 : ℝ) / 16 ≤ a ν
  have havg : (1 : ℝ) / 8 ≤ Probability.avg a :=
    one_eighth_le_avg_agr_zoomInTable f hell hellV
  let hnum : Nonempty (Numbering V) := ⟨Fintype.equivFin V⟩
  let hLp : Nonempty (GrVertex (ell - 1) V) := grVertex_nonempty (by omega)
  have havgOn_le_one : ∀ {α : Type u} [DecidableEq α] (s : Finset α)
      (g : α → ℝ), (∀ x ∈ s, g x ≤ 1) → Probability.avgOn s g ≤ 1 := by
    intro α _ s g hg
    by_cases hs : s.card = 0
    · simp [Probability.avgOn, hs]
    · have hpos : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
      rw [Probability.avgOn, dite_eq_right hs, div_le_iff₀ hpos]
      calc ∑ x ∈ s, g x ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum hg
        _ = (s.card : ℝ) := by simp
        _ = 1 * (s.card : ℝ) := by ring
  have ha1 : ∀ ν, a ν ≤ 1 := by
    intro ν
    simp only [a, agr, agrT]
    calc
      Probability.avg (fun Lp : GrVertex (ell - 1) V =>
          Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₁ =>
            Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₂ =>
              agreeOn (zoomInTable (ell := ell) ν f)
                (Lp : Submodule F2 V) L₁ L₂)
        ≤ Probability.avg (fun _ : GrVertex (ell - 1) V => (1 : ℝ)) :=
          Probability.avg_le_avg fun Lp => by
            apply havgOn_le_one
            intro L₁ _
            apply havgOn_le_one
            intro L₂ _
            exact agreeOn_le_one _ _ _ _
      _ = 1 := Probability.avg_const 1
  have hNpos : (0 : ℝ) < Fintype.card (Numbering V) := by
    exact_mod_cast @Fintype.card_pos (Numbering V) _ hnum
  have havgsum : (Fintype.card (Numbering V) : ℝ) / 8 ≤ ∑ ν : Numbering V, a ν := by
    rw [Probability.avg] at havg
    have := (le_div_iff₀ hNpos).1 havg
    nlinarith
  have hhigh : (∑ ν ∈ H, a ν) ≤ (H.card : ℝ) := by
    calc
      _ ≤ ∑ _ν ∈ H, (1 : ℝ) := Finset.sum_le_sum fun ν _ => ha1 ν
      _ = (H.card : ℝ) := by simp
  have hlow :
      (∑ ν ∈ Finset.univ.filter fun ν : Numbering V => ¬ (1 : ℝ) / 16 ≤ a ν, a ν)
        ≤ (Fintype.card (Numbering V) : ℝ) / 16 := by
    calc
      _ ≤ ∑ _ν ∈ Finset.univ.filter
          (fun ν : Numbering V => ¬ (1 : ℝ) / 16 ≤ a ν), ((1 : ℝ) / 16) :=
        Finset.sum_le_sum fun ν hν => le_of_not_ge (Finset.mem_filter.1 hν).2
      _ = ((Finset.univ.filter fun ν : Numbering V =>
          ¬ (1 : ℝ) / 16 ≤ a ν).card : ℝ) / 16 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Fintype.card (Numbering V) : ℝ) / 16 := by
        gcongr
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hpart : (∑ ν : Numbering V, a ν) =
      (∑ ν ∈ H, a ν) +
        ∑ ν ∈ Finset.univ.filter
          (fun ν : Numbering V => ¬ (1 : ℝ) / 16 ≤ a ν), a ν := by
    symm
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ν : Numbering V => (1 : ℝ) / 16 ≤ a ν) a
  have hH : (Fintype.card (Numbering V) : ℝ) / 16 ≤ (H.card : ℝ) := by
    rw [hpart] at havgsum
    linarith
  have hHG : H ⊆ Finset.univ.filter fun ν : Numbering V =>
      (1 : ℝ) / 1000 < agr (zoomInTable (ell := ell) ν f) := by
    intro ν hν
    rw [Finset.mem_filter] at hν ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    change (1 : ℝ) / 1000 < a ν
    linarith [hν.2]
  have hcard := Finset.card_le_card hHG
  have hN16 : Fintype.card (Numbering V) ≤ 16 * H.card := by
    exact_mod_cast (show (Fintype.card (Numbering V) : ℝ) ≤ 16 * H.card by linarith)
  exact hN16.trans (Nat.mul_le_mul_left 16 hcard)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Boolean
open Classical in
/-- The standard coordinate pairing is nondegenerate: a vector is determined by its dot products
with the coordinate vectors.  This supplies the injective family required by Section 3.1. -/
theorem dotFun_injective :
    Function.Injective (ThreeLin.dotFun : (ι → F2) → ((ι → F2) →ₗ[F2] F2)) := by
  intro x y h
  funext i
  have hi := LinearMap.congr_fun h (Pi.single i 1)
  simpa [ThreeLin.dotFun_apply, Pi.single_apply] using hi

open Boolean
open Classical in
/-- Every functional on a finite coordinate space is represented by the coordinate pairing. -/
theorem exists_dotFun_eq_zoomIn (g : (ι → F2) →ₗ[F2] F2) :
    ∃ x : ι → F2, ThreeLin.dotFun x = g := by
  refine ⟨fun i => g (Pi.single i 1), LinearMap.ext fun v => ?_⟩
  rw [ThreeLin.dotFun_apply]
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : F2) := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_apply, ite_eq_right (Ne.symm hij), smul_zero]
    · intro hcon
      exact absurd (Finset.mem_univ j) hcon
  calc
    ∑ i : ι, g (Pi.single i 1) * v i =
        ∑ i : ι, g (v i • Pi.single i (1 : F2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = g (∑ i : ι, v i • Pi.single i (1 : F2)) := (map_sum g _ _).symm
    _ = g v := by rw [← hv]

open Boolean
open Classical in
theorem dotFun_ne_zero {x : ι → F2} (hx : x ≠ 0) : ThreeLin.dotFun x ≠ 0 := by
  intro h
  apply hx
  apply dotFun_injective
  rw [h]
  ext z
  simp [ThreeLin.dotFun_apply]

/-- The coordinate dot product, restricted in both arguments to `L`.  Its kernel is the radical
of the pairing on `L`; this is the fiber size that remains after conditioning the random-order
construction on one Grassmann vertex. -/
def dotRestriction (L : Submodule F2 (ι → F2)) :
    L →ₗ[F2] (L →ₗ[F2] F2) where
  toFun x := globalRes (ThreeLin.dotFun (x : ι → F2)) L
  map_add' x y := by
    ext z
    simp [globalRes_apply, ThreeLin.dotFun_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext z
    simp [globalRes_apply, ThreeLin.dotFun_apply, Finset.mul_sum, mul_assoc]

open Boolean
open Classical in
/-- For a fixed `L` and global function `g`, the vectors whose dot-product restrictions equal
`g|_L` form either the empty set or one affine fiber of `dotRestriction L`.  Hence their number
is at most the size of the radical.  This is the fixed-`L` fiber step in Section 3.1's soundness
count. -/
theorem card_dotRestriction_fiber_le (L : Submodule F2 (ι → F2))
    (g : (ι → F2) →ₗ[F2] F2) :
    Nat.card {x : L // dotRestriction L x = globalRes g L} ≤
      Nat.card (LinearMap.ker (dotRestriction L)) := by
  by_cases h : ∃ x : L, dotRestriction L x = globalRes g L
  · obtain ⟨x, hx⟩ := h
    have hrange : globalRes g L ∈ LinearMap.range (dotRestriction L) := ⟨x, hx⟩
    exact le_of_eq (DKKMS.card_fiber_eq_card_ker (dotRestriction L) hrange)
  · have hempty : IsEmpty {x : L // dotRestriction L x = globalRes g L} :=
      ⟨fun x => (h ⟨x, x.2⟩).elim⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
    exact Nat.zero_le _

open Grassmann Boolean
open Classical in
/-- The nonzero vectors of `L` whose dot-product restriction equals `g|_L` form a subset of the
preceding affine fiber, so their number is at most the size of the radical of the dot product on
`L`. -/
theorem card_dotRestriction_candidates_le {ell : ℕ} (L : GrVertex ell (ι → F2))
    (g : (ι → F2) →ₗ[F2] F2) :
    ((nonzeroVecs (L : Submodule F2 (ι → F2))).filter fun x =>
      globalRes (ThreeLin.dotFun x) (L : Submodule F2 (ι → F2)) =
        globalRes g (L : Submodule F2 (ι → F2))).card ≤
      Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) := by
  let C := (nonzeroVecs (L : Submodule F2 (ι → F2))).filter fun x =>
    globalRes (ThreeLin.dotFun x) (L : Submodule F2 (ι → F2)) =
      globalRes g (L : Submodule F2 (ι → F2))
  let fiber := {x : (L : Submodule F2 (ι → F2)) //
    dotRestriction (L : Submodule F2 (ι → F2)) x =
      globalRes g (L : Submodule F2 (ι → F2))}
  let toFiber : ↥C → fiber := fun x => ⟨⟨x, (mem_nonzeroVecs.1
    (Finset.mem_filter.1 x.2).1).2⟩, by
      change globalRes (ThreeLin.dotFun (x : ι → F2)) _ = globalRes g _
      exact (Finset.mem_filter.1 x.2).2⟩
  have hinj : Function.Injective toFiber := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : fiber => (z.1 : ι → F2)) hxy
  calc
    C.card = Fintype.card ↥C := (Fintype.card_coe C).symm
    _ ≤ Fintype.card fiber := Fintype.card_le_of_injective toFiber hinj
    _ = Nat.card fiber := (Nat.card_eq_fintype_card (α := fiber)).symm
    _ ≤ _ := card_dotRestriction_fiber_le (L : Submodule F2 (ι → F2)) g

open Grassmann Boolean
open Classical in
/-- Conditioning on one `L`, uniformity of the minimum turns the zoom-in agreement count into
the candidate-fiber count.  Clearing the `2^ell - 1` denominator gives the form needed before
commuting the numbering and Grassmann averages. -/
theorem card_numberings_zoomInTable_dotFun_eq_mul {ell : ℕ} (hell : 1 ≤ ell)
    (L : GrVertex ell (ι → F2)) (g : (ι → F2) →ₗ[F2] F2) :
    (Finset.univ.filter fun ν : Numbering (ι → F2) =>
      zoomInTable ν (fun x => ThreeLin.dotFun x) L =
        globalRes g (L : Submodule F2 (ι → F2))).card * (2 ^ ell - 1) ≤
      Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) *
        Fintype.card (Numbering (ι → F2)) := by
  let S := nonzeroVecs (L : Submodule F2 (ι → F2))
  let T := S.filter fun x =>
    globalRes (ThreeLin.dotFun x) (L : Submodule F2 (ι → F2)) =
      globalRes g (L : Submodule F2 (ι → F2))
  have hS : S.Nonempty := nonzeroVecs_nonempty hell
  have hcount := card_numbering_min_mem_mul S T hS (Finset.filter_subset _ _)
  have hevent :
      (Finset.univ.filter fun ν : Numbering (ι → F2) =>
        zoomInTable ν (fun x => ThreeLin.dotFun x) L =
          globalRes g (L : Submodule F2 (ι → F2))) =
        Finset.univ.filter fun ν : Numbering (ι → F2) => numberedMin ν S hS ∈ T := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [zoomInTable, minVec_eq_numberedMin ν L hell]
    simp only [T, S, Finset.mem_filter]
    exact (and_iff_right (numberedMin_mem ν _ _)).symm
  have hScard : S.card = 2 ^ ell - 1 := by
    dsimp only [S]
    rw [card_nonzeroVecs, L.2]
  rw [hevent, ← hScard]
  calc
    (Finset.univ.filter fun ν : Numbering (ι → F2) =>
        numberedMin ν S hS ∈ T).card * (nonzeroVecs (L : Submodule F2 (ι → F2))).card =
        T.card * Fintype.card (Numbering (ι → F2)) := hcount
    _ ≤ Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) *
        Fintype.card (Numbering (ι → F2)) :=
      Nat.mul_le_mul_right _ (card_dotRestriction_candidates_le L g)

open Grassmann Boolean
open Classical in
/-- The real-valued fixed-`L` form of the selector count: agreement over a uniform ambient
numbering is at most the radical size divided by the `2^ell - 1` possible nonzero minima. -/
theorem avg_numbering_zoomInTable_dotFun_eq_le {ell : ℕ} (hell : 1 ≤ ell)
    (L : GrVertex ell (ι → F2)) (g : (ι → F2) →ₗ[F2] F2) :
    Probability.avg (fun ν : Numbering (ι → F2) =>
      if zoomInTable ν (fun x => ThreeLin.dotFun x) L =
        globalRes g (L : Submodule F2 (ι → F2)) then (1 : ℝ) else 0) ≤
      Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) /
        (2 ^ ell - 1 : ℕ) := by
  have hcount := card_numberings_zoomInTable_dotFun_eq_mul
    (ι := ι) hell L g
  have hNpos : (0 : ℝ) < Fintype.card (Numbering (ι → F2)) := by
    exact_mod_cast @Fintype.card_pos (Numbering (ι → F2)) _ ⟨Fintype.equivFin _⟩
  have hdpos : (0 : ℝ) < (2 ^ ell - 1 : ℕ) := by
    exact_mod_cast (show 0 < 2 ^ ell - 1 by
      have : 2 ^ 1 ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) hell
      omega)
  rw [Probability.avg, Finset.sum_boole, div_le_div_iff₀ hNpos hdpos]
  exact_mod_cast hcount

open Boolean Grassmann
open Classical in
/-- For a fixed nonzero `x`, the Grassmann vertices on which `x` lies in the dot-product radical
are the `ell`-spaces through `x` inside `ker (dotFun x)`.  If `x` is isotropic this is a copy of
`Gr(n-2, ell-1)`; otherwise it is empty. -/
theorem card_dotRadical_through_le {n ell : ℕ} (x : ι → F2) (hx : x ≠ 0)
    (hell : 1 ≤ ell) (hn : Module.finrank F2 (ι → F2) = n) :
    (Finset.univ.filter fun L : GrVertex ell (ι → F2) =>
      x ∈ (L : Submodule F2 (ι → F2)) ∧
        (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x)).card ≤
      grCard (n - 2) (ell - 1) := by
  by_cases hxker : x ∈ LinearMap.ker (ThreeLin.dotFun x)
  · let Q : Submodule F2 (ι → F2) := Submodule.span F2 {x}
    let H : Submodule F2 (ι → F2) := LinearMap.ker (ThreeLin.dotFun x)
    have hQH : Q ≤ H := by
      change Submodule.span F2 {x} ≤ LinearMap.ker (ThreeLin.dotFun x)
      rw [Submodule.span_singleton_le_iff_mem]
      exact hxker
    have hQrank : Module.finrank F2 Q = 1 := by
      change Module.finrank F2 (Submodule.span F2 {x}) = 1
      exact finrank_span_singleton hx
    have hHrank : Module.finrank F2 H = n - 1 := by
      have hk := Grassmann.Counting.finrank_ker_add_one (dotFun_ne_zero hx)
      change Module.finrank F2 (LinearMap.ker (ThreeLin.dotFun x)) = n - 1
      rw [hn] at hk
      omega
    have hset : (Finset.univ.filter fun L : GrVertex ell (ι → F2) =>
        x ∈ (L : Submodule F2 (ι → F2)) ∧
          (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x)) =
        zoom ell Q H := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zoom]
      change (x ∈ (L : Submodule F2 (ι → F2)) ∧
        (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x)) ↔
        (Submodule.span F2 {x} ≤ (L : Submodule F2 (ι → F2)) ∧
          (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x))
      rw [Submodule.span_singleton_le_iff_mem]
    rw [hset, card_zoom_eq_grCard hQH hQrank hell, hHrank, Nat.sub_sub]
  · have hempty : (Finset.univ.filter fun L : GrVertex ell (ι → F2) =>
        x ∈ (L : Submodule F2 (ι → F2)) ∧
          (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x)) = ∅ := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact (hxker (h.2 h.1)).elim
      · intro h
        simp at h
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

open Boolean
open Classical in
/-- The nonzero vectors in the radical of `L`, written with ambient coordinates, are counted by
`|ker (dotRestriction L)| - 1`.  The ambient form is what permits the subsequent `(x,L)` sums
to be commuted. -/
theorem card_dotRadical_nonzero (L : Submodule F2 (ι → F2)) :
    (Finset.univ.filter fun x : ι → F2 => x ≠ 0 ∧ x ∈ L ∧
      L ≤ LinearMap.ker (ThreeLin.dotFun x)).card =
      Nat.card (LinearMap.ker (dotRestriction L)) - 1 := by
  let A := Finset.univ.filter fun x : ι → F2 => x ≠ 0 ∧ x ∈ L ∧
    L ≤ LinearMap.ker (ThreeLin.dotFun x)
  let K := LinearMap.ker (dotRestriction L)
  let B := (Finset.univ.filter fun z : L => z ∈ K).erase 0
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij' (fun x hx => ⟨x, (Finset.mem_filter.1 hx).2.2.1⟩)
      (fun z _ => (z : ι → F2)) ?_ ?_ ?_ ?_
    · intro x hx
      have hxdata := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      · intro hzero
        exact hxdata.1 (Subtype.ext_iff.1 hzero)
      · rw [LinearMap.mem_ker]
        ext y
        have hy := hxdata.2.2 y.2
        simp only [dotRestriction, LinearMap.zero_apply]
        exact hy
    · intro z hz
      rw [Finset.mem_erase] at hz
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      refine ⟨?_, z.2, ?_⟩
      · intro hzero
        apply hz.1
        apply Subtype.ext
        exact hzero
      · intro y hy
        have hzker := hz.2
        rw [Finset.mem_filter, LinearMap.mem_ker] at hzker
        have heval := LinearMap.congr_fun hzker.2 ⟨y, hy⟩
        change globalRes (ThreeLin.dotFun (z : ι → F2)) L ⟨y, hy⟩ = 0 at heval
        rw [LinearMap.mem_ker]
        simpa only [globalRes_apply] using heval
    · intro x _
      rfl
    · intro z _
      apply Subtype.ext
      rfl
  have hBcard : B.card = Nat.card K - 1 := by
    dsimp only [B]
    calc
      ((Finset.univ.filter fun z : L => z ∈ K).erase 0).card =
          2 ^ Module.finrank F2 K - 1 := by
        simpa using card_filter_mem_erase_zero K
      _ = Nat.card K - 1 := by rw [card_submodule_eq K]
  exact hcardAB.trans hBcard

open Boolean Grassmann
open Classical in
/-- **The radical incidence double count.**  Sum the nonzero radical size first over `L`, then
commute the complete `(L,x)` sum.  Each nonzero `x` contributes at most
`grCard (n-2) (ell-1)` by `card_dotRadical_through_le`.  Keeping the incidence `x ∈ L` until
this commutation is what avoids the ambient-factor loss of the per-`x` hyperplane union bound. -/
theorem sum_card_dotRestriction_ker_sub_one_le {n ell : ℕ} (hell : 1 ≤ ell)
    (hn : Module.finrank F2 (ι → F2) = n) :
    (∑ L : GrVertex ell (ι → F2),
      (Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) - 1)) ≤
      (Fintype.card (ι → F2) - 1) * grCard (n - 2) (ell - 1) := by
  have hrow : ∀ L : GrVertex ell (ι → F2),
      Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) - 1 =
        ∑ x : ι → F2, if x ≠ 0 ∧ x ∈ (L : Submodule F2 (ι → F2)) ∧
          (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x) then 1 else 0 := by
    intro L
    rw [← card_dotRadical_nonzero (L : Submodule F2 (ι → F2))]
    exact (Finset.sum_boole _ _).symm
  have hcol : ∀ x : ι → F2,
      (∑ L : GrVertex ell (ι → F2),
        if x ≠ 0 ∧ x ∈ (L : Submodule F2 (ι → F2)) ∧
          (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x) then 1 else 0) ≤
        if x ≠ 0 then grCard (n - 2) (ell - 1) else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_left hx]
      rw [Finset.sum_boole]
      simpa [hx] using card_dotRadical_through_le x hx hell hn
  calc
    (∑ L : GrVertex ell (ι → F2),
        (Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) - 1)) =
        ∑ L : GrVertex ell (ι → F2), ∑ x : ι → F2,
          if x ≠ 0 ∧ x ∈ (L : Submodule F2 (ι → F2)) ∧
            (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro L _
      exact hrow L
    _ = ∑ x : ι → F2, ∑ L : GrVertex ell (ι → F2),
          if x ≠ 0 ∧ x ∈ (L : Submodule F2 (ι → F2)) ∧
            (L : Submodule F2 (ι → F2)) ≤ LinearMap.ker (ThreeLin.dotFun x) then 1 else 0 :=
      Finset.sum_comm
    _ ≤ ∑ x : ι → F2, if x ≠ 0 then grCard (n - 2) (ell - 1) else 0 :=
      Finset.sum_le_sum fun x _ => hcol x
    _ = (Fintype.card (ι → F2) - 1) * grCard (n - 2) (ell - 1) := by
      have hcard : (Finset.univ.filter fun x : ι → F2 => x ≠ 0).card =
          Fintype.card (ι → F2) - 1 := by
        rw [show (Finset.univ.filter fun x : ι → F2 => x ≠ 0) = Finset.univ.erase 0 by
          ext x
          simp]
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]
      norm_num

/-- The arithmetic inequality closing the radical double count:
`(2^n - 1) · grCard (n-2) (ell-1) ≤ 4 · grCard n ell`, so the nonzero radical mass is at most
four times the number of `ell`-spaces. -/
theorem grCard_dotRadical_incidence_le {n ell : ℕ} (hell : 2 ≤ ell) :
    (2 ^ n - 1) * grCard (n - 2) (ell - 1) ≤ 4 * grCard n ell := by
  have hstep := Nat.mul_le_mul_left (2 ^ n - 1)
    (grCard_hyperplane_le (n - 1) (ell - 1))
  simp only [Nat.sub_sub, one_add_one_eq_two] at hstep
  have hrec := grCard_mul_pow_sub_one n ell (by omega)
  have hpow : 2 ^ ell = 2 * 2 ^ (ell - 1) := by
    conv_lhs => rw [show ell = (ell - 1) + 1 by omega, pow_succ]
    ring
  have hmul :
      ((2 ^ n - 1) * grCard (n - 2) (ell - 1)) * 2 ^ (ell - 1) ≤
        (4 * grCard n ell) * 2 ^ (ell - 1) := by
    calc
      ((2 ^ n - 1) * grCard (n - 2) (ell - 1)) * 2 ^ (ell - 1)
          ≤ (2 ^ n - 1) * (2 * grCard (n - 1) (ell - 1)) := by
            simpa only [mul_assoc] using hstep
      _ = 2 * (grCard n ell * (2 ^ ell - 1)) := by rw [hrec]; ring
      _ ≤ 2 * (grCard n ell * 2 ^ ell) := by
        gcongr
        exact Nat.sub_le _ _
      _ = (4 * grCard n ell) * 2 ^ (ell - 1) := by rw [hpow]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

open Boolean Grassmann
open Classical in
/-- The average size of the dot-product radical is at most `5`: one zero vector plus at most
four nonzero radical vectors on average.  This is the constant-size fiber estimate needed by the
fixed-global-function soundness mean. -/
theorem sum_card_dotRestriction_ker_le_five_mul {n ell : ℕ} (hell : 2 ≤ ell)
    (hn : Module.finrank F2 (ι → F2) = n) :
    (∑ L : GrVertex ell (ι → F2),
      Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2))))) ≤
      5 * Nat.card (GrVertex ell (ι → F2)) := by
  have hcardV : Fintype.card (ι → F2) = 2 ^ n := by
    have hcard := Module.card_eq_pow_finrank (K := F2) (V := ι → F2)
    rw [ZMod.card, hn] at hcard
    exact hcard
  have hnonzero := sum_card_dotRestriction_ker_sub_one_le
    (ι := ι) (n := n) (ell := ell) (by omega) hn
  rw [hcardV] at hnonzero
  have hnonzero' :
      (∑ L : GrVertex ell (ι → F2),
        (Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) - 1)) ≤
        4 * grCard n ell :=
    hnonzero.trans (grCard_dotRadical_incidence_le hell)
  have hGr : Nat.card (GrVertex ell (ι → F2)) = grCard n ell :=
    card_grVertex_eq_grCard hn
  calc
    (∑ L : GrVertex ell (ι → F2),
        Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2))))) =
        ∑ L : GrVertex ell (ι → F2),
          ((Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) - 1) + 1) := by
      apply Finset.sum_congr rfl
      intro L _
      have hpos : 0 < Nat.card
          (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) :=
        Nat.card_pos
      omega
    _ = (∑ L : GrVertex ell (ι → F2),
          (Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2)))) - 1)) +
        Nat.card (GrVertex ell (ι → F2)) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ 4 * grCard n ell + Nat.card (GrVertex ell (ι → F2)) :=
      Nat.add_le_add_right hnonzero' _
    _ = 5 * Nat.card (GrVertex ell (ι → F2)) := by rw [hGr]; ring

/-- Two `ite`s that differ only in their `Decidable` instance are equal. It is used where an `ite`
elaborated in this file and one inside a compiled definition such as `globalAgreement` carry
different instances, which `change` would otherwise have to unify by unfolding. -/
private lemma ite_decidable_irrel {p : Prop} (d₁ d₂ : Decidable p) (a b : ℝ) :
    @ite ℝ p d₁ a b = @ite ℝ p d₂ a b := by
  congr 1

open Boolean Grassmann
open Classical in
/-- **Fixed-global-function soundness before concentration.**  For every `g`, averaging over the
one shared ambient numbering gives global agreement at most `5 / (2^ell - 1)`.  The numbering
average is commuted through the complete Grassmann average, the fixed-`L` selector estimate is
applied, and the radical incidence double count supplies the constant `5`. -/
theorem avg_globalAgreement_zoomInTable_dotFun_le {n ell : ℕ} (hell : 2 ≤ ell)
    (helln : ell ≤ n) (hn : Module.finrank F2 (ι → F2) = n)
    (g : (ι → F2) →ₗ[F2] F2) :
    Probability.avg (fun ν : Numbering (ι → F2) =>
      globalAgreement (zoomInTable (ell := ell) ν (fun x => ThreeLin.dotFun x)) g) ≤
      5 / (2 ^ ell - 1 : ℕ) := by
  let _ : Nonempty (Numbering (ι → F2)) := ⟨Fintype.equivFin _⟩
  let _ : Nonempty (GrVertex ell (ι → F2)) := grVertex_nonempty (by
    rw [hn]
    exact helln)
  have hfubini :
      Probability.avg (fun ν : Numbering (ι → F2) =>
        globalAgreement (zoomInTable (ell := ell) ν (fun x => ThreeLin.dotFun x)) g) =
        Probability.avg fun L : GrVertex ell (ι → F2) =>
          Probability.avg fun ν : Numbering (ι → F2) =>
            if zoomInTable ν (fun x => ThreeLin.dotFun x) L =
              globalRes g (L : Submodule F2 (ι → F2)) then (1 : ℝ) else 0 := by
    simp only [globalAgreement]
    rw [Probability.avg_avg_comm]
    exact congrArg Probability.avg (funext fun L =>
      congrArg Probability.avg (funext fun ν => ite_decidable_irrel _ _ _ _))
  have hGrpos : (0 : ℝ) < Nat.card (GrVertex ell (ι → F2)) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast @Fintype.card_pos (GrVertex ell (ι → F2)) _ inferInstance
  have hdpos : (0 : ℝ) < (2 ^ ell - 1 : ℕ) := by
    exact_mod_cast (show 0 < 2 ^ ell - 1 by
      have : 2 ^ 1 ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  let radicalSize : GrVertex ell (ι → F2) → ℝ := fun L =>
    Nat.card (LinearMap.ker (dotRestriction (L : Submodule F2 (ι → F2))))
  have hsumR : (∑ L : GrVertex ell (ι → F2), radicalSize L) ≤
      5 * Fintype.card (GrVertex ell (ι → F2)) := by
    have hsumNat := sum_card_dotRestriction_ker_le_five_mul (ι := ι) hell hn
    rw [Nat.card_eq_fintype_card] at hsumNat
    dsimp only [radicalSize]
    exact_mod_cast hsumNat
  have havgRadical : Probability.avg radicalSize ≤ 5 := by
    rw [Probability.avg]
    rw [div_le_iff₀ (by simpa [Nat.card_eq_fintype_card] using hGrpos)]
    exact hsumR
  rw [hfubini]
  calc
    Probability.avg (fun L : GrVertex ell (ι → F2) =>
        Probability.avg fun ν : Numbering (ι → F2) =>
          if zoomInTable ν (fun x => ThreeLin.dotFun x) L =
            globalRes g (L : Submodule F2 (ι → F2)) then (1 : ℝ) else 0) ≤
        Probability.avg fun L : GrVertex ell (ι → F2) =>
          radicalSize L / (2 ^ ell - 1 : ℕ) :=
      Probability.avg_le_avg fun L => avg_numbering_zoomInTable_dotFun_eq_le (ι := ι) (by omega) L g
    _ = Probability.avg radicalSize / (2 ^ ell - 1 : ℕ) := by
      exact avg_div radicalSize _
    _ ≤ 5 / (2 ^ ell - 1 : ℕ) :=
      div_le_div_of_nonneg_right havgRadical (le_of_lt hdpos)

theorem five_div_pow_sub_one_le_ten_div_pow {ell : ℕ} (hell : 1 ≤ ell) :
    (5 : ℝ) / (2 ^ ell - 1 : ℕ) ≤ 10 / 2 ^ ell := by
  have hpNat : 2 ≤ 2 ^ ell :=
    Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hell
  have hp : (2 : ℝ) ≤ 2 ^ ell := by exact_mod_cast hpNat
  have hp0 : (0 : ℝ) < 2 ^ ell := by positivity
  have hmNat : 0 < 2 ^ ell - 1 := by omega
  have hm0 : (0 : ℝ) < (2 ^ ell - 1 : ℕ) := by exact_mod_cast hmNat
  rw [div_le_div_iff₀ hm0 hp0]
  rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ ell)]
  push_cast
  nlinarith

/-- The fixed-global-function statistic on which the shared numbering concentrates. -/
def zoomInAgreementStatistic (ell : ℕ) (g : (ι → F2) →ₗ[F2] F2)
    (ν : Numbering (ι → F2)) : ℝ :=
  globalAgreement (zoomInTable (ell := ell) ν (fun x => ThreeLin.dotFun x)) g

/-- The fixed-`g` mean of the zoom-in agreement statistic is at most `10 / 2^ell`, below the
`16 / 2^ell` bound of `zoomIn_counterexample`; the difference leaves room for the concentration
step. -/
theorem avg_globalAgreement_zoomInTable_dotFun_le_ten_div_pow {n ell : ℕ}
    (hell : 2 ≤ ell) (helln : ell ≤ n) (hn : Module.finrank F2 (ι → F2) = n)
    (g : (ι → F2) →ₗ[F2] F2) :
    Probability.avg (zoomInAgreementStatistic ell g) ≤
      10 / 2 ^ ell :=
  (avg_globalAgreement_zoomInTable_dotFun_le (ι := ι) hell helln hn g).trans
    (five_div_pow_sub_one_le_ten_div_pow (by omega))

open Boolean Grassmann
open Classical in
/-- **Transposition sensitivity of the shared-order statistic.**  Swapping two ambient ranks can
change a table entry only on an `ell`-space meeting their two-dimensional span.  Consequently a
fixed global function's agreement changes by at most `2^(ell+3-n)`.  This is the bounded-
difference input for the permutation concentration step. -/
theorem abs_globalAgreement_swapNumbering_le {n ell : ℕ} (hell : 1 ≤ ell)
    (helln : ell ≤ n) (hn : Module.finrank F2 (ι → F2) = n)
    (ν : Numbering (ι → F2)) (g : (ι → F2) →ₗ[F2] F2) (x y : ι → F2) :
    |zoomInAgreementStatistic ell g (swapNumbering ν x y) -
      zoomInAgreementStatistic ell g ν| ≤
      2 ^ (ell + 3) / 2 ^ n := by
  let H : Submodule F2 (ι → F2) := Submodule.span F2 {x, y}
  let a : GrVertex ell (ι → F2) → ℝ := fun L =>
    if zoomInTable (swapNumbering ν x y) (fun z => ThreeLin.dotFun z) L =
      globalRes g (L : Submodule F2 (ι → F2)) then 1 else 0
  let b : GrVertex ell (ι → F2) → ℝ := fun L =>
    if zoomInTable ν (fun z => ThreeLin.dotFun z) L =
      globalRes g (L : Submodule F2 (ι → F2)) then 1 else 0
  let bad : GrVertex ell (ι → F2) → ℝ := fun L =>
    if L ∈ meetsSet ell H then 1 else 0
  let _ : Nonempty (GrVertex ell (ι → F2)) := grVertex_nonempty (by
    rw [hn]
    exact helln)
  have hpoint : ∀ L : GrVertex ell (ι → F2), |a L - b L| ≤ bad L := by
    intro L
    by_cases hL : L ∈ meetsSet ell H
    · rw [show bad L = 1 by simp [bad, hL]]
      dsimp only [a, b]
      split_ifs <;> norm_num
    · have hbot : (L : Submodule F2 (ι → F2)) ⊓ H = ⊥ := by
        by_contra hne
        exact hL (mem_meetsSet.2 hne)
      have heq := zoomInTable_swap_eq_of_inf_span_eq_bot
        ν (fun z => ThreeLin.dotFun z) hell L x y hbot
      rw [show bad L = 0 by simp [bad, hL]]
      dsimp only [a, b]
      rw [heq]
      norm_num
  have hbadavg : Probability.avg bad =
      ((meetsSet ell H).card : ℝ) / Nat.card (GrVertex ell (ι → F2)) := by
    rw [Probability.avg]
    rw [show (∑ L : GrVertex ell (ι → F2), bad L) = ((meetsSet ell H).card : ℝ) by
      dsimp only [bad]
      rw [Finset.sum_boole]
      norm_num]
    rw [Nat.card_eq_fintype_card]
  have hHrank : Module.finrank F2 H ≤ 2 := by
    calc
      Module.finrank F2 H ≤ ({x, y} : Set (ι → F2)).toFinset.card := by
        exact finrank_span_le_card ({x, y} : Set (ι → F2))
      _ ≤ 2 := by simpa using Finset.card_insert_le x {y}
  have hdensity := density_meets_le (H := H) rfl hell helln hn
  have hpow : (2 : ℝ) ^ (Module.finrank F2 H + ell + 1) ≤ 2 ^ (ell + 3) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  -- `a`, `b` and `zoomInAgreementStatistic` carry different `Decidable` instances in their `ite`s;
  -- `ite_decidable_irrel` identifies them.
  have haeq : Probability.avg a = zoomInAgreementStatistic ell g (swapNumbering ν x y) :=
    congrArg Probability.avg (funext fun L => ite_decidable_irrel _ _ _ _)
  have hbeq : Probability.avg b = zoomInAgreementStatistic ell g ν :=
    congrArg Probability.avg (funext fun L => ite_decidable_irrel _ _ _ _)
  rw [← haeq, ← hbeq]
  calc
    |Probability.avg a - Probability.avg b| = |Probability.avg (fun L => a L - b L)| := by
      rw [Probability.avg_sub]
    _ ≤ Probability.avg (fun L => |a L - b L|) := Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg bad := Probability.avg_le_avg hpoint
    _ = ((meetsSet ell H).card : ℝ) / Nat.card (GrVertex ell (ι → F2)) := hbadavg
    _ ≤ 2 ^ (Module.finrank F2 H + ell + 1) / 2 ^ n := hdensity
    _ ≤ 2 ^ (ell + 3) / 2 ^ n := div_le_div_of_nonneg_right hpow (by positivity)

open Boolean Grassmann
open Classical in
/-- Fixed-`g` upper tail for the zoom-in table under one shared uniform numbering. -/
theorem avg_bad_globalAgreement_zoomInTable_dotFun_le_exp {n ell : ℕ}
    (hell : 1 ≤ ell) (helln : ell ≤ n) (hn : Module.finrank F2 (ι → F2) = n)
    (g : (ι → F2) →ₗ[F2] F2) (t : ℝ) (ht : 0 ≤ t) :
    Probability.avg (fun ν : Numbering (ι → F2) =>
      if 16 / 2 ^ ell < zoomInAgreementStatistic ell g ν then (1 : ℝ) else 0) ≤
      Real.exp ((2 ^ n : ℝ) *
        (2 ^ (ell + 3) / 2 ^ n) ^ 2 * t ^ 2 / 2 -
        t * (6 / 2 ^ ell)) := by
  have havg : Probability.avg (zoomInAgreementStatistic ell g) ≤ 10 / 2 ^ ell := by
    by_cases hell2 : 2 ≤ ell
    · exact avg_globalAgreement_zoomInTable_dotFun_le_ten_div_pow hell2 helln hn g
    · have hvertex : Nonempty (GrVertex ell (ι → F2)) :=
        grVertex_nonempty (by rw [hn]; exact helln)
      let : Nonempty (GrVertex ell (ι → F2)) := hvertex
      have hpoint : ∀ ν : Numbering (ι → F2), zoomInAgreementStatistic ell g ν ≤ 1 := by
        intro ν
        -- Not `change`: bridges a `Decidable`-instance mismatch (see `ite_decidable_irrel`).
        rw [show zoomInAgreementStatistic ell g ν = Probability.avg (fun L : GrVertex ell (ι → F2) =>
          if zoomInTable ν (fun x => ThreeLin.dotFun x) L =
            globalRes g (L : Submodule F2 (ι → F2)) then (1 : ℝ) else 0) from
          congrArg Probability.avg (funext fun L => ite_decidable_irrel _ _ _ _)]
        calc
          _ ≤ Probability.avg (fun _ : GrVertex ell (ι → F2) => 1) := by
            apply Probability.avg_le_avg
            intro L
            split_ifs <;> norm_num
          _ = 1 := Probability.avg_const 1
      let : Nonempty (Numbering (ι → F2)) := ⟨Fintype.equivFin _⟩
      calc
        Probability.avg (zoomInAgreementStatistic ell g) ≤ Probability.avg (fun _ : Numbering (ι → F2) => 1) :=
          Probability.avg_le_avg hpoint
        _ = 1 := Probability.avg_const 1
        _ ≤ 10 / 2 ^ ell := by
          have : ell = 1 := by omega
          norm_num [this]
  have hsens : ∀ ν x y,
      |zoomInAgreementStatistic ell g ((Equiv.swap x y).trans ν) -
        zoomInAgreementStatistic ell g ν| ≤
      2 ^ (ell + 3) / 2 ^ n := by
    intro ν x y
    exact abs_globalAgreement_swapNumbering_le (by omega) helln hn ν g x y
  have hthreshold : (10 : ℝ) / 2 ^ ell + 6 / 2 ^ ell = 16 / 2 ^ ell := by
    rw [← add_div]
    norm_num
  rw [← hthreshold]
  have hcardι : Fintype.card ι = n := by simpa using hn
  have hcardX : Fintype.card (ι → F2) = 2 ^ n := by
    simp [hcardι]
  let e : Equiv.Perm (Fin (Fintype.card (ι → F2))) ≃ Numbering (ι → F2) :=
    permEquivNumbering (ι → F2)
  have hperm (σ : Equiv.Perm (Fin (Fintype.card (ι → F2))))
      (a b : Fin (Fintype.card (ι → F2))) :
      |zoomInAgreementStatistic ell g (e ((Equiv.swap a b).trans σ)) -
        zoomInAgreementStatistic ell g (e σ)| ≤ 2 ^ (ell + 3) / 2 ^ n := by
    let e0 := Fintype.equivFin (ι → F2)
    have heq : e ((Equiv.swap a b).trans σ) =
        (Equiv.swap (e0.symm a) (e0.symm b)).trans (e σ) := by
      change e0.trans ((Equiv.swap a b).trans σ) =
        (Equiv.swap (e0.symm a) (e0.symm b)).trans (e0.trans σ)
      rw [← Equiv.trans_assoc, equiv_trans_swap_eq_swap_trans]
      rw [Equiv.trans_assoc]
    rw [heq]
    exact hsens _ _ _
  have htail := avg_equiv_perm_indicator_above_le_exp
    (Fintype.card (ι → F2)) e (zoomInAgreementStatistic ell g) (10 / 2 ^ ell)
    (2 ^ (ell + 3) / 2 ^ n) (6 / 2 ^ ell) t havg (by positivity) ht hperm
  have hcardXR : (Fintype.card (ι → F2) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hcardX
  exact htail.trans_eq (by rw [hcardXR])

theorem zoomIn_tail_exponent_eq (ell n : ℕ) :
    let t : ℝ := (2 : ℝ) ^ n / 2 ^ (3 * ell + 6)
    (2 : ℝ) ^ n * ((2 : ℝ) ^ (ell + 3) / 2 ^ n) ^ 2 * t ^ 2 / 2 -
      t * (6 / (2 : ℝ) ^ ell) =
      -11 * (2 : ℝ) ^ n / 2 ^ (4 * ell + 7) := by
  dsimp
  rw [show 3 * ell + 6 = ell + ell + ell + 6 by omega]
  rw [show 4 * ell + 7 = ell + ell + ell + ell + 7 by omega]
  simp only [pow_add]
  field_simp
  ring

theorem zoomIn_dimension_exponent_bound (ell : ℕ) :
    8 * ell + 105 ≤ 11 * 2 ^ (4 * ell + 93) := by
  have hellpow : ell + 1 ≤ 2 ^ ell := by
    have := Nat.lt_two_pow_self (n := ell)
    omega
  have hpowmono : 2 ^ ell ≤ 2 ^ (4 * ell) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsmall : 128 * (ell + 1) ≤ 2 ^ (4 * ell + 93) := by
    calc
      128 * (ell + 1) ≤ 2 ^ 93 * 2 ^ (4 * ell) :=
        Nat.mul_le_mul (by norm_num) (hellpow.trans hpowmono)
      _ = 2 ^ (4 * ell + 93) := by
        rw [show 4 * ell + 93 = 93 + 4 * ell by omega, pow_add]
  calc
    8 * ell + 105 ≤ 128 * (ell + 1) := by omega
    _ ≤ 2 ^ (4 * ell + 93) := hsmall
    _ ≤ 11 * 2 ^ (4 * ell + 93) := by omega

theorem zoomIn_chosen_tail_exponent_le (ell : ℕ) :
    let n := 8 * ell + 100
    let t : ℝ := (2 : ℝ) ^ n / 2 ^ (3 * ell + 6)
    (2 : ℝ) ^ n * ((2 : ℝ) ^ (ell + 3) / 2 ^ n) ^ 2 * t ^ 2 / 2 -
      t * (6 / (2 : ℝ) ^ ell) ≤ -(n + 5 : ℕ) := by
  dsimp only
  rw [zoomIn_tail_exponent_eq]
  have hratio :
      (11 : ℝ) * 2 ^ (8 * ell + 100) / 2 ^ (4 * ell + 7) =
        11 * 2 ^ (4 * ell + 93) := by
    rw [show 8 * ell + 100 = (4 * ell + 7) + (4 * ell + 93) by omega]
    rw [pow_add]
    field_simp
  rw [show -(11 : ℝ) * 2 ^ (8 * ell + 100) / 2 ^ (4 * ell + 7) =
      -(11 * 2 ^ (8 * ell + 100) / 2 ^ (4 * ell + 7)) by ring]
  rw [hratio]
  exact neg_le_neg (by exact_mod_cast zoomIn_dimension_exponent_bound ell)

theorem exp_neg_nat_le_inv_two_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ 1 / (2 : ℝ) ^ k := by
  have htwo := Real.add_one_le_exp 1
  norm_num at htwo
  have hpow : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by norm_num) htwo k
  have hexp : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul]
    simp
  rw [Real.exp_neg, one_div]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2
  rwa [hexp] at hpow

open Boolean Grassmann
open Classical in
/-- With the explicit dimension `n = 8*ell+100`, each fixed global function fails on at most a
`2^(-n-5)` fraction of numberings. -/
theorem avg_bad_globalAgreement_zoomInTable_dotFun_chosen_le (ell : ℕ) (hell : 1 ≤ ell)
    (g : (Fin (8 * ell + 100) → F2) →ₗ[F2] F2) :
    Probability.avg (fun ν : Numbering (Fin (8 * ell + 100) → F2) =>
      if 16 / 2 ^ ell < zoomInAgreementStatistic ell g ν then (1 : ℝ) else 0) ≤
      1 / (2 : ℝ) ^ (8 * ell + 105) := by
  let n := 8 * ell + 100
  let t : ℝ := (2 : ℝ) ^ n / 2 ^ (3 * ell + 6)
  have htail := avg_bad_globalAgreement_zoomInTable_dotFun_le_exp
    (ι := Fin n) (n := n) (by omega) (by dsimp [n]; omega) (by simp) g t (by positivity)
  calc
    Probability.avg (fun ν : Numbering (Fin n → F2) =>
        if 16 / 2 ^ ell < zoomInAgreementStatistic ell g ν then (1 : ℝ) else 0) ≤
        Real.exp (-(n + 5 : ℕ)) :=
      htail.trans (Real.exp_le_exp.2 (zoomIn_chosen_tail_exponent_le ell))
    _ ≤ 1 / (2 : ℝ) ^ (n + 5) := exp_neg_nat_le_inv_two_pow _

/-- **Why no global function can work.**  If the table agrees with a global linear `g` on `L`,
then `L` lies in the kernel of `f_{min L} - g`.  For all but at most one `x` (the family `f` being
injective) that kernel is a proper subspace, so agreement forces `L` into a hyperplane — which
only `2^{-ℓ}`-many `L` do. -/
theorem le_ker_of_zoomInTable_eq (ν : Numbering V) (f : V → (V →ₗ[F2] F2))
    {L : GrVertex ell V} {g : V →ₗ[F2] F2}
    (h : zoomInTable ν f L = globalRes g (L : Submodule F2 V)) :
    (L : Submodule F2 V) ≤ LinearMap.ker (f (minVec ν L) - g) := by
  intro v hv
  have := congrArg (fun σ => σ ⟨v, hv⟩) h
  simp only [zoomInTable, globalRes_apply] at this
  simp [LinearMap.mem_ker, this]

open Boolean Grassmann
open Classical in
/-- **The per-`x` half of the `2^{-ℓ}` bound of Section 3.1.** Fix a vector `x` whose function
`f_x` is not the global `g`. Every `ℓ`-space whose minimal vector is `x` and on which the table
agrees with `g` lies inside the *single* hyperplane `ker(f_x - g)`, so such spaces are at most a
`2·2^{-ℓ}` fraction of all of `Gr(X,ℓ)`.

This is `le_ker_of_zoomInTable_eq` combined with `density_below_ker`. It does not sum over `x`:
the hyperplane moves with `x` and there are `2^n - 1` of them, so a union bound over `x` gives
nothing. The sum is controlled by the permutation-concentration argument in
`zoomIn_counterexample`. -/
theorem density_zoomInTable_agree_min_le [Module.Finite F2 V] {n : ℕ}
    (ν : Numbering V) (f : V → (V →ₗ[F2] F2)) (g : V →ₗ[F2] F2) {x : V} (hx : f x ≠ g)
    (hn : Module.finrank F2 V = n) (helln : ell ≤ n) :
    ((Finset.univ.filter fun L : GrVertex ell V =>
        minVec ν L = x ∧ zoomInTable ν f L = globalRes g (L : Submodule F2 V)).card : ℝ)
      / Nat.card (GrVertex ell V) ≤ 2 / 2 ^ ell := by
  classical
  refine le_trans ?_ (density_below_ker (φ := f x - g) (sub_ne_zero.2 hx) hn helln)
  have hsub : (Finset.univ.filter fun L : GrVertex ell V =>
      minVec ν L = x ∧ zoomInTable ν f L = globalRes g (L : Submodule F2 V))
      ⊆ zoom ell ⊥ (LinearMap.ker (f x - g)) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hmin, heq⟩ := hL.2
    refine mem_zoom.2 ⟨bot_le, ?_⟩
    have hker := le_ker_of_zoomInTable_eq ν f heq
    rwa [hmin] at hker
  gcongr

end ZoomIn

namespace Hyperplane

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell m : ℕ}

/-! ## Section 3.2: the hyperplane counterexample -/

open Classical in
/-- Exact-uniqueness inclusion--exclusion in the form used by Section 3.2.  The ordered-pair
sum has the factor two that is needed when a point belongs to exactly two members of the family. -/
theorem sum_card_le_card_existsUnique_add_pair
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    (E : ι → Finset Ω) :
    (∑ i : ι, (E i).card) ≤
      (Finset.univ.filter fun x : Ω => ∃! i : ι, x ∈ E i).card +
        ∑ i : ι, ∑ j : ι, if i = j then 0 else ((E i) ∩ (E j)).card := by
  have hcard (i : ι) : (E i).card =
      ∑ x : Ω, if x ∈ E i then (1 : ℕ) else 0 := by
    simp
  have hunique :
      (Finset.univ.filter fun x : Ω => ∃! i : ι, x ∈ E i).card =
        ∑ x : Ω, if ∃! i : ι, x ∈ E i then (1 : ℕ) else 0 := by
    simp
  have hinter (i j : ι) : ((E i) ∩ (E j)).card =
      ∑ x : Ω, if x ∈ E i ∧ x ∈ E j then (1 : ℕ) else 0 := by
    rw [show E i ∩ E j = Finset.univ.filter (fun x : Ω => x ∈ E i ∧ x ∈ E j) by
      ext x
      simp]
    simp
  rw [Finset.sum_congr rfl fun i _ => hcard i, hunique]
  simp_rw [hinter]
  rw [Finset.sum_comm]
  have hmove (i j : ι) :
      (if i = j then 0 else
        ∑ x : Ω, if x ∈ E i ∧ x ∈ E j then (1 : ℕ) else 0) =
        ∑ x : Ω, if i = j then 0 else if x ∈ E i ∧ x ∈ E j then 1 else 0 := by
    by_cases hij : i = j <;> simp [hij]
  have hpairComm :
      (∑ i : ι, ∑ j : ι, if i = j then 0 else
        ∑ x : Ω, if x ∈ E i ∧ x ∈ E j then (1 : ℕ) else 0) =
        ∑ x : Ω, ∑ i : ι, ∑ j : ι,
          if i = j then 0 else if x ∈ E i ∧ x ∈ E j then 1 else 0 := by
    simp_rw [hmove]
    calc
      (∑ i : ι, ∑ j : ι, ∑ x : Ω,
          if i = j then 0 else if x ∈ E i ∧ x ∈ E j then 1 else 0) =
          ∑ i : ι, ∑ x : Ω, ∑ j : ι,
            if i = j then 0 else if x ∈ E i ∧ x ∈ E j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hpairComm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hu : ∃! i : ι, x ∈ E i
  · obtain ⟨i, hi, hui⟩ := hu
    have hleft : (∑ k : ι, if x ∈ E k then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        rw [ite_eq_right (fun hj => hji (hui j hj))]
      · simp
    rw [hleft, ite_eq_left ⟨i, hi, hui⟩]
    omega
  · rw [ite_eq_right hu, zero_add]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : x ∈ E i
    · have hex : ∃ j : ι, j ≠ i ∧ x ∈ E j := by
        by_contra hnone
        push Not at hnone
        exact hu ⟨i, hi, fun j hj => by
          by_contra hji
          exact hnone j hji hj⟩
      obtain ⟨j, hji, hj⟩ := hex
      rw [ite_eq_left hi]
      calc
        1 = (if i = j then 0 else if x ∈ E i ∧ x ∈ E j then 1 else 0) := by
          simp [Ne.symm hji, hi, hj]
        _ ≤ ∑ j : ι, if i = j then 0 else
            if x ∈ E i ∧ x ∈ E j then 1 else 0 := by
          apply Finset.single_le_sum (fun k _ => ?_) (Finset.mem_univ j)
          split_ifs <;> omega
    · rw [ite_eq_right hi]
      exact Nat.zero_le _

open Boolean
open Classical in
/-- The deterministic geometric data in the hyperplane example.  The first `m` coordinates cut
out the hyperplanes, the next `m` coordinates give private linear functions, and `s` further
coordinates are left free for the later probabilistic construction.

Only the one- and two-fold general-position consequences are stated: these are exactly the
codimensions used by the paper's inclusion--exclusion argument. -/
theorem exists_pairwiseGeneralHyperplaneFamily (m s : ℕ) :
    ∃ (W : Fin m → Submodule F2 (Fin (m + (m + s)) → F2))
      (f : Fin m → ((Fin (m + (m + s)) → F2) →ₗ[F2] F2)),
      (∀ i, Module.finrank F2 (W i) + 1 = m + (m + s)) ∧
      (∀ i j, i ≠ j →
        Module.finrank F2 (W i ⊓ W j : Submodule F2 (Fin (m + (m + s)) → F2)) + 2 =
          m + (m + s)) ∧
      (∀ i j, i ≠ j → ∃ v ∈ W i ⊓ W j, f i v ≠ f j v) := by
  let first : Fin m → Fin (m + (m + s)) := fun i => Fin.castAdd (m + s) i
  let privateCoord : Fin m → Fin (m + (m + s)) := fun i =>
    Fin.natAdd m (Fin.castAdd s i)
  let W : Fin m → Submodule F2 (Fin (m + (m + s)) → F2) := fun i =>
    LinearMap.ker (LinearMap.proj (first i))
  let f : Fin m → ((Fin (m + (m + s)) → F2) →ₗ[F2] F2) := fun i =>
    LinearMap.proj (privateCoord i)
  have hcodim (i : Fin m) : Module.finrank F2 (W i) + 1 = m + (m + s) := by
    have hnonzero : (LinearMap.proj (first i) :
        (Fin (m + (m + s)) → F2) →ₗ[F2] F2) ≠ 0 := by
      intro hzero
      have hvalue := LinearMap.congr_fun hzero (Pi.single (first i) (1 : F2))
      simp [LinearMap.proj_apply] at hvalue
    simpa [W] using Grassmann.Counting.finrank_ker_add_one hnonzero
  have hfirstPrivate (i j : Fin m) : first i ≠ privateCoord j := by
    intro h
    have hval := congrArg Fin.val h
    simp [first, privateCoord] at hval
    omega
  refine ⟨W, f, hcodim, ?_, ?_⟩
  · intro i j hij
    have hi := hcodim i
    have hj := hcodim j
    have hfirst : first i ≠ first j := by
      intro h
      exact hij ((Fin.castAdd_injective m (m + s)) h)
    have hsup : W i ⊔ W j = ⊤ := by
      apply eq_top_iff.2
      intro v _
      let b : Fin (m + (m + s)) → F2 := Pi.single (first i) (v (first i))
      have hb : b ∈ W j := by
        simp [b, W, LinearMap.mem_ker, LinearMap.proj_apply, hfirst]
      have ha : v - b ∈ W i := by
        simp [b, W, LinearMap.mem_ker, LinearMap.proj_apply]
      rw [show v = (v - b) + b by abel]
      exact (W i ⊔ W j).add_mem
        ((show W i ≤ W i ⊔ W j from le_sup_left) ha)
        ((show W j ≤ W i ⊔ W j from le_sup_right) hb)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W i) (W j)
    rw [hsup] at hdim
    simp at hdim
    omega
  · intro i j hij
    refine ⟨Pi.single (privateCoord i) (1 : F2), ?_, ?_⟩
    · rw [Submodule.mem_inf]
      constructor
      · simp [W, LinearMap.mem_ker, LinearMap.proj_apply, hfirstPrivate i i]
      · simp [W, LinearMap.mem_ker, LinearMap.proj_apply, hfirstPrivate j i]
    · have hprivate : privateCoord i ≠ privateCoord j := by
        intro h
        have hcast := (Fin.natAdd_injective (m + s) m) h
        exact hij ((Fin.castAdd_injective m s) hcast)
      simp [f, LinearMap.proj_apply, hprivate]

open Boolean
open Classical in
/-- **The hyperplane counterexample table.**  `F[L] = f_i|_L` when `i` is the *unique* index with
`L ⊆ W_i`; otherwise the arbitrary ("random") table `F₀`.

The paper takes `f_i` to be linear functions defined on `W_i`; since only their restrictions to
subspaces of `W_i` are ever used, we take them globally defined, which is no loss (extend
arbitrarily) and avoids carrying the domain. -/
def hyperplaneTable (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2))
    (F₀ : Assignment ell V) : Assignment ell V :=
  fun L => if h : ∃! i, (L : Submodule F2 V) ≤ W i then
    globalRes (f h.choose) (L : Submodule F2 V) else F₀ L

open Boolean Grassmann
open Classical in
/-- Unfolding: on a space contained in exactly one `W_i`, the table is `f_i` restricted. -/
theorem hyperplaneTable_eq_globalRes (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2))
    (F₀ : Assignment ell V) {L : GrVertex ell V} {i : Fin m}
    (h : ∃! j, (L : Submodule F2 V) ≤ W j) (hi : (L : Submodule F2 V) ≤ W i) :
    hyperplaneTable W f F₀ L = globalRes (f i) (L : Submodule F2 V) := by
  classical
  have hchoose : h.choose = i := (h.choose_spec.2 i hi).symm
  rw [hyperplaneTable, dite_eq_left h, hchoose]

open Boolean Grassmann
open Classical in
/-- **The test accepts on a matching pair.**  Two `ℓ`-spaces each contained in exactly one
hyperplane, and in the *same* one, carry restrictions of the same global `f_i`.

This is what the paper's event `S_i` ("`R` is inside `W_i` and no other `W_j`") delivers, and is
why `agr(F) ≥ Pr[S] = Ω(1)`. -/
theorem agreeOn_hyperplaneTable (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2))
    (F₀ : Assignment ell V) {Lp : Submodule F2 V} {L₁ L₂ : GrVertex ell V} {i : Fin m}
    (h₁ : Lp ≤ (L₁ : Submodule F2 V)) (h₂ : Lp ≤ (L₂ : Submodule F2 V))
    (hu₁ : ∃! j, (L₁ : Submodule F2 V) ≤ W j) (hu₂ : ∃! j, (L₂ : Submodule F2 V) ≤ W j)
    (hi₁ : (L₁ : Submodule F2 V) ≤ W i) (hi₂ : (L₂ : Submodule F2 V) ≤ W i) :
    agreeOn (hyperplaneTable W f F₀) Lp L₁ L₂ = 1 := by
  rw [agreeOn_eq_one_iff _ h₁ h₂, hyperplaneTable_eq_globalRes W f F₀ hu₁ hi₁,
    hyperplaneTable_eq_globalRes W f F₀ hu₂ hi₂, resLE_globalRes, resLE_globalRes]

open Boolean Grassmann
open Classical in
/-- **Section 3.2 completeness in the exact agreement-test distribution.**  If `Lp` lies in a
unique hyperplane, each of the two independent extensions remains in that hyperplane with
probability at least `1/3`, and the test accepts there.  Hence `agr` is at least one ninth of the
density of uniquely covered `(ell-1)`-spaces. -/
theorem unique_density_div_nine_le_agr_hyperplaneTable
    [Fintype V] [Module.Finite F2 V] {n : ℕ}
    (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2)) (F₀ : Assignment ell V)
    (hn : Module.finrank F2 V = n) (hW : ∀ i, Module.finrank F2 (W i) + 1 = n)
    (hell : 2 ≤ ell) (helln : ell < n) :
    ((Finset.univ.filter fun Lp : GrVertex (ell - 1) V =>
        ∃! i : Fin m, (Lp : Submodule F2 V) ≤ W i).card : ℝ) /
          Fintype.card (GrVertex (ell - 1) V) / 9 ≤ agr (hyperplaneTable W f F₀) := by
  have havgOnSubset {α : Type u} [DecidableEq α]
      (S T : Finset α) (hTS : T ⊆ S) (g : α → ℝ) (a : ℝ)
      (hg0 : ∀ x ∈ S, 0 ≤ g x) (hga : ∀ x ∈ T, a ≤ g x) :
      ((T.card : ℝ) / S.card) * a ≤ Probability.avgOn S g := by
    classical
    by_cases hS : S.card = 0
    · have hT : T.card = 0 := by
        have hSempty : S = ∅ := Finset.card_eq_zero.1 hS
        have hTempty : T = ∅ := Finset.subset_empty.1 (hSempty ▸ hTS)
        exact Finset.card_eq_zero.2 hTempty
      simp [Probability.avgOn, hS, hT]
    · rw [Probability.avgOn, dite_eq_right hS]
      have hsum : (T.card : ℝ) * a ≤ ∑ x ∈ S, g x := by
        calc
          (T.card : ℝ) * a = ∑ _x ∈ T, a := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ T, g x := Finset.sum_le_sum fun x hx => hga x hx
          _ ≤ ∑ x ∈ S, g x :=
            Finset.sum_le_sum_of_subset_of_nonneg hTS fun x hxS _ => hg0 x hxS
      calc
        ((T.card : ℝ) / S.card) * a = ((T.card : ℝ) * a) / S.card := by ring
        _ ≤ (∑ x ∈ S, g x) / S.card :=
          div_le_div_of_nonneg_right hsum (by positivity)
  let goodLp : GrVertex (ell - 1) V → Prop := fun Lp =>
    ∃! i : Fin m, (Lp : Submodule F2 V) ≤ W i
  let testValue : GrVertex (ell - 1) V → ℝ := fun Lp =>
    Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₁ =>
      Probability.avgOn (zoom ell (Lp : Submodule F2 V) ⊤) fun L₂ =>
        agreeOn (hyperplaneTable W f F₀) (Lp : Submodule F2 V) L₁ L₂
  have hagreeNonneg (Lp : Submodule F2 V) (L₁ L₂ : GrVertex ell V) :
      0 ≤ agreeOn (hyperplaneTable W f F₀) Lp L₁ L₂ := by
    unfold agreeOn
    split <;> positivity
  have hpoint (Lp : GrVertex (ell - 1) V) :
      (if goodLp Lp then (1 : ℝ) else 0) / 9 ≤ testValue Lp := by
    by_cases hu : goodLp Lp
    · rw [ite_eq_left hu]
      obtain ⟨i, hLpWi, hunique⟩ := hu
      let Z := zoom ell (Lp : Submodule F2 V) ⊤
      let A := zoom ell (Lp : Submodule F2 V) (W i)
      have hAZ : A ⊆ Z := by
        intro L hL
        exact mem_zoom.2 ⟨(mem_zoom.1 hL).1, le_top⟩
      let rho : ℝ := (A.card : ℝ) / Z.card
      have hrho : (1 : ℝ) / 3 ≤ rho := by
        exact one_third_le_extension_density_below_hyperplane hn (hW i) Lp.2 hLpWi
          (by omega) helln
      have hrho0 : 0 ≤ rho := le_trans (by norm_num) hrho
      have hinner (L₁ : GrVertex ell V) (hL₁ : L₁ ∈ A) :
          rho ≤ Probability.avgOn Z fun L₂ =>
            agreeOn (hyperplaneTable W f F₀) (Lp : Submodule F2 V) L₁ L₂ := by
        have hLpL₁ := (mem_zoom.1 hL₁).1
        have hiL₁ := (mem_zoom.1 hL₁).2
        have huL₁ : ∃! j : Fin m, (L₁ : Submodule F2 V) ≤ W j :=
          ⟨i, hiL₁, fun j hj => hunique j (hLpL₁.trans hj)⟩
        simpa [rho] using havgOnSubset (S := Z) (T := A) hAZ
          (g := fun L₂ => agreeOn (hyperplaneTable W f F₀)
            (Lp : Submodule F2 V) L₁ L₂) (a := 1)
          (fun L₂ _ => hagreeNonneg (Lp : Submodule F2 V) L₁ L₂)
          (fun L₂ hL₂ => by
            have hLpL₂ := (mem_zoom.1 hL₂).1
            have hiL₂ := (mem_zoom.1 hL₂).2
            have huL₂ : ∃! j : Fin m, (L₂ : Submodule F2 V) ≤ W j :=
              ⟨i, hiL₂, fun j hj => hunique j (hLpL₂.trans hj)⟩
            exact (agreeOn_hyperplaneTable W f F₀ hLpL₁ hLpL₂ huL₁ huL₂ hiL₁ hiL₂).ge)
      have houter : rho * rho ≤ testValue Lp := by
        simpa [testValue, Z, rho] using havgOnSubset (S := Z) (T := A) hAZ
          (g := fun L₁ => Probability.avgOn Z fun L₂ =>
            agreeOn (hyperplaneTable W f F₀) (Lp : Submodule F2 V) L₁ L₂) (a := rho)
          (fun L₁ _ => Probability.avgOn_nonneg_of_nonneg _ _ fun L₂ _ =>
            hagreeNonneg (Lp : Submodule F2 V) L₁ L₂)
          hinner
      nlinarith
    · rw [ite_eq_right hu, zero_div]
      exact Probability.avgOn_nonneg_of_nonneg _ _ fun L₁ _ =>
        Probability.avgOn_nonneg_of_nonneg _ _ fun L₂ _ =>
          hagreeNonneg (Lp : Submodule F2 V) L₁ L₂
  have hindicator := Probability.avg_dite_indicator (α := GrVertex (ell - 1) V) goodLp
  rw [agr, agrT]
  calc
    ((Finset.univ.filter fun Lp : GrVertex (ell - 1) V =>
        ∃! i : Fin m, (Lp : Submodule F2 V) ≤ W i).card : ℝ) /
          Fintype.card (GrVertex (ell - 1) V) / 9 =
        Probability.avg (fun Lp => if goodLp Lp then (1 : ℝ) else 0) / 9 := by
      rw [hindicator]
    _ = (1 / 9) * Probability.avg (fun Lp => if goodLp Lp then (1 : ℝ) else 0) := by ring
    _ = Probability.avg (fun Lp => (1 / 9) * (if goodLp Lp then (1 : ℝ) else 0)) :=
      (Probability.avg_mul_left _ _).symm
    _ = Probability.avg (fun Lp => (if goodLp Lp then (1 : ℝ) else 0) / 9) := by
      apply congrArg Probability.avg
      funext Lp
      ring
    _ ≤ Probability.avg testValue := Probability.avg_le_avg hpoint

open Boolean Grassmann
open Classical in
/-- **The inclusion–exclusion count for the coordinate family.** With `m = 2^(ell-6)`, at least a
`3/256` share of the `(ell-1)`-spaces lie in exactly one hyperplane. The estimate counts ordered
pairs, i.e. twice the unordered-pair correction term. The paper's §3.2 bound
`Pr[S] ≥ m 2^{-ℓ-1} - C(m,2) 2^{-2(ℓ+1)}` subtracts the pair term only once; the probability of
lying in exactly one hyperplane needs it twice, and the conclusion `Ω(1)` survives. -/
theorem three_mul_card_le_256_mul_card_unique_hyperplane
    [Fintype V] [Module.Finite F2 V] {n : ℕ}
    (W : Fin (2 ^ (ell - 6)) → Submodule F2 V)
    (hn : Module.finrank F2 V = n)
    (hW : ∀ i, Module.finrank F2 (W i) + 1 = n)
    (hpair : ∀ i j, i ≠ j →
      Module.finrank F2 (W i ⊓ W j : Submodule F2 V) + 2 = n)
    (hell : 6 ≤ ell) (helln : ell < n) :
    3 * Fintype.card (GrVertex (ell - 1) V) ≤
      256 * (Finset.univ.filter fun Lp : GrVertex (ell - 1) V =>
        ∃! i : Fin (2 ^ (ell - 6)), (Lp : Submodule F2 V) ≤ W i).card := by
  let M := 2 ^ (ell - 6)
  let N := Fintype.card (GrVertex (ell - 1) V)
  let S := grCard (n - 1) (ell - 1)
  let C := grCard (n - 2) (ell - 1)
  let E : Fin M → Finset (GrVertex (ell - 1) V) := fun i =>
    zoom (ell - 1) ⊥ (W i)
  let U := (Finset.univ.filter fun Lp : GrVertex (ell - 1) V =>
    ∃! i : Fin M, (Lp : Submodule F2 V) ≤ W i).card
  let P := ∑ i : Fin M, ∑ j : Fin M,
    if i = j then 0 else ((E i) ∩ (E j)).card
  have hN : N = grCard n (ell - 1) := by
    dsimp only [N]
    rw [← Nat.card_eq_fintype_card]
    exact card_grVertex_eq_grCard hn
  have hE (i : Fin M) : (E i).card = S := by
    rw [show E i = zoom (ell - 1) ⊥ (W i) by rfl, card_zoom_bot]
    dsimp only [S]
    have hi := hW i
    congr 2
    omega
  have hEpair (i j : Fin M) (hij : i ≠ j) : ((E i) ∩ (E j)).card = C := by
    have hinter : E i ∩ E j = zoom (ell - 1) ⊥ (W i ⊓ W j) := by
      ext L
      simp only [Finset.mem_inter, mem_zoom, E]
      constructor
      · rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩
        exact ⟨bot_le, le_inf hi hj⟩
      · rintro ⟨_, hijL⟩
        exact ⟨⟨bot_le, hijL.trans inf_le_left⟩,
          ⟨bot_le, hijL.trans inf_le_right⟩⟩
    rw [hinter, card_zoom_bot]
    dsimp only [C]
    have hp := hpair i j hij
    congr 2
    omega
  have hinc : M * S ≤ U + P := by
    have h := sum_card_le_card_existsUnique_add_pair E
    have hsum : (∑ i : Fin M, (E i).card) = M * S := by
      simp_rw [hE]
      simp
    have hunique :
        (Finset.univ.filter fun Lp : GrVertex (ell - 1) V => ∃! i : Fin M, Lp ∈ E i).card =
          U := by
      dsimp only [U]
      apply congrArg Finset.card
      ext Lp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, mem_zoom]
      constructor
      · rintro ⟨i, ⟨_, hi⟩, hui⟩
        exact ⟨i, hi, fun j hj => hui j ⟨bot_le, hj⟩⟩
      · rintro ⟨i, hi, hui⟩
        exact ⟨i, ⟨bot_le, hi⟩, fun j hj => hui j hj.2⟩
    rw [hsum, hunique] at h
    exact h
  have hsingle : N ≤ 2 ^ ell * S := by
    rw [hN]
    have h := grCard_le_pow_mul_hyperplane n (ell - 1) (by omega)
    simpa [S, show ell - 1 + 1 = ell by omega] using h
  have hpowM : 2 ^ ell = 64 * M := by
    dsimp only [M]
    rw [show 64 = 2 ^ 6 by norm_num, ← pow_add]
    congr 1
    omega
  have hA : N ≤ 64 * (M * S) := by
    calc
      N ≤ 2 ^ ell * S := hsingle
      _ = 64 * (M * S) := by rw [hpowM]; ring
  have hpairBase : C * 2 ^ (2 * (ell - 1)) ≤ 4 * N := by
    dsimp only [C]
    rw [hN]
    simpa using grCard_codim_le 2 n (ell - 1)
  have hPle : P ≤ M * M * C := by
    dsimp only [P]
    calc
      (∑ i : Fin M, ∑ j : Fin M, if i = j then 0 else ((E i) ∩ (E j)).card)
          ≤ ∑ _i : Fin M, ∑ _j : Fin M, C := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · simp [hij]
        · rw [ite_eq_right hij, hEpair i j hij]
      _ = M * M * C := by simp; ring
  have hPmul : P * 2 ^ (2 * (ell - 1)) ≤ M * M * (4 * N) := by
    calc
      P * 2 ^ (2 * (ell - 1)) ≤ (M * M * C) * 2 ^ (2 * (ell - 1)) :=
        Nat.mul_le_mul_right _ hPle
      _ = M * M * (C * 2 ^ (2 * (ell - 1))) := by ring
      _ ≤ M * M * (4 * N) := Nat.mul_le_mul_left _ hpairBase
  have hpowPair : 2 ^ (2 * (ell - 1)) = 1024 * (M * M) := by
    dsimp only [M]
    rw [show 1024 = 2 ^ 10 by norm_num, ← pow_add, ← pow_add]
    congr 1
    omega
  have hMpos : 0 < M * M := by
    dsimp only [M]
    positivity
  have hP1024 : 1024 * P ≤ 4 * N := by
    exact Nat.le_of_mul_le_mul_left (by
      calc
        (M * M) * (1024 * P) = P * 2 ^ (2 * (ell - 1)) := by rw [hpowPair]; ring
        _ ≤ M * M * (4 * N) := hPmul) hMpos
  have hP256 : 256 * P ≤ N := by
    have h4 : 4 * (256 * P) ≤ 4 * N := by
      simpa only [show 4 * (256 * P) = 1024 * P by ring] using hP1024
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
  have hmain : 3 * N ≤ 256 * U := by
    have hinc256 := Nat.mul_le_mul_left 256 hinc
    omega
  simpa [N, U, M] using hmain

open Boolean Grassmann
open Classical in
/-- **The complete geometric witness for the hyperplane example.**  For `ell ≥ 6`, the explicit
coordinate family is pairwise general and separated, and its hyperplane table passes the exact
agreement test above `1/1000` for every choice of the fallback table. -/
theorem exists_pairwiseGeneralHyperplaneFamily_complete (ell s : ℕ) (hell : 6 ≤ ell)
    (hdim : ell < 2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) :
    ∃ (W : Fin (2 ^ (ell - 6)) →
        Submodule F2 (Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2))
      (f : Fin (2 ^ (ell - 6)) →
        ((Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2) →ₗ[F2] F2)),
      (∀ i, Module.finrank F2 (W i) + 1 =
        2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) ∧
      (∀ i j, i ≠ j → Module.finrank F2
        (W i ⊓ W j : Submodule F2
          (Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2)) + 2 =
            2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) ∧
      (∀ i j, i ≠ j → ∃ v ∈ W i ⊓ W j, f i v ≠ f j v) ∧
      ∀ F₀ : Assignment ell
          (Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2),
        (1 : ℝ) / 1000 < agr (hyperplaneTable W f F₀) := by
  obtain ⟨W, f, hW, hpair, hsep⟩ :=
    exists_pairwiseGeneralHyperplaneFamily (2 ^ (ell - 6)) s
  refine ⟨W, f, hW, hpair, hsep, ?_⟩
  intro F₀
  let n := 2 ^ (ell - 6) + (2 ^ (ell - 6) + s)
  have hn : Module.finrank F2 (Fin n → F2) = n := Module.finrank_fin_fun F2
  have hcount := three_mul_card_le_256_mul_card_unique_hyperplane
    (ell := ell) (n := n) W hn hW hpair hell hdim
  have hcardPos : (0 : ℝ) < Fintype.card (GrVertex (ell - 1) (Fin n → F2)) := by
    exact_mod_cast (@Fintype.card_pos (GrVertex (ell - 1) (Fin n → F2)) _
      (grVertex_nonempty (by rw [hn]; omega)))
  have hdensity : (3 : ℝ) / 256 ≤
      ((Finset.univ.filter fun Lp : GrVertex (ell - 1) (Fin n → F2) =>
        ∃! i : Fin (2 ^ (ell - 6)),
          (Lp : Submodule F2 (Fin n → F2)) ≤ W i).card : ℝ) /
        Fintype.card (GrVertex (ell - 1) (Fin n → F2)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 256) hcardPos]
    have hcount' : 3 * Fintype.card (GrVertex (ell - 1) (Fin n → F2)) ≤
        (Finset.univ.filter fun Lp : GrVertex (ell - 1) (Fin n → F2) =>
          ∃! i : Fin (2 ^ (ell - 6)),
            (Lp : Submodule F2 (Fin n → F2)) ≤ W i).card * 256 := by
      dsimp only [n] at hcount ⊢
      simpa [mul_comm] using hcount
    exact_mod_cast hcount'
  have hagr := unique_density_div_nine_le_agr_hyperplaneTable
    (ell := ell) (n := n) W f F₀ hn hW (by omega) hdim
  have hconstant : (1 : ℝ) / 1000 < (3 / 256) / 9 := by norm_num
  linarith

open Boolean Grassmann
open Classical in
/-- **Why no global function can work, hyperplane version.**  The exact analogue of
`ZoomIn.le_ker_of_zoomInTable_eq`: on a space contained in exactly one `W_i`, agreement with a
global `g` forces `L ⊆ ker(f_i - g)`. -/
theorem le_ker_of_hyperplaneTable_eq (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2))
    (F₀ : Assignment ell V) {L : GrVertex ell V} {i : Fin m} {g : V →ₗ[F2] F2}
    (hu : ∃! j, (L : Submodule F2 V) ≤ W j) (hi : (L : Submodule F2 V) ≤ W i)
    (h : hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)) :
    (L : Submodule F2 V) ≤ LinearMap.ker (f i - g) := by
  rw [hyperplaneTable_eq_globalRes W f F₀ hu hi] at h
  intro v hv
  have hv' := congrArg (fun σ => σ ⟨v, hv⟩) h
  simp only [globalRes_apply] at hv'
  simp [LinearMap.mem_ker, hv']

open Boolean Grassmann
open Classical in
/-- The exact soundness partition for the hyperplane table.  An agreeing space is either in the
unique-hyperplane part, or the table used the fallback value `F₀` and that fallback value agrees.
-/
theorem card_hyperplaneTable_agree_le_fallback_add_unique
    (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2))
    (F₀ : Assignment ell V) (S : Finset (GrVertex ell V)) (g : V →ₗ[F2] F2) :
    (S.filter fun L : GrVertex ell V =>
        hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)).card ≤
      (S.filter fun L : GrVertex ell V => F₀ L = globalRes g (L : Submodule F2 V)).card +
      (S.filter fun L : GrVertex ell V =>
        (∃! i : Fin m, (L : Submodule F2 V) ≤ W i) ∧
          hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)).card := by
  let A : Finset (GrVertex ell V) := S.filter fun L : GrVertex ell V =>
    hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)
  let B : Finset (GrVertex ell V) := S.filter fun L : GrVertex ell V =>
    F₀ L = globalRes g (L : Submodule F2 V)
  let U : Finset (GrVertex ell V) := S.filter fun L : GrVertex ell V =>
    (∃! i : Fin m, (L : Submodule F2 V) ≤ W i) ∧
      hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)
  have hsub : A ⊆ B ∪ U := by
    intro L hL
    obtain ⟨hLS, heq⟩ := Finset.mem_filter.1 hL
    by_cases hu : ∃! i : Fin m, (L : Submodule F2 V) ≤ W i
    · exact Finset.mem_union_right B (Finset.mem_filter.2 ⟨hLS, hu, heq⟩)
    · apply Finset.mem_union_left U
      refine Finset.mem_filter.2 ⟨hLS, ?_⟩
      rw [hyperplaneTable, dite_eq_right hu] at heq
      exact heq
  change A.card ≤ B.card + U.card
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le B U)

open Grassmann Boolean
open Classical in
/-- On a top-window target, the `agreesWith` average is exactly the agreeing-cardinality ratio.
-/
theorem avgOn_agreesWith_top_eq_card [Finite V]
    (F : Assignment ell V) (S : Finset (GrVertex ell V))
    (g : V →ₗ[F2] F2) :
    Probability.avgOn S (agreesWith F ⟨⊤, globalRes g ⊤⟩) =
      ((S.filter fun L : GrVertex ell V =>
        F L = globalRes g (L : Submodule F2 V)).card : ℝ) / S.card := by
  have hfilter : (S.filter fun L : GrVertex ell V =>
      agreesWith F ⟨⊤, globalRes g ⊤⟩ L = 1) =
      S.filter fun L : GrVertex ell V =>
        F L = globalRes g (L : Submodule F2 V) := by
    ext L
    simp only [Finset.mem_filter]
    rw [agreesWith]
    simp
  by_cases hS : S.card = 0
  · have hEmpty : S = ∅ := Finset.card_eq_zero.mp hS
    simp [Probability.avgOn, hEmpty]
  · rw [Probability.avgOn, dite_eq_right hS, sum_agreesWith_eq_card', hfilter]

open Boolean Grassmann
open Classical in
/-- **The deterministic soundness contribution of the hyperplane table.**  For fixed `(Q,g)`,
the uniquely covered agreeing spaces contribute at most one codimension-one window density plus
`m` codimension-two window densities.  Pairwise separation is what permits only one exceptional
index whose local function agrees with `g` on its whole hyperplane. -/
theorem density_unique_hyperplaneTable_agree_le
    [Fintype V] [Module.Finite F2 V] {n q : ℕ}
    (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2)) (F₀ : Assignment ell V)
    (Q : GrVertex q V) (g : V →ₗ[F2] F2)
    (hn : Module.finrank F2 V = n) (hW : ∀ i, Module.finrank F2 (W i) + 1 = n)
    (hsep : ∀ i j, i ≠ j → ∃ v ∈ W i ⊓ W j, f i v ≠ f j v)
    (hq : q ≤ ell) (helln : ell ≤ n) :
    (((zoom ell (Q : Submodule F2 V) ⊤).filter fun L : GrVertex ell V =>
        (∃! i : Fin m, (L : Submodule F2 V) ≤ W i) ∧
          hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)).card : ℝ) /
        (zoom ell (Q : Submodule F2 V) ⊤).card ≤
      2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q))) := by
  let Z := zoom ell (Q : Submodule F2 V) ⊤
  let K : Fin m → Submodule F2 V := fun i => LinearMap.ker (f i - g)
  let H : Fin m → Submodule F2 V := fun i => W i ⊓ K i
  let T : Finset (GrVertex ell V) := Z.filter fun L : GrVertex ell V =>
    (∃! i : Fin m, (L : Submodule F2 V) ≤ W i) ∧
      hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)
  have hZnonempty : Z.Nonempty := by
    exact zoom_nonempty le_top (by rw [Q.2]; exact hq)
      (by rw [finrank_top, hn]; exact helln)
  have hZpos : (0 : ℝ) < Z.card := by
    exact_mod_cast Finset.card_pos.2 hZnonempty
  have hatMostOne : ∀ i j : Fin m, W i ≤ K i → W j ≤ K j → i = j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨v, hv, hvne⟩ := hsep i j hij
    have hvi := hi (Submodule.mem_inf.1 hv).1
    have hvj := hj (Submodule.mem_inf.1 hv).2
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hvi hvj
    exact hvne (hvi.trans hvj.symm)
  have hcodimTwo (i : Fin m) (hi : ¬ W i ≤ K i) :
      Module.finrank F2 (H i) + 2 = n := by
    have hWi := hW i
    have hphi : f i - g ≠ 0 := by
      intro hzero
      apply hi
      dsimp only [K]
      rw [hzero, LinearMap.ker_zero]
      exact le_top
    have hK : Module.finrank F2 (K i) + 1 = n := by
      dsimp only [K]
      rw [Grassmann.Counting.finrank_ker_add_one hphi, hn]
    have hsup : W i ⊔ K i = ⊤ := by
      have hstrict : W i < W i ⊔ K i := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        have hKWi : K i ≤ W i := by
          rw [heq]
          exact le_sup_right
        have hfin : Module.finrank F2 (K i) = Module.finrank F2 (W i) := by
          omega
        have heqKW : K i = W i :=
          Submodule.eq_of_le_of_finrank_eq hKWi hfin
        exact hi (by rw [← heqKW])
      have hlt := Submodule.finrank_lt_finrank_of_lt hstrict
      have hle : Module.finrank F2 ↑(W i ⊔ K i) ≤ Module.finrank F2 V :=
        Submodule.finrank_le _
      have hdim : Module.finrank F2 ↑(W i ⊔ K i) = n := by omega
      exact Submodule.eq_top_of_finrank_eq (by rw [hdim, hn])
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W i) (K i)
    rw [hsup, finrank_top, hn] at hdim
    dsimp only [H]
    omega
  have hdensityOne (i : Fin m) :
      ((zoom ell (Q : Submodule F2 V) (H i)).card : ℝ) / Z.card ≤
        2 / 2 ^ (ell - q) := by
    by_cases hQH : (Q : Submodule F2 V) ≤ H i
    · have hHWi : H i ≤ W i := inf_le_left
      have hsubset : zoom ell (Q : Submodule F2 V) (H i) ⊆
          zoom ell (Q : Submodule F2 V) (W i) := by
        intro L hL
        exact mem_zoom.2 ⟨(mem_zoom.1 hL).1, (mem_zoom.1 hL).2.trans hHWi⟩
      have hle : ((zoom ell (Q : Submodule F2 V) (H i)).card : ℝ) / Z.card ≤
          ((zoom ell (Q : Submodule F2 V) (W i)).card : ℝ) / Z.card := by
        apply div_le_div_of_nonneg_right _ hZpos.le
        exact_mod_cast Finset.card_le_card hsubset
      exact hle.trans (by
        simpa [Z] using density_zoom_below_le (hQH.trans hHWi) Q.2 hq hn (hW i) helln)
    · have hempty : zoom ell (Q : Submodule F2 V) (H i) = ∅ := by
        apply Finset.subset_empty.1
        intro L hL
        exact (hQH ((mem_zoom.1 hL).1.trans (mem_zoom.1 hL).2)).elim
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hdensityTwo (i : Fin m) (hi : ¬ W i ≤ K i) :
      ((zoom ell (Q : Submodule F2 V) (H i)).card : ℝ) / Z.card ≤
        4 / 2 ^ (2 * (ell - q)) := by
    by_cases hQH : (Q : Submodule F2 V) ≤ H i
    · simpa [Z, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num] using
        (density_zoom_below_codim_le (ell := ell) (q := q) (n := n) (c := 2)
          hQH Q.2 hq hn (hcodimTwo i hi) helln)
    · have hempty : zoom ell (Q : Submodule F2 V) (H i) = ∅ := by
        apply Finset.subset_empty.1
        intro L hL
        exact (hQH ((mem_zoom.1 hL).1.trans (mem_zoom.1 hL).2)).elim
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hsub : T ⊆ Finset.univ.biUnion fun i : Fin m =>
      zoom ell (Q : Submodule F2 V) (H i) := by
    intro L hL
    obtain ⟨hLZ, hu, heq⟩ := Finset.mem_filter.1 hL
    have hu' := hu
    obtain ⟨i, hiL, _⟩ := hu
    have hker := le_ker_of_hyperplaneTable_eq W f F₀ hu' hiL heq
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
      mem_zoom.2 ⟨(mem_zoom.1 hLZ).1, le_inf hiL hker⟩⟩
  have hcard : T.card ≤ ∑ i : Fin m, (zoom ell (Q : Submodule F2 V) (H i)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hratio : (T.card : ℝ) / Z.card ≤
      ∑ i : Fin m, ((zoom ell (Q : Submodule F2 V) (H i)).card : ℝ) / Z.card := by
    calc
      (T.card : ℝ) / Z.card ≤
          (∑ i : Fin m, ((zoom ell (Q : Submodule F2 V) (H i)).card : ℝ)) / Z.card := by
        apply div_le_div_of_nonneg_right _ hZpos.le
        exact_mod_cast hcard
      _ = _ := by rw [Finset.sum_div]
  refine le_trans hratio ?_
  by_cases hex : ∃ i : Fin m, W i ≤ K i
  · obtain ⟨i₀, hi₀⟩ := hex
    have hrest : ∀ i : Fin m, i ≠ i₀ → ¬ W i ≤ K i := by
      intro i hii hi
      exact hii (hatMostOne i i₀ hi hi₀)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    calc
      (∑ i ∈ Finset.univ.erase i₀,
          ((zoom ell (Q : Submodule F2 V) (H i)).card : ℝ) / Z.card) +
          ((zoom ell (Q : Submodule F2 V) (H i₀)).card : ℝ) / Z.card
          ≤ (∑ _i ∈ Finset.univ.erase i₀, 4 / 2 ^ (2 * (ell - q))) +
            2 / 2 ^ (ell - q) := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro i hi
          exact hdensityTwo i (hrest i (Finset.ne_of_mem_erase hi))
        · exact hdensityOne i₀
      _ ≤ 2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcardErase : (Finset.univ.erase i₀).card ≤ m := by simp
        have hmul := mul_le_mul_of_nonneg_right
          (show ((Finset.univ.erase i₀).card : ℝ) ≤ m by exact_mod_cast hcardErase)
          (by positivity : (0 : ℝ) ≤ 4 / 2 ^ (2 * (ell - q)))
        linarith
  · push Not at hex
    calc
      (∑ i : Fin m, ((zoom ell (Q : Submodule F2 V) (H i)).card : ℝ) / Z.card)
          ≤ ∑ _i : Fin m, 4 / 2 ^ (2 * (ell - q)) := by
        apply Finset.sum_le_sum
        intro i _
        exact hdensityTwo i (hex i)
      _ ≤ 2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnonneg : (0 : ℝ) ≤ 2 / 2 ^ (ell - q) := by positivity
        linarith

/-- The `Finset.filter` analogue of `ite_decidable_irrel`: filters by the same predicate with
different `DecidablePred` instances have the same cardinality bounds. -/
private lemma filter_card_congr {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) (k : ℕ) :
    (@Finset.filter α p d₁ s).card < k ↔ (@Finset.filter α p d₂ s).card < k := by
  rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable]

open Boolean Grassmann
open Classical in
/-- **A single fallback table is sparse on every `q`-zoom.**  Put
`N = |Zoom[Q,X]| = grCard (n-q) (ell-q)` and `k = ⌊N/d⌋+1`.  If `3d ≤ 2^a` and the
remaining exponent beats the `2^(nq)` choices of `Q` and `2^n` global linear functions, the
binomial tail and a union bound choose one table with fewer than `k` matches for every `(Q,g)`.
-/
theorem exists_zoom_sparse_fallback (n q ell d a : ℕ) (hq : q ≤ ell)
    (hd : 1 ≤ d) (hbase : 3 * d ≤ 2 ^ a)
    (hbudget : n * (q + 1) + a * (grCard (n - q) (ell - q) / d + 1) <
      ell * (grCard (n - q) (ell - q) / d + 1)) :
    ∃ F₀ : Assignment ell (Fin n → F2),
      ∀ (Q : GrVertex q (Fin n → F2)) (g : (Fin n → F2) →ₗ[F2] F2),
        ((zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤).filter fun L =>
          F₀ L = globalRes g (L : Submodule F2 (Fin n → F2))).card <
            grCard (n - q) (ell - q) / d + 1 := by
  let N := grCard (n - q) (ell - q)
  let k := N / d + 1
  let : Fintype ((Fin n → F2) →ₗ[F2] F2) := Fintype.ofFinite _
  let I := GrVertex q (Fin n → F2) × ((Fin n → F2) →ₗ[F2] F2)
  let S : I → Finset (GrVertex ell (Fin n → F2)) := fun p =>
    zoom ell (p.1 : Submodule F2 (Fin n → F2)) ⊤
  let t : I → ∀ L : GrVertex ell (Fin n → F2), VertexFun L := fun p L =>
    globalRes p.2 (L : Submodule F2 (Fin n → F2))
  have hScard (p : I) : (S p).card = N := by
    dsimp only [S, N]
    rw [card_zoom_eq_grCard le_top p.1.2 hq, finrank_top,
      Module.finrank_fin_fun]
  have hlinear : Fintype.card ((Fin n → F2) →ₗ[F2] F2) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F2)
        (V := (Fin n → F2) →ₗ[F2] F2)]
    simp
  have hIcard : Fintype.card I ≤ 2 ^ (n * (q + 1)) := by
    dsimp only [I]
    rw [Fintype.card_prod, hlinear, ← Nat.card_eq_fintype_card,
      card_grVertex_eq_grCard (Module.finrank_fin_fun F2)]
    calc
      grCard n q * 2 ^ n ≤ 2 ^ (n * q) * 2 ^ n :=
        Nat.mul_le_mul_right _ (grCard_le_two_pow_mul n q)
      _ = 2 ^ (n * q + n) := by rw [← pow_add]
      _ = 2 ^ (n * (q + 1)) := by simp [mul_add]
  have hchoose : N.choose k ≤ (3 * d) ^ k := by
    simpa [k] using choose_div_add_one_le N d hd
  have htail : (∑ p : I, (S p).card.choose k) < (2 ^ ell) ^ k := by
    calc
      (∑ p : I, (S p).card.choose k) = Fintype.card I * N.choose k := by
        simp only [hScard, Finset.sum_const, Finset.card_univ]
        simp
      _ ≤ 2 ^ (n * (q + 1)) * (3 * d) ^ k := Nat.mul_le_mul hIcard hchoose
      _ ≤ 2 ^ (n * (q + 1)) * (2 ^ a) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase k)
      _ = 2 ^ (n * (q + 1) + a * k) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (ell * k) := Nat.pow_lt_pow_right (by norm_num) (by simpa [k, N] using hbudget)
      _ = (2 ^ ell) ^ k := by rw [pow_mul]
  obtain ⟨F₀, hF₀⟩ := exists_good_table_family S t k htail
  refine ⟨F₀, fun Q g => ?_⟩
  -- `hF₀`'s filter carries the `DecidablePred` instance of `exists_good_table_family`;
  -- `filter_card_congr` identifies it with the one in the goal.
  exact (filter_card_congr _ _ _ _ _).mp (hF₀ (Q, g))

open Boolean Grassmann
open Classical in
/-- The parameter choice used by the Section 3.2 counterexample. In the range `q+4 < ell/2`, take
`d = 2^(ell/2-q-3)`. The Grassmann lower bound makes every zoom window large enough that
`exists_zoom_sparse_fallback` applies, giving one fallback table sparse on every `(Q,g)` window in
every ambient dimension `n` with `3*ell ≤ n`. -/
theorem exists_zoom_sparse_fallback_chosen (q ell n : ℕ) (hell : 6 ≤ ell)
    (hnarrow : q + 4 < ell / 2) (hn3 : 3 * ell ≤ n) :
    ∃ F₀ : Assignment ell (Fin n → F2),
      ∀ (Q : GrVertex q (Fin n → F2)) (g : (Fin n → F2) →ₗ[F2] F2),
        ((zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤).filter fun L =>
          F₀ L = globalRes g (L : Submodule F2 (Fin n → F2))).card <
            grCard (n - q) (ell - q) / 2 ^ (ell / 2 - q - 3) + 1 := by
  let r := ell - q
  let b := ell / 2 - q - 3
  let d := 2 ^ b
  let a := b + 2
  let N := grCard (n - q) r
  let k := N / d + 1
  have hq : q ≤ ell := by omega
  have helln : ell ≤ n := by omega
  have hr : 2 ≤ r := by dsimp only [r]; omega
  have hd : 1 ≤ d := by dsimp only [d]; exact Nat.one_le_two_pow
  have hbase : 3 * d ≤ 2 ^ a := by
    calc
      3 * d ≤ 4 * d := Nat.mul_le_mul_right d (by norm_num)
      _ = 2 ^ a := by
        dsimp only [d, a]
        rw [show 4 = 2 ^ (2 : ℕ) by norm_num, ← pow_add]
        ring
  have hpow : 2 ^ (r * (n - ell)) ≤ N := by
    have h := pow_le_grCard r (n - q) (by omega)
    have hsub : n - q - r = n - ell := by dsimp only [r]; omega
    rw [hsub] at h
    simpa only [N] using h
  have hexp : n + ell ≤ r * (n - ell) := by
    have hlin : n + ell ≤ 2 * (n - ell) := by omega
    exact hlin.trans (Nat.mul_le_mul_right (n - ell) hr)
  have hndN : n * d ≤ N := by
    have hnPow : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
    have hb : b ≤ ell := by dsimp only [b]; omega
    have hdPow : d ≤ 2 ^ ell := by
      dsimp only [d]
      exact Nat.pow_le_pow_right (by norm_num) hb
    calc
      n * d ≤ 2 ^ n * 2 ^ ell := Nat.mul_le_mul hnPow hdPow
      _ = 2 ^ (n + ell) := by rw [← pow_add]
      _ ≤ 2 ^ (r * (n - ell)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ N := hpow
  have hnk : n < k := by
    have hnDiv : n ≤ N / d := (Nat.le_div_iff_mul_le (by positivity)).2 hndN
    dsimp only [k]
    omega
  have haell : a + (q + 1) ≤ ell := by
    dsimp only [a, b]
    omega
  have hbudget : n * (q + 1) + a * k < ell * k := by
    have hfirst : n * (q + 1) < k * (q + 1) :=
      Nat.mul_lt_mul_of_pos_right hnk (by omega)
    calc
      n * (q + 1) + a * k < k * (q + 1) + a * k := Nat.add_lt_add_right hfirst _
      _ = (a + (q + 1)) * k := by ring
      _ ≤ ell * k := Nat.mul_le_mul_right k haell
  have hselect := exists_zoom_sparse_fallback n q ell d a hq hd hbase (by
    simpa only [N, k, r] using hbudget)
  simpa only [N, k, d, b, r] using hselect

/-- The arithmetic inequality concluding the Section 3.2 soundness bound, for `q + 4 < ell/2`:
the fallback term `1/d` and the codimension-one and codimension-two terms together are at most
`2^q · 16 / 2^(ell/2)`. -/
theorem hyperplane_soundness_endpoint (q ell : ℕ) (hnarrow : q + 4 < ell / 2) :
    let m := 2 ^ (ell - 6)
    let d := 2 ^ (ell / 2 - q - 3)
    (1 : ℝ) / d + (2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q)))) ≤
      2 ^ q * 16 / 2 ^ (ell / 2) := by
  dsimp only
  let m := 2 ^ (ell - 6)
  let b := ell / 2 - q - 3
  let d := 2 ^ b
  let e := ell - q
  have hbadd : b + q + 3 = ell / 2 := by dsimp only [b]; omega
  have hb1 : b + 2 ≤ e := by dsimp only [b, e]; omega
  have hb2 : 3 + b + (ell - 6) ≤ 2 * e := by dsimp only [b, e]; omega
  have hden1 : (4 : ℝ) * d ≤ 2 ^ e := by
    exact_mod_cast (show 4 * d ≤ 2 ^ e by
      dsimp only [d]
      rw [show 4 = 2 ^ (2 : ℕ) by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by simpa [add_comm] using hb1))
  have hterm1 : (2 : ℝ) / 2 ^ e ≤ 1 / (2 * d) := by
    calc
      (2 : ℝ) / 2 ^ e ≤ 2 / (4 * d) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden1
      _ = 1 / (2 * d) := by field_simp; ring
  have hden2 : (8 : ℝ) * d * m ≤ 2 ^ (2 * e) := by
    exact_mod_cast (show 8 * d * m ≤ 2 ^ (2 * e) by
      dsimp only [d, m]
      rw [show 8 = 2 ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hb2)
  have hmpos : (0 : ℝ) < m := by dsimp only [m]; positivity
  have hterm2 : (m : ℝ) * (4 / 2 ^ (2 * e)) ≤ 1 / (2 * d) := by
    rw [mul_div_assoc']
    calc
      (m : ℝ) * 4 / 2 ^ (2 * e) ≤ m * 4 / (8 * d * m) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
      _ = 1 / (2 * d) := by field_simp [ne_of_gt hmpos]; ring
  have htarget : (2 : ℝ) / d = 2 ^ q * 16 / 2 ^ (ell / 2) := by
    dsimp only [d]
    push_cast
    rw [← hbadd, pow_add, pow_add]
    field_simp
    ring
  have hmain : (1 : ℝ) / d + (2 / 2 ^ e + m * (4 / 2 ^ (2 * e))) ≤
      2 ^ q * 16 / 2 ^ (ell / 2) := by
    calc
      (1 : ℝ) / d + (2 / 2 ^ e + m * (4 / 2 ^ (2 * e)))
          ≤ 1 / d + (1 / (2 * d) + 1 / (2 * d)) :=
        add_le_add le_rfl (add_le_add hterm1 hterm2)
      _ = 2 / d := by field_simp; ring
      _ = 2 ^ q * 16 / 2 ^ (ell / 2) := htarget
  dsimp only [d, m, e, b] at hmain
  push_cast at hmain
  exact hmain

open Boolean Grassmann
open Classical in
/-- **The per-`i` half of the `2^{-ℓ/2}` bound of Section 3.2.**  For a fixed index `i` with
`f_i ≠ g`, the `ℓ`-spaces that sit in `W_i` and in no other `W_j` and on which the table agrees
with `g` all lie inside the single hyperplane `ker(f_i - g)`, hence form at most a `2·2^{-ℓ}`
fraction of `Gr(X,ℓ)`.

The completed `hyperplane_counterexample` uses the stronger simultaneous bound
`density_unique_hyperplaneTable_agree_le`, together with a fallback table sparse in every
`(Q,g)` window. -/
theorem density_hyperplaneTable_agree_le [Fintype V] [Module.Finite F2 V] {n : ℕ}
    (W : Fin m → Submodule F2 V) (f : Fin m → (V →ₗ[F2] F2)) (F₀ : Assignment ell V)
    (g : V →ₗ[F2] F2) {i : Fin m} (hi : f i ≠ g)
    (hn : Module.finrank F2 V = n) (helln : ell ≤ n) :
    ((Finset.univ.filter fun L : GrVertex ell V =>
        (∃! j, (L : Submodule F2 V) ≤ W j) ∧ (L : Submodule F2 V) ≤ W i ∧
          hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V)).card : ℝ)
      / Nat.card (GrVertex ell V) ≤ 2 / 2 ^ ell := by
  classical
  refine le_trans ?_ (density_below_ker (φ := f i - g) (sub_ne_zero.2 hi) hn helln)
  have hsub : (Finset.univ.filter fun L : GrVertex ell V =>
      (∃! j, (L : Submodule F2 V) ≤ W j) ∧ (L : Submodule F2 V) ≤ W i ∧
        hyperplaneTable W f F₀ L = globalRes g (L : Submodule F2 V))
      ⊆ zoom ell ⊥ (LinearMap.ker (f i - g)) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hu, hiL, heq⟩ := hL.2
    exact mem_zoom.2 ⟨bot_le, le_ker_of_hyperplaneTable_eq W f F₀ hu hiL heq⟩
  gcongr

end Hyperplane

/-! ## The refutations

Each refutation splits in two. The **construction** theorems (`zoomIn_counterexample` and
`hyperplane_counterexample`) carry the quantitative content of the corresponding sections;
`not_speculation1` and `not_speculation2` turn them into `¬ Speculation1` and `¬ Speculation2`.

The second step uses the *quantifier order* of the speculations, which is why a construction with
a bound decaying in `ℓ` suffices. In `Speculation1` the tolerance `δ'` is chosen before `ℓ`, so it
is enough to make the global agreement smaller than any prescribed `δ' > 0` once `ℓ` is large.
In `Speculation2` the same is true of `δ'`, and the fraction `α` is *also* chosen before `ℓ`, so
`α ell` may be arbitrarily small. The refutation therefore cannot merely make the fraction of good
zoom-ins small; it must make it exactly zero, i.e. rule out every `q`-dimensional `Q` at once.
That is why `hyperplane_counterexample` quantifies over all `Q` and all `g` rather than over most
`Q`.
-/

/-- **The zoom-in construction of Section 3.1, quantitatively.**  For every `ℓ ≥ 1` there is an
ambient dimension `n` and a table for `Gr(F₂ⁿ, ℓ)` that passes the agreement test with constant
probability while being consistent with *every* global linear function on only a `16·2^{-ℓ}`
fraction of `Gr(F₂ⁿ, ℓ)`.

The witness is `zoomInTable ν dotFun` in dimension `n = 8ℓ + 100`.  The minimum of every
nonempty set is uniform under the random numbering, which gives mean test agreement at least
`1/8` and leaves at least a `1/16` fraction of numberings with agreement above `1/1000`.

For soundness, `avg_bad_globalAgreement_zoomInTable_dotFun_chosen_le` applies the shared-order
permutation concentration theorem to each coordinate functional.  Its bad fraction is at most
`2^(-n-5)`.  Every global linear functional is a coordinate dot product, so the union bound over
the `2^n` coordinates is at most `1/32`.  It therefore cannot cover the `1/16` completeness-good
set, and one numbering satisfies completeness and all global soundness inequalities at once.
The case `ℓ = 1` is discharged separately by the globally consistent zero assignment. -/
theorem zoomIn_counterexample (ell : ℕ) (hell : 1 ≤ ell) :
    ∃ (n : ℕ) (F : Assignment ell (Fin n → F2)),
      (1 : ℝ) / 1000 < agr F ∧
      ∀ g : (Fin n → F2) →ₗ[F2] F2, globalAgreement F g ≤ 16 / 2 ^ ell := by
  by_cases hell2 : 2 ≤ ell
  · let n := 8 * ell + 100
    let table : Numbering (Fin n → F2) → Assignment ell (Fin n → F2) := fun ν =>
      ZoomIn.zoomInTable ν (fun x => ThreeLin.dotFun x)
    let good : Numbering (Fin n → F2) → ℝ := fun ν =>
      if (1 : ℝ) / 1000 < agr (table ν) then 1 else 0
    let badAt : (Fin n → F2) → Numbering (Fin n → F2) → ℝ := fun x ν =>
      if 16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν then 1 else 0
    let badAny : Numbering (Fin n → F2) → ℝ := fun ν =>
      if ∃ x : Fin n → F2,
        16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν
      then 1 else 0
    have hgoodCard := ZoomIn.card_good_numberings_zoomInTable
      (V := Fin n → F2) (ell := ell) (fun x => ThreeLin.dotFun x) hell2 (by
        dsimp only [n]
        simp
        omega)
    have hsumGood : (∑ ν : Numbering (Fin n → F2), good ν) =
        ((Finset.univ.filter fun ν : Numbering (Fin n → F2) =>
          (1 : ℝ) / 1000 < agr (table ν)).card : ℝ) := by
      dsimp only [good]
      rw [Finset.sum_boole]
    have hnumberingsPos : (0 : ℝ) < Fintype.card (Numbering (Fin n → F2)) := by
      exact_mod_cast (@Fintype.card_pos (Numbering (Fin n → F2)) _ ⟨Fintype.equivFin _⟩)
    have hgoodAvg : (1 : ℝ) / 16 ≤ Probability.avg good := by
      rw [Probability.avg, hsumGood]
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hnumberingsPos]
      have hcast : (Fintype.card (Numbering (Fin n → F2)) : ℝ) ≤
          16 * (Finset.univ.filter fun ν : Numbering (Fin n → F2) =>
            (1 : ℝ) / 1000 < agr (table ν)).card := by
        exact_mod_cast hgoodCard
      nlinarith
    have hbadAt (x : Fin n → F2) : Probability.avg (badAt x) ≤
        1 / (2 : ℝ) ^ (n + 5) := by
      simpa [badAt, n] using
        (ZoomIn.avg_bad_globalAgreement_zoomInTable_dotFun_chosen_le ell hell
          (ThreeLin.dotFun x))
    have hbadPoint (ν : Numbering (Fin n → F2)) :
        badAny ν ≤ ∑ x : Fin n → F2, badAt x ν := by
      by_cases hb : ∃ x : Fin n → F2,
          16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν
      · obtain ⟨x, hx⟩ := hb
        have hxval : badAt x ν = 1 := by simp [badAt, hx]
        calc
          badAny ν = 1 := by
            change (if ∃ x : Fin n → F2,
              16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν
            then 1 else 0) = 1
            rw [ite_eq_left ⟨x, hx⟩]
          _ = badAt x ν := hxval.symm
          _ ≤ ∑ y : Fin n → F2, badAt y ν := by
            apply Finset.single_le_sum (fun y _ => ?_) (Finset.mem_univ x)
            by_cases hy : 16 / 2 ^ ell <
                ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun y) ν <;>
              simp [badAt, hy]
      · rw [show badAny ν = 0 by
          change (if ∃ x : Fin n → F2,
            16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν
          then 1 else 0) = 0
          rw [ite_eq_right hb]]
        apply Finset.sum_nonneg
        intro x _
        by_cases hx : 16 / 2 ^ ell <
            ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν <;>
          simp [badAt, hx]
    have hbadAvg : Probability.avg badAny ≤ (1 : ℝ) / 32 := by
      calc
        Probability.avg badAny ≤ Probability.avg (fun ν => ∑ x : Fin n → F2, badAt x ν) :=
          Probability.avg_le_avg hbadPoint
        _ = ∑ x : Fin n → F2, Probability.avg (badAt x) := Probability.avg_sum_comm _
        _ ≤ ∑ _x : Fin n → F2, (1 / (2 : ℝ) ^ (n + 5)) := by
          apply Finset.sum_le_sum
          intro x _
          exact hbadAt x
        _ = (1 : ℝ) / 32 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.card_univ]
          rw [show Fintype.card (Fin n → F2) = 2 ^ n by simp]
          push_cast
          rw [pow_add]
          field_simp
          norm_num [n, pow_add]
    have hexists : ∃ ν : Numbering (Fin n → F2),
        (1 : ℝ) / 1000 < agr (table ν) ∧
        ¬ ∃ x : Fin n → F2,
          16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν := by
      by_contra hnone
      push Not at hnone
      have hpoint : ∀ ν : Numbering (Fin n → F2), good ν ≤ badAny ν := by
        intro ν
        by_cases hg : (1 : ℝ) / 1000 < agr (table ν)
        · have hb := hnone ν hg
          rw [show good ν = 1 by rw [show good ν =
            (if (1 : ℝ) / 1000 < agr (table ν) then 1 else 0) by rfl, ite_eq_left hg]]
          rw [show badAny ν = 1 by
            change (if ∃ x : Fin n → F2,
              16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν
            then 1 else 0) = 1
            rw [ite_eq_left hb]]
        · rw [show good ν = 0 by rw [show good ν =
            (if (1 : ℝ) / 1000 < agr (table ν) then 1 else 0) by rfl, ite_eq_right hg]]
          by_cases hb : ∃ x : Fin n → F2,
              16 / 2 ^ ell < ZoomIn.zoomInAgreementStatistic ell (ThreeLin.dotFun x) ν <;>
            simp [badAny, hb]
      have havgLe := Probability.avg_le_avg hpoint
      linarith
    obtain ⟨ν, hgood, hsound⟩ := hexists
    refine ⟨n, table ν, hgood, ?_⟩
    intro g
    obtain ⟨x, hx⟩ := ZoomIn.exists_dotFun_eq_zoomIn g
    rw [← hx]
    exact le_of_not_gt (not_exists.mp hsound x)
  · have hellEq : ell = 1 := by omega
    subst ell
    let F : Assignment 1 (Fin 1 → F2) := globalAssignment (ell := 1) 0
    refine ⟨1, F, ?_, ?_⟩
    · have hagr : agr F = 1 := by
        change agr (globalAssignment (ell := 1) (0 : (Fin 1 → F2) →ₗ[F2] F2)) = 1
        rw [agr]
        exact agrT_globalAssignment 0 (by omega) (by simp)
      rw [hagr]
      norm_num
    · intro g
      have hvertex : Nonempty (GrVertex 1 (Fin 1 → F2)) := grVertex_nonempty (by simp)
      let : Nonempty (GrVertex 1 (Fin 1 → F2)) := hvertex
      calc
        globalAgreement F g ≤ Probability.avg (fun _ : GrVertex 1 (Fin 1 → F2) => 1) := by
          apply Probability.avg_le_avg
          intro L
          split_ifs <;> norm_num
        _ = 1 := Probability.avg_const 1
        _ ≤ 16 / 2 ^ (1 : ℕ) := by norm_num

/-- **The first speculation is false.** Since `δ'` is chosen before `ℓ`, an `ℓ` with
`16·2^{-ℓ} < δ'` defeats it, by `zoomIn_counterexample`. -/
theorem not_speculation1 : ¬ Speculation1 := by
  intro hspec
  obtain ⟨δ', hδ'pos, hδ'⟩ := hspec (1 / 1000) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / δ')
  obtain ⟨n, F, hagr, hglob⟩ := zoomIn_counterexample (max N 1) (le_max_right _ _)
  obtain ⟨g, hg⟩ := hδ' (max N 1) (Fin n → F2) F hagr
  have hNle : (N : ℝ) ≤ 2 ^ (max N 1) := by
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    refine h1.trans ?_
    exact pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hposp : (0 : ℝ) < 2 ^ (max N 1) := by positivity
  have h2 : (16 : ℝ) < 2 ^ (max N 1) * δ' := by
    have := hN.trans_le hNle
    rwa [div_lt_iff₀ hδ'pos] at this
  have hkey : (16 : ℝ) / 2 ^ (max N 1) < δ' := by
    rw [div_lt_iff₀ hposp]
    linarith
  linarith [hglob g]

/-- **The hyperplane construction of Section 3.2, quantitatively.**  For every `q ≤ ℓ` there is a
table passing the agreement test with constant probability such that **no** `q`-dimensional
zoom-in `Q` and no global linear function `g` are consistent on more than a `2^q·16·2^{-ℓ/2}`
fraction of `Zoom[Q,X]`.

The "no `Q` at all" form is what the refutation needs: the fraction `α` in `Speculation2` is chosen
before `ℓ`, so bounding the fraction of good `Q` by anything positive is not enough.

Proof outline.  For `ℓ ≥ 6` take `m = 2^(ℓ-6)` hyperplanes `W_i` in general position, with
functionals `f_i` separated on pairwise intersections, in dimension `n = 2m + 3ℓ`
(`Hyperplane.exists_pairwiseGeneralHyperplaneFamily_complete`).  If `q + 4 < ℓ/2`, choose the
fallback table `F₀` so that it agrees with no global function on more than a `1/2^(ℓ/2-q-3)`
fraction of any zoom window (`Hyperplane.exists_zoom_sparse_fallback_chosen`).  The agreeing
`ℓ`-spaces of `Zoom[Q,X]` then split into fallback spaces and spaces lying in a unique `W_i`
(`Hyperplane.card_hyperplaneTable_agree_le_fallback_add_unique`); the second part is bounded by
`Hyperplane.density_unique_hyperplaneTable_agree_le`, and the two bounds are combined in
`Hyperplane.hyperplane_soundness_endpoint`.  When `q + 4 ≥ ℓ/2` or `ℓ < 6`, the bound
`2^q·16·2^{-ℓ/2}` is at least `1` and holds trivially. -/
theorem hyperplane_counterexample (q ell : ℕ) (hq : q ≤ ell) (hell : 1 ≤ ell) :
    ∃ (n : ℕ) (F : Assignment ell (Fin n → F2)),
      (1 : ℝ) / 1000 ≤ agr F ∧
      ∀ (Q : GrVertex q (Fin n → F2)) (g : (Fin n → F2) →ₗ[F2] F2),
        Probability.avgOn (zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤)
          (agreesWith F ⟨⊤, globalRes g ⊤⟩) ≤ 2 ^ q * 16 / 2 ^ (ell / 2) := by
  classical
  by_cases hell6 : 6 ≤ ell
  · let m := 2 ^ (ell - 6)
    let n := m + (m + 3 * ell)
    have hmpos : 0 < m := by dsimp only [m]; positivity
    have helln : ell ≤ n := by dsimp only [n]; omega
    obtain ⟨W, f, hW, hpair, hsep, hcomplete⟩ :=
      Hyperplane.exists_pairwiseGeneralHyperplaneFamily_complete ell (3 * ell) hell6 (by
        omega)
    by_cases hnarrow : q + 4 < ell / 2
    · obtain ⟨F₀, hF₀⟩ := Hyperplane.exists_zoom_sparse_fallback_chosen q ell n hell6 hnarrow (by
        dsimp only [n]
        omega)
      let F := Hyperplane.hyperplaneTable W f F₀
      refine ⟨n, F, (hcomplete F₀).le, ?_⟩
      intro Q g
      let Z := zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤
      let B := Z.filter fun L : GrVertex ell (Fin n → F2) =>
        F₀ L = globalRes g (L : Submodule F2 (Fin n → F2))
      let U := Z.filter fun L : GrVertex ell (Fin n → F2) =>
        (∃! i : Fin m, (L : Submodule F2 (Fin n → F2)) ≤ W i) ∧
          F L = globalRes g (L : Submodule F2 (Fin n → F2))
      let N := grCard (n - q) (ell - q)
      let d := 2 ^ (ell / 2 - q - 3)
      have hZcard : Z.card = N := by
        dsimp only [Z, N]
        rw [card_zoom_eq_grCard le_top Q.2 hq, finrank_top,
          Module.finrank_fin_fun]
      have hNpos : 0 < N := grCard_pos (by omega)
      have hZpos : (0 : ℝ) < Z.card := by exact_mod_cast (hZcard.symm ▸ hNpos)
      have hBcard : B.card ≤ N / d := by
        have h := hF₀ Q g
        change B.card < N / d + 1 at h
        omega
      have hBd : B.card * d ≤ N :=
        (Nat.mul_le_mul_right d hBcard).trans (Nat.div_mul_le_self N d)
      have hBdensity : (B.card : ℝ) / Z.card ≤ 1 / d := by
        rw [hZcard, div_le_div_iff₀ (by exact_mod_cast hNpos) (by positivity : (0 : ℝ) < d)]
        norm_num
        exact_mod_cast hBd
      have hUdensity : (U.card : ℝ) / Z.card ≤
          2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q))) := by
        simpa only [U, Z, F, n] using
          (Hyperplane.density_unique_hyperplaneTable_agree_le W f F₀ Q g
            (Module.finrank_fin_fun F2) hW hsep hq helln)
      have hpart := Hyperplane.card_hyperplaneTable_agree_le_fallback_add_unique
        W f F₀ Z g
      have hpartR :
          (((Z.filter fun L : GrVertex ell (Fin n → F2) =>
            F L = globalRes g (L : Submodule F2 (Fin n → F2))).card : ℕ) : ℝ) ≤
            B.card + U.card := by
        exact_mod_cast (by simpa only [B, U, F] using hpart)
      rw [Hyperplane.avgOn_agreesWith_top_eq_card]
      calc
        (((Z.filter fun L : GrVertex ell (Fin n → F2) =>
            F L = globalRes g (L : Submodule F2 (Fin n → F2))).card : ℝ) / Z.card)
            ≤ ((B.card : ℝ) + U.card) / Z.card :=
          div_le_div_of_nonneg_right hpartR hZpos.le
        _ = (B.card : ℝ) / Z.card + (U.card : ℝ) / Z.card := by ring
        _ ≤ 1 / d + (2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q)))) :=
          add_le_add hBdensity hUdensity
        _ ≤ 2 ^ q * 16 / 2 ^ (ell / 2) := by
          simpa only [d, m, Nat.cast_pow, Nat.cast_ofNat] using
            Hyperplane.hyperplane_soundness_endpoint q ell hnarrow
    · let F₀ : Assignment ell (Fin n → F2) := globalAssignment 0
      let F := Hyperplane.hyperplaneTable W f F₀
      refine ⟨n, F, (hcomplete F₀).le, ?_⟩
      intro Q g
      calc
        Probability.avgOn (zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤)
            (agreesWith F ⟨⊤, globalRes g ⊤⟩) ≤ 1 :=
          avgOn_le_of_forall_le _ _ zero_le_one fun L _ =>
            agreesWith_le_one F ⟨⊤, globalRes g ⊤⟩ L
        _ ≤ 2 ^ q * 16 / 2 ^ (ell / 2) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (ell / 2))]
          have hpow : (2 : ℝ) ^ (ell / 2) ≤ 2 ^ (q + 4) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num [pow_add] at hpow ⊢
          exact hpow
  · let F : Assignment ell (Fin ell → F2) := globalAssignment 0
    refine ⟨ell, F, ?_, ?_⟩
    · have hagr : agr F = 1 := by
        change agr (globalAssignment (ell := ell) (0 : (Fin ell → F2) →ₗ[F2] F2)) = 1
        rw [agr]
        exact agrT_globalAssignment 0 (by omega) (by simp)
      rw [hagr]
      norm_num
    · intro Q g
      calc
        Probability.avgOn (zoom ell (Q : Submodule F2 (Fin ell → F2)) ⊤)
            (agreesWith F ⟨⊤, globalRes g ⊤⟩) ≤ 1 :=
          avgOn_le_of_forall_le _ _ zero_le_one fun L _ =>
            agreesWith_le_one F ⟨⊤, globalRes g ⊤⟩ L
        _ ≤ 2 ^ q * 16 / 2 ^ (ell / 2) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (ell / 2))]
          have hden : (2 : ℝ) ^ (ell / 2) ≤ 4 := by
            have hhalf : ell / 2 ≤ 2 := by omega
            exact (pow_le_pow_right₀ (by norm_num) hhalf).trans_eq (by norm_num)
          have hnum : (4 : ℝ) ≤ 2 ^ q * 16 := by
            have : (1 : ℝ) ≤ 2 ^ q := by
              have hpow := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (Nat.zero_le q)
              simpa using hpow
            nlinarith
          simpa only [one_mul] using hden.trans hnum

open Boolean Grassmann
open Classical in
/-- **The hyperplane counterexample at arbitrary ambient dimension.**  For a fixed `ell` and
every value of the free parameter `s` in the coordinate family whose resulting dimension is at
least `3 * ell`, the same completeness and soundness estimates hold.  This is the dimension
padding step needed when a statement quantifies over all sufficiently large ambient dimensions
at one fixed `ell`. -/
theorem hyperplane_counterexample_of_extra_dimension
    (q ell s : ℕ) (hq : q ≤ ell) (hell6 : 6 ≤ ell)
    (hdim : 3 * ell ≤ 2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) :
    ∃ (F : Assignment ell
        (Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2)),
      (1 : ℝ) / 1000 ≤ agr F ∧
      ∀ (Q : GrVertex q
          (Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2))
        (g : (Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2) →ₗ[F2] F2),
        Probability.avgOn
            (zoom ell (Q : Submodule F2
              (Fin (2 ^ (ell - 6) + (2 ^ (ell - 6) + s)) → F2)) ⊤)
            (agreesWith F ⟨⊤, globalRes g ⊤⟩) ≤
          2 ^ q * 16 / 2 ^ (ell / 2) := by
  classical
  let m := 2 ^ (ell - 6)
  let n := m + (m + s)
  change ∃ F : Assignment ell (Fin n → F2), _
  have helln : ell ≤ n := by
    dsimp only [n]
    omega
  obtain ⟨W, f, hW, hpair, hsep, hcomplete⟩ :=
    Hyperplane.exists_pairwiseGeneralHyperplaneFamily_complete ell s hell6 (by omega)
  by_cases hnarrow : q + 4 < ell / 2
  · obtain ⟨F₀, hF₀⟩ :=
      Hyperplane.exists_zoom_sparse_fallback_chosen q ell n hell6 hnarrow (by
        simpa only [m, n] using hdim)
    let F := Hyperplane.hyperplaneTable W f F₀
    have hagr : (1 : ℝ) / 1000 ≤ agr F := by
      exact (hcomplete F₀).le
    refine ⟨F, hagr, ?_⟩
    · intro Q g
      let Z := zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤
      let B := Z.filter fun L : GrVertex ell (Fin n → F2) =>
        F₀ L = globalRes g (L : Submodule F2 (Fin n → F2))
      let U := Z.filter fun L : GrVertex ell (Fin n → F2) =>
        (∃! i : Fin m, (L : Submodule F2 (Fin n → F2)) ≤ W i) ∧
          F L = globalRes g (L : Submodule F2 (Fin n → F2))
      let N := grCard (n - q) (ell - q)
      let d := 2 ^ (ell / 2 - q - 3)
      have hZcard : Z.card = N := by
        dsimp only [Z, N]
        rw [card_zoom_eq_grCard le_top Q.2 hq, finrank_top,
          Module.finrank_fin_fun]
      have hNpos : 0 < N := grCard_pos (by omega)
      have hZpos : (0 : ℝ) < Z.card := by exact_mod_cast (hZcard.symm ▸ hNpos)
      have hBcard : B.card ≤ N / d := by
        have h := hF₀ Q g
        change B.card < N / d + 1 at h
        omega
      have hBd : B.card * d ≤ N :=
        (Nat.mul_le_mul_right d hBcard).trans (Nat.div_mul_le_self N d)
      have hBdensity : (B.card : ℝ) / Z.card ≤ 1 / d := by
        rw [hZcard, div_le_div_iff₀ (by exact_mod_cast hNpos)
          (by positivity : (0 : ℝ) < d)]
        norm_num
        exact_mod_cast hBd
      have hUdensity : (U.card : ℝ) / Z.card ≤
          2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q))) := by
        simpa only [U, Z, F, n] using
          (Hyperplane.density_unique_hyperplaneTable_agree_le W f F₀ Q g
            (Module.finrank_fin_fun F2) hW hsep hq helln)
      have hpart := Hyperplane.card_hyperplaneTable_agree_le_fallback_add_unique
        W f F₀ Z g
      have hpartR :
          (((Z.filter fun L : GrVertex ell (Fin n → F2) =>
            F L = globalRes g (L : Submodule F2 (Fin n → F2))).card : ℕ) : ℝ) ≤
            B.card + U.card := by
        exact_mod_cast (by simpa only [B, U, F] using hpart)
      rw [Hyperplane.avgOn_agreesWith_top_eq_card]
      calc
        (((Z.filter fun L : GrVertex ell (Fin n → F2) =>
            F L = globalRes g (L : Submodule F2 (Fin n → F2))).card : ℝ) / Z.card)
            ≤ ((B.card : ℝ) + U.card) / Z.card :=
          div_le_div_of_nonneg_right hpartR hZpos.le
        _ = (B.card : ℝ) / Z.card + (U.card : ℝ) / Z.card := by ring
        _ ≤ 1 / d + (2 / 2 ^ (ell - q) + m * (4 / 2 ^ (2 * (ell - q)))) :=
          add_le_add hBdensity hUdensity
        _ ≤ 2 ^ q * 16 / 2 ^ (ell / 2) := by
          simpa only [d, m, Nat.cast_pow, Nat.cast_ofNat] using
            Hyperplane.hyperplane_soundness_endpoint q ell hnarrow
  · let F₀ : Assignment ell (Fin n → F2) := globalAssignment 0
    let F := Hyperplane.hyperplaneTable W f F₀
    have hagr : (1 : ℝ) / 1000 ≤ agr F := by
      exact (hcomplete F₀).le
    refine ⟨F, hagr, ?_⟩
    · intro Q g
      calc
        Probability.avgOn (zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤)
            (agreesWith F ⟨⊤, globalRes g ⊤⟩) ≤ 1 :=
          avgOn_le_of_forall_le _ _ zero_le_one fun L _ =>
            agreesWith_le_one F ⟨⊤, globalRes g ⊤⟩ L
        _ ≤ 2 ^ q * 16 / 2 ^ (ell / 2) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (ell / 2))]
          have hpow : (2 : ℝ) ^ (ell / 2) ≤ 2 ^ (q + 4) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num [pow_add] at hpow ⊢
          exact hpow

open Grassmann Boolean
open Classical in
/-- **The second speculation is false.** Both `δ'` and `α` are chosen before `ℓ`, so it suffices
to exhibit, for some large `ℓ`, a table on which *every* `q`-dimensional zoom-in fails; the
average of the indicator is then `0`, which is below the positive `α ell`. -/
theorem not_speculation2 : ¬ Speculation2 := by
  classical
  intro hspec
  obtain ⟨q, δ', α, hδ'pos, hαpos, hmain⟩ := hspec (1 / 1000) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ q * 16 / δ')
  set ell := max (max q 1) (2 * N) with hells
  have hqle : q ≤ ell := le_trans (le_max_left q 1) (le_max_left _ _)
  have hone : 1 ≤ ell := le_trans (le_max_right q 1) (le_max_left _ _)
  obtain ⟨n, F, hagr, hzoom⟩ := hyperplane_counterexample q ell hqle hone
  -- the construction's bound beats `δ'`
  have hNle : N ≤ ell / 2 := by
    have h2N : 2 * N ≤ ell := le_max_right _ _
    omega
  have hpow : (N : ℝ) ≤ 2 ^ (ell / 2) := by
    have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hNle)
  have hsmall : (2 : ℝ) ^ q * 16 / 2 ^ (ell / 2) < δ' := by
    have h2 : (2 : ℝ) ^ q * 16 < 2 ^ (ell / 2) * δ' := by
      have := hN.trans_le hpow
      rwa [div_lt_iff₀ hδ'pos] at this
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (ell / 2))]
    linarith
  -- so no zoom-in is good, and the average of the indicator is `0`
  have hfalse : ∀ Q : GrVertex q (Fin n → F2),
      ¬ ∃ g : (Fin n → F2) →ₗ[F2] F2,
        δ' ≤ Probability.avgOn (zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤)
          (agreesWith F ⟨⊤, globalRes g ⊤⟩) := by
    rintro Q ⟨g, hg⟩
    exact absurd (hg.trans (hzoom Q g)) (not_le.2 hsmall)
  have key := hmain ell hqle (Fin n → F2) F hagr
  have hzero : (Probability.avg fun Q : GrVertex q (Fin n → F2) =>
      if ∃ g : (Fin n → F2) →ₗ[F2] F2,
          δ' ≤ Probability.avgOn (zoom ell (Q : Submodule F2 (Fin n → F2)) ⊤)
            (agreesWith F ⟨⊤, globalRes g ⊤⟩)
        then (1 : ℝ) else 0) = 0 := by
    rw [Probability.avg_eq_of_const (g := fun _ : GrVertex q (Fin n → F2) => (0 : ℝ))
      fun Q => ite_eq_right (hfalse Q)]
    simp [Probability.avg]
  -- `key` and `hzero` carry different `Decidable` instances in the outer `ite`, so `rw` fails;
  -- `convert … using 2` identifies them.
  have hkey0 : α ell ≤ (0 : ℝ) := by
    refine key.trans (le_of_eq ?_)
    convert hzero using 2
    funext Q
    congr 1
  linarith [hαpos ell]

end UniqueGames.DKKMS
