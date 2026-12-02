import PCP.RazSafra.Lemma4.Faithful
import PCP.RazSafra.Lemma4.PlaneDensity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Raz–Safra 1997 — Lemma 4, the `d = 3` plane-incidence well-definedness piece

This module proves the geometry of `F³` that makes the interpolation target
of RS97 (Raz–Safra) **Lemma 4** well-defined on a pairwise-consistent clique of planes. In the
abstract `mem`/`T` model of `PCP.RazSafra.Lemma4.Basic` existence fails (disjoint planes give
a counterexample); here the `d = 3` incidence geometry is used.

* `planesAgreeOnInter Tp Tq p q`: pairwise consistency on intersections:
  the two bivariate tables agree at every common point of `p` and `q`.
* `AffPlane.dirSpan`: the direction subspace `span F {dir₁, dir₂}` of a plane.
* `distinct_planes_share_line`, the `d = 3` incidence lemma: two affine
  planes of `F³` sharing a point `x`, with distinct `2`-dimensional direction spans,
  share a whole *line* through `x` (a common nonzero direction
  `u`, with `x + c·u` on both planes for every `c`). Proved by the dimension
  count `finrank(s ⊓ t) ≥ finrank s + finrank t − finrank(s ⊔ t) ≥ 2 + 2 − 3 = 1`
  on the direction subspaces.
* `coverValueWellDefined`: for a clique whose planes agree on intersections,
  the bivariate value at a doubly-covered point is independent of the plane used;
  `agree_on_shared_line` gives the same along a shared line.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d : ℕ}

/-! ### Faithful pairwise-consistency on intersections -/

/--
**Planes agree on their intersection.**  The two bivariate tables `Tp`, `Tq`
(for planes `p`, `q`) agree at every *common* point `x` of `p` and `q`: at any
`x` lying on both planes, evaluating `Tp` in the `p`-coordinates of `x` and `Tq`
in the `q`-coordinates of `x` gives the same field element.

Because a point can in principle have several parameter representations on a
plane (degenerate directions), the natural faithful statement quantifies over
*all* parameter witnesses `st`, `su` realising the common point.
-/
def planesAgreeOnInter (Tp Tq : MvPolynomial (Fin 2) F)
    (p q : AffPlane F d) : Prop :=
  ∀ x : Fin d → F, ∀ st su : Fin 2 → F,
    p.pointAt st = x → q.pointAt su = x →
    MvPolynomial.eval st Tp = MvPolynomial.eval su Tq

omit [Fintype F] [DecidableEq F] in
/--
On an independent plane chart, a table entry agrees with itself on intersections.
The injective coordinates make the two parameter witnesses for the same point
equal.
-/
theorem planesAgreeOnInter_self_of_indep
    (Tp : MvPolynomial (Fin 2) F) (p : AffPlane F d) (hp : p.Indep) :
    planesAgreeOnInter Tp Tp p p := by
  intro x st su hst hsu
  have hcoords : st = su :=
    p.pointAt_injective_of_indep hp (hst.trans hsu.symm)
  rw [hcoords]

/-! ### Direction subspaces and the `d = 3` incidence lemma -/

/-- The **direction subspace** of a plane: the `F`-span of its two direction
vectors `{dir₁, dir₂}` inside `Fin d → F`. -/
def AffPlane.dirSpan (p : AffPlane F d) : Submodule F (Fin d → F) :=
  Submodule.span F {p.dir1, p.dir2}

omit [Fintype F] [DecidableEq F] in
/--
An independent affine-plane chart has linearly independent direction vectors: the
coefficient-level predicate `AffPlane.Indep` in terms of mathlib's `LinearIndependent`.
-/
lemma AffPlane.linearIndependent_dirPair_of_indep
    (p : AffPlane F d) (hp : p.Indep) :
    LinearIndependent F (fun j : Fin 2 => ![p.dir1, p.dir2] j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum j
  have hcomb : ∀ i : Fin d, g 0 * p.dir1 i + g 1 * p.dir2 i = 0 := by
    intro i
    have hi := congrFun hsum i
    simp [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
    exact hi
  obtain ⟨h0, h1⟩ := hp (g 0) (g 1) hcomb
  fin_cases j
  · exact h0
  · exact h1

omit [Fintype F] [DecidableEq F] in
/--
An independent affine-plane chart has a 2-dimensional direction span.  This is
the form used by the `F³` incidence dimension count.
-/
lemma AffPlane.dirSpan_finrank_eq_of_indep
    (p : AffPlane F d) (hp : p.Indep) :
    Module.finrank F p.dirSpan = 2 := by
  have hlin := p.linearIndependent_dirPair_of_indep hp
  have hrange :
      Set.range (fun j : Fin 2 => ![p.dir1, p.dir2] j) =
        ({p.dir1, p.dir2} : Set (Fin d → F)) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
    · intro hv
      simp at hv
      rcases hv with hv | hv
      · exact ⟨0, by simp [hv]⟩
      · exact ⟨1, by simp [hv]⟩
  rw [AffPlane.dirSpan, ← hrange]
  simpa [Fintype.card_fin] using finrank_span_eq_card hlin

omit [Fintype F] [DecidableEq F] in
/--
**Translating a plane point by a direction stays on the plane.**  If `x` lies on
`p` (witnessed by parameters `st`) and `u` is in the direction span of `p`, then
`x + c • u` lies on `p` for every scalar `c`.  This is the algebraic heart of the
"a plane is closed under its own directions" fact: writing `u = a·dir₁ + b·dir₂`,
the new point is `p.pointAt (st + c·(a,b))`.
-/
lemma AffPlane.mem_add_smul_of_mem_dirSpan (p : AffPlane F d)
    {x u : Fin d → F} {st : Fin 2 → F} (hst : p.pointAt st = x)
    (hu : u ∈ p.dirSpan) (c : F) :
    p.mem (x + c • u) := by
  rw [AffPlane.dirSpan, Submodule.mem_span_pair] at hu
  obtain ⟨a, b, hab⟩ := hu
  refine ⟨![st 0 + c * a, st 1 + c * b], ?_⟩
  funext i
  simp only [AffPlane.pointAt, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx : x i = p.base i + st 0 * p.dir1 i + st 1 * p.dir2 i := by
    rw [← hst]; rfl
  have hui : u i = a * p.dir1 i + b * p.dir2 i := by
    have := congrFun hab i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hui]
  ring

/-! ### The dimension count: two `2`-flats in a `3`-space meet in `≥ 1` dimension -/

omit [Fintype F] [DecidableEq F] in
/--
**Two distinct `2`-dim subspaces of a `3`-dim space meet in dimension `≥ 1`.**

Working in `V = Fin 3 → F` (a `3`-dimensional `F`-vector space), if `s` and `t`
are distinct `2`-dimensional subspaces then `s ⊓ t` has positive dimension.

Proof: `finrank(s ⊔ t) ≤ 3` (it is a subspace of `V`), and `finrank(s ⊔ t) ≥ 3`
because `s ⊔ t` properly contains the `2`-dim `s` (if `finrank(s ⊔ t) = 2` then
`s = s ⊔ t = t`, contradicting `s ≠ t`).  Hence `finrank(s ⊔ t) = 3` and the
modular law `finrank(s ⊔ t) + finrank(s ⊓ t) = finrank s + finrank t` gives
`finrank(s ⊓ t) = 2 + 2 − 3 = 1`.
-/
lemma finrank_inf_pos_of_distinct_two_dim
    {s t : Submodule F (Fin 3 → F)}
    (hs : Module.finrank F s = 2) (ht : Module.finrank F t = 2)
    (hne : s ≠ t) :
    0 < Module.finrank F (s ⊓ t : Submodule F (Fin 3 → F)) := by
  have hV : Module.finrank F (Fin 3 → F) = 3 := by
    rw [Module.finrank_fin_fun]
  -- `finrank (s ⊔ t) ≤ 3`.
  have hsup_le : Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) ≤ 3 := by
    have := Submodule.finrank_le (s ⊔ t)
    rwa [hV] at this
  -- `s ≤ s ⊔ t`, so `2 = finrank s ≤ finrank (s ⊔ t)`.
  have hle : Module.finrank F s ≤ Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) :=
    Submodule.finrank_mono le_sup_left
  have h2le : 2 ≤ Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) := by
    rw [← hs]; exact hle
  -- If `finrank (s ⊔ t) = 2` then `s = s ⊔ t = t`, contradicting `s ≠ t`.
  have hsup_ne_2 : Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) ≠ 2 := by
    intro hsup2
    apply hne
    have hssup : s = (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hs, hsup2])
    have htsup : t = (s ⊔ t : Submodule F (Fin 3 → F)) :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [ht, hsup2])
    exact hssup.trans htsup.symm
  -- Hence `finrank (s ⊔ t) = 3`.
  have hsup3 : Module.finrank F (s ⊔ t : Submodule F (Fin 3 → F)) = 3 := by
    omega
  -- Modular law.
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq s t
  rw [hsup3, hs, ht] at hmod
  omega

omit [Fintype F] [DecidableEq F] in
/--
**A `2`-flat in `F³` contains a nonzero shared direction with a distinct `2`-flat.**
Extract a nonzero vector from `s ⊓ t` once the dimension count gives positive
intersection dimension.
-/
lemma exists_shared_dir_of_distinct_two_dim
    {s t : Submodule F (Fin 3 → F)}
    (hs : Module.finrank F s = 2) (ht : Module.finrank F t = 2)
    (hne : s ≠ t) :
    ∃ u : Fin 3 → F, u ≠ 0 ∧ u ∈ s ∧ u ∈ t := by
  have hpos := finrank_inf_pos_of_distinct_two_dim hs ht hne
  have hbot : (s ⊓ t : Submodule F (Fin 3 → F)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨u, hu0, (Submodule.mem_inf.mp hu).1, (Submodule.mem_inf.mp hu).2⟩

/-! ### The `d = 3` plane-incidence lemma -/

omit [Fintype F] [DecidableEq F] in
/--
**Distinct planes in `F³` sharing a point share a whole line through it.**

If two affine planes `p, q ⊆ F³` both contain a point `x`, and their direction
subspaces are `2`-dimensional and differ (`finrank = 2` each, `dirSpan p ≠
dirSpan q`), then there is a nonzero direction `u` and a whole line
`{ x + c • u : c ∈ F }` lying on *both* planes.

This is the geometric core of RS97 Lemma 4 in dimension `3`: two distinct planes never meet
in an isolated point, they meet in a line, on which line-consistency of the clique constrains
the two tables.
-/
theorem distinct_planes_share_line
    (p q : AffPlane F 3) {x : Fin 3 → F}
    (hpx : p.mem x) (hqx : q.mem x)
    (hpdim : Module.finrank F p.dirSpan = 2)
    (hqdim : Module.finrank F q.dirSpan = 2)
    (hne : p.dirSpan ≠ q.dirSpan) :
    ∃ u : Fin 3 → F, u ≠ 0 ∧
      (∀ c : F, p.mem (x + c • u)) ∧ (∀ c : F, q.mem (x + c • u)) := by
  obtain ⟨u, hu0, hup, huq⟩ :=
    exists_shared_dir_of_distinct_two_dim hpdim hqdim hne
  obtain ⟨st, hst⟩ := hpx
  obtain ⟨su, hsu⟩ := hqx
  refine ⟨u, hu0, ?_, ?_⟩
  · intro c
    exact p.mem_add_smul_of_mem_dirSpan hst hup c
  · intro c
    exact q.mem_add_smul_of_mem_dirSpan hsu huq c

omit [Fintype F] [DecidableEq F] in
/--
`distinct_planes_share_line` for independent affine-plane charts: two independent charts in
`F³` with distinct direction spans share a whole line through every common point.
-/
theorem distinct_indep_planes_share_line
    (p q : AffPlane F 3) {x : Fin 3 → F}
    (hpx : p.mem x) (hqx : q.mem x)
    (hpind : p.Indep) (hqind : q.Indep)
    (hne : p.dirSpan ≠ q.dirSpan) :
    ∃ u : Fin 3 → F, u ≠ 0 ∧
      (∀ c : F, p.mem (x + c • u)) ∧ (∀ c : F, q.mem (x + c • u)) :=
  distinct_planes_share_line p q hpx hqx
    (p.dirSpan_finrank_eq_of_indep hpind) (q.dirSpan_finrank_eq_of_indep hqind) hne

/-! ### Well-definedness of the interpolated value -/

omit [Fintype F] [DecidableEq F] in
/--
**Well-definedness of the cover value on a clique.**

Let `Y` be a clique of planes in `F^d` whose tables `T` are *pairwise consistent
on intersections* (`planesAgreeOnInter`). If a point `x` is covered by two
planes `p, q ∈ Y`, witnessed by parameters `st` on `p` and `su` on `q`, then
the bivariate value read off the two tables coincides:
`eval st (T p) = eval su (T q)`.

So the interpolated value function is single-valued on the covered set.
-/
theorem coverValueWellDefined
    (Y : Finset (AffPlane F d)) (T : AffPlane F d → MvPolynomial (Fin 2) F)
    (hpw : ∀ p ∈ Y, ∀ q ∈ Y, planesAgreeOnInter (T p) (T q) p q)
    {x : Fin d → F} {p q : AffPlane F d} (hp : p ∈ Y) (hq : q ∈ Y)
    {st su : Fin 2 → F} (hst : p.pointAt st = x) (hsu : q.pointAt su = x) :
    MvPolynomial.eval st (T p) = MvPolynomial.eval su (T q) :=
  hpw p hp q hq x st su hst hsu

omit [Fintype F] [DecidableEq F] in
/--
**Agreement on a whole shared line, from line-consistency.**

If `p` and `q` agree on their intersection and a whole line `{ x + c • u }`
lies on both planes (as produced by `distinct_planes_share_line` in `F³`), then
at *every* point `x + c • u` of that line the bivariate tables read off equal
values: for the parameter witnesses `st c`, `su c` provided by membership, one
has `eval (st c) (T p) = eval (su c) (T q)`.  This is the form used by the
interpolation argument.
-/
theorem agree_on_shared_line
    (T : AffPlane F d → MvPolynomial (Fin 2) F)
    {p q : AffPlane F d} (hpq : planesAgreeOnInter (T p) (T q) p q)
    {x u : Fin d → F}
    (hp : ∀ c : F, p.mem (x + c • u)) (hq : ∀ c : F, q.mem (x + c • u))
    (c : F) :
    MvPolynomial.eval (Classical.choose (hp c)) (T p)
      = MvPolynomial.eval (Classical.choose (hq c)) (T q) :=
  hpq (x + c • u) _ _ (Classical.choose_spec (hp c)) (Classical.choose_spec (hq c))

omit [Fintype F] [DecidableEq F] in
/--
**Distinct covering planes in `F³` agree at the shared point.**

If `p` and `q` agree on their intersection and both cover the point `x` (with parameters
`st`, `su`), then `eval st (T p) = eval su (T q)`. The conclusion is `hpq` at `x`; the
hypotheses `hpind`, `hqind`, `hne` are not needed for it.
-/
theorem coverValueWellDefined_of_distinct_planes
    (T : AffPlane F 3 → MvPolynomial (Fin 2) F)
    {p q : AffPlane F 3} (hpq : planesAgreeOnInter (T p) (T q) p q)
    {x : Fin 3 → F} {st su : Fin 2 → F}
    (hst : p.pointAt st = x) (hsu : q.pointAt su = x)
    (hpind : p.Indep) (hqind : q.Indep)
    (hne : p.dirSpan ≠ q.dirSpan) :
    MvPolynomial.eval st (T p) = MvPolynomial.eval su (T q) := by
  obtain ⟨_u, _hu0, _hpline, _hqline⟩ :=
    distinct_indep_planes_share_line p q ⟨st, hst⟩ ⟨su, hsu⟩ hpind hqind hne
  -- Agreement at the common point `x`.
  exact hpq x st su hst hsu

end

end
end PCP.RazSafra
