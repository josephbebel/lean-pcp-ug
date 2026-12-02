import Grassmann.Pseudorandom.FinePartition.Descent.GraphAssembly

/-!
# Lemma A.3: graph normal forms

Normal forms for a subspace `W ⊆ P × Q` from Lemma A.3 of Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), the lemma
that §5.4 applies to the `p, q` part of `rowspan(M₄)` to obtain the families `A₈, …, A₁₁` of
basis (19). They are built from a single peel of the first-coordinate projection: the
graph-form basis (`exists_normalFormBasis`), the explicit `σ`-graph form
(`exists_fineBlockNormalForm`), the basis splice used by the recursion (`splice_basis`), and the
triangular normal form (`exists_triangularNormalForm`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

/-!
## Lemma A.3 — coarse graph normal form

This section constructs a normal form by a single peel of the entire
first-coordinate projection (`exists_peeledBlock_or_pure`), leaving a pure-Q
residual.  The role-alternating iterative descent is in
`Grassmann.Pseudorandom.FinePartition.Descent.Recursion`.

The single-peel construction produces a `Module.Basis` of `W` whose vectors
are graph vectors in the sense of `IsGraphVector` below.  The displayed forms
`(p_i, σ_i(q))` / `(σ(p), q_j)` are read off this basis in the `LemmaA3FineBlocks`
section (`exists_fineBlockNormalForm`).  The finer triangular
`Δ_s`/`B_s` index partition (where each `B_k` correction depends only on the
later range `Δ_{[k+1:m]}`) is an additional matched-change-of-
basis refinement on top of these displayed forms.
-/

section LemmaA3NormalForm

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

open Module

/--
A single peeled graph block of the Lemma A.3 normal form: a fresh-coordinate
family `gv : ι → P × Q` lying inside `Wfull`, together with the *role* (`P`-fresh
for the `Δ`/`C₁` blocks, `Q`-fresh for the `B`/`C₂` blocks) and the surviving
subspace data witnessing the direct-sum split with the residual.

`role = true`  : `P`-fresh block, residual `Wfull ⊓ (S ×ˢ ⊤)` for `S : P`.
`role = false` : `Q`-fresh block, residual `Wfull ⊓ (⊤ ×ˢ S)` for `S : Q`.
-/
structure PeeledBlock (Wfull : Submodule K (P × Q)) where
  /-- The fresh-coordinate index type of the block. -/
  ι : Type (max v w)
  /-- The graph vectors of the block. -/
  gv : ι → P × Q
  /-- Every block vector lies in `W`. -/
  hgvW : ∀ i, gv i ∈ Wfull
  /-- The role flag: `true` = `P`-fresh, `false` = `Q`-fresh. -/
  role : Bool
  /-- The residual subspace `W'` that the block complements. -/
  residual : Submodule K (P × Q)
  /-- `W = Span(block) ⊕ residual`: disjointness. -/
  hdis : Disjoint (Submodule.span K (Set.range gv)) residual
  /-- `W = Span(block) ⊕ residual`: the join is `W`. -/
  hjoin : Submodule.span K (Set.range gv) ⊔ residual = Wfull
  /-- The block's fresh coordinates are linearly independent (so it is a basis of
  its span); equivalently `gv` itself is independent. -/
  hgv_li : LinearIndependent K gv

/--
**Lemma A.3 single-block peel (existence).**  Either `W` is already pure
(`W ⊆ {0} ×ˢ Q`, the terminal `C₂` case), which is left to the caller, or there is a
nonempty graph block to peel whose residual is strictly smaller.

In the paper this step is the matched change of basis of the proof of Lemma A.3
that produces an independent fresh-coordinate family lifting a basis of the
relevant projection.  Here the `P`-fresh case comes from the `Δ₁ ∪ C₂` assembly
`exists_graphPureQBasis`: the peel extracts the
*entire* first-coordinate projection `W_P` as a single `P`-fresh block, leaving
the pure-`Q` residual.  The finer `Δ_s`/`B_s` sub-blocking refines this single
block under a matched change of basis.
-/
theorem exists_peeledBlock_or_pure
    (Wfull : Submodule K (P × Q)) :
    (Wfull ≤ (⊥ : Submodule K P).prod (⊤ : Submodule K Q)) ∨
      ∃ blk : PeeledBlock Wfull,
        Nonempty blk.ι ∧
        blk.residual = pureQ Wfull := by
  classical
  -- Decide whether the first-coordinate projection is trivial.
  by_cases hWP : Wfull.map (LinearMap.fst K P Q) = ⊥
  · -- `W_P = 0` means `W ⊆ {0} ×ˢ ⊤`: the terminal pure-`Q` case.
    left
    intro w hw
    have hw1 : w.1 ∈ Wfull.map (LinearMap.fst K P Q) := ⟨w, hw, rfl⟩
    rw [hWP] at hw1
    have hw1z : w.1 = 0 := by simpa using hw1
    exact ⟨by simp [hw1z], trivial⟩
  · -- `W_P ≠ 0`: peel the whole `P`-fresh block `{p_i + σ_i(q)}` lifting a basis
    -- of `W_P`, with pure-`Q` residual.
    right
    obtain ⟨ι₀, κ, gv₀, c, hgvW₀, hcPQ, hgvfst_li₀, hgvfst_span₀, hc_span, basisW, hbasisW⟩ :=
      exists_graphPureQBasis Wfull
    -- Lift the `Type v` index of the assembly into `Type (max v w)` via `ULift`.
    let ι : Type (max v w) := ULift.{w} ι₀
    let e : ι ≃ ι₀ := Equiv.ulift
    set gv : ι → P × Q := fun i => gv₀ (e i) with hgv_def
    have hgvW : ∀ i, gv i ∈ Wfull := fun i => hgvW₀ (e i)
    have hgvfst_range :
        (Set.range (fun i => (gv i).1)) = (Set.range (fun k => (gv₀ k).1)) := by
      rw [hgv_def]
      exact (Function.Surjective.range_comp e.surjective (fun k => (gv₀ k).1))
    have hgvfst_li : LinearIndependent K (fun i => (gv i).1) := by
      have : (fun i => (gv i).1) = (fun k => (gv₀ k).1) ∘ e := by funext i; rfl
      rw [this]
      exact hgvfst_li₀.comp e e.injective
    have hgvfst_span :
        Submodule.span K (Set.range (fun i => (gv i).1)) = Wfull.map (LinearMap.fst K P Q) := by
      rw [hgvfst_range]; exact hgvfst_span₀
    have hgv_li : LinearIndependent K gv :=
      LinearIndependent.of_comp (LinearMap.fst K P Q)
        (by
          have hfun : (LinearMap.fst K P Q) ∘ gv = fun k => (gv k).1 := by funext k; rfl
          rw [hfun]; exact hgvfst_li)
    have hcover : ∀ w ∈ Wfull,
        (w.1) ∈ Submodule.span K (Set.range (fun k => (gv k).1)) := by
      intro w hw
      rw [hgvfst_span]
      exact ⟨w, hw, rfl⟩
    have hstep :=
      graph_pureQ_isInternalDirectSum Wfull gv hgvW hgvfst_li hcover
    -- `ι` is nonempty because `W_P ≠ 0` is spanned by `fst ∘ gv`.
    have hιne : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      apply hWP
      apply le_antisymm _ bot_le
      have : Wfull.map (LinearMap.fst K P Q) =
          Submodule.span K (Set.range (fun k => (gv k).1)) := hgvfst_span.symm
      rw [this, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (hempty.false k).elim
    refine ⟨⟨ι, gv, hgvW, true, pureQ Wfull, hstep.1, hstep.2, hgv_li⟩,
      hιne, rfl⟩

/--
A graph vector of the Lemma A.3 normal form, relative to a surviving
first-coordinate subspace `S : P` and second-coordinate subspace `T : Q`.  This
captures the three displayed shapes of the basis in Lemma A.3:

* a `Δ`/`C₁` graph vector `p_i + σ_i(q)` (`P`-fresh): first coordinate outside
  `S`, paper `p_i + σ(q_Ω₁)`;
* a `B`/`C₂` graph vector `q_j + σ(p)` (`Q`-fresh): second coordinate outside
  `T`;
* a pure vector entirely inside `S ×ˢ T` (already accounted for).

The definition is the weak, role-tagged form: a graph vector is one whose tagged fresh
coordinate is nonzero (`v.1 ≠ 0` for `role = true`, `v.2 ≠ 0` for `role = false`).  The precise
`σ`-form is recorded by the per-block peel data.
-/
def IsGraphVector (role : Bool) (v : P × Q) : Prop :=
  if role then v.1 ≠ 0 else v.2 ≠ 0

/--
A basis vector of a `Module.Basis` is never the zero vector (a linearly
independent family contains no `0`).
-/
theorem basis_apply_ne_zero {ι : Type*} {N : Submodule K (P × Q)}
    (B : Module.Basis ι K N) (i : ι) : (B i : P × Q) ≠ 0 := by
  intro hzero
  have hne : (B i : N) ≠ 0 := B.ne_zero i
  apply hne
  exact Subtype.ext (by simpa using hzero)

/--
**Lemma A.3 graph-form normal basis (base of the role alternation).**  Every `W ⊆ P × Q`
has a `Module.Basis` together with a role tag `role : ι → Bool` such that every basis vector
is a *graph vector* of its role (`IsGraphVector`): the `P`-fresh `Δ₁ ∪ C₁` vectors
`p_i + σ_i(q)` have nonzero first coordinate, and the pure `C₂` vectors `q_j`
have nonzero second coordinate.

This is the displayed-shape conclusion of the Lemma A.3 normal form
at the level of the per-vector graph predicate; it is the base case of the
role-alternating descent, realised through the `Δ₁ ∪ C₂`
direct-sum basis `exists_graphPureQBasis`.
-/
theorem exists_normalFormBasis
    (Wfull : Submodule K (P × Q)) :
    ∃ (ι : Type (max v w)) (B : Module.Basis ι K Wfull) (role : ι → Bool),
      ∀ i, IsGraphVector (role i) ((B i : P × Q)) := by
  classical
  obtain ⟨ιP, ιQ, gv, c, hgvW, hcPQ, hgvfst_li, hgvfst_span, hc_span, basisW, hbasisW⟩ :=
    exists_graphPureQBasis Wfull
  -- Role tag: `P`-fresh (`true`) on the `gv` block, `Q`-fresh (`false`) on `c`.
  refine ⟨ιP ⊕ ιQ, basisW, fun s => s.elim (fun _ => true) (fun _ => false), ?_⟩
  intro s
  have hval : ((basisW s : Wfull) : P × Q) = Sum.elim gv c s := hbasisW s
  have hne : ((basisW s : Wfull) : P × Q) ≠ 0 :=
    basis_apply_ne_zero basisW s
  cases s with
  | inl i =>
      -- `P`-fresh: first coordinate is the basis vector `p i`, hence nonzero.
      simp only [IsGraphVector, Sum.elim_inl, ite_true]
      -- `(gv i).1` is part of the independent family `fun k => (gv k).1`.
      have hfst_ne : (gv i).1 ≠ 0 := by
        have := hgvfst_li.ne_zero i
        simpa using this
      rw [hval]
      simpa using hfst_ne
  | inr j =>
      -- `Q`-fresh / pure: first coordinate is `0`, vector nonzero ⇒ second ≠ 0.
      simp only [IsGraphVector, Sum.elim_inr]
      rw [hval]
      simp only [Sum.elim_inr]
      have hc1 : (c j).1 = 0 := by
        have hmem : c j ∈ pureQ Wfull := hcPQ j
        have : c j ∈ (⊥ : Submodule K P).prod (⊤ : Submodule K Q) := hmem.2
        simpa using this.1
      have hcne : c j ≠ 0 := by
        rw [hval] at hne
        simpa using hne
      -- `(c j).1 = 0` and `c j ≠ 0` force `(c j).2 ≠ 0`.
      intro hc2
      apply hcne
      ext
      · exact hc1
      · simpa using hc2

end LemmaA3NormalForm

/-!
### The fine `Δ_s`/`B_s` block partition with explicit `σ`-graph forms

The per-vector graph-form basis above is unconditional, but it records only the
coarse `P`-fresh / `Q`-fresh split.  The full statement of Lemma A.3
additionally pins the explicit `σ`-forms of each block:

* `Δ₁`: `{p_i + σ(q) ∣ i ∈ Δ₁}`,
* `B_k`: `{q_j + σ(p_{Δ[k+1:m]}) ∣ j ∈ Δ_k}` for `2 ≤ k ≤ m`,
* `C₁`: `{p_i + σ(q_Ω₁) ∣ i ∈ Ω₁ ∪ Ω₂}`,
* `C₂`: `{q_j ∣ j ∈ Ω₂}`,

obtained by the *matched change of basis* `M` of Lemma A.3 that, at
each peel, performs Gaussian elimination so the fresh coordinate block is
independent and its correction term `σ` lands in the residual coordinates.

`exists_fineBlockNormalForm` below provides, unconditionally, a
`Module.Basis` of `W` each of whose vectors is *literally* a displayed `σ`-graph
vector `(p_i, σ_i(q))` (`P`-fresh) or `(σ(p), q_j)` (`Q`-fresh), read off the
assembled `Δ₁ ∪ C₂` direct-sum basis.  The remaining triangular structure (that
the `B_k` correction depends only on the later index range `Δ_{[k+1:m]}`) is the
additional matched-change-of-basis refinement layered on these displayed forms.
-/

section LemmaA3FineBlocks

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

open Module

/--
The explicit `σ`-graph data of a single Lemma A.3 fine block (the
displayed blocks of Lemma A.3).  A `P`-fresh block carries fresh coordinates `p : ιΔ → P` and
a correction form `σ : ιΔ → Q`, with displayed vectors `p i + σ i` of the shape
`p_i + σ_i(q)`; a `Q`-fresh block carries `q : ιΔ → Q` and `σ : ιΔ → P` with
displayed vectors `σ i + q i` of the shape `q_j + σ(p)`.  The function `Block.displayed`
reads off the `P × Q` vectors of the block.
-/
structure Block (P : Type v) (Q : Type w) where
  /-- The block's index type. -/
  ιΔ : Type (max v w)
  /-- The role flag: `true` = `P`-fresh (`Δ`/`C₁`), `false` = `Q`-fresh (`B`/`C₂`). -/
  role : Bool
  /-- Fresh `P`-coordinates (used when `role = true`). -/
  pfresh : ιΔ → P
  /-- Fresh `Q`-coordinates (used when `role = false`). -/
  qfresh : ιΔ → Q
  /-- The correction form's `Q`-component (used when `role = true`). -/
  σQ : ιΔ → Q
  /-- The correction form's `P`-component (used when `role = false`). -/
  σP : ιΔ → P

/-- The displayed `P × Q` vectors of a fine block. -/
def Block.displayed (blk : Block P Q)
    (i : blk.ιΔ) : P × Q :=
  if blk.role then (blk.pfresh i, blk.σQ i) else (blk.σP i, blk.qfresh i)

/--
**Lemma A.3 explicit `σ`-graph normal form.**  Every
`W ⊆ P × Q` has a `Module.Basis` each of whose vectors is *literally* a displayed
`σ`-graph vector of its role: a `P`-fresh `Δ`/`C₁` vector `(p_i, σ_i(q))` or a
`Q`-fresh `B`/`C₂` vector `(σ(p), q_j)`.

This realises the displayed shape of the Lemma A.3 normal form at the level
of the explicit `σ`-graph forms.  It is obtained from the assembled `Δ₁ ∪ C₂`
direct-sum basis `exists_graphPureQBasis`: each `Δ₁` graph lift
`gv i = (p_i, σ_i)` is exactly a `P`-fresh displayed vector with fresh coordinate
`p_i = (gv i).1` and correction `σ_i = (gv i).2`, and each pure `C₂` vector
`c j = (0, q_j)` is exactly a `Q`-fresh displayed vector with fresh coordinate
`q_j = (c j).2` and trivial correction `(c j).1 = 0`.

The finer triangular `Δ_s`/`B_s` structure — that the `B_k` correction `σ`
depends only on the *later* index range `Δ_{[k+1:m]}` — is the
additional matched-change-of-basis refinement; this theorem provides the
displayed `σ`-graph forms themselves.
-/
theorem exists_fineBlockNormalForm
    (W : Submodule K (P × Q)) :
    ∃ (ι : Type (max v w)) (B : Module.Basis ι K W)
      (blocks : ι → Block P Q)
      (idx : ∀ i, (blocks i).ιΔ),
      ∀ i, ((B i : P × Q)) = (blocks i).displayed (idx i) := by
  classical
  obtain ⟨ιP, ιQ, gv, c, hgvW, hcPQ, hgvfst_li, hgvfst_span, hc_span, basisW, hbasisW⟩ :=
    exists_graphPureQBasis W
  -- For each basis vector, read off a singleton fine block whose displayed
  -- vector is exactly that basis vector.
  let pBlock : ιP → Block P Q := fun i =>
    { ιΔ := PUnit.{max v w + 1}
      role := true
      pfresh := fun _ => (gv i).1
      qfresh := fun _ => 0
      σQ := fun _ => (gv i).2
      σP := fun _ => 0 }
  let qBlock : ιQ → Block P Q := fun j =>
    { ιΔ := PUnit.{max v w + 1}
      role := false
      pfresh := fun _ => 0
      qfresh := fun _ => (c j).2
      σQ := fun _ => 0
      σP := fun _ => (c j).1 }
  refine ⟨ιP ⊕ ιQ, basisW, Sum.elim pBlock qBlock,
    Sum.rec (fun _ => PUnit.unit) (fun _ => PUnit.unit), ?_⟩
  intro s
  have hval : ((basisW s : W) : P × Q) = Sum.elim gv c s := hbasisW s
  cases s with
  | inl i =>
      rw [hval]
      show (Sum.elim gv c (Sum.inl i)) = (pBlock i).displayed PUnit.unit
      simp only [Sum.elim_inl, pBlock, Block.displayed, ite_true]
  | inr j =>
      rw [hval]
      show (Sum.elim gv c (Sum.inr j)) = (qBlock j).displayed PUnit.unit
      simp only [Sum.elim_inr, qBlock, Block.displayed]
      rfl

end LemmaA3FineBlocks

/-!
### Recursive splice: assembling the role-alternating block sequence

The previous sections deliver the displayed `σ`-graph normal form via a single
peel of the entire first-coordinate projection.  This section records the
*recursive* engine itself: a basis-splice lemma that combines a peeled graph
block with a `Module.Basis` of its residual into a `Module.Basis` of `W`, so the
role-alternating descent of `exists_peeledBlock_or_pure` /
`residual_finrank_lt` can be carried out by strong induction.
-/

section LemmaA3Splice

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

open Module

/--
**Recursive basis splice for the Lemma A.3 descent.**  If
`W = Span(gv) ⊕ residual` is an internal direct sum (disjoint summands joining to
`W`), `gv : ι → P × Q` is an independent block lying in `W`, and `residual` has a
`Module.Basis` indexed by `κ`, then `W` has a `Module.Basis` indexed by `ι ⊕ κ`
whose vectors are the `gv` block followed by the residual basis vectors.
-/
theorem splice_basis
    {ι : Type*} {κ : Type*} (Wfull residual : Submodule K (P × Q))
    (gv : ι → P × Q)
    (hgv_li : LinearIndependent K gv)
    (hdis : Disjoint (Submodule.span K (Set.range gv)) residual)
    (hjoin : Submodule.span K (Set.range gv) ⊔ residual = Wfull)
    (cB : Module.Basis κ K residual) :
    ∃ B : Module.Basis (ι ⊕ κ) K Wfull,
      ∀ s, ((B s : Wfull) : P × Q) =
        Sum.elim gv (fun j => ((cB j : residual) : P × Q)) s := by
  classical
  set c : κ → P × Q := fun j => ((cB j : residual) : P × Q) with hc_def
  have hc_li : LinearIndependent K c := by
    have := (cB.linearIndependent).map' residual.subtype (by simp)
    simpa [hc_def, Function.comp_def] using this
  have hc_span : Submodule.span K (Set.range c) = residual := by
    have hcomp : (Set.range c) = residual.subtype '' (Set.range cB) := by
      rw [hc_def, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, cB.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- The spliced family is independent (disjoint summands).
  have hsum_li : LinearIndependent K (Sum.elim gv c) :=
    LinearIndependent.sum_type hgv_li hc_li (by rw [hc_span]; exact hdis)
  have hsum_span : Submodule.span K (Set.range (Sum.elim gv c)) = Wfull := by
    rw [Set.Sum.elim_range, Submodule.span_union, hc_span, hjoin]
  -- Lift into the subtype `Wfull` and read off a basis.
  have hmemW : ∀ s, Sum.elim gv c s ∈ Wfull := by
    intro s
    have : Sum.elim gv c s ∈ Submodule.span K (Set.range (Sum.elim gv c)) :=
      Submodule.subset_span ⟨s, rfl⟩
    rwa [hsum_span] at this
  set famW : (ι ⊕ κ) → Wfull := fun s => ⟨Sum.elim gv c s, hmemW s⟩ with hfamW_def
  have hfamW_li : LinearIndependent K famW := by
    apply LinearIndependent.of_comp Wfull.subtype
    have hcomp : Wfull.subtype ∘ famW = Sum.elim gv c := by funext s; rfl
    rw [hcomp]; exact hsum_li
  have hfamW_span : Submodule.span K (Set.range famW) = ⊤ := by
    apply Submodule.map_injective_of_injective Wfull.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have hrange : Wfull.subtype '' (Set.range famW) = Set.range (Sum.elim gv c) := by
      rw [← Set.range_comp]; rfl
    rw [hrange, hsum_span]
  refine ⟨Basis.mk hfamW_li (by rw [hfamW_span]), ?_⟩
  intro s
  rw [Basis.mk_apply]

end LemmaA3Splice

/-!
### The triangular `Δ_s`/`B_s` refinement

`exists_fineBlockNormalForm` gives the displayed `σ`-graph
forms with *arbitrary* corrections.  The paper's full Lemma A.3 additionally
imposes the **triangular** structure: in
`B_k = {q_j + σ(p_{Δ[k+1:m]})}` the correction `σ` involves only the `P`-
coordinates of the *strictly later* index blocks `Δ_{[k+1:m]}`.  This triangular
dependence is produced by the matched change of basis `M` via
Gaussian elimination on the surviving residual coordinates at each peel.

The triangular normal form is stated and proved below by
`exists_triangularNormalForm`.  It uses a general linear order and role tag:
the `P`-fresh block precedes the pure-`Q` residual, whose vectors satisfy the
triangular constraint with `σ = 0`.  The resulting basis is the Lemma A.3
normal form used by `Paper.AppendixA.lemmaA3_exists_triangularNormalForm`
and `NormalForm.Assembly`.
-/

section LemmaA3Triangular

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

open Module

/--
**Matched single-peel basis with the role-stratified `σ`-form (the
`m ≤ 2` instance of the iteration).**

Refinement of `exists_graphPureQBasis` recording exactly the two
`σ`-form facts the triangular normal form needs:

* the `P`-fresh `Δ`/`C₁` block `gv` carries the displayed shape `p_i + σ(q)` with
  an *arbitrary* `Q`-correction `(gv i).2` (the paper's unconstrained linear form
  `σ(q)` in the `q`-variables), here recorded as `(gv i).2 ∈ W_Q` (the second
  projection of `W`);
* the `Q`-fresh `C₂` block `c` is *pure* (`(c j).1 = 0`), so its `P`-correction
  vanishes: the terminal `q_j` shape of `C₂` in Lemma A.3, which trivially satisfies the
  strictly-later triangular constraint `q_j + σ(p_{Δ[k+1:m]})` of `B_k` (with
  empty `σ`).

This is the single peel of the role-alternating descent: the first peel extracts
the entire first-coordinate projection `W_P` as one `P`-fresh block (`m = 1`,
`Δ₁ ∪ C₁`), leaving the pure-`Q` residual `C₂` (`Ω₂`).  The displayed forms,
independence, and span come from `exists_graphPureQBasis`.
-/
theorem exists_matchedTriangularBasis
    [FiniteDimensional K (P × Q)] (W : Submodule K (P × Q)) :
    ∃ (ι : Type v) (κ : Type (max v w)) (gv : ι → P × Q) (c : κ → P × Q),
      (∀ j, (c j).1 = 0) ∧
      (∃ _basis : Module.Basis (ι ⊕ κ) K W,
        ∀ s, ((_basis s : W) : P × Q) = Sum.elim gv c s) ∧
      -- the `P`-fresh `Q`-correction is the arbitrary form `σ(q)` in the
      -- `q`-variables: it lands in the second projection `W_Q`.
      (∀ i, (gv i).2 ∈ W.map (LinearMap.snd K P Q)) := by
  classical
  obtain ⟨ι, κ, gv, c, hgvW, hcPQ, _hgvfst_li, _hgvfst_span, _hc_span, basisW, hbasisW⟩ :=
    exists_graphPureQBasis W
  refine ⟨ι, κ, gv, c, ?_, ⟨basisW, hbasisW⟩, ?_⟩
  · -- The residual family is pure-`Q`: its first coordinate vanishes.
    intro j
    have hmem : c j ∈ pureQ W := hcPQ j
    have : c j ∈ (⊥ : Submodule K P).prod (⊤ : Submodule K Q) := hmem.2
    simpa using this.1
  · -- `(gv i).2 ∈ W_Q` since `gv i ∈ W` and `W_Q` is the second projection.
    intro i
    exact ⟨gv i, hgvW i, rfl⟩

open scoped Sum

/--
**Lemma A.3 triangular normal form.**
There is a linear order `≺` on the basis index together with the displayed
`σ`-graph forms and the *role-stratified* `σ`-structure of the paper:

* each `P`-fresh `Δ`/`C₁` vector has the shape `p_i + σ(q)` with `σ(q)` an
  arbitrary linear form in the `q`-variables, recorded as the correction lying in
  the second projection `W_Q = snd(W)`;
* each `Q`-fresh `B`/`C₂` vector has the *triangular* shape
  `q_j + σ(p_{Δ[k+1:m]})` of `B_k`: its `P`-correction is supported on the
  fresh `P`-coordinates of *strictly-`≺`-later* basis vectors.

The index is `Lex (ι ⊕ κ)` with the `P`-fresh `Δ`/`C₁` block placed *strictly
earlier* than the pure-`Q` residual block `C₂`, realising the role stratification:
the residual `C₂` vectors are pure (`σ = 0`), so their triangular constraint holds
vacuously.  The displayed forms and the two `σ`-form facts come from
`exists_matchedTriangularBasis` (the single peel `m ≤ 2` of the
descent); the order and role tag are then chosen to fit.
-/
theorem exists_triangularNormalForm
    [FiniteDimensional K (P × Q)] (W : Submodule K (P × Q)) :
    ∃ (ι : Type (max v w)) (_ : LinearOrder ι) (B : Module.Basis ι K W)
      (role : ι → Bool)
      (pfresh : ι → P) (qfresh : ι → Q),
      -- displayed `σ`-graph forms
      (∀ i, role i = true → (B i : P × Q).1 = pfresh i) ∧
      (∀ i, role i = false → (B i : P × Q).2 = qfresh i) ∧
      -- `P`-fresh `Δ`/`C₁`: correction is the arbitrary `σ(q)` form, in `W_Q`.
      (∀ i, role i = true →
        (B i : P × Q).2 ∈ W.map (LinearMap.snd K P Q)) ∧
      -- `Q`-fresh `B`/`C₂`: triangular support on strictly-later `P`-fresh
      -- coordinates (`B_k`: `q_j + σ(p_{Δ[k+1:m]})`).
      (∀ i, role i = false →
        (B i : P × Q).1 ∈
          Submodule.span K {p | ∃ j, i < j ∧ role j = true ∧ p = pfresh j}) := by
  classical
  obtain ⟨ι₀, κ, gv, c, hc1, ⟨basisW, hbasisW⟩, hsnd⟩ :=
    exists_matchedTriangularBasis W
  -- Lift the `Type v` block index into `Type (max v w)`.
  let ι : Type (max v w) := ULift.{w} ι₀
  let e : ι ≃ ι₀ := Equiv.ulift
  -- Linear orders on each block (via well-ordering); `Lex` then places the
  -- `P`-fresh block (`inl`) strictly before the pure-`Q` residual (`inr`).
  let _oι : LinearOrder ι := IsWellOrder.linearOrder (α := ι) WellOrderingRel
  let _oκ : LinearOrder κ := IsWellOrder.linearOrder (α := κ) WellOrderingRel
  -- Reindex the assembled basis along `Lex (ι ⊕ κ) ≃ ι₀ ⊕ κ`.
  let eIdx : Lex (ι ⊕ κ) ≃ ι₀ ⊕ κ := Equiv.sumCongr e (Equiv.refl κ)
  let B : Module.Basis (Lex (ι ⊕ κ)) K W := basisW.reindex eIdx.symm
  have hBval : ∀ s, ((B s : W) : P × Q) = Sum.elim gv c (eIdx s) := by
    intro s
    simp only [B, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hbasisW _
  -- Role / fresh-coordinate data, read through `eIdx s : ι₀ ⊕ κ`.
  let role : Lex (ι ⊕ κ) → Bool := fun s =>
    Sum.elim (fun _ => true) (fun _ => false) (eIdx s)
  let pfresh : Lex (ι ⊕ κ) → P := fun s =>
    Sum.elim (fun i => (gv i).1) (fun _ => 0) (eIdx s)
  let qfresh : Lex (ι ⊕ κ) → Q := fun s =>
    Sum.elim (fun _ => 0) (fun j => (c j).2) (eIdx s)
  refine ⟨Lex (ι ⊕ κ), inferInstance, B, role, pfresh, qfresh, ?_, ?_, ?_, ?_⟩
  · -- Displayed `P`-fresh form: first coordinate is the fresh `p`-coordinate.
    intro s hrole
    rw [hBval]
    rcases h : eIdx s with i | j
    · show (Sum.elim gv c (Sum.inl i)).1 = pfresh s
      simp only [pfresh, h, Sum.elim_inl]
    · rw [show role s = false from by simp only [role, h, Sum.elim_inr]] at hrole
      exact absurd hrole (by decide)
  · -- Displayed `Q`-fresh form: second coordinate is the fresh `q`-coordinate.
    intro s hrole
    rw [hBval]
    rcases h : eIdx s with i | j
    · rw [show role s = true from by simp only [role, h, Sum.elim_inl]] at hrole
      exact absurd hrole (by decide)
    · show (Sum.elim gv c (Sum.inr j)).2 = qfresh s
      simp only [qfresh, h, Sum.elim_inr]
  · -- `P`-fresh: the `Q`-correction `(gv i).2` is the arbitrary `σ(q)`, in `W_Q`.
    intro s hrole
    rw [hBval]
    rcases h : eIdx s with i | j
    · show (Sum.elim gv c (Sum.inl i)).2 ∈ W.map (LinearMap.snd K P Q)
      simp only [Sum.elim_inl]
      exact hsnd i
    · rw [show role s = false from by simp only [role, h, Sum.elim_inr]] at hrole
      exact absurd hrole (by decide)
  · -- `Q`-fresh triangular support: the first coordinate is `0`, trivially in span.
    intro s hrole
    rw [hBval]
    rcases h : eIdx s with i | j
    · rw [show role s = true from by simp only [role, h, Sum.elim_inl]] at hrole
      exact absurd hrole (by decide)
    · show (Sum.elim gv c (Sum.inr j)).1 ∈
          Submodule.span K {p | ∃ t, s < t ∧ role t = true ∧ p = pfresh t}
      simp only [Sum.elim_inr, hc1 j]
      exact Submodule.zero_mem _

end LemmaA3Triangular

end FinePartition
end Grassmann.Pseudorandom
