import Grassmann.Pseudorandom.FinePartition.NormalForm

/-!
# Lemma A.3: the triangular partition

The structure `TriangularPartition` records the fine triangular normal form of Lemma A.3 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), for a subspace `W ⊆ P × Q`; §5.4 applies it to the `p, q` part of
`rowspan(M₄)`. The record consists of matched bases of `P` and `Q`, a five-way partition of
their common index, and a basis of `W` made of the blocks `A₈`–`A₁₁` of eq. (19).

The file also defines the support conditions on the `Ω₁` block (`a10QSupported`,
`omega1QInProjection`, combined in `terminalQSemantic`) and constructs the terminal `Ω₁`/`Ω₂`
block for a residual with equal-dimensional projections (`terminal_omegaPartition`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

variable {R : Type u} {P : Type v} {Q : Type w}
variable [Ring R] [AddCommGroup P] [AddCommGroup Q]
variable [Module R P] [Module R Q]

/-!
### Lemma A.3 triangular partition

The structure below records the five named coordinate blocks, their matched
ambient bases, the displayed `A₈`–`A₁₁` basis of `W`, the `A₉` triangular support,
and the shared `Ω₂` index tying the `A₁₀` and `A₁₁` rows.
-/

section LemmaA3FinePartition

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

open Module

/--
**Fine triangular partition** of a subspace `W ≤ P × Q`, the normal form of
Lemma A.3.  It consists of:

* **Matched bases over one common index `ι`.**  `pBasis : Basis ι K P` and
  `qBasis : Basis ι K Q` are the matched bases `(p₁,…,p_n)`, `(q₁,…,q_n)` of the paper after
  the change of basis `M`; `M` is applied to both `P` and `Q` simultaneously, so a single index
  `ι` addresses paired coordinates `p_i ↔ q_i`.
* **The five-way index partition** `ι = Δ₀ ∪ Δ₁ ∪ Δ_{[2:m]} ∪ Ω₁ ∪ Ω₂` (here
  grouped `(((Δ₀⊕Δ₁)⊕Δtail)⊕Ω₁)⊕Ω₂`).
* **A basis of `W` with the displayed `σ`-graph blocks** (eq. (19)):
  * `A₈`: `p_i + σ(q)` for `i ∈ Δ₁`: first coordinate is exactly `pBasis i`;
  * `A₉`: `q_j + σ(p_later)` for `j ∈ Δtail`: second coordinate is exactly
    `qBasis j` (the `B₂∪…∪Bₘ` tail);
  * `A₁₀`: `p_i + σ(q_{Ω₁})` for `i ∈ Ω₁ ⊕ Ω₂`: first coordinate is exactly
    `pBasis i`;
  * `A₁₁`: `q_j` (pure) for the same `j ∈ Ω₂` (first coordinate `0`).
* **The Ω₂ tie.**  The `A₁₀` block is indexed by `omega1 ⊕ omega2` and the `A₁₁`
  block by `omega2`: the same index type `omega2` appears on both the `A₁₀`
  side (`p_i + σ(q_{Ω₁})`, `i ∈ Ω₂`) and the `A₁₁` side (`q_j`, `j ∈ Ω₂`).  This
  is the paper's `Ω₂` doubling (`C₁`, `C₂` of Lemma A.3): each `Ω₂` index supplies
  both a graph pivot and a pure-`Q` pivot.

The displayed coordinate equalities tie each block of `wBasis` to the matched bases on the
corresponding part of the partition, so the blocks are determined by the partition and not
only by their sizes. -/
structure TriangularPartition
    [FiniteDimensional K (P × Q)] (hPQ : finrank K P = finrank K Q)
    (W : Submodule K (P × Q)) where
  /-- The common matched index `ι`: addresses paired coordinates `p_i ↔ q_i`. -/
  ι : Type (max v w)
  [fintypeι : Fintype ι]
  /-- The matched basis of `P` (paper `(p₁,…,p_n)` after the change of basis `M`). -/
  pBasis : Module.Basis ι K P
  /-- The matched basis of `Q` (paper `(q₁,…,q_n)`, the *same* `M`), indexed by the
  *same* `ι` so `pBasis i ↔ qBasis i` are paired. -/
  qBasis : Module.Basis ι K Q
  /-- `Δ₀` — the unused indices. -/
  delta0 : Type (max v w)
  /-- `Δ₁` — the `A₈` `P`-fresh pivots `{p_i + σ(q)}`. -/
  delta1 : Type (max v w)
  /-- `Δ_{[2:m]}` — the `A₉` `Q`-fresh triangular tail `B₂∪…∪Bₘ`. -/
  deltaTail : Type (max v w)
  /-- `Ω₁` — the `A₁₀` diagonal block `{p_i + σ(q_{Ω₁})}` (`C₁`). -/
  omega1 : Type (max v w)
  /-- `Ω₂` — the doubled terminal block: appears on BOTH the `A₁₀` graph side and
  the `A₁₁` pure-`Q` side (`C₁` and `C₂`, the Ω₂ tie). -/
  omega2 : Type (max v w)
  /-- The five-way index partition `ι = Δ₀ ∪ Δ₁ ∪ Δtail ∪ Ω₁ ∪ Ω₂`. -/
  partition : ι ≃ ((((delta0 ⊕ delta1) ⊕ deltaTail) ⊕ omega1) ⊕ omega2)
  /-- A basis of `W` indexed by the displayed `σ`-graph blocks
  `A₈ ⊕ A₉ ⊕ A₁₀ ⊕ A₁₁`: `Δ₁` (`A₈`), `Δtail` (`A₉`), `Ω₁⊕Ω₂` (`A₁₀`), `Ω₂`
  (`A₁₁`).  The last two share `Ω₂` — the tie. -/
  wBasis : Module.Basis (((delta1 ⊕ deltaTail) ⊕ (omega1 ⊕ omega2)) ⊕ omega2) K ↥W
  /-- **`A₈` displayed form**: for `i ∈ Δ₁` the `wBasis` vector
  is `p_i + σ(q)`, i.e. its first coordinate is exactly the matched `pBasis (Δ₁ ↪ ι)`. -/
  a8_fst : ∀ i : delta1,
    ((wBasis (Sum.inl (Sum.inl (Sum.inl i))) : ↥W) : P × Q).1 =
      pBasis (partition.symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
  /-- **`A₉` displayed form** (`B_k`): for `j ∈ Δtail` the `wBasis` vector
  is `q_j + σ(p_later)`, i.e. its second coordinate is exactly the matched
  `qBasis (Δtail ↪ ι)`. -/
  a9_snd : ∀ j : deltaTail,
    ((wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q).2 =
      qBasis (partition.symm (Sum.inl (Sum.inl (Sum.inr j))))
  /-- **`A₁₀` displayed form** (`C₁`): for `i ∈ Ω₁ ⊕ Ω₂` the `wBasis`
  vector is `p_i + σ(q_{Ω₁})`, i.e. its first coordinate is exactly the matched
  `pBasis` at the corresponding `Ω₁⊕Ω₂` index. -/
  a10_fst : ∀ i : omega1 ⊕ omega2,
    ((wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q).1 =
      pBasis (partition.symm
        (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) i))
  /-- **`A₁₁` displayed form** (`C₂`): for the *same* `j ∈ Ω₂` the
  `wBasis` vector is the pure `q_j`, i.e. its first coordinate vanishes. -/
  a11_fst : ∀ j : omega2,
    ((wBasis (Sum.inr j) : ↥W) : P × Q).1 = 0
  /-- **`A₁₁` displayed form (pure-`Q` value)**: for `j ∈ Ω₂` the `A₁₁` vector's
  second coordinate is the matched `qBasis` vector at the same `Ω₂` index that the
  `A₁₀` block uses on its `inr` (Ω₂) side.  This is the Ω₂
  tie made explicit: one `Ω₂` index, two pivots (`A₁₀` graph + `A₁₁` pure). -/
  a11_snd : ∀ j : omega2,
    ((wBasis (Sum.inr j) : ↥W) : P × Q).2 =
      qBasis (partition.symm (Sum.inr j))
  /-- **`W_P`-containment.**  The first-coordinate projection `W_P` is
  contained in the matched-`pBasis` span over the non-`Δ₀` blocks
  `Δ₁ ⊕ Δtail ⊕ Ω₁ ⊕ Ω₂`.  `Δtail` must be included: the `A₉`
  triangular tail (`q_j + σ(p_{later})`) contributes later
  `p_{Δtail}` directions to first coordinates.  This inclusion bounds
  `finrank W_P` from above. -/
  hWP_le : W.map (LinearMap.fst K P Q) ≤
    Submodule.span K (Set.range (fun s : ((delta1 ⊕ deltaTail) ⊕ omega1) ⊕ omega2 =>
      pBasis (partition.symm
        (Sum.elim
          (Sum.elim
            (Sum.elim
              (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
              (fun j => Sum.inl (Sum.inl (Sum.inr j))))
            (fun o => Sum.inl (Sum.inr o)))
          (fun o => Sum.inr o) s))))
  /-- **`A₉` first-coordinate support.**  For `j ∈ Δtail`, the
  `A₉` triangular-tail vector's first coordinate `σ(p_{Δ[k+1:m]})` lies in the
  matched-`pBasis` span over the later blocks `Δtail ⊕ Ω₁ ⊕ Ω₂`: the `B_k`
  forms only involve `p` variables in `Δ_{[k+1:m]} = Δ_{k+1}∪…∪Ω₁∪Ω₂`.  The individual
  strata `Δ_k` are not recorded; this is the aggregate form of that condition. -/
  a9_fst_mem_tailOmega : ∀ j : deltaTail,
    ((wBasis (Sum.inl (Sum.inl (Sum.inr j))) : ↥W) : P × Q).1 ∈
      Submodule.span K (Set.range (fun s : deltaTail ⊕ (omega1 ⊕ omega2) =>
        pBasis (partition.symm
          (Sum.elim
            (fun j => Sum.inl (Sum.inl (Sum.inr j)))
            (Sum.elim
              (fun o => Sum.inl (Sum.inr o))
              (fun o => Sum.inr o)) s))))
attribute [instance] TriangularPartition.fintypeι

/-- The unused `Δ₀` block is finite because it embeds into the finite
matched-basis index. -/
instance TriangularPartition.fintype_delta0
    [FiniteDimensional K (P × Q)]
    {hPQ : finrank K P = finrank K Q} {W : Submodule K (P × Q)}
    (partition : TriangularPartition hPQ W) : Fintype partition.delta0 :=
  Fintype.ofInjective
    (fun index : partition.delta0 =>
      partition.partition.symm
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl index)))))
    (fun _ _ h => by
      have := congrArg partition.partition h
      simp at this
      exact this)

/-- The span of the matched `q`-basis vectors indexed by the `Ω₁` block. -/
abbrev omega1QSpan
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) : Submodule K Q :=
  Submodule.span K (Set.range (fun o : H.omega1 =>
    H.qBasis (H.partition.symm (Sum.inl (Sum.inr o)))))

/-- The Lemma A.3 support condition on `A₁₀`: the second coordinate of every `A₁₀` basis
vector of `W` lies in the span of the matched `q`-coordinates of the `Ω₁` block. -/
def a10QSupported
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) : Prop :=
  ∀ i : H.omega1 ⊕ H.omega2,
    ((H.wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q).2 ∈
      omega1QSpan H

/-- Every matched `Ω₁` `q`-coordinate lies in the second-coordinate projection of `W`.
This is needed when a `Q`-surplus block is spliced in disjointly from the residual projection. -/
def omega1QInProjection
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) : Prop :=
  ∀ o : H.omega1,
    H.qBasis (H.partition.symm (Sum.inl (Sum.inr o))) ∈
      W.map (LinearMap.snd K P Q)

/-- The terminal `q`-invariant preserved by the Lemma A.3 iteration: the `Ω₁`
`q`-coordinates lie in the second-coordinate projection of `W` (`omega1QInProjection`) and all
`A₁₀` second coordinates lie in their span (`a10QSupported`). -/
def terminalQSemantic
    [FiniteDimensional K (P × Q)] {hPQ : Module.finrank K P = Module.finrank K Q}
    {W : Submodule K (P × Q)}
    (H : TriangularPartition (K := K) hPQ W) : Prop :=
  omega1QInProjection H ∧ a10QSupported H

/-!
### Terminal `Ω₁`/`Ω₂` block — bottom-up step (1)

At a balanced residual `W'` (`W'_P = Span p_{1..s}`, `W'_Q = Span q_{1..s}`,
no further `P`-surplus to peel), the basis of `W'` is completed by the diagonal
block `C₁ = {p_i + σ(q_{Ω₁}) ∣ i ∈ Ω₁ ∪ Ω₂}` (the `A₁₀` graph pivots) together
with the pure block `C₂ = {q_j ∣ j ∈ Ω₂}` (the `A₁₁` pivots).  The point is the
**Ω₂ tie**: the same index type `Ω₂` indexes both a graph pivot on the `A₁₀`
side and a pure-`Q` pivot on the `A₁₁` side (`C₁` and `C₂` of Lemma A.3).

This terminal step is built from the graph/pure-`Q` decomposition
`W' = Span(gv) ⊕ PureQ(W')` (`exists_graphPureQBasis`,
`graph_pureQ_isInternalDirectSum`):
the graph block `gv` (a graph lift of a basis of `W'_P`) is indexed by
`Ω₁ ⊕ Ω₂`, the pure-`Q` block `c` by `Ω₂ = κ`, and the balanced-dimension
inequality `dim PureQ ≤ dim W'_P` (from `finrank W'_P = finrank W'_Q`) supplies
the embedding `κ ↪ ι` realising `ι ≃ Ω₁ ⊕ Ω₂` with `Ω₂ = κ`.  The
displayed `A₁₀`/`A₁₁` facts hold by construction (`A₁₀` first coordinate = the
graph `P`-pivot, `A₁₁` first coordinate `= 0`, `A₁₁` second coordinate = the
pure-`Q` pivot).
-/

/--
`dim(PureQ W') ≤ dim(W'_P)` for a balanced residual `W'`
(`finrank W'_P = finrank W'_Q`).  The pure-`Q` part injects into `W'_Q` (via the
second projection, which is injective on the pure-`Q` part since its first
coordinate vanishes), so `dim PureQ ≤ dim W'_Q = dim W'_P`. -/
theorem pureQ_finrank_le
    [FiniteDimensional K (P × Q)] (W' : Submodule K (P × Q))
    (hbal : finrank K ↥(W'.map (LinearMap.fst K P Q)) =
      finrank K ↥(W'.map (LinearMap.snd K P Q))) :
    finrank K ↥(pureQ W') ≤
      finrank K ↥(W'.map (LinearMap.fst K P Q)) := by
  classical
  -- Restrict the second projection to the pure-`Q` part; it is injective there
  -- (the first coordinate vanishes), so `dim PureQ = dim (range)`.
  set f : ↥(pureQ W') →ₗ[K] Q :=
    (LinearMap.snd K P Q).domRestrict (pureQ W') with hf
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have ha1 : ((a : P × Q)).1 = 0 := by
      have : (a : P × Q) ∈ (⊥ : Submodule K P).prod (⊤ : Submodule K Q) := a.2.2
      simpa using this.1
    have hb1 : ((b : P × Q)).1 = 0 := by
      have : (b : P × Q) ∈ (⊥ : Submodule K P).prod (⊤ : Submodule K Q) := b.2.2
      simpa using this.1
    have ha2 : ((a : P × Q)).2 = ((b : P × Q)).2 := hab
    exact Prod.ext (ha1.trans hb1.symm) ha2
  have hrange : finrank K ↥(LinearMap.range f) = finrank K ↥(pureQ W') :=
    LinearMap.finrank_range_of_inj hinj
  -- The range of `f` lands inside `W'_Q`.
  have hsub : LinearMap.range f ≤ W'.map (LinearMap.snd K P Q) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(v : P × Q), v.2.1, rfl⟩
  have hle : finrank K ↥(pureQ W') ≤
      finrank K ↥(W'.map (LinearMap.snd K P Q)) := by
    rw [← hrange]; exact Submodule.finrank_mono hsub
  rw [hbal]; exact hle

/--
**Terminal `Ω₁`/`Ω₂` block of Lemma A.3, bottom-up step (1).**

For a balanced residual `W'` (`finrank W'_P = finrank W'_Q`, no further
`P`-surplus to peel), there is a common active index `Ω₁ ⊕ Ω₂` and a basis of
`W'` of the displayed terminal shape:

* `A₁₀` (the diagonal `C₁` block, indexed by `Ω₁ ⊕ Ω₂`): a graph pivot whose
  first coordinate is exactly the matched `P`-pivot `pΩ i` (`p_i + σ(q_{Ω₁})`);
* `A₁₁` (the pure `C₂` block, indexed by the same `Ω₂`): a pure-`Q` pivot whose
  first coordinate vanishes and whose second coordinate is exactly the matched
  `Q`-pivot `qΩ j` (`q_j`).

The **Ω₂ tie** is the shared index type `Ω₂` on the `A₁₀` (`inr`) and `A₁₁`
sides.  `pΩ` is linearly independent and spans `W'_P`; `qΩ` is linearly independent and spans
the second-coordinate image of the pure-`Q` part.  The proof uses `exists_graphPureQBasis`,
`graph_pureQ_isInternalDirectSum` and the embedding `Ω₂ = κ ↪ ι = Ω₁ ⊕ Ω₂` given by
`pureQ_finrank_le`. -/
theorem terminal_omegaPartition
    [FiniteDimensional K (P × Q)] (W' : Submodule K (P × Q))
    (hbal : finrank K ↥(W'.map (LinearMap.fst K P Q)) =
      finrank K ↥(W'.map (LinearMap.snd K P Q))) :
    ∃ (omega1 omega2 : Type (max v w))
      (_ : Fintype omega1) (_ : Fintype omega2)
      (pΩ : (omega1 ⊕ omega2) → P) (qΩ : omega2 → Q)
      (wBasis : Module.Basis (((omega1 ⊕ omega2)) ⊕ omega2) K ↥W'),
      -- matched active bases
      LinearIndependent K pΩ ∧
      Submodule.span K (Set.range pΩ) = W'.map (LinearMap.fst K P Q) ∧
      LinearIndependent K qΩ ∧
      -- The pure `Ω₂` values span the complete pure-`Q` kernel.
      Submodule.span K (Set.range qΩ) =
        (pureQ W').map (LinearMap.snd K P Q) ∧
      -- A₁₀ displayed form: first coordinate is the matched `P`-pivot.
      (∀ i, ((wBasis (Sum.inl i) : ↥W') : P × Q).1 = pΩ i) ∧
      -- A₁₁ displayed form: pure-`Q` (first coordinate vanishes).
      (∀ j, ((wBasis (Sum.inr j) : ↥W') : P × Q).1 = 0) ∧
      -- A₁₁ displayed value (the Ω₂ tie): second coordinate is the matched
      -- `Q`-pivot at the same `Ω₂` index.
      (∀ j, ((wBasis (Sum.inr j) : ↥W') : P × Q).2 = qΩ j) := by
  classical
  -- Graph / pure-`Q` decomposition of `W'`.
  obtain ⟨ι, κ, gv, c, hgvW, hcPQ, hgvfst_li, hgvfst_span, hc_span, bw, hbw⟩ :=
    exists_graphPureQBasis W'
  -- `(c j).1 = 0` for the pure-`Q` block.
  have hc1 : ∀ j, (c j).1 = 0 := by
    intro j
    have hmem : c j ∈ pureQ W' := hcPQ j
    have : c j ∈ (⊥ : Submodule K P).prod (⊤ : Submodule K Q) := hmem.2
    simpa using this.1
  -- The graph block is independent (lift of independent first coords).
  have hgv_li : LinearIndependent K gv :=
    LinearIndependent.of_comp (LinearMap.fst K P Q)
      (by
        have hfun : (LinearMap.fst K P Q) ∘ gv = fun k => (gv k).1 := by funext k; rfl
        rw [hfun]; exact hgvfst_li)
  have hcover : ∀ w ∈ W', (w.1) ∈ Submodule.span K (Set.range (fun k => (gv k).1)) := by
    intro w hw; rw [hgvfst_span]; exact ⟨w, hw, rfl⟩
  have hdisjoin :=
    graph_pureQ_isInternalDirectSum W' gv hgvW hgvfst_li hcover
  -- `c` is independent (the `inr` half of the basis `bw` of `W'`).
  have hc_li : LinearIndependent K c := by
    have hbi : LinearIndependent K (fun j : κ => (bw (Sum.inr j) : ↥W')) :=
      (bw.linearIndependent).comp Sum.inr Sum.inr_injective
    have hbi' : LinearIndependent K (fun j : κ => ((bw (Sum.inr j) : ↥W') : P × Q)) :=
      hbi.map' W'.subtype (by simp)
    have hfun : (fun j : κ => ((bw (Sum.inr j) : ↥W') : P × Q)) = c := by
      funext j; rw [hbw]; rfl
    rwa [hfun] at hbi'
  -- Fintype instances for the two block indices (from the basis `bw`).
  have hftsum : Fintype (ι ⊕ κ) := FiniteDimensional.fintypeBasisIndex bw
  have hftι : Fintype ι :=
    Fintype.ofInjective (Sum.inl : ι → ι ⊕ κ) Sum.inl_injective
  have hftκ : Fintype κ :=
    Fintype.ofInjective (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective
  -- A basis of the pure-`Q` part from `c`.
  have hcmemW : ∀ j, c j ∈ pureQ W' := hcPQ
  let cFam : κ → ↥(pureQ W') := fun j => ⟨c j, hcmemW j⟩
  have hcFam_li : LinearIndependent K cFam := by
    apply LinearIndependent.of_comp (pureQ W').subtype
    have : (pureQ W').subtype ∘ cFam = c := by funext j; rfl
    rw [this]; exact hc_li
  have hcFam_span : Submodule.span K (Set.range cFam) = ⊤ := by
    apply Submodule.map_injective_of_injective (pureQ W').subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have hrange : (pureQ W').subtype '' (Set.range cFam) = Set.range c := by
      rw [← Set.range_comp]; rfl
    rw [hrange, hc_span]
  let cB : Module.Basis κ K ↥(pureQ W') := Basis.mk hcFam_li (by rw [hcFam_span])
  have hcB_val : ∀ j, ((cB j : ↥(pureQ W')) : P × Q) = c j := by
    intro j; simp only [cB, Basis.mk_apply]; rfl
  -- Balanced dimension ⇒ `card κ ≤ card ι` ⇒ embedding `κ ↪ ι`.
  have hcard : Fintype.card κ ≤ Fintype.card ι := by
    have hιcard : Fintype.card ι = finrank K ↥(W'.map (LinearMap.fst K P Q)) := by
      have hbli : LinearIndependent K
          (fun i => (⟨(gv i).1, ⟨gv i, hgvW i, rfl⟩⟩ :
            ↥(W'.map (LinearMap.fst K P Q)))) := by
        apply LinearIndependent.of_comp (W'.map (LinearMap.fst K P Q)).subtype
        have : (W'.map (LinearMap.fst K P Q)).subtype ∘
            (fun i => (⟨(gv i).1, ⟨gv i, hgvW i, rfl⟩⟩ :
              ↥(W'.map (LinearMap.fst K P Q)))) = fun i => (gv i).1 := by
          funext i; rfl
        rw [this]; exact hgvfst_li
      have hbspan : Submodule.span K (Set.range
          (fun i => (⟨(gv i).1, ⟨gv i, hgvW i, rfl⟩⟩ :
            ↥(W'.map (LinearMap.fst K P Q))))) = ⊤ := by
        apply Submodule.map_injective_of_injective
          (W'.map (LinearMap.fst K P Q)).subtype_injective
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
        have hrange : (W'.map (LinearMap.fst K P Q)).subtype ''
            (Set.range (fun i => (⟨(gv i).1, ⟨gv i, hgvW i, rfl⟩⟩ :
              ↥(W'.map (LinearMap.fst K P Q))))) = Set.range (fun i => (gv i).1) := by
          rw [← Set.range_comp]; rfl
        rw [hrange, hgvfst_span]
      have hb : Module.Basis ι K ↥(W'.map (LinearMap.fst K P Q)) :=
        Basis.mk hbli (by rw [hbspan])
      rw [finrank_eq_card_basis hb]
    have hκcard : Fintype.card κ = finrank K ↥(pureQ W') := by
      rw [finrank_eq_card_basis cB]
    rw [hκcard, hιcard]
    exact pureQ_finrank_le W' hbal
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  -- `Ω₁ = complement of range g` (ULifted to `Type (max v w)`), `Ω₂ = κ`.
  let omega1₀ : Type v := {i : ι // i ∉ Set.range g}
  let omega1 : Type (max v w) := ULift.{w} omega1₀
  let omega2 : Type (max v w) := κ
  have : Fintype omega1₀ := Subtype.fintype _
  have : Fintype omega1 := Fintype.ofEquiv _ Equiv.ulift.symm
  -- `ι ≃ Ω₁ ⊕ Ω₂`: the complement of `range g` and (`range g ≃ κ`).
  let eι : ι ≃ omega1 ⊕ omega2 :=
    (Equiv.sumCompl (fun i => i ∈ Set.range g)).symm.trans
      ((Equiv.sumComm _ _).trans
        (Equiv.sumCongr (Equiv.ulift.symm.trans (Equiv.refl omega1))
          (Equiv.ofInjective g g.injective).symm))
  -- Reindexed graph block on `Ω₁ ⊕ Ω₂`.
  let gvΩ : (omega1 ⊕ omega2) → P × Q := fun s => gv (eι.symm s)
  have hgvΩ_li : LinearIndependent K gvΩ := by
    have : gvΩ = gv ∘ eι.symm := by funext s; rfl
    rw [this]; exact hgv_li.comp eι.symm eι.symm.injective
  have hgvΩ_range : Set.range gvΩ = Set.range gv := by
    have : gvΩ = gv ∘ eι.symm := by funext s; rfl
    rw [this]; exact Function.Surjective.range_comp eι.symm.surjective gv
  have hdisΩ : Disjoint (Submodule.span K (Set.range gvΩ)) (pureQ W') := by
    rw [hgvΩ_range]; exact hdisjoin.1
  have hjoinΩ : Submodule.span K (Set.range gvΩ) ⊔ pureQ W' = W' := by
    rw [hgvΩ_range]; exact hdisjoin.2
  -- Splice the graph block with the pure-`Q` basis into a basis of `W'`.
  obtain ⟨wB, hwB⟩ :=
    splice_basis W' (pureQ W') gvΩ hgvΩ_li hdisΩ hjoinΩ cB
  refine ⟨omega1, omega2, inferInstance, inferInstance,
    fun s => (gvΩ s).1, fun j => (c j).2, wB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `pΩ` independent: `(gvΩ ·).1 = (gv ·).1 ∘ eι.symm`, independent.
    have hfun : (fun s => (gvΩ s).1) = (fun i => (gv i).1) ∘ eι.symm := by funext s; rfl
    rw [hfun]; exact hgvfst_li.comp eι.symm eι.symm.injective
  · -- `pΩ` spans `W'_P`.
    have hfun : (fun s => (gvΩ s).1) = (fun i => (gv i).1) ∘ eι.symm := by funext s; rfl
    rw [hfun, Set.range_comp, eι.symm.surjective.range_eq, Set.image_univ]
    exact hgvfst_span
  · -- `qΩ` independent: `(c ·).2`.  Since `(c j).1 = 0`, the inclusion
    -- `y ↦ (0, y)` recovers `c` from `(c ·).2`, so independence transfers.
    apply LinearIndependent.of_comp (LinearMap.inr K P Q)
    have hfun : (LinearMap.inr K P Q) ∘ (fun j => (c j).2) = c := by
      funext j; rw [Function.comp_apply, LinearMap.inr_apply]; ext
      · exact (hc1 j).symm
      · rfl
    rw [hfun]; exact hc_li
  · -- The `qΩ` values span the second-coordinate image of the full pure-`Q` kernel.
    have hfun : (fun j => (c j).2) = (LinearMap.snd K P Q) ∘ c := by
      funext j
      rfl
    rw [hfun, Set.range_comp, ← Submodule.map_span, hc_span]
  · -- A₁₀: first coordinate is `pΩ`.
    intro i; rw [hwB]; simp only [Sum.elim_inl]
  · -- A₁₁: first coordinate vanishes.
    intro j; rw [hwB]; simp only [Sum.elim_inr, hcB_val]; exact hc1 j
  · -- A₁₁ Ω₂ tie: second coordinate is `qΩ`.
    intro j; rw [hwB]; simp only [Sum.elim_inr, hcB_val]


end LemmaA3FinePartition
end FinePartition
end Grassmann.Pseudorandom
